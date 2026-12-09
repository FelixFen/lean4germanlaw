import GermanLegalLean.Statutes.BGB.TestamentaryDesignations
import GermanLegalLean.Statutes.BGB.ConditionalActs

namespace GermanLegalLean.BGB.TestamentaryConditionsAndStatus

open InheritanceAcceptance (Observed)
open TestamentaryDesignations (Gift)
open ConditionalActs (Direction)

private def survivalId := "bgb.2074.1.presumptive-survival-at-suspensive-condition"
private def continuingId := "bgb.2075.1.refraining-or-continuing-as-resolutive-condition"
private def cooperationId := "bgb.2076.1.deemed-entry-for-refused-cooperation-of-benefited-third-party"
private def dissolvedMarriageId := "bgb.2077.1.1.effect-of-marriage-dissolution"
private def divorceId := "bgb.2077.1.2.effect-of-divorce-proceeding-at-death"
private def annulmentId := "bgb.2077.1.3.effect-of-marriage-annulment-petition-at-death"
private def engagementId := "bgb.2077.2.1.effect-of-engagement-dissolution"
private def retainedIntentId := "bgb.2077.3.1.same-disposition-despite-dissolution"
private def divorceFinalityRef := "bgb.1564.2.final-divorce-for-testamentary-status-reference"
private def divorceRequirementsRef := "bgb.1565.1.1.divorce-requirements-for-testamentary-status-reference"
private def annulmentFinalityRef := "bgb.1313.2.final-annulment-for-testamentary-status-reference"
private def annulmentRequirementsRef := "bgb.1314.1.1.annulment-requirements-for-testamentary-status-reference"

private def fact (label : String) (evidence : Evidence) (refs : List String) : Guard := .fact label evidence refs
private def openBy (label : String) (refs : List String) : Guard := fact label .unknown refs
private def gap (label : String) (e : Evidence) (refs : List String) : Guard :=
  fact label (if e == .disputed then .disputed else .unknown) refs

private def earlier (a b : Option Tick) (label : String) (refs : List String) : Guard :=
  match a, b with
  | some a, some b => if a == b then openBy (label ++ ". Reihenfolge bei gleicher Zeitmarke ist offen.") refs
    else .check s!"{label}, t={a} < t={b}" (a < b)
  | _, _ => openBy (label ++ ". Beide rechtlich maßgeblichen Zeitpunkte sind festgestellt.") refs

private def fromExecution (g : Gift) (e : Observed) (label : String) (refs : List String) : Guard :=
  .all [e.byTime label g.will.review.asOf refs, match g.will.executed.time, e.time with
    | some origin, some atTime => .check "Bezeichneter Vorgang liegt im Zeitraum ab Testamentserrichtung" (origin ≤ atTime)
    | _, _ => openBy "Zuordnung des Vorgangs zum Zeitraum ab Errichtung ist geklärt" refs]

private def branch (id subject outcome : String) (refs : List String) (g : Guard)
    (time : Option Tick := none) : Branch String := ⟨id, refs, subject, outcome, g, time⟩

structure ConditionalGift where
  gift : Gift
  id : String
  beneficiary : String
  clausesLinked : Evidence := .unknown
  actualOccurrence : Observed := {}
  deriving Repr

def ConditionalGift.guard (c : ConditionalGift) (refs : List String) : Guard := .all [
  c.gift.guard refs, .check "Bedingung und bedachte Person sind eindeutig bezeichnet" (!c.id.isEmpty && !c.beneficiary.isEmpty),
  fact "Testamentarische Zuwendung an diese Person hängt von genau der bezeichneten Bedingung ab" c.clausesLinked refs]

def ConditionalGift.same (a b : ConditionalGift) : Bool :=
  a.id == b.id && a.beneficiary == b.beneficiary && a.gift.clause == b.gift.clause &&
    a.gift.will.id == b.gift.will.id && a.gift.estate == b.gift.estate && a.gift.deathAt == b.gift.deathAt &&
    a.gift.will.testator == b.gift.will.testator && a.gift.will.review.asOf == b.gift.will.review.asOf

def combineActualOccurrence (a b : Observed) : Observed :=
  match a.occurred, b.occurred with
  | .disputed, _ | _, .disputed | .yes, .no | .no, .yes => ⟨none, .disputed⟩
  | .unknown, _ => b
  | _, .unknown => a
  | .no, .no => .absent
  | .yes, .yes => match a.time, b.time with
    | some first, some second => if first == second then a else ⟨none, .disputed⟩
    | some _, none => a
    | _, _ => b

namespace ThirdBenefit

structure Refusal where
  condition : String
  person : String
  recorded : Observed := {}
  deliberatelyRefusedRequiredCooperation : Evidence := .unknown
  actionWasNecessaryForThisEntry : Evidence := .unknown
  deriving Repr

structure Facts where
  matter : ConditionalGift
  thirdParty : String
  intendedBenefitForThisThirdParty : Evidence := .unknown
  refusal : Refusal
  attributedAt : Option Tick := none
  attributedTimeVerified : Evidence := .unknown
  deriving Repr

def Facts.refusalChecked (f : Facts) : Guard :=
  let refs := [cooperationId]
  .all [f.matter.guard refs, f.matter.gift.inDoubt refs,
    .check "Die für den Drittvorteil bezeichnete Person ist weder der Erblasser noch der primär Bedachte"
      (!f.thirdParty.isEmpty && f.thirdParty != f.matter.gift.will.testator && f.thirdParty != f.matter.beneficiary),
    fact "Der Zweck gerade dieser Bedingung ist der Vorteil des bezeichneten Dritten" f.intendedBenefitForThisThirdParty refs,
    .check "Mitwirkungsverweigerung betrifft dieselbe Bedingung und den damit begünstigten Dritten"
      (f.refusal.person == f.thirdParty && f.refusal.condition == f.matter.id),
    fromExecution f.matter.gift f.refusal.recorded "Tatsächliche Verweigerung ist festgestellt" refs,
    fact "Der Dritte hat die Mitwirkung verweigert" f.refusal.deliberatelyRefusedRequiredCooperation refs,
    fact "Diese Mitwirkung war für den betreffenden Bedingungseintritt erforderlich" f.refusal.actionWasNecessaryForThisEntry refs]

def Facts.temporalCompatibility (f : Facts) : Guard :=
  let refs := [cooperationId]
  let actual := f.matter.actualOccurrence
  match actual.occurred, actual.time, f.refusal.recorded.time with
  | .disputed, _, _ => fact "Tatsächlicher Eintritt der Bedingung ist streitig" .disputed refs
  | .yes, none, _ => openBy "Der tatsächliche Bedingungseintritt steht fest. Seine zeitliche Lage zur Verweigerung ist geklärt" refs
  | .yes, some actual, some refused =>
      if actual < refused then fact "Bereits früher eingetretener Sachverhalt widerspricht der behaupteten notwendigen Verweigerung"
          .disputed refs
      else if actual == refused then openBy "Reihenfolge der Verweigerung und des tatsächlichen Eintritts zur gleichen Zeitmarke"
          refs
      else .top
  | _, _, _ => .top

def Facts.deemed (f : Facts) : Guard := .all [f.refusalChecked, f.temporalCompatibility]

def Facts.moment (f : Facts) : Option Tick := do
  let t ← f.attributedAt
  let actual := f.matter.actualOccurrence
  if f.attributedTimeVerified == .yes && f.refusal.recorded.time.any (· ≤ t) && t ≤ f.matter.gift.will.review.asOf &&
      actual.occurred != .disputed && (actual.occurred != .yes || actual.time.any (t ≤ ·)) then
    some t else none

def Facts.timedDeemed (f : Facts) : Guard := .all [f.deemed,
  if f.moment.isSome then .top else gap "Rechtlich zugerechneter Zeitpunkt des fiktiven Eintritts ist bestimmt"
    f.attributedTimeVerified [cooperationId]]

def Facts.findings (f : Facts) : List (Branch String) :=
  [branch "2076-condition-is-deemed-entered-after-required-cooperation-refused" f.matter.id
    "Die dem Dritten dienende Bedingung gilt wegen seiner Verweigerung der erforderlichen Mitwirkung im Zweifel als eingetreten."
    [cooperationId] f.deemed f.moment,
   branch "2076-attributed-time-is-legally-determined" f.matter.id
    "Der Zeitpunkt des rechtlich fingierten Bedingungseintritts ist fallbezogen bestimmt."
    [cooperationId] f.timedDeemed f.moment]

end ThirdBenefit

namespace Survival

inductive EntryPath where
  | actual
  | legallyDeemed (cooperation : ThirdBenefit.Facts) (appliesToSurvivalRequirement : Evidence)
  deriving Repr

structure VitalRecord where
  person : String
  condition : String
  atAssessment : Option Tick := none
  livedAtEntry : Evidence := .unknown
  deriving Repr

structure Facts where
  matter : ConditionalGift
  isSuspensive : Evidence := .unknown
  route : EntryPath := .actual
  life : VitalRecord
  deriving Repr

def Facts.presumption (f : Facts) : Guard := .all [f.matter.guard [survivalId], f.matter.gift.inDoubt [survivalId],
  fact "Die genau bezeichnete Bedingung ist für diese Zuwendung aufschiebend" f.isSuspensive [survivalId, ConditionalActs.startsSource]]

def Facts.withCommonOccurrence (f : Facts) (rule : ThirdBenefit.Facts) : ThirdBenefit.Facts :=
  { rule with matter := { rule.matter with
      actualOccurrence := combineActualOccurrence f.matter.actualOccurrence rule.matter.actualOccurrence } }

def Facts.entryTime (f : Facts) : Option Tick := match f.route with
  | .actual => f.matter.actualOccurrence.time
  | .legallyDeemed rule _ => if rule.matter.same f.matter then (f.withCommonOccurrence rule).moment else none

def Facts.entry (f : Facts) : Guard :=
  let refs := [survivalId, ConditionalActs.startsSource]
  match f.route with
  | .actual => fromExecution f.matter.gift f.matter.actualOccurrence
      "Tatsächlicher Eintritt dieser aufschiebenden Bedingung ist festgestellt" refs
  | .legallyDeemed rule eligible => .all [
      .check "Fiktion betrifft dieselbe Bedingung derselben Zuwendung" (rule.matter.same f.matter),
      (f.withCommonOccurrence rule).timedDeemed,
      fact "Dieser fingierte Eintritt ist bei der Überlebensanforderung rechtlich maßgeblich"
        eligible (cooperationId :: refs)]

def Facts.survival (f : Facts) : Guard :=
  let refs := [survivalId]
  let v := f.life
  if v.condition == f.matter.id && v.person == f.matter.beneficiary && f.entryTime.isSome && v.atAssessment == f.entryTime then
    fact "Die bezeichnete bedachte Person lebte beim maßgeblichen Bedingungseintritt" v.livedAtEntry refs
  else gap "Lebensbefund muss genau die bedachte Person beim maßgeblichen Bedingungseintritt betreffen" v.livedAtEntry refs

def Facts.findings (f : Facts) : List (Branch String) :=
  let refs := [survivalId]
  let entered := Guard.all [f.presumption, f.entry]
  [branch "2074-survival-at-the-entry-presumptively-required" f.matter.gift.clause
    "Im Zweifel hängt die Zuwendung zusätzlich davon ab, dass der Bedachte den Bedingungseintritt erlebt."
    refs f.presumption,
   branch "2074-requirement-of-living-at-condition-entry-satisfied" f.matter.gift.clause
    "Der Bedachte erlebte den rechtlich maßgeblichen Bedingungseintritt. Die Überlebensanforderung ist erfüllt."
    refs (.all [entered, f.survival]) f.entryTime,
   branch "2074-condition-entry-without-beneficiary-survival-bars-clause" f.matter.gift.clause
    "Der Bedachte erlebte den rechtlich maßgeblichen Eintritt nicht. Die geprüfte Überlebensanforderung sperrt die Zuwendung."
    refs (.all [entered, .deny f.survival]) f.entryTime]

end Survival

namespace ContinuingConduct

inductive Conduct where
  | refrain | continueAction | unclear | disputed
  deriving BEq, Repr

inductive ContraryEvent where
  | performedRestrictedAction | leftOffRequiredAction | other | unclear | disputed
  deriving BEq, Repr

structure Change where
  condition : String
  person : String
  action : String
  kind : ContraryEvent := .unclear
  recorded : Observed := {}
  happenedInApplicablePeriod : Evidence := .unknown
  deriving Repr

structure Facts where
  matter : ConditionalGift
  action : String
  conduct : Conduct := .unclear
  durationIndefinite : Evidence := .unknown
  onlyBeneficiaryDiscretion : Evidence := .unknown
  examinedChange : Option Change := none
  deriving Repr

def Facts.defaultResolutive (f : Facts) : Guard :=
  let refs := [continuingId, ConditionalActs.endsSource]
  .all [f.matter.guard refs, f.matter.gift.inDoubt refs,
    .check "Das in der Klausel bezeichnete Tun oder Unterlassen ist bestimmt" !f.action.isEmpty,
    match f.conduct with
    | .refrain | .continueAction => .top
    | .unclear => openBy "Fortgesetztes Tun oder Unterlassen ist rechtlich eingeordnet" refs
    | .disputed => fact "Art des bezeichneten fortgesetzten Verhaltens ist streitig" .disputed refs,
    fact "Die Klausel verlangt das Verhalten während eines Zeitraums unbestimmter Dauer" f.durationIndefinite refs,
    fact "Die Fortsetzung oder das Unterlassen liegt lediglich in der Willkür des Bedachten"
      f.onlyBeneficiaryDiscretion refs]

def Facts.changeMatches (f : Facts) (c : Change) : Guard :=
  let refs := [continuingId]
  .all [.check "Verhaltensbeleg ist derselben Bedingung, bedachten Person und Handlung zugeordnet"
      (c.condition == f.matter.id && c.person == f.matter.beneficiary && c.action == f.action),
    match f.conduct, c.kind with
    | .refrain, .performedRestrictedAction | .continueAction, .leftOffRequiredAction => .top
    | .disputed, _ | _, .disputed => fact "Art der erfassten Verhaltensänderung ist streitig" .disputed refs
    | .unclear, _ | _, .unclear => openBy "Ereignis entspricht der nach § 2075 maßgeblichen Verhaltensänderung" refs
    | _, _ => .bottom,
    fromExecution f.matter.gift c.recorded "Zum ausgesuchten Unterlassen oder Tun gegenläufiges Ereignis ist eingetreten" refs,
    fact "Gerade diese tatsächliche Veränderung fiel in den Zeitraum des verlangten Verhaltens" c.happenedInApplicablePeriod refs]

def Facts.findings (f : Facts) : List (Branch String) :=
  let refs := [continuingId, ConditionalActs.endsSource]
  let what := match f.conduct with
    | .refrain => "die Vornahme der zu unterlassenden Handlung"
    | .continueAction => "das Unterlassen des fortgesetzt verlangten Tuns"
    | _ => "die in der Klausel erfasste gegenläufige Handlung"
  [branch "2075-presumptively-resolutive-condition-for-indefinite-conduct" f.matter.gift.clause
    s!"Die Klausel ist im Zweifel auflösend bedingt. Auflösendes Ereignis ist {what}."
    refs f.defaultResolutive,
   branch "2075-resolutive-conduct-event-actually-occurred" f.matter.gift.clause
    "Das im Prüfprofil als auflösend ausgelegte Ereignis ist für diese Zuwendung eingetreten."
    refs (.all [f.defaultResolutive, f.examinedChange.elim
      (openBy "Tatsächliches gegenläufiges Verhalten für diese Klausel ist geprüft" refs) (f.changeMatches ·)])
    (f.examinedChange.bind (fun c => c.recorded.time))]

end ContinuingConduct

namespace Relationship

inductive Kind where
  | spouse | fiance | other | unclear | disputed
  deriving BEq, Repr

inductive Cause where
  | dissolvedMarriage | pendingDivorce | pendingAnnulment | dissolvedEngagement
  deriving BEq, Repr

def Cause.source : Cause → String
  | .dissolvedMarriage => dissolvedMarriageId
  | .pendingDivorce => divorceId
  | .pendingAnnulment => annulmentId
  | .dissolvedEngagement => engagementId

def Cause.label : Cause → String
  | .dissolvedMarriage => "Auflösung der Ehe vor dem Tod"
  | .pendingDivorce => "qualifizierter Scheidungsfall beim Tod"
  | .pendingAnnulment => "qualifizierter Eheaufhebungsantrag beim Tod"
  | .dissolvedEngagement => "Auflösung des Verlöbnisses vor dem Tod"

structure Dissolution where
  relation : String
  testator : String
  partner : String
  effective : Observed := {}
  legalDissolutionOfThisRelationship : Evidence := .unknown
  deriving Repr

inductive FilingKind where
  | divorceApplication | divorceConsent | annulmentApplication
  deriving BEq, Repr

structure CourtStep where
  relation : String
  proceeding : String
  actor : String
  kind : FilingKind
  recorded : Observed := {}
  legallyOperativeAtDeath : Evidence := .unknown
  deriving Repr

structure Track where
  relation : String
  testator : String
  partner : String
  proceeding : String
  checkedAt : Option Tick := none
  substantiveRequirementsAtDeath : Evidence := .unknown
  ownApplication : Option CourtStep := none
  consent : Option CourtStep := none
  otherStepsExcluded : Evidence := .unknown
  deriving Repr

structure Counterfactual where
  clause : String
  will : String
  relation : String
  partner : String
  cause : Cause
  wouldMakeSameDispositionInThisSituation : Evidence := .unknown
  deriving Repr

structure Facts where
  gift : Gift
  relationId : String
  partner : String
  relationship : Kind := .unclear
  designatedInApplicablePartnerRelationship : Evidence := .unknown
  dissolution : Option Dissolution := none
  divorce : Option Track := none
  annulment : Option Track := none
  retainedIntent : List Counterfactual := []
  deriving Repr

def Facts.partnerScope (f : Facts) (kind : Kind) (refs : List String) : Guard := .all [f.gift.guard refs,
  .check "Bezeichnete Beziehung und bedachte andere Person stehen fest"
    (!f.relationId.isEmpty && !f.partner.isEmpty && f.partner != f.gift.will.testator),
  fact "Die Verfügung bedachte diese Person in der einschlägigen Ehe- oder Verlöbnisbeziehung"
    f.designatedInApplicablePartnerRelationship refs,
  match f.relationship with
  | .unclear => openBy "Rechtlich einschlägige Partnerbeziehung ist bestimmt" refs
  | .disputed => fact "Rechtlich einschlägige Partnerbeziehung ist streitig" .disputed refs
  | stated => .check "Untersuchter Tatbestand betrifft die erfasste Art der Partnerbeziehung" (kind == stated)]

def Facts.dissolvedBeforeDeath (f : Facts) (cause : Cause) (kind : Kind) : Guard :=
  let refs := [cause.source]
  .all [f.partnerScope kind refs, match f.dissolution with
    | none => openBy "Rechtliche Auflösung der genau bezeichneten Partnerbeziehung vor dem Tod ist geklärt" refs
    | some e => .all [.check "Auflösungsereignis ist derselben Beziehung und denselben Personen zugeordnet"
          (e.relation == f.relationId && e.testator == f.gift.will.testator && e.partner == f.partner),
        e.effective.byTime "Wirksames Auflösungsereignis ist festgestellt" f.gift.will.review.asOf refs,
        earlier e.effective.time (some f.gift.deathAt) "Auflösung ging dem Tod des Erblassers voraus" refs,
        fact "Es handelt sich um die rechtlich einschlägige Auflösung der genau bezeichneten Partnerbeziehung"
          e.legalDissolutionOfThisRelationship
          (if kind == .spouse then refs ++ [divorceFinalityRef, annulmentFinalityRef] else refs)]]

def Facts.trackStep (f : Facts) (p : Track) (step : CourtStep) (wanted : FilingKind) (refs : List String) : Guard :=
  .all [.check "Verfahrenshandlung stammt vom Erblasser und betrifft die bezeichnete Ehe und dasselbe Verfahren"
      (step.actor == f.gift.will.testator && step.relation == f.relationId && step.proceeding == p.proceeding && step.kind == wanted),
    step.recorded.byTime "Diese konkrete Verfahrenshandlung ist zum Erbfall beobachtet" f.gift.deathAt refs,
    earlier step.recorded.time (some f.gift.deathAt) "Verfahrenshandlung lag beim Tod des Erblassers bereits vor" refs,
    fact "Verfahrenshandlung ist im geprüften Sinne beim Tod rechtlich maßgeblich" step.legallyOperativeAtDeath refs]

def Facts.proceeding (f : Facts) (p : Track) (cause : Cause) : Guard :=
  let refs := [cause.source]
  let hasStep (which : Option CourtStep) (kind : FilingKind) := which.elim .bottom (fun s => f.trackStep p s kind refs)
  let reviewed := if p.otherStepsExcluded == .yes then Guard.bottom else
    gap "Weitere tatbestandlich einschlägige Verfahrenshandlungen sind abschließend geprüft" p.otherStepsExcluded refs
  let available := match cause with
    | .pendingDivorce => Guard.any [hasStep p.ownApplication .divorceApplication, hasStep p.consent .divorceConsent, reviewed]
    | .pendingAnnulment => Guard.any [hasStep p.ownApplication .annulmentApplication, reviewed]
    | _ => .bottom
  .all [.check "Zuordnung von Ehe, Erblasser, anderer Person und konkretem Verfahren ist belegt"
      (p.relation == f.relationId && p.testator == f.gift.will.testator && p.partner == f.partner && !p.proceeding.isEmpty),
    if p.checkedAt == some f.gift.deathAt then
      fact (if cause == .pendingDivorce then "Die Scheidungsvoraussetzungen waren beim Tod gegeben"
        else "Der Erblasser war beim Tod berechtigt, die Eheaufhebung zu beantragen") p.substantiveRequirementsAtDeath
        (refs ++ [if cause == .pendingDivorce then divorceRequirementsRef else annulmentRequirementsRef])
    else gap "Scheidungsvoraussetzungen oder Aufhebungsberechtigung sind genau zum Erbfall beurteilt"
      p.substantiveRequirementsAtDeath refs,
    available]

def Facts.recognizedCause (f : Facts) (cause : Cause) : Guard :=
  let refs := [cause.source]
  match cause with
  | .dissolvedMarriage => f.dissolvedBeforeDeath cause .spouse
  | .dissolvedEngagement => f.dissolvedBeforeDeath cause .fiance
  | .pendingDivorce | .pendingAnnulment =>
      let chosen := if cause == .pendingDivorce then f.divorce else f.annulment
      .all [f.partnerScope .spouse refs, chosen.elim
        (openBy "Voraussetzungen und Antrags- oder Zustimmungslage des einschlägigen Verfahrens sind geklärt" refs)
        (fun p => f.proceeding p cause)]

def Facts.intendedAnyway (f : Facts) (cause : Cause) : Guard :=
  let refs := [retainedIntentId, cause.source]
  match f.retainedIntent.filter (fun i => i.cause == cause && i.relation == f.relationId && i.partner == f.partner &&
      i.clause == f.gift.clause && i.will == f.gift.will.id) with
  | [i] => fact "Der Erblasser hätte dieselbe Verfügung auch für gerade diese Beziehungslage getroffen"
      i.wouldMakeSameDispositionInThisSituation refs
  | [] => openBy "Hypothetischer Wille des Erblassers zu derselben Verfügung in dieser Beziehungslage ist geklärt" refs
  | _ => fact "Mehrere unabgeglichene Befunde zum hypothetischen Willen liegen vor" .disputed refs

def Facts.invalidFor (f : Facts) (cause : Cause) : Guard :=
  .all [f.recognizedCause cause, .deny (f.intendedAnyway cause)]

def Facts.causeFinding (f : Facts) (cause : Cause) : List (Branch String) :=
  let suffix := match cause with
    | .dissolvedMarriage => "marriage-dissolution"
    | .pendingDivorce => "pending-divorce"
    | .pendingAnnulment => "pending-annulment"
    | .dissolvedEngagement => "engagement-dissolution"
  let time := some f.gift.deathAt
  [branch s!"2077-relation-ground-{suffix}" f.gift.clause
    s!"Die Beziehungslage {cause.label} trifft für diesen gesetzlichen Tatbestand zu."
    [cause.source] (f.recognizedCause cause) time,
   branch s!"2077-disposition-ineffective-{suffix}" f.gift.clause
    s!"Die Verfügung ist wegen der Beziehungslage {cause.label} im geprüften Umfang unwirksam."
    [cause.source] (f.invalidFor cause) time,
   branch s!"2077-same-testamentary-intent-preserves-disposition-{suffix}" f.gift.clause
    s!"Die Beziehungslage {cause.label} führt wegen des festgestellten hypothetischen Willens nicht zur Unwirksamkeit nach § 2077."
    [retainedIntentId, cause.source] (.all [f.recognizedCause cause, f.intendedAnyway cause]) time]

def Facts.findings (f : Facts) : List (Branch String) :=
  let candidates := match f.relationship with
    | .spouse => [Cause.dissolvedMarriage, .pendingDivorce, .pendingAnnulment]
    | .fiance => [.dissolvedEngagement]
    | _ => [.dissolvedMarriage, .pendingDivorce, .pendingAnnulment, .dissolvedEngagement]
  candidates.flatMap f.causeFinding

end Relationship

namespace Examples

private def gift (id description : String) : Gift :=
  ⟨⟨⟨id, description, 125, .yes⟩, "Testament R", "Karl", .at 20⟩, "Zuwendung K", "Nachlass Karl",
    60, .yes, .yes, .unknown, .yes⟩

private def conditional (id description : String) (event : Observed := {}) : ConditionalGift :=
  ⟨gift id description, "Bedingung B", "Lena", .yes, event⟩

private def survive (id description : String) (e : Evidence) (t : Tick := 90) : Survival.Facts :=
  ⟨conditional id description (.at 90), .yes, .actual, ⟨"Lena", "Bedingung B", some t, e⟩⟩
private def lived := survive "T2074-suspensive-condition-experienced"
  "Die aufschiebende Bedingung trat bei t=90 ein. Lena lebte zu diesem Zeitpunkt." .yes
private def died := survive "T2074-beneficiary-died-before-condition-occurred"
  "Die aufschiebende Bedingung trat bei t=90 ein. Lena lebte zu diesem Zeitpunkt nachweislich nicht mehr." .no
private def wrongVitalDay := survive "T2074-survival-proof-for-earlier-day-is-insufficient"
  "Lena lebte nachweislich bei t=86. Ihr Leben bei dem erst bei t=90 nachgewiesenen Bedingungseintritt ist ungeklärt." .yes 86
private def noConditionYet : Survival.Facts := { lived with
  matter := conditional "T2074-interpretive-requirement-available-before-condition-entry"
    "Die aufschiebende Bedingung ist ausgewiesen. Ihr Eintritt wurde bisher nicht festgestellt."
  life := ⟨"Lena", "Bedingung B", none, .unknown⟩ }

private def benefit (id description : String) (actual : Observed := {}) : ThirdBenefit.Facts :=
  ⟨conditional id description actual, "Nora", .yes,
    ⟨"Bedingung B", "Nora", .at 83, .yes, .yes⟩, some 86, .yes⟩
private def refusal := benefit "T2076-benefited-third-party-refuses-required-cooperation"
  "Nora ist die durch die Bedingung begünstigte Dritte. Sie verweigert bei t=83 die notwendige Mitwirkung. Der fiktive Zeitpunkt ist rechtlich mit t=86 belegt."
private def refusalWithoutTime : ThirdBenefit.Facts := { refusal with
  matter := conditional "T2076-refusal-proved-exact-fiction-time-open"
    "Nora verweigert die notwendige Mitwirkung. Der genaue rechtlich zugerechnete Zeitpunkt ist noch ungeklärt."
  attributedAt := none, attributedTimeVerified := .unknown }
private def nonessential : ThirdBenefit.Facts := { refusal with
  matter := conditional "T2076-refusal-of-inessential-cooperation-does-not-trigger-fiction"
    "Nora verweigert eine Hilfeleistung, die für den Bedingungseintritt ausdrücklich nicht erforderlich war."
  refusal := { refusal.refusal with actionWasNecessaryForThisEntry := .no } }
private def wrongThird : ThirdBenefit.Facts := { refusal with
  matter := conditional "T2076-refusal-by-different-person-is-insufficient"
    "Die Bedingung begünstigt Nora. Eine andere Person hat ihre Mitwirkung verweigert."
  refusal := { refusal.refusal with person := "Anderer Dritter" } }
private def actualEarlier := benefit "T2076-actual-entry-before-claimed-necessary-refusal-is-disputed"
  "Der tatsächliche Bedingungseintritt wird bei t=79 behauptet. Zugleich soll der Dritte bei t=83 die dazu als erforderlich behauptete Mitwirkung verweigert haben."
  (.at 79)
private def fictionSurvival : Survival.Facts := {
  matter := conditional "T2074-survival-at-certified-deemed-condition-entry"
    "Der Eintritt wird wegen Noras Verweigerung zugerechnet. Die Anwendung der Fiktion auf die Überlebensanforderung und Lenas Leben bei t=86 sind gesondert positiv festgestellt."
  isSuspensive := .yes, route := .legallyDeemed refusal .yes,
  life := ⟨"Lena", "Bedingung B", some 86, .yes⟩ }
private def fictionScopeOpen : Survival.Facts := { fictionSurvival with
  matter := conditional "T2074-effect-of-fiction-on-survival-is-still-open"
    "Der fiktive Zeitpunkt steht fest. Ob er rechtlich auch für die Überlebensanforderung maßgeblich ist, bleibt ungeklärt."
  route := .legallyDeemed refusal .unknown }

private def actualEntryBeforeRefusal : Survival.Facts := {
  matter := conditional "T2074-2076-actual-entry-in-main-record-prevents-later-fiction"
    "Die Hauptakte belegt tatsächlichen Eintritt bei t=78. Die zweite Teilakte führt diesen nicht und behauptet einen fiktiven Eintritt bei t=86 nach der Verweigerung bei t=83." (.at 78)
  isSuspensive := .yes, route := .legallyDeemed refusal .yes,
  life := ⟨"Lena", "Bedingung B", some 86, .no⟩ }

private def conflictingOccurrenceRecords : Survival.Facts := {
  actualEntryBeforeRefusal with
  matter := conditional "T2074-2076-conflicting-positive-occurrence-dates-remain-disputed"
    "Für dieselbe Bedingung stehen zwei nicht abgeglichene Belege zum tatsächlichen Eintritt bei t=78 und t=90 gegenüber." (.at 78)
  route := .legallyDeemed { refusal with matter := { refusal.matter with actualOccurrence := .at 90 } } .yes }

private def abstention : ContinuingConduct.Facts := {
  matter := conditional "T2075-refraining-forever-default-resolutive-and-act-observed"
    "Lena soll auf unbestimmte Zeit eine genau bezeichnete, nur in ihrer Willkür liegende Handlung unterlassen. Sie nimmt sie bei t=84 vor."
  action := "Bezeichnete Handlung H", conduct := .refrain, durationIndefinite := .yes, onlyBeneficiaryDiscretion := .yes,
  examinedChange := some ⟨"Bedingung B", "Lena", "Bezeichnete Handlung H", .performedRestrictedAction, .at 84, .yes⟩ }
private def continued : ContinuingConduct.Facts := { abstention with
  matter := conditional "T2075-stopping-continuing-service-is-resolutive-event"
    "Das fortgesetzte Tun ist unbefristet und hängt allein von Lena ab. Sie stellt es bei t=84 tatsächlich ein."
  conduct := .continueAction,
  examinedChange := abstention.examinedChange.map (fun x => { x with kind := .leftOffRequiredAction }) }
private def setEnd : ContinuingConduct.Facts := { abstention with
  matter := conditional "T2075-fixed-duration-does-not-select-default"
    "Karl nennt eine abschließende feste Dauer. Die besondere Zweifelsregel für unbestimmte Dauer greift dafür nicht."
  durationIndefinite := .no }
private def discretionOpen : ContinuingConduct.Facts := { abstention with
  matter := conditional "T2075-beneficiary-exclusive-discretion-still-open"
    "Unbestimmte Dauer ist belegt. Ob die handelnde Person allein über die Befolgung entscheidet, bleibt ungeklärt."
  onlyBeneficiaryDiscretion := .unknown }
private def differentAction : ContinuingConduct.Facts := { abstention with
  matter := conditional "T2075-act-by-another-person-does-not-fulfill-resolutive-event"
    "Das Verhalten eines anderen Menschen betrifft nicht das Tun oder Unterlassen der bedachten Lena."
  examinedChange := abstention.examinedChange.map (fun x => { x with person := "Anderer Handelnder" }) }

private def dissolution (t : Tick := 52) : Relationship.Dissolution := ⟨"Beziehung E", "Karl", "Lena", .at t, .yes⟩
private def intent (cause : Relationship.Cause) (e : Evidence) : Relationship.Counterfactual :=
  ⟨"Zuwendung K", "Testament R", "Beziehung E", "Lena", cause, e⟩
private def partnership (id description : String) (kind : Relationship.Kind := .spouse) : Relationship.Facts := {
  gift := gift id description, relationId := "Beziehung E", partner := "Lena", relationship := kind,
  designatedInApplicablePartnerRelationship := .yes,
  retainedIntent := [intent .dissolvedMarriage .no, intent .pendingDivorce .no,
    intent .pendingAnnulment .no, intent .dissolvedEngagement .no] }
private def marriageEnded : Relationship.Facts := { partnership "T2077-marriage-dissolved-before-death"
    "Die Ehe mit der bedachten Lena wurde vor Karls Tod rechtswirksam aufgelöst. Die Verfügung wäre in dieser Situation ausdrücklich nicht getroffen worden." with
  dissolution := some (dissolution 52) }
private def marriageEndedLate : Relationship.Facts := { partnership "T2077-dissolution-after-death-does-not-trigger-ground"
    "Die Akte bezeichnet einen späteren Vorgang bei t=72. Ein vorausgehendes Auflösungsereignis dieser Ehe ist im geprüften Weg nicht belegt." with
  dissolution := some (dissolution 72) }
private def marriageSameMarker : Relationship.Facts := { partnership "T2077-same-marker-with-uncertain-sequence-remains-open"
    "Auflösung und Tod sind beide mit t=60 verzeichnet. Der Vorrang der Auflösung ist ungeklärt." with
  dissolution := some (dissolution 60) }
private def persistentIntent : Relationship.Facts := { marriageEnded with
  gift := gift "T2077-same-disposition-would-survive-this-marriage-dissolution"
    "Karl hätte dieselbe Verfügung gerade für den Fall der bezeichneten Eheauflösung getroffen."
  retainedIntent := [intent .dissolvedMarriage .yes] }
private def wrongIntentScope : Relationship.Facts := { marriageEnded with
  gift := gift "T2077-intent-for-divorce-process-does-not-decide-final-dissolution"
    "Der hypothetische Wille ist nur für ein laufendes Scheidungsverfahren geklärt. Geprüft wird die davon unterschiedene bereits rechtswirksame Auflösung der Ehe."
  retainedIntent := [intent .pendingDivorce .yes] }

private def step (kind : Relationship.FilingKind) (actor : String := "Karl") (t : Tick := 55) : Relationship.CourtStep :=
  ⟨"Beziehung E", "Verfahren S", actor, kind, .at t, .yes⟩
private def track (application consent : Option Relationship.CourtStep) (eligible : Evidence := .yes) : Relationship.Track :=
  ⟨"Beziehung E", "Karl", "Lena", "Verfahren S", some 60, eligible, application, consent, .yes⟩
private def divorceApplied : Relationship.Facts := { partnership "T2077-testator-applied-and-divorce-elements-hold-at-death"
    "Karl hat im bezeichneten Verfahren vor seinem Tod die Scheidung beantragt. Die Scheidungsvoraussetzungen sind gerade beim Tod gegeben." with
  divorce := some (track (some (step .divorceApplication)) none) }
private def divorceConsented : Relationship.Facts := { partnership "T2077-testator-consented-to-qualified-divorce-at-death"
    "Die Scheidungsvoraussetzungen sind gegeben. Karls rechtlich wirksame Zustimmung zu diesem Verfahren liegt beim Tod vor." with
  divorce := some (track none (some (step .divorceConsent))) }
private def otherApplicant : Relationship.Facts := { partnership "T2077-application-by-other-spouse-without-testator-consent"
    "Lena beantragt die Scheidung. Karl hat der Scheidung nach der vollständig geprüften Akte nicht zugestimmt." with
  divorce := some (track (some (step .divorceApplication "Lena")) none) }
private def groundsEarlier : Relationship.Facts := { partnership "T2077-divorce-elements-checked-on-wrong-date"
    "Der Antrag wurde gestellt. Die tatbestandlichen Scheidungsvoraussetzungen sind nur für einen früheren Tag geprüft." with
  divorce := some { track (some (step .divorceApplication)) none with checkedAt := some 58 } }
private def annulmentApplied : Relationship.Facts := { partnership "T2077-testator-entitled-to-and-applied-for-annulment"
    "Karl ist beim Tod zur Eheaufhebung berechtigt und hat den rechtlich maßgeblichen Antrag gestellt." with
  annulment := some (track (some (step .annulmentApplication)) none) }
private def annulmentConsent : Relationship.Facts := { partnership "T2077-consent-alone-does-not-replace-own-annulment-application"
    "Die Akte weist nur Karls Zustimmung aus. Ein einschlägiger eigener Aufhebungsantrag ist ausdrücklich ausgeschlossen." with
  annulment := some (track none (some (step .divorceConsent))) }
private def engagementEnded : Relationship.Facts := { partnership "T2077-engagement-dissolved-before-death"
    "Lena ist als Verlobte bedacht. Das Verlöbnis wurde rechtlich vor Karls Tod aufgelöst." .fiance with
  dissolution := some (dissolution 49) }

private def conditionIssues := [
  "Auslegungszweifel und rechtliche Einordnung der Klausel sind fallbezogene Belege.",
  "Die tatsächliche Ereignisgeschichte und rechtlich zugerechnete Bedingungseintritte bleiben getrennt. Erwerb und weitere Wirksamkeitsfragen sind eigenständig."]

def cases : List PackageCase :=
  [lived, died, wrongVitalDay, noConditionYet, fictionSurvival, fictionScopeOpen, actualEntryBeforeRefusal,
    conflictingOccurrenceRecords].map (fun f =>
    f.matter.gift.will.review.toCase f.findings conditionIssues) ++
  [abstention, continued, setEnd, discretionOpen, differentAction].map (fun f =>
    f.matter.gift.will.review.toCase f.findings conditionIssues) ++
  [refusal, refusalWithoutTime, nonessential, wrongThird, actualEarlier].map (fun f =>
    f.matter.gift.will.review.toCase f.findings conditionIssues) ++
  [marriageEnded, marriageEndedLate, marriageSameMarker, persistentIntent, wrongIntentScope,
   divorceApplied, divorceConsented, otherApplicant, groundsEarlier, annulmentApplied, annulmentConsent, engagementEnded].map (fun f =>
    f.gift.will.review.toCase f.findings
      ["Geprüft ist der jeweilige Tatbestand des § 2077. Andere Hindernisse der Wirksamkeit oder des Erwerbs bleiben getrennt."])

end Examples

private def supports (rules : List (Branch String)) (id : String) : Bool :=
  rules.any (fun b => b.id == id && b.guard.established)
private def refutes (rules : List (Branch String)) (id : String) : Bool :=
  rules.any (fun b => b.id == id && b.guard.established false)
private def unsettled (rules : List (Branch String)) (id : String) : Bool :=
  rules.any (fun b => b.id == id && !b.guard.established && !b.guard.established false)

open Examples in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1900000 in
theorem survivalFindingsBindToTheLegallyRelevantConditionEvent :
    supports lived.findings "2074-requirement-of-living-at-condition-entry-satisfied" = true ∧
    supports died.findings "2074-condition-entry-without-beneficiary-survival-bars-clause" = true ∧
    unsettled wrongVitalDay.findings "2074-requirement-of-living-at-condition-entry-satisfied" = true ∧
    unsettled wrongVitalDay.findings "2074-condition-entry-without-beneficiary-survival-bars-clause" = true ∧
    supports noConditionYet.findings "2074-survival-at-the-entry-presumptively-required" = true ∧
    supports fictionSurvival.findings "2074-requirement-of-living-at-condition-entry-satisfied" = true ∧
    unsettled fictionScopeOpen.findings "2074-requirement-of-living-at-condition-entry-satisfied" = true ∧
    actualEntryBeforeRefusal.entryTime = none ∧
    unsettled actualEntryBeforeRefusal.findings "2074-condition-entry-without-beneficiary-survival-bars-clause" = true ∧
    (combineActualOccurrence (.at 78) (.at 90)).occurred = .disputed ∧
    unsettled conflictingOccurrenceRecords.findings "2074-condition-entry-without-beneficiary-survival-bars-clause" = true := by decide

open Examples in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1900000 in
theorem continuingConductAndContraryEventAreSeparate :
    supports abstention.findings "2075-presumptively-resolutive-condition-for-indefinite-conduct" = true ∧
    supports abstention.findings "2075-resolutive-conduct-event-actually-occurred" = true ∧
    supports continued.findings "2075-resolutive-conduct-event-actually-occurred" = true ∧
    refutes setEnd.findings "2075-presumptively-resolutive-condition-for-indefinite-conduct" = true ∧
    unsettled discretionOpen.findings "2075-presumptively-resolutive-condition-for-indefinite-conduct" = true ∧
    refutes differentAction.findings "2075-resolutive-conduct-event-actually-occurred" = true := by decide

open Examples in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1900000 in
theorem thirdPartyFictionRequiresTheSpecificNecessaryCooperation :
    refusal.deemed.established = true ∧ refusal.moment = some 86 ∧
    refusalWithoutTime.deemed.established = true ∧ refusalWithoutTime.moment = none ∧
    unsettled refusalWithoutTime.findings "2076-attributed-time-is-legally-determined" = true ∧
    nonessential.deemed.established false = true ∧ wrongThird.deemed.established false = true ∧
    unsettled actualEarlier.findings "2076-condition-is-deemed-entered-after-required-cooperation-refused" = true := by decide

open Examples in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1900000 in
theorem relationshipGroundsRequirePreciseChronologyAndCaseSpecificIntent :
    (marriageEnded.invalidFor .dissolvedMarriage).established = true ∧
    (marriageEndedLate.invalidFor .dissolvedMarriage).established false = true ∧
    unsettled marriageSameMarker.findings "2077-disposition-ineffective-marriage-dissolution" = true ∧
    (persistentIntent.recognizedCause .dissolvedMarriage).established = true ∧
    (persistentIntent.invalidFor .dissolvedMarriage).established false = true ∧
    supports persistentIntent.findings "2077-same-testamentary-intent-preserves-disposition-marriage-dissolution" = true ∧
    unsettled wrongIntentScope.findings "2077-disposition-ineffective-marriage-dissolution" = true ∧
    (divorceApplied.invalidFor .pendingDivorce).established = true ∧
    (divorceConsented.invalidFor .pendingDivorce).established = true ∧
    (otherApplicant.invalidFor .pendingDivorce).established false = true ∧
    unsettled groundsEarlier.findings "2077-disposition-ineffective-pending-divorce" = true ∧
    (annulmentApplied.invalidFor .pendingAnnulment).established = true ∧
    (annulmentConsent.invalidFor .pendingAnnulment).established false = true ∧
    (engagementEnded.invalidFor .dissolvedEngagement).established = true := by decide

def package : Package :=
  ⟨"testamentary-conditions-and-status", "BGB §§ 2074–2077 – Bedingungen und Veränderungen der Partnerbeziehung", Examples.cases⟩

end GermanLegalLean.BGB.TestamentaryConditionsAndStatus
