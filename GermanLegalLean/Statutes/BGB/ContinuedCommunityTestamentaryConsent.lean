import GermanLegalLean.Statutes.BGB.ContinuedCommunityExclusion
import GermanLegalLean.Statutes.BGB.JointTestamentForms

namespace GermanLegalLean.BGB.ContinuedCommunityTestamentaryConsent

open FamilySupport ContinuedCommunityEntry
open ContinuedCommunityExclusion (FamilyWill)
open MarriageImpediments (Key)
open KinshipAndParentage (Event)
open PerformanceBreach (Occurrence)

abbrev requiredSource := "bgb.1516.1.1.other-spouses-consent-required-for-specified-testamentary-clauses"
abbrev personalSource := "bgb.1516.2.1.consent-cannot-be-given-through-a-representative"
abbrev notarizedSource := "bgb.1516.2.2.consent-declaration-requires-notarial-recording"
abbrev irrevocableSource := "bgb.1516.2.3.consent-is-irrevocable"
abbrev jointSource := "bgb.1516.3.1.spouses-can-make-those-dispositions-in-a-joint-will"

/-- Abschließender Anwendungsbereich des § 1516 Abs. 1 und 3. -/
inductive WillKind where
  | excludeDescendant | reduceShare | depriveShare | restrictShare
  | transferDeprivedAmount | takeoverByDescendant | takeoverLandBySurvivor
  deriving BEq, Repr

def WillKind.label : WillKind → String
  | .excludeDescendant => "Ausschließung eines Abkömmlings"
  | .reduceShare => "Herabsetzung des Anteils"
  | .depriveShare => "Entziehung des Anteils"
  | .restrictShare => "Beschränkung des Anteils"
  | .transferDeprivedAmount => "Zuwendung des entzogenen Betrags"
  | .takeoverByDescendant => "Übernahmebefugnis für einen Abkömmling"
  | .takeoverLandBySurvivor => "Landgutübernahme durch den Überlebenden"

structure ClauseKey where
  marriage : Key
  agreement : String
  estate : String
  maker : String
  document : String
  clause : String
  kind : WillKind
  subject : String
  execution : String
  executionAt : Tick
  deriving BEq, Repr

structure IndividualClause where
  will : FamilyWill
  kind : WillKind
  subject : String
  thisClauseHasTheLegallyClassifiedCharacter : Evidence := .unknown

structure ConsentContext where
  marriage : Key
  agreement : String
  estate : String
  maker : String
  otherSpouse : String
  reviewedAt : Tick
  pinnedNormAppliesToThisMatter : Evidence := .unknown
  prospectiveClauseLegallyIdentifiedForAdvanceConsent : Evidence := .unknown
  deriving Repr

def ConsentContext.fromOpening (d : DeathOfSpouse) : ConsentContext :=
  ⟨d.former.marriage,d.former.agreement.contract.id,d.estateId,d.whoDied,d.survivor,d.assessedAt,
    d.former.agreement.contract.pinnedDomesticLawApplies,.unknown⟩

def IndividualClause.key (r : IndividualClause) : ClauseKey :=
  let w := r.will
  ⟨w.marriage,w.agreement,w.estate,w.maker,w.document,w.clause,r.kind,r.subject,w.execution.name,w.execution.atTime⟩

def IndividualClause.coveredAt (r : IndividualClause) (c : ConsentContext) (source : String) : Guard :=
  let w := r.will
  .all [.check "Dieselben beiden Ehegatten, Ehevertrag und konkreter Verfügungsinhalt sind bei dieser Zustimmungsfrage bezeichnet"
      (w.marriage == c.marriage && w.agreement == c.agreement && w.estate == c.estate && w.maker == c.maker &&
        c.marriage.contains c.otherSpouse && c.marriage.contains c.maker && c.maker != c.otherSpouse &&
        !w.document.isEmpty && !w.clause.isEmpty && !r.subject.isEmpty && !w.execution.name.isEmpty),
    fact source "Die herangezogene Vorschrift gilt rechtlich für diese eheliche Zustimmungsfrage" c.pinnedNormAppliesToThisMatter,
    .any [w.execution.observed c.reviewedAt "Die konkreten Erklärungen zur bezeichneten Verfügung wurden bis zur Bewertung abgegeben" [source],
      fact source "Für die vorab erteilte Zustimmung wurde der einschlägige künftig zu errichtende Verfügungsinhalt bereits rechtlich bestimmt"
        c.prospectiveClauseLegallyIdentifiedForAdvanceConsent],
  fact source ("Die Klausel hat die für § 1516 rechtlich festgestellte Art: " ++ r.kind.label)
    r.thisClauseHasTheLegallyClassifiedCharacter]

def IndividualClause.covered (r : IndividualClause) (d : DeathOfSpouse) (source : String) : Guard := .all [
  r.will.executionGuard d source,r.coveredAt (.fromOpening d) source]

structure WaiverKey where
  marriage : Key
  agreement : String
  futureDeceased : String
  descendant : String
  contract : String
  share : String
  cancels : Option String
  concludingAct : String
  conclusionAt : Tick
  deriving BEq, Repr

inductive ConsentTarget where
  | willClause (interest : ClauseKey)
  | waiverContract (interest : WaiverKey)
  deriving BEq, Repr

inductive DeclaringPerson where
  | spousePersonally (actual : String)
  | messenger (actual : String) (onlyBroughtTheSpousesOwnDeclaration : Evidence)
  | representative (actual : String)
  | unknown | disputed
  deriving Repr

structure NotarialEvidence where
  consent : String
  purportedSpouse : String
  statement : String
  atTime : Tick
  notary : String
  record : String
  properlyNotarizesExactlyThisDeclaration : Evidence := .unknown
  deriving Repr

inductive ConsentForm where
  | notarized (deed : NotarialEvidence)
  | notNotarialAfterReview | unknown | disputed
  deriving Repr

structure ConsentInstrument where
  target : ConsentTarget
  purportedSpouse : String
  id : String
  madeBy : DeclaringPerson
  statement : Occurrence
  form : ConsentForm
  receivedOrOtherwiseEffective : Event
  legalReceptionForThisDeclarationAndRecipient : Evidence := .unknown
  receptionFollowedOwnDeclarationWithinSameTick : Evidence := .unknown
  consentSpouseHadRequiredCapacityAndRole : Evidence := .unknown
  deriving Repr

def ConsentInstrument.matches (r : ConsentInstrument) (target : ConsentTarget) (other source : String) : Guard :=
  if r.target != target then gap source "Die Zustimmungsurkunde ist genau der geprüften Person, Klausel oder Vertragsfassung und dem konkreten Gegenstand zugeordnet"
  else .check "Die Zustimmungsakte bezeichnet den anderen Ehegatten sowie die konkrete Erklärung"
    (r.purportedSpouse == other && !other.isEmpty && !r.id.isEmpty && !r.statement.name.isEmpty)

def ConsentInstrument.personallyDeclared (r : ConsentInstrument) (source : String) : Guard :=
  match r.madeBy with
  | .spousePersonally actual => .check "Die Erklärung stammt persönlich vom anderen Ehegatten" (actual == r.purportedSpouse)
  | .messenger actual brought => .all [
    .check "Eine von dem Ehegatten verschiedene Person übermittelt dessen eigene Erklärung" (!actual.isEmpty && actual != r.purportedSpouse),
    fact source "Die Person gab keine eigene Vertretererklärung ab, sondern übermittelte die rechtlich zugeordnete persönliche Erklärung"
      brought]
  | .representative _ => .bottom
  | .unknown => gap source "Die Erklärung stammt nach rechtlich geprüfter Zurechnung persönlich vom anderen Ehegatten"
  | .disputed => fact source "Persönliche Erklärung und bloße Vertretung werden unterschiedlich bewertet" .disputed

def ConsentInstrument.isNotarized (r : ConsentInstrument) (source : String) : Guard :=
  match r.form with
  | .notarized record =>
    if record.consent != r.id || record.purportedSpouse != r.purportedSpouse || record.statement != r.statement.name then
      gap source "Die notarielle Urkunde ist genau der hier geprüften Zustimmungserklärung zugeordnet"
    else if record.atTime != r.statement.atTime && r.statement.established == .yes &&
        record.properlyNotarizesExactlyThisDeclaration == .yes then
      fact source "Dieselbe Zustimmungserklärung ist nach ihrer Urkunde und der konkreten Abgabe widersprüchlich datiert" .disputed
    else .all [
      .check "Notarin oder Notar und die konkrete Beurkundung dieser Erklärung sind bezeichnet"
        (!record.notary.isEmpty && !record.record.isEmpty && record.atTime == r.statement.atTime),
      fact source "Die notarielle Beurkundung genau dieser Zustimmung entspricht den anwendbaren Vorgaben"
        record.properlyNotarizesExactlyThisDeclaration]
  | .notNotarialAfterReview => .bottom
  | .unknown => gap source "Notarielle Beurkundung der konkreten Zustimmung ist geprüft"
  | .disputed => fact source "Die Beurkundung der konkreten Zustimmung ist streitig" .disputed

def ConsentInstrument.received (r : ConsentInstrument) (through : Tick) (source : String) : Guard := .all [
  r.statement.observed through "Abgabe der zugeordneten Zustimmungserklärung" [source],
  r.receivedOrOtherwiseEffective.byCutoff source "Die konkret zugeordnete Zustimmung wurde rechtlich erklärt und wirksam übermittelt" through,
  fact source "Für diese Zustimmung sind Wirksamwerden, erforderlicher Empfänger und etwaiger Zugang rechtlich geprüft"
    r.legalReceptionForThisDeclarationAndRecipient,
  (match r.receivedOrOtherwiseEffective.time with
   | some received =>
     if r.statement.atTime == received then fact source "Wirksamkeit oder Zugang lag bei gleicher Marke rechtlich nach der Abgabe"
       r.receptionFollowedOwnDeclarationWithinSameTick
     else if r.statement.atTime < received then .top
     else if r.statement.established == .yes && r.receivedOrOtherwiseEffective.occurred == .yes then
       fact source "Die konkrete Zustimmung wurde widersprüchlich vor ihrer bestätigten Abgabe empfangen" .disputed
     else gap source "Abgabe und rechtlich maßgeblicher Zugang derselben Erklärung sind zeitlich zugeordnet"
   | none => gap source "Zeitpunkt der rechtlich wirksamen Kundgabe ist festgestellt"),
  fact source "Die materiellen Teilnahmevoraussetzungen der zustimmenden Person sind beim geprüften Vorgang substantiiert belegt"
    r.consentSpouseHadRequiredCapacityAndRole]

structure IndividualConsent where
  instrument : ConsentInstrument
  receivesBeforeDeathWithinSameTick : Evidence := .unknown
  approvalAfterDeathAppliesToThisClause : Evidence := .unknown
  deriving Repr

def IndividualConsent.timeFits (r : IndividualConsent) (d : DeathOfSpouse) : Guard :=
  match r.instrument.receivedOrOtherwiseEffective.time,d.died.time with
  | some received,some death =>
    if received < death then .top
    else if received == death then .any [
      fact requiredSource "Die Zustimmung wurde innerhalb der Todeszeitmarke rechtlich noch vor dem Erbfall wirksam"
        r.receivesBeforeDeathWithinSameTick,
      fact requiredSource "Die in dieser Konstellation mit oder nach dem Erbfall wirksam werdende Zustimmung trägt die konkrete Klausel"
        r.approvalAfterDeathAppliesToThisClause]
    else fact requiredSource "Die nach Eintritt des Erbfalls wirksam werdende Zustimmung trägt die konkrete Klausel nach gesonderter rechtlicher Prüfung"
      r.approvalAfterDeathAppliesToThisClause
  | _,_ => gap requiredSource "Wirksamkeit der konkret zugeordneten Zustimmung ist zeitlich zum Erbfall eingeordnet"

def IndividualConsent.operativeAt (r : IndividualConsent) (c : IndividualClause) (ctx : ConsentContext) : Guard :=
  let m := r.instrument
  .all [c.coveredAt ctx requiredSource,m.matches (.willClause c.key) ctx.otherSpouse requiredSource,
    m.personallyDeclared personalSource,m.isNotarized notarizedSource,m.received ctx.reviewedAt requiredSource]

def IndividualConsent.sufficient (r : IndividualConsent) (c : IndividualClause) (d : DeathOfSpouse) : Guard :=
  .all [c.covered d requiredSource,r.operativeAt c (.fromOpening d),r.timeFits d]

inductive IndividualConsentRecord where
  | documented (actual : IndividualConsent)
  | noneAfterExaminingThisClause (lackOfRequiredConsentEstablished : Evidence)
  | unknown | disputed

def IndividualConsentRecord.sufficient (r : IndividualConsentRecord) (c : IndividualClause) (d : DeathOfSpouse) : Guard :=
  match r with
  | .documented entry => entry.sufficient c d
  | .noneAfterExaminingThisClause .yes => .bottom
  | .disputed | .noneAfterExaminingThisClause .disputed =>
    fact requiredSource "Das Vorliegen der notwendigen Zustimmung gerade zu dieser Klausel ist streitig" .disputed
  | _ => gap requiredSource "Die gesetzlich erforderliche Zustimmung gerade zu dieser Klausel ist untersucht und belegt"

structure AttemptedWithdrawal where
  consent : String
  target : ConsentTarget
  actor : String
  attempted : Occurrence
  concernsExactlyThisConsent : Evidence := .unknown
  afterConsentWithinSameTick : Evidence := .unknown
  deriving Repr

def AttemptedWithdrawal.afterConsent (r : AttemptedWithdrawal) (c : ConsentInstrument)
    (through : Tick) (source : String) : Guard :=
  if r.consent != c.id || r.target != c.target || r.actor != c.purportedSpouse then
    gap source "Der spätere Widerrufsversuch betrifft die konkret bezeichnete Zustimmung derselben zustimmenden Person"
  else .all [
    r.attempted.observed through "Der konkrete Widerrufsversuch" [source],
    fact source "Die Erklärung bezieht sich beim zugeordneten Vorgang tatsächlich auf diese Zustimmung" r.concernsExactlyThisConsent,
    (match c.receivedOrOtherwiseEffective.time with
     | some date =>
       if date == r.attempted.atTime then fact source "Der Widerrufsversuch erreichte die zuständige Seite erst nach wirksamer Zustimmung innerhalb derselben Marke"
         r.afterConsentWithinSameTick
       else .check "Der Widerrufsversuch liegt nach der bereits wirksamen Zustimmung" (date < r.attempted.atTime)
     | none => gap source "Wirksamkeit der Zustimmung und späterer Widerruf sind zeitlich zugeordnet")]

def IndividualConsent.irrevocable (r : IndividualConsent) (c : IndividualClause) (ctx : ConsentContext) : Guard :=
  r.operativeAt c ctx

def IndividualConsent.laterWithdrawalIneffective (r : IndividualConsent) (c : IndividualClause) (ctx : ConsentContext)
    (attempt : AttemptedWithdrawal) : Guard := .all [r.irrevocable c ctx,
  attempt.afterConsent r.instrument ctx.reviewedAt irrevocableSource]

inductive JointForm where
  | handwritten (account : JointTestamentForms.JointHandwritten)
  | emergency (account : JointTestamentForms.JointEmergency)
  | otherwise (instrument : JointTestamentForms.JointInstrument) (formLabel : String) (legalFormIndependentlyVerified : Evidence)

def JointForm.instrument : JointForm → JointTestamentForms.JointInstrument
  | .handwritten f => f.joint
  | .emergency f => f.joint
  | .otherwise f _ _ => f

def JointForm.formGuard (r : JointForm) : Guard :=
  match r with
  | .handwritten f => f.sufficient
  | .emergency f => f.sufficient
  | .otherwise f label verified => .all [f.identifies jointSource,
    .check "Der andere formwirksame Errichtungsweg ist bezeichnet" !label.isEmpty,
    fact jointSource "Für dieses gemeinschaftliche Testament sind Form und Testierfähigkeit beider Personen geprüft" verified]

structure JointDisposition where
  form : JointForm
  clause : ClauseKey
  jointlyDeclaredThisClause : Evidence := .unknown
  completionBeforeDeathWithinSameTick : Evidence := .unknown

def JointDisposition.completion (r : JointDisposition) : Option Tick := do
  let j := r.form.instrument
  let first ← j.first.will.executed.time
  let second ← j.second.will.executed.time
  pure (max first second)

def JointDisposition.formedAt (r : JointDisposition) (c : IndividualClause) (ctx : ConsentContext) : Guard :=
  let j := r.form.instrument
  let a := j.first.will
  let b := j.second.will
  if r.clause != c.key || j.relation != ctx.marriage.marriage || j.subject != c.will.document then
    gap jointSource "Das gemeinschaftliche Testament und beide persönlichen Erklärungen betreffen genau dieselbe Klausel derselben Ehe"
  else .all [c.coveredAt ctx jointSource,j.married,r.form.formGuard,
    .check "Der verfügende und der andere Ehegatte haben beide im konkret bezeichneten Testament erklärt"
      ((a.testator == ctx.maker && b.testator == ctx.otherSpouse && a.executed.time == some c.will.execution.atTime) ||
        (b.testator == ctx.maker && a.testator == ctx.otherSpouse && b.executed.time == some c.will.execution.atTime)),
    .check "Gemeinschaftliches Testament und eigene Erklärung des Verfügenden sind derselben Nachlassakte zugeordnet"
      (a.review.caseId == c.will.probateCase && b.review.caseId == c.will.probateCase),
    (match r.completion with
     | some complete => .check "Beide Beiträge zur Errichtung liegen spätestens bei der aktuellen Bewertung vor" (complete ≤ ctx.reviewedAt)
     | none => gap jointSource "Die Zeit der vollständigen gemeinsamen Errichtung ist belegt"),
    fact jointSource "Die bezeichnete konkrete Klausel wurde in diesem gemeinschaftlichen Testament von beiden getragen"
      r.jointlyDeclaredThisClause]

def JointDisposition.sufficient (r : JointDisposition) (c : IndividualClause) (d : DeathOfSpouse) : Guard :=
  .all [c.will.executionGuard d jointSource,r.formedAt c (.fromOpening d),
    (match r.completion,d.died.time with
     | some complete,some death =>
       if complete == death then fact jointSource "Das gemeinschaftliche Testament wurde innerhalb derselben Zeitmarke vor dem Tod vollständig errichtet"
         r.completionBeforeDeathWithinSameTick
       else .check "Die gemeinschaftliche Verfügung war vor dem Erbfall von beiden Personen vollständig errichtet" (complete < death)
     | _,_ => gap jointSource "Zeit der vollständigen Errichtung und Todeszeit sind für dieses Testament bestimmt")]

inductive TestamentaryRoute where
  | individual (consent : IndividualConsentRecord)
  | joint (document : JointDisposition)
  | unknown | disputed

def TestamentaryRoute.formAndConsent (r : TestamentaryRoute) (c : IndividualClause) (d : DeathOfSpouse) : Guard :=
  match r with
  | .individual signed => .all [c.will.formGuard d requiredSource,signed.sufficient c d]
  | .joint j => j.sufficient c d
  | .unknown => gap requiredSource "Einzelverfügung mit Zustimmung oder gemeinschaftliches Testament ist rechtlich zugeordnet"
  | .disputed => fact requiredSource "Die notwendige besondere Errichtungsform für diese Klausel ist streitig" .disputed

def TestamentaryRoute.rules (r : TestamentaryRoute) (c : IndividualClause) (d : DeathOfSpouse)
    (possibleRetraction : Option AttemptedWithdrawal := none) : List (Branch String) :=
  let subject := c.will.document ++ " / " ++ c.will.clause ++ " / " ++ c.subject
  let basicTime := some c.will.execution.atTime
  let ready := r.formAndConsent c d
  let ctx := ConsentContext.fromOpening d
  let jointly := match r with
    | .joint document => [emit "konkrete-klausel-in-gemeinschaftlichem-testament" subject
        "Die Ehegatten haben die konkret bezeichnete Klausel im gemeinschaftlichen Testament passend erklärt."
        [jointSource] (document.sufficient c d) document.completion]
    | .individual signed =>
      let stages := match signed with
        | .documented m =>
          let consent := m.instrument
          let key := consent.matches (.willClause c.key) d.survivor requiredSource
          [emit "persoenliche-zustimmung-durch-den-anderen-ehegatten" subject
             "Die konkret bezeichnete Zustimmung stammt in dem gesetzlich geforderten Umfang persönlich vom anderen Ehegatten."
             [personalSource,requiredSource] (.all [key,consent.personallyDeclared personalSource]) (some consent.statement.atTime),
           emit "konkrete-zustimmung-notariell-beurkundet" subject
             "Die Zustimmungserklärung zu dieser Klausel ist notariell beurkundet."
             [notarizedSource] (.all [key,consent.isNotarized notarizedSource]) (some consent.statement.atTime),
           emit "konkret-wirksame-zustimmung-unwiderruflich" subject
             "Die zur konkreten Klausel erteilte wirksame Zustimmung ist unwiderruflich."
             [irrevocableSource] (m.irrevocable c ctx) consent.receivedOrOtherwiseEffective.time,
           emit "spaeterer-widerruf-dieser-zustimmung-bleibt-ohne-erfolg" subject
             "Der nach der wirksamen Zustimmung nachgewiesene Widerrufsversuch hebt diese Zustimmung nicht auf."
             [irrevocableSource] (possibleRetraction.elim (gap irrevocableSource "Ein konkreter späterer Widerrufsversuch ist geprüft")
               (m.laterWithdrawalIneffective c ctx)) (possibleRetraction.map (·.attempted.atTime))]
        | _ => []
      [emit "einzelklausel-bedarf-zustimmung-des-anderen-ehegatten" subject
        "Für die Wirksamkeit der konkret eingeordneten Einzelverfügung ist die Zustimmung des anderen Ehegatten erforderlich."
        [requiredSource] (c.covered d requiredSource) basicTime] ++ stages
    | _ => []
  jointly ++ [emit "besondere-voraussetzungen-fuer-die-klausel-geprueft" subject
    "Die besonderen Voraussetzungen zur Form und Beteiligung des anderen Ehegatten für genau diese Klausel sind belegt."
    [requiredSource,jointSource] ready (match r with
      | .joint document => document.completion
      | .individual (.documented m) => m.instrument.receivedOrOtherwiseEffective.time.map (max c.will.execution.atTime)
      | _ => none)]

def IndividualConsent.lifeRules (r : IndividualConsent) (c : IndividualClause) (ctx : ConsentContext)
    (attempt : AttemptedWithdrawal) : List (Branch String) :=
  let subject := c.will.document ++ " / " ++ c.will.clause ++ " / " ++ c.subject
  [emit "einzelverfuegung-erfordert-die-zustimmung-auch-als-lebzeitige-prueffrage" subject
     "Die genau bezeichnete Einzelverfügung fällt unter das Erfordernis der Zustimmung des anderen Ehegatten."
     [requiredSource] (c.coveredAt ctx requiredSource) (some ctx.reviewedAt),
   emit "konkret-wirksame-zustimmung-unwiderruflich" subject
     "Die für diese Klausel wirksam erklärte Zustimmung ist bereits zum beurteilten Zeitpunkt unwiderruflich."
     [irrevocableSource] (r.irrevocable c ctx) r.instrument.receivedOrOtherwiseEffective.time,
   emit "spaeterer-widerruf-dieser-zustimmung-bleibt-ohne-erfolg" subject
     "Der spätere Versuch, die im konkreten Umfang wirksame Zustimmung zu widerrufen, bleibt ohne Erfolg."
     [irrevocableSource] (r.laterWithdrawalIneffective c ctx attempt) (some attempt.attempted.atTime)]

end GermanLegalLean.BGB.ContinuedCommunityTestamentaryConsent
