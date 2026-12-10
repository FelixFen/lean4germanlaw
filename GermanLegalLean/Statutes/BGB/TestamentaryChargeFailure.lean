import GermanLegalLean.Statutes.BGB.TestamentaryChargeRules

namespace GermanLegalLean.BGB.TestamentaryChargeFailure

open InheritanceAcceptance (Observed)
open TestamentaryLegacyAllocation (Scope ScopeKey)
open TestamentaryChargeExecution (Charge Duty Applicant)
open TestamentaryChargeRules (PossibilityAtOpening)

abbrev failsWithChargeSource := "bgb.2195.1.gift-fails-with-charge-only-if-testator-would-withhold-gift"
abbrev impossibilitySource := "bgb.2196.1.1.restitution-after-attributable-impossibility"
abbrev claimantSource := "bgb.2196.1.1.claimant-directly-benefits-from-original-bearers-vacancy"
abbrev extentSource := "bgb.2196.1.1.restitution-limited-to-gift-part-needed-for-charge"
abbrev failedEnforcementSource := "bgb.2196.2.1.same-restitution-after-unsuccessful-coercion-for-personal-performance"

private def fact (label : String) (value : Evidence) (refs : List String) : Guard := .fact label value refs
private def gap (label : String) (refs : List String) : Guard := fact label .unknown refs
private def contested (label : String) (refs : List String) : Guard := fact label .disputed refs

private def emit (id subject outcome : String) (refs : List String) (g : Guard)
    (time : Option Tick := none) : Branch String :=
  ⟨id, refs, subject, outcome, g, if g.established then time else none⟩

structure LinkedGift where
  charge : Charge
  gift : Scope
  beneficiary : String
  giftMadeSubjectToThisCharge : Evidence := .unknown
  otherRequirementsOfGiftSatisfied : Evidence := .unknown
  deriving Repr

def LinkedGift.bound (l : LinkedGift) (refs : List String) : Guard :=
  let c := l.charge.scope
  let v := l.gift
  .all [l.charge.identified refs, v.guard refs,
    .check "Zuwendung und Auflage gehören zum selben Erbfall, Testament und Fallstand"
      (c.key.caseId == v.key.caseId && c.key.estate == v.key.estate &&
        c.key.testator == v.key.testator && c.key.will == v.key.will &&
        c.key.fall == v.key.fall && c.asOf == v.asOf),
    .check "Die mit der Auflage bedachte Person ist bezeichnet" !l.beneficiary.isEmpty,
    fact "Der Erblasser hat gerade dieser Person die konkrete Zuwendung unter der bezeichneten Auflage gemacht"
      l.giftMadeSubjectToThisCharge refs]

structure ChargeStatus where
  key : ScopeKey
  examinedAt : Tick
  invalidInThisScope : Evidence := .unknown
  deriving Repr

inductive Invalidity where
  | reviewed (proof : ChargeStatus)
  | impossibilityOrProhibition (facts : PossibilityAtOpening)
  | unknown | disputed
  deriving Repr

def Invalidity.known (i : Invalidity) (c : Charge) : Guard :=
  let refs := [failsWithChargeSource]
  match i with
  | .reviewed review =>
    if review.key != c.scope.key || review.examinedAt != c.scope.asOf then
      gap "Der Unwirksamkeitsbefund betrifft genau diese Auflage im untersuchten Fallstand" refs
    else fact "Die Auflage ist im konkret geprüften Umfang unwirksam" review.invalidInThisScope refs
  | .impossibilityOrProhibition proof =>
    if proof.charge.scope.key != c.scope.key || proof.charge.scope.asOf != c.scope.asOf then
      gap "Unmöglichkeit oder gesetzliches Verbot betrifft genau diese Auflage im untersuchten Fallstand" refs
    else .all [proof.bound, .deny proof.validUnderRule]
  | .unknown => gap "Rechtliche Unwirksamkeit der konkret bezeichneten Auflage" refs
  | .disputed => contested "Die Wirksamkeit der konkret bezeichneten Auflage ist streitig" refs

inductive Intent where
  | wouldGive | wouldWithhold | doubtAfterCompleteReview | unknown | disputed
  deriving Repr

structure GiftEffect where
  linked : LinkedGift
  invalidity : Invalidity := .unknown
  intent : Intent := .unknown
  deriving Repr

def GiftEffect.wouldWithhold (f : GiftEffect) : Guard :=
  let refs := [failsWithChargeSource]
  match f.intent with
  | .wouldWithhold => fact "Nach der Auslegung hätte der Erblasser die Zuwendung ohne die Auflage nicht gemacht" .yes refs
  | .wouldGive => fact "Der Wille, die Zuwendung an die Auflage zu binden, wird durch die Auslegung widerlegt" .no refs
  | .doubtAfterCompleteReview => fact "Nach vollständiger Auslegung besteht keine hinreichende Grundlage für den Willen, die Zuwendung ohne die Auflage zu versagen" .no refs
  | .unknown => gap "Erblasserwille zur Zuwendung ohne Auflage ist hinreichend geprüft" refs
  | .disputed => contested "Der Erblasserwille zur Bindung der Zuwendung an die Auflage ist streitig" refs

def GiftEffect.basis (f : GiftEffect) : Guard :=
  .all [f.linked.bound [failsWithChargeSource], f.invalidity.known f.linked.charge]

def GiftEffect.giftAlsoInvalid (f : GiftEffect) : Guard := .all [f.basis, f.wouldWithhold]

def GiftEffect.giftEffectiveDespiteInvalidCharge (f : GiftEffect) : Guard := .all [f.basis, .deny f.wouldWithhold,
  fact "Die Zuwendung erfüllt die übrigen Wirksamkeitsvoraussetzungen"
    f.linked.otherRequirementsOfGiftSatisfied [failsWithChargeSource]]

def GiftEffect.findings (f : GiftEffect) : List (Branch String) :=
  let subject := f.linked.gift.subject ++ " · " ++ f.linked.beneficiary
  [emit "2195-invalid-charge-also-invalidates-dependent-gift" subject
      "Die Unwirksamkeit der Auflage erfasst die Zuwendung. Ohne diese Auflage hätte der Erblasser sie nach anzunehmendem Willen nicht gemacht."
      [failsWithChargeSource] f.giftAlsoInvalid (some f.linked.gift.key.fall),
   emit "2195-independent-gift-effective-despite-invalid-charge" subject
      "Die unwirksame Auflage erfasst die Zuwendung nach der abgeschlossenen Auslegung nicht. Die sonstigen Wirksamkeitsvoraussetzungen der Zuwendung sind erfüllt."
      [failsWithChargeSource] f.giftEffectiveDespiteInvalidCharge (some f.linked.gift.key.fall)]

structure Receipt where
  gift : ScopeKey
  charge : ScopeKey
  person : String
  delivered : Observed := {}
  thisGiftReceivedWithThisCharge : Evidence := .unknown
  deriving Repr

def Receipt.exact (r : Receipt) (l : LinkedGift) (d : Duty) : Guard :=
  let refs := [extentSource]
  .all [.check "Empfang betrifft die belastete Zuwendung, denselben Beschwerten und dieselbe Auflage"
    (r.gift == l.gift.key && r.charge == d.scope.key && r.person == d.bearer && r.person == l.beneficiary),
    r.delivered.byTime "Beschwerter hat die konkret bezeichnete Zuwendung erhalten" d.scope.asOf refs,
    fact "Der festgestellte Empfang ist dieser mit der Auflage belasteten Zuwendung rechtlich zugeordnet"
      r.thisGiftReceivedWithThisCharge refs,
    match r.delivered.time with
    | some received => .check "Der tatsächliche Empfang erfolgte seit dem Erbfall" (d.scope.key.fall ≤ received)
    | none => gap "Zeitpunkt des Empfangs dieser Zuwendung ist festgestellt" refs]

structure PerformanceFailure where
  key : ScopeKey
  bearer : String
  incident : String
  previouslyPossible : Observed := {}
  circumstance : Observed := {}
  becameImpossible : Observed := {}
  executionLegallyImpossibleInThisExtent : Evidence := .unknown
  causalForThisFailure : Evidence := .unknown
  bearerHasToAnswerForThisCircumstance : Evidence := .unknown
  deriving Repr

def PerformanceFailure.attributable (f : PerformanceFailure) (d : Duty) : Guard :=
  let refs := [impossibilitySource]
  .all [d.guard refs,
    .check "Vollziehungshindernis betrifft den Beschwerten derselben Auflage"
      (f.key == d.scope.key && f.bearer == d.bearer && !f.incident.isEmpty),
    f.previouslyPossible.byTime "Die Vollziehung der wirksamen Auflage war zunächst möglich" d.scope.asOf refs,
    f.circumstance.byTime "Der bestimmte ursächliche Umstand ist tatsächlich eingetreten" d.scope.asOf refs,
    f.becameImpossible.byTime "Die konkret geschuldete Vollziehung ist nachträglich unmöglich geworden" d.scope.asOf refs,
    fact "Vollziehung ist im geprüften Umfang rechtlich unmöglich"
      f.executionLegallyImpossibleInThisExtent refs,
    fact "Gerade der bezeichnete Umstand hat dieses Vollziehungshindernis verursacht"
      f.causalForThisFailure refs,
    fact "Der Beschwerte hat diesen Umstand rechtlich zu vertreten"
      f.bearerHasToAnswerForThisCircumstance refs,
    match f.previouslyPossible.time,f.circumstance.time,f.becameImpossible.time with
    | some possible,some cause,some failure =>
      .check "Anfängliche Vollziehbarkeit nach Erbfall und verursachender Umstand liegen vor dem Eintritt der Unmöglichkeit"
        (d.scope.key.fall ≤ possible && possible < failure && cause ≤ failure)
    | _,_,_ => gap "Zeitliche Zuordnung von Möglichkeit, Ursache und Eintritt der Unmöglichkeit" refs]

structure ProvisionalTitle where
  key : ScopeKey
  debtor : String
  judgment : String
  measure : String
  document : String
  enforceableFrom : Observed := {}
  operativeForThisMeasureWhenUsed : Evidence := .unknown
  deriving Repr

def ProvisionalTitle.covers (p : ProvisionalTitle) (d : Duty) (judgment measure : String) (executed : Tick) : Guard :=
  let refs := [failedEnforcementSource]
  if p.key != d.scope.key || p.debtor != d.bearer || p.judgment != judgment || p.measure != measure ||
      p.document.isEmpty then
    gap "Vorläufige Vollstreckbarkeit nach § 704 ZPO ist diesem Urteil und diesem Zwangsmittel gegen den Beschwerten zugeordnet" refs
  else .all [
    p.enforceableFrom.byTime "Die vorläufige Vollstreckbarkeit bestand bei Anwendung des Zwangsmittels" executed refs,
    fact "Die Voraussetzungen der vorläufigen Vollstreckung nach § 704 ZPO waren für diese Maßnahme erfüllt"
      p.operativeForThisMeasureWhenUsed refs]

inductive PreFinalEnforcement where
  | provisional (title : ProvisionalTitle)
  | unavailable
  | unknown | disputed
  deriving Repr

def PreFinalEnforcement.allows (b : PreFinalEnforcement) (d : Duty) (judgment measure : String) (executed : Tick) : Guard :=
  let refs := [failedEnforcementSource]
  match b with
  | .provisional title => title.covers d judgment measure executed
  | .unavailable => fact "Dasselbe Urteil war bei der früheren Maßnahme vollstreckbar" .no refs
  | .unknown => gap "Vorläufige Vollstreckbarkeit desselben Urteils bei dieser Maßnahme nach § 704 ZPO" refs
  | .disputed => contested "Vorläufige Vollstreckbarkeit desselben Urteils für diese Maßnahme ist streitig" refs

structure CoerciveMeasure where
  key : ScopeKey
  debtor : String
  judgment : String
  id : String
  executed : Observed := {}
  permittedForThisPersonalDuty : Evidence := .unknown
  remainedUnsuccessful : Evidence := .unknown
  preFinalBasis : PreFinalEnforcement := .unknown
  deriving Repr

def CoerciveMeasure.failed (m : CoerciveMeasure) (d : Duty) (judgment : String) (finalAt : Tick) : Guard :=
  let refs := [failedEnforcementSource]
  .all [.check "Zwangsmittel, Urteil, auflagenbezogene Pflicht und Schuldner sind identifiziert"
      (m.key == d.scope.key && m.debtor == d.bearer && m.judgment == judgment && !m.id.isEmpty),
    m.executed.byTime "Zulässiges Zwangsmittel wurde gegen den Beschwerten angewendet" d.scope.asOf refs,
    fact "Gerade dieses Zwangsmittel ist für die persönliche Vollziehung nach den einschlägigen Regeln, insbesondere § 888 ZPO, zulässig"
      m.permittedForThisPersonalDuty refs,
    fact "Anwendung des Zwangsmittels hat die geschuldete Vollziehung nicht herbeigeführt" m.remainedUnsuccessful refs,
    match m.executed.time with
    | some executed => .all [
      .check "Dieses Zwangsmittel gehört zur Vollstreckung nach dem Erbfall" (d.scope.key.fall ≤ executed),
      if finalAt ≤ executed then .check "Dieses Zwangsmittel wurde seit Rechtskraft angewendet" true
      else m.preFinalBasis.allows d judgment m.id executed]
    | none => gap "Zeitpunkt des Zwangsmittels und Vollstreckbarkeit desselben Urteils" refs]

structure FailedEnforcement where
  key : ScopeKey
  debtor : String
  judgment : String
  final : Observed := {}
  finalJudgmentRequiresExecutingThatCharge : Evidence := .unknown
  thirdPartyCannotPerform : Evidence := .unknown
  measures : List CoerciveMeasure := []
  allPermittedMeansHaveBeenApplied : Evidence := .unknown
  deriving Repr

def FailedEnforcement.hasDocumentedMeasures (f : FailedEnforcement) : Guard :=
  let refs := [failedEnforcementSource]
  match f.measures with
  | [] =>
    match f.allPermittedMeansHaveBeenApplied with
    | .yes | .no => fact "Der abschließend geprüfte Vorgang weist ein tatsächlich angewendetes Zwangsmittel aus" .no refs
    | .unknown => gap "Anwendung zulässiger Zwangsmittel und Vollständigkeit der Vollstreckungsakte" refs
    | .disputed => contested "Anwendung von Zwangsmitteln und Vollständigkeit der Vollstreckungsakte sind streitig" refs
  | _ =>
    let ids := f.measures.map (·.id)
    .check "Die dokumentierten Zwangsmittel sind eindeutig unterscheidbar" (ids.eraseDups.length == ids.length)

def FailedEnforcement.applies (f : FailedEnforcement) (d : Duty) : Guard :=
  let refs := [failedEnforcementSource]
  .all [d.guard refs,.check "Rechtskräftiges Vollziehungsurteil betrifft diese Auflage und diesen Beschwerten"
      (f.key == d.scope.key && f.debtor == d.bearer && !f.judgment.isEmpty),
    f.final.byTime "Das Urteil über die Vollziehung der konkreten Auflage ist rechtskräftig" d.scope.asOf refs,
    fact "Der Beschwerte wurde durch dieses Urteil persönlich zur bezeichneten Vollziehung verurteilt"
      f.finalJudgmentRequiresExecutingThatCharge refs,
    fact "Die konkrete Auflage kann nicht durch einen Dritten vollzogen werden" f.thirdPartyCannotPerform refs,
    fact "Alle für die Vollziehung zulässigen Zwangsmittel sind gegen den Beschwerten angewendet worden"
      f.allPermittedMeansHaveBeenApplied refs,
    f.hasDocumentedMeasures,
    match f.final.time with
    | some finalAt => .all [.check "Die Rechtskraft liegt nach dem Erbfall" (d.scope.key.fall ≤ finalAt),
        .all (f.measures.map (·.failed d f.judgment finalAt))]
    | none => gap "Zeitpunkt der Rechtskraft dieser Verurteilung" refs]

structure Extent where
  gift : ScopeKey
  charge : ScopeKey
  valueOfOriginalGift : Nat
  amountNeededForTheUnfulfilledDuty : Nat
  unit : String
  allocationLegallyAssessed : Evidence := .unknown
  deriving Repr

def Extent.bound (e : Extent) (l : LinkedGift) (d : Duty) : Guard :=
  let refs := [extentSource]
  .all [.check "Bedarf der gescheiterten Vollziehung und dafür bestimmte Zuwendung sind derselben Sache zugeordnet"
      (e.gift == l.gift.key && e.charge == d.scope.key && !e.unit.isEmpty),
    fact "Der bezifferte Teil der Zuwendung hätte im geprüften Umfang zur unterbliebenen Vollziehung verwendet werden müssen"
      e.allocationLegallyAssessed refs,
    .check "Der zugeordnete benötigte Teil ist positiv und übersteigt die Zuwendung nicht"
      (0 < e.amountNeededForTheUnfulfilledDuty && e.amountNeededForTheUnfulfilledDuty ≤ e.valueOfOriginalGift)]

structure Restitution where
  linked : LinkedGift
  duty : Duty
  claimant : Applicant
  receipt : Receipt
  extent : Extent
  deriving Repr

def Restitution.basis (r : Restitution) : Guard :=
  let refs := [claimantSource,extentSource]
  .all [r.linked.bound refs,r.duty.guard refs,
    .check "Ausgangszuwendung, Vollziehungsanspruch und der Beschwerte sind rechtlich auf dieselbe Auflage bezogen"
      (r.duty.scope.key == r.linked.charge.scope.key && r.duty.scope.asOf == r.linked.charge.scope.asOf),
    r.claimant.directBenefit r.duty r.duty.scope.asOf,
    .check "Die Herausgabe wird von einer vom Empfänger der Zuwendung verschiedenen Person beansprucht"
      (r.claimant.person != r.receipt.person),
    r.receipt.exact r.linked r.duty,r.extent.bound r.linked r.duty]

def Restitution.afterImpossibility (r : Restitution) (f : PerformanceFailure) : Guard :=
  .all [r.basis,f.attributable r.duty]

def Restitution.afterEnforcement (r : Restitution) (f : FailedEnforcement) : Guard :=
  .all [r.basis,f.applies r.duty]

def Restitution.findings (r : Restitution) (impossible : PerformanceFailure) (enforcement : FailedEnforcement) :
    List (Branch String) :=
  let affected := r.extent.amountNeededForTheUnfulfilledDuty
  let unit := r.extent.unit
  let subject := r.claimant.person ++ " · " ++ r.linked.gift.subject
  let description := s!"Die unmittelbar begünstigte Person kann Herausgabe nach Bereicherungsrecht für den Teil der Zuwendung verlangen, der zur Auflagenvollziehung bestimmt war ({affected} {unit})."
  [emit "2196-attributable-impossibility-allows-limited-restitution" subject description
      [impossibilitySource,claimantSource,extentSource] (r.afterImpossibility impossible) (some r.duty.scope.asOf),
   emit "2196-failed-coercion-allows-limited-restitution" subject description
      [failedEnforcementSource,claimantSource,extentSource] (r.afterEnforcement enforcement) (some r.duty.scope.asOf)]

namespace Examples

open TestamentaryChargeExecution.Examples (charge duty)

private def linked (id : String) : LinkedGift :=
  let c := charge id
  let s := c.scope
  let testament := {s.gift with clause := "Zuwendung Z71"}
  ⟨c,⟨testament,"Geldzuwendung","Klausel Z71",.yes⟩,"Solveig",.yes,.yes⟩

private def failedCharge (id : String) (intent : Intent) : GiftEffect :=
  let l := linked id
  ⟨l,.reviewed ⟨l.charge.scope.key,l.charge.scope.asOf,.yes⟩,intent⟩

private def restitution (id : String) : Restitution :=
  let gift := linked id
  let d := duty id
  let applicant : Applicant := ⟨d.scope.key,"Karo",d.scope.asOf,.directBeneficiaryOfVacancy d.firstBearer .yes⟩
  ⟨gift,d,applicant,⟨gift.gift.key,d.scope.key,d.bearer,Observed.at 28,.yes⟩,
    ⟨gift.gift.key,d.scope.key,980000,310000,"Eurocent",.yes⟩⟩

private def failure (r : Restitution) : PerformanceFailure :=
  let d := r.duty
  ⟨d.scope.key,d.bearer,"Vernichtung des zur Vollziehung bestimmten Einzelstücks",
    Observed.at 29,Observed.at 45,Observed.at 45,.yes,.yes,.yes⟩

private def coercive (r : Restitution) (id : String) (atTime : Tick) : CoerciveMeasure :=
  ⟨r.duty.scope.key,r.duty.bearer,"Urteil R41",id,Observed.at atTime,.yes,.yes,.unknown⟩

private def provisionalTitle (m : CoerciveMeasure) : ProvisionalTitle :=
  ⟨m.key,m.debtor,m.judgment,m.id,"Urteil R41 mit Entscheidung zur vorläufigen Vollstreckbarkeit",Observed.at 41,.yes⟩

private def enforcement (r : Restitution) : FailedEnforcement :=
  ⟨r.duty.scope.key,r.duty.bearer,"Urteil R41",Observed.at 47,.yes,.yes,
    [coercive r "Zwangsgeldbeschluss 1" 52,coercive r "Zwangsgeldbeschluss 2" 59],.yes⟩

private def undecided (g : Guard) : Bool := !g.established && !g.established false

set_option maxHeartbeats 3700000
set_option maxRecDepth 8192

theorem only_the_gift_linked_to_the_invalid_charge_follows_the_testators_counterfactual_intent :
    let dependent := failedCharge "1" .wouldWithhold
    let unaffected := failedCharge "1" .wouldGive
    let unanswered := failedCharge "1" .unknown
    let evaluatedDoubt := failedCharge "1" .doubtAfterCompleteReview
    let actual := {dependent with invalidity := .reviewed ⟨dependent.linked.charge.scope.key,90,.no⟩}
    let foreign := {dependent with invalidity := .reviewed ⟨(charge "fremd").scope.key,90,.yes⟩}
    dependent.giftAlsoInvalid.established &&
    unaffected.giftAlsoInvalid.established false &&
    unaffected.giftEffectiveDespiteInvalidCharge.established &&
    evaluatedDoubt.giftEffectiveDespiteInvalidCharge.established &&
    undecided unanswered.giftAlsoInvalid &&
    actual.giftAlsoInvalid.established false &&
    undecided foreign.giftAlsoInvalid := by decide

theorem impossibility_must_be_later_and_attributable_and_the_claim_is_limited :
    let r := restitution "2"
    let f := failure r
    let byCircumstance := {f with bearerHasToAnswerForThisCircumstance := .no}
    let veryEarly := {f with becameImpossible := Observed.at 26}
    let noReceipt := {r with receipt := {r.receipt with delivered := .absent}}
    let tooLarge := {r with extent := {r.extent with amountNeededForTheUnfulfilledDuty := 980001}}
    (r.afterImpossibility f).established &&
    (r.afterImpossibility byCircumstance).established false &&
    (r.afterImpossibility veryEarly).established false &&
    (noReceipt.afterImpossibility f).established false &&
    (tooLarge.afterImpossibility f).established false &&
    (r.afterImpossibility {f with causalForThisFailure := .no}).established false := by decide

theorem claimant_standing_follows_immediate_benefit_from_vacancy_of_the_first_bearer :
    let r := restitution "3"
    let d := {r.duty with firstBearer := "Erstbeschwerte Alva"}
    let rightful := {r with duty := d, claimant := {r.claimant with
      role := .directBeneficiaryOfVacancy d.firstBearer .yes}}
    let wrong := {r with duty := d}
    let self := {rightful with claimant := {rightful.claimant with person := rightful.receipt.person}}
    (rightful.afterImpossibility (failure rightful)).established &&
    (wrong.afterImpossibility (failure wrong)).established false &&
    (self.afterImpossibility (failure self)).established false &&
    (self.afterEnforcement (enforcement self)).established false &&
    ({r with claimant := {r.claimant with role := .heir .yes}}.afterImpossibility (failure r)).established false :=
  by decide

theorem failed_compulsion_on_a_final_personal_duty_is_a_separate_route :
    let r := restitution "4"
    let f := enforcement r
    let oneWorks := {f with measures := [coercive r "M1" 53,{coercive r "M2" 57 with remainedUnsuccessful := .no}]}
    let earlier := coercive r "M1" 45
    let tooSoon := {f with measures := [{earlier with preFinalBasis := .unavailable}]}
    (r.afterEnforcement f).established &&
    (r.afterEnforcement oneWorks).established false &&
    (r.afterEnforcement tooSoon).established false &&
    (r.afterEnforcement {f with thirdPartyCannotPerform := .no}).established false &&
    (r.afterEnforcement {f with measures := []}).established false &&
    undecided (r.afterEnforcement {f with measures := [],allPermittedMeansHaveBeenApplied := .unknown}) &&
    undecided (r.afterEnforcement {f with final := {}}) &&
    undecided (r.afterEnforcement {f with allPermittedMeansHaveBeenApplied := .unknown}) := by decide

theorem earlier_lawful_coercion_for_the_same_judgment_can_count_once_it_is_final :
    let r := restitution "5"
    let f := enforcement r
    let m := coercive r "Zwangsgeld Z1" 44
    let title := provisionalTitle m
    let provisional := {m with preFinalBasis := .provisional title}
    let wrongTitle := {m with preFinalBasis := .provisional {title with judgment := "anderes Urteil"}}
    let wrongMeasure := {m with preFinalBasis := .provisional {title with measure := "andere Maßnahme"}}
    let laterAuthority := {m with preFinalBasis := .provisional {title with enforceableFrom := Observed.at 46}}
    let withoutFinality := {f with final := .absent,measures := [provisional]}
    (r.afterEnforcement {f with measures := [provisional]}).established &&
    (r.afterEnforcement withoutFinality).established false &&
    (r.afterEnforcement {f with measures := [laterAuthority]}).established false &&
    undecided (r.afterEnforcement {f with measures := [m]}) &&
    undecided (r.afterEnforcement {f with measures := [wrongTitle]}) &&
    undecided (r.afterEnforcement {f with measures := [wrongMeasure]}) := by decide

private def showCase (l : LinkedGift) (description : String) (branches : List (Branch String)) : PackageCase :=
  ({l.gift.gift.will.review with description} : TestamentaryDesignations.Evaluation).toCase branches
    ["Die Verknüpfung der Auflage mit genau dieser Zuwendung sowie Wille und Verfahrensbefunde sind als Fallprämissen erfasst.",
     "Die für die Vollziehung gebundene Quote der erhaltenen Zuwendung bezeichnet den möglichen Herausgabeumfang. Die Rechtsfolgen der Bereicherung im Einzelfall sind gesondert zu bestimmen."]

private def returnCase (r : Restitution) (description : String) (f : PerformanceFailure) (e : FailedEnforcement) :
    PackageCase := showCase r.linked description (r.findings f e)

def cases : List PackageCase := [
  (let f := failedCharge "A2195-zuwendung-abhaengig-von-unwirksamer-auflage" .wouldWithhold
   showCase f.linked "Die Auflage ist unwirksam. Der Erblasser hätte die bezeichnete Zuwendung ohne die Auflage nicht gemacht." f.findings),
  (let f := failedCharge "A2195-zuwendung-auch-ohne-auflage-gewollt" .wouldGive
   showCase f.linked "Die Auflage ist unwirksam. Der Erblasser wollte die konkret geprüfte Zuwendung auch ohne sie." f.findings),
  (let f := failedCharge "A2195-wille-bei-unwirksamer-auflage-offen" .unknown
   showCase f.linked "Die Auflage ist unwirksam. Was der Erblasser ohne sie angeordnet hätte, bleibt offen." f.findings),
  (let f := failedCharge "A2195-zweifel-nach-abgeschlossener-auslegung" .doubtAfterCompleteReview
   showCase f.linked "Bei abgeschlossener Auslegung fehlt ein tragfähiger Befund dafür, dass der Erblasser die Zuwendung ohne die Auflage versagt hätte." f.findings),
  (let r := restitution "A2196-zurechenbare-unmoeglichkeit-beschraenkte-herausgabe"
   returnCase r "Die Vollziehung wird wegen eines vom Beschwerten zu vertretenden Umstands unmöglich. Ein bestimmter Teil der erhaltenen Zuwendung war dazu einzusetzen."
     (failure r) {enforcement r with final := .absent}),
  (let r := restitution "A2196-unmoeglichkeit-ohne-vertretenmuessen"
   returnCase r "Die später unmögliche Vollziehung beruht auf einem Umstand, den der Beschwerte nicht zu vertreten hat."
     {failure r with bearerHasToAnswerForThisCircumstance := .no} {enforcement r with final := .absent}),
  (let r := restitution "A2196-kein-unmittelbarer-vorteil-beim-wegfall"
   let wrong := {r with claimant := {r.claimant with role := .heir .yes}}
   returnCase wrong "Die verlangende Person ist Erbin. Ein unmittelbarer Vorteil beim Wegfall des zuerst Beschwerten ist für diese Person ausgeschlossen."
     (failure r) {enforcement r with final := .absent}),
  (let r := restitution "A2196-empfaenger-verlangt-von-sich-selbst"
   let prior := "Ursprünglich Beschwerte"
   let self := {r with duty := {r.duty with firstBearer := prior}, claimant := {r.claimant with
     person := r.receipt.person, role := .directBeneficiaryOfVacancy prior .yes}}
   returnCase self "Der geprüfte Nachrücker verlangt die Herausgabe der Zuwendung, deren Empfänger er selbst ist."
     (failure self) (enforcement self)),
  (let r := restitution "A2196-persoenliche-vollziehung-zwangsmittel-erfolglos"
   returnCase r "Die persönliche Vollziehung ist rechtskräftig ausgeurteilt. Die zulässigen Zwangsmittel sind gegen den Beschwerten erfolglos angewendet."
     {failure r with becameImpossible := .absent} (enforcement r)),
  (let r := restitution "A2196-ersatzvornahme-durch-dritten-moeglich"
   returnCase r "Das Vollziehungsurteil ist rechtskräftig. Die Auflage kann jedoch durch einen Dritten vollzogen werden."
     {failure r with becameImpossible := .absent} {enforcement r with thirdPartyCannotPerform := .no}),
  (let r := restitution "A2196-zwangsverlauf-nicht-vollstaendig-geprueft"
   returnCase r "Das Vollziehungsurteil und ein erfolgloses Zwangsmittel sind belegt. Ob alle zulässigen Mittel ausgeschöpft sind, steht noch nicht fest."
     {failure r with becameImpossible := .absent} {enforcement r with allPermittedMeansHaveBeenApplied := .unknown}),
  (let r := restitution "A2196-fehlende-vollstreckungsakte"
   returnCase r "Das Urteil ist rechtskräftig. Als Beleg für angewandte Zwangsmittel fehlen die Akten der Vollstreckung."
     {failure r with becameImpossible := .absent} {enforcement r with measures := [],allPermittedMeansHaveBeenApplied := .unknown}),
  (let r := restitution "A2196-zulaessiges-zwangsmittel-vor-rechtskraft"
   let m := coercive r "Zwangsgeld Z1" 44
   let measures := [{m with preFinalBasis := .provisional (provisionalTitle m)}]
   returnCase r "Ein zulässiges Zwangsmittel aus dem damals vorläufig vollstreckbaren Urteil bleibt erfolglos. Das Urteil ist inzwischen rechtskräftig."
     {failure r with becameImpossible := .absent} {enforcement r with measures})]

end Examples

def package : Package :=
  ⟨"testamentary-charge-failure", "Unwirksame Auflage und Herausgabe bei ausgebliebener Vollziehung (§§ 2195–2196 BGB)", Examples.cases⟩

end GermanLegalLean.BGB.TestamentaryChargeFailure
