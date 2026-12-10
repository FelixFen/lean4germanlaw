import GermanLegalLean.Statutes.BGB.LoanBrokerageInformation
import GermanLegalLean.Statutes.BGB.ConsumerCreditAdvisoryServices

namespace GermanLegalLean.BGB.LoanBrokerageAdvice

open LoanBrokerageScope
open LoanBrokerageInformation (Delivery)
open AvoidanceGrounds (Moment Observation)
open ConsumerCreditAdvisoryServices (AdvisoryCase AdvisoryService CustomerReview)

abbrev advisorySource := "bgb.655a.3.1.corresponding-advice-duties"
abbrev marketSource := "bgb.655a.3.2.sufficient-number-of-mortgages-available-on-market"
abbrev tiedSource := "bgb.655a.3.3.limited-lender-portfolio-exception"

structure Advice where
  ref : Reference
  id : String
  scopeId : String
  offer : Event
  actualAdvice : Event
  advisoryContract : Event
  individuallyRecommendedFinancing : Evidence := .unknown
  deriving Repr

def Advice.scope (a : Advice) (c : Case) : Guard :=
  if a.ref != c.ref then gap advisorySource "Beratung betrifft genau die Finanzierung des bezeichneten Vermittlungsvertrags"
  else .all [c.applies,c.protectedFunding Funding.rule511,
    .check "Beratung und Beratungssachverhalt sind bestimmt" (!a.id.isEmpty && !a.scopeId.isEmpty),
    a.offer.seen c.chronology.asOf advisorySource "Vermittler hat individuelle Beratungsleistungen angeboten",
    Event.consistent [a.offer,a.actualAdvice,a.advisoryContract] advisorySource,
    fact advisorySource "Beratung umfasst individuelle Empfehlungen für diese konkrete Finanzierung"
      a.individuallyRecommendedFinancing]

def Advice.evaluationCase (a : Advice) (c : Case) : AdvisoryCase :=
  let funding := match c.personallyProtected with | .startUp .. => c.funding.inConsumerRole | _ => c.funding
  let credit : ConsumerCreditAdvisoryServices.ContractBasis := match funding with
    | .loan f => .loan f
    | .assistance f => .financing f
  ⟨credit,a.scopeId,c.chronology.subjectSinceLegallyAssigned⟩

def Advice.actualService (a : Advice) : AdvisoryService :=
  ⟨a.ref.loan,a.scopeId,a.id,a.individuallyRecommendedFinancing,a.actualAdvice.observed,a.advisoryContract.observed,a.advisoryContract.name⟩

inductive Mandate where
  | independent (bindingExceptionExcluded : Evidence)
  | actsFor (lenders : List String) (inNameOfOnlyNamedLenders : Evidence)
      (unrestrictedResponsibility : Evidence) (unconditionalResponsibility : Evidence)
      (limitedNumberWithoutMarketMajority : Evidence)
  | unknown | disputed
  deriving Repr

def Mandate.exception (m : Mandate) : Guard :=
  match m with
  | .independent verified =>
    if verified == .yes then fact tiedSource "Ein oder wenige Darlehensgeber sind ausschließlich und vollständig verantwortlich" .no
    else fact tiedSource "Ob die gesetzlichen Voraussetzungen einer Bindung vorliegen, ist bestimmt"
      (if verified == .disputed then .disputed else .unknown)
  | .actsFor lenders represents unrestricted unconditional restricted =>
    .all [
      .check "Die verantwortlichen Darlehensgeber sind eigenständig und eindeutig identifiziert"
        (!lenders.isEmpty && lenders.Nodup && lenders.all (fun lender => !lender.isEmpty)),
      fact tiedSource "Vermittler handelt ausschließlich im Namen der bezeichneten Darlehensgeber" represents,
      fact tiedSource "Verantwortung der bezeichneten Darlehensgeber ist unbeschränkt" unconditional,
      fact tiedSource "Verantwortung der bezeichneten Darlehensgeber ist vorbehaltlos" unrestricted,
      if lenders.length == 1 then .top
      else fact tiedSource "Die begrenzte Gruppe hat keine Mehrheit am maßgeblichen Markt" restricted]
  | .unknown => gap tiedSource "Bindung an einen oder mehrere begrenzt verantwortliche Darlehensgeber"
  | .disputed => fact tiedSource "Bindung und Verantwortung der Darlehensgeber sind streitig" .disputed

def Advice.marketRequired (a : Advice) (c : Case) (m : Mandate) : Guard :=
  .all [a.scope c,c.immovable,.deny m.exception]

def Advice.boundProductRange (a : Advice) (c : Case) (m : Mandate) : Guard :=
  .all [a.scope c,c.immovable,m.exception]

structure CandidateLoan where
  id : String
  lender : String
  existsAndIsAvailableForAssessment : Evidence := .unknown
  deriving Repr

structure ProductInspection where
  ref : Reference
  forAdvice : String
  reviewedAt : Event
  personalReview : CustomerReview
  considered : List CandidateLoan
  suitableNumberInRequiredRange : Evidence := .unknown
  screenedAgainstObservedCurrentCustomerInformation : Evidence := .unknown
  usedRealisticLifetimeRiskScenarios : Evidence := .unknown
  completedBeforeAdviceAtSharedMarker : Evidence := .unknown
  deriving Repr

def ProductInspection.recorded (p : ProductInspection) (a : Advice) (c : Case) : Guard := .all [
  a.scope c,
  .check "Produktprüfung erfasst diese Vermittlung und die beauftragte Beratungsleistung"
    (p.ref == c.ref && p.forAdvice == a.id),
  p.personalReview.completed (a.evaluationCase c) a.actualService,
  p.reviewedAt.seen c.chronology.asOf advisorySource "Tatsächlich ausgeführte Eignungsprüfung der Kredite",
  Event.consistent [p.reviewedAt,a.actualAdvice] advisorySource,
  fact advisorySource "Aktueller nachgewiesener Bedarf und Kundendaten wurden für diese Auswahl verwendet"
    p.screenedAgainstObservedCurrentCustomerInformation,
  fact advisorySource "Prüfung verwendet realistische Risikoannahmen für die konkrete Laufzeit"
    p.usedRealisticLifetimeRiskScenarios,
  match p.reviewedAt.observed.when?,p.personalReview.gathered.when? with
  | some reviewed,some personal => .check "Eigentliche Produktprüfung nutzt bereits vorliegende Kundenangaben" (personal.noLaterThan reviewed)
  | _,_ => gap advisorySource "Reihenfolge von Bedarfsermittlung und Produktprüfung",
  match a.actualAdvice.observed with
  | .absent => .top
  | _ => p.reviewedAt.before a.actualAdvice advisorySource "Produktprüfung lag vor der tatsächlichen Beratung vor"
      p.completedBeforeAdviceAtSharedMarker,
  .check "Die betrachteten Darlehensverträge sind einzeln identifiziert"
    (!p.considered.isEmpty && (p.considered.map (·.id)).Nodup &&
      p.considered.all (fun loan => !loan.id.isEmpty && !loan.lender.isEmpty)),
  .all (p.considered.map (fun loan =>
    fact advisorySource ("Konkretes Produkt ist zur Beratung verfügbar, " ++ loan.id) loan.existsAndIsAvailableForAssessment)),
  fact advisorySource "Zahl der betrachteten geeigneten Darlehensverträge war im rechtlich benötigten Bereich ausreichend"
    p.suitableNumberInRequiredRange]

def ProductInspection.marketReviewed (p : ProductInspection) (a : Advice) (c : Case) (m : Mandate) : Guard :=
  .all [a.marketRequired c m,p.recorded a c]

def ProductInspection.limitedRangeReviewed (p : ProductInspection) (a : Advice) (c : Case) (m : Mandate) : Guard :=
  .all [a.boundProductRange c m,p.recorded a c,
    match m with
    | .actsFor lenders .. =>
      .check "In der konkret als ausreichend festgestellten Auswahl ist die Produktpalette der verantwortlichen Darlehensgeber berücksichtigt"
        (lenders.all (fun lender => p.considered.any (·.lender == lender)))
    | _ => .bottom]

structure PreliminaryDetails where
  communication : Delivery
  topic : String
  disclosedFeeOrCalculationMethod : Evidence := .unknown
  disclosedOwnProductsOrBroaderPortfolio : Evidence := .unknown
  consumerChoseMediaInGeneralCredit : Evidence := .unknown
  deriving Repr

def PreliminaryDetails.beforeAdvice (p : PreliminaryDetails) (a : Advice) (c : Case) : Guard := .all [
  a.scope c,p.communication.bound c advisorySource,
  .check "Mitteilung betrifft dieselbe angebotene Beratung" (p.topic == a.id),
  fact advisorySource "Beratungsentgelt oder bei noch unbekannter Höhe seine Berechnungsmethode ist mitgeteilt"
    p.disclosedFeeOrCalculationMethod,
  fact advisorySource "Produktpalettenbezug des Beratungsmodells ist mitgeteilt" p.disclosedOwnProductsOrBroaderPortfolio,
  .any [c.immovable,.all [c.general,fact advisorySource "Information wurde bei allgemeinem Kredit in der gewählten zulässigen Form übermittelt"
    p.consumerChoseMediaInGeneralCredit]],
  .all ([a.actualAdvice,a.advisoryContract].map fun relevant =>
    match relevant.observed with
    | .absent => .top
    | _ => p.communication.before c relevant advisorySource)]

inductive AdvisoryResult where
  | recommendsSuitable (products : List String) (inConsumersBestInterest : Evidence)
  | advisesNoSuitableProduct (requiredNoticeGiven : Evidence)
  | unknown | disputed
  deriving Repr

structure AdvisoryFollowThrough where
  ref : Reference
  forAdvice : String
  result : AdvisoryResult
  delivered : Delivery
  selectedMediumIsPermitted : Evidence := .unknown
  specificRiskFromFinances : Evidence := .unknown
  specificWarningGiven : Evidence := .unknown
  offerAlreadyInPlaceAtSharedMarker : Evidence := .unknown
  resultPartOfOrAfterAdviceAtSharedMarker : Evidence := .unknown
  deriving Repr

private def noEarlierThan (later earlier : Event) (caption : String) (ifSame : Evidence) : Guard :=
  match later.observed.when?,earlier.observed.when? with
  | some l,some e =>
    if sameMoment l e then fact advisorySource caption ifSame
    else .check caption (e.noLaterThan l)
  | _,_ => gap advisorySource caption

def AdvisoryFollowThrough.complied (r : AdvisoryFollowThrough) (a : Advice) (c : Case) : Guard := .all [
  a.scope c,
  .check "Beratungsergebnis und Risikohinweis gehören zu dieser konkreten Beratungsleistung"
    (r.ref == c.ref && r.forAdvice == a.id),
  a.actualAdvice.seen c.chronology.asOf advisorySource "Die bezeichnete Beratung wurde tatsächlich durchgeführt",
  r.delivered.bound c advisorySource,
  Event.consistent [a.offer,a.actualAdvice,r.delivered.received] advisorySource,
  noEarlierThan a.actualAdvice a.offer "Die ausgeführte Beratung ging aus dem bereits gegebenen Beratungsangebot hervor"
    r.offerAlreadyInPlaceAtSharedMarker,
  noEarlierThan r.delivered.received a.actualAdvice "Die zugeordnete Ergebnismitteilung war Teil der ausgeführten Beratung oder folgte ihr"
    r.resultPartOfOrAfterAdviceAtSharedMarker,
  fact advisorySource "Ergebnis ist in der einschlägigen Form nach § 511 Abs. 3 bereitgestellt" r.selectedMediumIsPermitted,
  match r.result with
  | .recommendsSuitable products inInterest => .all [
    .check "Geeignete Produkte sind einzeln bezeichnet" (!products.isEmpty && products.Nodup && products.all (fun p => !p.isEmpty)),
    fact advisorySource "Die Empfehlung geeigneter Produkte ist im besten Interesse des Verbrauchers" inInterest]
  | .advisesNoSuitableProduct notice => fact advisorySource "Hinweis über fehlende geeignete Produkte ist belegt" notice
  | .unknown => gap advisorySource "Geeignete Empfehlung oder entsprechender Negativhinweis"
  | .disputed => fact advisorySource "Vorliegen der vorgeschriebenen Empfehlung oder des Negativhinweises streitig" .disputed,
  let specific := fact advisorySource "Dieser Kredit führt bei der finanziellen Situation zu einem möglichen spezifischen Risiko"
    r.specificRiskFromFinances
  .any [.deny specific,.all [specific,fact advisorySource "Konkrete gesetzlich erforderliche Warnung erteilt" r.specificWarningGiven]]]

end GermanLegalLean.BGB.LoanBrokerageAdvice
