import GermanLegalLean.Statutes.BGB.ConsumerFinancingAidScope
import GermanLegalLean.Statutes.BGB.ConsumerLoanPrecontractInformation

namespace GermanLegalLean.BGB.ConsumerCreditAdvisoryServices

open AvoidanceGrounds (Moment Observation)
open ConsumerLoanScope (Assessment)
open ConsumerFinancingAidScope (Money)
open ConsumerLoanPrecontractInformation (Medium)

abbrev AdvisoryCommunication := ConsumerLoanPrecontractInformation.Communication
open LoanObligations (LoanRef)

abbrev availabilitySource := "bgb.511.1.1.advisory-service-availability-information"
abbrev detailsSource := "bgb.511.1.2.article-247-advice-details-before-service"
abbrev customerSource := "bgb.511.2.1.collect-necessary-needs-situation-preferences-and-goals"
abbrev evaluationSource := "bgb.511.2.2.evaluate-sufficient-suitable-loans-on-current-information-and-realistic-risk"
abbrev recommendationSource := "bgb.511.3.1.suitable-recommendation-or-no-recommendation-in-best-interest"
abbrev mediaSource := "bgb.511.3.2.mortgage-and-general-loan-recommendation-media"
abbrev warningSource := "bgb.511.4.warn-about-specific-risk-for-this-borrower"

private def fact (s label : String) (e : Evidence) : Guard := .fact label e [s]
private def mark (o : Observation) : Option Tick := o.when?.bind Moment.tick?
private def sameMoment (a b : Moment) : Bool := a.noLaterThan b && b.noLaterThan a

private def before (a b : Observation) (shared : Evidence) (src label : String) : Guard :=
  match a.when?, b.when? with
  | some first, some next =>
    if sameMoment first next then fact src (label ++ " bei derselben Zeitmarke") shared
    else .check label (first.noLaterThan next)
  | _, _ => fact src label .unknown

private def atOrAfter (later earlier : Observation) (src label : String) : Guard :=
  match later.when?, earlier.when? with
  | some l, some e => .check label (e.noLaterThan l)
  | _, _ => fact src label .unknown

inductive ContractBasis where
  | loan (credit : ConsumerLoanScope.Facts)
  | financing (aid : ConsumerFinancingAidScope.Facts)
  deriving Repr

def ContractBasis.context : ContractBasis → ConsumerLoanScope.Context
  | .loan f => f.context | .financing f => f.context

def ContractBasis.category (b : ContractBasis) (immovable : Bool) : Guard :=
  match b with
  | .loan f => .all [f.withinScope .bgb511, if immovable then f.immovable else f.general]
  | .financing f => f.boundFor (if immovable then .landRelated else .ordinary) .advice511

def ContractBasis.exists (b : ContractBasis) : Guard := .any [b.category false,b.category true]

structure AdvisoryCase where
  credit : ContractBasis
  id : String
  properTemporalApplicationOfSection511 : Evidence := .unknown
  deriving Repr

def AdvisoryCase.context (c : AdvisoryCase) : ConsumerLoanScope.Context := c.credit.context

def AdvisoryCase.base (c : AdvisoryCase) : Guard := .all [
  c.credit.exists,
  .check "Beratungs- oder Informationsvorgang ist zugeordnet" !c.id.isEmpty,
  fact availabilitySource "Gepinnter § 511 ist auf genau diesen Beratungs- oder Informationsvorgang zeitlich anwendbar"
    c.properTemporalApplicationOfSection511]

def AdvisoryCase.subject (c : AdvisoryCase) : String := c.context.subject ++ " · " ++ c.id

def AdvisoryCase.same (c : AdvisoryCase) (reference : LoanRef) (caseId src : String) (k : Guard) : Guard :=
  c.context.sameLoan reference src "Beratungsakte" (
    if caseId == c.id then k else fact src "Akte betrifft einen anderen Beratungs- oder Informationsvorgang" .unknown)

structure AvailabilityNotice where
  communication : AdvisoryCommunication
  forCase : String
  correctlyExplainsWhetherIndividualRecommendationsAreOrCanBeProvided : Evidence := .unknown
  deriving Repr

def AvailabilityNotice.valid (n : AvailabilityNotice) (c : AdvisoryCase) : Guard :=
  c.same n.communication.reference n.forCase availabilitySource (.all [
    c.base, n.communication.guard c.context .lenderToBorrower availabilitySource,
    fact availabilitySource "Dem Darlehensnehmer wurde mitgeteilt, ob individuelle Empfehlungen erbracht werden oder werden können"
      n.correctlyExplainsWhetherIndividualRecommendationsAreOrCanBeProvided])

structure AdvisoryService where
  reference : LoanRef
  forCase : String
  service : String
  proposedIndividualRecommendationForThisCoveredCredit : Evidence := .unknown
  firstActualAdvice : Observation := .unknown
  associatedAdvisoryContract : Observation := .unknown
  arrangement : String := ""
  deriving Repr

def AdvisoryService.scope (a : AdvisoryService) (c : AdvisoryCase) (src : String) : Guard :=
  c.same a.reference a.forCase src (.all [
    c.base, .check "Eigene Prüfkennung der Beratung ist bestimmt" !a.service.isEmpty,
    fact src "Beratung betrifft individuelle Empfehlungen zu bestimmten Geschäften im Zusammenhang mit genau diesem Verbraucherdarlehen"
      a.proposedIndividualRecommendationForThisCoveredCredit])

private def deadline (c : AdvisoryCase) (actual disclosed : Observation)
    (shared : Evidence) (s label : String) : Guard :=
  match actual with
  | .absent => fact s (label ++ " liegt nach abgeschlossener Erhebung bisher nicht vor") .yes
  | .occurred atTime =>
    if atTime.noLaterThan c.context.asOf then .all [actual.seen c.context.asOf label [s],
        before disclosed actual shared s ("Information oder Prüfung ging voraus: " ++ label)]
    else fact s (label ++ " ist am Prüfzeitpunkt noch nicht als eingetreten belegt") .unknown
  | .unknown => fact s (label ++ " ist für die zeitliche Prüfung noch offen") .unknown
  | .disputed => fact s (label ++ " ist streitig") .disputed

inductive FeeInformation where
  | notCharged (amountNotChargedConfirmed : Evidence)
  | chargedFixed (amount : Money) (actualAmountCommunicated : Evidence)
  | chargedNotYetDeterminable (knownCannotDetermineYet : Evidence) (shownCalculationMethod : String)
      (actualMethodCommunicated : Evidence)
  | unknown | disputed
  deriving Repr

def FeeInformation.valid : FeeInformation → Guard
  | .notCharged confirmed => fact detailsSource "Für die konkret geplante Beratung wird nach gesicherter Akte kein Entgelt verlangt" confirmed
  | .chargedFixed amount disclosed => .all [amount.guard detailsSource,
      fact detailsSource "Die vollständige bezeugte Entgelthöhe wurde mitgeteilt" disclosed]
  | .chargedNotYetDeterminable unknownYet method disclosed =>
    .all [fact detailsSource "Das verlangte Entgelt lässt sich zum Informationszeitpunkt noch nicht bestimmen" unknownYet,
      .check "Die konkrete Methode zur Berechnung des Entgelts ist bezeichnet" !method.isEmpty,
      fact detailsSource "Der Darlehensnehmer wurde über die bezeugte maßgebliche Berechnungsmethode informiert" disclosed]
  | .unknown => fact detailsSource "Entgeltabrede, Entgelthöhe oder Berechnungsmethode für Beratung bleiben offen" .unknown
  | .disputed => fact detailsSource "Angaben zur Entgeltabrede sind streitig" .disputed

inductive ProductRangeDisclosure where
  | exclusivelyOrMostlyOwn (correctlyDisclosed : Evidence)
  | ownAndLargeNumberFromOtherProviders (substantialNumberAndDisclosureEstablished : Evidence)
  | unknown | disputed
  deriving Repr

def ProductRangeDisclosure.valid : ProductRangeDisclosure → Guard
  | .exclusivelyOrMostlyOwn e =>
    fact detailsSource "Der Darlehensgeber hat die ausschließliche oder wesentliche Berücksichtigung eigener Produkte zutreffend mitgeteilt" e
  | .ownAndLargeNumberFromOtherProviders e =>
    fact detailsSource "Die Verwendung einer größeren Anzahl von Produkten anderer Anbieter neben den eigenen ist bezeugt und mitgeteilt" e
  | .unknown => fact detailsSource "Mitteilung über die für eine Empfehlung herangezogene Produktbasis" .unknown
  | .disputed => fact detailsSource "Die für die Empfehlung mitgeteilte Produktbasis ist streitig" .disputed

structure MediaDelivery where
  communication : AdvisoryCommunication
  forCase : String
  medium : Medium
  mediumChosenByBorrower : Evidence := .unknown
  deriving Repr

def MediaDelivery.present (m : MediaDelivery) (c : AdvisoryCase) (src : String) : Guard :=
  c.same m.communication.reference m.forCase src (m.communication.guard c.context .lenderToBorrower src)

def MediaDelivery.precontractual (m : MediaDelivery) (c : AdvisoryCase) : Guard :=
  .all [m.present c detailsSource, m.medium.durable detailsSource,
    .any [c.credit.category true, .all [c.credit.category false,
      fact detailsSource "Papier oder anderer dauerhafter Datenträger entspricht hier der Wahl des Darlehensnehmers"
        m.mediumChosenByBorrower]]]

structure AdviceDetails where
  delivery : MediaDelivery
  forService : String
  fee : FeeInformation
  productRange : ProductRangeDisclosure
  priorToAdviceAtSharedTime : Evidence := .unknown
  priorToAdvisoryContractAtSharedTime : Evidence := .unknown
  deriving Repr

def AdviceDetails.satisfies (d : AdviceDetails) (c : AdvisoryCase) (a : AdvisoryService) : Guard :=
  if d.forService != a.service then fact detailsSource "Detaillierte Information für genau die anstehende Beratung" .unknown
  else .all [a.scope c detailsSource,d.delivery.precontractual c,d.fee.valid,d.productRange.valid,
    deadline c a.firstActualAdvice d.delivery.communication.received d.priorToAdviceAtSharedTime
      detailsSource "tatsächlich begonnene Beratungsleistung",
    deadline c a.associatedAdvisoryContract d.delivery.communication.received d.priorToAdvisoryContractAtSharedTime
      detailsSource "tatsächlicher Abschluss des dazugehörigen Beratungsvertrags"]

inductive Parameter where
  | obtained (neededAndCurrentForTheSpecificAdvice : Evidence)
  | legallyUnnecessary (notRequiredForSuitableAdvice : Evidence)
  | unknown | disputed
  deriving Repr

def Parameter.assessed (x : Parameter) (name : String) : Guard :=
  fact customerSource ("Zuordnung der für geeignete Empfehlung notwendigen Information über " ++ name)
    (match x with
    | .obtained e | .legallyUnnecessary e => e
    | .unknown => .unknown | .disputed => .disputed)

structure CustomerReview where
  loan : LoanRef
  forCase : String
  forService : String
  review : String
  gathered : Observation
  needs : Parameter := .unknown
  personalSituation : Parameter := .unknown
  financialSituation : Parameter := .unknown
  preferences : Parameter := .unknown
  aims : Parameter := .unknown
  priorToAdviceAtSharedTime : Evidence := .unknown
  deriving Repr

def CustomerReview.completed (r : CustomerReview) (c : AdvisoryCase) (a : AdvisoryService) : Guard :=
  c.same r.loan r.forCase customerSource (
    if r.forService != a.service then fact customerSource "Persönliche Prüfung für genau die bezeichnete Beratung" .unknown
    else .all [a.scope c customerSource, .check "Kundenbefragung mit eigener Akte bezeichnet" !r.review.isEmpty,
      r.gathered.seen c.context.asOf "Tatsächliche Erhebung vor der Beratung" [customerSource],
      deadline c a.firstActualAdvice r.gathered r.priorToAdviceAtSharedTime customerSource "tatsächlich begonnene Beratung",
      r.needs.assessed "den Bedarf", r.personalSituation.assessed "die persönliche Situation",
      r.financialSituation.assessed "die finanzielle Situation",r.preferences.assessed "die Präferenzen",
      r.aims.assessed "die Ziele"])

structure ProductReview where
  loan : LoanRef
  forCase : String
  forService : String
  customerReview : String
  checked : Observation
  products : List String
  legallySufficientNumberForThisAdvice : Evidence := .unknown
  legallyRequiredOwnPortfolioWasConsidered : Evidence := .unknown
  basedOnThisActualCurrentCustomerInformation : Evidence := .unknown
  realisticAssumptionsForRisksThroughoutLoanTerm : Evidence := .unknown
  priorToAdviceAtSharedTime : Evidence := .unknown
  recordId : String := ""
  deriving Repr

def ProductReview.performed (p : ProductReview) (r : CustomerReview) (c : AdvisoryCase) (a : AdvisoryService) : Guard :=
  c.same p.loan p.forCase evaluationSource (
    if p.forService != a.service || p.customerReview != r.review then
      fact evaluationSource "Produktprüfung für den genau zugeordneten Bedarf und die beurteilte Beratung bleibt offen" .unknown
    else .all [r.completed c a,
      p.checked.seen c.context.asOf "Tatsächliche Eignungsprüfung mehrerer Vertragsmöglichkeiten" [evaluationSource],
      atOrAfter p.checked r.gathered evaluationSource "Produktprüfung verwendet die zeitlich zuvor oder gleichzeitig eingeholten Kundendaten",
      deadline c a.firstActualAdvice p.checked p.priorToAdviceAtSharedTime evaluationSource "tatsächlich begonnene Beratung",
      .check "Die Prüfakte und mindestens ein tatsächlich erwogener Vertrag sind eindeutig bezeichnet"
        (!p.recordId.isEmpty && !p.products.isEmpty && !p.products.any String.isEmpty &&
          p.products.eraseDups.length == p.products.length),
      fact evaluationSource "Zahl der Vertragsmöglichkeiten ist im konkret beurteilten Markt rechtlich ausreichend"
        p.legallySufficientNumberForThisAdvice,
      fact evaluationSource "Der Darlehensgeber hat mindestens den rechtlich gebotenen Teil der eigenen Produktpalette betrachtet"
        p.legallyRequiredOwnPortfolioWasConsidered,
      fact evaluationSource "Die bezeugte Eignungsprüfung beruht gerade auf den aktuellen Tatsachen dieses Darlehensnehmers"
        p.basedOnThisActualCurrentCustomerInformation,
      fact evaluationSource "Die zugrunde gelegten Annahmen für Risiken während der Vertragslaufzeit sind realistisch"
        p.realisticAssumptionsForRisksThroughoutLoanTerm])

inductive RecommendationKind where
  | recommend (products : List String) (actuallySuitableForThisBorrower : Evidence)
  | cannotRecommend (learnedNoProductCanBeRecommended : Evidence)
  | unknown | disputed
  deriving Repr

structure Recommendation where
  delivery : MediaDelivery
  forService : String
  decision : RecommendationKind
  renderedInBorrowersBestInterest : Evidence := .unknown
  preciselyReportsTheRecommendationOrAdviceOfNone : Evidence := .unknown
  designationInExactAdvisoryContractOfMediumUsed : Evidence := .unknown
  contractualDesignationRecord : String := ""
  basedOnProductReview : String := ""
  deriving Repr

def Recommendation.specificResult (r : Recommendation) (p : ProductReview) (q : CustomerReview)
    (c : AdvisoryCase) (a : AdvisoryService) : Guard :=
  if r.forService != a.service || r.basedOnProductReview.isEmpty || r.basedOnProductReview != p.recordId then
    fact recommendationSource "Empfehlung ist dem bezeichneten Beratungsfall und seiner konkreten Produktprüfung noch zuzuordnen" .unknown
  else .all [p.performed q c a,r.delivery.present c recommendationSource,
    atOrAfter r.delivery.communication.received p.checked recommendationSource
      "Empfehlung oder Unmöglichkeitshinweis liegt nach der konkreten Produktprüfung vor",
    (match a.firstActualAdvice.when? with
     | some _ => atOrAfter r.delivery.communication.received a.firstActualAdvice recommendationSource
         "Tatsächliche Mitteilung gehört zum begonnenen Beratungsvorgang"
     | none => fact recommendationSource "Beginn des tatsächlich durchgeführten Beratungsvorgangs bleibt offen" .unknown),
    fact recommendationSource "Ergebnis entspricht dem nach der konkreten Prüfung maßgeblichen besten Interesse des Darlehensnehmers"
      r.renderedInBorrowersBestInterest,
    fact recommendationSource "Konkretes Ergebnis wurde als passende Empfehlung oder Hinweis auf deren Fehlen mitgeteilt"
      r.preciselyReportsTheRecommendationOrAdviceOfNone,
    match r.decision with
    | .recommend chosen appropriate => .all [
        .check "Mindestens ein konkretes geprüftes Produkt ist empfohlen"
          (!chosen.isEmpty && chosen.all (· ∈ p.products)),
        fact recommendationSource "Die bezeugten Empfehlungen sind für diese konkreten Kreditbedürfnisse geeignet" appropriate]
    | .cannotRecommend confirmed =>
        fact recommendationSource "Die konkrete Eignungsprüfung trägt, dass kein Produkt empfohlen werden kann" confirmed
    | .unknown => fact recommendationSource "Empfehlung geeigneter Produkte oder Hinweis, dass diese fehlen" .unknown
    | .disputed => fact recommendationSource "Ergebnis der Beratung ist streitig" .disputed]

def Recommendation.format (r : Recommendation) (c : AdvisoryCase) (a : AdvisoryService) : Guard :=
  if r.forService != a.service then fact mediaSource "Mitteilung für die bezeichnete Beratungsleistung ist offen" .unknown
  else .all [a.scope c mediaSource,r.delivery.present c mediaSource,r.delivery.medium.durable mediaSource,
    .any [c.credit.category true,.all [c.credit.category false,
      fact mediaSource "Papier oder der andere konkrete Datenträger wurde vom Darlehensnehmer gewählt"
        r.delivery.mediumChosenByBorrower,
      match r.delivery.medium with
      | .paper => .top
      | .other _ _ => .all [
          if !a.arrangement.isEmpty && r.contractualDesignationRecord == a.arrangement then .top
          else fact mediaSource "Benennung im genau zugeordneten Beratungsvertrag bleibt offen" .unknown,
          a.associatedAdvisoryContract.seen c.context.asOf "Bezeichneter Beratungsvertrag ist tatsächlich geschlossen" [mediaSource],
          atOrAfter r.delivery.communication.received a.associatedAdvisoryContract mediaSource
            "Benennung im Beratungsvertrag lag bei Zurverfügungstellung bereits vor",
          fact mediaSource "Der andere dauerhafte Datenträger wurde im konkreten Beratungsvertrag benannt"
            r.designationInExactAdvisoryContractOfMediumUsed]
      | .unknown => fact mediaSource "Art des für diese Beratungserklärung gewählten Mediums ist offen" .unknown
      | .disputed => fact mediaSource "Art des gewählten Mediums ist streitig" .disputed]]]

structure RiskAssessment where
  loan : LoanRef
  forCase : String
  risk : String
  assessed : Observation
  takesAccountOfThisBorrowersFinancialSituation : Evidence := .unknown
  mayEntailThisSpecificRisk : Evidence := .unknown
  deriving Repr

def RiskAssessment.warns (r : RiskAssessment) (c : AdvisoryCase) : Guard :=
  c.same r.loan r.forCase warningSource (.all [c.base,
    .check "Konkretes besonderes Risiko ist bezeichnet" !r.risk.isEmpty,
    r.assessed.seen c.context.asOf "Ermittlung möglicher spezifischer Risiken des konkreten Kredits" [warningSource],
    fact warningSource "Beurteilung bezieht sich auf die konkrete finanzielle Situation dieses Darlehensnehmers"
      r.takesAccountOfThisBorrowersFinancialSituation,
    fact warningSource "Der konkrete Verbraucherkredit birgt danach möglicherweise das bezeichnete spezifische Risiko"
      r.mayEntailThisSpecificRisk])

structure WarningNotice where
  communication : AdvisoryCommunication
  forCase : String
  risk : String
  conveysExactRiskToTheBorrower : Evidence := .unknown
  deriving Repr

def WarningNotice.valid (w : WarningNotice) (r : RiskAssessment) (c : AdvisoryCase) : Guard :=
  c.same w.communication.reference w.forCase warningSource (
    if w.risk != r.risk then fact warningSource "Warnung bezieht sich auf ein anderes Risiko" .unknown
    else .all [r.warns c,w.communication.guard c.context .lenderToBorrower warningSource,
      atOrAfter w.communication.received r.assessed warningSource "Die bezeugte Warnung folgt der einschlägigen Ermittlung des konkret bezeichneten Risikos",
      fact warningSource "Warnung teilt das bezeichnete spezifische Risiko dem hierfür geschützten Darlehensnehmer mit"
        w.conveysExactRiskToTheBorrower])

private def branch (id text : String) (c : AdvisoryCase) (sr : List String) (g : Guard)
    (atTime : Option Tick := none) : Branch String :=
  ⟨"consumer-credit-advice-" ++ id,sr,c.subject,text,g,if g.established then atTime else none⟩

def availabilityDutyRule (c : AdvisoryCase) : Branch String :=
  branch "information-on-availability-due" "Der Darlehensgeber muss den konkreten Darlehensnehmer über das Erbringen oder die Möglichkeit individueller vertraglicher Beratungsleistungen informieren."
    c [availabilitySource] c.base

def availabilityProvidedRule (c : AdvisoryCase) (n : AvailabilityNotice) : Branch String :=
  branch "information-on-availability-provided" "Information über das Erbringen oder die Möglichkeit individueller Beratung ist der konkret zugeordneten Partei übermittelt."
    c [availabilitySource] (n.valid c) (mark n.communication.received)

def detailsDutyRule (c : AdvisoryCase) (a : AdvisoryService) : Branch String :=
  branch "details-before-service-required" "Vor der konkret geplanten Beratung oder dem einschlägigen Beratungsvertrag sind Entgelt und Produktauswahl nach Art. 247 § 18 EGBGB im gesetzlich gebotenen Umfang mitzuteilen."
    c [detailsSource] (a.scope c detailsSource)

def detailsProvidedRule (c : AdvisoryCase) (a : AdvisoryService) (d : AdviceDetails) : Branch String :=
  branch "details-before-service-satisfied" "Die bezeugten Angaben zu Entgelt und zugrunde gelegten Produkten sind in rechtzeitigem und gesetzlich erlaubtem Medium zur Verfügung gestellt."
    c [detailsSource] (d.satisfies c a) (mark d.delivery.communication.received)

def customerReviewedRule (c : AdvisoryCase) (a : AdvisoryService) (r : CustomerReview) : Branch String :=
  branch "specific-customer-information-collected" "Vor Beratung wurden die rechtlich notwendigen Angaben über Bedarf, persönliche und finanzielle Situation, Präferenzen und Ziele erhoben."
    c [customerSource] (r.completed c a) (mark r.gathered)

def productsReviewedRule (c : AdvisoryCase) (a : AdvisoryService) (r : CustomerReview) (p : ProductReview) : Branch String :=
  branch "sufficient-products-reviewed" "Die konkrete Prüfung behandelt ausreichend Vertragsmöglichkeiten auf aktueller Kundengrundlage bei realistischen Vertragsrisiken."
    c [evaluationSource] (p.performed r c a) (mark p.checked)

def recommendationRule (c : AdvisoryCase) (a : AdvisoryService) (q : CustomerReview) (p : ProductReview)
    (r : Recommendation) : Branch String :=
  branch "recommendation-or-notice-of-inability-based-on-review"
    (match r.decision with
     | .recommend products _ => "Die mitgeteilte geeignete Empfehlung betrifft " ++ String.intercalate ", " products ++ "."
     | _ => "Auf Grundlage der Prüfung wurde mitgeteilt, dass kein Produkt empfohlen werden kann.")
    c [recommendationSource] (r.specificResult p q c a) (mark r.delivery.communication.received)

def recommendationMediumRule (c : AdvisoryCase) (a : AdvisoryService) (q : CustomerReview)
    (p : ProductReview) (r : Recommendation) : Branch String :=
  branch "recommendation-or-hint-in-required-format" "Das konkrete Beratungsergebnis wurde auf dem für diese Kreditart zulässigen und rechtlich zugeordneten Datenträger zur Verfügung gestellt."
    c [recommendationSource,mediaSource] (.all [r.specificResult p q c a,r.format c a])
    (mark r.delivery.communication.received)

def warningDutyRule (c : AdvisoryCase) (r : RiskAssessment) : Branch String :=
  branch "specific-risk-warning-required" "Wegen des konkret festgestellten möglichen besonderen Risikos muss der Darlehensgeber diesen Darlehensnehmer warnen."
    c [warningSource] (r.warns c) (mark r.assessed)

def warningProvidedRule (c : AdvisoryCase) (r : RiskAssessment) (w : WarningNotice) : Branch String :=
  branch "specific-risk-warning-provided" "Die bezeugte Warnung erfasst das für diesen Darlehensnehmer konkret bezeichnete Risiko."
    c [warningSource] (w.valid r c) (mark w.communication.received)

namespace Examples

open ConsumerFinancingAidScope.Examples (t ref ordinary)

private def generalLoan : ConsumerLoanScope.Facts := {
  context := { ordinary.context with isMoneyLoan := .yes }
  paid := .yes
  pledge := .absent .yes
  employer := .absent .yes
  publicInterest := .absent .yes
  security := .absent .yes
  landPurpose := .absent .yes
  equity := .absent .yes
  court := ⟨none,.yes⟩
  repaymentAdjustments := .absent .yes }
private def mortgageLoan : ConsumerLoanScope.Facts :=
  { generalLoan with security := .recorded ⟨ref,"Grundpfand für dieses Darlehen",.groundLien,.yes⟩ }
private def c : AdvisoryCase := ⟨.loan generalLoan,"Beratungsakte Beratung 11",.yes⟩
private def home : AdvisoryCase := { c with credit := .loan mortgageLoan }
private def financing : AdvisoryCase := { c with credit := .financing ordinary }
private def service : AdvisoryService :=
  ⟨ref,c.id,"Beratungsgespräch X1",.yes,.occurred (t 12),.occurred (t 9),"Beratungsvertrag XY"⟩
private def comm (id : String) (d : Std.Time.Day.Ordinal) : AdvisoryCommunication :=
  ⟨ref,id,ref.lender,ref.borrower,.occurred (t d),.yes⟩
private def available : AvailabilityNotice := ⟨comm "Hinweis Verfügbarkeit" 3,c.id,.yes⟩
private def details : AdviceDetails :=
  ⟨⟨comm "Hinweis zu Vergütung und Produktpalette" 8,c.id,.paper,.yes⟩,service.service,
    .chargedNotYetDeterminable .yes "Betrag je Zeitspanne" .yes,.exclusivelyOrMostlyOwn .yes,.unknown,.unknown⟩
private def info : CustomerReview :=
  ⟨ref,c.id,service.service,"Kundenakte A21",.occurred (t 10),.obtained .yes,.obtained .yes,
    .obtained .yes,.legallyUnnecessary .yes,.obtained .yes,.unknown⟩
private def testingProducts : ProductReview :=
  ⟨ref,c.id,service.service,info.review,.occurred (t 11),["Darlehen Y","Darlehen Z"],.yes,.yes,.yes,.yes,.unknown,
    "Eignungsprüfung E11"⟩
private def durable : Form.DeclarationFacts :=
  { declarationOnMedium := .yes,personallyAddressed := .yes,sufficientlyAccessibleRetention := .yes,unchangedReproduction := .yes }
private def result : Recommendation :=
  ⟨⟨comm "Gewählte digitale Beratungsmitteilung" 12,c.id,.other "Kundenarchiv D" durable,.yes⟩,
    service.service,.recommend ["Darlehen Y"] .yes,.yes,.yes,.yes,service.arrangement,testingProducts.recordId⟩
private def risk : RiskAssessment := ⟨ref,c.id,"individuell belegtes Währungsrisiko",.occurred (t 10),.yes,.yes⟩
private def riskNotice : WarningNotice := ⟨comm "Warnung zur konkreten Währung" 11,c.id,risk.risk,.yes⟩
private def opens (b : Branch String) : Bool := !b.supported && !b.guard.established false

set_option maxHeartbeats 9500000
set_option maxRecDepth 8192

theorem availabilityAndDetailedInformationHaveDifferentTriggersAndExpiryEdges :
    (availabilityDutyRule c).supported = true ∧
    (availabilityDutyRule financing).supported = true ∧
    (availabilityProvidedRule c available).supported = true ∧
    (detailsDutyRule c service).supported = true ∧
    (detailsProvidedRule c service details).supported = true ∧
    (detailsProvidedRule c service { details with delivery := { details.delivery with
      communication := comm "Information erst nach Beratungsvertrag" 10 } }).guard.established false = true ∧
    opens (detailsProvidedRule c service { details with fee := .unknown }) = true ∧
    (detailsProvidedRule home service { details with delivery := { details.delivery with mediumChosenByBorrower := .no } }).supported = true := by decide

theorem recommendationRequiresSpecificCurrentReviewAndAppropriateMedia :
    (customerReviewedRule c service info).supported = true ∧
    (productsReviewedRule c service info testingProducts).supported = true ∧
    (productsReviewedRule c service info { testingProducts with
      realisticAssumptionsForRisksThroughoutLoanTerm := .no }).guard.established false = true ∧
    (recommendationRule c service info testingProducts result).supported = true ∧
    (recommendationRule c service info testingProducts { result with
      decision := .cannotRecommend .yes }).supported = true ∧
    (recommendationRule c service info testingProducts { result with
      decision := .recommend ["Nicht geprüftes Angebot"] .yes }).guard.established false = true ∧
    (recommendationMediumRule c service info testingProducts result).supported = true ∧
    opens (recommendationMediumRule c service info testingProducts { result with
      contractualDesignationRecord := "Anderes Beratungsverhältnis" }) = true ∧
    (recommendationMediumRule home service info testingProducts { result with
      contractualDesignationRecord := ""
      delivery := { result.delivery with mediumChosenByBorrower := .no } }).supported = true := by decide

theorem warningConcernsTheExactSpecificRiskIndependentlyOfRecommendation :
    (warningDutyRule c risk).supported = true ∧
    (warningProvidedRule c risk riskNotice).supported = true ∧
    (warningDutyRule c { risk with mayEntailThisSpecificRisk := .no }).guard.established false = true ∧
    opens (warningDutyRule c { risk with takesAccountOfThisBorrowersFinancialSituation := .unknown }) = true ∧
    opens (warningProvidedRule c risk { riskNotice with risk := "Anderes Risiko" }) = true := by decide

theorem aDifferentOrEmptyProductReviewAndFutureAdviceCannotProveCompliance :
    opens (recommendationRule c service info { testingProducts with
      recordId := "Parallelakte E22" } result) = true ∧
    (productsReviewedRule c service info { testingProducts with products := [] }).guard.established false = true ∧
    opens (detailsProvidedRule c { service with firstActualAdvice := .occurred (t 29) } details) = true := by decide

private def demo (id text : String) (a : AdvisoryCase) (rs : List (Branch String)) : PackageCase :=
  ⟨"KB-" ++ id,text,rs,a.context.evaluationMark,[],
    ["Geprüft wird der einzelne Beratungs-, Informations- oder Warnvorgang. Die fachliche Produktbeurteilung erscheint mit ihren konkreten Eingabebelegen."]⟩

def package : Package := {
  id := "consumer-credit-advisory-services",
  title := "§ 511 BGB: Beratungsleistungen bei Verbraucherdarlehen",
  cases := [
    demo "AUSKUNFT-OB-BERATUNG-ANGEBOTEN-WIRD" "Ergebnis ist die Information, ob individuelle Empfehlungen angeboten werden. Die Durchführung eines Beratungsgesprächs ist hier nicht behauptet."
      c [availabilityDutyRule c,availabilityProvidedRule c available],
    demo "ENTSPRECHENDE-FINANZIERUNGSHILFE" "Der konkrete entgeltliche Aufschub fällt unter § 506 Abs. 1, dessen Verweis § 511 umfasst."
      financing [availabilityDutyRule financing],
    demo "ART-247-INFORMATION-RECHTZEITIG-VOR-ABSCHLUSS" "Entgelt ist noch nicht bezifferbar. Die tatsächlich verwendete Berechnungsmethode und der Umfang eigener Produkte sind in gesetzlich geeignetem Medium vor Beratung und Beratungsvertrag übermittelt."
      c [detailsDutyRule c service,detailsProvidedRule c service details],
    demo "MITTEILUNG-NACH-BERATUNGSVERTRAG" "Die Übermittlung lag vor dem ersten Gespräch, ging aber erst nach tatsächlichem Abschluss des Beratungsvertrags zu."
      c [detailsProvidedRule c service { details with delivery := { details.delivery with
        communication := comm "Vor Beratung aber nach Beratungsvertrag" 10 } }],
    demo "ENTGELT-AKTE-OFFEN" "Produktpalette und Zeitpunkt der Mitteilung sind bezeugt. Der Nachweis der nötigen Entgeltinformation bleibt offen."
      c [detailsProvidedRule c service { details with fee := .unknown }],
    demo "KUNDENINFORMATION-UND-PRODUKTPRUEFUNG" "Die Kundenerhebung und anschließende eigenständige Eignungsprüfung sind zusammen mit finanziellen Angaben und realistischen Risiken dokumentiert."
      c [customerReviewedRule c service info,productsReviewedRule c service info testingProducts],
    demo "LEERE-PRODUKTPRUEFUNG" "Eine pauschal als genügend beurteilte Akte nennt tatsächlich keine geprüften Verträge."
      c [productsReviewedRule c service info { testingProducts with products := [] }],
    demo "ANDERE-PARALLELE-EIGNUNGSPRUEFUNG" "Dasselbe Produkt wurde in einer anderen Akte geprüft. Die Mitteilung bezeichnet diese Prüfung nicht als Grundlage."
      c [recommendationRule c service info { testingProducts with recordId := "Parallelakte E22" } result],
    demo "BERATUNGSBEGINN-NACH-PRUEFZEITPUNKT" "Der angegebene Beginn liegt nach dem Auswertungshorizont. Die Reihenfolge ist am Prüfstichtag offen."
      c [detailsProvidedRule c { service with firstActualAdvice := .occurred (t 29) } details],
    demo "UNREALISTISCHE-RISIKOANNAHMEN" "Die Prüfung stützt sich ausdrücklich nicht auf realistische Annahmen zu den beurteilten Vertragsrisiken."
      c [productsReviewedRule c service info { testingProducts with realisticAssumptionsForRisksThroughoutLoanTerm := .no }],
    demo "GEEIGNETE-EMPFEHLUNG-IM-BENANNTEN-KUNDENARCHIV" "Die bezeugte geeignete Empfehlung beruht auf derselben Eignungsprüfung. Der digitale dauerhafte Träger wurde im konkreten Beratungsvertrag benannt und gewählt."
      c [recommendationRule c service info testingProducts result,recommendationMediumRule c service info testingProducts result],
    demo "KEIN-PRODUKT-KANN-EMPFOHLEN-WERDEN" "Das Ergebnis der Prüfung ist, dass kein Produkt empfohlen werden kann. Der Darlehensgeber teilt dies ausdrücklich mit."
      c [recommendationRule c service info testingProducts { result with decision := .cannotRecommend .yes }],
    demo "NUR-IN-ANDEREM-BERATUNGSVERTRAG-GENANNT" "Auf einem dauerhaften Träger liegt die Empfehlung vor. Die Benennung in der erforderlichen genau zugeordneten Beratungsvereinbarung ist nicht belegt."
      c [recommendationMediumRule c service info testingProducts { result with contractualDesignationRecord := "Älterer und anderer Beratungsvertrag" }],
    demo "IMMOBILIAR-DAUERHAFTER-TRAEGER" "Für dieses Immobiliar-Verbraucherdarlehen liegt das konkrete Ergebnis auf einem dauerhaften Datenträger vor. Eine Wahl oder Benennung im Beratungsvertrag wird hierfür nicht benötigt."
      home [recommendationMediumRule home service info testingProducts { result with
        contractualDesignationRecord := ""
        delivery := { result.delivery with mediumChosenByBorrower := .no } }],
    demo "SPEZIFISCHES-RISIKO-UND-GEEIGNETE-WARNUNG" "Der finanziellen Situation des Darlehensnehmers ist ein mögliches besonderes Währungsrisiko zugeordnet. Die rechtlich einschlägige Warnung ist bezeugt."
      c [warningDutyRule c risk,warningProvidedRule c risk riskNotice],
    demo "SPEZIFISCHES-RISIKO-AUSGESCHLOSSEN" "Für diesen Darlehensnehmer ist das als Warngegenstand bezeichnete besondere Risiko bezeugt ausgeschlossen."
      c [warningDutyRule c { risk with mayEntailThisSpecificRisk := .no }]]
}

end Examples

def package : Package := Examples.package

end GermanLegalLean.BGB.ConsumerCreditAdvisoryServices
