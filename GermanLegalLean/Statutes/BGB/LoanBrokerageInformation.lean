import GermanLegalLean.Statutes.BGB.LoanBrokerageScope
import GermanLegalLean.Statutes.BGB.Obligations

namespace GermanLegalLean.BGB.LoanBrokerageInformation

open LoanBrokerageScope
open AvoidanceGrounds (Moment Observation)
open Obligations (Datum)

abbrev informationSource := "bgb.655a.2.1.broker-specific-information"
abbrev correspondingSource := "bgb.655a.2.2.corresponding-lender-information-duties"
abbrev subordinateSource := "bgb.655a.2.3.subordinate-suppliers-excepted-for-first-two-paragraphs"

inductive Medium where
  | paper | otherDurable (preservableAndUnalterable : Evidence)
  | transient | unknown | disputed
  deriving Repr

def Medium.durable (m : Medium) (source : String) : Guard :=
  match m with
  | .paper => fact source "Erforderliche Information liegt auf Papier vor" .yes
  | .otherDurable evidence => fact source "Verbraucher kann die Informationen auf dem Träger unverändert und angemessen lange speichern" evidence
  | .transient => fact source "Das Medium ermöglicht dauerhafte unveränderte Aufbewahrung der Information" .no
  | .unknown => gap source "Dauerhaftigkeit des verwendeten Mediums"
  | .disputed => fact source "Dauerhaftigkeit des eingesetzten Mediums ist streitig" .disputed

structure Delivery where
  ref : Reference
  recipient : String
  received : Event
  medium : Medium
  legallyDeliveredByBroker : Evidence := .unknown
  timelyEnoughBeforeRelevantStep : Evidence := .unknown
  earlierAtSharedMarker : Evidence := .unknown
  deriving Repr

def Delivery.bound (d : Delivery) (c : Case) (source : String) : Guard :=
  if d.ref != c.ref || d.recipient != c.ref.loan.borrower then
    gap source "Informationsakt genau dieses Vermittlers an den konkreten Verbraucher für diese Vermittlung"
  else .all [
    d.received.seen c.chronology.asOf source "Tatsächlicher Empfang der Angaben durch den Verbraucher",
    Event.consistent [d.received,c.chronology.brokerageConcluded,c.chronology.mediationBegan,c.chronology.futureOrCurrentFinancing] source,
    fact source "Information ist dem eindeutig angegebenen Vermittler und Inhalt zuzurechnen" d.legallyDeliveredByBroker,
    d.medium.durable source]

def Delivery.before (d : Delivery) (c : Case) (relevant : Event) (source : String) : Guard := .all [
  d.bound c source,
  d.received.before relevant source "Angaben sind vor dem für diese Pflicht maßgeblichen Vorgang zugegangen" d.earlierAtSharedMarker]

def Delivery.prior (d : Delivery) (c : Case) (relevant : Event) (source : String) : Guard := .all [
  d.before c relevant source,
  fact source "Der Abstand zwischen Unterrichtung und maßgeblichem Vorgang ist rechtlich ausreichend"
    d.timelyEnoughBeforeRelevantStep]

inductive FeeDisclosure where
  | none (absenceClearlyDisclosed : Evidence)
  | known (cents : Nat) (amountClearlyDisclosed : Evidence)
  | unknown | disputed
  deriving Repr

def FeeDisclosure.complete (f : FeeDisclosure) (topic : String) : Guard :=
  match f with
  | .none verified => fact informationSource ("Nichtanfallen der " ++ topic ++ " ist ausdrücklich mitgeteilt") verified
  | .known _ verified => fact informationSource ("Vorgeschriebene Höhe der " ++ topic ++ " ist mitgeteilt") verified
  | .unknown => gap informationSource ("Angaben zur " ++ topic)
  | .disputed => fact informationSource ("Angaben zur " ++ topic ++ " sind streitig") .disputed

inductive Quotation where
  | exact (cent : Nat) | maximum (cent : Nat)
  deriving Repr

def Quotation.cap : Quotation → Nat
  | .exact cent | .maximum cent => cent

structure ChargeItem where
  position : String
  quotation : Quotation
  correctlyStatesAmountOrApplicableMaximum : Evidence := .unknown
  deriving Repr

inductive ExtraChargeDisclosure where
  | none (absenceVerified : Evidence)
  | identified (items : List ChargeItem) (completeForAllConsumerCharges : Evidence)
  | unknown | disputed
  deriving Repr

def ExtraChargeDisclosure.complete (d : ExtraChargeDisclosure) : Guard :=
  match d with
  | .none confirmed => fact informationSource "Für den Verbraucher sind keine weiteren Nebenentgelte festgestellt" confirmed
  | .identified positions verified => .all [
    .check "Alle mitgeteilten Nebenentgelte beziehen sich auf identifizierte eigenständige Positionen"
      (!positions.isEmpty && (positions.map (·.position)).Nodup && positions.all (fun p => !p.position.isEmpty)),
    fact informationSource "Angaben erfassen sämtliche für den Verbraucher verlangten Nebenentgelte" verified,
    .all (positions.map (fun p =>
      fact informationSource "Der mitgeteilte Betrag oder Höchstbetrag ist für die konkrete Position korrekt"
        p.correctlyStatesAmountOrApplicableMaximum))]
  | .unknown => gap informationSource "Verlangte Nebenentgelte und für sie mitgeteilte Beträge"
  | .disputed => fact informationSource "Unterrichtung über Nebenentgelte ist streitig" .disputed

structure CommissionNotice where
  communication : Delivery
  consumerFee : FeeDisclosure
  thirdPartyFee : FeeDisclosure
  scopeOfAuthorityDescribed : Evidence := .unknown
  tiedOrIndependentPositionDescribed : Evidence := .unknown
  extras : ExtraChargeDisclosure
  deriving Repr

def CommissionNotice.complete (n : CommissionNotice) (c : Case) : Guard :=
  let consumerParty := c.principal.isConsumer c.ref informationSource
  let consumerAmount := match c.remuneration,n.consumerFee with
    | .promisedByConsumer .yes,.none .yes =>
      fact informationSource "Kundenentgelt ist in der Vermittlungsakte belegt und zugleich in der Unterrichtung ausgeschlossen" .disputed
    | _,_ => n.consumerFee.complete "vom Verbraucher verlangten Vergütung"
  let thirdPartyAmount := match c.remuneration,n.thirdPartyFee with
    | .promisedByAnother _ .yes,.none .yes =>
      fact informationSource "Drittprovision ist in der Vermittlungsakte belegt und zugleich in der Unterrichtung ausgeschlossen" .disputed
    | _,_ => n.thirdPartyFee.complete "Vergütung oder sonstigen Anreize von Dritten"
  let compensationRole := Guard.all [
    thirdPartyAmount,
    fact informationSource "Umfang der konkreten Vermittlerbefugnisse ist mitgeteilt" n.scopeOfAuthorityDescribed,
    fact informationSource "Bindung an einen oder mehrere Darlehensgeber oder Unabhängigkeit ist mitgeteilt"
      n.tiedOrIndependentPositionDescribed]
  .all [c.applies,compensationRole,
    .any [.all [consumerParty,
        n.communication.prior c c.chronology.brokerageConcluded informationSource,
        consumerAmount,n.extras.complete],
      .all [.deny consumerParty,c.withEstablishedFinancingConclusion informationSource fun finalized =>
        n.communication.prior c finalized informationSource]]]

structure MortgageNotice where
  communication : Delivery
  exactlySameDispatchAsCommissionNotice : Evidence := .unknown
  identityAndAddress : Evidence := .unknown
  registerNumberAndAccessAsRequired : Evidence := .unknown
  tiesAndNamesAsRequired : Evidence := .unknown
  availabilityOfAdvice : Evidence := .unknown
  methodOfFeeCalculationIfAmountUnknown : Evidence := .unknown
  complaintsAndAvailableOutOfCourtRemedies : Evidence := .unknown
  inducementsAmountOrLaterEsisNotice : Evidence := .unknown
  earlierMediationAtSharedMarker : Evidence := .unknown
  deriving Repr

def MortgageNotice.beforeEarlierWork (n : MortgageNotice) (c : Case) : Guard :=
  match c.chronology.mediationBegan.observed with
  | .absent => .top
  | .unknown => gap informationSource "Ob die Vermittlung bereits vor einem Abschluss aufgenommen wurde"
  | .disputed => fact informationSource "Beginn der Vermittlungstätigkeit ist streitig" .disputed
  | .occurred work =>
    match c.chronology.brokerageConcluded.observed.when? with
    | none => n.communication.prior c c.chronology.mediationBegan informationSource
    | some signed =>
      if sameMoment work signed then
        let earlier := fact informationSource "Vermittlungstätigkeit begann bei derselben Zeitmarke schon vor dem Abschluss"
          n.earlierMediationAtSharedMarker
        .any [.deny earlier,.all [earlier,n.communication.prior c c.chronology.mediationBegan informationSource]]
      else if work.noLaterThan signed then n.communication.prior c c.chronology.mediationBegan informationSource
      else .top

def MortgageNotice.complete (n : MortgageNotice) (notice : CommissionNotice) (c : Case) : Guard := .all [
  c.immovable,notice.complete c,n.communication.bound c informationSource,
  .check "Immobilienangaben wurden mit der passenden §-13-Unterrichtung übermittelt"
    (n.communication.received.name == notice.communication.received.name),
  Event.consistent [n.communication.received,notice.communication.received] informationSource,
  fact informationSource "Zusatzinformationen sind im tatsächlich selben Unterrichtungsvorgang verfügbar"
    n.exactlySameDispatchAsCommissionNotice,
  fact informationSource "Identität und Anschrift des konkreten Vermittlers sind mitgeteilt" n.identityAndAddress,
  fact informationSource "Register, Nummer und Einsichtsmöglichkeit sind soweit erforderlich mitgeteilt" n.registerNumberAndAccessAsRequired,
  fact informationSource "Bindung und Namen der Darlehensgeber sind soweit erforderlich mitgeteilt" n.tiesAndNamesAsRequired,
  fact informationSource "Verfügbarkeit von Beratungsleistungen ist mitgeteilt" n.availabilityOfAdvice,
  fact informationSource "Berechnungsmethode ist bei noch unbekannter Vergütungshöhe mitgeteilt" n.methodOfFeeCalculationIfAmountUnknown,
  fact informationSource "Beschwerdeverfahren und möglicher außergerichtlicher Zugang sind mitgeteilt" n.complaintsAndAvailableOutOfCourtRemedies,
  fact informationSource "Provisionen oder Anreize sind mit Betrag oder vorgeschriebenem Hinweis auf späteres ESIS-Merkblatt mitgeteilt"
    n.inducementsAmountOrLaterEsisNotice,
  n.beforeEarlierWork c]

structure GeneralNotice where
  ref : Reference
  publicInformationRecord : String
  freelyAvailableAtAllTimes : Evidence := .unknown
  mediumChosenByConsumer : Evidence := .unknown
  businessPremisesPaperRequirementMet : Evidence := .unknown
  informationIsClearAndCompleteForArticle247a : Evidence := .unknown
  concernsToleratedOverdraft : Evidence := .unknown
  assistanceCorrespondsToQualifyingRescheduling : Evidence := .unknown
  deriving Repr

def GeneralNotice.applicable (n : GeneralNotice) (c : Case) : Guard := .all [
  c.general,
  if n.ref == c.ref then .top else gap informationSource "Allgemeine Produktinformationen des genau bezeichneten Vermittlers",
  .deny (fact informationSource "Spezielle Duldung einer Überziehung im Sinne des § 505 BGB" n.concernsToleratedOverdraft),
  c.protectedFunding fun f =>
    match f with
    | .loan x => x.withinScope .egbgb247aTwo
    | .assistance _ =>
      .deny (fact informationSource "Die Finanzierungshilfe entspricht der in Art. 247a § 2 Abs. 3 EGBGB erfassten Umschuldung"
        n.assistanceCorrespondsToQualifyingRescheduling)]

def GeneralNotice.complete (n : GeneralNotice) (c : Case) : Guard := .all [
  n.applicable c,
  .check "Allgemeine Produktangaben besitzen eine bestimmte Fassung" !n.publicInformationRecord.isEmpty,
  fact informationSource "Allgemeine Angaben stehen jederzeit unentgeltlich zur Verfügung" n.freelyAvailableAtAllTimes,
  fact informationSource "Papier oder anderer dauerhafter Träger entspricht der Wahl des Verbrauchers" n.mediumChosenByConsumer,
  fact informationSource "In den Geschäftsräumen steht das vorgeschriebene Papierformat zur Verfügung" n.businessPremisesPaperRequirementMet,
  fact informationSource "Allgemeine Pflichtangaben sind klar und verständlich sowie im bezeichneten Umfang vollständig"
    n.informationIsClearAndCompleteForArticle247a]

inductive BrokerCapacity where
  | principalBroker | supplier (suppliesGoodsOrServices : Evidence) (worksOnlyInSubordinateManner : Evidence)
  | unknown | disputed
  deriving Repr

def BrokerCapacity.subordinateException (f : BrokerCapacity) (c : Case) : Guard := .all [
  c.general,
  match f with
  | .supplier actual subordinate => .all [
    fact subordinateSource "Unternehmer ist Warenlieferant oder Dienstleistungserbringer" actual,
    fact subordinateSource "Vermittlung wird nur in untergeordneter Funktion durchgeführt" subordinate]
  | .principalBroker => fact subordinateSource "Vermittler handelt lediglich untergeordnet als Warenlieferant oder Dienstleistungserbringer" .no
  | .unknown => gap subordinateSource "Untergeordnete Funktion als Waren- oder Dienstleistungsanbieter"
  | .disputed => fact subordinateSource "Untergeordnete Funktion des Leistungserbringers ist streitig" .disputed]

def correspondingDuty (c : Case) (role : BrokerCapacity) (part : ConsumerLoanScope.InformationPart) : Guard := .all [
  c.applies,c.protectedFunding (fun f => f.rule491a part),
  match part with
  | .basic | .draft => .deny (role.subordinateException c)
  | _ => .top]

end GermanLegalLean.BGB.LoanBrokerageInformation
