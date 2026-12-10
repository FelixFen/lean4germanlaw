import GermanLegalLean.Statutes.BGB.LinkedTravelServices

namespace GermanLegalLean.BGB.LinkedTravelInstructions

open LinkedTravelServices (Case Route contractBound)
open PackageTravelContracts (fact gap)
open PackageTravelChangeEvidence (Declaration orderedAfter)
open LinkedOnlineTravel (ServiceContract evidenceTimeline)
open LeaseNoticeEvidence (Access)
open Obligations (Datum)
open PerformanceBreach (Occurrence)

abbrev informationSource := "bgb.651w.2.1.linked-travel-information-under-article-251"
abbrev notificationSource := "bgb.651w.5.1.other-trader-notifies-successful-conclusion"
abbrev representativeSource := "bgb.651w.5.2.no-notification-if-mediator-concluded-as-representative"

def deliveredAt (d : Declaration) (context : Case) (transaction fromParty toParty source : String) :
    Guard × Option Tick :=
  let (arrived,when) := Access.recorded d.access d.issued.name toParty context.trip.asOf source
  let stamp := match d.access with
    | some (.assessed f) => if f.declaration == d.issued.name && f.addressee == toParty &&
           f.assignmentLegallyEstablished == Evidence.yes && f.stamp.occurred == Evidence.yes then some f.stamp else none
    | some (.fromReceipt f) => if f.asOf ≤ context.trip.asOf then f.toStamp? d.issued.name toParty else none
    | none => none
  let g := Guard.all [
    .check "Mitteilung ist der konkreten Buchungsakte und den vorgesehenen Parteien zugeordnet"
      (d.contract == transaction && d.sender == fromParty && d.recipient == toParty &&
        !fromParty.isEmpty && !toParty.isEmpty && !d.issued.name.isEmpty),
    d.issued.observed context.trip.asOf "Tatsächlich abgegebene Mitteilung" [source],
    fact source "Mitteilung ist der bezeichneten Person rechtlich zuzurechnen" d.legallyAttributedToSender,arrived,
    match stamp with
    | some access =>
      if access.madeAt == d.issued.atTime then .top
      else fact source "Zugangsbeleg und Mitteilungsakte weisen demselben Vorgang verschiedene Abgabezeiten zu" .disputed
    | none => gap source "Der konkret zugeordnete Zeitpunkt der Übermittlung ist festgestellt"]
  (g,if g.established then when else none)

inductive Annex where
  | fourteen | fifteen | sixteen | seventeen
  deriving BEq, Repr

inductive ContactMode where
  | physicallyPresent | online | neitherPhysicalNorOnline | unknown | disputed
  deriving Repr

inductive ReturnCarrier where
  | established (transport : ServiceContract) (ownReturnTransportIncluded : Evidence)
  | noSuchCarrier (expresslyAssessed : Evidence)
  | unknown | disputed
  deriving Repr

def ReturnCarrier.qualifies (r : ReturnCarrier) (context : Case) (decisive : Occurrence)
    (concludedBeforeStatementAtSharedMarker noEarlierOwnContract : Evidence) : Guard :=
  match r with
  | .established b transport =>
    let bound := Guard.all [
      contractBound b context informationSource,
      .check "Beförderer ist der Vermittler und schuldet die Leistung selbst" (b.provider == context.mediator),
      b.performance.hasType context.trip .transport,
      fact informationSource "Eigener Beförderungsvertrag umfasst die Rückbeförderung" transport]
    let hasOtherEarlier := fact informationSource "Ein anderer eigener Rückbeförderungsvertrag war beim maßgeblichen Zeitpunkt bereits geschlossen"
      (match noEarlierOwnContract with | .yes => .no | .disputed => .disputed | _ => .unknown)
    if bound.established false then gap informationSource "Der herangezogene Beförderungsvertrag muss der konkret geprüften Buchung zugeordnet sein"
    else .all [bound,evidenceTimeline [b.concluded,decisive] informationSource,
      if b.concluded.atTime < decisive.atTime then .top
      else if b.concluded.atTime == decisive.atTime then
        if b.concluded.name == decisive.name then
          fact informationSource "Eigenständiger Beförderungsvertrag und maßgebliche Reisendenerklärung sind widersprüchlich als dasselbe Ereignis bezeichnet" .disputed
        else if concludedBeforeStatementAtSharedMarker == .no then hasOtherEarlier
        else fact informationSource "Eigener Rückbeförderungsvertrag war bei gleicher Zeitmarke vor der maßgeblichen Erklärung abgeschlossen"
          concludedBeforeStatementAtSharedMarker
      else hasOtherEarlier]
  | .noSuchCarrier assessed =>
    .deny (fact informationSource "Die rechtliche Prüfung schließt einen eigenen Beförderungsvertrag mit Rückbeförderung aus"
      (if assessed == .no then .unknown else assessed))
  | .unknown => gap informationSource "Eigene Beförderung des Vermittlers mit vertraglich geschuldeter Rückfahrt"
  | .disputed => fact informationSource "Eigene Rückbeförderungspflicht des Vermittlers ist streitig" .disputed

def Annex.forRoute (r : Route) (carrier : Bool) : Annex :=
  match r,carrier with
  | .singleContact _,true => .fourteen
  | .targeted _,true => .fifteen
  | .singleContact _,false => .sixteen
  | .targeted _,false => .seventeen

inductive InformationForm where
  | standardForm (pattern : Annex)
  | adaptedToTheSituation (pattern : Annex)
  deriving Repr

def InformationForm.matches (f : InformationForm) (r : Route) (m : ContactMode) (carrier : Bool) : Guard :=
  let form := Annex.forRoute r carrier
  let adapted := match f with | .adaptedToTheSituation chosen => chosen == form | .standardForm _ => false
  let standard := match f with | .standardForm chosen => chosen == form | .adaptedToTheSituation _ => false
  match m with
  | .online => .check "Bei Onlinevermittlung ist das genau einschlägige Formblatt bereitgestellt" standard
  | .neitherPhysicalNorOnline => .check "Bei weder körperlicher noch digitaler Vermittlung sind die einschlägigen Angaben situationsgerecht bereitgestellt" adapted
  | .physicallyPresent => match r with
    | .singleContact _ => .all [
      .assumed "Das geprüfte Leseprofil bezieht Art. 251 § 2 Satz 2 EGBGB bei persönlicher Vermittlung auf die jeweils in Buchstabe b genannte gezielte Folgekonstellation"
        true [informationSource],
      .check "Für den einzelnen körperlichen Kontakt wurde das einschlägige Formblatt verwendet" standard]
    | .targeted _ => .check "Bei gezielter Folgekonstellation in gleichzeitiger Anwesenheit sind die Angaben des einschlägigen Formulars situationsgerecht bereitgestellt" adapted
  | .unknown => gap informationSource "Physische, digitale oder sonstige Vermittlungssituation für die Formprüfung"
  | .disputed => fact informationSource "Art der Vermittlungssituation ist streitig" .disputed

structure DecisiveStatement where
  contract : ServiceContract
  statement : Occurrence
  leadsToThisContractAndCompletesTheLinkedBooking : Evidence := .unknown
  partneringContractBeforeThisAtSharedMarker : Evidence := .unknown
  anEarlierPairWasCompletedAtSharedMarker : Evidence := .unknown
  deriving Repr

def DecisiveStatement.bound (d : DecisiveStatement) (r : Route) (context : Case) : Guard := .all [
  r.involves context d.contract,
  match r with
  | .targeted linked =>
    .check "Im gezielten Vermittlungsweg ist die Erklärung zum konkret vermittelten weiteren Vertrag maßgeblich"
      (d.contract.id == linked.second.id)
  | .singleContact scene => scene.completedBy context d.contract d.partneringContractBeforeThisAtSharedMarker
      d.anEarlierPairWasCompletedAtSharedMarker informationSource,
  .check "Zum vermittelten Vertrag führende Erklärung ist konkret bezeichnet" !d.statement.name.isEmpty,
  d.statement.observed context.trip.asOf "Vertragserklärung des Reisenden zum maßgeblichen Folgevertrag" [informationSource],
  evidenceTimeline [d.statement,d.contract.concluded] informationSource,
  .check "Die zugeordnete Verbraucherklärung ist spätestens bei Abschluss des bezeichneten Vertrags abgegeben"
    (d.statement.atTime ≤ d.contract.concluded.atTime),
  fact informationSource "Die konkrete Erklärung führt zum Abschluss, der die Vermittlung im Sinne von § 651w vervollständigt"
    d.leadsToThisContractAndCompletesTheLinkedBooking]

structure PrecontractInformation where
  communication : Declaration
  decisive : DecisiveStatement
  carrier : ReturnCarrier
  contactMode : ContactMode
  form : InformationForm
  contentsCorrectAndCompleteForSelectedAnnex : Evidence := .unknown
  clear : Evidence := .unknown
  understandable : Evidence := .unknown
  prominent : Evidence := .unknown
  receivedEarlierAtSharedMarker : Evidence := .unknown
  carrierContractConcludedBeforeStatementAtSharedMarker : Evidence := .unknown
  noOtherReturnContractHadBeenConcluded : Evidence := .unknown
  deriving Repr

def PrecontractInformation.deliveryTimely (p : PrecontractInformation) (r : Route) (context : Case) : Guard :=
  let (reached,when) := deliveredAt p.communication context context.combination context.mediator context.trip.traveller informationSource
  .all [p.decisive.bound r context,reached,
    evidenceTimeline [p.communication.issued,p.decisive.statement,p.decisive.contract.concluded] informationSource,
    match when with
    | some disclosed =>
      if p.communication.issued.name == p.decisive.statement.name then
        fact informationSource "Auskunft und später abzugebende Vertragserklärung verwenden dieselbe Ereigniskennung" .disputed
      else if disclosed == p.decisive.statement.atTime then
        fact informationSource "Angaben wurden bei gleicher Zeitmarke vor Abgabe der entscheidenden Vertragserklärung verfügbar"
          p.receivedEarlierAtSharedMarker
      else .check "Unterrichtung lag vor Abgabe der für den Folgevertrag entscheidenden Erklärung"
        (disclosed < p.decisive.statement.atTime)
    | none => gap informationSource "Rechtlich zugeordneter Zugang der vorvertraglichen Information"]

def PrecontractInformation.fulfilled (p : PrecontractInformation) (r : Route) (context : Case) : Guard :=
  let carrier := p.carrier.qualifies context p.decisive.statement
    p.carrierContractConcludedBeforeStatementAtSharedMarker p.noOtherReturnContractHadBeenConcluded
  .all [
    p.deliveryTimely r context,
    fact informationSource "Angaben werden klar erteilt" p.clear,
    fact informationSource "Angaben werden verständlich erteilt" p.understandable,
    fact informationSource "Angaben werden hervorgehoben erteilt" p.prominent,
    fact informationSource "Die Angaben des ausgewählten Musters sind für diese Vermittlung vollständig und zutreffend"
      p.contentsCorrectAndCompleteForSelectedAnnex,
    .any [.all [carrier,p.form.matches r p.contactMode true],
      .all [.deny carrier,p.form.matches r p.contactMode false]]]

structure OtherTraderReport where
  contract : ServiceContract
  mediatorClosedAsRepresentativeOfThatTrader : Evidence := .unknown
  communication : Option Declaration := none
  confirmsExactlyThisSuccessfulConclusion : Evidence := .unknown
  issuedAfterConclusionAtSharedMarker : Evidence := .unknown
  deriving Repr

def OtherTraderReport.caseBound (p : OtherTraderReport) (r : Route) (context : Case) : Guard := .all [
  r.involves context p.contract,
  .check "Der konkrete Vertrag ist mit einem anderen Unternehmer zustande gekommen"
    (p.contract.provider != context.mediator)]

def OtherTraderReport.exempt (p : OtherTraderReport) (r : Route) (context : Case) : Guard := .all [
  p.caseBound r context,
  fact representativeSource "Der Vermittler hat genau diesen Vertrag als Vertreter dieses anderen Unternehmers geschlossen"
    p.mediatorClosedAsRepresentativeOfThatTrader]

def OtherTraderReport.owed (p : OtherTraderReport) (r : Route) (context : Case) : Guard := .all [
  p.caseBound r context,
  .deny (fact representativeSource "Der erfolgreiche Vertrag wurde vom Vermittler als Vertreter des anderen Unternehmers geschlossen"
    p.mediatorClosedAsRepresentativeOfThatTrader)]

def OtherTraderReport.complied (p : OtherTraderReport) (r : Route) (context : Case) : Guard := .all [
  p.owed r context,
  match p.communication with
  | none => gap notificationSource "Tatsächliche Unterrichtung des Vermittlers durch den konkreten anderen Unternehmer"
  | some d => .all [
    (deliveredAt d context p.contract.id p.contract.provider context.mediator notificationSource).1,
    orderedAfter notificationSource "Unterrichtung folgt auf den konkreten Abschluss"
      p.contract.concluded d.issued p.issuedAfterConclusionAtSharedMarker,
    fact notificationSource "Mitteilung betrifft gerade diesen erfolgreichen Abschluss mit dem Reisenden"
      p.confirmsExactlyThisSuccessfulConclusion]]

end GermanLegalLean.BGB.LinkedTravelInstructions
