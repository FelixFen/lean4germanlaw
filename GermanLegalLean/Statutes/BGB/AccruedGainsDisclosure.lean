import GermanLegalLean.Statutes.BGB.AccruedGainsInventory

namespace GermanLegalLean.BGB.AccruedGainsDisclosure

open FamilySupport MaritalPropertyAdministration AccruedGainsValuation
open MarriageImpediments (Key)
open KinshipAndParentage (Event)
open UsufructEstablishmentAndDuties (RecordingOffice)
open AccruedGainsInventory (ExpertTarget)

abbrev separationDisclosureSource := "bgb.1379.1.1.1.disclosure-as-of-separation-on-termination-or-application"
abbrev calculationDisclosureSource := "bgb.1379.1.1.2.disclosure-for-opening-and-closing-balances"
abbrev supportingDocumentsSource := "bgb.1379.1.2.evidence-on-request"
abbrev participationSource := "bgb.1379.1.3.participation-in-inventory-preparation"
abbrev valuationSource := "bgb.1379.1.3.request-valuations-of-assets-and-liabilities"
abbrev officialInventorySource := "bgb.1379.1.4.request-official-inventory-at-own-cost"
abbrev livingApartSource := "bgb.1379.2.1.disclosure-as-of-separation-while-living-apart"
abbrev continuedRightsSource := "bgb.1379.2.2.supporting-rights-apply-correspondingly"

inductive ApplicationKind where
  | divorce | annulment | earlySettlementUponEarlyTermination | earlyTermination
  deriving Repr

def ApplicationKind.label : ApplicationKind → String
  | .divorce => "Scheidung"
  | .annulment => "Aufhebung der Ehe"
  | .earlySettlementUponEarlyTermination => "vorzeitiger Ausgleich bei vorzeitiger Aufhebung der Zugewinngemeinschaft"
  | .earlyTermination => "vorzeitige Aufhebung der Zugewinngemeinschaft"

structure Application where
  marriage : Key
  caseId : String
  applicant : String
  kind : ApplicationKind
  filed : Event
  procedurallyQualifiesAtReview : Evidence := .unknown
  deriving Repr

def Application.appliesAt (a : Application) (s : Schedule) (source : String) (atTime : Tick) : Guard := .all [
  .check "Antrag ist dieser Ehe und einem der beiden Ehegatten zugeordnet"
    (a.marriage == s.scope.marriage && a.marriage.contains a.applicant && !a.caseId.isEmpty),
  a.filed.byCutoff source s!"Antrag auf {a.kind.label}" atTime,
  (match a.filed.time with
  | some filedAt => .check "Der Antrag ist seit Eintritt in den bezeichneten Güterstand gestellt" (s.entryAt ≤ filedAt)
  | none => gap source "Zeitpunkt der maßgeblichen Antragstellung ist bestimmt"),
  fact source "Der konkret zugeordnete Antrag ist im Prüfzeitraum für den Auskunftsanspruch maßgebend" a.procedurallyQualifiesAtReview]

def Application.applies (a : Application) (s : Schedule) (source : String) : Guard :=
  a.appliesAt s source s.regime.marriage.asOf

inductive ApplicationRecord where
  | recorded (application : Application) (checkedForOtherApplications : Evidence)
  | noneApplicable (recordComplete : Evidence)
  | unknown | disputed
  deriving Repr

def ApplicationRecord.appliesAt (r : ApplicationRecord) (s : Schedule) (source : String) (atTime : Tick) : Guard :=
  match r with
  | .recorded a checked =>
    let known := a.appliesAt s source atTime
    if known.established false && checked != .yes then
      if checked == .disputed then fact source "Die übrige Verfahrensakte ist streitig" .disputed
      else gap source "Weitere maßgebliche Verfahrensanträge sind geprüft"
    else known
  | .noneApplicable .yes => fact source "Ein gesetzlich bezeichneter Antrag liegt vor" .no
  | .noneApplicable .disputed | .disputed => fact source "Der maßgebliche Verfahrensantrag ist streitig" .disputed
  | _ => gap source "Die gesetzlich bezeichneten Verfahrensanträge sind für dieselbe Ehe geprüft"

def ApplicationRecord.applies (r : ApplicationRecord) (s : Schedule) (source : String) : Guard :=
  r.appliesAt s source s.regime.marriage.asOf

structure SeparationFacts where
  marriage : Key
  separation : Event
  legalTimeOfSeparation : Evidence := .unknown
  livingApartAtReview : Evidence := .unknown
  marriageLegallyExistsAtReview : Evidence := .unknown
  deriving Repr

def SeparationFacts.identifiedAt (f : SeparationFacts) (s : Schedule) (source : String) (atTime : Tick) : Guard := .all [
  .check "Trennung betrifft dieselbe Ehe" (f.marriage == s.scope.marriage),
  f.separation.byCutoff source "Die maßgebliche Trennung ist zeitlich festgestellt" atTime,
  (match f.separation.time with
  | some separatedAt => .check "Die Trennung betrifft bereits verheiratete Personen" (s.regime.marriedAt ≤ separatedAt)
  | none => gap source "Beginn des rechtlich maßgeblichen Getrenntlebens ist zeitlich festgestellt"),
  fact source "Der bezeichnete Zeitpunkt betrifft den rechtlich maßgeblichen Beginn der für diese Auskunft betrachteten Trennungsphase"
    f.legalTimeOfSeparation]

def SeparationFacts.identified (f : SeparationFacts) (s : Schedule) (source : String) : Guard :=
  f.identifiedAt s source s.regime.marriage.asOf

def SeparationFacts.apart (f : SeparationFacts) (s : Schedule) : Guard :=
  let marriage := match s.cutoff with
    | .divorceProceeding .. =>
      if (s.finish livingApartSource).established then
        if f.marriageLegallyExistsAtReview == .yes then .disputed else .no
      else f.marriageLegallyExistsAtReview
    | _ => f.marriageLegallyExistsAtReview
  .all [f.identified s livingApartSource,
    fact livingApartSource "Die Ehe besteht im maßgeblichen Prüfzeitpunkt" marriage,
    fact livingApartSource "Die Ehegatten leben im Prüfzeitpunkt im rechtlich maßgeblichen Sinn getrennt"
      f.livingApartAtReview]

inductive Subject where
  | separation
  | calculation (positions : String) (relevantForOpeningOrClosingBalance : Evidence)
  deriving Repr

structure DisclosureReview where
  schedule : Schedule
  caseId : String
  requester : String
  respondingSpouse : String
  subject : Subject
  applications : ApplicationRecord
  separation : SeparationFacts
  deriving Repr

def DisclosureReview.parties (d : DisclosureReview) (source : String) : Guard := .all [
  d.schedule.start source,
  .check "Auskunftsanspruch und beide Ehegatten derselben Ehe sind konkret bezeichnet"
    (!d.caseId.isEmpty && d.schedule.scope.person == d.respondingSpouse &&
      d.schedule.scope.marriage.contains d.requester && d.requester != d.respondingSpouse)]

def DisclosureReview.endedOrFiledAt (d : DisclosureReview) (source : String) (atTime : Tick) : Guard :=
  .any [
    .all [d.schedule.termination.equalizationApplies d.schedule.regime,
      d.schedule.termination.ended.byCutoff source "Der Güterstand war zu diesem Zeitpunkt bereits beendet" atTime],
    d.applications.appliesAt d.schedule source atTime]

def DisclosureReview.endedOrFiled (d : DisclosureReview) (source : String) : Guard :=
  d.endedOrFiledAt source d.schedule.regime.marriage.asOf

def DisclosureReview.underFirstParagraphAt (d : DisclosureReview) (atTime : Tick) : Guard :=
  let source := match d.subject with
    | .separation => separationDisclosureSource
    | .calculation .. => calculationDisclosureSource
  .all [d.parties source,d.endedOrFiledAt source atTime,
    match d.subject with
    | .separation => d.separation.identifiedAt d.schedule source atTime
    | .calculation positions relevant => .all [
        .check "Der geforderte Bestand an Vermögens- und Schuldpositionen ist bezeichnet" !positions.isEmpty,
        fact source "Der verlangte Bestand ist für die Berechnung des Anfangs- oder Endvermögens erheblich" relevant]]

def DisclosureReview.underFirstParagraph (d : DisclosureReview) : Guard :=
  d.underFirstParagraphAt d.schedule.regime.marriage.asOf

def DisclosureReview.underSecondParagraphAt (d : DisclosureReview) (atTime : Tick) : Guard :=
  match d.subject with
  | .separation =>
    let current := d.separation.apart d.schedule
    .all [d.parties livingApartSource,d.separation.identifiedAt d.schedule livingApartSource atTime,
      if atTime == d.schedule.regime.marriage.asOf || current.established then current
      else .any [current,gap livingApartSource "Für einen früheren Stichtag fehlen Belege zum Fortbestand der Ehe und zur damaligen Trennungsphase"]]
  | .calculation .. => .bottom

def DisclosureReview.underSecondParagraph (d : DisclosureReview) : Guard :=
  d.underSecondParagraphAt d.schedule.regime.marriage.asOf

def DisclosureReview.canRequestAt (d : DisclosureReview) (atTime : Tick) : Guard :=
  .all [.check "Zeitpunkt des Auskunftsrechts liegt im geprüften Zeitraum" (atTime ≤ d.schedule.regime.marriage.asOf),
    .any [d.underFirstParagraphAt atTime,d.underSecondParagraphAt atTime]]

def DisclosureReview.canRequest (d : DisclosureReview) : Guard :=
  d.canRequestAt d.schedule.regime.marriage.asOf

def DisclosureReview.object (d : DisclosureReview) : String :=
  d.schedule.scope.marriage.marriage ++ " / " ++ d.caseId ++ " / " ++ d.requester ++ " gegen " ++ d.respondingSpouse

def DisclosureReview.rules (d : DisclosureReview) : List (Branch String) :=
  match d.subject with
  | .separation =>
    [emit "auskunft-zum-trennungszeitpunkt-bei-antrag-oder-gueterstandsende" d.object
      "Der bezeichnete Ehegatte kann die Auskunft über den Bestand zum Trennungszeitpunkt wegen des Güterstandsendes oder des gesetzlich erfassten Antrags verlangen."
      [separationDisclosureSource] d.underFirstParagraph d.separation.separation.time,
     emit "auskunft-zum-trennungszeitpunkt-waehrend-des-getrenntlebens" d.object
      "Der bezeichnete Ehegatte kann die Auskunft zum Trennungszeitpunkt aufgrund des bestehenden Getrenntlebens verlangen."
      [livingApartSource] d.underSecondParagraph d.separation.separation.time]
  | .calculation positions _ =>
    [emit "auskunft-ueber-die-berechnungswesentlichen-positionen" d.object
      s!"Der andere Ehegatte muss auf Verlangen die für die Berechnung relevanten Positionen offenlegen: {positions}."
      [calculationDisclosureSource] d.underFirstParagraph d.schedule.closingAt]

structure EvidenceRequest where
  disclosure : String
  requester : String
  recipient : String
  item : String
  made : Event
  requestsEvidenceForThisDisclosure : Evidence := .unknown
  deriving Repr

def EvidenceRequest.bound (r : EvidenceRequest) (d : DisclosureReview) : Guard := .all [
  .check "Beleganforderung betrifft denselben Auskunftsvorgang und genau diese beiden Ehegatten"
    (r.disclosure == d.caseId && r.requester == d.requester && r.recipient == d.respondingSpouse && !r.item.isEmpty),
  r.made.byCutoff supportingDocumentsSource "Die konkreten Belege wurden bis zum Prüfzeitpunkt angefordert" d.schedule.regime.marriage.asOf,
  fact supportingDocumentsSource "Es handelt sich um die zur konkreten Auskunft angeforderten Belege"
    r.requestsEvidenceForThisDisclosure]

def EvidenceRequest.rule (r : EvidenceRequest) (d : DisclosureReview) : Branch String :=
  let entitlement := match r.made.time with
    | some atTime => d.canRequestAt atTime
    | none => gap supportingDocumentsSource "Der Auskunftsanspruch muss im Zeitpunkt der bezeichneten Beleganforderung bestehen"
  emit "belege-fuer-diese-vermoegensauskunft-vorzulegen" (d.object ++ " / " ++ r.item)
    "Auf die zugeordnete Anforderung hin sind die bezeichneten Belege vorzulegen."
    [supportingDocumentsSource] (.all [r.bound d,entitlement]) r.made.time

structure InventoryRights where
  disclosure : String
  inventory : String
  forThisDisclosureUnder260 : Evidence := .unknown
  assetOrDebtToValue : ExpertTarget
  positionBelongsToInventory : Evidence := .unknown
  candidateOffice : RecordingOffice
  appointment : String
  officeCompetent : Evidence := .unknown
  deriving Repr

def InventoryRights.bound (i : InventoryRights) (d : DisclosureReview) (source : String) : Guard := .all [
  d.canRequest,
  .check "Das konkret bezeichnete Bestandsverzeichnis gehört zu genau dieser Auskunft"
    (i.disclosure == d.caseId && !i.inventory.isEmpty),
  fact source "Das bezeichnete Verzeichnis ist in diesem Verhältnis nach § 260 vorzulegen" i.forThisDisclosureUnder260]

def InventoryRights.valuation (i : InventoryRights) (d : DisclosureReview) : Guard := .all [
  i.bound d valuationSource,
  .check "Der Vermögensgegenstand oder die Verbindlichkeit, deren Wert zu ermitteln ist, ist ausdrücklich bezeichnet"
    !i.assetOrDebtToValue.id.isEmpty,
  fact valuationSource "Die zu bewertende Position gehört zum Bestand des Verzeichnisses" i.positionBelongsToInventory]

def InventoryRights.official (i : InventoryRights) (d : DisclosureReview) : Guard := .all [
  i.bound d officialInventorySource,
  .check "Die für die Aufnahme verlangte Stelle oder Person ist bezeichnet" !i.appointment.isEmpty,
  fact officialInventorySource "Die bezeichnete Stelle oder Person ist für die Aufnahme gerade dieses Verzeichnisses zuständig"
    i.officeCompetent]

def InventoryRights.rules (i : InventoryRights) (d : DisclosureReview) : List (Branch String) :=
  let who := d.object ++ " / " ++ i.inventory
  let officeLabel := match i.candidateOffice with
    | .authority => "die zuständige Behörde"
    | .officer => "einen zuständigen Beamten"
    | .notary => "einen zuständigen Notar"
  [emit "auskunftsberechtigter-kann-zuziehung-zur-aufnahme-verlangen" who
    "Der auskunftsberechtigte Ehegatte kann seine Zuziehung zur Aufnahme des bezeichneten Verzeichnisses verlangen."
    [participationSource] (i.bound d participationSource) none,
   emit "auskunftsberechtigter-kann-wertermittlung-verlangen" (who ++ " / " ++ i.assetOrDebtToValue.id)
    "Der auskunftsberechtigte Ehegatte kann die Ermittlung des Wertes der bezeichneten Position verlangen."
    [valuationSource] (i.valuation d) none,
   emit "amtliche-aufnahme-des-auskunftsverzeichnisses-auf-eigene-kosten" who
    s!"Der auskunftsberechtigte Ehegatte kann die Aufnahme durch {officeLabel} ({i.appointment}) auf seine Kosten verlangen."
    [officialInventorySource] (i.official d) none]

def DisclosureReview.assistanceBase (d : DisclosureReview) : Branch String :=
  emit "auskunft-beim-getrenntleben-mit-entsprechenden-nebenrechten" d.object
    "Für diese Auskunft über den Trennungsbestand beim Getrenntleben gelten Beleganforderung, Zuziehung und Wertermittlung sowie Aufnahme auf eigene Kosten entsprechend."
    [continuedRightsSource] d.underSecondParagraph d.separation.separation.time

end GermanLegalLean.BGB.AccruedGainsDisclosure
