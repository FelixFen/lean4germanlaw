import GermanLegalLean.Statutes.BGB.PackageTravelChangeEvidence

namespace GermanLegalLean.BGB.PackageTravelInformation

open PackageTravelContracts (Trip PackageBundle RegimeLimit fact gap)
open LinkedOnlineTravel (PackageBasis FirstBooking FollowUp LinkedProcess)
open Obligations (Datum)
open PerformanceBreach (Occurrence)
open PackageTravelInformationContents
open PackageTravelChangeEvidence (Booking)

abbrev mediatorSource := "bgb.651d.1.2.organiser-performance-also-satisfies-mediator-duty"
abbrev burdenSource := "bgb.651d.4.1.organiser-bears-proof-of-information"
abbrev remainderSource := "bgb.651d.5.2.other-information-rules-preserved"

inductive OfferBasis where
  | established (contract : PackageBasis)
  | proposedOrdinary (bundle : PackageBundle) (limits : RegimeLimit) (qualifiedOrganiserForOffer : Evidence)
  | proposedLink (firstOfferOnlineAndConfiguredForSection651c : Evidence)
  | proposedGuestSchool (scopeUnder651uEstablished : Evidence) (offeredByTheOrganiser : Evidence)
  deriving Repr

structure Offer where
  trip : String
  contract : String
  traveller : String
  organiser : String
  issued : Occurrence
  basis : OfferBasis
  subjectToPinnedEgbgb : Evidence := .unknown
  guestSchoolStay651u : Evidence := .unknown
  prospectiveLinkedOrganiserProvidesOwnService : Evidence := .unknown
  deriving Repr

def Offer.inScope (o : Offer) (t : Trip) : Guard := .all [
  t.inScope priorSource,
  .check "Bezeichnetes Reiseangebot betrifft genau diesen Vertrag, Reisenden und Unternehmer"
    (o.trip == t.id && o.traveller == t.traveller && o.organiser != t.traveller &&
      !o.contract.isEmpty && !o.organiser.isEmpty && !o.issued.name.isEmpty),
  o.issued.observed t.asOf "Reiseangebot wurde zur Verfügung gestellt" [priorSource],
  fact priorSource "Die zugeordnete EGBGB-Fassung ist auf dieses Reiseangebot zeitlich anwendbar" o.subjectToPinnedEgbgb,
  match o.basis with
  | .established b => .all [b.applies t,
      .check "Festgestellter Vertrag und vorvertragliches Angebot betreffen denselben Unternehmer"
        (b.contractId == o.contract && b.organiser == o.organiser)]
  | .proposedOrdinary b x qualified => .all [b.isPackage t,.deny (x.excludes t .ordinary),
      fact priorSource "Der bezeichnete Unternehmer bietet diesen Vertrag als Veranstalter an" qualified]
  | .proposedLink arranged =>
    fact specialSource "Der erste Online-Vorgang ist konkret für ein Buchungsverfahren nach § 651c eingerichtet und fällt in dessen Schutzbereich"
      arranged
  | .proposedGuestSchool scope organiser => .all [
      fact priorSource "Das bezeichnete Angebot fällt über § 651u Abs. 1 in den Anwendungsbereich" scope,
      fact priorSource "Die gesetzliche Zuordnung dieses Angebots zum Gastschulaufenthalt ist festgestellt"
        o.guestSchoolStay651u,
      fact priorSource "Dieser Anbieter ist bei dem Gastschulvertrag als Veranstalter vorgesehen" organiser]]

def Offer.linked (o : Offer) : Bool :=
  match o.basis with
  | .established (.linked _ _) | .proposedLink _ => true
  | _ => false

def Offer.form (o : Offer) : Datum Annex :=
  match o.guestSchoolStay651u with
  | .yes => if o.linked then .unknown else .found .guestSchool12
  | .no => if o.linked then .found .linked13 else .found .standard11
  | .unknown => .unknown
  | .disputed => .disputed

def Offer.formRequirement (o : Offer) (delivery : NoticeDelivery) : Guard := .all [
  (if o.linked && o.guestSchoolStay651u == .yes then
     .atom ⟨"Gesonderte Auslegung zum Verhältnis zwischen Art. 250 § 2 Abs. 2 und § 4 bei belegter Doppelzuordnung",
       .unknown,.interpretation,[priorSource,specialSource]⟩
   else .top),
  o.form.checked "Einschlägiges Formblatt nach Art. 250 § 2 oder § 4 ist bestimmt" [priorSource] fun annex =>
    delivery.sufficient annex priorSource]

def Offer.organiserHasOwnPerformance (o : Offer) : Guard :=
  match o.basis with
  | .established (.linked process _) =>
    .check "Der Veranstalter schuldet die erste Reiseleistung selbst"
      (process.first.trader == process.first.contract.provider)
  | .proposedLink _ =>
    fact specialSource "Der einrichtende Unternehmer soll im geplanten Onlinevorgang seine eigene Reiseleistung erbringen"
      o.prospectiveLinkedOrganiserProvidesOwnService
  | _ => .top

def sameConclusion (supplied determined : Occurrence) (source : String) : Guard :=
  if supplied.name == determined.name && supplied.atTime != determined.atTime then
    fact source "Zum selben Abschlussereignis liegen unterschiedliche Zeitmarken vor" .disputed
  else .check "Zeitmarke und Kennung stimmen mit dem Abschluss des rechtlich zugeordneten Vertrags überein"
    (supplied.name == determined.name && supplied.atTime == determined.atTime)

private def linkedSlot (l : LinkedProcess) (b : FollowUp) (t : Trip) : Guard :=
  .any (l.followUps.map fun selected => .all [
    .check "Zuordnung aus dem Onlinevorgang betrifft den bezeichneten Datenempfänger und Vertrag"
      (selected.contract.id == b.contract.id && selected.contract.provider == b.contract.provider &&
        selected.contract.performance.id == b.contract.performance.id),
    selected.joinsGroup l.first t,
    sameConclusion b.contract.concluded selected.contract.concluded specialSource])

def linkedRecipient (l : LinkedProcess) (b : FollowUp) (o : Offer) (t : Trip) : Guard := .all [
  o.inScope t,
  .check "Der Empfänger gehört zum geprüften Online-Vorgang des bezeichneten Veranstalters"
    (o.linked && l.first.trader == o.organiser && l.first.contract.id == o.contract),
  l.asOrganiser t,
  linkedSlot l b t,
  (match o.basis with
   | .established (.linked canonical _) => .all [
       sameConclusion l.first.contract.concluded canonical.first.contract.concluded specialSource,
       linkedSlot canonical b t]
   | _ => .top),
  b.joinsGroup l.first t]

inductive Informant where
  | organiser
  | linkedServiceProvider (linked : LinkedProcess) (ownBooking : FollowUp)
  deriving Repr

def Informant.actor (i : Informant) (o : Offer) : String :=
  match i with
  | .organiser => o.organiser
  | .linkedServiceProvider _ b => b.contract.provider

def Informant.bound (i : Informant) (o : Offer) (t : Trip) : Guard :=
  match i with
  | .organiser => o.inScope t
  | .linkedServiceProvider l b => linkedRecipient l b o t

def Informant.contract (i : Informant) (o : Offer) : String :=
  match i with
  | .organiser => o.contract
  | .linkedServiceProvider _ b => b.contract.id

def Informant.actualConclusion (i : Informant) (o : Offer) : Option Occurrence :=
  match i,o.basis with
  | .organiser,.established (.ordinary c _ _) => some c.concluded
  | .organiser,.established (.linked process _) => some process.first.contract.concluded
  | .organiser,_ => none
  | .linkedServiceProvider _ b,_ => some b.contract.concluded

def Informant.ownItems (i : Informant) (o : Offer) (own : Evidence) : Guard :=
  if !o.linked then .top
  else .all [
    (match i with
     | .organiser => o.organiserHasOwnPerformance
     | .linkedServiceProvider _ _ => .top),
    fact specialSource "Diese Angabe betrifft die eigene Leistung des auskunftspflichtigen Unternehmers" own]

structure TravellerDeclaration where
  contract : String
  traveller : String
  made : Occurrence
  legallyOperativeOfferOrAcceptance : Evidence := .unknown
  deriving Repr

def TravellerDeclaration.bound (d : TravellerDeclaration) (o : Offer) (t : Trip) (informant : Informant := .organiser) :
    Guard := .all [
  .check "Vertragserklärung betrifft dieses Angebot und stammt vom bezeichneten Reisenden"
    (d.contract == informant.contract o && d.traveller == o.traveller && d.traveller == t.traveller && !d.made.name.isEmpty),
  d.made.observed t.asOf "Reisender hat die maßgebliche Vertragserklärung abgegeben" [priorSource],
  fact priorSource "Die bezeichnete Erklärung bindet rechtlich als Angebot oder Annahme dieses Vertrags"
    d.legallyOperativeOfferOrAcceptance,
  (match informant.actualConclusion o with
   | none => .top
   | some concluded => .all [
       LinkedOnlineTravel.evidenceTimeline [d.made,concluded] priorSource,
       .check "Die Vertragserklärung wird spätestens beim tatsächlichen Schluss dieser Buchung abgegeben"
         (d.made.atTime ≤ concluded.atTime)])]

structure Communication where
  contract : String
  sender : String
  traveller : String
  receipt : Occurrence
  contentConcernsThisTripAndRecipient : Evidence := .unknown
  beforeDeclarationAtEqualMark : Evidence := .unknown
  deriving Repr

def Communication.between (m : Communication) (o : Offer) (t : Trip) (party source : String)
    (ownContract : Option String := none) : Guard := .all [
  .check "Mitteilung ist demselben Angebot, Unternehmer und Reisenden zugeordnet"
    (m.contract == ownContract.getD o.contract && m.sender == party && m.traveller == o.traveller && !m.receipt.name.isEmpty),
  m.receipt.observed t.asOf "Einschlägige Unterrichtung ging dem Reisenden zu" [source],
  fact source "Mitteilung betrifft das konkrete Angebot und den bezeichneten Adressaten" m.contentConcernsThisTripAndRecipient]

def Communication.before (m : Communication) (o : Offer) (t : Trip) (d : TravellerDeclaration) (i : Informant)
    (source : String) :
    Guard := .all [
  m.between o t (i.actor o) source (some (i.contract o)),d.bound o t i,
  (if m.receipt.name == d.made.name then
     fact source "Unterrichtung des Unternehmers und Erklärung des Reisenden tragen dieselbe Ereigniskennung" .disputed
   else if m.receipt.atTime == d.made.atTime then
     fact source "Bei gleicher Zeitmarke erfolgte die Unterrichtung nach eigenständigem Befund vor Abgabe der Erklärung"
       m.beforeDeclarationAtEqualMark
   else .check "Unterrichtung geht vor Abgabe der Vertragserklärung zu" (m.receipt.atTime < d.made.atTime))]

inductive ChangeRecord where
  | noRelevantChange (confirmed : Evidence)
  | notified (notice : Communication) (contractWasConcluded : Occurrence)
      (suppliesEveryChangedDetail : Evidence) (quality : PresentationQuality)
  | unknown | disputed
  deriving Repr

def ChangeRecord.informed (c : ChangeRecord) (o : Offer) (t : Trip) (i : Informant) : Guard :=
  match c with
  | .noRelevantChange checked =>
    fact priorSource "Für diesen Zeitraum blieben die vorvertraglichen Informationen unverändert" checked
  | .notified notice concluded details quality => .all [
    notice.between o t (i.actor o) priorSource (some (i.contract o)),
    concluded.observed t.asOf "Zugeordneter Vertragsschluss" [priorSource],
    (match i.actualConclusion o with
     | none => gap priorSource "Der Zeitpunkt des Vertragsschlusses ist für die jeweilige Leistung eigenständig belegt"
     | some determined => sameConclusion concluded determined priorSource),
    .check "Alle Änderungen werden vor dem maßgeblichen Vertragsschluss mitgeteilt"
      (notice.receipt.atTime < concluded.atTime),
    fact priorSource "Diese Mitteilung enthält alle Änderungen der vorvertraglichen Angaben" details,
    quality.explained priorSource]
  | .unknown => gap priorSource "Änderungen vorvertraglicher Angaben und deren Unterrichtung sind geprüft"
  | .disputed => fact priorSource "Änderung und Unterrichtung sind streitig" .disputed

structure Notice where
  original : Communication
  quality : PresentationQuality
  form : NoticeDelivery
  information : List (ItemEvidence Topic)
  changes : ChangeRecord
  organiserItemsConcernOwnPerformance : Evidence := .unknown
  deriving Repr

def Notice.owed (o : Offer) (t : Trip) : Guard := o.inScope t

def Notice.fulfilled (n : Notice) (o : Offer) (t : Trip) (d : TravellerDeclaration) : Guard := .all [
  Notice.owed o t,n.original.before o t d .organiser priorSource,n.quality.explained priorSource,
  o.formRequirement n.form,
  (if !o.linked then .all [precontractItems n.information priorSource,n.changes.informed o t .organiser]
   else .any [
     .deny o.organiserHasOwnPerformance,
     .all [Informant.ownItems .organiser o n.organiserItemsConcernOwnPerformance,
       precontractItems n.information specialSource,n.changes.informed o t .organiser]])]

def Notice.alsoSatisfiesMediator (n : Notice) (o : Offer) (t : Trip) (d : TravellerDeclaration)
    (intermediary : String) (sameMediatedContract : Evidence) : Guard := .all [
  n.fulfilled o t d,
  .check "Reisevermittler für diese Unterrichtung ist bezeichnet und vom Veranstalter unterschieden"
    (!intermediary.isEmpty && intermediary != o.organiser && intermediary != t.traveller),
  fact mediatorSource "Der andere Unternehmer ist rechtlich Reisevermittler gerade dieses Angebots" sameMediatedContract]

inductive ChargeBasis where
  | exactAmount (amountCents : Nat) (statedAccurately : Evidence)
  | typeOfCost (category : String) (amountNotDeterminableBeforeContract : Evidence) (typeStatedAccurately : Evidence)
  | absent | unknown | disputed
  deriving Repr

def ChargeBasis.disclosed : ChargeBasis → Guard
  | .exactAmount amount accurate =>
    fact costSource s!"Zusatzbetrag von {amount} Cent wurde zutreffend vorab mitgeteilt" accurate
  | .typeOfCost category indeterminate accurate => .all [
    .check "Art der möglichen Mehrkosten ist konkret bezeichnet" !category.isEmpty,
    fact costSource "Höhe der Mehrkosten ließ sich vor Vertragsschluss nicht bestimmen" indeterminate,
    fact costSource "Die in Betracht kommende Art der Mehrkosten wurde zutreffend genannt" accurate]
  | .absent => fact costSource "Der Reisende wurde über diese Zusatzkosten unterrichtet" .no
  | .unknown => gap costSource "Bezifferte Kosten oder zunächst nur bestimmbare Art möglicher Mehrkosten"
  | .disputed => fact costSource "Unterrichtung zu den konkret verlangten Kosten ist streitig" .disputed

structure AdditionalCharge where
  fee : String
  notice : Communication
  quality : PresentationQuality
  basis : ChargeBasis
  actuallyCoversThisFee : Evidence := .unknown
  withinInformantsOwnServiceForLinkedBooking : Evidence := .unknown
  informant : Informant := .organiser
  deriving Repr

def AdditionalCharge.canBurdenTraveller (a : AdditionalCharge) (o : Offer) (t : Trip)
    (d : TravellerDeclaration) : Guard := .all [
  a.informant.bound o t,.check "Genau diese zusätzliche Gebühr, dieses Entgelt oder diese Kostenposition ist bezeichnet" !a.fee.isEmpty,
  a.notice.before o t d a.informant costSource,a.quality.explained costSource,
  a.informant.ownItems o a.withinInformantsOwnServiceForLinkedBooking,
  fact costSource "Die Mitteilung erfasst genau die geprüfte zusätzliche Gebühr oder Kostenposition" a.actuallyCoversThisFee,
  a.basis.disclosed]

structure Term where
  content : String
  topic : Topic
  disclosure : Communication
  statedUnderSection3 : Evidence := .unknown
  expressAgreementOtherwiseForThisTerm : Evidence := .unknown
  withinInformantsOwnServiceForLinkedBooking : Evidence := .unknown
  informant : Informant := .organiser
  deriving Repr

def Term.incorporated (a : Term) (o : Offer) (t : Trip) (d : TravellerDeclaration) (b : PackageBasis) : Guard := .all [
  o.inScope t,b.applies t,
  .check "Mitteilung und späterer Vertrag betreffen genau dieselbe Reise" (o.contract == b.contractId && o.organiser == b.organiser),
  .check "Inhalt ist bezeichnet und gehört zu Art. 250 § 3 Nr. 1, 3 bis 5 oder 7"
    (!a.content.isEmpty && a.topic.incorporated),
  a.informant.bound o t,a.disclosure.before o t d a.informant termsSource,
  a.informant.bound {o with basis := .established b} t,
  d.bound {o with basis := .established b} t a.informant,
  a.informant.ownItems o a.withinInformantsOwnServiceForLinkedBooking,
  fact termsSource "Gerade der bezeichnete Inhalt wurde als vorvertragliche Angabe nach § 3 gemacht" a.statedUnderSection3,
  .deny (fact termsSource "Die Parteien vereinbarten ausdrücklich etwas anderes zu dieser Position"
    a.expressAgreementOtherwiseForThisTerm)]

structure ContractCopy where
  delivered : Communication
  contractConclusion : Occurrence
  contentIsCompleteContract : Evidence := .unknown
  atConclusionOrLegallyPrompt : Evidence := .unknown
  quality : PresentationQuality
  medium : DurableDelivery
  paper : PaperEntitlement
  priorTopics : List (ItemEvidence Topic)
  addedTopics : List (ItemEvidence CopyTopic)
  combinedConclusionLegallyEstablished : Evidence := .unknown
  deriving Repr

def ContractCopy.owed (b : PackageBasis) (t : Trip) : Guard := b.applies t

def ContractCopy.belongs (c : ContractCopy) (o : Offer) (b : PackageBasis) (t : Trip) : Guard :=
  let booking : Booking := ⟨b,{
    contract := o.contract
    conclusionOfTheCombinedContract := .found c.contractConclusion
    conclusionLegallyDeterminedForThisPackage := c.combinedConclusionLegallyEstablished}⟩
  .all [
  ContractCopy.owed b t,o.inScope t,
  .check "Dokument und geformter Reisevertrag sind derselben Reise und denselben Parteien zugeordnet"
    (o.contract == b.contractId && o.organiser == b.organiser && !c.contractConclusion.name.isEmpty),
  c.contractConclusion.observed t.asOf "Vertragsschluss der bezeichneten Pauschalreise" [copySource],
  booking.withConclusion t copySource (fun concluded => sameConclusion c.contractConclusion concluded copySource),
  c.delivered.between o t o.organiser copySource,
  .check "Abschrift oder Bestätigung wurde bei oder nach Vertragsschluss bereitgestellt"
    (c.contractConclusion.atTime ≤ c.delivered.receipt.atTime),
  fact copySource "Bereitstellung erfolgte beim Vertragsschluss oder rechtlich unverzüglich danach"
    c.atConclusionOrLegallyPrompt]

def ContractCopy.fulfilled (c : ContractCopy) (o : Offer) (b : PackageBasis) (t : Trip) : Guard := .all [
  c.belongs o b t,c.quality.explained copySource,c.paper.mediumAcceptable c.medium,
  fact copySource "Abschrift oder Bestätigung gibt den vollständigen Vertragsinhalt wieder" c.contentIsCompleteContract,
  precontractItems c.priorTopics copySource,confirmationItems c.addedTopics copySource]

structure TravelFile where
  delivered : Communication
  start : Datum Tick
  latestTimely : Datum Tick
  assessedLegallyEarlyEnough : Evidence := .unknown
  containsAllRequiredDocuments : Evidence := .unknown
  containsRequiredTravelTimesAndConnections : Evidence := .unknown
  timingInformationAlreadyInEarlierQualifyingNoticeAndUnchanged : Evidence := .unknown
  deriving Repr

def TravelFile.owed (b : PackageBasis) (t : Trip) : Guard := b.applies t

def TravelFile.timely (v : TravelFile) (o : Offer) (b : PackageBasis) (t : Trip) : Guard := .all [
  TravelFile.owed b t,o.inScope t,
  .check "Die Reisepapiere betreffen diesen Pauschalreisevertrag" (b.contractId == o.contract && b.organiser == o.organiser),
  v.delivered.between o t o.organiser laterSource,
  fact laterSource "Der letzte rechtzeitige Übermittlungszeitpunkt wurde für diese Reise rechtlich bestimmt"
    v.assessedLegallyEarlyEnough,
  v.start.checked "Vertraglich bestimmter Reisebeginn" [laterSource] fun start =>
    v.latestTimely.checked "Letzte rechtzeitige Übergabe der Reiseunterlagen" [laterSource] fun latest =>
      .check "Fristgrenze liegt vor Reisebeginn und die Unterlagen gingen spätestens bis zu dieser Grenze zu"
        (latest < start && v.delivered.receipt.atTime ≤ latest)]

def TravelFile.fulfilled (v : TravelFile) (o : Offer) (b : PackageBasis) (t : Trip) : Guard := .all [
  v.timely o b t,
  fact laterSource "Die Lieferung umfasst die erforderlichen Buchungsbelege, Gutscheine, Beförderungs- und Eintrittspapiere"
    v.containsAllRequiredDocuments]

def TravelFile.timesCovered (v : TravelFile) (o : Offer) (b : PackageBasis) (t : Trip) : Guard := .all [
  TravelFile.owed b t,o.inScope t,
  .any [
    .all [v.timely o b t,fact laterSource "Zusätzliche Mitteilung enthält alle erforderlichen Zeiten und Zwischenstationen"
      v.containsRequiredTravelTimesAndConnections],
    fact laterSource "Die erforderlichen Zeiten stehen vollständig in der qualifizierten früheren Mitteilung und blieben unverändert"
      v.timingInformationAlreadyInEarlierQualifyingNoticeAndUnchanged]]

def proofBurden (o : Offer) (t : Trip) (organiser : String) : Guard :=
  .all [o.inScope t,.check "Beweislast betrifft den Veranstalter dieser Informationspflicht" (organiser == o.organiser)]

def recipientProofBurden (l : LinkedProcess) (b : FollowUp) (o : Offer) (t : Trip) : Guard :=
  linkedRecipient l b o t

def linkedOwnServiceNotice (n : Notice) (l : LinkedProcess) (b : FollowUp) (o : Offer) (t : Trip)
    (d : TravellerDeclaration) (ownServiceScopeOnly : Evidence) : Guard := .all [
  linkedRecipient l b o t,n.original.before o t d (.linkedServiceProvider l b) specialSource,
  n.quality.explained specialSource,
  fact specialSource "Die Informationsprüfung betrifft die vom Datenempfänger zu erbringende eigene Leistung"
    ownServiceScopeOnly,
  precontractItems n.information specialSource,n.changes.informed o t (.linkedServiceProvider l b)]

structure LinkCompletionNotice where
  recipient : String
  sender : String
  booking : String
  reported : Occurrence
  allRequiredDataForTheOrganiser : Evidence := .unknown
  deriving Repr

def LinkCompletionNotice.reportReceived (m : LinkCompletionNotice) (l : LinkedProcess) (b : FollowUp)
    (o : Offer) (t : Trip) : Guard := .all [
  linkedRecipient l b o t,
  .check "Der Datenempfänger unterrichtet genau den Veranstalter über seinen eigenen weiteren Vertrag"
    (m.sender == b.contract.provider && m.recipient == o.organiser && m.booking == b.contract.id &&
      !m.reported.name.isEmpty),
  m.reported.observed t.asOf "Weiterer Unternehmer hat über den Vertragsschluss unterrichtet" [specialSource],
  .check "Mitteilung über den weiteren Vertrag folgt auf dessen Abschluss"
    (b.contract.concluded.atTime ≤ m.reported.atTime && b.contract.concluded.name != m.reported.name)]

def LinkCompletionNotice.communicated (m : LinkCompletionNotice) (l : LinkedProcess) (b : FollowUp)
    (o : Offer) (t : Trip) : Guard := .all [
  m.reportReceived l b o t,
  fact specialSource "Der Datenempfänger liefert zugleich die Angaben für die Informationspflichten des Veranstalters"
    m.allRequiredDataForTheOrganiser]

def LinkCompletionNotice.organiserResponded (m : LinkCompletionNotice) (n : Communication)
    (l : LinkedProcess) (b : FollowUp) (o : Offer) (t : Trip)
    (medium : DurableDelivery) (content : List (ItemEvidence CopyTopic)) (quality : PresentationQuality)
    (legallySentAsSoonAsInformed : Evidence) : Guard := .all [
  m.reportReceived l b o t,n.between o t o.organiser specialSource,
  .check "Unterrichtung des Reisenden folgt auf die Information über den weiteren Vertrag"
    (m.reported.atTime ≤ n.receipt.atTime && m.reported.name != n.receipt.name),
  medium.medium specialSource,quality.explained specialSource,
  fact specialSource "Der Veranstalter hat nach Eingang der Mitteilung die Informationen rechtzeitig zur Verfügung gestellt"
    legallySentAsSoonAsInformed,
  confirmationItems content specialSource]

def remainingRulesApply (o : Offer) (t : Trip) : Guard :=
  .all [o.inScope t,.check "Die besonderen Online-Regeln finden im bezeichneten Fall Anwendung und lassen die übrigen Pflichten unberührt" o.linked]

end GermanLegalLean.BGB.PackageTravelInformation
