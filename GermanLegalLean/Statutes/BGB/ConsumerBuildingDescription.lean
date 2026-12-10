import GermanLegalLean.Statutes.BGB.ConsumerConstructionContracts
import GermanLegalLean.Statutes.BGB.LeaseNoticeEvidence
import GermanLegalLean.Statutes.BGB.PerformanceBreach

namespace GermanLegalLean.BGB.ConsumerBuildingDescription

open LeaseNoticeEvidence (Access)
open PerformanceBreach (Occurrence)
open WorkContracts (fact gap)

abbrev ConstructionContext := ConsumerConstructionContracts.Context

abbrev disclosureSource := "bgb.650j.1.disclose-building-description-under-article-249"
abbrev planningExceptionSource := "bgb.650j.1.exception-for-consumer-provided-essential-planning"
abbrev incorporationSource := "bgb.650k.1.1.precontract-description-terms-incorporated"
abbrev expressDepartureSource := "bgb.650k.1.1.exception-for-express-departure"
abbrev interpretSource := "bgb.650k.2.1.interpret-incomplete-description-with-entire-context"
abbrev doubtSource := "bgb.650k.2.2.residual-doubt-to-contractors-detriment"
abbrev completionSource := "bgb.650k.3.1.contract-must-state-completion-date"
abbrev durationSource := "bgb.650k.3.1.binding-duration-if-date-cannot-be-indicated"
abbrev defaultSource := "bgb.650k.3.2.precontract-completion-or-duration-terms-supplement-contract"

inductive EssentialPlanning where
  | byConsumer (contract customer : String) (suppliedEssentialDesign : Evidence)
  | byAgent (contract agent customer : String) (authorized suppliedEssentialDesign : Evidence)
  | notByConsumerSide (contract : String)
  | unknown | disputed
  deriving Repr

def EssentialPlanning.qualified (p : EssentialPlanning) (c : ConstructionContext) : Guard :=
  match p with
  | .byConsumer contract customer essential =>
    if contract != c.contract.id || customer != c.contract.customer then
      gap planningExceptionSource "Wesentliche Planungsvorgaben sind dem bezeichneten Verbraucher zugeordnet"
    else fact planningExceptionSource "Vorgegebene Planung bestimmt die wesentlichen Teile der Bauaufgabe" essential
  | .byAgent contract agent customer authorized essential =>
    if contract != c.contract.id || agent.isEmpty || customer != c.contract.customer then
      gap planningExceptionSource "Beauftragter ist für genau diesen Verbraucher und dieses Vorhaben zugeordnet"
    else .all [
      fact planningExceptionSource "Der Verbraucher hat jedenfalls den einschlägigen Planungsumfang beauftragt" authorized,
      fact planningExceptionSource "Vorgaben des beauftragten Planers bestimmen die wesentlichen Teile des Vorhabens" essential]
  | .notByConsumerSide contract =>
    if contract != c.contract.id then gap planningExceptionSource "Feststellung zur Planung bei genau diesem Bauauftrag"
    else fact planningExceptionSource "Wesentliche Planungsvorgaben des Verbrauchers oder seines Beauftragten sind ausgeschlossen" .no
  | .unknown => gap planningExceptionSource "Zurechnung der wesentlichen Planungsvorgaben"
  | .disputed => fact planningExceptionSource "Zurechnung der wesentlichen Planungsvorgaben ist streitig" .disputed

def mustDisclose (c : ConstructionContext) (p : EssentialPlanning) : Guard := .all [
  c.proposalForBuilding,.deny (p.qualified c)]

inductive Item where
  | overview | buildingType | constructionMethod
  | natureAndScope | planning | constructionManagement | groundwork | setup | stage
  | buildingData | roomAreas | views | plans | sections
  | energy | fire | sound | buildingPhysics
  | mainTrades | interior | equipment | quality
  | sanitary | fittings | electric | installation | informationTechnology | outside
  deriving DecidableEq, Repr

def Item.mandatory : List Item :=
  [.overview,.natureAndScope,.buildingData,.roomAreas,.views,.plans,.sections,.mainTrades,.quality]

def Item.conditional : List Item :=
  [.buildingType,.constructionMethod,.planning,.constructionManagement,.groundwork,.setup,.stage,
   .energy,.fire,.sound,.buildingPhysics,.interior,.equipment,.sanitary,.fittings,.electric,
   .installation,.informationTechnology,.outside]

def Item.label : Item → String
  | .overview => "allgemeine Beschreibung des Gebäudes oder Umbaus"
  | .buildingType => "Haustyp"
  | .constructionMethod => "Bauweise"
  | .natureAndScope => "Art und Umfang der angebotenen Leistungen"
  | .planning => "Planungsleistungen"
  | .constructionManagement => "Bauleitung"
  | .groundwork => "Arbeiten am Grundstück"
  | .setup => "Baustelleneinrichtung"
  | .stage => "Ausbaustufe"
  | .buildingData => "Gebäudedaten"
  | .roomAreas => "Raum- und Flächenangaben"
  | .views => "Ansichten"
  | .plans => "Grundrisse"
  | .sections => "Schnitte"
  | .energy => "Energiestandard"
  | .fire => "Brandschutz"
  | .sound => "Schallschutz"
  | .buildingPhysics => "Bauphysik"
  | .mainTrades => "Konstruktionen aller wesentlichen Gewerke"
  | .interior => "Innenausbau"
  | .equipment => "gebäudetechnische Anlagen"
  | .quality => "geschuldete Qualitätsmerkmale"
  | .sanitary => "Sanitärobjekte"
  | .fittings => "Armaturen"
  | .electric => "Elektroanlage"
  | .installation => "Installationen"
  | .informationTechnology => "Informationstechnologie"
  | .outside => "Außenanlagen"

structure Entry where
  item : Item
  relevantToProposedWork : Evidence := .unknown
  clearAndSufficient : Evidence := .unknown
  deriving Repr

def Entry.contentGuard (entry : Entry) (conditional : Bool) : Guard :=
  let detail := fact disclosureSource ("Art. 249 § 2 EGBGB verlangt zugeordnete Angaben zu " ++ entry.item.label)
    entry.clearAndSufficient
  if conditional then
    .any [.deny (fact disclosureSource ("Angaben werden für das bezeichnete Vorhaben benötigt zu " ++ entry.item.label)
      entry.relevantToProposedWork),detail]
  else detail

inductive Schedule where
  | bindingCompletion (day : Deadlines.Date) (legallyBinding : Evidence)
  | duration (duration : Deadlines.Span) (legallyBinding : Evidence)
  | both (day : Deadlines.Date) (dateBinding : Evidence) (duration : Deadlines.Span) (durationBinding : Evidence)
  | noneAfterReview | unknown | disputed
  deriving Repr

def Schedule.completion (s : Schedule) (source : String) : Guard :=
  match s with
  | .bindingCompletion _ evidence | .both _ evidence _ _ =>
    fact source "Der Fertigstellungstermin des bezeichneten Werks ist verbindlich bestimmt" evidence
  | .duration _ _ | .noneAfterReview =>
    fact source "Die geprüften Angaben enthalten einen verbindlichen Fertigstellungstermin" .no
  | .unknown => gap source "Vorliegen eines verbindlichen Fertigstellungstermins ist geprüft"
  | .disputed => fact source "Der behauptete Fertigstellungstermin ist streitig" .disputed

def Schedule.execution (s : Schedule) (source : String) : Guard :=
  match s with
  | .duration length evidence | .both _ _ length evidence => .all [
    fact source "Die Dauer der Bauausführung ist für das Werk rechtlich verbindlich bestimmt" evidence,
    match length with
    | .days 0 | .weeks 0 | .months 0 | .years 0 => .check "Es ist eine positive Zeitdauer bestimmt" false
    | _ => .top]
  | .bindingCompletion _ _ | .noneAfterReview =>
    fact source "Die geprüften Angaben enthalten eine verbindliche Ausführungsdauer" .no
  | .unknown => gap source "Vorliegen der verbindlichen Ausführungsdauer ist geprüft"
  | .disputed => fact source "Die behauptete Ausführungsdauer ist streitig" .disputed

def Schedule.disclosureTime (s : Schedule) (startFixed : Evidence) : Guard :=
  let start := fact disclosureSource "Der Beginn der bezeichneten Baumaßnahme steht schon fest" startFixed
  let completion := s.completion disclosureSource
  let duration := s.execution disclosureSource
  .any [.all [completion,duration],.all [start,completion],.all [.deny start,duration]]

inductive TimeTerm where
  | completion (day : Deadlines.Date)
  | execution (period : Deadlines.Span)
  deriving DecidableEq, Repr

def Schedule.establishedTerms (s : Schedule) (source : String) : List TimeTerm :=
  let completion : List TimeTerm := match s with
    | .bindingCompletion day _ | .both day _ _ _ => [.completion day]
    | _ => []
  let execution : List TimeTerm := match s with
    | .duration length _ | .both _ _ length _ => [.execution length]
    | _ => []
  (if (s.completion source).established then completion else []) ++
    (if (s.execution source).established then execution else [])

structure Description where
  contract : String
  docId : String
  provider : String
  receiver : String
  access : Option Access
  textForm : Form.DeclarationFacts
  essentialFeaturesClear : Evidence := .unknown
  content : List Entry := []
  schedule : Schedule := .unknown
  constructionStartFixed : Evidence := .unknown
  deriving Repr

def Description.accessed (d : Description) (c : ConstructionContext) (source : String) : Guard × Option Tick :=
  let (actual,when) := Access.recorded d.access d.docId c.contract.customer c.asOf source
  let exact := Guard.all [
    c.proposalForBuilding,
    .check "Baubeschreibung gehört zum konkret bezeichneten Vorhaben und zu den richtigen Vertragsparteien"
      (d.contract == c.contract.id && !d.docId.isEmpty &&
        d.provider == c.contract.business && d.receiver == c.contract.customer),actual]
  (exact,if exact.established then when else none)

def Description.item (description : Description) (name : Item) (conditional : Bool) : Guard :=
  match description.content.filter (·.item == name) with
  | [entry] => entry.contentGuard conditional
  | [] => gap disclosureSource ("Angaben zur Baubeschreibung sind geprüft für " ++ name.label)
  | _ => fact disclosureSource ("Mehr als ein Befund für " ++ name.label ++ " ist zu prüfen") .disputed

def Description.complete (d : Description) : Guard := .all [
  fact disclosureSource "Wesentliche Merkmale des angebotenen Werks sind klar dargestellt" d.essentialFeaturesClear,
  .all (Item.mandatory.map (fun item => d.item item false)),
  .all (Item.conditional.map (fun item => d.item item true)),
  d.schedule.disclosureTime d.constructionStartFixed]

structure ConsumerDeclaration where
  contract : String
  consumer : String
  made : Occurrence
  legallyTheActForThisOffer : Evidence := .unknown
  deriving Repr

def ConsumerDeclaration.matched (e : ConsumerDeclaration) (c : ConstructionContext) (source : String) : Guard := .all [
  .check "Erklärung des Verbrauchers gehört zu genau demselben Bauvorhaben"
    (e.contract == c.contract.id && e.consumer == c.contract.customer && !e.made.name.isEmpty),
  e.made.observed c.asOf "Abgabe der konkret zugeordneten Vertragserklärung" [source],
  (if e.made.atTime ≤ c.contract.atTime then .top
   else if c.contract.concluded == .yes && e.legallyTheActForThisOffer == .yes then
     fact source "Festgestellter Vertragsschluss liegt vor der ausdrücklich als maßgeblich bezeichneten Vertragserklärung" .disputed
   else .deny c.roleReview.closed),
  fact source "Gerade diese Erklärung ist die für das Bauangebot maßgebliche Vertragserklärung"
    e.legallyTheActForThisOffer]

def ConsumerDeclaration.informationBefore (e : ConsumerDeclaration) (document : String)
    (availableAt : Option Tick) (source : String) : Guard :=
  if e.made.name == document then
    fact source "Information und Vertragserklärung verwenden dieselbe Ereigniskennung" .disputed
  else match availableAt with
    | some provided =>
      if provided == e.made.atTime then
        gap source "Reihenfolge von Bereitstellung und Abgabe ist bei gleicher Zeitmarke geklärt"
      else .check "Information wurde vor Abgabe der Verbrauchererklärung zur Verfügung gestellt" (provided < e.made.atTime)
    | none => gap source "Zeitpunkt der Bereitstellung an den Verbraucher"

def Description.disclosedOnTime (d : Description) (e : ConsumerDeclaration) (c : ConstructionContext)
    (planning : EssentialPlanning) (timely : Evidence) : Guard :=
  let (received,atTime) := d.accessed c disclosureSource
  .all [mustDisclose c planning,received,e.matched c disclosureSource,
    e.informationBefore d.docId atTime disclosureSource,
    fact disclosureSource "Verbraucher erhielt die Baubeschreibung im konkreten Fall rechtzeitig" timely,
    Form.textForm {declarations := .single d.textForm},
    d.complete]

def Description.precontract (d : Description) (c : ConstructionContext) (source : String) : Guard :=
  let (received,atTime) := d.accessed c source
  .all [c.qualifies,received,
    match atTime with
    | some provided =>
      if provided == c.contract.atTime then gap source "Reihenfolge von Bereitstellung und Vertragsschluss ist geklärt"
      else .check "Baubeschreibung stand vor Abschluss des bezeichneten Bauvertrags zur Verfügung" (provided < c.contract.atTime)
    | none => gap source "Vorvertragliche Bereitstellung ist zeitlich bestimmt"]

structure WorkTerm where
  contract : String
  description : String
  id : String
  relatesToExecution : Evidence := .unknown
  directlyDescribed : Evidence := .unknown
  expressOtherAgreement : Evidence := .unknown
  deriving Repr

def WorkTerm.precontractual (w : WorkTerm) (d : Description) (c : ConstructionContext) (source : String) : Guard := .all [
  d.precontract c source,c.otherwiseEffective source,.deny (c.landComponent.forDevelopment source),
  .check "Klausel betrifft denselben Vertrag und die bezeichnete Baubeschreibung"
    (w.contract == c.contract.id && w.description == d.docId && !w.id.isEmpty),
  fact source "Die bezeichnete Angabe wurde in dieser Baubeschreibung zur Verfügung gestellt" w.directlyDescribed,
  fact source "Die Angabe bezieht sich auf die Bauausführung des konkret vereinbarten Werks" w.relatesToExecution]

def WorkTerm.expressDeparture (w : WorkTerm) (d : Description) (c : ConstructionContext) : Guard := .all [
  w.precontractual d c expressDepartureSource,
  fact expressDepartureSource "Parteien haben über genau diese Angabe ausdrücklich etwas anderes vereinbart"
    w.expressOtherAgreement]

def WorkTerm.incorporated (w : WorkTerm) (d : Description) (c : ConstructionContext) : Guard := .all [
  w.precontractual d c incorporationSource,.deny (w.expressDeparture d c)]

inductive InterpretationBasis where
  | precontractual
  | contractual (includedForThisProject : Evidence)
  | unknown | disputed
  deriving Repr

def InterpretationBasis.applies (basis : InterpretationBasis) (d : Description)
    (c : ConstructionContext) : Guard :=
  match basis with
  | .precontractual => d.precontract c interpretSource
  | .contractual included => .all [
    c.qualifies,
    .check "Unternehmerische Baubeschreibung ist demselben Vertrag und denselben Beteiligten zugeordnet"
      (d.contract == c.contract.id && !d.docId.isEmpty &&
        d.provider == c.contract.business && d.receiver == c.contract.customer),
    fact interpretSource "Die bezeichnete Baubeschreibung liegt dem Vertrag zugrunde" included]
  | .unknown => gap interpretSource "Zuordnung der unvollständigen oder unklaren Baubeschreibung zum Vertrag ist geprüft"
  | .disputed => fact interpretSource "Zuordnung der Baubeschreibung zum Vertrag ist streitig" .disputed

structure InterpretationReview where
  contract : String
  descriptionId : String
  termId : String
  basis : InterpretationBasis := .unknown
  incomplete : Evidence := .unknown
  unclear : Evidence := .unknown
  allAccompanyingCircumstancesConsidered : Evidence := .unknown
  comfortAndQualityInOtherSpecificationsConsidered : Evidence := .unknown
  doubtAboutContractorsPerformanceRemains : Evidence := .unknown
  deriving Repr

def InterpretationReview.required (r : InterpretationReview) (d : Description) (c : ConstructionContext) : Guard := .all [
  r.basis.applies d c,
  .check "Auslegungsbefund bezeichnet Vertrag, Baubeschreibung und Teil der Bauausführung"
    (r.contract == c.contract.id && r.descriptionId == d.docId && !r.termId.isEmpty),
  .any [fact interpretSource "Baubeschreibung ist für diesen Teil unvollständig" r.incomplete,
    fact interpretSource "Baubeschreibung ist für diesen Teil unklar" r.unclear]]

def InterpretationReview.considered (r : InterpretationReview) (d : Description) (c : ConstructionContext) : Guard := .all [
  r.required d c,
  fact interpretSource "Die vertragsbegleitenden Umstände wurden für diesen Teil berücksichtigt"
    r.allAccompanyingCircumstancesConsidered,
  fact interpretSource "Der einschlägige Komfort- und Qualitätsstandard nach übriger Leistungsbeschreibung ist, soweit vorhanden, berücksichtigt"
    r.comfortAndQualityInOtherSpecificationsConsidered]

def InterpretationReview.doubtAgainstContractor (r : InterpretationReview) (d : Description) (c : ConstructionContext) : Guard := .all [
  r.considered d c,
  fact doubtSource "Nach Auslegung bleibt ein Zweifel über die vom Unternehmer geschuldete konkrete Leistung"
    r.doubtAboutContractorsPerformanceRemains]

structure ContractSchedule where
  contract : String
  declared : Schedule
  completionDateCouldBeSpecifiedAtConclusion : Evidence := .unknown
  deriving Repr

def ContractSchedule.bound (s : ContractSchedule) (c : ConstructionContext) : Guard := .all [
  c.qualifies,.check "Zeitangaben betreffen genau den bezeichneten Bauvertrag" (s.contract == c.contract.id)]

def ContractSchedule.requiresDate (s : ContractSchedule) (c : ConstructionContext) : Guard := .all [
  s.bound c,
  fact completionSource "Fertigstellungszeitpunkt ist beim Abschluss des Vertrags angebbar"
    s.completionDateCouldBeSpecifiedAtConclusion]

def ContractSchedule.requiresDuration (s : ContractSchedule) (c : ConstructionContext) : Guard := .all [
  s.bound c,
  .deny (fact durationSource "Fertigstellungszeitpunkt ist beim Abschluss des Vertrags angebbar"
    s.completionDateCouldBeSpecifiedAtConclusion)]

def ContractSchedule.fulfilled (s : ContractSchedule) (c : ConstructionContext) : Guard := .all [
  s.bound c,
  .any [s.declared.completion completionSource,
    .all [s.requiresDuration c,s.declared.execution durationSource]]]

def ContractSchedule.fromDescription (s : ContractSchedule) (c : ConstructionContext) (d : Description) : Guard := .all [
  s.bound c,d.precontract c defaultSource,c.otherwiseEffective defaultSource,
  .deny (s.fulfilled c),
  .any [d.schedule.completion defaultSource,d.schedule.execution defaultSource]]

def ContractSchedule.incorporatedTimes (s : ContractSchedule) (c : ConstructionContext)
    (d : Description) : List TimeTerm :=
  if (s.fromDescription c d).established then d.schedule.establishedTerms defaultSource else []

end GermanLegalLean.BGB.ConsumerBuildingDescription
