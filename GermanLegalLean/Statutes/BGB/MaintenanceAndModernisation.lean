import GermanLegalLean.Statutes.BGB.TenantImprovementsAndPenalty
import GermanLegalLean.Statutes.BGB.Obligations

namespace GermanLegalLean.BGB.MaintenanceAndModernisation

open LeaseObligationsAndRentReduction (LeaseContext LeaseRef ProjectRef)
open PerformanceBreach (Occurrence)
open Obligations (Datum)
open TenantImprovementsAndPenalty (contractAt leaseType observedEvent)

abbrev maintenanceSource := "bgb.555a.1.1.required-maintenance-or-repair-must-be-tolerated"
abbrev announceSource := "bgb.555a.2.1.timely-maintenance-announcement"
abbrev smallSource := "bgb.555a.2.1.exception-for-insignificant-interference"
abbrev urgentSource := "bgb.555a.2.1.exception-for-imperative-immediate-execution"
abbrev expensesSource := "bgb.555a.3.1.reasonable-necessary-expenses"
abbrev advanceSource := "bgb.555a.3.2.advance-on-demand"
abbrev adverseSource := "bgb.555a.4.1.adverse-deviation-from-paragraph-two-or-three"

abbrev structuralSource := "bgb.555b.1.structural-alterations"
abbrev endEnergySource := "bgb.555b.1.1.sustainable-final-energy-saving"
abbrev heatingSource := "bgb.555b.1.1a.installation-or-placement-of-heating-under-section-42"
abbrev primarySource := "bgb.555b.1.2.sustainable-saving-of-nonrenewable-primary-energy"
abbrev climateSource := "bgb.555b.1.2.sustainable-climate-protection"
abbrev excludesEndEnergySource := "bgb.555b.1.2.no-prevailing-final-energy-modernisation"
abbrev waterSource := "bgb.555b.1.3.sustainable-water-saving"
abbrev useValueSource := "bgb.555b.1.4.sustained-increase-of-utility"
abbrev fibreSource := "bgb.555b.1.4a.first-fibre-connection-to-public-high-capacity-network"
abbrev housingSource := "bgb.555b.1.5.durable-improvement-of-general-housing-conditions"
abbrev outsideSource := "bgb.555b.1.6.circumstances-not-attributable-to-landlord"
abbrev excludesMaintenanceSource := "bgb.555b.1.6.no-maintenance-under-555a"
abbrev newHousingSource := "bgb.555b.1.7.creates-new-housing"

private def fact (src label : String) (evidence : Evidence) : Guard := .fact label evidence [src]
private def gap (src label : String) : Guard := fact src label .unknown

def issue (id : String) (sources : List String) (subject outcome : String) (guard : Guard) (atTime : Tick) : Branch String :=
  ⟨id, sources, subject, outcome, guard, if guard.established then some atTime else none⟩

/-- `assessedAt` anchors the legal assessment of the identified works within
    the tenancy. A later review may still use the same historical anchor. -/
structure MeasureRef where
  project : ProjectRef
  assessedAt : Tick
  deriving BEq, Repr

def MeasureRef.subject (m : MeasureRef) : String := m.project.lease.subject ++ " · " ++ m.project.works

def MeasureRef.applies (m : MeasureRef) (lease : LeaseContext) (src : String) : Guard := .all [
  .check "Die bezeichnete Maßnahme gehört zu demselben Mietvertrag und derselben Mietsache"
    (m.project.lease == lease.key && !m.project.works.isEmpty),
  contractAt lease m.assessedAt src,
  lease.period.contains m.assessedAt src "Laufende Mietzeit der konkret zugeordneten Mietsache",
  leaseType lease .includingNonResidentialRooms src]

def MeasureRef.reviewWithinArchive (m : MeasureRef) (lease : LeaseContext) (reviewAt : Tick) (src : String) : Guard := .all [
  if m.assessedAt ≤ reviewAt then .check s!"Maßnahmebezug {m.assessedAt} liegt bis zur Prüfung bei {reviewAt} vor" true
    else gap src "Die rechtliche Feststellung der Maßnahme liegt bereits bis zum Prüfzeitpunkt vor",
  if reviewAt ≤ lease.asOf then .check s!"Die Fallakte reicht bis zum Prüfzeitpunkt {reviewAt}" true
    else gap src "Der weitere Aktenstand ist bis zum gewählten Prüfzeitpunkt belegt"]

structure MaintenanceMeasure where
  ref : MeasureRef
  neededToMaintainCondition : Evidence := .unknown
  neededToRestoreCondition : Evidence := .unknown
  negligibleInterference : Evidence := .unknown
  immediateExecutionCompulsory : Evidence := .unknown
  deriving Repr

def MaintenanceMeasure.necessary (m : MaintenanceMeasure) : Guard := .any [
  fact maintenanceSource "Die bestimmte Maßnahme ist zur Instandhaltung der Mietsache erforderlich" m.neededToMaintainCondition,
  fact maintenanceSource "Die bestimmte Maßnahme ist zur Instandsetzung der Mietsache erforderlich" m.neededToRestoreCondition]

def MaintenanceMeasure.tolerance (m : MaintenanceMeasure) (lease : LeaseContext) : Guard :=
  .all [m.ref.applies lease maintenanceSource, m.necessary]

def MaintenanceMeasure.smallException (m : MaintenanceMeasure) : Guard :=
  fact smallSource "Die Maßnahme wirkt sich nur unerheblich auf diese Mietsache aus" m.negligibleInterference

def MaintenanceMeasure.urgentException (m : MaintenanceMeasure) : Guard :=
  fact urgentSource "Die sofortige Durchführung der konkreten Maßnahme ist zwingend erforderlich" m.immediateExecutionCompulsory

def MaintenanceMeasure.announcementDuty (m : MaintenanceMeasure) (lease : LeaseContext) : Guard :=
  .all [m.tolerance lease, .deny (.any [m.smallException, m.urgentException])]

structure MaintenanceNotice where
  project : ProjectRef
  issuer : String
  recipient : String
  delivery : Occurrence
  intendedStart : Datum Tick := .unknown
  timelyForThisMaintenance : Evidence := .unknown
  deriving Repr

def MaintenanceNotice.complies (n : MaintenanceNotice) (m : MaintenanceMeasure) (lease : LeaseContext) : Guard := .all [
  m.announcementDuty lease,
  .check "Ankündigung betrifft diese Maßnahme und stammt vom zugeordneten Vermieter an den Mieter"
    (n.project == m.ref.project && n.issuer == lease.key.landlord && n.recipient == lease.key.tenant),
  observedEvent n.delivery m.ref.assessedAt announceSource "Ankündigung beim zugeordneten Empfänger erfolgt",
  (match n.delivery.established with
   | .yes => n.intendedStart.checked "Maßgeblicher Beginn der angekündigten Arbeiten" [announceSource]
       (fun start => .check "Ankündigung liegt zeitlich vor dem bekannten Beginn" (n.delivery.atTime < start))
   | e => fact announceSource "Zugang und Beginn der Maßnahme stehen in der rechtlich erforderlichen Reihenfolge" e),
  fact announceSource "Die Ankündigung wahrt die für diese Erhaltungsmaßnahme erforderliche Vorlaufzeit"
    n.timelyForThisMaintenance]

def MaintenanceMeasure.findings (m : MaintenanceMeasure) (lease : LeaseContext)
    (notice : Option MaintenanceNotice := none) : List (Branch String) :=
  let time := m.ref.assessedAt
  let subject := m.ref.subject
  [issue "555a-statutory-tolerance-of-necessary-maintenance" [maintenanceSource] subject
      "Die erforderliche Erhaltungsmaßnahme unterliegt der gesetzlichen Duldungspflicht nach § 555a Abs. 1."
      (m.tolerance lease) time,
   issue "555a-maintenance-must-be-announced-timely" [announceSource] subject
      "Die Erhaltungsmaßnahme muss dem Mieter rechtzeitig angekündigt werden."
      (m.announcementDuty lease) time,
   issue "555a-insignificant-work-exempt-from-announcement" [smallSource] subject
      "Die unerhebliche Einwirkung lässt die Ankündigungspflicht für die Erhaltungsmaßnahme entfallen."
      (.all [m.tolerance lease, m.smallException]) time,
   issue "555a-indispensable-immediate-work-exempt-from-announcement" [urgentSource] subject
      "Die zwingend erforderliche sofortige Durchführung lässt die Ankündigungspflicht entfallen."
      (.all [m.tolerance lease, m.urgentException]) time] ++
  (match notice with
   | none => []
   | some n => [issue "555a-timely-maintenance-announcement-proven" [announceSource] subject
       "Die gebotene Ankündigung ist für diese Arbeiten rechtzeitig erfolgt." (n.complies m lease) time])

structure Expense where
  project : ProjectRef
  id : String
  tenant : String
  landlord : String
  expenseCausedByThisWork : Evidence := .unknown
  tenantNecessarilyIncursThisExpense : Evidence := .unknown
  deriving Repr

def Expense.basis (e : Expense) (m : MaintenanceMeasure) (lease : LeaseContext) (src : String) : Guard := .all [
  m.tolerance lease,
  .check "Aufwendung ist für diese Maßnahme und beide Vertragsparteien zugeordnet"
    (e.project == m.ref.project && e.tenant == lease.key.tenant && e.landlord == lease.key.landlord && !e.id.isEmpty),
  fact src "Die konkrete Aufwendung ergibt sich aus der zugeordneten Erhaltungsmaßnahme" e.expenseCausedByThisWork,
  fact src "Die bezeichnete Aufwendung ist dem Mieter hierfür notwendig auferlegt" e.tenantNecessarilyIncursThisExpense]

structure ExpenseAmount where
  expensesCents : Datum Nat := .unknown
  reasonableCents : Datum Nat := .unknown
  legalAccountingOfReasonableExtent : Evidence := .unknown
  deriving Repr

def ExpenseAmount.accounted (a : ExpenseAmount) (src : String) : Guard := .all [
  fact src "Die rechtlich angemessene Teilmenge dieser Aufwendung ist festgestellt" a.legalAccountingOfReasonableExtent,
  a.expensesCents.checked "Aufwendungsbetrag in Cent" [src] fun total =>
    a.reasonableCents.checked "Angemessener Teilbetrag in Cent" [src] fun reasonable =>
      .check "Ein positiver angemessener Teilbetrag überschreitet die bestimmte Aufwendung nicht"
        (0 < reasonable && reasonable ≤ total)]

structure Reimbursement where
  expense : Expense
  incurred : Occurrence
  reviewAt : Tick
  amount : ExpenseAmount := {}
  deriving Repr

def Reimbursement.owed (r : Reimbursement) (m : MaintenanceMeasure) (lease : LeaseContext) : Guard := .all [
  r.expense.basis m lease expensesSource,
  m.ref.reviewWithinArchive lease r.reviewAt expensesSource,
  observedEvent r.incurred r.reviewAt expensesSource "Konkrete Aufwendung rechtlich angefallen"]

def Reimbursement.quantified (r : Reimbursement) (m : MaintenanceMeasure) (lease : LeaseContext) : Guard :=
  .all [r.owed m lease, r.amount.accounted expensesSource]

def Reimbursement.findings (r : Reimbursement) (m : MaintenanceMeasure) (lease : LeaseContext) : List (Branch String) :=
  let subject := m.ref.subject ++ " · " ++ r.expense.id
  let quantified := match r.amount.reasonableCents.value? with
    | some cents => s!"Die angemessene Erstattung beträgt {cents} Cent."
    | none => "Die angemessene Erstattung lässt sich beziffern."
  [issue "555a-landlord-reimburses-necessary-expense" [expensesSource] subject
      "Die notwendige Aufwendung ist nach § 555a Abs. 3 in angemessenem Umfang zu ersetzen."
      (r.owed m lease) r.reviewAt,
   issue "555a-reasonable-reimbursement-amount" [expensesSource] subject quantified
      (r.quantified m lease) r.reviewAt]

structure AdvanceRequest where
  expense : Expense
  demand : Occurrence
  issuedBy : String
  addressedTo : String
  reviewAt : Tick
  demandedForThisExpense : Evidence := .unknown
  advanceFundingAtRequest : Evidence := .unknown
  amount : ExpenseAmount := {}
  deriving Repr

def AdvanceRequest.owed (a : AdvanceRequest) (m : MaintenanceMeasure) (lease : LeaseContext) : Guard := .all [
  a.expense.basis m lease advanceSource,
  m.ref.reviewWithinArchive lease a.reviewAt advanceSource,
  .check "Das Verlangen stammt vom zugeordneten Mieter und richtet sich an seinen Vermieter"
    (a.issuedBy == lease.key.tenant && a.addressedTo == lease.key.landlord),
  observedEvent a.demand a.reviewAt advanceSource "Verlangen eines Vorschusses beim Vermieter",
  fact advanceSource "Das Verlangen betrifft diese bestimmte notwendige Aufwendung" a.demandedForThisExpense,
  fact advanceSource "Das Verlangen betrifft eine im Zeitpunkt des Verlangens noch zu finanzierende Aufwendung"
    a.advanceFundingAtRequest]

def AdvanceRequest.findings (a : AdvanceRequest) (m : MaintenanceMeasure) (lease : LeaseContext) : List (Branch String) :=
  let subject := m.ref.subject ++ " · " ++ a.expense.id
  let quantified := match a.amount.reasonableCents.value? with
    | some cents => s!"Der angemessene Vorschuss beträgt {cents} Cent."
    | none => "Der angemessene Vorschuss lässt sich beziffern."
  [issue "555a-landlord-must-pay-advance-on-demand" [advanceSource] subject
      "Das zugeordnete Verlangen begründet die Vorschusspflicht für diese notwendige Aufwendung."
      (a.owed m lease) a.reviewAt,
   issue "555a-reasonable-advance-amount" [advanceSource] subject quantified
      (.all [a.owed m lease, a.amount.accounted advanceSource]) a.reviewAt]

inductive MaintenanceProtection where
  | tolerance | notice | reimbursement | advance
  deriving Repr

structure MaintenanceClause where
  lease : LeaseRef
  id : String
  agreed : Occurrence
  effectiveAgreementByBothParties : Evidence := .unknown
  topic : MaintenanceProtection
  deviatesToTenantsDetriment : Evidence := .unknown
  deriving Repr

def MaintenanceClause.ineffective (c : MaintenanceClause) (lease : LeaseContext) (time : Tick) : Guard := .all [
  .check "Die konkrete Klausel gehört zu diesem Mietvertrag" (c.lease == lease.key && !c.id.isEmpty),
  contractAt lease time adverseSource,
  leaseType lease .housingOnly adverseSource,
  observedEvent c.agreed time adverseSource "Abschluss der bestimmten Abrede",
  fact adverseSource "Die Vereinbarung wurde von den Parteien für dieses Mietverhältnis getroffen" c.effectiveAgreementByBothParties,
  .check "Abrede betrifft eine Ankündigungs- oder Aufwendungsregel des § 555a Abs. 2 oder 3"
    (match c.topic with | .tolerance => false | _ => true),
  fact adverseSource "Die bezeichnete Abrede weicht in dieser Frage zum Nachteil des Mieters ab" c.deviatesToTenantsDetriment]

def MaintenanceClause.finding (c : MaintenanceClause) (lease : LeaseContext) (time : Tick) : Branch String :=
  issue "555a-residential-adverse-maintenance-clause-ineffective" [adverseSource] (lease.key.subject ++ " · " ++ c.id)
    "Die nachteilige Abrede über eine Ankündigung oder Aufwendung ist nach § 555a Abs. 4 unwirksam."
    (c.ineffective lease time) time

inductive HeatingAssessment where
  | installed (heatingUnderApplicableSection42 : Evidence)
  | placed (heatingUnderApplicableSection42 : Evidence)
  | neither | unknown | disputed
  deriving Repr

def HeatingAssessment.qualifies : HeatingAssessment → Guard
  | .installed verified => fact heatingSource "Die eingebaute Anlage ist nach der maßgeblichen Fassung von § 42 als Heizungsanlage eingeordnet" verified
  | .placed verified => fact heatingSource "Die aufgestellte Anlage ist nach der maßgeblichen Fassung von § 42 als Heizungsanlage eingeordnet" verified
  | .neither => fact heatingSource "Eine Heizungsanlage wird eingebaut oder aufgestellt" .no
  | .unknown => gap heatingSource "Einbau oder Aufstellung der einschlägigen Heizungsanlage"
  | .disputed => fact heatingSource "Einbau oder Aufstellung der einschlägigen Heizungsanlage ist streitig" .disputed

structure FibreAssessment where
  connectsRentedThingUsingFibre : Evidence := .unknown
  initialFibreConnection : Evidence := .unknown
  publicNetwork : Evidence := .unknown
  veryHighCapacityUnderTKG : Evidence := .unknown
  deriving Repr

def FibreAssessment.qualifies (f : FibreAssessment) : Guard := .all [
  fact fibreSource "Der Anschluss dieser Mietsache erfolgt mittels Glasfaser" f.connectsRentedThingUsingFibre,
  fact fibreSource "Für gerade diese Mietsache ist es der erstmalige so geartete Anschluss" f.initialFibreConnection,
  fact fibreSource "Das bezeichnete Netz ist öffentlich" f.publicNetwork,
  fact fibreSource "Das Netz hat sehr hohe Kapazität im Sinn des § 3 Nr. 33 TKG" f.veryHighCapacityUnderTKG]

inductive MaintenanceBoundary where
  | assessment (work : MaintenanceMeasure)
  | noMaintenance (bothMaintainingAndRestoringExcluded : Evidence)
  | unknown | disputed
  deriving Repr

def MaintenanceBoundary.excludes (a : MaintenanceBoundary) (ref : MeasureRef) : Guard :=
  match a with
  | .assessment m =>
    if m.ref == ref then .deny m.necessary
    else gap excludesMaintenanceSource "Erhaltungsbeurteilung für dieselbe Maßnahme am selben Bezugspunkt"
  | .noMaintenance e => fact excludesMaintenanceSource "Instandhaltung und Instandsetzung nach § 555a sind für diese Maßnahme ausgeschlossen" e
  | .unknown => gap excludesMaintenanceSource "Einordnung der konkreten Maßnahme als Erhaltungsmaßnahme"
  | .disputed => fact excludesMaintenanceSource "Die Einordnung als Erhaltungsmaßnahme ist streitig" .disputed

inductive ModernisationKind where
  | finalEnergy | heating | primaryEnergyOrClimate | water | utility | fibre | housingConditions | outsideCause | newHousing
  deriving BEq, DecidableEq, Repr

def ModernisationKind.all : List ModernisationKind :=
  [.finalEnergy, .heating, .primaryEnergyOrClimate, .water, .utility, .fibre, .housingConditions, .outsideCause, .newHousing]

def ModernisationKind.sources : ModernisationKind → List String
  | .finalEnergy => [endEnergySource]
  | .heating => [heatingSource]
  | .primaryEnergyOrClimate => [primarySource, climateSource, excludesEndEnergySource]
  | .water => [waterSource]
  | .utility => [useValueSource]
  | .fibre => [fibreSource]
  | .housingConditions => [housingSource]
  | .outsideCause => [outsideSource, excludesMaintenanceSource]
  | .newHousing => [newHousingSource]

structure Modernisation where
  ref : MeasureRef
  structuralAlteration : Evidence := .unknown
  sustainablySavesFinalEnergyForThisProperty : Evidence := .unknown
  heating : HeatingAssessment := .unknown
  sustainablySavesNonrenewablePrimaryEnergy : Evidence := .unknown
  sustainablyProtectsClimate : Evidence := .unknown
  sustainablyReducesWaterUse : Evidence := .unknown
  sustainablyIncreasesUtilityOfThisProperty : Evidence := .unknown
  fibre : FibreAssessment := {}
  improvesGeneralHousingConditionsDurably : Evidence := .unknown
  identifiedExternalCause : String := ""
  workDueToThisCause : Evidence := .unknown
  causeNotAttributableToLandlord : Evidence := .unknown
  notMaintenance : MaintenanceBoundary := .unknown
  createsNewHousing : Evidence := .unknown
  deriving Repr

def Modernisation.base (m : Modernisation) (lease : LeaseContext) : Guard := .all [
  m.ref.applies lease structuralSource,
  fact structuralSource "Die bestimmte Maßnahme ist eine bauliche Veränderung" m.structuralAlteration]

def Modernisation.finalEnergy (m : Modernisation) : Guard :=
  fact endEnergySource "Die bestimmte Veränderung spart bezogen auf die Mietsache nachhaltig Endenergie" m.sustainablySavesFinalEnergyForThisProperty

def Modernisation.primaryEnergy (m : Modernisation) : Guard :=
  fact primarySource "Die Veränderung spart nachhaltig nicht erneuerbare Primärenergie" m.sustainablySavesNonrenewablePrimaryEnergy

def Modernisation.climate (m : Modernisation) : Guard :=
  fact climateSource "Die bestimmte Veränderung schützt nachhaltig das Klima" m.sustainablyProtectsClimate

def Modernisation.externallyCaused (m : Modernisation) : Guard := .all [
  (if m.identifiedExternalCause.isEmpty then gap outsideSource "Umstand, der zur Maßnahme führt" else .top),
  fact outsideSource "Die konkrete bauliche Veränderung beruht auf diesem bestimmten Umstand" m.workDueToThisCause,
  fact outsideSource "Dieser Umstand ist vom Vermieter nicht zu vertreten" m.causeNotAttributableToLandlord,
  m.notMaintenance.excludes m.ref]

def Modernisation.criteria (m : Modernisation) : ModernisationKind → Guard
  | .finalEnergy => m.finalEnergy
  | .heating => m.heating.qualifies
  | .primaryEnergyOrClimate => .all [.any [m.primaryEnergy, m.climate], .deny m.finalEnergy]
  | .water => fact waterSource "Die bauliche Veränderung reduziert den Wasserverbrauch nachhaltig" m.sustainablyReducesWaterUse
  | .utility => fact useValueSource "Die bauliche Veränderung erhöht den Gebrauchswert dieser Mietsache nachhaltig" m.sustainablyIncreasesUtilityOfThisProperty
  | .fibre => m.fibre.qualifies
  | .housingConditions => fact housingSource "Die bauliche Veränderung verbessert die allgemeinen Wohnverhältnisse auf Dauer" m.improvesGeneralHousingConditionsDurably
  | .outsideCause => m.externallyCaused
  | .newHousing => fact newHousingSource "Die bauliche Veränderung schafft neuen Wohnraum" m.createsNewHousing

def Modernisation.category (m : Modernisation) (lease : LeaseContext) (k : ModernisationKind) : Guard :=
  .all [m.base lease, m.criteria k]

def Modernisation.qualifies (m : Modernisation) (lease : LeaseContext) : Guard :=
  .all [m.base lease, .any (ModernisationKind.all.map m.criteria)]

def Modernisation.findings (m : Modernisation) (lease : LeaseContext) : List (Branch String) :=
  let subject := m.ref.subject
  let time := m.ref.assessedAt
  let intro := issue "555b-structural-change-has-modernisation-category" [structuralSource] subject
      "Die bestimmte bauliche Veränderung erfüllt mindestens einen Modernisierungstatbestand nach § 555b." (m.qualifies lease) time
  intro :: (ModernisationKind.all.map fun k =>
    let (id, description) := match k with
      | .finalEnergy => ("555b-1-final-energy", "Die Maßnahme ist energetische Modernisierung wegen nachhaltiger Endenergieeinsparung.")
      | .heating => ("555b-1a-heating", "Die Maßnahme erfasst den Einbau oder die Aufstellung der einschlägigen Heizungsanlage.")
      | .primaryEnergyOrClimate => ("555b-2-primary-energy-or-climate", "Die Maßnahme spart nachhaltig nicht erneuerbare Primärenergie oder schützt nachhaltig das Klima. Nr. 1 ist ausgeschlossen.")
      | .water => ("555b-3-water", "Die Maßnahme reduziert nachhaltig den Wasserverbrauch.")
      | .utility => ("555b-4-utility", "Die Maßnahme erhöht nachhaltig den Gebrauchswert der Mietsache.")
      | .fibre => ("555b-4a-fibre", "Die Mietsache wird erstmalig mittels Glasfaser an ein öffentliches Netz mit sehr hoher Kapazität angeschlossen.")
      | .housingConditions => ("555b-5-housing-conditions", "Die Maßnahme verbessert die allgemeinen Wohnverhältnisse auf Dauer.")
      | .outsideCause => ("555b-6-outside-cause", "Die Modernisierung beruht auf einem vom Vermieter nicht zu vertretenden Umstand. Erhaltung ist ausgeschlossen.")
      | .newHousing => ("555b-7-new-housing", "Die Maßnahme schafft neuen Wohnraum.")
    issue id (structuralSource :: k.sources) subject description (m.category lease k) time)

open Guard in
theorem provenFinalEnergyRefutesCategoryTwo (m : Modernisation) (lease : LeaseContext)
    (h : m.sustainablySavesFinalEnergyForThisProperty = .yes) :
    (m.category lease .primaryEnergyOrClimate).established false = true := by
  simp [Modernisation.category, Modernisation.criteria, Modernisation.finalEnergy, fact, Guard.fact,
    all, deny, established, h]

namespace Examples

private def leaseKey : LeaseRef := ⟨"Vertrag V555", "Wohnung F555", "Elin", "Kamal"⟩
private def lease : LeaseContext := ⟨leaseKey, ⟨"Mietvertrag geschlossen", 10, .yes⟩,
  ⟨12, none, 100, .yes⟩, 100, .residential, .yes, .yes, .yes⟩
private def business := {lease with kind := .nonResidentialRooms}
private def ended := {lease with period := {lease.period with endsBefore := some 75}}
private def work : MeasureRef := ⟨⟨leaseKey, "Leitung und Erneuerung Z"⟩, 60⟩
private def maintenance : MaintenanceMeasure := ⟨work, .no, .yes, .no, .no⟩
private def noMaintenance := {maintenance with neededToRestoreCondition := .no}
private def ordinaryNotice : MaintenanceNotice := ⟨work.project, leaseKey.landlord, leaseKey.tenant,
  ⟨"Handwerkertermin angekündigt", 25, .yes⟩, .found 40, .yes⟩
private def expense : Expense := ⟨work.project, "Schutzabdeckung E555", leaseKey.tenant, leaseKey.landlord, .yes, .yes⟩
private def amounts : ExpenseAmount := ⟨.found 10000, .found 8500, .yes⟩
private def refund : Reimbursement := ⟨expense, ⟨"Vertragliche Verbindlichkeit entstanden", 40, .yes⟩, 60, amounts⟩
private def request : AdvanceRequest := ⟨expense, ⟨"Vorschuss verlangt", 35, .yes⟩,
  leaseKey.tenant, leaseKey.landlord, 60, .yes, .yes, amounts⟩
private def clause : MaintenanceClause := ⟨leaseKey, "Ausschluss der Erstattung", ⟨"Abrede geschlossen", 10, .yes⟩,
  .yes, .reimbursement, .yes⟩
private def modern : Modernisation := ⟨work, .yes, .no, .neither, .no, .no, .no, .no,
  ⟨.no, .no, .no, .no⟩, .no, "Auflage A555", .no, .no, .noMaintenance .yes, .no⟩
private def energy := {modern with sustainablySavesFinalEnergyForThisProperty := .yes}
private def heating := {modern with heating := .installed .yes}
private def climate := {modern with sustainablyProtectsClimate := .yes}
private def primary := {modern with sustainablySavesNonrenewablePrimaryEnergy := .yes}
private def fibre := {modern with fibre := ⟨.yes, .yes, .yes, .yes⟩}
private def external := {modern with
  workDueToThisCause := .yes
  causeNotAttributableToLandlord := .yes
  notMaintenance := .assessment noMaintenance}

private def undecided (g : Guard) : Bool := !g.established && !g.established false

theorem maintenanceGroundAndNoticeExceptionsAreDistinct :
    (maintenance.tolerance lease).established && (maintenance.tolerance business).established &&
    (maintenance.announcementDuty lease).established && (ordinaryNotice.complies maintenance lease).established &&
    ({maintenance with immediateExecutionCompulsory := .yes}.announcementDuty lease).established false &&
    ({maintenance with negligibleInterference := .yes}.announcementDuty lease).established false &&
    undecided ({maintenance with negligibleInterference := .unknown}.announcementDuty lease) &&
    ({ordinaryNotice with delivery := ⟨"Verspäteter Zugang", 41, .yes⟩}.complies maintenance lease).established false := by decide

theorem expensesAndAdvanceHaveDifferentEvents :
    (refund.quantified maintenance lease).established && (request.owed maintenance lease).established &&
    undecided ({refund with incurred := ⟨"Ungeklärter Platzhalter", 80, .unknown⟩}.owed maintenance lease) &&
    ({request with demandedForThisExpense := .no}.owed maintenance lease).established false &&
    ({request with issuedBy := "Fremder Dritter"}.owed maintenance lease).established false &&
    ({request with advanceFundingAtRequest := .no}.owed maintenance lease).established false &&
    ({refund with amount := {amounts with reasonableCents := .found 10001}}.quantified maintenance lease).established false := by decide

theorem reimbursementCanBeReviewedAfterTheTenancyEnds :
    (ended.period.contains 90 expensesSource "Mietzeit").established false &&
    (maintenance.tolerance ended).established &&
    ({refund with reviewAt := 90}.quantified maintenance ended).established &&
    ({request with reviewAt := 90}.owed maintenance ended).established &&
    undecided ({refund with reviewAt := 101}.owed maintenance ended) &&
    ({refund with reviewAt := 90}.owed {maintenance with ref := {work with assessedAt := 85}} ended).established false := by decide

theorem clauseProtectionIsLimitedToSpecifiedParagraphsAndScope :
    (clause.ineffective lease 60).established && (clause.ineffective business 60).established false &&
    ({clause with topic := .tolerance}.ineffective lease 60).established false := by decide

theorem energyAndHeatingCategoriesHaveDifferentGates :
    (energy.category lease .finalEnergy).established &&
    ({energy with sustainablyProtectsClimate := .yes}.category lease .primaryEnergyOrClimate).established false &&
    (climate.category lease .primaryEnergyOrClimate).established && (primary.category lease .primaryEnergyOrClimate).established &&
    undecided ({climate with sustainablySavesFinalEnergyForThisProperty := .unknown}.category lease .primaryEnergyOrClimate) &&
    (heating.category lease .heating).established && ({heating with heating := .placed .yes}.category lease .heating).established &&
    undecided ({heating with heating := .installed .unknown}.category lease .heating) := by decide

theorem independentCategoriesRequireEachOwnCharacteristic :
    ({modern with sustainablyReducesWaterUse := .yes}.category lease .water).established &&
    ({modern with sustainablyIncreasesUtilityOfThisProperty := .yes}.category lease .utility).established &&
    (fibre.category lease .fibre).established &&
    ({fibre with fibre := {fibre.fibre with initialFibreConnection := .no}}.category lease .fibre).established false &&
    undecided ({fibre with fibre := {fibre.fibre with publicNetwork := .unknown}}.category lease .fibre) &&
    ({modern with improvesGeneralHousingConditionsDurably := .yes}.category lease .housingConditions).established &&
    ({modern with createsNewHousing := .yes}.category lease .newHousing).established &&
    ({modern with createsNewHousing := .yes, structuralAlteration := .no}.qualifies lease).established false := by decide

theorem nonattributableCircumstancesNeedAnIndependentMaintenanceCheck :
    (external.category lease .outsideCause).established &&
    ({external with notMaintenance := .assessment maintenance}.category lease .outsideCause).established false &&
    undecided ({external with notMaintenance := .assessment {noMaintenance with ref := {work with assessedAt := 59}}}.category lease .outsideCause) := by decide

private def caseOf (id description : String) (findings : List (Branch String)) (atTime : Tick := 60) : PackageCase :=
  { id, description, asOf := some atTime, findings }
private def upgrade (id description : String) (m : Modernisation) : PackageCase := caseOf id description (m.findings lease)

def cases : List PackageCase := [
  caseOf "BAU-555A-INSTANDSETZUNG" "Die erforderliche Reparatur wurde dem Mieter rechtzeitig angekündigt."
    (maintenance.findings lease (some ordinaryNotice)),
  caseOf "BAU-555A-INSTANDHALTUNG-GERINGER-EINGRIFF" "Die Wartung ist erforderlich und greift nur unerheblich in die Mietsache ein."
    ({maintenance with neededToMaintainCondition := .yes, neededToRestoreCondition := .no, negligibleInterference := .yes}.findings lease),
  caseOf "BAU-555A-ZWINGENDE-SOFORTMASSNAHME" "Die Einwirkung ist nicht gering. Die sofortige Ausführung ist zwingend."
    ({maintenance with immediateExecutionCompulsory := .yes}.findings business),
  caseOf "BAU-555A-AUSNAHME-OFFEN" "Eine unerhebliche Einwirkung ist nicht festgestellt. Die zwingende sofortige Ausführung ist widerlegt."
    ({maintenance with negligibleInterference := .unknown}.findings lease),
  caseOf "BAU-555A-ERSTATTUNG" "Die nötige Aufwendung beträgt 100 Euro. 85 Euro sind rechtlich angemessen."
    (refund.findings maintenance lease),
  caseOf "BAU-555A-ERSTATTUNG-NACH-MIETENDE"
    "Die Aufwendung und die historische Zuordnung der Erhaltung sind belegt. Bei der späteren Prüfung ist das Mietverhältnis beendet."
    ({refund with reviewAt := 90}.findings maintenance ended) 90,
  caseOf "BAU-555A-VORSCHUSS" "Der Mieter verlangt vor Entstehung der Aufwendung einen zugeordneten Vorschuss."
    (request.findings maintenance lease),
  caseOf "BAU-555A-VORSCHUSS-ANDERER-AUFWAND" "Das Verlangen ist ausdrücklich einer anderen Aufwendung zugeordnet."
    ({request with demandedForThisExpense := .no}.findings maintenance lease),
  caseOf "BAU-555A-KLAUSEL" "Eine Klausel schränkt den Aufwendungsersatz bei Wohnraummiete zum Nachteil des Mieters ein."
    [clause.finding lease 60],
  caseOf "BAU-555A-KLAUSEL-GEWERBE" "Geprüft wird dieselbe Klausel unter § 555a Absatz 4 bei Nichtwohnraum."
    [clause.finding business 60],
  upgrade "BAU-555B-ENDENERGIE" "Die wirkungsbezogene Prüfung weist nachhaltige Endenergieeinsparung für die Mietsache nach."
    {energy with sustainablyProtectsClimate := .yes},
  upgrade "BAU-555B-HEIZUNG" "Eine nach einschlägigem § 42 rechtlich eingeordnete Heizungsanlage wird eingebaut." heating,
  upgrade "BAU-555B-HEIZUNG-OFFEN" "Die technische Einordnung der eingebauten Anlage nach § 42 ist offen."
    {heating with heating := .installed .unknown},
  upgrade "BAU-555B-PRIMAERENERGIE" "Die Maßnahme spart nachhaltig nicht erneuerbare Primärenergie. Nr. 1 ist widerlegt." primary,
  upgrade "BAU-555B-KLIMASCHUTZ" "Die Maßnahme schützt nachhaltig das Klima. Nr. 1 ist widerlegt." climate,
  upgrade "BAU-555B-ENDENERGIE-OFFEN" "Klimaschutz ist belegt. Der vorrangige Tatbestand der energetischen Modernisierung ist offen."
    {climate with sustainablySavesFinalEnergyForThisProperty := .unknown},
  upgrade "BAU-555B-WASSER" "Die bauliche Änderung reduziert den Wasserverbrauch nachhaltig."
    {modern with sustainablyReducesWaterUse := .yes},
  upgrade "BAU-555B-GEBRAUCHSWERT" "Die bauliche Änderung erhöht den Gebrauchswert der Mietsache nachhaltig."
    {modern with sustainablyIncreasesUtilityOfThisProperty := .yes},
  upgrade "BAU-555B-GLASFASER" "Erstmaliger Anschluss mittels Glasfaser an ein öffentliches Netz mit rechtlich festgestellter sehr hoher Kapazität." fibre,
  upgrade "BAU-555B-GLASFASER-BESTAND" "Für die Mietsache ist ein solcher erstmaliger Anschluss ausdrücklich widerlegt."
    {fibre with fibre := {fibre.fibre with initialFibreConnection := .no}},
  upgrade "BAU-555B-WOHNVERHAELTNISSE" "Die bauliche Änderung verbessert die allgemeinen Wohnverhältnisse auf Dauer."
    {modern with improvesGeneralHousingConditionsDurably := .yes},
  upgrade "BAU-555B-FREMDUMSTAND" "Die bauliche Veränderung beruht auf einer nicht zu vertretenden Auflage. Eine gleichzeitige Erhaltungsbeurteilung schließt Erhaltung aus." external,
  upgrade "BAU-555B-DOCHERHALTUNG" "Dieselben Arbeiten sind zur Instandsetzung der Mietsache erforderlich."
    {external with notMaintenance := .assessment maintenance},
  upgrade "BAU-555B-NEUER-WOHNRAUM" "Die bauliche Veränderung schafft neuen Wohnraum."
    {modern with createsNewHousing := .yes} ]

end Examples

def package : Package where
  id := "maintenance-and-modernisation"
  title := "Erhaltung, Aufwendungen und Einordnung baulicher Maßnahmen (§§ 555a–555b BGB)"
  cases := Examples.cases

end GermanLegalLean.BGB.MaintenanceAndModernisation
