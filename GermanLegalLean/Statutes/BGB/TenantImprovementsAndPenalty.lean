import GermanLegalLean.Statutes.BGB.LeaseObligationsAndRentReduction

namespace GermanLegalLean.BGB.TenantImprovementsAndPenalty

open LeaseObligationsAndRentReduction (LeaseContext LeaseRef ProjectRef)
open PerformanceBreach (Occurrence)

abbrev accessSource := "bgb.554.1.1.accessibility-purpose"
abbrev chargingSource := "bgb.554.1.1.vehicle-charging-purpose"
abbrev burglarySource := "bgb.554.1.1.burglary-protection-purpose"
abbrev solarSource := "bgb.554.1.1.plug-in-solar-purpose"
abbrev permissionSource := "bgb.554.1.1.tenant-may-demand-permission"
abbrev balanceSource := "bgb.554.1.2.unreasonable-despite-tenant-interests"
abbrev undertakingSource := "bgb.554.1.3.tenant-may-assume-special-security"
abbrev administrationSource := "bgb.554.1.3.corresponding-money-security-administration"
abbrev adverseSource := "bgb.554.2.1.adverse-deviation-ineffective"
abbrev penaltySource := "bgb.555.1.tenant-penalty-promise-ineffective"

private def fact (src label : String) (value : Evidence) : Guard := .fact label value [src]

inductive Extension where
  | housingOnly
  | includingNonResidentialRooms
  | includingLandAndNonResidentialRooms (leaseOfLand : Evidence)
  deriving Repr

/-- The extension is chosen per sentence from the reference catalogue in § 578. -/
def leaseType (lease : LeaseContext) (extent : Extension) (source : String) : Guard :=
  match lease.kind, extent with
  | .nonResidentialRooms, .includingNonResidentialRooms
  | .nonResidentialRooms, .includingLandAndNonResidentialRooms _ =>
    fact source "Dieser Vertrag über Nichtwohnräume fällt unter die entsprechende Anwendung nach § 578 Abs. 2"
      lease.identifiedKind
  | .otherProperty, .includingLandAndNonResidentialRooms land => .all [
    fact source "Der vom Wohnraum zu unterscheidende Mietgegenstand ist rechtlich eingeordnet" lease.identifiedKind,
    fact source "Dieser Vertrag vermietet ein Grundstück im Sinn des § 578 Abs. 1" land]
  | _, _ => lease.residential source

/-- The time of an event is compared only once that event is established. -/
def observedEvent (event : Occurrence) (atTime : Tick) (source label : String) : Guard :=
  match event.established with
  | .yes => .all [.check (label ++ " ist konkret bezeichnet") !event.name.isEmpty, event.observed atTime label [source]]
  | other => fact source (label ++ " ist für den Bezugspunkt festgestellt") other

/-- Avoid treating the placeholder time of an unconfirmed formation as evidence. -/
def contractAt (lease : LeaseContext) (atTime : Tick) (source : String) : Guard :=
  match lease.formation.established with
  | .yes | .no => lease.contract atTime source
  | other => .all [
    fact source "Zeitlich einschlägiger Vertragsschluss zwischen diesen Parteien ist nachgewiesen" other,
    fact source "Für diese Parteien besteht der konkret bezeichnete Vertrag" lease.legallyAConcludedLease,
    fact source "Die gepinnte Vorschrift ist für diesen Vorgang anwendbar" lease.pinnedRegimeApplies]

inductive Purpose where
  | accessibility | vehicleCharging | burglaryProtection | plugInSolar
  deriving Repr

def Purpose.source : Purpose → String
  | .accessibility => accessSource
  | .vehicleCharging => chargingSource
  | .burglaryProtection => burglarySource
  | .plugInSolar => solarSource

structure ProjectReview where
  project : ProjectRef
  assessedAt : Tick
  structuralAlterationOfRentedThing : Evidence := .unknown
  leaseOfLand : Evidence := .unknown
  useByPersonsWithDisabilities : Evidence := .unknown
  chargingOfElectricVehicles : Evidence := .unknown
  protectsAgainstBurglary : Evidence := .unknown
  producesElectricityThroughPlugInSolar : Evidence := .unknown
  unreasonableEvenConsideringTenantInterests : Evidence := .unknown
  deriving Repr

def ProjectReview.base (r : ProjectReview) (lease : LeaseContext) (src : String) : Guard := .all [
  .check "Es geht um dieselbe Mietsache und ein bestimmtes Bauvorhaben" (r.project.lease == lease.key && !r.project.works.isEmpty),
  contractAt lease r.assessedAt src,
  lease.period.contains r.assessedAt src "Laufende Mietzeit der konkret zugeordneten Mietsache",
  leaseType lease (.includingLandAndNonResidentialRooms r.leaseOfLand) src,
  fact src "Das bestimmte Vorhaben ist eine bauliche Veränderung dieser Mietsache" r.structuralAlterationOfRentedThing]

def ProjectReview.purpose (r : ProjectReview) (p : Purpose) : Guard :=
  let (label, evidence) := match p with
    | .accessibility => ("Das konkrete Vorhaben dient dem Gebrauch durch Menschen mit Behinderungen", r.useByPersonsWithDisabilities)
    | .vehicleCharging => ("Das konkrete Vorhaben dient dem Laden elektrisch betriebener Fahrzeuge", r.chargingOfElectricVehicles)
    | .burglaryProtection => ("Das konkrete Vorhaben dient dem Einbruchsschutz", r.protectsAgainstBurglary)
    | .plugInSolar => ("Das konkrete Vorhaben dient der Stromerzeugung durch Steckersolargeräte", r.producesElectricityThroughPlugInSolar)
  fact p.source label evidence

def ProjectReview.protected (r : ProjectReview) (lease : LeaseContext) : Guard := .all [
  r.base lease permissionSource,
  .any ([Purpose.accessibility, .vehicleCharging, .burglaryProtection, .plugInSolar].map r.purpose)]

def ProjectReview.unreasonable (r : ProjectReview) : Guard :=
  fact balanceSource "Die bestimmte bauliche Veränderung ist dem Vermieter auch nach Würdigung der Mieterinteressen unzumutbar"
    r.unreasonableEvenConsideringTenantInterests

def ProjectReview.permission (r : ProjectReview) (lease : LeaseContext) : Guard :=
  .all [r.protected lease, .deny r.unreasonable]

def ProjectReview.excluded (r : ProjectReview) (lease : LeaseContext) : Guard :=
  .all [r.protected lease, r.unreasonable]

private def emit (id : String) (sources : List String) (subject outcome : String) (guard : Guard) (atTime : Tick) : Branch String :=
  ⟨id, sources, subject, outcome, guard, if guard.established then some atTime else none⟩

def ProjectReview.findings (r : ProjectReview) (lease : LeaseContext) : List (Branch String) :=
  let subject := lease.key.subject ++ " · " ++ r.project.works
  let purposeFindings := [Purpose.accessibility, .vehicleCharging, .burglaryProtection, .plugInSolar].map fun p =>
    let (id, description) := match p with
      | .accessibility => ("554-accessibility", "Das Bauvorhaben dient dem Gebrauch durch Menschen mit Behinderungen.")
      | .vehicleCharging => ("554-vehicle-charging", "Das Bauvorhaben dient dem Laden elektrisch betriebener Fahrzeuge.")
      | .burglaryProtection => ("554-burglary-protection", "Das Bauvorhaben dient dem Einbruchsschutz.")
      | .plugInSolar => ("554-plug-in-solar", "Das Bauvorhaben dient der Stromerzeugung durch Steckersolargeräte.")
    emit id [p.source] subject description (.all [r.base lease p.source, r.purpose p]) r.assessedAt
  purposeFindings ++ [
    emit "554-tenant-may-demand-permission" [permissionSource, balanceSource] subject
      "Der Mieter kann die Erlaubnis für das bestimmte Bauvorhaben verlangen."
      (r.permission lease) r.assessedAt,
    emit "554-unreasonable-project-excludes-permission-claim" [balanceSource] subject
      "Für dieses geschützte Bauvorhaben scheitert der Anspruch an der festgestellten Unzumutbarkeit."
      (r.excluded lease) r.assessedAt,
    emit "554-tenant-may-assume-connected-special-security" [undertakingSource] subject
      "Der Mieter kann sich im Zusammenhang mit der baulichen Veränderung zu einer besonderen Sicherheit verpflichten."
      (r.protected lease) r.assessedAt]

structure SpecialSecurity where
  project : ProjectRef
  id : String
  tenant : String
  landlord : String
  undertaken : Occurrence
  boundToThisAlteration : Evidence := .unknown
  effectiveSpecialUndertakingByTenant : Evidence := .unknown
  deriving Repr

def SpecialSecurity.applies (s : SpecialSecurity) (r : ProjectReview) (lease : LeaseContext) : Guard := .all [
  r.protected lease,
  .check "Sicherheitsabrede, Mieter und Vermieter gehören zum selben Bauvorhaben und Vertrag"
    (s.project == r.project && s.tenant == lease.key.tenant && s.landlord == lease.key.landlord && !s.id.isEmpty),
  observedEvent s.undertaken r.assessedAt undertakingSource "Annahme der besonderen Verpflichtung durch den Mieter",
  fact undertakingSource "Diese besondere Sicherheit ist genau der baulichen Veränderung zugeordnet" s.boundToThisAlteration,
  fact undertakingSource "Der Mieter ist diese besondere Sicherheitsverpflichtung wirksam eingegangen" s.effectiveSpecialUndertakingByTenant]

structure SecurityPayment where
  securityId : String
  project : ProjectRef
  recipient : String
  transfer : Occurrence
  isMoneyEntrustedToLandlordUnderThisUndertaking : Evidence := .unknown
  deriving Repr

def SecurityPayment.applies (p : SecurityPayment) (s : SpecialSecurity) (r : ProjectReview) (lease : LeaseContext) : Guard := .all [
  s.applies r lease,
  .check "Die Geldhingabe gehört zu derselben besonderen Sicherheit und demselben Vermieter"
    (p.securityId == s.id && p.project == s.project && p.recipient == lease.key.landlord),
  observedEvent p.transfer r.assessedAt administrationSource "Tatsächliche Überlassung der Geldsumme",
  fact administrationSource "Dieser Betrag wurde dem Vermieter als Geldsicherheit aus der bezeichneten Verpflichtung überlassen"
    p.isMoneyEntrustedToLandlordUnderThisUndertaking]

def securityAdministration (p : SecurityPayment) (s : SpecialSecurity) (r : ProjectReview) (lease : LeaseContext) : Branch String :=
  emit "554-special-money-security-subject-to-551-3" [undertakingSource, administrationSource] (lease.key.subject ++ " · " ++ s.id)
    "Die Verwaltung dieses überlassenen Geldbetrags richtet sich entsprechend nach § 551 Abs. 3."
    (p.applies s r lease) r.assessedAt

inductive LeaseClauseKind where
  | adverseTenantAlteration (project : ProjectRef) (deviatesToTenantsDetriment : Evidence)
  | tenantPromisedContractualPenalty (promiseIsPenaltyInFavourOfLandlord : Evidence)
  deriving Repr

structure LeaseClause where
  lease : LeaseRef
  id : String
  tenant : String
  landlord : String
  agreed : Occurrence
  agreementExistsForTheseParties : Evidence := .unknown
  kind : LeaseClauseKind
  deriving Repr

def LeaseClause.base (c : LeaseClause) (lease : LeaseContext) (time : Tick) (src : String) : Guard := .all [
  contractAt lease time src,
  .check "Die Vereinbarung gehört zu diesem Vertrag und seinen Parteien"
    (c.lease == lease.key && c.tenant == lease.key.tenant && c.landlord == lease.key.landlord && !c.id.isEmpty),
  observedEvent c.agreed time src "Abschluss der bestimmten Vereinbarung",
  fact src "Diese Abrede wurde zwischen den Parteien für das bezeichnete Mietverhältnis vereinbart"
    c.agreementExistsForTheseParties]

def LeaseClause.adverseAlterationIsIneffective (c : LeaseClause) (lease : LeaseContext) (r : ProjectReview) : Guard :=
  match c.kind with
  | .adverseTenantAlteration project adverse => .all [
    c.base lease r.assessedAt adverseSource,
    .check "Die Abrede beeinträchtigt das konkret beurteilte Bauvorhaben" (project == r.project),
    r.protected lease,
    fact adverseSource "Die Abrede weicht für diese Veränderung zu Lasten des Mieters von § 554 ab" adverse]
  | .tenantPromisedContractualPenalty _ => .bottom

def LeaseClause.penaltyIsIneffective (c : LeaseClause) (lease : LeaseContext) (time : Tick) : Guard :=
  match c.kind with
  | .tenantPromisedContractualPenalty promise => .all [
    c.base lease time penaltySource,
    leaseType lease .housingOnly penaltySource,
    fact penaltySource "Der Mieter hat dem Vermieter in dieser Abrede eine Vertragsstrafe versprochen" promise]
  | .adverseTenantAlteration _ _ => .bottom

def LeaseClause.alterationRule (c : LeaseClause) (lease : LeaseContext) (r : ProjectReview) : Branch String :=
  emit "554-adverse-lease-clause-ineffective" [adverseSource] (lease.key.subject ++ " · " ++ c.id)
    "Die zum Nachteil des Mieters abweichende Abrede zu diesem Bauvorhaben ist unwirksam."
    (c.adverseAlterationIsIneffective lease r) r.assessedAt

def LeaseClause.penaltyRule (c : LeaseClause) (lease : LeaseContext) (time : Tick) : Branch String :=
  emit "555-residential-penalty-agreement-ineffective" [penaltySource] (lease.key.subject ++ " · " ++ c.id)
    "Die Vereinbarung der Vertragsstrafe des Mieters zugunsten des Vermieters ist unwirksam."
    (c.penaltyIsIneffective lease time) time

open Guard in
theorem permissionRequiresPositiveProofAgainstUnreasonableness (r : ProjectReview) (lease : LeaseContext) :
    (r.permission lease).established = true → r.unreasonableEvenConsideringTenantInterests = .no := by
  simp [ProjectReview.permission, ProjectReview.unreasonable, fact, Guard.fact, all, deny, established]

namespace Examples

private def key : LeaseRef := ⟨"Vertrag V554", "Wohnung mit Balkon B", "Vera", "Noa"⟩
private def lease : LeaseContext := ⟨key, ⟨"Vertragsschluss", 10, .yes⟩, ⟨12, none, 100, .yes⟩,
  100, .residential, .yes, .yes, .yes⟩
private def rooms : LeaseContext := {lease with kind := .nonResidentialRooms}
private def terrain : LeaseContext := {lease with kind := .otherProperty}
private def solar : ProjectReview := ⟨⟨key, "Befestigung des Steckersolargeräts am Balkon"⟩, 40,
  .yes, .unknown, .no, .no, .no, .yes, .no⟩
private def accessibility : ProjectReview := {solar with useByPersonsWithDisabilities := .yes, producesElectricityThroughPlugInSolar := .no}
private def charging : ProjectReview := {solar with chargingOfElectricVehicles := .yes, producesElectricityThroughPlugInSolar := .no}
private def burglary : ProjectReview := {solar with protectsAgainstBurglary := .yes, producesElectricityThroughPlugInSolar := .no}
private def noBuildingChange := {solar with structuralAlterationOfRentedThing := .no}
private def uncertainBalance := {solar with unreasonableEvenConsideringTenantInterests := .unknown}
private def burden := {solar with unreasonableEvenConsideringTenantInterests := .yes}
private def security : SpecialSecurity := ⟨solar.project,"Sonderkaution K554",key.tenant,key.landlord,⟨"Sicherheit vereinbart",31,.yes⟩,.yes,.yes⟩
private def deposited : SecurityPayment := ⟨security.id,solar.project,key.landlord,⟨"Betrag überlassen",32,.yes⟩,.yes⟩
private def offered : SecurityPayment := {deposited with transfer := ⟨"Noch keine erfasste Zahlung",92,.unknown⟩}
private def adverse : LeaseClause := ⟨key,"Pauschaler Ausschluss",key.tenant,key.landlord,⟨"Klausel vereinbart",10,.yes⟩,.yes,
  .adverseTenantAlteration solar.project .yes⟩
private def penalty : LeaseClause := {adverse with id := "Vertragsstrafe", kind := .tenantPromisedContractualPenalty .yes}

private def openGuard (g : Guard) := !g.established && !g.established false

theorem purposesNeedStructuralChangeAndAnApplicableLease :
    (accessibility.permission lease).established && (charging.permission lease).established &&
    (burglary.permission lease).established && (solar.permission lease).established &&
    (solar.permission rooms).established && ({solar with leaseOfLand := .yes}.permission terrain).established &&
    openGuard (solar.permission terrain) &&
    (noBuildingChange.permission lease).established false := by decide

theorem balancingUsesEvidenceOnTheSameClaim :
    (burden.excluded lease).established && (burden.permission lease).established false &&
    openGuard (uncertainBalance.permission lease) && openGuard (uncertainBalance.excluded lease) := by decide

theorem actualSpecialSecurityAndItsAssignmentAreRequiredForAdministration :
    (deposited.applies security solar lease).established &&
    openGuard (offered.applies security solar lease) &&
    ({deposited with recipient := key.tenant}.applies security solar lease).established false &&
    ({deposited with securityId := "Andere Mietkaution"}.applies security solar lease).established false := by decide

theorem invalidityIsSpecificToTheClauseAndItsProtectedLease :
    (adverse.adverseAlterationIsIneffective lease solar).established &&
    ({adverse with kind := .adverseTenantAlteration {solar.project with works := "Andere Leitung"} .yes}.adverseAlterationIsIneffective lease solar).established false &&
    (penalty.penaltyIsIneffective lease 40).established && (penalty.penaltyIsIneffective rooms 40).established false &&
    openGuard (penalty.penaltyIsIneffective {lease with kind := .unresolved} 40) := by decide

private def caseOf (id description : String) (findings : List (Branch String)) : PackageCase :=
  { id, description, asOf := some 40, findings }

def cases : List PackageCase := [
  caseOf "BAU-554-BARRIERE" "Ein Umbau dient dem selbständigen Gebrauch der Wohnung durch Menschen mit Behinderungen."
    (accessibility.findings lease),
  caseOf "BAU-554-LADESAEULE" "Ein zugeordnetes bauliches Vorhaben dient dem Laden elektrisch betriebener Fahrzeuge in gemieteten Nichtwohnräumen."
    (charging.findings rooms),
  caseOf "BAU-554-EINBRUCH" "Die bauliche Verstärkung dient dem Einbruchsschutz."
    (burglary.findings lease),
  caseOf "BAU-554-SOLAR" "Für die solarbezogene bauliche Veränderung ist die Unzumutbarkeit nach Interessenabwägung widerlegt."
    (solar.findings lease),
  caseOf "BAU-554-GRUNDSTUECK" "Das Vorhaben betrifft ein Mietverhältnis über ein rechtlich zugeordnetes Grundstück."
    ({solar with leaseOfLand := .yes}.findings terrain),
  caseOf "BAU-554-OHNE-BAULICHE-AENDERUNG" "Die bauliche Veränderung der Mietsache ist ausdrücklich widerlegt."
    (noBuildingChange.findings lease),
  caseOf "BAU-554-ABWAEGUNG-OFFEN" "Ob die Maßnahme dem Vermieter nach Würdigung der Mieterinteressen zugemutet werden kann, ist offen."
    (uncertainBalance.findings lease),
  caseOf "BAU-554-UNZUMUTBAR" "Nach Würdigung der Mieterinteressen ist das bestimmte Vorhaben als unzumutbar eingeordnet."
    (burden.findings lease),
  caseOf "BAU-554-SONDERKAUTION" "Ein Geldbetrag aus der besonderen Sicherheitsverpflichtung ist dem Vermieter tatsächlich überlassen."
    [securityAdministration deposited security solar lease],
  caseOf "BAU-554-ZAHLUNG-OFFEN" "Die besondere Sicherheit ist vereinbart, die Überlassung eines Geldbetrags ist zum Prüfzeitpunkt offen."
    [securityAdministration offered security solar lease],
  caseOf "BAU-554-ANDERE-SICHERHEIT" "Die erfasste Geldhingabe gehört zu einer anderen Sicherheit."
    [securityAdministration {deposited with securityId := "Andere Mietkaution"} security solar lease],
  caseOf "BAU-554-NACHTEILIGE-KLAUSEL" "Eine zugeordnete Vereinbarung schließt den Anspruch für dieses Vorhaben zu Lasten des Mieters aus."
    [adverse.alterationRule lease solar],
  caseOf "BAU-555-VERTRAGSSTRAFE" "Der Wohnraummieter hat der Vermieterin eine Vertragsstrafe versprochen."
    [penalty.penaltyRule lease 40],
  caseOf "BAU-555-NICHTWOHNRAUM" "Dieselbe Ausgestaltung eines Versprechens wird an einem Nichtwohnraumvertrag nur nach § 555 geprüft."
    [penalty.penaltyRule rooms 40] ]

end Examples

def package : Package where
  id := "tenant-improvements-and-penalty"
  title := "Bauliche Veränderungen durch Mieter und Vertragsstrafe (§§ 554–555 BGB)"
  cases := Examples.cases

end GermanLegalLean.BGB.TenantImprovementsAndPenalty
