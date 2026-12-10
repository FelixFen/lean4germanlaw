import GermanLegalLean.Statutes.BGB.TestamentaryExecutorLitigation

namespace GermanLegalLean.BGB.TestamentaryExecutorRelease

open InheritanceAcceptance (Observed)
open TestamentaryExecutorAppointment (OfficeKey)
open TestamentaryExecutorAssumption (AppointmentRef)
open TestamentaryExecutorDuties (EstateAsset OfficeState)
open TestamentaryExecutorLitigation (HeirParty ManagementAt)

abbrev surrenderSource := "bgb.2217.1.1.release-of-obviously-unneeded-estate-assets-on-request"
abbrev endManagementSource := "bgb.2217.1.2.management-authority-ends-on-release"
abbrev securitySource := "bgb.2217.2.1.security-bars-refusal-on-specified-liability-grounds"

private def fact (source label : String) (e : Evidence) : Guard := .fact label e [source]
private def gap (source label : String) : Guard := fact source label .unknown

private def emit (id subject outcome : String) (source : String) (g : Guard) (t : Option Tick) :
    Branch String :=
  ⟨id, [source], subject, outcome, g, if g.established then t else none⟩

structure ReleaseRequest where
  office : AppointmentRef
  id : String
  asset : EstateAsset
  heir : HeirParty
  addressedTo : String
  received : Observed
  demandIsLegallyEffectiveForThisAsset : Evidence := .unknown
  deriving Repr

def ReleaseRequest.bound (d : ReleaseRequest) (o : OfficeState) (source : String) : Guard := .all [
  o.operative [source],
  d.heir.bound o source,
  .check "Verlangen, Amtsinhaber, bestimmter Gegenstand und Nachlass sind eindeutig zugeordnet"
    (d.office == o.ref && d.asset.office == o.ref && !d.id.isEmpty && !d.asset.id.isEmpty &&
      d.addressedTo == o.accepted.person),
  d.received.byTime "Verlangen auf Überlassung genau dieses Nachlassgegenstands liegt vor" o.atTime [source],
  fact source "Das Verlangen ist für diesen Erben und Gegenstand rechtlich wirksam"
    d.demandIsLegallyEffectiveForThisAsset]

inductive TimingOfLegacyOrBurden where
  | conditional | deferred | immediatelyUnconditional | unknown | disputed
  deriving Repr

def TimingOfLegacyOrBurden.covered : TimingOfLegacyOrBurden → Guard
  | .conditional | .deferred => .top
  | .immediatelyUnconditional => .bottom
  | .unknown => gap securitySource "Bedingung oder Betagung dieses Vermächtnisses oder dieser Auflage ist geprüft"
  | .disputed => fact securitySource "Bedingung oder Betagung dieser Leistung ist streitig" .disputed

inductive RetentionGround where
  | ordinaryEstateDebt
  | legacy (timing : TimingOfLegacyOrBurden)
  | testamentaryBurden (timing : TimingOfLegacyOrBurden)
  | other | unknown | disputed
  deriving Repr

def RetentionGround.covered : RetentionGround → Guard
  | .ordinaryEstateDebt => .top
  | .legacy timing | .testamentaryBurden timing => timing.covered
  | .other => .bottom
  | .unknown => gap securitySource "Grund des Zurückbehaltens ist rechtlich eingeordnet"
  | .disputed => fact securitySource "Grund der verweigerten Überlassung ist streitig" .disputed

structure SecuredLiability where
  estate : OfficeKey
  asset : String
  liability : String
  kind : RetentionGround
  relevantAsStatedGroundForRetention : Evidence := .unknown
  deriving Repr

structure SecurityTender where
  office : AppointmentRef
  request : String
  asset : String
  liability : String
  instrument : String
  heir : String
  given : Observed
  legallyProvidedByThisHeir : Evidence := .unknown
  adequateForPaymentOrExecutionOfThisLiability : Evidence := .unknown
  deriving Repr

def SecurityTender.barsRefusal (s : SecurityTender) (d : ReleaseRequest) (l : SecuredLiability)
    (a : ManagementAt) (o : OfficeState) : Guard := .all [
  d.bound o securitySource, a.covers d.asset o securitySource,
  .check "Sicherheit ist genau diesem Erben, Verlangen, Gegenstand und Behaltensgrund zugeordnet"
    (s.office == o.ref && s.request == d.id && s.asset == d.asset.id && l.asset == d.asset.id &&
      l.estate == o.context.key && s.liability == l.liability && !l.liability.isEmpty &&
      !s.instrument.isEmpty && s.heir == d.heir.person),
  l.kind.covered,
  fact securitySource "Die bezeichnete Verbindlichkeit oder Anordnung trägt gerade diesen Behaltensgrund"
    l.relevantAsStatedGroundForRetention,
  s.given.byTime "Sicherheit für diese Position ist bereits geleistet" o.atTime [securitySource],
  fact securitySource "Die konkrete Sicherheitsleistung ist rechtlich diesem Erben zuzurechnen"
    s.legallyProvidedByThisHeir,
  fact securitySource "Die Sicherheit genügt zur Berichtigung der Verbindlichkeit oder Ausführung von Vermächtnis oder Auflage"
    s.adequateForPaymentOrExecutionOfThisLiability]

structure SecurityReview where
  liability : SecuredLiability
  tender : SecurityTender
  noOtherGroundRequiresRetainingTheAsset : Evidence := .unknown
  deriving Repr

structure ReleaseReview where
  request : ReleaseRequest
  management : ManagementAt
  evidentlyUnneededForThisOfficesDuties : Evidence := .unknown
  security : Option SecurityReview := none
  deriving Repr

def ReleaseReview.owed (r : ReleaseReview) (o : OfficeState) : Guard := .all [
  r.request.bound o surrenderSource, r.management.covers r.request.asset o surrenderSource,
  .any [fact surrenderSource "Für die zugewiesenen Obliegenheiten braucht der Amtsinhaber den Gegenstand offenbar nicht"
      r.evidentlyUnneededForThisOfficesDuties,
    match r.security with
    | some s => .all [s.tender.barsRefusal r.request s.liability r.management o,
        fact securitySource "Nach Sicherstellung der bezeichneten Verbindlichkeit verbleibt nach vollständiger Prüfung kein weiterer Bedarf zur Erfüllung der Obliegenheiten"
          s.noOtherGroundRequiresRetainingTheAsset]
    | none => gap securitySource "Eine abweichende Freigabepflicht aufgrund gestellter Sicherheit ist geprüft"]]

/-- Historische Überlassung ist ein eigenes Ereignis. Sie kann auch ohne Verlangen vollzogen werden. -/
structure Handover where
  office : AppointmentRef
  asset : String
  executor : String
  heir : String
  occurred : Observed
  officeHeldAtHandover : Evidence := .unknown
  assetWasSubjectToThisAdministration : Evidence := .unknown
  recipientWasHeirAtHandover : Evidence := .unknown
  legallyReleasedForFreeDisposition : Evidence := .unknown
  deriving Repr

def Handover.endsManagement (h : Handover) (o : OfficeState) (asset expectedHeir : String) : Guard :=
  let refs := [endManagementSource]
  .all [o.context.bound refs,
    .check "Überlassung betrifft denselben Gegenstand und die bezeichnete Amts- und Erbenstellung"
      (h.office == o.ref && h.executor == o.accepted.person && h.asset == asset && !asset.isEmpty &&
        h.heir == expectedHeir && !expectedHeir.isEmpty && expectedHeir != o.context.will.testator),
    h.occurred.byTime "Der Gegenstand wurde tatsächlich bis zum maßgeblichen Zeitpunkt zur freien Verfügung überlassen"
      o.atTime refs,
    match h.occurred.time with
    | some t =>
      if t == o.atTime &&
          ((h.officeHeldAtHandover == .yes && o.stillHoldsThisOfficeAtTime == .no) ||
           (h.officeHeldAtHandover == .no && o.stillHoldsThisOfficeAtTime == .yes)) then
        fact endManagementSource "Die Amtsnachweise am gleichen Handlungszeitpunkt widersprechen einander" .disputed
      else
        ({o with atTime := t, stillHoldsThisOfficeAtTime := h.officeHeldAtHandover}).operative refs
    | none => gap endManagementSource "Amtsführung ist dem Zeitpunkt der Überlassung zugeordnet",
    fact endManagementSource "Der Gegenstand unterlag bis zur Überlassung genau dieser Verwaltung"
      h.assetWasSubjectToThisAdministration,
    fact endManagementSource "Die empfangende Person war damals Erbe dieses Nachlasses" h.recipientWasHeirAtHandover,
    fact endManagementSource "Der konkrete Vorgang war rechtlich eine Überlassung zur freien Verfügung"
      h.legallyReleasedForFreeDisposition]

def ReleaseReview.findings (r : ReleaseReview) (o : OfficeState) (h : Handover) :
    List (Branch String) :=
  let asset := r.request.asset.id
  let released := h.endsManagement o asset r.request.heir.person
  let simultaneouslyManaged := r.management.covers r.request.asset o surrenderSource
  let consistent := if released.established && simultaneouslyManaged.established then
    fact endManagementSource
      "Belegte Überlassung und behauptete fortdauernde Verwaltung desselben Gegenstands sind ohne Erklärung unvereinbar"
      .disputed
    else .top
  [emit "2217-executor-owes-release-of-the-specific-estate-asset" asset
      "Der Testamentsvollstrecker schuldet dem Erben die Überlassung dieses Gegenstands zur freien Verfügung."
      surrenderSource (.all [consistent,r.owed o]) (some o.atTime),
   emit "2217-release-ends-the-executors-administration-of-this-specific-asset" asset
      "Mit der wirksamen Überlassung endet die Verwaltungsbefugnis dieses Testamentsvollstreckers für den bezeichneten Nachlassgegenstand."
      endManagementSource released h.occurred.time] ++
  r.security.toList.map fun s =>
    emit "2217-security-precludes-refusal-on-the-specified-ground" s.liability.liability
      "Wegen der so gesicherten bezeichneten Verbindlichkeit oder Anordnung darf der Testamentsvollstrecker die Überlassung dieses Gegenstands nicht verweigern."
      securitySource (.all [consistent,s.tender.barsRefusal r.request s.liability r.management o]) s.tender.given.time

namespace Examples

open TestamentaryExecutorLitigation.Examples (office)

private def cabinet : EstateAsset := ⟨office.ref, "Archivschrank S14", .yes, .yes⟩

private def demanded : ReleaseRequest :=
  ⟨office.ref, "Überlassungsverlangen U46", cabinet, ⟨office.context.key, "Melina Wolke", .yes, .unknown⟩,
    office.accepted.person, Observed.at 710, .yes⟩

private def managing : ManagementAt := .entrusted ⟨office.ref, .asset cabinet.id, .yes⟩ .yes

private def release : ReleaseReview := ⟨demanded, managing, .yes, none⟩

private def tender : SecurityTender :=
  ⟨office.ref, demanded.id, cabinet.id, "Verbindlichkeit F58", "Sicherungsurkunde E51",
    demanded.heir.person, Observed.at 800, .yes, .yes⟩

private def secured (ground : RetentionGround) : SecurityReview :=
  ⟨⟨office.context.key, cabinet.id, tender.liability, ground, .yes⟩, tender, .no⟩

private def releaseVia (ground : RetentionGround) (otherGroundsExcluded : Evidence := .yes) :
    ReleaseReview :=
  ⟨demanded, managing, .no,
    some {secured ground with noOtherGroundRequiresRetainingTheAsset := otherGroundsExcluded}⟩

private def handed : Handover :=
  ⟨office.ref, cabinet.id, office.accepted.person, demanded.heir.person,
    Observed.at 850, .yes, .yes, .yes, .yes⟩

private def openFinding (g : Guard) : Bool := !g.established && !g.established false

set_option maxRecDepth 17000
set_option maxHeartbeats 24000000

theorem a_demand_for_obviously_unneeded_property_does_not_itself_end_administration :
    (release.owed office).established &&
    ({release with request.received := Observed.absent}.owed office).established false &&
    ({release with management := .noAuthority .yes}.owed office).established false &&
    openFinding ({release with evidentlyUnneededForThisOfficesDuties := .unknown}.owed office) &&
    ({handed with occurred := Observed.absent}.endsManagement office cabinet.id demanded.heir.person).established false &&
    (handed.endsManagement (office 849) cabinet.id demanded.heir.person).established false &&
    (handed.endsManagement (office 850) cabinet.id demanded.heir.person).established := by decide

theorem only_an_actual_release_of_the_identified_asset_ends_this_management_power :
    let ended := {office with stillHoldsThisOfficeAtTime := .no}
    (handed.endsManagement ended cabinet.id demanded.heir.person).established &&
    (handed.endsManagement ended "Anderer Gegenstand" demanded.heir.person).established false &&
    (handed.endsManagement ended cabinet.id "Andere Person").established false &&
    ({handed with legallyReleasedForFreeDisposition := .no}.endsManagement ended cabinet.id demanded.heir.person).established false &&
    openFinding ({handed with assetWasSubjectToThisAdministration := .unknown}.endsManagement ended cabinet.id
      demanded.heir.person) &&
    ((release.findings office handed).any fun f => f.id == "2217-executor-owes-release-of-the-specific-estate-asset" &&
      f.guard.gaps.any (·.evidence == .disputed)) := by decide

theorem provision_of_adequate_security_removes_only_the_refusal_ground_which_it_covers :
    let ordinary := secured .ordinaryEstateDebt
    let conditional := secured (.legacy .conditional)
    let deferred := secured (.testamentaryBurden .deferred)
    (ordinary.tender.barsRefusal demanded ordinary.liability managing office).established &&
    (conditional.tender.barsRefusal demanded conditional.liability managing office).established &&
    (deferred.tender.barsRefusal demanded deferred.liability managing office).established &&
    (tender.barsRefusal demanded (secured (.legacy .immediatelyUnconditional)).liability managing office).established false &&
    ({tender with liability := "Unbekannte andere Schuld"}.barsRefusal demanded ordinary.liability managing office).established false &&
    ({tender with adequateForPaymentOrExecutionOfThisLiability := .no}.barsRefusal demanded ordinary.liability managing office).established false &&
    ((releaseVia .ordinaryEstateDebt).owed office).established &&
    ((releaseVia (.legacy .conditional) .no).owed office).established false &&
    openFinding ((releaseVia (.testamentaryBurden .deferred) .unknown).owed office) := by decide

private def demo (id description : String) (r : ReleaseReview) (o : OfficeState)
    (h : Handover := {handed with occurred := Observed.absent}) : PackageCase :=
  ⟨"TER-" ++ id, description, r.findings o h, some o.atTime, [],
    ["Die rechtliche Erforderlichkeit des Gegenstands, die Sicherheitsleistung und der tatsächliche Vollzug betreffen jeweils genau diese Amtsstellung und diesen Gegenstand."]⟩

def cases : List PackageCase := [
  demo "DEMAND" "Der Erbe verlangt Freigabe des offensichtlich unbenötigten Schranks. Die Überlassung ist zum Bewertungszeitpunkt noch ausstehend."
    release (office 849),
  demo "DELIVERED" "Mit belegter Überlassung zur freien Verfügung endet die Verwaltung genau dieses Schranks."
    release {office with stillHoldsThisOfficeAtTime := .no} handed,
  demo "WRONG-ASSET" "Belegt ist allein die Überlassung eines anderen Gegenstands."
    release office {handed with asset := "Anderes Regal"},
  demo "INCONSISTENT-MANAGEMENT" "Verwaltungsakte und beweiskräftige Überlassung weisen bei demselben Gegenstand eine unverträgliche Sachlage aus."
    release office handed,
  demo "NO-DEMAND" "Der Testamentsvollstrecker erhält keine Überlassungsanforderung für den bezeichneten Schrank."
    {release with request.received := Observed.absent} office {handed with occurred := Observed.absent},
  demo "ORDINARY-DEBT" "Eine geleistete Sicherheit deckt den Behaltensgrund aus der bezeichneten Nachlassverbindlichkeit."
    (releaseVia .ordinaryEstateDebt) office,
  demo "CONDITIONAL-LEGACY" "Die erbrachte Sicherheit erfasst das bedingte Vermächtnis."
    (releaseVia (.legacy .conditional)) office,
  demo "DEFERRED-BURDEN" "Die Auflage ist betagt und die dafür ausreichende Sicherheit geleistet. Der weitere Bedarf ist offen."
    (releaseVia (.testamentaryBurden .deferred) .unknown) office,
  demo "UNCOVERED-LEGACY" "Die konkrete Sicherungsregel trägt keinen Ausschluss der Verweigerung wegen des unbedingten und sofort fälligen Vermächtnisses."
    (releaseVia (.legacy .immediatelyUnconditional)) office]

end Examples

def package : Package :=
  ⟨"testamentary-executor-release", "Überlassung von Nachlassgegenständen (§ 2217 BGB)", Examples.cases⟩

end GermanLegalLean.BGB.TestamentaryExecutorRelease
