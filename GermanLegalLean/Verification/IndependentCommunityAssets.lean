import GermanLegalLean.Statutes.BGB.CommunityAssetAdministration

namespace GermanLegalLean.BGB.IndependentCommunityAssets

open FamilySupport MarriageContracts MarriageContractCare MarriageContractEffects
open CommunityAssetHoldings CommunityAssetAdministration
open MarriageImpediments (Key)

set_option maxRecDepth 26000
set_option maxHeartbeats 30000000

private def couple : Key := ⟨"Ehe A51", "Amina Kruse", "Jens Schmidt"⟩
private def contract (id : String) (signed : Tick) : MarriageContracts.Contract :=
  ⟨couple, id, .known signed, 750, .existing ⟨couple, signed, 750, .yes, .yes, .no⟩, .yes, .yes⟩
private def attendance (side : String) (date : Tick) : Appearance := ⟨side, side, "Termin A33", .known date, .yes⟩
private def declaration (side : String) : SpouseParticipation :=
  ⟨side,side,.personally,⟨some 45,.no,.no,.no,.no,.no⟩,.noneApplicable .yes⟩
private def agreement (id : String) (start : Tick) (change : Change := .chooseCommunity) : OperativeAgreement :=
  ⟨contract id start, ⟨id,"Vollständig erfasste ehevertragliche Abrede",.yes,[change],.yes⟩,
    .jointNotarial ⟨id,"Termin A33","Notarin Sander","Urkunde zum Vertrag " ++ id,
      attendance couple.first start,attendance couple.second start,.yes⟩,
    declaration couple.first,declaration couple.second,.noRestrictiveReferrals .yes,.known start,.yes,.yes,.yes⟩
private def firstAgreement := agreement "Erste Gütergemeinschaft" 165
private def firstCommunity : Community := ⟨firstAgreement, 260, .yes⟩
private def generalReview : Community := {firstCommunity with reviewedAt := 660}
private def receivedAsset : Asset :=
  ⟨couple,firstAgreement.contract.id,"Instrument K6",couple.first,"Eigentum am Instrument",.later (.known 410) .yes,.yes,.yes,.yes⟩
private def acquiredAsGift : TransferReservation :=
  ⟨receivedAsset.id,receivedAsset.spouse,"Lene Kunz",.known 410,.gift .yes .yes⟩
private def laterGift : Classification := ⟨generalReview,receivedAsset,[.transfer acquiredAsGift],.yes⟩
private def original : Asset := {receivedAsset with
  id := "Werkzeug W80"
  origin := .initial .yes}
private def firstReserve : ContractReservation := ⟨firstAgreement, original.id, original.spouse, "Klausel T11", .yes⟩
private def firstClassification : Classification := ⟨firstCommunity, original, [.agreement firstReserve], .yes⟩

private def ordinary : Classification := ⟨generalReview,original,[],.yes⟩
private def checkedLand : RegistryCorrection :=
  ⟨couple,ordinary.asset.id,couple.second,couple.first,"Recht R12",.land .no .yes,.yes⟩
private def ownRight : Classification :=
  {ordinary with asset.transferableThroughLegalTransaction := .no}
private def husbandGift : TransferReservation := {acquiredAsGift with transferor := couple.second}
private def testament : TransferReservation := {acquiredAsGift with
  transferor := "Luis Baum"
  basis := .testamentary "Testament Ü67" .yes}
private def openGuard (g : Guard) : Bool := !g.established && !g.established false
private def supported (rs : List (Branch String)) (id : String) : Bool := rs.any (fun r => r.id == id && r.supported)
private def budget : SupportBudget := ⟨generalReview,"Belegter Teil des Familienunterhalts J17","EUR",.income,
  some 127,some 95,some 15,.yes⟩

/-- Das Fehlen einer Ausnahmeklassifizierung setzt eine vollständige Prüfung voraus. -/
theorem established_ordinary_assets_enter_the_pool_at_their_own_time :
    ordinary.communityAsset.established ∧
    supported ordinary.rules "vorhandener-vermoegensgegenstand-wird-gesamtgut" ∧
    !supported ordinary.rules "spaeterer-erwerb-faellt-in-gesamtgut" ∧
    supported {ordinary with asset := receivedAsset}.rules "spaeterer-erwerb-faellt-in-gesamtgut" ∧
    openGuard {ordinary with allReservationPathsReviewed := .unknown}.communityAsset ∧
    openGuard {ordinary with asset.transferableThroughLegalTransaction := .unknown}.communityAsset := by decide

theorem land_register_eligibility_and_present_ship_registration_are_different_conditions :
    (checkedLand.qualified ordinary).established ∧
    ({checkedLand with requester := couple.first,respondent := couple.second}.qualified ordinary).established ∧
    ({checkedLand with requester := "Außenstehende Person"}.qualified ordinary).established false ∧
    ({checkedLand with register := .vessel .no}.qualified ordinary).established false ∧
    ({checkedLand with register := .vesselUnderConstruction .yes}.qualified ordinary).established ∧
    openGuard ({checkedLand with register := .land .no .unknown}.qualified ordinary) := by decide

theorem untransferability_and_reservation_have_different_internal_accounting_consequences :
    ownRight.special.established ∧
    ownRight.communityAsset.established false ∧
    supported ownRight.rules "verwaltung-des-sonderguts-fuer-rechnung-des-gesamtguts" ∧
    firstClassification.reserved.established ∧
    supported firstClassification.rules "verwaltung-des-vorbehaltsguts-fuer-eigene-rechnung" ∧
    !supported ownRight.rules "verwaltung-des-vorbehaltsguts-fuer-eigene-rechnung" := by decide

theorem a_gifts_source_and_a_testamentary_direction_have_independent_legal_roles :
    laterGift.reserved.established ∧
    {laterGift with reservations := [.transfer husbandGift]}.reserved.established false ∧
    {laterGift with reservations := [.transfer testament]}.reserved.established ∧
    {laterGift with reservations := [.transfer {testament with acquiredBy := couple.second}]}.reserved.established false ∧
    openGuard {laterGift with reservations := [.transfer {testament with
      basis := .testamentary "Testament Ü67" .unknown}]}.reserved := by decide

theorem family_support_order_allocates_only_within_the_identified_funds :
    budget.allocate = some ⟨95,15,17⟩ ∧
    {budget with kind := .capitalVersusSpecial}.allocate = some ⟨95,15,17⟩ ∧
    {budget with needWithinThisCategory := some 40}.allocate = some ⟨40,0,0⟩ ∧
    {budget with sumsLegallyAssignableToThisFamilyAndPeriod := .unknown}.allocate = none := by decide

theorem management_defaults_only_for_demonstrated_absence_of_a_clause :
    ManagementChoice.mode (.noProvision .yes) generalReview = some .joint ∧
    ManagementChoice.mode (.noProvision .unknown) generalReview = none ∧
    ManagementChoice.mode (.sole couple.second "Klausel U1" .yes) generalReview = some (.sole couple.second) ∧
    ManagementChoice.mode (.sole "Dritte Person" "Klausel U1" .yes) generalReview = none := by decide

#print axioms established_ordinary_assets_enter_the_pool_at_their_own_time
#print axioms land_register_eligibility_and_present_ship_registration_are_different_conditions
#print axioms untransferability_and_reservation_have_different_internal_accounting_consequences
#print axioms a_gifts_source_and_a_testamentary_direction_have_independent_legal_roles
#print axioms family_support_order_allocates_only_within_the_identified_funds
#print axioms management_defaults_only_for_demonstrated_absence_of_a_clause

private def earlyDeal : ReservedVisibility :=
  ⟨receivedAsset.id,receivedAsset.spouse,"Paul Hoppe",.notice 365 .yes .no,.transaction "Vertrag V56" (.known 365) .yes,.yes,.yes⟩
private def laterDeal : ReservedVisibility := {earlyDeal with
  situation := .transaction "Vertrag Y6" (.known 428) .yes
  version := .notice 428 .yes .no}
private def secondAgreement := agreement "Neue Gütergemeinschaft nach Aufhebung" 340
private def secondCommunity : Community := ⟨secondAgreement, 660, .yes⟩
private def replacement : Asset := {receivedAsset with
  communityContract := secondAgreement.contract.id
  id := "Ersatzinstrument E7"
  origin := .later (.known 570) .yes}
private def interpretAsSuccessor (g : Community) (a : Asset) (p : ReservedOrigin) (cause : Tick) : Classification :=
  ⟨g,a,[.substitute ⟨a.id,p,.known cause,.known 570,.replacementForDamage,.yes⟩],.yes⟩
private def localReplacement : Asset := {replacement with communityContract := firstAgreement.contract.id}
private def reallocation := agreement "Wirksame Ergänzungsvereinbarung nach Erwerb" 350 (.other "Zuordnung zum Vorbehaltsgut")
private def newReserve : ContractReservation := ⟨reallocation,original.id,original.spouse,"Klausel T28",.yes⟩
private def reallocated : Classification := ⟨generalReview,original,[.agreement newReserve],.yes⟩
private def ended : Community := {generalReview with sameCommunityContinuesAtReview := .no}
private def unpartitioned : UndividedPool := ⟨firstCommunity,.known 280,.yes,.yes,none⟩
private def share : IndividualActionReview :=
  ⟨couple.second,"Verkauf der Beteiligung am noch ungeteilten Gesamtgut",.disposeOfUnpartitionedPoolShare,.yes,.yes,none⟩
private def previous := {ordinary with community := firstCommunity}
private def presentIndividualShare := {share with action := .disposeOfShareInOnePoolAsset previous}
private def retainsProperty := {unpartitioned with retained := some ⟨previous.asset.id,ended.reviewedAt,.yes⟩}

/-- Bestehen der Zuordnung und Kenntnis im gesetzlich maßgeblichen Zeitpunkt haben eigene Nachweise. -/
theorem reserved_status_cannot_be_attributed_before_the_acquisition_or_without_time_specific_evidence :
    (earlyDeal.effective laterGift).established false ∧
    (laterDeal.effective laterGift).established ∧
    openGuard ({laterDeal with reservedStatusHadLegalEffectAtTheRelevantEvent := .unknown}.effective laterGift) ∧
    openGuard ({laterDeal with version := .notice 429 .yes .no}.effective laterGift) := by decide

theorem substitution_preserves_title_only_if_the_previous_community_and_cause_match :
    firstClassification.predecessor.isSome ∧
    (firstClassification.predecessor.any fun p => (interpretAsSuccessor generalReview localReplacement p 260).reserved.established) ∧
    (firstClassification.predecessor.any fun p => (interpretAsSuccessor secondCommunity replacement p 260).reserved.established false) ∧
    (firstClassification.predecessor.any fun p => (interpretAsSuccessor generalReview localReplacement p 261).reserved.established false) := by decide

theorem later_agreement_creates_reserved_status_without_rewriting_initial_common_title :
    reallocated.initiallyReserved.established false ∧ reallocated.communityAsset.established ∧
    (reallocated.reservedAt 349).established false ∧ (reallocated.reservedAt 350).established ∧
    reallocated.currentCommunityAsset.established false ∧
    supported reallocated.rules "vorbehaltsgut-vom-gesamtgut-ausgeschlossen" := by decide

theorem after_termination_section_1419_depends_on_the_same_pool_still_being_undivided :
    (share.barred generalReview).established ∧ openGuard (share.barred ended) ∧
    ({share with undivided := some unpartitioned}.barred ended).established ∧
    (unpartitioned.applies {ended with agreement := secondAgreement}).established false ∧
    ({share with undivided := some {unpartitioned with unpartitionedPoolStillExists := .no}}.barred ended).established false ∧
    openGuard ({presentIndividualShare with undivided := some unpartitioned}.barred ended) ∧
    ({presentIndividualShare with undivided := some retainsProperty}.barred ended).established := by decide

#print axioms reserved_status_cannot_be_attributed_before_the_acquisition_or_without_time_specific_evidence
#print axioms substitution_preserves_title_only_if_the_previous_community_and_cause_match
#print axioms later_agreement_creates_reserved_status_without_rewriting_initial_common_title
#print axioms after_termination_section_1419_depends_on_the_same_pool_still_being_undivided

private def sold : Classification := {reallocated with asset.stillBelongsToThisCommunityOrSpouseAtReview := .no}
private def disputedEnd := {ended with sameCommunityContinuesAtReview := .disputed}
private def continuingReceivable : Classification := {previous with asset.id := "Gesamtgutsforderung E1"}
private def offsetFacts : SetOff.Facts :=
  let pool := "Vermögensmasse aus dem ersten Ehevertrag"
  let debtor := "Marlene Götz"
  let active : CreditorDefault.Performance := ⟨"Gegenforderung A91","Euroforderung","Zahlung aus der Masse",pool,debtor⟩
  let passive : CreditorDefault.Performance := ⟨continuingReceivable.asset.id,"Euroforderung","Geschuldete Zahlung",debtor,pool⟩
  ⟨"Aufrechnung gegen die noch ungeteilte Masse", "Die Gegenforderung betrifft genau diese Masse",
    ⟨⟨active,passive⟩,ended.reviewedAt,.yes,.yes,.yes,.yes,.yes,.no,.no,.yes⟩,750,.yes,none,none,none⟩
private def postTerminationOffset : JointOffset :=
  ⟨continuingReceivable,offsetFacts,.yes,some {unpartitioned with
    retained := some ⟨continuingReceivable.asset.id,ended.reviewedAt,.yes⟩}⟩

theorem disposed_property_remains_historical_and_has_no_current_reserved_report :
    sold.communityAsset.established ∧ sold.reserved.established false ∧
    !supported sold.rules "vorbehaltsgut-vom-gesamtgut-ausgeschlossen" ∧
    !supported sold.rules ("zugeordneter-vorbehaltsgrund-" ++ agreementReservationSource) ∧
    !supported sold.rules "verwaltung-des-vorbehaltsguts-fuer-eigene-rechnung" := by decide

theorem disputed_evidence_on_termination_does_not_become_confirmed_continuation_of_the_pool_rule :
    (unpartitioned.applies ended).established ∧
    (unpartitioned.applies {ended with sameCommunityContinuesAtReview := .unknown}).established ∧
    openGuard (unpartitioned.applies disputedEnd) ∧
    (unpartitioned.applies disputedEnd).gaps.any (fun promise => promise.evidence == .disputed) := by decide

theorem after_termination_setoff_needs_the_same_receivable_and_the_same_fund_for_the_counterclaim :
    postTerminationOffset.qualified.established ∧
    {postTerminationOffset with canDemandSatisfactionOfCounterclaimFromThisPool := .no}.qualified.established false ∧
    openGuard {postTerminationOffset with canDemandSatisfactionOfCounterclaimFromThisPool := .unknown}.qualified ∧
    openGuard {postTerminationOffset with undivided := some unpartitioned}.qualified ∧
    {postTerminationOffset with offset.current.sameKind := .no}.qualified.established false := by decide

#print axioms disposed_property_remains_historical_and_has_no_current_reserved_report
#print axioms disputed_evidence_on_termination_does_not_become_confirmed_continuation_of_the_pool_rule
#print axioms after_termination_setoff_needs_the_same_receivable_and_the_same_fund_for_the_counterclaim

end GermanLegalLean.BGB.IndependentCommunityAssets
