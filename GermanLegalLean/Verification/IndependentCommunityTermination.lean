import GermanLegalLean.Statutes.BGB.CommunityTerminationPowers
import GermanLegalLean.Statutes.BGB.CommunityTerminationEffects

namespace GermanLegalLean.BGB.IndependentCommunityTermination

open FamilySupport MarriageContracts MarriageContractCare MarriageContractEffects
open CommunityAssetHoldings CommunityAssetAdministration CommunitySoleManagement
open CommunityTerminationPowers CommunityTerminationEffects
open AdultCareAppointment
open KinshipAndParentage (Event)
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
private def item : Classification := ⟨generalReview,
  ⟨couple,firstAgreement.contract.id,"Acker F32",couple.first,"Eigentum des Gesamtguts am Acker",.initial .yes,.yes,.yes,.yes⟩,
  [],.yes⟩
private def manager : SoleManagement :=
  ⟨generalReview,.sole couple.first "Verwaltungsklausel Q7" .yes,couple.first,couple.second⟩
private def openGuard (g : Guard) : Bool := !g.established && !g.established false
private def supported (rows : List (Branch String)) (id : String) : Bool := rows.any (fun r => r.id == id && r.supported)
private def docket := "Aufhebungsverfahren U22"
private def otherReview : PetitionReview := ⟨manager,couple.second,docket,none,none,none,none,none⟩
private def managerReview : PetitionReview := {otherReview with applicant := couple.first}
private def threat : ManagementThreat := ⟨docket,"Fehlende Verwaltung im Geschäft Bi11",couple.first,couple.second,
  "Künftig fälliger Anteil am Anlagevermögen",.inability,.yes,.yes⟩
private def maintenance : MaintenanceThreat :=
  ⟨docket,couple.first,"Beitrag zur Wohnung und Ernährung",.known 442,.yes,.yes,.yes⟩
private def balance : PoolBalance := ⟨firstAgreement.contract.id,660,25000,78000,.yes⟩
private def liability : AcquisitionThreat := ⟨docket,balance,couple.first,71000,"Später zugeordnetes Nutzungsrecht",
  couple.second,.yes,.yes,.yes,.no,.unknown⟩
private def oppositeLiability : AcquisitionThreat :=
  {liability with
    debtor := couple.second
    acquiring := couple.first
    chargedToDebtorBetweenSpouses := .yes}

private def careCourt := "Betreuungsgericht Stendal"
private def caseScope : CaseRef := ⟨"Betreuungsakte Z55",couple.first,660⟩
private def propertyOffice : Area := .ordinary "Verwaltung der konkret bezeichneten gemeinschaftlichen Masse"
private def event (id recipient : String) (atTime : Tick) : CaseEvent :=
  ⟨caseScope.docket,caseScope.person,id,careCourt,recipient,"Beschluss V12",Event.known atTime,.yes⟩
private def office : AdultCareAppointment.Scope.Facts := {
  order := {
    context := caseScope
    court := careCourt
    reference := "Beschluss V12"
    holder := "Betreuerin Briese"
    issued := event "Erlass Z52" "Akte" 535
    appointsThisHolderInThisCase := .yes
    notice := .ordinary (event "Bekanntgabe Z53" "Betreuerin Briese" 554)}
  assignments := [⟨propertyOffice,.yes,.no⟩]
  completeAssignmentList := .yes
  effectBasis := .ordinary ⟨{caseScope with asOf := 535},careCourt,"Beschluss V12","Erlass Z52",some 51,.yes⟩
  stillOperativeInThisCase := .yes}
private def appointed : ManagementCare := ⟨docket,⟨office,propertyOffice,"Aufgabenkreis für genau das geprüfte Gesamtgut","",.yes⟩,.yes⟩

private def decision : JudicialTermination := ⟨generalReview,"Familiengericht Stendal",docket,"Beschluss A20",
  .known 675,.known 700,.yes,.yes,.unknown⟩
private def third := "Ersatzteillieferant Dannewitz"
private def external : ExternalEndReview := ⟨decision,couple.second,third,.transaction "Vertrag X1" (.known 710) .yes,
  737,.yes,some ⟨decision.order,"Vertrag X1",third,710,.yes,.no⟩,.excluded .yes⟩
private def lawsuit : ExternalEndReview := {external with
  target := .judgment "Rechtsstreit D33" "Gerichtsentscheidung W4" (.known 711) (.known 721) (.known 730) .yes
  knowledge := some ⟨decision.order,"Rechtsstreit D33",third,711,.no,.yes⟩}

theorem the_three_grounds_for_the_nonmanager_preserve_their_distinct_fact_patterns :
    let incapacity : PetitionReview := {otherReview with inability := some threat}
    let abuse : PetitionReview := {otherReview with abuse := some {threat with kind := .abuse}}
    let childSupport : PetitionReview := {otherReview with maintenance := some maintenance}
    let indebted : PetitionReview := {otherReview with indebtedness := some liability}
    incapacity.nonManagerMayFile.established ∧ abuse.nonManagerMayFile.established ∧
    ({incapacity with applicant := couple.first}.nonManagerMayFile).established false ∧
    ({incapacity with inability := some {threat with exposesThisSpousesFutureRightsToSubstantialDanger := .no}}.managementDanger .inability).established false ∧
    childSupport.supportDanger.established ∧
    ({childSupport with maintenance := some {maintenance with substantiallyEndangeredFutureMaintenance := .no}}.supportDanger).established false ∧
    indebted.nonManagerAcquisitionDanger.established ∧
    ({indebted with indebtedness := some {liability with debtor := couple.second}}.nonManagerAcquisitionDanger).established false :=
  by decide

theorem the_appointment_has_to_cover_the_actual_community_management_and_can_suffice_by_itself :
    let care : PetitionReview := {otherReview with care := some appointed}
    care.guardianScope.established ∧ care.nonManagerMayFile.established ∧
    ({care with care := some {appointed with administrativeScopeForThisCommunity := .no}}.guardianScope).established false ∧
    ({care with care := some {appointed with matter.office.stillOperativeInThisCase := .no}}.guardianScope).established false ∧
    openGuard ({care with care := some {appointed with matter.office.order.context.person := couple.second}}.guardianScope) := by decide

theorem the_internal_charge_is_required_for_the_managing_petitioner_but_not_for_the_other_one :
    let forManager : PetitionReview := {managerReview with indebtedness := some oppositeLiability}
    let forOther : PetitionReview := {otherReview with indebtedness := some liability}
    forManager.managerAcquisitionDanger.established ∧
    ({forManager with indebtedness := some {oppositeLiability with chargedToDebtorBetweenSpouses := .no}}.managerAcquisitionDanger).established false ∧
    openGuard ({forManager with indebtedness := some {oppositeLiability with chargedToDebtorBetweenSpouses := .unknown}}.managerAcquisitionDanger) ∧
    ({forManager with indebtedness := some {oppositeLiability with balance.poolAssetsCents := 78000}}.managerAcquisitionDanger).established false ∧
    forOther.nonManagerAcquisitionDanger.established := by decide

theorem finality_for_the_later_time_is_separate_from_the_application_and_order :
    (decision.endsBy 705).established ∧
    (decision.endsBy 699).established false ∧
    openGuard ({decision with becameFinal := ⟨.unknown,none⟩}.endsBy 737) ∧
    ({decision with courtCompetentForThisDecision := .no}.endsBy 737).established false ∧
    ({decision with issued := .known 702}.endsBy 737).established false ∧
    ((decision.rules 737).map (·.eventAt) == [some 700,some 700]) := by decide

theorem the_third_partys_knowledge_is_placed_at_the_correct_procedural_event :
    external.applies.established ∧ lawsuit.applies.established ∧
    openGuard {external with third := "Fremde Partei"}.applies ∧
    openGuard {lawsuit with knowledge := some ⟨decision.order,"Rechtsstreit D33",third,720,.yes,.no⟩}.applies ∧
    ({external with knowledge := some ⟨decision.order,"Vertrag X1",third,710,.no,.no⟩}.applies).established false ∧
    openGuard {external with knowledge := some ⟨decision.order,"Vertrag X1",third,710,.yes,.yes⟩}.applies ∧
    ({external with target := .transaction "Vertrag X1" (.known 698) .yes}.applies).established false := by decide

#print axioms the_three_grounds_for_the_nonmanager_preserve_their_distinct_fact_patterns
#print axioms the_appointment_has_to_cover_the_actual_community_management_and_can_suffice_by_itself
#print axioms the_internal_charge_is_required_for_the_managing_petitioner_but_not_for_the_other_one
#print axioms finality_for_the_later_time_is_separate_from_the_application_and_order
#print axioms the_third_partys_knowledge_is_placed_at_the_correct_procedural_event


theorem acquisition_has_to_be_bound_to_the_spouses_with_the_disputed_other_spouse_case_left_open :
    let inOwnPerson : PetitionReview := {managerReview with indebtedness := some oppositeLiability}
    let onlyOther : AcquisitionThreat := {oppositeLiability with acquiring := couple.second}
    let reasonUnknown : PetitionReview := {managerReview with indebtedness := some onlyOther}
    let reasonYes : PetitionReview := {managerReview with
      indebtedness := some {onlyOther with otherSpousesAcquisitionQualifiesForThisPetition := .yes}}
    let reasonNo : PetitionReview := {managerReview with
      indebtedness := some {onlyOther with otherSpousesAcquisitionQualifiesForThisPetition := .no}}
    let stranger : PetitionReview := {managerReview with
      indebtedness := some {oppositeLiability with acquiring := "Fremde Geschäftspartnerin M."}}
    inOwnPerson.managerAcquisitionDanger.established ∧
    openGuard reasonUnknown.managerAcquisitionDanger ∧
    reasonYes.managerAcquisitionDanger.established ∧
    reasonNo.managerAcquisitionDanger.established false ∧
    stranger.managerAcquisitionDanger.established false := by decide

theorem a_judicial_termination_requires_the_same_community_to_have_begun_by_issuance :
    let tooEarly : JudicialTermination := {decision with issued := .known 150}
    let sameMark : JudicialTermination := {decision with issued := .known 165}
    (decision.endsBy 737).established ∧
    (tooEarly.endsBy 737).established false ∧
    openGuard (sameMark.endsBy 737) ∧
    ({sameMark with issuanceAfterBeginningWithinSameTick := .yes}.endsBy 737).established ∧
    ({sameMark with issuanceAfterBeginningWithinSameTick := .no}.endsBy 737).established false := by decide

#print axioms acquisition_has_to_be_bound_to_the_spouses_with_the_disputed_other_spouse_case_left_open
#print axioms a_judicial_termination_requires_the_same_community_to_have_begun_by_issuance

end GermanLegalLean.BGB.IndependentCommunityTermination
