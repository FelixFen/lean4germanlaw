import GermanLegalLean.Statutes.BGB.ContinuedCommunitySuccession

namespace GermanLegalLean.Verification.IndependentContinuationSuccession

open GermanLegalLean.BGB

open FamilySupport MarriageContracts MarriageContractCare MarriageContractEffects
open CommunityAssetHoldings CommunityJointManagement CommunityAssetAdministration CommunityLiquidation
open MarriageImpediments (Key)

set_option maxRecDepth 32000
set_option maxHeartbeats 55000000

private def spouses : Key := ⟨"Ehe X58", "Viola Stenzel", "Sven Krause"⟩
private def contract : MarriageContracts.Contract :=
  ⟨spouses,"Ehevertrag CH72",.known 80,880,.existing ⟨spouses,80,880,.yes,.yes,.no⟩,.yes,.yes⟩
private def party (who : String) : SpouseParticipation :=
  ⟨who,who,.personally,⟨some 50,.no,.no,.no,.no,.no⟩,.noneApplicable .yes⟩
private def appearance (who : String) : Appearance := ⟨who,who,"Gemeinsamer Termin K91",.known 80,.yes⟩
private def agreement : OperativeAgreement :=
  ⟨contract,⟨contract.id,"Vereinbarung einer Gütergemeinschaft",.yes,[.chooseCommunity],.yes⟩,
    .jointNotarial ⟨contract.id,"Gemeinsamer Termin K91","Notarin M57","Urkunde F24",appearance spouses.first,appearance spouses.second,.yes⟩,
    party spouses.first,party spouses.second,.noRestrictiveReferrals .yes,.known 120,.yes,.yes,.yes⟩
private def joint (atTime : Tick) : JointManagement :=
  ⟨⟨agreement,atTime,.yes⟩,.joint "Verwaltungsklausel K4" .yes⟩
private def priorCommunity : Community := (joint 335).community
open ContinuedCommunityEntry

private def lost : DeathOfSpouse := ⟨priorCommunity,426,spouses.first,spouses.second,"Nachlass N80",.known 369,.yes,.yes,.unknown⟩
private def continuation : ContinuationInstrument := .agreed agreement .yes .yes
private def common : Descendant := ⟨"Karim Stenzel",.yes,.yes,.yes⟩
private def onlyDecedent : Descendant := ⟨"Ben Stenzel",.yes,.no,.yes⟩
private def remote : Descendant := ⟨"Anja Stenzel",.yes,.yes,.unknown⟩
private def visuallyDuplicate : Descendant := {common with legallyDescendsFromSurvivor := .no}
private def otherCommon : Descendant := ⟨"Ein eigenständig belegtes gemeinsames Kind",.yes,.yes,.yes⟩
private def localRoster : DescendantRoster := ⟨[common,onlyDecedent],.individuallyChecked,.yes⟩
private def localReview : ContinuationReview := ⟨lost,continuation,localRoster⟩
private def namedLiving (id : String) : IntestateSuccession.Person := ⟨id,{atFall := .living}⟩
private def hypothetically : IntestateSuccession.Facts := {
  context := ⟨"Hypothetische Quote für dieselbe Gütergemeinschaft","Nachlass ohne die Fortsetzung",
    spouses.first,lost.estateId,369,426,.yes,.yes,.yes⟩
  family := {
    people := [namedLiving spouses.second,namedLiving common.person,namedLiving onlyDecedent.person,namedLiving remote.person]
    legalRelationshipsReviewed := .yes
    descendants := ⟨[.line common.person .yes .yes [.line remote.person .yes .yes []],
      .line onlyDecedent.person .yes .yes []],.yes⟩
  }
  spouse := some ⟨spouses.second,.yes,.no,.no,.no,.no,.no,.no,.noneEstablished,.unknown⟩
  spouseHistoryClosed := .yes
}
private def computedRoster : DescendantRoster := ⟨[common,onlyDecedent,remote],.computed hypothetically .yes,.yes⟩
private def reviewedWithLaw : ContinuationReview := ⟨lost,continuation,computedRoster⟩
private def openIssue (g : Guard) : Bool := !g.established && !g.established false
private def hasDispute (g : Guard) : Bool := g.gaps.any (·.evidence == .disputed)

open ContinuedCommunityRefusal
open InheritanceAcceptance (NominalPeriod)

private def timeFrame : CalendarLimit := ⟨381,413,.sixWeeks,.yes,.no,none,.unknown⟩
private def timeEvidence : RefusalClock :=
  ⟨contract.id,spouses.second,.known 373,.known 381,.no,.no,some 381,none,.yes,timeFrame⟩
open ContinuedCommunityAssets

private def refusal : RefusalReview := ⟨reviewedWithLaw,timeEvidence,.none .yes,.none .yes⟩
private def continuing : ActiveContinuation := ⟨refusal,.none .yes,"Fortgesetzte Masse V18",.yes⟩
open ContinuedCommunitySuccession

private def compatible : ContinuationReview :=
  {localReview with roster.candidates := [common,onlyDecedent,otherCommon]}
private def inForce : ActiveContinuation := {continuing with proceeding.continuation := compatible}
private def departing : ContinuedInterest := ⟨inForce.continuedPool,common.person,"Anteil der Linie Karim",.atFirstDeath,.yes⟩
private def further : ContinuedInterest := ⟨inForce.continuedPool,otherCommon.person,"Anteil der Linie Ursula",.atFirstDeath,.yes⟩
private def activeRoster : InterestRoster := ⟨[further],.yes⟩
private def exit : DescendantExit := ⟨inForce,departing,.known 409,.yes,.no,activeRoster⟩
private def potential : SubstituteDescendant := ⟨remote.person,departing.person,.yes,.yes,.yes⟩
private def file : DescendantDeath := ⟨exit,"Nachlass des später verstorbenen Abkömmlings",.yes,.candidateList [potential] .yes⟩
private def prepared : IntestateSuccession.Facts :=
  {hypothetically with family.people := [namedLiving spouses.second,{namedLiving common.person with life.atFall := .predeceased},
    namedLiving onlyDecedent.person,namedLiving remote.person]}
private def succession (d : DescendantDeath) : List (Branch String) := d.rules potential.person further.person
private def result (xs : List (Branch String)) (id : String) : Bool := xs.any (fun b => b.id == id && b.supported)
private def successionForReplacement (d : DescendantDeath) : Bool := result (succession d) "konkret-qualifizierter-abkoemmling-tritt-an-die-stelle"
private def successionToCoholder (d : DescendantDeath) : Bool := result (succession d) "anteil-waechst-uebrigen-anteilsberechtigten-abkoemmlingen-an"
private def successionToSurvivor (d : DescendantDeath) : Bool := result (succession d) "anteil-waechst-dem-ueberlebenden-ehegatten-an"

private def declaration : WaiverDeclaration :=
  ⟨common.person,departing.share,lost.estateId,"Nachlassgericht C6","Beglaubigter Verzicht A127",.known 409,.yes,.yes,.yes⟩
private def waiver : WaiverReview := ⟨exit,.declaration declaration,.own .yes,none⟩
private def courtApproval : WaiverApproval :=
  ⟨"Betreuungsgericht R84","2 XVII 44",departing.share,common.person,declaration.declaration,.known 419,.yes,.yes,none⟩
private def represented : WaiverReview :=
  {waiver with exit.triggered := .known 419,protection := .carer "Karin Fisch" .yes,courtApproval := some courtApproval}
private def standardAgreement : WaiverContract := {
  id := "Verzichtsvertrag D81",share := departing.share,made := .known 409,notarized := .yes,consentByDepartingParticipant := .yes,
  signatures := [⟨spouses.second,"Verzichtsvertrag D81",409,"Notarurkunde des Überlebenden",.yes⟩,⟨further.person,"Verzichtsvertrag D81",409,"Notarurkunde der weiteren Beteiligten",.yes⟩]
}
private def signed : WaiverReview := {waiver with route := .contract standardAgreement}
private def accrues (d : WaiverReview) : Bool := result (d.effects further.person) "nach-verzicht-waechst-anteil-dem-weiteren-anteilsberechtigten-abkoemmling-an"

theorem normal_death_and_waiver_follow_the_correct_hypothetical_categories_and_time :
    successionForReplacement file ∧ !successionToCoholder file ∧ !successionToSurvivor file ∧
    successionToCoholder {file with candidates := .candidateList [] .yes} ∧
    successionToSurvivor {file with candidates := .deathWithoutDescendantsEstablished,exit.priorPositions := ⟨[],.yes⟩} ∧
    !successionToCoholder {file with candidates := .unknown} ∧
    waiver.byDeclaration.established ∧ accrues waiver ∧ (waiver.notice spouses.second).supported ∧
    signed.byContract.established ∧
    ({signed with route := .contract {standardAgreement with notarized := .no}}.effective).established false ∧
    represented.byDeclaration.established ∧ openIssue ({represented with courtApproval := none}.effective) := by decide

theorem the_current_calculated_route_uses_a_real_hypothetical_intestate_share :
    successionForReplacement {file with candidates := .calculated prepared [{potential with
      wouldBeEntitledIfDepartingHadNotSurvivedOriginalDeath := .unknown}] .yes .yes} ∧
    !successionForReplacement {file with candidates := .calculated hypothetically [potential] .yes .yes} := by decide

theorem hypothetical_entitlement_cannot_replace_the_distinct_fact_of_surviving_the_actual_death :
    let predeceased := {potential with legallyLeftBehindAtDepartingParticipantsDeath := .no}
    let pending := {potential with legallyLeftBehindAtDepartingParticipantsDeath := .unknown}
    successionForReplacement file ∧
    !successionForReplacement {file with candidates := .calculated prepared [predeceased] .yes .yes} ∧
    successionToCoholder {file with candidates := .calculated prepared [predeceased] .yes .yes} ∧
    !successionForReplacement {file with candidates := .candidateList [pending] .yes} ∧
    !successionToCoholder {file with candidates := .candidateList [pending] .yes} := by decide

theorem a_private_estate_identifier_is_only_needed_for_the_separate_exclusion_in_that_estate :
    successionForReplacement {file with separateEstateOfThisDescendant := ""} ∧
    successionToCoholder {file with candidates := .deathWithoutDescendantsEstablished,separateEstateOfThisDescendant := ""} ∧
    openIssue ({file with separateEstateOfThisDescendant := ""}.estateBound) := by decide

theorem court_should_notify_of_actual_receipt_even_before_the_legal_effect_of_a_protected_waiver_is_settled :
    (represented.notice spouses.second).supported ∧
    ({represented with exit.triggered := {},courtApproval := none}.notice spouses.second).supported ∧
    openIssue ({represented with exit.triggered := {},courtApproval := none}.effective) ∧
    !({represented with route := .declaration {declaration with delivered := .known 450}}.notice spouses.second).supported := by decide

theorem an_earlier_notarial_declaration_can_remain_binding_at_conclusion :
    let earlierConsent : WaiverSignature := ⟨spouses.second,"Verzichtsvertrag D81",401,"Antragsurkunde A12",.yes⟩
    let secondConsent : WaiverSignature := ⟨further.person,"Verzichtsvertrag D81",409,"Annahmeurkunde B83",.yes⟩
    signed.byContract.established ∧
    ({signed with route := .contract {standardAgreement with signatures := [earlierConsent,secondConsent]}}.byContract).established ∧
    ({signed with route := .contract {standardAgreement with signatures := [{earlierConsent with boundAtConclusion := .no},secondConsent]}}.byContract).established false ∧
    openIssue ({signed with route := .contract {standardAgreement with signatures := [{earlierConsent with atTime := 411},secondConsent]}}.byContract) := by decide

theorem independent_shares_of_one_person_can_have_distinct_evidence_and_conflicts_are_localized_to_one_share :
    let unrelated : InterestRoster := ⟨[further,{further with share := "Tatsächlich nicht weiterer Anteil",heldThisShareAtTime := .no}],.yes⟩
    let conflict : InterestRoster := ⟨[further,{further with heldThisShareAtTime := .no}],.yes⟩
    (activeRoster.forPerson inForce departing.person 409 further.person accretionSource).established ∧
    (unrelated.forPerson inForce departing.person 409 further.person accretionSource).established ∧
    hasDispute (conflict.forPerson inForce departing.person 409 further.person accretionSource) := by decide

#print axioms normal_death_and_waiver_follow_the_correct_hypothetical_categories_and_time
#print axioms the_current_calculated_route_uses_a_real_hypothetical_intestate_share
#print axioms hypothetical_entitlement_cannot_replace_the_distinct_fact_of_surviving_the_actual_death
#print axioms a_private_estate_identifier_is_only_needed_for_the_separate_exclusion_in_that_estate
#print axioms court_should_notify_of_actual_receipt_even_before_the_legal_effect_of_a_protected_waiver_is_settled
#print axioms an_earlier_notarial_declaration_can_remain_binding_at_conclusion
#print axioms independent_shares_of_one_person_can_have_distinct_evidence_and_conflicts_are_localized_to_one_share

end GermanLegalLean.Verification.IndependentContinuationSuccession
