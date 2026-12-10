import GermanLegalLean.Statutes.BGB.PartnershipLiquidatorAuthority

namespace GermanLegalLean.Verification.IndependentPartnershipLiquidators

open GermanLegalLean GermanLegalLean.BGB PartnershipFormationAndSeat
open PartnershipDissolutionGrounds PartnershipLiquidationBasis PartnershipLiquidatorsCourt
open PartnershipLiquidatorAuthority
open PartnershipRegistration (Filing FilingParticipation)
open PerformanceBreach (Occurrence)
open Obligations (Datum)

set_option maxRecDepth 18000
set_option maxHeartbeats 125000000

private def unresolved (g : Guard) : Bool := !g.established && !g.established false
private def disputed (g : Guard) : Bool := unresolved g && g.gaps.any (·.evidence == Evidence.disputed)
private def r : Ref := ⟨"Westufer-Töpferei-GbR","Gemeinsamer Vertrag über die Werkstatt W53"⟩
private def outside : Ref := ⟨r.company,"Anderer unabhängiger Vertrag W54"⟩
private def e (label : String) (atTime : Tick) : Occurrence := ⟨label,atTime,.yes⟩
private def founded : Formation := ⟨r,e "Wirksame Errichtung" 71,["Henrik","Xenia","Oleg"],
  "Betrieb der gemeinschaftlichen Werkstatt",350,.yes,.yes,.yes⟩
private def will : ActualWill := ⟨r,e "Tatsächlicher gemeinsamer Außenwille" 90,.yes,.unknown,.yes,.no,.unknown⟩
private def c : Company := ⟨founded,.found (some will),.found none⟩
private def dissolve : GroundEvidence := .resolution ⟨⟨r,e "Wirksamer Ablauf des Auflösungsbeschlusses" 132,.unknown⟩,
  "Auflösungsbeschluss W53-R6",.yes⟩
private def phase (atTime : Tick) : Phase := ⟨dissolve,atTime,.yes,.unknown,.yes⟩
private def normal (atTime : Tick) : WindingUp := ⟨phase atTime,.noApplicableProceeding (phase atTime).key atTime .yes,.unknown,.found none,.yes⟩
private def reg : Registration := ⟨r,.society,"AG Dorfbach als zuständiges Gesellschaftsregister","GsR 214",
  e "Wirksame Eintragung in das Gesellschaftsregister" 104,.yes,.found 350,.yes,.yes,.unknown⟩
private def loc : Location := ⟨"Dorfbach",.germany⟩
private def seat : SeatReview := ⟨.found ⟨r,loc,168,.yes⟩,.found none,.entered reg⟩
private def memberAt (who : String) (atTime : Tick) (member : Evidence := .yes) : PartnershipLiquidationBasis.MemberAt := ⟨r,who,atTime,member⟩
private def applicant : JudicialApplication := ⟨normal 168,.appoint,"Noriko","Gerichtlicher Antrag W53-C3","Xenia",
  .member (memberAt "Xenia" 168),e "Wirksamer Eingang des gerichtlichen Antrags" 168,reg.court,loc,seat,.entered reg,.yes,.yes,
  "Fallbezogen ausreichender wichtiger Grund für genau diese Bestellung",.yes,.unknown,.unknown⟩
private def appoint : JudicialOrder := ⟨(phase 168).key,applicant.petition,applicant.court,applicant.candidate,.appoint,"Beschluss W53-J8",
  e "Wirksame gerichtliche Bestellung der externen Liquidatorin" 184,.yes,.unknown⟩
private def forbids : CourtExclusion := ⟨(phase 168).key,"Gesellschafter wollen jeden Antrag nach §736a I ausschließen",
  e "Klausel tatsächlich ausdrücklich beschlossen" 121,.yes⟩

theorem court_act_requires_standing_and_correct_seat_jurisdiction_but_a_contract_cannot_bar_the_route :
    (applicant.mayAct c).established ∧
    ({applicant with districtSeat := ⟨"Fremder Bezirk",.germany⟩}.mayAct c).established false ∧
    ({applicant with register := .notEntered r .society 168 .yes}.mayAct c).established false ∧
    unresolved ({applicant with importantReasonSupportsThisMeasure := .unknown}.mayAct c) ∧
    ({applicant with standing := .member (memberAt "Fremde Person" 168)}.standingEstablished c).established false ∧
    (forbids.invalid c (phase 168)).established ∧
    (appoint.effective applicant c 180).established false ∧
    (appoint.effective applicant c 207).established :=
  by decide +kernel

private def bill : RemunerationClaim := ⟨(phase 168).key,"Noriko",.court applicant appoint,230,memberAt "Noriko" 203 .no,
  e "Liquidatorin erbringt den konkret nachgewiesenen Aufwand" 203,.expenses,"Auslage für Belegsortierung A8",.yes,.yes,.unknown,.yes⟩
private def selected : Selection := ⟨(phase 203).key,"Private Bestellung für genau diese Gesellschaft","Noriko",
  e "Wirksamer einstimmiger Beschluss" 160,.unanimousResolution .yes,.yes,.unknown⟩
private def privateBill := {bill with role := .privateChoice (normal 203) selected}
private def noAgreement : FeeDispute := ⟨bill.dissolution,bill.claimant,bill.item,bill.position,.yes⟩
private def determination : FeeDecision := ⟨bill.dissolution,bill.claimant,bill.item,bill.position,"Gerichtliche Kostenfestsetzung K38",
  e "Tatsächlich rechtskräftige Entscheidung über den ausgewiesenen Betrag" 216,.found 21500,.yes,.yes,.unknown⟩
private def confirms (expected : Nat) : Nat → Guard := fun actual => .check "Bestimmte rechtskräftig titulierte Position" (expected == actual)

theorem nonmembers_expenditure_and_private_appointment_interpretation_hold_separately_from_procedural_measures :
    (bill.owed c .wordingAnyNonmember).established ∧
    (bill.owed c .legislativeCourtAppointment).established ∧
    ({bill with duringService := memberAt "Noriko" 203 .yes}.owed c .wordingAnyNonmember).established false ∧
    (privateBill.owed c .wordingAnyNonmember).established ∧
    (privateBill.owed c .legislativeCourtAppointment).established false ∧
    (noAgreement.mayBeSetByCourt bill c .wordingAnyNonmember).established ∧
    ({noAgreement with invoicePosition := "Andere Auslagenposition"}.mayBeSetByCourt bill c .wordingAnyNonmember).established false ∧
    (determination.appealable bill c 230).established ∧
    (determination.blocksLegalAppeal bill c 230).established ∧
    (determination.withEnforceableTitle bill c 230 (confirms 21500)).established ∧
    unresolved ({determination with finalForThisPosition := .unknown}.withEnforceableTitle bill c 230 (confirms 21500)) :=
  by decide +kernel

private def foreignBill := {bill with dissolution := {bill.dissolution with company := outside}}
private def foreignDecision := {determination with dissolution := foreignBill.dissolution}

theorem the_procedural_effects_of_a_fee_determination_are_bound_to_the_same_society :
    (foreignDecision.appealable foreignBill c 230).established false ∧
    (foreignDecision.blocksLegalAppeal foreignBill c 230).established false ∧
    (foreignDecision.withEnforceableTitle foreignBill c 230 (confirms 21500)).established false ∧
    (determination.appealable {bill with stillEntitledToPaymentForThisItem := .unknown} c 230).established :=
  by decide +kernel

private def actPhase := phase 195
private def record := normal 195
private def former (kind : PartnershipLiquidatorAuthority.Capacity) : FormerAuthority :=
  ⟨actPhase.key,memberAt "Xenia" 132,kind,"Interne Abwicklung W53",e "Vorher belegte besondere Befugnis" 101,.yes,.unknown,.unknown⟩
private def noActualKnowledge : KnowledgeRecord := ⟨actPhase.key,"Xenia",.found none,.found 195,.no,.unknown,.unknown⟩
private def relying : PersonalReliance := ⟨actPhase.key,"Xenia","Wirkung zugunsten der konkret früher befugten Xenia","Interne Abwicklung W53",
  e "Rechtlich konkret beurteilte Handlung der früheren Befugten" 195,.entered reg,noActualKnowledge,.yes,.unknown⟩
private def withoutEntry := {relying with registration := .notEntered r .society 195 .yes}
private def actuallyKnows := {noActualKnowledge with actualFirstKnowledge := .found (some (e "Kenntnis von konkret erfolgter Auflösung" 190))}
private def coactors : ActingRoster := ⟨actPhase.key,195,[⟨"Amt einer externen Person","Noriko","Noriko",.yes⟩,
  ⟨"Konkretes zweites Amt","Henrik","Henrik",.yes⟩],.yes,.unknown⟩
private def joint : JointAct := ⟨actPhase.key,.representation,"Konkret gedecktes Abwicklungsgeschäft W53",
  e "Beide amtierende Personen handeln gemeinsam" 195,["Henrik","Noriko"],.yes,.unknown⟩
private def knownDefault : ChapterReview := .statutory actPhase.key .authority 195 .yes

theorem collective_liquidator_authority_and_personal_good_faith_protection_have_distinct_legal_scope :
    ((former .management).ceases c actPhase).established ∧
    ((former .representation).ceases c actPhase).established ∧
    (relying.protectsFormerPower (former .management) actPhase c).established ∧
    (relying.protectsFormerPower (former .representation) actPhase c).established false ∧
    (withoutEntry.protectsFormerPower (former .representation) actPhase c).established ∧
    ({withoutEntry with knowledge := actuallyKnows}.protectsFormerPower (former .management) actPhase c).established false ∧
    unresolved ({withoutEntry with knowledge := {noActualKnowledge with mustKnowAtEvaluation := .unknown}}.protectsFormerPower (former .management) actPhase c) ∧
    (joint.authorized c record coactors knownDefault).established ∧
    ({joint with acting := ["Noriko"]}.authorized c record coactors knownDefault).established false :=
  by decide +kernel

private def nominationRecord : MemberRegistration := ⟨actPhase.key,.entered reg,195,e "Konkreter Anfangsvollzug der erfassten Amtspositionen" 165,
  .initial .yes,.unknown,.yes⟩
private def noReplacement := {nominationRecord with change := .officeHolder (some "Henrik") none .yes}
private def filed : Filing := ⟨r,"Vollzogene Anmeldung W53-L5",reg.court,195,.found (some (e "Das Registergericht empfängt W53-L5" 195))⟩
private def participants : Members := ⟨r,195,founded.founders,.yes⟩
private def acts (name : String) : FilingParticipation :=
  ⟨r,filed.identity,name,e ("Konkrete rechtlich wirksame Mitwirkung " ++ name) 183,.yes,.unknown⟩
private def filing : MembersFiling := ⟨actPhase.key,filed,participants,participants.people.map acts,.yes,.yes,.unknown⟩
private def foreignFiling := {filed with court := "AG am fremden Geschäftsstandort"}
private def inaccurateAct := {acts "Oleg" with legallyActsForPartyHere := .no}
private def heirsAt : RegistrationWithMissingHeirs := ⟨actPhase.key,filed.identity,memberAt "Henrik" 174,e "Tatsächlicher Anlass des Erbfalls" 174,
  ["Zwei Miterben in feststehender gemeinsamer Funktion"],filed.court,.yes,.yes,.yes,.unknown⟩
private def exOfficio : ExOfficioRegistration := ⟨actPhase.key,applicant,appoint,.entered reg,207⟩

theorem factual_removal_and_court_order_duties_can_be_separate_from_the_relevant_members_actual_filing :
    (nominationRecord.allMembersMustReport record c).established ∧
    (noReplacement.allMembersMustReport record c).established ∧
    (filing.reportedByAll nominationRecord record c).established ∧
    ({filing with participation := filing.participation.tail}.reportedByAll nominationRecord record c).established false ∧
    (heirsAt.eligible c record nominationRecord filed).established ∧
    ({heirsAt with filingPresumedAccurateForThisChange := .no}.eligible c record nominationRecord filed).established false ∧
    (exOfficio.mustEnter c).established :=
  by decide +kernel

theorem the_actual_register_court_and_coherent_participation_condition_are_each_necessary_for_the_same_filing :
    ({filing with submitted := foreignFiling}.reportedByAll nominationRecord record c).established false ∧
    ({heirsAt with court := foreignFiling.court}.eligible c record nominationRecord foreignFiling).established false ∧
    disputed ({filing with participation := filing.participation ++ [inaccurateAct]}.reportedByAll nominationRecord record c) :=
  by decide +kernel

#print axioms court_act_requires_standing_and_correct_seat_jurisdiction_but_a_contract_cannot_bar_the_route
#print axioms nonmembers_expenditure_and_private_appointment_interpretation_hold_separately_from_procedural_measures
#print axioms the_procedural_effects_of_a_fee_determination_are_bound_to_the_same_society
#print axioms collective_liquidator_authority_and_personal_good_faith_protection_have_distinct_legal_scope
#print axioms factual_removal_and_court_order_duties_can_be_separate_from_the_relevant_members_actual_filing
#print axioms the_actual_register_court_and_coherent_participation_condition_are_each_necessary_for_the_same_filing

end GermanLegalLean.Verification.IndependentPartnershipLiquidators
