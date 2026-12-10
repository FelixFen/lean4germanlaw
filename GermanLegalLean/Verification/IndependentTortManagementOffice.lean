import GermanLegalLean.Statutes.BGB.TortManagementOffice

namespace GermanLegalLean.Verification.IndependentTortManagementOffice

open GermanLegalLean.BGB

open OfficialDutyLiability TortFoundations
open PerformanceBreach (Occurrence)

private def conduct : Occurrence := ⟨"Amtlicher Vorgang P54",100,.yes⟩
private def damage : Occurrence := ⟨"Feststehende Vermögensminderung des Dritten",120,.yes⟩
private def key : IncidentKey := ⟨"Amtshaftungsablauf 06/31",conduct.name,"Mara Halb","Bela Abrahm","Restschaden U6"⟩
private def harm : Harm := ⟨key,conduct,damage,.yes,.yes,.yes⟩
private def duty : DutyAtOffice := ⟨key,"Funktion am Zivilgericht", "Konkrete Amtspflicht im Verfahren N13",100,.yes,.yes,.yes,.yes⟩
private def fault : OfficialFault := ⟨key,duty.relevantDuty,100,.no,.yes⟩
private def alternative : OtherCompensation := ⟨key,145,.no⟩
private def judgment : JudicialContext := ⟨key,duty.relevantDuty,.judgment "Zivilverfahren N13" conduct .yes⟩
private def delay := {judgment with function := .refusalOrDelay .yes}
private def noCrime : CriminalOfficialBreach := ⟨key,duty.relevantDuty,"Rechtsbeugung",.no⟩
private def remedies : RemedyFile := ⟨key,145,[],.yes⟩
private def claim : OfficialClaim := ⟨harm,duty,fault,alternative,delay,noCrime,remedies⟩
private def timelyRemedy : LegalRemedy := ⟨key,key.injured,"Konkret wirksamer Rechtsbehelf K81",.yes,.yes,.yes,.yes⟩
private def couldNotPrevent := {timelyRemedy with wouldHaveAvertedThisDamage := .no}
private def independentRemedy := {timelyRemedy with remedy := "Ein weiterer wirksamer Rechtsbehelf H72"}
private def claimWith (candidates : List LegalRemedy) : OfficialClaim := {claim with remedies.candidates := candidates}
private def agency : EntrustedPublicOffice := ⟨key,key.responsible,duty.office,"Land LK",100,.yes,.yes⟩
private def openIssue (g : Guard) : Bool := !g.established && !g.established false

open TortAccountability TortSpecialGrounds TortMultipleDebtors TortManagementOffice

private def managerName := "Gerichtlich bestellter Verwalter Robert Wahn"
private def managerAct : Occurrence := ⟨"Rechtswidrige Schädigung bei Verwaltertätigkeit",102,.yes⟩
private def managerKey : IncidentKey := {key with conductId := managerAct.name,responsible := managerName}
private def managerHarm : Harm := {harm with key := managerKey,conduct := managerAct}
private def managerInjury : RightInjury :=
  ⟨managerKey,.property,⟨"Verletzung des bezeichneten Eigentums aus der Geschäftsführung",107,.yes⟩,.yes,.yes,.yes,.yes,.yes⟩
private def managerGround : TortGround :=
  .right managerHarm managerInjury ⟨managerKey,.right .property,102,.no,.yes⟩
private def capacity : Accountability := ⟨⟨managerKey,102,.no,.no,.no⟩,.disproved .yes,⟨managerKey,102,.found 45,.unknown,.yes⟩⟩
private def managerPosition : LiabilityPosition := .ordinary managerGround capacity 145
private def publiclyLiable : LiabilityPosition := .forPublicAuthority agency claim 145
private def joined : JointExposure := ⟨.fromHarm harm,harm.damage,some ("EUR",12500),.yes⟩
private def manages : ManagementOfficeDuty := ⟨key,duty.relevantDuty,.appointment,
  "Der genau beurteilte Verwaltungsauftrag U55",managerName,key.injured,100,.yes,.yes,none⟩
private def privateAgency := {agency with actedInExerciseOfThisEntrustedPublicOffice := .no}
private def otherLoss := {joined with loss.position := "Ein nicht von derselben Geschäftsführung verursachter anderer Verlust"}

theorem liability_for_actual_tort_and_actual_office_breach_is_used_for_the_internal_allocation :
    (joined.jointAndSeveral publiclyLiable managerPosition 145).established ∧
    (manages.managerAlone joined claim (.publicCarrier agency .yes) managerPosition 145).established ∧
    openIssue (manages.managerAlone joined claim (.publicCarrier agency .unknown) managerPosition 145) ∧
    (manages.managerAlone joined claim (.publicCarrier agency .no) managerPosition 145).established false ∧
    (manages.managerAlone joined claim (.personally privateAgency) managerPosition 145).established ∧
    (manages.managerAlone joined claim (.personally agency) managerPosition 145).established false ∧
    (manages.managerAlone otherLoss claim (.publicCarrier agency .yes) managerPosition 145).established false := by decide

theorem supervision_appointment_and_assent_do_not_require_a_successful_further_office_action :
    ({manages with duty := .supervision}.managerAlone joined claim (.publicCarrier agency .yes) managerPosition 145).established ∧
    ({manages with
      duty := .assent "Die konkret zustimmungspflichtige Verfügung S16"
      approvalOfThisLegalTransaction := some ("Die konkret zustimmungspflichtige Verfügung S16",.yes)}.managerAlone joined claim (.publicCarrier agency .yes) managerPosition 145).established ∧
    openIssue ({manages with
      duty := .assent "Die konkret zustimmungspflichtige Verfügung S16"
      approvalOfThisLegalTransaction := some ("Andere Verfügung V81",.yes)}.managerAlone joined claim (.publicCarrier agency .yes) managerPosition 145) ∧
    ({manages with duty := .assent ""}.managerAlone joined claim (.publicCarrier agency .yes) managerPosition 145).established false ∧
    ({manages with managerCausedTheConcreteLossThroughThisManagement := .no}.managerAlone joined claim (.publicCarrier agency .yes) managerPosition 145).established false ∧
    openIssue ({manages with manager := "Anderer ebenfalls bestellter Verwalter K42"}.managerAlone joined claim (.publicCarrier agency .yes) managerPosition 145) ∧
    (manages.managerAlone joined {claim with judicial := judgment} (.publicCarrier agency .yes) managerPosition 145).established false := by decide

private def sameActor : IncidentKey := {managerKey with responsible := key.responsible}
private def selfManagerPosition : LiabilityPosition :=
  .ordinary (.right {managerHarm with key := sameActor} {managerInjury with incident := sameActor}
    ⟨sameActor,.right .property,102,.no,.yes⟩)
    {capacity with state.incident := sameActor,minor.incident := sameActor} 145

theorem the_transferred_external_debt_alone_does_not_prove_a_different_managing_person :
    (joined.jointAndSeveral publiclyLiable selfManagerPosition 145).established ∧
    ({manages with manager := key.responsible}.managerAlone joined claim (.publicCarrier agency .yes) selfManagerPosition 145).established false := by decide

#print axioms the_transferred_external_debt_alone_does_not_prove_a_different_managing_person
#print axioms liability_for_actual_tort_and_actual_office_breach_is_used_for_the_internal_allocation
#print axioms supervision_appointment_and_assent_do_not_require_a_successful_further_office_action

end GermanLegalLean.Verification.IndependentTortManagementOffice
