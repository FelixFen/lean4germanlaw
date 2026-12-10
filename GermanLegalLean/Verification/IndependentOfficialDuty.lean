import GermanLegalLean.Statutes.BGB.OfficialDutyLiability

namespace GermanLegalLean.Verification.IndependentOfficialDuty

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

theorem refusal_receives_no_judgment_privilege_but_negligence_and_other_recovery_remain_separate :
    (claim.compensation 145).established ∧
    ({claim with harm.legallyAttributableToThisConduct := .unknown}.compensation 145).established ∧
    ({claim with duty.damageCausedByTheOfficialBreach := .no}.compensation 145).established false ∧
    ({claim with judicial := judgment}.compensation 145).established false ∧
    ({claim with judicial := judgment, offence.theConcreteDutyBreachConstitutesACriminalOffence := .yes}.compensation 145).established ∧
    openIssue ({claim with
      judicial := judgment
      offence.theConcreteDutyBreachConstitutesACriminalOffence := .yes
      offence.duty := "Andere Amtspflicht"}.compensation 145) ∧
    ({claim with alternative.legallyObtainableForThisSameLoss := .yes}.compensation 145).established false ∧
    ({claim with alternative.legallyObtainableForThisSameLoss := .yes, fault.intent := .yes}.compensation 145).established ∧
    (agency.publicEntityLiability claim 145).established ∧
    (agency.directPersonalLiability claim 145).established false ∧
    ({agency with actedInExerciseOfThisEntrustedPublicOffice := .no}.directPersonalLiability claim 145).established ∧
    openIssue ({agency with office := "Auch hier ein öffentliches Amt, aber eine andere Aufgabe"}.publicEntityLiability claim 145) := by decide

theorem opposite_avoidability_assessments_for_the_same_remedy_preserve_the_dispute :
    openIssue ((claimWith [timelyRemedy,couldNotPrevent]).compensation 145) ∧
    openIssue ((claimWith [couldNotPrevent,timelyRemedy]).compensation 145) ∧
    (((claimWith [timelyRemedy,couldNotPrevent]).compensation 145).gaps.any (·.evidence == .disputed)) ∧
    ((claimWith [couldNotPrevent]).compensation 145).established ∧
    ((claimWith [couldNotPrevent,timelyRemedy,independentRemedy]).compensation 145).established false := by decide

#print axioms refusal_receives_no_judgment_privilege_but_negligence_and_other_recovery_remain_separate
#print axioms opposite_avoidability_assessments_for_the_same_remedy_preserve_the_dispute

end GermanLegalLean.Verification.IndependentOfficialDuty
