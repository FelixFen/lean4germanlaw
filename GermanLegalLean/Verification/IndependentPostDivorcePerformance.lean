import GermanLegalLean.Statutes.BGB.PostDivorcePerformance

namespace GermanLegalLean.Verification.IndependentPostDivorcePerformance

open GermanLegalLean.BGB

open PostDivorceCare
open MarriageImpediments (Key)

private def family : Key := ⟨"Ehe HW19", "Geschiedene Eheperson Beate Arndt", "Geschiedene Eheperson Tobias Umland"⟩
private def caseRecord : DivorceRequirements.Case := ⟨family,"Scheidungssache D71","Zuständiges Familiengericht",190,700,.unknown,.yes⟩
private def petition : DivorceRequirements.Petition := ⟨family,caseRecord.proceeding,"Antrag A38",family.first,.known 330,.yes,.yes⟩
private def ruling : DivorceRequirements.Decision := ⟨family,caseRecord.proceeding,caseRecord.familyCourt,petition.petition,
  "Scheidungsbeschluss GD7",.known 425,.known 470,.yes,.unknown,.unknown⟩
private def claim : ClaimKey := ⟨family,caseRecord.proceeding,family.first,family.second,"Exakt bezeichneter ungedeckter Teil U31"⟩
private def at530 : Review := ⟨claim,caseRecord,petition,ruling,530,.yes⟩


open PostDivorcePerformance
open PostDivorceNeed (AmountContext)

private def pending (g : Guard) : Bool := !g.established && !g.established false
private def disputed (g : Guard) : Bool := pending g && g.gaps.any (·.evidence == Evidence.disputed)
private def con : AmountContext := ⟨claim,530⟩
private def m : MaintenanceMonth := ⟨con,"Geprüfter Kalendermonat M12",510,550,491,.yes,.yes,some 63000,.yes⟩
private def creditorDeath : ClaimEnding :=
  ⟨claim,claim.creditor,.known 533,.death .yes,.unknown,.unknown⟩
private def subsequent : Key := ⟨"Rechtswirksame spätere Ehe W15",claim.creditor,"Weitere Person Sigrid Held"⟩
private def remarriage : ClaimEnding := {creditorDeath with kind := .remarriage subsequent .yes}
private def partnership : ClaimEnding :=
  {creditorDeath with kind := .registeredPartnership "Mark Held" "Anwendbar beurteilte registrierte Partnerschaft L27" .yes}
private def exactlyDue := {creditorDeath with occurrence := .known 510}

theorem the_same_full_monthly_annuity_survives_two_statutory_ending_events_and_has_an_independent_due_date :
    m.advanceDate = 510 ∧
    (m.qualifies at530 annuitySource).established ∧
    m.fullMonthAmount creditorDeath at530 = some 63000 ∧
    m.fullMonthAmount remarriage at530 = some 63000 ∧
    (m.fullMonth partnership at530).established false ∧
    pending (m.fullMonth {creditorDeath with person := claim.debtor} at530) ∧
    (m.fullMonth {creditorDeath with occurrence := .known 551} at530).established false ∧
    pending (m.fullMonth exactlyDue at530) ∧
    (m.fullMonth {exactlyDue with monthlyEntitlementAccruedBeforeEndingWithinSameTick := .yes} at530).established ∧
    ({m with settledMonthlyCents := none}.fullMonth creditorDeath at530).established := by decide

private def capital : CapitalSettlement := ⟨con,.known 523,.yes,.no,none,.unknown⟩
private def noCalendar := {m with calendarDatesLegallyIdentified := .unknown}
private def proposedMethod : ProposedSecurity := ⟨con,"Rechtlich geeignet beurteilte Sicherungsabtretung",
  .outsideEnumeratedTypesOf232,.yes,.yes⟩
private def standard : SecurityDemand :=
  ⟨con,.known 517,.yes,.yes,.no,some 750000,.uniformMonthly con 63000 .yes,.no,some proposedMethod⟩
private def larger := {standard with requestedCents := some 805000}
private def badReference := {larger with annual := .uniformMonthly con 64000 .yes, greaterSecurityAppropriateInThisExceptionalCase := .yes}

theorem actual_exercise_and_security_exceptions_use_the_correct_obligation_and_agreed_annual_amount :
    (capital.claim m at530).established ∧ pending (capital.measured m at530) ∧
    ({capital with wouldUnfairlyBurdenThisDebtor := .yes}.claim m at530).established false ∧
    (standard.owed m at530).established ∧ (standard.cap m at530).established ∧
    (larger.cap m at530).established false ∧
    ({larger with greaterSecurityAppropriateInThisExceptionalCase := .yes}.cap m at530).established ∧
    (standard.kind m at530).established ∧
    ({standard with reasonExistsToAssumeSupportEndangered := .no}.excused m at530).established ∧
    ({standard with providingSecurityWouldUnfairlyBurdenDebtor := .yes}.excused m at530).established ∧
    pending ({standard with reasonExistsToAssumeSupportEndangered := .unknown}.owed m at530) :=
  by decide

theorem the_power_requires_no_exercise_and_inconsistent_annual_facts_remain_visible :
    ({capital with demand := {occurred := .no}}.permission noCalendar at530).established ∧
    ({capital with demand := {occurred := .no}}.claim m at530).established false ∧
    (noCalendar.running at530 annuitySource).established ∧ pending (noCalendar.qualifies at530 advanceSource) ∧
    (standard.owed noCalendar at530).established ∧
    disputed (badReference.annual.calculate m at530).1 ∧
    (badReference.rules m at530).any (fun branch =>
      branch.id == "post-divorce-separately-assessed-ordinary-annual-security-reference" && disputed branch.guard) ∧
    (badReference.cap m at530).established :=
  by decide

#print axioms the_same_full_monthly_annuity_survives_two_statutory_ending_events_and_has_an_independent_due_date
#print axioms actual_exercise_and_security_exceptions_use_the_correct_obligation_and_agreed_annual_amount
#print axioms the_power_requires_no_exercise_and_inconsistent_annual_facts_remain_visible

end GermanLegalLean.Verification.IndependentPostDivorcePerformance
