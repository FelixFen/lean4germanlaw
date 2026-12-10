import GermanLegalLean.Statutes.BGB.PostDivorceCare

namespace GermanLegalLean.Verification.IndependentPostDivorceCare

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
private def child : Child := ⟨claim,"Gemeinschaftliches Kind CN40",.known 390,.yes⟩
private def activeCare : CareFacts := ⟨child,530,.yes,.no,.yes⟩
private def pregnancyWindow : ThreeYearPeriod := ⟨child.child,claim,390,600,.yes⟩
private def minimumReview : ChildCareReview := ⟨activeCare,pregnancyWindow,none,none⟩
private def at660 := {at530 with claimedAt := 660}
private def equityOfChild : ChildEquity := ⟨child.child,claim,660,.yes,.yes,.yes⟩
private def equityOfMarriage : MaritalEquity := ⟨claim,child.child,660,.yes,.yes,.yes,.yes⟩
private def laterReview : ChildCareReview := ⟨{activeCare with assessedAt := 660},pregnancyWindow,some equityOfChild,some equityOfMarriage⟩
private def careEnded : CareEnded := ⟨child,.known 520,.yes⟩
private def educationEnded : TrainingEnded := ⟨claim,"Belegte berufliche Fortbildung H17",.furtherEducation,.known 520,.yes⟩
private def oldGround : FormerClaimEnded := ⟨claim,"Vormalige Anspruchsposition WP4",.illness,.known 520,.yes,.yes⟩
private def atAge : AgeMaintenance := ⟨claim,.divorce,470,530,.yes,.yes⟩
private def continuingIllness : HealthMaintenance := ⟨claim,.training educationEnded,520,530,.illness,
  "Rechtlich bewertete Einschränkung der Erwerbsfähigkeit EG4",.yes⟩
private def openIssue (g : Guard) : Bool := !g.established && !g.established false

theorem self_responsibility_uses_an_actual_final_divorce_and_proven_need_is_separate :
    (at530.scope selfSource).established ∧
    ({at530 with claimedAt := 460}.scope selfSource).established false ∧
    ({at530 with notAbleToSupportSelfInThisPortion := .unknown}.scope selfSource).established ∧
    openIssue ({at530 with notAbleToSupportSelfInThisPortion := .unknown}.need) ∧
    ({at530 with ruling.legallyEffectiveFinality := ⟨.no,none⟩}.scope selfSource).established false := by decide

theorem actual_childcare_within_the_period_suffices_without_later_equity :
    (minimumReview.minimum at530).established ∧
    (minimumReview.ground at530).established ∧
    ({minimumReview with facts.needForThisPortionLegallyDueToCareOrEducation := .no}.ground at530).established false ∧
    openIssue ({minimumReview with facts.needForThisPortionLegallyDueToCareOrEducation := .unknown}.ground at530) ∧
    openIssue ({minimumReview with period.child := "Nicht dasselbe Kind"}.ground at530) ∧
    ({minimumReview with facts.child.legallyCommonChild := .no}.minimum at530).established false ∧
    ({minimumReview with facts.creditorActuallyCaresForThisChild := .no, facts.creditorActuallyRaisesThisChild := .yes}.minimum at530).established := by decide

theorem time_and_statutory_equity_factors_distinguish_the_two_later_grounds :
    (laterReview.minimum at660).established false ∧
    (laterReview.childExtension at660).established ∧ (laterReview.maritalExtension at660).established ∧
    ({laterReview with
      childEquity := some {equityOfChild with actuallyExistingCareOptionsTakenIntoAccount := .no}}.childExtension at660).established false ∧
    ({laterReview with
      childEquity := some {equityOfChild with actuallyExistingCareOptionsTakenIntoAccount := .no}}.ground at660).established ∧
    openIssue ({laterReview with
      childEquity := some {equityOfChild with child := "Ein anderes in dieser Ehe lebendes Kind"}}.childExtension at660) ∧
    ({laterReview with
      maritalEquity := some {equityOfMarriage with durationOfMarriageAssessed := .no}}.maritalExtension at660).established false := by decide

theorem age_and_illness_rely_on_different_authorized_reference_events :
    (atAge.ground at530).established ∧
    ({atAge with anchor := .childcare careEnded,inabilityFoundAt := 520}.ground at530).established ∧
    ({atAge with anchor := .training educationEnded,inabilityFoundAt := 520}.ground at530).established false ∧
    (continuingIllness.ground at530).established ∧
    ({atAge with anchor := .earlier oldGround,inabilityFoundAt := 520}.ground at530).established ∧
    ({continuingIllness with anchor := .earlier oldGround}.ground at530).established false ∧
    ({continuingIllness with anchor := .earlier {oldGround with ground := .employment}}.ground at530).established ∧
    openIssue ({continuingIllness with inabilityFoundAt := 525}.ground at530) ∧
    openIssue ({continuingIllness with provesInabilityToWorkUnderThisConditionFromEntryAndThroughAssessment := .unknown}.ground at530) := by decide

#print axioms self_responsibility_uses_an_actual_final_divorce_and_proven_need_is_separate
#print axioms actual_childcare_within_the_period_suffices_without_later_equity
#print axioms time_and_statutory_equity_factors_distinguish_the_two_later_grounds
#print axioms age_and_illness_rely_on_different_authorized_reference_events

end GermanLegalLean.Verification.IndependentPostDivorceCare
