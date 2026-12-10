import GermanLegalLean.Statutes.BGB.DivorceHousehold

namespace GermanLegalLean.Verification.IndependentDivorceHousehold

open GermanLegalLean.BGB

open DivorceHousehold
open DivorceDwelling (Request RequestKey Balance)
open MarriageImpediments (Key)

private def people : Key := ⟨"Ehe FG29", "Übergabeantrag Anja Hansen", "Eigentumsbeteiligter Bernd König"⟩
private def divorce : DivorceRequirements.Case := ⟨people,"Scheidungsverfahren LA41","Familiengericht",90,500,.yes,.yes⟩
private def ref : RequestKey := ⟨people,divorce.proceeding,"Tatsächlicher Tisch KT8",people.first,people.second⟩
private def request : Request := ⟨divorce,ref,.yes⟩
private def caseOf (item : RequestKey) : Division := ⟨⟨divorce,item,.yes⟩,⟨item,.yes⟩,⟨item,500,.yes,.yes,.no⟩,
  ⟨item,500,.completelyExaminedWithoutEstablishedSoleSpousalTitle .yes⟩,some ⟨item,.known 169,.yes,.yes⟩⟩
private def distribution := caseOf ref
private def acts : Implementation := ⟨ref,"Auseinandersetzungsurkunde K34",people.second,people.first,.known 405,.known 430,.yes,.yes,.yes⟩
private def amounts : AmountFinding := ⟨ref,acts.allocation,430,500,18500,.yes⟩
private def compensated : Compensation := ⟨acts,some amounts⟩
private def swappedRef := {ref with asks := people.second, other := people.first}
private def sameRecordedEventDifferentDirection : Compensation := ⟨{acts with subject := swappedRef},none⟩
private def openIssue (g : Guard) : Bool := !g.established && !g.established false

theorem only_proved_common_title_or_the_scoped_acquisition_rule_supports_the_claim :
    distribution.fiction.established ∧ distribution.claims.established ∧
    ({distribution with title.position := .oneSpouse people.second .yes}.claims).established false ∧
    ({distribution with title.position := .thirdParty "Belegter dritter Eigentümer" .yes}.claims).established false ∧
    ({distribution with title.position := .bothSpouses .yes,purchase := none}.claims).established ∧
    openIssue ({distribution with title.position := .unknown}.claims) ∧
    openIssue ({distribution with purchase := some ⟨{ref with object := "Nachbargegenstand"},.known 169,.yes,.yes⟩}.claims) := by decide

theorem actual_possession_and_title_transfer_are_distinct_and_the_amount_is_separate :
    (acts.delivered distribution).established ∧ (acts.conveyed distribution).established ∧
    ({acts with titleActuallyTransferred := ⟨.no,none⟩}.delivered distribution).established ∧
    ({compensated with act.titleActuallyTransferred := ⟨.no,none⟩}.owed distribution).established false ∧
    (compensated.owed distribution).established ∧
    (compensated.quantified distribution).established ∧
    openIssue ({compensated with amount := none}.quantified distribution) ∧
    openIssue ({compensated with amount := some {amounts with transferTime := 405}}.quantified distribution) ∧
    (compensated.owed {distribution with title.position := .oneSpouse people.first .yes}).established := by decide

theorem actual_transfer_roles_prevent_the_same_event_from_supporting_a_reversed_payment :
    compensated.act.allocation = sameRecordedEventDifferentDirection.act.allocation ∧
    compensated.act.titleActuallyTransferred.time = sameRecordedEventDifferentDirection.act.titleActuallyTransferred.time ∧
    distribution.request.key.other ≠ (caseOf swappedRef).request.key.other ∧
    (compensated.owed distribution).established ∧
    (sameRecordedEventDifferentDirection.owed (caseOf swappedRef)).established false ∧
    ({compensated with act.recipient := "Andere Person außerhalb des übertragenen Anteils"}.owed distribution).established false := by decide

#print axioms only_proved_common_title_or_the_scoped_acquisition_rule_supports_the_claim
#print axioms actual_possession_and_title_transfer_are_distinct_and_the_amount_is_separate
#print axioms actual_transfer_roles_prevent_the_same_event_from_supporting_a_reversed_payment

end GermanLegalLean.Verification.IndependentDivorceHousehold
