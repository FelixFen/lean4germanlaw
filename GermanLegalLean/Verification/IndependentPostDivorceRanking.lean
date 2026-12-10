import GermanLegalLean.Statutes.BGB.PostDivorceRanking

namespace GermanLegalLean.Verification.IndependentPostDivorceRanking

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

open PostDivorceRanking

private def pending (g : Guard) : Bool := !g.established && !g.established false
private def disputed (g : Guard) : Bool := pending g && g.gaps.any (·.evidence == Evidence.disputed)

private def ordinaryMarriage : SpousePriority :=
  ⟨family.marriage,true,.yes,[],.yes,⟨family.marriage,.yes,.yes,.no⟩⟩
private def contender (name : String) (relation : Relation) : Candidate :=
  ⟨name,claim.debtor,530,.yes,relation⟩
private def former := contender claim.creditor (.spouse ordinaryMarriage)
private def beforeEighteen := contender "Schulmerkmale unklar bei Siebzehnjährigem" (.child .yes ⟨17,.yes,.unknown,.unknown,.unknown⟩)
private def beforeTwentyOne := contender "Zwanzigjährige aus demselben Haushalt" (.child .yes ⟨20,.yes,.yes,.yes,.yes⟩)
private def twentyOne := contender "Einundzwanzigjähriger aus demselben Haushalt" (.child .yes ⟨21,.yes,.yes,.yes,.yes⟩)
private def unconfirmedSchool := contender "Volljähriger, dessen Schulbesuch noch ungeklärt ist" (.child .yes ⟨20,.yes,.yes,.yes,.unknown⟩)
private def caregiver := contender "Pflegender Elternteil" (.parentCare ⟨"Kind TV4",.yes,.no,.yes⟩)
private def lengthyMarriage : SpousePriority :=
  ⟨"Andere nun geschiedene Ehe AW12",true,.yes,[],.yes,⟨"Andere nun geschiedene Ehe AW12",.yes,.yes,.yes⟩⟩
private def longSpouse := contender "Geschiedene aus anderer langer Ehe" (.spouse lengthyMarriage)
private def presentSpouse := contender "Derzeitige Eheperson" (.spouse
  ⟨"Spätere Ehe SN11",false,.yes,[],.yes,⟨"Spätere Ehe SN11",.yes,.yes,.no⟩⟩)
private def grandchild := contender "Rechtlich bestätigtes Enkelkind" (.furtherDescendant 2 .yes)
private def parent := contender "Unterhaltsberechtigter Vater" (.ascendant 1 .yes)
private def closest := contender "Unterhaltsberechtigte Grossmutter" (.ascendant 2 .yes)
private def farther := contender "Unterhaltsberechtigter Urgrossvater" (.ascendant 3 .yes)
private def confirmed : Ranking := ⟨[former,beforeEighteen,beforeTwentyOne,twentyOne,unconfirmedSchool,caregiver,longSpouse,
  presentSpouse,grandchild,parent,closest,farther],.yes,.yes⟩
private def rankOf (l : Ranking) (a : Candidate) (r : Rank) := (l.findRank a.person at530).2 == some r

theorem seven_statutory_ranks_require_their_own_classification_and_age_boundary :
    (confirmed.applies at530).established ∧
    rankOf confirmed beforeEighteen .priorityChild ∧ rankOf confirmed beforeTwentyOne .priorityChild ∧
    rankOf confirmed caregiver .caregiverOrLongMarriage ∧ rankOf confirmed longSpouse .caregiverOrLongMarriage ∧
    rankOf confirmed former .otherSpouse ∧ rankOf confirmed twentyOne .otherChild ∧
    rankOf confirmed grandchild .descendant ∧ rankOf confirmed parent .parent ∧
    rankOf confirmed closest (.ascendant 2) ∧ rankOf confirmed farther (.ascendant 3) ∧
    (Rank.ascendant 2).precedes (.ascendant 3) = true ∧
    (confirmed.samePriority former.person presentSpouse.person at530).established ∧
    (confirmed.precedence beforeEighteen.person former.person at530).established ∧
    (confirmed.precedence former.person twentyOne.person at530).established ∧
    pending (confirmed.findRank unconfirmedSchool.person at530).1 := by decide

theorem competing_claims_must_arise_against_the_same_debtor_at_the_same_time :
    ({confirmed with candidates := [former, {beforeEighteen with assessedAt := 529} ]}.applies at530).established false ∧
    ({confirmed with candidates := [former, {beforeEighteen with debtor := "Fremder Unterhaltsschuldner"} ]}.applies at530).established false ∧
    pending ({confirmed with allCompetingClaimantsReviewed := .unknown, candidates := [former]}.applies at530) ∧
    ({confirmed with unableToProvideTheAggregateOfTheseCurrentClaimsLegallyEstablished := .no}.applies at530).established false :=
  by decide

private def contested := {confirmed with candidates :=
  [former,{former with legallyEntitledToMaintenanceFromThisDebtorAtThisTime := .no},beforeEighteen,twentyOne]}

theorem the_consolidated_target_claim_is_required_even_with_two_other_certain_claimants :
    disputed (contested.entitlement former.person at530) ∧
    disputed (contested.applies at530) ∧
    disputed (contested.precedence beforeEighteen.person former.person at530) := by decide

#print axioms seven_statutory_ranks_require_their_own_classification_and_age_boundary
#print axioms competing_claims_must_arise_against_the_same_debtor_at_the_same_time
#print axioms the_consolidated_target_claim_is_required_even_with_two_other_certain_claimants

end GermanLegalLean.Verification.IndependentPostDivorceRanking
