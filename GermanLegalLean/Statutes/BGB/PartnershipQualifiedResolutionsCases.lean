import GermanLegalLean.Statutes.BGB.PartnershipQualifiedResolutions
import GermanLegalLean.Statutes.BGB.Package

namespace GermanLegalLean.BGB.PartnershipQualifiedResolutionsCases

open PartnershipFormationAndSeat (Company Ref)
open PartnershipManagement (Ballot BallotChoice)
open PartnershipDissolutionGrounds (resolutionSource)
open PartnershipQualifiedResolutions
open PerformanceBreach (Occurrence)

private def event (id : String) (time : Tick) : Occurrence := ⟨id,time,.yes⟩

private def company : Company :=
  let ref : Ref := ⟨"Brücken GbR","Vertrag Brücken GbR K12"⟩
  let form := event "Wirksame Gründung der Brücken GbR" 100
  ⟨⟨ref,form,["Ada","Bela","Clara","Dana","Emil"],"Brückenwartung",900,.yes,.yes,.yes⟩,
    .found (some ⟨ref,form,.yes,.unknown,.yes,.no,.unknown⟩),.found none⟩

private def ballot (name : String) (choice : BallotChoice) (atTime : Tick := 278) : Ballot :=
  ⟨name,.yes,choice,.found (event s!"Stimme {name} zu R1" atTime),.yes,.unknown⟩

private def motion : Motion :=
  let ref := company.formation.ref
  let people := company.formation.founders
  ⟨⟨ref,"Beschlussvorschlag R1",event "Beschlussfassung über R1" 280,⟨ref,280,people,.yes⟩,
    [ballot "Ada" .yes,ballot "Bela" .yes,ballot "Clara" .yes,ballot "Dana" .no,ballot "Emil" .abstained],.yes⟩,.dissolution,.yes⟩

private def weight (member : String) (units : Nat := 1) : Weight := ⟨member,s!"Stimme {member} zu R1",units,.yes⟩

private def majority : MajorityReview :=
  ⟨⟨company.formation.ref,motion.vote.motion,company.formation.founded,"§ 7 K12",.yes,.unknown,.unknown⟩,
    [weight "Ada",weight "Bela",weight "Clara", weight "Dana"],.yes,.yes,[]⟩

private def fewerAyes : Motion := {motion with vote.ballots := motion.vote.ballots.map (fun b => if b.member == "Clara" then {b with choice := .no} else b)}

private def allAyes : Motion := {motion with vote.ballots := motion.vote.membership.people.map (fun name => ballot name .yes)}

private def statutory : Regime := .statutory (.noOperativeDeviation company.formation.ref (.chapter .section714) 280 .yes)

private def noneCast : Motion := {motion with vote.ballots := motion.vote.membership.people.map (fun name => ballot name .abstained)}

private def mistakenEligibility : Motion := {motion with vote.ballots := motion.vote.ballots.map fun b =>
  if b.member == "Dana" then {b with eligibleInThisDecision := .no} else b}

private def review (name description : String) (m : Motion) (d : MajorityReview) (regime : Regime) : PackageCase :=
  let subject := m.vote.ref.company ++ " · " ++ m.vote.motion
  let counted := d.countVerified m company .dissolution
  let summary := if counted.established then
      let count := d.count m company .dissolution
      s!"Der vollständige Stimmnachweis enthält {count.yes} Ja-Stimmeneinheiten und {count.no} Nein-Stimmeneinheiten."
    else "Die vollständige Summe der gültig abgegebenen Stimmen erfordert weitere Feststellungen."
  let meeting := d.meetsStatutoryMinimum m company .dissolution
  let effect := m.dissolutionGround company regime
  ⟨"V732-" ++ name,description,[
    ⟨"732-verified-cast-votes",[dissolutionSource],subject,summary,counted,if counted.established then some m.vote.adopted.atTime else none⟩,
    ⟨"732-75-percent-statutory-majority-achieved",[dissolutionSource],subject,
      "Für den geprüften Auflösungsbeschluss sind bei wirksamer Mehrheitsabrede mindestens drei Viertel der gültig abgegebenen Stimmen Ja-Stimmen.",
      meeting,if meeting.established then some m.vote.adopted.atTime else none⟩,
    ⟨"732-and-729-actual-dissolution-resolution",[dissolutionSource,resolutionSource],subject,
      "Der wirksam gefasste Auflösungsbeschluss bewirkt die Auflösung dieser Gesellschaft.",effect.conditions,effect.time⟩
  ],some company.formation.asOf,[],[
    "Die Stimmen sind genau diesem Beschluss zugeordnet. Die rechtlich normierten Gewichte zählen gültige Ja- und Nein-Stimmen. Festgestellte Enthaltungen und ausgeschlossene Stimmen ändern den Nenner entsprechend der konkret dokumentierten Zählweise."]⟩

set_option maxRecDepth 17000
set_option maxHeartbeats 1300000

theorem boundary_is_three_of_four_valid_cast_votes_and_abstention_does_not_increase_denominator :
    (majority.countVerified motion company .dissolution).established = true ∧
    majority.count motion company .dissolution = ⟨3,1⟩ ∧
    (majority.meetsStatutoryMinimum motion company .dissolution).established = true ∧
    (majority.meetsStatutoryMinimum fewerAyes company .dissolution).established false = true ∧
    (majority.meetsStatutoryMinimum noneCast company .dissolution).established false = true := by decide +kernel

theorem actual_vote_weights_and_mismatched_participation_are_matched_per_voice :
    let enhanced := {majority with ballotWeights := [weight "Ada",weight "Bela",weight "Clara", weight "Dana" 2]}
    (enhanced.meetsStatutoryMinimum motion company .dissolution).established false = true ∧
    ({majority with ballotWeights := majority.ballotWeights.drop 1}.meetsStatutoryMinimum motion company .dissolution).established false = false ∧
    (majority.countVerified mistakenEligibility company .dissolution).premises.any (fun p => p.evidence == Evidence.disputed) = true := by decide +kernel

theorem statutory_unanimity_and_contract_majority_are_distinct :
    (motion.dissolutionGround company (.majority majority)).time = some 280 ∧
    (motion.dissolutionGround company statutory).time = none ∧
    (allAyes.dissolutionGround company statutory).time = some 280 ∧
    (({majority with meetsAnyFurtherContractualVotingRequirements := .no}).meetsStatutoryMinimum motion company .dissolution).established = true ∧
    (motion.dissolutionGround company (.majority {majority with meetsAnyFurtherContractualVotingRequirements := .no})).time = none := by decide +kernel

private def afterTheVotes : MajorityReview := {majority with clause.adopted := event "Wirksame neue Mehrheitsklausel" 279}

private def acceptedPriorVotes : MajorityReview :=
  let acceptance := event "Rechtlich wirksame Übernahme aller früheren Stimmen" 280
  {afterTheVotes with earlyOrSharedVotes := afterTheVotes.ballotWeights.map fun w =>
    ⟨w.member,w.actualVote,278,afterTheVotes.clause.adopted.name,.acceptedEarlierVote acceptance .yes .unknown .yes⟩}

private def aliasVote : MajorityReview := {majority with clause.adopted := event "Stimme Ada zu R1" 200}

theorem early_and_aliased_ballots_require_exact_legal_association_with_the_applicable_clause :
    (afterTheVotes.meetsStatutoryMinimum motion company .dissolution).established = false ∧
    (afterTheVotes.meetsStatutoryMinimum motion company .dissolution).established false = false ∧
    (acceptedPriorVotes.meetsStatutoryMinimum motion company .dissolution).established = true ∧
    (aliasVote.countVerified motion company .dissolution).premises.any (fun p => p.evidence == Evidence.disputed) = true ∧
    (motion.dissolutionGround company (.majority aliasVote)).time = none := by decide +kernel

def package : Package := ⟨"partnership-dissolution-votes","Abgegebene Stimmen beim Auflösungsbeschluss",[
  review "genau-drei-viertel" "Drei Ja-Stimmen, eine Nein-Stimme und eine Enthaltung ergeben genau drei Viertel der abgegebenen Ja- und Nein-Stimmen." motion majority (.majority majority),
  review "unter-drei-viertel" "Zwei gültige Ja-Stimmen stehen zwei gültigen Nein-Stimmen gegenüber." fewerAyes majority (.majority majority),
  review "kein-ja-kein-nein" "Alle Beteiligten haben sich enthalten. Die leere Summe genügt der qualifizierten Mehrheit nicht." noneCast majority (.majority majority),
  (let d := {majority with ballotWeights := [weight "Ada",weight "Bela",weight "Clara",weight "Dana" 2]}
   review "gewichtete-ablehnung" "Die Nein-Stimme hat zwei rechtlich belegte Einheiten Gewicht. Drei von fünf zählen für die Auflösung." motion d (.majority d)),
  (let d := {majority with ballotWeights := majority.ballotWeights.drop 1}
   review "offenes-stimmgewicht" "Das rechtlich anzusetzende Gewicht einer eindeutig abgegebenen Stimme bleibt offen." motion d (.majority d)),
  review "widerspruechliches-stimmrecht" "Für dieselbe Person ist eine gültige Nein-Stimme und gleichzeitig ein positiver Stimmrechtsausschluss dokumentiert." mistakenEligibility majority (.majority majority),
  (let d := {majority with clause.legallyBindingAndApplyingToThisSpecificResolution := .no}
   review "gesetzliche-einstimmigkeit-fehlt" "Es gilt § 714 BGB. Die geprüfte Kombination enthält keine Zustimmung aller Stimmberechtigten." motion d statutory),
  (let d := {majority with clause.legallyBindingAndApplyingToThisSpecificResolution := .no}
   review "gesetzliche-einstimmigkeit-erreicht" "Es gilt § 714 BGB. Alle Stimmberechtigten stimmen zu und tragen den tatsächlichen Auflösungsbeschluss." allAyes d statutory),
  review "mehrheitsabrede-erst-nach-stimmen" "Alle gültig erscheinenden Stimmen stammen aus der Zeit vor der neuen Mehrheitsklausel. Ihre wirksame rechtliche Übernahme ist offen." motion afterTheVotes (.majority afterTheVotes),
  review "fruehere-stimmen-wirksam-uebernommen" "Für jede frühere Stimme hat die geprüfte Akte die rechtlich wirksame Übernahme bei dem nachfolgenden Beschluss festgestellt." motion acceptedPriorVotes (.majority acceptedPriorVotes),
  review "stimme-und-abrede-gleiche-kennung" "Dieselbe positiv verwendete Ereigniskennung steht zu verschiedenen Zeitpunkten für Mehrheitsabrede und tatsächliche Stimmabgabe." motion aliasVote (.majority aliasVote),
  (let d := {majority with meetsAnyFurtherContractualVotingRequirements := .no}
   review "strengere-vertragsvorgabe" "Die gesetzliche Dreiviertelgrenze ist erreicht. Eine für genau diesen Beschluss zusätzlich geltende Anforderung ist ausdrücklich nicht erfüllt." motion d (.majority d))
]⟩

end GermanLegalLean.BGB.PartnershipQualifiedResolutionsCases
