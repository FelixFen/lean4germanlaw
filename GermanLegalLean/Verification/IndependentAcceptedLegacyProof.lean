import GermanLegalLean.Verification.IndependentInternalCompulsoryShare

namespace GermanLegalLean.IndependentAcceptedLegacyProof

open GermanLegalLean GermanLegalLean.BGB
open GermanLegalLean.IndependentInternalCompulsoryShare
open CompulsoryShareElections (ElectionFile)
open Std.Internal (mkRat)

def unaccepted : TestamentaryLegacyElection.Facts :=
  {acceptedEvent with declaration.condition := .yes}

def file : ElectionFile :=
  ⟨none,some unaccepted,none,some ⟨elective.key,610,.yes⟩⟩

def atTheEnd : CompulsoryShareHeirSubstitutionBurden.Review :=
  let accounting := {measured with measuredAt := 610}
  let datedLoad := {load with account := accounting,balance.account := accounting}
  let datedComparison := {statutory with comparableNetEstate.account := accounting}
  let legacyValue := {value bestowed.subject first 35000 with account := accounting}
  {withLegacy with
    load := datedLoad
    entry := .statutory datedComparison
    furtherLegacy := .accepted legatee file legacyValue}

set_option maxRecDepth 43000
set_option maxHeartbeats 125000000

theorem exact_time_and_continued_legacy_do_not_replace_evidence_of_legal_acceptance :
    (file.accepted legatee).established false ∧
    (file.retained legatee).established ∧
    unaccepted.declaration.received.time = some 271 ∧
    atTheEnd.acceptedLegacy.established false ∧ atTheEnd.total.isNone ∧
    let lawful := {file with actualAcceptance := some (acceptedEvent)}
    let correctAmount := {value bestowed.subject first 35000 with account := atTheEnd.load.account}
    let correct := {atTheEnd with furtherLegacy := .accepted legatee lawful correctAmount}
    correct.acceptedLegacy.established ∧
    (correct.total.map (·.legacyWeight)) = some (mkRat 35000 1) := by decide +kernel

#print axioms exact_time_and_continued_legacy_do_not_replace_evidence_of_legal_acceptance

end GermanLegalLean.IndependentAcceptedLegacyProof
