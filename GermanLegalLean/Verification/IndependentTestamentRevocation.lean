import GermanLegalLean.Statutes.BGB.TestamentRevocation

namespace GermanLegalLean.Verification.IndependentTestamentRevocation

open GermanLegalLean.BGB
open GermanLegalLean.BGB.TestamentaryDesignations (Will)
open GermanLegalLean.BGB.InheritanceAcceptance (Observed)
open GermanLegalLean.BGB.TestamentRevocation

private def older : Will :=
  ⟨⟨"Nachlassakte NW15","Zeitliche Zuordnung und Teilwiderruf",770,.yes⟩,
    "Testament Gartenweg", "Ina Opitz", Observed.at 111⟩
private def newer : Will := {older with id := "Persönliches Widerrufstestament",executed := Observed.at 330}
private def execution : TestamentaryDesignations.Execution.Facts :=
  ⟨newer,.yes,.personal newer.testator .yes⟩
private def fit : TestamentaryCapacity.Assessment :=
  ⟨newer.id,newer.testator,330,some 58,⟨.noCoveredCauseAfterReview,.no,.no,.no,.no⟩⟩
private def notFit : TestamentaryCapacity.Assessment :=
  {fit with cognition := ⟨.impairedConsciousness .yes,.no,.no,.yes,.yes⟩}
private def handwritten : HandwrittenTestament.Review :=
  ⟨execution,fit,.yes,.givenAndFamilyName .yes,.yes,
    ⟨.omitted,.no,.unknown,.unknown⟩,⟨.complete "Kleingarten",.unknown,.unknown,.unknown⟩⟩
private def ordinary : OrdinaryTestamentForms.Review :=
  ⟨execution,fit,none,some handwritten⟩
private def subject : TargetScope := .individualDisposition "Zuwendung des Gartengrundstücks" .yes
private def canRevoke : RevocationPower := ⟨older,subject,older.testator,newer.id,330,.yes⟩
private def byWriting : RevocationByWill :=
  ⟨canRevoke,.ordinary ordinary,"Nur Zuwendung des Gartens wird aufgehoben",.yes,.yes⟩
private def act := "Physische Veränderung NW15"
private def physicalPower := {canRevoke with action := act, when := 410}
private def amendment : DestructionOrAlteration :=
  ⟨older.review.caseId,older.id,"Geprüfte Urschrift zum Gartenweg",older.testator,⟨act,410,.yes⟩,
    .yes,.yes,.altered .yes,.identifiedDispositions ["Zuwendung des Gartengrundstücks"] .yes⟩
private def presumed : PhysicalRevocation := ⟨physicalPower,amendment,.noRebuttalAfterReview .yes⟩

private def openGuard (g : Guard) : Bool := !g.established && !g.established false
private def showsDispute (g : Guard) : Bool := g.gaps.any (·.evidence == .disputed)

set_option maxRecDepth 22000
set_option maxHeartbeats 42000000

theorem the_sole_operative_revocation_clause_can_revoke_the_identified_part :
    let standAlone : RevokingWill := .separatelyVerified newer .yes
    let invalidRevocation : RevokingWill := .separatelyVerified newer .no
    let otherTestator := {newer with testator := "Nils Opitz"}
    let wrongPart := {byWriting with power.scope := .individualDisposition "Grundstück eines Fremdtestaments" .no}
    byWriting.revokes.established ∧
    ({byWriting with later := standAlone}.revokes).established ∧
    ({byWriting with later := invalidRevocation}.revokes).established false ∧
    ({byWriting with later := .separatelyVerified otherTestator .yes}.revokes).established false ∧
    wrongPart.revokes.established false :=
  by decide +kernel

theorem the_literal_later_time_and_explicit_revocatory_content_are_independent :
    let preceding := {byWriting with power.earlier.executed := Observed.at 500}
    let sameTick := {byWriting with power.earlier.executed := Observed.at 330}
    let noExpression := {byWriting with clauseActuallyRevokesTheSpecifiedTarget := .no}
    preceding.revokes.established false ∧ openGuard sameTick.revokes ∧
    noExpression.revokes.established false :=
  by decide +kernel

theorem the_original_person_and_customary_act_are_checked_and_the_presumption_is_rebuttable :
    let rebutted := {presumed with intention := .establishedIntent .no}
    let incomplete := {presumed with intention := .unresolved}
    let intentionalDestruction := { presumed with
      power.scope := .entireTestament
      conduct.conduct := .destroyed .yes
      conduct.affectedScope := .entireOriginal .yes
      intention := .establishedIntent .yes }
    let otherPerson := {presumed with conduct.doneByTheTestatorHimself := .no}
    let mereEdit := {presumed with conduct.conduct := .altered .no}
    let copy := {presumed with conduct.isTheOperativeOriginalForThisScope := .no}
    presumed.presumptionTriggered.established ∧ presumed.revokes.established ∧
    rebutted.presumptionTriggered.established ∧ rebutted.revokes.established false ∧
    incomplete.presumptionTriggered.established ∧ openGuard incomplete.revokes ∧
    intentionalDestruction.revokes.established ∧
    otherPerson.revokes.established false ∧ mereEdit.revokes.established false ∧ copy.revokes.established false :=
  by decide +kernel

theorem physical_alteration_supports_only_the_actually_identified_affected_provisions :
    let entire := {presumed with power.scope := .entireTestament}
    let otherPart := {presumed with power.scope := .individualDisposition "Unberührtes separates Geldvermächtnis" .yes}
    let unbound := {presumed with conduct.affectedScope := .unknown}
    presumed.presumptionTriggered.established ∧ presumed.revokes.established ∧
    entire.presumptionTriggered.established false ∧ entire.revokes.established false ∧
    otherPart.presumptionTriggered.established false ∧ otherPart.revokes.established false ∧
    openGuard unbound.revokes :=
  by decide +kernel

theorem matched_opposed_capacity_assessments_keep_operative_revocation_disputed :
    let assessed := {ordinary with capacity := notFit,holographic := some {handwritten with capacity := notFit}}
    let contrary := {byWriting with later := .ordinary assessed}
    contrary.power.mayRevoke.established ∧ assessed.privateForm.established ∧
    (notFit.mentalExclusion newer).established ∧ openGuard contrary.revokes ∧
    showsDispute contrary.revokes :=
  by decide +kernel

#print axioms the_sole_operative_revocation_clause_can_revoke_the_identified_part
#print axioms the_literal_later_time_and_explicit_revocatory_content_are_independent
#print axioms the_original_person_and_customary_act_are_checked_and_the_presumption_is_rebuttable
#print axioms physical_alteration_supports_only_the_actually_identified_affected_provisions
#print axioms matched_opposed_capacity_assessments_keep_operative_revocation_disputed

end GermanLegalLean.Verification.IndependentTestamentRevocation
