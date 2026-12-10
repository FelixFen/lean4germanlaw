import GermanLegalLean.Statutes.BGB.JointTestamentMutualAppointment

namespace GermanLegalLean.Verification.IndependentJointTestamentSuccession

open GermanLegalLean GermanLegalLean.BGB
open JointTestamentMutualAppointment
open JointTestamentForms (JointInstrument)
open TestamentaryDesignations (Will)
open TestamentaryDesignations.Execution (Facts)
open InheritanceAcceptance (Observed)

private def will (person : String) (when : Tick) : Will :=
  ⟨⟨"J-71", "Anfall der konkret bezeichneten Zuwendung", 1200, .yes⟩,
    "Urkunde J-71", person, Observed.at when⟩

private def doris := will "Doris Schumann" 80
private def konrad := will "Konrad Schumann" 240
private def personalForm (w : Will) : Facts := ⟨w, .yes, .personal w.testator .yes⟩
private def couple : JointInstrument :=
  ⟨personalForm doris, personalForm konrad, "Ehe von Doris und Konrad", .spouses .yes, .yes⟩
private def arrangement : MutualAppointment := ⟨couple, .yes,
  ⟨doris.id, "Doris setzt Konrad ein", doris.testator, konrad.testator, .yes⟩,
  ⟨konrad.id, "Konrad setzt Doris ein", konrad.testator, doris.testator, .yes⟩,
  ⟨doris.id, "Gemeinsame Einsetzung nach dem zuletzt Verstorbenen", "Atelierstiftung", .yes, .yes, .yes⟩⟩

private def deaths (dorisDied konradDied : Tick) : SuccessionChronology :=
  ⟨.first, ⟨doris.testator, ⟨"Todesnachweis für Doris", dorisDied, .yes⟩, .yes⟩,
    ⟨konrad.testator, ⟨"Todesnachweis für Konrad", konradDied, .yes⟩, .yes⟩⟩

private def successor (timeline : Option SuccessionChronology) : ThirdPartySuccession :=
  ⟨arrangement, .doubtAfterReview .yes, timeline⟩

private def legacy (timeline : Option SuccessionChronology) : DeferredLegacy := ⟨
  arrangement, doris.id, "Vermächtnis Fotofilmarchiv", "Fotomuseum", .yes, .yes,
  .doubtAfterReview .yes, timeline⟩

private def heirIdentified (s : ThirdPartySuccession) : Bool :=
  s.findings.any fun finding =>
    finding.id == "2269-last-dying-party-identified-for-the-interpreted-heir-appointment" &&
      finding.supported && finding.eventAt == some 800

private def openGuard (g : Guard) : Bool := !g.established && !g.established false
private def disputed (g : Guard) : Bool := g.gaps.any (·.evidence == .disputed)

set_option maxRecDepth 16000
set_option maxHeartbeats 26000000

theorem correctly_ordered_second_death_deduction_and_separate_interpretive_deduction :
    heirIdentified (successor (some (deaths 450 800))) &&
    (legacy (some (deaths 450 800))).accrualTimeEstablished.established &&
    (successor none).designated.established &&
    (legacy none).accruesWithLastDeath.established &&
    openGuard (legacy none).accrualTimeEstablished &&
    !(heirIdentified (successor none)) := by decide +kernel

theorem distinct_will_clause_doubt_and_actual_death_keep_their_scopes :
    ({successor (some (deaths 450 800)) with
      arrangement.secondAppointment.appointed := "Svetlana Trost"}).designated.established false &&
    ({legacy (some (deaths 450 800)) with
      interpretation := .settledAfterReview .yes}).accrualTimeEstablished.established false &&
    ({legacy (some (deaths 450 800)) with
      dueAfterDeathOfSurvivingParty := .no}).accruesWithLastDeath.established false &&
    openGuard (legacy (some (deaths 800 800))).accrualTimeEstablished &&
    ({successor (some (deaths 450 800)) with
      arrangement.joint.couple := .registeredPartners .yes}).designated.established := by decide +kernel

theorem a_death_before_the_proven_joint_completion_blocks_both_concrete_results_as_disputed :
    (deaths 160 800).diedFirst.death.atTime <
      (konrad.executed.time.getD 0) ∧
    heirIdentified (successor (some (deaths 160 800))) = false ∧
    disputed (legacy (some (deaths 160 800))).accrualTimeEstablished = true ∧
    openGuard (legacy (some (deaths 160 800))).accrualTimeEstablished = true := by decide +kernel

theorem a_shared_tick_without_sequencing_leaves_both_completion_and_own_declaration_cases_open :
    let timeline := deaths 80 800
    timeline.diedFirst.actualDeath = .yes ∧
    doris.executed.time = some timeline.diedFirst.death.atTime ∧
    openGuard (legacy (some timeline)).accrualTimeEstablished = true ∧
    openGuard (legacy (some (deaths 240 800))).accrualTimeEstablished = true ∧
    disputed (legacy (some (deaths 240 800))).accrualTimeEstablished = false := by decide +kernel

#print axioms correctly_ordered_second_death_deduction_and_separate_interpretive_deduction
#print axioms distinct_will_clause_doubt_and_actual_death_keep_their_scopes
#print axioms a_death_before_the_proven_joint_completion_blocks_both_concrete_results_as_disputed
#print axioms a_shared_tick_without_sequencing_leaves_both_completion_and_own_declaration_cases_open

end GermanLegalLean.Verification.IndependentJointTestamentSuccession
