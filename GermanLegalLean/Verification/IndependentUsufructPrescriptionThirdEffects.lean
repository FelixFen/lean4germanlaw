import GermanLegalLean.Statutes.BGB.UsufructPrescriptionThirdEffects

namespace GermanLegalLean.Verification.IndependentUsufructPrescriptionThirdEffects

open GermanLegalLean.BGB

open UsufructPrescriptionThirdEffects
open UsufructEstablishmentAndDuties (UsufructPrescription)
open PerformanceBreach (Occurrence)

private def record (id : String) (atTime : Tick) : Occurrence := ⟨id,atTime,.yes⟩
private def acquisitionEnd := record "Bestimmte Vollendung des Rechteerwerbs" 4100
private def master : UsufructPrescription := ⟨⟨"Alte Theaterorgel V51",.movable⟩,"Nießbrauch an ausgewählten Nutzungen V51",
  "Orgelverein",4150,record "Erstmaliger Nießbrauchsbesitz V51" 100,.yes,.yes,⟨some acquisitionEnd,.yes⟩,.yes,⟨none,.yes⟩⟩
private def third : ThirdRight := ⟨master.thing.id,"Pfandrecht P81","Rudolf",.pledge,
  "Gebührenkontingent dreier Spielzeiten",record "Belastung der Theaterorgel" 60,.yes⟩
private def raw (right : ThirdRight := third) : Review := ⟨master,right,none,none,none⟩
private def assessed (right : ThirdRight := third) (knowledge : KnowledgeHistory := .excludedThrough 4100 .yes)
    (period : Tick := 4100) : Review :=
  let root := raw right
  let matchedKey := root.key acquisitionEnd
  {root with
    history := some ⟨matchedKey,.yes,.yes,knowledge⟩
    period := some ⟨matchedKey,record "Beurteilung des Zehnjahreszeitraums dieser besonderen Belastung" period,.yes⟩
    effect := some ⟨matchedKey,.priorityForUsufructInExaminedScope,"Auslegungsprämisse mit Vorrang im geprüften Nutzungsumfang",.yes⟩}
private def base := assessed third
private def branchHas (r : Review) (name : String) (accept : Guard → Bool) : Bool :=
  r.findings.any fun b => b.id == "1033-945-" ++ name && accept b.guard
private def undetermined (g : Guard) : Bool := !g.established && !g.established false
private def isDisputed (g : Guard) : Bool := undetermined g && g.gaps.any (·.evidence == Evidence.disputed)
private def reaches (r : Review) (kind : ThirdEffect) : Bool :=
  (r.qualifiedEffect.map fun b => b.guard.established &&
    match b.outcome,kind with
    | .priorityForUsufructInExaminedScope,.priorityForUsufructInExaminedScope
    | .extinctionOfThirdRightInExaminedScope,.extinctionOfThirdRightInExaminedScope
    | .noChangeInExaminedScope,.noChangeInExaminedScope => true
    | _,_ => false).getD false

theorem a_case_requires_a_concrete_underlying_acquisition_and_a_separate_assessed_scope :
    base.acquisitionFinding.guard.established ∧ base.eligible.established ∧
    reaches base .priorityForUsufructInExaminedScope ∧
    !reaches base .extinctionOfThirdRightInExaminedScope ∧
    branchHas {base with effect := none} "assessed-third-right-effect" undetermined ∧
    branchHas {base with acquisition.exercisedAsOwnUsufruct := .no}
      "assessed-third-right-effect" (·.established false) := by decide

theorem later_actual_knowledge_only_interferes_with_this_right_if_it_precedes_the_acquisition :
    let early := assessed third (.firstLater (record "Erste Kenntnis vom Pfand P81" 4080))
    let tooLate := assessed third (.firstLater (record "Erste Kenntnis vom Pfand P81" 4130))
    let sameMark := assessed third (.firstLater (record "Kenntnis und Erwerb ohne Reihenfolgebefund" 4100))
    let incomplete := assessed third (.excludedThrough 4080 .yes)
    (branchHas early "right-protected-by-knowledge" (·.established)) ∧ early.eligible.established false ∧
    early.acquisitionFinding.guard.established ∧ tooLate.eligible.established ∧
    undetermined sameMark.eligible ∧ undetermined incomplete.eligible := by decide

private def otherLender : ThirdRight := {third with
  right := "Zweites Pfandrecht H74"
  holder := "Maren"
  examinedScope := "Separater Vergütungsanteil"
  created := record "Frühere Begründung von H74" 70}

theorem a_separate_longer_period_for_one_right_does_not_block_an_independent_right :
    let longer := assessed third (.excludedThrough 4100 .yes) 4250
    let independentlyReached := assessed otherLender
    base.eligible.established ∧ longer.acquisitionFinding.guard.established ∧
    branchHas longer "right-period-still-running" (·.established) ∧ longer.eligible.established false ∧
    independentlyReached.eligible.established ∧
    undetermined ({base with period := independentlyReached.period}.eligible) ∧
    undetermined ({independentlyReached with history := base.history}.eligible) ∧
    branchHas {independentlyReached with effect := base.effect} "assessed-third-right-effect" undetermined := by decide

theorem the_ownership_source_and_the_two_scoped_interpretations_remain_distinct :
    let conclusion := (base.effect.map fun e => {e with
      effect := .extinctionOfThirdRightInExaminedScope
      basis := "Ausdrückliche alternative Annahme zur entsprechenden Anwendung"})
    let other := {base with effect := conclusion}
    let wrongObject := assessed {third with object := "Andere Orgel Ø5"}
    let personal := assessed {third with kind := .personalClaim}
    let younger := assessed {third with created := record "Belastung nach Ausübungsbeginn" 200}
    other.eligible.established ∧ reaches base .priorityForUsufructInExaminedScope ∧
    reaches other .extinctionOfThirdRightInExaminedScope ∧
    wrongObject.eligible.established false ∧ personal.eligible.established false ∧ younger.eligible.established false := by decide

theorem chronological_inconsistency_is_separate_from_indefinite_equal_time_order :
    let impossible := assessed third (.firstLater (record "Offenbar frühere erste Kenntnis" 95))
    let impossibleDate := assessed third (.excludedThrough 4100 .yes) 99
    let collided := assessed {third with created := record master.began.name 60}
    let sameMark := assessed {third with created := record "Gleicher Zeitpunkt, keine Reihenfolge" 100}
    isDisputed impossible.eligible ∧ isDisputed impossibleDate.eligible ∧
    isDisputed collided.eligible ∧ undetermined sameMark.eligible := by decide

#print axioms a_case_requires_a_concrete_underlying_acquisition_and_a_separate_assessed_scope
#print axioms later_actual_knowledge_only_interferes_with_this_right_if_it_precedes_the_acquisition
#print axioms a_separate_longer_period_for_one_right_does_not_block_an_independent_right
#print axioms the_ownership_source_and_the_two_scoped_interpretations_remain_distinct
#print axioms chronological_inconsistency_is_separate_from_indefinite_equal_time_order

end GermanLegalLean.Verification.IndependentUsufructPrescriptionThirdEffects
