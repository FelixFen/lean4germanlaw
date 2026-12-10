import GermanLegalLean.Statutes.BGB.InheritanceUnworthinessGrounds

namespace GermanLegalLean.Verification.IndependentInheritanceUnworthinessGrounds

open GermanLegalLean.BGB

open InheritanceUnworthinessGrounds
open PerformanceBreach (Occurrence)

set_option maxRecDepth 18000
set_option maxHeartbeats 65000000

def context : IntestateSuccession.Context :=
  ⟨"C 420", "Getrennte Zurechnung und zeitabhängige Rechtsfolgen", "Nora", "Nachlass der Nora",
   600, 950, .yes, .yes, .no⟩
def occurrence (key : String) (time : Tick) (evidence : Evidence := .yes) : Occurrence := ⟨key,time,evidence⟩
def matter : Matter := ⟨context,"Lea",occurrence "Tod E1" 600⟩
def conduct (when : Occurrence) : Conduct :=
  ⟨matter.key,matter.affectedPerson,when,.yes⟩
def ordinary := conduct (occurrence "Verhalten V73" 210)
def will : DispositionRef := ⟨matter.key.estate,context.decedent,"Testament TW5","Klausel K8","Erbteil 1/2"⟩
def plan : InducedAct := ⟨will,.make,occurrence "Errichtung R16" 263,.deception .yes,.yes⟩
def caused : Ground := .influenced ordinary plan

def actualEvidence (loss : Loss) (c : Conduct := ordinary) : EffectReview :=
  ⟨matter.key,c.occurrence.name,will,.actualLoss,matter.opening.name,loss⟩

def dossier (g : Ground) (e : Option EffectReview := none) : Review := ⟨matter,g,e⟩
def noLoss (c : Conduct := ordinary) : EffectReview := actualEvidence (.excludedThroughOpening .yes) c

def openGuard (g : Guard) : Bool := !g.established && !g.established false
def disputed (g : Guard) : Bool := g.gaps.any (·.evidence == .disputed)

def documentedOffence (c : Conduct) (criminalNorm : RelevantCrime := .section274) : Ground :=
  .criminalDocumentAct c ⟨will,criminalNorm,.yes,.yes⟩

theorem necessary_life_and_incapacity_conditions_are_checked_on_the_same_death :
    let lethal := (Ground.killing (conduct matter.opening) ⟨context.decedent,⟨.yes,.yes⟩,.yes,.no⟩)
    let attempted := (Ground.attemptedKilling ordinary ⟨context.decedent,⟨.yes,.yes⟩,.no,.yes⟩)
    let unrelated := (Ground.attemptedKilling ordinary ⟨"Sebastian",⟨.yes,.yes⟩,.no,.yes⟩)
    let condition : ContinuousIncapacity := ⟨context.decedent,⟨.yes,.yes⟩,matter.opening.name,.yes,.yes,.yes,.no⟩
    (dossier lethal).qualified.established && (dossier attempted).qualified.established &&
    (dossier unrelated).qualified.established false &&
    (dossier (.incapacity ordinary condition)).qualified.established &&
    (dossier (.incapacity ordinary {condition with conditionPersistedFromTheActToThisDeath := .no})).qualified.established false := by
  decide +kernel

theorem prevention_stays_open_on_unknown_concrete_causation :
    let p : Prevention := ⟨context.decedent,"Beabsichtigte Errichtung der bezeichneten Klausel",.make,⟨.yes,.yes⟩,.yes⟩
    (dossier (.prevented ordinary p)).qualified.established &&
    openGuard (dossier (.prevented ordinary {p with legallyPreventedThatAct := .unknown})).qualified &&
    (dossier (.prevented ordinary {p with wrong.actedIntentionally := .no})).qualified.established false := by
  decide +kernel

theorem actual_and_counterfactual_disposition_loss_are_distinct_and_timed :
    let loss := occurrence "Klausel außer Wirkung S2" 450
    let current := dossier caused (some (actualEvidence (.actual loss .yes)))
    let absent := dossier caused (some (noLoss ordinary))
    let misbound := dossier caused (some {actualEvidence (.actual loss .yes) with will.clause := "Unabhängige Klausel"})
    let equalTime := dossier caused (some (actualEvidence (.actual {loss with atTime := 600} .yes)))
    let revoke : Ground := .influenced ordinary {plan with kind := .revoke, means := .threat .yes}
    let alternateProof := {
      noLoss ordinary with
      mode := .hypotheticalLoss
      consequence := .counterfactual "Vorheriges Ende der genau bezeichneten Bedingung" 580 .yes}
    let alternate := dossier revoke (some alternateProof)
    absent.qualified.established && current.exception.established && current.qualified.established false &&
    openGuard misbound.qualified && openGuard equalTime.qualified && alternate.exception.established &&
    alternate.qualified.established false && openGuard (dossier revoke (some (actualEvidence (.actual loss .yes)))).qualified := by
  decide +kernel

theorem active_document_provisions_require_exact_transaction_context :
    let c := conduct (occurrence "Tatsächlicher nachgelagerter Vorgang" 680)
    let good := dossier (documentedOffence c .section267) (some (noLoss c))
    let repealed := dossier (documentedOffence c .section272Repealed) (some (noLoss c))
    let outside := dossier (documentedOffence c .outside) (some (noLoss c))
    let uncertain := dossier (documentedOffence c .unknown) (some (noLoss c))
    let foreign := dossier (.criminalDocumentAct c ⟨will,.section274,.yes,.no⟩) (some (noLoss c))
    good.qualified.established && repealed.qualified.established false && outside.qualified.established false &&
    openGuard uncertain.qualified && foreign.qualified.established false := by
  decide +kernel

theorem a_single_disproved_event_leaves_the_preopening_exception_open :
    let purportedOnly := actualEvidence (.actual (occurrence "Behauptete und widerlegte spätere Aufhebung" 400 .no) .unknown)
    let r := dossier caused (some purportedOnly)
    openGuard r.exception && openGuard r.qualified && !disputed r.exception := by
  decide +kernel

theorem legal_loss_must_be_proved_before_the_late_date_can_exclude_the_exception :
    let laterWithoutLegalFinding := actualEvidence (.actual (occurrence "Späteres Ereignis ohne festgestellte Rechtswirkung" 700) .unknown)
    let r := dossier caused (some laterWithoutLegalFinding)
    openGuard r.exception && openGuard r.qualified := by
  decide +kernel

theorem the_same_id_with_two_confirmed_dates_is_reported_as_disputed :
    let c := conduct (occurrence "Ein einziges Aktenereignis A9" 680)
    let purportedLoss := actualEvidence (.actual (occurrence c.occurrence.name 480) .yes) c
    let r := dossier (documentedOffence c) (some purportedLoss)
    (r.grounding.material matter).established && !r.exception.established && disputed r.exception := by
  decide +kernel

theorem an_impossible_loss_before_creation_is_reported_as_disputed :
    let premature := actualEvidence (.actual (occurrence "Behauptetes Erlöschen desselben Ausschnitts" 250) .yes)
    let r := dossier caused (some premature)
    (r.grounding.material matter).established && openGuard r.qualified && disputed r.exception := by
  decide +kernel

theorem the_report_dates_the_ground_to_the_later_conduct :
    let c := conduct (occurrence "Späterer geprüfter dokumentenbezogener Vorgang" 680)
    let r := dossier (documentedOffence c) (some (noLoss c))
    r.findings.any (fun row => row.id == "2339-ground-of-unworthiness-remains-after-the-statutory-exception" &&
      row.supported && row.eventAt == some 680) := by
  decide +kernel

#print axioms necessary_life_and_incapacity_conditions_are_checked_on_the_same_death
#print axioms prevention_stays_open_on_unknown_concrete_causation
#print axioms actual_and_counterfactual_disposition_loss_are_distinct_and_timed
#print axioms active_document_provisions_require_exact_transaction_context
#print axioms a_single_disproved_event_leaves_the_preopening_exception_open
#print axioms legal_loss_must_be_proved_before_the_late_date_can_exclude_the_exception
#print axioms the_same_id_with_two_confirmed_dates_is_reported_as_disputed
#print axioms an_impossible_loss_before_creation_is_reported_as_disputed
#print axioms the_report_dates_the_ground_to_the_later_conduct

end GermanLegalLean.Verification.IndependentInheritanceUnworthinessGrounds
