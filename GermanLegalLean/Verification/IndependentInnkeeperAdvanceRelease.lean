import GermanLegalLean.Statutes.BGB.InnkeeperAdvanceRelease

namespace GermanLegalLean.Verification.IndependentInnkeeperAdvanceRelease

open GermanLegalLean GermanLegalLean.BGB InnkeeperLiability InnkeeperRemedies InnkeeperAdvanceRelease
open PerformanceBreach (Occurrence)

set_option maxRecDepth 16000
set_option maxHeartbeats 85000000

private def unresolved (g : Guard) : Bool := !g.established && !g.established false
private def disputed (g : Guard) : Bool := unresolved g && g.gaps.any (·.evidence == Evidence.disputed)
private def r : StayRef := ⟨"Tatsächliche Aufnahme, Zimmer 37","Gewerblicher Betrieb am Fluss","Rolf","Fabienne"⟩
private def e (label : String) (t : Tick) : Occurrence := ⟨label,t,.yes⟩
private def opened := e "Tatsächliche Aufnahme" 120
private def left := e "Tatsächliches Ende der Aufnahme" 227
private def s : Stay := ⟨r,opened,.found (some left),260,.yes,.yes,.yes⟩
private def property : PropertyRef := ⟨r,"Identifizierter Koffer oder zugeordnetes wertvolles Objekt"⟩
private def standard : Property := ⟨property,.ordinary,.yes⟩
private def cash := {standard with kind := .money}
private def valuables := {standard with kind := .otherValuable}
private def bring : Bringing := ⟨property,e "Tatsächlich eingebracht" 135,.withinInn .yes,.unknown,.unknown,.yes⟩
private def loss : Damage := ⟨property,"Tatsächlicher Diebstahl dieses Gegenstands",r.guest,e "Konkret beobachteter Verlust" 169,.loss,.found 610000,.yes,.unknown,.persists .yes⟩
private def exclusions : ExcludedCauses := ⟨property,loss.lossId,.no,.no,.no,.no,.no⟩
private def actor := UndertakingActor.innkeeper r.innkeeper
private def noGrounds : SpecialGrounds := ⟨.found none,.found none,.found none⟩
private def unresolvedFault := {noGrounds with attributableFault := .unknown}
private def proof (cents : Nat) : Nat → Guard := fun n => .check "Exakt geforderte Höhe der Entschädigung" (n == cents)
private def price (cents : Nat) : DailyPrice := ⟨r,e "Nachgewiesener gesetzlich maßgeblicher Beherbergungspreis für einen Tag" 149,.found cents,.yes⟩


private def shorterLoss : Damage := {loss with cents := .found 300000}
private def notice : Knowledge := ⟨property,shorterLoss.lossId,r.guest,e "Bemerken im eigenen Zimmer" 177,.yes,.unknown⟩
private def timelyReport : Report := ⟨property,shorterLoss.lossId,r.guest,r.innkeeper,e "Direkter Kontakt mit konkret zuständigem Wirt" 181,.yes,.yes,.yes,.unknown⟩
private def responsibleStaff : InnkeeperFault := ⟨property,shorterLoss.lossId,"Nachtdienst May",.yes,.yes⟩
private def actualFault := {noGrounds with attributableFault := .found (some responsibleStaff)}
private def singleSignature : Form.Facts := {declarations := .single {actualDocument := .yes, handwrittenNameSignature := .yes}}
private def textIssued := e "Eigenständig abgegebene Erlasserklärung W17" 142
private def agreement := e "Gesondert geschlossener Erlass A131" 145
private def writing : GuestWriting := ⟨r,textIssued,r.guest,singleSignature,.yes⟩
private def waiver : AdvanceRelease :=
  ⟨r,property,textIssued,agreement,.unknown,.unknown,r.guest,r.innkeeper,.yes,.yes,writing,.yes,.waiveStatutoryExcess⟩
private def simple : FaultReview := ⟨property,shorterLoss.lossId,responsibleStaff.responsible,.ordinaryNegligence,.yes⟩
private def claim : Review := ⟨waiver,shorterLoss,cash,s,bring,exclusions,.notLeft .yes,actualFault,price 5000,
  notice,.reported timelyReport .unknown,simple⟩

theorem a_valid_written_release_reduces_only_the_proven_excess_and_gross_negligence_preserves_the_total :
    (claim.underlying (proof 300000)).established ∧
    (claim.excessAboveCap (proof 220000)).established ∧
    (claim.remainingAfterAdvance (proof 80000)).established ∧
    ({claim with degreeOfFault := {simple with degree := .grossNegligence}}.remainingAfterAdvance (proof 300000)).established ∧
    ({claim with degreeOfFault := {simple with degree := .intent}}.remainingAfterAdvance (proof 300000)).established ∧
    unresolved ({claim with degreeOfFault := {simple with otherQualifiedCausesRuledOut := .unknown}}.remainingAfterAdvance (proof 80000)) :=
  by decide

private def foreignSignature := {writing with guest := "Unbeteiligter", declaration := e "Unabhängiges Schriftstück" 142}
private def unknownForm := {writing with evidenceBelongsToThisDeclaration := .unknown}
private def untouched := {waiver with declarationForm := unknownForm, terms := .retain 400000 .unknown}

theorem unrelated_writing_unknown_additional_causes_and_a_clause_that_waives_nothing_stay_distinct :
    unresolved ({claim with waiver := {waiver with declarationForm := foreignSignature}}.remainingAfterAdvance (proof 80000)) ∧
    unresolved ({claim with waiver := {waiver with declarationForm := {writing with declaration.atTime := 141}}}.advanceSatisfiesFormAndScope) ∧
    ({claim with waiver := untouched}.remainingAfterAdvance (proof 300000)).established ∧
    ({claim with waiver := {waiver with declarationContainsOnlyTheRelease := .no}}.remainingAfterAdvance (proof 300000)).established :=
  by decide

private def accepted : SafeReceipt := ⟨property,e "Wertsache rechtlich übernommen" 151,
  .innkeeper r.innkeeper,.yes,.unknown,.unknown⟩
private def actualCustody := {noGrounds with actuallyTakenForSafekeeping := .found (some accepted)}
private def noKnownActor : FaultReview := ⟨property,shorterLoss.lossId,"",.unknown,.unknown⟩
private def heldForSafekeeping := {claim with grounds := actualCustody, degreeOfFault := noKnownActor}

theorem ruled_out_causal_fault_does_not_need_a_second_negative_review_in_the_safekeeping_case :
    (heldForSafekeeping.underlying (proof 300000)).established ∧
    (heldForSafekeeping.grounds.fault s shorterLoss).established false ∧
    heldForSafekeeping.protection.established false ∧
    (heldForSafekeeping.remainingAfterAdvance (proof 80000)).established := by decide

private def issuedWhenReserved := e "Eigene frühere tatsächlich bindende Erklärung zur Buchung" 104
private def reservationWaiver : AdvanceRelease := {
  waiver with
  declaration := issuedWhenReserved
  agreement := e "Erfasstes Zustandekommen der konkreten Buchungseinigung" 106
  declarationForm := {writing with declaration := issuedWhenReserved}
}

theorem a_precisely_bound_form_and_effective_advance_agreement_may_precede_admission :
    reservationWaiver.writing.established ∧
    (claim.underlying (proof 300000)).established ∧
    (reservationWaiver.scope s shorterLoss).established ∧
    ({claim with waiver := reservationWaiver}.remainingAfterAdvance (proof 80000)).established := by decide


private def offered : OfferForSafekeeping :=
  ⟨property,e "Konkretes rechtlich einschlägiges Angebot der Wertsache" 152,r.guest,.no,.no,.no,.yes,.yes⟩
private def refused : Refusal :=
  ⟨offered,e "Wirt lehnt gerade das konkret angebotene Bargeld ab" 156,actor,.noRequirement .yes,.yes,.unknown,.unknown⟩
private def actionable := {claim with grounds := {noGrounds with refusals := .found (some refused)}, degreeOfFault := noKnownActor}
private def declarationExplicitlyDenied := {writing with declaration.established := .no}

theorem independently_proven_wrongful_refusal_protects_the_entire_amount_without_qualified_fault :
    (actionable.underlying (proof 300000)).established ∧
    actionable.protection.established ∧
    (actionable.remainingAfterAdvance (proof 300000)).established ∧
    (actionable.remainingAfterAdvance (proof 80000)).established false := by decide

theorem conflicting_evidence_of_the_identical_declaration_cannot_support_the_deduction :
    disputed ({waiver with declarationForm := declarationExplicitlyDenied}.writing) ∧
    disputed ({claim with waiver := {waiver with declarationForm := declarationExplicitlyDenied}}.remainingAfterAdvance (proof 80000)) ∧
    ({waiver with declarationForm := {writing with declaration.established := .unknown}}.writing).established :=
  by decide

#print axioms independently_proven_wrongful_refusal_protects_the_entire_amount_without_qualified_fault
#print axioms conflicting_evidence_of_the_identical_declaration_cannot_support_the_deduction
#print axioms a_valid_written_release_reduces_only_the_proven_excess_and_gross_negligence_preserves_the_total
#print axioms unrelated_writing_unknown_additional_causes_and_a_clause_that_waives_nothing_stay_distinct
#print axioms ruled_out_causal_fault_does_not_need_a_second_negative_review_in_the_safekeeping_case
#print axioms a_precisely_bound_form_and_effective_advance_agreement_may_precede_admission

end GermanLegalLean.Verification.IndependentInnkeeperAdvanceRelease
