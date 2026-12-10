import GermanLegalLean.Statutes.BGB.InheritanceUnworthinessClaims

namespace GermanLegalLean.Verification.IndependentInheritanceUnworthinessClaims

open GermanLegalLean.BGB

open InheritanceUnworthinessClaims
open InheritanceUnworthinessChallenge (Scope Standing Knowledge Period ForgivenessFile)
open PerformanceBreach (Occurrence)

set_option maxRecDepth 23000
set_option maxHeartbeats 88000000

def context : IntestateSuccession.Context :=
  ⟨"A24", "Der bezeichnete Vermächtnis- oder Pflichtteilsanspruch", "Nora", "Nachlass N16", 600, 1550, .yes, .yes, .no⟩
def ev (name : String) (time : Tick) : Occurrence := ⟨name,time,.yes⟩
def matter : InheritanceUnworthinessGrounds.Matter := ⟨context,"Lea",ev "Erbfall E39" 600⟩
def conduct : InheritanceUnworthinessGrounds.Conduct := ⟨matter.key,matter.affectedPerson,ev "Bestimmte historische Verfehlung V66" 210,.yes⟩
def wrong : InheritanceUnworthinessGrounds.Review :=
  ⟨matter,.attemptedKilling conduct ⟨context.decedent,⟨.yes,.yes⟩,.no,.yes⟩,none⟩
def burdened := "Robin"

def grant (willId clauseId objectId : String) : TestamentaryLegacyAllocation.Legacy :=
  let w : TestamentaryDesignations.Will := ⟨⟨context.id,context.description,context.asOf,.yes⟩,willId,context.decedent,.at 260⟩
  ⟨⟨⟨w,clauseId,context.estate,context.fallAt,.yes,.yes,.no,.no⟩,objectId,"Vermächtnis als ganzes",.yes⟩,.yes⟩

def obligation (l : TestamentaryLegacyAllocation.Legacy) : TestamentaryLegacyAllocation.Burden.Facts :=
  let verifiedRole : TestamentaryLegacyAllocation.Burden.RoleAt := ⟨l.scope.key,burdened,.heir,context.asOf,.yes⟩
  ⟨l,burdened,verifiedRole,.noOtherInstruction ⟨l.scope.key,"Vollständig geprüfte Beschwer dieses Vermächtnisses",.yes⟩⟩
def firstLegacy := grant "Testament T14" "Klausel L73" "Uhr aus identifiziertem Nachlassbestand"
def secondLegacy := grant "Testament T89" "Klausel L27" "Separate Forderung auf 2.500 EUR"
def legacy (l : TestamentaryLegacyAllocation.Legacy) : LegacyClaim :=
  ⟨⟨l,matter.affectedPerson,.yes⟩,obligation l,"Kennung der Forderung C81",matter.opening,.yes⟩
def principal : Claim := .legacy (legacy firstLegacy)

def compulsory : Claim :=
  let claimant : CompulsoryShareBasics.EligibleClaimant :=
    ⟨context,⟨matter.affectedPerson,{atFall := .living}⟩,.descendant 1 .yes,.no,.no,.no⟩
  let heir : CompulsoryShareBasics.LiableHeir := ⟨CompulsoryShareBasics.estateKey context,burdened,.yes⟩
  let instrument : CompulsoryShareBasics.ExclusionByDisposition := ⟨claimant.key,"Testament T44","Enterbungsklausel G12",.yes⟩
  .compulsory ⟨claimant,heir,⟨"Einzelanspruch P38","§ 2303 · Testament T44 · Enterbungsklausel G12",burdened,matter.affectedPerson⟩,
    matter.opening,.excluded instrument⟩

def review (claim : Claim := principal) : Review :=
  let scope := claim.scopeFor wrong
  let standing : Standing := ⟨scope,burdened,.directly (.differentLegalBenefit "Entfall der genau geprüften Belastung" .yes)⟩
  let known : Knowledge := ⟨scope,standing.person,ev "Kenntnis K44" 700,.yes,.unknown⟩
  let period : Period := ⟨scope,known,⟨some 700,some 1150,.yes⟩,⟨.no,.no,.no,.yes,{}⟩,⟨some 600,some 19000,.yes⟩⟩
  let declaration : Declaration := ⟨scope,standing.person,claim.creditor,ev "Erklärung EA7" 760,ev "Zugang EB48" 790,.toTheHolder .yes,.yes,.yes⟩
  let nonperformance : Refusal := ⟨scope,claim.debtor,claim.creditor,"Genau geschuldete Leistung",.outstandingInTheClaimedScope .yes,.yes⟩
  ⟨wrong,claim,standing,.noneThroughOpening scope matter.opening.name .yes,period,some declaration,some nonperformance⟩

def ready := review principal
def deadline := "2345-the-precisely-bound-declaration-observes-the-deadline"
def supported (r : Review) (id : String) : Bool := r.findings.any (fun b => b.id == id && b.supported)
def disputed (g : Guard) : Bool := g.gaps.any (·.evidence == .disputed)
def openGuard (g : Guard) : Bool := !g.established && !g.established false

theorem both_identified_claims_can_be_challenged_by_their_authorized_declaration :
    let protectedShare := review compulsory
    let wrongRecipient := {ready with declaration := ready.declaration.map (fun (declaration : Declaration) => {declaration with recipient := "Eine fremde Person"})}
    let noOwnership := {ready with claim := .legacy {legacy firstLegacy with legallyAccruedToTheNamedLegatee := .unknown}}
    ready.exercised.established && protectedShare.exercised.established &&
    wrongRecipient.exercised.established false && openGuard noOwnership.exercised := by
  decide +kernel

theorem the_2083_plea_survives_2082_for_the_outstanding_but_not_the_discharged_exact_performance :
    let bare := review compulsory
    let late := {bare with declaration := bare.declaration.map (fun (d : Declaration) => {d with receipt.atTime := 1190})}
    let paid := {late with refusal := late.refusal.map (fun (p : Refusal) => {p with duty := .fulfilled (ev "Vollzahlung F62" 1070) .yes})}
    let foreign := {late with refusal := late.refusal.map (fun (p : Refusal) => {p with debtor := "Fremder Schuldner"})}
    let pardoned : ForgivenessFile := .recorded ⟨bare.scope,context.decedent,matter.affectedPerson,ev "Verzeihung P78" 414,.yes⟩
    late.exercised.established false && late.mayRefuse.established && bare.mayRefuse.established &&
    paid.mayRefuse.established false && foreign.mayRefuse.established false &&
    ({late with forgiveness := pardoned}.mayRefuse).established false := by
  decide +kernel

theorem a_different_burdened_testamentary_clauses_aktenbeleg_is_rejected :
    let misbound := {legacy firstLegacy with bearer := obligation secondLegacy}
    let mixed := {ready with claim := .legacy misbound}
    (ready.claim.bound matter).established && mixed.exercised.established false && mixed.mayRefuse.established false := by
  decide +kernel

theorem two_positive_times_for_the_same_conduct_and_declaration_id_are_disputed :
    let r := {ready with declaration := ready.declaration.map (fun (d : Declaration) => {d with act.name := conduct.occurrence.name})}
    !r.exercised.established && disputed r.exercised := by
  decide +kernel

theorem a_second_fully_identified_legacy_cannot_reuse_the_first_declaration_and_refusal_even_with_the_same_label :
    let r := {ready with claim := .legacy (legacy secondLegacy)}
    (legacy firstLegacy).benefit.key != (legacy secondLegacy).benefit.key && ready.claim.id == r.claim.id &&
    r.exercised.established false && r.mayRefuse.established false := by
  decide +kernel

theorem dates_alone_do_not_make_a_reports_deadline_finding_for_a_definitely_unauthorized_declarant :
    let r := {ready with standing.benefit := .directly .noLegalBenefit}
    r.avoidable.established false && r.exercised.established false && !supported r deadline := by
  decide +kernel

#print axioms both_identified_claims_can_be_challenged_by_their_authorized_declaration
#print axioms the_2083_plea_survives_2082_for_the_outstanding_but_not_the_discharged_exact_performance
#print axioms a_different_burdened_testamentary_clauses_aktenbeleg_is_rejected
#print axioms two_positive_times_for_the_same_conduct_and_declaration_id_are_disputed
#print axioms a_second_fully_identified_legacy_cannot_reuse_the_first_declaration_and_refusal_even_with_the_same_label
#print axioms dates_alone_do_not_make_a_reports_deadline_finding_for_a_definitely_unauthorized_declarant

end GermanLegalLean.Verification.IndependentInheritanceUnworthinessClaims
