import GermanLegalLean.Statutes.BGB.CompulsoryShareHeirSubstitutionBurden
import GermanLegalLean.Statutes.BGB.CompulsoryShareLegacyDisclaimerBurden

namespace GermanLegalLean.IndependentInternalCompulsoryShare

open GermanLegalLean GermanLegalLean.BGB
open CompulsoryShareBasics (EligibleClaimant LiableHeir ExclusionByDisposition estateKey)
open CompulsoryShareTestamentaryBurden (Account Appraisal Load)
open CompulsoryShareElections (Legatee ElectionFile)
open TestamentaryLegacyAllocation (Scope)
open TestamentaryLegacyElection (ElectiveGift Choice Declaration)
open PerformanceBreach (Occurrence)
open Std.Internal (Rat mkRat)

def occurred (id : String) (time : Tick) : Occurrence := ⟨id,time,.yes⟩
def openGuard (g : Guard) : Bool := !g.established && !g.established false
def disputed (g : Guard) : Bool := g.gaps.any (·.evidence == .disputed)

def first := "Ausgeschlossene Pflichtteilsberechtigte V201"
def increases := "Im Anteil begünstigte Miterbin V202"
def second := "Andere Miterbin V203"
def third := "Weiterer gesetzlicher Miterbe V204"
def absentFromRoster := "Fremde Person V205"

def probate : IntestateSuccession.Context :=
  ⟨"Innenausgleichsakte N206","Getrennte Lasten und Vermächtniswahl","Erblasser T207","Nachlass T207",180,610,.yes,.yes,.no⟩
def opening := occurred "Tatsächlich eröffneter erster Erbfall X208" 180

def living (who : String) : IntestateSuccession.Person := ⟨who,{atFall := .living}⟩
def claimant : EligibleClaimant := ⟨probate,living first,.descendant 1 .yes,.no,.no,.no⟩
def liable (who : String := increases) : LiableHeir := ⟨estateKey probate,who,.yes⟩
def excluded : ExclusionByDisposition :=
  ⟨claimant.key,"Aktuelle Urkunde des konkreten Erblassers W209","Erbausschluss vor gesetzlichem Auffangweg W210",.yes⟩
def root : CompulsoryShareClaimSuccession.Entitlement := .excluded excluded
def right : CompulsoryShareClaimSuccession.Claim :=
  ⟨claimant,liable,⟨"Individuelle Zahlungsforderung Z211",root.origin.getD "",increases,first⟩,opening,root⟩

def measured : Account := ⟨claimant.key.estate,"Schlüssig bezifferter interner Wertbestand U212",350,"EUR"⟩
def value (position holder : String) (amount : Rat) : Appraisal := ⟨measured,position,holder,amount,.yes⟩
def load (amount : Rat := 40000) : Load := ⟨right,measured,value right.identity.id first amount,.yes,.fromOrdinaryCompulsoryEntitlement⟩

def completeFamily (paths : List String) : IntestateSuccession.Facts :=
  ⟨{probate with intestacyApplies := .yes},{
    people := [living first,living increases,living second,living third]
    legalRelationshipsReviewed := .yes
    descendants := ⟨paths.map (fun x => .line x .yes .yes []), .yes⟩
    parents := {noEligibleSecondOrder := .yes} },none,.yes,[],[]⟩

def former := completeFamily [first,increases,second,third]
def resulting := completeFamily [increases,second,third]
def statutory : CompulsoryShareHeirSubstitutionBurden.StatutoryEntry :=
  ⟨former,resulting,value "Vergleichswert der gesetzlich betrachteten Teilungsmasse" increases 600000,.yes⟩
def asStatutory : CompulsoryShareHeirSubstitutionBurden.Review :=
  ⟨load,liable,liable second,.statutory statutory,.noRelevantAcceptedLegacy .yes,.yes⟩

def gift (clause benefit : String) (asOf : Tick := 610) : Scope :=
  ⟨⟨⟨⟨probate.id,"Klar bezeichnete Erklärung im Nachlass",asOf,.yes⟩,excluded.instrument,
     probate.decedent,.at 91⟩,clause,probate.estate,180,.yes,.yes,.unknown,.unknown⟩,
   benefit,"Das ganze konkret bezeichnete Vermächtnis",.yes⟩

def bestowed := gift "Vermächtnisklausel D215" "Geldzuwendung an V201"
def elective : ElectiveGift := ⟨⟨bestowed,.yes⟩,first,.yes⟩
def legatee : Legatee := ⟨claimant,elective,.ordinary excluded⟩

def bearer (atTime : Tick) : TestamentaryLegacyAllocation.Burden.Facts :=
  let dated := {bestowed with gift.will.review.asOf := atTime}
  ⟨⟨dated,.yes⟩,increases,⟨dated.key,increases,.heir,atTime,.yes⟩,
   .noOtherInstruction ⟨dated.key,"Keine anderweitige Beschwer im genau bezeichneten Umfang",.yes⟩⟩

def declaration (choice : Choice) (id : String) (seenAt : Tick) : Declaration := {
  key := elective.key
  id
  actor := first
  to := increases
  choice
  extent := .whole
  authority := .original .yes
  uttered := .at (seenAt - 7)
  received := .at seenAt
  legalReceiptOfThisDeclaration := .yes
  condition := .no
  term := .no
  otherLegallyRelevantRequirements := .yes
  bearerAtReceipt := some (bearer seenAt) }

def acceptedEvent (seenAt : Tick := 271) : TestamentaryLegacyElection.Facts :=
  ⟨elective,declaration .acceptance "Annahme A216" seenAt,none,none,none⟩

def declinedEvent (seenAt : Tick := 246) : TestamentaryLegacyElection.Facts :=
  ⟨elective,declaration .renunciation "Ausschlagung A217" seenAt,
    some ⟨elective.key,"Ausschlagung A217",seenAt,[],.yes⟩,none,none⟩

def accepted : ElectionFile := {actualAcceptance := some (acceptedEvent)}
def declined : ElectionFile := {actualRenunciation := some (declinedEvent)}

def legacyWith (f : ElectionFile := accepted) : CompulsoryShareHeirSubstitutionBurden.LegacyState :=
  .accepted legatee f (value bestowed.subject first 35000)
def withLegacy : CompulsoryShareHeirSubstitutionBurden.Review := {asStatutory with furtherLegacy := legacyWith}

def willSubstitute : CompulsoryShareHeirSubstitutionBurden.TestamentaryEntry :=
  let appointment := {bestowed.gift with clause := "Rechtlich zugeschriebener Erbteil W218"}
  ⟨appointment,increases,"Übertragener Erbanteil W219",value "Übertragener Erbanteil W219" increases 32000,.yes,.yes⟩
def byWill : CompulsoryShareHeirSubstitutionBurden.Review := {asStatutory with entry := .byWill willSubstitute}

def formerBurden : CompulsoryShareLegacyDisclaimerBurden.Advantage :=
  ⟨elective.key,increases,"Konkrete Entlastung von ausgeschlagener Geldzuwendung U220",
    value "Konkrete Entlastung von ausgeschlagener Geldzuwendung U220" increases 12000,
    .releasedObligation (bearer 610) .yes⟩

def allocatedAfterDisclaimer : CompulsoryShareLegacyDisclaimerBurden.Review :=
  ⟨load,legatee,declined,.heir liable,.heir (liable second),formerBurden,.yes⟩

set_option maxRecDepth 46000
set_option maxHeartbeats 120000000

theorem the_delta_of_statutory_positions_and_an_actual_other_heir_are_distinguished :
    statutory.shift (load) increases = some (mkRat 1 4,mkRat 1 12) ∧
    statutory.advantage (load) increases = some (mkRat 50000 1) ∧
    (asStatutory.total.map (·.maximumAggregate)) = some (mkRat 40000 1) ∧
    ({asStatutory with otherCoheir := liable}.total).isNone ∧
    ({asStatutory with entry := .statutory {statutory with actualStatutorySuccession := former}}.total).isNone := by decide +kernel

theorem an_accepted_legacy_and_a_cash_claim_share_the_cap_and_a_future_receipt_is_not_present :
    withLegacy.acceptedLegacy.established ∧
    (withLegacy.total.map (·.cashWeight)) = some (mkRat 40000 1) ∧
    (withLegacy.total.map (·.legacyWeight)) = some (mkRat 35000 1) ∧
    (withLegacy.total.map (·.maximumAggregate)) = some (mkRat 50000 1) ∧
    let future := {withLegacy with furtherLegacy := legacyWith {actualAcceptance := some (acceptedEvent 430)}}
    future.acceptedLegacy.established false ∧ future.total.isNone := by decide +kernel

theorem unresolved_testamentary_allocation_uses_the_exact_share_and_open_or_contrary_evidence_does_not_activate_it :
    (byWill.total.map (·.maximumAggregate)) = some (mkRat 32000 1) ∧
    ({byWill with entry := .byWill {willSubstitute with position.estate := "Fremder Nachlass N221"}}.total).isNone ∧
    ({byWill with entry := .byWill {willSubstitute with legallyUndecidedWhetherThisHeirBearsTheBurden := .unknown}}.total).isNone ∧
    ({byWill with noOtherOperativeInternalAllocation := .no}.total).isNone := by decide +kernel

theorem a_contradictory_election_file_cannot_add_the_legacy_to_the_internal_burden :
    let both : ElectionFile := {accepted with actualRenunciation := some (declinedEvent)}
    let contradictory := {withLegacy with furtherLegacy := legacyWith both}
    (both.accepted legatee).established ∧
    (both.actualDisclaimer legatee).established ∧
    disputed (both.disclaimed legatee) ∧
    !contradictory.acceptedLegacy.established ∧ disputed contradictory.acceptedLegacy ∧ contradictory.total.isNone := by decide +kernel

theorem the_confirmed_actual_roster_blocks_an_unlisted_counterparty_in_the_inner_relation :
    let unlisted := {asStatutory with otherCoheir := liable absentFromRoster}
    let actualRoster := resulting.shares.getD []
    !actualRoster.isEmpty ∧ !(actualRoster.any (·.person == absentFromRoster)) ∧
    !(unlisted.hasBurden CompulsoryShareHeirSubstitutionBurden.cashSource).established ∧ unlisted.total.isNone := by decide +kernel

theorem the_same_effective_disclaimer_causes_only_the_specifically_proved_increase :
    allocatedAfterDisclaimer.disclaimerByAssessment.established ∧
    allocatedAfterDisclaimer.internallyOwed = some (mkRat 12000 1) ∧
    ({allocatedAfterDisclaimer with advantage.assessedIncrease.value := 47000}.internallyOwed) = some (mkRat 40000 1) ∧
    ({allocatedAfterDisclaimer with advantage.formerGift.original := "Fremde Bedachte"}.internallyOwed).isNone ∧
    ({allocatedAfterDisclaimer with advantage.assessedIncrease.account.currency := "CHF"}.internallyOwed).isNone ∧
    ({allocatedAfterDisclaimer with election := {actualRenunciation := some (declinedEvent 440)}}.internallyOwed).isNone ∧
    openGuard ({allocatedAfterDisclaimer with advantage.cause := .unknown}.positiveBurden) := by decide +kernel

theorem the_disclaiming_person_can_be_another_legatee_only_in_a_distinct_operative_legacy :
    let inconsistent := {allocatedAfterDisclaimer with otherParty := .legatee elective.legacy first .yes}
    let another := gift "Gesondertes Vermächtnis U231" "Eigenständiger Leistungsgegenstand"
    let consistent := {allocatedAfterDisclaimer with otherParty := .legatee ⟨another,.yes⟩ first .yes}
    inconsistent.disclaimerByAssessment.established ∧
    (inconsistent.otherParty.qualified (load)).established ∧
    !inconsistent.positiveBurden.established ∧ disputed inconsistent.positiveBurden ∧ inconsistent.internallyOwed.isNone ∧
    consistent.positiveBurden.established ∧ consistent.internallyOwed = some (mkRat 12000 1) := by decide +kernel

#print axioms the_delta_of_statutory_positions_and_an_actual_other_heir_are_distinguished
#print axioms an_accepted_legacy_and_a_cash_claim_share_the_cap_and_a_future_receipt_is_not_present
#print axioms unresolved_testamentary_allocation_uses_the_exact_share_and_open_or_contrary_evidence_does_not_activate_it
#print axioms a_contradictory_election_file_cannot_add_the_legacy_to_the_internal_burden
#print axioms the_confirmed_actual_roster_blocks_an_unlisted_counterparty_in_the_inner_relation
#print axioms the_same_effective_disclaimer_causes_only_the_specifically_proved_increase
#print axioms the_disclaiming_person_can_be_another_legatee_only_in_a_distinct_operative_legacy

end GermanLegalLean.IndependentInternalCompulsoryShare
