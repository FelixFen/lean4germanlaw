import GermanLegalLean.Statutes.BGB.InnkeeperLien

namespace GermanLegalLean.Verification.IndependentInnkeeperLien

open GermanLegalLean GermanLegalLean.BGB InnkeeperLiability InnkeeperLien
open PerformanceBreach (Occurrence)
open AvoidanceGrounds (Moment)
open Deadlines (Date)
open Std.Time

set_option maxRecDepth 17000
set_option maxHeartbeats 95000000

private def unresolved (g : Guard) : Bool := !g.established && !g.established false
private def disputed (g : Guard) : Bool := unresolved g && g.gaps.any (·.evidence == Evidence.disputed)
private def day (y : Year.Offset) (m : Month.Ordinal) (d : Day.Ordinal) : Date := PlainDate.ofYearMonthDayClip y m d
private def apt (y : Year.Offset) (m : Month.Ordinal) (d : Day.Ordinal) (sec : Fin 86400 := 0) : Moment := ⟨day y m d,sec⟩
private def t (atTime : Moment) : Tick := atTime.tick?.getD 0
private def e (what : String) (atTime : Moment) : Occurrence := ⟨what,t atTime,.yes⟩
private def mark (what : String) (atTime : Moment) : DatedMark := ⟨e what atTime,.found atTime⟩
private def r : StayRef := ⟨"Beherbergungsverhältnis über mehrere Monate","Gasthof Ost","Miriam","Oskar"⟩
private def arrived := e "Tatsächliche Aufnahme im Betrieb" (apt 2025 4 23)
private def left := e "Tatsächlicher endgültiger Auszug" (apt 2026 5 31)
private def review := apt 2026 7 12 38000
private def stay : Stay := ⟨r,arrived,.found (some left),t review,.yes,.yes,.yes⟩
private def item : PropertyRef := ⟨r,"Zuordnungsfähiges bewegliches Gerät"⟩
private def held : Property := ⟨item,.ordinary,.yes⟩
private def brought : Bringing := ⟨item,e "Gerät in den Gasthof gebracht" (apt 2025 4 25),.withinInn .yes,.unknown,.unknown,.yes⟩
private def debt : SecuredClaim := ⟨r,"Individuell unbezahlter Beherbergungsbetrag",r.innkeeper,r.guest,.accommodation,.yes⟩
private def lien : Lien := ⟨stay,held,brought,debt,.yes,.general .yes⟩

theorem the_lien_requires_a_covered_outstanding_claim_and_the_guests_legally_attachable_item :
    lien.arose.established ∧
    ({lien with debt.debtor := "Anderer Schuldner"}.arose).established false ∧
    ({lien with debt.kind := .unrelated}.arose).established false ∧
    ({lien with belongedToGuestAtRelevantTime := .no}.arose).established false ∧
    ({lien with seizability := .weddingRing .yes}.arose).established false ∧
    ({lien with seizability := .weddingRing .yes}.excludedByExemption).established ∧
    ({lien with seizability := .general .yes}.excludedByExemption).established false ∧
    unresolved ({lien with seizability := .weddingRing .unknown}.excludedByExemption) ∧
    unresolved ({lien with seizability := .unknown}.arose) :=
  by decide +kernel

private def act := e "Tatsächliche Entfernung aus geschützter Räumlichkeit" (apt 2026 6 2)
private def secret : Removal :=
  ⟨item,debt.id,"Konkreter gegenstandsbezogener Entfernungsvorgang",act,.yes,.unknown,.no,.no,.no,.no⟩
private def seen := {secret with innkeeperKnewAtActualRemoval := .yes}
private def opposed := {seen with validObjectionWasActuallyMadeBeforeRemoval := .yes}
private def noSecurity : SecurityReview := .noSecurity .yes
private def atFinalDeparture := {secret with departureAction := left}

theorem actual_removal_preserves_the_lien_only_in_the_individually_governed_cases :
    (secret.preserves lien).established ∧
    (seen.extinguishes lien).established ∧
    (opposed.preserves lien).established ∧
    ({opposed with usualInTheCircumstances := .yes}.extinguishes lien).established ∧
    ({opposed with remainingItemsObviouslySuffice := .yes}.mayObject lien).established false ∧
    (secret.mayPreventWithoutCourt lien noSecurity).established ∧
    (atFinalDeparture.mayTakePossessionOnDeparture lien noSecurity .yes .unknown).established :=
  by decide +kernel

private def effectiveSecurity : Security := ⟨item,debt.id,e "Sicherheitsleistung für genau dieses Gerät" (apt 2026 5 30),
  .yes,.yes,.found 17200,.found 17200⟩
private def affectsClaimOnly : Security := {effectiveSecurity with legallyConfirmedItemValueCents := .found 17300}
private def dischargesItemOnly : Security := {effectiveSecurity with adequateForConcreteClaim := .no}
private def lateSecurity := {effectiveSecurity with provided := e "Erst nach der geprüften Entfernung wirksam gestellte Sicherheit" (apt 2026 6 5)}

theorem posting_adequate_security_and_releasing_the_single_item_have_separate_requirements :
    (affectsClaimOnly.averts lien).established ∧
    (affectsClaimOnly.releasesItem lien).established false ∧
    (dischargesItemOnly.averts lien).established false ∧
    (dischargesItemOnly.releasesItem lien).established ∧
    (secret.mayPreventWithoutCourt lien (.given effectiveSecurity .unknown)).established false ∧
    unresolved (secret.mayPreventWithoutCourt lien (.given {effectiveSecurity with ref.item := "Fremde Sache"} .unknown)) :=
  by decide +kernel

private def firstNotice := mark "Erste rechtlich maßgebliche Kenntnis der Entfernung" (apt 2026 6 10 37000)
private def window : RecoveryWindow :=
  ⟨item,secret.id,firstNotice,.yes,.unknown,.unadjusted .yes,.found none,.yes,review,.found (apt 2026 6 2)⟩
private def claimOn (whenAt : Moment) : CourtClaim :=
  ⟨item,secret.id,debt.id,r.innkeeper,"Aktenzeichen für genau diese Pfandsache",mark "Tatsächliche rechtmäßige Gerichtsgeltendmachung" whenAt,.yes,.unknown⟩
private def onLastDay := claimOn (apt 2026 7 10 80000)
private def tooLate := claimOn (apt 2026 7 11 10)
private def saved := {window with asserted := .found (some onLastDay)}
private def filedLate := {window with asserted := .found (some tooLate)}

theorem court_assertion_on_actual_last_day_preserves_where_the_confirmed_next_day_is_late :
    (window.lapsed secret lien).established ∧
    (saved.preservedByCourt secret lien).established ∧
    (saved.lapsed secret lien).established false ∧
    (filedLate.lapsed secret lien).established ∧
    (filedLate.preservedByCourt secret lien).established false ∧
    unresolved ({window with thisIsFirstLegallyRelevantKnowledgeOfThisRemoval := .unknown}.lapsed secret lien) ∧
    unresolved ({window with allClaimsWithinWindowReviewed := .no}.lapsed secret lien) :=
  by decide +kernel

private def levy : CreditorLevy :=
  ⟨item,"Dritter außerhalb des Beherbergungsverhältnisses","Konkrete Vollstreckungsakte",mark "Konkrete Drittpfändung" (apt 2026 7 11),.yes,.yes,.unknown⟩
private def oldPart : ClaimTimeSlice := ⟨debt.id,day 2025 6 1,day 2025 7 11,.yes,.yes⟩
private def newPart : ClaimTimeSlice := ⟨debt.id,day 2025 7 11,day 2025 9 1,.yes,.yes⟩
private def mixed := {oldPart with untilExclusive := day 2025 8 1}

theorem the_annual_cutoff_applies_only_to_the_annotated_period_and_different_levying_creditor :
    (levy.blocksThisEarlierPart lien oldPart).established ∧
    (levy.blocksThisEarlierPart lien newPart).established false ∧
    unresolved (levy.blocksThisEarlierPart lien mixed) ∧
    ({levy with otherCreditor := r.innkeeper}.blocksThisEarlierPart lien oldPart).established false ∧
    lien.arose.established :=
  by decide +kernel

private def requestAfterRemoval : PossessionDemand :=
  ⟨item,secret.id,debt.id,r.innkeeper,r.guest,e "Konkret nach Wegnahme erhobenes Begehren" (apt 2026 6 3),.yes,.yes,.unknown,.unknown⟩
private def requestBeforeRemoval :=
  {requestAfterRemoval with assertedAt := e "Tatsächlich vor Wegnahme erhobenes Begehren" (apt 2026 6 1)}

theorem a_possession_demand_requires_its_own_party_and_an_actual_prior_removal :
    (saved.mayDemandPossession secret lien noSecurity requestAfterRemoval).established ∧
    (saved.mayDemandPossession secret lien noSecurity requestBeforeRemoval).established false ∧
    (saved.mayDemandPossession secret lien noSecurity {requestAfterRemoval with partyDemanding := "Fremder Anspruchsteller"}).established false :=
  by decide +kernel

theorem effective_security_is_assessed_at_the_concrete_prevention_event :
    (secret.mayPreventWithoutCourt lien noSecurity).established ∧
    (secret.mayPreventWithoutCourt lien (.given lateSecurity .unknown)).established ∧
    unresolved (secret.mayPreventWithoutCourt lien (.given {effectiveSecurity with provided := act} .unknown)) ∧
    (secret.mayPreventWithoutCourt lien (.given {effectiveSecurity with provided := act} .yes)).established false ∧
    (secret.mayPreventWithoutCourt lien (.given {effectiveSecurity with provided := act} .no)).established :=
  by decide +kernel


private def soonAfterRemoval := apt 2026 6 20
private def shortAssessment := {lien with stay.asOf := t soonAfterRemoval}

private def noKnowledgeDateYet : RecoveryWindow :=
  { window with
    firstKnowledge.localTime := .unknown
    thisIsFirstLegallyRelevantKnowledgeOfThisRemoval := .unknown
    assessed := soonAfterRemoval }

private def sameTimeKnownLater : RecoveryWindow :=
  { window with
    firstKnowledge := mark "Gesonderter späterer Vorgang an gleicher Zeiteinteilung" (apt 2026 6 2)
    coexistenceAtSharedMark := .yes }

private def sameEventAlsoClaimedAsKnowledge : RecoveryWindow :=
  {sameTimeKnownLater with firstKnowledge.event := act }

theorem the_minimum_clock_and_joint_timestamp_have_different_evidentiary_conditions :
    (noKnowledgeDateYet.lapsed secret shortAssessment).established false ∧
    (noKnowledgeDateYet.mayRecover secret shortAssessment noSecurity).established ∧
    (sameTimeKnownLater.lapsed secret lien).established ∧
    disputed (sameEventAlsoClaimedAsKnowledge.lapsed secret lien) :=
  by decide +kernel

#print axioms the_minimum_clock_and_joint_timestamp_have_different_evidentiary_conditions
#print axioms the_lien_requires_a_covered_outstanding_claim_and_the_guests_legally_attachable_item
#print axioms actual_removal_preserves_the_lien_only_in_the_individually_governed_cases
#print axioms posting_adequate_security_and_releasing_the_single_item_have_separate_requirements
#print axioms court_assertion_on_actual_last_day_preserves_where_the_confirmed_next_day_is_late
#print axioms the_annual_cutoff_applies_only_to_the_annotated_period_and_different_levying_creditor
#print axioms a_possession_demand_requires_its_own_party_and_an_actual_prior_removal
#print axioms effective_security_is_assessed_at_the_concrete_prevention_event

end GermanLegalLean.Verification.IndependentInnkeeperLien
