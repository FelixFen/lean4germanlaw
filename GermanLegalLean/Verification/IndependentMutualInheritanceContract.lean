import GermanLegalLean.Statutes.BGB.InheritanceContractMutualAppointment

namespace GermanLegalLean.Verification.IndependentMutualInheritanceContract

open GermanLegalLean GermanLegalLean.BGB
open InheritanceContractMutualAppointment
open InheritanceContractDispositions (ReviewedContract CorrespondingReview Predecease)
open InheritanceContractFormation (Contract Party)
open JointTestamentForms (Originator)
open JointTestamentMutualAppointment (Interpretation)
open PerformanceBreach (Occurrence)

private def person (name : String) : Party :=
  ⟨name,.testator,.personally name .yes,.yes,⟨name,175,⟨some 52,.no,.no,.no,.no,.no⟩,.yes⟩,.yes,none⟩
private def first := person "Edith Holzer"
private def second := person "Edgar Holzer"
private def event (name : String) (atTime : Tick) : Occurrence := ⟨name,atTime,.yes⟩
private def deed : Contract :=
  ⟨"Erbvertrag AD-227","Nachlassakte AD-227",first,second,event "Gemeinsamer Abschluss A13" 175,1400,.yes,.yes⟩
private def agreement : ReviewedContract := .legallyAssessed deed .yes
private def named (who : Originator) : NamedHeir :=
  let owner := (agreement.party who).person
  let beneficiary := (agreement.party who.other).person
  ⟨⟨deed.id,"Einsetzung von " ++ beneficiary,who,owner,.heirAppointment,.contractual .yes,.yes⟩,
    beneficiary,.yes⟩
private def reciprocal : MutualHeirship := ⟨agreement,.spouses .yes,named .first,named .second⟩
private def remainder : RemainingEstate :=
  ⟨deed.id,"Nachfolge für beide Nachlässe H21","Stiftung Wiesenhof",.yes,.yes,.yes⟩
private def books : LaterLegacy :=
  ⟨⟨deed.id,"Bücherschrank und Inventar V73",.first,first.person,.legacy,.contractual .yes,.yes⟩,
    "Florian Holzer",.yes,.yes⟩
private def chronology : DiedInOrder :=
  ⟨.first,first.person,second.person,event "Erster Todesfall T1" 550,event "Zweiter Todesfall T2" 815,.yes⟩
private def doubts : Interpretation := .doubtAfterReview .yes
private def opened (g : Guard) : Bool := !g.established && !g.established false
private def disputed (g : Guard) : Bool := g.gaps.any (·.evidence == .disputed)
private def dated (rows : List (Branch String)) (name : String) (when : Tick) : Bool :=
  rows.any (fun f => f.id == name && f.eventAt == some when && f.supported)
private def heirTime : String := "2280-which-contract-party-died-last-is-verified-for-the-specific-succession"
private def legacyTime : String := "2280-the-last-death-date-for-legacy-accrual-is-verified"

set_option maxRecDepth 23000
set_option maxHeartbeats 59000000

theorem spouse_or_partner_and_named_reciprocity_support_the_two_statutory_alternatives_independently :
    (remainder.correspondence reciprocal).established &&
    (books.correspondence reciprocal).established &&
    (books.correspondence {reciprocal with relationship := .registeredLifePartners .yes}).established &&
    (books.correspondence {reciprocal with relationship := .engaged .yes}).established false &&
    (books.correspondence {reciprocal with first.beneficiary := "Anderer Begünstigter"}).established false &&
    ({remainder with coversBothEstates := .no}.correspondence reciprocal).established false &&
    ({books with theLegacyIsToBePerformedAfterDeathOfSurvivor := .no}.correspondence reciprocal).established false :=
  by decide +kernel

theorem the_interpretive_default_and_its_concrete_event_anchors_are_kept_separate :
    (remainder.defaultMeaning reciprocal doubts).established &&
    (books.defaultMeaning reciprocal doubts).established &&
    (books.defaultMeaning reciprocal (.settledAfterReview .yes)).established false &&
    opened (books.defaultMeaning reciprocal .unknown) &&
    dated (remainder.findings reciprocal doubts (some chronology)) heirTime 815 &&
    dated (books.findings reciprocal doubts (some chronology)) legacyTime 815 &&
    !(dated (books.findings reciprocal doubts none) legacyTime 815) &&
    disputed ({chronology with firstDeath.atTime := 150}.established reciprocal heirSource) &&
    opened ({chronology with secondDeath.atTime := 550}.established reciprocal legacySource) :=
  by decide +kernel

theorem a_concrete_final_death_finding_is_open_under_disputed_event_identity :
    let aliased := {chronology with firstDeath.name := deed.concluded.name}
    deed.concluded.atTime < aliased.firstDeath.atTime ∧
    disputed (aliased.established reciprocal legacySource) = true ∧
    dated (books.findings reciprocal doubts (some aliased)) legacyTime 815 = false :=
  by decide +kernel

theorem the_legal_timing_reference_does_not_report_that_an_invalid_legacy_accrued :
    let applied : CorrespondingReview := ⟨agreement,books.disposition,.legateePredeceases,.yes⟩
    let early : Predecease := ⟨deed.id,books.disposition.clause,books.legatee,.yes,
      event "Florian stirbt vor beiden" 500,first.person,chronology.firstDeath⟩
    let rows := books.findings reciprocal doubts (some chronology)
    (early.invalidates applied).established &&
    dated rows legacyTime 815 &&
    rows.any (fun r => r.id == legacyTime &&
      r.outcome == "Der belegte Tod der zuletzt verstorbenen Person bestimmt den in der Auslegung vorgesehenen Stichtag. Der tatsächliche Erwerb hängt von den übrigen Wirksamkeitsvoraussetzungen ab.") :=
  by decide +kernel

#print axioms spouse_or_partner_and_named_reciprocity_support_the_two_statutory_alternatives_independently
#print axioms the_interpretive_default_and_its_concrete_event_anchors_are_kept_separate
#print axioms a_concrete_final_death_finding_is_open_under_disputed_event_identity
#print axioms the_legal_timing_reference_does_not_report_that_an_invalid_legacy_accrued

end GermanLegalLean.Verification.IndependentMutualInheritanceContract
