import GermanLegalLean.Statutes.BGB.InheritanceContractChallenge
import GermanLegalLean.Statutes.BGB.AvoidanceGrounds

namespace GermanLegalLean.Verification.IndependentInheritanceChallenge
open GermanLegalLean GermanLegalLean.BGB
open InheritanceContractChallenge
open InheritanceContractFormation (CapacityAt Contract Party)
open InheritanceAcceptance (Observed)
open PerformanceBreach (Occurrence)
open AvoidanceGrounds (Moment)
open Std.Time

def date (year : Year.Offset) (month : Month.Ordinal) (day : Day.Ordinal) : PlainDate :=
  PlainDate.ofYearMonthDayClip year month day
def moment (day : PlainDate) : Moment := ⟨day, 39600⟩
def ticks (day : PlainDate) : Tick := (moment day).tick?.getD 0

def adult : PersonFacts := ⟨some 54,.no,.no,.no,.no,.no⟩
def incapable : PersonFacts := ⟨some 54,.yes,.yes,.no,.no,.no⟩
def testator := "Person E im Erbvertrag EC41"
def counterparty := "Zweite Vertragspartei V"
def beneficiary := "Drittbegünstigte P"
def probate := "Nachlassgericht Nord"
def careCourt := "Betreuungsgericht Nord"
def caretaker := "Bestellter Betreuer B"
def concluded := ticks (date 2024 8 20)

def occurrence (name : String) (stamp : Tick) : Occurrence := ⟨name,stamp,.yes⟩

def party (person : String) : Party :=
  ⟨person,.testator,.personally person .yes,.yes,⟨person,concluded,adult,.yes⟩,.yes,none⟩

def file (issued received assessment : Tick) : Attempt :=
  let agreement : Contract := ⟨"Erbvertrag EC41","Amtliche Akte K",party testator,party counterparty,
    occurrence "Urschrift EC41" concluded,assessment,.yes,.yes⟩
  let disposition : InheritanceContractDispositions.Disposition :=
    ⟨agreement.id,"Einzelklausel Z3",.first,testator,.legacy,.contractual .yes,.yes⟩
  { matter := ⟨.legallyAssessed agreement .yes,disposition,"Vermächtnis für P","Inhaltsirrtum X4",.yes⟩
    id := "Anfechtung X128"
    issued := occurrence "Beurkundete persönliche Abgabe Anfechtung X128" issued
    receipt := occurrence "Zugang Anfechtung X128" received
    actor := .personal testator .yes
    capacityOfTestator := ⟨testator,issued,adult,.yes⟩
    testatorAliveAtReceipt := .yes
    specificallyChallengesThisPart := .yes
    recipient := .contractingParty counterparty .yes
    legalReceiptOfThisDeclaration := .yes
    benefit := .thirdParty beneficiary .yes
    otherLife := .alive counterparty received .yes
    notarization := {jointNotarialRecording := .yes,judicialSettlement := .no}
    formRecordForThisDeclaration := .yes }

def accessDate := date 2028 4 18
def assessmentDate := date 2028 6 19
def baseline : Attempt := file (ticks accessDate - 180) (ticks accessDate) (ticks assessmentDate)
def error : Ground := .error ⟨.content,.yes,.yes,.yes⟩
def noErrorCausality : Ground := .error ⟨.content,.yes,.yes,.no⟩
def wrongfulThreat : Ground := .threat ⟨"Konkrete widerrechtliche Drohung D31",.yes,.yes,.yes⟩
def noWrongfulness : Ground := .threat ⟨"Konkrete ansonsten einschlägige Drohung D31",.yes,.no,.yes⟩
def opened (g : Guard) : Bool := !g.established && !g.established false
def disputed (g : Guard) : Bool := g.gaps.any (·.evidence == .disputed)

def reachedProbate (a : Attempt) : Attempt :=
  {a with
    recipient := .probateCourt probate .yes
    otherLife := .died counterparty (occurrence "Tod der zweiten Vertragspartei" (a.issued.atTime - 108000))}

def hearingNotice (a : Attempt) : CourtNotice :=
  ⟨a.issued.name,probate,beneficiary,occurrence "Ausgehende Nachricht für die konkret Bedachte" (a.receipt.atTime + 3600),.yes⟩

def missedHeir : Omission :=
  ⟨"Nach Vertragsabschluss geborenes Kind K24",baseline.receipt.atTime,.yes,.yes,.yes,.no,
    Observed.at (ticks (date 2025 4 25)),Observed.absent,.no,.no⟩

def confirmation : Confirmation :=
  let act := occurrence "Eigene formfreie Bestätigung der Klausel" (ticks (date 2028 4 14))
  ⟨baseline.matter,testator,act,.yes,⟨testator,act.atTime,adult,.yes⟩,.yes,.yes⟩

set_option maxRecDepth 18000
set_option maxHeartbeats 46000000

theorem lawful_material_grounds_proper_actor_and_notarial_instrument_are_separate :
    (baseline.challengeRequirementsApartFromPeriod error).established &&
    (baseline.challengeRequirementsApartFromPeriod wrongfulThreat).established &&
    (baseline.challengeRequirementsApartFromPeriod noErrorCausality).established false &&
    (baseline.challengeRequirementsApartFromPeriod noWrongfulness).established false &&
    (({baseline with actor := .otherRepresentative "Dritter mit Vollmacht"} : Attempt)
      |>.personalDeclaration).established false &&
    (({baseline with formRecordForThisDeclaration := .no} : Attempt)
      |>.challengeRequirementsApartFromPeriod error).established false &&
    opened (({baseline with formRecordForThisDeclaration := .unknown} : Attempt)
      |>.challengeRequirementsApartFromPeriod error) :=
  by decide +kernel

theorem correct_court_access_is_distinct_from_the_later_notification :
    let a := reachedProbate baseline
    let n := hearingNotice a
    let wrongCourt := {a with recipient := .probateCourt careCourt .no}
    let privateReceipt := {a with recipient := .contractingParty counterparty .yes}
    a.specialRecipientRequired.established && a.receivedByCourt.established &&
    (a.challengeRequirementsApartFromPeriod error).established &&
    a.noticeOwed.established && (n.delivered a).established &&
    ({n with beneficiary := "Andere Vermächtnisnehmerin"}.delivered a).established false &&
    ({n with notified.atTime := a.receipt.atTime - 10}.delivered a).established false &&
    (wrongCourt.challengeRequirementsApartFromPeriod error).established false &&
    (privateReceipt.challengeRequirementsApartFromPeriod error).established false &&
    opened ({a with recipient := .probateCourt probate .unknown}.challengeRequirementsApartFromPeriod error) :=
  by decide +kernel

theorem omission_requires_the_same_person_at_the_challenge_time :
    ((.omission missedHeir : Ground).material baseline.matter baseline.receipt.atTime).established &&
    ((.omission {missedHeir with legallyPresentAtChallenge := .no} : Ground)
      |>.material baseline.matter baseline.receipt.atTime).established false &&
    ((.omission {missedHeir with currentAt := baseline.receipt.atTime - 3600} : Ground)
      |>.material baseline.matter baseline.receipt.atTime).established false &&
    opened ((.omission {missedHeir with legallyPresentAtChallenge := .unknown} : Ground)
      |>.material baseline.matter baseline.receipt.atTime) &&
    ((.omission {missedHeir with wouldMakeSameDispositionIfAware := .yes} : Ground)
      |>.material baseline.matter baseline.receipt.atTime).established false :=
  by decide +kernel

theorem confirmation_requires_own_act_regarding_the_actually_avoidable_disposition :
    confirmation.permitted.established &&
    ({confirmation with person := caretaker, capacity.person := caretaker}.permitted).established false &&
    ({confirmation with performedPersonally := .no}.permitted).established false &&
    opened {confirmation with legallyVoidableByThisTestatorBeforeAct := .unknown}.permitted :=
  by decide +kernel

theorem death_after_personal_issue_keeps_receipt_separate_from_assessed_continued_effect :
    let a := {baseline with testatorAliveAtReceipt := .no}
    let died : TestatorDeathAfterIssue :=
      ⟨testator,occurrence "Tod des Anfechtenden nach Abgabe" (a.issued.atTime + 80),.unknown⟩
    let reviewed := {a with deathBeforeAccessReview := some died}
    let confirmedDeath := {died with continuedEffectOfThisExactDeclarationLegallyAssessed := .yes}
    let prematureDeath := {confirmedDeath with death.atTime := a.issued.atTime - 1}
    let confirmed := {a with deathBeforeAccessReview := some confirmedDeath}
    let premature := {a with deathBeforeAccessReview := some prematureDeath}
    a.legallyReceived.established && a.personalDeclaration.established &&
    opened (a.challengeRequirementsApartFromPeriod error) &&
    reviewed.legallyReceived.established &&
    opened (reviewed.challengeRequirementsApartFromPeriod error) &&
    (confirmed.challengeRequirementsApartFromPeriod error).established &&
    disputed (premature.challengeRequirementsApartFromPeriod error) :=
  by decide +kernel

theorem the_other_partys_death_cannot_share_the_id_of_personal_issue_or_receipt :
    let a := reachedProbate baseline
    let aliasedDeath := occurrence a.issued.name (a.issued.atTime - 108000)
    let aliasedReceipt := occurrence a.receipt.name (a.issued.atTime - 108000)
    let wrong := {a with otherLife := .died counterparty aliasedDeath}
    let wrongReceipt := {a with otherLife := .died counterparty aliasedReceipt}
    disputed wrong.specialRecipientRequired && disputed wrongReceipt.specialRecipientRequired &&
    opened (wrong.challengeRequirementsApartFromPeriod error) :=
  by decide +kernel

theorem proven_death_blocks_direct_receipt_and_a_matched_other_addressee_stays_available :
    let a := reachedProbate baseline
    let ordinary := {a with benefit := .other .yes,recipient := .contractingParty counterparty .yes}
    let successor := {ordinary with recipient := .separatelyAdjudicated "Gesondert ermittelte Rechtsnachfolge E" .yes}
    let sameDeceased := {ordinary with recipient := .separatelyAdjudicated counterparty .yes}
    ordinary.specialRecipientRequired.established false &&
    disputed ordinary.adequateRecipient &&
    opened (ordinary.challengeRequirementsApartFromPeriod error) &&
    successor.adequateRecipient.established &&
    (successor.challengeRequirementsApartFromPeriod error).established &&
    sameDeceased.adequateRecipient.established false :=
  by decide +kernel

theorem a_documented_death_after_receipt_supports_the_earlier_life_without_a_second_legal_record :
    let a := {baseline with testatorAliveAtReceipt := .unknown}
    let died : TestatorDeathAfterIssue :=
      ⟨testator,occurrence "Erst nach Zugang eingetretener Tod" (a.receipt.atTime + 3600),.unknown⟩
    let reviewed := {a with deathBeforeAccessReview := some died}
    reviewed.legallyReceived.established && reviewed.personalDeclaration.established &&
    reviewed.effectInLightOfDeath.established &&
    (reviewed.challengeRequirementsApartFromPeriod error).established :=
  by decide +kernel

theorem two_certified_deaths_under_one_id_stay_disputed_without_erasing_actual_receipt :
    let a := reachedProbate baseline
    let commonId := "Doppelt verwendete Todesereigniskennung K9"
    let preceding := occurrence commonId (a.issued.atTime - 108000)
    let later := occurrence commonId (a.issued.atTime + 80)
    let successive : Attempt := { a with
      testatorAliveAtReceipt := .no
      otherLife := .died counterparty preceding
      deathBeforeAccessReview := some ⟨testator,later,.yes⟩ }
    preceding.atTime < later.atTime ∧
    successive.legallyReceived.established ∧
    disputed (successive.challengeRequirementsApartFromPeriod error) ∧
    opened (successive.challengeRequirementsApartFromPeriod error) :=
  by decide +kernel

theorem historical_view_cannot_treat_an_unobserved_later_death_as_negative_access_evidence :
    let a := {baseline with testatorAliveAtReceipt := .unknown}
    let future : TestatorDeathAfterIssue :=
      ⟨testator,occurrence "Aus späterer Zeit überlieferte Todesurkunde" (a.matter.asOf + 1),.unknown⟩
    let reviewRecordedEvent := {a with deathBeforeAccessReview := some future}
    opened (a.challengeRequirementsApartFromPeriod error) &&
    reviewRecordedEvent.legallyReceived.established &&
    opened reviewRecordedEvent.effectInLightOfDeath &&
    opened (reviewRecordedEvent.challengeRequirementsApartFromPeriod error) :=
  by decide +kernel

#print axioms historical_view_cannot_treat_an_unobserved_later_death_as_negative_access_evidence
#print axioms proven_death_blocks_direct_receipt_and_a_matched_other_addressee_stays_available
#print axioms a_documented_death_after_receipt_supports_the_earlier_life_without_a_second_legal_record
#print axioms two_certified_deaths_under_one_id_stay_disputed_without_erasing_actual_receipt
#print axioms lawful_material_grounds_proper_actor_and_notarial_instrument_are_separate
#print axioms correct_court_access_is_distinct_from_the_later_notification
#print axioms omission_requires_the_same_person_at_the_challenge_time
#print axioms confirmation_requires_own_act_regarding_the_actually_avoidable_disposition
#print axioms death_after_personal_issue_keeps_receipt_separate_from_assessed_continued_effect
#print axioms the_other_partys_death_cannot_share_the_id_of_personal_issue_or_receipt

end GermanLegalLean.Verification.IndependentInheritanceChallenge
