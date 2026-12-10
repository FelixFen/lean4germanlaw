import GermanLegalLean.Statutes.BGB.TestamentaryLegacyShips

open GermanLegalLean
open GermanLegalLean.BGB
open GermanLegalLean.BGB.TestamentaryLegacyShips
open TestamentaryLegacyAllocation (Legacy Scope)
open TestamentaryLegacyObjectExtent (Interpretation Issue Reading)
open TestamentaryLegacyObjectExtent.MortgageSatisfaction (AmountKey Outstanding RecoveryFile)
open MortgageEstablishmentAndScope (Money)
open Std.Internal (Rat mkRat)

namespace GermanLegalLean.Verification.IndependentTestamentaryLegacyShips

open GermanLegalLean.BGB

def openingTick : Tick := 175
def acquisitionTick : Tick := 400
def checkTick : Tick := 900
def testator : String := "Marlene Kopp"
def heir : String := "Tess Kopp"
def legatee : String := "Ivo Alte"
def creditor : String := "Hafenbank"
def involvedDebt : String := "Nachlassschuld MH77"

def shipA : CraftKey := ⟨"Gll-Nordufer-7", "AG Bremerhaven", "BSR 9062", .inland⟩
def shipB : CraftKey := ⟨"Gll-Suedpier-8", "AG Bremerhaven", "BSR 9063", .inland⟩
def unfinishedA : CraftKey := ⟨"Gll-Nordufer-7", "AG Bremerhaven", "SBR 119", .construction⟩
def receiverForeignEntry : CraftKey := ⟨"Gll-Nordufer-7", "Rechtbank Rotterdam", "NL 8801 B", .outsideScope⟩

def ca (units : Nat) : Money := ⟨units, "EUR"⟩

def giftOf (craft : CraftKey) : Legacy :=
  { scope :=
      { gift :=
          { will :=
              { review := ⟨"INDEPENDENT-2168A-ALTE", "Eigenes Schiffsvermächtnis und Kreditlast", checkTick, .yes⟩
                id := "Urkunde M18"
                testator := testator
                executed := ⟨some 121, .yes⟩ }
            clause := "Zuwendung III §2"
            estate := "Nachlass M.K."
            deathAt := openingTick
            deathEstablished := .yes
            clauseIdentified := .yes }
        benefit := craft.craft
        extent := "Ganze registrierte Position"
        sameBenefitAndExtent := .yes }
    testamentaryBenefitInScope := .yes }

def registered (craft : CraftKey) : RegistrationAt := ⟨craft, openingTick, .yes⟩

def secured (craft : CraftKey) (mortgage := "Hypothek A-66") (securedBy := creditor)
    (debtor := testator) : SecurityKey :=
  ⟨craft, mortgage, involvedDebt, securedBy, debtor⟩

def opening (craft := shipA) : Opening :=
  ⟨giftOf craft, registered craft, ⟨secured craft, openingTick, .yes, .yes⟩, .yes⟩

def reading (o : Opening) (issue : Issue) (target : String) (conclusion : Interpretation) : Reading :=
  ⟨o.scope.key, issue, target, checkTick, conclusion, .yes⟩

def ownOpening : Opening :=
  { opening with security := ⟨secured shipA "Selbsterworbene Hypothek A-41" testator "Jens Dietz",
    openingTick, .yes, .yes⟩ }

def own : OwnHypothec :=
  ⟨ownOpening, .yes, reading ownOpening .testatorLandCharge ownOpening.link.mortgage .sameOutcome⟩

def ownUnresolved : OwnHypothec :=
  { own with reading := { own.reading with result := .statutoryDoubt } }

def ownExpresslyOutside : OwnHypothec :=
  { own with reading := { own.reading with result := .differentOutcome } }

def unrelatedRight : OwnHypothec :=
  { own with opening := { own.opening with security := { own.opening.security with
      key := { own.opening.security.key with craft := shipB } } } }

def title (craft := shipA) : Title :=
  { security := secured craft
    recipient := legatee
    effect := ⟨"Eigentumsübergang I.A.", acquisitionTick, .yes⟩
    agreement := ⟨"Dingliche Einigung A-9062", 392, .yes⟩
    legallyEffectiveAgreementForThisTransfer := .yes
    fulfilsLegacy := .yes
    entry := some ⟨craft, legatee, ⟨"Eintragung A-9062", acquisitionTick, .yes⟩, .yes⟩ }

def premise (craft := shipA) : Premises :=
  let o := opening craft
  { opening := o
    heir := heir
    legatee := legatee
    heirRole := ⟨o.scope.key, heir, .heir, acquisitionTick, .yes⟩
    legateeRole := ⟨o.scope.key, legatee, .legatee, acquisitionTick, .yes⟩
    form := .ordinary .yes
    basis := .owedByTestator .yes
    reading := reading o .satisfyMortgage o.link.mortgage .statutoryDoubt
    title := some (title craft) }

def acquisition (p : Premises) : AmountKey :=
  ⟨p.opening.link, (title p.opening.craft).effect.id, acquisitionTick⟩

def debt (p : Premises) (amount : Nat) : Outstanding := ⟨acquisition p, ca amount, .yes⟩

def valuation (p : Premises) (craft : CraftKey) (atRight : String) (gross : Nat)
    (seniorDeduction : Option Nat := none) : Valuation :=
  let k : ValueKey := ⟨acquisition p, craft, atRight⟩
  let senior : List Ranking := match seniorDeduction with
    | some n => [⟨k, s!"Vorrang {craft.entry}", .senior, .yes, some (ca n), .yes⟩]
    | none => []
  let junior : Ranking := ⟨k, s!"Nachrang {craft.entry}", .sameOrJunior, .yes, some (ca 15), .yes⟩
  ⟨k, ca gross, .yes, senior ++ [junior], .yes⟩

def completeSingle (craft := shipA) : Review :=
  let p := premise craft
  { premises := p
    outstanding := some (debt p 100)
    securityAtAcquisition := some ⟨p.opening.security.key, acquisitionTick, .yes, .yes⟩
    individualValuation := some (valuation p craft p.opening.link.mortgage 90 (some 30))
    recovery := .noneAfterReview (acquisition p) checkTick .yes
    collateral := .single (acquisition p) .yes }

def noEntry : Review :=
  { completeSingle with premises := { premise with title := some { title with entry := none } } }

def entryOnLaterFinishedShip : Review :=
  { completeSingle unfinishedA with
    premises := { premise unfinishedA with title := some { title unfinishedA with entry := (title shipA).entry } } }

def earlyValuation : Review :=
  let r := completeSingle
  { r with individualValuation := r.individualValuation.map fun v =>
      { v with key := { v.key with acquisition := { v.key.acquisition with atTime := openingTick } } } }

def incompatibleEvent : Review :=
  { completeSingle with premises := { premise with title := some { title with
      agreement := ⟨(title).effect.id, 392, .yes⟩ } } }

def maximallySecured : Review :=
  { completeSingle with premises := { premise with form := .maximum .yes } }

def thirdPartyCollection (amount : Option Money) (known : Evidence) : Review :=
  let r := completeSingle
  let p := r.premises
  let party := "Verein Rettungsboot Weser"
  let x : RecoveryFile := ⟨acquisition p, heir, party, checkTick, .yes, amount, known⟩
  { r with
    recovery := .obligated x
    recoveryReading := some (reading p.opening .thirdRecovery party .statutoryDoubt) }

def withMismatchedRecovery (r : Review) : Review :=
  { r with recovery := match r.recovery with
      | .obligated recovered =>
        .obligated { recovered with key := { recovered.key with link := { recovered.key.link with debt := "Fremdschuld X55" } } }
      | other => other }

def jointMember (craft : CraftKey) (identifiedMortgage : String) (gross : Nat)
    (deduction : Option Nat := none) : GroupMember :=
  { registrationAtOpening := registered craft
    groupHypothecPosition := identifiedMortgage
    value := valuation premise craft identifiedMortgage gross deduction
    partOfSameEstate := .yes
    securesThisDebtInSameGroupAtOpeningAndTransfer := .yes }

def aMember : GroupMember := jointMember shipA (opening).link.mortgage 90 (some 30)
def bMember : GroupMember := jointMember shipB "Hypothek-B-66" 40

def group (members : List GroupMember := [aMember, bMember]) : Group :=
  ⟨"Gesamtschiffshypothek G66", acquisition premise, members, .yes,
    reading opening .groupShare "Gesamtschiffshypothek G66" .statutoryDoubt⟩

def jointReview (g : Group := group) : Review :=
  { completeSingle with outstanding := some (debt premise 80), collateral := .joint g }

def afterIrrelevantMortgageOnB : Group :=
  let distinctSecurity := "Unabhängige nicht zur G66 gehörende Hypothek B12"
  group [aMember, { bMember with value := valuation premise shipB distinctSecurity 40 (some 20) }]

def otherValueStillUnconfirmed : Group :=
  group [aMember, { bMember with value := { bMember.value with valueAssessedAtAcquisition := .unknown } }]

def separateConflictingValue : Review :=
  { jointReview with individualValuation := some (valuation premise shipA (opening).link.mortgage 100 (some 30)) }

def withIrrelevantLaterRole : Review :=
  let p := premise
  { completeSingle with premises := { p with legateeRole := { p.legateeRole with time := checkTick } } }

def sea : CraftKey := ⟨"Nordseeschiff Südcap", "AG Bremerhaven", "SSR 89", .sea⟩

def seaByAgreement : Review :=
  let t := title sea
  let checkedTitle : Title := { t with agreement := t.effect, entry := none }
  { completeSingle sea with premises := { premise sea with title := some checkedTitle } }

def branchGuard (r : Review) (name : String) : Option Guard :=
  (r.findings.find? (·.id == name)).map (·.guard)

def supported (r : Review) (name : String) : Bool :=
  (branchGuard r name).any (·.established)

theorem testators_ship_hypothec_depends_on_circumstances_and_its_own_record :
    own.included.established = true ∧ ownExpresslyOutside.excluded.established = true ∧
      ownUnresolved.included.established = false ∧ ownUnresolved.excluded.established = false ∧
      unrelatedRight.included.established = false := by decide +kernel

theorem valuation_uses_effective_title_and_deducts_only_senior_burden :
    (completeSingle).amount = some (mkRat 60 1) ∧ earlyValuation.amount = none ∧ noEntry.amount = none ∧
      (completeSingle).premises.acquired.established = true := by decide +kernel

theorem register_for_unfinished_craft_is_distinct_from_registered_completed_ship :
    (completeSingle unfinishedA).amount = some (mkRat 60 1) ∧
      entryOnLaterFinishedShip.amount = none ∧
      (completeSingle receiverForeignEntry).amount = none := by decide +kernel

theorem third_party_payment_limits_only_the_exact_recognised_debt :
    (thirdPartyCollection (some (ca 100)) .yes).amount = some (mkRat 0 1) ∧
      (thirdPartyCollection (some (ca 80)) .yes).amount = some (mkRat 20 1) ∧
      (thirdPartyCollection none .unknown).amount = none ∧
      (withMismatchedRecovery (thirdPartyCollection (some (ca 80)) .yes)).amount = none := by decide +kernel

theorem maximum_concrete_hypothec_excludes_the_amount_while_ordinary_hypothec_does_not :
    maximallySecured.amount = none ∧
      supported maximallySecured "2168a-ship-hypothec-maximum-excluded" = true ∧
      supported completeSingle "2168a-ship-hypothec-maximum-excluded" = false := by decide +kernel

theorem date_alias_between_initial_agreement_and_later_transfer_is_disputed :
    incompatibleEvent.amount = none ∧
      incompatibleEvent.premises.acquired.gaps.any (·.evidence == .disputed) = true := by decide +kernel

theorem common_ship_mortgage_uses_sixty_percent_of_the_identified_debt :
    (jointReview).amount = some (mkRat 48 1) ∧
      (jointReview { group with members := [aMember] }).amount = none ∧
      (jointReview { group with allCollateralPositionsAreListed := .unknown }).amount = none ∧
      (jointReview otherValueStillUnconfirmed).amount = none := by decide +kernel

theorem rank_calculation_for_other_craft_rejects_a_distinct_mortgage :
    (jointReview afterIrrelevantMortgageOnB).amount = none ∧
      supported (jointReview afterIrrelevantMortgageOnB) "2168a-shared-hypothec-uses-proportional-limit" = false
      := by decide +kernel

theorem a_separately_established_own_net_value_survives_unknown_other_craft_value :
    aMember.value.net = 60 ∧ (aMember.value.review premise (debt premise 80) shipA (opening).link.mortgage).established = true ∧
      supported (jointReview otherValueStillUnconfirmed) "2168a-value-after-senior-burdens" = true ∧
      supported (jointReview otherValueStillUnconfirmed) "2168a-actual-title-determines-value-time" = true := by decide +kernel

theorem independently_confirmed_conflicting_value_blocks_the_concrete_amount :
    separateConflictingValue.amount = none ∧
      ((branchGuard separateConflictingValue "2168a-value-after-senior-burdens").any
        (fun g => g.gaps.any (·.evidence == .disputed))) = true := by decide +kernel

theorem legal_role_checked_at_later_evaluation_does_not_prove_it_at_the_transfer :
    withIrrelevantLaterRole.amount = none ∧ (completeSingle).amount = some (mkRat 60 1) := by decide +kernel

theorem registered_sea_vessel_does_not_need_the_inland_title_entry_event :
    seaByAgreement.amount = some (mkRat 60 1) := by decide +kernel

#print axioms independently_confirmed_conflicting_value_blocks_the_concrete_amount
#print axioms legal_role_checked_at_later_evaluation_does_not_prove_it_at_the_transfer
#print axioms registered_sea_vessel_does_not_need_the_inland_title_entry_event
#print axioms testators_ship_hypothec_depends_on_circumstances_and_its_own_record
#print axioms valuation_uses_effective_title_and_deducts_only_senior_burden
#print axioms register_for_unfinished_craft_is_distinct_from_registered_completed_ship
#print axioms third_party_payment_limits_only_the_exact_recognised_debt
#print axioms maximum_concrete_hypothec_excludes_the_amount_while_ordinary_hypothec_does_not
#print axioms date_alias_between_initial_agreement_and_later_transfer_is_disputed
#print axioms common_ship_mortgage_uses_sixty_percent_of_the_identified_debt
#print axioms rank_calculation_for_other_craft_rejects_a_distinct_mortgage
#print axioms a_separately_established_own_net_value_survives_unknown_other_craft_value

end GermanLegalLean.Verification.IndependentTestamentaryLegacyShips
