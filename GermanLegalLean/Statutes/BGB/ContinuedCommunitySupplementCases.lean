import GermanLegalLean.Statutes.BGB.ContinuedCommunitySupplement
import GermanLegalLean.Statutes.BGB.ContinuedCommunitySettlementCases
import GermanLegalLean.Statutes.BGB.ContinuedCommunityDistributionCases

namespace GermanLegalLean.BGB.ContinuedCommunitySupplementCases

open FamilySupport ContinuedCommunitySuccession ContinuedCommunitySettlement ContinuedCommunityDistribution
open ContinuedCommunitySupplement
open ContinuedCommunitySettlementCases (survivor child interest oldPool retained pointAt)
open ContinuedCommunityDistributionCases (exact)
open CompulsoryShareGiftSupplement.Examples (day)
open Std.Internal (mkRat)

private def endDate : LegalDate := ⟨.known 520,day 2026 8 1,.yes⟩
private def share : PoolShareAtEnd := ⟨child,oldPool.continuedPool,520,mkRat 1 4,exact 20000,.yes⟩
def supplement : SupplementContext := ⟨retained,pointAt 560,endDate,interest,share⟩
private def atOriginalDeath : SupplementContext := {supplement with ending.act := .known 410}
private def openCalendar : SupplementContext := {supplement with ending.calendarMatchesLegallyRelevantEvent := .unknown}
private def notEligible : SupplementContext := {supplement with beneficiary.heldThisShareAtTime := .no}

private def third := "Beschenkte N8"
def transfer : SupplementGift := {
  id := "Schenkung G2"
  pool := oldPool.continuedPool
  donor := survivor
  recipient := .otherPerson third
  performance := ⟨.known 490,day 2025 6 1,.yes⟩
  legallyACompletedGiftAttributedToThisPool := .yes
  attributionFraction := 1
  attributableFractionLegallyConfirmed := .yes
  fulfilledMoralDuty := .no
  observedRequiredDecency := .no
  clock := .ordinary .yes
  valuation := .otherThing (exact 50000) (exact 60000) .yes}
private def laterLower : SupplementGift := {transfer with valuation := .otherThing (exact 60000) (exact 50000) .yes}
private def compassion : SupplementGift := {transfer with fulfilledMoralDuty := .yes}
private def reasonablyDecent : SupplementGift := {transfer with observedRequiredDecency := .yes}
private def outOfPeriod : SupplementGift := {transfer with
  performance := ⟨.known 440,day 2010 6 1,.yes⟩
  valuation := .unknown}
private def unknownClock : SupplementGift := {transfer with clock := .ordinary .unknown}
private def originalSpouse := oldPool.review.death.whoDied
private def spouseGift : SupplementGift := {outOfPeriod with
  donor := originalSpouse
  recipient := .otherPerson survivor
  performance := ⟨.known 380,day 2010 6 1,.yes⟩
  valuation := .consumable (exact 50000)
  clock := .marriageDissolved ⟨"Frühere Ehe D7",originalSpouse,survivor,.yes⟩
    ⟨.known 410,day 2024 9 1,.yes⟩ .yes}
private def oldMarriageBeforeGift : GiftClock :=
  .marriageDissolved ⟨"Frühere Ehe D7",originalSpouse,survivor,.yes⟩ ⟨.known 370,day 2009 9 1,.yes⟩ .yes
private def marriageDocumentationDisagrees : GiftClock :=
  .marriageDissolved ⟨"Frühere Ehe D7",originalSpouse,survivor,.yes⟩ ⟨.known 530,day 2024 9 1,.yes⟩ .yes
private def spouseGiftConflict : SupplementGift := {spouseGift with clock := marriageDocumentationDisagrees}
private def earlierMarriage : SupplementGift := {spouseGift with clock := oldMarriageBeforeGift}

def core : SupplementLedger := ⟨supplement,[transfer],.yes,exact 10000,.yes⟩
private def retainedMore : SupplementLedger := {core with beneficiaryActuallyRetainedFromTheMass := exact 12000}
private def sameInventoryWithUnknownCalendar : SupplementLedger := {core with context := openCalendar}
private def fullEligibilityNotProved : SupplementLedger := {core with context := notEligible}
private def ownOrdinary : SupplementGift := {transfer with
  id := "Eigene Schenkung A9"
  recipient := .beneficiary child (.onlySupplement .yes)
  performance := ⟨.known 510,day 2026 5 1,.yes⟩
  valuation := .consumable (exact 1200)}
private def ownCombined : SupplementGift :=
  {ownOrdinary with recipient := .beneficiary child (.appliedToTotal (exact 1500) .yes)}
private def ownsThroughPredecessor : SupplementGift := {ownOrdinary with
  recipient := .attributedToBeneficiary "Beschenkter Weggefallener J9" .yes (.onlySupplement .yes)}
private def explainsBothCredits : SupplementLedger := {core with positions := [transfer,ownCombined]}
private def ordinaryOwnGiftLedger : SupplementLedger := {core with positions := [transfer,ownOrdinary]}
private def attributedOwnGiftLedger : SupplementLedger := {core with positions := [transfer,ownsThroughPredecessor]}

private def principal : ProtectedPayer := ⟨"Akte V86","Anteilsberechtigte andere Person T4",oldPool.continuedPool,child,560,
  .yes,.yes,exact 8000,exact 11000,.yes⟩
private def principalHasEnough : ProtectedPayer := {principal with resourcesForThisObligation := exact 15000}
private def noApplicableProtection : ProtectedPayer := {principal with ownCompulsoryProtectionIsLegallyApplicable := .no}
private def noParty : ProtectedPayer := {principal with legallySubjectToContributionBeforeOwnDefence := .no}
private def actualPayment : PaymentInPlaceOfReturn := ⟨transfer.id,third,child,.known 550,exact 2300,.unknown,.yes⟩
private def nephew : DoneeRecoveryFacts :=
  ⟨transfer.id,third,.noPayerObligationInThatAmount principal.liabilityRecord principal.person (exact 2625) .yes,
    exact 2300,exact 2000,.yes,.yes,some actualPayment,.unknown⟩
private def unrelatedPrimary : DoneeRecoveryFacts := {nephew with access := .noPayerObligationInThatAmount "Andere Akte" principal.person (exact 2625) .yes}
private def lateRecipientsOpen : DoneeRecoveryFacts := {nephew with priorityOfAllLaterRecipientsIsLegallyResolved := .unknown}
private def soleProcedure : DoneeRecoveryFacts := {nephew with access := .soleCorrespondingSuccessor (exact 5625) .yes}
private def smallerPayment : PaymentInPlaceOfReturn := {actualPayment with amount := exact 2000}
private def notPaid : DoneeRecoveryFacts := {nephew with payment := none}
private def tooLittlePaid : DoneeRecoveryFacts := {nephew with payment := some smallerPayment}

private def remainsDue : DoneeRecoveryFacts := {notPaid with independentlyStillOwesThisReturnAtReview := .yes}

private def openGuard (a : Guard) : Bool := !a.established && !a.established false
private def bguard (entries : List (Branch String)) (id : String) : Guard :=
  (entries.find? (fun entry => entry.id == id)).map (·.guard) |>.getD .bottom

set_option maxRecDepth 60000
set_option maxHeartbeats 250000000

theorem founding_event_and_beneficiary_share_differ_from_the_actual_first_inheritance :
    supplement.opening.established ∧ supplement.eligible.established ∧ supplement.quota.established ∧
    supplement.compulsoryValue.established ∧ supplement.halfValue = 10000 ∧
    atOriginalDeath.opening.established false ∧ notEligible.eligible.established false ∧
    openCalendar.opening.established ∧ sameInventoryWithUnknownCalendar.calculate = none :=
  by decide

theorem weighting_possibly_uses_marriage_later_than_gift_but_bound_to_legal_times :
    transfer.weight supplement = some (mkRat 9 10) ∧ transfer.addition supplement = some 45000 ∧
    laterLower.addition supplement = some 45000 ∧ outOfPeriod.addition supplement = some 0 ∧
    spouseGift.addition supplement = some 45000 ∧ compassion.addition supplement = some 0 ∧
    reasonablyDecent.addition supplement = some 0 ∧
    unknownClock.addition supplement = none ∧ openGuard (spouseGiftConflict.clockChecked supplement) ∧
    spouseGiftConflict.addition supplement = none ∧ openGuard (earlierMarriage.clockChecked supplement) :=
  by decide

theorem own_credit_and_retained_excess_change_only_the_correspondingly_computed_remainder :
    core.calculate.map (·.supplementStillDemandable) = some 5625 ∧
    retainedMore.calculate.map (·.supplementStillDemandable) = some 3625 ∧
    ordinaryOwnGiftLedger.calculate.map (·.supplementStillDemandable) = some 4575 ∧
    explainsBothCredits.calculate.map (·.supplementStillDemandable) = some 4275 ∧
    attributedOwnGiftLedger.calculate.map (·.supplementStillDemandable) = some 4575 ∧
    fullEligibilityNotProved.calculate = none :=
  by decide

theorem preserved_primary_minimum_and_specific_unpaid_parallel_claims_do_not_double_count :
    core.recoverableFromPayer principal = some 3000 ∧
    core.recoverableFromPayer noApplicableProtection = some 5625 ∧
    core.doneeRecoverable principal nephew = some 2000 ∧
    openGuard (nephew.access.secondaryPriority core principalHasEnough) ∧
    core.doneeRecoverable principalHasEnough nephew = none ∧
    core.doneeRecoverable principal unrelatedPrimary = none ∧ core.doneeRecoverable principal lateRecipientsOpen = none ∧
    core.doneeRecoverable noParty soleProcedure = some 2000 ∧ core.doneeRecoverable principal soleProcedure = none ∧
    (bguard (core.secondaryRules principal nephew) "beschenkter-kann-durch-zahlung-herausgabe-abwenden").established ∧
    (core.optionToPayInstead principal notPaid).established ∧ openGuard (core.paymentAvertedReturn principal notPaid) ∧
    (core.optionToPayInstead principal tooLittlePaid).established ∧
    (bguard (core.secondaryRules principal tooLittlePaid) "beschenkter-kann-durch-zahlung-herausgabe-abwenden").established false ∧
    (core.currentReturnObligation principal nephew).established false ∧
    openGuard (core.currentReturnObligation principal notPaid) ∧
    (core.currentReturnObligation principal remainsDue).established :=
  by decide

private def demo (id story : String) (branches : List (Branch String)) : PackageCase :=
  ⟨"FGPE-" ++ id,story,branches,some supplement.point.atTime,[],[]⟩

def cases : List PackageCase := [
  demo "BEENDIGUNG-UND-KONKRETER-ANTEIL" "Die fortgesetzte Gütergemeinschaft endet an Marke 520. Der anteilsberechtigten Person steht zu diesem Zeitpunkt ein Viertel im Wert von 20.000 Cent zu."
    supplement.rules,
  demo "ANSPRUCHSRELEVANTES-ENDE-NICHT-ERSTER-TOD" "Der ursprüngliche Todesfall lag an Marke 410. Er ist nicht der Ersatzstichtag der Ergänzungsrechnung."
    atOriginalDeath.rules,
  demo "FREMDSCHENKUNG-ANTEIL-MIT-ZEITABSCHMELZUNG" "Die Zuwendung an eine dritte Person liegt im zweiten Jahr vor dem wirklichen Ende. Von 50.000 Cent werden neun Zehntel berücksichtigt und die Ergänzung aus dem Anteil der konkret Berechtigten ermittelt."
    [transfer.rule supplement,core.rule,retainedMore.rule],
  demo "ALTE-SCHENKUNG-AN-EHEGATTEN-MIT-SPAETERER-AUFLOESUNG" "Der für die Schenkung maßgebliche Ehegatte erhielt die Leistung bereits 2010. Die zugeordnete Ehe wurde erst 2024 aufgelöst."
    [spouseGift.rule supplement,outOfPeriod.rule supplement],
  demo "EHEAUFLOESUNG-DATIERUNG-WIDERSPRICHT-AKTEN" "Aktmarken und die behaupteten Kalendertage der Auflösung passen nicht in den festgestellten Zeitablauf."
    [spouseGiftConflict.rule supplement,earlierMarriage.rule supplement],
  demo "SITTLICHE-PFLICHT-UND-FEHLENDE-CHRONOLOGIE" "Die entsprechend qualifizierte Schenkung aus sittlicher Pflicht bleibt außer Ansatz. Bei einer ganz anderen Schenkung ist der maßgebliche Abschmelzungsbeginn nicht geklärt."
    [compassion.rule supplement,reasonablyDecent.rule supplement,unknownClock.rule supplement,sameInventoryWithUnknownCalendar.rule],
  demo "MIT-EIGENEM-GESCHENK-ODER-BESTIMMTER-ANRECHNUNG" "Der frühere persönliche Empfang wird in unterschiedlichen rechtlichen Konstellationen nur auf die Ergänzung oder auf den Gesamtbetrag angerechnet."
    [ordinaryOwnGiftLedger.rule,explainsBothCredits.rule,attributedOwnGiftLedger.rule],
  demo "PRIMAERE-MINDESTBETEILIGUNG-UND-NACHRANG" "Nach Schutz der eigenen Mindestbeteiligung schuldet die vorrangige Stelle von 5.625 Cent noch 3.000 Cent. Gegenüber der konkret bezeichneten Beschenkten bleiben bis zu 2.000 Cent bestimmbarer Bereicherung."
    (core.secondaryRules principal nephew),
  demo "BEFUGNIS-UNABHAENGIG-VON-TATSAECHLICHER-ZAHLUNG" "Die Beschenkte hat in einer Variante noch nicht gezahlt. In der anderen hat sie 2.000 Cent gezahlt. Der nachrangig noch vollständig fehlende Betrag beträgt 2.300 Cent."
    (core.secondaryRules principal notPaid ++ core.secondaryRules principal tooLittlePaid ++ core.secondaryRules principal remainsDue),
  demo "POSITIVE-PRIMAERPFLICHT-WIDERSPRICHT-AUSFALL" "Die Primärakte ergibt vollständige rechtliche Deckung der Ergänzung. Eine zweite dazu zugeordnete Feststellung behauptet dennoch einen offenen Teil gegen die Beschenkte."
    (core.secondaryRules principalHasEnough nephew),
  demo "ANDERE-PRIMAERAKTE-ODER-NACHRANG-OFFEN" "In einer Variante bezieht sich der Ausfall auf eine andere Primärakte. In der zweiten Variante ist der Vorrang der später beschenkten Personen noch offen."
    (core.secondaryRules principal unrelatedPrimary ++ core.secondaryRules principal lateRecipientsOpen)]

def package : Package :=
  ⟨"continued-community-supplement","Entsprechende Pflichtteilsergänzung am Ende der fortgesetzten Gütergemeinschaft (§ 1505 BGB)",cases⟩

end GermanLegalLean.BGB.ContinuedCommunitySupplementCases
