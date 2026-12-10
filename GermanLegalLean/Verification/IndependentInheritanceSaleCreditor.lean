import GermanLegalLean.Statutes.BGB.InheritanceSaleCreditorProtection
import GermanLegalLean.Verification.IndependentInheritanceSaleInternalAccounts

namespace GermanLegalLean.Verification.IndependentInheritanceSaleCreditor

open GermanLegalLean GermanLegalLean.BGB
open InheritanceSaleCreditorProtection
open InheritanceSaleInternalAccounts (DebtKey)
open GermanLegalLean.Verification.IndependentInheritanceSale (agreement assessed estate event)
open GermanLegalLean.Verification.IndependentInheritanceSaleInternalAccounts (creditor normal moneyAmount)

set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

def claim : CreditorClaim := ⟨normal.ledger,creditor,900,.yes⟩

def internalAssumedBySeller : InheritanceSaleInternalAccounts.InteriorDebt :=
  {normal with agreed := .expresslySeller "Verkäufer trägt die genau bezeichnete interne Last" .yes}

def legacyClause : PrivateClause := ⟨claim.account.key,"Nur zwischen den Parteien beabsichtigter Außenausschluss",.exclusion,.yes⟩

def protection : CreditorProtection := ⟨claim,some ⟨claim.account.key,900,.yes⟩,some internalAssumedBySeller,some legacyClause⟩

def beforeSale : CreditorProtection := {protection with claim.measuredAt := 280}
def withForeignCreditor : CreditorProtection := {protection with claim.claimant := "Anderer Gläubiger"}

theorem exact_open_balance_survives_internally_assumed_seller_duty_and_private_clause :
    (protection.buyerLiable assessed).established = true ∧
    (protection.sellerAlsoLiable assessed).established = true ∧
    (protection.externalDespiteInternal assessed).established = true ∧
    (protection.clauseAgainstCreditorIsIneffective assessed).established = true ∧
    (moneyAmount (claim.outstanding assessed buyersDebtSource)) = some 70000 ∧
    (beforeSale.buyerLiable assessed).established false = true ∧
    (withForeignCreditor.buyerLiable assessed).established false = true := by decide +kernel

def unrestrictedAt (t : Tick) (id : String := "Ablauf der konkret bezeichneten Inventarfrist") : ExtentReview :=
  ⟨claim,.unrestricted claim.account.key "Rechtlich bestimmter Eintritt gemäß § 1994" (event id t) .yes,none,none⟩

def limited : BuyerLimitation := ⟨claim.account.key,900,"Wirksam begrenzte Erwerberhaftung nach vollständiger Prüfung",.yes⟩

def soldClaim : PurchasedClaim := ⟨agreement.key,"Ari","Kaufanspruch A auf Herausgabe","bezeichneter Anspruchsausschnitt",.yes⟩

def provenLimited : ExtentReview := ⟨claim,.notUnrestrictedAfterReview claim.account.key .yes,some limited,some soldClaim⟩

def bothAtOnce : ExtentReview := {(unrestrictedAt 218) with ownLimitation := some limited,purchaseClaim := some soldClaim}

theorem unrestricted_heir_liability_requires_a_coherent_fall_and_a_distinct_purchase_event :
    estate.fallAt = 100 ∧ ((unrestrictedAt 218).unrestrictedFromSeller assessed).established = true ∧
    ((unrestrictedAt 88).unrestrictedFromSeller assessed).established = false ∧
    ((unrestrictedAt 88).unrestrictedFromSeller assessed).gaps.any (·.evidence == .disputed) = true ∧
    ((unrestrictedAt 225 agreement.agreedAt.name).unrestrictedFromSeller assessed).established = false ∧
    ((unrestrictedAt 225 agreement.agreedAt.name).unrestrictedFromSeller assessed).gaps.any (·.evidence == .disputed) = true ∧
    ((unrestrictedAt 450).unrestrictedFromSeller assessed).established = false := by decide +kernel

theorem exact_limitation_and_the_scope_of_the_apparent_contradiction_are_separate :
    (provenLimited.estateLimited assessed).established = true ∧
    (provenLimited.purchaseClaimAsEstateAsset assessed).established = true ∧
    (bothAtOnce.estateLimited assessed).gaps.any (·.evidence == .disputed) = true ∧
    (bothAtOnce.estateLimited assessed).established = false ∧
    (bothAtOnce.unrestrictedFromSeller assessed).established = false ∧
    (bothAtOnce.unrestrictedFromSeller assessed).gaps.any (·.evidence == .disputed) = true ∧
    (bothAtOnce.purchaseClaimAsEstateAsset assessed).established = false := by decide +kernel

def inventoryContext : EstateInterimAdministration.Estate := ⟨estate.id,"Probates Verfahren zu genau diesem Nachlass",
  estate.decedent,estate.estate,estate.fallAt,estate.asOf,.yes,.yes⟩
def inventoryMatter (heir : String) (share : String) : EstateInventory.Matter :=
  ⟨inventoryContext,⟨heir,.yes⟩,⟨"Nachlassgericht Nord",.yes⟩,share,.heir,.yes⟩

def ledgerInventory (share : String) : EstateInventory.Inventory.Book := ⟨"Inventar I",estate.estate,share,estate.fallAt,
  [⟨claim.account.key.claimId,.liability,.yes,.no,.no,.no⟩],.yes,.yes⟩

def shellInventory : InventoryEffect := ⟨claim.account.key,.seller,"Sam",inventoryMatter "Sam" "Anteilsumfang des Käufers",
  ledgerInventory "Anteilsumfang des Käufers",event "Inventar wirksam erstellt" 212,
  ⟨agreement.key,"Inventar I","Anteilsumfang des Käufers",.yes⟩,.yes,.no⟩

def thirdHeirInventory : InventoryEffect := {
  shellInventory with
  scope := inventoryMatter "Berta" "Gänzlich fremder Anteil"
  book := ledgerInventory "Gänzlich fremder Anteil" }

def noScopeProof : InventoryEffect := {shellInventory with coverage.thatSpecificInventoriedShareCorrespondsToTheTransactionScope := .unknown}

def duplicateInventory : InventoryEffect := {shellInventory with completed := event agreement.agreedAt.name 212}

def unrestrictedTarget : InventoryEffect := {shellInventory with liabilityOfOtherSideUnrestrictedForThisAccount := .yes}

theorem inventory_effect_needs_the_identical_preparer_share_and_a_separate_event :
    (shellInventory.mayBenefitTheOtherSide assessed claim).established = true ∧
    (unrestrictedTarget.mayBenefitTheOtherSide assessed claim).established false = true ∧
    (thirdHeirInventory.mayBenefitTheOtherSide assessed claim).established false = true ∧
    (noScopeProof.mayBenefitTheOtherSide assessed claim).established = false ∧
    (noScopeProof.mayBenefitTheOtherSide assessed claim).established false = false ∧
    (duplicateInventory.mayBenefitTheOtherSide assessed claim).established = false ∧
    (duplicateInventory.mayBenefitTheOtherSide assessed claim).gaps.any (·.evidence == .disputed) = true := by decide +kernel

def noticeScope : NotificationScope := ⟨agreement.key,"Nachlassgericht Nord",.yes⟩

def buyerNotice : Notice := ⟨agreement.key,.buyer,"Ari",noticeScope.probateCourt,"Ari",agreement.deed,
  event "Käuferanzeige gerichtlich eingegangen" 318,.yes,.yes⟩

def sellerNotice : Notice := ⟨agreement.key,.seller,"Sam",noticeScope.probateCourt,"Ari",agreement.deed,
  event "Verkäuferanzeige gerichtlich eingegangen" 307,.yes,.yes⟩

def review : NotificationReview := ⟨noticeScope,claim,none,some buyerNotice⟩

def inspection : Inspection := ⟨noticeScope,buyerNotice,"Bea",event "Einsichtsersuchen der Bea" 325,.yes⟩

def noEntry : Notice := {buyerNotice with delivery.established := .unknown}

def duplicateNotice : NotificationReview := {review with sellerNotice := some {sellerNotice with
  delivery := event buyerNotice.delivery.name 307}}

def promptTiming (v : NotificationReview) : Option Tick :=
  ((v.findings assessed).find? (·.id == "2384-prompt-effective-performance-of-the-notification-duty")).bind (·.eventAt)

theorem notice_substitution_and_inspection_require_actual_matching_filing :
    (review.substituted assessed).established = true ∧
    (review.promptPerformance assessed).established = true ∧
    ({review with buyerNotice := some noEntry}.substituted assessed).established = false ∧
    (inspection.permits assessed).established = true ∧
    ({inspection with lodged := noEntry}.permits assessed).established = false := by decide +kernel

theorem notice_report_records_the_supported_receipt_and_preserves_a_disputed_alias :
    buyerNotice.delivery.atTime = 318 ∧ promptTiming review = some 318 ∧
    promptTiming {review with sellerNotice := some sellerNotice} = some 307 ∧
    promptTiming {review with sellerNotice := some {sellerNotice with filedWithoutCulpableDelay := .no}} = some 318 ∧
    promptTiming {review with sellerNotice := some {sellerNotice with receivedAsAnEffectiveNotification := .no}} = some 318 ∧
    (duplicateNotice.substituted assessed).established = false ∧
    (duplicateNotice.promptPerformance assessed).gaps.any (·.evidence == .disputed) = true ∧
    promptTiming duplicateNotice = none := by decide +kernel

#print axioms exact_open_balance_survives_internally_assumed_seller_duty_and_private_clause
#print axioms unrestricted_heir_liability_requires_a_coherent_fall_and_a_distinct_purchase_event
#print axioms exact_limitation_and_the_scope_of_the_apparent_contradiction_are_separate
#print axioms inventory_effect_needs_the_identical_preparer_share_and_a_separate_event
#print axioms notice_substitution_and_inspection_require_actual_matching_filing
#print axioms notice_report_records_the_supported_receipt_and_preserves_a_disputed_alias

end GermanLegalLean.Verification.IndependentInheritanceSaleCreditor
