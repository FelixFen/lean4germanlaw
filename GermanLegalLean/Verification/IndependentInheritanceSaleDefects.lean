import GermanLegalLean.Statutes.BGB.InheritanceSaleDelivery
import GermanLegalLean.Verification.IndependentInheritanceSale

namespace GermanLegalLean.Verification.IndependentInheritanceSaleDefects

open GermanLegalLean GermanLegalLean.BGB
open InheritanceSaleAgreement InheritanceSaleDelivery
open GermanLegalLean.Verification.IndependentInheritanceSale (agreement assessed estate event)

set_option maxRecDepth 4096
set_option maxHeartbeats 1400000

def claim : AssetKey := ⟨agreement.key,"Noras Forderung VN gegen Sam","bezeichnete Forderung im Innenverhältnis"⟩
def picture : AssetKey := ⟨agreement.key,"Ausdrücklich vom Kauf ausgenommener Familienfotoband","konkreter Fotoband"⟩

def enumeratedBurden : LegalDefect := ⟨agreement.key,"gedeckter betroffener Teil des Nachlasses",300,
  .coveredBurden .compulsoryShareBurden "Nachgewiesene Pflichtteilslast P" .yes⟩

def foreignBurden : LegalDefect := {enumeratedBurden with contract := {agreement.key with deed := "Fremder Kauf"}}
def otherLegalDefect : LegalDefect := {enumeratedBurden with kind := .otherRight "Anderer Rechtsmangel an Einzelgegenstand"}

def quality : QualityKey := ⟨picture,"Tatsächlich eingerissene historische Aufnahmen",300⟩
def allegedQuality : QualityDefect := ⟨quality,.yes,some ⟨quality,"Sam",.no,.yes⟩,.yes⟩
def qualityBranch (d : QualityDefect) (source : String) (supported : Bool) : Bool :=
  (d.findings assessed).any fun b => b.sources.contains source && b.guard.established supported

def ordinaryRejection : QualityDefect := {allegedQuality with exception := some ⟨quality,"Sam",.no,.no⟩}
def fraudInstead : QualityDefect := {allegedQuality with exception := some ⟨quality,"Sam",.yes,.unknown⟩}
def otherGuarantee : QualityDefect := {allegedQuality with exception := some ⟨{quality with fault := "Andere Garantiebedingung"},"Sam",.no,.yes⟩}

theorem scoped_defect_classes_and_the_independent_exception_routes :
    (enumeratedBurden.ground assessed).established = true ∧
    (foreignBurden.ground assessed).established false = true ∧
    (otherLegalDefect.ground assessed).established false = true ∧
    (ordinaryRejection.noOrdinaryLiability assessed).established = true ∧
    qualityBranch fraudInstead fraudSource true = true ∧ qualityBranch otherGuarantee guaranteeSource true = false :=
  by decide +kernel

def explicitlyOutsideQuality : Delivery := ⟨picture,.tangible,.existingEstateItem .yes,300,.yes,.no⟩

theorem specifically_guaranteed_quality_requires_the_same_asset_to_be_included_in_the_sale :
    explicitlyOutsideQuality.parcel.asset = allegedQuality.review.affected.asset ∧
    (explicitlyOutsideQuality.constructedScope assessed).established false = true ∧
    qualityBranch allegedQuality guaranteeSource true = true ∧
    qualityBranch {allegedQuality with includedInTheSaleAfterConsideringSection2373 := .no} guaranteeSource false = true ∧
    qualityBranch {allegedQuality with includedInTheSaleAfterConsideringSection2373 := .unknown} guaranteeSource true = false := by decide +kernel

def merger (a : Agreement := agreement) : MergedRelation := ⟨a.key,"Darlehensschuld VN",claim.asset,"Nora","Sam",
  event "Bezeichnete Vereinigung bei Noras Erbfall" 100,.rightAndDebt,.yes,.yes⟩

def otherCause : MergedRelation := {merger with kind := .otherCause}
def noNeed : MergedRelation := {merger with separatelyNecessaryToRestoreBetweenTheseParties := .no}

theorem actual_debt_merger_needs_a_separate_basis_for_restoration :
    (merger.revivesBetweenTheParties assessed).established = true ∧
    (merger.restoration assessed).established = true ∧
    (otherCause.revivesBetweenTheParties assessed).established false = true ∧
    (noNeed.revivesBetweenTheParties assessed).established = true ∧
    (noNeed.restoration assessed).established false = true := by decide +kernel

def sameEstateIntestate : IntestateSuccession.Context := {estate with intestacyApplies := .yes}

def inheritance : IntestateSuccession.Facts := {
  context := sameEstateIntestate
  family := {
    people := [⟨"Berta",{atFall := .living}⟩]
    legalRelationshipsReviewed := .yes
    descendants := ⟨[.line "Berta" .yes .yes []],.yes⟩ }
  spouseHistoryClosed := .yes }

def noTitle : Agreement := {
  agreement with
  estate := sameEstateIntestate
  title := .inheritedIntestate inheritance }

def lackOfTitleDefect : LegalDefect := ⟨noTitle.key,"Gesamtumfang",300,.sellersLackOfInheritanceTitle⟩

theorem established_foreign_sole_heir_makes_the_asserted_seller_merger_disputed :
    (inheritance.shares.map (List.map (·.person))) = some ["Berta"] ∧
    (noTitle.vestedInheritance legalSource).established false = true ∧
    (assessed noTitle).valid.established = true ∧
    (lackOfTitleDefect.ground (assessed noTitle)).established = true ∧
    ((merger noTitle).revivesBetweenTheParties (assessed noTitle)).gaps.any (·.evidence == .disputed) = true ∧
    ((merger noTitle).restoration (assessed noTitle)).established = false := by decide +kernel

#print axioms scoped_defect_classes_and_the_independent_exception_routes
#print axioms specifically_guaranteed_quality_requires_the_same_asset_to_be_included_in_the_sale
#print axioms actual_debt_merger_needs_a_separate_basis_for_restoration
#print axioms established_foreign_sole_heir_makes_the_asserted_seller_merger_disputed

end GermanLegalLean.Verification.IndependentInheritanceSaleDefects
