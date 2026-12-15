import GermanLegalLean.Statutes.BGB.Package

namespace GermanLegalLean.InsO.EstateAndClaims

open BGB (Branch Package PackageCase)

abbrev estateDefinitionSource := "inso.35.1.1.estate-definition"
abbrev selfEmploymentDeclarationSource := "inso.35.2.1.self-employment-declaration"
abbrev releaseRequestSource := "inso.35.3.1.release-request-one-month"
abbrev exemptObjectsExcludedSource := "inso.36.1.1.exempt-objects-excluded"
abbrev businessBooksSource := "inso.36.2.1.business-books-belong"
abbrev selfEmploymentItemsSource := "inso.36.2.2.self-employment-items-belong"
abbrev householdGoodsSource := "inso.36.3.1.household-goods-negligible"
abbrev jointEstateSoleSource := "inso.37.1.1.joint-estate-sole-administration"
abbrev jointEstateJointSource := "inso.37.2.1.joint-estate-joint-administration-unaffected"
abbrev insolvencyCreditorSource := "inso.38.1.1.insolvency-creditor-definition"
abbrev subordinateRankIntroSource := "inso.39.1.1.subordinate-rank-intro"
abbrev postOpeningInterestSource := "inso.39.1.1.post-opening-interest"
abbrev participationCostsSource := "inso.39.1.2.participation-costs"
abbrev finesPenaltiesSource := "inso.39.1.3.fines-and-penalties"
abbrev gratuitousClaimsSource := "inso.39.1.4.gratuitous-performance-claims"
abbrev shareholderLoanClaimsSource := "inso.39.1.5.shareholder-loan-claims"
abbrev stateBankExceptionSource := "inso.39.1.6.state-development-bank-exception"
abbrev agreedSubordinationSource := "inso.39.2.1.agreed-subordination-after-abs1"
abbrev subordinateInterestSameRankSource := "inso.39.3.1.subordinate-interest-same-rank"
abbrev smallShareholderExceptionSource := "inso.39.5.1.small-shareholder-exception"
abbrev maintenanceAsHeirSource := "inso.40.1.1.maintenance-only-as-heir"
abbrev notYetDueDeemedDueSource := "inso.41.1.1.not-yet-due-deemed-due"
abbrev nonInterestBearingDiscountedSource := "inso.41.2.1.non-interest-bearing-discounted"

private def fact (source label : String) (value : Evidence) : Guard := .fact label value [source]

/-! ## §§ 35 bis 37 Insolvenzmasse -/

inductive AssetKind where
  | other | businessBooks | selfEmploymentItem | householdGoods | jointEstateSole | jointEstateJoint
  deriving BEq, DecidableEq, Repr

structure Asset where
  objectName : String
  kind : AssetKind := .other
  ownedAtOpening : Evidence := .unknown
  acquiredDuringProceedings : Evidence := .unknown
  exemptFromExecution : Evidence := .unknown
  negligibleProceeds : Evidence := .unknown
  soleAdministered : Evidence := .unknown
  jointlyAdministered : Evidence := .unknown
  deriving Repr

def Asset.ownedOrAcquired (a : Asset) : Guard := .any [
  fact estateDefinitionSource "Der Gegenstand gehört dem Schuldner zur Zeit der Eröffnung des Verfahrens" a.ownedAtOpening,
  fact estateDefinitionSource "Der Gegenstand wurde während des Verfahrens erlangt" a.acquiredDuringProceedings]

def Asset.belongsToEstate (a : Asset) : Guard := .all [
  .check "Der Gegenstand ist bezeichnet" !a.objectName.isEmpty,
  .any [
    .all [
      a.ownedOrAcquired,
      Guard.deny (fact exemptObjectsExcludedSource "Der Gegenstand unterliegt nicht der Zwangsvollstreckung" a.exemptFromExecution),
      if a.kind == .householdGoods then
        Guard.deny (fact householdGoodsSource "Durch die Verwertung würde nur ein Erlös erzielt, der zu dem Wert außer allem Verhältnis steht" a.negligibleProceeds)
      else Guard.top,
      .check "Kein allein verwaltetes Gesamtgut" !(a.kind == .jointEstateSole),
      .check "Kein gemeinschaftlich verwaltetes Gesamtgut" !(a.kind == .jointEstateJoint)],
    .all [
      a.ownedOrAcquired,
      .check "Es handelt sich um die Geschäftsbücher des Schuldners" (a.kind == .businessBooks)],
    .all [
      a.ownedOrAcquired,
      .check "Es handelt sich um einen Gegenstand nach § 36 Abs. 2 Nr. 2" (a.kind == .selfEmploymentItem)]]]

def Asset.exemptExcluded (a : Asset) : Guard := .all [
  .check "Der Gegenstand ist bezeichnet" !a.objectName.isEmpty,
  fact exemptObjectsExcludedSource "Der Gegenstand unterliegt nicht der Zwangsvollstreckung" a.exemptFromExecution,
  .check "Kein Gegenstand nach § 36 Abs. 2" !(a.kind == .businessBooks || a.kind == .selfEmploymentItem),
  .check "Kein gewöhnlicher Hausrat" !(a.kind == .householdGoods),
  .check "Kein gemeinschaftlich verwaltetes Gesamtgut" !(a.kind == .jointEstateJoint),
  .check "Kein allein verwaltetes Gesamtgut" !(a.kind == .jointEstateSole)]

def Asset.householdExcluded (a : Asset) : Guard := .all [
  .check "Der Gegenstand ist bezeichnet" !a.objectName.isEmpty,
  .check "Die Sache gehört zum gewöhnlichen Hausrat und wird im Haushalt gebraucht" (a.kind == .householdGoods),
  fact householdGoodsSource "Ohne weiteres ist ersichtlich, dass durch die Verwertung nur ein Erlös erzielt würde, der zu dem Wert außer allem Verhältnis steht" a.negligibleProceeds]

def Asset.jointEstateInEstate (a : Asset) : Guard := .all [
  .check "Der Gegenstand ist bezeichnet" !a.objectName.isEmpty,
  .check "Das Gesamtgut wird von einem Ehegatten allein verwaltet" (a.kind == .jointEstateSole),
  fact jointEstateSoleSource "Über das Vermögen des allein verwaltenden Ehegatten ist das Insolvenzverfahren eröffnet" a.soleAdministered]

def Asset.jointEstateNotAffected (a : Asset) : Guard := .all [
  .check "Der Gegenstand ist bezeichnet" !a.objectName.isEmpty,
  .check "Die Ehegatten verwalten das Gesamtgut gemeinschaftlich" (a.kind == .jointEstateJoint),
  fact jointEstateJointSource "Die Ehegatten verwalten das Gesamtgut gemeinschaftlich" a.jointlyAdministered]

def Asset.findings (a : Asset) : List (Branch String) :=
  [⟨"inso-35-36-belongs-to-estate", [estateDefinitionSource, exemptObjectsExcludedSource,
       householdGoodsSource, businessBooksSource, selfEmploymentItemsSource], a.objectName,
     "Der Gegenstand gehört zur Insolvenzmasse", a.belongsToEstate, none⟩,
   ⟨"inso-36-1-not-in-estate-exempt", [exemptObjectsExcludedSource], a.objectName,
     "Der Gegenstand gehört nicht zur Insolvenzmasse", a.exemptExcluded, none⟩,
   ⟨"inso-36-3-household-excluded", [householdGoodsSource], a.objectName,
     "Der Gegenstand gehört nicht zur Insolvenzmasse", a.householdExcluded, none⟩,
   ⟨"inso-37-1-joint-estate-in-estate", [jointEstateSoleSource], a.objectName,
     "Das Gesamtgut gehört zur Insolvenzmasse", a.jointEstateInEstate, none⟩,
   ⟨"inso-37-2-joint-estate-not-affected", [jointEstateJointSource], a.objectName,
     "Das Gesamtgut wird durch das Insolvenzverfahren nicht berührt", a.jointEstateNotAffected, none⟩]

/-! ## § 35 Abs. 2 und 3 Selbstständige Tätigkeit -/

structure SelfEmployment where
  debtor : String
  selfEmployedOrIntends : Evidence := .unknown
  releaseRequested : Evidence := .unknown
  responseMonths : Nat := 0
  deriving Repr

def SelfEmployment.declarationDuty (s : SelfEmployment) : Guard := .all [
  .check "Der Schuldner ist bezeichnet" !s.debtor.isEmpty,
  fact selfEmploymentDeclarationSource "Der Schuldner übt eine selbstständige Tätigkeit aus oder beabsichtigt, demnächst eine solche Tätigkeit auszuüben" s.selfEmployedOrIntends]

def SelfEmployment.releaseResponseTimely (s : SelfEmployment) : Guard := .all [
  .check "Der Schuldner ist bezeichnet" !s.debtor.isEmpty,
  fact releaseRequestSource "Der Schuldner ersucht den Verwalter um die Freigabe einer selbständigen Tätigkeit" s.releaseRequested,
  .check "Der Verwalter erklärt sich spätestens nach einem Monat" (s.responseMonths <= 1)]

def SelfEmployment.findings (s : SelfEmployment) : List (Branch String) :=
  [⟨"inso-35-2-declaration-duty", [selfEmploymentDeclarationSource], s.debtor,
     "Der Insolvenzverwalter hat zu erklären, ob Vermögen aus der selbstständigen Tätigkeit zur Insolvenzmasse gehört und ob Ansprüche aus dieser Tätigkeit geltend gemacht werden können",
     s.declarationDuty, none⟩,
   ⟨"inso-35-3-release-response", [releaseRequestSource], s.debtor,
     "Der Verwalter hat sich unverzüglich, spätestens nach einem Monat zu dem Ersuchen zu erklären",
     s.releaseResponseTimely, none⟩]

/-! ## §§ 38, 39 Forderungen und Rang -/

inductive ClaimKind where
  | ordinary | postOpeningInterest | participationCosts | fines | gratuitous | shareholderLoan | agreedSubordinated
  deriving BEq, DecidableEq, Repr

def subordinateRank : ClaimKind → Nat
  | .ordinary => 0
  | .postOpeningInterest => 1
  | .participationCosts => 2
  | .fines => 3
  | .gratuitous => 4
  | .shareholderLoan => 5
  | .agreedSubordinated => 6

structure Claim where
  creditor : String
  kind : ClaimKind := .ordinary
  claimEstablishedAtOpening : Evidence := .unknown
  stateBankException : Evidence := .unknown
  holdingPercent : Nat := 0
  nonManagingShareholder : Evidence := .unknown
  abs4Company : Evidence := .unknown
  subordinateAgreement : Evidence := .unknown
  deriving Repr

def Claim.isInsolvencyCreditor (c : Claim) : Guard := .all [
  .check "Der Gläubiger ist bezeichnet" !c.creditor.isEmpty,
  fact insolvencyCreditorSource "Der Gläubiger hat zur Zeit der Eröffnung des Insolvenzverfahrens einen begründeten Vermögensanspruch gegen den Schuldner" c.claimEstablishedAtOpening]

def Claim.stateBankExceptionApplies (c : Claim) : Guard :=
  fact stateBankExceptionSource "Eine staatliche Förderbank oder eines ihrer Tochterunternehmen hat einem Unternehmen, an dem sie beteiligt ist, ein Darlehen gewährt oder eine entsprechende Rechtshandlung vorgenommen" c.stateBankException

def Claim.smallShareholderExceptionApplies (c : Claim) : Guard := .all [
  .check "Die Beteiligung beträgt 10 Prozent oder weniger am Haftkapital" (c.holdingPercent <= 10),
  fact smallShareholderExceptionSource "Der Gesellschafter ist nicht geschäftsführend" c.nonManagingShareholder,
  fact smallShareholderExceptionSource "Es handelt sich um eine Gesellschaft im Sinne des Absatzes 4 Satz 1" c.abs4Company]

def Claim.shareholderExceptionApplies (c : Claim) : Guard := .any [
  c.stateBankExceptionApplies, c.smallShareholderExceptionApplies]

def Claim.specificSubordinateSources (c : Claim) : List String :=
  match c.kind with
  | .ordinary => []
  | .postOpeningInterest => [postOpeningInterestSource]
  | .participationCosts => [participationCostsSource]
  | .fines => [finesPenaltiesSource]
  | .gratuitous => [gratuitousClaimsSource]
  | .shareholderLoan => [shareholderLoanClaimsSource]
  | .agreedSubordinated => [agreedSubordinationSource]

def Claim.subordinateRankMeasured (c : Claim) : Guard := .all [
  c.isInsolvencyCreditor,
  .check "Die Forderung ist nachrangig eingeordnet" (0 < subordinateRank c.kind),
  .check "Keine Forderung mit vereinbartem Nachrang nach Absatz 2" (c.kind != .agreedSubordinated),
  if c.kind == .shareholderLoan then Guard.deny c.shareholderExceptionApplies else Guard.top]

def Claim.notSubordinateStateBank (c : Claim) : Guard := .all [
  c.isInsolvencyCreditor,
  .check "Forderung auf Rückgewähr eines Gesellschafterdarlehens oder aus einer entsprechenden Rechtshandlung" (c.kind == .shareholderLoan),
  c.stateBankExceptionApplies]

def Claim.notSubordinateSmallShareholder (c : Claim) : Guard := .all [
  c.isInsolvencyCreditor,
  .check "Forderung auf Rückgewähr eines Gesellschafterdarlehens oder aus einer entsprechenden Rechtshandlung" (c.kind == .shareholderLoan),
  c.smallShareholderExceptionApplies]

def Claim.agreedSubordinate (c : Claim) : Guard := .all [
  c.isInsolvencyCreditor,
  .check "Forderung mit vereinbartem Nachrang" (c.kind == .agreedSubordinated),
  fact agreedSubordinationSource "Der Nachrang im Insolvenzverfahren ist zwischen Gläubiger und Schuldner vereinbart" c.subordinateAgreement]

def Claim.findings (c : Claim) : List (Branch String) :=
  [⟨"inso-38-insolvency-creditor", [insolvencyCreditorSource], c.creditor,
     "Die Forderung ist eine Forderung eines Insolvenzgläubigers", c.isInsolvencyCreditor, none⟩,
   ⟨"inso-39-1-subordinate-rank",
     [subordinateRankIntroSource, insolvencyCreditorSource, stateBankExceptionSource,
       smallShareholderExceptionSource] ++ c.specificSubordinateSources, c.creditor,
     "Die Forderung wird nachrangig berichtigt", c.subordinateRankMeasured, none⟩,
   ⟨"inso-39-1-6-state-bank-exception", [shareholderLoanClaimsSource, stateBankExceptionSource,
       insolvencyCreditorSource], c.creditor,
     "§ 39 Abs. 1 Nummer 5 ist nicht anzuwenden", c.notSubordinateStateBank, none⟩,
   ⟨"inso-39-5-small-shareholder-exception", [shareholderLoanClaimsSource, smallShareholderExceptionSource,
       insolvencyCreditorSource], c.creditor,
     "Absatz 1 Nr. 5 gilt nicht für diesen Gesellschafter", c.notSubordinateSmallShareholder, none⟩,
   ⟨"inso-39-2-agreed-subordination", [agreedSubordinationSource, insolvencyCreditorSource], c.creditor,
     "Die Forderung wird im Zweifel nach den in Absatz 1 bezeichneten Forderungen berichtigt",
     c.agreedSubordinate, none⟩]

structure SubordinateCost where
  creditor : String
  principalKind : ClaimKind := .ordinary
  isInterestOrParticipationCost : Evidence := .unknown
  deriving Repr

def SubordinateCost.sameRankAsPrincipal (s : SubordinateCost) : Guard := .all [
  .check "Der Gläubiger ist bezeichnet" !s.creditor.isEmpty,
  .check "Die Hauptforderung ist nachrangig" (0 < subordinateRank s.principalKind),
  fact subordinateInterestSameRankSource "Es handelt sich um Zinsen einer nachrangigen Forderung oder um Kosten aus der Teilnahme dieses Gläubigers am Verfahren" s.isInterestOrParticipationCost]

def SubordinateCost.findings (s : SubordinateCost) : List (Branch String) :=
  [⟨"inso-39-3-subordinate-same-rank", [subordinateInterestSameRankSource], s.creditor,
     "Die Zinsen und die Kosten haben den gleichen Rang wie die Forderung dieses Gläubigers",
     s.sameRankAsPrincipal, none⟩]

/-! ## §§ 40, 41 Unterhalt und Fälligkeit -/

structure MaintenanceClaim where
  claimant : String
  debtorLiableAsHeir : Evidence := .unknown
  deriving Repr

def MaintenanceClaim.mayAssertAfterOpening (m : MaintenanceClaim) : Guard := .all [
  .check "Der Anspruchsteller ist bezeichnet" !m.claimant.isEmpty,
  fact maintenanceAsHeirSource "Der Schuldner haftet als Erbe des Verpflichteten" m.debtorLiableAsHeir]

def MaintenanceClaim.findings (m : MaintenanceClaim) : List (Branch String) :=
  [⟨"inso-40-maintenance-as-heir", [maintenanceAsHeirSource], m.claimant,
     "Der Unterhaltsanspruch kann für die Zeit nach der Eröffnung nur geltend gemacht werden, soweit der Schuldner als Erbe haftet",
     m.mayAssertAfterOpening, none⟩]

structure DueClaim where
  creditor : String
  claimNotYetDue : Evidence := .unknown
  nonInterestBearing : Evidence := .unknown
  deriving Repr

def DueClaim.deemedDue (d : DueClaim) : Guard := .all [
  .check "Der Gläubiger ist bezeichnet" !d.creditor.isEmpty,
  fact notYetDueDeemedDueSource "Die Forderung ist nicht fällig" d.claimNotYetDue]

def DueClaim.discounted (d : DueClaim) : Guard := .all [
  .check "Der Gläubiger ist bezeichnet" !d.creditor.isEmpty,
  fact notYetDueDeemedDueSource "Die Forderung ist nicht fällig" d.claimNotYetDue,
  fact nonInterestBearingDiscountedSource "Die Forderung ist unverzinslich" d.nonInterestBearing]

def DueClaim.findings (d : DueClaim) : List (Branch String) :=
  [⟨"inso-41-1-deemed-due", [notYetDueDeemedDueSource], d.creditor,
     "Die Forderung gilt als fällig", d.deemedDue, none⟩,
   ⟨"inso-41-2-discounted", [notYetDueDeemedDueSource, nonInterestBearingDiscountedSource], d.creditor,
     "Die Forderung ist mit dem gesetzlichen Zinssatz abzuzinsen", d.discounted, none⟩]

namespace Examples

def ownedAsset : Asset :=
  { objectName := "Sparguthaben des Schuldners", kind := .other, ownedAtOpening := .yes,
    exemptFromExecution := .no, negligibleProceeds := .no }

def acquiredAsset : Asset :=
  { objectName := "Während des Verfahrens erlangte Sache", kind := .other, ownedAtOpening := .no,
    acquiredDuringProceedings := .yes, exemptFromExecution := .no }

def exemptAsset : Asset :=
  { objectName := "Unpfändbarer Gegenstand", kind := .other, ownedAtOpening := .yes,
    exemptFromExecution := .yes }

def businessBooksAsset : Asset :=
  { objectName := "Geschäftsbücher des Schuldners", kind := .businessBooks, ownedAtOpening := .yes,
    exemptFromExecution := .yes }

def selfEmploymentItemAsset : Asset :=
  { objectName := "Gegenstand für die selbständige Tätigkeit", kind := .selfEmploymentItem,
    ownedAtOpening := .yes, exemptFromExecution := .yes }

def householdAsset : Asset :=
  { objectName := "Gewöhnlicher Hausrat", kind := .householdGoods, ownedAtOpening := .yes,
    exemptFromExecution := .no, negligibleProceeds := .yes }

def jointSoleAsset : Asset :=
  { objectName := "Gesamtgut, allein verwaltet", kind := .jointEstateSole, soleAdministered := .yes }

def jointJointAsset : Asset :=
  { objectName := "Gesamtgut, gemeinschaftlich verwaltet", kind := .jointEstateJoint,
    jointlyAdministered := .yes }

theorem owned_or_acquired_belongs_to_estate :
    ownedAsset.belongsToEstate.established ∧ acquiredAsset.belongsToEstate.established ∧
    exemptAsset.belongsToEstate.established false := by decide

theorem exempt_objects_and_section_36_2_overrides :
    exemptAsset.exemptExcluded.established ∧ businessBooksAsset.belongsToEstate.established ∧
    businessBooksAsset.exemptExcluded.established false ∧
    selfEmploymentItemAsset.belongsToEstate.established ∧
    selfEmploymentItemAsset.exemptExcluded.established false := by decide

theorem household_goods_with_negligible_proceeds_excluded :
    householdAsset.householdExcluded.established ∧
    householdAsset.belongsToEstate.established false := by decide

theorem joint_estate_administration_rules :
    jointSoleAsset.jointEstateInEstate.established ∧
    jointJointAsset.jointEstateNotAffected.established ∧
    jointJointAsset.belongsToEstate.established false ∧
    jointJointAsset.jointEstateInEstate.established false := by decide

def selfEmployedDebtor : SelfEmployment :=
  { debtor := "Selbständiger Schuldner I", selfEmployedOrIntends := .yes }

def timelyReleaseDebtor : SelfEmployment :=
  { debtor := "Selbständiger Schuldner J", selfEmployedOrIntends := .yes,
    releaseRequested := .yes, responseMonths := 1 }

def lateReleaseDebtor : SelfEmployment := { timelyReleaseDebtor with responseMonths := 2 }

theorem self_employment_declaration_and_release_deadline :
    selfEmployedDebtor.declarationDuty.established ∧
    timelyReleaseDebtor.releaseResponseTimely.established ∧
    lateReleaseDebtor.releaseResponseTimely.established false := by decide

def ordinaryClaim : Claim :=
  { creditor := "Gläubiger A", kind := .ordinary, claimEstablishedAtOpening := .yes }

def notEstablishedClaim : Claim :=
  { creditor := "Später Gläubiger N", kind := .ordinary, claimEstablishedAtOpening := .no }

theorem insolvency_creditor_at_opening :
    ordinaryClaim.isInsolvencyCreditor.established ∧
    notEstablishedClaim.isInsolvencyCreditor.established false := by decide

theorem subordinate_rank_ordering :
    subordinateRank .ordinary = 0 ∧ subordinateRank .postOpeningInterest = 1 ∧
    subordinateRank .participationCosts = 2 ∧ subordinateRank .fines = 3 ∧
    subordinateRank .gratuitous = 4 ∧ subordinateRank .shareholderLoan = 5 ∧
    subordinateRank .agreedSubordinated = 6 ∧
    subordinateRank .ordinary < subordinateRank .postOpeningInterest ∧
    subordinateRank .postOpeningInterest < subordinateRank .participationCosts ∧
    subordinateRank .participationCosts < subordinateRank .fines ∧
    subordinateRank .fines < subordinateRank .gratuitous ∧
    subordinateRank .gratuitous < subordinateRank .shareholderLoan ∧
    subordinateRank .shareholderLoan < subordinateRank .agreedSubordinated := by decide

def interestClaim : Claim :=
  { creditor := "Gläubiger B", kind := .postOpeningInterest, claimEstablishedAtOpening := .yes }

def participationClaim : Claim :=
  { creditor := "Gläubiger C", kind := .participationCosts, claimEstablishedAtOpening := .yes }

def finesClaim : Claim :=
  { creditor := "Gläubiger D", kind := .fines, claimEstablishedAtOpening := .yes }

def gratuitousClaim : Claim :=
  { creditor := "Gläubiger E", kind := .gratuitous, claimEstablishedAtOpening := .yes }

def shareholderClaim : Claim :=
  { creditor := "Gesellschafter F", kind := .shareholderLoan, claimEstablishedAtOpening := .yes,
    stateBankException := .no, holdingPercent := 20, nonManagingShareholder := .no, abs4Company := .no }

theorem subordinate_numbers_1_to_5_are_subordinate :
    interestClaim.subordinateRankMeasured.established ∧
    participationClaim.subordinateRankMeasured.established ∧
    finesClaim.subordinateRankMeasured.established ∧
    gratuitousClaim.subordinateRankMeasured.established ∧
    shareholderClaim.subordinateRankMeasured.established ∧
    ordinaryClaim.subordinateRankMeasured.established false := by decide

def stateBankClaim : Claim := { shareholderClaim with creditor := "Förderbank", stateBankException := .yes }

theorem state_bank_exception_displaces_number_5 :
    stateBankClaim.notSubordinateStateBank.established ∧
    stateBankClaim.subordinateRankMeasured.established false ∧
    shareholderClaim.notSubordinateStateBank.established false := by decide

def smallShareholderClaim : Claim :=
  { creditor := "Kleiner Gesellschafter G", kind := .shareholderLoan, claimEstablishedAtOpening := .yes,
    stateBankException := .no, holdingPercent := 10, nonManagingShareholder := .yes, abs4Company := .yes }

theorem small_shareholder_exception_displaces_number_5 :
    smallShareholderClaim.notSubordinateSmallShareholder.established ∧
    smallShareholderClaim.subordinateRankMeasured.established false ∧
    ({ smallShareholderClaim with holdingPercent := 11 } : Claim).notSubordinateSmallShareholder.established false := by decide

def agreedClaim : Claim :=
  { creditor := "Gläubiger H", kind := .agreedSubordinated, claimEstablishedAtOpening := .yes,
    subordinateAgreement := .yes }

theorem agreed_subordination_after_absatz_1 :
    agreedClaim.agreedSubordinate.established ∧
    agreedClaim.subordinateRankMeasured.established false := by decide

def subordinateCostExample : SubordinateCost :=
  { creditor := "Gesellschafter F", principalKind := .shareholderLoan,
    isInterestOrParticipationCost := .yes }

theorem subordinate_interest_shares_principal_rank :
    subordinateCostExample.sameRankAsPrincipal.established ∧
    ({ subordinateCostExample with isInterestOrParticipationCost := .no } : SubordinateCost).sameRankAsPrincipal.established false ∧
    ({ subordinateCostExample with principalKind := .ordinary } : SubordinateCost).sameRankAsPrincipal.established false := by decide

def maintenanceHeirExample : MaintenanceClaim :=
  { claimant := "Unterhaltsempfänger K", debtorLiableAsHeir := .yes }

def maintenanceNoHeirExample : MaintenanceClaim :=
  { claimant := "Unterhaltsempfänger K", debtorLiableAsHeir := .no }

theorem maintenance_requires_heir_liability_after_opening :
    maintenanceHeirExample.mayAssertAfterOpening.established ∧
    maintenanceNoHeirExample.mayAssertAfterOpening.established false := by decide

def notYetDueClaim : DueClaim :=
  { creditor := "Gläubiger L", claimNotYetDue := .yes }

def discountedClaimExample : DueClaim :=
  { creditor := "Gläubiger M", claimNotYetDue := .yes, nonInterestBearing := .yes }

theorem not_yet_due_claims_deemed_due_and_discounted :
    notYetDueClaim.deemedDue.established ∧ discountedClaimExample.deemedDue.established ∧
    discountedClaimExample.discounted.established ∧
    ({ discountedClaimExample with claimNotYetDue := .no } : DueClaim).discounted.established false := by decide

private def demo (id description : String) (findings : List (Branch String)) : PackageCase :=
  ⟨"inso-" ++ id, description, findings, none, [],
    ["Die Fälle sind synthetisch; die festgestellten Tatsachen sind als Evidence-Prämissen vorgegeben und werden nicht aus anderen Feldern abgeleitet."]⟩

def cases : List PackageCase := [
  demo "35-1-owned" "Ein Gegenstand gehörte dem Schuldner bei der Eröffnung und unterliegt nicht der Zwangsvollstreckung."
    ownedAsset.findings,
  demo "35-1-acquired" "Ein Gegenstand wurde während des Verfahrens erlangt und unterliegt nicht der Zwangsvollstreckung."
    acquiredAsset.findings,
  demo "36-1-exempt" "Ein Gegenstand unterliegt der Zwangsvollstreckung nicht und ist kein Gegenstand nach Absatz 2."
    exemptAsset.findings,
  demo "36-2-business-books" "Die Geschäftsbücher des Schuldners gehören dem Schuldner und unterliegen der Zwangsvollstreckung."
    businessBooksAsset.findings,
  demo "36-2-self-employment-item" "Ein Gegenstand nach § 36 Abs. 2 Nr. 2 gehört dem Schuldner und unterliegt der Zwangsvollstreckung."
    selfEmploymentItemAsset.findings,
  demo "36-3-household" "Gewöhnlicher Hausrat würde nur einen Erlös erzielen, der zu dem Wert außer allem Verhältnis steht."
    householdAsset.findings,
  demo "37-1-joint-sole" "Das Gesamtgut wird von einem Ehegatten allein verwaltet, und das Verfahren ist über dessen Vermögen eröffnet."
    jointSoleAsset.findings,
  demo "37-2-joint-joint" "Die Ehegatten verwalten das Gesamtgut gemeinschaftlich."
    jointJointAsset.findings,
  demo "35-2-declaration" "Der Schuldner übt eine selbstständige Tätigkeit aus."
    selfEmployedDebtor.findings,
  demo "35-3-release-timely" "Der Schuldner ersucht um Freigabe, und der Verwalter erklärt sich innerhalb eines Monats."
    timelyReleaseDebtor.findings,
  demo "35-3-release-late" "Der Schuldner ersucht um Freigabe, und der Verwalter erklärt sich erst nach zwei Monaten."
    lateReleaseDebtor.findings,
  demo "38-ordinary-creditor" "Ein Gläubiger hatte bei der Eröffnung einen begründeten Vermögensanspruch; die Forderung ist nicht nachrangig eingeordnet."
    ordinaryClaim.findings,
  demo "38-not-at-opening" "Ein Gläubiger hatte bei der Eröffnung keinen begründeten Vermögensanspruch gegen den Schuldner."
    notEstablishedClaim.findings,
  demo "39-1-interest" "Seit der Eröffnung laufende Zinsen stehen auf einer Forderung eines Insolvenzgläubigers aus."
    interestClaim.findings,
  demo "39-1-participation-costs" "Ein Insolvenzgläubiger macht Kosten aus seiner Teilnahme am Verfahren geltend."
    participationClaim.findings,
  demo "39-1-fines" "Eine Geldstrafe ist gegen den Schuldner verhängt."
    finesClaim.findings,
  demo "39-1-gratuitous" "Eine Forderung auf eine unentgeltliche Leistung des Schuldners besteht."
    gratuitousClaim.findings,
  demo "39-1-shareholder-loan" "Die Rückgewähr eines Gesellschafterdarlehens wird verlangt; die Ausnahmen liegen nicht vor."
    shareholderClaim.findings,
  demo "39-1-6-state-bank" "Eine staatliche Förderbank hat das Darlehen an ein beteiligtes Unternehmen gewährt."
    stateBankClaim.findings,
  demo "39-5-small-shareholder" "Ein nicht geschäftsführender Gesellschafter ist mit 10 Prozent am Haftkapital beteiligt."
    smallShareholderClaim.findings,
  demo "39-2-agreed" "Der Nachrang der Forderung ist zwischen Gläubiger und Schuldner vereinbart."
    agreedClaim.findings,
  demo "39-3-subordinate-costs" "Ein Gesellschafter macht Zinsen seiner nachrangigen Forderung geltend."
    subordinateCostExample.findings,
  demo "40-heir" "Familienrechtlicher Unterhalt wird geltend gemacht; der Schuldner haftet als Erbe des Verpflichteten."
    maintenanceHeirExample.findings,
  demo "40-not-heir" "Der Schuldner haftet nicht als Erbe des Verpflichteten."
    maintenanceNoHeirExample.findings,
  demo "41-1-not-yet-due" "Eine Forderung ist noch nicht fällig."
    notYetDueClaim.findings,
  demo "41-2-discounted" "Eine nicht fällige Forderung ist unverzinslich."
    discountedClaimExample.findings
]

end Examples

def package : Package :=
  ⟨"estate-and-claims", "Insolvenzmasse und Forderungen nach §§ 35–41 InsO", Examples.cases⟩

end GermanLegalLean.InsO.EstateAndClaims
