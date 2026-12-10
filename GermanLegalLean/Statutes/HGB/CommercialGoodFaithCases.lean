import GermanLegalLean.Statutes.HGB.CommercialGoodFaith
import GermanLegalLean.Statutes.HGB.CommercialTransactionCases

namespace GermanLegalLean.HGB.CommercialGoodFaith
namespace Examples

def base : TransferReview :=
  ⟨CommercialTransaction.Examples.deal, CommercialTransaction.Examples.merchant,
    CommercialTransaction.Examples.customer.id, "Maschine 12", .alienation,
    .yes, .yes, .no, .yes, .yes, .yes, .yes, .yes, .yes, .yes⟩
def commercialPledge : TransferReview := { base with disposition := .pledge }
def privateDispose : TransferReview := { base with disposer := CommercialTransaction.Examples.privateMerchant }
def inOwnersName : TransferReview := { base with actsInOwnName := .no }
def possessionBar : TransferReview :=
  { base with otherBgbAcquisitionConditionsMet := .no, otherBgbThirdRightConditionsMet := .no }
def goodFaithOpen : TransferReview :=
  { base with reliesInGoodFaithOnAuthority := .unknown, reliesInGoodFaithOnFreeDisposition := .disputed }
def ownerTransfersEncumbered : TransferReview := { base with belongsToDisposer := .yes }
def noThirdRight : TransferReview := { base with thirdPartyRight := .no }
def withoutFreeDispositionGoodFaith : TransferReview := { base with reliesInGoodFaithOnFreeDisposition := .no }

def freightLien : StatutoryLienReview :=
  ⟨base.deal,base.disposer.id,base.thing,"Frachtanspruch A",.carrier,.yes,.yes,.yes,.yes⟩
def warehouseLien : StatutoryLienReview := { freightLien with role := .warehouseKeeper }
def unrelatedGoods : StatutoryLienReview := { freightLien with goodsSubjectOfSecuringClaimContract := .no }
def unrelatedRole : StatutoryLienReview := { freightLien with role := .other }
def contractLinkOpen : StatutoryLienReview := { freightLien with goodsSubjectOfSecuringClaimContract := .unknown }

set_option maxHeartbeats 600000

theorem authority_reliance_requires_disposition_by_merchant_in_own_name_and_bgb_elements :
    base.protectsRelianceOnAuthority.established ∧ commercialPledge.protectsRelianceOnAuthority.established ∧
    privateDispose.protectsRelianceOnAuthority.established false ∧ inOwnersName.protectsRelianceOnAuthority.established false ∧
    possessionBar.protectsRelianceOnAuthority.established false ∧
    !(goodFaithOpen.protectsRelianceOnAuthority.established || goodFaithOpen.protectsRelianceOnAuthority.established false) := by decide

theorem good_faith_as_to_authority_to_dispose_free_of_a_specific_right_is_independent :
    ownerTransfersEncumbered.protectsRelianceOnAuthority.established false ∧
    ownerTransfersEncumbered.protectsRelianceOnFreeDisposition.established ∧
    noThirdRight.protectsRelianceOnFreeDisposition.established false ∧
    withoutFreeDispositionGoodFaith.protectsRelianceOnFreeDisposition.established false ∧
    !(goodFaithOpen.protectsRelianceOnFreeDisposition.established ||
      goodFaithOpen.protectsRelianceOnFreeDisposition.established false) := by decide

theorem statutory_liens_distinguish_same_contract_goods_from_cross_contract_security :
    freightLien.protectedLikeContractualPledge.established ∧ warehouseLien.protectedLikeContractualPledge.established ∧
    unrelatedGoods.outsideContractExcluded.established ∧ unrelatedGoods.protectedLikeContractualPledge.established false ∧
    unrelatedRole.protectedLikeContractualPledge.established false ∧ freightLien.outsideContractExcluded.established false ∧
    !(contractLinkOpen.outsideContractExcluded.established || contractLinkOpen.outsideContractExcluded.established false) ∧
    !(contractLinkOpen.protectedLikeContractualPledge.established ||
      contractLinkOpen.protectedLikeContractualPledge.established false) := by decide

private def row (id details : String) (r : TransferReview) : BGB.PackageCase :=
  let check := r.deal.assessment
  ⟨"hgb-commercial-good-faith-" ++ id, details, [
    check.finding authoritySource [authoritySource] "Guter Glaube an die Verfügungsbefugnis ist nach § 366 Abs. 1 HGB geschützt"
      r.protectsRelianceOnAuthority,
    check.finding unburdenedSource [unburdenedSource]
      "Guter Glaube an die Befugnis zur Verfügung ohne Vorbehalt des konkreten Rechts ist geschützt"
      r.protectsRelianceOnFreeDisposition], check.asOf.tick?, [], []⟩

private def lienRow (id details : String) (r : StatutoryLienReview) : BGB.PackageCase :=
  let check := r.contract.assessment
  ⟨"hgb-commercial-good-faith-" ++ id, details, [
    check.finding statutoryLienSource [statutoryLienSource]
      "Das gesetzliche Pfandrecht genießt denselben Gutglaubensschutz wie ein Vertragspfandrecht"
      r.protectedLikeContractualPledge,
    check.finding outsideContractSource [outsideContractSource] "Gut außerhalb des anspruchsbegründenden Vertrags ist ausgenommen"
      r.outsideContractExcluded], check.asOf.tick?, [], []⟩

def cases : List BGB.PackageCase := [
  row "commercial-transfer" "Ein Kaufmann veräußert im eigenen Namen eine fremde Maschine. Der Erwerber vertraut auf seine Befugnis." base,
  row "commercial-pledge" "Ein Kaufmann verpfändet im eigenen Namen eine fremde Maschine. Die übrigen BGB-Voraussetzungen sind erfüllt." commercialPledge,
  row "private-disposition" "Der Verfügende handelt außerhalb seines Handelsgewerbes." privateDispose,
  row "owners-name" "Ein Kaufmann gibt die Erklärung im Namen des Eigentümers ab." inOwnersName,
  row "bgb-bar" "Eine sonstige Voraussetzung des Gutglaubenserwerbs nach BGB fehlt." possessionBar,
  row "good-faith-open" "Der gute Glaube des Erwerbers an die konkret einschlägige Befugnis ist ungeklärt." goodFaithOpen,
  row "owners-encumbered-thing" "Der Eigentümer verfügt über eine mit einem fremden Recht belastete Sache im eigenen Handelsgewerbe." ownerTransfersEncumbered,
  row "no-third-right" "Die Sache ist mit keinem Recht des bezeichneten Dritten belastet." noThirdRight,
  row "no-free-reliance" "Der Erwerber ist hinsichtlich der Befugnis zur Verfügung ohne Vorbehalt des Rechts nicht gutgläubig." withoutFreeDispositionGoodFaith,
  lienRow "freight-lien" "Das Frachtführerpfandrecht betrifft das Gut aus dem anspruchsbegründenden Frachtvertrag." freightLien,
  lienRow "warehouse-lien" "Das Lagerhalterpfandrecht betrifft das Gut aus dem anspruchsbegründenden Lagervertrag." warehouseLien,
  lienRow "different-contract" "Das Gut wurde aufgrund eines anderen als des anspruchsbegründenden Frachtvertrags übergeben." unrelatedGoods,
  lienRow "other-lien" "Das gesetzliche Pfandrecht stammt aus einem anderen als den genannten Rechtsverhältnissen." unrelatedRole,
  lienRow "contract-link-open" "Ob das Gut zum anspruchsbegründenden Vertrag gehört, bleibt offen." contractLinkOpen
]

end Examples

def package : BGB.Package := ⟨"commercial-good-faith", "Handelsrechtlicher Gutglaubensschutz nach § 366 HGB", Examples.cases⟩

end GermanLegalLean.HGB.CommercialGoodFaith
