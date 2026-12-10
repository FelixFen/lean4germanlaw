import GermanLegalLean.Statutes.HGB.CommercialTransaction

namespace GermanLegalLean.HGB.CommercialGoodFaith

abbrev authoritySource := "hgb.366.1.1.good-faith-in-authority-to-dispose"
abbrev unburdenedSource := "hgb.366.2.1.good-faith-in-authority-to-dispose-free-of-right"
abbrev statutoryLienSource := "hgb.366.3.1.protection-of-enumerated-statutory-liens"
abbrev outsideContractSource := "hgb.366.3.2.exclusion-for-goods-outside-contract"

inductive Disposition where
  | alienation | pledge | other | unresolved
  deriving Repr

inductive StatutoryLienRole where
  | commissionAgent | carrier | maritimeCarrier | freightForwarder | warehouseKeeper | other | unresolved
  deriving Repr

def StatutoryLienRole.listed (role : StatutoryLienRole) (source : String) : Guard :=
  match role with
  | .commissionAgent | .carrier | .maritimeCarrier | .freightForwarder | .warehouseKeeper => .top
  | .other => .bottom
  | .unresolved => .fact "Der gesetzliche Pfandrechtstatbestand gehört zu einer der genannten Gruppen" .unknown [source]

structure TransferReview where
  deal : CommercialTransaction.Deal
  disposer : CommercialTransaction.Party
  acquirer : String
  thing : String
  disposition : Disposition
  movable : Evidence
  actsInOwnName : Evidence
  belongsToDisposer : Evidence
  lacksAuthorityToDispose : Evidence
  reliesInGoodFaithOnAuthority : Evidence
  otherBgbAcquisitionConditionsMet : Evidence
  thirdPartyRight : Evidence
  lacksAuthorityToDisposeFreeOfRight : Evidence
  reliesInGoodFaithOnFreeDisposition : Evidence
  otherBgbThirdRightConditionsMet : Evidence
  deriving Repr

def TransferReview.base (r : TransferReview) (source : String) : Guard := .all [
  r.deal.isCommercialFor r.disposer,
  .check "Erwerber und Sache sind konkret bezeichnet; die Beteiligten sind verschieden"
    (!r.acquirer.isEmpty && r.acquirer != r.disposer.id && !r.thing.isEmpty),
  (match r.disposition with
  | .alienation | .pledge => .top
  | .other => .bottom
  | .unresolved => .fact "Eine Veräußerung oder Verpfändung ist festgestellt" .unknown [source]),
  .fact "Der bezeichnete Gegenstand ist eine bewegliche Sache" r.movable [source],
  .fact "Der Verfügende handelt in eigenem Namen" r.actsInOwnName [source]]

def TransferReview.protectsRelianceOnAuthority (r : TransferReview) : Guard := .all [
  r.base authoritySource,
  .deny (.fact "Die bewegliche Sache gehört dem Verfügenden" r.belongsToDisposer [authoritySource]),
  .fact "Die Befugnis zur konkreten Verfügung für den Eigentümer fehlt" r.lacksAuthorityToDispose [authoritySource],
  .fact "Der Erwerber ist hinsichtlich dieser Befugnis im guten Glauben"
    r.reliesInGoodFaithOnAuthority [authoritySource],
  .fact "Die übrigen Voraussetzungen des Gutglaubenserwerbs nach BGB sind erfüllt"
    r.otherBgbAcquisitionConditionsMet [authoritySource]]

def TransferReview.protectsRelianceOnFreeDisposition (r : TransferReview) : Guard := .all [
  r.base unburdenedSource,
  .fact "Die Sache ist mit dem bezeichneten Recht eines Dritten belastet" r.thirdPartyRight [unburdenedSource],
  .fact "Dem Verfügenden fehlt die Befugnis, ohne Vorbehalt gerade dieses Rechts zu verfügen"
    r.lacksAuthorityToDisposeFreeOfRight [unburdenedSource],
  .fact "Der Erwerber vertraut gutgläubig auf diese Befugnis" r.reliesInGoodFaithOnFreeDisposition [unburdenedSource],
  .fact "Die übrigen BGB-Voraussetzungen für das Erlöschen oder den Vorrang gegenüber dem Recht liegen vor"
    r.otherBgbThirdRightConditionsMet [unburdenedSource]]

structure StatutoryLienReview where
  contract : CommercialTransaction.Deal
  lienHolder : String
  goods : String
  securedClaim : String
  role : StatutoryLienRole
  potentialStatutoryLien : Evidence
  goodsSubjectOfSecuringClaimContract : Evidence
  protectedGoodFaith : Evidence
  otherBgbGoodFaithConditionsMet : Evidence
  deriving Repr

def StatutoryLienReview.base (r : StatutoryLienReview) (source : String) : Guard := .all [
  r.contract.occurred source,
  .check "Pfandgläubiger, Gut und zu sichernde Forderung sind konkret bezeichnet"
    (!r.lienHolder.isEmpty && !r.goods.isEmpty && !r.securedClaim.isEmpty),
  r.role.listed source,
  .fact "Die gesetzlichen Voraussetzungen für das konkrete Pfandrecht liegen im Übrigen vor"
    r.potentialStatutoryLien [source]]

def StatutoryLienReview.outsideContractExcluded (r : StatutoryLienReview) : Guard := .all [
  r.base outsideContractSource,
  .deny (.fact "Das Gut ist Gegenstand des Vertrags, aus dem die zu sichernde Forderung herrührt"
    r.goodsSubjectOfSecuringClaimContract [outsideContractSource])]

def StatutoryLienReview.protectedLikeContractualPledge (r : StatutoryLienReview) : Guard := .all [
  r.base statutoryLienSource,
  .deny r.outsideContractExcluded,
  .fact "Der Pfandgläubiger ist hinsichtlich des für dieses Pfandrecht maßgeblichen Rechtsscheins gutgläubig"
    r.protectedGoodFaith [statutoryLienSource],
  .fact "Die übrigen Gutglaubensvoraussetzungen beim vertraglichen Pfandrecht sind erfüllt"
    r.otherBgbGoodFaithConditionsMet [statutoryLienSource]]

end GermanLegalLean.HGB.CommercialGoodFaith
