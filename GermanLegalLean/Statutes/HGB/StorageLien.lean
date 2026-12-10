import GermanLegalLean.Statutes.HGB.StorageInsurance

namespace GermanLegalLean.HGB.StorageLien

open StorageInsurance (Storage)

abbrev currentClaimSource := "hgb.475b.1.1.lien-for-storage-contract"
abbrev otherClaimsSource := "hgb.475b.1.2.lien-for-other-undisputed-contracts"
abbrev accessoriesSource := "hgb.475b.1.3.insurance-and-accompanying-documents"
abbrev endorsementSource := "hgb.475b.2.1.protection-for-endorsee"
abbrev possessionSource := "hgb.475b.3.1.lien-follows-possession-or-documentary-control"

inductive Owner where
  | depositor | consentingThirdParty | nonconsentingThirdParty | unresolved
  deriving Repr

inductive ContractKind where
  | currentStorage | otherStorage | carriage | seaCarriage | forwarding | unrelated | unresolved
  deriving Repr

inductive ClaimKind where
  | remuneration | expenses | other | unresolved
  deriving Repr

inductive Asset where
  | goods
  | insuranceClaim (id : String) (coversGoods : Evidence)
  | accompanyingDocument (id : String) (accompaniesGoods : Evidence)
  deriving Repr

inductive DocumentKind where
  | billOfLading | deliveryWarrant | warehouseReceipt
  deriving Repr

structure DocumentaryControl where
  kind : DocumentKind
  identifier : String
  mayDisposeOfGoods : Evidence
  deriving Repr

inductive AdverseHolder where
  | none
  | ordinary
  | endorsedOrderReceipt (legitimateHolder : Evidence) (visible : Evidence)
      (actuallyKnewAtAcquisition : Evidence) (grosslyNegligentIgnorance : Evidence)
  | unresolved
  deriving Repr

structure Review where
  storage : Storage
  owner : Owner
  goodsHandedOverForStorage : Evidence
  claimId : String
  claimExists : Evidence
  creditor : String
  contract : ContractKind
  claimKind : ClaimKind
  otherCounterparty : String
  undisputed : Evidence
  inKeeperPossession : Evidence
  control : List DocumentaryControl
  holder : AdverseHolder
  deriving Repr

def Review.scope (r : Review) (source : String) : Guard := .all [
  r.storage.scope source,
  .fact "Das Gut wurde zur Lagerung übergeben" r.goodsHandedOverForStorage [source],
  .check "Die bezeichnete Forderung steht dem Lagerhalter zu"
    (!r.claimId.isEmpty && r.creditor == r.storage.assessment.subject),
  .fact "Die Forderung besteht" r.claimExists [source]]

def Review.possession (r : Review) : Guard :=
  .any [.fact "Das Gut steht im Besitz des Lagerhalters" r.inKeeperPossession [possessionSource],
    .any (r.control.map fun entry => .all [
      .check "Ein gesetzlich genannter Verfügungsschein für das Gut ist bezeichnet" (!entry.identifier.isEmpty),
      .fact "Der Lagerhalter kann mit dem Schein über dieses Gut verfügen"
        entry.mayDisposeOfGoods [possessionSource]])]

def Review.securesCurrentClaim (r : Review) : Guard := .all [
  r.scope currentClaimSource,
  match r.contract with
  | .currentStorage => .top
  | .unresolved => .fact "Herkunft der Forderung ist ungeklärt" .unknown [currentClaimSource]
  | _ => .bottom,
  match r.owner with
  | .depositor | .consentingThirdParty => .top
  | .nonconsentingThirdParty => .bottom
  | .unresolved => .fact "Eigentum oder Zustimmung des Eigentümers bleibt ungeklärt" .unknown [currentClaimSource],
  r.possession]

def Review.securesOtherClaim (r : Review) : Guard := .all [
  r.scope otherClaimsSource,
  match r.owner with
  | .depositor => .top
  | .unresolved => .fact "Eigentum des Einlagerers ist ungeklärt" .unknown [otherClaimsSource]
  | _ => .bottom,
  match r.contract with
  | .otherStorage | .carriage | .seaCarriage | .forwarding => .top
  | .unresolved => .fact "Vertragstyp der anderen Forderung ist ungeklärt" .unknown [otherClaimsSource]
  | _ => .bottom,
  .check "Der andere Vertrag wurde ebenfalls mit diesem Einlagerer geschlossen"
    (r.otherCounterparty == r.storage.depositor),
  .fact "Die andere Forderung ist unbestritten" r.undisputed [otherClaimsSource],
  r.possession]

def Review.secured (r : Review) : Guard := .any [r.securesCurrentClaim,r.securesOtherClaim]

def Review.lienReachesAccessory (r : Review) (asset : Asset) : Guard := .all [
  r.secured,
  match asset with
  | .goods => .bottom
  | .insuranceClaim id covers => .all [
    .check "Die Versicherungsforderung ist bezeichnet" (!id.isEmpty),
    .fact "Die Versicherungsforderung betrifft dieses Lagergut" covers [accessoriesSource]]
  | .accompanyingDocument id accompanies => .all [
    .check "Das Begleitpapier ist bezeichnet" (!id.isEmpty),
    .fact "Das Papier begleitet dieses Lagergut" accompanies [accessoriesSource]]]

def Review.endorsedHolderAllowsEnforcement (r : Review) : Guard :=
  match r.holder with
  | .endorsedOrderReceipt legitimate visible knew gross => .all [
    r.secured,
    .fact "Der Inhaber des durch Indossament übertragenen Orderlagerscheins ist legitimiert"
      legitimate [endorsementSource],
    match r.claimKind with
    | .remuneration | .expenses => .top
    | .other => .bottom
    | .unresolved => .fact "Vergütungs- oder Aufwendungscharakter ist ungeklärt" .unknown [endorsementSource],
    .any [
      .fact "Vergütung oder Aufwendung ist aus dem Lagerschein ersichtlich" visible [endorsementSource],
      .fact "Der legitimierte Besitzer kannte die Forderung bei Erwerb" knew [endorsementSource],
      .fact "Bei Erwerb beruhte seine Unkenntnis auf grober Fahrlässigkeit" gross [endorsementSource]]]
  | .none | .ordinary => .bottom
  | .unresolved => .fact "Übertragung oder Inhaberstellung des Orderlagerscheins ist ungeklärt" .unknown [endorsementSource]

def Review.lienPersists (r : Review) : Guard := r.secured

end GermanLegalLean.HGB.StorageLien
