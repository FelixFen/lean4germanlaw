import GermanLegalLean.Statutes.HGB.RegisteredMerchant
import GermanLegalLean.Statutes.HGB.CompanyRegister

namespace GermanLegalLean.HGB.StorageContract

abbrev storageSource := "hgb.467.1.1.custody-and-storage-duty"
abbrev paySource := "hgb.467.2.1.agreed-remuneration"
abbrev applicationSource := "hgb.467.3.1.storage-within-commercial-enterprise"
abbrev supplementarySource := "hgb.467.3.2.supplementary-commercial-transaction-rules"
abbrev exceptionsSource := "hgb.467.3.2.excluded-commercial-transaction-rules"

structure Review where
  warehouse : RegisteredMerchant.Assessment
  storagePartOfBusiness : Evidence
  validStorageContract : Evidence
  good : String
  depositor : String
  agreedRemunerationCents : Option Nat
  deriving Repr

def Review.assessment (r : Review) : CompanyRegister.Assessment :=
  ⟨r.warehouse.operation.business.operator ++ " · " ++ r.good,
    r.warehouse.operation.atTime,r.warehouse.operation.pinnedVersionApplies⟩

def Review.applies (r : Review) : Guard := .all [
  r.warehouse.operation.identityScope applicationSource,
  .fact "Der Lagerhalter betreibt ein Gewerbe" r.warehouse.operation.operatesTrade [applicationSource],
  .fact "Lagerung und Aufbewahrung gehören zu diesem Gewerbebetrieb" r.storagePartOfBusiness [applicationSource]]

def Review.contractScope (r : Review) (source : String) : Guard := .all [
  r.applies,
  .check "Das Gut und der Einlagerer sind bezeichnet"
    (!r.good.isEmpty && !r.depositor.isEmpty),
  .fact "Für dieses Gut besteht zwischen den bezeichneten Parteien ein wirksamer Lagervertrag"
    r.validStorageContract [source]]

def Review.mustStore (r : Review) : Guard := r.contractScope storageSource

def Review.mustPayAgreedRemuneration (r : Review) : Guard := .all [
  r.contractScope paySource,
  match r.agreedRemunerationCents with
  | some amount => .check "Die vereinbarte Vergütung ist positiv" (amount > 0)
  | none => .fact "Eine vereinbarte Vergütung steht noch nicht fest" .unknown [paySource]]

def Review.specialSmallTradeExtension (r : Review) : Guard := .all [
  r.contractScope supplementarySource,
  .deny (r.warehouse.operation.commercialOrganisation supplementarySource),
  .deny (r.warehouse.register.active r.warehouse.operation supplementarySource)]

def excludesExtension (provision : String) : Bool := ["348","349","350"].contains provision

def generalCommercialTransactionProvision (provision : String) : Bool :=
  ["343","344","345","346","347","348","349","350","352","353","354","354a",
    "355","356","357","358","359","360","361","362","363","364","365","365a",
    "366","367","368","369","371","372"].contains provision

def Review.extendsProvision (r : Review) (provision : String) : Guard := .all [
  r.specialSmallTradeExtension,
  .check "Die Norm gehört zum Ersten Abschnitt des Vierten Buches"
    (generalCommercialTransactionProvision provision),
  .check "Die Norm gehört nicht zu den ausgenommenen §§ 348 bis 350 HGB"
    (!excludesExtension provision)]

def Review.excludedFromExtension (r : Review) (provision : String) : Guard := .all [
  r.specialSmallTradeExtension,
  .check "Die ergänzende Anwendung dieser Vorschrift ist nach § 467 Abs. 3 ausgenommen"
    (excludesExtension provision)]

end GermanLegalLean.HGB.StorageContract
