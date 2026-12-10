import GermanLegalLean.Statutes.HGB.CommercialFirmCases

namespace GermanLegalLean.HGB.FirmTransferWithBusiness

open BGB (PackageCase)

abbrev source := "hgb.23.1.prohibition-of-isolated-firm-transfer"

inductive Disposition where
  | transferOfFirmRights
  | temporaryLimitedPermission
  | transferOfOtherIdentifier
  | unresolved
  deriving Repr

def Disposition.alienatesFirm (d : Disposition) : Guard :=
  match d with
  | .transferOfFirmRights =>
    .fact "Gegenstand des Geschäfts ist die Übertragung des Rechts an der Firma" .yes [source]
  | .temporaryLimitedPermission =>
    .fact "Die Gestattung der Nutzung überträgt das Recht an der Firma" .no [source]
  | .transferOfOtherIdentifier =>
    .fact "Der übertragene Gegenstand ist das Recht an der Firma" .no [source]
  | .unresolved =>
    .fact "Ob die Vereinbarung das Recht an der Firma überträgt, ist noch ungeklärt" .unknown [source]

inductive BusinessBundle where
  | transferred (businessId : String) (newHolder : String) (includesOperatingCore : Evidence)
  | retained | unresolved
  deriving Repr

structure FirmDisposition where
  firm : CommercialFirm.Assessment
  intendedRecipient : String
  disposition : Disposition
  bundle : BusinessBundle
  deriving Repr

def FirmDisposition.transfersBusinessWithFirm (a : FirmDisposition) : Guard :=
  match a.bundle with
  | .transferred business buyer core => .all [
    .check "Das übertragene Geschäft ist genau das unter dieser Firma geführte Handelsgeschäft"
      (business == a.firm.operation.business.id),
    .check "Handelsgeschäft und Firma haben denselben Erwerber" (buyer == a.intendedRecipient),
    .fact "Die Übertragung umfasst den Kern des betriebenen Handelsgeschäfts" core [source]]
  | .retained => .fact "Das Handelsgeschäft wird zusammen mit der Firma übertragen" .no [source]
  | .unresolved => .fact "Die Mitübertragung des konkreten Handelsgeschäfts ist noch ungeklärt" .unknown [source]

def FirmDisposition.isolatedTransferProhibited (a : FirmDisposition) : Guard := .all [
  a.firm.isFirm,
  .check "Der vorgesehene Erwerber ist bezeichnet und vom bisherigen Träger der Firma verschieden"
    (!a.intendedRecipient.isEmpty && a.intendedRecipient != a.firm.operation.business.operator),
  a.disposition.alienatesFirm,
  .deny a.transfersBusinessWithFirm]

namespace Examples

def adopter := CommercialFirm.Examples.adopted
def holder := adopter.operation.business
def isolated : FirmDisposition :=
  ⟨adopter,"Erwerber Nord",.transferOfFirmRights,.retained⟩
def together : FirmDisposition :=
  { isolated with bundle := .transferred holder.id isolated.intendedRecipient .yes }
def otherOperation : FirmDisposition :=
  { isolated with bundle := .transferred "Fremder Betrieb" isolated.intendedRecipient .yes }
def otherAcquirer : FirmDisposition :=
  { isolated with bundle := .transferred holder.id "Erwerber Süd" .yes }
def inventoryOnly : FirmDisposition :=
  { isolated with bundle := .transferred holder.id isolated.intendedRecipient .no }
def isolatedBrand : FirmDisposition :=
  { isolated with disposition := .transferOfOtherIdentifier, firm := CommercialFirm.Examples.branding }
def transitionalPermission : FirmDisposition :=
  { isolated with disposition := .temporaryLimitedPermission }
def unclearDeal : FirmDisposition := { isolated with bundle := .unresolved }
def unclearType : FirmDisposition := { isolated with disposition := .unresolved }
def sameHolder : FirmDisposition := { isolated with intendedRecipient := holder.operator }

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

theorem a_firm_cannot_be_alienated_separately_from_the_business_it_identifies :
    isolated.isolatedTransferProhibited.established ∧ together.isolatedTransferProhibited.established false ∧
    otherOperation.isolatedTransferProhibited.established ∧ otherAcquirer.isolatedTransferProhibited.established ∧
    inventoryOnly.isolatedTransferProhibited.established ∧ isolatedBrand.isolatedTransferProhibited.established false ∧
    transitionalPermission.isolatedTransferProhibited.established false ∧
    sameHolder.isolatedTransferProhibited.established false ∧
    !(unclearDeal.isolatedTransferProhibited.established || unclearDeal.isolatedTransferProhibited.established false) ∧
    !(unclearType.isolatedTransferProhibited.established || unclearType.isolatedTransferProhibited.established false) := by decide

private def row (id details : String) (a : FirmDisposition) : PackageCase :=
  let operation := a.firm.operation
  let assessment : CompanyRegister.Assessment := ⟨operation.business.operator,operation.atTime,operation.pinnedVersionApplies⟩
  ⟨"hgb-firm-transfer-" ++ id,details,
    [assessment.finding source [source] "Die isolierte Veräußerung der Firma ist nach § 23 HGB unzulässig" a.isolatedTransferProhibited],
    operation.atTime.tick?,[],[]⟩

def cases : List PackageCase := [
  row "firm-only" "Der Inhaber veräußert den Firmennamen und behält das Handelsgeschäft." isolated,
  row "firm-and-associated-business" "Die Firma wird mit dem Handelsgeschäft an dieselbe Person veräußert." together,
  row "different-business-bundled" "Eine andere Niederlassung ohne Zuordnung zur geprüften Firma soll übertragen werden." otherOperation,
  row "different-recipients" "Der Erwerber der Firma und der Erwerber des zugehörigen Handelsgeschäfts sind verschieden." otherAcquirer,
  row "inventory-without-business" "Mit der Firma wechseln einzelne Vermögensgegenstände ohne den Kern des betriebenen Geschäfts." inventoryOnly,
  row "other-identifier" "Gegenstand der Übertragung ist ein reines Produktkennzeichen." isolatedBrand,
  row "temporary-winding-down-permission" "Der Erwerber gestattet eine vorübergehende Nutzung zur Abwicklung ohne Übertragung des Firmenrechts." transitionalPermission,
  row "bundle-open" "Ob das unter dieser Firma geführte Handelsgeschäft mitübertragen wird, bleibt offen." unclearDeal,
  row "type-unresolved" "Die Vereinbarung lässt offen, ob das Recht übertragen oder seine Nutzung gestattet werden soll." unclearType,
  row "same-trader" "Eine interne Neuordnung lässt den Inhaber des Handelsgeschäfts und der Firma unverändert." sameHolder
]

end Examples

def package : BGB.Package :=
  ⟨"firm-transfer-with-business","Bindung der Handelsfirma an das Handelsgeschäft nach § 23 HGB",Examples.cases⟩

end GermanLegalLean.HGB.FirmTransferWithBusiness
