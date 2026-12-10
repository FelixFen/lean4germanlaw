import GermanLegalLean.Statutes.HGB.RegisteredMerchant

namespace GermanLegalLean.HGB.AgriculturalMerchants

open BGB (Branch Package PackageCase)
open CommercialBusiness (Business)
open RegisteredMerchant (RegisterFile)

abbrev exceptionSource := "hgb.3.1.1.section-one-excluded-for-agriculture-and-forestry"
abbrev registrationSource := "hgb.3.2.1.registration-route-for-organised-agriculture"
abbrev deletionSource := "hgb.3.2.1.deletion-subject-to-general-rules"
abbrev ancillarySource := "hgb.3.3.1.corresponding-treatment-of-ancillary-business"

inductive OperationKind where
  | primary (operatedAgricultureOrForestry : Evidence)
  | ancillary (mainOperation : Business) (mainOperated : Evidence) (connectedOnlyAsAncillary : Evidence)
  | other | unknown | disputed
  deriving Repr

structure Assessment where
  operation : CommercialBusiness.Assessment
  kind : OperationKind := .unknown
  register : RegisterFile := .unknown
  registeredUnderAgriculturalRoute : Evidence := .unknown
  deriving Repr

def Assessment.ancillary (a : Assessment) : Guard :=
  match a.kind with
  | .ancillary main operated connected => .all [
    a.operation.identityScope ancillarySource,
    .check "Hauptbetrieb und Nebengewerbe sind getrennt bezeichnet"
      (!main.id.isEmpty && !main.operator.isEmpty && main.id != a.operation.business.id),
    .fact "Der bezeichnete Hauptbetrieb ist ein betriebener Land- oder Forstwirtschaftsbetrieb" operated [ancillarySource],
    .fact "Das zugeordnete Unternehmen ist rechtlich nur ein Nebengewerbe dieses Hauptbetriebs" connected [ancillarySource],
    .fact "Das bezeichnete Nebengewerbe wird betrieben" a.operation.operatesTrade [ancillarySource]]
  | .unknown => .fact "Einordnung als verbundenes Nebengewerbe" .unknown [ancillarySource]
  | .disputed => .fact "Einordnung als verbundenes Nebengewerbe ist streitig" .disputed [ancillarySource]
  | _ => .bottom

def Assessment.excludesSectionOne (a : Assessment) : Guard :=
  match a.kind with
  | .primary operated => .all [
    a.operation.identityScope exceptionSource,
    .fact "Der bezeichnete Betrieb wird land- oder forstwirtschaftlich betrieben" operated [exceptionSource]]
  | .ancillary .. => a.ancillary
  | .other => .bottom
  | .unknown => .fact "Land- oder forstwirtschaftlicher Betrieb oder zugehöriges Nebengewerbe" .unknown [exceptionSource]
  | .disputed => .fact "Einordnung des Betriebs ist streitig" .disputed [exceptionSource]

def Assessment.registrationAvailable (a : Assessment) : Guard := .all [
  a.excludesSectionOne,
  .fact "Der Betrieb erfordert nach Art und Umfang eine kaufmännische Einrichtung"
    a.operation.requiresCommercialOrganisation [registrationSource]]

def Assessment.merchantByRegistration (a : Assessment) : Guard := .all [
  a.operation.identityScope registrationSource,
  a.register.active a.operation registrationSource,
  .fact "Die wirksame Eintragung dieser Firma beruht auf dem Eintragungsweg nach § 3 Abs. 2 oder 3"
    a.registeredUnderAgriculturalRoute [registrationSource]]

def Assessment.generalDeletionRulesApply (a : Assessment) : Guard :=
  a.merchantByRegistration

def Assessment.findings (a : Assessment) : List (Branch String) :=
  let subject := a.operation.business.operator ++ " · " ++ a.operation.business.id
  let eventTime := a.operation.atTime.tick?
  let finding (id source outcome : String) (guard : Guard) : Branch String :=
    ⟨id,[source],subject,outcome,guard,if guard.established then eventTime else none⟩
  [finding "section-one-excluded-for-agriculture" exceptionSource "§ 1 ist auf den Betrieb nicht anzuwenden" a.excludesSectionOne,
   finding "agricultural-registration-available" registrationSource "Die Eintragung nach §§ 2 und 3 steht dem Betrieb offen" a.registrationAvailable,
   finding "agricultural-merchant-by-registration" registrationSource "Der Betrieb erlangt die Kaufmannseigenschaft durch die einschlägige Eintragung"
     a.merchantByRegistration,
   finding "agricultural-company-deletion-under-general-rules" deletionSource
     "Die Löschung der eingetragenen Firma richtet sich nach den allgemeinen Vorschriften für kaufmännische Firmen" a.generalDeletionRulesApply,
   finding "agricultural-rules-for-ancillary-business" ancillarySource "Absätze 1 und 2 gelten für das verbundene Nebengewerbe entsprechend"
     a.ancillary]

namespace Examples

open CommercialBusiness.Examples (evaluation establishedTrade)

def farm : CommercialBusiness.Assessment :=
  { establishedTrade with business := ⟨"Forstbetrieb H3","Helena Forst"⟩, ordinaryTradeRulesApply := .no }

def farmEntry : RegisteredMerchant.Entry :=
  { RegisteredMerchant.Examples.entry with business := farm.business, firm := "Helena Forst e.K.", registerId := "HRA 4223" }

def registeredFarm : Assessment := ⟨farm,.primary .yes,.recorded farmEntry,.yes⟩
def unregisteredFarm : Assessment := { registeredFarm with register := .absent .yes, registeredUnderAgriculturalRoute := .no }
def smallFarm : Assessment := { unregisteredFarm with operation := { farm with requiresCommercialOrganisation := .no } }
def downsizedFarm : Assessment := { registeredFarm with operation := { farm with requiresCommercialOrganisation := .no } }
def unknownScale : Assessment := { registeredFarm with operation := { farm with requiresCommercialOrganisation := .unknown } }

def ancillaryShop : Assessment :=
  let shop := { farm with business := ⟨"Forstladen H4","Helena Forst"⟩ }
  let entry := { farmEntry with business := shop.business, firm := "Forstladen e.K.", registerId := "HRA 4224" }
  ⟨shop,.ancillary farm.business .yes .yes,.recorded entry,.yes⟩

def unrelatedShop : Assessment := { ancillaryShop with kind := .ancillary farm.business .yes .no, registeredUnderAgriculturalRoute := .no }

theorem agricultural_operation_excludes_the_ordinary_route :
    registeredFarm.excludesSectionOne.established ∧
    smallFarm.excludesSectionOne.established ∧
    !({ registeredFarm with kind := .unknown } : Assessment).excludesSectionOne.established ∧
    ({ registeredFarm with kind := .other } : Assessment).excludesSectionOne.established false := by decide

theorem agricultural_registration_and_deletion_use_the_identified_entry :
    unregisteredFarm.registrationAvailable.established ∧
    unregisteredFarm.merchantByRegistration.established false ∧
    registeredFarm.merchantByRegistration.established ∧
    registeredFarm.generalDeletionRulesApply.established ∧
    smallFarm.registrationAvailable.established false ∧
    downsizedFarm.registrationAvailable.established false ∧ downsizedFarm.generalDeletionRulesApply.established ∧
    !unknownScale.registrationAvailable.established ∧ !unknownScale.registrationAvailable.established false := by decide

theorem corresponding_rules_require_the_actual_ancillary_relationship :
    ancillaryShop.ancillary.established ∧ ancillaryShop.excludesSectionOne.established ∧
    ancillaryShop.merchantByRegistration.established ∧ ancillaryShop.generalDeletionRulesApply.established ∧
    unrelatedShop.ancillary.established false ∧ unrelatedShop.merchantByRegistration.established false := by decide

private def demo (id description : String) (a : Assessment) : PackageCase :=
  ⟨"hgb-agricultural-" ++ id,description,a.findings,evaluation.tick?,[],
    ["Die Löschung nach den allgemeinen Vorschriften verlangt eine eigene Prüfung."]⟩

def cases : List PackageCase := [
  demo "registered" "Der kaufmännisch organisierungsbedürftige Forstbetrieb ist eingetragen." registeredFarm,
  demo "unregistered" "Der Forstbetrieb erfordert eine kaufmännische Einrichtung. Ein Registereintrag besteht noch nicht." unregisteredFarm,
  demo "small-farm" "Der nicht eingetragene Forstbetrieb erfordert nach Art und Umfang keine kaufmännische Einrichtung." smallFarm,
  demo "downsized-farm" "Der ehemals größere Forstbetrieb ist auf dem besonderen Eintragungsweg weiterhin wirksam eingetragen." downsizedFarm,
  demo "scale-open" "Art und Umfang des Forstbetriebs sind noch nicht hinreichend beurteilt." unknownScale,
  demo "ancillary" "Der eingetragene Laden ist nur ein Nebengewerbe des betriebenen Forstbetriebs." ancillaryShop,
  demo "unrelated" "Die rechtlich maßgebliche Verbindung des Ladens mit dem Forstbetrieb ist ausdrücklich widerlegt." unrelatedShop
]

end Examples

def package : Package := ⟨"agricultural-merchants","Land- und Forstwirtschaft und Nebengewerbe nach § 3 HGB",Examples.cases⟩

end GermanLegalLean.HGB.AgriculturalMerchants
