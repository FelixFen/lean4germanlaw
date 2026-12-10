import GermanLegalLean.Statutes.HGB.AgriculturalMerchants
import GermanLegalLean.Statutes.HGB.CommercialCompanies
import GermanLegalLean.Statutes.HGB.CompanyRegister

namespace GermanLegalLean.HGB.CommercialFirm

open BGB.AvoidanceGrounds (Moment Observation)
open CommercialBusiness (Business)
open RegisteredMerchant (Entry RegisterFile)

abbrev definitionSource := "hgb.17.1.1.firm-is-the-merchants-business-and-signature-name"
abbrev plaintiffSource := "hgb.17.2.1.merchant-may-sue-under-the-firm"
abbrev defendantSource := "hgb.17.2.1.merchant-may-be-sued-under-the-firm"

inductive MerchantBasis where
  | ordinary
  | elective (register : RegisterFile)
  | agricultural (kind : AgriculturalMerchants.OperationKind) (register : RegisterFile)
      (registeredUnderAgriculturalRoute : Evidence)
  | company (commercialCompany : Evidence) (statutory : Option CommercialCompanies.StatutoryClassification)
  | excluded | unresolved
  deriving Repr

def MerchantBasis.establishes (basis : MerchantBasis) (operation : CommercialBusiness.Assessment)
    (source : String) : Guard :=
  match basis with
  | .ordinary => operation.merchant
  | .elective register => RegisteredMerchant.Assessment.merchant ⟨operation, register, none⟩
  | .agricultural kind register route =>
    AgriculturalMerchants.Assessment.merchantByRegistration ⟨operation, kind, register, route⟩
  | .company isCommercialCompany statutory =>
    let classification : CommercialCompanies.Assessment := ⟨operation, isCommercialCompany, statutory⟩
    .any [classification.companyRules, classification.statutoryRightsAndDuties]
  | .excluded => .fact "Kaufmannseigenschaft des bezeichneten Unternehmensträgers" .no [source]
  | .unresolved => .fact "Kaufmannseigenschaft des bezeichneten Unternehmensträgers" .unknown [source]

inductive NameEvidence where
  | register (entry : Entry)
  | adoption (forBusinessAndSignature : Evidence) (started : Observation) (ceased : Observation)
  | promotionalOnly | unresolved
  deriving Repr

structure Assessment where
  operation : CommercialBusiness.Assessment
  merchantBasis : MerchantBasis
  name : String
  nameEvidence : NameEvidence
  deriving Repr

def Assessment.recognizedName (a : Assessment) (source : String) : Guard := .all [
  a.operation.identityScope source,
  .check "Die untersuchte Bezeichnung enthält einen Namen" (!a.name.toList.all Char.isWhitespace),
  match a.nameEvidence with
  | .register entry => .all [
    .check "Der Registerauszug betrifft genau den Namen dieses Unternehmensträgers"
      (entry.business == a.operation.business && entry.firm == a.name),
    entry.active a.operation source]
  | .adoption adopted started ceased => .all [
    .fact "Der Kaufmann führt diese Bezeichnung als Geschäfts- und Unterschriftsnamen" adopted [source],
    started.seen a.operation.atTime "Beginn der nachgewiesenen Namensführung" [source],
    .deny (ceased.seen a.operation.atTime "Namensführung ist bereits beendet" [source])]
  | .promotionalOnly => .fact "Die Bezeichnung hat Namensfunktion für den Unternehmensträger" .no [source]
  | .unresolved => .fact "Die Zuordnung als Geschäfts- und Unterschriftsname ist festgestellt" .unknown [source]]

def Assessment.isFirm (a : Assessment) : Guard := .all [
  a.recognizedName definitionSource,
  a.merchantBasis.establishes a.operation definitionSource]

inductive Side where
  | plaintiff | defendant
  deriving BEq, Repr

structure ProceedingDesignation where
  firm : Assessment
  side : Side
  nameStated : String
  party : Business
  identifiesPartyFromRecord : Evidence := .unknown
  deriving Repr

def ProceedingDesignation.underFirm (p : ProceedingDesignation) (side : Side) : Guard :=
  let source := if side == .plaintiff then plaintiffSource else defendantSource
  .all [
    p.firm.isFirm,
    .check "Die Parteibezeichnung betrifft die geprüfte Prozessseite" (p.side == side),
    .check "Die verwendete Firma bezeichnet in diesem Verfahren ihren Unternehmensträger"
      (p.nameStated == p.firm.name && p.party == p.firm.operation.business),
    .fact "Der Träger der Firma ist aus der Klageschrift und den Unterlagen eindeutig bestimmbar"
      p.identifiesPartyFromRecord [source]]

def ProceedingDesignation.suesUnderFirm (p : ProceedingDesignation) : Guard := p.underFirm .plaintiff

def ProceedingDesignation.suedUnderFirm (p : ProceedingDesignation) : Guard := p.underFirm .defendant

end GermanLegalLean.HGB.CommercialFirm
