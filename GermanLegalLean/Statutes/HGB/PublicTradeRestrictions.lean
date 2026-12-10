import GermanLegalLean.Statutes.HGB.RegisteredMerchant
import GermanLegalLean.Statutes.HGB.AgriculturalMerchants
import GermanLegalLean.Statutes.HGB.CommercialCompanies

namespace GermanLegalLean.HGB.PublicTradeRestrictions

open BGB (Branch Package PackageCase)

abbrev source := "hgb.7.1.public-law-restrictions-leave-merchant-rules-unaffected"

inductive Restriction where
  | excluded (legalBasis : String) (appliesToThisBusiness : Evidence)
  | conditional (legalBasis : String) (appliesToThisBusiness : Evidence)
  | none | unknown | disputed
  deriving Repr

def Restriction.established : Restriction → Guard
  | .excluded basis applicable | .conditional basis applicable => .all [
    .check "Die öffentlich-rechtliche Grundlage ist bezeichnet" (!basis.isEmpty),
    .fact "Die Vorschrift beschränkt den Gewerbebetrieb dieses Unternehmens am Stichtag" applicable [source]]
  | .none => .bottom
  | .unknown => .fact "Einschlägige öffentlich-rechtliche Beschränkung" .unknown [source]
  | .disputed => .fact "Die öffentlich-rechtliche Beschränkung ist streitig" .disputed [source]

inductive MerchantBasis where
  | ordinary (review : RegisteredMerchant.Assessment)
  | agricultural (review : AgriculturalMerchants.Assessment)
  | company (review : CommercialCompanies.Assessment)
  | otherStatutoryBasis (operation : CommercialBusiness.Assessment) (legalBasis : String)
      (merchantRulesOtherwiseApply : Evidence)
  deriving Repr

def MerchantBasis.operation : MerchantBasis → CommercialBusiness.Assessment
  | .ordinary review => review.operation
  | .agricultural review => review.operation
  | .company review => review.operation
  | .otherStatutoryBasis operation .. => operation

def MerchantBasis.support : MerchantBasis → Guard
  | .ordinary review => review.merchant
  | .agricultural review => review.merchantByRegistration
  | .company review => .any [review.companyRules, review.statutoryRightsAndDuties]
  | .otherStatutoryBasis _ basis established => .all [
    .check "Die anderweitige handelsrechtliche Grundlage ist bezeichnet" (!basis.isEmpty),
    .fact "Ohne die öffentlich-rechtliche Beschränkung sind die einschlägigen kaufmännischen Grundvoraussetzungen erfüllt"
      established [source]]

structure Assessment where
  basis : MerchantBasis
  restriction : Restriction := .unknown
  deriving Repr

def Assessment.merchantRulesRemainApplicable (a : Assessment) : Guard := .all [
  a.basis.operation.identityScope source, a.basis.support, a.restriction.established]

def Assessment.finding (a : Assessment) : Branch String :=
  let operation := a.basis.operation
  let subject := operation.business.operator ++ " · " ++ operation.business.id
  let result := a.merchantRulesRemainApplicable
  ⟨"public-restriction-leaves-merchant-rules-applicable",[source],subject,
    "Die öffentlich-rechtliche Beschränkung lässt die Anwendung der kaufmännischen HGB-Vorschriften unberührt",
    result, if result.established then operation.atTime.tick? else none⟩

namespace Examples

open RegisteredMerchant.Examples (registered unregistered)
open CommercialBusiness.Examples (establishedTrade)

def excluded : Assessment :=
  ⟨.ordinary ⟨establishedTrade,.unknown,none⟩,.excluded "Bezeugte öffentlich-rechtliche Untersagungsgrundlage" .yes⟩
def conditional : Assessment :=
  ⟨.ordinary registered,.conditional "Bezeugte öffentlich-rechtliche Erlaubnisvoraussetzung" .yes⟩
def agriculture : Assessment := { conditional with basis := .agricultural AgriculturalMerchants.Examples.registeredFarm }
def company : Assessment := { excluded with basis := .company CommercialCompanies.Examples.qualified }
def noIndependentStatus : Assessment := { conditional with basis := .ordinary unregistered }
def unresolvedStatus : Assessment :=
  { conditional with basis := .ordinary { unregistered with register := .unknown } }
def foreignRestriction : Assessment :=
  { conditional with restriction := .conditional "Behördliche Voraussetzung für ein anderes Gewerbe" .no }

theorem prohibition_and_authorisation_conditions_leave_the_merchant_routes_applicable :
    excluded.merchantRulesRemainApplicable.established ∧
    conditional.merchantRulesRemainApplicable.established ∧
    agriculture.merchantRulesRemainApplicable.established ∧
    company.merchantRulesRemainApplicable.established := by decide

theorem the_public_restriction_does_not_establish_the_antecedent :
    noIndependentStatus.merchantRulesRemainApplicable.established false ∧
    !unresolvedStatus.merchantRulesRemainApplicable.established ∧
    !unresolvedStatus.merchantRulesRemainApplicable.established false ∧
    foreignRestriction.merchantRulesRemainApplicable.established false := by decide

private def demo (id description : String) (a : Assessment) : PackageCase :=
  ⟨"hgb-public-trade-" ++ id,description,[a.finding],a.basis.operation.atTime.tick?,[],
    ["Die kaufmännische Rechtsgrundlage und die gewerberechtliche Erlaubnis sind eigenständig zu beurteilen."]⟩

def cases : List PackageCase := [
  demo "prohibited-operation" "Der betriebene Handelsgewerbezweig unterliegt einer öffentlich-rechtlichen Untersagung." excluded,
  demo "conditional-permission" "Der eingetragene Betrieb unterliegt einer öffentlich-rechtlichen Erlaubnisvoraussetzung." conditional,
  demo "agricultural-entry" "Der nach § 3 eingetragene Betrieb unterliegt einer öffentlich-rechtlichen Erlaubnisvoraussetzung." agriculture,
  demo "commercial-company" "Der Handelsgesellschaft ist der konkrete Gewerbebetrieb öffentlich-rechtlich untersagt." company,
  demo "no-independent-status" "Für den geprüften Betrieb ist nach §§ 1–2 keine Kaufmannseigenschaft belegt." noIndependentStatus,
  demo "unknown-entry" "Ob der Betrieb aufgrund einer Eintragung Kaufmann ist, bleibt offen." unresolvedStatus,
  demo "another-business" "Die bezeichnete öffentlich-rechtliche Beschränkung betrifft einen anderen Betrieb." foreignRestriction
]

end Examples

def package : Package := ⟨"public-trade-restrictions","Öffentlich-rechtliche Gewerbebeschränkungen nach § 7 HGB",Examples.cases⟩

end GermanLegalLean.HGB.PublicTradeRestrictions
