import GermanLegalLean.Statutes.HGB.TradeUsage
import GermanLegalLean.Statutes.HGB.CommercialTransactionCases

namespace GermanLegalLean.HGB.TradeUsage
namespace Examples

def base : Review :=
  ⟨CommercialTransaction.Examples.relatedAct, CommercialTransaction.Examples.merchant,
    CommercialTransaction.Examples.secondMerchant, .act, ⟨.yes,.yes,.yes,.yes,.yes⟩, .no, .no⟩
def omission : Review := { base with conduct := .omission }
def privateParty : Review := { base with first := CommercialTransaction.Examples.privateMerchant }
def nonMerchant : Review := { base with second := CommercialTransaction.Examples.customer }
def oneFirm : Review := { base with second := base.first }
def specialAgreement : Review := { base with contraryAgreement := .yes }
def mandatoryLaw : Review := { base with conflictsWithMandatoryLaw := .yes }
def contractOnly : Review :=
  { base with usage := { base.usage with voluntarilyObservedWithoutAgreement := .no } }
def wrongMarket : Review := { base with usage := { base.usage with appliesToTradeCircle := .no } }
def unequalUsage : Review := { base with usage := { base.usage with uniformPractice := .disputed } }
def openConduct : Review := { base with conduct := .unresolved }

set_option maxHeartbeats 600000

theorem practice_guides_acts_and_omissions_between_merchants :
    base.takesAccountOfUsage.established ∧ omission.takesAccountOfUsage.established ∧
    privateParty.takesAccountOfUsage.established false ∧ nonMerchant.takesAccountOfUsage.established false ∧
    oneFirm.takesAccountOfUsage.established false := by decide

theorem practice_requires_relevant_traffic_and_cannot_override_agreement_or_mandatory_law :
    contractOnly.takesAccountOfUsage.established false ∧ wrongMarket.takesAccountOfUsage.established false ∧
    specialAgreement.appliesToConduct.established ∧ specialAgreement.takesAccountOfUsage.established false ∧
    mandatoryLaw.takesAccountOfUsage.established false := by decide

theorem unresolved_practice_or_conduct_leaves_the_result_open :
    !(unequalUsage.takesAccountOfUsage.established || unequalUsage.takesAccountOfUsage.established false) ∧
    !(openConduct.takesAccountOfUsage.established || openConduct.takesAccountOfUsage.established false) := by decide

private def row (id details : String) (r : Review) : BGB.PackageCase :=
  let check := r.deal.assessment
  ⟨"hgb-trade-usage-" ++ id, details, [
    check.finding usageSource [usageSource] "Der einschlägige Handelsbrauch ist nach § 346 HGB zu berücksichtigen"
      r.takesAccountOfUsage], check.asOf.tick?, [], []⟩

def cases : List BGB.PackageCase := [
  row "positive-conduct" "Zwei Kaufleute verwenden im Handel eine gefestigte Übung bei der Abnahme." base,
  row "omission" "Zwei Kaufleute bemessen die Bedeutung einer unterlassenen Versandmeldung nach einer gefestigten Übung." omission,
  row "private-party" "Bei einem Kaufmann betrifft der Vorgang den privaten Bereich." privateParty,
  row "non-merchant" "Der andere Beteiligte besitzt keine Kaufmannseigenschaft." nonMerchant,
  row "one-party" "Interne Vorgänge betreffen nur denselben Unternehmensträger." oneFirm,
  row "individual-agreement" "Eine vorrangige Individualabrede bestimmt den Vorgang abweichend." specialAgreement,
  row "mandatory-law" "Für den geprüften Vorgang geht zwingendes Gesetzesrecht vor." mandatoryLaw,
  row "contract-only" "Die Praxis beruht ausschließlich auf den Vertragsbestimmungen der beteiligten Firmen." contractOnly,
  row "different-market" "Die Praxis ist nur in einem anderen Verkehrskreis gefestigt." wrongMarket,
  row "uniformity-disputed" "Die Einheitlichkeit der Verkehrsübung ist zwischen den Parteien weiter streitig." unequalUsage,
  row "conduct-open" "Die auszulegende Handlung oder Unterlassung ist noch ungeklärt." openConduct
]

end Examples

def package : BGB.Package := ⟨"trade-usage", "Handelsbrauch nach § 346 HGB", Examples.cases⟩

end GermanLegalLean.HGB.TradeUsage
