import GermanLegalLean.Statutes.HGB.WarehouseConsumerDeviations

namespace GermanLegalLean.HGB.WarehouseConsumerDeviations
namespace Examples

def assessment : CompanyRegister.Assessment := ⟨"Lagervertrag LT-475h",⟨date("2026-09-10"),0⟩,.yes⟩
def consumer : Depositor := ⟨"Elena",.yes,.yes⟩
def shorten : Agreement := ⟨assessment,consumer,"V-23",.yes,.limitation,.shorterLimitation 365 90⟩
def extended : Agreement := { shorten with impact := .shorterLimitation 365 540 }
def unchanged : Agreement := { shorten with impact := .shorterLimitation 365 365 }
def excludesCompensation : Agreement :=
  { shorten with rule := .receiptLossLiability, impact := .reducedCompensation 100_000 0 }
def enhancedCompensation : Agreement := { excludesCompensation with impact := .reducedCompensation 100_000 120_000 }
def businessUse : Agreement := { shorten with depositor := { consumer with predominantlyPrivatePurpose := .no } }
def legalEntity : Agreement := { shorten with depositor := { consumer with naturalPerson := .no } }
def purposeOpen : Agreement := { shorten with depositor := { consumer with predominantlyPrivatePurpose := .unknown } }
def otherRule : Agreement := { shorten with rule := .other, impact := .otherImpact .yes }
def otherContract : Agreement := { shorten with affectsDepositorAgreement := .no }
def unknownImpact : Agreement := { shorten with impact := .otherImpact .unknown }

theorem consumer_depositor_is_protected_on_both_subjects :
    shorten.prohibitedDeviation.established ∧ excludesCompensation.prohibitedDeviation.established ∧
    legalEntity.prohibitedDeviation.established false ∧ businessUse.prohibitedDeviation.established false ∧
    !(purposeOpen.prohibitedDeviation.established || purposeOpen.prohibitedDeviation.established false) := by decide

theorem clause_must_affect_protected_rule_and_worsen_position_in_this_agreement :
    unchanged.prohibitedDeviation.established false ∧ extended.prohibitedDeviation.established false ∧
    enhancedCompensation.prohibitedDeviation.established false ∧ otherRule.prohibitedDeviation.established false ∧
    otherContract.prohibitedDeviation.established false ∧
    !(unknownImpact.prohibitedDeviation.established || unknownImpact.prohibitedDeviation.established false) := by decide

def row (id details : String) (a : Agreement) : BGB.PackageCase :=
  ⟨"hgb-warehouse-consumer-deviations-" ++ id,details,[
    a.assessment.finding protectedSource [protectedSource] "Die für den Verbraucher nachteilige Abweichung ist nach § 475h HGB ausgeschlossen"
      a.prohibitedDeviation],a.assessment.asOf.tick?,[],[]⟩

def cases : List BGB.PackageCase := [
  row "consumer-shortening" "Eine natürliche Person lagert überwiegend für private Zwecke. Der Vertrag verkürzt die berechnete gesetzliche Verjährungsfrist." shorten,
  row "consumer-extension" "Die berechnete Verjährungsfrist wird zugunsten der Verbraucherin verlängert." extended,
  row "unchanged-limitation" "Die vereinbarte Verjährungsfrist entspricht der berechneten gesetzlichen Frist." unchanged,
  row "exclusion-of-receipt-liability" "Die Vereinbarung schließt die Haftung des Lagerhalters aus § 475e Abs. 4 HGB aus." excludesCompensation,
  row "enhanced-receipt-liability" "Die Vereinbarung sieht einen höheren Ersatzbetrag für Verlust durch Auslieferung ohne Rückgabe vor." enhancedCompensation,
  row "business-depositor" "Der Einlagerer handelt bei Abschluss des Lagervertrags überwiegend für sein Gewerbe." businessUse,
  row "corporate-depositor" "Der Einlagerer ist eine juristische Person." legalEntity,
  row "mixed-use-open" "Die Zwecke der Einlagerung sind sowohl privat als auch gewerblich. Der Schwerpunkt steht noch nicht fest." purposeOpen,
  row "outside-protected-rules" "Die nachteilige Abrede betrifft eine andere Vorschrift als §§ 475a und 475e Abs. 4 HGB." otherRule,
  row "unrelated-contract" "Die Vereinbarung gehört zu einem anderen Lagervertrag." otherContract,
  row "disadvantage-open" "Ob sich die Abweichung im konkreten Fall nachteilig auswirkt, ist ungeklärt." unknownImpact
]

end Examples

def package : BGB.Package :=
  ⟨"warehouse-consumer-deviations","Schutz des Verbrauchers bei abweichenden Vereinbarungen nach § 475h HGB",Examples.cases⟩

end GermanLegalLean.HGB.WarehouseConsumerDeviations
