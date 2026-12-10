import GermanLegalLean.Statutes.HGB.CommercialLocalStandards
import GermanLegalLean.Statutes.HGB.CommercialTransactionEffectsCases

namespace GermanLegalLean.HGB.CommercialLocalStandards
namespace Examples

open CommercialTransactionEffects.Examples (unilateral)

def measure : Review := ⟨unilateral,"Leistungsort A",.measure,.yes⟩
def weight : Review := { measure with dimension := .weight }
def currency : Review := { measure with dimension := .currency }
def timeReckoning : Review := { measure with dimension := .timeReckoning }
def distance : Review := { measure with dimension := .distance }
def other : Review := { measure with dimension := .other }
def dimensionOpen : Review := { measure with dimension := .unresolved }
def explicitTerms : Review := { measure with interpretationInDoubt := .no }

def measureStandard : LocalStandard := ⟨measure.performancePlace,.measure,"Liter",.yes⟩
def weightStandard : LocalStandard := { measureStandard with dimension := .weight, value := "Kilogramm" }
def currencyStandard : LocalStandard := { measureStandard with dimension := .currency, value := "Euro" }
def timeStandard : LocalStandard := { measureStandard with dimension := .timeReckoning, value := "Ortszeit" }
def distanceStandard : LocalStandard := { measureStandard with dimension := .distance, value := "Kilometer" }
def otherStandard : LocalStandard := { measureStandard with dimension := .other, value := "Blau" }
def unresolvedStandard : LocalStandard := { measureStandard with dimension := .unresolved }
def wrongPlace : LocalStandard := { measureStandard with place := "Leistungsort B" }
def disputedStandard : LocalStandard := { measureStandard with inForceThere := .disputed }
def obsoleteStandard : LocalStandard := { measureStandard with inForceThere := .no }

set_option maxHeartbeats 600000

theorem all_five_statutory_dimensions_follow_local_standards_in_doubt :
    (measure.matchesLocalStandard measureStandard "Liter").established ∧
    (weight.matchesLocalStandard weightStandard "Kilogramm").established ∧
    (currency.matchesLocalStandard currencyStandard "Euro").established ∧
    (timeReckoning.matchesLocalStandard timeStandard "Ortszeit").established ∧
    (distance.matchesLocalStandard distanceStandard "Kilometer").established := by decide

theorem another_place_another_dimension_and_express_contract_terms_do_not_trigger_the_default :
    (measure.localStandardGoverns wrongPlace).established false ∧
    (measure.localStandardGoverns weightStandard).established false ∧
    (other.localStandardGoverns otherStandard).established false ∧
    (measure.localStandardGoverns obsoleteStandard).established false ∧
    (explicitTerms.localStandardGoverns measureStandard).established false ∧
    (measure.matchesLocalStandard measureStandard "Gallone").established false := by decide

theorem undecided_dimension_and_disputed_local_standard_remain_open :
    !((dimensionOpen.localStandardGoverns unresolvedStandard).established ||
      (dimensionOpen.localStandardGoverns unresolvedStandard).established false) ∧
    !((measure.localStandardGoverns disputedStandard).established ||
      (measure.localStandardGoverns disputedStandard).established false) := by decide

private def row (id details : String) (r : Review) (s : LocalStandard) (candidate : String) : BGB.PackageCase :=
  let a := r.transaction.deal.assessment
  ⟨"hgb-commercial-local-standards-" ++ id,details,[
    a.finding localSource [localSource] "Der Maßstab am Erfüllungsort gilt im Zweifel als Vertragsmaßstab"
      (r.localStandardGoverns s),
    a.finding "matches-local-standard" [localSource] "Die geprüfte Angabe stimmt mit diesem Maßstab überein"
      (r.matchesLocalStandard s candidate)],a.asOf.tick?,[],[]⟩

def cases : List BGB.PackageCase := [
  row "measure" "Für das vereinbarte Volumen ist der am Erfüllungsort geltende Litermaßstab maßgeblich." measure measureStandard "Liter",
  row "weight" "Die Gewichtsangabe folgt dem örtlichen Gewichtsmaßstab." weight weightStandard "Kilogramm",
  row "currency" "Die unbestimmte Währungsangabe folgt der am Erfüllungsort geltenden Währung." currency currencyStandard "Euro",
  row "time" "Im Zweifel ist die örtliche Zeitrechnung für die Angabe maßgeblich." timeReckoning timeStandard "Ortszeit",
  row "distance" "Der unbestimmte Entfernungsmaßstab folgt dem Erfüllungsort." distance distanceStandard "Kilometer",
  row "other-place" "Der angeführte Maßstab gilt an einem anderen Ort." measure wrongPlace "Liter",
  row "other-dimension" "Das Gericht prüft ein Volumen, während nur ein Gewicht belegt ist." measure weightStandard "Kilogramm",
  row "outside-catalogue" "Die Angabe betrifft die Farbe." other otherStandard "Blau",
  row "definite-contract" "Der Vertrag legt das Maß der geschuldeten Leistung eindeutig fest." explicitTerms measureStandard "Liter",
  row "obsolete-standard" "Der vorgeschlagene Maßstab gilt am Erfüllungsort für diesen Vorgang nicht mehr." measure obsoleteStandard "Liter",
  row "value-mismatch" "Der örtliche Litermaßstab gilt, die geprüfte Angabe ist jedoch in Gallonen bestimmt." measure measureStandard "Gallone",
  row "dimension-open" "Welche Dimension die Streitfrage erfasst, ist noch ungeklärt." dimensionOpen unresolvedStandard "Liter",
  row "local-rule-disputed" "Welche Maßeinheit am Erfüllungsort gilt, ist streitig." measure disputedStandard "Liter"
]

end Examples

def package : BGB.Package :=
  ⟨"commercial-local-standards","Vertragsmaßstäbe am Erfüllungsort nach § 361 HGB",Examples.cases⟩

end GermanLegalLean.HGB.CommercialLocalStandards
