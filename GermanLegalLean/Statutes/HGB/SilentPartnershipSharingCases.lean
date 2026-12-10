import GermanLegalLean.Statutes.HGB.SilentPartnershipSharing

namespace GermanLegalLean.HGB.SilentPartnershipSharing
namespace Examples

def assessment : CompanyRegister.Assessment := ⟨"Stille Gesellschaft 1",⟨date("2026-12-10"),0⟩,.yes⟩
def fixed : Terms := ⟨assessment,"Nordhandel GmbH","Eva Kern",.yes,.fixed (1/4),.fixed (1/5),none,none⟩
def noAgreement : Terms := {
  fixed with
  profit := .unspecified
  loss := .unspecified
  appropriateProfit := some (1/4)
  appropriateLoss := some (1/6)
}
def onlyProfitFixed : Terms := { noAgreement with profit := fixed.profit }
def commonShareByInterpretation : Terms := { onlyProfitFixed with loss := .fixed (1/4) }
def noValuation : Terms := { noAgreement with appropriateProfit := none, appropriateLoss := none }
def lossExcluded : Terms := { fixed with loss := .fixed 0 }
def profitExcluded : Terms := { fixed with profit := .fixed 0 }
def bothExcluded : Terms := { profitExcluded with loss := .fixed 0 }
def exclusionDisputed : Terms := { fixed with profit := .disputed, loss := .disputed }
def termsUnknown : Terms := { noAgreement with profit := .unknown, loss := .unknown }
def agreementOpen : Terms := { fixed with silentPartnership := .unknown, profit := .fixed 0, loss := .fixed 0 }
def selfParticipation : Terms := { noAgreement with silentPartner := fixed.proprietor }

theorem undetermined_shares_use_the_appropriate_fraction_for_each_side :
    (noAgreement.appropriateShareControls .profit).established ∧
    (noAgreement.appropriateShareControls .loss).established ∧
    (onlyProfitFixed.appropriateShareControls .profit).established false ∧
    (onlyProfitFixed.appropriateShareControls .loss).established ∧
    (commonShareByInterpretation.appropriateShareControls .loss).established false ∧
    commonShareByInterpretation.effectiveFraction .loss = some (1/4) ∧
    noAgreement.effectiveFraction .profit = some (1/4) ∧ noAgreement.effectiveFraction .loss = some (1/6) ∧
    (noValuation.appropriateShareControls .profit).established ∧ noValuation.effectiveFraction .profit = none := by decide

theorem agreed_loss_exclusion_can_yield_zero_without_excluding_profit :
    lossExcluded.mayExcludeLoss.established ∧ lossExcluded.effectiveFraction .loss = some 0 ∧
    lossExcluded.effectiveFraction .profit = some (1/4) ∧ fixed.mayExcludeLoss.established false ∧
    noAgreement.mayExcludeLoss.established false := by decide

theorem profit_exclusion_is_not_enforceable_and_no_replacement_fraction_is_presumed :
    profitExcluded.profitExclusionIneffective.established ∧ profitExcluded.effectiveFraction .profit = none ∧
    bothExcluded.profitExclusionIneffective.established ∧ lossExcluded.profitExclusionIneffective.established false ∧
    !(exclusionDisputed.profitExclusionIneffective.established || exclusionDisputed.profitExclusionIneffective.established false) := by decide

private def row (id details : String) (t : Terms) (side : Side := .profit) : BGB.PackageCase :=
  let check := t.assessment
  let sideName := if side == .profit then "Gewinnanteil" else "Verlustanteil"
  let fractionText := match t.effectiveFraction side with
    | some fraction => s!"Der {sideName} beträgt {fraction}."
    | none => s!"Eine bestimmte Quote für den {sideName} ist nicht ausgewiesen."
  ⟨"hgb-silent-partnership-sharing-" ++ id,details,[
    check.finding defaultSource [defaultSource] (s!"Für den {sideName} gilt die den Umständen nach angemessene Quote. " ++ fractionText)
      (t.appropriateShareControls side),
    check.finding lossExclusionSource [lossExclusionSource] "Der Gesellschaftsvertrag schließt die Verlustbeteiligung zulässig aus"
      t.mayExcludeLoss,
    check.finding profitProtectionSource [profitProtectionSource] "Der vollständige Gewinnausschluss ist mit einer stillen Beteiligung nach § 231 Abs. 2 HGB unvereinbar"
      t.profitExclusionIneffective],check.asOf.tick?,[],[]⟩

def cases : List BGB.PackageCase := [
  row "agreed-profit" "Der Gesellschaftsvertrag beziffert die Gewinnquote auf ein Viertel." fixed,
  row "agreed-loss" "Der Gesellschaftsvertrag beziffert die Verlustquote auf ein Fünftel." fixed .loss,
  row "appropriate-profit" "Die Gewinnquote ist unbestimmt. Ein Viertel ist nach den konkreten Umständen angemessen." noAgreement,
  row "appropriate-loss" "Die Verlustquote ist unbestimmt. Ein Sechstel ist nach den konkreten Umständen angemessen." noAgreement .loss,
  row "missing-loss-only" "Die Gewinnquote ist vereinbart. Auch durch Vertragsauslegung bleibt der Verlustanteil unbestimmt." onlyProfitFixed .loss,
  row "common-share-by-interpretation" "Nach Auslegung des Gesellschaftsvertrags gilt die bezifferte Gewinnquote auch für Verluste." commonShareByInterpretation .loss,
  row "appropriate-amount-open" "Der Vertrag bestimmt keine Quote. Die angemessene Quote wurde noch nicht ermittelt." noValuation,
  row "loss-excluded" "Der Vertrag schließt den stillen Gesellschafter nur vom Verlust aus." lossExcluded,
  row "profit-excluded" "Der Vertrag will den stillen Gesellschafter vollständig vom Gewinn ausschließen." profitExcluded,
  row "both-excluded" "Der Vertrag sieht weder Gewinn- noch Verlustbeteiligung vor. Die Gewinnklausel ist zu prüfen." bothExcluded,
  row "exclusion-disputed" "Die Parteien streiten über die Auslegung der Ausschlussklauseln." exclusionDisputed,
  row "terms-open" "Der Inhalt des Gesellschaftsvertrags ist ungeklärt." termsUnknown,
  row "partnership-open" "Ob überhaupt ein stilles Gesellschaftsverhältnis besteht, ist ungeklärt." agreementOpen,
  row "same-person" "Der Inhaber ist zugleich als einziger stiller Gesellschafter bezeichnet." selfParticipation
]

end Examples

def package : BGB.Package :=
  ⟨"silent-partnership-sharing","Gewinn- und Verlustbeteiligung der stillen Gesellschafter nach § 231 HGB",Examples.cases⟩

end GermanLegalLean.HGB.SilentPartnershipSharing
