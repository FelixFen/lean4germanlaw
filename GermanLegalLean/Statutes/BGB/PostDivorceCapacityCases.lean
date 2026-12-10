import GermanLegalLean.Statutes.BGB.PostDivorceCapacity

namespace GermanLegalLean.BGB.PostDivorceCapacityCases

open PostDivorceCapacity
open PostDivorceCare (ClaimKey Review)
open PostDivorceNeed (AmountContext)
open MarriageImpediments (Key)

private def spouses : Key := ⟨"Ehe A8","Andreas Senn","Khalida Fries"⟩
private def court : DivorceRequirements.Case := ⟨spouses,"Scheidung W7","Familiengericht",100,800,.no,.yes⟩
private def parties : ClaimKey := ⟨spouses,court.proceeding,spouses.first,spouses.second,"Leistungsfähigkeitsfrage U22"⟩
private def petition : DivorceRequirements.Petition :=
  ⟨spouses,court.proceeding,"Scheidungsantrag X9",spouses.first,.known 220,.yes,.yes⟩
private def ruling : DivorceRequirements.Decision :=
  ⟨spouses,court.proceeding,court.familyCourt,petition.petition,"Scheidung Z7",.known 302,.known 350,.yes,.unknown,.unknown⟩
private def assessed : Review := ⟨parties,court,petition,ruling,620,.yes⟩
private def context : AmountContext := ⟨parties,620⟩

private def a : CapacityAmounts := ⟨context,parties.debtor,60000,130000,100000,20000,.yes,.yes,.yes,.yes,.yes⟩
private def cash : DebtorAsset :=
  ⟨context,parties.debtor,"Barmittel P12","Konkret verfügbarer Abschnitt 1",.yes,20000,.currentlyAvailable .yes⟩
private def illiquid : DebtorAsset :=
  ⟨context,parties.debtor,"Stammvermögen Q8","Gefährdeter Gegenstand 1",.yes,80000,.requiresRealization .yes .yes .unknown .unknown⟩
private def inequitable : DebtorAsset := {illiquid with holding := .requiresRealization .yes .no .yes .yes}
private def realize : DebtorAsset := {illiquid with holding := .requiresRealization .yes .no .yes .no}
private def foreignAsset : DebtorAsset := {illiquid with debtor := parties.creditor}
private def danger : MeansReview := ⟨context,.yes,some a,[cash,illiquid],.yes,.yes,.unknown⟩
private def assetUnknown : MeansReview := {danger with assets := [cash,{illiquid with holding := .unknown}]}
private def sufficient : MeansReview := {assetUnknown with
  assets := assetUnknown.assets ++ [{cash with property := "Weiteres sicher verfügbares Vermögen M18",legallyAvailableCents := 30000}]}
private def contradictsAvailable : MeansReview := {sufficient with
  assets := sufficient.assets ++ [{cash with holding := .currentlyAvailable .no}]}
private def coversDespiteContradiction : MeansReview := {contradictsAvailable with
  assets := contradictsAvailable.assets ++ [{cash with property := "Weiteres hohes unabhängiges Vermögen N71"}]}
private def counterlegal : MeansReview := {danger with fullSupportWouldEndangerAdequateOwnMaintenanceLegallyAssessed := .no}
private def zero : MeansReview := {danger with measured := some {a with supportOwedBeforeThisLimitationCents := 0}}
private def equitable : EquitablePortion := ⟨context,.yes,.yes,.yes,some 42000,.yes⟩
private def noAmount : EquitablePortion := {equitable with equitableCents := none}
private def tooMuch : EquitablePortion := {equitable with equitableCents := some 61000}
private def oneSided : EquitablePortion := {equitable with needsOfBothFormerSpousesActuallyTakenIntoAccount := .no}
private def openGuard (g : Guard) : Bool := !g.established && !g.established false
private def disputed (g : Guard) : Bool := g.gaps.any (·.evidence == .disputed)

set_option maxRecDepth 35000
set_option maxHeartbeats 265000000

theorem threat_calculation_preserves_the_distinct_own_need_and_other_obligations :
    a.requiredAtFullPay = 180000 ∧ danger.confirmedAssetTotal assessed = 20000 ∧
    (danger.endangered assessed).established ∧ openGuard (assetUnknown.endangered assessed) ∧
    (sufficient.endangered assessed).established false ∧ disputed (counterlegal.endangered assessed) ∧
    disputed (contradictsAvailable.endangered assessed) ∧
    (coversDespiteContradiction.endangered assessed).established false ∧
    disputed (zero.endangered assessed) ∧
    disputed (({zero with fullSupportWouldEndangerAdequateOwnMaintenanceLegallyAssessed := .yes} :
      MeansReview).endangered assessed) :=
  by decide

theorem retention_of_debtor_capital_is_separate_from_entitled_persons_assets :
    (illiquid.excused assessed).established ∧ (illiquid.contribution assessed).2 = 0 ∧
    (inequitable.excused assessed).established ∧ (inequitable.contribution assessed).2 = 0 ∧
    (realize.contribution assessed).1.established ∧ (realize.contribution assessed).2 = 80000 ∧
    openGuard (foreignAsset.excused assessed) ∧
    (({danger with assets := [cash,cash,illiquid]} : MeansReview).endangered assessed).established :=
  by decide

theorem equitable_amount_requires_the_balance_and_is_not_the_mechanical_residual :
    (equitable.ground danger assessed).established ∧ equitable.amountCents danger assessed = some 42000 ∧
    (noAmount.ground danger assessed).established ∧ openGuard (noAmount.measured danger assessed) ∧
    (oneSided.ground danger assessed).established false ∧
    disputed (tooMuch.measured danger assessed) ∧ equitable.amountCents sufficient assessed = none :=
  by decide

private def demo (name story : String) (results : List (Branch String)) : PackageCase := ⟨"LEIST-" ++ name,story,results,some 620,[],[]⟩

def cases : List PackageCase := [
  demo "EIGENBEDARF-UND-SONSTIGE-VERPFLICHTUNGEN" "60.000 Cent Unterhalt, 100.000 Cent angemessener Eigenbedarf und 20.000 Cent sonstige Verpflichtungen stehen 130.000 Cent Einkünften und 20.000 Cent nachgewiesenen einsetzbaren Vermögenswerten gegenüber. Ein weiterer ausreichender sicherer Betrag kann die Gefährdung widerlegen, ohne dass alle zusätzlichen Werte aufgelöst sind."
    (danger.rules assessed ++ assetUnknown.rules assessed ++ sufficient.rules assessed ++
      contradictsAvailable.rules assessed ++ coversDespiteContradiction.rules assessed ++ counterlegal.rules assessed ++ zero.rules assessed),
  demo "VERWERTUNG-DES-VERMOEGENSSTAMMS-DES-SCHULDNERS" "Eine konkrete Schuldnerposition braucht bei nachgewiesener Unwirtschaftlichkeit oder Unbilligkeit nicht verwertet zu werden. Bei rechtlich zumutbarer Verwertung ist ihr Betrag anzusetzen. Der Vermögensstamm der anderen Eheperson ist eine eigene Frage."
    (illiquid.rules assessed ++ inequitable.rules assessed ++ realize.rules assessed ++ foreignAsset.rules assessed),
  demo "BEIDERSEITIGE-BILLIGKEIT-UND-VERBLEIBENDER-BETRAG" "Die beiderseitigen Bedürfnisse und wirtschaftlichen Verhältnisse führen im konkret beurteilten Fall zu 42.000 Cent verbleibendem Unterhalt. Der Betrag wird aus einem eigenen Billigkeitsbefund gewonnen. Unbezifferte, einseitige und betragsmäßig widersprüchliche Beurteilungen werden getrennt gezeigt."
    (equitable.rules danger assessed ++ noAmount.rules danger assessed ++ oneSided.rules danger assessed ++
      tooMuch.rules danger assessed ++ equitable.rules sufficient assessed)]

def package : Package := ⟨"post-divorce-capacity","Nacheheliche Leistungsfähigkeit, Billigkeit und Vermögensstamm nach § 1581 BGB",cases⟩

end GermanLegalLean.BGB.PostDivorceCapacityCases
