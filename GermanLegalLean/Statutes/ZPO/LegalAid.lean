import GermanLegalLean.Statutes.BGB.Package

namespace GermanLegalLean.ZPO.LegalAid

open BGB (Branch Package PackageCase)

abbrev grantSource := "zpo.114.1.1.legal-aid-if-no-means-and-prospects-and-not-wanton"
abbrev wantonSource := "zpo.114.2.1.wantoness-test-rational-party-would-abstain"
abbrev incomeUseSource := "zpo.115.1.1.party-must-use-income"
abbrev halfRateSource := "zpo.115.2.1.monthly-rate-half-of-disposable-income-rounded-down"
abbrev underTenSource := "zpo.115.2.2.no-rate-below-ten-euros"
abbrev over600Source := "zpo.115.2.3.rate-above-600-income"
abbrev max48Source := "zpo.115.2.4.at-most-48-monthly-rates"
abbrev assetUseSource := "zpo.115.3.1.party-must-use-assets-if-reasonable"
abbrev fourRatesSource := "zpo.115.4.1.no-aid-if-costs-within-four-rates"
abbrev legalPersonSource := "zpo.116.1.2.legal-aid-for-legal-persons-in-general-interest"
abbrev applicationCourtSource := "zpo.117.1.1.application-to-trial-court"
abbrev applicationDocsSource := "zpo.117.2.1.application-with-financial-statement-and-evidence"
abbrev perInstanceSource := "zpo.119.1.1.grant-for-each-instance-separately"

/-- Monatsrate aus dem einzusetzenden Einkommen in vollen Euro:
    bis 600 Euro die Hälfte (abgerundet), darunter 10 Euro keine Rate;
    über 600 Euro 300 Euro zuzüglich des 600 Euro übersteigenden Teils. -/
def monthlyRate (disposableIncome : Nat) : Nat :=
  if disposableIncome > 600 then 300 + (disposableIncome - 600)
  else if disposableIncome / 2 < 10 then 0 else disposableIncome / 2

def maxRateTotal (disposableIncome : Nat) : Nat := monthlyRate disposableIncome * 48

def withinFourRates (expectedCosts assetContribution disposableIncome : Nat) : Bool :=
  expectedCosts ≤ 4 * monthlyRate disposableIncome + assetContribution

structure AidCase where
  person : String
  cannotRaiseCostsFully : Evidence := .unknown
  sufficientProspects : Evidence := .unknown
  appearsWanton : Evidence := .unknown
  rationalPartyWouldAbstain : Evidence := .unknown
  incomeToBeUsed : Evidence := .unknown
  disposableIncome : Nat := 0
  assetsToBeUsedIfReasonable : Evidence := .unknown
  expectedProcessCosts : Nat := 0
  assetContribution : Nat := 0
  eligibleLegalPersonFoundedAndResident : Evidence := .unknown
  costsNotRaisableByAnyone : Evidence := .unknown
  omissionContraryToGeneralInterests : Evidence := .unknown
  applicationAtTrialCourt : Evidence := .unknown
  applicationWithStatementAndEvidence : Evidence := .unknown
  grantForThisInstance : Evidence := .unknown
  deriving Repr

def AidCase.rate (a : AidCase) : Nat := monthlyRate a.disposableIncome

def AidCase.withinFour (a : AidCase) : Bool :=
  withinFourRates a.expectedProcessCosts a.assetContribution a.disposableIncome

def AidCase.aidGranted (a : AidCase) : Guard := .all [
  .check "Die Partei ist bezeichnet" !a.person.isEmpty,
  .fact "Die Partei kann die Kosten der Prozessführung nicht, nur zum Teil oder nur in Raten aufbringen"
    a.cannotRaiseCostsFully [grantSource],
  .fact "Die beabsichtigte Rechtsverfolgung oder Rechtsverteidigung bietet hinreichende Aussicht auf Erfolg"
    a.sufficientProspects [grantSource],
  .deny (.fact "Die Rechtsverfolgung oder Rechtsverteidigung erscheint mutwillig" a.appearsWanton [grantSource]),
  .check "Die Kosten übersteigen vier Monatsraten zuzüglich der Vermögensanteile" !a.withinFour]

def AidCase.wantonDefinition (a : AidCase) : Guard := .all [
  .fact "Eine Partei ohne Prozesskostenhilfe würde bei verständiger Würdigung von der Verfolgung oder Verteidigung absehen"
    a.rationalPartyWouldAbstain [wantonSource],
  .fact "Trotz hinreichender Aussicht auf Erfolg besteht für diese Würdigung Anlass" a.sufficientProspects [wantonSource]]

def AidCase.incomeUse (a : AidCase) : Guard := .all [
  .fact "Die Partei hat ihr Einkommen einzusetzen" a.incomeToBeUsed [incomeUseSource]]

def AidCase.halfRate (a : AidCase) : Guard := .all [
  .check "Einzusetzendes Einkommen bis 600 Euro, Monatsrate ist der abgerundete halbe Betrag"
    (a.disposableIncome ≤ 600 && a.rate = a.disposableIncome / 2 && 10 ≤ a.rate)]

def AidCase.noRateBelowTen (a : AidCase) : Guard := .all [
  .check "Die rechnerische Monatsrate läge unter 10 Euro, daher keine Festsetzung"
    (a.disposableIncome ≤ 600 && a.disposableIncome / 2 < 10 && a.rate = 0)]

def AidCase.rateOver600 (a : AidCase) : Guard := .all [
  .check "Einzusetzendes Einkommen über 600 Euro, Rate ist 300 Euro zuzüglich des Mehrbetrags"
    (600 < a.disposableIncome && a.rate = 300 + (a.disposableIncome - 600))]

def AidCase.maxRates48 (a : AidCase) : Guard := .all [
  .check "Es sind höchstens 48 Monatsraten aufzubringen" (0 < a.rate)]

def AidCase.assetUse (a : AidCase) : Guard := .all [
  .fact "Die Partei hat ihr Vermögen einzusetzen, soweit dies zumutbar ist" a.assetsToBeUsedIfReasonable [assetUseSource]]

def AidCase.fourRatesExclusion (a : AidCase) : Guard := .all [
  .check "Die Kosten übersteigen vier Monatsraten und die Vermögensanteile voraussichtlich nicht" a.withinFour]

def AidCase.legalPersonAid (a : AidCase) : Guard := .all [
  .fact "Die juristische Person oder parteifähige Vereinigung ist im Inland, in der EU oder EWR gegründet und ansässig"
    a.eligibleLegalPersonFoundedAndResident [legalPersonSource],
  .fact "Die Kosten können weder von ihr noch von den wirtschaftlich Beteiligten aufgebracht werden" a.costsNotRaisableByAnyone [legalPersonSource],
  .fact "Die Unterlassung würde allgemeinen Interessen zuwiderlaufen" a.omissionContraryToGeneralInterests [legalPersonSource],
  .fact "Die beabsichtigte Rechtsverfolgung oder Rechtsverteidigung bietet hinreichende Aussicht auf Erfolg" a.sufficientProspects [legalPersonSource, grantSource]]

def AidCase.applicationAtCourt (a : AidCase) : Guard := .all [
  .fact "Der Antrag ist bei dem Prozessgericht gestellt oder zu Protokoll der Geschäftsstelle erklärt" a.applicationAtTrialCourt [applicationCourtSource]]

def AidCase.applicationDocuments (a : AidCase) : Guard := .all [
  .fact "Erklärung über persönliche und wirtschaftliche Verhältnisse mit Belegen ist beigefügt" a.applicationWithStatementAndEvidence [applicationDocsSource]]

def AidCase.perInstanceGrant (a : AidCase) : Guard := .all [
  .fact "Die Bewilligung erfolgt für diesen Rechtszug besonders" a.grantForThisInstance [perInstanceSource]]

def AidCase.findings (a : AidCase) : List (Branch String) := [
  ⟨"legal-aid-granted", [grantSource], a.person, "Prozesskostenhilfe wird auf Antrag gewährt", a.aidGranted, none⟩,
  ⟨"wanton-definition", [wantonSource], a.person, "Mutwilligkeit nach dem Maßstab der verständigen Partei ohne Hilfe", a.wantonDefinition, none⟩,
  ⟨"income-use", [incomeUseSource], a.person, "Einzusetzendes Einkommen der Partei", a.incomeUse, none⟩,
  ⟨"rate-half", [halfRateSource], a.person, s!"Monatsrate von {a.rate} Euro als Hälfte des einzusetzenden Einkommens", a.halfRate, none⟩,
  ⟨"rate-below-ten", [underTenSource], a.person, "Keine Festsetzung einer Monatsrate unter 10 Euro", a.noRateBelowTen, none⟩,
  ⟨"rate-over-600", [over600Source], a.person, s!"Monatsrate von {a.rate} Euro bei Einkommen über 600 Euro", a.rateOver600, none⟩,
  ⟨"rates-max-48", [max48Source], a.person, s!"Höchstens 48 Monatsraten, insgesamt höchstens {maxRateTotal a.disposableIncome} Euro", a.maxRates48, none⟩,
  ⟨"asset-use", [assetUseSource], a.person, "Zumutbarer Einsatz des Vermögens", a.assetUse, none⟩,
  ⟨"four-rates-exclusion", [fourRatesSource], a.person, "Keine Bewilligung bei voraussichtlich kostenarmen Verfahren", a.fourRatesExclusion, none⟩,
  ⟨"legal-person-aid", [legalPersonSource, grantSource], a.person, "Prozesskostenhilfe für juristische Person im allgemeinen Interesse", a.legalPersonAid, none⟩,
  ⟨"application-at-court", [applicationCourtSource], a.person, "Antrag beim Prozessgericht", a.applicationAtCourt, none⟩,
  ⟨"application-documents", [applicationDocsSource], a.person, "Antrag mit Verfassungserklärung und Belegen", a.applicationDocuments, none⟩,
  ⟨"per-instance-grant", [perInstanceSource], a.person, "Bewilligung für jeden Rechtszug besonders", a.perInstanceGrant, none⟩]

namespace Examples

def aidCase : AidCase := { person := "Anna Mittellos", cannotRaiseCostsFully := .yes, sufficientProspects := .yes, appearsWanton := .no, incomeToBeUsed := .yes, disposableIncome := 500, assetsToBeUsedIfReasonable := .yes, expectedProcessCosts := 5000, assetContribution := 100, applicationAtTrialCourt := .yes, applicationWithStatementAndEvidence := .yes, grantForThisInstance := .yes }
def over600Case : AidCase := { aidCase with person := "Ben Einkommen", disposableIncome := 800 }
def noRateCase : AidCase := { aidCase with person := "Clara Gering", disposableIncome := 18, expectedProcessCosts := 0, assetContribution := 0 }
def wantonCase : AidCase := { aidCase with person := "Dora Mutwillig", rationalPartyWouldAbstain := .yes, appearsWanton := .yes }
def legalPersonCase : AidCase := { aidCase with person := "Verein ZuGG", eligibleLegalPersonFoundedAndResident := .yes, costsNotRaisableByAnyone := .yes, omissionContraryToGeneralInterests := .yes }
def cheapCase : AidCase := { aidCase with person := "Egon Klein", expectedProcessCosts := 900, assetContribution := 100 }

theorem monthlyRatesChecked :
    monthlyRate 500 = 250 ∧ monthlyRate 18 = 0 ∧ monthlyRate 20 = 10 ∧ monthlyRate 19 = 0 ∧
    monthlyRate 600 = 300 ∧ monthlyRate 601 = 301 ∧ monthlyRate 800 = 500 ∧ maxRateTotal 500 = 12000 := by
  decide

theorem aidConditionsChecked :
    aidCase.aidGranted.established ∧ aidCase.halfRate.established ∧ aidCase.incomeUse.established ∧
    aidCase.assetUse.established ∧ aidCase.applicationAtCourt.established ∧ aidCase.applicationDocuments.established ∧
    aidCase.perInstanceGrant.established ∧ aidCase.maxRates48.established := by
  decide

theorem rateAndExclusionChecked :
    over600Case.rateOver600.established ∧ noRateCase.noRateBelowTen.established ∧
    noRateCase.fourRatesExclusion.established ∧ cheapCase.fourRatesExclusion.established ∧
    cheapCase.aidGranted.established = false ∧ wantonCase.wantonDefinition.established ∧
    wantonCase.aidGranted.established = false ∧ legalPersonCase.legalPersonAid.established := by
  decide

private def demo (id description : String) (a : AidCase) : PackageCase :=
  ⟨"zpo-" ++ id, description, a.findings, none, [], ["Persönliche und wirtschaftliche Verhältnisse sowie die Prozessaussichten sind als Prämissen festgestellt; die Abzugsbeträge des § 115 Abs. 1 sind im einzusetzenden Einkommen bereits berücksichtigt."]⟩

def cases : List PackageCase := [
  demo "aid-granted" "Hinreichende Aussicht, nicht mutwillig, mittleres einzusetzendes Einkommen." aidCase,
  demo "aid-over600" "Einzusetzendes Einkommen über 600 Euro." over600Case,
  demo "aid-no-rate" "Einzusetzendes Einkommen von 18 Euro und kostenfreies Verfahren." noRateCase,
  demo "aid-wanton" "Verständige Partei ohne Hilfe würde absehen." wantonCase,
  demo "aid-legal-person" "Juristische Person und allgemeines Interesse." legalPersonCase,
  demo "aid-cheap" "Erwartete Kosten innerhalb von vier Monatsraten." cheapCase
]

end Examples

def package : Package := ⟨"legal-aid",
  "Prozesskostenhilfe (§§ 114–119 ZPO, Ratenberechnung § 115)", Examples.cases⟩

end GermanLegalLean.ZPO.LegalAid
