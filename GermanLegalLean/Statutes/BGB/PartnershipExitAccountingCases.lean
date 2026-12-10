import GermanLegalLean.Statutes.BGB.PartnershipExitAccounting
import GermanLegalLean.Statutes.BGB.PartnershipMemberExitCases

namespace GermanLegalLean.BGB.PartnershipExitAccountingCases

open PartnershipExitAccounting
open PartnershipMemberExitCases (terminated excluded terminal)
open PartnershipMembershipTerminationCases (row)
open PartnershipMembershipTerminationCases.Fixtures
open PartnershipPartnerLiability (Debt ClaimKey Exposure)
open PartnershipChangesAndAssets (PenultimateExitReview)
open PerformanceBreach (Occurrence)

def departurePoint : Occurrence := event "Rechtlich bestimmter Kalenderjahresabschluss" 350
def account : AccountKey := ⟨membership ada,departurePoint.name,departurePoint.atTime⟩

def earlyDebt (atTime : Tick) : Debt :=
  let claim : ClaimKey := ⟨ref,"Konkret begründete Werkstattschuld 19",creditor,"Vollständige Hauptforderung aus Werkstattvertrag 19"⟩
  ⟨claim,⟨ref,claim.obligation,event "Begründung der konkret geprüften Werkstattschuld 19" atTime,
    .debtAgainstCompany creditor .yes,.yes,.yes,.yes,.yes⟩,.stillExists ref atTime .yes⟩

def debt := earlyDebt 158

def earlierExposure (d : Debt := debt) (when : Tick := 320) : Exposure :=
  ⟨d,ada,member ada when,.existingMember (member ada d.created.atTime),⟨d.key,when,.yes⟩,.statutory .yes⟩

def terms (which : Remedy) (k : AccountKey := account) : Terms :=
  ⟨k,which,"Ausscheidensbezogene Vertragsprüfung V15",.yes⟩

def release : ReleaseReview :=
  ⟨account,terminated,terms .release,⟨account,earlierExposure,320,.yes,.unknown⟩,.continuingSociety account .yes⟩

def notDue : MaturityAtReview := ⟨debt.key,ada,650,.yes⟩

def security : GivenSecurity :=
  ⟨account,debt.key,event "Tatsächlich wirksame Hinterlegung von Sicherheit S16" 410,.deposit,ref.company,.yes,.yes⟩

def valuation : Valuation :=
  ⟨⟨account,"Konkret bezeichneter Anteil Ada V15",350⟩,.yes,
    .estimate "Rechtlich erforderliches geeignetes Bewertungsgutachten V15" ⟨260,"EUR"⟩ .yes .yes⟩

def compensation : CompensationReview :=
  ⟨account,terminated,terms .compensation,valuation,.yes,.continuingSociety account .yes⟩

def asset : BalanceEntry := ⟨account,"Wirtschaftlich ermittelte Aktiva W7",.found ⟨600,"EUR"⟩,350,.yes⟩
def liability : BalanceEntry := ⟨account,"Wirksame bewertete Verbindlichkeiten W7",.found ⟨1000,"EUR"⟩,350,.yes⟩

def deficit : DeficitReview :=
  ⟨account,terminated,terms .deficit,⟨account,350,"EUR",[asset],[liability],.yes⟩,
    .otherwiseLegallyEstablished account "Genau diese Verlustbeteiligung nach V15" (1/4) .yes,.continuingSociety account .yes⟩

def singleAccount : AccountKey := ⟨membership ada,terminal.ended.name,terminal.ended.atTime⟩

def settledCompensation : CompensationReview :=
  let part := valuation.key.interest
  let scope : PenultimateExitReview := ⟨ref,ada,terminal.ended.name,.severance,part,.yes⟩
  ⟨singleAccount,excluded,terms .compensation singleAccount,
    {valuation with key.account := singleAccount, key.valuationTime := 285},.yes,
    .soleSuccessor terminal scope bilal⟩

theorem release_depends_on_exact_prior_personal_liability_and_the_contract :
    (release.duty matter).established = true ∧
      ({release with contract.confirmsNoApplicableDifferentAgreement := .no}.duty matter).established false = true ∧
      openGuard ({release with party := .unknown}.duty matter) = true ∧
      ({release with liability.exposure.party := bilal}.duty matter).established false = true ∧
      (release.duty (matter 330)).established false = true := by decide +kernel

theorem an_unmatured_debt_allows_security_and_actual_sufficient_security_is_distinct :
    (release.mayProvideSecurity matter notDue).established = true ∧
      (release.mayProvideSecurity matter {notDue with legallyNotYetDue := .no}).established false = true ∧
      openGuard (release.mayProvideSecurity matter {notDue with legallyNotYetDue := .unknown}) = true ∧
      (security.provided release matter).established = true ∧
      ({security with legallySufficientForThisPersonalExposure := .no}.provided release matter).established false = true ∧
      ({security with providedBy := bilal}.provided release matter).established false = true := by decide +kernel

theorem compensation_follows_the_dated_value_and_its_legal_appropriateness :
    (compensation.amount matter == some ⟨260,"EUR"⟩) = true ∧
      ({compensation with valuation.key.valuationTime := 320}.amount matter).isNone = true ∧
      openGuard ({compensation with valuation.method := .unknown}.payable matter) = true ∧
      ({compensation with valuation.method := .established "Fester Wert" ⟨310,"EUR"⟩ .yes}.amount matter == some ⟨310,"EUR"⟩) = true ∧
      ({compensation with valuation.method := .estimate "Feststellungsakte 16" ⟨260,"EUR"⟩ .no .yes}.payable matter).established false = true := by decide +kernel

theorem single_remaining_partner_is_the_assigned_counterparty_in_this_scope :
    (settledCompensation.payable matter).established = true ∧
      (settledCompensation.party.name singleAccount == bilal) = true ∧
      ({settledCompensation with valuation.key.interest := "Anderer Anteil"}.payable matter).established false = true ∧
      (settledCompensation.findings matter).any (fun r => r.sources.contains PartnershipChangesAndAssets.exitRulesSource &&
        r.supported) = true := by decide +kernel

theorem verified_deficit_multiplied_by_the_loss_share_yields_one_hundred :
    (deficit.withDebt matter fun x => .check "Exakter Fehlbetragsanteil" (x == ⟨100,"EUR"⟩)).established = true ∧
      ({deficit with lossQuota := .otherwiseLegallyEstablished account "V15" (3/2) .yes}.obligation matter).established false = true ∧
      ({deficit with balance.existingAssets := [{asset with value := .found ⟨1200,"EUR"⟩}]}.obligation matter).established false = true ∧
      ({deficit with balance.existingLiabilities := [{liability with value := .found ⟨1000,"USD"⟩}]}.obligation matter).established false = true ∧
      openGuard ({deficit with balance.existingLiabilities := [{liability with value := .unknown}]}.obligation matter) = true ∧
      ({deficit with balance.existingLiabilities := [liability,liability]}.obligation matter).gaps.any (·.evidence == Evidence.disputed) = true := by decide +kernel

def cases : List PackageCase := [
  row "ACCOUNT-RELEASE-EXACT-COMPANY-DEBT" "Ausscheiden und konkret vorher persönlich geschuldete Gesellschaftsverbindlichkeit sind festgestellt. Die Gesellschaft besteht fort und die vertraglich geprüfte Freistellungspflicht ist unverändert."
    [release.finding matter],
  row "ACCOUNT-RELEASE-DISTINCT-AGREEMENT" "Eine wirksame Vertragsabweichung erfasst gerade die Freistellung für diese Schuld."
    [{release with contract.confirmsNoApplicableDifferentAgreement := .no}.finding matter],
  row "ACCOUNT-RELEASE-PARTY-UNCLEAR" "Der konkrete Austritt ist belegt. Ob die Gesellschaft fortbesteht oder nur ein Rechtsnachfolger verbleibt, ist noch nicht geklärt."
    [{release with party := .unknown}.finding matter],
  row "ACCOUNT-SECURITY-OPTION-AND-ACTUAL-DEPOSIT" "Die Schuld war bei der tatsächlich geleisteten, rechtlich ausreichenden Sicherheit noch nicht fällig. Die gegenüber dem Gesellschaftsgläubiger bestehende persönliche Haftung wird gesondert beurteilt."
    [release.finding matter,release.securityFinding matter notDue,security.finding release matter],
  row "ACCOUNT-SECURITY-MATURE-DEBT" "Die identifizierte Forderung war zum Bewertungszeitpunkt bereits fällig."
    [release.securityFinding matter {notDue with legallyNotYetDue := .no}],
  row "ACCOUNT-SECURITY-NOT-SUFFICIENT" "Es wurde tatsächlich eine Sicherheit geleistet, die die bestätigte Schuld im konkret geprüften Umfang nicht ausreichend abdeckt."
    [{security with legallySufficientForThisPersonalExposure := .no}.finding release matter],
  row "ACCOUNT-APPROPRIATE-ESTIMATE" "Eine konkret zugeordnete notwendige und rechtlich geeignete Schätzung bewertet den Anteil zum Austritt mit 260 Euro. Das rechtliche Angemessenheitsurteil ist belegt."
    (compensation.findings matter),
  row "ACCOUNT-VALUATION-OF-ANOTHER-DATE" "Das Gutachten bezieht sich auf eine andere Zeit. Der gesetzliche Abfindungsgrund ist unabhängig davon belegt."
    ({compensation with valuation.key.valuationTime := 320}.findings matter),
  row "ACCOUNT-ESTIMATE-IS-STILL-OPEN" "Der konkrete Anteilswert einschließlich der Schätzbedürftigkeit ist ungeklärt."
    ({compensation with valuation.method := .unknown}.findings matter),
  row "ACCOUNT-SINGLE-SUCCESSOR" "Aus der konkreten Ausschließung verbleibt allein Bilal. Der geprüfte Abfindungsanspruch betrifft genau den nach §§ 712a, 728 zugeordneten Anteil."
    (settledCompensation.findings matter),
  row "ACCOUNT-DEFICIT-ONE-HUNDRED" "600 Euro vollständig bewertetes Vermögen stehen 1.000 Euro Verbindlichkeiten gegenüber. Die rechtlich feststehende Verlustquote der ehemaligen Gesellschafterin beträgt ein Viertel."
    [deficit.finding matter],
  row "ACCOUNT-SUFFICIENT-VALUE-TO-COVER-DEBT" "Vermögen von 1.200 Euro deckt die vollständig festgestellten 1.000 Euro Verbindlichkeiten."
    [{deficit with balance.existingAssets := [{asset with value := .found ⟨1200,"EUR"⟩}]}.finding matter],
  row "ACCOUNT-UNKNOWN-LIABILITY-VALUE" "Eine zum Bestand gehörende Verbindlichkeit ist im selben Rechnungskreis noch nicht beziffert."
    [{deficit with balance.existingLiabilities := [{liability with value := .unknown}]}.finding matter],
  row "ACCOUNT-DUPLICATE-POSITION-DISPUTED" "Dieselbe Schuldposition wird in einer als vollständig vorgelegten Rechnung doppelt behauptet."
    [{deficit with balance.existingLiabilities := [liability,liability]}.finding matter]]

def package : Package := ⟨"partnership-exit-accounting",
  "Freistellung, Abfindung und quotenbezogener Fehlbetrag beim Ausscheiden",cases⟩

end GermanLegalLean.BGB.PartnershipExitAccountingCases
