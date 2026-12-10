import GermanLegalLean.Statutes.HGB.Commission383

namespace GermanLegalLean.HGB.Commission383
namespace Examples

def contract : Contract :=
  ⟨⟨"Kern Handelsservice",⟨date("2026-12-10"),0⟩,.yes⟩,"Kommission A","Kern Handelsservice","Linden Technik",
    "Warenlos 1",.goods,.sale,.occurred ⟨date("2026-06-01"),0⟩,.yes,.yes,.yes,.yes,.no⟩

def small : Contract := { contract with organisedCommerciallyRequired := .no }
def registered : Contract := { small with registeredUnderSection2 := .yes }
def agentForAnother : Contract := { contract with actsInOwnName := .no }
def selfAccount : Contract := { contract with actsForPrincipalAccount := .no }
def uncertainAccount : Contract := { contract with actsForPrincipalAccount := .disputed }
def unregisteredOpen : Contract := { small with registeredUnderSection2 := .unknown }
def securitiesPurchase : Contract := { small with direction := .purchase, subjectKind := .securities }
def occasional : Contract := { contract with commercialActivity := .no }
def services : Contract := { contract with subjectKind := .other }

theorem commercial_commission_requires_own_name_and_foreign_account :
    contract.qualifies.established ∧ securitiesPurchase.qualifies.established ∧
    agentForAnother.qualifies.established false ∧ selfAccount.qualifies.established false ∧
    occasional.qualifies.established false ∧ services.qualifies.established false ∧
    !(uncertainAccount.qualifies.established || uncertainAccount.qualifies.established false) := by decide

theorem special_small_business_rule_excludes_registered_firm :
    small.smallUnregistered.established ∧ registered.smallUnregistered.established false ∧
    registered.qualifies.established ∧ contract.smallUnregistered.established false ∧
    !(unregisteredOpen.smallUnregistered.established || unregisteredOpen.smallUnregistered.established false) := by decide

theorem general_rules_run_without_sections_348_through_350 :
    (small.generalRulesApply "343").established ∧ (small.generalRulesApply "372").established ∧
    (small.generalRulesApply "348").established false ∧ (small.generalRulesApply "349").established false ∧
    (small.generalRulesApply "350").established false ∧ (small.generalRulesApply "373").established false := by decide

private def row (id description : String) (c : Contract) (provision : String := "346") : BGB.PackageCase :=
  let a := c.assessment
  ⟨"hgb-commission-383-" ++ id,description,[
    a.finding definitionSource [definitionSource] "Das Geschäft ist eine Kommission nach § 383 Abs. 1" c.qualifies,
    a.finding smallBusinessSource [smallBusinessSource] "Der Abschnitt erfasst auch dieses nicht eingetragene Kleingewerbe" c.smallUnregistered,
    a.finding generalRulesSource [generalRulesSource] s!"§ {provision} HGB gilt für das konkrete Kommissionsgeschäft kraft § 383 Abs. 2 Satz 2"
      (c.generalRulesApply provision)],a.asOf.tick?,[],[]⟩

def cases : List BGB.PackageCase := [
  row "sale-in-own-name" "Ein Handelsservice verkauft gewerbsmäßig im eigenen Namen für fremde Rechnung." contract,
  row "small-unregistered" "Der gewerbsmäßige Verkauf wird von einem nicht eingetragenen Kleingewerbe übernommen." small,
  row "small-registered" "Das Kleingewerbe hat seine Firma nach § 2 HGB eingetragen." registered,
  row "agency" "Die Händlerin tritt gegenüber dem Dritten im Namen der Auftraggeberin auf." agentForAnother,
  row "own-account" "Die Händlerin kauft für eigene Rechnung." selfAccount,
  row "foreign-account-disputed" "Die Zuordnung der wirtschaftlichen Rechnung ist streitig." uncertainAccount,
  row "registration-unknown" "Eine Eintragung nach § 2 HGB ist ungeklärt." unregisteredOpen,
  row "securities-purchase" "Der Kommissionär kauft gewerbsmäßig Wertpapiere für Rechnung des Kommittenten." securitiesPurchase,
  row "occasional-private-sale" "Eine Privatperson übernimmt gelegentlich einen einzelnen Verkauf." occasional,
  row "other-transaction" "Der Vertrag betrifft eine gewerbsmäßige Dienstleistung außerhalb des Kauf- oder Verkaufsmodells." services,
  row "section-348-excluded" "Das nicht eingetragene Kleingewerbe beruft sich auf die besondere Verweisung für § 348." small "348",
  row "section-349-excluded" "Die Anwendbarkeit von § 349 wird aufgrund der besonderen Verweisung geprüft." small "349",
  row "section-350-excluded" "Die Anwendbarkeit von § 350 wird aufgrund der besonderen Verweisung geprüft." small "350",
  row "section-373-outside" "Die besondere Verweisung wird für eine Vorschrift des Handelskaufabschnitts geprüft." small "373"
]

end Examples

def package : BGB.Package := ⟨"commission-383","Kommissionär und Anwendbarkeit der Vorschriften nach § 383 HGB",Examples.cases⟩

end GermanLegalLean.HGB.Commission383
