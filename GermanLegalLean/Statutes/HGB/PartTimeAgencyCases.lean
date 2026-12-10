import GermanLegalLean.Statutes.HGB.PartTimeAgency

namespace GermanLegalLean.HGB.PartTimeAgency
namespace Examples

def assessment : CompanyRegister.Assessment := ⟨"Nebenberuflicher Vertretungsvertrag",⟨date("2026-03-15"),0⟩,.yes⟩
def february : Review := ⟨assessment,.ordinary,.yes,.yes,.yes,.statutory,.occurred ⟨date("2026-01-31"),0⟩,date("2026-02-28"),.yes⟩
def noAgreement : Review := { february with advanceExclusionAgreed := .no }
def noAppointment : Review := { february with expressPartTimeAppointment := .no }
def mainProfession : Review := { february with partTimeByTradeUsage := .no }
def classificationOpen : Review := { february with partTimeByTradeUsage := .unknown }
def fixed : Review := { february with indefiniteTerm := .no }
def midMonth : Review := { february with effectiveDay := date("2026-03-17") }
def late : Review := { february with noticeReceived := .occurred ⟨date("2026-02-01"),0⟩ }
def unknownReceipt : Review := { february with noticeReceived := .disputed }
def equalTerms : Review := { february with periods := .agreed (.weeks 2) (.days 14) }
def unequalTerms : Review := { february with periods := .agreed (.months 1) (.weeks 4) }
def insurance : Review := { february with kind := .insurance }
def savings : Review := { february with kind := .buildingSociety }
def outsider : Review := { february with kind := .outside }

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

theorem designation_and_trade_usage_are_independent_requirements :
    february.ordinaryNoticeAndIndemnityExcluded.established ∧ noAppointment.partTime.established ∧
    noAppointment.principalMayInvoke.established false ∧ mainProfession.principalMayInvoke.established false ∧
    !(classificationOpen.partTime.established || classificationOpen.partTime.established false) := by decide

theorem notice_requires_indefinite_term_full_calendar_month_and_month_end :
    february.statutorilyTimely.established ∧ fixed.statutorilyTimely.established false ∧ midMonth.statutorilyTimely.established false ∧
    late.statutorilyTimely.established false ∧ !(unknownReceipt.statutorilyTimely.established || unknownReceipt.statutorilyTimely.established false) := by decide

theorem agreed_periods_must_have_equal_duration :
    equalTerms.equalAgreedPeriods.established ∧ unequalTerms.equalAgreedPeriods.established false ∧ equalTerms.statutorilyTimely.established false := by decide

theorem advance_requires_an_agreed_exclusion :
    noAgreement.advanceMayBeExcluded.established ∧ noAgreement.advanceExcluded.established false ∧ february.advanceExcluded.established := by decide

theorem insurance_and_savings_receive_the_same_rules :
    insurance.sectorExtension.established ∧ savings.sectorExtension.established ∧ insurance.statutorilyTimely.established ∧
    savings.advanceExcluded.established ∧ outsider.partTime.established false := by decide

private def row (id details : String) (r : Review) : BGB.PackageCase :=
  ⟨"hgb-part-time-agency-" ++ id,details,[
    r.assessment.finding exceptionSource [exceptionSource] "Der Unternehmer kann die Nichtanwendung der §§ 89 und 89b einwenden." r.ordinaryNoticeAndIndemnityExcluded,
    r.assessment.finding noticeSource [noticeSource] "Die Kündigung wahrt im gesetzlichen Monatsmodell den erklärten Termin." r.statutorilyTimely,
    r.assessment.finding equalitySource [equalitySource] "Die vereinbarten abweichenden Kündigungsfristen sind für beide Seiten gleich." r.equalAgreedPeriods,
    r.assessment.finding advanceSource [advanceSource] "Der angemessene Vorschuss ist vertraglich ausgeschlossen." r.advanceExcluded,
    r.assessment.finding expressSource [expressSource] "Der Unternehmer kann sich auf Absatz 1 berufen." r.principalMayInvoke,
    r.assessment.finding usageSource [usageSource] "Ein Handelsvertreter im Nebenberuf liegt nach der Verkehrsauffassung vor." r.partTime,
    r.assessment.finding sectorSource [sectorSource] "Absätze 1 bis 3 gelten für diese Vertretersparte sinngemäß." r.sectorExtension],
    r.assessment.asOf.tick?,[],[]⟩

def cases : List BGB.PackageCase := [
  row "short-february" "Eine am 31. Januar zugegangene Kündigung erklärt als Endtermin den 28. Februar 2026." february,
  row "advance-retained" "Für den Nebenberuf ist kein Ausschluss des Vorschusses vereinbart." noAgreement,
  row "designation-missing" "Der Vertreter ist tatsächlich nebenberuflich tätig. Der Unternehmer hat ihn in dieser Eigenschaft lediglich stillschweigend betraut." noAppointment,
  row "designation-inaccurate" "Der ausdrücklich als nebenberuflich bezeichnete Vertreter ist nach der Verkehrsauffassung hauptberuflich tätig." mainProfession,
  row "classification-open" "Die Verkehrsauffassung zur konkreten Tätigkeit steht noch nicht fest." classificationOpen,
  row "fixed-term" "Es besteht ein befristetes Vertragsverhältnis." fixed,
  row "not-month-end" "Trotz hinreichenden Zeitabstands ist der erklärte Termin kein Monatsende." midMonth,
  row "notice-too-late" "Zugang am 1. Februar wahrt den 28. Februar als Kündigungstermin nicht." late,
  row "receipt-disputed" "Der Zugang der Erklärung ist streitig." unknownReceipt,
  row "equal-agreed-periods" "Der Vertrag bestimmt für die Parteien zwei Wochen und vierzehn Tage." equalTerms,
  row "unequal-agreed-periods" "Die Fristen von einem Kalendermonat und vier Wochen haben generell unterschiedliche Dauer." unequalTerms,
  row "insurance-agent" "Eine Versicherungsvertreterin erfüllt die Voraussetzungen der Nebenberuflichkeit." insurance,
  row "building-society-agent" "Ein Bausparkassenvertreter ist im Nebenberuf ausdrücklich betraut." savings,
  row "excluded-role" "Die Person vermittelt gelegentlich als Maklerin außerhalb eines Handelsvertreterverhältnisses." outsider
]

end Examples

def package : BGB.Package :=
  ⟨"part-time-agency","Handelsvertreter im Nebenberuf nach § 92b HGB",Examples.cases⟩

end GermanLegalLean.HGB.PartTimeAgency
