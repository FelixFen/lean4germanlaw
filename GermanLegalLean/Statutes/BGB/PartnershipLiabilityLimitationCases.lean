import GermanLegalLean.Statutes.BGB.PartnershipLiabilityLimitation
import GermanLegalLean.Statutes.BGB.PartnershipLiquidatorAuthorityCases

namespace GermanLegalLean.BGB.PartnershipLiabilityLimitationCases

open PartnershipFormationAndSeatCases (active subject entered time isOpen)
open PartnershipLiquidationBasisCases (ordinary knownMember)
open PartnershipLiquidatorAuthorityCases (majorityActRoster)
open PartnershipLiquidationEnd PartnershipLiabilityLimitation
open Deadlines (Date)
open Std.Time (PlainDate)

def completed : LiquidationCloseout := ⟨ordinary,time "Liquidation der Gesellschaft tatsächlich und rechtlich beendet" 42,.yes,.yes,.unknown,.unknown⟩
def required : RequiredFiling := ⟨completed,.entered entered,{majorityActRoster with atTime := 42},.yes⟩
def firmStillWindingUp := {required with close := {completed with liquidationActuallyComplete := .no}}
def closingSignatory (name : String) : ClosingParticipation := ⟨subject,completed.completion.name,"L-44",name,time ("Anmeldungshandlung von " ++ name) 43,.yes,.unknown⟩
def report : ClosingApplication := ⟨subject,completed.completion.name,"L-44",entered.court,time "Anmeldung des Erlöschens geht beim Gesellschaftsregister ein" 44,
  [closingSignatory "Caro",closingSignatory "Luise"],.yes,.yes,.unknown⟩
def onlyPartners := {report with actions := [closingSignatory "Alma",closingSignatory "Béa",closingSignatory "Caro"]}
def rosterAtCompletion := {required.roster with seats := [⟨"Neues alleiniges Amt","Greta","Greta",.yes⟩]}
def appointedBeforeCompletion := {required with roster := rosterAtCompletion}
def reportOfGreta := {report with actions := [closingSignatory "Greta"]}
def contraryLuise := {closingSignatory "Luise" with legallyRepresentsThisLiquidatorHere := .no}
def unresolvedReport := {report with actions := contraryLuise :: report.actions}
def additionalLuise := {closingSignatory "Luise" with acted := time "Eine weitere wirksame separate Mitwirkung von Luise" 43}
def supportedReport := {unresolvedReport with actions := additionalLuise :: unresolvedReport.actions}

def extinction : ExtinctionEvidence := .completedLiquidation completed

def claim : LiabilityClaim := ⟨subject,"Bediente Gesellschaftsverbindlichkeit D1","Persönliche Haftung H1","Alma","Ost GmbH",.yes,.yes⟩
def knewEarlyDay : Date := PlainDate.ofYearMonthDayClip 2026 4 20

def firstKnowledge : CreditorKnowledge := ⟨subject,completed.completion.name,claim.creditor,claim.claimAgainstPartner,
  ⟨time "Gläubigerin erlangt Kenntnis vom Erlöschen der Gesellschaft" 44,knewEarlyDay,.yes⟩,.yes,.yes,.unknown⟩
def registeredExtinction : ExtinctionRegistration := ⟨subject,completed.completion.name,entered,
  ⟨time "Das Erlöschen ist im Register tatsächlich eingetragen" 46,PlainDate.ofYearMonthDayClip 2026 5 15,.yes⟩,.yes,.yes,.unknown,.unknown⟩
def laterOriginalRegistration : ExtinctionRegistration := {registeredExtinction with
  existingRegisterPosition := {entered with entered := time "Ursprüngliche Eintragung wäre erst danach wirksam" 47}}
def aliasedExtinction : ExtinctionRegistration := {registeredExtinction with
  recorded := {registeredExtinction.recorded with occurred := time firstKnowledge.acquired.occurred.name 46}}
def knownByBoth : LimitationStart := ⟨extinction,48,.found (some firstKnowledge),.found (some registeredExtinction),.found 48,.found 48⟩
def onlyRegistry : LimitationStart := {knownByBoth with knowledge := .found none}

def laterKnowledge : CreditorKnowledge := {firstKnowledge with acquired :=
  ⟨time "Gläubigerin erfährt das Erlöschen erst nach der Eintragung" 47,PlainDate.ofYearMonthDayClip 2026 5 16,.yes⟩}
def registryActuallyFirst := {knownByBoth with knowledge := .found (some laterKnowledge)}
def uncertainKnowledge := {knownByBoth with knowledge := .unknown}
def unresolvedEarliestButByRegistry := {knownByBoth with knowledge := .found (some {laterKnowledge with firstLegallyRelevantKnowledge := .no}),checkedKnowledgeThrough := .unknown}
def inconsistentDate : CreditorKnowledge := {firstKnowledge with acquired := {firstKnowledge.acquired with day := PlainDate.ofYearMonthDayClip 2026 6 10}}

def limitation : PeriodQuery := ⟨knownByBoth,.found none,.found 48⟩
def oldTitle : PersonalTitle := ⟨subject,claim.companyDebt,claim.claimAgainstPartner,claim.liablePartner,claim.creditor,
  time "Persönlicher Titel gegen Alma schon vor Beginn der möglichen Sonderverjährung wirksam" 43,.yes,.unknown,.yes⟩
def earlierCompanyEnd : CompanyPeriod := ⟨subject,claim.companyDebt,48,.found (PlainDate.ofYearMonthDayClip 2029 12 31),.yes,.yes,.found none⟩
def laterCompanyEnd := {earlierCompanyEnd with earliestLegallyEffectiveEnd := .found (PlainDate.ofYearMonthDayClip 2038 12 31)}
def leapKnowledge : CreditorKnowledge := {firstKnowledge with acquired := {firstKnowledge.acquired with day := PlainDate.ofYearMonthDayClip 2028 2 29}}
def leapClock := {knownByBoth with knowledge := .found (some leapKnowledge),register := .found none}

def evidenceOf (kind : ChangingEvent) : CompanyLimitationEffect := ⟨subject,claim.companyDebt,claim.creditor,completed.completion.name,kind,
  time "Der genau zugeordnete Anlass für den Neubeginn oder die Hemmung ist tatsächlich belegt" 41,
  {knownMember with assessedAt := 42},.yes,.found none,.unknown⟩
def prematurelyAttributed : CompanyLimitationEffect := {(evidenceOf .negotiating) with event := time "Verhandlung vor der Gründung" 8}
def verifiedTransfer : TransferOfEarlierEffect := ⟨subject,claim.companyDebt,"Frühere Schuldnerin V-GmbH",
  prematurelyAttributed.event.name,time "Wirkung der Verhandlung ist bei legaler Übernahme der Schuld wirksam zugeordnet" 17,.yes,.unknown⟩

def exactDate (expected actual : Date) : Guard := .check "Das nach dem bestätigten Ereignis errechnete Kalenderdatum entspricht dem Prüfdatum" (actual == expected)
def exactStartingDay (expected : Date) (actual : DatedMoment) : Guard := exactDate expected actual.day

def earlyEnd : Date := PlainDate.ofYearMonthDayClip 2031 4 20

def registryDay : Date := PlainDate.ofYearMonthDayClip 2026 5 15

set_option maxRecDepth 30000
set_option maxHeartbeats 140000000

theorem all_liquidators_register_the_actual_end_after_liquidation :
    (required.mustReport active 48).established ∧
    (firmStillWindingUp.mustReport active 48).established false ∧
    (required.mustReport active 41).established false ∧
    (report.reportedByAllLiquidators required active 48).established ∧
    (onlyPartners.reportedByAllLiquidators required active 48).established false ∧
    (appointedBeforeCompletion.mustReport active 48).established ∧
    (reportOfGreta.reportedByAllLiquidators appointedBeforeCompletion active 48).established ∧
    isOpen (unresolvedReport.reportedByAllLiquidators required active 48) ∧
    (supportedReport.reportedByAllLiquidators required active 48).established ∧
    ({report with court := "Fremdes Registergericht"}.reportedByAllLiquidators required active 48).established false ∧
    ({report with received := time "Vor Abschluss vorgelegte Anmeldung" 41}.reportedByAllLiquidators required active 48).established false := by decide +kernel

theorem the_clock_distinguishes_actual_extinction_confirmed_triggers_and_the_first_event :
    (knownByBoth.withFirst claim active (exactStartingDay knewEarlyDay)).established ∧
    (onlyRegistry.withFirst claim active (exactStartingDay registryDay)).established ∧
    (registryActuallyFirst.withFirst claim active (exactStartingDay registryDay)).established ∧
    (uncertainKnowledge.byThisDate claim active).established ∧
    isOpen (uncertainKnowledge.withFirst claim active (exactStartingDay registryDay)) ∧
    isOpen (unresolvedEarliestButByRegistry.withFirst claim active (exactStartingDay registryDay)) ∧
    isOpen ({knownByBoth with knowledge := .found (some inconsistentDate)}.withFirst claim active (exactStartingDay knewEarlyDay)) ∧
    (laterOriginalRegistration.applies extinction active).established false ∧
    isOpen ({knownByBoth with through := 45,register := .found (some aliasedExtinction)}.byThisDate claim active) ∧
    ({knownByBoth with through := 45}.byThisDate claim active).established ∧
    ({knownByBoth with through := 41}.byThisDate claim active).established false := by decide +kernel

theorem special_term_shorter_company_term_title_and_calendar_correction_are_distinct :
    (limitation.withCalendarEnd claim active (exactDate earlyEnd)).established ∧
    (earlierCompanyEnd.withEnd limitation claim active (exactDate (PlainDate.ofYearMonthDayClip 2029 12 31))).established ∧
    (laterCompanyEnd.withEnd limitation claim active (exactDate earlyEnd)).established ∧
    ({laterCompanyEnd with legalCorrectionOfSpecialCalendarEnd := .found (some (PlainDate.ofYearMonthDayClip 2031 4 22))}.withEnd
      limitation claim active (exactDate (PlainDate.ofYearMonthDayClip 2031 4 22))).established ∧
    isOpen ({earlierCompanyEnd with legalCorrectionOfSpecialCalendarEnd := .unknown}.withEnd limitation claim active (exactDate earlyEnd)) ∧
    ({limitation with title := .found (some oldTitle)}.withCalendarEnd claim active (exactDate earlyEnd)).established false ∧
    ({limitation with clock := leapClock}.withCalendarEnd claim active (exactDate (PlainDate.ofYearMonthDayClip 2033 2 28))).established := by decide +kernel

theorem only_the_specified_company_effect_carries_over_to_a_member_at_extinction :
    ((evidenceOf .renewal).alsoAppliesToPartner claim extinction active 48 .renewal).established ∧
    ((evidenceOf .negotiating).alsoAppliesToPartner claim extinction active 48 .negotiating).established ∧
    ((evidenceOf .proceedings).alsoAppliesToPartner claim extinction active 48 .proceedings).established ∧
    ((evidenceOf .deferral).alsoAppliesToPartner claim extinction active 48 .deferral).established ∧
    ((evidenceOf .forceMajeure).alsoAppliesToPartner claim extinction active 48 .forceMajeure).established ∧
    (prematurelyAttributed.alsoAppliesToPartner claim extinction active 48 .negotiating).established false ∧
    isOpen ({prematurelyAttributed with earlierContinuation := .unknown}.alsoAppliesToPartner claim extinction active 48 .negotiating) ∧
    ({prematurelyAttributed with earlierContinuation := .found (some verifiedTransfer)}.alsoAppliesToPartner claim extinction active 48 .negotiating).established ∧
    (({(evidenceOf .renewal) with membershipAtExtinction := {knownMember with assessedAt := 42,legalMembershipAtMarker := .no}}).alsoAppliesToPartner
      claim extinction active 48 .renewal).established false ∧
    isOpen ({(evidenceOf .proceedings) with debt := "Andere Forderung"}.alsoAppliesToPartner claim extinction active 48 .proceedings) ∧
    ((evidenceOf .deferral).alsoAppliesToPartner claim extinction active 48 .forceMajeure).established false := by decide +kernel

private def result (id label : String) (sources : List String) (g : Guard) : Branch String :=
  ⟨id,sources,subject.company,label,g,none⟩
private def demo (id desc : String) (findings : List (Branch String)) : PackageCase := ⟨id,desc,findings,some 48,[],[]⟩

def cases : List PackageCase := [
  demo "738-LIQUIDATOREN-MELDEN-ERLÖSCHEN" "Die Liquidation endet bei Marke 42. Das zuständige Registergericht erhält die Anmeldung bei Marke 44. Luise war zur Liquidatorin berufen, ohne selbst Gesellschafterin zu sein." [
    result "anmeldepflicht" "Nach tatsächlichem Ende trifft die Anmeldepflicht die tatsächlich amtierenden Liquidatoren der eingetragenen Gesellschaft"
      [filingSource] (required.mustReport active 48),
    result "anmeldung-durch-liquidatoren" "Die tatsächlich zugegangene Anmeldung ist allen amtierenden Liquidatoren einschließlich der Nichtgesellschafterin Luise zugeordnet"
      [filingSource] (report.reportedByAllLiquidators required active 48),
    result "alle-gesellschafter-reichen-nicht" "Die Anmeldung sämtlicher Gesellschafter erfüllt die Pflicht auch ohne Mitwirkung der berufenen Luise"
      [filingSource] (onlyPartners.reportedByAllLiquidators required active 48),
    result "neu-berufene-liquidatorin" "Die bei Abschluss amtierende neue Liquidatorin Greta hat die Anmeldung als dann allein zuständige Person wirksam vorgenommen"
      [filingSource] (reportOfGreta.reportedByAllLiquidators appointedBeforeCompletion active 48),
    result "eigenständig-wirksame-weitere-mitwirkung" "Luises eigenständig bestätigte zweite Anmeldungshandlung trägt ihre Mitwirkung trotz eines streitigen ersten Vorgangs"
      [filingSource] (supportedReport.reportedByAllLiquidators required active 48)],
  demo "739-KENNTNIS-EINTRAGUNG-UND-KALENDER" "Die GbR ist erloschen. Die Gläubigerin erfährt dies im Grundfall am 20. April 2026, während das Erlöschen am 15. Mai eingetragen wird. Varianten unterscheiden fehlenden Nachweis der früheren Kenntnis, eine kürzere Frist der Gesellschaft und ein tatsächlich individuell bereits tituliertes Recht." [
    result "kenntnis-zuerst" "Der erste Verjährungsauslöser ist die nachgewiesene positive Kenntnis vom tatsächlich erfolgten Erlöschen am 20. April 2026"
      [knowledgeSource] (knownByBoth.withFirst claim active (exactStartingDay knewEarlyDay)),
    result "register-zuerst" "Ohne vorherige Kenntnis ist die rechtswirksame Registereintragung am 15. Mai 2026 der tatsächliche erste Verjährungsauslöser"
      [registrySource] (onlyRegistry.withFirst claim active (exactStartingDay registryDay)),
    result "genauer-beginn-offen" "Die spätere Eintragung beweist bei unbekannter möglicher früherer Kenntnis bereits den ersten Verjährungsauslöser"
      [registrySource,knowledgeSource] (uncertainKnowledge.withFirst claim active (exactStartingDay registryDay)),
    result "widersprüchliche-auslöser" "Dieselbe zu unterschiedlichen Zeitpunkten festgestellte Vorgangskennung genügt als sicherer Nachweis des bereits eingetretenen Verjährungsbeginns"
      [registrySource,knowledgeSource] ({knownByBoth with through := 45,register := .found (some aliasedExtinction)}.byThisDate claim active),
    result "kalenderende-fünf-jahre" "Die besondere Fünfjahresfrist aus dem maßgeblichen konkreten Ereignis hat die rechnerische Endgrenze 20. April 2031"
      [fiveYearsSource] (limitation.withCalendarEnd claim active (exactDate earlyEnd)),
    result "gesellschaft-früher" "Der begehrte Anspruch ist hier durch die tatsächlich kürzere Frist der Gesellschaft bis zum 31. Dezember 2029 begrenzt"
      [shorterCompanySource] (earlierCompanyEnd.withEnd limitation claim active (exactDate (PlainDate.ofYearMonthDayClip 2029 12 31))),
    result "persönlicher-titel" "Die spezielle Fünfjahresrechnung findet im geprüften Profil trotz des bereits vorher bestehenden persönlichen Titels Anwendung"
      [fiveYearsSource] ({limitation with title := .found (some oldTitle)}.withCalendarEnd claim active (exactDate earlyEnd))],
  demo "739-HEMMUNG-UND-NEUBEGINN" "Alma gehörte beim Erlöschen zum Gesellschafterkreis. In verschiedenen Varianten ist gegenüber genau derselben Gesellschaftsverbindlichkeit ein konkret belegter Neubeginn oder eine der ausdrücklich genannten Hemmungen wirksam." [
    result "neubeginn" "Der tatsächlich für die Gesellschaftsverbindlichkeit festgestellte Neubeginn wirkt auch für Alma"
      [renewalSource] ((evidenceOf .renewal).alsoAppliesToPartner claim extinction active 48 .renewal),
    result "verhandlungen" "Die konkret nachgewiesene Hemmung nach § 203 wirkt auch für Alma"
      [negotiationSource] ((evidenceOf .negotiating).alsoAppliesToPartner claim extinction active 48 .negotiating),
    result "rechtsverfolgung" "Die konkret nachgewiesene Hemmung nach § 204 wirkt für dieselbe Verbindlichkeit auch für Alma"
      [lawsuitSource] ((evidenceOf .proceedings).alsoAppliesToPartner claim extinction active 48 .proceedings),
    result "leistungsverweigerungsrecht" "Die tatsächlich nach § 205 für die Gesellschaftsverbindlichkeit tragende Hemmung wirkt auch für Alma"
      [restraintSource] ((evidenceOf .deferral).alsoAppliesToPartner claim extinction active 48 .deferral),
    result "höhere-gewalt" "Die in dieser Variante belegte Hemmung nach § 206 wirkt für dieselbe Verbindlichkeit auch für Alma"
      [forceSource] ((evidenceOf .forceMajeure).alsoAppliesToPartner claim extinction active 48 .forceMajeure)]]

def package : Package := ⟨"partnership-extinction-and-liability-limitation","Erlöschen der GbR und Verjährung persönlicher Haftung nach §§ 738–739 BGB",cases⟩

end GermanLegalLean.BGB.PartnershipLiabilityLimitationCases
