import GermanLegalLean.Statutes.BGB.PartnershipInformationAndAccounts
import GermanLegalLean.Statutes.BGB.PartnershipFormationAndSeatCases

namespace GermanLegalLean.BGB.PartnershipInformationAndAccountsCases

open PartnershipFormationAndSeat PartnershipMemberContributions PartnershipManagement PartnershipInformationAndAccounts
open PartnershipFormationAndSeatCases (subject formation active rebutted time foundingMembers isOpen)
open Std.Time (PlainDate)

def access : AccessRequest := ⟨subject,"Alma","U-18","Buchungsunterlage der Gesellschaft",.inspect,foundingMembers 29,29,.toCapableSociety,.yes,.unknown⟩
def copy := {access with kind := .extract}
def supplement := {access with kind := .supplementaryInformation,subject := "Ergänzende Auskunft zur Zahlungsposition",informationIsSupplementaryForThisIssue := .yes}
def defaultAccess : AccessReview := .ordinary (.noOperativeDeviation subject (.chapter .section717Paragraph1) 29 .yes)
def internalAccess := {access with relation := .internalMembers "Béa" .yes}
def limited : Restriction := ⟨subject,access.id,.inspect,"Klausel U-18 beschränkt Akteneinsicht bei dieser Buchung",formation.founded,.yes,.unknown⟩
def necessary : NeedForAccess := ⟨subject,access.id,"Alma",29,.yes,.unknown,.unknown⟩
def suspicionOnly : NeedForAccess := {necessary with
  neededForExerciseOfOwnMembershipRights := .unknown
  reasonableIndicationOfDishonestManagement := .yes
  scopeNeededToReviewThatIndication := .yes}
def suspectWithoutRelation := {suspicionOnly with scopeNeededToReviewThatIndication := .unknown}

def orderAt (atTime : Tick) : ManagementAt := ⟨foundingMembers atTime,atTime,
  .statutoryAll (.noOperativeDeviation subject (.chapter .section715) atTime .yes)⟩
def managerReview : ManagementInformation := ⟨subject,"Béa","Kontobewegung im konkret geführten Geschäft",32,orderAt 32,.yes⟩
def request : CompanyDemand := ⟨subject,managerReview.topic,subject.company,"Béa",time "Auskunftsverlangen ist der Geschäftsführenden zugegangen" 30,.yes,.unknown⟩
def priorDemand := {request with access := time "Angebliches Ersuchen vor der Gesellschaftsgründung" 6}
def retirement : EndOfManagement := ⟨subject,"Béa",managerReview.topic,time "Béa beendet die konkrete Geschäftsführertätigkeit" 35,
  orderAt 32,.yes,.unknown⟩
def accountDemand : AccountingDemand := ⟨subject,retirement.topic,subject.company,"Béa",
  time "Rechenschaftsverlangen geht Béa als früherer Geschäftsführerin zu" 36,.yes,.unknown⟩
def reportingExclusion : ReportingExclusion := ⟨subject,"Ausschluss jeder Rechenschaft im bezeichneten Bereich",formation.founded,.accountAfterEnd,.yes⟩

def accountingDefault : AnnualDefault := ⟨subject,40,2026,.closeAccounts,.noOperativeDeviation subject (.chapter .section718) 40 .yes⟩
def annual : AnnualReview := ⟨subject,40,2026,accountingDefault,.closeAccounts,.yes⟩
def correctProfit := {annual with assumedDefault := {accountingDefault with task := .distributeProfit},task := .distributeProfit}
def incorrectlyAssumedProfit := {annual with task := .distributeProfit}
def yearEnd (d : Deadlines.Date) : Guard := .check "Gebundener Abschlussstichtag ist der letzte Kalendertag des Jahres 2026"
  (d == PlainDate.ofYearMonthDayClip 2026 12 31)
def nextDay (d : Deadlines.Date) : Guard := .check "Der gesetzliche Abrechnungsstichtag ist der erste Tag des Folgejahres"
  (d == PlainDate.ofYearMonthDayClip 2027 1 1)

set_option maxRecDepth 25000
set_option maxHeartbeats 100000000

theorem inspection_extraction_and_supplementary_information_are_separate_membership_rights :
    (access.mayObtain active defaultAccess).established ∧ (copy.mayObtain active defaultAccess).established ∧
    (supplement.mayObtain active defaultAccess).established ∧
    (internalAccess.mayObtain rebutted defaultAccess).established ∧
    ({supplement with informationIsSupplementaryForThisIssue := .no}.mayObtain active defaultAccess).established false ∧
    (access.displacesRestriction active limited necessary).established ∧
    (access.displacesRestriction active limited suspicionOnly).established ∧
    isOpen (access.displacesRestriction active limited suspectWithoutRelation) ∧
    isOpen (access.displacesRestriction active limited {suspicionOnly with neededForExerciseOfOwnMembershipRights := .no}) := by decide +kernel

theorem managing_members_reporting_duties_depend_on_their_actual_respective_triggers :
    (managerReview.mustNotifyWithoutRequest active .yes).established ∧
    (managerReview.mustAnswerDemand active request).established ∧
    isOpen (managerReview.mustAnswerDemand active priorDemand) ∧
    ({managerReview with manager := "Fremde Person"}.mustNotifyWithoutRequest active .yes).established false ∧
    (retirement.mustAccount active 36).established ∧ (retirement.mustAccount active 34).established false ∧
    (reportingExclusion.invalid active 36).established := by decide +kernel

theorem the_accounting_readings_differ_without_a_demand_and_agree_on_an_effective_demand_after_the_end :
    (retirement.mustAccountUnder active 37 .wording (.found none)).established ∧
    (retirement.mustAccountUnder active 37 .billRequiresDemand (.found none)).established false ∧
    isOpen (retirement.mustAccountUnder active 37 .billRequiresDemand .unknown) ∧
    (retirement.mustAccountUnder active 37 .billRequiresDemand (.found (some accountDemand))).established ∧
    ({retirement with ended := time "Tätigkeit später beendet" 38}.mustAccountUnder active 37 .billRequiresDemand
      (.found (some accountDemand))).established false := by decide +kernel

theorem year_end_applies_separately_to_accounts_and_profit_distribution :
    (annual.withAccountingBoundary active yearEnd).established ∧
    (correctProfit.withAccountingBoundary active yearEnd).established ∧
    (annual.withAccountingBoundary rebutted yearEnd).established ∧
    (annual.withAccountingBoundary active nextDay).established false ∧
    isOpen (incorrectlyAssumedProfit.withAccountingBoundary active yearEnd) := by decide +kernel

private def result (id label : String) (sources : List String) (g : Guard) : Branch String :=
  ⟨id,sources,subject.company,label,g,none⟩
private def demo (id desc : String) (atTime : Tick) (findings : List (Branch String)) : PackageCase :=
  ⟨id,desc,findings,some atTime,[],[]⟩

def cases : List PackageCase := [
  demo "717-EINSICHT-AUSZUG-UND-SCHUTZ" "Alma ist Gesellschafterin und begehrt Informationen über eine rechtlich konkret zugeordnete Buchung. Die Varianten unterscheiden Unterlage, Auszug, ergänzende Auskunft und vertragswidrig ausgeschlossenen Zugang." 29 [
    result "einsicht" "Alma darf die konkret bezeichnete Unterlage der Gesellschaft einsehen" [inspectSource] (access.mayObtain active defaultAccess),
    result "auszug" "Alma darf einen Auszug aus der konkret bezeichneten Unterlage anfertigen" [extractSource] (copy.mayObtain active defaultAccess),
    result "ergänzende-auskunft" "Alma kann die rechtlich ergänzende konkrete Auskunft in der bestimmten Gesellschaftsangelegenheit verlangen"
      [complementaryInfoSource] (supplement.mayObtain active defaultAccess),
    result "erforderlich" "Die Klausel steht der erforderlichen Wahrnehmung dieses eigenen Mitgliedschaftsrechts nicht entgegen"
      [indispensableInfoSource] (access.displacesRestriction active limited necessary),
    result "bedacht-aus-verdacht" "Rechtlich konkret begründeter Verdacht unredlicher Geschäftsführung und darauf zugeschnittene Einsicht tragen denselben Schutz"
      [dishonestySource] (access.displacesRestriction active limited suspicionOnly),
    result "wichtiger-informationsumfang-offen" "Aus dem Verdacht allein ist schon der genau begehrte Informationsumfang begründet"
      [dishonestySource] (access.displacesRestriction active limited suspectWithoutRelation)],
  demo "717-GESCHÄFTSFÜHRENDE-INFORMATION-UND-RECHENSCHAFT" "Béa führt zu den zuerst maßgeblichen Zeitpunkten das Geschäft. Später endet ihre Tätigkeit. Benötigte Nachricht, tatsächliches Auskunftsverlangen und das Ende lösen jeweils eine eigene Pflicht aus." 36 [
    result "erforderliche-nachricht" "Béa muss die als erforderlich festgestellte Nachricht von sich aus der Gesellschaft mitteilen"
      [updatesSource] (managerReview.mustNotifyWithoutRequest active .yes),
    result "erteilung-auf-verlangen" "Der rechtlich wirksame Zugang des konkreten Verlangens begründet die Auskunftspflicht"
      [answerDemandSource] (managerReview.mustAnswerDemand active request),
    result "verfrühtes-datum" "Die als vor der Gründung abgegeben bezeichnete Bitte derselben Gesellschaft trägt die Pflicht eindeutig"
      [answerDemandSource] (managerReview.mustAnswerDemand active priorDemand),
    result "abschließende-rechenschaft" "Die konkret beendete Tätigkeit begründet nach der Wortlaut-Lesart die Pflicht zur Rechenschaft"
      [accountSource] (retirement.mustAccountUnder active 36 .wording (.found none)),
    result "abschaffungsklausel" "Die konkret ermittelte Vertragsklausel zum Ausschluss der gesetzlichen Rechenschaftspflicht ist unwirksam"
      [noExclusionSource] (reportingExclusion.invalid active 36)],
  demo "717-RECHENSCHAFT-ZWEI-LESARTEN" "Béas Geschäftsführung endet nachweislich bei Marke 35. Im vollständig geklärten Grundfall verlangt die Gesellschaft bis zur Bewertung bei Marke 37 keine Rechenschaft. Die Variante mit wirksamem Verlangen enthält einen Zugang bei Marke 36." 37 [
    result "wortlaut-lesart-ohne-verlangen" "Nach der Wortlaut-Lesart entsteht die abschließende Rechenschaftspflicht ohne gesondertes Verlangen"
      [accountSource] (retirement.mustAccountUnder active 37 .wording (.found none)),
    result "begründungs-lesart-ohne-verlangen" "Nach der Lesart der Gesetzesbegründung entsteht die abschließende Rechenschaftspflicht im selben Fall"
      [accountSource] (retirement.mustAccountUnder active 37 .billRequiresDemand (.found none)),
    result "begründungs-lesart-mit-verlangen" "Nach der Lesart der Gesetzesbegründung begründen das Ende und das konkret wirksame Verlangen die abschließende Rechenschaftspflicht"
      [accountSource] (retirement.mustAccountUnder active 37 .billRequiresDemand (.found (some accountDemand)))],
  demo "718-KALENDERJAHRESENDE" "Das konkret geprüfte Kalenderjahr ist 2026. Die ermittelte Abrechnungsabrede und eine gesonderte Prüfung der Gewinnverteilung werden getrennt in die Fälle eingesetzt." 40 [
    result "rechnungsabschluss" "Die gesetzliche Ausgangsregel setzt den Rechnungsabschluss auf das Ende des 31. Dezember 2026"
      [yearEndAccountsSource] (annual.withAccountingBoundary active yearEnd),
    result "gewinnverteilung" "Nach eigener vertraglicher Prüfung gilt derselbe Kalenderjahresstichtag auch für die Gewinnverteilung"
      [yearEndDistributionSource] (correctProfit.withAccountingBoundary active yearEnd),
    result "falscher-stichtag" "Der gesetzliche Jahresstichtag für den Rechnungsabschluss ist der erste Tag des Folgejahres"
      [yearEndAccountsSource] (annual.withAccountingBoundary active nextDay),
    result "urteil-nur-abschluss-bekannt" "Eine nur für den Rechnungsabschluss festgestellte gesetzliche Fassung entscheidet auch die Gewinnverteilung"
      [yearEndDistributionSource] (incorrectlyAssumedProfit.withAccountingBoundary active yearEnd)]]

def package : Package := ⟨"partnership-information-and-accounts","Informationsrechte, Geschäftsführendenpflichten und Rechnungsabschluss nach §§ 717 und 718 BGB",cases⟩

end GermanLegalLean.BGB.PartnershipInformationAndAccountsCases
