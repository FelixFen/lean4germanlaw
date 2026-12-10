import GermanLegalLean.Statutes.HGB.AgentCommissionAccounts

namespace GermanLegalLean.HGB.AgentCommissionAccounts
namespace Examples

def ordinary : Review := {
  assessment := ⟨"Provisionen aus dem Bezirk Süd im Januar 2028",⟨date("2028-03-16"),0⟩,.yes⟩
  agencyRelationship := .yes, commissionForPeriod := .yes
  interval := .monthlyDefault, proposedInterval := 1, periodEnd := some date("2028-01-31")
  statement := .occurred ⟨date("2028-02-02"),0⟩, withoutCulpableDelay := .yes
  accountingStageReached := .yes, transaction := .commissionable
  materiality := ⟨.yes,.no,.no⟩, grounds := ⟨.no,.no,.no,.no,.no⟩
  principalChoice := .agent, inspector := .agent, designatedByAgent := .no
  recordKind := .commercialBook, recordNecessaryToVerify := .yes, term := .preserveRights }
def quarter := { ordinary with interval := .agreed 3, proposedInterval := 3 }
def twoMonths := { ordinary with interval := .agreed 2, proposedInterval := 2 }
def fourMonths := { ordinary with interval := .agreed 4, proposedInterval := 4 }
def wrongPeriod := { ordinary with proposedInterval := 2 }
def intervalOpen := { ordinary with interval := .unknown }
def lastDay := { ordinary with statement := .occurred ⟨date("2028-02-29"),0⟩ }
def late := { ordinary with statement := .occurred ⟨date("2028-03-01"),0⟩ }
def delayed := { ordinary with withoutCulpableDelay := .no }
def unknownDate := { ordinary with periodEnd := none }
def refusedStatement := { ordinary with statement := .absent, transaction := .potentiallyCommissionable }
def unrelated := { ordinary with transaction := .clearlyOutside }
def transactionOpen := { ordinary with transaction := .unknown }
def earlyRequest := { ordinary with accountingStageReached := .no }
def maturityOnly := { ordinary with materiality := ⟨.no,.yes,.no⟩ }
def amountOnly := { ordinary with materiality := ⟨.no,.no,.yes⟩ }
def irrelevant := { ordinary with materiality := ⟨.no,.no,.no⟩ }
def materialityOpen := { ordinary with materiality := ⟨.no,.unknown,.no⟩ }
def refused := { ordinary with grounds := ⟨.yes,.no,.no,.no,.no⟩ }
def wrongAccounts := { ordinary with grounds := ⟨.no,.yes,.no,.no,.no⟩ }
def incompleteAccounts := { ordinary with grounds := ⟨.no,.no,.yes,.no,.no⟩ }
def wrongExtract := { ordinary with grounds := ⟨.no,.no,.no,.yes,.no⟩ }
def incompleteExtract := { ordinary with grounds := ⟨.no,.no,.no,.no,.yes⟩ }
def groundsOpen := { ordinary with grounds := ⟨.no,.no,.no,.disputed,.no⟩ }
def auditor := { refused with principalChoice := .qualifiedExpert, inspector := .auditor, designatedByAgent := .yes }
def bookExpert := { auditor with inspector := .swornBookExpert }
def principalDesignated := { auditor with designatedByAgent := .no }
def unqualified := { auditor with inspector := .other }
def choiceOpen := { refused with principalChoice := .undecided }
def receipt := { refused with recordKind := .otherDocument }
def unrelatedFile := { receipt with recordNecessaryToVerify := .no }
def nonDocument := { refused with recordKind := .outside }
def necessityOpen := { refused with recordNecessaryToVerify := .unknown }
def exclusion := { ordinary with term := .excludeProtectedRight }
def restriction := { ordinary with term := .limitProtectedRight }
def otherTerm := { ordinary with term := .otherSubject }
def termOpen := { ordinary with term := .unknown }

set_option maxRecDepth 8192
set_option maxHeartbeats 800000

theorem monthly_cases :
    ordinary.monthlyDuty.established ∧
    quarter.monthlyDuty.established false ∧
    wrongPeriod.monthlyDuty.established false ∧
    !(intervalOpen.monthlyDuty.established || intervalOpen.monthlyDuty.established false) := by decide

theorem extension_cases :
    quarter.permittedExtension.established ∧
    twoMonths.permittedExtension.established ∧
    fourMonths.permittedExtension.established false ∧
    wrongPeriod.permittedExtension.established false ∧
    !(intervalOpen.permittedExtension.established || intervalOpen.permittedExtension.established false) := by decide

theorem deadline_cases :
    ordinary.timelyStatement.established ∧
    lastDay.timelyStatement.established ∧
    late.timelyStatement.established false ∧
    delayed.timelyStatement.established false ∧
    refusedStatement.timelyStatement.established false ∧
    !(unknownDate.timelyStatement.established || unknownDate.timelyStatement.established false) := by decide

theorem extract_cases :
    ordinary.extractMustInclude.established ∧
    refusedStatement.extractMustInclude.established ∧
    unrelated.extractMustInclude.established false ∧
    earlyRequest.extractMustInclude.established false ∧
    !(transactionOpen.extractMustInclude.established || transactionOpen.extractMustInclude.established false) := by decide

theorem disclosure_cases :
    ordinary.informationRight.established ∧
    maturityOnly.informationRight.established ∧
    amountOnly.informationRight.established ∧
    irrelevant.informationRight.established false ∧
    !(materialityOpen.informationRight.established || materialityOpen.informationRight.established false) := by decide

theorem exam_cases :
    refused.inspectionRight.established ∧
    wrongAccounts.inspectionRight.established ∧
    incompleteAccounts.inspectionRight.established ∧
    wrongExtract.inspectionRight.established ∧
    incompleteExtract.inspectionRight.established ∧
    ordinary.inspectionRight.established false ∧
    !(groundsOpen.inspectionRight.established || groundsOpen.inspectionRight.established false) := by decide

theorem choice_cases :
    refused.permittedInspector.established ∧
    auditor.permittedInspector.established ∧
    bookExpert.permittedInspector.established ∧
    principalDesignated.permittedInspector.established false ∧
    unqualified.permittedInspector.established false ∧
    !(choiceOpen.permittedInspector.established || choiceOpen.permittedInspector.established false) := by decide

theorem records_cases :
    refused.recordWithinInspection.established ∧
    receipt.recordWithinInspection.established ∧
    unrelatedFile.recordWithinInspection.established false ∧
    nonDocument.recordWithinInspection.established false ∧
    !(necessityOpen.recordWithinInspection.established || necessityOpen.recordWithinInspection.established false) := by decide

theorem protection_cases :
    exclusion.ineffectiveRestriction.established ∧
    restriction.ineffectiveRestriction.established ∧
    ordinary.ineffectiveRestriction.established false ∧
    otherTerm.ineffectiveRestriction.established false ∧
    !(termOpen.ineffectiveRestriction.established || termOpen.ineffectiveRestriction.established false) := by decide

private def row (id description : String) (r : Review) : BGB.PackageCase :=
  let a := r.assessment
  ⟨"hgb-agent-commission-accounts-" ++ id,description,[
    a.finding monthlySource [monthlySource] "Es ist im monatlichen Regelturnus über die zustehende Provision abzurechnen" r.monthlyDuty,
    a.finding extensionSource [extensionSource] "Der vereinbarte längere Turnus bleibt innerhalb der gesetzlichen Höchstgrenze" r.permittedExtension,
    a.finding deadlineSource [deadlineSource] "Die Abrechnung erfolgte unverzüglich und innerhalb der kalendarischen Höchstfrist" r.timelyStatement,
    a.finding extractSource [extractSource] "Der Vertreter kann die Aufnahme des betreffenden Geschäfts in den Buchauszug verlangen" r.extractMustInclude,
    a.finding disclosureSource [disclosureSource] "Der Vertreter kann Mitteilung über den betreffenden wesentlichen Umstand verlangen" r.informationRight,
    a.finding examSource [examSource] "Verweigerung oder begründete Zweifel tragen das Einsichtsverlangen" r.inspectionRight,
    a.finding choiceSource [choiceSource] "Einsichtsweg und benannte Person entsprechen dem Wahlrecht und der gesetzlichen Prüferqualifikation" r.permittedInspector,
    a.finding recordsSource [recordsSource] "Einsicht ist in die konkrete zur Überprüfung erforderliche Unterlage zu gewähren" r.recordWithinInspection,
    a.finding protectionSource [protectionSource] "Die Klausel greift unwirksam in ein gesetzliches Kontrollrecht ein" r.ineffectiveRestriction],a.asOf.tick?,[],[]⟩

def cases : List BGB.PackageCase := [
  row "monthly" "Der Unternehmer rechnet die Januarprovisionen Anfang Februar ab." ordinary,
  row "quarter" "Für die Abrechnungen ist ein dreimonatiger Turnus vereinbart." quarter,
  row "two-months" "Die Parteien haben sich auf Zweimonatsperioden geeinigt." twoMonths,
  row "four-months" "Der Vertrag verschiebt die regelmäßige Abrechnung auf vier Monate." fourMonths,
  row "unagreed-extension" "Ohne Vereinbarung sollen zwei Monate zusammengefasst werden." wrongPeriod,
  row "interval-open" "Der vorgesehene Abrechnungsturnus ist ungeklärt." intervalOpen,
  row "leap-deadline" "Die im Einzelfall unverzügliche Abrechnung erfolgt am Schalttag." lastDay,
  row "outside-deadline" "Die Januarabrechnung wird am 1. März erteilt." late,
  row "culpably-delayed" "Die Abrechnung liegt vor der Höchstfrist, wurde aber schuldhaft verzögert." delayed,
  row "unknown-end" "Das Ende der betreffenden Abrechnungsperiode ist offen." unknownDate,
  row "refused-statement" "Eine geschuldete Abrechnung fehlt. Das betreffende Geschäft kommt für eine Provision in Betracht." refusedStatement,
  row "unrelated-transaction" "Ein fremder Geschäftsbereich ist eindeutig provisionsfremd." unrelated,
  row "relevance-open" "Die mögliche Zuordnung des Geschäfts zum Provisionsbereich ist ungeklärt." transactionOpen,
  row "before-accounting" "Der maßgebliche Abrechnungszeitpunkt ist noch nicht erreicht." earlyRequest,
  row "maturity-only" "Ein Beleg betrifft nur den Zeitpunkt der Fälligkeit." maturityOnly,
  row "calculation-only" "Ein zwischen Unternehmer und Kunde vereinbarter Sonderpreis ist allein für die Berechnung wesentlich." amountOnly,
  row "irrelevant" "Die verlangte Umstandsmitteilung betrifft nur das Betriebsausflugprogramm." irrelevant,
  row "materiality-open" "Die Wesentlichkeit des erfragten Umstands für die Fälligkeit ist ungeklärt." materialityOpen,
  row "refusal" "Der Unternehmer verweigert den Buchauszug und wählt Einsicht des Vertreters." refused,
  row "accounts-incorrect" "Zwei widersprüchliche Rechnungsbeträge begründen Zweifel an der Richtigkeit der Abrechnung." wrongAccounts,
  row "accounts-incomplete" "Eine nachweislich fehlende Abrechnungsposition begründet Vollständigkeitszweifel." incompleteAccounts,
  row "extract-incorrect" "Eine belegte falsche Stornierung begründet Zweifel an der Richtigkeit des Buchauszugs." wrongExtract,
  row "extract-incomplete" "Im Auszug fehlt ein belegtes Geschäft." incompleteExtract,
  row "grounds-open" "Die tatsächliche Grundlage konkreter Zweifel am Buchauszug ist streitig." groundsOpen,
  row "auditor" "Der Unternehmer wählt die Sachverständigenvariante. Der Vertreter bestimmt die Wirtschaftsprüferin." auditor,
  row "book-expert" "Ein vom Vertreter bestimmter vereidigter Buchsachverständiger soll prüfen." bookExpert,
  row "principal-designee" "Ausschließlich der Unternehmer bestimmt die Person des Wirtschaftsprüfers." principalDesignated,
  row "unqualified" "Als selbständiger Prüfer anstelle des Vertreters soll ein unqualifizierter Dritter Einsicht erhalten." unqualified,
  row "choice-open" "Ein Einsichtsgrund liegt vor, der Unternehmer hat den Weg noch nicht gewählt." choiceOpen,
  row "receipt" "Ein erforderlicher Lieferbeleg zählt zu den sonstigen Urkunden." receipt,
  row "unnecessary-document" "Der geforderte Beleg ist für die Überprüfung entbehrlich." unrelatedFile,
  row "other-object" "Ein anderes Objekt ist weder Geschäftsbuch noch sonstige Urkunde." nonDocument,
  row "necessity-open" "Die Erforderlichkeit des angeforderten Geschäftsbuchs ist ungeklärt." necessityOpen,
  row "excluded" "Eine Vertragsklausel schließt den Buchauszug vorab aus." exclusion,
  row "restricted" "Eine Vertragsklausel begrenzt die Einsicht auf eine einzige Position." restriction,
  row "other-term" "Die Klausel regelt ein anderes Vertragsrecht." otherTerm,
  row "term-open" "Die Reichweite der Vertragsklausel ist ungeklärt." termOpen
]

end Examples

def package : BGB.Package :=
  ⟨"agent-commission-accounts","Abrechnung, Buchauszug, Auskunft und Einsicht nach § 87c HGB",Examples.cases⟩

end GermanLegalLean.HGB.AgentCommissionAccounts
