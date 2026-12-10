import GermanLegalLean.Statutes.HGB.BrokerDiary
import GermanLegalLean.Statutes.HGB.BrokerStatusCases

namespace GermanLegalLean.HGB.BrokerDiary
namespace Examples

open BGB.AvoidanceGrounds (Moment)

def status := BrokerStatus.Examples.goods
def day := date("2026-06-12")
def atSecond (second : Fin 86400) : Moment := ⟨day,second⟩
def sale : BrokerClosingNote.SaleTerms := ⟨"Kupfer","100 kg","400 EUR","20. Juni"⟩
def contents : BrokerClosingNote.Deal :=
  ⟨status.client,"Metallhandel Süd","Kupferkauf","Frei Lager",some sale⟩
def firstDeal : ClosedDeal := ⟨"K-17",status,atSecond 32400,contents⟩
def secondDeal : ClosedDeal := { firstDeal with id := "K-18", closedAt := atSecond 43200 }
def firstEntry : Entry := ⟨firstDeal.id,status.assessment.subject,contents.left,contents.right,
  firstDeal.closedAt,atSecond 34200,[("Gegenstand","Kupferkauf"),("Bedingungen","Frei Lager"),
  ("Gattung","Kupfer"),("Menge","100 kg"),("Preis","400 EUR"),("Lieferzeit","20. Juni")]⟩
def secondEntry : Entry :=
  { firstEntry with transactionId := secondDeal.id, closedAt := secondDeal.closedAt, enteredAt := atSecond 46800 }
def dailySignature : Signature :=
  ⟨status.assessment.subject,atSecond 64800,[firstEntry,secondEntry],.handwritten .yes⟩
def books : Bookkeeping := ⟨.yes,.yes,.yes,.yes,.yes,true,false,.digitalCopy,.yes,.yes,.yes,.yes,.yes⟩
def compliant : Review := ⟨status,date("2026-06-13"),.yes,.yes,
  [firstDeal,secondDeal],[firstEntry,secondEntry],[dailySignature],books⟩
def noDiary : Review := { compliant with diaryKept := .no, entries := [], signatures := [] }
def noSignature : Review := { compliant with signatures := [] }
def late : Review := { compliant with entries := [firstEntry,
    { secondEntry with enteredAt := ⟨date("2026-06-13"),3600⟩ }] }
def incomplete : Review := { compliant with entries := [firstEntry] }
def reversed : Review := { compliant with entries := [secondEntry,firstEntry] }
def missingPrice : Review := { compliant with entries := [firstEntry,
    { secondEntry with terms := secondEntry.terms.filter (fun t => t.1 != "Preis") }] }
def wrongParty : Review := { compliant with entries := [firstEntry,{ secondEntry with secondParty := "Dritter" }] }
def qualifiedSig : Review := { compliant with signatures := [
    { dailySignature with form := .electronic status.assessment.subject .yes }] }
def simpleSig : Review := { compliant with signatures := [
    { dailySignature with form := .electronic status.assessment.subject .no }] }
def nameless : Review := { compliant with signatures := [{ dailySignature with form := .electronic "" .yes }] }
def partialSignature : Review := { compliant with signatures := [{ dailySignature with signedEntries := [firstEntry] }] }
def separatelySigned : Review := { compliant with signatures := [
    { dailySignature with signedEntries := [firstEntry], signedAt := atSecond 35000 },
    { dailySignature with signedEntries := [secondEntry] }] }
def tooEarly : Review := { compliant with signatures := [{ dailySignature with signedAt := atSecond 40000 }] }
def openSig : Review := { compliant with signatures := [
    { dailySignature with form := .electronic status.assessment.subject .unknown }] }
def onlyExemptDeals (s : BrokerStatus.Review) : Review := { noDiary with
  status := s
  deals := [{ firstDeal with status := s },{ secondDeal with status := s }] }
def retail : Review := onlyExemptDeals { status with goodsInRetailTrade := .yes }
def insurance : Review := onlyExemptDeals { status with object := .insurance }
def savings : Review := onlyExemptDeals { status with object := .buildingSocietySavings }
def mixedInsuranceStatus : Review := { compliant with status := insurance.status }
def mixed : Review := { compliant with deals := [firstDeal, secondDeal,
    { firstDeal with id := "V-25", status := insurance.status }] }
def openCoverage : Review := { compliant with inventoryComplete := .unknown }
def observedDefect : Review := { missingPrice with inventoryComplete := .no }
def missingEvidence : Review := { noSignature with inventoryComplete := .no }
def lost : Review := { compliant with bookkeeping := { books with stillRetained := .no } }
def unreadable : Review := { compliant with bookkeeping := { books with availableAndReadable := .no } }
def overwritten : Review := { compliant with bookkeeping := { books with originalAndChangesTraceable := .no } }
def printout : Review := { compliant with bookkeeping := { books with storage := .printout } }
def unreadableDuringUse : Review := { printout with bookkeeping := { printout.bookkeeping with digitalDataReadableDuringKeeping := .no } }
def legiblePaper : Review := { printout with bookkeeping := { printout.bookkeeping with availableAndReadable := .no } }
def improperFiling : Review := { compliant with bookkeeping :=
  { books with digitalBook := false, looseFiling := true, storage := .paperOriginal, compliantProcedure := .no } }
def lastSecond : Moment := endOfDay date("2036-12-31")
def lastEntryYearEnd := endOfDay date("2026-12-31")
def firstDayOfPeriod : Moment := ⟨date("2027-01-01"),0⟩
def followingYear : Moment := ⟨date("2037-01-01"),0⟩
def reviewedAt (t : Moment) : Review := { compliant with
  status := { status with assessment := { status.assessment with asOf := t } } }
def finalDay : Review := { reviewedAt lastSecond with bookkeeping := { books with stillRetained := .no } }
def afterEnd : Review := { reviewedAt followingYear with bookkeeping := { books with stillRetained := .no } }

set_option maxHeartbeats 1400000
set_option maxRecDepth 8192

theorem diary_duty_depends_on_broker_status_and_statutory_exceptions :
    compliant.mustKeepDiary.established ∧ noDiary.omitsRequiredDiary.established ∧
    compliant.omitsRequiredDiary.established false ∧ retail.mustKeepDiary.established false ∧
    insurance.mustKeepDiary.established false ∧ savings.mustKeepDiary.established false ∧
    mixedInsuranceStatus.mustKeepDiary.established ∧ mixedInsuranceStatus.bookkeepingMet.established := by decide

theorem all_covered_contracts_must_be_entered_on_the_day_of_conclusion :
    compliant.everyDealOnTime.established ∧ mixed.everyDealOnTime.established ∧
    late.everyDealOnTime.established false ∧ incomplete.everyDealOnTime.established false := by decide

theorem entries_follow_the_time_of_conclusion :
    compliant.chronological.established ∧ reversed.chronological.established false := by decide

theorem entries_identify_both_parties_and_applicable_sale_particulars :
    compliant.allParticulars.established ∧ missingPrice.allParticulars.established false ∧
    wrongParty.allParticulars.established false := by decide

theorem observed_defect_is_distinct_from_missing_evidence :
    observedDefect.defectiveDiary.established ∧
    !(missingEvidence.defectiveDiary.established || missingEvidence.defectiveDiary.established false) := by decide

theorem day_signature_must_cover_all_entries_and_meet_the_statutory_form :
    compliant.everyDaySigned.established ∧ qualifiedSig.everyDaySigned.established ∧
    separatelySigned.everyDaySigned.established ∧ simpleSig.everyDaySigned.established false ∧ nameless.everyDaySigned.established false ∧
    partialSignature.everyDaySigned.established false ∧ tooEarly.everyDaySigned.established false ∧
    !(openSig.everyDaySigned.established || openSig.everyDaySigned.established false) := by decide

theorem ledger_form_and_retention_have_independent_conditions :
    compliant.bookkeepingMet.established ∧ printout.bookkeepingMet.established ∧
    unreadableDuringUse.bookkeepingMet.established false ∧ legiblePaper.bookkeepingMet.established ∧
    improperFiling.bookkeepingMet.established false ∧ unreadable.bookkeepingMet.established false ∧
    overwritten.bookkeepingMet.established false ∧ lost.bookkeepingMet.established false := by decide

theorem retention_ends_at_close_of_tenth_following_calendar_year :
    (compliant.mustPreserveAt lastEntryYearEnd).established ∧ (compliant.retentionRunsAt lastEntryYearEnd).established false ∧
    (compliant.retentionRunsAt firstDayOfPeriod).established ∧ (compliant.retentionRunsAt lastSecond).established ∧ (compliant.retentionRunsAt followingYear).established false ∧
    finalDay.bookkeepingMet.established false ∧ afterEnd.bookkeepingMet.established := by decide

private def row (id details : String) (r : Review) : BGB.PackageCase :=
  let a := r.status.assessment
  ⟨"hgb-broker-diary-" ++ id,details,[
    a.finding dutySource [dutySource] "Für die Vermittlungstätigkeit gilt die Tagebuchpflicht" r.mustKeepDiary,
    a.finding dailySource [dailySource] "Alle eintragungspflichtigen Abschlüsse wurden am Abschlusstag eingetragen"
      (.all [r.auditScope,r.everyDealOnTime]),
    a.finding orderSource [orderSource] "Die Eintragungen folgen der Zeitfolge der Geschäftsabschlüsse"
      (.all [r.auditScope,r.chronological]),
    a.finding contentSource [contentSource] "Die Eintragungen enthalten die geschäftsbezogenen Angaben des § 94 Abs. 1"
      (.all [r.auditScope,r.allParticulars]),
    a.finding signatureSource [signatureSource] "Der Makler hat die vollständigen Tagesbestände formgerecht unterzeichnet"
      (.all [r.auditScope,r.everyDaySigned]),
    a.finding booksSource [booksSource] "Die geprüften Vorgaben zur Führung und Aufbewahrung des Tagebuchs sind erfüllt"
      r.bookkeepingMet,
    a.finding "missing-diary" [dutySource] "Der Makler führt trotz Pflicht kein Tagebuch" r.omitsRequiredDiary,
    a.finding "defective-diary" [dailySource,orderSource,contentSource,signatureSource]
      "Die Führung des vorhandenen Tagebuchs genügt § 100 Abs. 1 nicht" r.defectiveDiary,
    a.finding "preservation" [booksSource] "Das Tagebuch muss am Stichtag noch erhalten werden" (r.mustPreserveAt a.asOf),
    a.finding "retention" [booksSource] "Die reguläre Aufbewahrungsfrist läuft am Stichtag"
      (r.retentionRunsAt a.asOf)],a.asOf.tick?,[],[]⟩

def cases : List BGB.PackageCase := [
  row "compliant" "Zwei Großhandelskäufe stehen vollständig und in Zeitfolge im unterschriebenen Tagesbestand." compliant,
  row "no-diary" "Das Maklerhaus führt trotz seiner Großhandelsvermittlung kein Tagebuch." noDiary,
  row "no-signature" "Die Tagesseite ist nicht unterschrieben." noSignature,
  row "late" "Der zweite Kauf wird erst am Folgetag eingetragen." late,
  row "omitted" "Der zweite Abschluss fehlt im Tagebuch." incomplete,
  row "wrong-order" "Der zweite Kauf steht vor dem früher abgeschlossenen ersten Kauf." reversed,
  row "missing-price" "Beim zweiten Warenverkauf fehlt der Preis." missingPrice,
  row "wrong-party" "Beim zweiten Kauf ist ein Dritter als zweite Vertragspartei eingetragen." wrongParty,
  row "qualified" "Eine qualifizierte elektronische Signatur mit hinzugefügtem Namen erfasst den ganzen Tag." qualifiedSig,
  row "simple-signature" "Der elektronische Namenszusatz trägt nur eine einfache Signatur." simpleSig,
  row "missing-name" "Der Namenszusatz fehlt beim elektronisch qualifiziert signierten Tagesbestand." nameless,
  row "partial-signature" "Die Unterschrift deckt nur die erste von zwei Eintragungen." partialSignature,
  row "separate-signatures" "Der Makler unterzeichnet die erste Eintragung vormittags und die zweite am Nachmittag desselben Tages." separatelySigned,
  row "signed-too-early" "Das Maklerhaus unterzeichnet vor der zweiten Eintragung." tooEarly,
  row "open-signature" "Ob die elektronische Signatur qualifiziert ist, bleibt ungeklärt." openSig,
  row "retail" "Der Makler vermittelt Waren im Kleinverkehr." retail,
  row "insurance" "Der Makler vermittelt Versicherungsverträge." insurance,
  row "savings" "Der Makler vermittelt Bausparverträge." savings,
  row "mixed" "Zwei Großhandelsvermittlungen sind erfasst; ein Versicherungsabschluss bleibt außerhalb des Tagebuchs." mixed,
  row "insurance-and-wholesale" "Ein weiterer Versicherungsauftrag lässt die Tagebuchpflicht für die feststehenden Großhandelsabschlüsse bestehen." mixedInsuranceStatus,
  row "open-inventory" "Ob der geprüfte Bestand alle Abschlüsse und Tagesunterlagen enthält, ist offen." openCoverage,
  row "defect-with-incomplete-evidence" "In der vorliegenden Eintragung fehlt der Preis. Teile der übrigen Unterlagen fehlen." observedDefect,
  row "missing-signature-evidence" "Im lückenhaften Bestand ist keine Unterschrift überliefert." missingEvidence,
  row "lost" "Das Tagebuch wurde während der zehnjährigen Aufbewahrungsfrist vernichtet." lost,
  row "unreadable" "Die digitale Wiedergabe kann innerhalb angemessener Frist nicht mehr lesbar gemacht werden." unreadable,
  row "overwritten" "Der ursprüngliche Inhalt überschriebener Eintragungen lässt sich nicht mehr feststellen." overwritten,
  row "printout" "Das elektronisch erstellte Tagebuch wird als getreuer Ausdruck aufbewahrt." printout,
  row "digital-keeping-unreadable" "Während der digitalen Führung waren die Daten unlesbar. Ein späterer lesbarer Ausdruck liegt vor." unreadableDuringUse,
  row "archived-printout" "Das ursprünglich lesbare digitale Tagebuch ist als getreuer Ausdruck erhalten. Die ursprüngliche Datei ist nicht mehr lesbar." legiblePaper,
  row "loose-filing" "Das Verfahren der Belegablage entspricht den Grundsätzen ordnungsmäßiger Buchführung nicht." improperFiling,
  row "before-period" "Das Tagebuch ist schon am letzten Tag des Eintragungsjahres zu erhalten. Der zehnjährige Fristlauf beginnt mit Jahresschluss." (reviewedAt lastEntryYearEnd),
  row "first-day-of-period" "Mit Beginn des Folgejahrs läuft die zehnjährige Aufbewahrungsfrist." (reviewedAt firstDayOfPeriod),
  row "last-second" "Bei letzter Eintragung 2026 fehlt das Tagebuch bereits am Ende des 31. Dezember 2036." finalDay,
  row "after-deadline" "Seit dem 1. Januar 2037 ist die reguläre Frist für das Tagebuch mit letzter Eintragung 2026 beendet." afterEnd
]

end Examples

def package : BGB.Package := ⟨"broker-diary","Führung und Aufbewahrung des Handelsmaklertagebuchs nach § 100 HGB",Examples.cases⟩

end GermanLegalLean.HGB.BrokerDiary
