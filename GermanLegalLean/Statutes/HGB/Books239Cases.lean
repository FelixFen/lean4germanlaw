import GermanLegalLean.Statutes.HGB.Books239
import GermanLegalLean.Statutes.HGB.Books238Cases

namespace GermanLegalLean.HGB.Books239
namespace Examples

def merchant := Books238.Examples.merchant
def records : Record := ⟨"Journal","Betrieb H1",.dataCarrier,.yes,.yes,.yes,.yes,.yes,.yes,.yes,.yes,.yes,.yes,.yes⟩
def deadLanguage : Record := { records with livingLanguage := .no }
def codeUnclear : Record := { records with symbolsUnambiguousWhenUsed := .no }
def late : Record := { records with timely := .no }
def inaccurate : Record := { records with accurate := .no }
def disorder : Record := { records with ordered := .no }
def incomplete : Record := { records with complete := .no }
def overwrite : Record := { records with originalRemainsDeterminate := .no }
def timestampMissing : Record := { records with laterChangeClearlyIdentifiable := .no }
def unapprovedProcess : Record := { records with mediumAndProcedureProper := .no }
def paperVouchers : Record := { records with medium := .orderedVouchers }
def ordinaryBook : Record := { records with medium := .book }
def deletedEarly : Record := { records with availableThroughoutRetention := .no }
def unreadable : Record := { records with alwaysReadableInReasonableTime := .no }
def availabilityOpen : Record := { records with availableThroughoutRetention := .unknown }
def differentBusiness : Record := { records with businessId := "Andere Gesellschaft" }

theorem living_language_and_unambiguous_symbols_are_separate :
    (records.usesLivingLanguage merchant).established ∧ (records.symbolsClear merchant).established ∧
    (deadLanguage.usesLivingLanguage merchant).established false ∧
    (codeUnclear.symbolsClear merchant).established false := by decide

theorem each_ordinary_recording_requirement_is_needed :
    (records.entriesProper merchant).established ∧ (late.entriesProper merchant).established false ∧
    (inaccurate.entriesProper merchant).established false ∧ (disorder.entriesProper merchant).established false ∧
    (incomplete.entriesProper merchant).established false := by decide

theorem keeping_original_and_identifying_later_amendments_are_distinct :
    (records.originalPreserved merchant).established ∧ (records.changeDistinguishable merchant).established ∧
    (overwrite.originalPreserved merchant).established false ∧
    (timestampMissing.originalPreserved merchant).established ∧
    (timestampMissing.changeDistinguishable merchant).established false := by decide

theorem electronic_and_voucher_options_depend_on_procedure_and_base_rules :
    (records.alternativeMeetsCorrespondingRules merchant).established ∧
    (paperVouchers.alternativeMeetsCorrespondingRules merchant).established ∧
    (unapprovedProcess.alternativeFormAllowed merchant).established false ∧
    (ordinaryBook.alternativeFormAllowed merchant).established false ∧
    (timestampMissing.alternativeMeetsCorrespondingRules merchant).established false := by decide

theorem electronic_access_needs_both_retention_and_legibility :
    (records.electronicAccessible merchant).established ∧ (deletedEarly.electronicAccessible merchant).established false ∧
    (unreadable.electronicAccessible merchant).established false ∧
    !((availabilityOpen.electronicAccessible merchant).established ||
      (availabilityOpen.electronicAccessible merchant).established false) := by decide

theorem independentCountercheck :
    (codeUnclear.alternativeFormAllowed merchant).established ∧
    (codeUnclear.alternativeMeetsCorrespondingRules merchant).established false ∧
    (differentBusiness.entriesProper merchant).established false := by decide

private def row (id description : String) (r : Record) : BGB.PackageCase :=
  let check := merchant.assessment
  ⟨"hgb-books-239-" ++ id,description,[
    check.finding languageSource [languageSource] "Die Aufzeichnungen bedienen sich einer lebenden Sprache" (r.usesLivingLanguage merchant),
    check.finding symbolsSource [symbolsSource] "Verwendete Zeichen haben eine eindeutige Bedeutung" (r.symbolsClear merchant),
    check.finding entrySource [entrySource] "Eintragungen sind vollständig, richtig, zeitgerecht und geordnet" (r.entriesProper merchant),
    check.finding originalSource [originalSource] "Der Inhalt vor einer Änderung bleibt feststellbar" (r.originalPreserved merchant),
    check.finding changeSource [changeSource] "Spätere Änderungen sind erkenntlich" (r.changeDistinguishable merchant),
    check.finding mediaSource [mediaSource] "Die alternative Aufzeichnungsform ist grundsätzlich zulässig" (r.alternativeFormAllowed merchant),
    check.finding availabilitySource [availabilitySource] "Die elektronischen Aufzeichnungen bleiben verfügbar und lesbar" (r.electronicAccessible merchant),
    check.finding correspondingSource [correspondingSource] "Auch die alternative Aufzeichnungsform erfüllt die allgemeinen Anforderungen" (r.alternativeMeetsCorrespondingRules merchant)],
    check.asOf.tick?,[],[]⟩

def cases : List BGB.PackageCase := [
  row "regular" "Ein elektronisches Journal enthält nachvollziehbare Eintragungen und ist dauerhaft abrufbar." records,
  row "dead-language" "Das Journal ist ausschließlich in einer ausgestorbenen Sprache geführt." deadLanguage,
  row "unclear-symbol" "Die Bedeutung eines Kürzels ist nicht eindeutig." codeUnclear,
  row "late" "Geschäftsvorfälle werden verspätet erfasst." late,
  row "inaccurate" "Die Eintragung nennt einen nachweislich falschen Betrag." inaccurate,
  row "disordered" "Die Eintragungen weisen keine sachgerechte Ordnung auf." disorder,
  row "incomplete" "Eine erforderliche Buchung fehlt." incomplete,
  row "overwritten" "Der Originaltext wurde ohne feststellbaren früheren Stand überschrieben." overwrite,
  row "undated-change" "Eine Kopie ist vorhanden, aber der Zeitpunkt der Veränderung ist nicht erkennbar." timestampMissing,
  row "defective-process" "Das eingesetzte Verfahren entspricht den Grundsätzen ordnungsmäßiger Buchführung nicht." unapprovedProcess,
  row "vouchers" "Eine geordnete Ablage der Belege erfüllt die allgemeinen Aufzeichnungsanforderungen." paperVouchers,
  row "ordinary-book" "Das Handelsbuch wird auf gewöhnlichem Papier geführt." ordinaryBook,
  row "deleted-early" "Die Daten werden vor Ablauf der Aufbewahrungsfrist gelöscht." deletedEarly,
  row "unreadable" "Die gespeicherten Daten können nicht in angemessener Zeit lesbar gemacht werden." unreadable,
  row "availability-open" "Die Möglichkeit zur Datenwiederherstellung während der Aufbewahrungsfrist ist ungeklärt." availabilityOpen,
  row "different-business" "Die Aufzeichnung betrifft einen anderen Betrieb." differentBusiness
]

end Examples

def package : BGB.Package :=
  ⟨"books-239","Form, Eintragungen und Nachvollziehbarkeit der Handelsbücher nach § 239 HGB",Examples.cases⟩

end GermanLegalLean.HGB.Books239
