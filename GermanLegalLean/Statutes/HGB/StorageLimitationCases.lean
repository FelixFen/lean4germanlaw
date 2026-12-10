import GermanLegalLean.Statutes.HGB.StorageLimitation
import GermanLegalLean.Statutes.HGB.StorageInsuranceCases

namespace GermanLegalLean.HGB.StorageLimitation
namespace Examples

def storage := StorageInsurance.Examples.storage
def notice : LossNotice := ⟨storage.assessment.subject,storage.depositor,storage.goods,
  .occurred ⟨date("2025-12-09"),0⟩,.yes⟩
def beforeExpiry : Review :=
  ⟨storage,"Anspruch 1",.yes,.no,.none,notice,.delivered (.known (date("2025-12-10"))),.no,none,.yes,none,[],.yes,
    .other,[]⟩
def timeElapsed : Review := { beforeExpiry with ordinary := .delivered (.known (date("2025-12-09"))) }
def qualified : Review := { timeElapsed with qualifiedFault := .yes }
def uncertainFault : Review := { timeElapsed with qualifiedFault := .unknown }
def differentClaim : Review := { timeElapsed with claimArisesFromStorage := .no }
def total : Review := { beforeExpiry with totalLoss := .yes }
def unnotified : Review := { total with lossNotice := { notice with received := .absent } }
def totalWithReceipt : Review :=
  { total with receipt := .issued "Jana Becker" .yes, lossNotice := { notice with recipient := "Jana Becker" } }
def depositorInsteadOfHolder : Review := { totalWithReceipt with lossNotice := notice }
def uncertainHolder : Review := { totalWithReceipt with receipt := .issued "Jana Becker" .unknown }
def recourse : Review :=
  { beforeExpiry with ordinary := .recourse (.known (date("2025-12-10"))) .absent .yes .unknown }
def lateRecourseNotice : Review :=
  { beforeExpiry with ordinary := .recourse (.known (date("2025-12-10"))) .absent .no (.known (date("2025-11-18"))) }
def suspension : Assertion := ⟨"Erklärung 1",timeElapsed.claimId,.known (date("2026-04-01")),.yes,.yes,
  .yes,.known (date("2026-04-11")),none⟩
def suspended : Review := { timeElapsed with firstRelevantAssertion := some suspension }
def oralAssertion : Review := { suspended with firstRelevantAssertion := some { suspension with noticeInTextForm := .no } }
def altered : Review := { beforeExpiry with variation := some ⟨.yes,.yes,.yes,6⟩ }
def unilateralTerm : Review := { altered with variation := some ⟨.yes,.no,.yes,6⟩ }

set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

theorem anchor_and_fault_select_calendar_duration :
    beforeExpiry.expired.established false ∧ timeElapsed.expired.established ∧ qualified.expired.established false ∧
    qualified.periodMonths.value? = some 36 ∧ differentClaim.inScope.established false ∧
    recourse.expired.established ∧ lateRecourseNotice.expired.established := by decide

theorem only_individually_bargained_change_for_loss :
    altered.expired.established ∧ unilateralTerm.expired.established false ∧
    unilateralTerm.periodMonths.value? = some 12 := by decide

theorem loss_requires_notice_to_correct_recipient :
    total.lossNoticeStarts.established ∧ total.expired.established ∧ unnotified.expired.established false ∧
    totalWithReceipt.lossNoticeStarts.established ∧ depositorInsteadOfHolder.lossNoticeStarts.established false ∧
    !(uncertainHolder.lossNoticeStarts.established || uncertainHolder.lossNoticeStarts.established false) := by decide

theorem written_assertion_is_separately_required_for_suspension :
    (suspension.relevant timeElapsed.claimId).established ∧
    !(oralAssertion.episodes.any (fun episode => episode.start.guard.established)) := by decide

private def row (id description : String) (r : Review) : BGB.PackageCase :=
  let check := r.storage.assessment
  ⟨"hgb-storage-limitation-" ++ id,description,[
    check.finding generalSource [generalSource] "Die nach § 439 HGB entsprechend berechnete Verjährungsfrist ist abgelaufen"
      r.expired,
    check.finding totalLossSource [totalLossSource] "Die Verlustanzeige löst den besonderen Fristbeginn bei Totalverlust aus"
      r.lossNoticeStarts],check.asOf.tick?,[],[]⟩

def cases : List BGB.PackageCase := [
  row "last-day" "Ein Jahr nach Auslieferung läuft die Frist am Prüfungstag noch." beforeExpiry,
  row "expired" "Seit Ablauf des Auslieferungstags ist mehr als ein Jahr vergangen." timeElapsed,
  row "qualified-fault" "Bei qualifiziertem Verschulden läuft die Dreijahresfrist." qualified,
  row "fault-open" "Ob qualifiziertes Verschulden vorliegt, ist ungeklärt." uncertainFault,
  row "unrelated-claim" "Die Forderung stammt aus einem anderen Rechtsverhältnis." differentClaim,
  row "total-loss" "Der Lagerhalter zeigt den gänzlichen Verlust dem Einlagerer an." total,
  row "no-notice" "Der Lagerhalter hat den Totalverlust noch niemandem angezeigt." unnotified,
  row "latest-receipt-holder" "Der letzte bekannte legitimierte Lagerscheinbesitzer erhält die Verlustanzeige." totalWithReceipt,
  row "wrong-recipient" "Die Verlustanzeige geht trotz Lagerscheins dem Einlagerer zu." depositorInsteadOfHolder,
  row "holder-open" "Ob der Empfänger legitimierter Lagerscheinbesitzer ist, bleibt ungeklärt." uncertainHolder,
  row "recourse-timely" "Bei rechtzeitiger Unterrichtung des Rückgriffsschuldners beginnt die Frist am Tag der Rechtskraft." recourse,
  row "recourse-late" "Nach verspäteter Unterrichtung gilt der reguläre Fristauslöser." lateRecourseNotice,
  row "text-form-assertion" "Die Forderung wird in Textform erhoben und zehn Tage später in Textform abgelehnt." suspended,
  row "oral-assertion" "Der Anspruch wird nur mündlich erhoben." oralAssertion,
  row "individually-agreed" "Die Parteien handeln die abgekürzte Frist im Einzelnen wirksam aus." altered,
  row "not-individually-agreed" "Die verkürzte Frist für einen Verlust ist nicht im Einzelnen ausgehandelt." unilateralTerm
]
end Examples

def package : BGB.Package := ⟨"storage-limitation","Verjährung von Ansprüchen aus der Lagerung nach § 475a HGB",Examples.cases⟩
end GermanLegalLean.HGB.StorageLimitation
