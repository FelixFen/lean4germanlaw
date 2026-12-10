import GermanLegalLean.Statutes.HGB.Commission405
import GermanLegalLean.Statutes.HGB.Commission383Cases

namespace GermanLegalLean.HGB.Commission405
namespace Examples

def contract := Commission383.Examples.contract
def notice : Notice :=
  ⟨contract,.occurred ⟨date("2026-06-11"),1000⟩,.no,.occurred ⟨date("2026-06-11"),800⟩⟩
def express : Notice := { notice with expresslyDeclaresSelfEntry := .yes }
def ambiguous : Notice := { notice with expresslyDeclaresSelfEntry := .disputed }
def awaitingNotice : Notice := { notice with notified := .absent, submittedForDispatch := .absent }
def dispatchOpen : Notice := { notice with submittedForDispatch := .unknown }
def agreement : DeferralClause := ⟨.yes,.yes,.specifiedDay (date("2026-06-12"))⟩
def sameDayAgreement : DeferralClause := { agreement with timing := .specifiedDay (date("2026-06-11")) }
def twoDaysAfterNotice : DeferralClause := { agreement with timing := .daysAfterNotice 2 }
def differentAgreement : DeferralClause := { agreement with concernsModeOfExecution := .no }
def unknownAgreement : DeferralClause := { agreement with timing := .unknown }
def revocation : Revocation :=
  ⟨contract.id,contract.principal,contract.agent,.yes,.occurred ⟨date("2026-06-11"),500⟩⟩
def lateRevocation : Revocation := { revocation with received := .occurred ⟨date("2026-06-11"),900⟩ }
def simultaneousRevocation : Revocation := { revocation with received := notice.submittedForDispatch }
def notReceived : Revocation := { revocation with received := .absent }
def wrongCommission : Revocation := { revocation with commissionId := "Kommission B" }
def disputedReceipt : Revocation := { revocation with received := .disputed }

theorem silence_counts_only_in_an_execution_notice :
    notice.indicatesThirdPartyTransaction.established ∧ express.indicatesThirdPartyTransaction.established false ∧
    awaitingNotice.indicatesThirdPartyTransaction.established false ∧
    !(ambiguous.indicatesThirdPartyTransaction.established || ambiguous.indicatesThirdPartyTransaction.established false) := by decide

theorem deferral_is_void_when_clause_allows_later_calendar_day :
    (agreement.voidUnder405 notice).established ∧ (twoDaysAfterNotice.voidUnder405 awaitingNotice).established ∧
    (sameDayAgreement.voidUnder405 notice).established false ∧
    (differentAgreement.voidUnder405 notice).established false ∧
    !((unknownAgreement.voidUnder405 notice).established ||
      (unknownAgreement.voidUnder405 notice).established false) := by decide

theorem revocation_must_precede_handover_for_dispatch :
    (revocation.cutsOffSelfEntry notice).established ∧
    (revocation.cutsOffSelfEntry awaitingNotice).established ∧
    (lateRevocation.cutsOffSelfEntry notice).established false ∧
    (simultaneousRevocation.cutsOffSelfEntry notice).established false ∧
    (notReceived.cutsOffSelfEntry notice).established false ∧
    (wrongCommission.cutsOffSelfEntry notice).established false ∧
    !((revocation.cutsOffSelfEntry dispatchOpen).established ||
      (revocation.cutsOffSelfEntry dispatchOpen).established false) := by decide

private def row (id description : String) (n : Notice) (term : DeferralClause := agreement)
    (r : Revocation := revocation) : BGB.PackageCase :=
  let a := n.contract.assessment
  ⟨"hgb-commission-405-" ++ id,description,[
    a.finding thirdPartyDeclarationSource [thirdPartyDeclarationSource]
      "Die Anzeige gilt als Erklärung der Ausführung durch ein Drittgeschäft für Rechnung des Kommittenten"
      n.indicatesThirdPartyTransaction,
    a.finding lateAgreementSource [lateAgreementSource]
      "Die Abrede über eine spätere Erklärung der Ausführungsart ist nach § 405 Abs. 2 nichtig"
      (term.voidUnder405 n),
    a.finding priorRevocationSource [priorRevocationSource]
      "Der zugegangene Widerruf hat das Recht zum Selbsteintritt beendet" (r.cutsOffSelfEntry n)],
    a.asOf.tick?,[],[]⟩

def cases : List BGB.PackageCase := [
  row "notice-silent" "Die Ausführungsanzeige enthält keinen ausdrücklichen Hinweis auf Selbsteintritt." notice,
  row "explicit-self-entry" "Der Kommissionär weist in der Ausführungsanzeige ausdrücklich auf Selbsteintritt hin." express,
  row "ambiguous-notice" "Ob die Anzeige einen ausdrücklichen Hinweis enthält, ist streitig." ambiguous,
  row "without-notice" "Es gibt noch keine Ausführungsanzeige. Der Kommittent hat wirksam widerrufen." awaitingNotice,
  row "same-day-clause" "Die Abrede gestattet die Erklärung nur am selben Tag wie die Ausführungsanzeige." notice sameDayAgreement,
  row "relative-deferral-without-notice" "Schon die Abrede erlaubt eine Erklärung zwei Tage nach der noch ausstehenden Ausführungsanzeige." awaitingNotice twoDaysAfterNotice,
  row "different-clause" "Die auf einen späteren Tag bezogene Abrede betrifft einen anderen Gegenstand." notice differentAgreement,
  row "agreement-timing-open" "Der Tag, bis zu dem die Abrede die Erklärung erlaubt, ist unklar." notice unknownAgreement,
  row "revocation-before-dispatch" "Der Widerruf geht dem Kommissionär vor Abgabe der Ausführungsanzeige zur Absendung zu." notice agreement revocation,
  row "revocation-after-handover" "Der Widerruf geht nach der Abgabe zur Absendung, aber vor der Mitteilung an den Kommittenten zu." notice agreement lateRevocation,
  row "revocation-at-same-time" "Widerrufszugang und Abgabe zur Absendung fallen nachgewiesen auf denselben Zeitpunkt." notice agreement simultaneousRevocation,
  row "no-receipt" "Der abgefasste Widerruf ist dem Kommissionär nicht zugegangen." notice agreement notReceived,
  row "wrong-commission" "Der Zugang betrifft einen anderen Kommissionsauftrag." notice agreement wrongCommission,
  row "receipt-disputed" "Der Zugang des Widerrufs ist streitig." notice agreement disputedReceipt,
  row "dispatch-time-open" "Es ist offen, wann die Ausführungsanzeige zur Absendung abgegeben wurde." dispatchOpen
]

end Examples

def package : BGB.Package :=
  ⟨"commission-405","Ausführungsanzeige, spätere Erklärung und Widerruf nach § 405 HGB",Examples.cases⟩

end GermanLegalLean.HGB.Commission405
