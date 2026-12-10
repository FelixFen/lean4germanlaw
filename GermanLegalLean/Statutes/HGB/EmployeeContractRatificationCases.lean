import GermanLegalLean.Statutes.HGB.EmployeeContractRatification
import GermanLegalLean.Statutes.HGB.CommercialEmployeeTermsCases
namespace GermanLegalLean.HGB.EmployeeContractRatification

namespace Examples

open BGB.AvoidanceGrounds (Moment Observation)

def principal := CommercialEmployeeTerms.Examples.employee.operation.business.operator
def employee := CommercialEmployeeTerms.Examples.employee.employee
def party := "Stadthandel OHG"
def order := "Bestellung 317"
def conclusion : Moment := ⟨date("2026-03-02"),36000⟩
def relationship : CommercialEmployeeTerms.Relationship :=
  let base := CommercialEmployeeTerms.Examples.employee
  { base with operation := { base.operation with atTime := conclusion } }
def notified : Moment := ⟨date("2026-03-03"),36000⟩
def last : Moment := ⟨date("2026-03-17"),64800⟩
def late : Moment := ⟨date("2026-03-18"),36000⟩
def declined (event : Observation) : Refusal := ⟨principal,party,order,.yes,event⟩

def silent : Review :=
  ⟨relationship,⟨date("2026-03-24"),54000⟩,
    .mediationOnly,.yes,order,party,.yes,.occurred conclusion,.yes,.no,.no,
    ⟨party,principal,order,.yes,.yes,.occurred notified⟩,declined .absent,.ordinaryTwoWeeks⟩
def inside := { silent with actsWithinOutsideAssignment := .no }
def unusual := { silent with ordinaryForBusiness := .no }
def known := { silent with partyKnewLackOfAuthority := .yes }
def knowledgeOpen := { silent with partyKnewLackOfAuthority := .unknown }
def byEmployee := { silent with notice := { silent.notice with sender := employee } }
def stranger := { silent with notice := { silent.notice with sender := "Unbeteiligter Händler" } }
def insufficient := { silent with notice := { silent.notice with explainsEssentialContents := .no } }
def unrelatedNotice := { silent with notice := { silent.notice with transaction := "Bestellung 318" } }
def futureNotice := { silent with asOf := conclusion }
def incompleteRefusal := { silent with refusal := { declined (.occurred last) with recipient := employee } }
def timely := { silent with refusal := declined (.occurred last) }
def stillRunning := { silent with asOf := last }
def delayed := { silent with refusal := declined (.occurred late) }
def longer := { delayed with reviewPeriod := .individual (date("2026-03-19")) }
def openWindow := { delayed with reviewPeriod := .unresolved }
def uncertainRefusal := { silent with refusal := declined .disputed }
def exceeded := { silent with assignment := .contractClosing, actsWithinOutsideAssignment := .no }
def actuallyAuthorized := { exceeded with authorityForDeal := .yes }
def exceededKnown := { exceeded with partyKnewLackOfAuthority := .yes }
def wrongName := { silent with concludedInPrincipalsName := .no }

set_option maxHeartbeats 850000
set_option maxRecDepth 8192

theorem mediation_requires_acting_in_the_assigned_outside_role :
    silent.mediationRoute.established ∧ inside.mediationRoute.established false ∧
    unusual.mediationRoute.established false ∧ wrongName.mediationRoute.established false := by decide

theorem knowledge_at_conclusion_bars_protection :
    silent.noActualKnowledge.established ∧ known.noActualKnowledge.established false ∧
    !knowledgeOpen.noActualKnowledge.established ∧ !knowledgeOpen.noActualKnowledge.established false := by decide

theorem notice_requires_the_right_sender_recipient_and_information :
    silent.completeNotice.established ∧ byEmployee.completeNotice.established ∧
    stranger.completeNotice.established false ∧ insufficient.completeNotice.established false ∧
    futureNotice.completeNotice.established false := by decide

theorem approval_depends_on_expiry_and_receipt_of_refusal :
    silent.deemedApproval.established ∧ delayed.deemedApproval.established ∧
    timely.deemedApproval.established false ∧ stillRunning.deemedApproval.established false ∧
    !openWindow.deemedApproval.established ∧ !openWindow.deemedApproval.established false := by decide

theorem exceeding_closing_authority_uses_the_same_approval_conditions :
    exceeded.approvalAfterClosing.established ∧ actuallyAuthorized.approvalAfterClosing.established false ∧
    exceededKnown.approvalAfterClosing.established false := by decide

private def row (id details : String) (r : Review) : BGB.PackageCase :=
  let a := r.assessment
  ⟨"hgb-employee-contract-ratification-" ++ id,details,[
    a.finding mediationSource [mediationSource] "Der unbefugte Geschäftsabschluss fällt in den Vermittlungsfall" (r.mediationRoute),
    a.finding knowledgeSource [knowledgeSource] "Der Dritte kannte den Vollmachtsmangel beim Abschluss nicht" (r.noActualKnowledge),
    a.finding noticeSource [noticeSource] "Der Prinzipal ist wirksam über Abschluss und wesentlichen Inhalt benachrichtigt" (r.completeNotice),
    a.finding approvalSource [approvalSource] "Das Geschäft gilt nach ergebnislosem Ablauf der Überlegungsfrist als genehmigt" (r.deemedApproval),
    a.finding closingSource [closingSource] "Die Genehmigungsfiktion greift beim Überschreiten der Abschlussvollmacht" (r.approvalAfterClosing)],a.asOf.tick?,[],[]⟩

def cases : List BGB.PackageCase := [
  row "mixed-role" "Die auch im Innendienst eingesetzte Gehilfin handelt im Rahmen ihres Vermittlungsauftrags im Außendienst." silent,
  row "inside" "Die Vermittlerin handelte bei diesem Geschäft für den Innendienst." inside,
  row "unusual" "Das abgeschlossene Geschäft ist wegen seines Risikos für den Betrieb außergewöhnlich." unusual,
  row "known" "Der Dritte kennt den Vollmachtsmangel beim Abschluss." known,
  row "knowledge-open" "Ob der Dritte den Vollmachtsmangel kannte, ist ungeklärt." knowledgeOpen,
  row "notice-by-employee" "Die Gehilfin informiert den Prinzipal vollständig über den Abschluss." byEmployee,
  row "wrong-sender" "Nur ein unbeteiligter Dritter informiert den Prinzipal." stranger,
  row "insufficient-notice" "Die Mitteilung verschweigt eine für die Entscheidung wesentliche Sonderabrede." insufficient,
  row "different-notice" "Die vollständige Mitteilung betrifft einen anderen Auftrag." unrelatedNotice,
  row "future-notice" "Am Prüfzeitpunkt hat der Prinzipal die Mitteilung noch nicht erhalten." futureNotice,
  row "wrong-recipient" "Eine eindeutige Ablehnung erreicht nur die eigene Angestellte." incompleteRefusal,
  row "timely-refusal" "Am letzten Tag erreicht die eindeutige Ablehnung den Vertragspartner." timely,
  row "running-window" "Am Nachmittag des letzten Fristtags ist noch keine Ablehnung zugegangen." stillRunning,
  row "late-refusal" "Die Ablehnung erreicht den Dritten erst am Tag nach Fristablauf." delayed,
  row "individual-window" "Nach Einzelfallwürdigung genügt beim konkreten Geschäft eine über zwei Wochen hinausgehende Überlegungsfrist." longer,
  row "open-window" "Die angemessene Dauer der Überlegungsfrist ist ungeklärt." openWindow,
  row "open-refusal" "Der Zugang einer rechtzeitigen Ablehnung ist streitig." uncertainRefusal,
  row "closer-exceeded" "Die Abschlussgehilfin überschreitet ihre interne Vollmacht für ein gewöhnliches Geschäft." exceeded,
  row "closer-authorized" "Die Abschlussvollmacht erfasst das Geschäft." actuallyAuthorized,
  row "closer-known" "Der Dritte kennt die Überschreitung der Abschlussvollmacht." exceededKnown,
  row "wrong-name" "Die Gehilfin schließt in eigenem Namen ab." wrongName
]

end Examples

def package : BGB.Package :=
  ⟨"employee-contract-ratification","Genehmigungsfiktion bei vollmachtlosem Abschluss nach § 75h HGB",Examples.cases⟩

end GermanLegalLean.HGB.EmployeeContractRatification
