import GermanLegalLean.Statutes.HGB.BrokerReservedParty
import GermanLegalLean.Statutes.HGB.BrokerStatusCases

namespace GermanLegalLean.HGB.BrokerReservedParty
namespace Examples

open BGB.AvoidanceGrounds (Moment Observation)

def accepted : Moment := ⟨date("2026-06-02"),0⟩
def customaryEnd : Moment := ⟨date("2026-06-06"),0⟩
def reasonableEnd : Moment := ⟨date("2026-06-09"),0⟩
def requested : Moment := ⟨date("2026-06-10"),0⟩
def promptEnd : Moment := ⟨date("2026-06-12"),0⟩
def status := BrokerStatus.Examples.goods
def details : Nomination := ⟨"Geschäft A","Mühle Tal",status.client,.occurred customaryEnd,.no⟩
def timely : Review := ⟨status,"Geschäft A",status.client,.yes,.yes,.occurred accepted,.customary customaryEnd,details,none⟩
def noReservation : Review := { timely with noteReservesName := .no }
def didNotAccept : Review := { timely with acceptedNote := .absent }
def wrongAddressee : Review := { timely with nomination := { details with toParty := "Dritter" } }
def objected : Review := { timely with nomination := { details with justifiedObjections := .yes } }
def openObjection : Review := { timely with nomination := { details with justifiedObjections := .unknown } }
def late : Review := { timely with nomination := { details with received := .occurred reasonableEnd } }
def reasonable : Review := { late with period := .noCustom reasonableEnd }
def openPeriod : Review := { late with period := .unresolved }
def notNamed : Review := { timely with nomination := { details with received := .absent } }
def stillTime : Review := notNamed.atMoment customaryEnd
def onRequest : Request :=
  ⟨"Geschäft A",status.assessment.subject,status.client,.occurred requested,promptEnd,.demands,.occurred promptEnd⟩
def answered : Review := { notNamed with request := some onRequest }
def silence : Review := { notNamed with request := some { onRequest with answered := .absent } }
def noTimeToAnswerYet : Review := silence.atMoment requested
def equivocal : Review := { notNamed with request := some { onRequest with answer := .ambiguous } }
def declines : Review := { notNamed with request := some { onRequest with answer := .declines } }
def lateReply : Review := { notNamed with request := some { onRequest with answered := .occurred status.assessment.asOf } }
def prematureRequest : Review := { notNamed with request := some { onRequest with received := .occurred accepted, answered := .absent } }
def otherDeal : Review := { notNamed with request := some { onRequest with dealId := "Geschäft B", answered := .absent } }

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

theorem reservation_acceptance_and_unobjectionable_nominee_bind_the_party :
    timely.boundToNominee.established ∧ noReservation.boundToNominee.established false ∧
    didNotAccept.boundToNominee.established false ∧ wrongAddressee.boundToNominee.established false ∧
    objected.boundToNominee.established false ∧
    !(openObjection.boundToNominee.established || openObjection.boundToNominee.established false) := by decide

theorem customary_deadline_controls_and_reasonable_period_fills_the_gap :
    timely.inTime.established ∧ late.inTime.established false ∧ reasonable.inTime.established ∧
    !(openPeriod.inTime.established || openPeriod.inTime.established false) := by decide

theorem expiry_without_nomination_or_justified_objection_gives_performance_option :
    notNamed.maySeekBrokerPerformance.established ∧ stillTime.groundForPerformance.established false ∧
    objected.groundForPerformance.established ∧ timely.groundForPerformance.established false ∧
    late.groundForPerformance.established := by decide

theorem broker_request_requires_prompt_clear_election_for_this_claim :
    answered.maySeekBrokerPerformance.established ∧ silence.excludedAfterRequest.established ∧
    equivocal.excludedAfterRequest.established ∧ lateReply.excludedAfterRequest.established ∧
    declines.excludedAfterRequest.established false ∧ declines.maySeekBrokerPerformance.established false ∧
    noTimeToAnswerYet.excludedAfterRequest.established false ∧ otherDeal.maySeekBrokerPerformance.established ∧
    prematureRequest.excludedAfterRequest.established false := by decide

private def row (id detailsText : String) (r : Review) : BGB.PackageCase :=
  let a := r.status.assessment
  ⟨"hgb-broker-reserved-party-" ++ id,detailsText,[
    a.finding bindingSource [bindingSource] "Die Partei ist an das Geschäft mit der nachträglich bezeichneten Gegenpartei gebunden" r.boundToNominee,
    a.finding periodSource [periodSource] "Die Bezeichnung entspricht der maßgeblichen Frist" r.inTime,
    a.finding demandSource [demandSource] "Ein gesetzlicher Grund für die Inanspruchnahme des Handelsmaklers liegt vor" r.groundForPerformance,
    a.finding exclusionSource [exclusionSource] "Der Erfüllungsanspruch ist wegen fehlender unverzüglicher Erklärung ausgeschlossen" r.excludedAfterRequest,
    a.finding "performance-option" [demandSource,exclusionSource] "Die Partei kann den Makler auf Erfüllung in Anspruch nehmen" r.maySeekBrokerPerformance],
    a.asOf.tick?,[],[]⟩

def cases : List BGB.PackageCase := [
  row "timely" "Die Partei nimmt die Note mit Vorbehalt an und erfährt fristgerecht den Namen der unbedenklichen Gegenpartei." timely,
  row "no-reservation" "Die angenommene Note enthält keinen Bezeichnungsvorbehalt." noReservation,
  row "not-accepted" "Die Partei nimmt die Schlußnote nicht an." didNotAccept,
  row "wrong-recipient" "Die Bezeichnung der Gegenpartei wird nur einem Dritten mitgeteilt." wrongAddressee,
  row "justified-objection" "Gegen die bezeichnete Firma bestehen begründete Einwendungen." objected,
  row "open-objection" "Die Berechtigung der Einwendungen gegen die Gegenpartei ist ungeklärt." openObjection,
  row "late-under-local-period" "Die Bezeichnung geht nach dem Ende der ortsüblichen Frist zu." late,
  row "reasonable-period" "Es besteht keine ortsübliche Frist. Die Bezeichnung geht am Ende der angemessenen Frist zu." reasonable,
  row "period-open" "Die maßgebliche Bezeichnungsfrist ist noch nicht festgestellt." openPeriod,
  row "omitted" "Der Makler benennt bis zum Ablauf der Frist keine Gegenpartei." notNamed,
  row "still-time" "Die Bezeichnungsfrist läuft noch." stillTime,
  row "prompt-demand" "Die Partei erklärt auf Aufforderung unverzüglich, dass sie Erfüllung verlangt." answered,
  row "no-answer" "Die Partei schweigt nach der Aufforderung über den Zeitraum für eine unverzügliche Antwort hinaus." silence,
  row "response-window-open" "Die Aufforderung ist erst soeben zugegangen." noTimeToAnswerYet,
  row "equivocal" "Die Antwort lässt offen, ob die Partei Erfüllung verlangt." equivocal,
  row "declines" "Die Partei lehnt auf die Aufforderung hin unverzüglich die Erfüllung ab." declines,
  row "late-answer" "Eine eindeutige Antwort geht schuldhaft verspätet zu." lateReply,
  row "premature-request" "Der Makler fordert die Entscheidung, bevor ein gesetzlicher Erfüllungsgrund vorliegt." prematureRequest,
  row "request-for-another-deal" "Die unbeantwortete Aufforderung betrifft ein anderes Geschäft." otherDeal
]
end Examples

def package : BGB.Package :=
  ⟨"broker-reserved-party","Vorbehaltene Bezeichnung der Gegenpartei und Erfüllung durch den Makler nach § 95 HGB",Examples.cases⟩

end GermanLegalLean.HGB.BrokerReservedParty
