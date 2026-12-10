import GermanLegalLean.Statutes.HGB.CommercialRegisterCoercion
import GermanLegalLean.Statutes.HGB.CommercialRegisterFilingCases

namespace GermanLegalLean.HGB.CommercialRegisterCoercion.Examples

open BGB (Branch PackageCase)
open BGB.AvoidanceGrounds (Moment)
open CompanyRegister (Assessment)

def review : Assessment :=
  { CommercialRegisterFiling.Examples.review with subject := "Handelsregister · Pflichtdurchsetzung" }

def court := CommercialRegister.Examples.official.collection.keeper
def firstDue : Moment := ⟨date("2026-03-01"), 0⟩
def atKnowledge : Moment := ⟨date("2026-03-03"), 3600⟩
def atNotice : Moment := ⟨date("2026-03-07"), 3600⟩
def lastDay : Moment := ⟨date("2026-03-25"), 86399⟩
def atDecision : Moment := ⟨date("2026-03-27"), 3600⟩
def lateCure : Moment := ⟨date("2026-03-26"), 0⟩
def finality : Moment := ⟨date("2026-04-04"), 0⟩
def nextLastDay : Moment := ⟨date("2026-05-04"), 86399⟩
def secondDecision : Moment := ⟨date("2026-05-06"), 3600⟩

def due : RegisterDuty :=
  ⟨review, "Wechsel der Geschäftsführung", "§ 39 Abs. 1 GmbHG", "Geschäftsführer A", court, .application, .occurred firstDue, .yes, .absent⟩
def complianceMissing : ReportedCompliance := ⟨.absent, .unknown, .unknown⟩
def onTime : ReportedCompliance := ⟨.occurred lastDay, .yes, .yes⟩
def curedBeforeOrder : ReportedCompliance := ⟨.occurred lateCure, .yes, .yes⟩
def unverifiedFiling : ReportedCompliance := { onTime with prescribedFormMet := .unknown }
def differentFiling : ReportedCompliance := { onTime with relatesToDuty := .no }
def ordinarySignature : ReportedCompliance := { onTime with prescribedFormMet := .no }

def warning : Threat :=
  ⟨due, complianceMissing, "Androhung 1", due.obligedPerson, court, due.dutyId,
    .occurred atKnowledge, .yes, .occurred atNotice, lastDay, .yes, .yes, 500000⟩
def documentDuty : RegisterDuty :=
  { due with dutyId := "Vollständiger Vertragstext", legalBasis := "§ 54 Abs. 1 Satz 2 GmbHG", kind := .filingDocument }
def missingDocument : Threat :=
  { warning with duty := documentDuty, commandedDuty := documentDuty.dutyId }
def disclosureOnly : Threat := { warning with duty := { due with kind := .accountsDisclosure } }
def wrongAddressee : Threat := { warning with directedAt := "Die Gesellschaft" }
def noDeadline : Threat := { warning with effectiveDeadlineAndNotice := .no }
def noOpportunity : Threat := { warning with opportunityToObject := .no }
def noCredibleFacts : Threat := { warning with credibleBasis := .no }
def tooHighThreat : Threat := { warning with threatenedCents := 500001 }

def noObjection : Objection := ⟨warning.noticeId, due.obligedPerson, .absent, .unknown⟩
def timelyObjection : Objection := ⟨warning.noticeId, due.obligedPerson, .occurred lastDay, .yes⟩
def lateObjection : Objection := { timelyObjection with courtReceived := .occurred lateCure }
def unrelatedObjection : Objection := { timelyObjection with directedAgainst := "Verfahren B" }

def enforcement : CoerciveOrder :=
  ⟨warning, noObjection, court, due.obligedPerson, due.dutyId, warning.noticeId,
    .occurred atDecision, .yes, 500000, .unknown, .unknown⟩
def documentEnforcement : CoerciveOrder :=
  { enforcement with threat := missingDocument, orderedAgainstDuty := documentDuty.dutyId }
def unauthorisedCourt : CoerciveOrder := { enforcement with decidingCourt := "Landgericht A" }
def mismatchedNotice : CoerciveOrder := { enforcement with reliesOnThreat := "Androhung eines anderen Beteiligten" }
def enforcementOnLastDay : CoerciveOrder := { enforcement with signedOrder := .occurred lastDay }
def timelyPerformance : CoerciveOrder := { enforcement with threat := { warning with compliance := onTime } }
def latePerformance : CoerciveOrder := { enforcement with threat := { warning with compliance := curedBeforeOrder } }
def knownDeficientApplication : CoerciveOrder := { enforcement with threat := { warning with compliance := ordinarySignature } }
def openForm : CoerciveOrder := { enforcement with threat := { warning with compliance := unverifiedFiling } }
def differentApplication : CoerciveOrder := { enforcement with threat := { warning with compliance := differentFiling } }
def released : CoerciveOrder :=
  { enforcement with threat := { warning with duty := { due with ended := .occurred lateCure } } }

def unresolvedObjection : CoerciveOrder := { enforcement with objection := timelyObjection }
def resolvedObjection : CoerciveOrder := { unresolvedObjection with objectionRejected := .yes }
def upheldObjection : CoerciveOrder := { unresolvedObjection with objectionRejected := .no }
def lateObjectionOrder : CoerciveOrder := { enforcement with objection := lateObjection }
def otherObjectionOrder : CoerciveOrder := { enforcement with objection := unrelatedObjection }
def reduced : CoerciveOrder := { resolvedObjection with imposedCents := 70000, circumstancesJustifyReduction := .yes }
def unexplainedReduction : CoerciveOrder := { reduced with circumstancesJustifyReduction := .no }
def reductionWithoutObjection : CoerciveOrder := { enforcement with imposedCents := 70000 }
def waived : CoerciveOrder := { reduced with imposedCents := 0 }
def excessiveOrder : CoerciveOrder := { enforcement with imposedCents := 500001 }

def nextWarning : Threat := {
  warning with
  noticeId := "Androhung 2"
  served := .occurred atDecision
  deadline := nextLastDay
}
def repeatOrder : RenewedThreat := ⟨enforcement, nextWarning, .yes, .unknown, .unknown⟩
def reusedWarning : RenewedThreat := { repeatOrder with later := { nextWarning with noticeId := warning.noticeId } }
def prematureNewDeadline : RenewedThreat := ⟨reduced, nextWarning, .yes, .occurred finality, .no⟩
def newAfterRejectedObjection : RenewedThreat := { prematureNewDeadline with appliesDeadlineFromFinality := .yes }
def secondEnforcement : CoerciveOrder := {
  enforcement with
  threat := nextWarning
  reliesOnThreat := nextWarning.noticeId
  signedOrder := .occurred secondDecision
  objection := { noObjection with directedAgainst := nextWarning.noticeId }
}
def secondTooMuch : CoerciveOrder := { secondEnforcement with imposedCents := 600000 }

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

theorem formal_duty_and_threat_must_match_the_obliged_person_and_court :
    enforcement.complies.established ∧ documentEnforcement.complies.established ∧
    disclosureOnly.complies.established false ∧ wrongAddressee.complies.established false ∧
    noDeadline.complies.established false ∧ noOpportunity.complies.established false ∧
    noCredibleFacts.complies.established false ∧ unauthorisedCourt.complies.established false ∧
    mismatchedNotice.complies.established false ∧ released.complies.established false := by decide

theorem late_and_deficient_acts_are_distinguished_from_discharge_and_timely_objection :
    enforcementOnLastDay.complies.established false ∧ timelyPerformance.complies.established false ∧
    latePerformance.complies.established false ∧ knownDeficientApplication.complies.established ∧
    differentApplication.complies.established ∧ !(openForm.complies.established || openForm.complies.established false) ∧
    unresolvedObjection.withoutTimelyObjection.established false ∧ upheldObjection.complies.established false ∧
    lateObjectionOrder.withoutTimelyObjection.established ∧ otherObjectionOrder.withoutTimelyObjection.established ∧
    reduced.afterRejectedObjection.established ∧ unexplainedReduction.complies.established false ∧
    reductionWithoutObjection.complies.established false ∧ waived.mayWaiveAfterObjection.established := by decide

theorem each_renewed_fine_has_its_own_warning_and_five_thousand_euro_ceiling :
    (amountAllowed 500000).established ∧ (amountAllowed 500001).established false ∧
    excessiveOrder.complies.established false ∧ tooHighThreat.complies.established false ∧
    repeatOrder.complies.established ∧ reusedWarning.complies.established false ∧
    newAfterRejectedObjection.complies.established ∧ prematureNewDeadline.complies.established false ∧
    secondEnforcement.complies.established ∧ secondTooMuch.complies.established false ∧
    enforcement.imposedCents + secondEnforcement.imposedCents > maximumCents := by decide

private def row (id details : String) (answers : List (Branch String)) : PackageCase :=
  ⟨"hgb-register-coercion-" ++ id, details, answers, review.asOf.tick?, [], []⟩

private def outcome (source text : String) (guard : Guard) : Branch String :=
  review.finding source [source] text guard

private def enforce (id text : String) (order : CoerciveOrder) : PackageCase := row id text [
  outcome enforcementSource "Die Festsetzung hält die Anforderungen des Registerzwangs ein" order.complies,
  outcome limitSource "Der einzelne festgesetzte Betrag liegt innerhalb der gesetzlichen Höchstgrenze" (amountAllowed order.imposedCents)]

private def warn (id text : String) (threat : Threat) : PackageCase := row id text [
  outcome enforcementSource "Das Gericht hat das Zwangsgeld ordnungsgemäß angedroht" threat.complies,
  outcome limitSource "Der einzelne angedrohte Betrag liegt innerhalb der gesetzlichen Höchstgrenze" (amountAllowed threat.threatenedCents)]

def cases : List PackageCase := [
  enforce "valid-fine" "Das Gericht setzt nach Fristablauf den angedrohten Betrag von 5.000 Euro fest." enforcement,
  enforce "required-document" "Das Registergericht setzt ein Zwangsgeld für die weiterhin fehlende Pflichtunterlage fest." documentEnforcement,
  warn "accounts-disclosure" "Der Vorgang betrifft ausschließlich die Offenlegung von Jahresabschlüssen zum Unternehmensregister." disclosureOnly,
  warn "incorrect-debtor" "Die Androhung richtet sich an die Gesellschaft, obwohl der Geschäftsführer anmeldepflichtig ist." wrongAddressee,
  warn "no-deadline" "Eine bestimmte wirksame Frist ist nicht nachgewiesen." noDeadline,
  warn "no-opportunity" "Die Verfügung eröffnet keine Einspruchsmöglichkeit." noOpportunity,
  warn "no-credible-facts" "Das Gericht hat keine glaubhafte Kenntnis der erforderlichen Tatsachen." noCredibleFacts,
  warn "warning-over-cap" "Das Gericht droht ein Zwangsgeld von 5.000,01 Euro an." tooHighThreat,
  enforce "wrong-court" "Ein unzuständiges Gericht setzt das Zwangsgeld fest." unauthorisedCourt,
  enforce "other-warning" "Der Beschluss stützt sich auf die Androhung in einem anderen Vorgang." mismatchedNotice,
  enforce "before-expiry" "Der Beschluss ergeht am letzten Moment der noch laufenden Frist." enforcementOnLastDay,
  enforce "on-time-filing" "Die formgerechte Anmeldung geht innerhalb der Frist ein." timelyPerformance,
  enforce "cured-before-imposition" "Die Pflicht wird nach Fristablauf und vor der Festsetzung erfüllt." latePerformance,
  enforce "wrong-form" "Die Anmeldung ist eingegangen, erfüllt aber die erforderliche Form nicht." knownDeficientApplication,
  enforce "form-open" "Die Formgerechtheit der Anmeldung ist noch ungeklärt." openForm,
  enforce "different-transaction" "Die Eingabe betrifft eine andere Registerangelegenheit." differentApplication,
  enforce "person-no-longer-bound" "Die persönliche Anmeldepflicht ist vor dem Beschluss entfallen." released,
  enforce "timely-objection-unresolved" "Der Beteiligte erhebt fristgerecht Einspruch. Das Gericht hat darüber noch nicht entschieden." unresolvedObjection,
  enforce "objection-upheld" "Das Gericht erachtet den Einspruch für begründet." upheldObjection,
  enforce "late-objection" "Der Einspruch geht nach Ablauf der Frist ein." lateObjectionOrder,
  enforce "unrelated-objection" "Der fristgerechte Einspruch bezieht sich auf ein anderes Verfahren." otherObjectionOrder,
  enforce "reduced-after-rejection" "Das Gericht verwirft den Einspruch und setzt begründet 700 Euro fest." reduced,
  enforce "unjustified-reduction" "Nach Verwerfung sind geringere 700 Euro ohne rechtfertigende Umstände angesetzt." unexplainedReduction,
  enforce "reduction-without-objection" "Ohne fristgerechten Einspruch setzt das Gericht weniger als angedroht fest." reductionWithoutObjection,
  row "waiver-after-rejection" "Das Gericht verwirft den Einspruch und sieht aufgrund besonderer Umstände von der Festsetzung ab."
    [outcome enforcementSource "Das Absehen ist nach Verwerfung des Einspruchs gerechtfertigt" waived.mayWaiveAfterObjection],
  enforce "fine-over-cap" "Die Festsetzung setzt den Betrag auf 5.000,01 Euro." excessiveOrder,
  row "renewed-warning" "Die erneute Aufforderung setzt eine eigene Frist und droht höchstens 5.000 Euro an."
    [outcome enforcementSource "Die erneute Androhung ist ordnungsgemäß" repeatOrder.complies],
  row "reused-warning" "Die zweite Festsetzung stützt sich ohne erneute Androhung auf den bisherigen Vorgang."
    [outcome enforcementSource "Die erneute Androhung ist ordnungsgemäß" reusedWarning.complies],
  row "new-period-after-rejection" "Die erneute Frist beginnt mit Rechtskraft der Einspruchsverwerfung."
    [outcome enforcementSource "Die erneute Androhung ist ordnungsgemäß" newAfterRejectedObjection.complies],
  row "wrong-new-period" "Die erneute Frist beginnt entgegen der Regelung schon vor der Rechtskraft der Verwerfung."
    [outcome enforcementSource "Die erneute Androhung ist ordnungsgemäß" prematureNewDeadline.complies],
  enforce "second-within-cap" "Nach erneuter Androhung werden zum zweiten Mal 5.000 Euro festgesetzt." secondEnforcement,
  enforce "second-over-cap" "Die erneute Festsetzung beträgt im Einzelfall 6.000 Euro." secondTooMuch
]

end GermanLegalLean.HGB.CommercialRegisterCoercion.Examples

namespace GermanLegalLean.HGB.CommercialRegisterCoercion

def package : BGB.Package :=
  ⟨"commercial-register-coercion", "Zwangsgeld zur Durchsetzung von Registerpflichten nach § 14 HGB", Examples.cases⟩

end GermanLegalLean.HGB.CommercialRegisterCoercion
