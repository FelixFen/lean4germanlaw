import GermanLegalLean.Statutes.BGB.PartnershipDissolutionNotice

namespace GermanLegalLean.Verification.IndependentPartnershipDissolutionNotice

open GermanLegalLean GermanLegalLean.BGB PartnershipFormationAndSeat
open PartnershipDissolutionGrounds PartnershipDissolutionNotice
open PerformanceBreach (Occurrence)
open Obligations (Datum)

set_option maxRecDepth 16000
set_option maxHeartbeats 110000000

private def unresolved (g : Guard) : Bool := !g.established && !g.established false
private def r : Ref := ⟨"Lindensteg-Lichttechnik-GbR","Wirksamer Vertrag Q56"⟩
private def e (id : String) (atTime : Tick) : Occurrence := ⟨id,atTime,.yes⟩
private def formed : Formation := ⟨r,e "Gesellschaftsvertrag geschlossen" 81,["Hanno","Anisa","Fabio"],
  "Gemeinschaftliche Lichttechnik für Veranstaltungsräume",330,.yes,.yes,.yes⟩
private def will : ActualWill := ⟨r,e "Gemeinsamer Außenwille bleibt festgestellt" 92,.yes,.unknown,.yes,.no,.unknown⟩
private def c : Company := ⟨formed,.found (some will),.found none⟩
private def incident : DutyIncident := ⟨⟨r,e "Nachgewiesene Verweigerung vertraglich zwingender Sicherheitskontrolle" 155,.unknown⟩,
  ⟨r,"Anisa","Konkret vereinbarter Sicherheitsbeitrag Q56 3.2","Zwingende jährliche Überprüfung der Anlage",.yes,.yes⟩,.yes⟩
private def reference : CauseKey := ⟨r,"Hanno",incident.event.occurrence.name,181⟩
private def reason : Permission := ⟨reference,.wrongfulBreach incident .yes .intentional,.yes,.yes⟩
private def command : Invocation := ⟨r,"Hanno","Auflösungserklärung zur Gesellschaft Z94",e "Hanno gibt schriftliche Erklärung ab" 181,
  e "Bestätigter rechtlich wirksamer Empfang für die Gesellschaft" 211,"Fabio als bestimmter Empfangsvertreter",
  .assessed .yes,.unknown,.unknown,.yes,.yes,
  .found ⟨r,"Auflösungserklärung zur Gesellschaft Z94",reference.occurrence,
    e "Bestätigter rechtlich wirksamer Empfang für die Gesellschaft" 211,.yes,.yes⟩⟩

theorem actual_intentional_breach_of_the_other_partners_specific_essential_duty_still_needs_proportionate_termination :
    (reason.qualifiedGround c).established ∧
    (reason.mayTerminate c).established ∧
    ({reason with reason := .wrongfulBreach incident .yes .lesser}.qualifiedGround c).established false ∧
    ({reason with reason := .dutyImpossible incident .yes}.qualifiedGround c).established ∧
    ({reason with reason := .wrongfulBreach {incident with duty := {incident.duty with otherPartner := "Hanno"}} .yes .grossNegligence}.qualifiedGround c).established false ∧
    ({reason with inAllTheCircumstancesContinuationOfTheCompanyIsUnreasonable := .no}.mayTerminate c).established false ∧
    unresolved ({reason with inAllTheCircumstancesContinuationOfTheCompanyIsUnreasonable := .unknown}.mayTerminate c) :=
  by decide +kernel

private def file : Receipt.Case := {
  id := "Q56-gesetzlicher-Zugangsweg"
  description := "Die ausdrücklich für die Gesellschaft empfangsberechtigte Person nimmt die Erklärung bei Abwesenheit entgegen"
  declaration := command.declaration
  addressee := command.recipient
  madeAt := 181
  asOf := 330
  applicableText := .yes
  addressedDeclaration := .yes
  declarationMade := .yes
  inAbsence := .yes
  recipient := .capable
  deliveries := [⟨211,.addressee,.declaration,.yes,.yes,.yes,.unknown⟩]
  deliveryHistoryClosed := .yes
  countermandHistoryClosed := .yes
}
private def checkedAccess : Invocation := {command with access := .withinCheckedAbsence file .yes}
private def earlyCountermand : Invocation := {command with access := .withinCheckedAbsence {file with countermands := [⟨210,.yes⟩]} .yes}
private def anotherDocument : Invocation := {command with access := .withinCheckedAbsence {file with declaration := "Mitgliedschaftsanfrage Z9"} .yes}

theorem actual_legal_receipt_controls_the_dissolution_date_and_a_timely_countermand_prevents_it :
    (command.ground c reason).time = some 211 ∧
    (checkedAccess.ground c reason).time = some 211 ∧
    (earlyCountermand.dissolves c reason).established false ∧
    (anotherDocument.dissolves c reason).established false ∧
    ({command with actuallyAimedToDissolveEntireCompany := .no}.dissolves c reason).established false ∧
    unresolved ({command with access := .assessed .unknown}.dissolves c reason) :=
  by decide +kernel

private def allElementsAtReceipt := {reason with key := {reference with assessmentAt := 211}}

theorem the_actual_access_requires_a_linked_assessment_of_surviving_cause_and_legal_membership :
    (command.dissolves c reason).established ∧
    (allElementsAtReceipt.mayTerminate c).established ∧
    (command.dissolves c allElementsAtReceipt).established false ∧
    unresolved ({command with importantCauseAtReceivedDeclaration := .unknown}.dissolves c reason) ∧
    ({command with importantCauseAtReceivedDeclaration := .found ⟨r,command.declaration,reference.occurrence,
      command.received,.no,.yes⟩}.dissolves c reason).established false ∧
    ({command with importantCauseAtReceivedDeclaration := .found ⟨r,command.declaration,reference.occurrence,
      command.received,.yes,.no⟩}.dissolves c reason).established false ∧
    unresolved ({command with importantCauseAtReceivedDeclaration := .found ⟨r,"Fremde Erklärung",reference.occurrence,
      command.received,.yes,.yes⟩}.dissolves c reason) :=
  by decide +kernel

private def waitingClause : Restriction := ⟨r,"Die außerordentliche Kündigung soll erst nach zwölf Monaten zulässig werden",
  e "Konkrete Wartezeit wirksam versucht zu vereinbaren" 121,.noticePeriod,.yes,.yes,.unknown,.unknown⟩

theorem the_contractual_waiting_period_is_invalid_for_the_protected_right_but_does_not_establish_an_effective_notice :
    (waitingClause.invalid c).established ∧
    ({waitingClause with specificallyLimitsTheRightUnderSection731 := .no}.invalid c).established false ∧
    (earlyCountermand.dissolves c reason).established false :=
  by decide +kernel

#print axioms actual_intentional_breach_of_the_other_partners_specific_essential_duty_still_needs_proportionate_termination
#print axioms actual_legal_receipt_controls_the_dissolution_date_and_a_timely_countermand_prevents_it
#print axioms the_actual_access_requires_a_linked_assessment_of_surviving_cause_and_legal_membership
#print axioms the_contractual_waiting_period_is_invalid_for_the_protected_right_but_does_not_establish_an_effective_notice

end GermanLegalLean.Verification.IndependentPartnershipDissolutionNotice
