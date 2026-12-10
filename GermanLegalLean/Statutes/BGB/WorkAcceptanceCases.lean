import GermanLegalLean.Statutes.BGB.WorkAcceptance

namespace GermanLegalLean.BGB.WorkAcceptanceCases

open AvoidanceGrounds (Moment)
open WorkContracts (WorkRef Review)
open WorkAcceptance
open Std.Time

private def time (day : Day.Ordinal) (second : Fin 86400 := 36000) : Moment :=
  ⟨PlainDate.ofYearMonthDayClip 2026 11 day,second⟩
private def contract : WorkRef := ⟨"Werkvertrag BA-75","Schreinerei Kohl","Alex Yilmaz","Einbaufassade im Atelier"⟩
private def assessment : Review := ⟨contract,time 27,.occurred (time 2),.yes,.yes,.yes⟩
private def scope : Scope := ⟨assessment,.whole,.unknown⟩
private def ready : Completion := ⟨scope.key,.occurred (time 12),.yes⟩
private def goodDuty : DutyReview := ⟨ready,.yes,.no,.no⟩
private def smallDefects : DutyReview := ⟨ready,.no,.yes,.no⟩

private def request : Demand :=
  ⟨scope.key,"Aufforderung 75-A",contract.contractor,contract.customer,.occurred (time 13),
    .found (time 25 0),.yes⟩
private def textNotice : Form.Facts := {declarations := .single {
  readable := .yes,declarantNamed := .yes,declarationOnMedium := .yes,personallyAddressed := .yes,
  sufficientlyAccessibleRetention := .yes,unchangedReproduction := .yes}}
private def hint : ConsequenceNotice :=
  ⟨scope.key,request.id,"Textdokument AB-75",request.received,.yes,.yes,.yes,.yes,textNotice⟩
private def consumer : DeemingReview := ⟨ready,request,.no,.yes,.found (some hint),[],.yes,.found none⟩
private def noHint := {consumer with hint := .found none}
private def refusal : Refusal := ⟨scope.key,request.id,contract.customer,.occurred (time 24 82000),.yes,.yes⟩
private def actual : ActualAcceptance := ⟨scope.key,"Abnahmeprotokoll 75-2",contract.customer,.occurred (time 22),.yes⟩
private def defect : KnownDefect := ⟨scope.key,actual.id,"Klemmende Schiebewand",actual.received,.yes,.yes,.no⟩

private def unresolved (g : Guard) : Bool := !g.established && !g.established false

set_option maxRecDepth 8192
set_option maxHeartbeats 16000000

theorem minor_defects_and_excluded_acceptance_separately_affect_the_duty_to_accept :
    (goodDuty.owed scope).established ∧ (smallDefects.owed scope).established ∧
    (smallDefects.refusalOnMinorDefectBarred scope).established ∧
    ({smallDefects with onlyMinorDefects := .no}.owed scope).established false ∧
    ({goodDuty with excludedByNatureOfWork := .yes}.owed scope).established false ∧
    unresolved ({smallDefects with onlyMinorDefects := .unknown}.owed scope) := by decide

theorem acceptance_fiction_uses_both_the_dated_request_and_the_expired_reviewed_deadline :
    (consumer.effect scope).established ∧
    (consumer.effect {scope with context.asOf := time 24 84000}).established false ∧
    ({consumer with demand.received := .occurred (time 11)}.effect scope).established false ∧
    unresolved ({consumer with refusalHistoryCompleteThroughDeadline := .unknown}.effect scope) ∧
    ({consumer with actual := .found (some actual)}.effect scope).established false ∧
    (Acceptance.deemed consumer).at?.bind Moment.tick? = (time 25 0).tick? := by decide

theorem a_timely_specific_refusal_blocks_the_fiction_without_deciding_whether_the_defect_exists :
    ({consumer with refusals := [refusal]}.effect scope).established false ∧
    ({consumer with refusals := [{refusal with identifiesAtLeastOneAllegedDefect := .no}]}.effect scope).established ∧
    ({consumer with refusals := [{refusal with received := .occurred (time 25 0)}]}.effect scope).established ∧
    unresolved ({consumer with refusals := [{refusal with identifiesAtLeastOneAllegedDefect := .unknown}]}.effect scope) :=
  by decide

theorem consumer_fiction_requires_the_corresponding_warning_in_text_form :
    (consumer.hintRequiredForFiction scope).established ∧ (consumer.hintDelivered scope).established ∧
    consumer.hintForm.established ∧ (noHint.effect scope).established false ∧
    ({noHint with customerActsAsConsumer := .no}.effect scope).established ∧
    ({consumer with customerActsAsConsumer := .unknown}.effect scope).established ∧
    ({consumer with hint := .found (some {hint with demandId := "Andere Aufforderung"})}.effect scope).established false ∧
    ({consumer with hint := .found (some {hint with received := .occurred (time 15)})}.effect scope).established false ∧
    let ephemeral := {textNotice with declarations := .single {
      readable := .yes,declarantNamed := .yes,declarationOnMedium := .yes,personallyAddressed := .yes,
      sufficientlyAccessibleRetention := .no,unchangedReproduction := .yes}}
    ({consumer with hint := .found (some {hint with form := ephemeral})}.effect scope).established false :=
  by decide

theorem an_unsequenced_completion_and_unrelated_files_do_not_prove_the_fiction :
    let sameTime := {consumer with completion.occurred := request.received}
    let differentCustomer := {consumer with demand.addressee := "Anderer Auftraggeber"}
    let foreignAcceptance := {actual with key.contract.id := "Nicht zugehöriger Werkvertrag"}
    unresolved (sameTime.effect scope) ∧
    (differentCustomer.hintDelivered scope).established false ∧
    (differentCustomer.effect scope).established false ∧
    unresolved ({consumer with actual := .found (some foreignAcceptance)}.effect scope) ∧
    ({consumer with actual := .found (some {actual with received := .occurred (time 25 0)})}.effect scope).established :=
  by decide

theorem loss_of_sections_634_one_to_three_is_separately_checked_for_the_known_defect :
    (defect.restriction actual scope).established ∧
    ({defect with rightsReservedForThisDefectOnAcceptance := .yes}.restriction actual scope).established false ∧
    unresolved ({defect with knownToCustomerAtAcceptance := .unknown}.restriction actual scope) ∧
    ({defect with factsAt := .occurred (time 23)}.restriction actual scope).established false ∧
    ({defect with acceptanceId := "Anderes Abnahmeprotokoll"}.restriction actual scope).established false :=
  by decide

private def finding (id statement source : String) (s : Scope) (g : Guard) (atTime : Option Moment := none) :
    Branch String :=
  ⟨"work-acceptance-" ++ id,[source],s.subject,statement,g,atTime.bind Moment.tick?⟩

private def caseOf (id description : String) (s : Scope) (findings : List (Branch String)) : PackageCase :=
  ⟨"work-acceptance-" ++ id,description,findings,s.context.asOf.tick?,[],[]⟩

private def dutyCase (id description : String) (d : DutyReview) : PackageCase :=
  caseOf id description scope [
    finding "duty" "Der Besteller hat das vertragsmäßig hergestellte Werk abzunehmen." acceptanceDutySource scope (d.owed scope),
    finding "minor-defect" "Die konkret geprüften unwesentlichen Mängel berechtigen nicht zur Verweigerung."
      minorDefectSource scope (d.refusalOnMinorDefectBarred scope)]

private def deemingCase (id description : String) (d : DeemingReview) (s : Scope := scope) : PackageCase :=
  caseOf id description s [
    finding "consumer-warning" "Für die gesetzliche Fiktion ist der Verbraucherschutzhinweis zu dieser Aufforderung erforderlich."
      consumerWarningSource s (d.hintRequiredForFiction s),
    finding "consumer-warning-delivered" "Die bezeichneten Hinweise sind zusammen mit der Aufforderung zugegangen."
      consumerWarningSource s (d.hintDelivered s),
    finding "warning-text-form" "Die Form der zugeordneten Hinweisdatei entspricht der Textform." warningFormSource s d.hintForm,
    finding "deemed" "Das bezeichnete Werk gilt mit Ablauf der Abnahmefrist als abgenommen."
      deemedSource s (d.effect s) d.demand.firstAfterDeadline.value?]

private def defectCase (id description : String) (f : KnownDefect) : PackageCase :=
  caseOf id description scope [
    finding "limited-defect-rights" "Für diesen bekannten Mangel wirkt der Vorbehaltsausschluss auf die Rechte aus § 634 Nr. 1 bis 3."
      retainedDefectRightsSource scope (f.restriction actual scope) actual.received.when?]

def package : Package := ⟨"work-acceptance","Abnahme, Abnahmefiktion und Vorbehalt bei Werkmängeln (§ 640 BGB)",[
  dutyCase "conforming-work" "Das fertige Werk entspricht hinsichtlich aller zugeordneten Merkmale dem Vertrag." goodDuty,
  dutyCase "minor-defects" "Bei Fertigstellung bestehen ausschließlich unwesentliche Mängel." smallDefects,
  dutyCase "major-defect" "Die Akte belegt einen wesentlichen Mangel am konkreten Werk."
    {smallDefects with onlyMinorDefects := .no},
  dutyCase "nature-excludes-acceptance" "Die Beschaffenheit dieses Werkes schließt eine Abnahme aus."
    {goodDuty with excludedByNatureOfWork := .yes},
  deemingCase "consumer-valid-hint" "Die verbrauchende Partei erhält eine gesetzlich ausreichende Aufforderung zusammen mit dem Hinweis in Textform. Bis Fristablauf sind die geprüften Tatsachen vollständig."
    consumer,
  deemingCase "no-consumer-hint" "Der Unternehmer setzt dem Verbraucher die Frist ohne erforderlichen Hinweis." noHint,
  deemingCase "nonconsumer" "Für den konkreten Werkvertrag handelt der Besteller außerhalb des Verbraucherbereichs."
    {noHint with customerActsAsConsumer := .no},
  deemingCase "wrong-warning-document" "Der vorgelegte Hinweis gehört zu einer anderen Abnahmeaufforderung."
    {consumer with hint := .found (some {hint with demandId := "Andere Aufforderung"})},
  deemingCase "wrong-request-recipient" "Der Hinweis gehört zum bezeichneten Dokument. Die Abnahmeaufforderung ging an einen anderen Auftraggeber."
    {consumer with demand.addressee := "Anderer Auftraggeber"},
  deemingCase "only-oral-warning" "Der Hinweis ist zugeordnet, wurde aber nur mündlich erteilt."
    {consumer with hint := .found (some {hint with form := {declarations := .single {declarationOnMedium := .no}}})},
  deemingCase "deadline-not-expired" "Bei der Bewertung läuft die nachgewiesene Anwendungsfrist noch."
    consumer {scope with context.asOf := time 24 84000},
  deemingCase "timely-defect-refusal" "Der Besteller verweigert vor Fristablauf mit Angabe eines konkreten behaupteten Mangels."
    {consumer with refusals := [refusal]},
  deemingCase "timely-refusal-without-defect" "Die fristgerechte Weigerung enthält nachweislich keine Mangelangabe."
    {consumer with refusals := [{refusal with identifiesAtLeastOneAllegedDefect := .no}]},
  deemingCase "refusal-history-open" "Es gibt keine vollständig belegte Verweigerungsakte bis zum maßgeblichen Fristablauf."
    {consumer with refusalHistoryCompleteThroughDeadline := .unknown},
  deemingCase "acceptance-before-deadline" "Das Werk wurde bei laufender Frist mit identifiziertem Protokoll bereits tatsächlich abgenommen."
    {consumer with actual := .found (some actual)},
  deemingCase "completion-and-request-same-time-unsequenced" "Fertigstellung und Zugang tragen dieselbe Zeitmarke und ihre Reihenfolge ist ungeklärt."
    {consumer with completion.occurred := request.received},
  deemingCase "external-acceptance-record" "Die vorgelegte Abnahmeakte betrifft einen anderen Werkvertrag. Die wirkliche Abnahme dieses Werks ist offen."
    {consumer with actual := .found (some {actual with key.contract.id := "Nicht zugehöriger Werkvertrag"})},
  deemingCase "actual-at-first-instant-after-deadline" "Das Abnahmeprotokoll trägt den ersten Zeitpunkt nach Ende der Frist."
    {consumer with actual := .found (some {actual with received := .occurred (time 25 0)})},
  defectCase "known-defect-no-reservation" "Der bei der tatsächlichen Abnahme bekannte Mangel wird bei der Abnahme ohne Vorbehalt hingenommen." defect,
  defectCase "known-defect-with-reservation" "Der konkrete bekannte Mangel ist im rechtzeitigen Vorbehalt festgehalten."
    {defect with rightsReservedForThisDefectOnAcceptance := .yes},
  defectCase "unknown-knowledge-at-acceptance" "Ob der Besteller bei der Abnahme den bezeichneten Mangel bereits kannte, bleibt offen."
    {defect with knownToCustomerAtAcceptance := .unknown}
]⟩

end GermanLegalLean.BGB.WorkAcceptanceCases
