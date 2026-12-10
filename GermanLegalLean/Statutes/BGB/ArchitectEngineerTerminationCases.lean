import GermanLegalLean.Statutes.BGB.ArchitectEngineerTermination
import GermanLegalLean.Statutes.BGB.ArchitectEngineerContractCases

namespace GermanLegalLean.BGB.ArchitectEngineerTerminationCases

open ArchitectEngineerTermination
open ArchitectEngineerApplicableLaw (Correspondence)
open ArchitectEngineerContractCases (project ref review april preliminary submitted)
open AvoidanceGrounds (Moment)
open WorkContracts (caseFor finding)
open WorkTermination (Notice NoticeEffect)
open Std.Time

def tick (n : Day.Ordinal) : Tick := (april n).tick?.getD 0
def adviceText : Form.DeclarationFacts := {
  readable := .yes, declarantNamed := .yes, declarationOnMedium := .yes, personallyAddressed := .yes,
  sufficientlyAccessibleRetention := .yes, unchangedReproduction := .yes}
def advice : Advice := ⟨ref,submitted.id,ref.contractor,ref.customer,submitted.provided,adviceText,.yes,.yes,.yes,.yes⟩
def calendar : Calendar := ⟨submitted.id,"Erklärungsort E1",.yes,[⟨(april 25).day,"Erklärungsort E1",.no⟩]⟩
def buyer : CustomerRight := ⟨ref,preliminary,submitted,.yes,.provided advice .yes,calendar⟩
def withoutAdvice : CustomerRight := {buyer with advice := .absentAfterReview .yes}
def advisedLate : CustomerRight :=
  {buyer with advice := .provided {advice with received := .occurred (april 12)} .yes}
def advisedWithoutEffects : CustomerRight :=
  {buyer with advice := .provided {advice with explainsLegalConsequences := .no} .yes}
def potentialCalendarShift : CustomerRight := {buyer with calendar.section193Applicable := .unknown}
def deadline : ConsentOpportunity := ⟨ref,submitted.id,"Aufforderung A21",ref.contractor,ref.customer,
  .occurred (april 15),.found (tick 22),.yes,.yes⟩
def replies : ResponseFile := ⟨ref,submitted.id,[],.found (tick 28),.yes⟩
def ownerRefusal : Reply := ⟨ref,submitted.id,"Verweigerung V5",ref.customer,ref.contractor,
  .occurred (april 16),.rejects,.yes,.yes⟩
def interimReply : Reply :=
  {ownerRefusal with
    id := "Erklärung K3"
    delivered := .occurred (april 22)
    kind := .otherDeclaration
    definitiveRefusalForThisReview := .no}
def contractor : ContractorRight := ⟨preliminary,submitted,replies,deadline⟩
def refused : ContractorRight := {contractor with response.replies := [ownerRefusal],opportunity.lastTimely := .unknown}
def refusalReusesSubmission : ContractorRight := {refused with response.replies := [{ownerRefusal with id := submitted.id}]}
def demandReusesSubmission : ContractorRight := {contractor with opportunity.demandId := submitted.id}
def demandInSubmission : ContractorRight :=
  {demandReusesSubmission with opportunity.delivered := submitted.provided}
def demandAndRefusalShareId : ContractorRight :=
  {contractor with response.replies := [{ownerRefusal with id := deadline.demandId}]}
def termNotice (sender recipient : String) (received : Day.Ordinal) (endAt : NoticeEffect := .onReceipt) : Notice :=
  ⟨⟨ref,.whole⟩,"Sonderkündigung K9",sender,recipient,.occurred (april received),
    some (.assessed ⟨"Sonderkündigung K9",recipient,Stamp.known (tick received),.yes⟩),.unknown,endAt,.yes,.yes,.yes,.yes⟩
def written : Form.Facts := {declarations := .single {actualDocument := .yes,handwrittenNameSignature := .yes}}
def formRequirement : Correspondence := ⟨ref,project.site.id,.terminationForm,"Schriftform der Sonderkündigung",.fullyReviewed .yes,.yes⟩
def special (n : Notice) (e : Entitlement) : SpecialTermination :=
  ⟨n,⟨ref,n.id,n.sender,n.recipient,n.issued,written,.yes⟩,e,formRequirement,.yes⟩
def buyerTermination : SpecialTermination :=
  special (termNotice ref.customer ref.contractor 26 (.later (tick 28) .yes)) (.customer withoutAdvice)
def builderTermination : SpecialTermination := special (termNotice ref.contractor ref.customer 24) (.contractor contractor)
def fee : RenderedFee := ⟨ref,buyerTermination.notice.id,"Honorar H32",tick 28,.found 275000,.yes⟩
def openIssue (g : Guard) : Bool := !(g.established || g.established false)

set_option maxHeartbeats 15000000
set_option maxRecDepth 4096

theorem customer_right_requires_documents_and_the_ordinary_expiry_uses_the_two_week_limit :
    (buyer.available project (tick 11)).established ∧
    (buyer.available project (tick 25)).established ∧
    calendar.firstAfter submitted = some (tick 26) ∧
    (buyer.expired project (tick 26)).established ∧
    (buyer.available project (tick 26)).established false ∧
    ({withoutAdvice with consumerInThisContract := .no}.expired project (tick 26)).established ∧
    ({buyer with submission.costEstimate := ""}.available project (tick 11)).established false :=
  by decide

theorem notice_requires_contemporaneous_text_and_all_three_items_for_consumer_expiry :
    (withoutAdvice.available project (tick 26)).established ∧
    (advisedLate.available project (tick 26)).established ∧
    (advisedWithoutEffects.available project (tick 26)).established ∧
    ({buyer with advice := .provided {advice with form.readable := .no} .yes}.available project (tick 26)).established ∧
    openIssue ({buyer with advice := .unknown}.available project (tick 26)) ∧
    ({buyer with consumerInThisContract := .unknown}.expired project (tick 26)).established :=
  by decide

theorem refusal_and_silence_are_independent_and_a_timely_declaration_prevents_silence :
    (contractor.canSetPeriod project).established ∧
    (deadline.given preliminary submitted project).established ∧
    (refused.afterRefusal project (tick 17)).established ∧
    (refused.afterSilence project (tick 17)).established = false ∧
    (contractor.afterSilence project (tick 23)).established ∧
    (contractor.afterSilence project (tick 22)).established false ∧
    ({contractor with response.replies := [interimReply]}.afterSilence project (tick 23)).established false ∧
    ({contractor with response.replies := [{interimReply with delivered := .occurred (april 23)}]}.afterSilence
      project (tick 24)).established ∧
    openIssue ({contractor with response.closedThrough := .unknown}.afterSilence project (tick 23)) ∧
    openIssue ({contractor with response.replies := [{interimReply with submission := ""}]}.afterSilence project (tick 23)) ∧
    ({contractor with response.replies := [{interimReply with submission := "Andere Vorlage"}]}.afterSilence
      project (tick 23)).established ∧
    ({contractor with opportunity.issuer := ref.customer}.afterSilence project (tick 23)).established false := by decide

theorem submission_identifier_cannot_mark_different_events_but_allows_approval_period_in_the_same_submission :
    openIssue (refusalReusesSubmission.afterRefusal project (tick 17)) ∧
    openIssue (demandReusesSubmission.afterSilence project (tick 23)) ∧
    (demandInSubmission.afterSilence project (tick 23)).established ∧
    openIssue (demandAndRefusalShareId.afterRefusal project (tick 17)) ∧
    (demandAndRefusalShareId.distinctNoticeAndReply project).gaps.any (·.evidence == .disputed) :=
  by decide

theorem unknown_extension_cannot_bar_the_right_before_the_earliest_ordinary_expiry :
    potentialCalendarShift.calendar.firstAfter submitted = none ∧
    potentialCalendarShift.calendar.earliestPossible submitted = some (tick 26) ∧
    (potentialCalendarShift.available project (tick 12)).established ∧
    (potentialCalendarShift.expired project (tick 25)).established false ∧
    openIssue (potentialCalendarShift.available project (tick 26)) := by decide

theorem effective_special_notice_and_rendered_fee_are_bound_to_the_real_termination_time :
    (buyerTermination.operative project).established ∧
    (builderTermination.operative project).established ∧
    (fee.limited buyerTermination project).established ∧
    fee.amount buyerTermination project = some 275000 ∧
    ({fee with cessation := tick 26}.limited buyerTermination project).established false ∧
    ({fee with amountsCoverOnlyPerformanceUntilCessation := .no}.amount buyerTermination project) = none ∧
    ({buyerTermination with entitlement := .customer buyer}.operative project).established false ∧
    ({buyerTermination with document.form := ConstructionTerminationForm.Examples.simpleEmail}.operative project).established false :=
  by decide

private def right (id description : String) (a : CustomerRight) (atTime : Tick) : PackageCase :=
  caseFor id description review [
    finding review "customer-special-termination-right" [customerSource]
      "Der Besteller kann nach Vorlage der erforderlichen Unterlagen zu diesem Zeitpunkt besonders kündigen."
      (a.available project atTime),
    finding review "consumer-protection-conditions-for-expiry" [adviceSource]
      "Die besondere Beschränkung durch die Verbraucherunterrichtung hindert die Fristwirkung in dieser Fallkonstellation nicht."
      (a.withinScopeOfExpiry project),
    finding review "customer-right-expired" [lapseSource,adviceSource]
      "Das Sonderkündigungsrecht des Bestellers ist wegen Fristablaufs erloschen."
      (a.expired project atTime)]

private def builder (id description : String) (a : ContractorRight) (atTime : Tick) : PackageCase :=
  caseFor id description review [
    finding review "contractor-may-set-adequate-approval-period" [timeSource]
      "Der Unternehmer kann zu den vorgelegten Unterlagen eine angemessene Zustimmungsfrist setzen."
      (a.canSetPeriod project),
    finding review "contractor-special-termination-after-refusal" [refusalSource]
      "Wegen maßgeblicher Verweigerung der Zustimmung kann der Unternehmer besonders kündigen."
      (a.afterRefusal project atTime),
    finding review "contractor-special-termination-after-silence" [silenceSource]
      "Wegen Ausbleibens einer Erklärung bis zum Ende der gesetzten Frist kann der Unternehmer besonders kündigen."
      (a.afterSilence project atTime)]

private def ends (id description : String) (k : SpecialTermination) (f : RenderedFee) : PackageCase :=
  caseFor id description review [
    {finding review "special-termination-is-effective" [feeSource] "Die zugeordnete Sonderkündigung ist wirksam."
       (k.operative project) with eventAt := if (k.operative project).established then (k.notice.effect review feeSource).2 else none},
    finding review "fee-only-for-rendered-services" [feeSource]
      ((f.amount k project).elim "Vergütet werden bei Sonderkündigung allein die bis zum Wirksamwerden erbrachten Leistungen."
        (fun cents => s!"Die bis zum Wirksamwerden erbrachten Leistungen tragen eine Vergütung von {cents} Cent."))
      (f.limited k project)]

def cases : List PackageCase := [
  right "650r-BESTELLER-IN-DER-FRIST" "Planungsgrundlage und Kosteneinschätzung sind vorgelegt. Die gesetzliche Frist läuft noch."
    buyer (tick 25),
  right "650r-VERBRAUCHER-FRIST-ABGELAUFEN" "Bei der Vorlage erhielt der Verbraucher die vollständige Textbelehrung. Zwei Wochen sind abgelaufen."
    buyer (tick 26),
  right "650r-SPAETE-BELEHRUNG" "Die vollständige Unterrichtung ging erst am Folgetag ein."
    advisedLate (tick 26),
  right "650r-RECHTSFOLGEN-FEHLEN" "Die Belehrung bei Vorlage deckte die Rechtsfolgen einer Sonderkündigung nicht ab."
    advisedWithoutEffects (tick 26),
  right "650r-BELEHRUNG-OFFEN" "Ob eine ordnungsgemäße Unterrichtung erging, ist offen."
    {buyer with advice := .unknown} (tick 26),
  right "650r-VOR-GEWOEHNLICHEM-FRISTABLAUF" "Der früheste gesetzliche Fristablauf liegt nach dem Prüfzeitpunkt. Eine mögliche kalendarische Verlängerung ist ungeklärt."
    potentialCalendarShift (tick 12),
  right "650r-UNKLARE-FRISTVERSCHIEBUNG" "Der gewöhnliche Ablauf ist erreicht. Ob § 193 die Frist verlängert, bleibt offen."
    potentialCalendarShift (tick 26),
  right "650r-UNTERNEHMER-ALS-BESTELLER" "Der Besteller handelt als Unternehmer. Die zweiwöchige Ausschlussfrist ist abgelaufen."
    {withoutAdvice with consumerInThisContract := .no} (tick 26),
  right "650r-UNVOLLSTAENDIGE-VORLAGE" "Die Kosteneinschätzung fehlt. Die gesetzlich bezeichnete Vorlage ist nicht vollständig."
    {buyer with submission.costEstimate := ""} (tick 25),
  builder "650r-ZUSTIMMUNG-VERWEIGERT" "Der Besteller verweigert die Zustimmung eindeutig. Ein Fristablauf ist nicht belegt."
    refused (tick 17),
  builder "650r-VERWEIGERUNG-VERWECHSELT-VORLAGE" "Die spätere Erklärung des Bestellers verwendet dieselbe Kennung wie die Vorlage des Unternehmers."
    refusalReusesSubmission (tick 17),
  builder "650r-FRISTSETZUNG-VERWECHSELT-VERWEIGERUNG" "Die Fristsetzung und die spätere Antwort des Bestellers tragen dieselbe Kennung."
    demandAndRefusalShareId (tick 17),
  builder "650r-KEINE-ERKLAERUNG-IN-FRIST" "Die angemessene Zustimmungsfrist ist abgelaufen und die vollständige Akte enthält keine rechtzeitige Erklärung."
    contractor (tick 23),
  builder "650r-FRISTSETZUNG-VERWECHSELT-VORLAGE" "Die Vorlage und die verspätet getrennt erfasste Fristsetzung tragen dieselbe Kennung."
    demandReusesSubmission (tick 23),
  builder "650r-FRISTSETZUNG-MIT-VORLAGE" "Der Unternehmer setzt die Zustimmungsfrist zusammen mit der Vorlage im selben Vorgang."
    demandInSubmission (tick 23),
  builder "650r-ANDERE-ERKLAERUNG-RECHTZEITIG" "Der Besteller erklärt sich fristgerecht zu den Unterlagen, ohne die Zustimmung zu verweigern."
    {contractor with response.replies := [interimReply]} (tick 23),
  builder "650r-AKTE-ZUSTIMMUNGSFRIST-OFFEN" "Die vollständige Erklärungsakte reicht nach den vorhandenen Belegen nicht bis zum Fristende."
    {contractor with response.closedThrough := .unknown} (tick 23),
  ends "650r-VERGUETUNG-BIS-WIRKUNG" "Die wirksame Sonderkündigung endet rechtlich nach Zugang. Das geprüfte Honorar ist dem tatsächlichen Leistungsstand bei Beendigung zugeordnet."
    buyerTermination fee,
  ends "650r-KUENDIGUNG-EINFACHE-EMAIL" "Das Recht besteht, die Kündigung wird aber nur durch einfache E-Mail erklärt."
    {buyerTermination with document.form := ConstructionTerminationForm.Examples.simpleEmail} fee]

def package : Package := ⟨"architect-engineer-termination","Sonderkündigung und Vergütung nach § 650r BGB",cases⟩

end GermanLegalLean.BGB.ArchitectEngineerTerminationCases
