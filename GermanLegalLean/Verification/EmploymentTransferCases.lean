import GermanLegalLean.Statutes.BGB.EmploymentTransferNotice

namespace GermanLegalLean.Verification.EmploymentTransferCases
open GermanLegalLean GermanLegalLean.BGB
open EmploymentTransfer EmploymentTransferNotice
open ServiceContracts (ServiceRef)
open AvoidanceGrounds (Moment)
open LeaseNoticeEvidence (Access)
open Std.Time
open Std.Internal (Rat)

private def atDate (y : Year.Offset) (m : Month.Ordinal) (d : Day.Ordinal) (sec : Fin 86400 := 0) : Moment :=
  ⟨PlainDate.ofYearMonthDayClip y m d,sec⟩
private def tick (now : Moment) : Tick := now.tick?.getD 0
private def transition := atDate 2027 10 1
private def assessed := atDate 2028 11 12
private def t : TransferRef := ⟨"Übertragung L83","Verlagsdruck E2","Nordbogen Verlag eK","Druckwerk GmbH"⟩
private def contract : ServiceRef := ⟨"Redaktionsarbeitsvertrag B47","Dila Aydın",t.previous,"Programmredaktion und Korrektorat E2"⟩
private def review : Review := ⟨⟨t,assessed,.occurred transition,.part,.yes,.yes⟩,
  ⟨t,contract,transition,.yes,.yes,.yes⟩,.documented ⟨t,contract,assessed,.no⟩⟩
private def year : YearWindow := ⟨t,transition,.dayStart,.yes⟩
private def term : CollectiveTerm := ⟨t,contract,"Bezahlter Schichtwechsel",⟨"Kollektivakte K91",.worksAgreement,.yes⟩,.yes⟩
private def originalRemains : CurrentNormReview := .noneApplies .yes
private def replaced : CurrentNormReview := .otherAtIncoming
  ⟨t,contract,term.subject,⟨"Betriebsvereinbarung KX40",.worksAgreement,.yes⟩,.yes⟩
private def replacementOtherSubject : CurrentNormReview := .otherAtIncoming
  ⟨t,contract,"Nur Zulage für Rufbereitschaft",⟨"Tarifvertrag K92",.tariffAgreement,.yes⟩,.yes⟩
private def changeBefore : Change := ⟨t,contract,term.subject,.occurred (atDate 2028 9 30 86399),.unknown,.yes,.yes,.no,.no,.no⟩
private def changeAtExpiry : Change := {changeBefore with action := .occurred (atDate 2028 10 1)}
private def changeByAccord : Change := {changeBefore with
  noMutualTariffCoverage := .yes,agreedOtherTariffCoversTheCase := .yes,partiesAgreedToApplyThatTariff := .yes}

private def yes (g : Guard) : Prop := g.established = true
private def no (g : Guard) : Prop := g.established false = true
private def openBy (g : Guard) : Prop := g.established = false ∧ g.established false = false
private instance (g : Guard) : Decidable (yes g) := inferInstanceAs (Decidable (g.established = true))
private instance (g : Guard) : Decidable (no g) := inferInstanceAs (Decidable (g.established false = true))
private instance (g : Guard) : Decidable (openBy g) := inferInstanceAs (Decidable (g.established = false ∧ g.established false = false))
set_option maxRecDepth 8192
set_option maxHeartbeats 15000000

theorem existing_job_and_collective_change_constraints :
  yes review.succeeds ∧ no ({review with employee := {review.employee with existedAtTransfer := .no}} : Review).succeeds ∧
  no ({review with employee := {review.employee with assignedToTheTransferredUnit := .no}} : Review).succeeds ∧
  yes (term.incorporated review originalRemains) ∧ no (term.incorporated review replaced) ∧
  openBy (term.incorporated review replacementOtherSubject) ∧
  yes (changeBefore.earlyChangeBar term review year originalRemains) ∧
  no (changeAtExpiry.earlyChangeBar term review year originalRemains) ∧
  yes (({changeBefore with previousCollectiveRuleStillApplies := .no} : Change).earlyByLapse term review year originalRemains) ∧
  yes (changeByAccord.earlyByTariffAgreement term review year originalRemains) ∧
  no (changeByAccord.earlyChangeBar term review year originalRemains) ∧
  no (({changeByAccord with agreedOtherTariffCoversTheCase := .no} : Change).earlyByTariffAgreement term review year originalRemains) := by decide

private def continuing : FormerEntityOutcome := .continuing .yes
private def terminated : FormerEntityOutcome := .extinguishedByTransformation .yes .yes
private def debt : ExistingDebt := ⟨t,contract,"Schichtguthaben B47",.occurred (atDate 2027 9 26),
  .found (atDate 2027 10 19),.no,.no,.yes,.found 1200⟩
private def period : AssessmentPeriod := ⟨t,contract,debt.id,atDate 2027 9 21,atDate 2027 10 11,.yes⟩
private def comeDueBefore : ExistingDebt := {debt with dueAt := .found (atDate 2027 9 29)}
private def comeDueAtTransfer : ExistingDebt := {debt with dueAt := .found transition}
private def comeDueAtCutoff : ExistingDebt := {debt with dueAt := .found (atDate 2028 10 1)}
private def arisesAtTransfer : ExistingDebt := {debt with incurred := .occurred transition}

theorem joint_and_proportional_liability_and_statutory_entity_exception :
  yes (debt.joint review year continuing) ∧ debt.proportionalAmount review year continuing period = some (600 : Rat) ∧
  yes (comeDueBefore.joint review year continuing) ∧
  comeDueBefore.proportionalAmount review year continuing period = none ∧
  yes (comeDueAtTransfer.joint review year continuing) ∧ comeDueAtTransfer.proportionalAmount review year continuing period = none ∧
  no (comeDueAtCutoff.joint review year continuing) ∧ no (arisesAtTransfer.joint review year continuing) ∧
  yes (terminated.excludes review) ∧ no (debt.joint review year terminated) ∧
  debt.proportionalAmount review year continuing {period with debtId := "Anderer Anspruch"} = none := by decide

private def transferTime := atDate 2027 2 5
private def now := atDate 2027 3 3
private def offerReview : Review := ⟨⟨t,now,.occurred transferTime,.part,.yes,.yes⟩,
  ⟨t,contract,transferTime,.yes,.yes,.yes⟩,.unknown⟩
private def noticeCtx : NoticeContext := ⟨t,contract,now,.yes,.yes,.yes⟩
private def delivery (id to : String) (created arrived : Moment) : Access :=
  .assessed ⟨id,to,⟨tick created,tick arrived,.yes,.yes⟩,.yes⟩
private def paper : Form.DeclarationFacts := {
  readable := .yes,declarantNamed := .yes,declarationOnMedium := .yes,
  personallyAddressed := .yes,sufficientlyAccessibleRetention := .yes,unchangedReproduction := .yes}
private def deliveredNoticeAt (received : Moment) : Information := ⟨t,contract,"Unterrichtung N11",t.incoming,contract.provider,paper,
  some (delivery "Unterrichtung N11" contract.provider (atDate 2027 1 21) received),.yes,.yes,.yes,.yes,.yes,.yes,.yes,.yes,.unknown⟩
private def regularNotice := deliveredNoticeAt (atDate 2027 1 31)
private def lateNotice := deliveredNoticeAt (atDate 2027 2 7)
private def incomplete : Information := {regularNotice with disclosesSocialConsequences := .no}
private def otherRecipient : Information := {regularNotice with recipient := "Andere Arbeitnehmerin"}
private def calendar : ObjectionClock := ⟨t,contract,regularNotice.id,(atDate 2027 1 31).day,"Musterstadt",.yes,
  [⟨(atDate 2027 3 1).day,"Musterstadt",.no⟩]⟩
private def written : Form.Facts := {declarations := .single {actualDocument := .yes,handwrittenNameSignature := .yes}}
private def object (to : String) (created received : Moment) : Objection := ⟨t,contract,"Widerspruch W11",contract.provider,to,written,
  some (delivery "Widerspruch W11" to created received),.yes,.unknown⟩
private def lastDayObject := object t.previous (atDate 2027 2 28) (atDate 2027 3 1 86399)
private def lastDayObjectionToNew := object t.incoming (atDate 2027 2 28) (atDate 2027 3 1 86399)
private def expiredObjection := object t.previous (atDate 2027 3 1) (atDate 2027 3 2)
private def earlyObjection := object t.previous (atDate 2027 1 25) (atDate 2027 1 27)
private def outsider := object "Dritter Arbeitgeber" (atDate 2027 2 28) (atDate 2027 3 1)

theorem notice_content_recipient_and_timely_notice_differ_from_clock_start :
  yes (regularNotice.completedBeforeTransfer noticeCtx offerReview) ∧
  no (lateNotice.completedBeforeTransfer noticeCtx offerReview) ∧ yes (lateNotice.startsClock noticeCtx) ∧
  no (incomplete.contentsComplete noticeCtx) ∧ no (incomplete.startsClock noticeCtx) ∧
  openBy (otherRecipient.contentsComplete noticeCtx) ∧
  calendar.firstLateTick regularNotice noticeCtx = some (tick (atDate 2027 3 2)) ∧
  calendar.firstLateTick incomplete noticeCtx = none ∧
  ({calendar with holidays := []} : ObjectionClock).firstLateTick regularNotice noticeCtx = none := by decide

theorem calendar_month_end_recipients_and_objection_effect :
  yes (lastDayObject.inMonthlyWindow noticeCtx regularNotice calendar) ∧
  yes (lastDayObjectionToNew.inMonthlyWindow noticeCtx regularNotice calendar) ∧
  no (expiredObjection.inMonthlyWindow noticeCtx regularNotice calendar) ∧
  no (earlyObjection.inMonthlyWindow noticeCtx regularNotice calendar) ∧
  no (outsider.inMonthlyWindow noticeCtx regularNotice calendar) ∧
  no (withVerifiedObjection offerReview noticeCtx regularNotice calendar lastDayObject).succeeds ∧
  openBy (withVerifiedObjection offerReview noticeCtx regularNotice calendar earlyObjection).succeeds := by decide

private def contractEventNotTransfer : Review := {offerReview with transfer := {offerReview.transfer with
  transferredUnit := .other,differentHolderAcquiresThisUnitByLegalTransaction := .no}}

theorem the_planned_notice_remains_complete_without_an_actual_qualifying_transfer :
  no (contractEventNotTransfer.transfer.qualified informationSource) ∧
  no (regularNotice.completedBeforeTransfer noticeCtx contractEventNotTransfer) ∧
  yes (regularNotice.contentsComplete noticeCtx) ∧ yes (regularNotice.completedBeforeTransfer noticeCtx offerReview) := by decide

end GermanLegalLean.Verification.EmploymentTransferCases
