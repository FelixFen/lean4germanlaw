import GermanLegalLean.Statutes.BGB.DirectionTransfers

namespace GermanLegalLean.BGB.DirectionEventCases

open DocumentaryDirections DirectionEvents DirectionPerformance DirectionTransfers
open PerformanceBreach (Occurrence Record)

private def parties : Key := ⟨"U819","Kai","Lidia","Noura"⟩
private def event (id : String) (when : Tick) : Occurrence := ⟨id,when,.yes⟩
private def asOf : Tick := 90
private def document : Direction := ⟨parties,.money "EUR",event "Ausfertigung U819" 9,
  ⟨parties.document,parties.issuer,parties.beneficiary,event "Aushändigung an Noura" 26,.yes⟩,.yes,.yes,.unknown,.yes⟩
private def signed : Form.DeclarationFacts := {actualDocument := .yes,handwrittenNameSignature := .yes}
private def accepted : Acceptance := ⟨parties,parties.drawee,parties.beneficiary,event "Vermerk A819" 17,
  signed,.yes,.yes,.beforeHanding .unknown⟩
private def fromDrawee : Trigger := ⟨parties,parties.drawee,event "Verweigerung gegenüber Noura" 44,.yes,.unknown⟩
private def fromRecipient : Trigger := ⟨parties,parties.beneficiary,event "Noura kann nicht geltend machen" 41,.yes,.unknown⟩
private def message (sender receiver identifier : String) (issued received : Tick) : DirectionEvents.Communication :=
  ⟨parties,sender,receiver,event identifier issued,.yes,
    some (.assessed ⟨identifier,receiver,⟨issued,received,.yes,.yes⟩,.yes⟩)⟩
private def notice : Notice := ⟨message parties.beneficiary parties.issuer "Konkrete Anzeige an Kai" 46 48,
  fromDrawee.occurrence.name,.yes,.unknown,.unknown⟩
private def emptyHistory : BindingHistory := {acceptances := ⟨none,.yes⟩, performances := ⟨none,.yes⟩}
private def endorsedHistory := {emptyHistory with acceptances := ⟨some accepted,.yes⟩}
private def revocation := message parties.issuer parties.drawee "Widerruf U819" 20 23
private def oldRevocation : Record RevocationCase := ⟨some ⟨revocation,endorsedHistory⟩,.yes⟩
private def internalDuty : RecipientDuty := ⟨parties,parties.beneficiary,revocation.issued.name,.yes⟩
private def paidBeforeRevocation : ActualPerformance := ⟨parties,parties.drawee,parties.beneficiary,
  event "Leistung nach Aushändigung" 32,.money "EUR",.found 9300,.yes,.unknown⟩
private def partialHistory := {emptyHistory with performances := ⟨some paidBeforeRevocation,.yes⟩}
private def laterRevocation := message parties.issuer parties.drawee "Spätere Erklärung" 39 42
private def death : ParticipantEvent :=
  ⟨parties,parties.issuer,.issuer,.death,event "Tod des Anweisenden" 44,.yes,.unknown,none⟩
private def betweenDispatchAndDelivery : ParticipantEvent := {death with
  occurred := event "Tod vor Aushändigung" 22
  dispatchBeforeDelivery := some ⟨parties,event "Anweisung rechtlich abgegeben" 16,.yes,.unknown,.unknown⟩}
private def capacity : ParticipantEvent := ⟨parties,parties.drawee,.drawee,.lacksCapacityFromNow,
  event "Späterer Eintritt der Geschäftsunfähigkeit" 52,.yes,.unknown,none⟩

private def key : TransferKey := ⟨parties,"Übertragung T18",parties.beneficiary,"Josef"⟩
private def handover := event "U819 für Josef" 50
private def transfer : Transfer := {
  key := key
  conclusion := event "Vertrag T18 geschlossen" 47
  settledConveyanceAgreement := .yes
  formerHasRightToTransferAtCompletion := .yes
  operativeDeclaration := "Verfügungserklärung T18"
  formEvidenceIsForThisDeclaration := .yes
  writing := {declarations := .single signed}
  surrender := some ⟨key,handover,.yes,.unknown⟩
  exclusion := ⟨none,.yes⟩
  revocations := ⟨none,.yes⟩
}
private def exclusion : Exclusion :=
  ⟨parties,parties.issuer,event "Ausschluss ist in der Urkunde erklärt" 13,.yes,.yes,none,.unknown⟩
private def communicated : Exclusion := {exclusion with
  actuallyApparentFromThisDocument := .no
  communicated := some ⟨message parties.issuer parties.drawee "Mitteilung desselben Ausschlusses" 19 21,
    exclusion.declaration.name,.yes,.unknown⟩}
private def communicatedLate : Exclusion := {communicated with
  communicated := some ⟨message parties.issuer parties.drawee "Mitteilung nach Annahme" 32 34,
    exclusion.declaration.name,.yes,.unknown⟩}
private def newAcceptance := AcquirerAcceptance.mk key
  (message parties.drawee key.acquirer "Annahme Josef" 60 61) .yes signed .no .unknown
private def objection : FormerDefence :=
  ⟨key,parties.drawee,parties.beneficiary,"Einwendung aus Werkstattvertrag mit Noura","W-63",.yes⟩
private def priorDefence : AssignmentConsequences.Defence := {
  ref := ⟨⟨⟨parties.document,"Anweisung gemäß § 783 BGB",parties.drawee,key.former⟩,.whole⟩,
    key.contract,key.former,key.acquirer⟩
  debtor := parties.drawee
  id := objection.objectionId
  kind := .other
  earliestLegalGround := event "Entstehung Anspruch gegen Noura" 37
  establishments := [⟨objection.objectionId,key.former,handover.atTime,.yes⟩]
  presentlyMayBeAssertedInThisExtent := .yes
}
private def announced : AssignmentNoticeAndCertificate.DirectNotice :=
  ⟨(transfer.noticeMatter document asOf).assignment,"Anzeige von Noura",parties.beneficiary,parties.drawee,
    event "Anzeige an Lidia zugegangen" 64,.yes,.yes,.yes⟩

private def openIssue (g : Guard) : Bool := !(g.established || g.established false)

set_option maxRecDepth 23000
set_option maxHeartbeats 35000000

theorem notice_duty_follows_each_of_the_four_separately_timed_triggers :
    (ReportCause.refusalToAccept fromDrawee (.found 55) .unknown |>.noticeObligation document asOf).established ∧
    (ReportCause.refusalToAccept fromDrawee (.found 43) .unknown
      |>.noticeObligation document asOf).established false ∧
    openIssue (ReportCause.refusalToAccept fromDrawee (.found 44) .unknown |>.noticeObligation document asOf) ∧
    (ReportCause.refusalToPerform fromDrawee |>.noticeObligation document asOf).established ∧
    (ReportCause.cannotAssert fromRecipient |>.noticeObligation document asOf).established ∧
    (ReportCause.willNotAssert fromRecipient |>.noticeObligation document asOf).established := by decide

private def prematureNotice := {notice with message := message parties.beneficiary parties.issuer "Verfrüht verfasst" 42 48}

theorem a_notice_must_actually_reach_the_issuer_and_relate_to_a_trigger_already_occurred :
    (notice.dischargesDuty (.refusalToPerform fromDrawee) document asOf).established ∧
    (prematureNotice.dischargesDuty (.refusalToPerform fromDrawee) document asOf).established false ∧
    openIssue ({notice with promptlyGivenUnderTheLegalAssessment := .unknown}.dischargesDuty
      (.refusalToPerform fromDrawee) document asOf) := by decide

theorem receipt_of_revocation_precedes_effective_acceptance_and_displaces_future_effects :
    (revocation.revokes document endorsedHistory asOf).2 = some 23 ∧
    (laterRevocation.revokes document endorsedHistory asOf).1.established false ∧
    (internalDuty.revocationDespiteBreach document revocation endorsedHistory asOf).established ∧
    (document.recipientAuthority asOf).established ∧
    (operativeAuthority document oldRevocation asOf).established false ∧
    (operativeAcceptance accepted document oldRevocation asOf).established false ∧
    (operativeAcceptance accepted document ⟨none,.yes⟩ asOf).established := by decide

theorem uncertainty_about_the_extent_of_a_past_performance_keeps_revocation_open :
    openIssue (laterRevocation.revokes document partialHistory asOf).1 ∧
    (laterRevocation.revokes document {partialHistory with performanceEffectiveForTheExaminedScope := .yes}
      asOf).1.established false := by decide

theorem death_or_new_incapacity_is_distinct_from_mere_preparation_and_other_ways_of_extinguishment :
    (death.noExtinctionOnThisGround document asOf).established ∧
    (capacity.noExtinctionOnThisGround document asOf).established ∧
    (betweenDispatchAndDelivery.noExtinctionOnThisGround document asOf).established ∧
    openIssue ({betweenDispatchAndDelivery with dispatchBeforeDelivery := none}.noExtinctionOnThisGround document asOf) ∧
    openIssue ({death with party := "Nicht beteiligte Person"}.noExtinctionOnThisGround document asOf) := by decide

theorem a_written_transfer_with_original_handover_can_precede_acceptance :
    (transfer.effective document asOf).2 = some 50 ∧
    (transfer.evenBeforeAcceptance document emptyHistory asOf).established ∧
    (transfer.evenBeforeAcceptance document endorsedHistory asOf).established false ∧
    (transfer.effective document 49).2 = none ∧
    ({transfer with revocations := oldRevocation}.effective document asOf).1.established false ∧
    openIssue ({transfer with surrender := none}.effective document asOf).1 := by decide

theorem the_two_paths_for_effectiveness_of_an_exclusion_against_the_drawee_are_distinct :
    (exclusion.visibleToDrawee document asOf).established ∧
    (communicated.visibleToDrawee document asOf).established false ∧
    (communicated.communicatedToDrawee document endorsedHistory asOf).established ∧
    (communicatedLate.communicatedToDrawee document endorsedHistory asOf).established false ∧
    ({transfer with exclusion := ⟨some exclusion,.yes⟩}.effective document asOf).1.established false := by decide

theorem actual_acceptance_to_the_acquirer_displaces_the_specific_transferred_defence_only :
    (objection.mayBePreserved transfer document priorDefence ⟨none,.yes⟩ asOf).established ∧
    (objection.excludedAfterAcceptance transfer document newAcceptance asOf).established ∧
    (objection.mayBePreserved transfer document priorDefence ⟨some newAcceptance,.yes⟩ asOf).established false ∧
    ({objection with against := key.acquirer}.excludedAfterAcceptance transfer document newAcceptance asOf).established false ∧
    (CorrespondenceAspect.basicTransferRequirements.corresponds transfer document asOf .yes).established false := by decide

theorem the_corresponding_notice_can_bind_the_former_recipient_even_without_an_effective_transfer :
    ({transfer with exclusion := ⟨some exclusion,.yes⟩}.effective document asOf).1.established false ∧
    ({transfer with exclusion := ⟨some exclusion,.yes⟩}.noticeOpposable document (.direct announced)
      ⟨none,.yes⟩ asOf .yes).established ∧
    ({transfer with revocations := oldRevocation}.noticeOpposable document (.direct announced)
      ⟨none,.yes⟩ asOf .yes).established false ∧
    openIssue ({transfer with exclusion := ⟨some exclusion,.yes⟩}.noticeOpposable document
      (.direct {announced with announcer := "Unbeteiligte Partei"}) ⟨none,.yes⟩ asOf .yes) := by decide

private def prefixId := "direction-events-"
private def finding (name source subject text : String) (guard : Guard) (time : Option Tick := none) : Branch String :=
  ⟨prefixId ++ name,[source],subject,text,guard,time⟩

private def noticeCase (id story : String) (reason : ReportCause) (file : Notice := notice) : PackageCase :=
  ⟨prefixId ++ id,story,[
    finding "notice-duty" reason.source parties.beneficiary
      "Der Anweisungsempfänger muss dem Anweisenden aus dem bezeichneten Grund unverzüglich Anzeige machen."
      (reason.noticeObligation document asOf),
    finding "given-notice" reason.source parties.issuer "Der Anweisungsempfänger hat die konkret geschuldete Anzeige rechtzeitig erstattet."
      (file.dischargesDuty reason document asOf)
  ],some asOf,[],[]⟩

private def revocationCase (id story : String) (r : DirectionEvents.Communication) (h : BindingHistory) : PackageCase :=
  let (g,date) := r.revokes document h asOf
  ⟨prefixId ++ id,story,[
    finding "revocation" revokeSource parties.document "Die Anweisung ist dem bezeichneten Angewiesenen gegenüber wirksam widerrufen." g date,
    finding "breach" breachSource parties.document "Der Widerruf ist trotz des belegten Pflichtenverstoßes im Innenverhältnis wirksam."
      (internalDuty.revocationDespiteBreach document r h asOf),
    finding "suppressed" revokeSource parties.document "Die Ermächtigung aus der Anweisung wirkt am Prüfzeitpunkt fort."
      (operativeAuthority document ⟨some ⟨r,h⟩,.yes⟩ asOf),
    finding "acceptance-in-force" revokeSource parties.document "Eine Annahmepflicht aus dieser Anweisung ist am Prüfzeitpunkt wirksam."
      (operativeAcceptance accepted document ⟨some ⟨r,h⟩,.yes⟩ asOf)
  ],some asOf,[],[]⟩

private def lifeCase (id story : String) (file : ParticipantEvent) : PackageCase :=
  ⟨prefixId ++ id,story,[
    finding "not-extinguished" file.change.source parties.document
      "Die Anweisung erlischt durch das belegte persönliche Ereignis allein nicht."
      (file.noExtinctionOnThisGround document asOf)
  ],some asOf,[],[]⟩

private def transferCase (id story : String) (t : Transfer := transfer) (h : BindingHistory := emptyHistory)
    (newApproval : Record AcquirerAcceptance := ⟨none,.yes⟩)
    (noticeOfTransfer : Option AssignmentNoticeAndCertificate.Mode := none) : PackageCase :=
  let (g,date) := t.effective document asOf
  let restriction := fun src label review => t.exclusion.guard label [src] review
  ⟨prefixId ++ id,story,[
    finding "transfer" transferSource parties.document "Die konkrete Anweisung ist durch Vertrag und Aushändigung übertragen." g date,
    finding "transfer-before-acceptance" transferSource parties.document "Die Übertragung wirkt auch vor einer Annahme gegenüber dem ursprünglichen Empfänger."
      (t.evenBeforeAcceptance document h asOf),
    finding "transfer-writing" DirectionTransfers.writingSource parties.document "Die geprüfte Übertragungserklärung ist schriftlich abgegeben."
      (t.written document asOf),
    finding "transfer-given" deliverySource parties.document "Das Original wurde dem Erwerber für genau diesen Vertrag ausgehändigt."
      (t.handed document asOf),
    finding "issuer-exclusion" exclusionSource parties.document "Der Anweisende hat einen konkreten Übertragungsausschluss erklärt."
      (restriction exclusionSource "Erklärter Übertragungsausschluss" (·.issued document asOf)),
    finding "visible-exclusion" visibleSource parties.document "Der Übertragungsausschluss ist dem Angewiesenen gegenüber aus der Urkunde erkennbar."
      (restriction visibleSource "Belegter Ausschluss aus der Anweisungsurkunde" (·.visibleToDrawee document asOf)),
    finding "communicated-exclusion" communicatedSource parties.document "Der Ausschluss wurde dem Angewiesenen vor seiner Annahme oder Leistung mitgeteilt."
      (restriction communicatedSource "Rechtzeitige Mitteilung des Ausschlusses" (·.communicatedToDrawee document h asOf)),
    finding "exclude-defence" DirectionTransfers.defenceSource parties.document
      "Die Einwendung aus dem Verhältnis zum bisherigen Empfänger kann nach Annahme gegenüber dem Erwerber nicht hergeleitet werden."
      (newApproval.guard "Belegte ausdrückliche Annahme gegenüber dem genau bezeichneten Erwerber"
        [DirectionTransfers.defenceSource] (fun a => objection.excludedAfterAcceptance t document a asOf)),
    finding "corresponding-defence" assignmentSource parties.document "Eine im Übergangszeitpunkt begründete Einwendung ist im geprüften Fall gegenüber dem Erwerber erhalten."
      (objection.mayBePreserved t document priorDefence newApproval asOf),
    finding "corresponding-notice" assignmentSource parties.document
      "Die zugegangene Anzeige der bezeichneten Übertragung ist im Verhältnis zum Angewiesenen beachtlich."
      (match noticeOfTransfer with
        | some disclosure => t.noticeOpposable document disclosure ⟨none,.yes⟩ asOf .yes
        | none => SuretyAgreement.gap assignmentSource "Dem Angewiesenen zugegangene Anzeige der bezeichneten Übertragung")
  ],some asOf,[],[]⟩

def package : Package := ⟨"direction-events-and-transfers","Anzeige, Widerruf und Übertragung nach §§ 789–792 BGB",[
  noticeCase "refused-acceptance-early" "Die Annahme wird bei t=44 vor Leistungszeit t=55 verweigert."
    (.refusalToAccept fromDrawee (.found 55) .unknown),
  noticeCase "refused-acceptance-too-late" "Die Annahmeverweigerung liegt nach der Leistungszeit."
    (.refusalToAccept fromDrawee (.found 43) .unknown),
  noticeCase "refused-performance" "Die Angewiesene verweigert die Leistung. Die rechtzeitig zugegangene Anzeige ist belegt."
    (.refusalToPerform fromDrawee),
  noticeCase "recipient-cannot" "Die Empfängerin kann die konkrete Anweisung belegt nicht geltend machen." (.cannotAssert fromRecipient),
  noticeCase "recipient-will-not" "Die Empfängerin will die konkrete Anweisung belegt nicht geltend machen." (.willNotAssert fromRecipient),
  noticeCase "notice-before-event" "Die Anzeige wurde bereits vor der späteren Leistungsverweigerung abgegeben."
    (.refusalToPerform fromDrawee) prematureNotice,
  revocationCase "early-revocation" "Der Vermerk ist bereits aufgebracht, wirkt aber erst bei Aushändigung. Davor geht ein Widerruf zu, der eine Innenpflicht verletzt."
    revocation endorsedHistory,
  revocationCase "late-revocation" "Der Widerruf erfolgt, als die Annahme bereits wirksam geworden ist." laterRevocation endorsedHistory,
  revocationCase "prior-payment-extent-open" "Tatsächliche frühere Zahlung ist festgestellt. Ihr rechtlicher Umfang für den Widerruf bleibt offen."
    laterRevocation partialHistory,
  lifeCase "death-after-delivery" "Der Anweisende stirbt nach Aushändigung der Originalurkunde." death,
  lifeCase "death-after-dispatch" "Belegte rechtliche Abgabe der Anweisung vor dem Tod und spätere Aushändigung." betweenDispatchAndDelivery,
  lifeCase "death-dispatch-unknown" "Nur Ausfertigung und spätere Aushändigung sind bekannt. Ob die Anweisung vor dem Tod bereits abgegeben wurde, bleibt offen."
    {betweenDispatchAndDelivery with dispatchBeforeDelivery := none},
  lifeCase "new-incapacity" "Die Angewiesene wird nach Aushändigung geschäftsunfähig." capacity,
  transferCase "transfer-without-acceptance" "Die Empfängerin überträgt die Anweisung schriftlich und händigt das Original aus. Eine Annahme fehlt nach vollständiger Prüfung.",
  transferCase "missing-original" "Der Vertragsbeleg ist vorhanden. Die Aushändigung des Originals ist noch offen."
    {transfer with surrender := none},
  transferCase "visible-exclusion" "Der Anweisende hat den Ausschluss in genau der übergebenen Urkunde erklärt."
    {transfer with exclusion := ⟨some exclusion,.yes⟩} endorsedHistory,
  transferCase "communicated-exclusion" "Eine getrennte Nachricht über den Ausschluss geht dem Angewiesenen vor der wirksamen Annahme zu."
    {transfer with exclusion := ⟨some communicated,.yes⟩} endorsedHistory,
  transferCase "late-communication" "Die Mitteilung des Ausschlusses geht erst nach der wirksamen Annahme zu."
    {transfer with exclusion := ⟨some communicatedLate,.yes⟩} endorsedHistory,
  transferCase "acceptance-to-acquirer" "Erst gegenüber dem bestimmten Erwerber wird erneut wirksam angenommen. Die Einwendung entstammt der Beziehung zur früheren Empfängerin."
    transfer endorsedHistory (newApproval := ⟨some newAcceptance,.yes⟩),
  transferCase "transfer-after-revocation" "Der Anweisungsempfänger versucht die Weiterübertragung nach dem belegten wirksamen Widerruf."
    {transfer with revocations := oldRevocation},
  transferCase "announced-ineffective-transfer" "Der Ausschluss sperrt den Erwerb. Noura zeigt den behaupteten Übergang der konkreten Anweisung der Angewiesenen gegenüber an."
    {transfer with exclusion := ⟨some exclusion,.yes⟩} endorsedHistory
    (noticeOfTransfer := some (.direct announced))
]⟩

end GermanLegalLean.BGB.DirectionEventCases
