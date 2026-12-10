import GermanLegalLean.Statutes.BGB.MaritalPropertyApproval

namespace GermanLegalLean.BGB.MaritalPropertyCases

open FamilySupport MaritalPropertyAdministration MaritalPropertyApproval
open MarriageImpediments (Key)
open KinshipAndParentage (Event)

private def spouses : Key := ⟨"Ehe M84","Lina Abels","Can Lenz"⟩
private def purchaser := "Pia Küster"
private def community : Couple := ⟨spouses,130,220,.yes,.yes,.no⟩
private def regime : Regime := ⟨community,100,130,.noEffectiveDifferentAgreement .yes⟩

private def house : SpousesAsset := ⟨spouses,"Wohnhaus G7",spouses.first,.known 121,100,.yes⟩

private def ending : EndOfRegime := ⟨spouses,"Rechtswirksames Ende G74",.known 183,.yes⟩

private def agreement : ProtectedTransaction :=
  ⟨spouses,"Vertrag K31",spouses.first,spouses.second,purchaser,"Vermögenskomplex V8",130,.undertake,.wholeAssets .yes,.yes⟩

private def fulfillment : ProtectedTransaction :=
  {agreement with id := "Verfügung V32",kind := .disposeForExistingObligation}

private def original : LinkedCommitment :=
  ⟨spouses,agreement.id,fulfillment.id,fulfillment.asset,purchaser,119,.yes,.yes⟩

private def household : ProtectedTransaction :=
  {agreement with id := "Haushaltsvertrag K33",asset := "Klavier U11",subject := .ownHouseholdGoods "Haushalt Ried" .yes .yes}

private def householdDisposal : ProtectedTransaction :=
  {household with id := "Haushaltsverfügung K34",kind := .disposition}

private def allowed (f : ProtectedTransaction) : PriorPermission :=
  .reviewed f.id f.protectedSpouse f.atTime .yes

private def missing (f : ProtectedTransaction) : PriorPermission :=
  .reviewed f.id f.protectedSpouse f.atTime .no

private def court : CourtApplication :=
  ⟨spouses,agreement.id,"Antrag F41","Familiengericht Stadt",spouses.first,.known 160,.yes,.yes,.neither,.no,.yes⟩

private def householdCourt : CourtApplication :=
  {court with
    transaction := household.id,unreasonablyRefused := .no,prevented := .absence,
    consistentWithProperManagement := .no}

private def judicialClaim : InvalidDispositionClaim :=
  ⟨spouses,fulfillment.id,spouses.second,purchaser,"Rückgabeanspruch B11",.yes,.yes⟩

private def householdJudicialClaim : InvalidDispositionClaim :=
  {judicialClaim with affectedAct := householdDisposal.id}

private def send (act : ProtectedTransaction) (id sender recipient : String) (when : Tick) : Notice :=
  ⟨act.id,id,sender,recipient,Stamp.known when,.yes⟩

private def demand : Demand :=
  ⟨send agreement "Aufforderung N15" purchaser spouses.first 150,.yes,some 180,.yes⟩

private def approvalToSpouse : ChangeKind :=
  .spouseDecision .approval (send agreement "Antwort A145" spouses.second spouses.first 145)

private def refusalToSpouse : ChangeKind :=
  .spouseDecision .refusal (send agreement "Ablehnung N146" spouses.second spouses.first 146)

private def approvalToThird : ChangeKind :=
  .spouseDecision .approval (send agreement "Antwort A175" spouses.second purchaser 175)

private def refusalToThird : ChangeKind :=
  .spouseDecision .refusal (send agreement "Ablehnung N176" spouses.second purchaser 176)

private def withdrawal : ChangeKind :=
  .withdrawal (send agreement "Widerruf W174" purchaser spouses.first 174)

private def ignorance : WithdrawalKnowledge :=
  ⟨spouses,agreement.id,purchaser,130,.no,.no,.no⟩

private def reliesOnAssertion : WithdrawalKnowledge :=
  {ignorance with knewMarriageAtConclusion := .yes,spouseFalselyAssertedTheRequiredConsent := .yes}

private def order : CourtOrder := ⟨court,"Beschluss B170",.known 170,.yes⟩

private def judicialNotice (atTime : Tick) : ChangeKind :=
  .announcedCourtOrder ⟨order,send agreement "Beschlussmitteilung M174" spouses.first purchaser atTime,order.order,.yes⟩

private def file : ContractReview :=
  ⟨agreement,regime,.commitment,.yes,missing agreement,.noneTraced .yes,some ignorance,[],.yes,.no⟩

private def cutoff (g : ContractReview) (t : Tick) : ContractReview :=
  {g with regime.marriage.asOf := t}

private def demanded : ContractReview := {file with demand := .recorded demand}

private def householdFile : ContractReview :=
  {file with
    act := household,
    prior := missing household,
    events := [.spouseDecision .approval (send household "Haushaltsgenehmigung U163" spouses.second purchaser 163)],
    withdrawalReview := none}

private def openGuard (g : Guard) : Bool := !g.established && !g.established false
private def branch (g : ContractReview) (id : String) (wanted := true) : Bool :=
  g.rules.any fun f => f.id == id && f.guard.established wanted

set_option maxRecDepth 22000
set_option maxHeartbeats 19000000

theorem statutory_regime_and_unchanged_ownership_need_their_own_proofs :
    regime.rule.supported ∧
    ({regime with agreement := .effectiveDifferentAgreement "Notarieller Ehevertrag" .yes}.rule).guard.established false ∧
    openGuard ({regime with agreement := .unknown}.rule).guard ∧
    (house.bound regime separateAssetsSource).established ∧ (house.afterWedding regime).established ∧
    ({house with acquired := .known 94}.afterWedding regime).established false ∧
    ({house with weddingAt := 102}.afterWedding regime).established false ∧
    ({house with heldSeparatelyByThisSpouse := .no}.bound regime separateAssetsSource).established false ∧
    (ending.equalizationApplies regime).established ∧
    ({ending with ended := .known 230}.equalizationApplies regime).established false := by decide

theorem whole_commitment_and_separate_fulfillment_have_distinct_permission_scopes :
    (agreement.commitmentRequirement regime).established ∧
    ((allowed agreement).covers agreement wholeCommitmentSource).established ∧
    (original.requiresPermissionToFulfill fulfillment regime).established ∧
    openGuard ((allowed agreement).covers fulfillment wholePerformanceSource) ∧
    ((allowed fulfillment).covers fulfillment wholePerformanceSource).established ∧
    ({original with enteredWithoutRequiredConsent := .no}.requiresPermissionToFulfill fulfillment regime).established false ∧
    ({agreement with subject := .wholeAssets .no}.commitmentRequirement regime).established false := by decide

theorem judicial_replacement_for_whole_assets_and_household_items_has_different_requirements :
    let danger := {court with unreasonablyRefused := .no,prevented := .illness,dangerInDelay := .yes}
    let noDanger := {court with unreasonablyRefused := .no,prevented := .absence,dangerInDelay := .no}
    (court.replacementAvailable agreement regime).established ∧
    (danger.replacementAvailable agreement regime).established ∧
    (noDanger.replacementAvailable agreement regime).established false ∧
    ({court with consistentWithProperManagement := .no}.replacementAvailable agreement regime).established false ∧
    (householdCourt.replacementAvailable household regime).established ∧
    ({householdCourt with prevented := .neither}.replacementAvailable household regime).established false := by decide

theorem unilateral_validity_and_owners_litigation_can_only_be_decided_in_the_specified_scope :
    let unilateral := {agreement with kind := .unilateral,otherParty := ""}
    let householdUnilateral := {household with kind := .unilateral,otherParty := ""}
    (unilateral.unilateralInvalid regime (missing unilateral)).established ∧
    (unilateral.unilateralInvalid regime (allowed unilateral)).established false ∧
    openGuard (unilateral.unilateralInvalid regime .unknown) ∧
    (householdUnilateral.unilateralInvalid regime (missing householdUnilateral)).established ∧
    (judicialClaim.maySue fulfillment regime).established ∧
    (householdJudicialClaim.maySue householdDisposal regime).established ∧
    ({judicialClaim with defendant := "anderer Dritter"}.maySue fulfillment regime).established false ∧
    ({judicialClaim with rightsAriseFromInvalidityOfThisDisposition := .no}.maySue fulfillment regime).established false := by decide

theorem protection_of_household_objects_targets_the_actors_own_object_and_the_specific_act :
    let notHousehold := {householdDisposal with subject := .ownHouseholdGoods "Haushalt Ried" .no .yes}
    (household.commitmentRequirement regime).established ∧
    (householdDisposal.householdDispositionRequirement regime).established ∧
    ({household with subject := .ownHouseholdGoods "Haushalt Ried" .yes .no}.commitmentRequirement regime).established false ∧
    (notHousehold.householdDispositionRequirement regime).established false ∧
    branch householdFile "contract-effective-on-approval-Haushaltsgenehmigung U163" := by decide

theorem withdrawal_depends_on_contemporaneous_knowledge_assertion_and_absence_of_approval :
    branch file "third-party-may-withdraw-before-approval" ∧
    branch {demanded with events := [withdrawal,approvalToThird]} "third-party-withdrawal-before-approval-Widerruf W174" ∧
    branch {demanded with events := [withdrawal,approvalToThird]} "contract-effective-on-approval-Antwort A175" false ∧
    branch {file with withdrawalReview := some reliesOnAssertion} "known-marriage-with-false-consent-assertion-leaves-withdrawal-possible" ∧
    branch {file with withdrawalReview := some {reliesOnAssertion with knewRequiredConsentWasAbsentAtConclusion := .yes}}
      "known-missing-spousal-consent-bars-counterparty-withdrawal" ∧
    branch {file with withdrawalReview := some {reliesOnAssertion with spouseFalselyAssertedTheRequiredConsent := .no}}
      "third-party-may-withdraw-before-approval" false ∧
    branch {file with events := [approvalToSpouse,withdrawal]} "third-party-withdrawal-before-approval-Widerruf W174" false := by decide

theorem earlier_approval_or_refusal_to_spouse_loses_effect_when_the_required_request_is_received :
    let earlier := {demanded with events := [approvalToSpouse]}
    let refused := {demanded with events := [refusalToSpouse]}
    branch (cutoff earlier 148) "contract-effective-on-approval-Antwort A145" ∧
    branch (cutoff earlier 155) "contract-effective-on-approval-Antwort A145" false ∧
    branch (cutoff earlier 155) "earlier-spouse-decision-invalidated-Antwort A145" ∧
    branch (cutoff earlier 155) "contract-awaits-effective-approval" ∧
    branch (cutoff refused 148) "spouse-refusal-makes-contract-ineffective-Ablehnung N146" ∧
    branch (cutoff refused 155) "earlier-spouse-decision-invalidated-Ablehnung N146" ∧
    branch {refused with events := [refusalToSpouse,approvalToThird]} "contract-effective-on-approval-Antwort A175" := by decide

private def earlyDirectApproval : ChangeKind :=
  .spouseDecision .approval (send agreement "Direkte Genehmigung E141" spouses.second purchaser 141)

private def earlyDirectRefusal : ChangeKind :=
  .spouseDecision .refusal (send agreement "Direkte Verweigerung N142" spouses.second purchaser 142)

private def earlyWithdrawal : ChangeKind :=
  .withdrawal (send agreement "Früher Widerruf W143" purchaser spouses.first 143)

theorem a_procurement_demand_presupposes_that_the_contract_still_needs_this_approval :
    let approved := {demanded with events := [earlyDirectApproval]}
    let refused := {demanded with events := [earlyDirectRefusal]}
    let withdrawn := {demanded with events := [earlyWithdrawal]}
    branch approved "contract-effective-on-approval-Direkte Genehmigung E141" ∧
    branch approved "request-changes-addressee-of-approval" false ∧
    branch refused "spouse-refusal-makes-contract-ineffective-Direkte Verweigerung N142" ∧
    branch refused "approval-after-request-subject-to-two-week-limit" false ∧
    branch withdrawn "third-party-withdrawal-before-approval-Früher Widerruf W143" ∧
    branch withdrawn "unanswered-request-deemed-refused" false := by decide

private def sameIdApproval : ChangeKind :=
  .spouseDecision .approval (send agreement demand.notice.id spouses.second purchaser 175)

private def sameIdAnnouncement (act : ProtectedTransaction) : ChangeKind :=
  .announcedCourtOrder ⟨order,send act demand.notice.id spouses.first purchaser 176,order.order,.yes⟩

private def isDisputed (g : ContractReview) (id : String) : Bool :=
  g.rules.any (fun row => row.id == id && openGuard row.guard && row.guard.gaps.any (·.evidence == .disputed))

theorem receipt_identity_is_checked_for_this_contract_and_until_the_review_cutoff :
    let duplicate := {demanded with events := [sameIdApproval]}
    let duplicateOrderNotice := {demanded with events := [sameIdAnnouncement agreement]}
    let foreignSameTime := ChangeKind.spouseDecision .approval
      (send household "Genehmigung zum fremden Vertrag" spouses.second purchaser 175)
    let unrelated := {demanded with events := [sameIdAnnouncement household,foreignSameTime,approvalToThird]}
    let futureRefusal := ChangeKind.spouseDecision .refusal
      (send agreement "Verweigerung zum späteren Zeitpunkt" spouses.second purchaser 175)
    let historical := cutoff {demanded with events := [earlyDirectApproval,approvalToThird,futureRefusal]} 148
    isDisputed duplicate "request-changes-addressee-of-approval" ∧
    isDisputed duplicate ("contract-effective-on-approval-" ++ demand.notice.id) ∧
    isDisputed duplicateOrderNotice ("court-order-timely-announced-" ++ demand.notice.id) ∧
    branch (cutoff duplicate 155) "request-changes-addressee-of-approval" ∧
    branch unrelated "request-changes-addressee-of-approval" ∧
    branch unrelated "contract-effective-on-approval-Antwort A175" ∧
    branch historical "contract-effective-on-approval-Direkte Genehmigung E141" := by decide

theorem approval_after_request_needs_the_right_recipient_and_timing_and_is_separate_from_retroactivity :
    let timely := {demanded with events := [approvalToThird]}
    let recipientWrong := {demanded with events := [.spouseDecision .approval
      (send agreement "Antwort A175 an Ehegatten" spouses.second spouses.first 175)]}
    let late := {demanded with events := [.spouseDecision .approval (send agreement "Antwort A185" spouses.second purchaser 185)]}
    branch timely "contract-effective-on-approval-Antwort A175" ∧
    (timely.rules.any (fun row => row.id == "approval-ordinarily-retroacts-to-conclusion-Antwort A175" &&
      row.eventAt == some 130 && row.supported)) ∧
    branch {timely with approvalHasDifferentEffectUnderOtherRule := .yes}
      "approval-ordinarily-retroacts-to-conclusion-Antwort A175" false ∧
    branch recipientWrong "contract-effective-on-approval-Antwort A175 an Ehegatten" false ∧
    branch late "contract-effective-on-approval-Antwort A185" false ∧
    branch late "unanswered-request-deemed-refused" ∧
    branch {demanded with events := [refusalToThird]} "spouse-refusal-makes-contract-ineffective-Ablehnung N176" := by decide

theorem court_substitution_with_pending_request_requires_exact_timely_notification :
    let timely := {demanded with events := [judicialNotice 176]}
    let late := {demanded with events := [judicialNotice 185]}
    let notAnnounced := {demanded with events := [.courtOrder order]}
    let wrongOrder := {demanded with events := [.announcedCourtOrder ⟨order,
      send agreement "Mitteilung fremder Entscheidung" spouses.first purchaser 176,"Anderer Beschluss",.yes⟩]}
    branch timely "court-order-timely-announced-Beschlussmitteilung M174" ∧
    branch timely "contract-effective-on-approval-Beschlussmitteilung M174" ∧
    branch late "court-order-timely-announced-Beschlussmitteilung M174" false ∧
    branch late "court-order-not-announced-in-time-Beschluss B170" ∧
    branch wrongOrder "court-order-timely-announced-Mitteilung fremder Entscheidung" false ∧
    branch notAnnounced "court-order-not-announced-Beschluss B170" ∧
    branch {file with events := [.courtOrder order]} "contract-effective-on-approval-Beschluss B170" ∧
    branch notAnnounced "contract-ineffective-after-deemed-refusal" := by decide

theorem unknown_calendar_or_event_order_cannot_imply_final_refusal :
    let lacking := {demanded with demand := .recorded {demand with deadlineEstablishedForThisReceipt := .unknown}}
    let sameMoment := {demanded with events := [.spouseDecision .approval (send agreement "Antwort A150" spouses.second spouses.first 150)]}
    openGuard (lacking.deemedRefused lacking.replay) ∧
    openGuard sameMoment.initial ∧
    openGuard ({demanded with relevantHistoryComplete := .no}.deemedRefused []) ∧
    (demanded.deemedRefused demanded.replay).established := by decide

private def demo (id description : String) (rows : List (Branch String)) : PackageCase :=
  ⟨"MP-" ++ id,description,rows,some community.asOf,[],[]⟩

def cases : List PackageCase := [
  demo "STATUTORY-REGIME-SEPARATE-PROPERTY" "Ein abweichender wirksamer Ehevertrag ist ausgeschlossen. Der konkret bezeichnete Vermögensgegenstand wurde nach der Eheschließung erworben."
    (regime.rule :: house.rules regime),
  demo "ALTERNATIVE-MATRIMONIAL-AGREEMENT" "Ein wirksamer abweichender Ehevertrag betrifft denselben Zeitraum."
    [{regime with agreement := .effectiveDifferentAgreement "Notarieller Ehevertrag" .yes}.rule],
  demo "ACCRUED-GAINS-ON-TERMINATION" "Die bei der früheren Begutachtung bestehende Zugewinngemeinschaft ist am späteren Prüfzeitpunkt rechtswirksam beendet."
    [ending.rule regime],
  demo "WHOLE-ESTATE-COMMITMENT" "Der Ehegatte verpflichtet sich über sein ganzes Vermögen. Die rechtlich erforderliche Einwilligung liegt für dieses Geschäft vor."
    (agreement.requirementRules regime (allowed agreement)),
  demo "WHOLE-ESTATE-FULFILLMENT-SEPARATE" "Die ursprüngliche Pflicht wurde ohne erforderliche Zustimmung eingegangen. Der zur Erfüllung vorgenommene Schritt hat einen eigenständigen Einwilligungsbefund."
    (original.rules fulfillment regime (allowed fulfillment) ++ original.rules fulfillment regime (allowed agreement)),
  demo "COURT-REPLACEMENT-WHOLE-ASSETS" "Die Vermögensverfügung entspricht ordnungsmäßiger Verwaltung und Zustimmung wurde unbegründet verweigert."
    [court.rule agreement regime,
     {court with consistentWithProperManagement := .no}.rule agreement regime],
  demo "COURT-ABSENCE-PROPERTY-VS-HOUSEHOLD" "Der andere Ehegatte ist abwesend. Gefahr im Aufschub ist widerlegt. Die gerichtlichen Vorschriften unterscheiden Regelungsgegenstände."
    [{court with unreasonablyRefused := .no,prevented := .absence,dangerInDelay := .no}.rule agreement regime,
     householdCourt.rule household regime],
  demo "HOUSEHOLD-PROPERTY-REQUIRES-CONSENT" "Der handelnde Ehegatte besitzt einen ehelichen Haushaltsgegenstand. Verpflichtung und Verfügung werden als getrennte Geschäfte beurteilt."
    (household.requirementRules regime (allowed household) ++
      householdDisposal.requirementRules regime (missing householdDisposal)),
  let unilateral := {agreement with kind := .unilateral,otherParty := ""}
  let householdUnilateral := {household with kind := .unilateral,otherParty := ""}
  demo "UNILATERAL-ACT-MISSING-CONSENT" "Zwei einseitige Rechtsgeschäfte ohne erforderliche Einwilligung betreffen das ganze Vermögen und einen Gegenstand des Haushalts."
    [unilateral.unilateralRule regime (missing unilateral),householdUnilateral.unilateralRule regime (missing householdUnilateral)],
  demo "LITIGATION-FOR-INVALID-DISPOSITION" "Der andere Ehegatte macht gerade die aus der Unwirksamkeit der Verfügung folgenden Rechte gegen den Dritten geltend."
    [judicialClaim.rule fulfillment regime,householdJudicialClaim.rule householdDisposal regime],
  demo "THIRD-PARTY-PENDING-CONTRACT" "Der Vertrag wurde ohne erforderliche Einwilligung geschlossen. Weitere Entscheidungen fehlen nachweislich. Der Dritte kannte die Ehe nicht."
    file.rules,
  demo "THIRD-PARTY-WITHDRAWAL-PREVAILS-OVER-LATER-APPROVAL" "Der Dritte widerruft wirksam vor dem späteren Genehmigungsversuch."
    {demanded with events := [withdrawal,approvalToThird]}.rules,
  demo "FALSE-ASSERTION-DESPITE-KNOWN-MARRIAGE" "Die Ehe ist dem Dritten bekannt. Die behauptete Zustimmung täuscht ihn. Die fehlende Einwilligung kennt er nicht."
    {file with withdrawalReview := some reliesOnAssertion}.rules,
  demo "KNOWN-ABSENCE-PREVENTS-WITHDRAWAL" "Ehe und fehlende Einwilligung sind dem Dritten bei Abschluss bekannt."
    {file with withdrawalReview := some {reliesOnAssertion with knewRequiredConsentWasAbsentAtConclusion := .yes}}.rules,
  demo "REQUEST-INVALIDATES-EARLIER-SPOUSE-APPROVAL" "Eine frühere Entscheidung gegenüber dem Ehegatten wird durch eine wirksame spätere Aufforderung des Dritten hinfällig."
    (cutoff {demanded with events := [approvalToSpouse]} 155).rules,
  demo "DIRECT-APPROVAL-BEFORE-REQUEST" "Die Genehmigung wurde bereits vor der Aufforderung wirksam gegenüber dem Dritten erklärt."
    {demanded with events := [earlyDirectApproval]}.rules,
  demo "DIRECT-REFUSAL-BEFORE-REQUEST" "Die Genehmigung wurde bereits vor der Aufforderung wirksam gegenüber dem Dritten verweigert."
    {demanded with events := [earlyDirectRefusal]}.rules,
  demo "WITHDRAWAL-BEFORE-REQUEST" "Der wirksame Widerruf liegt bereits vor dem Zugang der späteren Aufforderung. Die Bindung aus dem Vertrag ist zu diesem Zeitpunkt aufgehoben."
    {demanded with events := [earlyWithdrawal]}.rules,
  demo "CONFLICTING-RECEIPT-IDENTITY" "Aufforderung und Genehmigung erscheinen mit derselben Belegkennung bei unterschiedlichen Absendern, Empfängern und Zugangszeiten."
    {demanded with events := [sameIdApproval]}.rules,
  demo "COURT-ANNOUNCEMENT-RECEIPT-IDENTITY" "Der Beschluss ist eigenständig bezeichnet. Aufforderung und Mitteilung werden jedoch mit derselben Zugangskennung geführt."
    {demanded with events := [sameIdAnnouncement agreement]}.rules,
  demo "TIMELY-APPROVAL-TO-THIRD" "Innerhalb der Frist erklärt der Ehegatte die Genehmigung dem Dritten gegenüber."
    {demanded with events := [approvalToThird]}.rules,
  demo "REFUSAL-TO-THIRD" "Der andere Ehegatte verweigert die Genehmigung wirksam gegenüber dem Dritten."
    {demanded with events := [refusalToThird]}.rules,
  demo "SILENCE-AFTER-DEADLINE" "Die rechtlich belegte Zweiwochenfrist nach Zugang der Aufforderung ist abgelaufen. Eine Genehmigung ist nach geschlossener Akte ausgeblieben."
    demanded.rules,
  demo "FRISTBEFUND-OFFEN" "Der Empfang der Aufforderung ist rechtlich festgestellt. Die kalendarische Frist ist offen."
    {demanded with demand := .recorded {demand with deadlineEstablishedForThisReceipt := .unknown}}.rules,
  demo "COURT-TIMELY-ANNOUNCED" "Der Ersetzungsbeschluss wird dem Dritten durch den vertragsschließenden Ehegatten rechtzeitig mitgeteilt."
    {demanded with events := [judicialNotice 176]}.rules,
  demo "COURT-LATE-OR-NOT-ANNOUNCED" "Die Mitteilung des Ersetzungsbeschlusses war entweder verspätet oder blieb aus."
    ({demanded with events := [judicialNotice 185]}.rules ++ {demanded with events := [.courtOrder order]}.rules),
  demo "HOUSEHOLD-APPROVAL-BY-CORRESPONDING-CONTRACT-RULES" "Der andere Ehegatte genehmigt den Vertrag über den eigenen Haushaltsgegenstand im entsprechenden Regelungsweg."
    householdFile.rules]

def package : Package :=
  ⟨"marital-property-administration","Zugewinngemeinschaft, Vermögensverwaltung und Zustimmung (§§ 1363–1369 BGB)",cases⟩

end GermanLegalLean.BGB.MaritalPropertyCases
