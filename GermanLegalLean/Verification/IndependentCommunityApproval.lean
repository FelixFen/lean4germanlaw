import GermanLegalLean.Statutes.BGB.CommunitySoleApproval

namespace GermanLegalLean.BGB.IndependentCommunityApproval

open FamilySupport MarriageContracts MarriageContractCare MarriageContractEffects
open CommunityAssetHoldings CommunityAssetAdministration CommunitySoleManagement CommunitySoleApproval
open MaritalPropertyApproval (Notice Demand)
open MarriageImpediments (Key)

set_option maxRecDepth 26000
set_option maxHeartbeats 30000000

private def couple : Key := ⟨"Ehe A51", "Amina Kruse", "Jens Schmidt"⟩
private def contract (id : String) (signed : Tick) : MarriageContracts.Contract :=
  ⟨couple, id, .known signed, 750, .existing ⟨couple, signed, 750, .yes, .yes, .no⟩, .yes, .yes⟩
private def attendance (side : String) (date : Tick) : Appearance := ⟨side, side, "Termin A33", .known date, .yes⟩
private def declaration (side : String) : SpouseParticipation :=
  ⟨side,side,.personally,⟨some 45,.no,.no,.no,.no,.no⟩,.noneApplicable .yes⟩
private def agreement (id : String) (start : Tick) (change : MarriageContracts.Change := .chooseCommunity) : OperativeAgreement :=
  ⟨contract id start, ⟨id,"Vollständig erfasste ehevertragliche Abrede",.yes,[change],.yes⟩,
    .jointNotarial ⟨id,"Termin A33","Notarin Sander","Urkunde zum Vertrag " ++ id,
      attendance couple.first start,attendance couple.second start,.yes⟩,
    declaration couple.first,declaration couple.second,.noRestrictiveReferrals .yes,.known start,.yes,.yes,.yes⟩
private def firstAgreement := agreement "Erste Gütergemeinschaft" 165
private def firstCommunity : Community := ⟨firstAgreement, 260, .yes⟩
private def generalReview : Community := {firstCommunity with reviewedAt := 660}
private def item : Classification := ⟨generalReview,
  ⟨couple,firstAgreement.contract.id,"Acker F32",couple.first,"Eigentum des Gesamtguts am Acker",.initial .yes,.yes,.yes,.yes⟩,
  [],.yes⟩
private def manager : SoleManagement :=
  ⟨generalReview,.sole couple.first "Verwaltungsklausel Q7" .yes,couple.first,couple.second⟩
private def outsider := "Hilde Roth"
private def deal : Transaction :=
  ⟨manager,"Kauf des Ackers", "Reihe K91", item.asset.id,.undertaking,.no,.land item .yes,.excludesGiftFromPool .yes,.yes⟩
private def knowledge : ThirdKnowledge := ⟨deal.id,outsider,generalReview.reviewedAt,.no,.no,.no⟩
private def review : ContractReview :=
  ⟨deal,outsider,749,.yes,.expresslyMissing .yes,.noneTraced .yes,some knowledge,[],.yes⟩
private def notice (id sender recipient : String) (given received : Tick) : Notice :=
  ⟨deal.id,id,sender,recipient,⟨given,received,.yes,.yes⟩,.yes⟩
private def demand : Demand := ⟨notice "Aufforderung T4" outsider couple.first 665 672,.yes,some 711,.yes⟩
private def order : SubstituteOrder :=
  ⟨couple,deal.id,"Familiengericht A45","Beschluss D18",.known 690,.yes,.yes⟩
private def messageAboutOrder (made received : Tick) (correct sameTick : Evidence) : CommunitySoleApproval.Change :=
  .reportedSubstitution order (notice "Mitteilung des Beschlusses D18" couple.first outsider made received) correct sameTick
private def withOrder (made received : Tick) (correct : Evidence := .yes) (sameTick : Evidence := .unknown) : ContractReview :=
 {review with
  file := [.courtSubstitution order,messageAboutOrder made received correct sameTick]
  demand := .recorded demand}
private def supported (rs : List (Branch String)) (id : String) : Bool := rs.any (fun r => r.id == id && r.supported)
private def openGuard (g : Guard) : Bool := !g.established && !g.established false
private def internalChoice := Change.spousesDeclaration .approval (notice "Innere Genehmigung W17" couple.second couple.first 664 667)
private def externalChoice := Change.spousesDeclaration .approval (notice "Genehmigung Y7 an Dritten" couple.second outsider 685 690)
private def refusal := Change.spousesDeclaration .refusal (notice "Ausdrückliche Ablehnung" couple.second outsider 686 690)
private def withdraw := Change.thirdWithdrawal (notice "Widerruf durch Dritten" outsider couple.first 668 670)
private def noticeDemand : ContractReview := {review with demand := .recorded demand,file := [internalChoice]}
private def disposed : Transaction := {deal with
  id := "Übereignung des Ackers"
  stage := .disposition}
private def unilateral : UnilateralReview := ⟨disposed,.expresslyMissing .yes,.yes⟩
private def judicialAssertion : JudicialAssertion := ⟨disposed,item,couple.second,outsider,
  "Klage aus dem konkret bezeichneten Gesamtgutsrecht",749,.expresslyMissing .yes,.yes,.yes,.yes⟩

/-- Der Zeitpunkt einer Mitteilung ist ein Befund; Wirksamkeit außerhalb des Zustimmungserfordernisses bleibt gesondert. -/
theorem recipient_specific_procurement_request_invalidates_only_the_earlier_internal_approval :
    supported {review with file := [internalChoice]}.rules "gesamtgutsvertrag-genehmigung-wirksam" ∧
    supported {noticeDemand with assessment := 680}.rules "aufforderung-macht-entscheidung-gegenueber-verwalter-unwirksam" ∧
    {noticeDemand with assessment := 680}.pending.established ∧
    supported {noticeDemand with file := [internalChoice,externalChoice]}.rules "gesamtgutsvertrag-genehmigung-wirksam" ∧
    {noticeDemand with file := [internalChoice,externalChoice]}.deemedRefused.established false := by decide

theorem absence_expressed_refusal_and_passing_a_known_deadline_have_distinct_proofs :
    review.pending.established ∧ openGuard {review with priorPermission := .unknown}.pending ∧
    supported {review with file := [refusal]}.rules "gesamtgutsvertrag-wegen-verweigerung-unwirksam" ∧
    {noticeDemand with assessment := 711}.deemedRefused.established ∧
    {noticeDemand with assessment := 710}.deemedRefused.established false ∧
    openGuard {noticeDemand with demand := .recorded {demand with deadlineEstablishedForThisReceipt := .unknown}}.deemedRefused := by decide

theorem a_later_procurement_request_does_not_rehabilitate_a_withdrawal_attempt_made_during_prior_approval :
    supported {review with file := [withdraw]}.rules "dritter-hat-gesamtgutsvertrag-widerrufen" ∧
    !supported {noticeDemand with file := [internalChoice,withdraw]}.rules "dritter-hat-gesamtgutsvertrag-widerrufen" ∧
    {noticeDemand with file := [internalChoice,withdraw],assessment := 700}.pending.established := by decide

theorem withdrawal_knowledge_concerns_the_property_regime_and_this_counterparty_at_formation :
    review.knowledgeGuard.established ∧
    openGuard {review with knowledge := some {knowledge with atConclusion := 673}}.knowledgeGuard ∧
    {review with knowledge := some {knowledge with knewOperativeCommunity := .yes}}.knowledgeGuard.established false ∧
    {review with knowledge := some {knowledge with
      knewOperativeCommunity := .yes
      managerFalselyClaimedOtherSpousesConsent := .yes
    }}.knowledgeGuard.established ∧
    {review with knowledge := some {knowledge with
      knewOperativeCommunity := .yes
      managerFalselyClaimedOtherSpousesConsent := .yes
      knewRequiredConsentAbsent := .yes
    }}.knowledgeGuard.established false := by decide

theorem judicial_enforcement_without_manager_participation_presupposes_a_disposition_of_a_pool_right :
    unilateral.invalid.established ∧ judicialAssertion.allowed.established ∧
    supported judicialAssertion.rules "verwalter-muss-am-gesamtgutsstreit-nicht-mitwirken" ∧
    {judicialAssertion with claimant := couple.first}.allowed.established false ∧
    openGuard {judicialAssertion with transaction := deal}.allowed ∧
    openGuard {judicialAssertion with noLaterApprovalThroughAssessment := .unknown}.allowed := by decide

#print axioms recipient_specific_procurement_request_invalidates_only_the_earlier_internal_approval
#print axioms absence_expressed_refusal_and_passing_a_known_deadline_have_distinct_proofs
#print axioms a_later_procurement_request_does_not_rehabilitate_a_withdrawal_attempt_made_during_prior_approval
#print axioms withdrawal_knowledge_concerns_the_property_regime_and_this_counterparty_at_formation
#print axioms judicial_enforcement_without_manager_participation_presupposes_a_disposition_of_a_pool_right

theorem court_order_must_exist_at_announcement_and_the_notice_must_arrive_by_the_deadline :
    supported (withOrder 692 699).rules "gerichtliche-ersetzung-dem-dritten-rechtzeitig-mitgeteilt" ∧
    !supported (withOrder 683 699).rules "gerichtliche-ersetzung-dem-dritten-rechtzeitig-mitgeteilt" ∧
    openGuard (withOrder 683 699).deemedRefused ∧
    (withOrder 683 699 .no).deemedRefused.established ∧
    openGuard (withOrder 690 699).deemedRefused ∧
    supported (withOrder 690 699 .yes .yes).rules "gerichtliche-ersetzung-dem-dritten-rechtzeitig-mitgeteilt" ∧
    (withOrder 692 711).deemedRefused.established := by decide

#print axioms court_order_must_exist_at_announcement_and_the_notice_must_arrive_by_the_deadline

end GermanLegalLean.BGB.IndependentCommunityApproval
