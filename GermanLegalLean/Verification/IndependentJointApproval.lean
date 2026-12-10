import GermanLegalLean.Statutes.BGB.CommunityJointApproval

namespace GermanLegalLean.BGB.IndependentJointApproval

open FamilySupport MarriageContracts MarriageContractCare MarriageContractEffects
open CommunityAssetHoldings CommunityJointManagement CommunityJointApproval
open MarriageImpediments (Key)
open MaritalPropertyApproval (Notice Demand)
open CommunitySoleApproval (ThirdKnowledge SubstituteOrder)

private abbrev Change := CommunitySoleApproval.Change

set_option maxRecDepth 30000
set_option maxHeartbeats 50000000

private def spouses : Key := ⟨"Ehe R837", "Mirja Schulte", "Erik Otto"⟩
private def contract : MarriageContracts.Contract :=
  ⟨spouses,"Ehevertrag A4",.known 44,770,.existing ⟨spouses,44,770,.yes,.yes,.no⟩,.yes,.yes⟩
private def consent (who : String) : SpouseParticipation :=
  ⟨who,who,.personally,⟨some 39,.no,.no,.no,.no,.no⟩,.noneApplicable .yes⟩
private def present (who : String) : Appearance := ⟨who,who,"Termin am Rathaus",.known 44,.yes⟩
private def agreement : OperativeAgreement :=
  ⟨contract,⟨contract.id,"Vereinbarung über eine Gütergemeinschaft",.yes,[.chooseCommunity],.yes⟩,
    .jointNotarial ⟨contract.id,"Termin am Rathaus","Notarin S","Urkunde 00-98",present spouses.first,present spouses.second,.yes⟩,
    consent spouses.first,consent spouses.second,.noRestrictiveReferrals .yes,.known 45,.yes,.yes,.yes⟩
private def joint (t : Tick) : JointManagement :=
  ⟨⟨agreement,t,.yes⟩,.joint "Ehevertrag Ziff. 4" .yes⟩
private def land : Classification := ⟨(joint 160).community,
  ⟨spouses,contract.id,"Kieselfeld 15",spouses.first,"Eigentum am Wiesengrundstück",.initial .yes,.yes,.yes,.yes⟩,
  [],.yes⟩
private def subject := "Übereignung des Wiesengrundstücks"
private def sale := "Kaufversprechen vom Vortag"
private def counterparty := "Anna Schuster"
private def disposition : CommunityJointApproval.Disposition := ⟨joint 160,subject,land,spouses.first,spouses.second,.known 160,
  .reviewed subject spouses.second 160 .no,.yes,.yes⟩
private def knowledge : ThirdKnowledge := ⟨subject,counterparty,160,.no,.no,.no⟩
private def transaction : DispositionContract := ⟨disposition,counterparty,220,.yes,.noneTraced .yes,some knowledge,[],.yes,none,none⟩
private def notice (n sender recipient : String) (made received : Tick) : Notice :=
  ⟨subject,n,sender,recipient,⟨made,received,.yes,.yes⟩,.yes⟩
private def demand : Demand :=
  ⟨notice "Beschaffungsaufforderung 8" counterparty spouses.first 180 184,.yes,some 215,.yes⟩
private def internalApproval (made received : Tick) : Change :=
  .spousesDeclaration .approval (notice "Einverständnis zum alten Empfänger" spouses.second spouses.first made received)
private def directApproval (made received : Tick) : Change :=
  .spousesDeclaration .approval (notice "Genehmigung gegenüber Dritter" spouses.second counterparty made received)
private def refusal : Change :=
  .spousesDeclaration .refusal (notice "Erklärung der Verweigerung" spouses.second counterparty 196 198)
private def withdrawal : Change :=
  .thirdWithdrawal (notice "Widerruf im Kaufvorgang" counterparty spouses.second 180 191)
private def petition (requestedAt adjudicatedAt : Tick) (court : String) : JointCourtPetition :=
  ⟨joint adjudicatedAt,.poolTransaction .yes,subject,spouses.first,spouses.second,court,
    "Einziger Ersetzungsantrag im Sachverhalt",.known requestedAt,.whileJointlyManaged (joint requestedAt),.yes,.yes,.yes,.yes⟩
private def tribunal := "Familiengericht A"
private def order : SubstituteOrder := ⟨spouses,subject,tribunal,"Beschluss 10 C 85",.known 200,.yes,.yes⟩
private def announcement (announced : SubstituteOrder) (made received : Tick) (exact : Evidence := .yes) : Change :=
  .reportedSubstitution announced (notice "Mitteilung vom Beschluss" spouses.first counterparty made received) exact .unknown
private def withCourt (application : JointCourtPetition) (decision : SubstituteOrder) (sent received : Tick) : DispositionContract :=
  { transaction with
    demand := .recorded demand
    courtApplication := some application
    file := [.courtSubstitution decision,announcement decision sent received] }

private def ruleHas (r : DispositionContract) (name : String) : Bool := r.rules.any (fun x => x.id == name && x.supported)
private def openGuard (g : Guard) : Bool := !g.established && !g.established false
private def approvalRule := "gesamtgutsvertrag-genehmigung-wirksam"
private def refusalRule := "gesamtgutsvertrag-wegen-verweigerung-unwirksam"
private def changedRule := "aufforderung-macht-entscheidung-gegenueber-vertragsschliessendem-ehegatten-unwirksam"
private def revokedRule := "dritter-hat-gesamtgutsvertrag-widerrufen"
private def courtRule := "gerichtliche-ersetzung-dem-dritten-rechtzeitig-mitgeteilt"

/-- Die behauptete Erfüllung eines privaten Kaufversprechens bleibt vom Verfügungsgeschäft getrennt. -/
theorem scope_is_the_disposition_of_this_pool_at_the_act :
    transaction.procedure.pending.established ∧
    ({transaction with disposition.actActuallyDisposesOfPoolAsset := .no}.procedure.pending).established false ∧
    ({transaction with disposition.consentRequiredAfterExaminingApplicableExceptions := .no}.procedure.pending).established false ∧
    openGuard ({transaction with disposition.occurred := .known 151}.procedure.pending) ∧
    openGuard ({transaction with disposition.prior := .reviewed sale spouses.second 160 .yes}.procedure.pending) := by decide

theorem procurement_changes_only_the_operative_recipient_and_earlier_internal_approval :
    ruleHas {transaction with file := [internalApproval 168 173]} approvalRule ∧
    ruleHas {transaction with demand := .recorded demand, assessment := 186, file := [internalApproval 168 173]} changedRule ∧
    !ruleHas {transaction with demand := .recorded demand, assessment := 190, file := [internalApproval 168 188]} approvalRule ∧
    ruleHas {transaction with demand := .recorded demand, file := [internalApproval 168 173, directApproval 200 214]} approvalRule ∧
    ({transaction with demand := .recorded demand, file := [directApproval 200 215]}.procedure.deemedRefused).established := by decide

theorem separate_refusal_preserved_and_incomplete_history_not_fiction_of_refusal :
    ruleHas {transaction with demand := .recorded demand, file := [refusal]} refusalRule ∧
    ({transaction with demand := .recorded demand}.procedure.deemedRefused).established ∧
    openGuard ({transaction with demand := .recorded demand, allLegallyRelevantEventsKnown := .no}.procedure.deemedRefused) ∧
    openGuard ({transaction with demand := .recorded {demand with deadlineEstablishedForThisReceipt := .unknown}}.procedure.deemedRefused) := by decide

theorem distinct_knowledge_and_parties_under_1453_second_paragraph :
    ruleHas {transaction with file := [withdrawal]} revokedRule ∧
    !ruleHas {transaction with knowledge := some {knowledge with knewOperativeCommunity := .yes},file := [withdrawal]} revokedRule ∧
    ruleHas {transaction with knowledge := some {knowledge with knewOperativeCommunity := .yes, managerFalselyClaimedOtherSpousesConsent := .yes},file := [withdrawal]} revokedRule ∧
    !ruleHas {transaction with knowledge := some {knowledge with knewOperativeCommunity := .yes, managerFalselyClaimedOtherSpousesConsent := .yes,knewRequiredConsentAbsent := .yes},file := [withdrawal]} revokedRule := by decide

/-- Eine fremde Kenntnisakte kann die Befugnis der tatsächlich beteiligten Gegenpartei weder belegen noch widerlegen. -/
theorem unrelated_knowledge_leaves_withdrawal_open :
    openGuard ({transaction with knowledge := some {knowledge with otherParty := "Anderer Dritter",knewOperativeCommunity := .yes}}.procedure.knowledgeGuard) ∧
    openGuard ({transaction with knowledge := some {knowledge with atConclusion := 199,knewOperativeCommunity := .yes}}.procedure.knowledgeGuard) ∧
    openGuard ({transaction with knowledge := none}.procedure.knowledgeGuard) := by decide

theorem one_party_act_requires_concrete_absent_permission :
    (UnilateralDisposition.mk disposition .yes).invalid.established ∧
    (UnilateralDisposition.mk disposition .no).invalid.established false ∧
    (UnilateralDisposition.mk {disposition with prior := .reviewed subject spouses.second 160 .yes} .yes).invalid.established false ∧
    openGuard (UnilateralDisposition.mk {disposition with prior := .unknown} .yes).invalid := by decide

theorem linked_order_and_proven_timely_notice_are_separate :
    ruleHas (withCourt (petition 190 198 tribunal) order 204 214) courtRule ∧
    !ruleHas (withCourt (petition 190 198 tribunal) order 204 215) courtRule ∧
    !ruleHas (withCourt (petition 190 198 tribunal) order 199 214) courtRule ∧
    !ruleHas (withCourt (petition 190 198 tribunal) {order with contract := sale} 204 214) courtRule := by decide

theorem later_sole_petition_does_not_support_an_earlier_order :
    !ruleHas (withCourt (petition 205 207 tribunal) order 209 211) courtRule ∧
    (withCourt (petition 205 207 tribunal) order 209 211).procedure.deemedRefused.established := by decide

private def tribunalB := "Familiengericht B"
private def atCourtB := petition 190 198 tribunalB
private def transferToA : CourtTransfer :=
  ⟨atCourtB.petition,order.order,tribunalB,tribunal,.known 194,.yes⟩
private def withTransfer (entry : Option CourtTransfer) : DispositionContract :=
  {withCourt atCourtB order 209 211 with courtTransfer := entry}

theorem proceeding_before_another_tribunal_needs_the_specific_transfer :
    !ruleHas (withTransfer none) courtRule ∧
    openGuard (withTransfer none).procedure.deemedRefused ∧
    ruleHas (withTransfer (some transferToA)) courtRule ∧
    !ruleHas (withTransfer (some {transferToA with order := "Entscheidung eines anderen Verfahrens"})) courtRule ∧
    !ruleHas (withTransfer (some {transferToA with effective := .known 207})) courtRule := by decide

#print axioms scope_is_the_disposition_of_this_pool_at_the_act
#print axioms procurement_changes_only_the_operative_recipient_and_earlier_internal_approval
#print axioms separate_refusal_preserved_and_incomplete_history_not_fiction_of_refusal
#print axioms distinct_knowledge_and_parties_under_1453_second_paragraph
#print axioms unrelated_knowledge_leaves_withdrawal_open
#print axioms one_party_act_requires_concrete_absent_permission
#print axioms linked_order_and_proven_timely_notice_are_separate
#print axioms later_sole_petition_does_not_support_an_earlier_order
#print axioms proceeding_before_another_tribunal_needs_the_specific_transfer

end GermanLegalLean.BGB.IndependentJointApproval
