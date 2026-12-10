import GermanLegalLean.Statutes.BGB.MaritalPropertyApproval
import GermanLegalLean.Statutes.BGB.Deadlines
import GermanLegalLean.Statutes.BGB.AvoidanceGrounds
import GermanLegalLean.Statutes.BGB.ForeignMinorMarriages

open GermanLegalLean GermanLegalLean.BGB
open FamilySupport (Couple)
open MarriageImpediments (Key)
open MaritalPropertyAdministration MaritalPropertyApproval
open Std.Time

namespace GermanLegalLean.Independent.MaritalPropertyAdministration

private def date (month : Month.Ordinal) (d : Day.Ordinal) (seconds : Fin 86400 := 0) : AvoidanceGrounds.Moment :=
  ⟨PlainDate.ofYearMonthDayClip 2035 month d,seconds⟩
private def ticks (m : AvoidanceGrounds.Moment) : Tick := m.tick?.getD 0
private def feb (d : Day.Ordinal) (seconds : Fin 86400 := 0) : Tick := ticks (date 2 d seconds)
private def marriage : Key := ⟨"Ehe R46","Aylin Berg","Hannes Mora"⟩
private def buyer := "Svenja Imhoff"
private def wedding := ticks ⟨PlainDate.ofYearMonthDayClip 2030 6 23,0⟩
private def relation : Couple := ⟨marriage,feb 4 36000,ticks (date 3 5),.yes,.yes,.no⟩
private def regime : Regime := ⟨relation,wedding,relation.atTime,.noEffectiveDifferentAgreement .yes⟩
private def act : ProtectedTransaction :=
  ⟨marriage,"Verpflichtungsvertrag H72",marriage.first,marriage.second,buyer,"Bewerteter Gesamtbestand E31",
    relation.atTime,.undertake,.wholeAssets .yes,.yes⟩
private def wholeDisposition : ProtectedTransaction :=
  {act with kind := .disposeForExistingObligation, id := "Übereignung H88"}
private def household : ProtectedTransaction :=
  {act with
    id := "Wohnungsinventarvertrag U77"
    asset := "Esstisch E8"
    subject := .ownHouseholdGoods "Ehewohnung Rosengasse" .yes .yes}
private def actualHouseholdDisposition := {household with id := "Übereignung Esstisch H61", kind := .disposition}
private def missing (f : ProtectedTransaction) : PriorPermission := .reviewed f.id f.protectedSpouse f.atTime .no
private def given (f : ProtectedTransaction) : PriorPermission := .reviewed f.id f.protectedSpouse f.atTime .yes
private def undecided (g : Guard) : Bool := !(g.established || g.established false)

private def recv (f : ProtectedTransaction) (name sender recipient : String) (t : Tick) : Notice :=
  ⟨f.id,name,sender,recipient,Stamp.known t,.yes⟩
private def procure : Demand :=
  ⟨recv act "Beschaffungsaufforderung B24" buyer marriage.first (feb 12 33900), .yes, some (feb 27), .yes⟩
private def review : ContractReview :=
  ⟨act,regime,.commitment,.yes,missing act,.noneTraced .yes,
    some ⟨marriage,act.id,buyer,act.atTime,.no,.no,.no⟩,[],.yes,.no⟩
private def demanded := {review with demand := .recorded procure}
private def atSnapshot (g : ContractReview) (t : Tick) : ContractReview := {g with regime.marriage.asOf := t}
private def branch (g : ContractReview) (name : String) (positive : Bool := true) : Bool :=
  g.rules.any (fun b => b.id == name && b.guard.established positive)
private def openBranch (g : ContractReview) (name : String) : Bool :=
  g.rules.any (fun b => b.id == name && undecided b.guard)
private def earlyApproval : ChangeKind :=
  .spouseDecision .approval (recv act "Direkte Genehmigung A23" marriage.second buyer (feb 7 35000))
private def earlyRefusal : ChangeKind :=
  .spouseDecision .refusal (recv act "Direkte Ablehnung A24" marriage.second buyer (feb 8 35000))
private def earlyWithdrawal : ChangeKind :=
  .withdrawal (recv act "Widerruf W58" buyer marriage.first (feb 9 35000))

set_option maxHeartbeats 35000000
set_option maxRecDepth 23000

theorem prior_definitive_decisions_and_withdrawal_leave_no_procurement_window :
    let approved := {demanded with events := [earlyApproval]}
    let refused := {demanded with events := [earlyRefusal]}
    let withdrawn := {demanded with events := [earlyWithdrawal]}
    branch approved "contract-effective-on-approval-Direkte Genehmigung A23" ∧
    branch approved "request-changes-addressee-of-approval" false ∧
    branch refused "spouse-refusal-makes-contract-ineffective-Direkte Ablehnung A24" ∧
    branch refused "approval-after-request-subject-to-two-week-limit" false ∧
    branch withdrawn "third-party-withdrawal-before-approval-Widerruf W58" ∧
    branch withdrawn "approval-after-request-subject-to-two-week-limit" false := by decide

theorem conflicting_identifier_does_not_establish_oppositely_addressed_events :
    let duplicated := recv act procure.notice.id marriage.second buyer (feb 15 40000)
    let g := {demanded with events := [.spouseDecision .approval duplicated]}
    openBranch g "request-changes-addressee-of-approval" ∧
    openBranch g ("contract-effective-on-approval-" ++ procure.notice.id) := by decide

theorem default_regime_own_property_and_end_are_distinct_findings :
    let item : SpousesAsset := ⟨marriage, "Später erworbene Wohnung W76", marriage.first, .known (feb 1), wedding, .yes⟩
    let ending : EndOfRegime := ⟨marriage, "Beendigungsakte D27", .known (ticks (date 3 2)), .yes⟩
    regime.rule.supported ∧
    undecided ({regime with agreement := .unknown}.rule).guard ∧
    ({regime with agreement := .effectiveDifferentAgreement "Notarieller Ehevertrag A4" .yes}.rule).guard.established false ∧
    ({regime with marriage.pinnedProvisionApplies := .no}.rule).guard.established false ∧
    (item.afterWedding regime).established ∧
    ({item with holder := buyer}.bound regime separateAssetsSource).established false ∧
    (ending.equalizationApplies regime).established ∧
    ({ending with ended := .known (ticks (date 3 6))}.equalizationApplies regime).established false := by decide

theorem whole_assets_fulfilment_and_household_disposal_keep_individual_permission_scope :
    let prior : LinkedCommitment := ⟨marriage,"Früherer Verpflichtungsvertrag A21",wholeDisposition.id,
      wholeDisposition.asset,buyer,feb 2,.yes,.yes⟩
    (act.commitmentRequirement regime).established ∧
    (prior.requiresPermissionToFulfill wholeDisposition regime).established ∧
    ({prior with party := "Andere Erwerberin"}.requiresPermissionToFulfill wholeDisposition regime).established false ∧
    undecided ((given act).covers wholeDisposition wholePerformanceSource) ∧
    ((given wholeDisposition).covers wholeDisposition wholePerformanceSource).established ∧
    (actualHouseholdDisposition.householdDispositionRequirement regime).established ∧
    ({actualHouseholdDisposition with subject := .ownHouseholdGoods "Ehewohnung Rosengasse" .yes .no}.householdDispositionRequirement
      regime).established false ∧
    ({act with scopeLegallyApplicableWithAnyTransitionalRules := .no}.commitmentRequirement regime).established false := by decide

private def toSpouse : ChangeKind :=
  .spouseDecision .approval (recv act "Genehmigung an Ehegatten E61" marriage.second marriage.first (feb 8 29000))
private def onLastDay : ChangeKind :=
  .spouseDecision .approval (recv act "Genehmigung am letzten Tag L23" marriage.second buyer (feb 26 86399))
private def atBoundary : ChangeKind :=
  .spouseDecision .approval (recv act "Genehmigung nach Frist L24" marriage.second buyer (feb 27))

theorem two_week_boundary_and_earlier_spousal_statement_are_separate :
    let earlier := {demanded with events := [toSpouse]}
    let late := {demanded with events := [atBoundary]}
    let onTime := {demanded with events := [toSpouse,onLastDay]}
    branch (atSnapshot earlier (feb 11)) "contract-effective-on-approval-Genehmigung an Ehegatten E61" ∧
    branch (atSnapshot earlier (feb 14)) "earlier-spouse-decision-invalidated-Genehmigung an Ehegatten E61" ∧
    branch (atSnapshot earlier (feb 14)) "contract-awaits-effective-approval" ∧
    branch onTime "contract-effective-on-approval-Genehmigung am letzten Tag L23" ∧
    branch onTime "approval-ordinarily-retroacts-to-conclusion-Genehmigung am letzten Tag L23" ∧
    branch late "contract-effective-on-approval-Genehmigung nach Frist L24" false ∧
    branch late "unanswered-request-deemed-refused" ∧
    openBranch {demanded with relevantHistoryComplete := .unknown} "unanswered-request-deemed-refused" := by decide

theorem only_the_acting_spouse_receives_the_procurement_request :
    let otherAddressee := {procure with notice.recipient := marriage.second}
    branch {demanded with demand := .recorded otherAddressee} "request-changes-addressee-of-approval" false ∧
    branch {demanded with demand := .recorded otherAddressee} "unanswered-request-deemed-refused" false ∧
    branch {demanded with demand := .recorded otherAddressee, events := [toSpouse]}
      "contract-effective-on-approval-Genehmigung an Ehegatten E61" := by decide

theorem foreign_event_at_same_time_cannot_obscure_proven_own_approval :
    let proper := recv act "Explizit zugeordnete Antwort A17" marriage.second buyer (feb 8 39001)
    let foreign := {proper with contract := "Auswärtiger Vertrag B11"}
    let ordinary := {review with events := [.spouseDecision .approval proper]}
    let combined := {review with events := [.spouseDecision .approval proper,.spouseDecision .approval foreign]}
    branch ordinary "contract-effective-on-approval-Explizit zugeordnete Antwort A17" ∧
    branch combined "contract-effective-on-approval-Explizit zugeordnete Antwort A17" := by decide

theorem later_unordered_events_cannot_obscure_an_earlier_proved_approval :
    let later := recv act "Spätere Antwort G66" marriage.second buyer (feb 18 55000)
    let stillLater := recv act "Spätere Ablehnung W51" marriage.second marriage.first (feb 18 55000)
    let earlierReview := atSnapshot {review with events := [earlyApproval]} (feb 9)
    let laterIncluded := atSnapshot {review with events :=
      [earlyApproval,.spouseDecision .approval later,.spouseDecision .refusal stillLater]} (feb 9)
    branch earlierReview "contract-effective-on-approval-Direkte Genehmigung A23" ∧
    branch laterIncluded "contract-effective-on-approval-Direkte Genehmigung A23" := by decide

private def calendarDeadline : Option Deadlines.Date :=
  let last := (date 2 26).day
  let holidays : Deadlines.Holidays := [⟨last,"Freiburg",.no⟩]
  match Deadlines.evaluate .statute (.period (date 2 12).day .event (.weeks 2) (.declaration (some "Freiburg"))) holidays with
  | .calendar bounds => bounds.exclusiveBoundary
  | _ => none

theorem calendar_period_for_the_concrete_receipt_matches_the_legal_deadline_input :
    calendarDeadline = some (date 2 27).day ∧
    (procure.elapsed act (feb 26 86399)).established false ∧
    (procure.elapsed act (feb 27)).established := by decide

private def application : CourtApplication :=
  ⟨marriage,act.id,"Antrag Familiensache A44","Familiengericht Freiburg",marriage.first,
    .known (feb 13),.yes,.no,.illness,.yes,.yes⟩
private def decided : CourtOrder := ⟨application,"Ersetzungsbeschluss E18",.known (feb 17),.yes⟩

private def announcement (t : Tick) : CourtAnnouncement :=
  ⟨decided,recv act "Mitteilung zum Beschluss M12" marriage.first buyer t,decided.order,.yes⟩

theorem material_replacement_grounds_and_procedural_evidence_are_separate :
    let missingDanger := {application with dangerInDelay := .no}
    let householdCourt := {missingDanger with
      transaction := household.id
      consistentWithProperManagement := .no}
    let unknownOrder := {decided with readyUnderOrdinaryProceduralLaw := {}}
    (application.replacementAvailable act regime).established ∧
    (missingDanger.replacementAvailable act regime).established false ∧
    ({application with consistentWithProperManagement := .no}.replacementAvailable act regime).established false ∧
    (householdCourt.replacementAvailable household regime).established ∧
    undecided (unknownOrder.binds act regime (feb 20)) ∧
    (decided.binds act regime (feb 20)).established ∧
    (decided.binds act regime (feb 16)).established false := by decide

theorem a_court_order_and_its_proper_time_bound_announcement_are_separate :
    let noNotice := {demanded with events := [.courtOrder decided]}
    let onTime := {demanded with events := [.announcedCourtOrder (announcement (feb 20))]}
    let outOfTime := {demanded with events := [.announcedCourtOrder (announcement (feb 28))]}
    let prematurelySent := {demanded with events := [.announcedCourtOrder (announcement (feb 16))]}
    let foreignRecipient := {announcement (feb 20) with notice.recipient := marriage.second}
    branch noNotice "court-order-not-announced-Ersetzungsbeschluss E18" ∧
    branch onTime "court-order-timely-announced-Mitteilung zum Beschluss M12" ∧
    branch outOfTime "court-order-not-announced-in-time-Ersetzungsbeschluss E18" ∧
    branch prematurelySent "court-order-timely-announced-Mitteilung zum Beschluss M12" false ∧
    branch {demanded with events := [.announcedCourtOrder foreignRecipient]}
      "court-order-timely-announced-Mitteilung zum Beschluss M12" false := by decide

theorem withdrawal_knowledge_is_bound_to_the_other_partys_position_at_conclusion :
    let assertion : WithdrawalKnowledge := ⟨marriage,act.id,buyer,act.atTime,.yes,.yes,.no⟩
    let informed := {assertion with knewRequiredConsentWasAbsentAtConclusion := .yes}
    let actuallyUncertain := {assertion with spouseFalselyAssertedTheRequiredConsent := .unknown}
    (assertion.permits act).established ∧
    (informed.permits act).established false ∧
    undecided (actuallyUncertain.permits act) ∧
    ({assertion with contractAt := feb 7}.permits act).established false ∧
    branch {review with events := [earlyApproval,earlyWithdrawal]} "third-party-withdrawal-before-approval-Widerruf W58" false := by decide

theorem unconsented_unilateral_transaction_is_distinct_from_litigation_about_the_disposition :
    let unilateral := {household with kind := .unilateral}
    let claimant : InvalidDispositionClaim :=
      ⟨marriage,actualHouseholdDisposition.id,marriage.second,buyer,"Herausgabe des Esstisches",.yes,.yes⟩
    (unilateral.unilateralInvalid regime (missing unilateral)).established ∧
    (unilateral.unilateralInvalid regime (given unilateral)).established false ∧
    undecided (unilateral.unilateralInvalid regime .unknown) ∧
    (claimant.maySue actualHouseholdDisposition regime).established ∧
    ({claimant with claimant := marriage.first}.maySue actualHouseholdDisposition regime).established false ∧
    ({claimant with affectedAct := household.id}.maySue household regime).established false ∧
    undecided ({claimant with rightsAriseFromInvalidityOfThisDisposition := .unknown}.maySue actualHouseholdDisposition regime) := by decide

private def legalDate (year : Year.Offset) (m : Month.Ordinal) (d : Day.Ordinal) : Deadlines.Date :=
  PlainDate.ofYearMonthDayClip year m d
private def point (year : Year.Offset) (m : Month.Ordinal) (d : Day.Ordinal) : Tick :=
  ticks ⟨legalDate year m d,0⟩
private def invalidWedding : ForeignMinorMarriages.ForeignMarriage :=
  ⟨⟨marriage,point 2020 3 19,point 2024 12 31,.yes,.yes⟩,.yes,some 14,some 21,.underIntroductoryAct,.no⟩
private def healed : ForeignMinorMarriages.Renewal :=
  ⟨⟨marriage,{marriage with marriage := "Erneute Inlandsehe Q41"},point 2024 9 15,.yes,
    {completedAge := some 19},{completedAge := some 25},.yes⟩,.yes⟩
private def preThresholdAct : ForeignMinorMarriages.PreReformTransaction :=
  ⟨marriage,marriage.first,household.id,point 2024 6 30,legalDate 2024 6 30,
    .obligationToDisposeOfHouseholdGoods,.yes,.yes⟩

theorem transitional_exclusion_is_tied_to_the_exact_date_and_a_healed_marriage :
    let dayOfThreshold := {preThresholdAct with
      performedAt := point 2024 7 1
      legalDate := legalDate 2024 7 1}
    (preThresholdAct.qualifies invalidWedding healed).established ∧
    ({preThresholdAct with kind := .dispositionOfAssetsAsAWhole}.qualifies invalidWedding healed).established ∧
    (dayOfThreshold.qualifies invalidWedding healed).established false ∧
    ({preThresholdAct with performedByThisPartyWhileStillNotValidlyMarried := .no}.qualifies invalidWedding healed).established false ∧
    (preThresholdAct.qualifies invalidWedding {healed with validMarriageActuallyCelebratedAsPlanned := .no}).established false := by decide

#print axioms foreign_event_at_same_time_cannot_obscure_proven_own_approval
#print axioms later_unordered_events_cannot_obscure_an_earlier_proved_approval
#print axioms calendar_period_for_the_concrete_receipt_matches_the_legal_deadline_input
#print axioms material_replacement_grounds_and_procedural_evidence_are_separate
#print axioms a_court_order_and_its_proper_time_bound_announcement_are_separate
#print axioms withdrawal_knowledge_is_bound_to_the_other_partys_position_at_conclusion
#print axioms unconsented_unilateral_transaction_is_distinct_from_litigation_about_the_disposition
#print axioms transitional_exclusion_is_tied_to_the_exact_date_and_a_healed_marriage

#print axioms prior_definitive_decisions_and_withdrawal_leave_no_procurement_window
#print axioms conflicting_identifier_does_not_establish_oppositely_addressed_events
#print axioms default_regime_own_property_and_end_are_distinct_findings
#print axioms whole_assets_fulfilment_and_household_disposal_keep_individual_permission_scope
#print axioms two_week_boundary_and_earlier_spousal_statement_are_separate
#print axioms only_the_acting_spouse_receives_the_procurement_request

end GermanLegalLean.Independent.MaritalPropertyAdministration
