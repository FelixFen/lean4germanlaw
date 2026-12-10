import GermanLegalLean.Statutes.BGB.PaymentInformationCharges
import GermanLegalLean.Statutes.BGB.PaymentTermsMandatory

/-!
Unabhängige Gegenproben zu §§ 675d und 675e BGB. Die synthetischen Fälle prüfen die
Zuordnung von Zahlungsdienstleistern und Zahlungsteilen, Belege für Pflichtinformationen,
den Stichtag des Art. 229 § 45 EGBGB und die Reichweite abweichender Vereinbarungen.
-/

namespace GermanLegalLean.Verification.IndependentPaymentTerritoryAndTerms

open GermanLegalLean GermanLegalLean.BGB
open PaymentInformationTerritory PaymentInformationRoles PaymentInformationCharges PaymentTermsMandatory
open PerformanceBreach (Occurrence)
open PaidBusinessManagement (RuleSection)
open PaymentServiceScope (Reference Contract PaymentTerms)
open AvoidanceGrounds (Moment)
open Obligations (Datum)

set_option maxRecDepth 9000
set_option maxHeartbeats 40000000

private def on (year : Int) (month : Std.Time.Month.Ordinal) (day : Std.Time.Day.Ordinal) : Moment :=
  ⟨Std.Time.PlainDate.ofYearMonthDayClip year month day,0⟩
private def date := on 2026 12 8
private def tick (when : Moment) := when.tick?.getD 0
private def event (name : String) (atTime : Tick) : Occurrence := ⟨name,atTime,.yes⟩
private def decemberTick (day : Std.Time.Day.Ordinal) := tick (on 2026 12 day)
private def ref : Reference := ⟨"Rahmenvertrag R37","Kundin A","Zahlstelle P","Zahlungen im Ausland"⟩
private def pay := "Überweisung an E87"
private def service : PaymentTerms := ⟨ref,.paymentWithoutCredit,.yes,.yes,.no⟩
private def bank : Contract := ⟨ref,event "Rahmenvertrag geschlossen" (decemberTick 4),tick date,.yes,.yes,.yes,.paymentService service⟩
private def ze : ProviderSite := ⟨pay,"Zahlstelle P","Filiale in Frankreich",.payersProvider,.eea,.yes⟩
private def emp : ProviderSite := ⟨pay,"Bank B","Operative Stelle in Norwegen",.payeesProvider,.eea,.yes⟩
private def hub : ProviderSite := ⟨pay,"Clearing C","New York",.intermediateOnly,.outsideEea,.no⟩
private def initiation : ProviderSite := ⟨pay,"Order-App X","Schweizer Stelle",.initiatingProvider,.outsideEea,.yes⟩
private def route : Transaction := ⟨ref,pay,"Bestandteil in New York",.outsideEea,.other "NOK" .yes,[ze,emp,hub],.yes,.yes⟩
private def ctx : PaymentInformationTerritory.Context := ⟨bank,pay,date,.yes,.directlyAssigned .yes,.transaction route,.formed⟩
private def withRoute (t : Transaction) : PaymentInformationTerritory.Context := {ctx with territory := .transaction t}
private def dollars := {route with currency := .other "USD" .no}
private def n := {dollars with placeOfComponent := .eea,component := "Ausführung in Oslo"}
private def mixed := {n with sites := [ze,emp,hub,initiation]}
private def external (p : ProviderSite) : ProviderSite := {p with place := .outsideEea}
private def justBothForeign := {route with sites := [external ze,external emp]}
private def unidentifiedOther := {dollars with sites := [ze,{emp with role := .unknown}]}
private def contestedOther := {dollars with sites := [ze,{emp with role := .disputed}]}

private def unknownBoth (g : Guard) : Bool := !g.established && !g.established false

theorem local_provider_identity_currency_and_the_four_named_exemptions_are_distinguished :
    (withRoute route).thirdStateScope.established false ∧
    (withRoute dollars).thirdStateScope.established ∧
    ((withRoute n).informationPermittedByTerritory .rest).established := by decide +kernel

theorem the_named_inner_disclosures_treat_currency_and_mixed_participation_differently :
    ((withRoute n).informationPermittedByTerritory .precontractFrameworkMaximumTime).established false ∧
    ((withRoute n).informationPermittedByTerritory .beforeExecutionMaximumTime).established false ∧
    ((withRoute n).informationPermittedByTerritory .precontractSingleMaximumTime).established false ∧
    ((withRoute n).informationPermittedByTerritory .precontractFrameworkPullRefund).established ∧
    ((withRoute {mixed with currency := .euro}).informationPermittedByTerritory .precontractFrameworkPullRefund).established false ∧
    ((withRoute mixed).informationPermittedByTerritory .rest).established ∧
    (withRoute justBothForeign).thirdStateScope.established ∧
    unknownBoth (withRoute {justBothForeign with allRelevantProvidersKnown := .no}).thirdStateScope :=
  by decide +kernel

theorem a_disputed_recipient_end_site_does_not_affirmatively_negate_the_statutory_exception :
    unknownBoth (withRoute unidentifiedOther).thirdStateScope ∧
    unknownBoth (withRoute contestedOther).thirdStateScope ∧
    unknownBoth ((withRoute contestedOther).informationPermittedByTerritory .rest) ∧
    (withRoute dollars).thirdStateScope.established :=
  by decide +kernel

private def roleAliased := {dollars with sites := [ze,{ze with role := .payeesProvider,place := .outsideEea}, initiation]}

private def sameBankSeparateActualSites := {
  roleAliased with sites := [ze,{ze with role := .payeesProvider,site := "Agent in New York",place := .outsideEea},initiation]}

theorem the_same_operating_site_cannot_have_incompatible_locations_while_separate_sites_can :
    unknownBoth (roleAliased.bound ref pay "§ 675d Abs. 6 BGB") ∧
    (roleAliased.bound ref pay "§ 675d Abs. 6 BGB").gaps.any (·.evidence == .disputed) ∧
    unknownBoth (withRoute roleAliased).thirdStateScope ∧
    (withRoute sameBankSeparateActualSites).thirdStateScope.established := by decide +kernel

private def target (location : RuleSection) (para : Option Nat := none) (sentence : Option Nat := none) : Provision :=
  ⟨location,para,sentence,.yes⟩
private def clause : Clause := ⟨ref,pay,"Nur das Bankportal darf Kontoauskünfte auslösen",
  target (.payment675 'f') (some 3) (some 1),.excludingThisNormInWholeOrPart,
  event "A nimmt die konkrete nachteilige Abrede an" (decemberTick 4),.given .yes,.yes,.yes,.lawfullyAssessed .yes⟩
private def old : Moment := on 2017 12 12
private def beforeCutoff := on 2018 1 12
private def afterCutoff := on 2018 1 13
private def olderBank : Contract := {bank with concluded := event "Rahmenvertrag seit 2017" (tick old)}
private def oldClause := {clause with agreed := event "Private Kundin akzeptiert das Ausschlussversprechen" (tick old)}
private def noOther : OtherPermission := .noOtherAfterReview .yes
private def oldCtx : PaymentInformationTerritory.Context := {
  ctx with
  contract := olderBank
  territory := .noExcludingContext .yes
  temporal := .underArticle229Section45 (.found old) .yes .entireRelationship}

private def reviewedPayment (start : Moment) := {
  oldCtx with temporal := .underArticle229Section45 (.found old) .yes (.thisPayment pay (.found start) .yes)}

theorem the_transition_boundary_applies_to_processing_this_payment_not_to_its_completion :
    ((reviewedPayment beforeCutoff).bound "Art. 229 § 45 Abs. 2 EGBGB").established false ∧
    ((reviewedPayment afterCutoff).bound "Art. 229 § 45 Abs. 3 EGBGB").established ∧
    ({ctx with temporal := .underArticle229Section45 (.found afterCutoff) .yes .entireRelationship}.bound
      "Art. 229 § 45 Abs. 1 EGBGB").established := by decide +kernel

private def earlierLegacyContext := {
  oldCtx with
  contract.asOf := tick beforeCutoff
  asOf := beforeCutoff}
private def atLegacyCutoff := {
  oldCtx with
  contract.asOf := tick afterCutoff
  asOf := afterCutoff}
private def otherOldProtection := {oldClause with target := target (.payment675 'f') (some 2) (some 1)}

theorem the_special_protection_of_online_account_access_reaches_legacy_contracts_at_the_cutoff :
    (oldClause.prohibited {oldCtx with temporal := .directlyAssigned .yes} noOther).established ∧
    (oldClause.prohibited oldCtx noOther).established ∧
    (oldClause.prohibited atLegacyCutoff noOther).established ∧
    (oldClause.prohibited earlierLegacyContext noOther).established false ∧
    (otherOldProtection.prohibited oldCtx noOther).established false := by decide +kernel

private def q : Inquiry := ⟨{ctx with territory := .noExcludingContext .yes},.ordinary,.framework,
  .found ref.user,.found "Empfänger E87",.yes⟩
private def need : Requirement := ⟨ref,"Kosten und Zinssätze",.frameworkPrecontract .feesInterestAndRates,ref.user,false,.yes⟩
private def deadline : ReferenceEvent := ⟨ref,pay,need.identifier,bank.concluded,.afterFrameworkConclusion,.yes⟩
private def alienDeadline : ReferenceEvent := {deadline with event.atTime := decemberTick 1}
private def notice : Disclosure := ⟨ref,need.identifier,pay,ref.serviceProvider,ref.user,event "Mitteilung erfolgt" (decemberTick 2),
  ⟨.officialInEeaStateOfOffer .yes,.paper,.yes,.yes⟩,.remoteException alienDeadline .yes .yes .unknown,.yes,.yes,.unknown⟩
private def trueNotice : Disclosure := {
  notice with
  provided.atTime := decemberTick 5
  policy := .remoteException deadline .yes .yes .unknown}

private def differentClosure : ReferenceEvent := {deadline with event.name := "Anderer Rahmenabschluss"}
private def differentClosureNotice : Disclosure := {trueNotice with policy := .remoteException differentClosure .yes .yes .unknown}

theorem the_legal_remote_exception_anchors_to_the_correct_actual_framework_closure :
    (need.owed q).established ∧ (trueNotice.presents need q).established ∧
    !(notice.presents need q).established ∧
    (notice.presents need q).gaps.any (·.evidence == .disputed) ∧
    !(differentClosureNotice.presents need q).established := by decide +kernel

theorem independent_reference_controls_do_not_ignore_the_named_payment_or_closed_effect :
    (clause.prohibited q.ctx noOther).established ∧
    ({clause with validlyAgreedForThisPaymentRelationship := .no}.prohibited q.ctx noOther).established false ∧
    ({clause with target := target (.payment675 't') (some 1) (some 3)}.nonEuroAllowsDerogation (withRoute route)).established ∧
    ({clause with target := target (.payment675 't') (some 1) (some 3)}.nonEuroAllowsDerogation
      (withRoute {route with currency := .euro})).established false := by decide +kernel

private def geographicallyExcluded : List Provision :=
  [target (.payment675 's') (some 1),target (.payment675 't') (some 2),target (.payment675 'x') (some 1),
    target (.payment675 'y') (some 1),target (.payment675 'y') (some 2),
    target (.payment675 'y') (some 3),target (.payment675 'y') (some 4),target (.payment675 'z') none (some 3)]
private def remainAsDefaults : List Provision :=
  [target (.payment675 's') (some 2),target (.payment675 'x') (some 2),target (.payment675 'y') (some 5),
    target (.payment675 'z') none (some 2)]

theorem the_five_exclusions_neither_require_an_agreement_nor_extend_to_neighbor_statements :
    geographicallyExcluded.all (fun provision =>
      let item := {clause with target := provision, agreed.established := .no}
      (item.territoryExcludesRule (withRoute justBothForeign)).established &&
      (item.territoryExcludesRule (withRoute n)).established false &&
      (item.thirdStateAllowsDerogation (withRoute justBothForeign)).established false) ∧
    remainAsDefaults.all (fun provision =>
      let item := {clause with target := provision}
      (item.territoryExcludesRule (withRoute justBothForeign)).established false &&
      (item.thirdStateAllowsDerogation (withRoute justBothForeign)).established &&
      ({item with agreed.established := .no}.thirdStateAllowsDerogation (withRoute justBothForeign)).established false) :=
  by decide +kernel

private def businessAct : CivilIdentity.TransactionFacts :=
  ⟨ref.user,bank.asOf,clause.agreed,.naturalPerson,.no,.yes,.yes,.yes⟩
private def privateAct : CivilIdentity.TransactionFacts :=
  {businessAct with predominantlyOutsideBusinessAndIndependentOccupation := .yes, actedInBusinessOrIndependentOccupation := .no}
private def cannotUseAnotherPersonsRole : CivilIdentity.TransactionFacts := {businessAct with party := ref.serviceProvider}
private def professional := {clause with userRole := .assessed businessAct}
private def businessDisclosures : List Provision :=
  [target (.payment675 'd') (some 1),target (.payment675 'd') (some 2),target (.payment675 'd') (some 3),
    target (.payment675 'd') (some 4),target (.payment675 'd') (some 5),target (.payment675 'f') (some 5) (some 2),
    target (.payment675 'g'),target (.payment675 'h'),target (.payment675 'j') (some 2),target (.payment675 'p'),
    target (.payment675 'v'),target (.payment675 'w'),target (.payment675 'x'),target (.payment675 'y'),
    target (.payment675 'z'),target (.payment676 none)]
private def consumerProtectionOutsideList : List Provision :=
  [target (.payment675 'd') (some 6),target (.payment675 'f') (some 5) (some 1),target (.payment675 'j') (some 1),
    target (.payment675 'u'),target (.payment675 't') (some 2),target (.payment676 (some 'a')),
    target (.payment676 (some 'b')) (some 2)]
private def otherRoleWaiver := {
  professional with
  target := target (.payment675 'g')
  userRole := .assessed cannotUseAnotherPersonsRole}
private def changedPeriod (n : Nat) : Clause := {
  professional with
  target := target (.payment676 (some 'b')) (some n)
  effect := .anotherPeriod "Sechs Monate" .yes}

theorem nonconsumer_waiver_checks_the_actual_user_exact_list_and_separate_notice_periods :
    businessDisclosures.all (fun provision =>
      ({professional with target := provision}.professionalCanExcludeNorm q.ctx).established &&
      ({professional with target := provision, userRole := .assessed privateAct}.professionalCanExcludeNorm q.ctx).established false)
    ∧ consumerProtectionOutsideList.all (fun provision =>
      ({professional with target := provision}.professionalCanExcludeNorm q.ctx).established false)
    ∧ unknownBoth (otherRoleWaiver.professionalCanExcludeNorm q.ctx)
    ∧ ((changedPeriod 2).professionalCanChangePeriod q.ctx).established
    ∧ ((changedPeriod 4).professionalCanChangePeriod q.ctx).established
    ∧ ((changedPeriod 1).professionalCanChangePeriod q.ctx).established false
    ∧ ({changedPeriod 4 with effect := .excludingThisNormInWholeOrPart}.professionalCanChangePeriod q.ctx).established false :=
  by decide +kernel

private def acknowledgedDeparture : InformationDeparture :=
  ⟨{professional with target := target (.payment675 'd') (some 1)},need.identifier,.yes,noOther⟩

theorem a_valid_nonconsumer_departure_reaches_only_its_assigned_information_position :
    (informationOwedWithDeparture need q (.found none)).established ∧
    (informationOwedWithDeparture need q (.found (some acknowledgedDeparture))).established false ∧
    unknownBoth (informationOwedWithDeparture need q
      (.found (some {acknowledgedDeparture with requirement := "Anderer Informationsinhalt"}))) ∧
    (informationOwedWithDeparture need q (.found (some {acknowledgedDeparture with provision.userRole := .assessed privateAct}))).established :=
  by decide +kernel

private def beforeWithdrawal : OtherRequirement :=
  ⟨ref,pay,"Entgelte vor Abhebung",.cashWithdrawalBefore,.cashWithdrawalProvider,"Automatenbetreiber W10",ref.user,.yes,.yes,.yes⟩
private def cashReceipt : OtherRequirement := {beforeWithdrawal with identifier := "Quittung über Entgelte",topic := .cashWithdrawalReceipt}
private def cashNotice : OtherNotice := ⟨ref,pay,beforeWithdrawal.identifier,beforeWithdrawal.actorId,ref.user,
  event "Anzeige der Entgelte" (decemberTick 5),event "Abhebung erfolgt" (decemberTick 6),.cashWithdrawal,
  .yes,.yes,.yes,.unknown,.found 799⟩
private def receiptNotice : OtherNotice := {
  cashNotice with
  forRequirement := cashReceipt.identifier
  provided := event "Quittung ausgehändigt" (decemberTick 7)
  referenceTime := event "Kundin erhielt Bargeld" (decemberTick 6)
  referenceKind := .cashReceived}
private def withdrawingCharge : ClaimedPayerCharge :=
  ⟨ref,pay,beforeWithdrawal.identifier,beforeWithdrawal.actorId,.found 799,.yes⟩
private def cardFee : OtherRequirement := {
  beforeWithdrawal with
  identifier := "Kartengebühr beim Verkäufer"
  topic := .payeeChargeOrReduction
  actor := .payee
  actorId := "Verkäufer E87"}
private def cardNotice : OtherNotice := {
  cashNotice with
  forRequirement := cardFee.identifier
  actor := cardFee.actorId
  referenceKind := .initiation
  referenceTime := event "Zahlung ausgelöst" (decemberTick 6)}
private def fullFee : ClaimedPayerCharge := ⟨ref,pay,cardFee.identifier,cardFee.actorId,.found 799,.yes⟩

theorem atm_disclosures_and_the_precondition_for_card_fees_use_separate_provisions :
    (cashNotice.admitted beforeWithdrawal q.ctx).established ∧ (receiptNotice.admitted cashReceipt q.ctx).established ∧
    (withdrawingCharge.priorFullInformation cashNotice beforeWithdrawal q.ctx).established false ∧
    (fullFee.owed cardNotice cardFee q.ctx).established ∧
    (fullFee.owed {cardNotice with amountDisclosedCents := .found 790} cardFee q.ctx).established false ∧
    (fullFee.owed {cardNotice with provided.atTime := decemberTick 7} cardFee q.ctx).established false ∧
    (fullFee.owed cardNotice {cardFee with actor := .thirdPartyWhoCanInitiate} q.ctx).established false :=
  by decide +kernel

private def initiationContract := {bank with basis := .paymentService {service with services := .initiation}}
private def initiator : Inquiry := {
  q with
  ctx.contract := initiationContract
  role := .initiating
  mode := .standAlone}
private def payerResult : Requirement := {need with identifier := "Unmittelbare Auslösebestätigung", topic := .initiatingOutcome}
private def payeeResult := {payerResult with forPayeeWhenApplicable := true, addressee := "Empfänger E87"}
private def initiationInformation := {need with topic := .initiatingContact}
private def unspecifiedMerchants : Requirement := {payeeResult with addressee := "Unbeteiligter X"}
private def accountRecord : PaymentServiceScope.AccountInformation := ⟨ref,["Kontoführender anderer Anbieter F"],.yes,.yes⟩
private def accountTerms := {service with services := .accountInformation accountRecord}
private def queryingAccount : Inquiry := {
  q with
  ctx.contract.basis := .paymentService accountTerms
  role := .accountInformation}
private def burden : ProofReview := ⟨ref,need.identifier,pay,ref.user,.yes⟩
private def withoutAgreement : Disclosure := {notice with policy := .accountWithoutAgreement .yes .yes}

theorem initiation_outcome_and_account_information_keep_their_separate_roles_and_recipients :
    (payerResult.owed initiator).established ∧ (payeeResult.owed initiator).established ∧
    (unspecifiedMerchants.owed initiator).established false ∧ (payerResult.owed q).established false ∧
    (initiationInformation.owed initiator).established ∧ (initiationInformation.owed queryingAccount).established false ∧
    (need.owed queryingAccount).established ∧ (withoutAgreement.presents need queryingAccount).established ∧
    (burden.burdenOnProvider need queryingAccount).established ∧
    unknownBoth ({burden with properInformationDisputed := .unknown}.burdenOnProvider need queryingAccount) :=
  by decide +kernel

#print axioms local_provider_identity_currency_and_the_four_named_exemptions_are_distinguished
#print axioms the_named_inner_disclosures_treat_currency_and_mixed_participation_differently
#print axioms a_disputed_recipient_end_site_does_not_affirmatively_negate_the_statutory_exception
#print axioms the_same_operating_site_cannot_have_incompatible_locations_while_separate_sites_can
#print axioms the_transition_boundary_applies_to_processing_this_payment_not_to_its_completion
#print axioms the_special_protection_of_online_account_access_reaches_legacy_contracts_at_the_cutoff
#print axioms the_legal_remote_exception_anchors_to_the_correct_actual_framework_closure
#print axioms independent_reference_controls_do_not_ignore_the_named_payment_or_closed_effect

#print axioms the_five_exclusions_neither_require_an_agreement_nor_extend_to_neighbor_statements
#print axioms nonconsumer_waiver_checks_the_actual_user_exact_list_and_separate_notice_periods
#print axioms a_valid_nonconsumer_departure_reaches_only_its_assigned_information_position
#print axioms atm_disclosures_and_the_precondition_for_card_fees_use_separate_provisions
#print axioms initiation_outcome_and_account_information_keep_their_separate_roles_and_recipients

end GermanLegalLean.Verification.IndependentPaymentTerritoryAndTerms
