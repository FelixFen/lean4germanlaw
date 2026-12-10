import GermanLegalLean.Statutes.BGB.SuretyRelease
import GermanLegalLean.Statutes.BGB.TimedSuretyship

namespace GermanLegalLean.Verification.IndependentSuretyExpiry

open GermanLegalLean.BGB

open SuretyAgreement SuretyScopeAndDefences SuretyEnforcement SuretyRelease TimedSuretyship
open PerformanceBreach (Occurrence)
open LeaseNoticeEvidence (Access)

set_option maxRecDepth 23000
set_option maxHeartbeats 30000000

private def happened (id : String) (atTime : Tick) : Occurrence := ⟨id,atTime,.yes⟩
private def secured : PrincipalKey := ⟨"Gekündigtes Darlehen 7X","Darlehensvertrag V26","Kreditgeberin Nord","Luis Adler"⟩
private def first : SuretyKey := ⟨"Bürgschaftsurkunde D58","Clara Geist",secured⟩
private def undertaking (key : SuretyKey := first) : Undertaking :=
  { key := key
    madeTo := key.forDebt.creditor
    accepted := happened ("Annahme der Bürgschaft von " ++ key.surety) 20
    atUndertaking := .existing .yes
    sameVersionAppliesToThisRelationship := .yes
    mutualAssentToCoverDebtAsSurety := .yes
    otherValidityRequirements := .yes }
private def delivered (document recipient : String) (sent received : Tick) : Access :=
  .assessed ⟨document,recipient,⟨sent,received,.yes,.yes⟩,.yes⟩
private def paper : Medium := .paper {actualDocument := .yes,handwrittenNameSignature := .yes}
private def document (key : SuretyKey := first) (mode : Medium := paper) : Declaration :=
  let id := "Erklärung D15 von " ++ key.surety
  { key := key
    issuer := key.surety
    recipient := key.forDebt.creditor
    issued := happened id 14
    access := some (delivered id key.forDebt.creditor 14 18)
    form := mode
    thisIsTheOperativeDeclaration := .yes }
private def review (key : SuretyKey := first) : Review := ⟨undertaking key,document key,.nonCommercial .yes⟩
private def note := document first (.electronic .yes)
private def dischargedCents : CurePayment :=
  { key := first
    paidBy := first.surety
    receivedBy := secured.creditor
    payment := happened "Erfüllung einer Hauptschuldposition" 41
    principalDischargedCents := .found 20000
    fulfillsExactlyThisPrincipalObligation := .yes }
private def privateSurety : CommercialCharacter := .nonCommercial .yes
private def liveLedger (asOf : Tick) : LiabilityLedger :=
  ⟨first,asOf,.yes,[⟨secured,"Offener Rückzahlungsbetrag",happened "Entstehung des offenen Rückzahlungsbetrags" 23,
    .principalBalance,.found 100000,.yes,.yes⟩],.yes,.unlimitedInThisCalculation .yes⟩
private def statutoryLocations (asOf : Tick) : Locations :=
  ⟨secured,asOf,.found "Wohnsitz S24" .yes,.found "Niederlassung R72" .yes,.unknown⟩
private def requiredHome : Target := .movablePropertyAt "Wohnsitz S24"
private def requiredBranch : Target := .movablePropertyAt "Niederlassung R72"
private def attempt (id : String) (whereTo : Target) (time : Tick) (failed : Evidence := .yes) : Attempt :=
  ⟨secured,whereTo,happened id time,.yes,failed⟩
private def atHome := attempt "Vollstreckungsversuch Q63" requiredHome 88
private def atBranch := attempt "Vollstreckungsversuch D46" requiredBranch 94
private def noSecurity : SecurityFile := ⟨[],.yes,.yes⟩
private def beforeExecution (asOf : Tick) : BenefitFacts :=
  { review := review first
    liability := liveLedger asOf
    asOf := asOf
    performance := .money .yes (statutoryLocations asOf)
    execution := ⟨[],.yes⟩
    security := noSecurity
    waiver := .absent .yes
    relocation := .absentOrNotSubstantial .yes
    insolvency := .noneOperative .yes
    prospects := ⟨secured,asOf,.no⟩ }
private def mandate : UndertakingReason :=
  .mandate first secured.debtor (happened "Auftrag gerade für diese Bürgschaft" 13) .yes
private def agencyRights : UndertakingReason := .managementWithoutMandate first secured.debtor .yes .yes
private def assets : AssetDeterioration := ⟨secured,happened "Wesentlicher nachträglicher Verlust" 53,.yes,.yes,.unknown⟩
private def judgment : ExecutableJudgment :=
  ⟨first,happened "Vollstreckbares Erfüllungsurteil" 67,secured.creditor,first.surety,.yes⟩
private def relocation : ChangeOfLocation :=
  .moved secured .businessEstablishment "Atelier U33" "Anderer Geschäftsstandort Z54"
    (happened "Tatsächliche spätere Verlagerung des Unternehmens" 56) .yes
private def safetyItem : AlternativeSecurity :=
  ⟨first,secured.debtor,first.surety,happened "Tatsächlich gestellte Sicherheitsleistung" 84,.found true,.yes⟩

private def surrendered : SurrenderedRight :=
  ⟨first,secured,"Zugeordnetes Pfandrecht an Maschine P33",.pledge,secured.creditor,happened "Pfandrecht entsteht" 31,
    happened "Gläubigerin gibt das Pfandrecht auf" 61,.yes,.yes,.found 33000,.unknown,.unknown,.unknown⟩
private def otherRight := {surrendered with key.contract := "Fremde Bürgschaftsurkunde P35"}

private def expiry := happened "Rechtlich bestimmter Ablauf der Bürgschaft" 75
private def fixedTerm : FixedTerm := ⟨first,expiry,.yes,.unknown⟩
private def withBenefit : AtExpiry := ⟨beforeExecution expiry.atTime,.yes⟩
private def withoutBenefit : AtExpiry :=
  {withBenefit with benefitBasis.waiver := .principalDebtorClause first (happened "Verzicht auf die Vorausklage" 27) .yes}
private def collect : CollectionPath :=
  ⟨secured,"Vollstreckungsakte 10 V 42/26",happened "Unverzüglicher Beginn der Einziehung" 79,
    happened "Verfahrensende im konkreten Umfang" 106,.yes,.yes,.unknown⟩
private def notice (reference : Occurrence) (id : String) (sent reached : Tick) : Notice :=
  ⟨first,secured.creditor,first.surety,happened id sent,some (delivered id first.surety sent reached),.yes,.yes,reference.name,.unknown⟩
private def afterCollection := notice collect.completion "Anzeige nach Verfahrensende" 107 110
private def afterExpiry := notice expiry "Anzeige ohne Einrede nach Ablauf" 78 82
private def collectReview : ExpiryReview := ⟨review first,fixedTerm,withBenefit,.collection collect afterCollection,120,.yes,.unknown⟩
private def directReview : ExpiryReview := ⟨review first,fixedTerm,withoutBenefit,.direct afterExpiry,120,.yes,.unknown⟩
private def sumAt (date amount : Nat) : LiabilityLedger :=
  {liveLedger date with items := [⟨secured,"Maßgeblich bestehender Rückstand",happened "Entstehung der fälligen Rückzahlung" 23,
    .principalBalance,.found amount,.yes,.yes⟩]}
private def relevantExpiry := sumAt expiry.atTime 86000
private def relevantEnd := sumAt collect.completion.atTime 62000
private def laterBalance := sumAt 120 34000
private def foreignKey : SuretyKey := {first with contract := "Andere Vereinbarung R1"}
private def claimAtWrongStage := {withBenefit with benefitBasis.liability.key := foreignKey}

private def orderEvent := happened "Auftrag N40 zur Kreditgewährung an Luis Adler" 15
private def creditOrder : CreditOrder := ⟨first,first.surety,secured.creditor,orderEvent,.yes,.yes,.yes⟩
private def grantedCredit : CreditGrant :=
  ⟨secured,secured.creditor,orderEvent.name,happened "Tatsächlich ausgezahlte Finanzierung im eigenen Namen" 39,
    .loan,.yes,.unknown⟩
private def isOpen (g : Guard) : Bool := !g.established && !g.established false
private def hasDispute (g : Guard) : Bool := g.premises.any (·.evidence == .disputed)

theorem the_principals_mandate_or_agency_and_an_independent_reason_support_release :
    (mayDemandRelease mandate [.unknown,.financial assets] (review first) 120 .yes).established ∧
    (mayDemandRelease agencyRights [.relocation relocation] (review first) 120 .yes).established ∧
    (mayDemandRelease mandate [.judgment judgment] (review first) 120 .yes).established ∧
    (mayDemandRelease .foreign [.judgment judgment] (review first) 120 .yes).established false ∧
    (mayDemandRelease mandate [.judgment {judgment with liableSurety := "Andere als Bürge verpflichtete Person"}]
      (review first) 120 .yes).established false ∧
    isOpen (mayDemandRelease mandate [.financial {assets with materiallyWorsenedForThisDebtor := .unknown}] (review first) 120 .yes) := by decide

theorem actual_security_replaces_release_only_in_the_proved_not_due_case :
    (mayProvideSecurity mandate [.financial assets] (review first) 120 .yes (.found true)).established ∧
    (mayProvideSecurity mandate [.financial assets] (review first) 120 .yes (.found false)).established false ∧
    ({safetyItem with actualSecurity.established := .no}.canSubstitute mandate [.financial assets] (review first) 120 .yes).established false ∧
    (safetyItem.canSubstitute mandate [.financial assets] (review first) 120 .yes).established ∧
    ({safetyItem with principalNotDueAtFulfilment := .found false}.canSubstitute mandate [.financial assets] (review first) 120 .yes).established false ∧
    ({safetyItem with givenBy := "Andere Person"}.canSubstitute mandate [.financial assets] (review first) 120 .yes).established false ∧
    isOpen ({safetyItem with principalNotDueAtFulfilment := .unknown}.canSubstitute mandate [.financial assets] (review first) 120 .yes) := by decide

theorem waived_recourse_releases_the_surety_even_without_an_actual_payment :
    (surrendered.releasedAmount (liveLedger 120) (review first) 120).2 = some 33000 ∧
    (surrendered.aroseAfterUndertaking (liveLedger 120) (review first) 120).established ∧
    (surrendered.releasedAmount (sumAt 120 29000) (review first) 120).2 = some 29000 ∧
    (otherRight.releasedAmount (liveLedger 120) (review first) 120).2 = none ∧
    isOpen (({surrendered with hypotheticalRecourseBindsThisRightAndPaymentExtent := .unknown}.releasedAmount (liveLedger 120) (review first) 120).1) ∧
    ({surrendered with legallyAbandonedThisLiveSecurity := .no}.releasedAmount (liveLedger 120) (review first) 120).2 = none := by decide

/-- Gegenprobe: Aufgabe vor Übernahme der Bürgschaft soll keine bereits bestehende Bürgin befreien. -/
theorem abandonment_before_acceptance_does_not_release_a_later_surety :
    let alreadyRemoved := { surrendered with
      began := happened "Früher entstandenes Pfandrecht" 6
      abandoned := happened "Vor Vertragsschluss bereits aufgegebenes Pfandrecht" 16 }
    let sameMark := {alreadyRemoved with abandoned.atTime := (undertaking first).accepted.atTime}
    (alreadyRemoved.releasedAmount (liveLedger 120) (review first) 120).1.established false ∧
    isOpen ((sameMark.releasedAmount (liveLedger 120) (review first) 120).1) ∧
    ({sameMark with givenUpAfterUndertakingIfAtSameTime := .yes}.releasedAmount (liveLedger 120) (review first) 120).2 = some 33000 := by decide

theorem expiry_without_prior_execution_defence_uses_only_the_debt_at_expiry :
    (directReview.maximumDirect relevantExpiry).2 = some 86000 ∧
    (directReview.maximumDirect relevantEnd).2 = none ∧
    (directReview.maximumDirect laterBalance).2 = none ∧
    directReview.directReleased.established false ∧
    ({directReview with history := .absentAfterPromptDirectNoticeRequirement .yes}.directReleased).established ∧
    isOpen ({directReview with history := .unknown}.directReleased) := by decide

theorem statutory_collection_uses_debt_at_completion_and_requires_continuity :
    (collectReview.maximumCollecting relevantEnd).2 = some 62000 ∧
    (collectReview.maximumCollecting relevantExpiry).2 = none ∧
    (collectReview.maximumCollecting laterBalance).2 = none ∧
    collectReview.collectionReleased.established false ∧
    ({collectReview with history := .collection {collect with continuedWithoutSubstantialDelay := .no} afterCollection}.maximumCollecting relevantEnd).2 = none ∧
    isOpen ({collectReview with history := .collection {collect with promptPursuitUnder772ForThisExpiry := .unknown} afterCollection}.collectionReleased) := by decide

/-- Dieser plausible Fremdbeleg trägt keine Feststellung zur vollständigen Anzeigenakte des eigentlichen Vertrags. -/
theorem unrelated_notice_or_collection_needs_an_independently_complete_file :
    let unrelated := {directReview with history := .direct {afterExpiry with key := foreignKey}}
    let unrelatedCollection := {collectReview with history := .collection {collect with debt.obligation := "Anderes Darlehen"} afterCollection}
    let tardy := {directReview with history := .direct {afterExpiry with promptAfterRelatedEvent := .no}}
    isOpen unrelated.directReleased ∧ isOpen unrelatedCollection.collectionReleased ∧
    isOpen tardy.directReleased ∧ ({tardy with noOtherApplicablePathAfterCompleteReview := .yes}.directReleased).established := by decide

theorem expiry_and_prior_defence_need_the_same_underlying_existing_and_ordered_relationship :
    let tooEarly := {fixedTerm with expiry := happened "Ausgewiesener Ablauf bereits vor Annahme" 12}
    let sameMark := {fixedTerm with expiry.atTime := (undertaking first).accepted.atTime}
    ({directReview with limit := tooEarly,position := ⟨beforeExecution 12,.yes⟩,history := .absentAfterPromptDirectNoticeRequirement .yes}.directReleased).established false ∧
    isOpen ({directReview with position := claimAtWrongStage,history := .absentAfterPromptDirectNoticeRequirement .yes}.directReleased) ∧
    isOpen (sameMark.ended (review first) 120 directSource) ∧
    ({sameMark with endedAfterUndertakingAtSameTime := .yes}.ended (review first) 120 directSource).established := by decide

theorem credit_mandate_requires_real_own_name_account_and_actual_grant_for_the_third_partys_debt :
    (creditOrder.statutorySuretyship grantedCredit 120).established ∧
    (creditOrder.statutorySuretyship {grantedCredit with kind := .financingAid} 120).established ∧
    ({creditOrder with lenderActsInOwnName := .no}.statutorySuretyship grantedCredit 120).established false ∧
    ({creditOrder with lenderActsOnOwnAccount := .no}.statutorySuretyship grantedCredit 120).established false ∧
    (creditOrder.statutorySuretyship {grantedCredit with debt.debtor := "Andere finanzierte Person"} 120).established false ∧
    (creditOrder.statutorySuretyship {grantedCredit with thisDebtActuallyAroseFromOrderedFunding := .no} 120).established false ∧
    isOpen (creditOrder.statutorySuretyship {grantedCredit with granted.atTime := orderEvent.atTime} 120) ∧
    (creditOrder.statutorySuretyship {grantedCredit with granted.atTime := orderEvent.atTime,grantAfterOrderIfAtSameTime := .yes} 120).established := by decide

private def partCollateral : MovableSecurity :=
  ⟨secured,secured.debtor,"Belegte werthaltige Sicherheit",.pledge,expiry.atTime,.yes,.yes,.yes,
    .found 100000,.found 42500,.noneSecured .yes⟩
private def partDefence : BenefitFacts :=
  { beforeExecution expiry.atTime with
    insolvency := .opened secured.debtor "Insolvenzeröffnung F9" (happened "Eröffneter Beschluss F9" 57) .yes
    security := ⟨[partCollateral],.yes,.yes⟩ }

/-- Eine nur teilweise Einrede nach § 773 Abs. 2 ordnet die gesamte Bürgschaft noch nicht Satz 1 zu. -/
theorem partial_defence_cannot_select_the_collection_route_for_an_unsegmented_amount :
    let together := {collectReview with position := ⟨partDefence,.yes⟩}
    let covered := {partDefence with liability.limits := .agreedCeiling (.found 42500) .yes}
    let coveredPart := {collectReview with position := ⟨covered,.yes⟩}
    partDefence.retainedDefence.2 = some 42500 ∧ partDefence.fullDefence.established false ∧
    isOpen ((together.maximumCollecting relevantEnd).1) ∧
    isOpen ((together.maximumDirect relevantExpiry).1) ∧
    (coveredPart.maximumCollecting (sumAt collect.completion.atTime 39000)).2 = some 39000 := by decide

/-- Zwei für dieselbe Transaktion ausdrücklich entgegengesetzte Angaben zur Handelsgeschäftseigenschaft. -/
theorem conflicting_commercial_positions_about_one_undertaking_leave_the_route_open :
    let earlier := {withBenefit with benefitBasis.review.commercial := .commercial first .yes}
    let case := {directReview with position := earlier,history := .absentAfterPromptDirectNoticeRequirement .yes}
    isOpen case.directReleased ∧ hasDispute case.directReleased ∧
    ({case with surety.commercial := .unknown}.directReleased).established := by decide

#print axioms the_principals_mandate_or_agency_and_an_independent_reason_support_release
#print axioms actual_security_replaces_release_only_in_the_proved_not_due_case
#print axioms waived_recourse_releases_the_surety_even_without_an_actual_payment
#print axioms abandonment_before_acceptance_does_not_release_a_later_surety
#print axioms expiry_without_prior_execution_defence_uses_only_the_debt_at_expiry
#print axioms statutory_collection_uses_debt_at_completion_and_requires_continuity
#print axioms unrelated_notice_or_collection_needs_an_independently_complete_file
#print axioms expiry_and_prior_defence_need_the_same_underlying_existing_and_ordered_relationship
#print axioms credit_mandate_requires_real_own_name_account_and_actual_grant_for_the_third_partys_debt
#print axioms partial_defence_cannot_select_the_collection_route_for_an_unsegmented_amount
#print axioms conflicting_commercial_positions_about_one_undertaking_leave_the_route_open

end GermanLegalLean.Verification.IndependentSuretyExpiry
