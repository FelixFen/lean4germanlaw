import GermanLegalLean.Statutes.BGB.ProhibitedRestitution

namespace GermanLegalLean.Verification.IndependentProhibitedRestitution

open GermanLegalLean.BGB

open ProhibitedRestitution
open EnrichmentClaims (Benefit BenefitKey BenefitKind Review Performance)
open EnrichmentDefences (Fulfillment)
open PerformanceBreach (Occurrence)
open SuretyAgreement (PrincipalKey)

private def payer := "Heike Dörr"
private def receiver := "Theo Augustin"
private def aim := "Gegenleistung für eine in dieser Akte als gesetzlich verbotene Zuwendung bestimmte Handlung"
private def debt : PrincipalKey := ⟨"Eingegangene bestimmte Verbindlichkeit X32","Verpflichtungsakte Y4",receiver,payer⟩
private def paymentKey : BenefitKey := ⟨"Dokumentierter Leistungsvorgang B14","Konkreter Zahlungsvorteil U50",payer,receiver⟩
private def payment : Occurrence := ⟨"Tatsächlich bewirkte Zahlung B14",52,.yes⟩
private def acceptance : Occurrence := ⟨"Annahme der tatsächlich bewirkten Leistung W37",55,.yes⟩
private def purposeAt : Occurrence := ⟨"Festgestellter Zweck bei vereinbarter Zahlung",47,.yes⟩
private def initialReceipt : Occurrence := ⟨"Tatsächlich erlangter Zahlungsvorteil U50",56,.yes⟩
private def setup (key : BenefitKey) (kind : BenefitKind) (act receipt : Occurrence) : Review :=
  ⟨⟨key,kind,receipt,.yes,.yes⟩,
    .actOfPerformance (⟨key,act,payer,receiver,.yes,.yes,.unknown⟩ : EnrichmentClaims.Performance),
    ⟨key,"",receipt.atTime,.no⟩,none,none⟩
private def actual := setup paymentKey (.money "EUR" (.found 11200)) payment initialReceipt
private def statutory (key : BenefitKey) (person : String) (act : Occurrence) (e : Evidence) : ViolationEvidence :=
  ⟨key,aim,person,act.name,act.atTime,"Gesetzliches Verbot im konkreten Rechtsverkehr, wie im Fall festgestellt",e⟩
private def ethical (key : BenefitKey) (person : String) (act : Occurrence) (e : Evidence) : ViolationEvidence :=
  ⟨key,aim,person,act.name,act.atTime,"Gute Sitten bezogen auf diese konkrete Annahme bzw. Leistung",e⟩
private def violation (key : BenefitKey) (person : String) (act : Occurrence)
    (lawfulAct moralAct : Evidence) : ViolationReview :=
  ⟨statutory key person act lawfulAct,ethical key person act moralAct⟩
private def paymentPurpose : IllegalPurpose := ⟨paymentKey,aim,purposeAt,.yes,.unknown⟩
private def acceptedPayment : AcceptanceReview :=
  ⟨actual,paymentPurpose,acceptance,.yes,violation paymentKey receiver acceptance .yes .no⟩
private def onlyAcceptance : ProhibitedPerformance :=
  ⟨acceptedPayment,violation paymentKey payer payment .no .no,.otherThanUndertaking .yes⟩
private def both : ProhibitedPerformance := {onlyAcceptance with performer.statutoryProhibition.ownRelevantViolation := .yes}
private def blank : Occurrence := {acceptance with atTime := 45}
private def anticipatory : AcceptanceReview := {
  acceptedPayment with
  accepted := blank
  recipient := violation paymentKey receiver blank .yes .no
}
private def undertakingKey : BenefitKey := {paymentKey with exchange := "Verpflichtung X32",subject := "Unmittelbar erlangte Rechtsposition X32"}
private def undertaken : Occurrence := ⟨"Konkrete Eingehung der Verbindlichkeit X32",37,.yes⟩
private def acceptedUndertaking : Occurrence := ⟨"Rechtswirksame Annahme der Erklärung X32",38,.yes⟩
private def benefitFromUndertaking : Occurrence := ⟨"Festgestellte Rechtsposition X32",39,.yes⟩
private def basisOfUndertaking := setup undertakingKey .legalPosition undertaken benefitFromUndertaking
private def undertaking : ProhibitedPerformance := ⟨⟨basisOfUndertaking,
  ⟨undertakingKey,aim,⟨"Bestimmter Zweck der Abrede",34,.yes⟩,.yes,.unknown⟩,acceptedUndertaking,.yes,
  violation undertakingKey receiver acceptedUndertaking .yes .no⟩,
  violation undertakingKey payer undertaken .yes .no,.undertaking debt .yes⟩
private def paymentLink : Fulfillment := ⟨⟨paymentKey,debt,payment,.yes⟩,.yes⟩
private def subsequent : SubsequentFulfillment := ⟨undertaking,paymentLink,.unknown⟩
private def openIssue (g : Guard) : Bool := !g.established && !g.established false

theorem the_recipient_violation_belongs_to_actual_acceptance_for_this_specific_purpose :
    (acceptedPayment.candidate 80).established ∧
    (anticipatory.candidate 80).established false ∧
    ({acceptedPayment with purpose.thisWasTheLegallyRelevantPurposeOfPerformance := .no}.candidate 80).established false ∧
    ({acceptedPayment with receiptWasByThisAcceptance := .no}.candidate 80).established false ∧
    openIssue ({acceptedPayment with recipient.statutoryProhibition.byPerson := "Fremde Person"}.candidate 80) ∧
    ({acceptedPayment with recipient := violation paymentKey receiver acceptance .no .yes}.candidate 80).established := by decide

theorem the_performers_violation_and_the_actual_nature_of_performance_are_separate_preconditions :
    (onlyAcceptance.acceptance.candidate 80).established ∧
    (onlyAcceptance.mutualBar 80).established false ∧
    (both.mutualBar 80).established ∧
    openIssue ({both with performer.statutoryProhibition.ownRelevantViolation := .unknown}.mutualBar 80) ∧
    openIssue ({both with nature := .otherThanUndertaking .no}.mutualBar 80) ∧
    (undertaking.exceptionForUndertaking 80).established ∧
    (undertaking.mutualBar 80).established false ∧
    openIssue ({undertaking with nature := .undertaking {debt with creditor := "Andere Gläubigerin"} .yes}.mutualBar 80) := by decide

theorem the_later_payment_bar_tracks_the_same_tainted_obligation_as_a_separate_legal_act :
    (subsequent.bar actual 80).established ∧
    openIssue ({subsequent with fulfillment.link.debt.obligation := "Anderer Anspruch"}.bar actual 80) ∧
    openIssue (subsequent.bar {actual with benefit.key.claimant := "Fremde Zahlende"} 80) ∧
    ({subsequent with fulfillment.madeToFulfilThisObligation := .no}.bar actual 80).established false := by decide

theorem an_applicable_later_fulfillment_bar_displaces_the_initially_supported_recovery_route :
    (onlyAcceptance.recovery (.noRelevantUndertaking .yes) 80).established ∧
    (undertaking.recovery (.noRelevantUndertaking .yes) 80).established ∧
    (both.recovery (.noRelevantUndertaking .yes) 80).established false ∧
    (onlyAcceptance.acceptance.candidate 80).established ∧
    (onlyAcceptance.recovery (.previous subsequent) 80).established false ∧
    openIssue (onlyAcceptance.recovery (.previous {subsequent with fulfillment.link.debt.obligation := "Anderer Anspruch"}) 80) ∧
    openIssue (onlyAcceptance.recovery .unknown 80) := by decide

#print axioms the_recipient_violation_belongs_to_actual_acceptance_for_this_specific_purpose
#print axioms the_performers_violation_and_the_actual_nature_of_performance_are_separate_preconditions
#print axioms the_later_payment_bar_tracks_the_same_tainted_obligation_as_a_separate_legal_act

#print axioms an_applicable_later_fulfillment_bar_displaces_the_initially_supported_recovery_route

end GermanLegalLean.Verification.IndependentProhibitedRestitution
