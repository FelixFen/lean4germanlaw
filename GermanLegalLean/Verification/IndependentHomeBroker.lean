import GermanLegalLean.Statutes.BGB.HomeBrokerCostSharing

namespace GermanLegalLean.Verification.IndependentHomeBroker

open GermanLegalLean GermanLegalLean.BGB
open HomeBrokerAgreements HomeBrokerCostSharing
open PerformanceBreach (Occurrence)

private def outstanding (g : Guard) : Bool := !g.established && !g.established false
private def inconsistent (g : Guard) : Bool := g.gaps.any (·.evidence == .disputed)
private def atOffset (n : Nat) : Tick := newLawDay + n
private def found (name : String) (n : Nat) : Occurrence := ⟨name,atOffset n,.yes⟩
private def dateOfReview := atOffset 330
private def target : PurchaseKey := ⟨"Beurkundeter Kauf H105","Rechtlich eingeordnetes Einfamilienhaus H102",
  "Käuferin T103","Verkäufer U104","Maklerin N107"⟩
private def actualPurchase := found target.contract 120
private def role : CivilIdentity.TransactionFacts := ⟨target.buyer,dateOfReview,actualPurchase,.naturalPerson,.yes,.no,.unknown,.unknown⟩
private def sale : Purchase := ⟨target,.singleFamilyHome,.yes,actualPurchase,.assessed role⟩
private def businessSale : Purchase := {sale with consumer := .assessed {role with
  predominantlyOutsideBusinessAndIndependentOccupation := .no
  actedInBusinessOrIndependentOccupation := .yes}}
private def prospect := {target with buyer := ""}
private def noPurchase : Purchase := ⟨prospect,.singleFamilyHome,.yes,⟨"Kauf steht ausdrücklich noch aus",actualPurchase.atTime,.no⟩,.given .unknown⟩
private def form : Form.DeclarationFacts := {
  readable := .yes
  declarantNamed := .yes
  declarationOnMedium := .yes
  personallyAddressed := .yes
  sufficientlyAccessibleRetention := .yes
  unchangedReproduction := .yes}
private def evidence (intention : PurchaseKey) (agreement sender recipient label : String) (issued seen : Nat) : TextDeclaration :=
  ⟨intention,agreement,sender,recipient,found label issued,
    some (.assessed ⟨label,recipient,⟨atOffset issued,atOffset seen,.yes,.yes⟩,.yes⟩),form,.yes⟩
private def base := "Nämliche rechtlich geprüfte Preis- und Vergütungsbasis H110"
private def commission (intention : PurchaseKey) (side : Side) (offset cents : Nat) : Contract :=
  let customer := side.person intention
  let id := "Auftragskennzeichen H111 · " ++ customer
  let eventContext := s!" · {customer} · Aktenzeit {offset}"
  let offer := evidence intention id intention.broker customer ("E-Mail-Antrag H112" ++ eventContext) offset (offset+5)
  let accept := evidence intention id customer intention.broker ("Zurechenbare Annahme H113" ++ eventContext) (offset+8) (offset+11)
  ⟨intention,id,side,found ("Belegte Mandatsannahme H114" ++ eventContext) (offset+11),
    ⟨id,found ("Entstehung des Maklerverhältnisses H115" ++ eventContext) (offset+11),.yes⟩,
    .declarations offer accept false .unknown .yes,.paid (.found cents) base .yes,.yes⟩
private def orderToSell := commission target .seller 24 900000
private def buyer := commission target .buyer 17 450000
private def pair : Pair := ⟨buyer,commission target .seller 24 450000,base,.yes⟩
private def alternateSeller := commission target .seller 63 450000
private def pendingEstate := commission prospect .seller 24 450000
private def sharing : CostSharing := ⟨target,orderToSell,"Erstattungsvereinbarung H122",found "Eingang der Erstattungsannahme H123" 137,
  ⟨"Erstattungsvereinbarung H122",found "Entstehung des abhängig geprüften Kaufnebenkostenverhältnisses H124" 137,.yes⟩,
  .originalCustomer,.yes,.yes,.found 450000,.found 450000,.yes⟩
private def chargeToBroker := {sharing with recipient := .broker}
private def confirmedPayment : Fulfilment := ⟨target,orderToSell.id,target.seller,target.broker,
  found "Zugerechnete Zahlung des vollen Ursprungssaldos H125" 180,.found 900000,.found 900000,.yes,.yes,.yes,.unknown⟩
private def proof : EvidenceOfPayment := ⟨target,orderToSell.id,confirmedPayment.payment.name,target.seller,target.buyer,
  found "Tatsächliche Vorlage des Zahlungsnachweises beim Käufer H126" 197,.yes,.unknown⟩
private def proven := PaymentFile.payment confirmedPayment (some proof)
private def waiver : Remission := ⟨target,target.broker,target.seller,orderToSell.id,
  found "Wirksamer Erlassvertrag über einen Teil der Vergütung H128" 160,.yes,.found 100000⟩
private def initialBalance (grant : Remission) (creditor debtor relation : String) (amount : Nat) : FeeReference :=
  ⟨target,creditor,debtor,relation,grant.granted.name,grant.granted.atTime,.found amount,.yes⟩
private def feeBefore := initialBalance waiver target.broker target.seller orderToSell.id 900000
private def reimbursementBefore := initialBalance waiver target.seller target.buyer sharing.obligation 450000
private def directBefore := initialBalance waiver target.broker target.buyer sharing.obligation 450000
private def afterWaiver : Fulfilment := {confirmedPayment with paidCents := .found 800000, outstandingAtPaymentCents := .found 800000}
private def actualMandate : BrokerFees.Mandate :=
  ⟨⟨buyer.id,target.broker,target.buyer,some target.seller,target.contract⟩,
    buyer.engagement,.mediateConclusion,.otherContract,.yes,.yes⟩
private def disallowed : BrokerFees.DualService := .record actualMandate.key target.seller
  (found "Vertragswidrige konkrete Tätigkeit für die Gegenpartei H130" 82) .yes .yes .unknown .yes

set_option maxRecDepth 28000
set_option maxHeartbeats 95000000

theorem text_form_applies_to_a_prospective_covered_purchase_and_does_not_inherit_the_consumer_limitation :
    (pendingEstate.formRequired noPurchase dateOfReview).established ∧
    (pendingEstate.textForm noPurchase dateOfReview).established ∧
    (noPurchase.consumerScope dateOfReview buyerSource).established false ∧
    (buyer.textForm businessSale dateOfReview).established ∧
    ( {buyer with form := .orallyOnly .yes}.invalidForForm businessSale dateOfReview).established ∧
    (pair.equalAmounts businessSale dateOfReview).established false ∧
    (buyer.formRequired {sale with propertyKind := .other} dateOfReview).established false ∧
    outstanding (buyer.formRequired {sale with propertyKind := .unknown} dateOfReview) := by decide +kernel

theorem the_brokerage_origin_and_the_actual_purpose_of_the_purchase_have_independent_linkages :
    ( {buyer with transition.origin.atTime := newLawDay-1}.formRequired sale dateOfReview).established false ∧
    ( {buyer with transition.origin.atTime := newLawDay}.formRequired sale dateOfReview).established ∧
    inconsistent ({sale with consumer := .assessed {role with act.atTime := buyer.engagement.atTime}}.consumerScope dateOfReview buyerSource) ∧
    inconsistent ({sale with consumer := .assessed {role with party := target.seller}}.consumerScope dateOfReview buyerSource) ∧
    (sale.consumerScope dateOfReview buyerSource).established := by decide +kernel

theorem free_work_on_one_proven_side_bars_the_paid_promise_but_allows_neither_an_unproven_free_side_nor_an_unrelated_deal :
    let unpaid := {pair with buyer.terms := .free .yes}
    (pair.equalAmounts sale dateOfReview).established ∧
    (unpaid.paidDespiteFreeSide sale dateOfReview).established ∧
    (unpaid.invalidForAllocation unpaid.seller sale dateOfReview).established ∧
    (unpaid.invalidForAllocation unpaid.buyer sale dateOfReview).established false ∧
    outstanding ({pair with buyer.terms := .unknown}.paidDespiteFreeSide sale dateOfReview) ∧
    ( {unpaid with seller.transaction.property := "Geschäft über anderes Grundstück"}.paidDespiteFreeSide sale dateOfReview).established false ∧
    (buyer.forfeitureUnder654 sale dateOfReview actualMandate disallowed).established := by decide +kernel

theorem different_successive_seller_contracts_sharing_a_label_keep_separate_validity :
    let uneven := {pair with seller := orderToSell}
    (uneven.seller.textForm sale dateOfReview).established ∧
    (alternateSeller.textForm sale dateOfReview).established ∧
    uneven.seller.engagement.atTime ≠ alternateSeller.engagement.atTime ∧
    ( {uneven with seller := alternateSeller}.equalAmounts sale dateOfReview).established ∧
    (uneven.invalidForAllocation alternateSeller sale dateOfReview).established false ∧
    (uneven.invalidForAllocation uneven.seller sale dateOfReview).established := by decide +kernel

theorem explicit_gratuitous_original_brokerage_makes_a_positive_retained_share_and_mature_payment_disputed :
    let freeOrigin := {sharing with original.terms := .free .yes}
    (freeOrigin.original.terms.isFree ownShareSource).established ∧
    inconsistent (freeOrigin.wouldBeEffective sale dateOfReview) ∧
    outstanding (freeOrigin.wouldBeEffective sale dateOfReview) ∧
    (freeOrigin.maturity sale dateOfReview proven).2 = none := by decide +kernel

theorem the_authorized_collection_and_proof_must_be_bound_to_the_specific_fee_and_recipient :
    let receivedByAppointee := {confirmedPayment with collectedBy := "Für den Makler rechtswirksam empfangsberechtigte Dritte"}
    (sharing.maturity sale dateOfReview (.payment receivedByAppointee (some proof))).2 = some proof.presentation.atTime ∧
    (sharing.maturity sale dateOfReview (.payment {receivedByAppointee with entitledRecipientOfTheSpecificPayment := .no} (some proof))).2 = none ∧
    (sharing.maturity sale dateOfReview (.payment {confirmedPayment with paidCents := .found 700000} (some proof))).2 = none ∧
    outstanding (sharing.maturity sale dateOfReview (.payment confirmedPayment (some {proof with receivedBy := target.seller}))).1 ∧
    outstanding (sharing.maturity sale dateOfReview (.payment confirmedPayment none)).1 ∧
    (sharing.maturity sale dateOfReview (.payment confirmedPayment (some {proof with
      presentation := found "Nachweis irrtümlich vor Zahlung" 178}))).2 = none ∧
    (sharing.maturity sale dateOfReview (.payment confirmedPayment (some {proof with
      presentation.atTime := confirmedPayment.payment.atTime}))).2 = none := by decide +kernel

theorem an_alleged_fulfilment_before_the_purchase_needs_its_own_legal_basis :
    let early := {sharing with
      signature := found "Frühere Unterzeichnung der simulierten Übernahme H134" 52
      transition.origin := found "Frühere Entstehung des Nebenverhältnisses H135" 52}
    let earlyPayment := {confirmedPayment with payment := found "Vor dem Kauf gezahlter Betrag H136" 61}
    let earlyProof := {proof with
      paymentName := earlyPayment.payment.name
      presentation := found "Frühe Zahlung beim Nichtauftraggeber nachgewiesen H137" 65}
    outstanding (early.maturity sale dateOfReview (.payment earlyPayment (some earlyProof))).1 ∧
    (early.maturity sale dateOfReview (.payment earlyPayment (some earlyProof))).2 = none ∧
    earlyProof.presentation.atTime < sale.conclusion.atTime := by decide +kernel

theorem the_revised_original_balance_and_the_alternative_recipient_are_specific_to_the_same_waiver :
    (sharing.linkedRemission sale dateOfReview waiver feeBefore reimbursementBefore).2 = some 350000 ∧
    (chargeToBroker.linkedRemission sale dateOfReview waiver feeBefore directBefore).2 = some 350000 ∧
    outstanding (chargeToBroker.maturityAfterRemission sale dateOfReview waiver feeBefore reimbursementBefore afterWaiver proof).1 ∧
    (chargeToBroker.maturityAfterRemission sale dateOfReview waiver feeBefore directBefore afterWaiver proof).2 =
      some proof.presentation.atTime ∧
    inconsistent (chargeToBroker.maturityAfterRemission sale dateOfReview waiver feeBefore directBefore confirmedPayment proof).1 ∧
    (chargeToBroker.maturityAfterRemission sale dateOfReview waiver feeBefore directBefore
      {afterWaiver with payment.atTime := waiver.granted.atTime} proof).2 = none := by decide +kernel

theorem a_waiver_cannot_reuse_the_identifier_of_a_differently_timed_agreement :
    let wronglyLabelled := {waiver with granted.name := sharing.signature.name}
    let own := initialBalance wronglyLabelled target.broker target.seller orderToSell.id 900000
    let transfer := initialBalance wronglyLabelled target.seller target.buyer sharing.obligation 450000
    sharing.signature.atTime < wronglyLabelled.granted.atTime ∧
    inconsistent (sharing.linkedRemission sale dateOfReview wronglyLabelled own transfer).1 ∧
    (sharing.linkedRemission sale dateOfReview wronglyLabelled own transfer).2 = none ∧
    (sharing.maturityAfterRemission sale dateOfReview wronglyLabelled own transfer afterWaiver proof).2 = none := by decide +kernel

theorem payment_at_the_purchase_marker_uses_the_proved_order_and_the_late_actual_proof :
    let onPurchase := {confirmedPayment with payment.atTime := sale.conclusion.atTime}
    outstanding (sharing.maturity sale dateOfReview (.payment onPurchase (some proof))).1 ∧
    (sharing.maturity sale dateOfReview (.payment {onPurchase with paymentAfterPurchaseIfAtSameTime := .yes} (some proof))).2 =
      some proof.presentation.atTime ∧
    (sharing.maturity sale dateOfReview (.payment {onPurchase with paymentAfterPurchaseIfAtSameTime := .no} (some proof))).1.established false :=
  by decide +kernel

#print axioms payment_at_the_purchase_marker_uses_the_proved_order_and_the_late_actual_proof
#print axioms text_form_applies_to_a_prospective_covered_purchase_and_does_not_inherit_the_consumer_limitation
#print axioms the_brokerage_origin_and_the_actual_purpose_of_the_purchase_have_independent_linkages
#print axioms free_work_on_one_proven_side_bars_the_paid_promise_but_allows_neither_an_unproven_free_side_nor_an_unrelated_deal
#print axioms different_successive_seller_contracts_sharing_a_label_keep_separate_validity
#print axioms explicit_gratuitous_original_brokerage_makes_a_positive_retained_share_and_mature_payment_disputed
#print axioms the_authorized_collection_and_proof_must_be_bound_to_the_specific_fee_and_recipient
#print axioms an_alleged_fulfilment_before_the_purchase_needs_its_own_legal_basis
#print axioms the_revised_original_balance_and_the_alternative_recipient_are_specific_to_the_same_waiver
#print axioms a_waiver_cannot_reuse_the_identifier_of_a_differently_timed_agreement

end GermanLegalLean.Verification.IndependentHomeBroker
