import GermanLegalLean.Statutes.BGB.HomeBrokerCostSharing

namespace GermanLegalLean.BGB.HomeBrokerAgreementCases

open HomeBrokerAgreements
open HomeBrokerCostSharing (CostSharing Fulfilment EvidenceOfPayment PaymentFile ownShareSource dueSource copiedSource)
open PerformanceBreach (Occurrence)

private def dateTick (offset : Nat) : Tick := newLawDay + offset
private def event (name : String) (offset : Nat) : Occurrence := ⟨name,dateTick offset,.yes⟩
private def observedAt := dateTick 150
private def sale : PurchaseKey := ⟨"Kauf Wohnung HW7","Eigentumswohnung HW7","Awa","Bülent","Sahar"⟩
private def signed := event sale.contract 40
private def buyerStatus : CivilIdentity.TransactionFacts := ⟨sale.buyer,observedAt,signed,.naturalPerson,.yes,.no,.unknown,.unknown⟩
private def privatePurchase : Purchase := ⟨sale,.flat,.yes,signed,.assessed buyerStatus⟩
private def businessStatus : CivilIdentity.TransactionFacts := {
  buyerStatus with
  predominantlyOutsideBusinessAndIndependentOccupation := .no
  actedInBusinessOrIndependentOccupation := .yes
}
private def businessPurchase : Purchase := {privatePurchase with consumer := .assessed businessStatus}
private def noInterpretation (g : Guard) : Bool := !g.established && !g.established false
private def contradictory (g : Guard) : Bool := g.gaps.any (·.evidence == .disputed)
private def durable : Form.DeclarationFacts := {
  readable := .yes
  declarantNamed := .yes
  declarationOnMedium := .yes
  personallyAddressed := .yes
  sufficientlyAccessibleRetention := .yes
  unchangedReproduction := .yes
}

private def document (transaction : PurchaseKey) (id sender recipient label : String) (sent seen : Nat) : TextDeclaration :=
  ⟨transaction,id,sender,recipient,event label sent,
    some (.assessed ⟨label,recipient,⟨dateTick sent,dateTick seen,.yes,.yes⟩,.yes⟩),durable,.yes⟩

private def basis := "Gemeinsame Bruttovergütung für Eigentumswohnung HW7"
private def feeFor (side : Side) (cents : Nat) (ref : PurchaseKey := sale) (offset : Nat := 0) : Contract :=
  let party := side.person ref
  let id := "Auftrag " ++ party
  let atTime := s!" bei {offset}"
  let first := document ref id ref.broker party (id ++ " Angebot" ++ atTime) (offset + 4) (offset + 6)
  let second := document ref id party ref.broker (id ++ " Annahme" ++ atTime) (offset + 9) (offset + 11)
  ⟨ref,id,side,event (id ++ " Vertragsschluss" ++ atTime) (offset + 11),
    ⟨id,event (id ++ " Entstehung" ++ atTime) (offset + 11),.yes⟩,
    .declarations first second false .unknown .yes,.paid (.found cents) basis .yes,.yes⟩
private def buyer := feeFor .buyer 400000
private def seller := feeFor .seller 400000
private def paired : Pair := ⟨buyer,seller,basis,.yes⟩
private def old : Contract := {
  buyer with
  transition.origin := ⟨"Rechtsverhältnis 22. Dezember",newLawDay - 240,.yes⟩
}
private def unidentifiedPlan := {sale with buyer := ""}
private def sellerBeforeSale := feeFor .seller 400000 unidentifiedPlan
private def pendingProperty : Purchase :=
  ⟨unidentifiedPlan,.flat,.yes,⟨"Noch keine konkrete Kaufvertragsbeurkundung",dateTick 40,.no⟩,.given .unknown⟩
private def invalidRecord (c : Contract) (file : FormRecord) : Contract := {c with form := file}
private def rewriteSecond (f : TextDeclaration → TextDeclaration) (c : Contract) : Contract :=
  match c.form with
  | .declarations first second fromSide order completeness =>
    {c with form := .declarations first (f second) fromSide order completeness}
  | _ => c
private def incorrectAccess (c : Contract) : Contract :=
  rewriteSecond (fun d => {d with recipient := "Fremder Adressat"}) c
private def unstableMedium (c : Contract) : Contract :=
  rewriteSecond (fun d => {d with form.unchangedReproduction := .no}) c

private def release : Remission :=
  ⟨sale,sale.broker,sale.seller,seller.id,event "Bewirkter Erlass des Maklers" 76,.yes,.found 100000⟩
private def beforeRelease (creditor debtor obligation : String) (amount : Nat) : FeeReference :=
  ⟨sale,creditor,debtor,obligation,release.granted.name,release.granted.atTime,.found amount,.yes⟩
private def sellerBalance := beforeRelease sale.broker sale.seller seller.id 400000
private def buyerBalance := beforeRelease sale.broker sale.buyer buyer.id 400000
private def clause : NoRemissionClause :=
  ⟨sale,buyer.id,event "Klausel gegen die Erlasswirkung" 15,.yes⟩
private def originalContract := feeFor .seller 800000
private def sharing : CostSharing :=
  ⟨sale,originalContract,"Kostenerstattung an Verkaufende",event "Verpflichtung zur hälftigen Erstattung" 70,
    ⟨"Kostenerstattung an Verkaufende",event "Entstehung der Erstattungsabrede" 70,.yes⟩,
    .originalCustomer,.yes,.yes,.found 400000,.found 400000,.yes⟩
private def excessSharing : CostSharing := {
  sharing with
  otherSideAmountCents := .found 500000
  originalOwnAmountCents := .found 300000
}
private def actualPaid : Fulfilment :=
  ⟨sale,originalContract.id,sale.seller,sale.broker,event "Abgerechneter Maklerlohn" 100,
    .found 800000,.found 800000,.yes,.yes,.yes,.unknown⟩
private def actualProof : EvidenceOfPayment :=
  ⟨sale,originalContract.id,actualPaid.payment.name,sale.broker,sale.buyer,event "Zahlungsnachweis zugestellt" 120,.yes,.unknown⟩
private def received : PaymentFile := .payment actualPaid (some actualProof)
private def sharingRelease : Remission := {release with forgivenCents := .found 200000}
private def reversedPurchase : Purchase := {
  privatePurchase with
  conclusion := event sale.contract 130
  consumer := .assessed {buyerStatus with act := event sale.contract 130}
}
private def contradictedSharing : CostSharing := {sharing with original.terms := .free .yes}
private def originalAtRelease := beforeRelease sale.broker sale.seller originalContract.id 800000
private def transferAtRelease := beforeRelease sale.seller sale.buyer sharing.obligation 400000
private def aliasRelease : Remission := {sharingRelease with granted.name := sharing.signature.name}
private def renameBalance (f : FeeReference) : FeeReference := {f with balanceBeforeEvent := aliasRelease.granted.name}
private def paymentAfterRelease : Fulfilment := {
  actualPaid with
  paidCents := .found 600000
  outstandingAtPaymentCents := .found 600000
}
private def sourceMandate : BrokerFees.Mandate :=
  ⟨⟨buyer.id,sale.broker,sale.buyer,some sale.seller,sale.contract⟩,buyer.engagement,
    .mediateConclusion,.otherContract,.yes,.yes⟩
private def prohibitedSideWork : BrokerFees.DualService :=
  .record sourceMandate.key sale.seller (event "Vertragswidrige Tätigkeit für Gegenseite" 30) .yes .yes .unknown .yes

set_option maxRecDepth 17000
set_option maxHeartbeats 35000000

theorem prospective_sale_and_an_actual_purchase_by_a_business_both_need_text_form :
    (sellerBeforeSale.formRequired pendingProperty observedAt).established ∧
    (sellerBeforeSale.textForm pendingProperty observedAt).established ∧
    (buyer.textForm businessPurchase observedAt).established ∧
    (invalidRecord buyer (.orallyOnly .yes) |>.invalidForForm businessPurchase observedAt).established ∧
    (privatePurchase.consumerScope observedAt buyerSource).established ∧
    (businessPurchase.consumerScope observedAt buyerSource).established false ∧
    (paired.equalAmounts businessPurchase observedAt).established false := by decide

theorem access_to_the_exact_declaration_and_the_durable_medium_are_each_required :
    (buyer.textForm privatePurchase observedAt).established ∧
    (unstableMedium buyer |>.invalidForForm privatePurchase observedAt).established ∧
    noInterpretation (incorrectAccess buyer |>.invalidForForm privatePurchase observedAt) ∧
    noInterpretation (rewriteSecond (fun d => {d with form.sufficientlyAccessibleRetention := .unknown}) buyer
      |>.textForm privatePurchase observedAt) := by decide

theorem later_purchase_does_not_change_the_version_of_an_older_brokerage_relation :
    privatePurchase.conclusion.atTime > newLawDay ∧
    (old.formRequired privatePurchase observedAt).established false ∧
    (({buyer with transition.origin.atTime := newLawDay}).formRequired privatePurchase observedAt).established ∧
    noInterpretation ({buyer with transition.relation := "Fremdes altes Mandat"}.formRequired privatePurchase observedAt) := by decide

theorem inequality_and_a_paid_promise_against_a_free_side_are_different_reasons_for_ineffectiveness :
    let unequal := {paired with seller := feeFor .seller 510000}
    let free := {paired with buyer.terms := .free .yes}
    let replaced := feeFor .seller 400000 sale 20
    (paired.equalAmounts privatePurchase observedAt).established ∧
    (unequal.invalidForAllocation unequal.buyer privatePurchase observedAt).established ∧
    (unequal.invalidForAllocation unequal.seller privatePurchase observedAt).established ∧
    (replaced.textForm privatePurchase observedAt).established ∧
    (unequal.invalidForAllocation replaced privatePurchase observedAt).established false ∧
    (free.paidDespiteFreeSide privatePurchase observedAt).established ∧
    (free.invalidForAllocation free.seller privatePurchase observedAt).established ∧
    (free.invalidForAllocation free.buyer privatePurchase observedAt).established false ∧
    noInterpretation ({paired with seller.terms := .unknown}.equalAmounts privatePurchase observedAt) := by decide

theorem waiver_of_one_exact_claim_benefits_the_other_and_a_derogating_clause_is_prohibited :
    (paired.linkedRemission privatePurchase observedAt .buyer release sellerBalance buyerBalance).2 = some 300000 ∧
    (paired.linkedRemission privatePurchase observedAt .buyer {release with originalObligation := "Fremdforderung"}
      sellerBalance buyerBalance).2 = none ∧
    (paired.linkedRemission privatePurchase observedAt .buyer release sellerBalance
      {buyerBalance with valuationTime := release.granted.atTime - 1}).2 = none ∧
    (paired.protectsRemission privatePurchase observedAt .buyer clause).established ∧
    (buyer.forfeitureUnder654 businessPurchase observedAt sourceMandate prohibitedSideWork).established := by decide

theorem sufficient_retained_share_and_full_original_payment_and_correct_proof_are_separate :
    (sharing.wouldBeEffective privatePurchase observedAt).established ∧
    contradictory (contradictedSharing.wouldBeEffective privatePurchase observedAt) ∧
    (contradictedSharing.maturity privatePurchase observedAt received).2 = none ∧
    (excessSharing.wouldBeEffective privatePurchase observedAt).established false ∧
    (sharing.maturity privatePurchase observedAt received).2 = some actualProof.presentation.atTime ∧
    noInterpretation (sharing.maturity reversedPurchase observedAt received).1 ∧
    (sharing.maturity privatePurchase observedAt (.payment actualPaid none)).2 = none ∧
    (sharing.maturity privatePurchase observedAt (.payment {actualPaid with paidCents := .found 400000} (some actualProof))).2 = none ∧
    (sharing.maturity privatePurchase observedAt (.payment actualPaid (some {actualProof with paymentName := "Andere Zahlung"}))).2 = none ∧
    (sharing.maturity privatePurchase observedAt (.payment actualPaid (some {actualProof with presentation.atTime := actualPaid.payment.atTime}))).2 = none ∧
    (sharing.maturity privatePurchase observedAt (.payment actualPaid (some
      {actualProof with presentation.atTime := actualPaid.payment.atTime,presentedAfterPaymentIfAtSameTime := .yes}))).2 = some actualPaid.payment.atTime := by decide

theorem remission_changes_the_reimbursement_and_the_proved_amount_used_for_maturity :
    (sharing.linkedRemission privatePurchase observedAt sharingRelease originalAtRelease transferAtRelease).2 = some 200000 ∧
    (sharing.maturityAfterRemission privatePurchase observedAt sharingRelease originalAtRelease transferAtRelease paymentAfterRelease actualProof).2 =
      some actualProof.presentation.atTime ∧
    contradictory (sharing.maturityAfterRemission privatePurchase observedAt sharingRelease originalAtRelease transferAtRelease actualPaid actualProof).1 ∧
    contradictory (sharing.linkedRemission privatePurchase observedAt aliasRelease
      (renameBalance originalAtRelease) (renameBalance transferAtRelease)).1 ∧
    (sharing.protectsRemission privatePurchase observedAt {clause with obligation := sharing.obligation}).established := by decide

private def prefixId := "home-broker-"
private def finding (p : Purchase) (id source message : String) (g : Guard) (effectAt : Option Tick := none) : Branch String :=
  ⟨prefixId ++ id,[source],s!"{p.key.contract} · {p.key.property}",message,g,effectAt⟩

private def explainForm (id story : String) (c : Contract := buyer) (p : Purchase := privatePurchase) : PackageCase :=
  ⟨prefixId ++ id,story,[
    finding p "form-required" formSource "Der Maklervertrag fällt unter das gesetzliche Textformgebot."
      (c.formRequired p observedAt),
    finding p "form-compliant" formSource "Beide konkreten Vertragserklärungen erfüllen die erforderliche Textform."
      (c.textForm p observedAt),
    finding p "void-for-form" formSource "Die bezeichnete Maklervereinbarung ist wegen belegten Verstoßes gegen die Textform unwirksam."
      (c.invalidForForm p observedAt),
    finding p "consumer-purchase" buyerSource "Für den konkret beobachteten Kauf gelten die Regeln der §§ 656c und 656d über die Maklerkosten."
      (p.consumerScope observedAt buyerSource)
  ],some observedAt,[],[]⟩

private def twoContracts (id story : String) (pair : Pair := paired) (p : Purchase := privatePurchase)
    (candidate : Side := .buyer) (r : Option Remission := none)
    (dual : BrokerFees.DualService := .confirmedAbsentOfProhibitedWork .yes) : PackageCase :=
  let assessed := if candidate == .buyer then pair.buyer else pair.seller
  let (waived,remain) := match r with
    | some event => pair.linkedRemission p observedAt .buyer event sellerBalance buyerBalance
    | none => (BrokerFees.gap releaseSource "Ein Erlass ist in dieser Variante nicht als Ereignis untersucht",none)
  ⟨prefixId ++ id,story,[
    finding p "two-equal" equalSource "Beide ursprünglichen im Verbraucherkauf versprochenen Maklervergütungen sind gleich hoch."
      (pair.equalAmounts p observedAt),
    finding p "paid-with-free-side" freeSource "Der anderen Seite ist ein Lohnversprechen wegen der für eine Seite vereinbarten Unentgeltlichkeit verwehrt."
      (pair.paidDespiteFreeSide p observedAt),
    finding p "agreement-ineffective" invalidSource "Gerade die geprüfte Vereinbarung weicht von der gesetzlichen Kostenverteilung ab und ist unwirksam."
      (pair.invalidForAllocation assessed p observedAt),
    finding p "waiver" releaseSource
      (remain.elim "Auswirkung des Erlasses auf die bezeichnete offene Forderung bleibt zu prüfen."
        fun amount => s!"Nach dem Erlass bleibt die andere konkret geprüfte Vergütung in Höhe von {amount} Cent offen.") waived,
    finding p "no-alternative-waiver" protectionSource "Die Klausel darf die gesetzliche Wirkung des Erlasses für die andere Seite nicht ausschließen."
      (pair.protectsRemission p observedAt .buyer clause),
    finding p "particular-prohibited-service" forfeitureSource "Ein tatsächlich zugeordneter §-654-Verstoß kann trotz betragsgleicher Lohnvereinbarungen den Anspruch sperren."
      (pair.buyer.forfeitureUnder654 p observedAt sourceMandate dual)
  ],some observedAt,[],[]⟩

private def oneContract (id story : String) (c : CostSharing := sharing) (history : PaymentFile := received)
    (p : Purchase := privatePurchase) (withRemission : Bool := false) : PackageCase :=
  let (charged,when) := c.maturity p observedAt history
  let (waived,after) := if withRemission then
      c.linkedRemission p observedAt sharingRelease originalAtRelease transferAtRelease
    else (BrokerFees.gap copiedSource "Ein Erlass ist in dieser Variante nicht als Ereignis untersucht",none)
  let analyzed := if withRemission then
      match history with
      | .payment pmt (some evidence) =>
        c.maturityAfterRemission p observedAt sharingRelease originalAtRelease transferAtRelease pmt evidence
      | _ => (Guard.bottom,none)
    else (charged,when)
  ⟨prefixId ++ id,story,[
    finding p "obligation-valid" ownShareSource "Die andere Seite kann nach dieser Zuordnung zur Zahlung verpflichtet sein."
      (c.wouldBeEffective p observedAt),
    finding p "claim-mature" dueSource "Die zugeordnete Forderung ist nach Zahlung des Auftraggebers und ordnungsgemäßem Nachweis fällig."
      analyzed.1 analyzed.2,
    finding p "corresponding-remission" copiedSource
      (after.elim "Die Wirkung des konkret geprüften Erlasses steht noch offen."
        fun amount => s!"Die andere Seite schuldet im Erlassfall noch {amount} Cent.") waived,
    finding p "mandatory-remission-effect" copiedSource "Die konkrete Abrede darf gesetzliche Wirkung des Erlasses nicht ausschließen."
      (c.protectsRemission p observedAt {clause with obligation := c.obligation})
  ],some observedAt,[],[]⟩

def package : Package := ⟨"home-broker-agreements","Textform und Verteilung des Maklerlohns für Wohnimmobilien nach §§ 656a–656d BGB",[
  explainForm "form-consumer" "Der Verbraucherkauf und beide formgerecht belegten Erklärungen stehen fest.",
  explainForm "business-buyer-needs-form" "Der überwiegend berufliche Zweck des konkreten Käufers ändert nichts an der benötigten Textform." buyer businessPurchase,
  explainForm "business-buyer-oral-invalid" "Für den betrieblichen Käufer steht eine ausschließlich mündliche Vereinbarung fest."
    (invalidRecord buyer (.orallyOnly .yes)) businessPurchase,
  explainForm "seller-before-purchase" "Der Verkäufer erteilt den formgerechten Auftrag für die vermarktete Wohnung. Ein Käufer und Kaufvertrag sind noch nicht bestimmt."
    sellerBeforeSale pendingProperty,
  explainForm "wrong-recipient" "Die zugängliche Erklärung ist an eine andere Person gerichtet." (incorrectAccess buyer),
  explainForm "no-durable-copy" "Die korrekt zugeordnete zweite Erklärung kann nach der Fallfeststellung nicht unverändert wiedergegeben werden."
    (unstableMedium buyer),
  explainForm "old-brokerage" "Das relevante Maklerverhältnis entstand vor dem 23. Dezember 2020. Der Kauf liegt danach." old,
  explainForm "not-a-home" "Der Kauf betrifft rechtlich weder Wohnung noch Einfamilienhaus." buyer {privatePurchase with propertyKind := .other},
  explainForm "mixed-purpose-open" "Über den überwiegenden Zweck des Käufers am Kaufzeitpunkt fehlen Angaben."
    buyer {privatePurchase with consumer := .given .unknown},
  twoContracts "equal-and-released" "Käufer und Verkäufer versprechen jeweils 4.000 Euro. Der belegte Teilerlass in Höhe von 1.000 Euro betrifft die Forderung gegen den Verkäufer."
    (r := some release),
  twoContracts "unequal" "Für dieselbe Wohnung werden 4.000 Euro und 5.100 Euro versprochen."
    {paired with seller := feeFor .seller 510000},
  twoContracts "paid-despite-free" "Für die Käuferin ist wirksam Unentgeltlichkeit vereinbart. Die andere Seite verspricht einen Maklerlohn."
    {paired with buyer.terms := .free .yes} (candidate := .seller),
  twoContracts "unknown-second-fee" "Die zweite Vergütung ist unbekannt. Eine unentgeltliche Vereinbarung steht für keine Seite fest."
    {paired with seller.terms := .unknown},
  twoContracts "different-remitted-claim" "Der Erlass bezieht sich auf eine andere Forderung."
    (r := some {release with originalObligation := "Andere Forderung"}),
  twoContracts "dual-service-forbidden" "Ungeachtet gleicher Ausgangsvergütungen verstößt eine bestimmte Tätigkeit für die Gegenseite gegen den konkreten Maklervertrag."
    (dual := prohibitedSideWork),
  twoContracts "both-contracts-no-consumer" "Die Maklerkosten sind gleich hoch. Der konkrete Käufer handelt überwiegend beruflich." paired businessPurchase,
  oneContract "transferred-and-proved" "Nur der Verkäufer hat den Makler beauftragt. Bei 4.000 Euro Eigenanteil und 4.000 Euro Erstattung sind die ursprüngliche Zahlung und ihr Nachweis zeitlich gesondert belegt.",
  oneContract "transfer-too-large" "Die übernehmende Seite soll 5.000 Euro tragen. Beim ursprünglichen Auftraggeber verbleiben 3.000 Euro." excessSharing,
  oneContract "free-contract-with-asserted-share" "Der alleinige Auftrag ist unentgeltlich. Eine andere Akte behauptet gleichzeitig eine positive Pflicht des Auftraggebers." contradictedSharing,
  oneContract "payment-before-success" "Die Zahlung und ihr Nachweis sind vor dem feststehenden späteren Kauf erfasst. Eine besondere Vorauszahlungsgrundlage ist nicht belegt."
    sharing received reversedPurchase,
  oneContract "only-payment" "Die vollständige Zahlung liegt vor. Ein dafür erbrachter Nachweis ist noch offen." sharing (.payment actualPaid none),
  oneContract "partial-payment" "Auf die unverminderte ursprüngliche Maklerforderung von 8.000 Euro sind erst 4.000 Euro gezahlt." sharing
    (.payment {actualPaid with paidCents := .found 400000} (some actualProof)),
  oneContract "wrong-payment-proof" "Die vorgelegte Bescheinigung stammt zu einer anderen Zahlung."
    sharing (.payment actualPaid (some {actualProof with paymentName := "Andere Zahlung"})),
  oneContract "same-time-order-open" "Erfüllung und Nachweis liegen an derselben Zeitmarke. Ihre Reihenfolge steht noch nicht fest."
    sharing (.payment actualPaid (some {actualProof with presentation.atTime := actualPaid.payment.atTime})),
  oneContract "remitted-and-proved" "Der Makler erlässt nach der Übernahmeabrede 2.000 Euro. Die verbleibende Ursprungszahlung und ihr gesonderter Nachweis sind belegt."
    sharing (.payment paymentAfterRelease (some actualProof)) (withRemission := true),
  oneContract "remission-ledgers-disagree" "Die bezahlte Betragsakte ordnet 8.000 Euro als offene Schuld ein, obwohl für genau diese Forderung ein Erlass von 2.000 Euro belegt ist."
    sharing received (withRemission := true)
]⟩

end GermanLegalLean.BGB.HomeBrokerAgreementCases
