import GermanLegalLean.Statutes.BGB.UnauthorizedEnrichment
import GermanLegalLean.Statutes.BGB.ProhibitedRestitution

namespace GermanLegalLean.BGB.EnrichmentSpecialCases

open UnauthorizedEnrichment ProhibitedRestitution
open EnrichmentClaims (Benefit BenefitKey BenefitKind Review)
open EnrichmentDefences (Fulfillment)
open SuretyAgreement (PrincipalKey)
open PerformanceBreach (Occurrence)

private def event (name : String) (time : Tick) : Occurrence := ⟨name,time,.yes⟩
private def asOf : Tick := 90
private def openGuard (condition : Guard) : Bool := !condition.established && !condition.established false

private def disposalKey : DispositionKey := ⟨"Übergabe A6","Säge A6","Lian","Maja"⟩
private def disposal : Disposition := ⟨disposalKey,event disposalKey.disposition 20,
  ⟨.disposition disposalKey 20,event "Belegte spätere Genehmigung" 45,20,.yes⟩,
  .yes,.yes,.yes,.no,.yes⟩
private def proceeds : DispositionGain := ⟨disposalKey,
  ⟨⟨disposalKey.disposition,"Beim Übergang erlangte 480 Euro",disposalKey.entitled,disposalKey.disposer⟩,
    .money "EUR" (.found 48000),event "Zugeordneter Zufluss des Erlöses" 23,.yes,.yes⟩,.yes⟩
private def giftNoProceeds := {proceeds with
  obtained.received.established := .no
  obtained.actuallyGainedTheIdentifiedBenefit := .no
  obtainedThroughThisDisposition := .no}
private def beneficiary : DirectLegalGain := ⟨⟨disposalKey,
  ⟨⟨disposalKey.disposition,disposalKey.subject,disposalKey.entitled,"Nino"⟩,.physicalThing,
    event "Zufluss der Säge A6" 20,.yes,.yes⟩,.yes⟩,"Eigentum an Säge A6",.yes⟩

private def creditor : PrincipalKey := ⟨"Forderung R8","Abgetretener Anspruch aus Leistung R8","Maja","Omid"⟩
private def debtPayment : PaymentToNoncreditor :=
  let received : Benefit := ⟨⟨"Zahlung R8 an früheren Gläubiger","300 Euro aus Forderung R8",creditor.creditor,"Lian"⟩,
    .money "EUR" (.found 30000),event "Zufluss Zahlung R8" 35,.yes,.yes⟩
  ⟨creditor,"Omid",event received.key.exchange 34,received,
    ⟨.performance creditor received.key 34,event "Ermittelte Wirksamkeit nach Abtretung R8" 38,35,.yes⟩,
    .yes,.yes⟩
private def foreignCreditor := {creditor with obligation := "Zweite Forderung R9"}
private def foreignDisposalKey := {disposalKey with subject := "Andere Säge A7"}
private def gratuitous := {disposal with gratuitous := .yes}

theorem performance_of_the_underlying_sale_and_opposable_disposal_have_distinct_acts_and_times :
    (proceeds.disposerMustSurrender disposal asOf).established ∧
    (proceeds.disposerMustSurrender disposal 44).established false ∧
    (proceeds.disposerMustSurrender {disposal with
      accomplishedARealDispositionOfThisSubject := .no} asOf).established false ∧
    (proceeds.disposerMustSurrender {disposal with disposerLackedPowerInThisScope := .no} asOf).established false ∧
    openGuard ({proceeds with disposition := foreignDisposalKey}.disposerMustSurrender
      {disposal with key := foreignDisposalKey} asOf) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide

theorem gratuitous_disposal_requires_a_direct_legal_advantage_for_the_identified_beneficiary :
    (beneficiary.beneficiaryMustSurrender gratuitous asOf).established ∧
    (beneficiary.beneficiaryMustSurrender disposal asOf).established false ∧
    ({beneficiary with acquiredThisLegalPositionFromTheDisposal := .no}.beneficiaryMustSurrender gratuitous asOf).established false ∧
    ({beneficiary with benefit.obtainedThroughThisDisposition := .no}.beneficiaryMustSurrender gratuitous asOf).established false ∧
    openGuard (beneficiary.beneficiaryMustSurrender {gratuitous with gratuitous := .unknown} asOf) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide

theorem payment_to_the_previous_creditor_uses_the_remedy_for_that_payment_only :
    (debtPayment.recipientMustSurrender asOf).established ∧
    openGuard ({debtPayment with debt := foreignCreditor}.recipientMustSurrender asOf) ∧
    ({debtPayment with opposability.legallyEffectiveAgainstThisPerson := .no}.recipientMustSurrender asOf).established false ∧
    ({debtPayment with recipientWasNotEntitledToThisPerformance := .no}.recipientMustSurrender asOf).established false := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

private def provision (key : BenefitKey) (kind : BenefitKind) (atTime : Tick) : Review :=
  let benefit : Benefit := ⟨key,kind,event (key.exchange ++ " empfangen") (atTime+2),.yes,.yes⟩
  let performance : EnrichmentClaims.Performance :=
    ⟨key,event key.exchange atTime,key.claimant,key.recipient,.yes,.yes,.unknown⟩
  ⟨benefit,.actOfPerformance performance,⟨key,"",benefit.received.atTime,.no⟩,none,none⟩

private def reason := "Im Fall ausdrücklich rechtlich beurteilter Zweck V6"
private def violations (key : BenefitKey) (person : String) (act : Occurrence) (breach decency : Evidence) : ViolationReview :=
  ⟨⟨key,reason,person,act.name,act.atTime,"eigens im synthetischen Fall eingeordnetes gesetzliches Verbot",breach⟩,
    ⟨key,reason,person,act.name,act.atTime,"eigens im synthetischen Fall eingeordneter Verstoß gegen die guten Sitten",decency⟩⟩

private def classify (key : BenefitKey) (kind : BenefitKind) (atTime : Tick) (receiverLaw receiverMorals providerLaw : Evidence)
    (nature : ProvisionNature) : ProhibitedPerformance :=
  let performance := event key.exchange atTime
  let acceptance := event (key.exchange ++ " angenommen") (atTime+1)
  ⟨⟨provision key kind atTime,⟨key,reason,event (key.exchange ++ " Zweck vor Leistung bestimmt") (atTime-3),.yes,.unknown⟩,
      acceptance,.yes,violations key key.recipient acceptance receiverLaw receiverMorals⟩,
    violations key key.claimant performance providerLaw .no,nature⟩

private def paymentKey : BenefitKey := ⟨"Zahlung V6","Bezeichnete 180 Euro", "Pia","Quin"⟩
private def forbiddenPayment := classify paymentKey (.money "EUR" (.found 18000)) 21 .yes .no .no (.otherThanUndertaking .yes)
private def immoralPayment := classify paymentKey (.money "EUR" (.found 18000)) 21 .no .yes .no (.otherThanUndertaking .yes)
private def mutualPayment := {forbiddenPayment with performer.statutoryProhibition.ownRelevantViolation := .yes}
private def noPrior : UndertakingConnection := .noRelevantUndertaking .yes
private def purposeOnly := {forbiddenPayment with acceptance.purpose.thisWasTheLegallyRelevantPurposeOfPerformance := .no}
private def noAcceptanceViolation := {forbiddenPayment with acceptance.recipient.statutoryProhibition.ownRelevantViolation := .no}
private def undertakingKey := {paymentKey with exchange := "Eingehung V6",subject := "Zugesagte Verpflichtung V6"}
private def undertakingDebt : PrincipalKey := ⟨"Forderung aus Eingehung V6","Zusicherung V6",paymentKey.recipient,paymentKey.claimant⟩
private def undertaking := classify undertakingKey .legalPosition 28 .yes .no .yes (.undertaking undertakingDebt .yes)
private def laterPayment := classify {paymentKey with exchange := "Erfüllung V6"} (.money "EUR" (.found 18000)) 52
  .yes .no .no (.otherThanUndertaking .yes)
private def fulfillment : Fulfillment := ⟨⟨laterPayment.acceptance.enrichment.benefit.key,undertakingDebt,
  event "Erfüllung V6" 52,.yes⟩,.yes⟩
private def previous : SubsequentFulfillment := ⟨undertaking,fulfillment,.unknown⟩

theorem acceptance_violating_a_prohibition_and_acceptance_against_good_morals_are_separate_paths :
    (forbiddenPayment.acceptance.recipientViolation .statutoryProhibition asOf prohibitionSource).established ∧
    (forbiddenPayment.acceptance.recipientViolation .goodMorals asOf moralsSource).established false ∧
    (immoralPayment.acceptance.recipientViolation .goodMorals asOf moralsSource).established ∧
    (purposeOnly.acceptance.candidate asOf).established false ∧
    (noAcceptanceViolation.acceptance.candidate asOf).established false ∧
    ({forbiddenPayment with acceptance.accepted.atTime := 15}.acceptance.candidate asOf).established false := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

theorem mutual_violation_bars_an_ordinary_payment_and_the_undertaking_is_excepted :
    (forbiddenPayment.recovery noPrior asOf).established ∧
    (mutualPayment.mutualBar asOf).established ∧
    (mutualPayment.recovery noPrior asOf).established false ∧
    (undertaking.exceptionForUndertaking asOf).established ∧
    (undertaking.recovery noPrior asOf).established ∧
    openGuard ({undertaking with nature := .undertaking undertakingDebt .no}.recovery noPrior asOf) ∧
    openGuard ({mutualPayment with nature := .unknown}.recovery noPrior asOf) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

theorem fulfillment_of_that_undertaking_blocks_the_later_payment_even_with_a_new_acceptance_violation :
    (laterPayment.acceptance.candidate asOf).established ∧
    (laterPayment.mutualBar asOf).established false ∧
    (previous.bar laterPayment.acceptance.enrichment asOf).established ∧
    (laterPayment.recovery (.previous previous) asOf).established false ∧
    (laterPayment.recovery noPrior asOf).established ∧
    openGuard (laterPayment.recovery (.previous {previous with fulfillment.link.debt := creditor}) asOf) ∧
    ({previous with fulfillment.madeToFulfilThisObligation := .no}.bar laterPayment.acceptance.enrichment asOf).established false := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

private def casePrefix := "enrichment-special-"
private def finding (id source subject description : String) (guard : Guard) (eventAt : Option Tick := none) : Branch String :=
  ⟨casePrefix ++ id,[source],subject,description,guard,eventAt⟩

private def dispositionCase (id description : String) (record : Disposition := disposal)
    (gain : DispositionGain := proceeds) (direct : DirectLegalGain := beneficiary) (asOf : Tick := 90) : PackageCase :=
  ⟨casePrefix ++ id,description,[
    finding "proceeds" dispositionSource gain.obtained.key.subject "Der Nichtberechtigte muss den durch die wirksame Verfügung erlangten Vorteil herausgeben."
      (gain.disposerMustSurrender record asOf) (some gain.obtained.received.atTime),
    finding "direct-advantage" directAdvantageSource direct.legalPosition "Der Dritte muss den unmittelbar aus der wirksamen unentgeltlichen Verfügung erlangten rechtlichen Vorteil herausgeben."
      (direct.beneficiaryMustSurrender record asOf) (some direct.benefit.obtained.received.atTime)
  ],some asOf,[],[]⟩

private def paymentCase (id description : String) (payment : PaymentToNoncreditor := debtPayment) : PackageCase :=
  ⟨casePrefix ++ id,description,[finding "payment" paymentSource payment.received.key.subject
    "Der nichtberechtigte Empfänger muss dem Berechtigten die ihm gegenüber wirksame Leistung herausgeben."
    (payment.recipientMustSurrender asOf) (some payment.received.received.atTime)],some asOf,[],[]⟩

private def prohibitedCase (id description : String) (record : ProhibitedPerformance := forbiddenPayment)
    (connection : UndertakingConnection := noPrior) : PackageCase :=
  let subject := record.acceptance.enrichment.benefit.key.subject
  let acceptedAt := some record.acceptance.accepted.atTime
  ⟨casePrefix ++ id,description,[
    finding "recipient-prohibition" prohibitionSource subject "Der Annahmeverstoß des Empfängers gegen ein gesetzliches Verbot trägt den gesetzlichen Herausgabegrund."
      (record.acceptance.recipientViolation .statutoryProhibition asOf prohibitionSource) acceptedAt,
    finding "recipient-morals" moralsSource subject "Der Annahmeverstoß des Empfängers gegen die guten Sitten trägt den gesetzlichen Herausgabegrund."
      (record.acceptance.recipientViolation .goodMorals asOf moralsSource) acceptedAt,
    finding "mutual-bar" mutualSource subject "Der eigene zurechenbare Verstoß der leistenden Person schließt die gesetzliche Rückforderung der erfassten Zuwendung aus."
      (record.mutualBar asOf),
    finding "original-undertaking" obligationSource subject "Beim ursprünglichen Eingehen der bezeichneten Verbindlichkeit greift die gesetzliche Rückausnahme."
      (record.exceptionForUndertaking asOf),
    finding "former-undertaking-fulfilled" fulfillmentSource subject "Die tatsächlich zur Erfüllung der früher eingegangenen Verbindlichkeit bewirkte Leistung kann nicht zurückgefordert werden."
      (connection.bar record.acceptance.enrichment asOf),
    ⟨casePrefix ++ "recovery-under-817",[],subject,
      "Die Herausgabe ist nach Prüfung der erfassten Voraussetzungen und Ausschlüsse des § 817 gestützt.",
      record.recovery connection asOf,none⟩
  ],some asOf,[],[]⟩

def package : Package := ⟨"enrichment-unauthorized-and-prohibited","Verfügung und verbotene Leistung nach §§ 816–817 BGB",[
  dispositionCase "proceeds" "Der Eigentümer genehmigt die Verfügung über die Säge später. Der Erlös ist dem konkret bezeichneten Geschäft zugeordnet.",
  dispositionCase "before-approval-evidence" "Zum Bezugspunkt ist die spätere Genehmigung noch nicht erklärt." disposal proceeds beneficiary 44,
  dispositionCase "mere-contract" "Der Verkauf ist dokumentiert, ein dinglicher Verfügungsvorgang ist ausdrücklich widerlegt."
    {disposal with accomplishedARealDispositionOfThisSubject := .no},
  dispositionCase "different-disposition-object" "Die Genehmigung betrifft nur die andere Säge desselben Eigentümers aus der Übergabeakte."
    {disposal with key := foreignDisposalKey} {proceeds with disposition := foreignDisposalKey},
  dispositionCase "donated-title" "Der Dritte erhält unmittelbar Eigentum an der unentgeltlich übertragenen Säge. Ein Zufluss von Verkaufserlös ist ausdrücklich widerlegt."
    gratuitous giftNoProceeds,
  dispositionCase "direct-factual-only" "Der Dritte erhält allein den tatsächlichen Vorteil. Ein Rechtserwerb ist ausdrücklich widerlegt."
    gratuitous giftNoProceeds {beneficiary with acquiredThisLegalPositionFromTheDisposal := .no},
  dispositionCase "indirect-advantage" "Das Recht stammt aus einem späteren anderen Rechtsgeschäft."
    gratuitous giftNoProceeds {beneficiary with benefit.obtainedThroughThisDisposition := .no},
  dispositionCase "consideration-open" "Ob die konkrete Verfügung unentgeltlich war, ist offen." {disposal with gratuitous := .unknown},
  paymentCase "paid-former-creditor" "Die Zahlung an den bisherigen Gläubiger wirkt im erfassten Umfang auch gegenüber der neuen Gläubigerin.",
  paymentCase "different-debt" "Dieselbe Überweisung wird einer anderen Forderung zugeordnet. Die Wirksamkeitsakte benennt nur die erste Forderung."
    {debtPayment with debt := foreignCreditor},
  paymentCase "payment-ineffective" "Gegenüber der neuen Gläubigerin wirkt die Zahlung ausdrücklich nicht."
    {debtPayment with opposability.legallyEffectiveAgainstThisPerson := .no},
  prohibitedCase "forbidden-acceptance" "Das für diese Leistung fallbezogen geprüfte Verbot trifft die tatsächlich annehmende Person.",
  prohibitedCase "immoral-acceptance" "Die Annahme verstößt nach rechtlicher Fallbeurteilung gegen die guten Sitten." immoralPayment,
  prohibitedCase "private-purpose" "Der Vorgang wird von einem privaten Motiv begleitet, das den rechtlichen Zweck der Leistung nicht bestimmt." purposeOnly,
  prohibitedCase "lawful-acceptance" "Der Empfänger hat bei tatsächlicher Annahme nach beiden ausdrücklich geprüften Maßstäben keinen Verstoß begangen."
    noAcceptanceViolation,
  prohibitedCase "both-violations" "Auch der leistenden Person fällt positiv ein Verstoß zur Last. Es handelt sich um eine unmittelbar erbrachte Geldleistung."
    mutualPayment,
  prohibitedCase "unknown-kind" "Die Beteiligten haben jeweils einen Verstoß begangen. Die rechtliche Einordnung der Zuwendung ist offen."
    {mutualPayment with nature := .unknown},
  prohibitedCase "original-undertaking" "Die Parteien begehen jeweils einen Verstoß, während die ursprüngliche Leistung im Eingehen der benannten Verbindlichkeit besteht."
    undertaking,
  prohibitedCase "fulfilling-undertaking" "Die spätere Zahlung erfüllt genau die zuvor eingegangene Verbindlichkeit. Auch die erneute Annahme verstößt für sich gegen ein Verbot."
    laterPayment (.previous previous),
  prohibitedCase "wrong-undertaking" "Das frühere Eingehen ist belegt. Die spätere Erfüllung wird jedoch einer fremden Forderung zugeordnet."
    laterPayment (.previous {previous with fulfillment.link.debt := creditor})
]⟩

end GermanLegalLean.BGB.EnrichmentSpecialCases
