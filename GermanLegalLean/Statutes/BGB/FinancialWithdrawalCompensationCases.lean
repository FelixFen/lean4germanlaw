import GermanLegalLean.Statutes.BGB.FinancialWithdrawalCompensation
import GermanLegalLean.Statutes.BGB.Package

namespace GermanLegalLean.BGB.FinancialWithdrawalCompensationCases

open FinancialWithdrawalCompensation
open WithdrawalCompensationBasis (PreciseCents)
open AvoidanceGrounds (Moment)
open PerformanceBreach (Occurrence)
open ConsumerWithdrawalBasics (Notice PerformanceReceipt)
open LoanObligations (LoanRef)
open Std.Time

private def date (month : Month.Ordinal) (day : Day.Ordinal) (year : Int := 2032) : Moment :=
  ⟨PlainDate.ofYearMonthDayClip year month day,0⟩
private def tick (month : Month.Ordinal) (day : Day.Ordinal) : Tick := (date month day).tick?.getD 0
private def occurred (label : String) (month : Month.Ordinal) (day : Day.Ordinal) : Occurrence := ⟨label,tick month day,.yes⟩
private def ref : LoanRef := ⟨"Vertrag F33","Marktdienst GmbH","Mira Schaub"⟩
private def contract : ConsumerContractScope.Contract :=
  ⟨ref.loan,ref.borrower,ref.lender,tick 3 5,.yes,.yes,.given .yes,.given .yes,.yes⟩
private def original := occurred "Vertragserklärung F33" 3 5
private def withdrawn := occurred "Widerrufserklärung F33" 3 12
private def sales : ConsumerContractScope.SalesHistory := {
  faceAtConclusion := ⟨none,.yes⟩,distanceAtConclusion := ⟨some ⟨original,.business,.email,.yes⟩,.yes⟩,
  consumerOffer := ⟨none,.yes⟩,precedingApproach := ⟨none,.yes⟩,trip := ⟨none,.yes⟩,
  negotiationsExhaustive := .yes,organisedDistanceSalesOrService := .yes }
private def notice : Notice := {
  contract := ref.loan, sourceDeclaration := original.name, made := withdrawn, consumer := ref.borrower, business := ref.lender,
  clearlyWithdrawsThisDeclaration := .yes,
  delivery := some (.assessed ⟨withdrawn.name,ref.lender,⟨withdrawn.atTime,tick 3 14,.yes,.yes⟩,.yes⟩),
  dispatch := some ⟨withdrawn.name,ref.borrower,ref.lender,occurred "Widerruf versandt" 3 12⟩ }
private def review (citation : String) : WithdrawalCompensationBasis.Context := {
  withdrawal := ⟨contract,tick 4 30,original,.yes⟩, sales := sales,
  exercise := .fromSection355
    (.separatelyAssessed ⟨ref.loan,ref.borrower,ref.lender,citation,tick 4 30,.yes⟩)
    notice ⟨ref.loan,.separatelyAssessed "§§ 355, 356 oder 356b BGB" (tick 3 25 - 1) .yes⟩ }
private def financial : FinancialWithdrawalCompensation.Case :=
  ⟨review "§ 312g Abs. 1 BGB",.investment,.absent .yes,.absent .yes,.yes⟩

private def loanContext : ConsumerLoanScope.Context :=
  ⟨ref,date 3 5,date 4 30,.concluded,.given .yes,.given .yes,.yes,.yes,.yes⟩
private def ordinaryLoan : ConsumerLoanScope.Facts :=
  ⟨loanContext,.yes,.absent .yes,.absent .yes,.absent .yes,.absent .yes,.absent .yes,
    .absent .yes,⟨none,.yes⟩,.absent .yes⟩
private def securedLoan : ConsumerLoanScope.Facts := {ordinaryLoan with
  security := .recorded ⟨ref,"Grundpfandrecht R33",.groundLien,.yes⟩}
private def credit : FinancialWithdrawalCompensation.Case :=
  ⟨review "§ 495 Abs. 1 BGB",.credit,.recorded ordinaryLoan,.absent .yes,.yes⟩
private def mortgage : FinancialWithdrawalCompensation.Case := {credit with loan := .recorded securedLoan}

private def ordinaryAid : ConsumerFinancingAidScope.Facts := {
  context := {loanContext with isMoneyLoan := .no},kind := .deferral .yes,chargedForAid := .yes,
  security := .absent .yes,landPurpose := .absent .yes,priorClaim := .absent .yes,
  debitCard := .absent .yes,merchant := .absent .yes,
  pledge := .absent .yes,employer := .absent .yes,publicInterest := .absent .yes,court := .absent .yes }
private def exceptedAid : ConsumerFinancingAidScope.Facts :=
  {ordinaryAid with pledge := .recorded ⟨ref,"Übergebenes Pfandstück P33",.yes,.yes,.yes⟩}
private def financing : FinancialWithdrawalCompensation.Case :=
  ⟨review "§§ 506 Abs. 1, 495 Abs. 1 BGB",.outside,.absent .yes,.recorded ordinaryAid,.yes⟩
private def limitedFinancing : FinancialWithdrawalCompensation.Case :=
  ⟨review "§ 312g Abs. 1 BGB",.credit,.absent .yes,.recorded exceptedAid,.yes⟩
private def preCutoff := date 11 19 2026
private def oldAid : ConsumerFinancingAidScope.Facts :=
  {ordinaryAid with context.atTime := preCutoff}
private def oldOriginal : Occurrence := {original with atTime := preCutoff.tick?.getD 0}
private def oldFinancing : FinancialWithdrawalCompensation.Case := {financing with
  context.withdrawal.contract.atTime := oldOriginal.atTime
  context.withdrawal.originalDeclaration := oldOriginal
  aid := .recorded oldAid }

private def itemReceived : PerformanceReceipt :=
  ⟨ref.loan,"Empfangene Leistung F33",ref.borrower,ref.lender,occurred "Leistung beim Verbraucher" 3 6,.yes,.no⟩
private def paymentReceived : PerformanceReceipt :=
  ⟨ref.loan,"Erhaltene Zahlung Z33",ref.lender,ref.borrower,occurred "Zahlung beim Unternehmer" 3 6,.yes,.no⟩
private def forConsumer : ReturnClock := ⟨.consumer,date 3 12,.calendarEnd .yes,none,.unknown⟩
private def forTrader : ReturnClock := ⟨.business,date 3 14,.calendarEnd .yes,none,.unknown⟩
private def receiveAtWithdrawal : PerformanceReceipt := {paymentReceived with
  arrival := occurred "Zahlung beim Unternehmer am Tag der Widerrufswirkung" 3 14}

private def performance (nm : String) (product : Product) : Supplied := {
  performance := ⟨financial.context.ref,nm,occurred (nm ++ " begonnen") 3 7,occurred (nm ++ " zuletzt geleistet") 3 11,.yes,.unknown⟩,
  product := product,
  warning := ⟨financial.context.ref,nm,"Rechtsfolgenblatt " ++ nm,occurred (nm ++ " Warnhinweis") 3 4,.yes,.yes,.unknown⟩,
  consent := ⟨financial.context.ref,nm,occurred (nm ++ " Frühbeginn ausdrücklich gebilligt") 3 6,.yes,.unknown,{}⟩ }
private def advice := performance "Geldanlageberatung B3" (.renderedFinancialService .yes)
private def course := performance "Ratenzahlung für Sprachkurs S33" (.renderedFinancialService .yes)
private def digital := performance "Download D33 aus finanzierter Lizenz" (.digitalContentWithoutPhysicalMedium .yes)

private def assessment (p : Supplied) : Appraisal :=
  ⟨⟨financial.context.ref,p.performance.subject,.found 2,.found 10,.yes⟩,.fixed (.found 60000),.no,.found 9000,.yes⟩
private def disclosed : FinancialDisclosures :=
  ⟨financing.context.ref,course.performance.subject,"Finanzierungsunterlagen S33",
    occurred "Unterlagen zur Finanzierung" 3 4,.yes,.yes,.yes,.no,.yes,.unknown⟩
private def neutral : CompensationRoute := .corresponding .unresolvedNumber disclosed
private def literal : CompensationRoute := .corresponding .onlyWithdrawalRelatedLiteral disclosed
private def number17 : CompensationRoute := .corresponding .readingNumber17 disclosed
private def complete : CompensationRoute := .corresponding .unresolvedNumber {disclosed with includesExistenceOfRightOfSection6OneNumber17 := .yes}
private def invalidDisclosures : CompensationRoute := .corresponding .onlyWithdrawalRelatedLiteral
  {disclosed with includesWithdrawalProcedureOfSection6Two := .no}
private def informationAfterExercise : CompensationRoute := .corresponding .onlyWithdrawalRelatedLiteral
  {disclosed with transmitted := occurred "Erste Angaben nach wirksamem Widerruf" 3 15}
private def informationAtSharedTick (sequence : Evidence) : CompensationRoute := .corresponding .onlyWithdrawalRelatedLiteral {
  disclosed with transmitted := occurred "Pflichtangaben bei gleichem Zeitmarker wie Widerruf" 3 14,
                 availableByWithdrawalAtSharedTick := sequence}

private def differentDateForWarning : Warning := {course.warning with taught := occurred disclosed.transmitted.name 3 3}
private def provenLoss : NonFinancialWithdrawalCompensation.GoodsLoss := {
  contract := financial.context.ref, item := "Finanzierte Pumpe P33",
  received := occurred "Pumpe angekommen" 3 7, handling := occurred "Pumpe umgebaut" 3 8,
  handlingOfThisItemByConsumer := .yes, handlingExceededNecessaryInspection := .yes, marketValueLostBecauseOfThisHandling := .yes,
  instruction := ⟨financial.context.ref,"Unterrichtung zur finanzierten Pumpe",occurred "Unterrichtung übernommen" 3 4,.yes,.yes,.yes,.unknown⟩,
  baselineCents := .found 12000, valueAfterHandlingCents := .found 11000, bothAmountsIsolateThisLoss := .yes }

private def loanPayment := occurred "Kredit tatsächlich ausgezahlt" 3 5
private def loanRepayment := occurred "Kredit vollständig zurückgezahlt" 4 4
private def interest : Interest :=
  ⟨credit.context.ref,loanPayment,loanRepayment,.yes,.found 1200000,.found 400,.found 360,.found 30,.yes⟩
private def useProof (cents : Nat) : MortgageUse :=
  .measured ⟨mortgage.context.ref,loanPayment.name,loanRepayment.name,.found cents,.yes⟩
private def unrelatedUse : MortgageUse :=
  .measured ⟨mortgage.context.ref,"Auszahlung eines anderen Kredits",loanRepayment.name,.found 2500,.yes⟩
private def usefulExpense : PublicExpense :=
  ⟨credit.context.ref,"Grundbuchamt G",occurred "Gebühr an öffentliche Stelle" 3 8,.found 1900,.yes,.yes,.no⟩
private def stillUnsettled : Interest := {interest with repayment.established := .unknown}

private def openG (g : Guard) : Bool := !g.established && !g.established false
private def isDisputed (g : Guard) : Bool := g.gaps.any (·.evidence == .disputed)

set_option maxRecDepth 16000
set_option maxHeartbeats 35000000

theorem thirty_day_return_clock_distinguishes_declaration_from_access :
    (forConsumer.limit financial itemReceived).2 = some (date 4 11).day ∧
    (forTrader.limit financial paymentReceived).2 = some (date 4 13).day ∧
    isDisputed ({forTrader with starting := date 3 12}.limit financial paymentReceived).1 ∧
    (forTrader.limit financial itemReceived).1.established false ∧
    openG (forTrader.limit financial receiveAtWithdrawal).1 ∧
    ({forTrader with receivedByWithdrawalAtSharedTick := .yes}.limit financial receiveAtWithdrawal).2 = some (date 4 13).day ∧
    ({forTrader with receivedByWithdrawalAtSharedTick := .no}.limit financial receiveAtWithdrawal).1.established false ∧
    openG ({forTrader with endTreatment := .unknown}.limit financial paymentReceived).1 := by decide +kernel

theorem financial_service_requires_advance_warning_and_express_early_consent :
    (advice.owed financial .directly).established ∧
    (advice.warningGiven financial).established ∧
    (advice.earlyConsent financial).established ∧
    ({advice with warning.taught := occurred "Warnung nach Vertragserklärung" 3 6}.owed financial .directly).established false ∧
    ({advice with consent.correctPartiesAndContent := .no}.owed financial .directly).established false ∧
    openG ({advice with consent.declared := occurred "Zustimmung am Tag des Starts" 3 7}.owed financial .directly) ∧
    (advice.owed {financial with financialKind := .outside} .directly).established false := by decide +kernel

theorem exceptional_aid_refers_to_named_rules_and_has_its_own_digital_branch :
    (limitedFinancing.correspondence .directReturnCosts).established ∧
    (limitedFinancing.correspondence .waivedDispatchAfterCollectionOffer).established ∧
    (limitedFinancing.correspondence .homeCollectionAtTraderExpense).established ∧
    (limitedFinancing.correspondence .compensationForServiceOrUtility).established ∧
    (limitedFinancing.correspondingGoodsOwed provenLoss).established ∧
    (limitedFinancing.correspondingGoodsCompensation provenLoss).2 = some (PreciseCents.ofNat 1000) ∧
    (limitedFinancing.correspondence .noCompensationForDigitalContent).established false ∧
    (financing.correspondence .compensationForGoods).established false ∧
    (digital.owed limitedFinancing .directly).established ∧
    ({digital with product := .digitalContentWithoutPhysicalMedium .no}.owed limitedFinancing .directly).established false ∧
    ({digital with warning.adviceSpecifiesThisCompensationConsequence := .no}.owed limitedFinancing .directly).established false ∧
    ({digital with consent.correctPartiesAndContent := .no}.owed limitedFinancing .directly).established false :=
  by decide +kernel

theorem fixed_consideration_and_actual_share_are_distinct_from_market_value :
    ((assessment advice).agreed advice financial .directly).2 = some (PreciseCents.ofNat 12000) ∧
    ({(assessment advice) with share.performedUnits := .found 11}.agreed advice financial .directly).2 = none ∧
    ({(assessment advice) with consideration := .noContractDetermination .yes}.agreed advice financial .directly).2 = none ∧
    openG ({(assessment advice) with consideration := .noContractDetermination .yes}.otherMeasure advice financial .directly) ∧
    ({(assessment advice) with totalPriceDisproportionate := .yes}.market advice financial .directly).2 =
      some (PreciseCents.ofNat 9000) ∧
    openG ({(assessment advice) with totalPriceDisproportionate := .unknown}.market advice financial .directly).1 := by decide +kernel

theorem promulgated_cross_reference_has_a_specific_interpretation_difference :
    (disclosed.recordedNr7 financing).established ∧
    openG (course.owed financing neutral) ∧
    (course.owed financing literal).established ∧
    ((assessment course).agreed course financing literal).2 = some (PreciseCents.ofNat 12000) ∧
    (course.owed financing number17).established false ∧
    (course.owed financing complete).established ∧
    (course.owed financing invalidDisclosures).established false ∧
    (course.owed financing informationAfterExercise).established false ∧
    openG (course.owed financing (informationAtSharedTick .unknown)) ∧
    (course.owed financing (informationAtSharedTick .yes)).established ∧
    (course.owed financing (informationAtSharedTick .no)).established false ∧
    (course.owed oldFinancing literal).established false ∧
    isDisputed ({course with warning := differentDateForWarning}.owed financing literal) := by decide +kernel

theorem actual_disbursement_and_return_bound_interest_and_mortgage_proof_displaces_it :
    (interest.rateApplies credit).established ∧
    (stillUnsettled.rateApplies credit).established ∧ (stillUnsettled.baseline credit).2 = none ∧
    (interest.baseline credit).2 = some (PreciseCents.ofNat 4000) ∧
    (interest.baselinePayable credit .unknown).2 = some (PreciseCents.ofNat 4000) ∧
    (interest.baselinePayable mortgage (useProof 2500)).1.established false ∧
    ((useProof 2500).displacesInterest interest mortgage).2 = some (PreciseCents.ofNat 2500) ∧
    ((useProof 4500).displacesInterest interest mortgage).1.established false ∧
    (interest.baselinePayable mortgage (useProof 4500)).2 = some (PreciseCents.ofNat 4000) ∧
    openG (interest.baselinePayable mortgage .unknown).1 ∧
    openG (interest.baselinePayable mortgage unrelatedUse).1 ∧
    ((useProof 2500).displacesInterest interest credit).1.established false := by decide +kernel

theorem public_expense_requires_actual_payment_to_public_recipient_and_no_recovery :
    (usefulExpense.reimbursable credit).2 = some (PreciseCents.ofNat 1900) ∧
    ({usefulExpense with recipientIsPublicBody := .no}.reimbursable credit).1.established false ∧
    ({usefulExpense with recoverable := .yes}.reimbursable credit).1.established false ∧
    ({usefulExpense with paidByThisLenderForThisLoan := .no}.reimbursable credit).1.established false ∧
    openG ({usefulExpense with recoverable := .unknown}.reimbursable credit).1 := by decide +kernel

private def branch (c : FinancialWithdrawalCompensation.Case) (id source outcome : String) (g : Guard)
    (amount : Option PreciseCents := none) (eventAt : Option Tick := none) : Branch String :=
  ⟨id,[source],c.context.ref.contract,outcome ++ (match amount with
    | some a => " Betrag " ++ a.text ++ "."
    | none => ""),g,if g.established then eventAt else none⟩

private def returnCase (id description : String) (clock : ReturnClock) (p : PerformanceReceipt) : PackageCase :=
  let (applicable,limit) := clock.limit financial p
  let on := (limit.map fun d => " Letzter Tag " ++ toString d ++ ".").getD ""
  ⟨"357b-" ++ id,description,[
    branch financial "return-within-thirty-days" returnSource ("Die empfangene Leistung ist spätestens am kalendarisch bestimmten Tag zurückzugewähren." ++ on)
      applicable none (limit.bind fun d => (Moment.mk d 86399).tick?)],some financial.context.withdrawal.asOf,[],[]⟩

private def suppliedCase (id description : String) (c : FinancialWithdrawalCompensation.Case) (p : Supplied)
    (a : Appraisal) (b : CompensationRoute) : PackageCase :=
  let (agreed,proportion) := a.agreed p c b
  let (market,marketValue) := a.market p c b
  let extra := match b with
    | .directly => []
    | .corresponding profile disclosures => [
        branch c ("aid-disclosures-" ++ profile.id) remainingAidSource "Für die entsprechende Anwendung ist die Unterrichtung nach Art. 247 EGBGB im ausgewiesenen Leseprofil geprüft."
          (p.route c b),
        branch c "number-7-reports-contract-rate" remainingAidSource "Die zitierte Nr. 7 regelt den Sollzins. Die zugeordneten Unterlagen enthalten diese Zinsangaben."
          (disclosures.recordedNr7 c)]
  let premises := match b with
    | .directly => []
    | .corresponding profile _ => [⟨"Auslegungsprofil " ++ profile.id,.yes,.interpretation,[remainingAidSource]⟩]
  ⟨"357b-" ++ id,description,[
    branch c "advance-warning" p.product.warningSource "Die Wertersatzwarnung zum konkreten Gegenstand ging der Vertragserklärung voraus."
      (p.warningGiven c),
    branch c "express-early-consent" p.product.consentSource "Der Verbraucher hat dem vorzeitigen Leistungsbeginn ausdrücklich zugestimmt."
      (p.earlyConsent c),
    branch c "compensate-rendered-part" p.product.source "Die bis zum maßgeblichen Widerruf erbrachte Leistung ist zu vergüten."
      (p.owed c b),
    branch c "agreed-consideration" considerationSource "Wertersatz beruht auf der bestimmten Gegenleistung und dem festgestellten Anteil."
      agreed proportion,
    branch c "other-measure" considerationSource "Die Bestimmung des Wertersatzes ohne vertraglich bestimmte Gegenleistung bleibt offen."
      (a.otherMeasure p c b),
    branch c "market-value" marketSource "Bei unverhältnismäßigem Gesamtpreis ist der maßgebliche Marktwert für den Anteil belegt."
      market marketValue
  ] ++ extra,some c.context.withdrawal.asOf,premises,[]⟩

private def referralCase (id description : String) (c : FinancialWithdrawalCompensation.Case) : PackageCase :=
  let (loss, cents) := c.correspondingGoodsCompensation provenLoss
  let tests : List (String × String × CorrespondingRule) := [
    ("costs","§ 357 Abs. 5 BGB ist entsprechend anzuwenden.",.directReturnCosts),
    ("collection-offer","§ 357 Abs. 6 BGB ist entsprechend anzuwenden.",.waivedDispatchAfterCollectionOffer),
    ("home-collection","§ 357 Abs. 7 BGB ist entsprechend anzuwenden.",.homeCollectionAtTraderExpense),
    ("goods","§ 357a Abs. 1 BGB ist entsprechend anzuwenden.",.compensationForGoods),
    ("service","§ 357a Abs. 2 BGB ist entsprechend anzuwenden.",.compensationForServiceOrUtility),
    ("digital-exclusion","Diese Verweisung umfasst außerdem § 357a Abs. 3 BGB.",.noCompensationForDigitalContent)]
  ⟨"357b-" ++ id,description,
    (tests.map fun (name,outcome,rule) => branch c ("corresponding-" ++ name) limitedAidSource outcome (c.correspondence rule)) ++ [
    branch c "goods-compensation-on-correspondence" limitedAidSource "Wertverlust der konkret finanzierten Ware ist nach § 357a Abs. 1 BGB entsprechend zu ersetzen."
      (c.correspondingGoodsOwed provenLoss),
    branch c "goods-loss-on-correspondence" limitedAidSource "Aus der nachgewiesenen Wertdifferenz folgt die Höhe des Wertersatzes."
      loss cents],some c.context.withdrawal.asOf,[],[]⟩

private def loanCase (id description : String) (c : FinancialWithdrawalCompensation.Case) (i : Interest)
    (use : MortgageUse) (expense : PublicExpense) : PackageCase :=
  let (regular,interestAmount) := i.baselinePayable c use
  let (reduced,lowerAmount) := use.displacesInterest i c
  let (reimbursement,expenses) := expense.reimbursable c
  ⟨"357b-" ++ id,description,[
    branch c "borrowing-rate-period" interestSource "Beim widerrufenen Verbraucherdarlehen ist der vereinbarte Sollzins für die Valutierungsdauer zugrunde zu legen."
      (i.rateApplies c),
    branch c "unreduced-interest-due" interestSource "Die Berechnung mit dem vereinbarten Sollzins ist im konkreten Zinszeitraum maßgeblich."
      regular interestAmount,
    branch c "mortgage-smaller-use-value-proved" mortgageProofSource "Der Gebrauchsvorteil des Immobiliar-Verbraucherdarlehens liegt nachweislich unter dem vereinbarten Sollzinsbetrag."
      (use.lower i c).1,
    branch c "only-verified-lower-mortgage-amount" mortgageLimitSource "Der niedrigere belegte Gebrauchsvorteil ist allein geschuldet."
      reduced lowerAmount,
    branch c "reimburse-irrecoverable-public-expenses" publicExpenseSource "Die öffentliche Stelle erhielt eine für dieses Darlehen nicht rückforderbare Aufwendung."
      reimbursement expenses],some c.context.withdrawal.asOf,[],[]⟩

def package : Package := ⟨"financial-withdrawal-compensation",
  "Rückgewähr und Wertersatz bei Widerruf von Finanzdienstleistungen nach § 357b BGB",[
  returnCase "RETURN-BY-CONSUMER" "Mira gibt den Widerruf am 12. März ab. Die empfangene Leistung ist innerhalb von dreißig Tagen zurückzugewähren."
    forConsumer itemReceived,
  returnCase "RETURN-BY-TRADER" "Der Unternehmer erhält den Widerruf am 14. März. Seine Frist beginnt mit Zugang."
    forTrader paymentReceived,
  returnCase "RETURN-WRONG-TIME" "Die Rückgewährakte des Unternehmers benutzt den 12. März, obwohl der Zugang nachweislich auf den 14. März fällt."
    {forTrader with starting := date 3 12} paymentReceived,
  returnCase "RETURN-SHARED-TICK-OPEN" "Empfang der ursprünglichen Zahlung und Wirkung des Widerrufs sind auf dieselbe Zeitmarke datiert. Ob die Zahlung bereits empfangen war, bleibt offen."
    forTrader receiveAtWithdrawal,
  suppliedCase "FINANCIAL-ADVICE" "Vor der Vertragserklärung einer online geschlossenen Anlageberatung erhält Mira den Wertersatzhinweis. Sie stimmt frühem Beginn ausdrücklich zu."
    financial advice (assessment advice) .directly,
  suppliedCase "FINANCIAL-LATE-WARNING" "Der Hinweis zur Zahlung von Wertersatz erfolgt nach Abgabe der Verbrauchererklärung."
    financial {advice with warning.taught := occurred "Verspätete Warnung" 3 6} (assessment advice) .directly,
  suppliedCase "FINANCIAL-NO-CONSENT" "Eine ausdrückliche Zustimmung zum vorzeitigen Beginn fehlt nach vollständiger Prüfung."
    financial {advice with consent.correctPartiesAndContent := .no} (assessment advice) .directly,
  suppliedCase "FINANCIAL-MARKET-AMOUNT" "Der vereinbarte Preis für die erbrachte Anlageberatung ist nach belegter Prüfung unverhältnismäßig. Der Teil hat einen nachgewiesenen Marktwert von 90 Euro."
    financial advice {(assessment advice) with totalPriceDisproportionate := .yes} .directly,
  suppliedCase "FINANCIAL-NO-AGREED-AMOUNT" "Die Parteien haben keine konkrete Gegenleistung vertraglich bestimmt. Eine weitere Berechnungsgrundlage ist außerhalb der geprüften Zweige offen."
    financial advice {(assessment advice) with consideration := .noContractDetermination .yes} .directly,
  referralCase "AID-EXCEPTION-REFERS" "Die Haftung für die Finanzierungshilfe ist rechtlich wirksam auf das tatsächlich übergebene Pfand beschränkt. Die ausdrücklich bezeichneten Vorschriften greifen entsprechend."
    limitedFinancing,
  referralCase "AID-EXCEPTION-ABSENT" "Für die Finanzierungshilfe ist weder Pfandbeschränkung noch eine weitere Ausnahme des § 506 Abs. 4 festgestellt."
    financing,
  suppliedCase "DIGITAL-AID" "Eine von § 506 Abs. 4 erfasste Finanzierungshilfe betrifft einen Download. Warnung, Zustimmung und erbrachter Teil sind belegt."
    limitedFinancing digital (assessment digital) .directly,
  suppliedCase "DIGITAL-PHYSICAL" "Die finanzierte Software wird auf einem körperlichen Datenträger geliefert."
    limitedFinancing {digital with product := .digitalContentWithoutPhysicalMedium .no} (assessment digital) .directly,
  suppliedCase "DIGITAL-NO-WARNING" "Bei der Finanzierung des Downloads fehlt die konkret vor Abgabe notwendige Wertersatzwarnung."
    limitedFinancing {digital with warning.adviceSpecifiesThisCompensationConsequence := .no} (assessment digital) .directly,
  suppliedCase "DIGITAL-CONSENT-OPEN" "Die konkrete Zustimmung zum vorzeitigen Beginn der digitalen Lieferung bleibt offen."
    limitedFinancing {digital with consent.correctPartiesAndContent := .unknown} (assessment digital) .directly,
  suppliedCase "CROSS-REFERENCE-OPEN" "Vom Ratenkurs zu 600 Euro sind zwei von zehn gleich bewerteten Einheiten erbracht. Die Unterlagen geben Widerrufsfrist und Sollzins an. Die gesonderte Angabe nach Nr. 17 fehlt."
    financing course (assessment course) neutral,
  suppliedCase "CROSS-REFERENCE-WITHDRAWAL-ONLY" "Derselbe Ratenkurs unter der künstlichen Lesart, die die widerrufsbezogenen Angaben nach § 6 Abs. 2 ausreichen lässt."
    financing course (assessment course) literal,
  suppliedCase "CROSS-REFERENCE-NUMBER-17" "Derselbe Ratenkurs unter der künstlichen Lesart, die zusätzlich die Angaben nach Nr. 17 verlangt."
    financing course (assessment course) number17,
  suppliedCase "CROSS-REFERENCE-BOTH-COMPLETE" "Vorhanden sind sowohl die Informationen zu Frist und Ausübung als auch die gesonderte Angabe nach Nr. 17."
    financing course (assessment course) complete,
  suppliedCase "CROSS-REFERENCE-PROCEDURE-MISSING" "Die Angaben zum Widerrufsverfahren fehlen nachweislich. Das wird auch in der Lesart mit Bezug auf § 6 Abs. 2 ausgewiesen."
    financing course (assessment course) invalidDisclosures,
  suppliedCase "CROSS-REFERENCE-POST-WITHDRAWAL-INFORMATION" "Die erstmalige Bereitstellung der erforderlichen Angaben ist erst nach wirksamem Widerruf dokumentiert."
    financing course (assessment course) informationAfterExercise,
  suppliedCase "CROSS-REFERENCE-SHARED-TICK-OPEN" "Pflichtangaben und Wirkung des Widerrufs sind auf dieselbe Zeitmarke datiert. Die tatsächliche Reihenfolge ist offen."
    financing course (assessment course) (informationAtSharedTick .unknown),
  suppliedCase "CROSS-REFERENCE-ALIAS" "Ein und dieselbe Übermittlungskennung hat in zwei zugeordneten Akten verschiedene geglaubte Zeitpunkte."
    financing {course with warning := differentDateForWarning} (assessment course) literal,
  suppliedCase "OLD-FINANCING" "Die Finanzierungshilfe wurde am 19. November 2026 geschlossen. Die aktuelle Vorschrift wird hierfür nicht angewandt."
    oldFinancing course (assessment course) literal,
  loanCase "ADVANCE-AND-REPAYMENT" "Der ausgezahlte Kredit von 12.000 Euro wird exakt nach 30 Zinstagen zurückgezahlt. Vereinbart sind 4 Prozent und die Jahresbasis 360."
    credit interest .unknown usefulExpense,
  loanCase "RATE-BEFORE-ACTUAL-REPAYMENT" "Der vereinbarte Sollzins setzt an der Auszahlung an. Eine tatsächliche Rückzahlung ist noch nicht belegt."
    credit stillUnsettled .unknown usefulExpense,
  loanCase "MORTGAGE-LOWER-USE" "Der Gebrauchsvorteil des Immobiliar-Verbraucherdarlehens ist mit 25 Euro niedriger als der ausgerechnete Sollzinsbetrag von 40 Euro."
    mortgage interest (useProof 2500) usefulExpense,
  loanCase "MORTGAGE-HIGHER-USE" "Der festgestellte Gebrauchsvorteil von 45 Euro unterschreitet den Sollzinsbetrag nicht."
    mortgage interest (useProof 4500) usefulExpense,
  loanCase "MORTGAGE-USE-NOT-KNOWN" "Ob ein niedrigerer Gebrauchsvorteil belegt werden kann, bleibt offen."
    mortgage interest .unknown usefulExpense,
  loanCase "MORTGAGE-USES-OTHER-CREDIT" "Der Wertbeleg verwendet die Auszahlungskennung eines anderen Darlehens."
    mortgage interest unrelatedUse usefulExpense,
  loanCase "PUBLIC-FEE-RECOVERABLE" "Der Darlehensgeber kann die Gebühr gegenüber der öffentlichen Stelle zurückfordern."
    credit interest .unknown {usefulExpense with recoverable := .yes},
  loanCase "PRIVATE-EXPENSE" "Die Gebühr ging nach Feststellung an einen privaten Dienstleister."
    credit interest .unknown {usefulExpense with recipientIsPublicBody := .no},
  loanCase "RECOVERY-UNKNOWN" "Die Ausgaben und Empfänger stehen fest. Ob eine Rückforderung gegenüber der Behörde möglich ist, bleibt offen."
    credit interest .unknown {usefulExpense with recoverable := .unknown}
]⟩

end GermanLegalLean.BGB.FinancialWithdrawalCompensationCases
