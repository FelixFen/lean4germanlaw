import GermanLegalLean.Statutes.BGB.LoanBrokerageFees
import GermanLegalLean.Statutes.BGB.ConsumerLoanWithdrawalPeriodCases

namespace GermanLegalLean.BGB.LoanBrokerageCases

open LoanBrokerageScope
open LoanBrokerageInformation
open LoanBrokerageAdvice
open LoanBrokerageContractForm
open LoanBrokerageFees
open AvoidanceGrounds (Moment)
open LoanObligations (LoanRef)
open ConsumerLoanWithdrawalPeriodCases (date doc received openG)

private def day (n : Std.Time.Day.Ordinal) : Moment := date 2026 12 n
private def act (name : String) (n : Std.Time.Day.Ordinal) : Event := ⟨name,.occurred (day n)⟩
private def creditRef : LoanRef := ⟨"Verbraucherfinanzierung B24","Darlehensgeberin K","Kreditnehmerin F"⟩
private def brokerRef : Reference := ⟨"Vermittlungsakte A24","Finanzvermittlerin P",creditRef⟩
private def baseCreditContext : ConsumerLoanScope.Context :=
  ⟨creditRef,day 9,day 24,.concluded,.given .yes,.given .yes,.yes,.yes,.yes⟩
private def baseCredit : ConsumerLoanScope.Facts := ⟨baseCreditContext,.yes,.absent .yes,.absent .yes,.absent .yes,
  .absent .yes,.absent .yes,.absent .yes,⟨none,.yes⟩,.absent .yes⟩
private def mortgageCredit : ConsumerLoanScope.Facts :=
  {baseCredit with security := .recorded ⟨creditRef,"Grundschuld GS1",.groundLien,.yes⟩}
private def times : Chronology :=
  ⟨day 5,.yes,day 24,act "Vermittlungsvertrag geschlossen" 5,act "Vermittlung tatsächlich aufgenommen" 6,act "Finanzierungsvertrag geschlossen" 9⟩
private def central : Case := ⟨brokerRef,.loan baseCredit,times,.consumer,.given .yes,.mediation,.yes,
  .promisedByConsumer .yes,.consumer .yes⟩
private def landCase : Case := {
  central with funding := .loan mortgageCredit,chronology.mediationBegan := act "Immobilienvermittlung begonnen" 3 }
private def assignedThird : Case := {
  central with remuneration := .promisedByAnother "Vertriebspartner X" .yes,principal := .onlyThirdParty "Auftraggeber Q" .yes }
private def aidFacts : ConsumerFinancingAidScope.Facts := {
  ConsumerFinancingAidScope.Examples.ordinary with
  context := {baseCreditContext with isMoneyLoan := .no},
  instalments := .absent .yes }
private def aidCase : Case := {central with funding := .assistance aidFacts}
private def pledgedAid : ConsumerFinancingAidScope.Facts := {
  aidFacts with pledge := .recorded ⟨creditRef,"Identifizierte tatsächlich übergebene Pfandsache",.yes,.yes,.yes⟩ }
private def excludedAid : Case := {aidCase with funding := .assistance pledgedAid}
private def olderBrokerage : Case := {
  central with
  chronology.subjectSince := date 2026 11 19
  chronology.brokerageConcluded := ⟨"Bereits früher geschlossen",.occurred (date 2026 11 19)⟩ }

private def foundersLoan : ConsumerLoanScope.Facts := {baseCredit with context.borrowerRole := .given .no}
private def founder : StartupCreditProtection.StartupCase := ⟨.loan foundersLoan.context,
  ⟨creditRef,day 9,.independentProfession,.yes,.yes,.yes⟩,
  some ⟨creditRef,day 9,.netCredit,⟨7500000,"EUR",.yes⟩,.yes⟩,
  some ⟨creditRef,day 9,.no⟩⟩
private def largerFounder : StartupCreditProtection.StartupCase := {
  founder with amount := some ⟨creditRef,day 9,.netCredit,⟨7500001,"EUR",.yes⟩,.yes⟩ }
private def founderCase (a : StartupCreditProtection.StartupCase) (r : FounderReading := .includesRestrictionsInSection513) :
    Case := {central with funding := .loan foundersLoan,personallyProtected := .startUp a r}

private def delivery (title : String) (n : Std.Time.Day.Ordinal) : Delivery :=
  ⟨brokerRef,creditRef.borrower,act title n,.otherDurable .yes,.yes,.yes,.unknown⟩
private def disclosedItem : ChargeItem := ⟨"Auslagen für Akte B24",.maximum 2500,.yes⟩
private def commissions : CommissionNotice := ⟨delivery "Konkrete §-13-Unterrichtung" 2,
  .known 45000 .yes,.none .yes,.yes,.yes,.identified [disclosedItem] .yes⟩
private def forThirdOnly : CommissionNotice := {
  commissions with
  communication := delivery "Gesonderte Information vor dem finanzierten Abschluss" 7
  consumerFee := .unknown
  thirdPartyFee := .known 47000 .yes
  extras := .unknown }
private def noticeAfterFunding : CommissionNotice := {
  forThirdOnly with communication := delivery "Angaben erst nach dem tatsächlichen Darlehensabschluss" 11 }
private def differingFundingMark : Case := {
  assignedThird with chronology.futureOrCurrentFinancing := act "Als Abschluss bezeichnete spätere Marke" 15 }
private def mortgageDetails : MortgageNotice :=
  ⟨commissions.communication,.yes,.yes,.yes,.yes,.yes,.yes,.yes,.yes,.unknown⟩
private def written : Form.DeclarationFacts :=
  {readable := .yes, declarantNamed := .yes, declarationOnMedium := .yes,
   personallyAddressed := .yes, sufficientlyAccessibleRetention := .yes, unchangedReproduction := .yes}
private def textEvidence : TextEvidence := ⟨brokerRef,{declarations := .bilateral written written},.yes⟩
private def formsApart : Separation := ⟨brokerRef,"Vermittlungsurkunde P5","Finanzierungsantrag K9",.no⟩
private def contents : ContentsDelivery := ⟨delivery "Übermittelter Inhalt des Vermittlungsvertrags" 5,written,.yes⟩
private def checkedContract : Conditions := ⟨.found textEvidence,.found formsApart,
  .found (some commissions),.found none,.notDueForThisBrokerage .yes⟩
private def checkedMortgage : Conditions := {checkedContract with mortgageNotice := .found (some mortgageDetails)}
private def combinedForms : Conditions := {
  checkedContract with separation := .found {formsApart with combinedWithFinancingRequest := .yes} }
private def nonReadableEvidence : TextEvidence := {
  textEvidence with agreementAsRecorded.declarations := .bilateral written {written with readable := .no} }
private def nonReadableForm : Conditions := {checkedContract with written := .found nonReadableEvidence}
private def activeCheckbox : CheckboxEvidence :=
  ⟨brokerRef,act "Individuell aktiv markiertes Angebot" 5,act "Vorheriger Hinweis zur Markierung" 4,
    .active .yes,.yes,.unknown,.yes⟩
private def supplier : BrokerCapacity := .supplier .yes .yes
private def generalData : GeneralNotice := ⟨brokerRef,"Allgemeine Kreditinformation Version C",.yes,.yes,.yes,.yes,.no,.no⟩

private def advice : Advice := ⟨brokerRef,"Beratungsempfehlung A8","Beratungsvorgang M8",
  act "Persönliche Beratung angeboten" 1,act "Persönlicher Beratungstermin" 4,act "Beratungsvertrag geschlossen" 3,.yes⟩
private def foreignAdvice : Advice := {advice with ref.id := "Andere Vermittlung"}
private def detailed : PreliminaryDetails := ⟨delivery "Entgelt und Produktpalette der Beratung" 2,advice.id,.yes,.yes,.yes⟩
private def withDueAdvice : Conditions := {
  checkedContract with adviceNotice := .dueForThisAdvice advice (.found (some detailed)) .yes }
private def market : Mandate := .independent .yes
private def boundAgent : Mandate := .actsFor [creditRef.lender] .yes .yes .yes .unknown
private def review : ConsumerCreditAdvisoryServices.CustomerReview :=
  ⟨creditRef,advice.scopeId,advice.id,"Kundenakte F2",.occurred (day 2),
    .obtained .yes,.obtained .yes,.obtained .yes,.obtained .yes,.obtained .yes,.unknown⟩
private def portfolio : ProductInspection := ⟨brokerRef,advice.id,act "Geprüfte Kreditprodukte" 3,review,
  [⟨"Kreditprodukt K0",creditRef.lender,.yes⟩,⟨"Kreditprodukt K1",creditRef.lender,.yes⟩],
  .yes,.yes,.yes,.unknown⟩
private def adviceDelivered : AdvisoryFollowThrough := ⟨brokerRef,advice.id,
  .recommendsSuitable ["Kreditprodukt K0"] .yes,delivery "Passende Empfehlung bereitgestellt" 5,.yes,.no,.no,.unknown,.unknown⟩
private def adviceReportedBeforePerformed : AdvisoryFollowThrough := {
  adviceDelivered with delivered := delivery "Vorgebliches Ergebnis schon vor der Beratung" 1 }
private def sharedAdviceAndResult : AdvisoryFollowThrough := {
  adviceDelivered with
  delivered.received := advice.actualAdvice
  resultPartOfOrAfterAdviceAtSharedMarker := .yes }

private def payout : LoanBrokerageFees.Performance :=
  ⟨brokerRef,act "Darlehensbetrag ausgezahlt" 10,.receivedMoney .yes,.yes⟩
private def deadlineContext : ConsumerLoanWithdrawalPeriods.Context := {
  ConsumerLoanWithdrawalPeriodCases.scopeFor creditRef .general (day 9) with withdrawalRight.loan.context.asOf := day 24 }
private def deadline : ConsumerLoanWithdrawalPeriods.Clock := {
  ConsumerLoanWithdrawalPeriodCases.plain with
  context := deadlineContext
  initial := .recorded (doc creditRef (day 9))
  generalAdvice := .recorded ⟨received creditRef "Einschlägige Widerrufsbelehrung" (day 9),.yes,.yes⟩ }
private def fee : FeeClaim := ⟨brokerRef,.found 45000,.yes,payout,.expiredInLoanCalendar deadline,.yes,.none .yes⟩
private def oldCredit : LoanRef := {creditRef with loan := "Vorzeitig abzulösendes Darlehen C"}
private def refinancing : Refinancing := ⟨oldCredit,creditRef,.yes,.yes,
  ⟨oldCredit,.found (Std.Internal.mkRat 5 1),.yes⟩,
  ⟨creditRef,.found (Std.Internal.mkRat 5 1),.yes⟩,.yes⟩
private def moreInterest : Refinancing :=
  {refinancing with replacementRate.percent := .found (Std.Internal.mkRat 51 10)}

private def expenses : ExpenseClaim := ⟨brokerRef,disclosedItem.position,.yes,
  [⟨"Rechnung X1",act "Vermittlerauslage tatsächlich bezahlt" 8,.found 4000,.yes,.yes⟩],.yes⟩
private def lesserExpenses : ExpenseClaim := {
  expenses with expenses := [⟨"Rechnung Y2",act "Erforderliche kleinere Auslage" 8,.found 900,.yes,.yes⟩] }
private def connectedCharge : SeparateFee := ⟨brokerRef,creditRef.borrower,"Bearbeitungsentgelt für Vermittlung",.additionalConnectedCharge,.yes⟩
private def detrimental : Deviation := ⟨brokerRef,.compensationMaturity,"Bezahlung auch während Widerrufsfrist",
  act "Fälligkeit zum Nachteil vereinbart" 5,.yes,.yes,.yes⟩
private def circumvents : Arrangement := ⟨brokerRef,.associatedCharges,"Unzulässiges Entgelt als Pflichtservice bezeichnet",
  act "Gestaltung des Pflichtservice eingesetzt" 6,.yes,.yes⟩

set_option maxRecDepth 22000
set_option maxHeartbeats 110000000

theorem brokerage_scope_covers_paid_loan_and_aid_routes_with_specific_exclusions :
    central.applies.established ∧ ({central with method := .identifyingOpportunity}.applies).established ∧
    ({central with method := .otherClosingAssistance}.applies).established ∧ assignedThird.applies.established ∧
    ({central with remuneration := .free}.applies).established false ∧
    aidCase.applies.established ∧ excludedAid.exception.established ∧ excludedAid.applies.established false ∧
    olderBrokerage.applies.established false ∧ openG ({central with undertakenForThisCustomerAndFunding := .unknown}.applies) :=
  by
    repeat' apply And.intro
    all_goals decide +kernel

theorem eligible_start_up_enters_the_brokerage_rules_on_the_named_section_513_reading :
    (founderCase founder).applies.established ∧
    (founderCase largerFounder).applies.established false ∧
    (founderCase largerFounder (.activityOnly .yes)).applies.established ∧
    (founderCase {founder with crowdfunding := some ⟨creditRef,day 9,.yes⟩}).applies.established false ∧
    openG (founderCase {founder with amount := none}).applies :=
  by
    repeat' apply And.intro
    all_goals decide +kernel

theorem brokers_disclose_at_the_fitting_time_and_subordination_only_limits_two_duties :
    (commissions.complete central).established ∧ (forThirdOnly.complete assignedThird).established ∧
    (noticeAfterFunding.complete assignedThird).established false ∧
    openG (noticeAfterFunding.complete differingFundingMark) ∧
    (noticeAfterFunding.complete differingFundingMark).gaps.any (·.evidence == .disputed) ∧
    (forThirdOnly.complete {assignedThird with chronology.futureOrCurrentFinancing.observed := .unknown}).established ∧
    (forThirdOnly.complete central).established false ∧ (generalData.complete central).established ∧
    (mortgageDetails.complete commissions landCase).established ∧
    ({landCase with chronology.mediationBegan := act "Immobilienvermittlung begann zu früh" 1}
      |> mortgageDetails.complete commissions).established false ∧
    (correspondingDuty central .principalBroker .basic).established ∧
    (correspondingDuty central supplier .basic).established false ∧
    (correspondingDuty central supplier .draft).established false ∧
    (correspondingDuty central supplier .explanation).established ∧
    (correspondingDuty central .principalBroker .preferential).established false ∧
    (correspondingDuty landCase .principalBroker .automated).established false ∧
    (correspondingDuty landCase supplier .basic).established :=
  by
    repeat' apply And.intro
    all_goals decide +kernel

theorem broker_advice_separates_market_review_and_scope_of_a_qualifying_group :
    (advice.scope landCase).established ∧ (portfolio.marketReviewed advice landCase market).established ∧
    (advice.marketRequired landCase boundAgent).established false ∧
    (portfolio.limitedRangeReviewed advice landCase boundAgent).established ∧
    (advice.marketRequired landCase (.actsFor [creditRef.lender,"Zweiter Anbieter"] .yes .yes .yes .no)).established ∧
    openG (advice.marketRequired landCase .unknown) ∧
    (detailed.beforeAdvice advice central).established ∧
    (adviceDelivered.complied advice landCase).established ∧
    (adviceReportedBeforePerformed.complied advice landCase).established false ∧
    (adviceDelivered.complied {advice with actualAdvice.observed := .absent} landCase).established false ∧
    (sharedAdviceAndResult.complied advice landCase).established ∧
    openG ({sharedAdviceAndResult with resultPartOfOrAfterAdviceAtSharedMarker := .unknown}.complied advice landCase) :=
  by
    repeat' apply And.intro
    all_goals decide +kernel

theorem voidness_checks_the_exact_designated_failures_of_form_separation_and_preinformation :
    (checkedContract.void central).established false ∧ (checkedMortgage.void landCase).established false ∧
    (checkedContract.void landCase).established ∧ (nonReadableForm.void central).established ∧
    (combinedForms.void central).established ∧
    (combinedForms.void assignedThird).established false ∧
    ({checkedContract with ordinaryNotice := .found none}.void central).established ∧
    openG ({checkedContract with ordinaryNotice := .unknown}.void central) ∧
    (withDueAdvice.void central).established false ∧
    ({withDueAdvice with adviceNotice := .dueForThisAdvice advice (.found none) .yes}.void central).established ∧
    openG ({withDueAdvice with adviceNotice := .dueForThisAdvice advice (.found none) .unknown}.void central) ∧
    openG ({withDueAdvice with adviceNotice := .dueForThisAdvice foreignAdvice (.found none) .yes}.void central) ∧
    (activeCheckbox.sufficient central).established ∧
    ({activeCheckbox with selection := .preselected .yes}.sufficient central).established false ∧
    (contents.satisfied central).established :=
  by
    repeat' apply And.intro
    all_goals decide +kernel

theorem fees_are_due_after_performance_and_legal_expiry_unless_known_early_refinancing_increases_apr :
    deadline.calendarEnd.2 = (date 2026 12 23 86399).tick? ∧
    (fee.owed central checkedContract).established ∧ fee.amount central checkedContract = some 45000 ∧
    ({fee with amountAgreedCents := .found 0}.owed central checkedContract).established false ∧
    ({fee with amountAgreedCents := .found 0}.amount central checkedContract) = none ∧
    ({fee with amountAgreedCents := .unknown}.owed central checkedContract).established ∧
    openG ({fee with amountAgreedCents := .unknown}.withAmount central checkedContract) ∧
    ({fee with withdrawal := .stillAvailable}.owed central checkedContract).established false ∧
    ({fee with withdrawal := .exercisedInTime}.owed central checkedContract).established false ∧
    ({fee with performance.asProvided := .unavailable}.owed central checkedContract).established false ∧
    (fee.owed central combinedForms).established false ∧
    ({fee with replacement := .assessed refinancing}.owed central checkedContract).established ∧
    ({fee with replacement := .assessed moreInterest}.owed central checkedContract).established false ∧
    ({fee with replacement := .assessed {moreInterest with brokerKnowsThisEarlyReplacement := .no}}.owed
      central checkedContract).established ∧
    openG ({fee with replacement := .assessed {refinancing with previousBrokerageCostsExcluded := .unknown}}.owed central checkedContract) :=
  by
    repeat' apply And.intro
    all_goals decide +kernel

theorem actual_agreed_expenses_are_capped_independently_of_the_brokers_commission :
    (connectedCharge.prohibited central).established ∧
    ({connectedCharge with kind := .agreedAdvisoryCharge}.prohibited central).established false ∧
    (expenses.basis central checkedContract).established ∧
    (expenses.amount central checkedContract).2 = some 2500 ∧
    ({expenses with reimbursementAgreed := .no}.amount central checkedContract).2 = none ∧
    (expenses.amount central {checkedContract with ordinaryNotice := .found (some
      {commissions with extras := .none .yes})}).1.established false ∧
    (lesserExpenses.amount central checkedContract).2 = some 900 :=
  by
    repeat' apply And.intro
    all_goals decide +kernel

theorem statutory_protection_survives_a_detrimental_term_and_an_established_circumvention_separately :
    (detrimental.prohibited central).established ∧
    ({detrimental with worsensConsumersPosition := .no}.prohibited central).established false ∧
    (circumvents.statuteStillApplies central).established ∧
    openG ({circumvents with actuallyCircumventsIdentifiedRule := .unknown}.statuteStillApplies central) :=
  by
    repeat' apply And.intro
    all_goals decide +kernel

private def entry (key source outcome : String) (c : Case) (result : Guard) : Branch String :=
  ⟨key,[source],c.ref.id,outcome,result,none⟩

private def scopeCase (id text : String) (c : Case) : PackageCase :=
  ⟨"BROKER-" ++ id,text,[
    entry "scope" transactionSource "Die entgeltliche Vermittlungsleistung fällt in den Untertitel." c c.applies,
    entry "activity" c.method.source "Die benannte Tätigkeit ist für diese Finanzierung erfasst." c c.applies,
    entry "exception" exceptionsSource "Für die bezeichnete Finanzierungshilfe greift die gesetzliche Ausnahme." c c.exception,
    entry "founders" founderSource "Die konkret geprüfte Existenzgründung steht Verbrauchern gleich." c
      (match c.personallyProtected with
       | .startUp facts profile => c.founderQualifies facts profile
       | _ => .bottom)
  ],c.chronology.asOf.tick?,[],[]⟩

private def disclosureCase (id text : String) (c : Case) (info : CommissionNotice) (role : BrokerCapacity) : PackageCase :=
  ⟨"BROKER-" ++ id,text,[
    entry "actual-commission-notice" informationSource "Unterrichtung nach Art. 247 § 13 Abs. 2 ist ordnungsgemäß gegeben." c (info.complete c),
    entry "actual-mortgage-notice" informationSource "Zusätzliche Angaben für die Immobilienvermittlung sind pflichtgemäß erteilt." c (mortgageDetails.complete info c),
    entry "general-finance-information" informationSource "Die allgemeinen Kreditangaben sind pflichtgemäß bereitgestellt." c (generalData.complete c),
    entry "corresponding-491a-basic-duty" correspondingSource "§ 491a Abs. 1 ist auf diesen Vermittler in der geprüften Finanzierung entsprechend anzuwenden." c (correspondingDuty c role .basic),
    entry "subordinate-exception" subordinateSource "§ 491a Abs. 1 und 2 treffen diesen nur untergeordnet vermittelnden Leistungserbringer in dieser Finanzierung nicht." c (role.subordinateException c),
    entry "corresponding-491a-explanation" correspondingSource "Die Pflicht zu angemessenen Erläuterungen bleibt in dieser Finanzierung einschlägig." c (correspondingDuty c role .explanation)
  ],c.chronology.asOf.tick?,[],[]⟩

private def formCase (id text : String) (c : Case) (f : Conditions) (agree : CheckboxEvidence := activeCheckbox) : PackageCase :=
  ⟨"BROKER-" ++ id,text,[
    entry "text-form" formSource "Der konkrete Vertrag genügt anhand der Erklärungen beider Parteien der Textform." c (f.textForm c),
    entry "documents-kept-apart" separationSource "Der Vertrag ist vom Finanzierungsantrag getrennt gehalten." c (f.keptApart c),
    entry "checkbox-selection" checkboxSource "Der geprüfte Erklärungsweg genügt dem entsprechenden § 492 Abs. 1a." c (agree.sufficient c),
    entry "contract-contents-delivered" contentsSource "Der Vermittler hat den tatsächlichen Inhalt des Vertrages in Textform mitgeteilt." c (contents.satisfied c),
    entry "brokerage-void" voidSource "Der Vermittlungsvertrag ist aus einem genau benannten Grund des § 655b Abs. 2 nichtig." c (f.void c)
  ],c.chronology.asOf.tick?,[],[]⟩

private def adviceCase (id text : String) (m : Mandate) : PackageCase :=
  ⟨"BROKER-" ++ id,text,[
    entry "broker-advice-duties" advisorySource "§ 511 ist auf die konkret angebotene Beratung entsprechend anwendbar." landCase (advice.scope landCase),
    entry "market-considered" marketSource "Eine ausreichende Auswahl verfügbarer Darlehensverträge des Marktes ist entsprechend geprüft." landCase (portfolio.marketReviewed advice landCase m),
    entry "tied-lender-products-considered" tiedSource "Aufgrund der gesetzlich bestimmten Bindung genügt die Prüfung der verantwortlichen Darlehensgeber." landCase (portfolio.limitedRangeReviewed advice landCase m)
  ],landCase.chronology.asOf.tick?,[],[]⟩

private def adviceResultCase (id text : String) (review : AdvisoryFollowThrough) (particularAdvice : Advice := advice) : PackageCase :=
  ⟨"BROKER-" ++ id,text,[
    entry "performed-advice-and-result" advisorySource
      "Durchführung und rechtlich zugeordnete Ergebnismitteilung der konkreten Beratung sind belegt."
      landCase (review.complied particularAdvice landCase)
  ],landCase.chronology.asOf.tick?,[],[]⟩

private def payable (id text : String) (fees : FeeClaim) (f : Conditions := checkedContract) : PackageCase :=
  let amount := fees.amount central f
  ⟨"BROKER-" ++ id,text,[
    entry "consumer-commission-due" remunerationSource
      (amount.elim "Vermittlungsvergütung ist dem Grunde nach geschuldet." (fun value => s!"Die Vermittlungsvergütung beträgt {value} Cent.")) central
      (fees.owed central f),
    entry "exact-consumer-commission" remunerationSource
      "Der konkret geschuldete Betrag der Vermittlungsvergütung ist bestimmt." central (fees.withAmount central f),
    entry "equal-or-lower-effective-apr" reschedulingSource "Die einschlägig verglichene neue Finanzierung ist beim effektiven Jahreszins nicht teurer." central
      (match fees.replacement with | .assessed terms => terms.nonIncreasing central | _ => .bottom),
    entry "old-broker-costs-excluded" priorAprSource "Alter gesetzlicher Vergleichszins ist wegen ausgeschlossener Alt-Vermittlungskosten als Vergleichswert belegt." central
      (match fees.replacement with
       | .assessed terms => .all [terms.triggered central,
           fact priorAprSource "Alte Vermittlungskosten sind beim Altzins herausgerechnet" terms.previousBrokerageCostsExcluded]
       | _ => .bottom)
  ],central.chronology.asOf.tick?,[],[]⟩

private def extraCase (id text : String) (additional : SeparateFee) (e : ExpenseClaim) (f : Conditions) : PackageCase :=
  let (ceiling,amount) := e.amount central f
  ⟨"BROKER-" ++ id,text,[
    entry "additional-fee-prohibited" furtherFeesSource "Die konkret damit zusammenhängende zusätzliche Gebührenvereinbarung ist verboten." central (additional.prohibited central),
    entry "necessary-incurred-expenses" expensesSource "Die erforderlichen tatsächlich entstandenen Auslagen unterfallen einer konkreten Vereinbarung." central (e.basis central f),
    entry "disclosed-expense-limit" expenseCeilingSource
      (amount.elim "Erstattungsbetrag ist durch die mitgeteilte Höchstgrenze bestimmt." (fun value => s!"Erstattungsbetrag nach Höchstgrenze {value} Cent.")) central ceiling
  ],central.chronology.asOf.tick?,[],[]⟩

private def protectionCase (id text : String) (deviation : Deviation) (arrangement : Arrangement) : PackageCase :=
  ⟨"BROKER-" ++ id,text,[
    entry "detrimental-deviation-prohibited" mandatorySource "Die konkret geprüfte nachteilige Abweichung ist ausgeschlossen." central (deviation.prohibited central),
    entry "protection-applies-despite-arrangement" circumventionSource "Der gesetzliche Schutz gilt auch bei der konkret eingesetzten anderweitigen Gestaltung weiter." central (arrangement.statuteStillApplies central)
  ],central.chronology.asOf.tick?,[],[]⟩

def package : Package := ⟨"consumer-loan-brokerage",
  "Vermittlung von Verbraucherdarlehen und Finanzierungshilfen, §§ 655a bis 655e BGB",[
  scopeCase "PAID-BROKER" "Die Unternehmerin übernimmt die entgeltliche Vermittlung dieses Verbraucherdarlehens." central,
  scopeCase "OPPORTUNITY" "Für die Vergütung übernimmt die Vermittlerin den konkreten Nachweis der Abschlussgelegenheit." {central with method := .identifyingOpportunity},
  scopeCase "ASSISTANCE" "Die entgeltliche Agentur hilft ausdrücklich auf andere Weise beim Abschluss." {central with method := .otherClosingAssistance},
  scopeCase "PAYMENT-BY-THIRD" "Ein Dritter ist zahlungspflichtig und ausschließlich Auftraggeber." assignedThird,
  scopeCase "AID" "Der Verbraucher nimmt eine nach § 506 entsprechende Finanzierungshilfe in Anspruch." aidCase,
  scopeCase "PLEDGE-EXCEPTION" "Die andere Finanzierungshilfe beschränkt die Haftung nachweislich auf eine übergebene Pfandsache." excludedAid,
  scopeCase "PREVIOUS-RELATIONSHIP" "Der Verbraucher und der Vermittler haben ihre Vereinbarung schon am 19. November 2026 abgeschlossen." olderBrokerage,
  scopeCase "FOUNDER-AT-LIMIT" "Geprüfte Existenzfinanzierung einer natürlichen Person mit maßgeblichem Betrag von genau 75.000 Euro." (founderCase founder),
  scopeCase "FOUNDER-ABOVE-LIMIT" "Bei derselben Gründung übersteigt der maßgebliche Betrag die Schwelle um einen Cent." (founderCase largerFounder),
  scopeCase "FOUNDER-ALTERNATIVE-PROFILE" "Derselbe Fall mit einer ausdrücklich künstlichen, auf die Gründungstätigkeit beschränkten Verweisungslesart." (founderCase largerFounder (.activityOnly .yes)),
  disclosureCase "CONSUMER-DISCLOSURE" "Der Verbraucher beauftragt die Vermittlerin und erhält die Informationen zum Entgelt, zur Stellung und zu Nebenentgelten rechtzeitig." central commissions .principalBroker,
  disclosureCase "ONLY-THIRD-DISCLOSURE" "Ausschließlich eine Dritte hat die Vermittlerin beauftragt. Die für Verbraucher geschuldeten Angaben sind vor Abschluss des vermittelten Darlehens zugänglich." assignedThird forThirdOnly .principalBroker,
  disclosureCase "THIRD-DISCLOSURE-AFTER-CLOSING" "Die Unterrichtung erfolgt erst nach dem konkret feststehenden Darlehensabschluss." assignedThird noticeAfterFunding .principalBroker,
  disclosureCase "THIRD-DISCLOSURE-CLOSING-STAMP-DISPUTED" "Vermittlungsakte und Darlehensakte nennen für denselben Darlehensabschluss verschiedene Zeitpunkte." differingFundingMark noticeAfterFunding .principalBroker,
  disclosureCase "SUBORDINATE-RETAILER" "Der Warenanbieter ist nur untergeordneter Vermittler eines allgemeinen Verbraucherdarlehens." central commissions supplier,
  disclosureCase "SUBORDINATE-MORTGAGE" "Die Vermittlung betrifft einen grundpfandrechtlich gesicherten Vertrag und die Unterrichtung erfolgt vor Beginn der Vermittlung." landCase commissions supplier,
  disclosureCase "EARLY-MORTGAGE-WORK" "Der Vermittler begann die Immobilienvermittlung schon vor der konkreten gemeinsamen Unterrichtung." {landCase with chronology.mediationBegan := act "Immobilienvermittlung zuerst" 1} commissions .principalBroker,
  adviceCase "MARKET-ADVICE" "Eine unabhängige Vermittlerin prüft in einer individuellen Immobilienberatung eine als ausreichend eingestufte Marktpalette." market,
  adviceCase "TIED-ADVICE" "Ein Darlehensgeber trägt für die in seinem Namen tätige Vermittlerin volle und vorbehaltlose Verantwortung." boundAgent,
  adviceCase "BINDING-OPEN" "Die rechtlich maßgebliche Bindung und der erforderliche Prüfbereich bleiben ungeklärt." .unknown,
  adviceResultCase "ACTUAL-ADVICE-COMPLETED" "Die tatsächlich durchgeführte Beratung wird mit einer späteren Ergebnismitteilung belegt." adviceDelivered,
  adviceResultCase "RESULT-BEFORE-ACTUAL-ADVICE" "Die als Beratungsergebnis angeführte Mitteilung liegt vor der tatsächlichen Beratung." adviceReportedBeforePerformed,
  adviceResultCase "RESULT-WITHOUT-ACTUAL-ADVICE" "Die tatsächliche Durchführung einer Beratung ist ausdrücklich ausgeschlossen." adviceDelivered {advice with actualAdvice.observed := .absent},
  adviceResultCase "ADVICE-AND-RESULT-IN-SAME-ACT" "Im selben bestätigten Vorgang findet die Beratung statt und wird das zugehörige Ergebnis mitgeteilt." sharedAdviceAndResult,
  formCase "CONTRACT-FORM" "Die Erklärungen liegen eigenständig in Textform vor und der Inhalt ist mitgeteilt." central checkedContract,
  formCase "COMBINED-DOCUMENTS" "Der Vermittlungsvertrag ist tatsächlich mit dem Finanzierungsantrag verbunden." central combinedForms,
  formCase "TEXT-FORM-MISSING" "Eine der Vertragsurkunden ist nachweislich nicht lesbar." central nonReadableForm,
  formCase "NO-MANDATORY-NOTICE" "Die vollständig beschriebene Akte belegt ausdrücklich, dass die erforderliche Unterrichtung fehlt." central {checkedContract with ordinaryNotice := .found none},
  formCase "UNKNOWN-NOTICE" "Ob die vorgeschriebenen Angaben erteilt wurden, ist in der Akte offen." central {checkedContract with ordinaryNotice := .unknown},
  formCase "PRESELECTED" "Die voreingestellte Markierung ist der einzige Beleg für Zustimmung. Die besonderen Nichtigkeitsgründe bleiben getrennt geprüft." central checkedContract {activeCheckbox with selection := .preselected .yes},
  formCase "ADVICE-DETAILS-MISSING" "Eine für diese Beratung erforderliche vorherige Mitteilung zum Entgelt und Beratungsumfang ist ausdrücklich ausgeblieben." central {checkedContract with adviceNotice := .dueForThisAdvice advice (.found none) .yes},
  formCase "ADVICE-DUTY-OPEN" "Ein Beratungsdetail fehlt. Ob sein Fehlen für die konkret zugeordnete Beratung beim Abschluss erheblich war, bleibt offen." central {checkedContract with adviceNotice := .dueForThisAdvice advice (.found none) .unknown},
  formCase "ADVICE-DOCUMENT-FOR-OTHER-BROKERAGE" "Die fehlende Beratungsauskunft betrifft eine andere Vermittlung." central {checkedContract with adviceNotice := .dueForThisAdvice foreignAdvice (.found none) .yes},
  payable "COMMISSION-DUE" "Darlehensauszahlung wird genau der Vermittlung zugeordnet. Die bewiesene Widerrufsfrist ist ohne Ausübung abgelaufen." fee,
  payable "ZERO-COMMISSION" "Die vereinbarte Vergütung von null Euro trägt keine positive Zahlungspflicht." {fee with amountAgreedCents := .found 0},
  payable "COMMISSION-AMOUNT-OPEN" "Die Vermittlervergütung ist dem Grunde nach vereinbart, der tatsächliche Betrag ist noch offen." {fee with amountAgreedCents := .unknown},
  payable "WITHDRAWAL-STILL-POSSIBLE" "Die Darlehensnehmerin könnte nach geltendem Recht noch widerrufen." {fee with withdrawal := .stillAvailable},
  payable "NO-PAYMENT" "Das konkret vermittelte Darlehen ist tatsächlich nicht geleistet worden." {fee with performance.asProvided := .unavailable},
  payable "NO-HIGHER-APR" "Die Vermittlerin kennt die vorzeitige Ablösung. Alter bereinigter und neuer effektiver Jahreszins betragen je fünf Prozent." {fee with replacement := .assessed refinancing},
  payable "HIGHER-APR" "Die bekannten zugeordneten Umschuldungszinsen steigen von fünf auf 5,1 Prozent." {fee with replacement := .assessed moreInterest},
  payable "OLD-APR-MISSING" "Bei der bekannten Umschuldung ist ungeklärt, ob der alte ausgewiesene Jahreszins ohne Vermittlungskosten berechnet wurde." {fee with replacement := .assessed {refinancing with previousBrokerageCostsExcluded := .unknown}},
  extraCase "EXPENSE-LIMIT" "Tatsächliche notwendige Auslagen von 40 Euro unterliegen dem mitgeteilten Höchstbetrag von 25 Euro." connectedCharge expenses checkedContract,
  extraCase "COUNSELLING-FEE" "Eine konkret vereinbarte Beratungsvergütung wird vom sonstigen Entgeltverbot als eigene Kategorie behandelt." {connectedCharge with kind := .agreedAdvisoryCharge} expenses checkedContract,
  extraCase "EXPENSE-WAS-NOT-AGREED" "Auch tatsächlich entstandene Auslagen sind ohne vereinbarte Kostenerstattung nicht als Vertragsforderung abgedeckt." connectedCharge {expenses with reimbursementAgreed := .no} checkedContract,
  protectionCase "DETRIMENTAL-DEVIATION-AND-CIRCUMVENTION" "Der Verbraucher soll nachweislich früher zahlen, und eine weitere konkrete Gestaltung umgeht den Schutz gegen Nebenentgelte." detrimental circumvents,
  protectionCase "CIRCUMVENTION-CLASSIFICATION-OPEN" "Der in der Vereinbarung geprüfte Nachteil ist ausgeschlossen. Die rechtliche Bewertung der anderweitigen Gestaltung bleibt offen." {detrimental with worsensConsumersPosition := .no} {circumvents with actuallyCircumventsIdentifiedRule := .unknown}
]⟩

end GermanLegalLean.BGB.LoanBrokerageCases
