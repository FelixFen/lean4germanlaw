import GermanLegalLean.Statutes.BGB.AssociatedConsumerContracts

namespace GermanLegalLean.BGB.AssociatedConsumerContractsCases

open AssociatedConsumerContracts
open AvoidanceGrounds (Moment)
open ConsumerWithdrawalBasics (Notice)
open LinkedConsumerLoanContracts (Exercise LinkReview Cooperation)
open LinkedConsumerLoanWithdrawal (LinkedDigitalCompensation RegimeReview)
open PerformanceBreach (Occurrence)
open Std.Time

private def day (d : Day.Ordinal) : Moment := ⟨PlainDate.ofYearMonthDayClip 2033 6 d,0⟩
private def tick (d : Day.Ordinal) : Tick := (day d).tick?.getD 0
private def recorded (name : String) (d : Day.Ordinal) : Occurrence := ⟨name,tick d,.yes⟩
private def customer := "Mina Werner"
private def trader := "Ferienanlage am See"
private def operator := "Shuttle H"
private def creditFirm := "Kreditinstitut Q"
private def originalId := "Ferienpunkte A15"
private def secondId := "Transferpaket S10"
private def creditId := "Ferienkredit Q8"
private def creditPerformance := "Jahreswoche 23 im Ferienhaus W"
private def transferPerformance := "Hin- und Rückfahrt für diese Ferienwoche"

private def agreement (id other : String) (d : Day.Ordinal) : ConsumerWithdrawalBasics.Context :=
  ⟨⟨id,customer,other,tick d,.yes,.yes,.given .yes,.given .yes,.yes⟩,tick 29,
    recorded (id ++ " ursprünglich erklärt") d,.yes⟩

private def origin := agreement originalId trader 3
private def companion := agreement secondId operator 4
private def secondSameProvider := agreement secondId trader 4
private def credit := agreement creditId creditFirm 4
private def cancel : Exercise :=
  let name := "Ausdrücklicher Widerruf der Ferienpunkte"
  let notice : Notice := {
    contract := originalId,sourceDeclaration := origin.originalDeclaration.name,made := recorded name 8,
    consumer := customer,business := trader,clearlyWithdrawsThisDeclaration := .yes,
    delivery := some (.assessed ⟨name,trader,⟨tick 8,tick 9,.yes,.yes⟩,.yes⟩),
    dispatch := some ⟨name,customer,trader,recorded "Ausgang Widerruf Ferienpunkte" 8⟩}
  ⟨notice,.separatelyAssessed ⟨originalId,customer,trader,"§ 485 Abs. 1 BGB",origin.asOf,.yes⟩,
    ⟨originalId,.separatelyAssessed "Gesonderte Fristprüfung nach § 356c BGB" (tick 22 - 1) .yes⟩,none⟩
private def notLinked : RelationshipCheck :=
  ⟨originalId,secondId,customer,tick 29,"§ 358 Abs. 3 BGB, konkret geprüfte Verbindungsvoraussetzungen",.no⟩
private def thirdAgreement : ProviderAgreement := ⟨originalId,secondId,trader,operator,transferPerformance,
  recorded "Abrede mit Shuttle H zur konkreten Ferienwoche" 2,.yes,.unknown⟩
private def serviceRelation : PerformanceRelation := ⟨originalId,secondId,transferPerformance,.yes,.yes,.thirdParty thirdAgreement⟩
private def thirdParty : Review :=
  ⟨⟨origin,companion,.yes⟩,cancel,.separatelyAssessed notLinked,.recorded serviceRelation,.absent .yes⟩
private def direct : Review :=
  {thirdParty with pair.companion := secondSameProvider,relation := .recorded {serviceRelation with provider := .primaryBusiness trader .yes}}
private def financing : ExclusiveCredit := ⟨originalId,creditId,creditFirm,customer,trader,creditPerformance,
  .found creditPerformance,.yes,.yes,.yes⟩
private def creditReview : Review := {
  thirdParty with
  pair.companion := credit
  linked := .separatelyAssessed {notLinked with companion := creditId}
  relation := .absent .yes
  credit := .recorded financing }
private def scopeLoan : ConsumerLoanScope.Facts := {
  context := ⟨⟨creditId,creditFirm,customer⟩,day 4,day 29,.concluded,.given .yes,.given .yes,.yes,.yes,.yes⟩
  paid := .yes
  pledge := .absent .yes
  employer := .absent .yes
  publicInterest := .absent .yes
  security := .absent .yes
  landPurpose := .absent .yes
  equity := .absent .yes
  court := ⟨none,.yes⟩
  repaymentAdjustments := .absent .yes }
private def cooperation : Cooperation := ⟨creditFirm,trader,creditId,originalId,.yes,.yes,.no,.no⟩
private def verifiedLinkedCredit : LinkReview := ⟨⟨origin,credit,.service,.yes,.yes,.no,some creditPerformance⟩,
  ⟨.no,some cooperation,.no⟩,none,some ⟨scopeLoan,.absent .yes,.absent .yes,.absent .yes⟩⟩
private def overlaps358 : Review := {creditReview with linked := .bySection358 verifiedLinkedCredit}
private def examinedNotLinked : Review :=
  let noCollaboration := {verifiedLinkedCredit with ordinary.thirdParty := some {cooperation with marketing := .no}}
  {creditReview with linked := .bySection358 noCollaboration}
private def contraryLoanFile : Review :=
  {creditReview with linked := .bySection358 {verifiedLinkedCredit with pair.loan.contract.concluded := .no}}
private def conflictedCreditPurpose : Review :=
  {creditReview with linked := .bySection358 {verifiedLinkedCredit with pair.financedInWholeOrInPart := .no}}
private def relationFrom (a : ProviderAgreement) : Review :=
  {thirdParty with relation := .recorded {serviceRelation with provider := .thirdParty a}}
private def fees : Expense := ⟨secondId,customer,recorded "Tatsächlich gezahlte Reservierungsgebühr" 5,.conclusion,.yes,.yes,.found 4200⟩
private def holiday : HolidayReview := ⟨originalId,.partTimeHousing,.yes⟩
private def lodging : PaymentPosition :=
  ⟨secondId,.lodging,recorded "Zur Nutzung überlassenes Zimmer zum Shuttlepaket" 7,.yes⟩
private def digital : LinkedDigitalCompensation := ⟨secondId,"Zugangsdatei zum Zusatzprodukt",
  recorded "Vertraglich vorgesehene Datei geliefert" 6,.yes,.yes,.yes,.yes,.yes,.yes,.unknown⟩
private def ordinary : RegimeReview := ⟨secondId,.ordinary,.yes⟩
private def onPremises : RegimeReview := ⟨secondId,.instalmentOnPremises,.yes⟩
private def remote : RegimeReview := ⟨secondId,.instalmentRemote,.yes⟩
private def loanRules : RegimeReview := ⟨creditId,.finance,.yes⟩
private def openIssue (g : Guard) : Bool := !(g.established || g.established false)

set_option maxRecDepth 16000
set_option maxHeartbeats 40000000

theorem the_specific_relation_needs_the_same_business_or_the_assigned_third_party_agreement :
    let otherService := {thirdAgreement with agreedPerformance := "Örtliche Tagesfahrt"}
    thirdParty.ordinary.established ∧ direct.ordinary.established ∧
    ({thirdParty with relation := .recorded {serviceRelation with refersToOrigin := .no}}.ordinary).established false ∧
    ({thirdParty with relation := .recorded {serviceRelation with provider := .thirdParty otherService}}.ordinary).established false ∧
    openIssue ({thirdParty with relation := .recorded {serviceRelation with provider := .unknown}}.ordinary) := by decide

theorem an_exclusively_financing_loan_needs_the_legally_precise_designation_for_this_performance :
    creditReview.exclusiveLoan.established ∧
    ({creditReview with credit := .recorded {financing with exclusivelyFundsOrigin := .no}}.exclusiveLoan).established false ∧
    ({creditReview with credit := .recorded {financing with specificallyDescribedInLoan := .found "Andere Woche"}}.exclusiveLoan).established false ∧
    openIssue ({creditReview with credit := .recorded {financing with descriptionLegallyPrecise := .unknown}}.exclusiveLoan) := by decide

theorem an_established_linked_loan_bars_the_associated_release_and_an_unknown_classification_stays_open :
    thirdParty.releases.established ∧ examinedNotLinked.releases.established ∧
    overlaps358.associated.established ∧ overlaps358.releases.established false ∧
    openIssue contraryLoanFile.releases ∧
    conflictedCreditPurpose.exclusiveLoan.established ∧ openIssue conflictedCreditPurpose.releases ∧
    openIssue ({thirdParty with linked := .unknown}.releases) ∧
    ({thirdParty with pair.companion := agreement secondId operator 10}.releases).established false := by decide

theorem a_later_third_party_agreement_cannot_support_release_at_the_earlier_withdrawal :
    let late := {thirdAgreement with agreement.atTime := tick 14}
    let shared := {thirdAgreement with agreement.atTime := tick 9}
    (relationFrom late).ordinary.established ∧ !(relationFrom late).releases.established ∧
    openIssue (relationFrom shared).releases ∧
    (relationFrom {shared with agreementEstablishedAtWithdrawalIfSharedTime := .yes}).releases.established := by decide

theorem the_corresponding_restitution_only_targets_the_associated_contract_and_its_kind :
    (thirdParty.corresponds ordinary .general355).established ∧
    (creditReview.corresponds loanRules .finance357b).established ∧
    (thirdParty.corresponds {ordinary with contract := originalId} .general355).established false ∧
    (thirdParty.corresponds onPremises .instalment357d).established ∧
    (thirdParty.corresponds onPremises .consumer357Remainder).established false ∧
    (thirdParty.corresponds remote .consumer357Remainder).established ∧
    (thirdParty.digitalCompensation digital).established ∧
    ({thirdParty with linked := .unknown}.digitalCompensation {digital with requiredContractConfirmationSupplied := .no}).established false := by decide

theorem special_holiday_costs_refund_and_remuneration_require_their_own_assignments :
    (holiday.noCosts thirdParty).established ∧
    ({holiday with family := .longTermHoliday}.noCosts thirdParty).established ∧
    ({holiday with family := .other}.noCosts thirdParty).established false ∧
    openIssue ({holiday with family := .unknown}.noCosts thirdParty) ∧
    (fees.refund holiday thirdParty).2 = some 4200 ∧
    ({fees with paidByConsumer := .no}.refund holiday thirdParty).2 = none ∧
    ({fees with companion := originalId}.refund holiday thirdParty).1.established false ∧
    (lodging.excluded holiday thirdParty).established ∧
    ({lodging with kind := .outside}.excluded holiday thirdParty).established false := by decide

private def casePrefix := "associated-consumer-contracts-"
private def finding (subject name source outcome : String) (g : Guard) : Branch String :=
  ⟨casePrefix ++ name,[source],subject,outcome,g,none⟩

private def hearing (id description : String) (review : Review := thirdParty) (rules : RegimeReview := ordinary)
    (holidayCheck : HolidayReview := holiday) (expense : Expense := fees) (charge : PaymentPosition := lodging)
    (digitalCase : LinkedDigitalCompensation := {digital with nonphysicalDigitalContentForPrice := .no}) : PackageCase :=
  let subject := review.pair.companion.contract.id
  let (payable,amount) := expense.refund holidayCheck review
  ⟨casePrefix ++ id,description,[
    finding subject "service-connection" relationSource "Der zweite Vertrag hat den konkreten Leistungsbezug und die erforderliche Zuordnung zum Leistenden."
      review.ordinary,
    finding subject "exclusively-financing-loan" exclusiveLoanSource "Das ausschließlich finanzierende Darlehen bezeichnet die Leistung aus dem widerrufenen Vertrag mit der erforderlichen Genauigkeit."
      review.exclusiveLoan,
    finding subject "lose-binding-effect" releaseSource "Der wirksame Ausgangswiderruf löst die Bindung an die Erklärung zu genau diesem zusammenhängenden Vertrag."
      review.releases,
    finding subject "restitution" returnSource "Für den zugeordneten zusammenhängenden Vertrag gilt die allgemeine Rückgewähr nach § 355 Abs. 3 entsprechend."
      (review.corresponds rules .general355),
    finding subject "financial-restitution" returnSource "Für die Rückgewähr zu dieser Finanzdienstleistung gilt § 357b entsprechend."
      (review.corresponds rules .finance357b),
    finding subject "ordinary-restitution" returnSource "Für die zugeordnete Art des zweiten Vertrags greift die entsprechende Rückgewähr nach § 357 Abs. 5, 7 und 8."
      (review.corresponds rules .consumer357Remainder),
    finding subject "instalment-restitution" returnSource "Für den vor Ort geschlossenen Ratenlieferungsvertrag sind § 357d Satz 2 und 3 entsprechend anzuwenden."
      (review.corresponds rules .instalment357d),
    finding subject "digital-restitution" returnSource "Für die zugeordneten digitalen Inhalte greifen die besonderen Voraussetzungen für Wertersatz."
      (review.digitalCompensation digitalCase),
    finding subject "holiday-cost-exclusion" holidaySource "Für den zusammenhängenden Vertrag fallen der Kundin keine Kosten zur Last."
      (holidayCheck.noCosts review),
    finding subject "paid-expense" holidaySource
      (amount.elim "Die geprüfte Kostenposition hat keinen gestützten Erstattungsbetrag."
        (fun cents => s!"Der Kundin sind für die konkret bezeichnete Ausgabe {cents} Cent zu erstatten.")) payable,
    finding subject "excluded-remuneration" holidaySource "Die zugeordnete Vergütung für Dienst oder Gebrauchsüberlassung ist ausgeschlossen."
      (charge.excluded holidayCheck review)
  ],some review.pair.companion.asOf,[],[]⟩

def package : Package :=
  let otherService := {thirdAgreement with agreedPerformance := "Ausflug ohne Bezug zur Ferienwoche"}
  ⟨"associated-consumer-contracts","Zusammenhängende Verträge nach § 360 BGB",[
  hearing "third-party-service" "Die Ferienkundin widerruft den Ferienvertrag wirksam. Die Beförderung für genau dieselbe Ferienwoche beruht auf der zugeordneten Abrede mit dem Drittanbieter.",
  hearing "same-provider" "Der Ferienunternehmer hat sich im zweiten Vertrag selbst zur Zusatzleistung für dieselbe Ferienwoche verpflichtet." direct,
  hearing "foreign-performance-agreement" "Die vorgelegte Drittvereinbarung betrifft eine andere Beförderungsleistung."
    {thirdParty with relation := .recorded {serviceRelation with provider := .thirdParty otherService}},
  hearing "loan-purpose-and-description" "Das Darlehen finanziert ausschließlich die bezeichnete Ferienwoche und seine Urkunde bezeichnet genau diese Leistung. Der Finanzierung fehlt die wirtschaftliche Einheit nach § 358 Abs. 3."
    examinedNotLinked loanRules,
  hearing "additional-purpose" "Der Kredit dient zusätzlich der Anschaffung eines Fahrrads und damit einem weiteren Zweck."
    {creditReview with credit := .recorded {financing with exclusivelyFundsOrigin := .no}} loanRules,
  hearing "precision-unresolved" "Die Leistung ist dem Kredit zugeordnet. Ob die Darlehensurkunde sie rechtlich hinreichend genau beschreibt, bleibt offen."
    {creditReview with credit := .recorded {financing with descriptionLegallyPrecise := .unknown}} loanRules,
  hearing "section-358-precludes" "Der konkret zugeordnete Ferienkredit erfüllt durch die zusätzliche Mitwirkung des Dienstleisters auch die Voraussetzungen eines verbundenen Vertrags."
    overlaps358 loanRules,
  hearing "section-358-open" "Die Belege für den Leistungsbezug liegen vor. Ob zusätzlich die Voraussetzungen eines verbundenen Vertrags erfüllt sind, bleibt offen."
    {thirdParty with linked := .unknown},
  hearing "disagreeing-contract-formation" "Die Fallakte weist den Abschluss des Darlehens aus, die Prüfung nach § 358 verneint denselben Abschluss ausdrücklich."
    contraryLoanFile loanRules,
  hearing "disagreeing-credit-purpose" "Dasselbe Darlehen ist in einer Akte der ausschließlichen Finanzierung zugeordnet. Eine zweite Akte schließt aus, dass es dieses Geschäft überhaupt finanziert."
    conflictedCreditPurpose loanRules,
  hearing "later-third-party-agreement" "Die Drittvereinbarung zum Transferpaket wurde erst nach dem wirksamen Widerruf des Ferienvertrags geschlossen."
    (relationFrom {thirdAgreement with agreement.atTime := tick 14}),
  hearing "shared-time-agreement" "Der wirksame Widerruf und die Drittvereinbarung sind mit derselben Zeitmarke ohne genauere Reihenfolge dokumentiert."
    (relationFrom {thirdAgreement with agreement.atTime := tick 9}),
  hearing "later-companion" "Die Kundin hat die Erklärung zum zweiten Geschäft erst nach dem wirksamen Widerruf der ersten Erklärung abgegeben."
    {thirdParty with pair.companion := agreement secondId operator 10},
  hearing "on-premises-instalments" "Die zugeordnete Zusatzleistung ist als Ratenlieferungsvertrag eingeordnet und der Abschluss erfolgte im Geschäft."
    thirdParty onPremises,
  hearing "remote-instalments" "Der als Ratenlieferung eingeordnete zusammenhängende Vertrag wurde im Fernabsatz geschlossen."
    thirdParty remote,
  hearing "digital-performance" "Der zugeordnete Zusatzvertrag umfasst entgeltliche digitale Inhalte. Die Datei ging vor dem Widerruf zu. Zustimmung, Bestätigung und Kenntnis sind belegt."
    (digitalCase := digital),
  hearing "unpaid-cost" "Die Kundin wurde wegen zusammenhängender Kosten in Anspruch genommen. Dieselbe Zahlung hat sie tatsächlich nicht geleistet."
    (expense := {fees with paidByConsumer := .no}),
  hearing "long-term-plan" "Der widerrufene Vertrag ist ein langfristiges Urlaubsprodukt. Eine konkrete Zahlung für das Zusatzgeschäft ist belegt."
    (holidayCheck := {holiday with family := .longTermHoliday})
]⟩

end GermanLegalLean.BGB.AssociatedConsumerContractsCases
