import GermanLegalLean.Statutes.BGB.LinkedConsumerLoanWithdrawal
import GermanLegalLean.Statutes.BGB.LinkedConsumerLoanDefences

namespace GermanLegalLean.BGB.LinkedConsumerLoanCases

open Std.Time
open AvoidanceGrounds (Moment)
open ConsumerWithdrawalBasics (Deadline Notice)
open LinkedConsumerLoanContracts
open LinkedConsumerLoanWithdrawal
open LinkedConsumerLoanDefences
open PerformanceBreach (Occurrence)

private def day (d : Day.Ordinal) : Moment := ⟨PlainDate.ofYearMonthDayClip 2033 5 d,0⟩
private def tick (d : Day.Ordinal) : Tick := (day d).tick?.getD 0
private def factAt (name : String) (d : Day.Ordinal) : Occurrence := ⟨name,tick d,.yes⟩
private def consumer := "Sara Ulrich"
private def trader := "Lichtstudio Y"
private def bank := "Kreditverein G"
private def supplyId := "Liefervertrag Y8"
private def loanId := "Darlehen G3"
private def item := "Leuchtenbausatz Serie Y"

private def contract (id provider : String) (d : Day.Ordinal) : ConsumerWithdrawalBasics.Context :=
  ⟨⟨id,consumer,provider,tick d,.yes,.yes,.given .yes,.given .yes,.yes⟩,tick 31,
    factAt (id ++ " Erklärung") d,.yes⟩

private def supply := contract supplyId trader 3
private def loan := contract loanId bank 4
private def pair : Pair := ⟨supply,loan,.goods,.yes,.yes,.no,some item⟩
private def collaboration : Cooperation := ⟨bank,trader,loanId,supplyId,.yes,.yes,.no,.no⟩
private def loanRef : LoanObligations.LoanRef := ⟨loanId,bank,consumer⟩
private def loanScope : ConsumerLoanScope.Facts := {
  context := ⟨loanRef,day 4,day 31,.concluded,.given .yes,.given .yes,.yes,.yes,.yes⟩,
  paid := .yes,pledge := .absent .yes,employer := .absent .yes,publicInterest := .absent .yes,
  security := .absent .yes,landPurpose := .absent .yes,equity := .absent .yes,
  court := ⟨none,.yes⟩,repaymentAdjustments := .absent .yes }
private def assessedLoan : ConsumerLoanWithdrawal.Facts :=
  ⟨loanScope,.absent .yes,.absent .yes,.absent .yes⟩
private def linked : LinkReview := ⟨pair,⟨.no,some collaboration,.no⟩,none,some assessedLoan⟩
private def courtRecord : ConsumerLoanScope.CourtFile :=
  ⟨loanRef,"Gerichtsprotokoll K24",.occurred (day 4),.recordedProtocol .yes .yes,.yes,.yes,.yes⟩
private def courtLoan : LinkReview :=
  {linked with loanScope := some {assessedLoan with loan.court := ⟨some courtRecord,.yes⟩}}
private def missingCourtReview : LinkReview :=
  {linked with loanScope := some {assessedLoan with loan.court := ⟨none,.unknown⟩}}
private def preReformLoan : LinkReview :=
  let earlier : Moment := ⟨PlainDate.ofYearMonthDayClip 2026 11 19,0⟩
  let earlierTick := earlier.tick?.getD 0
  {linked with
    pair.loan.contract.atTime := earlierTick,
    pair.loan.originalDeclaration.atTime := earlierTick,
    loanScope := some {assessedLoan with loan.context.atTime := earlier}}
private def mixedVintage : LinkReview :=
  let earlier : Moment := ⟨PlainDate.ofYearMonthDayClip 2026 11 19,0⟩
  let earlierTick := earlier.tick?.getD 0
  {linked with pair.supply.contract.atTime := earlierTick,pair.supply.originalDeclaration.atTime := earlierTick}
private def laterLoan : LinkReview :=
  {linked with pair.loan := contract loanId bank 12,loanScope := some {assessedLoan with loan.context.atTime := day 12}}
private def sameMarkLoan : LinkReview :=
  {linked with pair.loan := contract loanId bank 9,loanScope := some {assessedLoan with loan.context.atTime := day 9}}
private def property : LandUnit := ⟨bank,trader,loanId,supplyId,"Flurstück B",.no,.yes,.no,.yes,.no⟩
private def land : LinkReview := {linked with pair.supplyKind := .landAcquisition,land := some property}
private def instruments : LinkReview := {linked with pair.supplyKind := .service,pair.purchasesFinancialInstruments := .yes}

private def exercise (c : ConsumerWithdrawalBasics.Context) (law : String)
    (made : Day.Ordinal := 8) (received : Day.Ordinal := 9) : Exercise :=
  let provider := c.contract.business
  let label := c.contract.id ++ " Widerruf"
  let delivered : Notice := {
    contract := c.contract.id,sourceDeclaration := c.originalDeclaration.name,made := factAt label made,
    consumer,business := provider,clearlyWithdrawsThisDeclaration := .yes,
    delivery := some (.assessed ⟨label,provider,⟨tick made,tick received,.yes,.yes⟩,.yes⟩),
    dispatch := some ⟨label,consumer,provider,factAt (label ++ " abgesandt") made⟩ }
  ⟨delivered,.separatelyAssessed ⟨c.contract.id,consumer,provider,law,c.asOf,.yes⟩,
    ⟨c.contract.id,.separatelyAssessed "Rechtlich geprüfter Fristkalender" (tick 20 - 1) .yes⟩,none⟩

private def supplierWithdrawal := exercise supply "§ 312g Abs. 1 BGB"
private def bankWithdrawal : LoanExercise :=
  let seed := exercise loan "§ 495 Abs. 1 BGB"
  ⟨seed.notice,seed.deadline,.yes,.absent .yes,.unknown,none⟩
private def fromSupplier : Route := .supply supplierWithdrawal
private def fromLoan : Route := .loan bankWithdrawal
private def guarantee : ReturnGuarantee := ⟨supplyId,loanId,item,.found 25,.yes,.found (tick 29 - 1)⟩
private def lateBankWithdrawal : LoanExercise :=
  {bankWithdrawal with
    notice := (exercise loan "§ 495 Abs. 1 BGB" 24 25).notice
    returnRight := .recorded guarantee
    extendedExerciseSurvivesAnyIndependentExpiry := .yes}
private def usual : RegimeReview := ⟨supplyId,.ordinary,.yes⟩
private def remote : RegimeReview := ⟨supplyId,.instalmentRemote,.yes⟩
private def inPerson : RegimeReview := ⟨supplyId,.instalmentOnPremises,.yes⟩
private def finance : RegimeReview := ⟨supplyId,.finance,.yes⟩
private def financeLoan : RegimeReview := ⟨loanId,.finance,.yes⟩
private def holiday : RegimeReview := ⟨supplyId,.holiday,.yes⟩
private def digital : LinkedDigitalCompensation := ⟨supplyId,"Bauanleitung als digitale Datei",
  factAt "Dateiteil geliefert" 6,.yes,.yes,.yes,.yes,.yes,.yes,.unknown⟩
private def digitalLink : LinkReview := {linked with pair.supplyKind := .service}
private def funding : LenderTransfer := ⟨bank,trader,loanId,supplyId,factAt "Finanzierung an Lichtstudio G" 7,.yes,.unknown⟩
private def objection : Objection := ⟨loanId,supplyId,item,trader,.yes,.found 8400,.found 19200,
  .originalTerms .yes,.noClaim .yes,.unknown⟩
private def alteration : Amendment := ⟨supplyId,(consumer,trader),factAt "Vereinbarte Vertragsänderung zu Y8" 6,.yes,.unknown,.unknown⟩
private def repairAttempt : FailureOfCure := ⟨supplyId,item,factAt "Ersatzlieferung erneut fehlerhaft" 11,.yes,.unknown⟩
private def openIssue (g : Guard) : Bool := !(g.established || g.established false)

set_option maxHeartbeats 26000000
set_option maxRecDepth 12000

theorem loan_financing_and_the_ordinary_or_special_economic_unit_are_separate_conditions :
    linked.linked.established ∧
    (linked.ordinary.indicated pair).established ∧
    ({linked with pair.financedInWholeOrInPart := .no}.linked).established false ∧
    land.linked.established ∧
    ({land with land := some {property with cooperatedBeyondProvidingMoney := .no}}.linked).established false ∧
    openIssue ({land with land := none}.linked) ∧
    ({linked with ordinary.thirdParty := some {collaboration with loanId := "Falsches Darlehen"}}.linked).established false := by decide

theorem withdrawal_direction_and_instrument_exclusion_are_conditions_of_different_effects :
    (supplyWithdrawalReleasesLoan linked supplierWithdrawal).established ∧
    (bankWithdrawal.releasesSupply linked).established ∧
    ({bankWithdrawal with invokesRightUnder495One := .no}.releasesSupply linked).established false ∧
    (supplyWithdrawalReleasesLoan instruments supplierWithdrawal).established ∧
    (bankWithdrawal.releasesSupply instruments).established false ∧
    (fromSupplier.excludesLoanInterestAndCosts linked).established ∧
    (fromLoan.excludesLoanInterestAndCosts linked).established false ∧
    (fromSupplier.restitution instruments).established false := by decide

theorem the_current_reform_and_judicial_exclusion_respect_each_paragraphs_own_scope :
    openIssue preReformLoan.linked ∧
    openIssue (fromSupplier.restitution preReformLoan) ∧
    openIssue mixedVintage.linked ∧
    openIssue (objection.canWithhold mixedVintage) ∧
    openIssue ({linked with loanScope := none}.linked) ∧
    courtLoan.linked.established ∧
    (supplyWithdrawalReleasesLoan courtLoan supplierWithdrawal).established ∧
    (bankWithdrawal.releasesSupply courtLoan).established false ∧
    (fromSupplier.restitution courtLoan).established false ∧
    (objection.canWithhold courtLoan).established ∧
    openIssue (fromSupplier.restitution missingCourtReview) := by decide

theorem the_longer_full_return_right_extends_the_linked_general_loan_only_at_the_qualified_boundary :
    (guarantee.extends linked bankWithdrawal.deadline).2 = some (tick 29 - 1) ∧
    ({guarantee with actualGuaranteedPeriodInLegalDays := .found 14}.extends linked bankWithdrawal.deadline).1.established false ∧
    ({guarantee with fullReimbursementIfThisItemIsReturned := .no}.extends linked bankWithdrawal.deadline).1.established false ∧
    ({guarantee with returnDeadlineInclusive := .found (tick 18)}.extends linked bankWithdrawal.deadline).1.established false ∧
    ({guarantee with item := "Fremde Ware"}.extends linked bankWithdrawal.deadline).1.established false ∧
    (guarantee.extends courtLoan bankWithdrawal.deadline).1.established false ∧
    openIssue (guarantee.extends linked ⟨loanId,.unknown⟩).1 ∧
    (lateBankWithdrawal.releasesSupply linked).established ∧
    ({lateBankWithdrawal with returnRight := .absent .yes}.releasesSupply linked).established false ∧
    openIssue ({lateBankWithdrawal with extendedExerciseSurvivesAnyIndependentExpiry := .unknown}.releasesSupply linked) := by decide

theorem a_coupled_release_requires_the_other_declaration_to_exist_at_effective_withdrawal :
    let order : DeclarationOrder :=
      ⟨supplierWithdrawal.notice.made.name,sameMarkLoan.pair.loan.originalDeclaration.name,.yes⟩
    (supplyWithdrawalReleasesLoan laterLoan supplierWithdrawal).established false ∧
    (bankWithdrawal.releasesSupply {linked with pair.supply := contract supplyId trader 12}).established false ∧
    openIssue (supplyWithdrawalReleasesLoan sameMarkLoan supplierWithdrawal) ∧
    (supplyWithdrawalReleasesLoan sameMarkLoan {supplierWithdrawal with counterpartOrder := some order}).established := by decide

theorem actual_restitution_references_and_digital_compensation_are_type_specific :
    (usual.targetApplies linked fromLoan .general355).established ∧
    (finance.targetApplies linked fromLoan .finance357b).established ∧
    (holiday.targetApplies linked fromLoan .holiday357c).established ∧
    (remote.instalmentReference linked fromLoan).established ∧
    (remote.targetApplies linked fromLoan .value357a).established ∧
    (inPerson.targetApplies linked fromLoan .instalment357d).established ∧
    (inPerson.targetApplies linked fromLoan .consumer357Remainder).established false ∧
    (digital.owed digitalLink fromLoan).established ∧
    (digital.ordinaryNoValueRemains digitalLink fromLoan).established false ∧
    ({digital with requiredContractConfirmationSupplied := .no}.owed digitalLink fromLoan).established false ∧
    ({digital with requiredContractConfirmationSupplied := .no}.ordinaryNoValueRemains digitalLink fromLoan).established ∧
    openIssue ({digital with requiredContractConfirmationSupplied := .unknown}.ordinaryNoValueRemains digitalLink fromLoan) ∧
    ({digital with rendering := factAt "Datei erst nach Widerruf bereitgestellt" 11}.owed digitalLink fromLoan).established false ∧
    openIssue ({digital with rendering.atTime := tick 9}.owed digitalLink fromLoan) ∧
    ({digital with rendering.atTime := tick 9, suppliedByWithdrawalAtSharedMark := .yes}.owed digitalLink fromLoan).established := by decide

theorem withdrawing_the_supply_targets_the_loan_while_withdrawing_the_loan_targets_the_supply :
    (financeLoan.targetApplies linked fromSupplier .general355).established ∧
    (financeLoan.targetApplies linked fromSupplier .finance357b).established ∧
    (usual.targetApplies linked fromSupplier .general355).established false ∧
    (fromSupplier.excludesLoanInterestAndCosts linked).established ∧
    (usual.targetApplies linked fromLoan .consumer357Base).established ∧
    (financeLoan.targetApplies linked fromLoan .finance357b).established false ∧
    (digital.owed digitalLink fromSupplier).established false := by decide

theorem actual_disbursement_to_the_linked_business_before_effective_withdrawal_controls_substitution :
    (funding.substitutesForSupplier linked fromSupplier).established ∧
    ({funding with credit.atTime := tick 11}.substitutesForSupplier linked fromSupplier).established false ∧
    ({funding with recipient := "Fremdes Lichtstudio"}.substitutesForSupplier linked fromLoan).established false ∧
    openIssue ({funding with credit.atTime := tick 9}.substitutesForSupplier linked fromSupplier) ∧
    ({funding with credit.atTime := tick 9,atOrBeforeEffectiveWithdrawalIfSharedTime := .yes}.substitutesForSupplier linked fromSupplier).established := by decide

theorem actual_refusal_under_section_359_is_bounded_by_the_objection_the_outstanding_loan_and_exclusions :
    let timelyAmendment := {alteration with event.atTime := tick 3,afterSupplyConclusionAtSharedMark := .yes}
    (objection.withheldAmount linked).2 = some 8400 ∧
    ({objection with unpaidLoanCents := .found 4000}.withheldAmount linked).2 = some 4000 ∧
    ({objection with unpaidLoanCents := .found 0}.canWithhold linked).established false ∧
    ({objection with unpaidLoanCents := .unknown,outstandingRepaymentOtherwiseEstablished := .yes}.canWithhold linked).established ∧
    (objection.excludedByFinancialInstrumentPurchase instruments).established ∧
    (objection.canWithhold instruments).established false ∧
    ({objection with origin := .amendment alteration}.canWithhold linked).established false ∧
    ({objection with origin := .amendment timelyAmendment}.canWithhold linked).established ∧
    openIssue ({objection with origin := .amendment {alteration with event.atTime := tick 4}}.canWithhold linked) ∧
    openIssue ({objection with origin := .amendment {alteration with supply := "Fremdes Geschäft"}}.canWithhold linked) := by decide

theorem available_cure_defers_the_supplier_based_loan_defence_until_the_linked_failure :
    let unfinished := {objection with
      cure := .claimExists (some {repairAttempt with failedAsRequiredForThisObjection := .no}) .yes}
    ({objection with cure := .claimExists (some repairAttempt) .yes}.canWithhold linked).established ∧
    (unfinished.canWithhold linked).established false ∧
    ({objection with cure := .claimExists (some {repairAttempt with failure.atTime := tick 2}) .yes}.canWithhold linked).established false ∧
    openIssue ({objection with cure := .claimExists none .yes}.canWithhold linked) ∧
    openIssue ({objection with cure := .unknown}.canWithhold linked) ∧
    ({objection with cure := .unknown}.individuallyApplicable linked).established := by decide

theorem an_agreement_before_supply_conclusion_is_not_a_proved_contractual_amendment :
    let earlier : LinkReview := {linked with
      pair.loan := contract loanId bank 2
      loanScope := some {assessedLoan with loan.context.atTime := day 2}}
    let ambiguous := {objection with origin := .amendment {alteration with event.atTime := tick 2 + 120}}
    openIssue (ambiguous.amendmentExcludes earlier) ∧ openIssue (ambiguous.canWithhold earlier) := by decide

private def casePrefix := "linked-consumer-loan-"

private def finding (s id source describes : String) (g : Guard)
    (atTime : Option Tick := none) : Branch String :=
  ⟨casePrefix ++ id,[source],s,describes,g,if g.established then atTime else none⟩

private def supplyCategory (f : LinkReview) (side : SupplyKind) : Guard := .all [f.pair.scope linkedSource,
  match f.pair.supplyKind with
  | .unknown => .fact "Art des finanzierten Geschäfts bleibt offen" .unknown [linkedSource]
  | .disputed => .fact "Art des finanzierten Geschäfts ist streitig" .disputed [linkedSource]
  | k => .check "Einordnung des finanzierten Vertrags im bezeichneten Zweig" (k == side)]

private def hearing (caseName description : String) (f : LinkReview := linked) (route : Route := fromSupplier)
    (returnRight : ReturnGuarantee := guarantee) (regimeReview : Option RegimeReview := none) (transfer : LenderTransfer := funding)
    (supplyFile : LinkedDigitalCompensation := {digital with nonphysicalDigitalContentForPrice := .no})
    (defence : Objection := objection) : PackageCase :=
  let loan := f.pair.loan.contract.id
  let supplied := f.pair.supply.contract.id
  let returned := (route.companion f).contract.id
  let regime := regimeReview.getD (match route with | .supply _ => financeLoan | .loan _ => usual)
  let ordinary : Deadline := match route with | .supply _ => bankWithdrawal.deadline | .loan e => e.deadline
  let (extensionGuard,latest) := returnRight.extends f ordinary
  let (amountProved,amount) := defence.withheldAmount f
  let linkedId := loan ++ " und " ++ supplied
  ⟨casePrefix ++ caseName,description,[
    finding linkedId "economic-unit" linkedSource "Darlehen und das finanzierte andere Geschäft sind rechtlich verbunden."
      f.linked,
    finding linkedId "ordinary-indicator" ordinaryUnitSource "Für den sonstigen Vertrag ist ein gesetzliches Indiz der wirtschaftlichen Einheit belegt."
      (.all [.any [supplyCategory f .goods,supplyCategory f .service],f.ordinary.indicated f.pair]),
    finding linkedId "land-conditions" landUnitSource "Für den finanzierten Grundstückserwerb greifen die besonderen Voraussetzungen der wirtschaftlichen Einheit."
      (.all [supplyCategory f .landAcquisition,f.economicUnit]),
    finding loan "release-loan" commodityWithdrawalSource "Der wirksame Widerruf der Leistungserklärung beendet die Bindung an die bezeichnete Darlehenserklärung."
      (match route with
      | .supply exercise => supplyWithdrawalReleasesLoan f exercise
      | .loan _ => .bottom),
    finding supplied "release-supply" loanWithdrawalSource "Der wirksame Widerruf der Darlehenserklärung nach § 495 Abs. 1 beendet die Bindung an die bezeichnete Leistungserklärung."
      (match route with
      | .loan exercise => exercise.releasesSupply f
      | .supply _ => .bottom),
    finding loan "extended-withdrawal" extensionSource "Die Widerrufsfrist des zugeordneten Allgemein-Verbraucherdarlehens folgt dem länger laufenden Rückgaberecht."
      extensionGuard latest,
    finding returned "general-restitution" restitutionSource "Die allgemeine Rückgewähr nach § 355 Abs. 3 und die dem Geschäft zugeordneten Sonderregeln sind entsprechend anzuwenden."
      (regime.targetApplies f route .general355),
    finding returned "consumer-restitution-base" restitutionSource "Die Grundfolgen aus § 357 Abs. 1 bis 3 und die Folge des Abholangebots aus Abs. 6 sind entsprechend anzuwenden."
      (regime.targetApplies f route .consumer357Base),
    finding returned "ordinary-restitution-and-rules" restitutionSource "Auf dieses Geschäft sind auch die entsprechend zugeordneten allgemeinen Verbraucher-Rückgewährregeln anzuwenden."
      (regime.targetApplies f route .consumer357Remainder),
    finding returned "financial-restitution" restitutionSource "Für die konkret eingeordnete Finanzdienstleistung ist § 357b entsprechend anzuwenden."
      (regime.targetApplies f route .finance357b),
    finding returned "holiday-restitution" restitutionSource "Für den konkret eingeordneten Ferienvertrag ist § 357c entsprechend anzuwenden."
      (regime.targetApplies f route .holiday357c),
    finding returned "digital-compensation" digitalSource "Für die konkret gelieferten digitalen Inhalte ist unter den besonderen Voraussetzungen Wert zu ersetzen."
      (supplyFile.owed f route),
    finding returned "digital-default-absence-of-value" digitalSource "Für diesen entgeltlichen digitalen Inhalt bleibt es bei der Grundregel ohne Wertersatz nach § 357a Abs. 3."
      (supplyFile.ordinaryNoValueRemains f route),
    finding returned "instalment-restitution" instalmentsSource "Für dieses verbundene Geschäft greift der besondere gesetzliche Rückabwicklungsverweis für Ratenlieferungen."
      (regime.instalmentReference f route),
    finding returned "local-instalment-rules" instalmentsSource "Die Rücksendekostentragung und der Wertersatz nach § 357d Satz 2 und 3 sind für den vor Ort geschlossenen Ratenlieferungsvertrag heranzuziehen."
      (regime.targetApplies f route .instalment357d),
    finding loan "interest-and-costs-excluded" interestSource "Die Rückabwicklung des Darlehens schließt auf diesem Widerrufsweg Zinsen und Kosten gegen den Verbraucher aus."
      (route.excludesLoanInterestAndCosts f),
    finding supplied "lender-substitution" substitutionSource "Nach dem rechtzeitigen Zufluss tritt der Darlehensgeber gegenüber dem Verbraucher in die Rechte und Pflichten des Unternehmers ein."
      (transfer.substitutesForSupplier f route),
    finding loan "financial-instrument-exception" LinkedConsumerLoanWithdrawal.instrumentsSource
      "Die Finanzierung eines Finanzinstrumentenerwerbs schließt die Folgen nach § 358 Abs. 2 und 4 aus."
      (financialInstrumentException f),
    finding loan "refusal-on-supplier-objection" defenceSource "Der Verbraucher darf die Darlehensrückzahlung im durch diese Einwendung begründeten Umfang verweigern."
      (defence.canWithhold f),
    finding loan "amount-refused" defenceSource
      (amount.elim "Der von der Einwendung erfasste Teilbetrag bleibt zu ermitteln."
        (fun value => s!"Vom zugeordneten Darlehen sind {value} Cent von der Verweigerungsbefugnis erfasst.")) amountProved,
    finding loan "excludes-a-later-amendment" amendmentSource "Die Einwendung beruht auf einer nach Darlehensabschluss vereinbarten Vertragsänderung."
      (defence.amendmentExcludes f),
    finding loan "requires-unsuccessful-cure" cureSource "Für diese Einwendung setzt die Verweigerung wegen des bestehenden Anspruchs auf Nacherfüllung deren Fehlschlagen voraus."
      (defence.waitsForCure f),
    finding loan "financial-instrument-defence-exception" LinkedConsumerLoanDefences.instrumentsSource
      "Die Einwendung kann hier wegen der Finanzierung eines Finanzinstrumentenerwerbs nicht durchgreifen."
      (defence.excludedByFinancialInstrumentPurchase f)
  ],some f.pair.supply.asOf,[],[]⟩

def package : Package := ⟨"linked-consumer-loan","Verbundene Liefer- und Darlehensverträge, Widerruf und Einwendungen nach §§ 358–359 BGB",[
  hearing "ordinary-supply-withdrawal" "Der Anbieter wirkte am Marketing genau dieser Finanzierung mit. Die Kaufvertragserklärung wurde wirksam widerrufen. Das zugeordnete Darlehen war zuvor beim Unternehmer eingegangen.",
  hearing "loan-withdrawal" "Die berücksichtigte Widerrufserklärung betrifft das Darlehen und beruht auf § 495 Abs. 1."
    linked fromLoan,
  hearing "loan-not-financing" "Der Darlehensgeber nutzte das Marketing des Lieferunternehmens. Das Darlehen diente jedoch einem anderen Geschäft."
    {linked with pair.financedInWholeOrInPart := .no},
  hearing "land-qualifies" "Beim finanzierten Grundstückserwerb wirkte der Darlehensgeber tatsächlich an der Projektplanung mit und übernahm dazu Aufgaben des Veräußerers."
    land,
  hearing "land-only-provision" "Beim Grundstückserwerb stellte die Bank nur das Darlehen bereit. Eine darüber hinausgehende Förderung des Kaufs ist ausdrücklich ausgeschlossen."
    {land with land := some {property with cooperatedBeyondProvidingMoney := .no}},
  hearing "fourteen-day-right" "Das Rückgaberecht umfasst genau vierzehn Tage."
    linked fromLoan {guarantee with actualGuaranteedPeriodInLegalDays := .found 14},
  hearing "refund-partial" "Das länger laufende Rückgaberecht gewährt einen ausdrücklich belegten Teilbetrag des gezahlten Entgelts."
    linked fromLoan {guarantee with fullReimbursementIfThisItemIsReturned := .no},
  hearing "remote-instalments" "Die finanzierte Leistung ist ein als Fernabsatzvertrag eingeordneter Ratenlieferungsvertrag."
    linked fromLoan guarantee (some remote),
  hearing "on-premises-instalments" "Der verbundene Ratenlieferungsvertrag wurde im Geschäft geschlossen."
    linked fromLoan guarantee (some inPerson),
  hearing "finance-restitution" "Die im Beispielsfall finanzierte andere Leistung ist als Finanzdienstleistung eingeordnet."
    {linked with pair.supplyKind := .service} fromLoan guarantee (some finance),
  hearing "holiday-restitution" "Ein kreditfinanzierter Ferienvertrag ist für die Rückabwicklung rechtlich als Teilzeit-Wohnrechtevertrag eingeordnet."
    {linked with pair.supplyKind := .service} fromLoan guarantee (some holiday),
  hearing "financial-instruments" "Darlehen und Geschäft sind verbunden. Der Darlehenszweck ist der belegte Erwerb von Finanzinstrumenten."
    instruments,
  hearing "before-reform" "Das Darlehen bestand vor dem 20. November 2026. Die maßgebliche Fassung bleibt in dieser Fallprüfung offen. Art. 229 § 71 EGBGB kann einen früheren Stand zuordnen, der bereits die im Mai geänderten Rückgewährverweise enthält."
    preReformLoan,
  hearing "mixed-formation-dates" "Der finanzierte Liefervertrag und das Darlehen entstanden auf verschiedenen Seiten des Stichtags. Der zeitliche Rechtsbezug des Paars bleibt zu klären."
    mixedVintage,
  hearing "late-within-extension" "Die Darlehenswiderrufserklärung wurde nach dem gewöhnlichen letzten Tag abgesandt und ging vor dem konkret belegten verlängerten Fristende zu. Ein eigenes Erlöschen ist für diese Ausübung ausgeschlossen."
    linked (.loan lateBankWithdrawal),
  hearing "expiry-open" "Der Darlehenswiderruf liegt nach der gewöhnlichen Frist und vor dem verlängerten Ende. Ob ein eigenständiges Erlöschen des Rechts entgegensteht, ist ungeklärt."
    linked (.loan {lateBankWithdrawal with extendedExerciseSurvivesAnyIndependentExpiry := .unknown}),
  hearing "other-declaration-later" "Die Erklärung zum Darlehen wurde erst nach dem bereits wirksamen Lieferwiderruf abgegeben."
    laterLoan,
  hearing "court-recorded" "Ein gerichtliches Protokoll enthält alle drei in § 491 Abs. 4 bezeichneten Angaben. Der wirksame Widerruf des Liefervertrags ist nachgewiesen."
    courtLoan,
  hearing "court-scope-open" "Die vollständige rechtliche Einordnung einer möglichen gerichtlichen Dokumentation fehlt."
    missingCourtReview,
  hearing "digital-content" "Die mit dem Darlehen verbundene Leistung umfasst entgeltliche digitale Inhalte. Ein bestimmter Teil war bereits geliefert. Die Verbraucherzustimmungen und die entsprechende Vertragsbestätigung sind belegt."
    digitalLink (route := fromLoan) (supplyFile := digital),
  hearing "digital-information-open" "Zum bezeichneten digitalen Inhalt ist die erforderliche Vertragsbestätigung noch nicht geklärt."
    digitalLink (route := fromLoan) (supplyFile := {digital with requiredContractConfirmationSupplied := .unknown}),
  hearing "late-transfer" "Die Auszahlung ging erst zwei Tage nach dem rechtlich wirksamen Widerruf beim Lieferunternehmer ein."
    linked (transfer := {funding with credit.atTime := tick 11}),
  hearing "amendment-after-loan" "Der Verbraucher stützt die Einwendung auf eine Änderung mit dem Unternehmer, die erst zwei Tage nach Abschluss des Darlehens vereinbart wurde."
    linked (route := fromLoan) (defence := {objection with origin := .amendment alteration}),
  hearing "cure-pending" "Der Verbraucher kann Nacherfüllung verlangen. Der abgeschlossene Vorgang ist noch nicht als gescheitert belegt."
    linked (route := fromLoan) (defence := {objection with cure := .claimExists none .yes}),
  hearing "failed-cure" "Die rechtlich zugeordnete Nacherfüllung für den betroffenen Gegenstand ist belegt fehlgeschlagen. Ein Teil der Darlehensrückzahlung darf verweigert werden."
    linked (route := fromLoan) (defence := {objection with cure := .claimExists (some repairAttempt) .yes}),
  hearing "remaining-loan" "Die Einwendung erreicht nach den Feststellungen 84 Euro. Die noch offene Darlehensrückzahlung beträgt 40 Euro."
    linked (route := fromLoan) (defence := {objection with unpaidLoanCents := .found 4000}),
  hearing "fully-repaid" "Das Darlehen ist vollständig zurückgezahlt. Zum Liefergeschäft gibt es eine betragsmäßig belegte Einwendung."
    linked (route := fromLoan) (defence := {objection with unpaidLoanCents := .found 0}),
  {hearing "below-former-threshold" "Der finanzierte Kaufpreis beträgt 100 Euro. Davon stehen 60 Euro zur Rückzahlung aus. Es handelt sich um eine Lieferung ohne Finanzinstrumente."
    linked (defence := {objection with extentCents := .found 3500,unpaidLoanCents := .found 6000}) with
      premises := [⟨"Das finanzierte Entgelt für die bezeichnete Lieferung beträgt 100 Euro",.yes,.casePremise,
        [LinkedConsumerLoanDefences.instrumentsSource]⟩]}
]⟩

end GermanLegalLean.BGB.LinkedConsumerLoanCases
