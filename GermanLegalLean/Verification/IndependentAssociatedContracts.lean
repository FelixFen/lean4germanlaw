import GermanLegalLean.Statutes.BGB.AssociatedConsumerContracts

namespace GermanLegalLean.Verification.IndependentAssociatedContracts

open GermanLegalLean GermanLegalLean.BGB
open AssociatedConsumerContracts
open AvoidanceGrounds (Moment)
open ConsumerWithdrawalBasics (Notice)
open LinkedConsumerLoanContracts (Exercise LinkReview Cooperation)
open LinkedConsumerLoanWithdrawal (LinkedDigitalCompensation RegimeReview)
open PerformanceBreach (Occurrence)
open Std.Time

private def dateOf (day : Day.Ordinal) : Moment := ⟨PlainDate.ofYearMonthDayClip 2034 8 day,0⟩
private def atDay (day : Day.Ordinal) : Tick := (dateOf day).tick?.getD 0
private def event (name : String) (day : Day.Ordinal) : Occurrence := ⟨name,atDay day,.yes⟩
private def customer := "Oliver Schneider"
private def business := "Naturfreunde Unterkunft GmbH"
private def agency := "Bahnhofsservice Betriebs KG"
private def bank := "Stadtbank Retberg"
private def form (id trader : String) (day : Day.Ordinal) : ConsumerWithdrawalBasics.Context :=
  ⟨⟨id,customer,trader,atDay day,.yes,.yes,.given .yes,.given .yes,.yes⟩,atDay 28,
    event (id ++ " – Ursprungserklärung") day,.yes⟩
private def origin := form "Nutzungsabbuchung N-8" business 4
private def secondary := form "Mietleistung P-9" agency 5
private def credit := form "Darlehen M-11" bank 5
private def cancelled : Exercise := ⟨{
  contract := origin.contract.id,
  sourceDeclaration := origin.originalDeclaration.name,
  made := event "Der Vertrag wird widerrufen V-30" 10,
  consumer := customer, business := business,
  clearlyWithdrawsThisDeclaration := .yes,
  delivery := some (.assessed ⟨"Der Vertrag wird widerrufen V-30",business,⟨atDay 10,atDay 11,.yes,.yes⟩,.yes⟩),
  dispatch := some ⟨"Der Vertrag wird widerrufen V-30",customer,business,event "Versendung V-31" 10⟩ },
  .separatelyAssessed ⟨origin.contract.id,customer,business,"Belegtes gesetzliches Verbraucherschutzrecht",origin.asOf,.yes⟩,
  ⟨origin.contract.id,.separatelyAssessed "Zugeordnete Widerrufsfrist" (atDay 21 - 1) .yes⟩,none⟩

private def supplyLabel := "Gesondert vereinbarte Reise zwischen Bahnhof und Haus"
private def loanPurpose := "Genau eine Ferienbuchung mit Wohnung, Bettwäsche und Endreinigung"
private def partnership : ProviderAgreement := ⟨origin.contract.id,secondary.contract.id,business,agency,supplyLabel,
  event "Kooperation für Shuttleleistung D22" 3,.yes,.unknown⟩
private def relation : PerformanceRelation := ⟨origin.contract.id,secondary.contract.id,supplyLabel,.yes,.yes,.thirdParty partnership⟩
private def standalone : RelationshipCheck := ⟨origin.contract.id,secondary.contract.id,customer,origin.asOf,
  "§ 358 Abs. 3 zu genau beiden Verträgen geprüft",.no⟩
private def secondaryReview : Review :=
  ⟨⟨origin,secondary,.yes⟩,cancelled,.separatelyAssessed standalone,.recorded relation,.absent .yes⟩
private def exactLoan : ExclusiveCredit := ⟨origin.contract.id,credit.contract.id,bank,customer,business,
  loanPurpose,.found loanPurpose,.yes,.yes,.yes⟩
private def creditReview : Review := ⟨⟨origin,credit,.yes⟩,cancelled,
  .separatelyAssessed {standalone with companion := credit.contract.id},.absent .yes,.recorded exactLoan⟩
private def loanFacts : ConsumerLoanScope.Facts := {
  context := ⟨⟨credit.contract.id,bank,customer⟩,dateOf 5,dateOf 28,.concluded,.given .yes,.given .yes,.yes,.yes,.yes⟩
  paid := .yes, pledge := .absent .yes, employer := .absent .yes, publicInterest := .absent .yes,
  security := .absent .yes, landPurpose := .absent .yes, equity := .absent .yes, court := ⟨none,.yes⟩,
  repaymentAdjustments := .absent .yes }
private def cooperation : Cooperation := ⟨bank,business,credit.contract.id,origin.contract.id,.yes,.no,.yes,.no⟩
private def activeLink : LinkReview := ⟨⟨origin,credit,.service,.yes,.yes,.no,some loanPurpose⟩,
  ⟨.no,some cooperation,.no⟩,none,some ⟨loanFacts,.absent .yes,.absent .yes,.absent .yes⟩⟩

private def specialHoliday : HolidayReview := ⟨origin.contract.id,.longTermHoliday,.yes⟩
private def cost : Expense := ⟨secondary.contract.id,customer,event "Im Voraus gezahlte Durchführungsgebühr K89" 6,
  .performance,.yes,.yes,.found 4800⟩
private def compensation : PaymentPosition :=
  ⟨secondary.contract.id,.service,event "Geleistete Vertragsfahrt Z07" 9,.yes⟩
private def electronic : LinkedDigitalCompensation := ⟨secondary.contract.id,"Bildaudioguide B77",
  event "Digitaler Abrufzeitpunkt A5" 7,.yes,.yes,.yes,.yes,.yes,.yes,.unknown⟩
private def opened (g : Guard) : Bool := !g.established && !g.established false

set_option maxRecDepth 22000
set_option maxHeartbeats 62000000

theorem actual_section358_link_blocks_the_paired_section360_release :
    let noPreparation := {cooperation with preparation := .no}
    let noCooperation := {activeLink with ordinary.thirdParty := some noPreparation}
    activeLink.linked.established &&
    creditReview.associated.established &&
    ({creditReview with linked := .bySection358 activeLink}.releases).established false &&
    opened ({secondaryReview with linked := .bySection358 activeLink}.releases) &&
    opened ({creditReview with linked := .unknown}.releases) &&
    ({creditReview with linked := .bySection358 noCooperation}.releases).established := by decide +kernel

theorem actual_service_assignment_and_exclusive_financing_are_checked_on_their_own_routes :
    let differentService := {partnership with agreedPerformance := "Beliebiger Sammeltransfer ohne Bezug"}
    let differentContract := {partnership with companion := "Andere Zusatzbuchung"}
    secondaryReview.releases.established &&
    ({secondaryReview with relation := .recorded {relation with provider := .thirdParty differentService}}.releases).established false &&
    ({secondaryReview with relation := .recorded {relation with provider := .thirdParty differentContract}}.releases).established false &&
    creditReview.exclusiveLoan.established &&
    ({creditReview with credit := .recorded {exactLoan with exclusivelyFundsOrigin := .no}}.exclusiveLoan).established false &&
    ({creditReview with credit := .recorded {exactLoan with
      specificallyDescribedInLoan := .found "Zusätzlich ein separater, nicht widerrufener Reisevertrag"}}.exclusiveLoan).established false &&
    opened ({creditReview with credit := .recorded {exactLoan with descriptionLegallyPrecise := .unknown}}.exclusiveLoan) :=
  by decide +kernel

theorem the_type_bound_return_references_and_holiday_reimbursement_are_distinct :
    let premises : RegimeReview := ⟨secondary.contract.id,.instalmentOnPremises,.yes⟩
    let remote : RegimeReview := ⟨secondary.contract.id,.instalmentRemote,.yes⟩
    let financial : RegimeReview := ⟨credit.contract.id,.finance,.yes⟩
    (secondaryReview.corresponds premises .general355).established &&
    (secondaryReview.corresponds premises .consumer357Base).established &&
    (secondaryReview.corresponds premises .instalment357d).established &&
    (secondaryReview.corresponds premises .consumer357Remainder).established false &&
    (secondaryReview.corresponds remote .value357a).established &&
    (secondaryReview.corresponds remote .instalment357d).established false &&
    (creditReview.corresponds financial .finance357b).established &&
    (creditReview.corresponds premises .general355).established false &&
    (secondaryReview.digitalCompensation electronic).established &&
    ({secondaryReview with linked := .unknown}.digitalCompensation electronic |> opened) &&
    (secondaryReview.digitalCompensation {electronic with requiredContractConfirmationSupplied := .no}).established false &&
    (cost.refund specialHoliday secondaryReview).2 == some 4800 &&
    (cost.refund {specialHoliday with family := .other} secondaryReview).2 == none &&
    (compensation.excluded specialHoliday secondaryReview).established &&
    ({compensation with kind := .outside}.excluded specialHoliday secondaryReview).established false :=
  by decide +kernel

theorem the_scope_of_a_third_party_agreement_is_assessed_at_the_effective_withdrawal :
    let late := {partnership with agreement := event "Erstmals nach wirksamem Widerruf geschlossene Vereinbarung" 18}
    let sameMarker := {partnership with agreement.atTime := atDay 11}
    let withAgreement := fun binding =>
      {secondaryReview with relation := .recorded {relation with provider := .thirdParty binding}}
    atDay 11 < late.agreement.atTime ∧
    ((withAgreement late).releases).established false = true ∧
    opened (withAgreement sameMarker).releases = true ∧
    (withAgreement {sameMarker with agreementEstablishedAtWithdrawalIfSharedTime := .yes}).releases.established = true ∧
    (withAgreement {sameMarker with agreementEstablishedAtWithdrawalIfSharedTime := .no}).releases.established false = true := by decide +kernel

theorem contrary_conclusion_status_and_financing_assignments_remain_disputed_with_user_facts :
    let otherFile := {activeLink with pair.loan.contract.concluded := .no}
    let contradicts := {creditReview with linked := .bySection358 otherFile}
    let deniedFunding := {activeLink with pair.financedInWholeOrInPart := .no}
    let alsoInConflict := {creditReview with linked := .bySection358 deniedFunding}
    creditReview.pair.companion.contract.concluded = .yes ∧
    otherFile.pair.loan.contract.concluded = .no ∧
    opened contradicts.releases = true ∧
    contradicts.releases.gaps.any (fun premise => premise.evidence == .disputed) = true ∧
    opened alsoInConflict.releases = true ∧
    alsoInConflict.releases.gaps.any (fun premise => premise.evidence == .disputed) = true := by decide +kernel

#print axioms actual_section358_link_blocks_the_paired_section360_release
#print axioms actual_service_assignment_and_exclusive_financing_are_checked_on_their_own_routes
#print axioms the_type_bound_return_references_and_holiday_reimbursement_are_distinct
#print axioms the_scope_of_a_third_party_agreement_is_assessed_at_the_effective_withdrawal
#print axioms contrary_conclusion_status_and_financing_assignments_remain_disputed_with_user_facts

end GermanLegalLean.Verification.IndependentAssociatedContracts
