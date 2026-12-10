import GermanLegalLean.Statutes.BGB.LinkedConsumerLoanContracts

namespace GermanLegalLean.BGB.LinkedConsumerLoanWithdrawal

open AvoidanceGrounds (Moment)
open ConsumerWithdrawalBasics (Deadline Notice RightBasis)
open LinkedConsumerLoanContracts (DeclarationOrder Exercise LinkReview)
open Obligations (Datum)
open PerformanceBreach (Occurrence)
open WorkContracts (fact gap)

abbrev commodityWithdrawalSource := "bgb.358.1.1.supply-withdrawal-releases-linked-loan-declaration"
abbrev loanWithdrawalSource := "bgb.358.2.1.loan-withdrawal-releases-linked-supply-declaration"
abbrev extensionSource := "bgb.358.2a.1.extended-loan-withdrawal-with-qualifying-return-right"
abbrev restitutionSource := "bgb.358.4.1.selected-corresponding-restitution-rules"
abbrev digitalSource := "bgb.358.4.2.compensation-for-linked-intangible-content-under-special-conditions"
abbrev instalmentsSource := "bgb.358.4.3.distinct-reference-for-linked-instalment-delivery"
abbrev interestSource := "bgb.358.4.4.no-interest-or-cost-claims-in-supply-withdrawal-route"
abbrev substitutionSource := "bgb.358.4.5.lender-takes-position-after-disbursement-to-supplier"
abbrev instrumentsSource := "bgb.358.5.1.financial-instrument-purchase-excludes-loan-withdrawal-effects-and-restitution"

def financialInstrumentException (r : LinkReview) : Guard := .all [r.linked,
  r.scopeFor instrumentsSource (.linked358 .remaining),
  fact instrumentsSource "Das bezeichnete Darlehen dient dem Erwerb von Finanzinstrumenten" r.pair.purchasesFinancialInstruments]

def supplyWithdrawalReleasesLoan (r : LinkReview) (e : Exercise) : Guard := .all [
  r.linked,r.scopeFor commodityWithdrawalSource (.linked358 .remaining),e.effective r.pair.supply,
  DeclarationOrder.otherAlreadyDeclared commodityWithdrawalSource e.notice.made.name r.pair.loan
    (e.notice.received r.pair.supply) e.counterpartOrder]

structure ReturnGuarantee where
  supply : String
  loan : String
  item : String
  actualGuaranteedPeriodInLegalDays : Datum Nat := .unknown
  fullReimbursementIfThisItemIsReturned : Evidence := .unknown
  returnDeadlineInclusive : Datum Tick := .unknown
  deriving Repr

def ReturnGuarantee.extends (g : ReturnGuarantee) (r : LinkReview) (base : Deadline) : Guard × Option Tick :=
  let ordinary := base.bound r.pair.loan
  let checked := Guard.all [r.linked,
    r.scopeFor extensionSource (.linked358 .remaining),
    .check "Ein verbundenes Warengeschäft und der zugeordnete Darlehensvertrag sind im Rückgaberecht identifiziert"
      (g.supply == r.pair.supply.contract.id && g.loan == r.pair.loan.contract.id &&
        r.pair.supplyKind == .goods),
    r.pair.matchesPerformance extensionSource g.item,
    r.withLoan extensionSource (·.loan.general),
    r.withLoan extensionSource ConsumerLoanWithdrawal.Facts.ordinaryRight,
    g.actualGuaranteedPeriodInLegalDays.checked "Rechtlich bestimmte Dauer des bezeichneten Rückgaberechts" [extensionSource]
      (fun days => .check "Garantierter Rückgabezeitraum überschreitet vierzehn Tage" (14 < days)),
    fact extensionSource "Das Rückgaberecht gewährt vollständige Erstattung des Entgelts für genau diese Ware"
      g.fullReimbursementIfThisItemIsReturned,
    g.returnDeadlineInclusive.checked "Letzter Tag des Rückgaberechts ist rechtlich festgestellt" [extensionSource] (fun returns =>
      .all [ordinary.1,match ordinary.2 with
        | some last => .check "Rückgabefrist reicht über die bereits einschlägige Widerrufsfrist hinaus"
            (r.pair.loan.contract.atTime ≤ last && last < returns)
        | none => gap extensionSource "Gewöhnlicher letzter Widerrufszeitpunkt dieses Darlehens ohne das verlängerte Rückgaberecht"])]
  (checked,if checked.established then g.returnDeadlineInclusive.value? else none)

structure LoanExercise where
  notice : Notice
  deadline : Deadline
  invokesRightUnder495One : Evidence := .unknown
  returnRight : ConsumerLoanScope.Assessment ReturnGuarantee := .unknown
  extendedExerciseSurvivesAnyIndependentExpiry : Evidence := .unknown
  counterpartOrder : Option DeclarationOrder := none
  deriving Repr

private def consumerLoanRight (c : ConsumerWithdrawalBasics.Context) : RightBasis := .separatelyAssessed
  ⟨c.contract.id,c.contract.customer,c.contract.business,"§ 495 Abs. 1 BGB",c.asOf,.yes⟩

def LoanExercise.extendedRelief (e : LoanExercise) (r : LinkReview) : Guard :=
  let loan := r.pair.loan
  e.returnRight.guard extensionSource "Qualifiziertes zusätzliches Rückgaberecht ist für diesen Widerruf festgestellt" fun guarantee =>
    let (basis,latest) := guarantee.extends r e.deadline
    .all [basis,
      fact extensionSource "Ein gesondertes Erlöschen, insbesondere nach § 356b Abs. 2 Satz 5, hindert die verlängerte Ausübung in diesem Fall nicht"
        e.extendedExerciseSurvivesAnyIndependentExpiry,
      match latest with
      | some last =>
        e.notice.relief loan (consumerLoanRight loan) ⟨loan.contract.id,.separatelyAssessed "§ 358 Abs. 2a BGB" last .yes⟩
      | none => gap extensionSource "Das konkret verlängerte Fristende ist ermittelt"]

def LoanExercise.releasesSupply (e : LoanExercise) (r : LinkReview) : Guard := .all [r.linked,
  r.scopeFor loanWithdrawalSource (.linked358 .two),
  r.withLoan loanWithdrawalSource ConsumerLoanWithdrawal.Facts.ordinaryRight,
  fact loanWithdrawalSource "Die bezeichnete Erklärung übt das hier geprüfte Widerrufsrecht aus § 495 Abs. 1 aus"
    e.invokesRightUnder495One,
  .any [e.notice.relief r.pair.loan (consumerLoanRight r.pair.loan) e.deadline,e.extendedRelief r],
  DeclarationOrder.otherAlreadyDeclared loanWithdrawalSource e.notice.made.name r.pair.supply
    (e.notice.received r.pair.loan) e.counterpartOrder,
  .deny (financialInstrumentException r)]

inductive Route where
  | supply (exercise : Exercise)
  | loan (exercise : LoanExercise)
  deriving Repr

def Route.effective (e : Route) (r : LinkReview) : Guard :=
  match e with | .supply x => supplyWithdrawalReleasesLoan r x | .loan x => x.releasesSupply r

def Route.received (e : Route) (r : LinkReview) : Guard × Option Tick :=
  match e with
  | .supply x => x.notice.received r.pair.supply
  | .loan x => x.notice.received r.pair.loan

def Route.companion (e : Route) (r : LinkReview) : ConsumerWithdrawalBasics.Context :=
  match e with
  | .supply _ => r.pair.loan
  | .loan _ => r.pair.supply

def Route.restitution (e : Route) (r : LinkReview) : Guard := .all [
  e.effective r,r.scopeFor restitutionSource (.linked358 .four),.deny (financialInstrumentException r)]

inductive RestitutionTarget where
  | general355 | consumer357Base | consumer357Remainder | value357a | finance357b | holiday357c | instalment357d
  deriving Repr, BEq

inductive SupplyRegime where
  | ordinary | finance | holiday | instalmentRemote | instalmentOnPremises | unknown | disputed
  deriving Repr

def SupplyRegime.corresponds (k : SupplyRegime) (target : RestitutionTarget) : Guard :=
  if target == .general355 then .top else match k,target with
    | .ordinary,.consumer357Base | .ordinary,.consumer357Remainder | .ordinary,.value357a => .top
    | .finance,.finance357b | .holiday,.holiday357c => .top
    | .instalmentRemote,.consumer357Base | .instalmentRemote,.consumer357Remainder | .instalmentRemote,.value357a => .top
    | .instalmentOnPremises,.consumer357Base | .instalmentOnPremises,.instalment357d => .top
    | .unknown,_ => gap restitutionSource "Vertragsart und passende Rückabwicklungsregel des konkret verbundenen Geschäfts"
    | .disputed,_ => fact restitutionSource "Vertragsart für die entsprechende Rückabwicklung ist streitig" .disputed
    | _,_ => .bottom

structure RegimeReview where
  contract : String
  regime : SupplyRegime
  legalClassificationConfirmed : Evidence := .unknown
  deriving Repr

def RegimeReview.targetApplies (a : RegimeReview) (r : LinkReview) (e : Route) (target : RestitutionTarget) : Guard :=
  .all [e.restitution r,
    .check "Geprüfter Rückabwicklungszweig betrifft den durch diesen Widerruf erfassten verbundenen Vertrag"
      (a.contract == (e.companion r).contract.id),
    if target == .general355 then .top else .all [
      fact restitutionSource "Die für diese entsprechende Anwendung bezeichnete Vertragsart ist konkret geprüft"
        a.legalClassificationConfirmed,
      a.regime.corresponds target]]

def RegimeReview.instalmentReference (a : RegimeReview) (r : LinkReview) (e : Route) : Guard := .all [
  e.restitution r,
  .check "Rückabwicklungsakte betrifft genau diesen verbundenen Ratenlieferungsvertrag"
    (a.contract == (e.companion r).contract.id),
  fact instalmentsSource "Ratenlieferungsvertrag und die konkret maßgebliche Abschlussart sind rechtlich eingeordnet"
    a.legalClassificationConfirmed,
  match a.regime with
  | .instalmentRemote | .instalmentOnPremises => .top
  | .unknown => gap instalmentsSource "Rechtliche Art des verbundenen Ratenlieferungsvertrags"
  | .disputed => fact instalmentsSource "Einordnung des verbundenen Ratenlieferungsvertrags ist streitig" .disputed
  | _ => .bottom]

structure LinkedDigitalCompensation where
  contract : String
  content : String
  rendering : Occurrence
  nonphysicalDigitalContentForPrice : Evidence := .unknown
  renderingIsSupplyOfThisContent : Evidence := .unknown
  performerStarted : Evidence := .unknown
  agreedToEarlyStart : Evidence := .unknown
  confirmedLossAtStart : Evidence := .unknown
  requiredContractConfirmationSupplied : Evidence := .unknown
  suppliedByWithdrawalAtSharedMark : Evidence := .unknown
  deriving Repr

def LinkedDigitalCompensation.paidDigitalContract (d : LinkedDigitalCompensation)
    (target : ConsumerWithdrawalBasics.Context) (source : String) : Guard :=
  .all [
    .check "Die Leistung betrifft die konkret bezeichneten digitalen Inhalte des verbundenen Vertrags"
      (d.contract == target.contract.id && !d.content.isEmpty),
    fact source "Der bezeichnete Vertrag betrifft entgeltliche nichtkörperliche digitale Inhalte" d.nonphysicalDigitalContentForPrice]

def LinkedDigitalCompensation.owedFor (d : LinkedDigitalCompensation) (target : ConsumerWithdrawalBasics.Context)
    (received : Guard × Option Tick) (source : String) : Guard :=
  .all [d.paidDigitalContract target source,received.1,
    .check "Konkret geprüfter Bereitstellungsvorgang ist bezeichnet" !d.rendering.name.isEmpty,
    d.rendering.observed target.asOf "Festgestellte Bereitstellung des konkreten Inhalts" [source],
    (match received.2 with
     | some time =>
       if d.rendering.atTime == time then
         fact source "Der Inhalt ist innerhalb derselben Zeitmarke bis zum wirksamen Widerruf geliefert"
           d.suppliedByWithdrawalAtSharedMark
       else .check "Konkret geprüfte digitale Inhalte wurden vor dem rechtlich maßgeblichen Widerruf geliefert"
         (d.rendering.atTime < time)
     | none => gap source "Rechtlich maßgeblicher Zeitpunkt des wirksamen Widerrufs"),
    fact source "Der konkrete Leistungsteil des Vertrags ist tatsächlich geliefert" d.renderingIsSupplyOfThisContent,
    fact source "Unternehmer hat mit der Vertragserfüllung begonnen" d.performerStarted,
    fact source "Verbraucher hat dem Beginn vor Ablauf der Widerrufsfrist ausdrücklich zugestimmt" d.agreedToEarlyStart,
    fact source "Verbraucher hat Kenntnis vom Erlöschen bei Beginn der Erfüllung bestätigt" d.confirmedLossAtStart,
    fact source "Unternehmer hat die für genau diesen Vertrag nach § 312f erforderliche Bestätigung gegeben"
      d.requiredContractConfirmationSupplied]

def LinkedDigitalCompensation.owed (d : LinkedDigitalCompensation) (r : LinkReview) (e : Route) : Guard :=
  .all [e.restitution r,d.owedFor (e.companion r) (e.received r) digitalSource]

def LinkedDigitalCompensation.ordinaryNoValueRemains (d : LinkedDigitalCompensation) (r : LinkReview)
    (e : Route) : Guard :=
  .all [e.restitution r,d.paidDigitalContract (e.companion r) digitalSource,.deny (d.owed r e)]

def Route.excludesLoanInterestAndCosts (e : Route) (r : LinkReview) : Guard := .all [e.restitution r,
  .check "Widerrufen wurde zuerst die Erklärung zum Leistungs- oder Liefervertrag"
    (match e with | .supply _ => true | .loan _ => false)]

structure LenderTransfer where
  lender : String
  recipient : String
  loan : String
  supply : String
  credit : Occurrence
  creditedFinancingOfThisContract : Evidence := .unknown
  atOrBeforeEffectiveWithdrawalIfSharedTime : Evidence := .unknown
  deriving Repr

def LenderTransfer.substitutesForSupplier (d : LenderTransfer) (r : LinkReview) (e : Route) : Guard :=
  let (exercise,when) := e.received r
  .all [e.restitution r,exercise,
    .check "Gutschrift betrifft den konkreten Darlehensgeber und Lieferunternehmer sowie beide Verträge"
      (d.lender == r.pair.loan.contract.business && d.recipient == r.pair.supply.contract.business &&
        d.loan == r.pair.loan.contract.id && d.supply == r.pair.supply.contract.id && !d.credit.name.isEmpty),
    d.credit.observed r.pair.supply.asOf "Tatsächlicher Zufluss des Darlehens beim Unternehmer" [substitutionSource],
    fact substitutionSource "Gutschrift ist genau der Finanzierung dieses verbundenen Geschäfts zugeordnet"
      d.creditedFinancingOfThisContract,
    match when with
    | some time =>
      if time == d.credit.atTime then fact substitutionSource "Das Darlehen war bei Wirksamwerden des Widerrufs tatsächlich bereits zugeflossen"
        d.atOrBeforeEffectiveWithdrawalIfSharedTime
      else .check "Gutschrift beim Unternehmer liegt vor dem wirksamen Widerruf" (d.credit.atTime < time)
    | none => gap substitutionSource "Zeitliche Zuordnung von Darlehenszufluss und wirksam gewordenem Widerruf"]

end GermanLegalLean.BGB.LinkedConsumerLoanWithdrawal
