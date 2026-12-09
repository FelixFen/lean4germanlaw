import GermanLegalLean.Statutes.BGB.LoanOrdinaryTermination
import GermanLegalLean.Statutes.BGB.ContractAdaptationAndTermination

namespace GermanLegalLean.BGB.LoanExtraordinaryTermination

open LoanObligations (Loan LoanRef Draw Money ThreeMonthClock TerminationNotice firstAfterPeriod)
open LoanOrdinaryTermination (RateProfile FullReceipt)
open PurchaseDefectRemediesAndLimitation (DatedOccurrence)
open PerformanceBreach (Occurrence)
open AvoidanceGrounds (Moment)

abbrev assetSource := "bgb.490.1.1.material-deterioration-of-borrower-assets"
abbrev collateralSource := "bgb.490.1.1.material-deterioration-of-loan-collateral"
abbrev recoverySource := "bgb.490.1.1.repayment-endangered-even-after-recovery-from-collateral"
abbrev beforeFundingSource := "bgb.490.1.1.lender-immediate-termination-before-funding"
abbrev afterFundingSource := "bgb.490.1.1.lender-immediate-termination-after-funding-generally"
abbrev borrowerSource := "bgb.490.2.1.borrower-early-termination-of-secured-fixed-rate-loan"
abbrev alternativeUseSource := "bgb.490.2.2.justified-interest-in-other-use-of-pledged-asset"
abbrev lossSource := "bgb.490.2.3.compensation-for-loss-caused-by-early-termination"
abbrev otherGroundsSource := "bgb.490.3.1.general-sections-313-and-314-unaffected"

private def branch (id src subject outcome : String) (guard : Guard) (t : Option Tick := none) : Branch String :=
  ⟨"loan-extraordinary-termination-" ++ id, [src], subject, outcome, guard, if guard.established then t else none⟩

inductive DeclineTarget where
  | borrowerAssets (borrower : String) (legallyRelevantAssetPosition : Evidence)
  | loanCollateral (id : String) (actuallyPledgedForThisLoan : Evidence)
  | unknown | disputed
  deriving Repr

def DeclineTarget.scope (t : DeclineTarget) (l : Loan) : Guard :=
  match t with
  | .borrowerAssets person e => .all [
    .check "Betroffene Vermögensverhältnisse gehören genau zum Darlehensnehmer" (person == l.borrower),
    .fact "Verschlechterung betrifft die Vermögensverhältnisse im rechtlich entscheidenden Umfang"
      e [assetSource]]
  | .loanCollateral id e => .all [
    .check "Die betroffene Sicherheit ist konkret bezeichnet" !id.isEmpty,
    .fact "Gerade diese Sicherheit wurde für das konkret bezeichnete Darlehen gestellt" e [collateralSource]]
  | .unknown => .fact "Rechtlich erheblicher Bezug zu Vermögensverhältnissen oder einer gestellten Sicherheit"
      .unknown [assetSource, collateralSource]
  | .disputed => .fact "Betroffene Vermögenslage oder Sicherheit ist streitig" .disputed [assetSource, collateralSource]

inductive DeclineState where
  | occurred (actualDeclineEstablished : Evidence)
  | threatened (concretelyThreatens : Evidence)
  | unknown | disputed
  deriving Repr

def DeclineState.scope (s : DeclineState) (src : String) : Guard :=
  match s with
  | .occurred e => .fact "Die konkret bezeichnete Verschlechterung ist eingetreten" e [src]
  | .threatened e => .fact "Eintritt der konkret bezeichneten Verschlechterung droht rechtlich erheblich" e [src]
  | .unknown => .fact "Eingetretene oder drohende konkret bezeichnete Verschlechterung" .unknown [src]
  | .disputed => .fact "Eingetretene oder drohende konkret bezeichnete Verschlechterung ist streitig" .disputed [src]

structure Deterioration where
  reference : LoanRef
  id : String
  target : DeclineTarget
  state : DeclineState
  occurredOrBecameConcrete : Occurrence
  materialForThisLoan : Evidence := .unknown
  riskCausallyEvenOnEnforcementOfAvailableCollateral : Evidence := .unknown
  deriving Repr

def Deterioration.source (d : Deterioration) : String :=
  match d.target with | .loanCollateral .. => collateralSource | _ => assetSource

def Deterioration.scope (d : Deterioration) (l : Loan) (atTime : Tick) : Guard :=
  let src := d.source
  .all [l.scope src, d.reference.scope l,
    .check "Verschlechterung oder ihre konkrete Gefahr ist nach Vertragsabschluss bezeichnet"
      (!d.id.isEmpty && l.concluded.occurrence.atTime ≤ d.occurredOrBecameConcrete.atTime && atTime ≤ l.asOf),
    d.occurredOrBecameConcrete.observed atTime "Eintritt der Verschlechterung oder konkreten Gefahr" [src],
    d.target.scope l, d.state.scope src,
    .fact "Die bezeichnete Verschlechterung ist für dieses konkrete Darlehen wesentlich" d.materialForThisLoan [src]]

def materialDeclineRule (l : Loan) (d : Deterioration) : Branch String :=
  branch "material-decline-or-threat-for-this-loan" d.source (l.subject ++ ", " ++ d.id)
    "Die konkret bezeichnete wesentliche Verschlechterung der Vermögenslage oder gestellten Sicherheit ist eingetreten oder droht."
    (d.scope l l.asOf) (some d.occurredOrBecameConcrete.atTime)

def Deterioration.causalRecoveryRisk (d : Deterioration) : Guard :=
  .fact "Genau diese Verschlechterung gefährdet die Rückzahlung dieses Darlehens auch unter Berücksichtigung der Verwertung gestellter Sicherheiten"
    d.riskCausallyEvenOnEnforcementOfAvailableCollateral [recoverySource]

def endangeredLoanRecoveryRule (l : Loan) (d : Deterioration) : Branch String :=
  branch "specified-deterioration-endangers-recovery-even-after-enforcing-collateral" recoverySource
    (l.subject ++ ", " ++ d.id)
    "Durch genau diese wesentliche Verschlechterung ist die Rückzahlung des Darlehens auch bei Verwertung seiner Sicherheiten gefährdet."
    (.all [d.scope l l.asOf, d.causalRecoveryRisk])

inductive FundingStage where
  | noFunding (verifiedThrough : Tick) (allFundingExcluded : Evidence)
  | alreadyFunded (draw : Draw) (countsAsFundingForStatute : Evidence)
  | unknown | disputed
  deriving Repr

def FundingStage.scope (stage : FundingStage) (l : Loan) (t : Tick) (before : Bool) : Guard :=
  let src := if before then beforeFundingSource else afterFundingSource
  match stage with
  | .noFunding endThrough e => .all [
    .check "Ergebnis der Auszahlungsprüfung ist bis zum relevanten Kündigungszeitpunkt belegt" (t ≤ endThrough && endThrough ≤ l.asOf),
    .fact "Zum Kündigungszeitpunkt gilt der gerade ausgewertete Abschnitt vor beziehungsweise nach Auszahlung"
      (if before then e else if e == .yes then .no else if e == .disputed then .disputed else .unknown) [src]]
  | .alreadyFunded d qualified => .all [d.scope l src,
    .check "Auszahlung liegt nicht nach dem Kündigungszeitpunkt" (d.available.occurrence.atTime ≤ t),
    .fact "Zum Kündigungszeitpunkt gilt der gerade ausgewertete Abschnitt vor beziehungsweise nach Auszahlung"
      (if before then
        if qualified == .yes then .no else if qualified == .disputed then .disputed else .unknown
       else qualified) [src]]
  | .unknown => .fact "Auszahlung und ihre rechtliche Bedeutung beim Kündigungszugang" .unknown [src]
  | .disputed => .fact "Auszahlung oder ihre rechtliche Bedeutung beim Kündigungszugang ist streitig" .disputed [src]

structure LenderExit where
  notice : TerminationNotice
  decline : Deterioration
  stage : FundingStage
  statutoryInterpretationOrRegularCaseApplies : Evidence := .unknown
  deriving Repr

def immediateLenderTerminationRule (l : Loan) (e : LenderExit) (beforeFunding : Bool) : Branch String :=
  let src := if beforeFunding then beforeFundingSource else afterFundingSource
  let t := e.notice.received.occurrence.atTime
  branch (if beforeFunding then "lender-immediately-terminates-before-the-loan-is-paid-out"
    else "lender-immediately-terminates-in-the-regular-post-funding-case") src l.subject
    (if beforeFunding then
      "Der Darlehensgeber kann in diesem konkreten Fall vor Auszahlung nach der gesetzlichen Zweifelsregel fristlos kündigen."
     else
      "Der Darlehensgeber kann in diesem konkreten Regelfall nach Auszahlung fristlos kündigen.")
    (.all [e.notice.scope l src, .check "Kündigung wurde durch den Darlehensgeber erklärt" (e.notice.emitter == l.lender),
      e.decline.scope l t, e.decline.causalRecoveryRisk, e.stage.scope l t beforeFunding,
      .fact (if beforeFunding then "Im konkreten Fall bleibt es bei der Zweifelsregel für die Zeit vor Auszahlung"
        else "Für den geprüften Fall nach Auszahlung ist der gesetzliche Regelfall rechtlich festgestellt")
        e.statutoryInterpretationOrRegularCaseApplies [src]]) (some t)

inductive LienKind where
  | realEstate | ship | other | unknown | disputed
  deriving Repr

structure SecuredLoanPosition where
  reference : LoanRef
  lien : String
  pledgedAsset : String
  kind : LienKind
  effectiveAt : DatedOccurrence
  legallySecuresRelevantLoanPortion : Evidence := .unknown
  stillEffectiveAtThisPoint : Evidence := .unknown
  deriving Repr

def SecuredLoanPosition.scope (s : SecuredLoanPosition) (l : Loan) (t : Tick) : Guard := .all [
  s.reference.scope l,
  .check "Grund- oder Schiffspfandrecht und belasteter Gegenstand sind konkret bezeichnet"
    (!s.lien.isEmpty && !s.pledgedAsset.isEmpty),
  .fact "Das Darlehen ist durch ein Grund- oder Schiffspfandrecht gesichert"
    (match s.kind with
      | .realEstate | .ship => .yes | .other => .no | .unknown => .unknown | .disputed => .disputed) [borrowerSource],
  s.effectiveAt.scope t "Wirksame Entstehung der zugeordneten Sicherheit vor Kündigungszugang" borrowerSource,
  .fact "Das konkrete Pfandrecht sichert genau den geprüften Darlehensumfang" s.legallySecuresRelevantLoanPortion [borrowerSource],
  .fact "Die wirksame Sicherheit besteht im geprüften Kündigungszeitpunkt noch" s.stillEffectiveAtThisPoint [borrowerSource]]

inductive BorrowerInterest where
  | alternativeUseOfPledgedAsset (asset : String) (legalNeed : Evidence)
  | otherIdentifiedInterest (description : String) (legallyJustifiesEarlyTermination : Evidence)
  | unknown | disputed
  deriving Repr

def BorrowerInterest.scope (i : BorrowerInterest) (s : SecuredLoanPosition) : Guard :=
  match i with
  | .alternativeUseOfPledgedAsset asset need => .all [
    .check "Verwertungsbedürfnis betrifft genau die zur Sicherung dieses Darlehens beliehene Sache"
      (!asset.isEmpty && asset == s.pledgedAsset),
    .fact "Der Darlehensnehmer hat einen rechtlich erheblichen Bedarf an anderweitiger Verwertung"
      need [alternativeUseSource]]
  | .otherIdentifiedInterest description legally => .all [
    .check "Sonstiges für diesen Darlehensnehmer geprüftes Interesse ist bezeichnet" !description.isEmpty,
    .fact "Konkret bezeichnetes Interesse gebietet rechtlich die vorzeitige Kündigung" legally [borrowerSource]]
  | .unknown => .fact "Berechtigtes Interesse an vorzeitiger Kündigung" .unknown [borrowerSource]
  | .disputed => .fact "Berechtigtes Interesse an vorzeitiger Kündigung ist streitig" .disputed [borrowerSource]

structure BorrowerExit where
  rateProfile : RateProfile
  bindingPeriodId : String
  secured : SecuredLoanPosition
  fullReceipt : FullReceipt
  interest : BorrowerInterest
  clock : ThreeMonthClock
  earlierThanRepaymentWouldOtherwiseBeDue : Evidence := .unknown
  sixMonthComputationLegallyApplies : Evidence := .unknown
  deriving Repr

def BorrowerExit.waitingBoundary (e : BorrowerExit) : Option Moment :=
  firstAfterPeriod e.fullReceipt.occurred.calendar (.months 6)

def BorrowerExit.base (e : BorrowerExit) (l : Loan) : Guard :=
  let src := borrowerSource
  let noticeAt := e.clock.notice.received.occurrence.atTime
  .all [l.scope src, e.clock.scope l src,
    .check "Kündigung nach § 490 Abs. 2 wurde durch den bezeichneten Darlehensnehmer erklärt"
      (e.clock.notice.emitter == l.borrower),
    e.rateProfile.fixedAt l e.bindingPeriodId noticeAt, e.secured.scope l noticeAt,
    e.fullReceipt.scope l src,
    .fact "Sechsmonatige Wartefrist nach dem belegten vollständigen Darlehensempfang ist kalendarisch zugeordnet"
      e.sixMonthComputationLegallyApplies [src],
    (match e.waitingBoundary with
      | some boundary => .check s!"Sechs Monate seit vollständigem Darlehensempfang sind abgelaufen ({boundary.display})"
          (boundary.noLaterThan e.clock.notice.received.calendar)
      | none => .fact "Rechtlich bestimmte Sechsmonatsgrenze ab vollständigem Empfang" .unknown [src]),
    .fact "Der konkret bezeichnete Kündigungstermin liegt vor der ohne Kündigung rechtlich maßgeblichen Rückzahlung"
      e.earlierThanRepaymentWouldOtherwiseBeDue [src]]

def alternateAssetUseRule (l : Loan) (e : BorrowerExit) : Branch String :=
  let src := alternativeUseSource
  branch "other-use-of-pledged-asset-supplies-the-justified-interest" src (l.subject ++ ", " ++ e.secured.pledgedAsset)
    "Das konkret nachgewiesene Verwertungsbedürfnis an der beliehenen Sache begründet das berechtigte Interesse im Sinne von § 490 Abs. 2."
    (.all [l.scope src, e.secured.scope l e.clock.notice.received.occurrence.atTime,
      match e.interest with
      | .alternativeUseOfPledgedAsset .. => e.interest.scope e.secured
      | .otherIdentifiedInterest .. => .bottom
      | _ => e.interest.scope e.secured])

def securedBorrowerEarlyTerminationRule (l : Loan) (e : BorrowerExit) : Branch String :=
  branch "borrower-may-end-the-secured-fixed-rate-loan-early" borrowerSource l.subject
    "Der Darlehensnehmer darf das konkret gesicherte Festzinsdarlehen aus dem belegten berechtigten Interesse zum bezeichneten Termin vorzeitig kündigen. Wartezeit und Kündigungsfrist sind geprüft."
    (.all [e.base l, e.interest.scope e.secured]) e.clock.effectiveAt.tick?

structure EarlyTerminationLoss where
  reference : LoanRef
  termination : String
  sufferedBy : String
  cause : DatedOccurrence
  amount : Money
  legallyDeterminedCausalLoss : Evidence := .unknown
  deriving Repr

def earlyTerminationCompensationRule (l : Loan) (e : BorrowerExit) (p : EarlyTerminationLoss) : Branch String :=
  let src := lossSource
  branch "borrower-reimburses-actual-loss-caused-by-this-early-termination" src l.subject
    s!"Der Darlehensnehmer hat dem Darlehensgeber den konkret nachgewiesenen Schaden aus der vorzeitigen Kündigung zu ersetzen ({p.amount.quantity} {p.amount.unit})."
    (.all [(securedBorrowerEarlyTerminationRule l e).guard, p.reference.scope l,
      .check "Schaden ist genau dieser Kündigung und dem Darlehensgeber zugeordnet"
        (p.termination == e.clock.notice.id && p.sufferedBy == l.lender && p.amount.specified),
      p.cause.scope l.asOf "Rechtlich zugeordneter Eintritt des Schadens" src,
      (match e.clock.effectiveAt.tick? with
        | some endAt => .check "Der vorzeitige Beendigungszeitpunkt liegt spätestens beim konkreten Schaden"
            (endAt ≤ p.cause.occurrence.atTime)
        | none => .fact "Vorzeitiger Beendigungszeitpunkt" .unknown [src]),
      .fact "Gerade diese vorzeitige Kündigung verursacht den rechtlich bestimmten Schaden in diesem Umfang"
        p.legallyDeterminedCausalLoss [src]]) (some p.cause.occurrence.atTime)

def generalTerminationRulesPreserved (l : Loan) : Branch String :=
  branch "general-disruption-and-good-cause-provisions-remain-available" otherGroundsSource l.subject
    "Die Vorschriften der §§ 313 und 314 bleiben für dieses Darlehen im jeweils rechtlich einschlägigen Umfang unberührt."
    (l.scope otherGroundsSource)

inductive RelatedGround where
  | adaptation (basis : ContractAdaptationAndTermination.BasisRoute)
  | exitAfterDisturbance (basis : ContractAdaptationAndTermination.BasisRoute)
  | immediateTermination
  deriving Repr

def RelatedGround.description : RelatedGround → String
  | .adaptation _ => "Vertragsanpassung nach § 313"
  | .exitAfterDisturbance _ => "Kündigung nach § 313 Abs. 3 Satz 2"
  | .immediateTermination => "sofortige Kündigung wegen wichtigen Grunds nach § 314"

def RelatedGround.evaluate (g : RelatedGround) (f : ContractAdaptationAndTermination.Facts) : Guard :=
  match g with
  | .adaptation basis => f.adaptation basis
  | .exitAfterDisturbance basis => f.subsidiaryExit basis true
  | .immediateTermination => f.readyToTerminate f.context.asOf

def separatelyEstablishedGeneralGroundRule (l : Loan) (f : ContractAdaptationAndTermination.Facts)
    (kind : RelatedGround) : Branch String :=
  let src := otherGroundsSource
  let c := f.context.contract
  branch "this-loan-qualifies-for-the-separately-proved-general-ground" src l.subject
    s!"Für das konkrete Darlehen trägt die gesondert geprüfte Grundlage ({kind.description})."
    (.all [l.scope src,
      .check "Grundlagenstörung oder wichtiger Grund betrifft dasselbe Darlehen, Parteien und Zeit"
        (c.id == l.id &&
          c.concluded.atTime == l.concluded.occurrence.atTime && f.context.asOf == l.asOf &&
          ((c.claimant == l.lender && c.counterparty == l.borrower) ||
            (c.claimant == l.borrower && c.counterparty == l.lender))),
      kind.evaluate f])

private def dated (label : String) (year : Std.Time.Year.Offset) (month : Std.Time.Month.Ordinal)
    (day : Std.Time.Day.Ordinal) : DatedOccurrence :=
  let time : Moment := ⟨Std.Time.PlainDate.ofYearMonthDayClip year month day, 0⟩
  ⟨⟨label, time.tick?.getD 0, .yes⟩, time, .yes⟩

private def assessment := dated "Bewertung" 2027 1 4
private def origination := dated "Wirksamer Darlehensabschluss" 2026 1 5
private def loan : Loan := ⟨"Gelddarlehen A", "G", "N", origination, assessment.occurrence.atTime,
  some ⟨8000000, "Cent"⟩, .yes, .yes, .yes⟩
private def ref := LoanRef.from loan
private def notice (id emitter addressee : String) (atDate : DatedOccurrence) : TerminationNotice :=
  ⟨ref, id, emitter, addressee, atDate, .yes⟩
private def beforeLenderNotice := notice "Kündigung G1" loan.lender loan.borrower (dated "Zugang vor Auszahlung" 2026 1 12)
private def afterLenderNotice := notice "Kündigung G2" loan.lender loan.borrower (dated "Zugang nach Auszahlung" 2026 4 3)
private def drew := dated "Darlehenssumme vollständig bereitgestellt" 2026 1 20
private def funding : Draw := ⟨ref, "Valuta V", drew, ⟨8000000, "Cent"⟩, .yes⟩
private def decline : Deterioration := ⟨ref, "Vermögensverlust N", .borrowerAssets loan.borrower .yes,
  .occurred .yes, (dated "Wesentlicher Vermögensverlust eingetreten" 2026 1 10).occurrence, .yes, .yes⟩
private def collateralThreat : Deterioration := { decline with
  id := "Wertrisiko S"
  target := .loanCollateral "Grundpfandrecht P" .yes
  state := .threatened .yes
  occurredOrBecameConcrete := (dated "Wesentliche Gefährdung des Werts konkret geworden" 2026 4 1).occurrence }
private def beforeExit : LenderExit := ⟨beforeLenderNotice, decline,
  .noFunding beforeLenderNotice.received.occurrence.atTime .yes, .yes⟩
private def afterExit : LenderExit := ⟨afterLenderNotice, collateralThreat, .alreadyFunded funding .yes, .yes⟩

private def rate : LoanOrdinaryTermination.RateFact := ⟨ref, "Fester Sollzins Z", ⟨288, 2⟩, .yes⟩
private def rateFrame : LoanOrdinaryTermination.FixedRatePeriod :=
  ⟨rate, origination.calendar, (dated "Ende der vereinbarten Bindung" 2033 1 1).calendar, .yes⟩
private def profile : RateProfile := .fixedThroughout [rateFrame] .yes
private def atMortgage : SecuredLoanPosition := ⟨ref, "Grundpfandrecht P", "Grundstück P2", .realEstate,
  dated "Dingliche Sicherung entstand" 2026 1 16, .yes, .yes⟩
private def afterSix := dated "Erste Zeitmarke nach sechs Monaten" 2026 7 21
private def endThree := dated "Wirksamkeit nach der Dreimonatsfrist" 2026 10 22
private def exitNotice := notice "Vorzeitige Kündigung N3" loan.borrower loan.lender afterSix
private def borrowerExit : BorrowerExit := ⟨profile, rate.id, atMortgage, ⟨ref, drew, .yes⟩,
  .alternativeUseOfPledgedAsset atMortgage.pledgedAsset .yes, ⟨exitNotice, endThree.calendar, .yes, .yes⟩, .yes, .yes⟩
private def tooEarly : BorrowerExit := { borrowerExit with clock := { borrowerExit.clock with
  notice := { exitNotice with received := dated "Noch der letzte Tag der Wartezeit" 2026 7 20 } } }
private def shipExit : BorrowerExit := { borrowerExit with
  secured := { atMortgage with lien := "Schiffspfandrecht S", pledgedAsset := "Schiff S2", kind := .ship }
  interest := .alternativeUseOfPledgedAsset "Schiff S2" .yes }
private def loss : EarlyTerminationLoss := ⟨ref, exitNotice.id, loan.lender, endThree, ⟨32000, "Cent"⟩, .yes⟩

private def generalContext : ContractAdaptationAndTermination.Context :=
  ⟨⟨loan.id, loan.borrower, loan.lender, loan.concluded.occurrence, .continuing, .yes, .yes⟩, loan.asOf,
    .yes, .yes, { kwgApplicable := .no }⟩
private def generalFacts : ContractAdaptationAndTermination.Facts := {
  context := generalContext
  change := ⟨some {
    event := (dated "Gemeinsame Vertragsgrundlage hat sich schwerwiegend verändert" 2026 8 7).occurrence
    id := "Konkret veränderte gemeinsame Vertragsgrundlage"
    becameBasisOfThisContract := .yes
    specificallyMaterial := .yes
    hypothetical := .different
    adherence := ⟨.shared, .unallocated, .no, .yes, .yes⟩
    adjustments := ⟨⟨some ⟨"Zumutbare Anpassung genau der bezeichneten Darlehensregelung", .yes, .yes, .yes, .yes⟩, .yes⟩,
      .no, .no⟩
    claimantDisadvantaged := .yes
  }, .yes⟩
}

private def differentlyNamedGeneralFacts : ContractAdaptationAndTermination.Facts := { generalFacts with
  context := { generalContext with
    contract := { generalContext.contract with
      concluded := { generalContext.contract.concluded with name := "Abschluss laut unterzeichnetem Vertrag" } } } }

private def isOpen (b : Branch String) : Bool := !b.supported && !(b.guard.established false)

set_option maxHeartbeats 3700000 in
set_option maxRecDepth 8192 in
theorem assetsCollateralCausationAndFundingTimingAreIndependent :
    (materialDeclineRule loan decline).supported = true ∧
    (materialDeclineRule loan collateralThreat).supported = true ∧
    (endangeredLoanRecoveryRule loan decline).supported = true ∧
    (endangeredLoanRecoveryRule loan { collateralThreat with riskCausallyEvenOnEnforcementOfAvailableCollateral := .no }).guard.established false = true ∧
    (immediateLenderTerminationRule loan beforeExit true).eventAt = some beforeLenderNotice.received.occurrence.atTime ∧
    (immediateLenderTerminationRule loan beforeExit false).guard.established false = true ∧
    (immediateLenderTerminationRule loan afterExit false).eventAt = some afterLenderNotice.received.occurrence.atTime ∧
    (immediateLenderTerminationRule loan afterExit true).guard.established false = true ∧
    isOpen (immediateLenderTerminationRule loan { afterExit with statutoryInterpretationOrRegularCaseApplies := .unknown } false) = true ∧
    (immediateLenderTerminationRule loan { afterExit with decline := { collateralThreat with
      occurredOrBecameConcrete := (dated "Erst nach Kündigung" 2026 4 4).occurrence } } false).guard.established false = true ∧
    (immediateLenderTerminationRule loan { afterExit with decline := { collateralThreat with
      target := .loanCollateral "Fremde Sicherheit" .no } } false).guard.established false = true := by decide

set_option maxHeartbeats 7000000 in
set_option maxRecDepth 8192 in
theorem securedBorrowerNeedsTheCorrectAssetBindingWaitingAndNoticePeriods :
    (alternateAssetUseRule loan borrowerExit).supported = true ∧
    (borrowerExit.waitingBoundary.bind Moment.tick?) = some afterSix.occurrence.atTime ∧
    (securedBorrowerEarlyTerminationRule loan borrowerExit).eventAt = some endThree.occurrence.atTime ∧
    (securedBorrowerEarlyTerminationRule loan shipExit).supported = true ∧
    (securedBorrowerEarlyTerminationRule loan tooEarly).guard.established false = true ∧
    (securedBorrowerEarlyTerminationRule loan { borrowerExit with clock := { borrowerExit.clock with
      effectiveAt := (dated "Vor Ende der Dreimonatsfrist" 2026 10 21).calendar } }).guard.established false = true ∧
    (securedBorrowerEarlyTerminationRule loan { borrowerExit with secured := { atMortgage with kind := .other } }).guard.established false = true ∧
    (securedBorrowerEarlyTerminationRule loan { borrowerExit with
      interest := .alternativeUseOfPledgedAsset "Anderes Grundstück" .yes }).guard.established false = true ∧
    isOpen (securedBorrowerEarlyTerminationRule loan { borrowerExit with interest := .unknown }) = true ∧
    (securedBorrowerEarlyTerminationRule loan { borrowerExit with fullReceipt := { borrowerExit.fullReceipt with
      allLegallyRelevantFundsAvailable := .no } }).guard.established false = true := by decide

set_option maxHeartbeats 5200000 in
set_option maxRecDepth 8192 in
theorem compensationAndOtherGroundsHaveTheirOwnFacts :
    (earlyTerminationCompensationRule loan borrowerExit loss).eventAt = some endThree.occurrence.atTime ∧
    (earlyTerminationCompensationRule loan borrowerExit { loss with termination := "Andere Kündigung" }).guard.established false = true ∧
    isOpen (earlyTerminationCompensationRule loan borrowerExit { loss with legallyDeterminedCausalLoss := .unknown }) = true ∧
    (earlyTerminationCompensationRule loan borrowerExit { loss with legallyDeterminedCausalLoss := .no }).guard.established false = true ∧
    (generalTerminationRulesPreserved loan).supported = true ∧
    (separatelyEstablishedGeneralGroundRule loan generalFacts (.adaptation .changed)).supported = true ∧
    (separatelyEstablishedGeneralGroundRule loan differentlyNamedGeneralFacts (.adaptation .changed)).supported = true ∧
    (separatelyEstablishedGeneralGroundRule loan { generalFacts with context := { generalContext with
      contract := { generalContext.contract with id := "Fremder Darlehensvertrag" } } } (.adaptation .changed)).guard.established false = true ∧
    (separatelyEstablishedGeneralGroundRule loan { generalFacts with context := { generalContext with
      contract := { generalContext.contract with concluded := { generalContext.contract.concluded with
        atTime := generalContext.contract.concluded.atTime + 1 } } } } (.adaptation .changed)).guard.established false = true ∧
    isOpen (separatelyEstablishedGeneralGroundRule loan generalFacts .immediateTermination) = true := by decide

private def demo (id description : String) (findings : List (Branch String)) (issues : List String := []) : PackageCase :=
  ⟨"DA-" ++ id, description, findings, some loan.asOf, [], issues⟩

def package : Package := {
  id := "loan-extraordinary-termination"
  title := "Außerordentliches Kündigungsrecht beim Darlehen (§ 490 BGB)"
  cases := [
    demo "VERMOEGENSVERSCHLECHTERUNG-VOR-AUSZAHLUNG" "Das Vermögen des Darlehensnehmers verschlechtert sich nach Abschluss erheblich. Die Rückzahlung bleibt selbst bei Verwertung der Sicherheiten gefährdet. Der Darlehensgeber kündigt vor nachweislicher Auszahlung."
      [materialDeclineRule loan decline, endangeredLoanRecoveryRule loan decline,
        immediateLenderTerminationRule loan beforeExit true],
    demo "SICHERHEIT-GEFAEHRDET-REGELFALL-NACH-AUSZAHLUNG" "Eine konkret für dieses Darlehen gestellte Sicherheit droht nachweisbar erheblich an Wert zu verlieren. Nach Auszahlung erreicht die fristlose Kündigung im rechtlich bestimmten Regelfall die richtige Gegenpartei."
      [materialDeclineRule loan collateralThreat, endangeredLoanRecoveryRule loan collateralThreat,
        immediateLenderTerminationRule loan afterExit false],
    demo "SICHERHEITSVERWERTUNG-DECKT-DAS-DARLEHEN" "Der Wert einer Sicherheit ist rechtlich erheblich betroffen. Die konkrete Prüfung ergibt trotzdem ausreichende Deckung der Rückzahlung."
      [materialDeclineRule loan collateralThreat,
        endangeredLoanRecoveryRule loan { collateralThreat with riskCausallyEvenOnEnforcementOfAvailableCollateral := .no },
        immediateLenderTerminationRule loan { afterExit with decline :=
          { collateralThreat with riskCausallyEvenOnEnforcementOfAvailableCollateral := .no } } false],
    demo "NACH-AUSZAHLUNG-REGELFALL-OFFEN" "Auszahlung und das konkret bezeichnete Risiko stehen fest. Die rechtliche Beurteilung einer möglichen Abweichung vom Regelfall ist ungeklärt."
      [immediateLenderTerminationRule loan { afterExit with statutoryInterpretationOrRegularCaseApplies := .unknown } false],
    demo "AUSZAHLUNG-STADIUM-FALSCH" "Der Geldbetrag wurde zu einem früheren Zeitpunkt am selben Darlehen rechtlich erheblich ausgezahlt."
      [immediateLenderTerminationRule loan afterExit true, immediateLenderTerminationRule loan afterExit false],
    demo "GEFAHR-ENTSTEHT-ERST-NACH-KUENDIGUNG" "Die konkret bezeichnete Gefahr tritt erst nach Zugang der untersuchten Kündigung ein."
      [immediateLenderTerminationRule loan { afterExit with decline := { collateralThreat with
        occurredOrBecameConcrete := (dated "Gefahr erst nach Kündigungszugang" 2026 4 4).occurrence } } false],
    demo "BELEGENES-GRUNDPFANDRECHT-ANDERWEITIGE-VERWERTUNG" "Der Darlehensnehmer hat einen rechtlich belegten Bedarf zur anderweitigen Verwertung gerade des beliehenen Grundstücks. Wartefrist nach Vollempfang und Kündigungsfrist werden eingehalten."
      [alternateAssetUseRule loan borrowerExit, securedBorrowerEarlyTerminationRule loan borrowerExit],
    demo "SCHIFFSPFANDRECHT-VERWERTUNG-DES-SCHIFFS" "Ein wirksames Schiffspfandrecht sichert genau diesen Darlehensumfang. Der Bedarf zur Verwertung dieses Schiffs und die gesetzlich maßgeblichen Fristen sind belegt."
      [alternateAssetUseRule loan shipExit, securedBorrowerEarlyTerminationRule loan shipExit],
    demo "NUR-ANDERE-SICHERHEIT" "Das Darlehen ist durch eine andere Sicherheit gesichert. Ein Grund- oder Schiffspfandrecht ist ausdrücklich ausgeschlossen."
      [securedBorrowerEarlyTerminationRule loan { borrowerExit with secured := { atMortgage with kind := .other } }],
    demo "ANDERER-VERWERTUNGSGEGENSTAND" "Das Verwertungsinteresse betrifft ein anderes Grundstück als das mit dem konkreten Darlehen belastete Grundstück."
      [alternateAssetUseRule loan { borrowerExit with interest := .alternativeUseOfPledgedAsset "Fremdes Grundstück" .yes },
        securedBorrowerEarlyTerminationRule loan { borrowerExit with interest := .alternativeUseOfPledgedAsset "Fremdes Grundstück" .yes }],
    demo "BERECHTIGTES-INTERESSE-OFFEN" "Sicherheit und Fristen stehen fest. Die Akte belegt bisher kein rechtlich zugeordnetes berechtigtes Interesse."
      [securedBorrowerEarlyTerminationRule loan { borrowerExit with interest := .unknown }],
    demo "SECHSMONATSGRENZE-NICHT-ABGELAUFEN" "Der Darlehensnehmer kündigt am letzten Tag des sechsmonatigen Wartezeitraums."
      [securedBorrowerEarlyTerminationRule loan tooEarly],
    demo "TEILEMPFANG-KEIN-VOLLSTAENDIGER-EMPFANG" "Zum für die Wartefrist angegebenen früheren Zeitpunkt erhielt der Darlehensnehmer nur einen Teilbetrag."
      [securedBorrowerEarlyTerminationRule loan { borrowerExit with fullReceipt := { borrowerExit.fullReceipt with
        allLegallyRelevantFundsAvailable := .no } }],
    demo "VORFAELLIGKEITSSCHADEN-KONKRET-BELEGT" "Aus der rechtlich begründeten vorzeitigen Kündigung entstand dem Darlehensgeber nach rechtlicher Prüfung ein genau bezifferter Schaden."
      [securedBorrowerEarlyTerminationRule loan borrowerExit, earlyTerminationCompensationRule loan borrowerExit loss],
    demo "SCHADENSURSACHE-OFFEN" "Die vorzeitige Kündigung ist belegbar. Es bleibt offen, ob der bezifferte Schaden gerade durch sie verursacht wurde."
      [securedBorrowerEarlyTerminationRule loan borrowerExit,
        earlyTerminationCompensationRule loan borrowerExit { loss with legallyDeterminedCausalLoss := .unknown }],
    demo "313-ANPASSUNG-DESSELBEN-DARLEHENS" "Die Voraussetzungen einer Anpassung nach § 313 sind in der eindeutig zugeordneten Darlehensakte gesondert geprüft. Der Titel der Aufnahme des Abschlussereignisses unterscheidet sich in beiden Akten."
      [generalTerminationRulesPreserved loan, separatelyEstablishedGeneralGroundRule loan differentlyNamedGeneralFacts (.adaptation .changed)],
    demo "314-GRUND-NOCH-OFFEN" "Die allgemeine Kündigung des konkreten Dauerschuldverhältnisses wird gesondert betrachtet. Ein wirksam zugeordneter wichtiger Grund nach § 314 bleibt ungeklärt."
      [generalTerminationRulesPreserved loan, separatelyEstablishedGeneralGroundRule loan generalFacts .immediateTermination]]
}

end GermanLegalLean.BGB.LoanExtraordinaryTermination
