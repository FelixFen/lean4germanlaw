import GermanLegalLean.Statutes.BGB.ConstructionChanges
import GermanLegalLean.Statutes.BGB.WorkAcceptance
import GermanLegalLean.Statutes.BGB.DebtorDefaultEffects

namespace GermanLegalLean.BGB.ConstructionChangeCosts

open ConstructionChanges (Project Request Order Planning NegotiationWindow NegotiationFile)
open Obligations (Datum)
open PerformanceBreach (Occurrence)
open WorkContracts (WorkRef fact gap)

abbrev actualCostSource := "bgb.650c.1.1.adjustment-based-on-actually-required-costs-and-reasonable-markups"
abbrev planningExceptionSource := "bgb.650c.1.2.no-increase-for-necessary-change-with-contractor-planning"
abbrev estimateSource := "bgb.650c.2.1.use-of-contractually-deposited-original-calculation"
abbrev presumptionSource := "bgb.650c.2.2.presumption-for-properly-updated-original-calculation"
abbrev advanceSource := "bgb.650c.3.1.eighty-percent-of-the-offered-increase-for-progress-payments"
abbrev maturitySource := "bgb.650c.3.2.full-increase-due-after-acceptance"
abbrev restitutionSource := "bgb.650c.3.3.reclaim-and-bear-interest-on-overpaid-progress-payments"
abbrev interestSource := "bgb.650c.3.4.statutory-rates-and-no-interest-on-interest"

structure Review where
  project : Project
  request : Request
  planning : Planning
  window : NegotiationWindow
  negotiation : NegotiationFile
  ordered : Order
  deriving Repr

def Review.qualified (x : Review) : Guard :=
  x.ordered.effective x.request x.project x.planning x.window x.negotiation

def Review.asOf? (x : Review) : Option Tick := x.project.contract.asOf.tick?
def Review.orderedAt? (x : Review) : Option Tick :=
  (x.ordered.notice.receipt x.project true actualCostSource).2

structure CostLink where
  contract : WorkRef
  requestId : String
  orderId : String
  position : String
  deriving BEq, Repr

def CostLink.matches (l : CostLink) (x : Review) : Bool :=
  l.contract == x.project.contract.ref && l.requestId == x.request.contact.id &&
    l.orderId == x.ordered.notice.id && !l.position.isEmpty

def CostLink.checked (l : CostLink) (x : Review) : Guard := .all [
  x.qualified,
  .check "Nachtrag betrifft denselben Bauvertrag, dasselbe Änderungsverlangen und dieselbe Anordnung"
    (l.matches x)]

structure CostTerms where
  neededCents : Nat
  overheadCents : Nat
  riskCents : Nat
  profitCents : Nat
  actualCostsNecessary : Evidence := .unknown
  allMarkupsReasonable : Evidence := .unknown
  noOverlappingItems : Evidence := .unknown
  deriving Repr

def CostTerms.sum (c : CostTerms) : Nat :=
  c.neededCents + c.overheadCents + c.riskCents + c.profitCents

def CostTerms.established (c : CostTerms) (purpose : String) : Guard := .all [
  fact actualCostSource (purpose ++ " enthält tatsächlich erforderliche Kosten in Cent") c.actualCostsNecessary,
  fact actualCostSource (purpose ++ " enthält angemessene Zuschläge für Gemeinkosten, Wagnis und Gewinn")
    c.allMarkupsReasonable,
  fact actualCostSource (purpose ++ " rechnet dieselben Leistungen jeweils einmal ein") c.noOverlappingItems]

structure CostComparison where
  link : CostLink
  before : CostTerms
  after : CostTerms
  relevantDifferenceCausedByOrder : Evidence := .unknown
  deriving Repr

def CostComparison.measured (c : CostComparison) (x : Review) : Guard := .all [
  c.link.checked x,c.before.established "Ausgangsumfang",c.after.established "Geänderter Umfang",
  fact actualCostSource "Die bezeichnete Kostendifferenz beruht auf genau dieser Anordnung"
    c.relevantDifferenceCausedByOrder]

def CostComparison.rawDelta (c : CostComparison) (x : Review) : Option Int :=
  if (c.measured x).established then some ((c.after.sum : Int) - (c.before.sum : Int)) else none

def Review.increaseDisallowed (x : Review) : Guard := .all [
  x.qualified,x.planning.noIncreasedCompensation x.request x.project]

def Review.adjusted (x : Review) (change : Int) : Option Int :=
  if change ≤ 0 then some change
  else if x.increaseDisallowed.established then some 0
  else if x.increaseDisallowed.established false then some change
  else none

def CostComparison.payAdjustment (c : CostComparison) (x : Review) : Option Int :=
  (c.rawDelta x).bind x.adjusted

structure OriginalCalculation where
  link : CostLink
  document : String
  deposited : Occurrence
  depositedAsAgreed : Evidence := .unknown
  termsApplyToIdentifiedScope : Evidence := .unknown
  deriving Repr

def OriginalCalculation.available (o : OriginalCalculation) (x : Review) : Guard := .all [
  o.link.checked x,
  .check "Hinterlegte Urkalkulation ist bezeichnet" !o.document.isEmpty,
  (match x.asOf?,x.orderedAt? with
   | some now,some orderedAt => .all [
       o.deposited.observed now "Vereinbarte Hinterlegung der bezeichneten Urkalkulation" [estimateSource],
       .check "Hinterlegung liegt beim oder vor dem maßgeblichen Nachtragsvorgang" (o.deposited.atTime ≤ orderedAt)]
   | _,_ => gap estimateSource "Zeitliche Zuordnung der hinterlegten Urkalkulation zur Anordnung"),
  fact estimateSource "Die Hinterlegung der bezeichneten Urkalkulation erfolgte vereinbarungsgemäß" o.depositedAsAgreed,
  fact estimateSource "Die ausgewählten Ansätze betreffen den bezeichneten Nachtrag" o.termsApplyToIdentifiedScope]

inductive CounterEvidence where
  | measured (costs : CostComparison)
  | noContraryAmountAfterReview
  | unknown | disputed
  deriving Repr

structure RevisedCalculation where
  original : OriginalCalculation
  amount : Datum Int := .unknown
  accuratelyContinuesOriginal : Evidence := .unknown
  counterProof : CounterEvidence := .unknown
  deriving Repr

def RevisedCalculation.projectionReady (u : RevisedCalculation) (x : Review) : Guard := .all [
  u.original.available x,
  fact presumptionSource "Der Nachtrag wurde nach den Ansätzen der bezeichneten Urkalkulation fortgeschrieben"
    u.accuratelyContinuesOriginal,
  u.amount.checked "Fortgeschriebener Nachtrag ist als zugeordneter Betrag bestimmt" [presumptionSource] (fun _ => .top),
  match u.amount.value? with
  | some amount =>
    if amount ≤ 0 then .top else .any [x.increaseDisallowed,.deny x.increaseDisallowed]
  | none => gap presumptionSource "Fortgeschriebenes Ergebnis ist beziffert"]

def RevisedCalculation.projected (u : RevisedCalculation) (x : Review) : Option Int := do
  if !(u.projectionReady x).established then none
  else
    let p ← u.amount.value?
    x.adjusted p

def RevisedCalculation.counterSupports (u : RevisedCalculation) (x : Review) : Guard :=
  match u.counterProof with
  | .noContraryAmountAfterReview =>
    fact presumptionSource "Ein der Fortschreibung entgegenstehender Betrag ist nach überprüfter Akte ausgeschlossen" .no
  | .measured evidence =>
    if evidence.link != u.original.link then
      gap presumptionSource "Gegenbeweis betrifft genau die geprüfte Nachtragsposition"
    else match evidence.payAdjustment x,u.projected x with
      | some measured,some projected =>
        .check "Die nach tatsächlichen Kosten geprüfte Vergütung weicht von der Fortschreibung ab" (measured != projected)
      | _,_ => gap presumptionSource "Gegenbeweis und fortgeschriebene Beträge sind für diese Position bestimmt"
  | .unknown => gap presumptionSource "Ein die Urkalkulation widerlegender Betrag ist geprüft"
  | .disputed => fact presumptionSource "Ein die Urkalkulation widerlegender Betrag ist streitig" .disputed

def RevisedCalculation.presumedAmount (u : RevisedCalculation) (x : Review) : Option Int :=
  if (Guard.deny (u.counterSupports x)).established then u.projected x else none

inductive ProgressBasis where
  | agreed (legallyPayableForThisPosition : Evidence)
  | statutory (claimUnderSection632aExistsForThisPosition : Evidence)
  | other | unknown | disputed
  deriving Repr

def ProgressBasis.payable (b : ProgressBasis) : Guard :=
  match b with
  | .agreed proof => fact advanceSource "Vereinbarter Abschlag erfasst den bezeichneten Nachtrag" proof
  | .statutory proof => fact advanceSource "Voraussetzungen eines Abschlags nach § 632a sind für diesen Nachtrag geprüft" proof
  | .other => .bottom
  | .unknown => gap advanceSource "Rechtliche Grundlage für einen Abschlag ist geprüft"
  | .disputed => fact advanceSource "Rechtliche Grundlage für den Abschlag ist streitig" .disputed

structure Offer where
  link : CostLink
  contact : ConstructionChanges.Communication
  additionalAmountCents : Datum Nat := .unknown
  qualifyingSection650bOffer : Evidence := .unknown
  deriving Repr

def Offer.qualified (o : Offer) (x : Review) : Guard := .all [
  o.link.checked x,
  (o.contact.receipt x.project false advanceSource).1,
  .check "Das Vergütungsangebot ist als eigener Vorgang dieses Nachtrags bezeichnet"
    (o.contact.id != x.request.contact.id && o.contact.id != x.ordered.notice.id),
  (match (x.request.contact.receipt x.project true advanceSource).2,
      o.contact.made.when?.bind AvoidanceGrounds.Moment.tick? with
  | some requested,some proposed =>
    .check "Angebot ist beim oder nach Zugang des bezeichneten Änderungsverlangens abgegeben" (requested ≤ proposed)
  | _,_ => gap advanceSource "Zeitliche Verbindung von Angebot und Änderungsverlangen"),
  fact advanceSource "Es liegt das Angebot einer Mehrvergütung nach § 650b Absatz 1 Satz 2 für diesen Nachtrag vor"
    o.qualifyingSection650bOffer,
  o.additionalAmountCents.checked "Die angebotene Mehrvergütung beträgt einen bestimmten positiven Betrag" [advanceSource]
    (fun n => .check "Angebotene Mehrvergütung ist größer null" (0 < n))]

inductive InterimReading where
  | textualAlternatives
  | settlementAndCourtPriority
  | unresolved
  deriving Repr

structure InterimDetermination where
  link : CostLink
  atAssessment : Tick
  partiesHaveDeterminedAmount : Evidence := .unknown
  contraryCourtOrder : Evidence := .unknown
  contraryCourtOrderForMaturity : Evidence := .unknown
  deriving Repr

def InterimDetermination.considerAt (d : InterimDetermination) (l : CostLink) (atTime : Option Tick)
    (reading : InterimReading) : Guard :=
  if d.link != l || atTime != some d.atAssessment then
    gap advanceSource "Einigungs- und Gerichtsakte gehört zum bezeichneten Nachtrag und Bewertungsstichtag"
  else
    let agreed := fact advanceSource "Parteien haben sich über die Höhe für genau diese Position geeinigt"
      d.partiesHaveDeterminedAmount
    let court := fact advanceSource "Eine andere gerichtliche Entscheidung erfasst die Höhe dieser Position"
      d.contraryCourtOrder
    let textual := Guard.any [.deny agreed,.deny court]
    let adjustment := Guard.all [.deny agreed,.deny court]
    match reading with
    | .textualAlternatives => .all [
      .assumed "Auslegungsprofil liest das gesetzliche Oder als logische Alternative" true [advanceSource],
      textual]
    | .settlementAndCourtPriority => .all [
      .assumed "Auslegungsprofil gibt einer wirksamen Festlegung der Vergütung Vorrang" true [advanceSource],
      adjustment]
    | .unresolved =>
      if adjustment.established then adjustment
      else if textual.established false then textual
      else gap advanceSource "Anwendung des Achtzigprozentwegs bei genau einer abweichend festgelegten Vergütungsgrundlage"

structure SelectionRecord where
  link : CostLink
  chosen : Occurrence
  thenBasis : ProgressBasis
  thenAssessment : InterimDetermination
  deriving Repr

structure InterimClaim where
  quote : Offer
  basis : ProgressBasis
  assessment : InterimDetermination
  selectedEightyPercent : Evidence := .unknown
  reading : InterimReading := .unresolved
  historicalChoice : Option SelectionRecord := none
  deriving Repr

def InterimClaim.available (a : InterimClaim) (x : Review) : Guard := .all [
  a.quote.qualified x,a.basis.payable,
  .deny x.increaseDisallowed,a.assessment.considerAt a.quote.link x.asOf? a.reading]

def InterimClaim.selected (a : InterimClaim) (x : Review) : Guard := .all [
  a.available x,
  fact advanceSource "Der Unternehmer hat den gesetzlichen Abschlagsweg für diese Position gewählt" a.selectedEightyPercent]

def InterimClaim.fractionCents (a : InterimClaim) (x : Review) : Option (Nat × Nat) := do
  if !(a.selected x).established then none else do
    let offered ← a.quote.additionalAmountCents.value?
    return (4 * offered,5)

def InterimClaim.historicallySelected (a : InterimClaim) (x : Review) : Guard :=
  match a.historicalChoice with
  | none => gap maturitySource "Wahl des Achtzigprozentwegs ist mit ihren damaligen Voraussetzungen dokumentiert"
  | some record => .all [
    a.quote.qualified x,.deny x.increaseDisallowed,
    .check "Historische Wahl betrifft denselben Abschlag und einen eigenständigen Vorgang"
      (record.link == a.quote.link && !record.chosen.name.isEmpty &&
        record.chosen.name != a.quote.contact.id && record.chosen.name != x.ordered.notice.id &&
        record.chosen.name != x.request.contact.id),
    record.thenBasis.payable,
    record.thenAssessment.considerAt a.quote.link (some record.chosen.atTime) a.reading,
    (match x.asOf?,x.orderedAt?,(a.quote.contact.receipt x.project false maturitySource).2 with
     | some now,some orderAt,some offerAt => .all [
       record.chosen.observed now "Wahl des pauschalen Abschlags ist für den bezeichneten Nachtrag nachgewiesen"
         [maturitySource],
       .check "Die Wahl erfolgte beim oder nach dem Auslösen der Anordnung und dem Angebot"
         (orderAt ≤ record.chosen.atTime && offerAt ≤ record.chosen.atTime)]
     | _,_,_ => gap maturitySource "Wahl des Abschlags ist Anordnung und Angebot zeitlich zugeordnet")]

def InterimClaim.fullFeeAfterAcceptance (a : InterimClaim) (x : Review) : Guard := .all [
  a.historicallySelected x,
  if a.assessment.link == a.quote.link && x.asOf? == some a.assessment.atAssessment then
    .deny (fact maturitySource "Eine anderslautende gerichtliche Entscheidung trifft die Fälligkeit dieser Vergütung"
      a.assessment.contraryCourtOrderForMaturity)
  else gap maturitySource "Gerichtliche Fälligkeitsfestlegung ist für den bezeichneten Anspruch zum Prüfzeitpunkt beurteilt"]

def InterimClaim.acceptanceDue (a : InterimClaim) (x : Review) (s : WorkAcceptance.Scope)
    (acceptance : WorkAcceptance.Acceptance) : Guard := .all [
  a.fullFeeAfterAcceptance x,
  .check "Abnahmebefund gehört zu genau diesem Bauvorhaben beim selben Bewertungsstichtag"
    (s.context.ref == x.project.contract.ref && s.context.asOf.tick? == x.asOf?),
  (match s.part with
  | .whole => .top
  | .identified part => .check "Die Teilabnahme betrifft dieselbe Nachtragsposition" (part == a.quote.link.position)),
  acceptance.checked s maturitySource,
  match x.orderedAt?,acceptance.at?.bind AvoidanceGrounds.Moment.tick? with
  | some ordered,some accepted => .check "Abnahme des geänderten Werks erfolgt beim oder nach der Änderungsanordnung" (ordered ≤ accepted)
  | _,_ => gap maturitySource "Reihenfolge der Änderung und Abnahme für die bezeichnete Vergütung"]

inductive FinalCalculation where
  | actual (costs : CostComparison)
  | presumed (updated : RevisedCalculation)
  deriving Repr

def FinalCalculation.amount (calculation : FinalCalculation) (x : Review) (l : CostLink) : Option Nat := do
  let signed ← match calculation with
    | .actual c => if c.link == l then c.payAdjustment x else none
    | .presumed u => if u.original.link == l then u.presumedAmount x else none
  return signed.toNat

structure Payment where
  link : CostLink
  received : Occurrence
  payer : String
  payee : String
  amountCents : Nat
  wasEightyPercentPayment : Evidence := .unknown
  deriving Repr

def Payment.checked (p : Payment) (a : InterimClaim) (x : Review) : Guard := .all [
  .check "Zahlung betrifft denselben Nachtrag, dieselbe Position und beide Vertragsparteien"
    (p.link == a.quote.link && p.payer == x.project.contract.ref.customer &&
     p.payee == x.project.contract.ref.contractor && !p.received.name.isEmpty &&
     p.received.name != x.ordered.notice.id && p.received.name != x.request.contact.id &&
     p.received.name != a.quote.contact.id),
  (match x.asOf?,a.historicalChoice with
   | some current,some choice => .all [
       p.received.observed current "Eingang der konkret bezeichneten Abschlagszahlung" [restitutionSource],
       .check "Der eigenständige Zahlungseingang liegt beim oder nach der zugeordneten Wahl des Abschlags"
         (p.received.name != choice.chosen.name && choice.chosen.atTime ≤ p.received.atTime)]
   | _,_ => gap restitutionSource "Zahlungseingang ist der vorausgehenden Wahl zeitlich zugeordnet"),
  fact restitutionSource "Der Zahlungseingang betrifft gerade den Achtzigprozentweg dieser Position"
    p.wasEightyPercentPayment,
  .check "Ein positiver Abschlagsbetrag ist eingegangen" (0 < p.amountCents)]

structure Ledger where
  link : CostLink
  payments : List Payment
  fullyReviewedThroughAssessment : Evidence := .unknown
  deriving Repr

def Ledger.checked (l : Ledger) (a : InterimClaim) (x : Review) : Guard := .all [
  a.historicallySelected x,
  .check "Zahlungsakte erfasst genau diese Nachtragsposition" (l.link == a.quote.link),
  fact restitutionSource "Die Zahlungseingänge sind bis zum Prüfzeitpunkt vollständig verzeichnet"
    l.fullyReviewedThroughAssessment,
  .check "Jeder Zahlungsvorgang ist nur einmal verzeichnet" ((l.payments.map (·.received.name)).eraseDups.length == l.payments.length),
  .all (l.payments.map (fun payment => payment.checked a x))]

structure Excess where
  receivedAt : Tick
  cents : Nat
  deriving DecidableEq, Repr

private def insertReceiptTime (atTime : Tick) : List Tick → List Tick
  | [] => [atTime]
  | first :: rest =>
    if atTime == first then first :: rest
    else if atTime < first then atTime :: first :: rest
    else first :: insertReceiptTime atTime rest

def Ledger.excess (l : Ledger) (a : InterimClaim) (x : Review) (final : FinalCalculation) :
    Option (List Excess) := do
  if !(l.checked a x).established then none else do
    let owed ← final.amount x l.link
    let dates := l.payments.foldl (fun times payment => insertReceiptTime payment.received.atTime times) []
    let (_, entries) := dates.foldl (fun (total, entries) time =>
      let paid := ((l.payments.filter (·.received.atTime == time)).map (·.amountCents)).foldl (· + ·) 0
      let cumulative := total + paid
      let excess := (cumulative - owed) - (total - owed)
      (cumulative,if excess == 0 then entries else ⟨time,excess⟩ :: entries)) (0, ([] : List Excess))
    return entries.reverse

structure InterestConditions where
  link : CostLink
  qualifiesForSection288Two : Evidence := .unknown
  principalIsItselfInterest : Evidence := .unknown
  deriving Repr

def InterestConditions.compoundingBarred (i : InterestConditions) (l : CostLink) : Guard := .all [
  .check "Prüfung betrifft denselben Zinsanspruch" (i.link == l),
  fact DebtorDefaultEffects.interestOnInterestSource "Die geprüfte Geldforderung besteht selbst in Zinsen"
    i.principalIsItselfInterest]

def InterestConditions.applicableMargin (i : InterestConditions) (l : CostLink) : Guard := .all [
  .check "Zinssatz betrifft denselben Rückgewähranspruch" (i.link == l),
  .deny (fact DebtorDefaultEffects.interestOnInterestSource "Der geprüfte Betrag besteht selbst in Zinsen"
    i.principalIsItselfInterest),
  let special := fact DebtorDefaultEffects.businessRateSource "Für den Anspruch greift die besondere Regel des § 288 Abs. 2"
    i.qualifiesForSection288Two
  .any [special,.deny special]]

def InterestConditions.marginBasisPoints (i : InterestConditions) (l : CostLink) : Option Nat :=
  if !(i.applicableMargin l).established then none
  else
    match i.qualifiesForSection288Two with
    | .yes => some 900
    | .no => some 500
    | _ => none

end GermanLegalLean.BGB.ConstructionChangeCosts
