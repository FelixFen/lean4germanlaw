import GermanLegalLean.Statutes.BGB.TestamentaryLegacyProceedsAndPerformance
import GermanLegalLean.Statutes.BGB.TestamentaryLegacyElection
import GermanLegalLean.Statutes.BGB.TestamentaryLegacyContinuation
import GermanLegalLean.Statutes.BGB.EstateAdministrationConclusion

namespace GermanLegalLean.BGB.TestamentaryLegacyLiability

open InheritanceAcceptance (Observed)
open TestamentaryLegacyAllocation (Legacy ScopeKey)
open TestamentaryLegacyProceedsAndPerformance
open TestamentaryLegacyProcurement (observedThrough)
open MortgageEstablishmentAndScope (Money)
open Std.Internal (Rat mkRat)

abbrev refusalSource := "bgb.2187.1.1.refusal-to-the-extent-that-the-legacy-received-is-insufficient"
abbrev survivalSource := "bgb.2187.1.1.acceptance-does-not-remove-the-refusal-defense"
abbrev substitutionSource := "bgb.2187.2.1.replacement-bearer-liable-only-up-to-the-original-cap"
abbrev settlementSource := "bgb.2187.3.1.corresponding-section-1992-for-testamentary-overindebtedness"
abbrev testamentaryPaymentSource := "bgb.2187.3.1.corresponding-section-1992-value-payment-instead-of-surrender"
abbrev reductionSource := "bgb.2188.1.proportional-reduction-of-the-legatees-burdens"
abbrev prioritySource := "bgb.2189.1.testamentary-priority-of-a-legacy-or-charge-in-reduction"
private abbrev newBearerSource := "bgb.2161.2.immediate-beneficiary-of-bearers-loss-becomes-burdened"
private abbrev estateShortfallSource := "bgb.1992.1.shortfall-caused-by-testamentary-burdens"
private abbrev estateValueSource := "bgb.1992.2.payment-in-lieu-of-surrender"

private def premise (label : String) (evidence : Evidence) (refs : List String) : Guard :=
  .fact label evidence refs

private def missing (label : String) (refs : List String) : Guard := premise label .unknown refs
private def controversial (label : String) (refs : List String) : Guard := premise label .disputed refs

private def checked (label : String) (e : Evidence) (refs : List String) : Guard :=
  match e with
  | .yes => premise label .yes refs
  | .disputed => controversial label refs
  | _ => missing label refs

private def report (id subject outcome : String) (refs : List String) (g : Guard)
    (time : Option Tick := none) : Branch String :=
  ⟨id, refs.eraseDups, subject, outcome, g, if g.established then time else none⟩

namespace Refusal

structure Key where
  primary : ScopeKey
  legatee : String
  secondary : String
  kind : Performance.BurdenKind
  deriving BEq, Repr

structure Receipt where
  key : Key
  entry : String
  asset : String
  received : Observed := {}
  value : Money
  legallyFromThePrimaryLegacyAndValuedAtReview : Evidence := .unknown
  deriving Repr

structure Funds where
  key : Key
  testedAt : Tick
  currency : String
  receipts : List Receipt := []
  receiptsComplete : Evidence := .unknown
  availableForThisSecondaryDuty : Money
  allocationToThisDuty : Evidence := .unknown
  deriving Repr

def Funds.total (f : Funds) : Nat := (f.receipts.map (·.value.units)).sum

private def Receipt.applies (r : Receipt) (f : Funds) : Guard :=
  let refs := [refusalSource]
  if r.key != f.key || r.asset.isEmpty || r.entry.isEmpty then
    missing "Erlangtes und Eintrag sind auf genau das primäre Vermächtnis bezogen" refs
  else .all [observedThrough r.received "Dieser Teil des eigenen Vermächtnisses ist tatsächlich erlangt" f.testedAt refs,
    (match r.received.occurred, r.received.time with
     | .yes, some t => .check "Das erlangte Vermögen gehört in den Zeitraum seit dem Erbfall" (f.key.primary.fall ≤ t)
     | _, _ => missing "Tatsächlicher Empfang dieses Vermögenswerts ist datiert" refs),
    premise "Leistungsursprung und maßgeblicher Wert dieses Teils des eigenen Vermächtnisses sind bestimmt"
      r.legallyFromThePrimaryLegacyAndValuedAtReview refs,
    .check "Erhaltener Wert ist in derselben Rechnungseinheit beziffert" (r.value.currencyUnit == f.currency)]

def Funds.applies (f : Funds) (target : Key) (testedAt : Tick) (due : Money) : Guard :=
  let refs := [refusalSource]
  if f.key != target || f.testedAt != testedAt then missing "Werte und Deckungsumfang betreffen denselben Fallstand" refs
  else
    let receiptIds := f.receipts.map (·.entry)
    let evidence := Guard.all [checked "Sämtliche Erlangensvorgänge aus dem eigenen Vermächtnis sind geprüft" f.receiptsComplete refs,
      if receiptIds.eraseDups.length == receiptIds.length then .top else controversial "Doppelte Wertakten zum selben Erlangensvorgang" refs,
      .all (f.receipts.map (·.applies f)),
      checked "Rechtlich verfügbare Zuordnung dieser Masse zu genau dieser Beschwer ist vollständig geprüft" f.allocationToThisDuty refs]
    if evidence.established then .all [evidence,
      .check "Erlangt, für diese Beschwer verfügbar und geschuldet sind vergleichbar beziffert"
        (!f.currency.isEmpty && f.availableForThisSecondaryDuty.currencyUnit == f.currency && due.currencyUnit == f.currency),
      if f.availableForThisSecondaryDuty.units ≤ f.total then .top else
        controversial "Zu diesem Vermächtnis zugeordnete Deckung übersteigt den vollständig belegten Empfang" refs]
    else evidence

structure Facts where
  performance : Performance.Facts
  secondaryValue : Money
  secondaryValueLegallyFixed : Evidence := .unknown
  funds : Funds
  acceptance : Option TestamentaryLegacyElection.Facts := none

def Facts.key (f : Facts) : Key :=
  ⟨f.performance.primary.scope.key, f.performance.legatee, f.performance.secondary.chargeOrLegacy, f.performance.secondary.kind⟩

private def Facts.valuation (f : Facts) : Guard := .all [
  f.performance.performanceGateCleared f.key.kind,
  premise "Rechtlich zugeordneter Wert genau der geforderten nachgelagerten Leistung ist bestimmt"
    f.secondaryValueLegallyFixed [refusalSource],
  f.funds.applies f.key f.performance.primary.scope.asOf f.secondaryValue]

def Facts.payableWithinCap (f : Facts) : Nat := min f.secondaryValue.units f.funds.availableForThisSecondaryDuty.units

def Facts.refusable (f : Facts) : Nat := f.secondaryValue.units - f.payableWithinCap

theorem Facts.cap_and_shortfall_add_to_the_duty (f : Facts) :
    f.refusable + f.payableWithinCap = f.secondaryValue.units := by
  exact Nat.sub_add_cancel (Nat.min_le_left _ _)

def Facts.canRefuse (f : Facts) : Guard :=
  let rated := f.valuation
  if rated.established then .all [rated, .check "Der geprüfte Umfang der nachgelagerten Pflicht ist teilweise oder ganz ungedeckt"
    (0 < f.refusable)] else rated

def Facts.canRefuseAfterAcceptance (f : Facts) : Guard := .all [f.canRefuse,
  match f.acceptance with
  | some a => if a.grant.key.scope == f.key.primary && a.grant.original == f.key.legatee &&
      a.grant.legacy.scope.asOf == f.performance.primary.scope.asOf then a.accepted
    else missing "Annahme betrifft dasselbe Vermächtnis der beschwerten Person" [survivalSource]
  | none => missing "Rechtswirksam erklärte Annahme für denselben Bedachten ist festgestellt" [survivalSource]]

def Facts.rules (f : Facts) : List (Branch String) :=
  let subject := f.performance.primary.scope.subject ++ " · " ++ f.key.secondary
  let time := some f.performance.primary.scope.asOf
  [report "2187-insufficient-receipt-allows-proportionate-refusal" subject
     s!"Die beschwerte Person darf den ungedeckten Teil von {f.refusable} {f.secondaryValue.currencyUnit} verweigern."
     [refusalSource] f.canRefuse time,
   report "2187-refusal-remains-available-after-acceptance" subject
     "Die bestätigte Annahme des eigenen Vermächtnisses lässt diese Einrede unberührt."
     [survivalSource, refusalSource] f.canRefuseAfterAcceptance time]

structure Replacement where
  original : Legacy
  originalLegatee : String
  secondary : String
  acquiredBy : TestamentaryLegacyContinuation.BearerLoss.Facts
  originallyDue : Money
  potentiallyCoveredIfOriginalHadAcquired : Money
  counterfactualAmountsLegallyEstablished : Evidence := .unknown
  exactSecondaryDutyAndOriginalPosition : Evidence := .unknown

private def Replacement.sameOpening (r : Replacement) : Bool :=
  let old := r.original.scope.key
  let n := r.acquiredBy.original.s.key
  old.caseId == n.caseId && old.testator == n.testator && old.estate == n.estate && old.will == n.will && old.fall == n.fall

def Replacement.cap (r : Replacement) : Nat := min r.originallyDue.units r.potentiallyCoveredIfOriginalHadAcquired.units

def Replacement.limitApplies (r : Replacement) : Guard :=
  let refs := [substitutionSource, newBearerSource]
  let n := r.acquiredBy.original
  if !r.sameOpening || n.s.asOf != r.original.scope.asOf ||
      n.target.intendedBearer != r.originalLegatee || n.s.key.clause != r.secondary then
    missing "Neue Beschwer betrifft gerade den Wegfall der ursprünglich in diesem Umfang beschwerten Person" refs
  else .all [r.original.guard refs, r.acquiredBy.newBearer,
    checked "Geschuldeter Umfang und rechtlich verfügbare Deckung sind für den hypothetischen Erwerb durch die ursprüngliche Person bestimmt"
      r.counterfactualAmountsLegallyEstablished refs,
    .check "Hypothetische Deckung und Schuld verwenden dieselbe Rechnungseinheit"
      (!r.originallyDue.currencyUnit.isEmpty &&
        r.potentiallyCoveredIfOriginalHadAcquired.currencyUnit == r.originallyDue.currencyUnit),
    premise "Genau diese neue Verantwortung entspricht der ursprünglichen Beschwer im untersuchten Ausschnitt"
      r.exactSecondaryDutyAndOriginalPosition refs]

def Replacement.rule (r : Replacement) : Branch String :=
  report "2187-successor-liability-remains-within-original-cap" r.original.scope.subject
    s!"Die Haftung von {r.acquiredBy.candidate} reicht höchstens bis zur für die ursprüngliche Person errechneten Grenze von {r.cap} {r.originallyDue.currencyUnit}."
    [substitutionSource, newBearerSource] r.limitApplies (some r.original.scope.asOf)

structure SpecialSettlement where
  key : Key
  analogousFund : EstateInterimAdministration.Estate
  balance : EstateAdministrationConclusion.InsufficientEstate.TestamentaryBalance
  fundsAtBalance : Funds
  exactFundAndCorrespondence : Evidence := .unknown
  invocation : Observed := {}
  invocationForThisLiability : Evidence := .unknown
  tender : Option EstateLiabilities.Settlement.ValuePayment := none
  actualPaymentForThisFund : Evidence := .unknown
  deriving Repr

def SpecialSettlement.bookedBurden (s : SpecialSettlement) (f : Facts) : Guard :=
  let refs := [settlementSource, estateShortfallSource]
  match s.balance.accounts.entries.filter (·.liability == f.key.secondary) with
  | [entry] =>
    let expected : EstateLiabilities.HeirBurden := match f.key.kind with
      | .sublegacy => .legacy
      | .charge => .testamentaryCharge
    if entry.origin == .unsettled then
      missing "Derselbe Saldo ordnet diese Beschwer rechtlich als Vermächtnis oder Auflage ein" refs
    else .all [
      .check "Gerade diese Beschwer wurde im Saldo in ihrer einschlägigen Art berücksichtigt"
        (entry.origin == .heirAsSuch expected),
      if entry.value == f.secondaryValue.units then .top else
        controversial "Beträge derselben Beschwer in Forderungsakte und Saldorechnung weichen voneinander ab" refs]
  | [] => missing "Die geprüfte Einzelbeschwer ist in der Saldorechnung zugeordnet" refs
  | _ => controversial "Die geprüfte Einzelbeschwer ist mehrfach in der Saldorechnung erfasst" refs

def SpecialSettlement.entitled (s : SpecialSettlement) (f : Facts) : Guard :=
  let refs := [settlementSource, estateShortfallSource]
  let context := f.performance.primary.scope
  if s.key != f.key || s.analogousFund.id != f.key.primary.caseId || s.analogousFund.fallAt != f.key.primary.fall ||
      s.analogousFund.asOf != context.asOf then
    missing "Saldo gehört zu genau dem Vermögen dieses Vermächtnisses und demselben Fallstand" refs
  else .all [f.performance.secondaryScope f.key.kind,
    s.fundsAtBalance.applies f.key s.balance.measuredAt f.secondaryValue,
    checked "Masse und Verbindlichkeiten wurden für den Saldostichtag in derselben Rechnungseinheit rechtlich zugeordnet"
      s.exactFundAndCorrespondence refs,
    .check "Die in § 1992 entsprechend angesetzte Aktivsumme stimmt mit der erlangten Masse überein"
      (s.balance.assets == s.fundsAtBalance.total),
    s.bookedBurden f,
    s.balance.causal s.analogousFund]

def SpecialSettlement.paymentAvoidsSurrender (s : SpecialSettlement) (f : Facts) : Guard :=
  let refs := [testamentaryPaymentSource, estateValueSource]
  .all [s.entitled f, observedThrough s.invocation "Die besondere Berichtigung ist für diese Beschwer tatsächlich gewählt"
      f.performance.primary.scope.asOf refs,
    premise "Die Erklärung übt die besondere Berichtigung gerade für diese Beschwer aus" s.invocationForThisLiability refs,
    match s.tender with
    | some payment => .all [
        premise "Wertzahlung und Herausgabepflicht betreffen denselben bezeichneten Gegenstand dieser Masse"
          s.actualPaymentForThisFund refs,
        payment.qualified s.analogousFund,
        match s.invocation.occurred, payment.payment.occurred, s.invocation.time, payment.payment.time with
        | .yes, .yes, some exercised, some paid =>
          .all [
            if exercised == s.balance.measuredAt then .top else
              missing "Kausale Überschuldung und Deckung sind für den Zeitpunkt der konkreten Berichtigung geprüft" refs,
            if exercised == paid then missing "Zeitliche Zuordnung von Einrede und Zahlung bei derselben Zeitmarke" refs
            else .check "Zahlung folgt der konkret geltend gemachten Berichtigung" (exercised < paid)]
        | _, _, _, _ => missing "Zeitliche Abfolge der tatsächlichen Einrede und der konkreten Wertzahlung" refs]
    | none => missing "Eine tatsächlich entrichtete Wertzahlung für den bezeichneten Gegenstand ist nachgewiesen" refs]

def SpecialSettlement.rules (s : SpecialSettlement) (f : Facts) : List (Branch String) :=
  let subject := f.performance.primary.scope.subject
  [report "2187-corresponding-settlement-under-sections-1990-and-1991" subject
     "Die durch Vermächtnisse oder Auflagen verursachte Überschuldung erlaubt die entsprechende Berichtigung nach §§ 1990 und 1991."
     [settlementSource, estateShortfallSource] (s.entitled f) (some s.balance.measuredAt),
   report "2187-value-payment-averts-surrender-of-the-matched-object" subject
     "Die nachgewiesene Wertzahlung wendet die Herausgabe des bezeichneten noch vorhandenen Gegenstands ab."
     [testamentaryPaymentSource, estateValueSource] (s.paymentAvoidsSurrender f) (s.tender.bind (·.payment.time))]

end Refusal

namespace Reduction

inductive Cause where
  | estatesLiability | compulsoryShare | section2187 | section2188
  deriving BEq, Repr

structure Principal where
  original : Legacy
  legatee : String
  loweredBy : String
  reduction : String
  cause : Cause
  tookEffect : Observed := {}
  amountBefore : Money
  amountAfter : Money
  attributableToNamedLegalCause : Evidence := .unknown
  calculationLegallyEstablished : Evidence := .unknown

private def Cause.description : Cause → String
  | .estatesLiability => "Beschränkung der Haftung des Erben"
  | .compulsoryShare => "Pflichtteilsanspruch"
  | .section2187 => "Beschränkung nach § 2187"
  | .section2188 => "verhältnismäßige Kürzung nach § 2188"

def Principal.qualified (p : Principal) (refs : List String) : Guard :=
  let scopes := Guard.all [p.original.guard refs,
    .check "Bedachte Person, beschränkende Person und durchgeführte Kürzung sind bezeichnet"
      (!p.legatee.isEmpty && !p.loweredBy.isEmpty && p.loweredBy != p.legatee && !p.reduction.isEmpty),
    observedThrough p.tookEffect "Die Kürzung der eigenen Leistung ist tatsächlich wirksam geworden" p.original.scope.asOf refs,
    (match p.tookEffect.occurred, p.tookEffect.time with
     | .yes, some t => .check "Der Wirkungsbeginn der Kürzung liegt ab dem Erbfall" (p.original.scope.key.fall ≤ t)
     | _, _ => missing "Wirkungsbeginn der Kürzung dieser Leistung" refs),
    premise s!"Die Kürzung beruht gerade auf dem bezeichneten Grund ({p.cause.description})"
      p.attributableToNamedLegalCause refs,
    checked "Beide Werte des eigenen Vermächtnisses sind rechtlich festgestellt" p.calculationLegallyEstablished refs]
  if scopes.established then .all [scopes,
    .check "Kürzung und ursprünglicher Betrag sind in derselben Einheit bestimmt"
      (!p.amountBefore.currencyUnit.isEmpty && p.amountAfter.currencyUnit == p.amountBefore.currencyUnit),
    .check "Eine echte Kürzung einer positiven Ausgangsleistung ist belegt" (p.amountAfter.units < p.amountBefore.units)]
  else scopes

structure Facts where
  principal : Principal
  secondary : Performance.Facts
  originalSecondaryValue : Money
  valueLegallyEstablished : Evidence := .unknown
  contraryIntent : Evidence := .unknown

def Facts.allowed (f : Facts) : Guard :=
  let p := f.principal
  let s := f.secondary
  let refs := [reductionSource]
  if p.original.scope.key != s.primary.scope.key || p.original.scope.asOf != s.primary.scope.asOf || p.legatee != s.legatee then
    missing "Kürzung des Hauptvermächtnisses und nachgelagerte Beschwer gehören zu derselben Person und Zuwendung" refs
  else .all [s.secondaryScope s.secondary.kind, p.qualified refs,
    .check "Herleitung nach § 2188 betrifft einen seiner drei Kürzungsgründe" (p.cause != .section2188),
    .deny (premise "Eine andere Anordnung des Erblassers geht der Kürzung dieser Beschwer vor" f.contraryIntent refs),
    checked "Wert der konkret auferlegten Beschwer ist rechtlich beziffert" f.valueLegallyEstablished refs,
    .check "Beschwer und herabgesetztes Vermächtnis sind vergleichbar bewertet"
      (f.originalSecondaryValue.currencyUnit == p.amountBefore.currencyUnit && 0 < f.originalSecondaryValue.units)]

def Facts.remainingAmount (f : Facts) : Option Rat :=
  if f.allowed.established then
    some (mkRat (Int.ofNat (f.originalSecondaryValue.units * f.principal.amountAfter.units)) f.principal.amountBefore.units)
  else none

def Facts.rule (f : Facts) : Branch String :=
  let s := f.secondary
  let amount := f.remainingAmount.map toString |>.getD "offen"
  report "2188-proportional-rate-limits-the-specific-secondary-burden" (s.primary.scope.subject ++ " · " ++ s.secondary.chargeOrLegacy)
    s!"Die konkrete Beschwer kann verhältnismäßig auf {amount} {f.originalSecondaryValue.currencyUnit} gekürzt werden."
    [reductionSource] f.allowed f.principal.tookEffect.time

end Reduction

namespace Priority

open TestamentaryDesignations (Will)
open TestamentaryLegacyAllocation.Burden (RoleAt)

structure ReductionEvent where
  key : ScopeKey
  burdened : String
  id : String
  examinedAt : Tick
  cause : Reduction.Cause
  tookEffect : Observed := {}
  role : RoleAt
  reductionOfThisPersonsBurdensFromThisCause : Evidence := .unknown
  heirAlsoSucceededToOriginallyBurdenedLegateeUnderSection2161 : Evidence := .unknown
  deriving Repr

def ReductionEvent.qualified (r : ReductionEvent) (key : ScopeKey) (burdened : String) (asOf : Tick) : Guard :=
  let refs := [prioritySource]
  if r.key != key || r.burdened != burdened || r.examinedAt != asOf then
    missing "Kürzung betrifft die Beschwerungen derselben Person im selben Fallstand" refs
  else .all [
    .check "Person und Kürzungsvorgang sind bezeichnet" (!r.id.isEmpty && !r.burdened.isEmpty),
    observedThrough r.tookEffect "Die dem Beschwerten auferlegten Vermächtnisse oder Auflagen sind tatsächlich gekürzt" asOf refs,
    (match r.tookEffect.occurred, r.tookEffect.time with
     | .yes, some t =>
       if r.role.key != key || r.role.person != burdened || r.role.time != t then
         missing "Erben- oder Vermächtnisnehmerstellung derselben Person ist zum Kürzungsereignis geprüft" refs
       else .all [.check "Kürzung wirkt ab dem Erbfall" (key.fall ≤ t),
         checked "Rolle des Beschwerten zum Kürzungsereignis ist festgestellt" r.role.verified refs,
         match r.role.role with
         | .legatee => .top
         | .heir => match r.cause with
           | .estatesLiability | .compulsoryShare => .top
           | .section2187 =>
             premise "Die Haftungsgrenze betrifft den Erben in seiner Stellung als Nachfolger des ursprünglich beschwerten Vermächtnisnehmers nach § 2161"
               r.heirAlsoSucceededToOriginallyBurdenedLegateeUnderSection2161 [prioritySource,substitutionSource]
           | .section2188 => .check "Die unmittelbare verhältnismäßige Kürzung nach § 2188 setzt hier die Vermächtnisnehmerstellung voraus" false
         | .other => .check "Beschwerter ist in der erfassten Erben- oder Vermächtnisnehmerstellung" false
         | .unknown => missing "Rolle des Beschwerten ist bestimmt" refs
         | .disputed => controversial "Rolle des Beschwerten ist streitig" refs]
     | _, _ => missing "Zeitpunkt der tatsächlichen Kürzung" refs),
    premise s!"Der bezeichnete Grund ({r.cause.description}) hat zu genau dieser Kürzung der Beschwerungen geführt"
      r.reductionOfThisPersonsBurdensFromThisCause refs]

structure Instruction where
  key : ScopeKey
  actor : String
  directive : String
  reduction : String
  preferred : String
  other : String
  inspectedAt : Tick
  madeByDispositionOfDeathForThisTrigger : Evidence := .unknown
  bothBurdensApplyInThisExactSlice : Evidence := .unknown
  deriving Repr

structure Facts where
  will : Will
  key : ScopeKey
  testamentAndSetOfBurdensPreciselyIdentified : Evidence := .unknown
  burdened : String
  reduction : ReductionEvent
  orders : List Instruction

private def Facts.subject (f : Facts) : String := f.key.clause ++ " · " ++ f.key.benefit ++ " · " ++ f.key.extent

private def Facts.sameSlice (f : Facts) (p : Instruction) : Bool :=
  let k := f.key
  k.caseId == f.will.review.caseId && k.will == f.will.id && k.testator == f.will.testator &&
    p.key == k && p.actor == f.burdened && p.inspectedAt == f.will.review.asOf && p.reduction == f.reduction.id

def Facts.applies (f : Facts) (p : Instruction) : Guard :=
  let refs := [prioritySource]
  if !f.sameSlice p then
    missing "Vorrangakte, Kürzungsfall und konkret Beschwerter gehören zum selben Rechtsverhältnis" refs
  else .all [f.will.guard refs,
    .check "Nachlass und der konkret betroffene Umfang der Beschwerungen sind bezeichnet"
      (!f.key.estate.isEmpty && !f.key.clause.isEmpty && !f.key.benefit.isEmpty && !f.key.extent.isEmpty),
    checked "Die betroffenen Beschwerungen sind genau dieser wirksamen Verfügung zugeordnet"
      f.testamentAndSetOfBurdensPreciselyIdentified refs,
    f.reduction.qualified f.key f.burdened f.will.review.asOf,
    .check "Zwei verschiedene Beschwerungen und ihre konkrete Vorranganordnung sind bestimmt"
      (!p.directive.isEmpty && !p.preferred.isEmpty && !p.other.isEmpty && p.preferred != p.other && !p.actor.isEmpty),
    premise "Der Erblasser hat diesen Vorrang von Todes wegen gerade für den geprüften Kürzungsgrund angeordnet"
      p.madeByDispositionOfDeathForThisTrigger refs,
    premise "Beide Beschwerungen fallen in genau den bezeichneten von der Vorranganordnung erfassten Umfang"
      p.bothBurdensApplyInThisExactSlice refs]

def Facts.edges (f : Facts) : List (String × String) :=
  ((f.orders.filter (fun p => (f.applies p).established)).map fun p => (p.preferred, p.other)).eraseDups

/-- The witness budget is the number of named vertices. A simple directed cycle
    in the supplied graph does not repeat a vertex other than its endpoint. -/
def reaches (edges : List (String × String)) (target current : String) (steps : Nat) : Bool :=
  if target == current then true else
    match steps with
    | 0 => false
    | extra + 1 => edges.any fun (origin, destination) => origin == current && reaches edges target destination extra

inductive BoundedWalk (edges : List (String × String)) : String → String → Nat → Prop where
  | here (vertex : String) (budget : Nat) : BoundedWalk edges vertex vertex budget
  | onwards {start next finish : String} {budget : Nat} :
      (start, next) ∈ edges → BoundedWalk edges next finish budget →
      BoundedWalk edges start finish (budget + 1)

theorem reaches_iff_boundedWalk (edges : List (String × String)) (target current : String) (steps : Nat) :
    reaches edges target current steps = true ↔ BoundedWalk edges current target steps := by
  induction steps generalizing current with
  | zero =>
    constructor
    · intro yes
      have equal : target = current := by simpa [reaches] using yes
      subst current
      exact .here _ _
    · intro path
      cases path
      simp [reaches]
  | succ previous ih =>
    by_cases equal : target = current
    · subst current
      simp [reaches, BoundedWalk.here]
    · constructor
      · intro yes
        have anyEdge : edges.any (fun (origin, destination) =>
            origin == current && reaches edges target destination previous) = true := by
          simpa [reaches, equal] using yes
        obtain ⟨⟨origin, next⟩, member, together⟩ := List.any_eq_true.mp anyEdge
        simp only [Bool.and_eq_true, beq_iff_eq] at together
        obtain ⟨rfl, continued⟩ := together
        exact .onwards member ((ih _).mp continued)
      · intro path
        cases path with
        | here => exact False.elim (equal rfl)
        | onwards member tail =>
          simp only [reaches, beq_iff_eq, equal, if_false]
          exact List.any_eq_true.mpr ⟨(_, _), member, by simp [(ih _).mpr tail]⟩

def Facts.hasCycle (f : Facts) : Bool :=
  let edges := f.edges
  let vertices := (edges.flatMap fun (source, target) => [source, target]).eraseDups
  edges.any fun (start, next) => reaches edges start next vertices.length

def Facts.rules (f : Facts) : List (Branch String) :=
  let time := f.reduction.tookEffect.time
  (f.orders.map fun p => report ("2189-testamentary-priority-in-the-proved-reduction-case:" ++ p.directive) f.subject
    s!"Die Anordnung weist {p.preferred} Vorrang gegenüber {p.other} zu."
    [prioritySource] (f.applies p) time) ++
  (if f.hasCycle then [report "2189-contradictory-priority-cycle" f.subject
      "Die belegten Vorranganordnungen bilden einen Zyklus. Eine eindeutige Rangfolge ist damit offen."
      [prioritySource] (.check "Im begrenzten Graphen der belegten Anordnungen liegt ein Zyklus vor" f.hasCycle) time]
   else [])

end Priority

namespace Examples

open TestamentaryLegacyClaimsAndSubstitution.Examples (legacy)
open TestamentaryLegacyContinuation

private def mainGift (id : String) : Legacy := legacy id "Vermachte Sammlung S7"
private def secondary (l : Legacy) (kind : Performance.BurdenKind := .sublegacy) : Performance.Facts :=
  ⟨l, "Pia", ⟨l.scope.key, "Auftrag T9", "Pia", kind, l.scope.asOf, .yes⟩,
    .legallyReviewed ⟨l.scope.key,"Pia",l.scope.asOf,"Hauptleistung kann rechtlich verlangt werden",.yes⟩, none⟩
private def money (n : Nat) : Money := ⟨n,"Cent"⟩

private def liable (id : String) (amount : Nat := 80000) (received : Nat := 58000) : Refusal.Facts :=
  let l := mainGift id
  let s := secondary l
  let key : Refusal.Key := ⟨l.scope.key, s.legatee, s.secondary.chargeOrLegacy, s.secondary.kind⟩
  let receipt : Refusal.Receipt := ⟨key,"Empfang B5","Teilleistung aus der Sammlung",Observed.at 44,money received,.yes⟩
  ⟨s,money amount,.yes,⟨key,l.scope.asOf,"Cent",[receipt],.yes,money received,.yes⟩,none⟩

private def withAcceptance (f : Refusal.Facts) : Refusal.Facts :=
  let l := f.performance.primary
  let s := l.scope
  let grant : TestamentaryLegacyElection.ElectiveGift := ⟨l, f.key.legatee, .yes⟩
  let will := s.gift.will
  let roleLegacy := {l with scope := {s with gift := {s.gift with will := {will with review := {will.review with asOf := 42}}}}}
  let direction : TestamentaryLegacyAllocation.Burden.DirectionCheck :=
    ⟨s.key, "Kein abweichend bestimmter Beschwerter für die Annahmeerklärung", .yes⟩
  let bearer : TestamentaryLegacyAllocation.Burden.Facts :=
    ⟨roleLegacy, "Jan", ⟨s.key, "Jan", .heir, 42, .yes⟩, .noOtherInstruction direction⟩
  let d : TestamentaryLegacyElection.Declaration := {
    key := grant.key, id := "Annahme der Sammlung A6", actor := f.key.legatee, to := "Jan",
    choice := .acceptance, extent := .whole, authority := .original .yes, uttered := Observed.at 41,
    received := Observed.at 42, legalReceiptOfThisDeclaration := .yes, condition := .no, term := .no,
    otherLegallyRelevantRequirements := .yes, bearerAtReceipt := some bearer }
  { f with acceptance := some ⟨grant, d, none, none, none⟩ }

private def replacementFacts (f : Refusal.Facts) (who : String := "Emre") : Refusal.Replacement :=
  let l := f.performance.primary
  let s := l.scope
  let subGift := { s.gift with clause := f.key.secondary }
  let related : Legacy := { l with scope := { s with gift := subGift, benefit := "Leistung aus der Nebenbeschwer" } }
  let lost : BearerLoss.LossKey := ⟨related.scope.key, f.key.legatee, "Einsetzung Pia", "Wegfall W9", 36⟩
  let original : BearerLoss.NominalBurden := ⟨related, lost, .legatee, .yes, Observed.at 36, .failedToAcquire .yes⟩
  let direct : BearerLoss.DirectGain := ⟨lost,who,"Stellung A4",.legatee,Observed.at 38,some 38,.yes,.yes,.yes⟩
  ⟨l,f.key.legatee,f.key.secondary,⟨original,.noneAfterCompleteReview lost .yes,who,.verified direct⟩,
    f.secondaryValue,f.funds.availableForThisSecondaryDuty,.yes,.yes⟩

private def settlement (f : Refusal.Facts) (unrelated : Nat := 10000) : Refusal.SpecialSettlement :=
  let l := f.performance.primary
  let c : EstateInterimAdministration.Estate := ⟨l.scope.key.caseId,"",l.scope.key.testator,
    "Entsprechend abgegrenzte Masse der Sammlung",l.scope.key.fall,l.scope.asOf,.yes,.yes⟩
  let review := { f.funds with testedAt := 49 }
  let burdenType : EstateLiabilities.HeirBurden := match f.key.kind with
    | .sublegacy => .legacy
    | .charge => .testamentaryCharge
  let balance : EstateAdministrationConclusion.InsufficientEstate.TestamentaryBalance :=
    ⟨49, review.total, ⟨[⟨"Übrige Schuld G7",.decedent,unrelated⟩,
      ⟨f.key.secondary,.heirAsSuch burdenType,f.secondaryValue.units⟩],.yes⟩,.yes⟩
  let payment : EstateLiabilities.Settlement.ValuePayment :=
    ⟨"Teilgerät C1",.yes,7000,.yes,Observed.at 51,7000,.yes⟩
  ⟨f.key,c,balance,review,.yes,Observed.at 49,.yes,some payment,.yes⟩

private def principal (l : Legacy) (cause : Reduction.Cause) : Reduction.Principal :=
  ⟨l,"Pia","Jan","Kürzung K8",cause,Observed.at 46,money 160000,money 100000,.yes,.yes⟩

private def reduction (id : String) (cause : Reduction.Cause := .compulsoryShare) : Reduction.Facts :=
  let l := mainGift id
  ⟨principal l cause,secondary l,money 48000,.yes,.no⟩

private def priority (id : String) (pairs : List (String × String))
    (role : TestamentaryLegacyAllocation.Burden.Role := .heir)
    (cause : Reduction.Cause := .estatesLiability) : Priority.Facts :=
  let l := mainGift id
  let key := l.scope.key
  let time := l.scope.asOf
  let burdened := if role == .legatee then "Pia" else "Jan"
  let trigger : Priority.ReductionEvent :=
    ⟨key,burdened,"Kürzung K8",time,cause,Observed.at 46,⟨key,burdened,role,46,.yes⟩,.yes,.unknown⟩
  ⟨l.scope.gift.will,key,.yes,burdened,trigger,
    pairs.map fun (a,b) => ⟨key,burdened,a ++ " vor " ++ b,trigger.id,a,b,time,.yes,.yes⟩⟩

private def openGuard (g : Guard) : Prop := g.established = false ∧ g.established false = false
private instance (g : Guard) : Decidable (openGuard g) :=
  inferInstanceAs (Decidable (g.established = false ∧ g.established false = false))

set_option maxHeartbeats 8500000
set_option maxRecDepth 8192

theorem the_cap_uses_verified_receipts_and_refuses_only_the_shortfall :
    let f := liable "1"
    let positive := liable "2" 80000 105000
    let unchecked := { f with funds := { f.funds with receiptsComplete := .unknown } }
    let noReceipt := { f with funds := { f.funds with receipts := [], availableForThisSecondaryDuty := money 0 } }
    let replacement := replacementFacts f
    f.canRefuse.established = true ∧ f.refusable = 22000 ∧ f.payableWithinCap = 58000 ∧
    positive.canRefuse.established false = true ∧ openGuard unchecked.canRefuse ∧
    noReceipt.canRefuse.established = true ∧ noReceipt.refusable = 80000 ∧
    replacement.limitApplies.established = true ∧ replacement.cap = 58000 ∧
    (withAcceptance f).canRefuseAfterAcceptance.established = true := by decide

theorem settlement_requires_a_causal_shortfall_and_the_actually_matching_value_payment :
    let f := liable "3"
    let s := settlement f
    let unrelated := settlement f 61000
    let partialPay := { s with tender := s.tender.map fun (v : EstateLiabilities.Settlement.ValuePayment) =>
      { v with paidAmountForAsset := 6999 } }
    let lateFunds := { s with fundsAtBalance := { s.fundsAtBalance with
      receipts := s.fundsAtBalance.receipts.map fun (r : Refusal.Receipt) => { r with received := Observed.at 50 } } }
    let earlyInvocation := { s with invocation := Observed.at 48 }
    let foreignDuty := { s with balance := { s.balance with accounts := { s.balance.accounts with
      entries := [⟨"Übrige Schuld G7",.decedent,10000⟩,⟨"Fremde Beschwerung J8",.heirAsSuch .legacy,80000⟩] } } }
    (s.entitled f).established = true ∧ (s.paymentAvoidsSurrender f).established = true ∧
    (unrelated.entitled f).established false = true ∧ (partialPay.paymentAvoidsSurrender f).established false = true ∧
    (lateFunds.entitled f).established false = true ∧ openGuard (earlyInvocation.paymentAvoidsSurrender f) ∧
    openGuard (foreignDuty.entitled f) := by decide

theorem proportional_calculation_uses_the_two_primary_values_and_respects_contrary_intent :
    let f := reduction "4"
    let other := { f with contraryIntent := .yes }
    let unclear := { f with contraryIntent := .unknown }
    let wrongCause := reduction "5" .section2188
    f.remainingAmount = some (mkRat 30000 1) ∧ other.allowed.established false = true ∧
    openGuard unclear.allowed ∧ wrongCause.allowed.established false = true ∧
    (reduction "8" .estatesLiability).allowed.established = true ∧
    (reduction "9" .section2187).allowed.established = true := by decide

theorem priority_is_triggered_by_the_proved_reduction_and_cycles_remain_visible :
    let ordinary := priority "6" [("Beschwer A", "Beschwer B"), ("Beschwer B", "Beschwer C")]
    let circular := priority "7" [("Beschwer A", "Beschwer B"), ("Beschwer B", "Beschwer C"), ("Beschwer C", "Beschwer A")] .legatee .section2188
    let untriggered := { ordinary with reduction := { ordinary.reduction with tookEffect := .absent } }
    let wrongPeriod := { ordinary with reduction := { ordinary.reduction with role := { ordinary.reduction.role with time := 47 } } }
    ordinary.edges.length = 2 ∧ ordinary.hasCycle = false ∧ circular.edges.length = 3 ∧ circular.hasCycle = true ∧
    untriggered.edges.length = 0 ∧ wrongPeriod.edges.length = 0 := by decide

theorem the_immediate_legatee_reduction_ground_requires_the_matching_legal_role :
    let asHeir := priority "8" [("A","B")] .heir .section2188
    let asLegatee := priority "9" [("A","B")] .legatee .section2188
    let merelyHeir := priority "10" [("A","B")] .heir .section2187
    let heirAsProvedSuccessor := {merelyHeir with reduction := {merelyHeir.reduction with
      heirAlsoSucceededToOriginallyBurdenedLegateeUnderSection2161 := .yes}}
    let original := priority "11" [("A","B")] .legatee .section2187
    asHeir.edges = [] ∧ asLegatee.edges = [("A","B")] ∧ merelyHeir.edges = [] ∧
    heirAsProvedSuccessor.edges = [("A","B")] ∧ original.edges = [("A","B")] := by decide

private def demo (l : Legacy) (findings : List (Branch String)) (description : String) : PackageCase :=
  ⟨l.scope.key.caseId,description,findings,some l.scope.asOf,[],[]⟩

def cases : List PackageCase := [
  (let f := liable "V2187-teilweise-deckung-nach-empfang"
   demo f.performance.primary f.rules "Von 80000 Cent Nebenbeschwer sind 58000 Cent aus dem erhaltenen Vermächtnis verfügbar. Der ungedeckte Teil ist 22000 Cent."),
  (let f := withAcceptance (liable "V2187-begrenzte-deckung-nach-annahme")
   demo f.performance.primary f.rules "Die Annahme ist wirksam erklärt worden. Die teilweise Einrede folgt trotzdem aus dem konkret festgestellten Fehlbetrag."),
  (let f := liable "V2187-volle-deckung" 80000 105000
   demo f.performance.primary f.rules "Der aus dem Vermächtnis verfügbare Wert deckt die Nebenbeschwer vollständig."),
  (let f := liable "V2187-empfangsakte-offen"
   let x := { f with funds := { f.funds with receiptsComplete := .unknown } }
   demo f.performance.primary x.rules "Die Empfangsakte ist unvollständig. Der Deckungsumfang bleibt offen."),
  (let f := liable "V2187-neuer-beschwerter-nach-wegfall"
   let r := replacementFacts f
   demo f.performance.primary [r.rule] "Emre wird nach dem Ausfall der ursprünglich Beschwerten selbst Beschwerter. Die Deckung im hypothetischen Erwerbsfall der ursprünglich Beschwerten ist rechtlich beziffert."),
  (let f := liable "V2187-entsprechende-berichtigung-und-wertzahlung"
   demo f.performance.primary ((settlement f).rules f) "Die erhaltene Masse deckt bei t=49 die übrigen Schulden. Die Vermächtnislast führt zur Überschuldung. Für ein konkretes Gerät ist nach ausgeübter Einrede der festgestellte Wert bei t=51 entrichtet."),
  (let f := liable "V2187-ueberschuldung-bereits-ohne-beschwer"
   demo f.performance.primary ((settlement f 61000).rules f) "Bereits die übrigen Schulden übersteigen die Masse. Das Vermächtnis verursacht die Überschuldung nicht allein."),
  (let f := liable "V2187-saldo-zum-ausuebungszeitpunkt-fehlt"
   let s := { settlement f with invocation := Observed.at 48 }
   demo f.performance.primary (s.rules f) "Für t=49 ist der Saldo festgestellt. Ob die wertbezogene Abwendung auch beim schon bei t=48 ausgeübten Berichtigungsrecht greift, bleibt offen."),
  (let f := reduction "V2188-pflichtteil-fuehrt-zu-verhaeltnismaessiger-kuerzung"
   demo f.principal.original [f.rule] "Die Hauptleistung wird wegen des Pflichtteils von 160000 auf 100000 Cent gekürzt. Aus 48000 Cent Nebenbeschwer werden entsprechend 30000 Cent."),
  (let f := reduction "V2188-erblasser-hat-andere-anordnung" .estatesLiability
   let x := { f with contraryIntent := .yes }
   demo f.principal.original [x.rule] "Der Erblasser regelt die Nebenbeschwer für diesen Kürzungsfall abweichend."),
  (let f := reduction "V2188-wille-zur-kuerzung-offen" .section2187
   let x := { f with contraryIntent := .unknown }
   demo f.principal.original [x.rule] "Die Kürzung des eigenen Vermächtnisses ist festgestellt. Die Auslegung zur Nebenbeschwer bleibt offen."),
  (let f := priority "V2189-testamentarischer-vorrang-nach-kuerzung" [("Vermächtnis A", "Auflage B")]
   ⟨f.key.caseId,"Für die nachgewiesene Kürzung der Beschwerungen des Erben hat der Erblasser dem Vermächtnis A Vorrang vor der Auflage B gegeben.",
    f.rules,some f.will.review.asOf,[],[]⟩),
  (let f := priority "V2189-zyklus-aus-drei-vorranganordnungen" [("A", "B"),("B","C"),("C","A")] .legatee .section2188
   ⟨f.key.caseId,"Drei in demselben Kürzungsfall eines Vermächtnisnehmers gestützte Vorranganordnungen bilden einen Zyklus.",
    f.rules,some f.will.review.asOf,[],[]⟩),
  (let f := priority "V2189-ordnung-ohne-aktuelle-kuerzung" [("Vermächtnis A", "Auflage B")]
   let x := { f with reduction := { f.reduction with tookEffect := .absent } }
   ⟨f.key.caseId,"Die vorausschauende Anordnung ist bezeichnet. Ein für ihre Anwendung erforderlicher Kürzungsfall ist noch nicht eingetreten.",
    x.rules,some f.will.review.asOf,[],[]⟩),
  (let f := priority "V2189-erbenstellung-traegt-keine-unmittelbare-kuerzung-nach-2188"
      [("Vermächtnis A","Auflage B")] .heir .section2188
   ⟨f.key.caseId,"Die Kürzung ist der Erbenstellung zugeordnet. Der angeführte unmittelbare Kürzungsgrund nach § 2188 setzt eine Vermächtnisnehmerstellung voraus.",
    f.rules,some f.will.review.asOf,[],[]⟩)
]

end Examples

def package : Package := ⟨"testamentary-legacy-liability",
  "Haftungsumfang, verhältnismäßige Kürzung und testamentarischer Vorrang (§§ 2187–2189 BGB)", Examples.cases⟩

end GermanLegalLean.BGB.TestamentaryLegacyLiability
