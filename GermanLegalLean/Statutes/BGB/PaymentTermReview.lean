import GermanLegalLean.Statutes.BGB.Deadlines
import GermanLegalLean.Statutes.BGB.PerformanceBreach

namespace GermanLegalLean.BGB.PaymentTermReview

open Std.Time
open PerformanceBreach (Record)

abbrev privateSource := "bgb.271a.1.1.private-sixty-day-conditions"
abbrev invoiceSource := "bgb.271a.1.2.later-invoice-access"
abbrev presumptionSource := "bgb.271a.1.3.rebuttable-counterperformance-date"
abbrev nominationSource := "bgb.271a.1.3.creditor-names-later-date"
abbrev publicThirtySource := "bgb.271a.2.1.1.public-thirty-day-conditions"
abbrev publicSixtySource := "bgb.271a.2.1.2.public-absolute-sixty-day-cap"
abbrev publicInvoiceSource := "bgb.271a.2.2.corresponding-invoice-rules"
abbrev reviewSource := "bgb.271a.3.1.review-or-acceptance-limit"
abbrev remainderSource := "bgb.271a.4.1.rest-of-contract-remains"
abbrev instalmentSource := "bgb.271a.5.1.1.instalments-and-advances-excluded"
abbrev consumerSource := "bgb.271a.5.1.2.consumer-debtor-excluded"
abbrev otherLawSource := "bgb.271a.6.1.other-restrictions-unaffected"

private def premise (label : String) (value : Evidence) (source : String) : Guard := .fact label value [source]
private def finding (id : String) (sources : List String) (subject outcome : String) (guard : Guard) : Branch String :=
  ⟨id, sources, subject, outcome, guard, none⟩

structure Key where
  transaction : String
  claim : String
  debtor : String
  creditor : String
  deriving BEq, Repr

def Key.named (k : Key) : Guard := .check "Schuldverhältnis, Entgeltforderung und beide Parteien sind konkret bezeichnet"
  (!k.transaction.isEmpty && !k.claim.isEmpty && !k.debtor.isEmpty && !k.creditor.isEmpty && k.debtor != k.creditor)

/-- `withinDay` is a legally determined order on facts dated to the same calendar day. -/
structure Moment where
  day : Deadlines.Date
  withinDay : Option Nat := none
  deriving Repr

def Moment.through (m : Moment) (through : Deadlines.Date) : Bool := (compare m.day through).isLE

def Moment.order (a b : Moment) : Option Ordering := match compare a.day b.day with
  | .lt => some .lt | .gt => some .gt
  | .eq => match a.withinDay, b.withinDay with
    | some first, some second => some (compare first second)
    | _, _ => none

inductive CounterKind where
  | goodsReceived | serviceReceived | workReadyMadeAvailable | bareAcceptance
  | dispatchOnly | unknown | disputed
  deriving Repr

def CounterKind.qualifies : CounterKind → Evidence
  | .goodsReceived | .serviceReceived | .workReadyMadeAvailable => .yes
  | .bareAcceptance | .dispatchOnly => .no | .unknown => .unknown | .disputed => .disputed

structure CounterReceipt where
  key : Key
  object : String
  atTime : Moment
  kind : CounterKind
  legallyReceived : Evidence := .unknown
  deriving Repr

def CounterReceipt.bound (r : CounterReceipt) (key : Key) (asOf : Deadlines.Date) (source : String) : Guard := .all [
  .check "Empfangsbeleg betrifft Gegenleistung für dieselbe Entgeltforderung und denselben Empfänger"
    (!r.object.isEmpty && r.key == key),
  .check s!"Empfang {Deadlines.dateText r.atTime.day} bis zum Belegstand" (r.atTime.through asOf),
  premise s!"Bezeichneter Vorgang {repr r.kind} ist eine einschlägige Empfangsart" r.kind.qualifies source,
  premise "Rechtlich einschlägiger Empfang der Gegenleistung beim Schuldner festgestellt" r.legallyReceived source]

inductive BillKind where
  | invoice | equivalentStatement | other | unknown | disputed
  deriving Repr

def BillKind.qualifies : BillKind → Evidence
  | .invoice | .equivalentStatement => .yes | .other => .no | .unknown => .unknown | .disputed => .disputed

structure BillAccess where
  key : Key
  document : String
  recipient : String
  received : Moment
  legallyProved : Evidence := .unknown
  deriving Repr

def BillAccess.bound (a : BillAccess) (key : Key) (bill : String) (asOf : Deadlines.Date) (source : String) : Guard := .all [
  .check "Zugangsbeleg betrifft dasselbe Dokument derselben Forderung beim konkreten Schuldner"
    (!a.document.isEmpty && a.key == key && a.document == bill && a.recipient == key.debtor),
  .check s!"Rechtlich belegter Zugang {Deadlines.dateText a.received.day} liegt bis zur Bewertung" (a.received.through asOf),
  premise "Bezeichnete Rechnung oder Aufstellung ging in rechtlich maßgeblicher Weise erstmals zu"
    a.legallyProved source]

structure Nomination where
  key : Key
  document : String
  madeBy : String
  statedOn : Deadlines.Date
  statedAccess : Moment
  legallyQualifies : Evidence := .unknown
  deriving Repr

def Nomination.bound (n : Nomination) (key : Key) (bill : String) (receipt : Moment) (asOf : Deadlines.Date) : Guard := .all [
  .check "Benennung stammt vom konkreten Gläubiger und betrifft genau diese Rechnung"
    (n.key == key && n.madeBy == key.creditor && n.document == bill && !bill.isEmpty),
  .check "Benennung und benannte Zeit liegen bis zum Belegstand"
    ((compare n.statedOn asOf).isLE && n.statedAccess.through asOf),
  premise "Benennung ist rechtlich als spätere Zugangsangabe dieses Gläubigers beachtlich"
    n.legallyQualifies nominationSource,
  match n.statedAccess.order receipt with
  | none => premise "Mögliche spätere Stellung des benannten Zugangs am Empfangstag" .unknown nominationSource
  | some order => .check "Benannter Zeitpunkt folgt auf den Empfang der Gegenleistung" (order == .gt)]

structure Billing where
  key : Key
  document : String
  kind : BillKind
  issued : Evidence := .unknown
  explicitlyNoRelevantAccess : Evidence := .unknown
  verifiedAccess : Option BillAccess := none
  counterproof : Option BillAccess := none
  legallyApplicablePresumption : Evidence := .unknown
  nomination : Record Nomination := {}
  deriving Repr

def Billing.binding (b : Billing) (key : Key) : Guard :=
  .check "Rechnungslage ist der beurteilten Entgeltforderung zugeordnet" (b.key == key)

def Billing.active (b : Billing) (key : Key) : Guard := .all [
  b.binding key, .check "Rechnung oder Zahlungsaufstellung ist konkret bezeichnet" !b.document.isEmpty,
  premise "Bezeichnetes Dokument wurde ausgestellt" b.issued invoiceSource,
  premise "Es handelt sich um eine Rechnung oder gleichwertige Zahlungsaufstellung" b.kind.qualifies invoiceSource]

def Billing.absence (b : Billing) (key : Key) : Guard := .all [b.binding key,
  .any [.deny (premise "Eine Rechnung oder gleichwertige Zahlungsaufstellung wurde erstellt" b.issued invoiceSource),
    premise "Für die Bewertung ist ausdrücklich festgestellt, dass es keinen einschlägigen Rechnungszugang gab"
      b.explicitlyNoRelevantAccess invoiceSource]]

def Billing.proofs (b : Billing) (key : Key) (through : Deadlines.Date) : List (Moment × Guard) :=
  ([(b.verifiedAccess, invoiceSource), (b.counterproof, presumptionSource)]).filterMap fun (entry, source) =>
    entry.map (fun proof => (proof.received, proof.bound key b.document through source))

inductive PayerRole where
  | consumer | nonconsumer | unknown | disputed
  deriving Repr

def PayerRole.consumerStatus : PayerRole → Evidence
  | .consumer => .yes | .nonconsumer => .no | .unknown => .unknown | .disputed => .disputed

/-- The classifier is a legal finding under the archived § 99 GWB, including
    any reliance on the indirect qualification in number 2. -/
inductive GwbClass where
  | territorialAuthorityOrSpecialAssets | qualifyingLegalPerson | associationOfQualifiedEntities
  | number4Only | outside | unknown | disputed
  deriving Repr

def GwbClass.covers : GwbClass → Evidence
  | .territorialAuthorityOrSpecialAssets | .qualifyingLegalPerson | .associationOfQualifiedEntities => .yes
  | .number4Only | .outside => .no | .unknown => .unknown | .disputed => .disputed

structure PublicReview where
  key : Key
  subject : String
  classification : GwbClass
  verifiedForThisDebtor : Evidence := .unknown
  deriving Repr

def PublicReview.applies (r : PublicReview) (k : Key) : Guard :=
  if r.key != k || r.subject != k.debtor then
    premise "Rechtlich zugeordnete § 99 GWB-Prüfung dieses Schuldners" .unknown publicThirtySource
  else if r.verifiedForThisDebtor == .yes then
    premise s!"§ 99 GWB Nr. 1 bis 3 ist nach bezeugter Kategorie {repr r.classification} einschlägig"
      r.classification.covers publicThirtySource
  else premise "§ 99-Einordnung des konkreten Schuldners ist rechtlich bestätigt"
    (if r.verifiedForThisDebtor == .disputed then .disputed else .unknown) publicThirtySource

inductive Schedule where
  | total | progressPayment | otherInstalment | singleDeferral | unknown | disputed
  deriving Repr

def Schedule.qualifyingPart : Schedule → Evidence
  | .progressPayment | .otherInstalment => .yes
  | .total | .singleDeferral => .no | .unknown => .unknown | .disputed => .disputed

inductive TermKind where
  | payment | verification | acceptance | other | unknown | disputed
  deriving BEq, Repr

def TermKind.test (kind : TermKind) (accept : TermKind → Bool) : Evidence :=
  match kind with
  | .unknown => .unknown | .disputed => .disputed
  | _ => if accept kind then .yes else .no

def TermKind.reviewKind (kind : TermKind) : Evidence := kind.test (fun k => k == .verification || k == .acceptance)

/-- The final day is legally qualified as the relevant endpoint of the particular
    agreed term. A separately attested contractual reference can be calculated. -/
inductive Endpoint where
  | calendar (endDay : Deadlines.Date)
  | daysFrom (agreedReference : Deadlines.Date) (timeBasis : Deadlines.StartBasis) (days : Nat)
  | unknown | disputed
  deriving Repr

def Endpoint.day? : Endpoint → Option Deadlines.Date
  | .calendar date => some date
  | .daysFrom start basis count =>
    match Deadlines.periodEnd start basis (.days count) with
    | .ok result => some result.lastDay
    | .error _ => none
  | _ => none

structure Term where
  id : String
  kind : TermKind
  negotiated : Evidence := .unknown
  expresslyAgreed : Evidence := .unknown
  grosslyUnfairToCreditor : Evidence := .unknown
  objectivelyJustifiedByThisDebt : Evidence := .unknown
  paymentOnlyAfterReview : Evidence := .unknown
  schedule : Schedule := .unknown
  endpoint : Endpoint := .unknown
  endpointLegallyFitsClause : Evidence := .unknown
  deriving Repr

structure OtherReview where
  key : Key
  clause : String
  legalGround : String
  legalRestrictionApplies : Evidence := .unknown
  satisfied : Evidence := .unknown
  deriving Repr

structure TransitionFacts where
  key : Key
  obligationArose : Option Deadlines.Date := none
  legallyDeterminedStart : Evidence := .unknown
  continuingObligation : Evidence := .unknown
  counterperformanceFurnished : Option Deadlines.Date := none
  legallyDeterminedPerformance : Evidence := .unknown
  deriving Repr

private def datedAfter (time : Option Deadlines.Date) (proof : Evidence) (limit asOf : Deadlines.Date)
    (label source : String) : Guard :=
  let dateProof := premise label proof source
  if dateProof.established then .all [dateProof, match time with
  | none => premise (label ++ " samt Kalendertag") .unknown source
  | some day => .all [.check (s!"{Deadlines.dateText day} bis zum Belegstand") (compare day asOf |>.isLE),
      .check (s!"{Deadlines.dateText day} liegt nach dem Übergangstag {Deadlines.dateText limit}")
        (compare limit day == .lt)]]
  else .any [dateProof, premise "Maßgebliches Übergangsdatum steht nicht fest" .unknown source]

def TransitionFacts.applicable (t : TransitionFacts) (key : Key) (asOf : Deadlines.Date) (source : String) : Guard :=
  if t.key != key then premise "Art. 229 § 34 EGBGB ist für dasselbe Schuldverhältnis zu prüfen" .unknown source
  else
    let newDebt := datedAfter t.obligationArose t.legallyDeterminedStart
      (PlainDate.ofYearMonthDayClip 2014 7 28) asOf "Belegtes Entstehungsdatum des Schuldverhältnisses" source
    .any [newDebt, .all [premise "Es handelt sich um ein Dauerschuldverhältnis" t.continuingObligation source,
      datedAfter t.counterperformanceFurnished t.legallyDeterminedPerformance
        (PlainDate.ofYearMonthDayClip 2016 6 30) asOf "Belegtes Datum der erbrachten Gegenleistung" source]]

structure Facts where
  key : Key
  term : Term
  asOf : Deadlines.Date
  textApplicable : Evidence := .unknown
  transition : Option TransitionFacts := none
  remuneration : Evidence := .unknown
  payer : PayerRole := .unknown
  publicReview : Option PublicReview := none
  counter : Record CounterReceipt := {}
  billing : Billing
  remainderOtherwiseEffective : Evidence := .unknown
  otherReview : List OtherReview := []
  deriving Repr

def Facts.base (f : Facts) (source : String) : Guard := .all [
  f.key.named, .check "Geprüfte Vertragsabrede über die Entgeltforderung ist bezeichnet" !f.term.id.isEmpty,
  premise "Die ausgewertete BGB-Fassung ist für diesen Fall zeitlich einschlägig" f.textApplicable source,
  match f.transition with | none => .top | some t => t.applicable f.key f.asOf source,
  premise "Konkret bezeichnete Forderung ist eine Entgeltforderung" f.remuneration source,
  premise "Bezeichnete Frist oder verschiebende Klausel wurde für diese Forderung vereinbart" f.term.negotiated source,
  premise "Vereinbarung betrifft Zahlung, Überprüfung oder Abnahme"
    (f.term.kind.test (· != .other)) source]

def Facts.publicPayer (f : Facts) : Guard := match f.publicReview with
  | none => premise "Rechtliche Einordnung des Schuldners nach § 99 GWB Nr. 1 bis 3" .unknown publicThirtySource
  | some r => r.applies f.key

def Facts.partPayment (f : Facts) : Guard := premise "Die konkret geprüfte Abrede ist als Abschlagszahlung oder sonstige Ratenzahlung eingeordnet"
  f.term.schedule.qualifyingPart instalmentSource

def Facts.consumer (f : Facts) : Guard := premise "Schuldner ist Verbraucher in Bezug auf die konkret geprüfte Entgeltforderung"
  f.payer.consumerStatus consumerSource

def Facts.debtorRolesCompatible (f : Facts) : Guard :=
  if f.consumer.established && f.publicPayer.established then
    premise "Schuldner ist als Verbraucher und zugleich als im selben Vertrag handelnder § 99-Auftraggeber ausgewiesen"
      .disputed consumerSource
  else .top

def Facts.inScope (f : Facts) (source : String) : Guard :=
  .all [f.base source, f.debtorRolesCompatible, .deny f.partPayment, .deny f.consumer]

def Facts.counterGuard (f : Facts) (source : String) : Guard :=
  f.counter.guard "Qualifizierter Empfang der Gegenleistung zu dieser Entgeltforderung" [source]
    (fun r => r.bound f.key f.asOf source)

inductive AnchorRoute where
  | counterperformance | laterInvoice | invoiceNoLater | sameCalendarDay
  | presumedCoincidence | creditorNomination | unknown | disputed
  deriving BEq, Repr

structure Anchor where
  route : AnchorRoute
  day : Option Deadlines.Date
  guard : Guard
  deriving Repr

private def Anchor.missing (guard : Guard) : Anchor := ⟨.unknown, none,
  .any [guard, premise "Rechtlich einschlägiger Fristbeginn steht bisher nicht fest" .unknown privateSource]⟩

private def Anchor.disagreement (label : String) : Anchor :=
  ⟨.disputed, none, premise label .disputed presumptionSource⟩

def Facts.receiptAnchor (f : Facts) (source : String) : Anchor :=
  let guard := f.counterGuard source
  match f.counter.selected with
  | some receipt => if guard.established then ⟨.counterperformance, some receipt.atTime.day, guard⟩ else Anchor.missing guard
  | none => Anchor.missing guard

private def provenDay (receipt access : Moment) : AnchorRoute × Deadlines.Date :=
  match access.order receipt with
  | some .gt => (.laterInvoice, access.day)
  | some .eq | some .lt => (.invoiceNoLater, receipt.day)
  | none => (.sameCalendarDay, receipt.day)

private def Facts.unprovedInvoiceAnchor (f : Facts) (receipt : CounterReceipt) (base : Guard) : Anchor :=
  let b := f.billing
  let applicable := Guard.all [base, b.active f.key,
    premise "Für das bezeugte Dokument ist mangels angenommenen Gegenbeweises die gesetzliche Vermutung anwendbar"
      b.legallyApplicablePresumption presumptionSource]
  let nominated := b.nomination.guard "Spätere rechtlich beachtliche Gläubigerbenennung" [nominationSource]
    (fun item => item.bound f.key b.document receipt.atTime f.asOf)
  if (Guard.all [applicable, nominated]).established then
    ⟨.creditorNomination, b.nomination.selected.map (·.statedAccess.day), .all [applicable, nominated]⟩
  else
    let coincidence := Guard.all [applicable, .deny nominated]
    if coincidence.established then ⟨.presumedCoincidence, some receipt.atTime.day, coincidence⟩
    else Anchor.missing (.any [.all [applicable, nominated], coincidence])

/-- The approved counterproof and the first verified access are observations of
    the very same legal receipt. Divergent proved dates are an input problem. -/
def Facts.paymentAnchor (f : Facts) : Anchor :=
  let base := f.counterGuard privateSource
  let b := f.billing
  let absentProof := b.absence f.key
  let readings := (b.proofs f.key f.asOf).filter (fun (_, guard) => guard.established)
  match f.counter.selected with
  | none => Anchor.missing base
  | some receipt =>
    if !base.established then Anchor.missing base
    else if !(b.binding f.key).established then
      Anchor.missing (premise "Rechnungslage für diese Forderung wird benötigt" .unknown invoiceSource)
    else if absentProof.established && !readings.isEmpty then
      Anchor.disagreement "Akte weist zugleich fehlenden und bezeugten Rechnungszugang für dieselbe Forderung aus"
    else if readings.any (fun (a, _) => readings.any (fun (d, _) =>
        match a.order d with | some .lt | some .gt => true | _ => false)) then
      Anchor.disagreement "Wirksam belegter Rechnungszugang und bestätigter Gegenbeweis ergeben widersprüchliche Zeitpunkte"
    else match (readings.find? (fun (time, _) => time.withinDay.isSome)).orElse (fun _ => readings.head?) with
      | some found =>
        let evidence := Guard.all [base, b.active f.key, .any (readings.map (·.2))]
        if evidence.established then
          let (route, day) := provenDay receipt.atTime found.1
          ⟨route, some day, evidence⟩
        else Anchor.missing evidence
      | none =>
        if absentProof.established then ⟨.counterperformance, some receipt.atTime.day, .all [base, absentProof]⟩
        else f.unprovedInvoiceAnchor receipt base

def threshold (day : Deadlines.Date) (days : Nat) : Option Deadlines.Date :=
  match Deadlines.periodEnd day .event (.days days) with
  | .error _ => none
  | .ok endDay => some endDay.lastDay

def Anchor.beyond (a : Anchor) (term : Term) (days : Nat) (source : String) : Guard :=
  let evidence := premise "Enddatum des vereinbarten Zeitraums ist für genau diese Abrede rechtlich bestimmt"
    term.endpointLegallyFitsClause source
  .all [a.guard,
    match (a.day.bind (threshold · days)), term.endpoint.day? with
    | some margin, some endDay =>
      if evidence.established then
        .all [evidence, .check
          s!"Vereinbartes Ende {Deadlines.dateText endDay} liegt nach dem {days}. Kalendertag {Deadlines.dateText margin}"
          (compare margin endDay == .lt)]
      else .any [evidence, premise "Rechtlich verwendbarer Endpunkt für Längenvergleich" .unknown source]
    | _, _ => .all [.any [evidence, premise "Rechtlich verwendbarer Endpunkt für Längenvergleich" .unknown source],
       premise "Für den Vergleich des Rechtsgrundes erforderliche Kalendertage"
         (match term.endpoint with | .disputed => .disputed | _ => .unknown) source]]

def Facts.payment (f : Facts) (source : String) : Guard :=
  premise "Untersucht wird die Zahlungsabrede über die Entgeltforderung" (f.term.kind.test (· == .payment)) source

def Facts.reviewOrAcceptance (f : Facts) : Guard := .all [
  premise "Es geht um eine konkret vereinbarte Überprüfung oder um die Abnahme der Gegenleistung"
    f.term.kind.reviewKind reviewSource,
  premise "Diese Entgeltforderung ist nach der Vereinbarung erst nach dieser Überprüfung oder Abnahme zu erfüllen"
    f.term.paymentOnlyAfterReview reviewSource]

def Facts.express (f : Facts) (source : String) : Guard := premise "Fristverlängernde Vereinbarung wurde ausdrücklich getroffen"
  f.term.expresslyAgreed source

def Facts.notGrosslyUnfair (f : Facts) (source : String) : Guard :=
  .deny (premise "Ausgestaltung ist im Hinblick auf die Belange des Gläubigers grob unbillig"
    f.term.grosslyUnfairToCreditor source)

def Facts.justified (f : Facts) : Guard := premise
  "Besondere Natur oder Merkmale dieses Schuldverhältnisses rechtfertigen die Verlängerung sachlich"
  f.term.objectivelyJustifiedByThisDebt publicThirtySource

structure PaymentTests where
  scope : Guard
  publicDebtor : Guard
  over30 : Guard
  over60 : Guard
  privateConditions : Guard
  publicConditions : Guard
  deriving Repr

def Facts.paymentTests (f : Facts) : PaymentTests :=
  let anchor := f.paymentAnchor
  ⟨.all [f.inScope privateSource, f.payment privateSource], f.publicPayer, anchor.beyond f.term 30 publicThirtySource,
    anchor.beyond f.term 60 publicSixtySource,
    .all [f.express privateSource, f.notGrosslyUnfair privateSource],
    .all [f.express publicThirtySource, f.justified]⟩

def PaymentTests.privatePass (p : PaymentTests) : Guard := .any [.deny p.over60, p.privateConditions]
def PaymentTests.privateFail (p : PaymentTests) : Guard := .all [p.over60, .deny p.privateConditions]

def PaymentTests.publicPass (p : PaymentTests) : Guard := .all [.deny p.over60,
  .any [.deny p.over30, p.publicConditions]]
def PaymentTests.publicFail (p : PaymentTests) : Guard :=
  .any [p.over60, .all [p.over30, .deny p.publicConditions]]

def PaymentTests.allowed (p : PaymentTests) : Guard := .all [p.scope, .any [
  .all [.deny p.publicDebtor, p.privatePass], .all [p.publicDebtor, p.publicPass],
  .all [p.privatePass, p.publicPass]]]

def PaymentTests.disallowed (p : PaymentTests) : Guard := .all [p.scope, .any [
  .all [.deny p.publicDebtor, p.privateFail], .all [p.publicDebtor, p.publicFail],
  .all [p.privateFail, p.publicFail]]]

def Facts.reviewScope (f : Facts) : Guard := .all [f.inScope reviewSource, f.reviewOrAcceptance]

def Facts.reviewBeyond (f : Facts) : Guard := (f.receiptAnchor reviewSource).beyond f.term 30 reviewSource

def Facts.reviewConditions (f : Facts) : Guard := .all [f.express reviewSource, f.notGrosslyUnfair reviewSource]

def Facts.reviewAllowed (f : Facts) : Guard := .all [f.reviewScope, .any [.deny f.reviewBeyond, f.reviewConditions]]

def Facts.reviewDisallowed (f : Facts) : Guard := .all [f.reviewScope, f.reviewBeyond, .deny f.reviewConditions]

/-- Comparison with the statutory event-based calendar-day measure. Date
    qualification concerns the negotiated term itself, separate from a later
    statutory extension of time for performance. -/
def Facts.limitRules (f : Facts) : List (Branch String) :=
  let p := f.paymentTests
  let privateScope := Guard.all [p.scope, .deny p.publicDebtor, p.over60]
  let publicScope := Guard.all [p.scope, p.publicDebtor]
  let middle := Guard.all [publicScope, p.over30, .deny p.over60]
  let b := f.term.id
  [finding "private-term-over-sixty-meets-extra-conditions" [privateSource] b
      "Die ausdrücklich vereinbarte Zahlungsfrist über 60 Tage erfüllt die geprüften Anforderungen an die Gläubigerbelange."
      (.all [privateScope, p.privateConditions]),
   finding "private-term-over-sixty-invalid" [privateSource] b
      "Die Zahlungsabrede über 60 Tage ist mangels ausdrücklicher Vereinbarung oder wegen grober Unbilligkeit unwirksam."
      (.all [privateScope, .deny p.privateConditions]),
   finding "public-term-between-thirty-and-sixty-justified" [publicThirtySource] b
      "Die über 30 Tage reichende Abrede hält die 60-Tage-Grenze ein und erfüllt die Voraussetzungen der ausdrücklichen Vereinbarung und sachlichen Rechtfertigung."
      (.all [middle, p.publicConditions]),
   finding "public-term-over-thirty-insufficient-conditions" [publicThirtySource] b
      "Die über 30 Tage reichende öffentliche Zahlungsabrede erfüllt die qualifizierten Anforderungen nicht."
      (.all [publicScope, p.over30, .deny p.publicConditions]),
   finding "public-absolute-sixty-day-limit-exceeded" [publicSixtySource] b
      "Der öffentliche Auftraggeber kann diesen Zahlungsaufschub über 60 Tage nicht wirksam vereinbaren."
      (.all [publicScope, p.over60]),
   finding "term-passes-payment-limits-of-271a" [privateSource, publicThirtySource, publicSixtySource] b
      "Die Zahlungsabrede hält die für sie maßgeblichen Schranken des § 271a Abs. 1 oder 2 ein."
      p.allowed,
   finding "term-void-under-payment-limits-of-271a" [privateSource, publicThirtySource, publicSixtySource] b
      "Die Zahlungsabrede ist nach den für sie maßgeblichen Schranken des § 271a Abs. 1 oder 2 unwirksam."
      p.disallowed,
   finding "review-term-within-thirty-days" [reviewSource] b
      "Das vereinbarte Ende der Überprüfung oder Abnahme liegt innerhalb von 30 Kalendertagen ab Empfang der Gegenleistung."
      (.all [f.reviewScope, .deny f.reviewBeyond]),
   finding "review-term-over-thirty-meets-extra-conditions" [reviewSource] b
      "Die über 30 Tage reichende Überprüfungs- oder Abnahmefrist erfüllt die Voraussetzungen der ausdrücklichen Vereinbarung und der Gläubigerbelange."
      (.all [f.reviewScope, f.reviewBeyond, f.reviewConditions]),
   finding "review-term-void-under-271a" [reviewSource] b
      "Die über 30 Tage reichende Überprüfungs- oder Abnahmefrist ist nach § 271a Abs. 3 unwirksam."
      f.reviewDisallowed,
   finding "term-passes-review-limits-of-271a" [reviewSource] b
      "Die Überprüfungs- oder Abnahmeabrede hält die geprüfte Schranke des § 271a Abs. 3 ein."
      f.reviewAllowed]

def Anchor.uses (anchor : Anchor) (route : AnchorRoute) : Guard := match anchor.route with
  | .unknown | .disputed => anchor.guard
  | _ => .all [anchor.guard, .check "Rechtsgrund des berechneten Fristbeginns" (anchor.route == route)]

private def Anchor.exactDay (anchor : Anchor) (source : String) : Guard :=
  .all [anchor.guard, match anchor.day with
    | some day => .check (s!"Maßgeblicher Ereignistag {Deadlines.dateText day}") true
    | none => premise "Maßgeblicher Ereignistag für diese Klausel" .unknown source]

private def Anchor.explainDay (anchor : Anchor) : String :=
  anchor.day.map Deadlines.dateText |>.getD "offen"

def Facts.anchorRules (f : Facts) : List (Branch String) :=
  let a := f.paymentAnchor
  let r := f.receiptAnchor reviewSource
  let p := Guard.all [f.inScope privateSource, f.payment privateSource]
  let known := a.exactDay invoiceSource
  let clockSources := [Deadlines.eventSource, Deadlines.daysSource]
  let subject := f.term.id
  [finding "payment-reference-calendar-day" ([privateSource, invoiceSource, presumptionSource] ++ clockSources) subject
      (s!"Ereignistag für die Zahlungsschranke: {a.explainDay}. Die gesetzlichen Kalendertage folgen auf diesen Tag.")
      (.all [p, known]),
   finding "later-invoice-replaces-counterperformance-date" [invoiceSource] subject
      (s!"Der nachgewiesene spätere Zugang dieser Rechnung oder Zahlungsaufstellung am {a.explainDay} ersetzt den Empfangstag.")
      (.all [p, a.uses .laterInvoice]),
   finding "earlier-or-same-invoice-keeps-receipt-day" [invoiceSource] subject
      (s!"Der nachgewiesene Zugang lag nicht später als der Empfang der Gegenleistung. Ereignistag bleibt {a.explainDay}.")
      (.all [p, a.uses .invoiceNoLater]),
   finding "proved-same-calendar-day" [invoiceSource, Deadlines.eventSource] subject
      (s!"Rechnungszugang und Empfang liegen beide am {a.explainDay}. Die unbekannte Reihenfolge ändert den Kalendertag nicht.")
      (.all [p, a.uses .sameCalendarDay]),
   finding "rebuttable-coincidence-of-access-and-receipt" [presumptionSource] subject
      (s!"Der Rechnungszugang wird für die Klauselprüfung am {a.explainDay} vermutet.")
      (.all [p, a.uses .presumedCoincidence]),
   finding "creditor-nomination-of-later-access" [nominationSource] subject
      (s!"Für die Zahlungsschranke wird der später benannte {a.explainDay} anhand der widerlegbaren Gläubigerbenennung verwendet.")
      (.all [p, a.uses .creditorNomination]),
   finding "qualified-counterproof-resolves-invoice-access" [presumptionSource, nominationSource] subject
      (s!"Beleg des wirklichen Rechnungszugangs bestimmt den gesetzlichen Referenztag {a.explainDay} auch bei vorheriger Benennung oder vermutetem Gleichlauf.")
      (.all [p, known, match f.billing.counterproof with
        | some proof => proof.bound f.key f.billing.document f.asOf presumptionSource
        | none => premise "Gegenbeweis zum gesetzlichen Rechnungszugang" .unknown presumptionSource]),
   finding "public-rules-use-corresponding-invoice-anchor" [publicInvoiceSource, invoiceSource, presumptionSource] subject
      (s!"Die 30- und 60-Tage-Schranken für diesen öffentlichen Auftraggeber beziehen sich auf {a.explainDay} entsprechend Absatz 1 Satz 2 und 3.")
      (.all [p, f.publicPayer, known]),
   finding "review-reference-calendar-day" ([reviewSource] ++ clockSources) subject
      (s!"Ereignistag für Überprüfung oder Abnahme ist der Empfang der Gegenleistung am {r.explainDay}.")
      (.all [f.reviewScope, r.exactDay reviewSource])]

def Facts.remainderRules (f : Facts) : List (Branch String) :=
  let invalid := Guard.any [f.paymentTests.disallowed, f.reviewDisallowed]
  [finding "specific-invalid-clause-leaves-rest-alone" [remainderSource] f.key.transaction
      "Die Unwirksamkeit der einzelnen Abrede nach § 271a Abs. 1 bis 3 lässt die übrige Wirksamkeit des Vertrags nach Absatz 4 unberührt."
      invalid,
   finding "remaining-contract-effective-on-confirmed-other-requirements" [remainderSource] f.key.transaction
      "Nach Ausscheiden der unwirksamen Abrede bleibt der im Übrigen als wirksam beurteilte Vertrag wirksam."
      (.all [invalid, premise "Die übrige Wirksamkeit ist aus den sonstigen Rechtsgründen festgestellt"
        f.remainderOtherwiseEffective remainderSource])]

def Facts.exclusionRules (f : Facts) : List (Branch String) :=
  [finding "instalment-or-progress-payment-excluded" [instalmentSource] f.term.id
      "Absätze 1 bis 3 gelten für diese konkrete Abschlagszahlungs- oder Ratenzahlungsabrede nicht."
      (.all [f.base instalmentSource, f.partPayment]),
   finding "consumer-debtor-excluded" [consumerSource] f.term.id
      "Absätze 1 bis 3 gelten für diese Entgeltforderung gegen den Verbraucher nicht."
      (.all [f.base consumerSource, f.debtorRolesCompatible, f.consumer])]

def OtherReview.guard (r : OtherReview) (f : Facts) : Guard := .all [f.base otherLawSource,
  .check "Andere Schranke betrifft dieselbe Forderung und Klausel" (r.key == f.key && r.clause == f.term.id),
  .check "Eigenständiger Rechtsgrund ist bezeichnet" !r.legalGround.isEmpty,
  premise (s!"Anwendbarkeit der eigenständigen Schranke {r.legalGround} ist gesondert beurteilt")
    r.legalRestrictionApplies otherLawSource]

def Facts.otherLawRules (f : Facts) : List (Branch String) :=
  finding "other-contractual-limits-unaffected" [otherLawSource] f.term.id
    "Andere Vorschriften über Schranken der Zahlungs-, Überprüfungs- oder Abnahmefrist bleiben eigenständig anwendbar."
    (f.base otherLawSource) :: (f.otherReview.flatMap fun r =>
      let applicable := r.guard f
      let met := premise (s!"Gesondert belegter Befund zur Einhaltung von {r.legalGround}") r.satisfied otherLawSource
      [finding "other-contractual-limit-satisfied" [otherLawSource] f.term.id
          (s!"Die gesondert beurteilte Schranke {r.legalGround} ist eingehalten.") (.all [applicable, met]),
       finding "other-contractual-limit-violated" [otherLawSource] f.term.id
          (s!"Die gesondert beurteilte Schranke {r.legalGround} ist verletzt.") (.all [applicable, .deny met])])

def Facts.rules (f : Facts) : List (Branch String) :=
  f.anchorRules ++ f.limitRules ++ f.remainderRules ++ f.exclusionRules ++ f.otherLawRules

def Facts.ruleSupported (f : Facts) (id : String) : Bool :=
  f.rules.any (fun branch => branch.id == id && branch.supported)

def Facts.ruleRefuted (f : Facts) (id : String) : Bool :=
  let branches := f.rules.filter (fun branch => branch.id == id)
  !branches.isEmpty && branches.all (fun branch => branch.guard.established false)

/-- Separate from the agreement's overall validity and suitable for a later
    cross-application to the same payment term. -/
def Facts.effectOfSection271a (f : Facts) : Evidence :=
  let invalid := (Guard.any [f.paymentTests.disallowed, f.reviewDisallowed]).established
  let keeps := (Guard.any [f.paymentTests.allowed, f.reviewAllowed,
    .all [f.base instalmentSource, f.partPayment], .all [f.base consumerSource, f.debtorRolesCompatible, f.consumer]]).established
  match invalid, keeps with
  | true, true => .disputed
  | true, false => .no
  | false, true => .yes
  | false, false => .unknown

namespace Examples

abbrev day (year : Year.Offset) (month : Month.Ordinal) (date : Day.Ordinal) : Deadlines.Date :=
  PlainDate.ofYearMonthDayClip year month date

abbrev jan1 := day 2026 1 1
abbrev jan2 := day 2026 1 2
abbrev jan10 := day 2026 1 10
abbrev jan18 := day 2026 1 18
abbrev jan31 := day 2026 1 31
abbrev feb1 := day 2026 2 1
abbrev mar2 := day 2026 3 2
abbrev mar3 := day 2026 3 3
abbrev mar8 := day 2026 3 8

def key : Key := ⟨"Liefervertrag L", "Entgelt E", "Schuldner S", "Gläubiger G"⟩

def receipt : CounterReceipt := {
  key, object := "Lieferung L", atTime := ⟨jan1, some 12⟩, kind := .goodsReceived, legallyReceived := .yes
}

def term (date : Deadlines.Date) : Term := {
  id := "Zahlungsabrede Z", kind := .payment, negotiated := .yes, expresslyAgreed := .no,
  schedule := .total, endpoint := .calendar date, endpointLegallyFitsClause := .yes
}

def transitionStart : TransitionFacts := {
  key, obligationArose := some (day 2025 12 1), legallyDeterminedStart := .yes, continuingObligation := .no
}

def classification (which : GwbClass) : PublicReview := ⟨key, key.debtor, which, .yes⟩

def base (date : Deadlines.Date := mar3) : Facts := {
  key, term := term date, asOf := day 2026 4 25, textApplicable := .yes,
  transition := some transitionStart, remuneration := .yes, payer := .nonconsumer,
  publicReview := some (classification .outside), counter := ⟨some receipt, .yes⟩,
  billing := { key, document := "", kind := .other, issued := .no }, remainderOtherwiseEffective := .yes
}

def expressGood (date : Deadlines.Date := mar3) : Term :=
  { term date with expresslyAgreed := .yes, grosslyUnfairToCreditor := .no }

def withBill : Billing := {
  key, document := "R", kind := .invoice, issued := .yes, legallyApplicablePresumption := .yes,
  nomination := { closed := .yes }
}

def access (date : Deadlines.Date) (within : Option Nat := none) : BillAccess :=
  ⟨key, "R", key.debtor, ⟨date, within⟩, .yes⟩

def nominated : Nomination := ⟨key, "R", key.creditor, day 2026 1 25, ⟨jan18, none⟩, .yes⟩

def withNomination : Billing := { withBill with nomination := ⟨some nominated, .yes⟩ }

def publicFacts (date : Deadlines.Date) (which : GwbClass := .territorialAuthorityOrSpecialAssets) : Facts :=
  { base date with publicReview := some (classification which) }

def publicJustified (date : Deadlines.Date) : Facts := {
  publicFacts date with
  term := { term date with expresslyAgreed := .yes, objectivelyJustifiedByThisDebt := .yes }
}

def review (kind : TermKind := .verification) (date : Deadlines.Date := feb1) : Facts := {
  base date with term := { term date with id := "Prüfabrede P", kind, paymentOnlyAfterReview := .yes }
}

def lateInvoice : Billing := { withBill with verifiedAccess := some (access jan10) }

def oldContinuing (date : Deadlines.Date) : TransitionFacts := {
  key, obligationArose := some (day 2014 7 28), legallyDeterminedStart := .yes,
  continuingObligation := .yes, counterperformanceFurnished := some date, legallyDeterminedPerformance := .yes
}

def historical (date : Deadlines.Date) : Facts := {
  base (day 2016 9 2) with
  transition := some (oldContinuing date), counter := ⟨some { receipt with atTime := ⟨date, some 12⟩ }, .yes⟩
}

def additionalCap (f : Facts) : OtherReview := ⟨key, f.term.id, "§ 308 Nr. 1a BGB", .yes, .no⟩

private abbrev passes := "term-passes-payment-limits-of-271a"
private abbrev invalid := "term-void-under-payment-limits-of-271a"
private abbrev invalidReview := "review-term-void-under-271a"
private abbrev allowedReview := "term-passes-review-limits-of-271a"
private abbrev anchorDay := "payment-reference-calendar-day"
private abbrev rest := "remaining-contract-effective-on-confirmed-other-requirements"

private def openRule (f : Facts) (id : String) : Bool := !f.ruleSupported id && !f.ruleRefuted id

set_option maxRecDepth 8192
set_option maxHeartbeats 3200000

theorem eventDayAndLastDayCountAccordingTo187And188 :
    threshold jan1 30 == some jan31 ∧ threshold jan1 60 == some mar2 ∧
    threshold (day 2024 1 31) 30 == some (day 2024 3 1) ∧
    Endpoint.day? (.daysFrom jan1 .dayStart 30) == some (day 2026 1 30) := by decide

theorem privateThresholdAndQualifiers :
    (base mar2).ruleSupported passes ∧ (base mar3).ruleSupported invalid ∧
    ({ base mar3 with term := expressGood }).ruleSupported passes ∧
    ({ base mar3 with term := { expressGood with grosslyUnfairToCreditor := .yes } }).ruleSupported invalid ∧
    openRule { base mar3 with term := { expressGood with grosslyUnfairToCreditor := .unknown } } invalid := by decide

theorem publicThirtyAndSixtyAreDifferentThresholds :
    (publicFacts jan31).ruleSupported passes ∧ (publicFacts feb1).ruleSupported invalid ∧
    (publicJustified mar2).ruleSupported passes ∧
    (publicJustified mar3).ruleSupported "public-absolute-sixty-day-limit-exceeded" ∧
    ({ publicJustified feb1 with term := { (publicJustified feb1).term with
      objectivelyJustifiedByThisDebt := .no } }).ruleSupported "public-term-over-thirty-insufficient-conditions" := by decide

theorem scopeUsesExactDebtorAndGwbCategories :
    (publicFacts mar3 .qualifyingLegalPerson).ruleSupported "public-absolute-sixty-day-limit-exceeded" ∧
    (publicFacts mar3 .associationOfQualifiedEntities).ruleSupported "public-absolute-sixty-day-limit-exceeded" ∧
    ({ publicFacts mar3 .number4Only with term := expressGood }).ruleSupported passes ∧
    openRule { publicFacts mar3 with
      term := expressGood
      publicReview := some { classification .qualifyingLegalPerson with subject := "anderer Schuldner" } } invalid ∧
    ({ base jan31 with publicReview := none }).ruleSupported passes := by decide

theorem invoiceDateCanReplaceButNotPrecedeCounterperformance :
    ({ base mar3 with billing := lateInvoice }).ruleSupported "later-invoice-replaces-counterperformance-date" ∧
    ({ base mar3 with billing := lateInvoice }).ruleSupported passes ∧
    ({ base mar3 with billing := { withBill with verifiedAccess := some (access (day 2025 12 31)) } }).ruleSupported invalid ∧
    ({ base mar3 with billing := { withBill with verifiedAccess := some (access jan1) } }).ruleSupported "proved-same-calendar-day" ∧
    ({ publicJustified mar3 with billing := lateInvoice }).ruleSupported "public-rules-use-corresponding-invoice-anchor" ∧
    ({ publicJustified mar3 with billing := lateInvoice }).ruleSupported passes := by decide

theorem legalPresumptionAndNominationBothYieldToProvedAccess :
    ({ base mar8 with billing := withBill }).ruleSupported "rebuttable-coincidence-of-access-and-receipt" ∧
    ({ base mar8 with billing := withNomination }).ruleSupported "creditor-nomination-of-later-access" ∧
    ({ base mar8 with billing := withNomination }).ruleSupported passes ∧
    ({ base mar8 with billing := { withNomination with counterproof := some (access jan2) } }).ruleSupported invalid ∧
    ({ base mar8 with billing := { withNomination with counterproof := some (access jan2) } }).ruleSupported
      "qualified-counterproof-resolves-invoice-access" ∧
    ({ base mar8 with billing := { withBill with counterproof := some (access jan18) } }).ruleSupported passes := by decide

theorem noSupportedThresholdFromUnqualifiedOrConflictingDates :
    openRule { base mar3 with counter := ⟨some { receipt with kind := .bareAcceptance }, .yes⟩ } passes ∧
    openRule { base mar3 with term := { term mar3 with endpointLegallyFitsClause := .no } } passes ∧
    openRule { base mar3 with billing := { withBill with legallyApplicablePresumption := .unknown } } anchorDay ∧
    ({ base mar3 with billing := { lateInvoice with counterproof := some (access jan18) } }).paymentAnchor.route == .disputed ∧
    ({ base mar8 with billing := { withNomination with counterproof := some { access jan2 with recipient := "Dritter" } } }).ruleSupported passes := by decide

theorem reviewClockUsesCounterperformanceAndIndependentGate :
    (review .acceptance jan31).ruleSupported "review-term-within-thirty-days" ∧
    ({ review .acceptance feb1 with
      counter := ⟨some { receipt with kind := .workReadyMadeAvailable }, .yes⟩
      billing := lateInvoice }).ruleSupported invalidReview ∧
    ({ review .verification feb1 with term := { (review .verification feb1).term with
      expresslyAgreed := .yes, grosslyUnfairToCreditor := .no } }).ruleSupported allowedReview ∧
    ({ review with term := { review.term with paymentOnlyAfterReview := .no } }).ruleRefuted invalidReview ∧
    openRule { review with term := { review.term with paymentOnlyAfterReview := .unknown } } invalidReview ∧
    ({ base mar8 with term := { term mar8 with id := "Zahlungsabrede nach anderer Prüfungsfrist" } }).ruleSupported invalid := by decide

theorem excludedSchedulesAndDebtorRoleApplyToTheConcreteClaim :
    ({ base mar3 with term := { term mar3 with schedule := .progressPayment } }).ruleSupported "instalment-or-progress-payment-excluded" ∧
    ({ base mar3 with term := { term mar3 with schedule := .otherInstalment } }).effectOfSection271a = .yes ∧
    ({ base mar3 with term := { term mar3 with schedule := .singleDeferral } }).ruleSupported invalid ∧
    ({ base mar3 with payer := .consumer }).ruleSupported "consumer-debtor-excluded" ∧
    ({ base mar3 with payer := .consumer }).ruleRefuted invalid ∧
    openRule { base mar3 with payer := .unknown } invalid := by decide

theorem remainderDoesNotAbsorbOtherValidityDefects :
    (base mar3).ruleSupported rest ∧
    ({ base mar3 with remainderOtherwiseEffective := .no }).ruleSupported "specific-invalid-clause-leaves-rest-alone" ∧
    ({ base mar3 with remainderOtherwiseEffective := .no }).ruleRefuted rest ∧
    ({ base mar2 with otherReview := [additionalCap (base mar2)] }).ruleSupported passes ∧
    ({ base mar2 with otherReview := [additionalCap (base mar2)] }).ruleSupported "other-contractual-limit-violated" ∧
    ({ base mar3 with payer := .consumer, otherReview := [additionalCap (base mar3)] }).ruleSupported "other-contractual-limit-violated" := by decide

theorem transitionalDateBoundariesAreSeparate :
    (base mar3).ruleSupported invalid ∧
    (historical (day 2016 6 30)).ruleRefuted invalid ∧
    (historical (day 2016 7 1)).ruleSupported invalid ∧
    openRule { historical (day 2016 7 1) with transition := some { oldContinuing (day 2016 7 1) with
      legallyDeterminedPerformance := .unknown } } invalid := by decide

private def demo (id description : String) (f : Facts) : PackageCase := {
  id := "ptr-" ++ id, description, findings := f.rules,
  premises := [⟨s!"Kalender-Belegstand {Deadlines.dateText f.asOf}", .yes, .casePremise, []⟩],
  issues := (if f.paymentAnchor.route == .disputed then
    ["Widersprüchliche Belege zum Zugang derselben Rechnung. Eine Vergleichsfrist wird daraus nicht berechnet."] else [])
}

private def paymentCases : List PackageCase := [
  demo "private-exactly-sixty" "Empfang am 1. Januar. Erfüllung kann ab dem vereinbarten 2. März verlangt werden. Die 60-Kalendertage-Schwelle wird nicht überschritten." (base mar2),
  demo "private-day-sixty-one" "Empfang am 1. Januar. Der Zahlungsaufschub bis 3. März ist nicht ausdrücklich vereinbart. Es wurde keine Rechnung ausgestellt." (base mar3),
  demo "private-express-fair" "Der Zahlungsaufschub über 60 Tage wurde ausdrücklich vereinbart. Grobe Unbilligkeit gegenüber dem Gläubiger wurde ausdrücklich verneint."
    { base mar3 with term := expressGood },
  demo "private-express-unfair" "Der Zahlungsaufschub über 60 Tage ist ausdrücklich vereinbart. Eine grobe Unbilligkeit gegenüber dem Gläubiger ist festgestellt."
    { base mar3 with term := { expressGood with grosslyUnfairToCreditor := .yes } },
  demo "private-fairness-open" "Die lange Frist wurde ausdrücklich vereinbart. Ob sie im Hinblick auf die Gläubigerbelange grob unbillig ist, bleibt offen."
    { base mar3 with term := { expressGood with grosslyUnfairToCreditor := .unknown } },
  demo "private-unqualified-end" "Das genannte Kalenderdatum ist nachweislich kein rechtlich belastbarer Endpunkt der geprüften Abrede."
    { base mar3 with term := { term mar3 with endpointLegallyFitsClause := .no } },
  demo "public-exactly-thirty" "Eine Gebietskörperschaft schuldet das Entgelt. Zahlungsende ist 31. Januar bei Empfang am 1. Januar. Der Samstag bleibt der 30. Kalendertag der Vergleichsschwelle."
    (publicFacts jan31),
  demo "public-day-thirty-one" "Eine öffentliche Auftraggeberin schuldet das Entgelt. Das vereinbarte Zahlungsende liegt mehr als 30 Tage nach Empfang. Ausdrücklichkeit ist ausdrücklich verneint."
    (publicFacts feb1),
  demo "public-exactly-sixty-justified" "Ausdrückliche Frist von genau 60 Tagen für den öffentlichen Auftraggeber. Rechtlich festgestellte besondere Vertragsmerkmale rechtfertigen sie."
    (publicJustified mar2),
  demo "public-unsupported-reason" "Der öffentliche Auftraggeber hat die 31-Tage-Frist ausdrücklich vereinbart. Eine Rechtfertigung aus Merkmalen des konkreten Schuldverhältnisses wurde verneint."
    { publicJustified feb1 with term := { (publicJustified feb1).term with objectivelyJustifiedByThisDebt := .no } },
  demo "public-absolute-cap" "Für öffentlichen Auftraggeber gilt die absolute Obergrenze ab 61 Tagen, auch bei ausdrücklich vereinbarter und sachlich gerechtfertigter Frist."
    (publicJustified mar3),
  demo "gwb-qualifying-legal-person" "§ 99 Nummer 2 GWB ist für die konkrete Rechtsperson bejaht. Ihre Klausel überschreitet die absolute Grenze."
    (publicFacts mar3 .qualifyingLegalPerson),
  demo "gwb-public-entity-association" "Der Schuldner ist nach § 99 Nummer 3 GWB eingeordnet. Seine Frist überschreitet die absolute Grenze."
    (publicFacts mar3 .associationOfQualifiedEntities),
  demo "gwb-number-four-alone" "Der Schuldner ist nur nach § 99 Nummer 4 GWB eingeordnet. Die ausdrücklich vereinbarte, nicht grob unbillige 61-Tage-Frist wird nach Absatz 1 geprüft."
    { publicFacts mar3 .number4Only with term := expressGood },
  demo "gwb-debtor-not-classified" "Der öffentliche Status dieses Schuldners bleibt nach einer Einstufung für eine andere Rechtsperson offen. Bei 61 Tagen können die beiden Regime unterschiedlich ausgehen."
    { publicFacts mar3 with
      term := expressGood
      publicReview := some { classification .qualifyingLegalPerson with subject := "anderer Schuldner" } },
  demo "shared-thirty-boundary-payer-open" "Die Einordnung als öffentlicher Auftraggeber fehlt. Mit 30 Tagen ist die Frist in beiden Regimen innerhalb der einschlägigen Grenze."
    { base jan31 with publicReview := none }]

private def invoiceCases : List PackageCase := [
  demo "invoice-early" "Die Rechnung ist vor Empfang der Gegenleistung tatsächlich zugegangen. Gesetzlicher Referenztag für die Grenze bleibt der Empfangstag."
    { base mar3 with billing := { withBill with verifiedAccess := some (access (day 2025 12 31)) } },
  demo "invoice-late" "Der Zugang der zur Forderung gehörenden Rechnung am 10. Januar folgt auf Empfang am 1. Januar. Die Frist bis 3. März unterschreitet nun die 60-Tage-Schwelle."
    { base mar3 with billing := lateInvoice },
  demo "public-invoice-late" "Für einen öffentlichen Auftraggeber ersetzt der Zugang der Rechnung ebenfalls den Empfangstag. Die aus besonderer Vertragsnatur ausdrücklich gerechtfertigte Frist bleibt innerhalb von 60 Tagen nach Zugang."
    { publicJustified mar3 with billing := lateInvoice },
  demo "later-equivalent-statement" "Eine rechtlich gleichwertige Zahlungsaufstellung geht nach dem Leistungsempfang zu und setzt ebenfalls den maßgeblichen Tag."
    { base mar3 with billing := { lateInvoice with kind := .equivalentStatement } },
  demo "invoice-same-day-order-open" "Der genaue Zeitpunkt des am 1. Januar bestätigten Rechnungszugangs ist unbekannt. Für die kalendertägige Schwelle steht derselbe Tag fest."
    { base mar3 with billing := { withBill with verifiedAccess := some (access jan1) } },
  demo "invoice-same-day-after-receipt" "Namensgleiche Rechnung am selben Kalendertag, aber in belegter Reihenfolge nach dem Empfang. Der Kalendertag bleibt gleich."
    { base mar3 with billing := { withBill with verifiedAccess := some (access jan1 (some 15)) } },
  demo "invoice-presumed-coincidence" "Ausgestellte Rechnung und Voraussetzungen der Vermutung sind belegt. Für eine spätere Benennung enthält die abgeschlossene Akte keinen Beleg."
    { base mar8 with billing := withBill },
  demo "invoice-presumption-open" "Ausgestellte Rechnung ist zugeordnet, die tatsächliche Zugangszeit und die Anwendung der gesetzlichen Vermutung sind ungeklärt."
    { base mar3 with billing := { withBill with legallyApplicablePresumption := .unknown } },
  demo "creditor-names-later" "Gläubiger benennt den 18. Januar als späteren Rechnungszugang. Die Voraussetzungen einer gesetzlich erheblichen Benennung sind festgestellt."
    { base mar8 with billing := withNomination },
  demo "nomination-disproved" "Gläubiger benennt den 18. Januar. Die erste maßgebliche Zustellung derselben Rechnung ist durch zulässigen Gegenbeweis am 2. Januar festgestellt."
    { base mar8 with billing := { withNomination with counterproof := some (access jan2) } },
  demo "coincidence-disproved" "Der gesetzlich vermutete Zugang am Empfangstag wird durch belegten Zugang am 18. Januar widerlegt."
    { base mar8 with billing := { withBill with counterproof := some (access jan18) } },
  demo "counterproof-for-other-recipient" "Ein angebotener Gegenbeleg betrifft Zugang bei einem Dritten. Der belegte Vorgang widerlegt den benannten Zugang beim Schuldner nicht."
    { base mar8 with billing := { withNomination with counterproof := some { access jan2 with recipient := "Dritter" } } },
  demo "conflicting-proved-access" "Zwei als erster rechtlich maßgeblicher Rechnungszugang bestätigte Zettel weisen für dieselbe Rechnung widersprechende Kalendertage aus."
    { base mar3 with billing := { lateInvoice with counterproof := some (access jan18) } },
  demo "billing-record-unbound" "Der Rechnungsakt gehört einer anderen Forderung. Belege zur ausgestellten Rechnung dieser Forderung fehlen."
    { base mar3 with billing := { lateInvoice with key := { key with claim := "andere Forderung" } } }]

private def reviewCases : List PackageCase := [
  demo "review-exactly-thirty" "Das Entgelt wird nach Abnahme geschuldet. Die vereinbarte Abnahmefrist endet genau am 30. Kalendertag nach Empfang."
    (review .acceptance jan31),
  demo "review-clock-despite-later-invoice" "Das abnahmereife Werk ist am 1. Januar zur Verfügung gestellt. Das Entgelt ist erst nach Abnahme zu verlangen. Die Rechnung geht am 10. Januar zu, die nicht ausdrücklich vereinbarte Abnahmefrist endet am 1. Februar."
    { review .acceptance feb1 with counter := ⟨some { receipt with kind := .workReadyMadeAvailable }, .yes⟩, billing := lateInvoice },
  demo "review-long-fair" "Die Zahlung ist erst nach Prüfung geschuldet. Eine ausdrücklich vereinbarte und nicht grob unbillige Prüfungsfrist überschreitet 30 Tage."
    { review .verification feb1 with term := { (review .verification feb1).term with
      expresslyAgreed := .yes, grosslyUnfairToCreditor := .no } },
  demo "review-independent-payment" "Es wurde eine Überprüfung vereinbart. Das Entgelt ist eindeutig auch ohne vorherige Überprüfung zu verlangen."
    { review .verification feb1 with term := { (review .verification feb1).term with paymentOnlyAfterReview := .no } },
  demo "review-payment-dependency-open" "Vereinbarte Überprüfung ist belegt. Ob die Zahlung erst danach zu erfüllen ist, ist ungeklärt."
    { review .verification feb1 with term := { (review .verification feb1).term with paymentOnlyAfterReview := .unknown } },
  demo "review-no-proof-of-performance-receipt" "Nur ein als Abnahme bezeichneter Vorgang steht in den Akten. Rechtlich einschlägiger Empfang oder Bereitstellung des Werks ist damit nicht belegt."
    { review .acceptance feb1 with counter := ⟨some { receipt with kind := .bareAcceptance }, .yes⟩ },
  demo "payment-with-distinct-review-term" "Eine zusätzliche 30-Tage-Prüfungsabrede ist bereits beurteilt. Die daneben vereinbarte Zahlungsabrede wird von der einschlägigen Empfangszeit geprüft und überschreitet 60 Tage."
    { base mar8 with term := { term mar8 with id := "Zahlungsabrede nach anderer Prüfungsfrist" } }]

private def scopeCases : List PackageCase := [
  demo "progress-payment-excluded" "Die zur Beurteilung vorgelegte Abrede betrifft eine konkret als Abschlagszahlung eingeordnete Entgeltforderung."
    { base mar3 with term := { term mar3 with schedule := .progressPayment } },
  demo "other-instalment-excluded" "Die beurteilte Abrede regelt eine einzelne Rate als Teil echter Ratenzahlung."
    { base mar3 with term := { term mar3 with schedule := .otherInstalment } },
  demo "single-delayed-balance" "Andere Teile des Vertrags kennen Raten. Die hier geprüfte Abrede ist als isolierter Aufschub einer einmal zu zahlenden Forderung eingeordnet."
    { base mar3 with term := { term mar3 with schedule := .singleDeferral } },
  demo "consumer-as-debtor" "Der Schuldner der Entgeltforderung handelt bei diesem Schuldverhältnis als Verbraucher."
    { base mar3 with payer := .consumer },
  demo "consumer-as-creditor" "Der Gläubiger ist Verbraucher, der Entgeltschuldner in diesem Schuldverhältnis ausdrücklich nicht."
    (base mar3),
  demo "consumer-role-open" "Ob der Entgeltschuldner als Verbraucher handelt, ist mangels Zweckfeststellung nicht beurteilt."
    { base mar3 with payer := .unknown },
  demo "invalid-clause-other-defect" "§ 271a beseitigt die unzulässige Zahlungsabrede. Ein getrennt festgestellter Wirksamkeitsmangel des Vertrags bleibt bestehen."
    { base mar3 with remainderOtherwiseEffective := .no },
  demo "other-law-independent" "Die 60-Tage-Schranke ist eingehalten. Ein zu dieser Klausel vorgeprüfter AGB-Befund stellt gesondert die Verletzung des § 308 Nr. 1a fest."
    { base mar2 with otherReview := [additionalCap (base mar2)] },
  demo "other-law-exempt-from-271a" "Die Frist ist eine echte Abschlagsabrede. Für einen separat anwendbar bezeugten AGB-Befund gilt dessen eigenständige Prüfung."
    { base mar3 with term := { term mar3 with schedule := .progressPayment }, otherReview := [additionalCap (base mar3)] },
  demo "transition-performance-on-old-cutoff" "Dauerschuldverhältnis vom 28. Juli 2014, hier erbrachte Gegenleistung am 30. Juni 2016. Der Übergangstatbestand für die Altschuld ist noch nicht erfüllt."
    (historical (day 2016 6 30)),
  demo "transition-performance-after-cutoff" "Dauerschuldverhältnis vom 28. Juli 2014, hier erbrachte Gegenleistung am 1. Juli 2016. Der Übergangstatbestand für die Altschuld ist erfüllt."
    (historical (day 2016 7 1)),
  demo "transition-performance-uncertain" "Altes Dauerschuldverhältnis. Der rechtlich relevante Leistungszeitpunkt des Teilgeschäfts ist noch nicht festgestellt."
    { historical (day 2016 7 1) with transition := some { oldContinuing (day 2016 7 1) with legallyDeterminedPerformance := .unknown } }]

def cases : List PackageCase := paymentCases ++ invoiceCases ++ reviewCases ++ scopeCases

end Examples

def package : Package := {
  id := "payment-term-review", title := "Zahlungs-, Überprüfungs- und Abnahmefristen (§ 271a BGB)", cases := Examples.cases
}

end GermanLegalLean.BGB.PaymentTermReview
