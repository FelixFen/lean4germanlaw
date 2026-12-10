import GermanLegalLean.Statutes.BGB.WorkDefectSelfRemedies
import GermanLegalLean.Statutes.BGB.RescissionEffects

namespace GermanLegalLean.BGB.WorkPriceReductionAndWarranty

open AvoidanceGrounds (Moment Observation)
open Obligations (Datum)
open PerformanceBreach (Record)
open WorkContracts (Review WorkRef caseFor fact finding gap)
open WorkDefects (DefectCase DefectRef)
open WorkDefectSelfRemedies (PreparationFile)

abbrev reductionSource := "bgb.638.1.1.reduction-by-declaration-instead-of-withdrawal"
abbrev minorSource := "bgb.638.1.2.minor-breach-does-not-bar-reduction"
abbrev allPartiesSource := "bgb.638.2.1.declaration-by-and-against-all"
abbrev ratioSource := "bgb.638.3.1.proportional-price-at-conclusion"
abbrev estimateSource := "bgb.638.3.2.estimate-if-necessary"
abbrev refundSource := "bgb.638.4.1.repayment-of-overpayment"
abbrev returnSource := "bgb.638.4.2.corresponding-return-and-actual-uses"
abbrev omittedSource := "bgb.638.4.2.corresponding-omitted-uses"
abbrev concealmentSource := "bgb.639.1.concealment-bars-reliance-on-restriction"
abbrev guaranteeSource := "bgb.639.1.condition-guarantee-bars-reliance-on-restriction"

inductive DefectRight where
  | cure | selfRemedy | reimbursement | advance | withdrawal | reduction | damages | wastedExpenditure
  deriving BEq, Repr

structure RightsRestriction where
  defect : DefectRef
  clause : String
  extent : String
  affectedRight : DefectRight
  boundAt : Observation
  agreementLimitsThisRightOnThisDefect : Evidence := .unknown
  deriving Repr

def RightsRestriction.scope (a : RightsRestriction) (d : DefectCase) (r : Review)
    (source : String) : Guard := .all [
  d.examination.scope r source, d.established r,
  .check "Vereinbarung, betroffene Rechtsposition und betroffener Umfang sind dem Werkmangel zugeordnet"
    (a.defect == d.examination.ref && !a.clause.isEmpty && !a.extent.isEmpty),
  a.boundAt.seen r.asOf "Vereinbarung über die Beschränkung ist getroffen" [source],
  fact source "Die Vereinbarung beschränkt oder schließt das bezeichnete Recht wegen genau dieses Mangels aus"
    a.agreementLimitsThisRightOnThisDefect]

inductive Conduct where
  | concealed | guaranteed
  deriving BEq, Repr

def Conduct.source : Conduct → String
  | .concealed => concealmentSource
  | .guaranteed => guaranteeSource

structure ContractorConduct where
  defect : DefectRef
  contractor : String
  actId : String
  aspect : String
  kind : Conduct
  recordedAt : Observation
  legallyEstablishedForThisAspect : Evidence := .unknown
  deriving Repr

def ContractorConduct.scope (c : ContractorConduct) (kind : Conduct) (a : RightsRestriction)
    (d : DefectCase) (r : Review) : Guard := .all [
  a.scope d r kind.source,
  .check "Befund betrifft diesen Unternehmer und die konkret von der Vereinbarung erfasste Beschaffenheit"
    (c.defect == a.defect && c.contractor == r.ref.contractor && c.kind == kind &&
      !c.actId.isEmpty && c.aspect == a.extent),
  c.recordedAt.seen r.asOf "Vorgang, aus dem die Ausnahme folgt, ist zeitlich festgestellt" [kind.source],
  fact kind.source (match kind with
    | .concealed => "Der Unternehmer hat gerade diesen Werkmangel arglistig verschwiegen"
    | .guaranteed => "Der Unternehmer hat gerade für die betroffene Beschaffenheit des Werkes eine Garantie übernommen")
    c.legallyEstablishedForThisAspect]

structure RestrictionReview where
  restriction : RightsRestriction
  concealment : Record ContractorConduct := {}
  guarantee : Record ContractorConduct := {}
  deriving Repr

def RestrictionReview.cannotInvoke (f : RestrictionReview) (d : DefectCase) (r : Review)
    (kind : Conduct) : Guard :=
  let record := if kind == .concealed then f.concealment else f.guarantee
  record.guard "Beurteilung der bezeichneten Ausnahme von der Berufung auf die Vereinbarung" [kind.source]
    (fun c => c.scope kind f.restriction d r)

inductive ReductionRestriction where
  | doesNotApply (facts : Evidence)
  | exception (review : RestrictionReview) (allOtherRestrictionsCleared : Evidence)
  | unknown | disputed
  deriving Repr

def ReductionRestriction.permits (s : ReductionRestriction) (d : DefectCase) (r : Review) : Guard :=
  let label := "Für die erklärte Minderung ist eine sonst wirksame Beschränkung ausgeschlossen"
  match s with
  | .doesNotApply e => fact reductionSource label e
  | .exception review cleared => .all [
      .check "§ 639 betrifft genau das hier ausgeübte Minderungsrecht" (review.restriction.affectedRight == .reduction),
      .any [review.cannotInvoke d r .concealed, review.cannotInvoke d r .guaranteed],
      fact reductionSource "Sonstige Beschränkungen des konkreten Minderungsrechts sind geprüft" cleared]
  | .unknown => gap reductionSource label
  | .disputed => fact reductionSource label .disputed

structure Participants where
  ref : WorkRef
  customers : List String
  contractors : List String
  complete : Evidence := .unknown
  deriving Repr

def Participants.scope (p : Participants) (r : Review) : Guard := .all [
  r.inCase p.ref allPartiesSource,
  .check "Besteller und Unternehmer sind eindeutig und vollständig zuordenbar"
    (p.customers.contains r.ref.customer && p.contractors.contains r.ref.contractor &&
     p.customers.length == p.customers.eraseDups.length && p.contractors.length == p.contractors.eraseDups.length &&
     (p.customers ++ p.contractors).all (fun id => !id.isEmpty) &&
     p.customers.all (fun id => !p.contractors.contains id)),
  fact allPartiesSource "Alle Beteiligten auf beiden Vertragsseiten sind festgestellt" p.complete]

structure Receipt where
  defect : DefectRef
  action : String
  customer : String
  contractor : String
  access : Observation
  legalAttribution : Evidence := .unknown
  deriving Repr

def Receipt.scope (a : Receipt) (d : DefectCase) (r : Review) (action customer contractor : String)
    (through : Tick) : Guard := .all [
  .check "Erklärung ist dem bezeichneten Besteller und Unternehmer sowie demselben Minderungsvorgang zugeordnet"
    (a.defect == d.examination.ref && a.action == action && a.customer == customer && a.contractor == contractor),
  a.access.seen r.asOf "Die bezeichnete Erklärung ist zugegangen" [allPartiesSource],
  r.onOrAfterConclusion a.access allPartiesSource,
  fact allPartiesSource "Erklärung und Zugang sind beiden Beteiligten rechtlich zurechenbar" a.legalAttribution,
  match a.access.when?.bind Moment.tick? with
  | some time => .check "Zugang war bei vollständiger Ausübung bereits erfolgt" (time ≤ through)
  | none => gap allPartiesSource "Zeit des zurechenbaren Zugangs ist bestimmt"]

structure JointExercise where
  participants : Participants
  action : String
  effective : Observation
  received : List Receipt
  closedHistory : Evidence := .unknown
  exercisedInsteadOfWithdrawal : Evidence := .unknown
  deriving Repr

def JointExercise.receiptsThrough (f : JointExercise) (d : DefectCase) (r : Review) (time : Tick) : Guard :=
  let unrecorded := fact allPartiesSource "Weiterer zurechenbarer Zugang für dieses Paar liegt vor"
    (absentEvidence f.closedHistory)
  .all (f.participants.customers.flatMap fun customer => f.participants.contractors.map fun contractor =>
    .any ((f.received.map (fun receipt => receipt.scope d r f.action customer contractor time)) ++ [unrecorded]))

def JointExercise.scope (f : JointExercise) (d : DefectCase) (r : Review) : Guard := .all [
  d.examination.scope r reductionSource, f.participants.scope r,
  .check "Konkrete Erklärung der Minderung ist bezeichnet" !f.action.isEmpty,
  f.effective.seen r.asOf "Zeitpunkt vollständiger Ausübung der Minderung" [reductionSource],
  r.onOrAfterConclusion f.effective reductionSource,
  fact reductionSource "Der erklärte Vorgang ist rechtlich eine Minderung anstelle eines Rücktritts"
    f.exercisedInsteadOfWithdrawal,
  match f.effective.when?.bind Moment.tick? with
  | some time => .all [f.receiptsThrough d r time,
    if time == 0 then .top else .deny (f.receiptsThrough d r (time - 1))]
  | none => gap allPartiesSource "Vollständigkeit der Zugänge ist dem rechtlichen Zeitpunkt zugeordnet"]

inductive ReductionLimitation where
  | cleared (sameMinderungReviewed : Evidence)
  | verified (l : WorkDefectLimitation.TimeBarEffect)
  | unknown | disputed
  deriving Repr

def ReductionLimitation.permits (l : ReductionLimitation) (f : JointExercise) (d : DefectCase) (r : Review) : Guard :=
  let source := WorkDefectLimitation.reductionSource
  let label := "§ 634a Abs. 5 und § 218 sind für die konkrete Minderung geprüft und sperren sie nicht"
  match l with
  | .cleared e => fact source label e
  | .verified e => .all [
      .check "Verjährungsprüfung ist dieser Minderung bei vollständiger Ausübung zugeordnet"
        (e.declaration.kind == .reduction && e.declaration.id == f.action &&
         e.declaration.received.when?.bind Moment.tick? == f.effective.when?.bind Moment.tick?),
      e.declaration.scope d r,
      .deny (e.ineffective d r)]
  | .unknown => gap source label
  | .disputed => fact source label .disputed

structure ReductionPrerequisites where
  preparation : PreparationFile
  impossibleCureUnder275 : Evidence := .unknown
  protectedInterestInPartBarsThisExtent : Evidence := .unknown
  customerResponsibleForCircumstance : Evidence := .unknown
  circumstanceOutsideContractorResponsibility : Evidence := .unknown
  customerWasInAcceptanceDefaultAtCircumstance : Evidence := .unknown
  legallyInsignificantBreach : Evidence := .unknown
  deriving Repr

def ReductionPrerequisites.scope (p : ReductionPrerequisites) (d : DefectCase) (r : Review) : Guard := .all [
  p.preparation.matter.scope d r reductionSource,
  .any [p.preparation.periodForReduction d r,
    fact PerformanceRescission.impossibleExitSource "§ 275 befreit von genau der hier geschuldeten Nacherfüllung"
      p.impossibleCureUnder275],
  .deny (fact PerformanceRescission.partialSource "Geschütztes Interesse an der Teilleistung sperrt den konkret gewählten Umfang"
    p.protectedInterestInPartBarsThisExtent),
  .deny (fact PerformanceRescission.responsibilitySource "Besteller ist für den maßgeblichen Umstand allein oder weit überwiegend verantwortlich"
    p.customerResponsibleForCircumstance),
  .deny (.all [fact PerformanceRescission.defaultSource "Unternehmer hat den maßgeblichen Umstand nicht zu vertreten"
    p.circumstanceOutsideContractorResponsibility,
    fact PerformanceRescission.defaultSource "Der Umstand trat während des Annahmeverzugs des Bestellers ein"
    p.customerWasInAcceptanceDefaultAtCircumstance])]

structure Reduction where
  exercise : JointExercise
  prerequisites : ReductionPrerequisites
  limitation : ReductionLimitation := .unknown
  restriction : ReductionRestriction := .unknown
  deriving Repr

def Reduction.permitted (f : Reduction) (d : DefectCase) (r : Review) : Guard := .all [
  f.exercise.scope d r,
  (match f.exercise.effective.when? with
  | some time => .all [f.prerequisites.scope d {r with asOf := time},
    f.restriction.permits d {r with asOf := time}]
  | none => gap reductionSource "Übrige Voraussetzungen sind bei vollständiger Ausübung geprüft"),
  f.limitation.permits f.exercise d r]

def Reduction.minorBreachDoesNotBar (f : Reduction) (d : DefectCase) (r : Review) : Guard := .all [
  f.permitted d r,
  fact minorSource "Die Pflichtverletzung ist als unerheblich eingeordnet" f.prerequisites.legallyInsignificantBreach]

def Reduction.multipleParticipants (f : Reduction) (d : DefectCase) (r : Review) : Guard := .all [
  f.exercise.scope d r,
  .check "Mindestens eine Vertragsseite hat mehrere Beteiligte"
    (f.exercise.participants.customers.length > 1 || f.exercise.participants.contractors.length > 1)]

inductive ValuationBasis where
  | direct (measured : Evidence)
  | estimated (necessary suitableAtContractConclusion : Evidence)
  | unknown | disputed
  deriving Repr

def ValuationBasis.supports : ValuationBasis → Guard
  | .direct e => fact ratioSource "Beide Vergleichswerte im Zeitpunkt des Vertragsschlusses sind rechtlich bestimmt" e
  | .estimated necessary suitable => .all [
      fact estimateSource "Eine Schätzung beider Vergleichswerte ist erforderlich" necessary,
      fact estimateSource "Die konkrete Schätzung bezieht sich rechtlich auf die Werte bei Vertragsschluss" suitable]
  | .unknown => gap ratioSource "Bewertungsgrundlage für beide Vergleichswerte ist geklärt"
  | .disputed => fact ratioSource "Bewertungsgrundlage für beide Vergleichswerte ist streitig" .disputed

structure Values where
  agreedCents : Nat
  soundValueCents : Nat
  actualValueCents : Nat
  deriving Repr

structure Valuation where
  defect : DefectRef
  action : String
  valuesAt : Observation
  values : Datum Values := .unknown
  basis : ValuationBasis := .unknown
  priceAgreedForThisWork : Evidence := .unknown
  deriving Repr

def Valuation.linked (v : Valuation) (f : Reduction) (d : DefectCase) (r : Review) : Guard := .all [
  f.permitted d r,
  .check "Bewertungsfrage betrifft dieses Werk, diesen Mangel und diese Minderung"
    (v.defect == d.examination.ref && v.action == f.exercise.action)]

def Valuation.estimateRequired (v : Valuation) (f : Reduction) (d : DefectCase) (r : Review) : Guard := .all [
  v.linked f d r,
  let label := "Für die Bestimmung der Vergleichswerte zum Zeitpunkt des Vertragsschlusses ist eine Schätzung erforderlich"
  match v.basis with
  | .estimated need _ => fact estimateSource label need
  | .direct .yes => fact estimateSource label .no
  | .direct .disputed | .disputed => fact estimateSource label .disputed
  | .direct _ | .unknown => gap estimateSource label]

def Valuation.scope (v : Valuation) (f : Reduction) (d : DefectCase) (r : Review) : Guard := .all [
  v.linked f d r,
  v.valuesAt.seen r.asOf "Zeit, auf die sich beide Werte beziehen" [ratioSource],
  (match v.valuesAt.when?.bind Moment.tick?, r.concluded.when?.bind Moment.tick? with
  | some valuation, some conclusion =>
    .check "Wert in mangelfreiem und tatsächlichem Zustand beziehen sich auf den Zeitpunkt des Vertragsschlusses"
      (valuation == conclusion)
  | _,_ => gap ratioSource "Wertstichtag ist mit dem Vertragsschluss verknüpft"),
  fact ratioSource "Die Ausgangsvergütung für dieses Werk ist festgelegt" v.priceAgreedForThisWork,
  v.basis.supports,
  v.values.checked "Vergleichswerte und vereinbarte Vergütung in Cent" [ratioSource] fun amounts =>
    if amounts.soundValueCents == 0 then gap ratioSource "Berechnung bei einem mangelfreien Wert von null ist offen"
    else .check "Die bezifferte Vergütung wird im geprüften Fall herabgesetzt"
      (amounts.actualValueCents ≤ amounts.soundValueCents)]

def Valuation.usedEstimate (v : Valuation) (f : Reduction) (d : DefectCase) (r : Review) : Guard := .all [
  v.scope f d r,
  match v.basis with
  | .estimated .. => .top
  | .direct .. => .bottom
  | .unknown => gap estimateSource "Eingesetzte Bewertungsmethode ist bestimmt"
  | .disputed => fact estimateSource "Eingesetzte Bewertungsmethode ist streitig" .disputed]

/-- Exakter Bruch in Cent. Eine Rundungsregel wird als eigener weiterer Schritt benötigt. -/
def Valuation.reducedPrice (v : Valuation) (f : Reduction) (d : DefectCase) (r : Review) :
    Option (Nat × Nat) := do
  if !(v.scope f d r).established then none else
    let a ← v.values.value?
    some (a.agreedCents * a.actualValueCents, a.soundValueCents)

structure Payment where
  defect : DefectRef
  paymentId : String
  customer : String
  contractor : String
  received : Observation
  cents : Nat
  creditedToThisFee : Evidence := .unknown
  deriving Repr

def Payment.scope (p : Payment) (f : Reduction) (d : DefectCase) (r : Review) : Guard := .all [
  .check "Zahlung betrifft diesen Werklohn und rechtlich zugeordnete Beteiligte"
    (!p.paymentId.isEmpty && p.defect == d.examination.ref &&
     f.exercise.participants.customers.contains p.customer && f.exercise.participants.contractors.contains p.contractor),
  p.received.seen r.asOf "Werklohnzahlung ist beim Unternehmer eingegangen" [refundSource],
  r.onOrAfterConclusion p.received refundSource,
  fact refundSource "Die Zahlung ist der konkret geminderten Vergütung rechtlich zuzurechnen" p.creditedToThisFee]

structure PaymentHistory where
  entries : List Payment
  complete : Evidence := .unknown
  repaymentPartiesAndSharesReviewed : Evidence := .unknown
  deriving Repr

def PaymentHistory.scope (p : PaymentHistory) (f : Reduction) (d : DefectCase) (r : Review) : Guard :=
  let keys := p.entries.map (·.paymentId)
  .all [.check "Eine belegte Vergütungszahlung wird nur einmal erfasst" (keys.length == keys.eraseDups.length),
    .all (p.entries.map (·.scope f d r)),
    fact refundSource "Zahlungsgeschichte zum geminderten Werklohn ist vollständig festgestellt" p.complete,
    fact refundSource "Rückzahlung ist den beteiligten Bestellern und Unternehmern im geprüften Umfang zugeordnet"
      p.repaymentPartiesAndSharesReviewed]

def PaymentHistory.paidThrough (p : PaymentHistory) (time : Moment) : Nat :=
  ((p.entries.filter fun entry => entry.received.when?.any (·.noLaterThan time)).map (·.cents)).sum

structure Repayment where
  reduction : Reduction
  valuation : Valuation
  payments : PaymentHistory
  deriving Repr

def Repayment.scope (f : Repayment) (d : DefectCase) (r : Review) : Guard := .all [
  f.valuation.scope f.reduction d r, f.payments.scope f.reduction d r,
  (match f.valuation.values.value? with
  | some a => .check "Gezahlte Vergütung übersteigt die rechnerisch geminderte Vergütung"
      (f.payments.paidThrough r.asOf * a.soundValueCents > a.agreedCents * a.actualValueCents)
  | none => gap refundSource "Gezahlter Mehrbetrag ist zur geminderten Vergütung bezifferbar")]

def Repayment.excess (f : Repayment) (d : DefectCase) (r : Review) : Option (Nat × Nat) := do
  if !(f.scope d r).established then none else
    let a ← f.valuation.values.value?
    some (f.payments.paidThrough r.asOf * a.soundValueCents - a.agreedCents * a.actualValueCents,
      a.soundValueCents)

inductive BenefitKind where
  | actual
  | omitted (ordinaryManagementRequired realizable : Evidence)
      (privilegedStatutoryHolder : Evidence) (diligence : RescissionEffects.OwnCare)
  deriving Repr

def BenefitKind.source : BenefitKind → String
  | .actual => returnSource
  | .omitted .. => omittedSource

structure RepaymentBenefit where
  defect : DefectRef
  action : String
  benefit : String
  fromContractor : String
  toCustomer : String
  time : Observation
  kind : BenefitKind
  concernsExcessInRelevantPeriod : Evidence := .unknown
  actuallyDrawn : Evidence := .unknown
  applicableExtent : Evidence := .unknown
  deriving Repr

def RepaymentBenefit.linked (b : RepaymentBenefit) (f : Repayment) (d : DefectCase) (r : Review) : Guard :=
  let source := b.kind.source
  .all [f.scope d r,
    .check "Nutzung ist dem Werkmangel, der Minderung und den rückgewährpflichtigen Parteien zugeordnet"
      (b.defect == d.examination.ref && b.action == f.reduction.exercise.action && !b.benefit.isEmpty &&
       f.reduction.exercise.participants.contractors.contains b.fromContractor &&
       f.reduction.exercise.participants.customers.contains b.toCustomer),
    b.time.seen r.asOf "Tatsächlicher oder möglicher Nutzungsvorgang" [source],
    (match b.time.when?, f.valuation.values.value? with
    | some time, some a => .check "Im Nutzungszeitpunkt war bereits ein Mehrbetrag gezahlt"
        (f.payments.paidThrough time * a.soundValueCents > a.agreedCents * a.actualValueCents)
    | _,_ => gap source "Nutzung und Zahlung sind demselben Erstattungszeitraum zugeordnet"),
    fact source "Gerade aus dem rückzugewährenden Mehrbetrag kann die Nutzung rechtlich diesem Zeitraum zugeordnet werden"
      b.concernsExcessInRelevantPeriod,
    fact source "Gegenstand und Umfang der entsprechenden Nutzungspflicht sind im Mehrbetrag rechtlich bestimmt"
      b.applicableExtent]

def RepaymentBenefit.drawn (b : RepaymentBenefit) (f : Repayment) (d : DefectCase) (r : Review) : Guard :=
  match b.kind with
  | .actual => .all [b.linked f d r, fact returnSource "Diese konkrete Nutzung wurde tatsächlich gezogen" b.actuallyDrawn]
  | .omitted .. => .bottom

def RepaymentBenefit.undrawn (b : RepaymentBenefit) (f : Repayment) (d : DefectCase) (r : Review) : Guard :=
  match b.kind with
  | .actual => .bottom
  | .omitted required realizable _ _ => .all [b.linked f d r,
      .deny (fact omittedSource "Diese konkrete Nutzung wurde tatsächlich gezogen" b.actuallyDrawn),
      fact omittedSource "Die Nutzung war tatsächlich möglich" realizable,
      fact omittedSource "Ordnungsmäßige Wirtschaft hätte diese Nutzung erfordert" required]

def RepaymentBenefit.omissionForValue (b : RepaymentBenefit) (f : Repayment) (d : DefectCase) (r : Review) : Guard :=
  match b.kind with
  | .actual => .bottom
  | .omitted _ _ privileged care =>
    let ownCareApplies := fact omittedSource "Der gesetzliche Sorgfaltsmaßstab in eigenen Angelegenheiten ist entsprechend einschlägig"
      privileged
    .all [b.undrawn f d r, .any [.deny ownCareApplies,
      .all [ownCareApplies, .deny (care.met omittedSource)]]]

def RepaymentBenefit.ownCareBarsValue (b : RepaymentBenefit) (f : Repayment) (d : DefectCase) (r : Review) : Guard :=
  match b.kind with
  | .actual => .bottom
  | .omitted _ _ privileged care => .all [b.undrawn f d r,
      fact omittedSource "Der gesetzliche Sorgfaltsmaßstab in eigenen Angelegenheiten ist entsprechend einschlägig" privileged,
      care.met omittedSource]

private def fractionText (amount : Option (Nat × Nat)) : String :=
  match amount with
  | none => "betragsmäßig offen"
  | some (n,z) => if n % z == 0 then s!"{n / z} Cent" else s!"{n}/{z} Cent"

private def resultAt (r : Review) (id : String) (sources : List String) (conclusion : String)
    (guard : Guard) (event : Observation) : Branch String :=
  {finding r id sources conclusion guard with
    eventAt := if guard.established then event.when?.bind Moment.tick? else none}

namespace Examples

open WorkContracts.Examples (contract ref day)
open WorkDefects.Examples (review key)
open WorkDefectSelfRemedies.Examples (preparation day4 recorded emptyRecord)

def action : String := "Minderung M21"
def single : Participants := ⟨ref,[ref.customer],[ref.contractor],.yes⟩
def partyPosition : Receipt := ⟨key,action,ref.customer,ref.contractor,.occurred (day4 22),.yes⟩
def exercise : JointExercise := ⟨single,action,partyPosition.access,[partyPosition],.yes,.yes⟩
def requirements : ReductionPrerequisites := ⟨preparation,.no,.no,.no,.no,.unknown,.yes⟩
def reduction : Reduction := ⟨exercise,requirements,.cleared .yes,.doesNotApply .yes⟩
def valuation : Valuation := ⟨key,action,contract.concluded,.found ⟨120000,150000,100000⟩,.direct .yes,.yes⟩
def payment : Payment := ⟨key,"Rate W2",ref.customer,ref.contractor,.occurred (day4 18),110000,.yes⟩
def repay : Repayment := ⟨reduction,valuation,⟨[payment],.yes,.yes⟩⟩
def benefit : RepaymentBenefit :=
  ⟨key,action,"tatsächlich zugeordneter Zinsertrag",ref.contractor,ref.customer,.occurred (day4 28),.actual,.yes,.yes,.yes⟩
def omission : RepaymentBenefit := {benefit with
  benefit := "Ertrag aus rechtlich erforderlicher und möglicher Anlage"
  kind := .omitted .yes .yes .no {}
  actuallyDrawn := .no}
def restriction : RightsRestriction := ⟨key,"Ziffer 7.2",key.examination,.reduction,contract.concluded,.yes⟩
def fraud : ContractorConduct :=
  ⟨key,ref.contractor,"verschwiegener technischer Befund",key.examination,.concealed,.occurred (day 2029 1 12),.yes⟩
def guarantee : ContractorConduct :=
  ⟨key,ref.contractor,"ausdrückliches Einstehen für die Beschaffenheit",key.examination,.guaranteed,contract.concluded,.yes⟩
def restricted : RestrictionReview := ⟨restriction,emptyRecord,emptyRecord⟩
def fraudReview : RestrictionReview := {restricted with concealment := recorded fraud}
def guaranteeReview : RestrictionReview := {restricted with guarantee := recorded guarantee}
def joint : JointExercise :=
  let parties := {single with
    customers := [ref.customer,"Robin"]
    contractors := [ref.contractor,"Atelier Lea"]}
  let access := (partyPosition :: (parties.customers.flatMap fun buyer =>
    parties.contractors.filterMap fun supplier =>
      if buyer == ref.customer && supplier == ref.contractor then none
      else some {partyPosition with customer := buyer, contractor := supplier, access := .occurred (day4 24)}))
  {exercise with participants := parties, effective := .occurred (day4 24), received := access}

def delayed : Reduction := {reduction with exercise := joint}
def premature : Reduction := {reduction with exercise := {exercise with
  effective := .occurred (day4 18)
  received := [{partyPosition with access := .occurred (day4 18)}]}}

def limitationExample : Reduction × DefectCase × Review :=
  let scenario := WorkDefectLimitation.Examples.thing
  let d := scenario.defect
  let r := scenario.review
  let l := WorkDefectLimitation.Examples.effect scenario .reduction
  let a : Receipt := ⟨d.examination.ref,l.declaration.id,r.ref.customer,r.ref.contractor,l.declaration.received,.yes⟩
  let roster : Participants := ⟨r.ref,[r.ref.customer],[r.ref.contractor],.yes⟩
  let e : JointExercise := ⟨roster,a.action,a.access,[a],.yes,.yes⟩
  let allowed := {requirements with
    preparation := {matter := ⟨d.examination.ref,"Nacherfüllung des festgestellten Mangels",.yes⟩}
    impossibleCureUnder275 := .yes}
  (⟨e,allowed,.verified l,.doesNotApply .yes⟩,d,r)

private def openQuestion (g : Guard) : Bool := !g.established && !g.established false

set_option maxRecDepth 8192
set_option maxHeartbeats 25000000

theorem reduction_at_complete_declaration_includes_minor_defect_but_other_limits_remain :
    (reduction.minorBreachDoesNotBar review contract).established ∧
    ({reduction with prerequisites := {requirements with legallyInsignificantBreach := .unknown}}.permitted
      review contract).established ∧
    ({reduction with prerequisites := {requirements with customerResponsibleForCircumstance := .yes}}.permitted
      review contract).established false ∧
    ({reduction with prerequisites := {requirements with protectedInterestInPartBarsThisExtent := .yes}}.permitted
      review contract).established false ∧
    (premature.permitted review contract).established false := by decide

theorem declaration_checks_every_party_and_the_last_qualifying_receipt :
    (delayed.multipleParticipants review contract).established ∧
    (delayed.permitted review contract).established ∧
    ({delayed with exercise := {joint with received := joint.received.take 3}}.permitted review contract).established false ∧
    ({delayed with exercise := {joint with effective := .occurred (day4 25)}}.permitted review contract).established false ∧
    openQuestion ({delayed with exercise := {joint with received := joint.received.take 3, closedHistory := .unknown}}.permitted
      review contract) := by decide

theorem reviewed_time_bar_blocks_the_same_reduction_and_absence_remains_open :
    let (f,d,r) := limitationExample
    (f.exercise.scope d r).established ∧ (f.permitted d r).established false ∧
    openQuestion ({f with limitation := .unknown}.permitted d r) ∧
    ({f with limitation := .cleared .yes}.permitted d r).established := by decide

theorem proportional_price_is_valued_at_formation_with_exact_amount_and_separate_estimate :
    let pendingEstimate := {valuation with values := .unknown, basis := .estimated .yes .unknown}
    valuation.reducedPrice reduction review contract = some (12000000000,150000) ∧
    ({valuation with valuesAt := .occurred (day4 21)}.scope reduction review contract).established false ∧
    ({valuation with basis := .estimated .yes .yes}.usedEstimate reduction review contract).established ∧
    (pendingEstimate.estimateRequired reduction review contract).established ∧
    openQuestion (pendingEstimate.usedEstimate reduction review contract) ∧
    pendingEstimate.reducedPrice reduction review contract = none ∧
    (valuation.estimateRequired reduction review contract).established false ∧
    openQuestion ({valuation with basis := .estimated .unknown .yes}.scope reduction review contract) := by decide

theorem repayment_uses_actual_allocated_price_and_separates_drawn_and_undrawn_use :
    repay.excess review contract = some (4500000000,150000) ∧
    ({repay with payments.entries := [{payment with cents := 72000}]}.scope review contract).established false ∧
    (benefit.drawn repay review contract).established ∧
    (omission.omissionForValue repay review contract).established ∧
    ({omission with time := .occurred (day4 17)}.omissionForValue repay review contract).established false ∧
    ({omission with kind := .omitted .yes .yes .yes ⟨.yes,.no⟩}.ownCareBarsValue repay review contract).established := by decide

theorem concealment_and_condition_guarantee_are_independent_and_bound_to_the_covered_defect :
    (fraudReview.cannotInvoke review contract .concealed).established ∧
    (fraudReview.cannotInvoke review contract .guaranteed).established false ∧
    (guaranteeReview.cannotInvoke review contract .guaranteed).established ∧
    ({guaranteeReview with guarantee := recorded {guarantee with aspect := "andere Werkbeschaffenheit"}}.cannotInvoke
      review contract .guaranteed).established false ∧
    openQuestion ({restricted with concealment := {}}.cannotInvoke review contract .concealed) ∧
    ({reduction with restriction := .exception fraudReview .yes}.permitted review contract).established := by decide

private def reductionCase (id description : String) (f : Reduction) (d : DefectCase := review)
    (r : Review := contract) : PackageCase :=
  let event := f.exercise.effective
  caseFor id description r [
    resultAt r "work-reduction-by-declaration" [reductionSource]
      "Die Werkvergütung wird im geprüften Umfang durch die erklärte Minderung herabgesetzt." (f.permitted d r) event,
    resultAt r "minor-defect-no-obstacle-to-work-reduction" [minorSource]
      "Die festgestellte Unerheblichkeit sperrt diese Minderung nicht." (f.minorBreachDoesNotBar d r) event,
    resultAt r "work-reduction-all-participants" [allPartiesSource]
      "Alle Beteiligten auf Besteller- und Unternehmerseite sind in den Minderungsvorgang einbezogen."
      (f.multipleParticipants d r) event]

private def valuationCase (id description : String) (v : Valuation) : PackageCase :=
  caseFor id description contract [
    resultAt contract "proportional-reduced-work-price" [ratioSource]
      s!"Geminderte Vergütung {fractionText (v.reducedPrice reduction review contract)}"
      (v.scope reduction review contract) exercise.effective,
    finding contract "estimate-required-for-price-reduction" [estimateSource]
      "Die Vergleichswerte zum Zeitpunkt des Vertragsschlusses sind durch Schätzung zu ermitteln."
      (v.estimateRequired reduction review contract),
    finding contract "estimated-price-reduction-when-necessary" [estimateSource]
      "Die Vergleichswerte richten sich nach der erforderlichen Schätzung." (v.usedEstimate reduction review contract)]

private def repaymentCase (id description : String) (f : Repayment) (b : RepaymentBenefit) : PackageCase :=
  caseFor id description contract [
    finding contract "return-overpaid-work-price" [refundSource,returnSource]
      s!"Der Unternehmer schuldet die Rückzahlung des Überzahlungsbetrags, {fractionText (f.excess review contract)}"
      (f.scope review contract),
    resultAt contract "return-actual-uses-of-overpayment" [returnSource]
      "Der Unternehmer schuldet die Herausgabe der konkret gezogenen Nutzungen des Überzahlungsbetrags."
      (b.drawn f review contract) b.time,
    resultAt contract "value-for-omitted-uses-of-overpayment" [omittedSource]
      "Für die rechtlich gebotene und mögliche, aber unterbliebene Nutzung ist Wertersatz geschuldet."
      (b.omissionForValue f review contract) b.time,
    resultAt contract "own-care-on-omitted-use-of-overpayment" [omittedSource]
      "Der entsprechend einschlägige Maßstab eigener Sorgfalt schließt den Wertersatz im geprüften Umfang aus."
      (b.ownCareBarsValue f review contract) b.time]

private def restrictionCase (id description : String) (f : RestrictionReview) : PackageCase :=
  caseFor id description contract [
    finding contract "concealment-bars-reliance-on-work-defect-clause" [concealmentSource]
      "Der Unternehmer kann sich hier wegen arglistigen Verschweigens des bezeichneten Mangels nicht auf die Beschränkung berufen."
      (f.cannotInvoke review contract .concealed),
    finding contract "quality-guarantee-bars-reliance-on-work-defect-clause" [guaranteeSource]
      "Der Unternehmer kann sich im Umfang der bezeichneten Beschaffenheitsgarantie nicht auf die Beschränkung berufen."
      (f.cannotInvoke review contract .guaranteed)]

def cases : List PackageCase :=
  let (bar,d,r) := limitationExample
  [
    reductionCase "638-UNERHEBLICHER-MANGEL" "Nach Fristablauf wird die Vergütung wegen eines unerheblichen Werkmangels gemindert." reduction,
    reductionCase "638-NOCH-KEINE-FRISTREIFE" "Die Erklärung ging vor Fristende ohne belegte Ausnahme zu." premature,
    reductionCase "638-UMFANG-TEILLEISTUNG" "Geschütztes Interesse an der Teilleistung steht dem konkret ausgeübten Umfang entgegen."
      {reduction with prerequisites := {requirements with protectedInterestInPartBarsThisExtent := .yes}},
    reductionCase "638-BESTELLER-VERANTWORTLICH" "Der Besteller hat den maßgeblichen Umstand weit überwiegend zu vertreten."
      {reduction with prerequisites := {requirements with customerResponsibleForCircumstance := .yes}},
    reductionCase "638-ERKLAERUNG-ALLE" "Zwei Besteller und zwei Unternehmer sind bei vollständiger Ausübung einbezogen." delayed,
    reductionCase "638-EIN-UNTERNEHMER-FEHLT" "Für ein erforderliches Paar fehlt nach geschlossenem Aktenstand der Zugang."
      {delayed with exercise := {joint with received := joint.received.take 3}},
    reductionCase "638-ZUGANG-AKTE-OFFEN" "Fehlender Zugangsbeleg bei unvollständiger Akte lässt vollständige Ausübung offen."
      {delayed with exercise := {joint with received := joint.received.take 3, closedHistory := .unknown}},
    reductionCase "638-GEAUSSERTE-VERJAEHRUNG" "Der Unternehmer beruft sich im geprüften Umfang nach Zugang auf die bereits durchgreifende Verjährung."
      bar d r,
    reductionCase "638-VERJAEHRUNG-OFFEN" "Im konkreten Fall bleibt die Sperre nach § 634a Abs. 5 und § 218 offen."
      {bar with limitation := .unknown} d r,
    valuationCase "638-WERTE-BEI-VERTRAGSSCHLUSS" "Das Verhältnis der Vergleichswerte bei Vertragsschluss ergibt exakt 80.000 Cent."
      valuation,
    valuationCase "638-FALSCHER-WERTSTICHTAG" "Die Werte beziehen sich auf den Zeitpunkt der Minderung." {valuation with valuesAt := exercise.effective},
    valuationCase "638-ERFORDERLICHE-SCHAETZUNG" "Die erforderliche Schätzung ermittelt beide Vergleichswerte zum richtigen Stichtag."
      {valuation with basis := .estimated .yes .yes},
    valuationCase "638-SCHAETZUNG-NOCH-AUSSTEHEND" "Eine Schätzung ist rechtlich erforderlich. Schätzwerte liegen noch nicht vor."
      {valuation with values := .unknown, basis := .estimated .yes .unknown},
    valuationCase "638-SCHAETZUNGSBEDARF-OFFEN" "Die Erforderlichkeit der gewählten Schätzung bleibt offen."
      {valuation with basis := .estimated .unknown .yes},
    repaymentCase "638-MEHRBETRAG-UND-NUTZUNG" "Der Besteller zahlte 110.000 Cent auf die geminderte Vergütung von 80.000 Cent."
      repay benefit,
    repaymentCase "638-KEIN-MEHRBETRAG" "Die tatsächliche Zahlung von 72.000 Cent liegt unter der geminderten Vergütung."
      {repay with payments.entries := [{payment with cents := 72000}]} benefit,
    repaymentCase "638-ENTGANGENE-NUTZUNG" "Der Unternehmer unterlässt eine mögliche und rechtlich gebotene Nutzung des gezahlten Mehrbetrags."
      repay omission,
    repaymentCase "638-NUTZUNG-VOR-ZAHLUNG" "Der Nutzungsvorgang wird auf einen Zeitpunkt vor der Zahlung datiert."
      repay {omission with time := .occurred (day4 17)},
    repaymentCase "638-NUTZUNG-EIGENE-SORGFALT" "Ein in der entsprechenden Anwendung bestätigter Privilegierungsmaßstab ist eingehalten."
      repay {omission with kind := .omitted .yes .yes .yes ⟨.yes,.no⟩},
    restrictionCase "639-ARGLIST-GLEICHER-MANGEL" "Ein vorvertraglich arglistig verschwiegener Befund betrifft gerade die erfasste Werkfunktion."
      fraudReview,
    restrictionCase "639-GARANTIE-GLEICHER-MANGEL" "Der Unternehmer garantiert die konkret betroffene Werkbeschaffenheit."
      guaranteeReview,
    restrictionCase "639-GARANTIE-ANDERE-EIGENSCHAFT" "Die Garantie deckt eine andere Beschaffenheit des Werks."
      {guaranteeReview with guarantee := recorded {guarantee with aspect := "andere Werkbeschaffenheit"}},
    restrictionCase "639-VERHALTEN-OFFEN" "Arglistiges Verschweigen bleibt bei offenem Befund ungeklärt."
      {restricted with concealment := {}},
    reductionCase "639-MINDERUNG-TROTZ-KLAUSEL" "§ 639 verdrängt die einzige im Fall beurteilte Beschränkung der Minderung."
      {reduction with restriction := .exception fraudReview .yes}
  ]

end Examples

def package : Package :=
  ⟨"work-price-reduction-and-warranty","Minderung und Grenzen einer Beschränkung der Mängelrechte (§§ 638–639 BGB)",Examples.cases⟩

end GermanLegalLean.BGB.WorkPriceReductionAndWarranty
