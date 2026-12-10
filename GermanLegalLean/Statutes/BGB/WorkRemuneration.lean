import GermanLegalLean.Statutes.BGB.WorkAcceptance

namespace GermanLegalLean.BGB.WorkRemuneration

open AvoidanceGrounds (Moment Observation)
open Obligations (Datum)
open ServiceContractDuration (dates earlier fact gap)
open WorkAcceptance (Acceptance Key Scope)

abbrev paymentSource := "bgb.641.1.1.payment-on-acceptance-of-the-work"
abbrev partPaymentSource := "bgb.641.1.2.payment-for-the-part-at-its-acceptance"
abbrev thirdPaymentSource := "bgb.641.2.1.1.no-later-than-downstream-payment"
abbrev thirdAcceptanceSource := "bgb.641.2.1.2.no-later-than-downstream-acceptance"
abbrev informationSource := "bgb.641.2.1.3.no-later-than-unsuccessful-information-deadline"
abbrev securitySource := "bgb.641.2.2.corresponding-security-as-condition"
abbrev withheldSource := "bgb.641.3.1.withhold-reasonable-remuneration-after-due-date"
abbrev doubleCostSource := "bgb.641.3.1.regular-double-repair-costs"
abbrev interestSource := "bgb.641.4.1.interest-on-money-from-acceptance-unless-deferred"

structure Fee where
  key : Key
  id : String
  isRemunerationForIdentifiedWork : Evidence := .unknown
  partPriceDeterminedSeparately : Evidence := .unknown
  fixedInMoney : Evidence := .unknown
  amountCents : Datum Nat := .unknown
  deriving Repr

def Fee.bound (fee : Fee) (s : Scope) (source : String) : Guard := .all [
  s.bound fee.key source,
  .check "Der zu prüfende Vergütungsanspruch ist bezeichnet" !fee.id.isEmpty,
  fact source "Die Vergütung ist für gerade dieses Werk oder diesen Werkteil bestimmt"
    fee.isRemunerationForIdentifiedWork,
  match s.part with
  | .whole => .top
  | .identified _ => fact partPaymentSource "Die Vergütung ist für diesen abnahmefähigen Teil gesondert bestimmt"
      fee.partPriceDeterminedSeparately]

structure Maturity where
  fee : Key
  feeId : String
  payableBy : Option Moment
  appliesToFeeCents : Option Nat
  guard : Guard
  deriving Repr

def Fee.onAcceptance (fee : Fee) (s : Scope) (a : Acceptance) : Maturity :=
  let source := match s.part with | .whole => paymentSource | .identified _ => partPaymentSource
  ⟨fee.key,fee.id,a.at?,fee.amountCents.value?,.all [fee.bound s source,a.checked s source]⟩

structure DownstreamPromise where
  key : Key
  id : String
  promisor : String
  thirdParty : String
  agreedAt : Observation
  promisesTheMakingOfThisWork : Evidence := .unknown
  deriving Repr

def DownstreamPromise.qualified (p : DownstreamPromise) (s : Scope) (source : String) : Guard := .all [
  s.bound p.key source,
  .check "Besteller und bestimmter Dritter sind die Beteiligten des nachgelagerten Versprechens"
    (!p.id.isEmpty && p.promisor == s.context.ref.customer &&
      !p.thirdParty.isEmpty && p.thirdParty != p.promisor && p.thirdParty != s.context.ref.contractor),
  p.agreedAt.seen s.context.asOf "Der Besteller hat einem Dritten die Herstellung versprochen" [source],
  fact source "Das konkrete Versprechen erfasst die Herstellung gerade dieses Werks"
    p.promisesTheMakingOfThisWork]

structure DownstreamEvent where
  key : Key
  promiseId : String
  occurred : Observation
  byThirdToCustomer : Evidence := .unknown
  coversThisWork : Evidence := .unknown
  proportionOfFeeLinked : Evidence := .unknown
  relatedFeeCents : Datum Nat := .unknown
  deriving Repr

def DownstreamEvent.qualified (e : DownstreamEvent) (p : DownstreamPromise) (s : Scope) (source : String) : Guard := .all [
  s.bound e.key source,p.qualified s source,
  .check "Nachgelagerter Vorgang und Versprechen sind eindeutig einander zugeordnet" (e.promiseId == p.id),
  e.occurred.seen s.context.asOf "Der bezeichnete, vergütungsrelevante Vorgang ist tatsächlich eingetreten" [source],
  dates p.agreedAt e.occurred Moment.noLaterThan source "Vorgang gehört zum bereits vereinbarten nachgelagerten Werk",
  fact source "Der Vorgang ist dem Dritten gegenüber diesem Besteller zugeordnet" e.byThirdToCustomer,
  fact source "Der Vorgang betrifft Vergütung oder Abnahme gerade aufgrund der versprochenen Herstellung" e.coversThisWork,
  fact source "Der hiervon erfasste Umfang der werkvertraglichen Vergütung ist bestimmt" e.proportionOfFeeLinked]

structure InformationRequest where
  key : Key
  promiseId : String
  id : String
  sentBy : String
  receivedBy : String
  received : Observation
  firstAfterDeadline : Datum Moment
  asksForStatutoryFacts : Evidence := .unknown
  periodReasonable : Evidence := .unknown
  fullyReviewedFailureToProvideInformation : Evidence := .unknown
  deriving Repr

def InformationRequest.unsuccessful (q : InformationRequest) (p : DownstreamPromise) (s : Scope) : Guard := .all [
  p.qualified s informationSource,s.bound q.key informationSource,
  .check "Die Auskunft verlangt der Unternehmer vom Besteller zum konkret bezeichneten Werk"
    (!q.id.isEmpty && q.promiseId == p.id && q.sentBy == s.context.ref.contractor && q.receivedBy == s.context.ref.customer),
  q.received.seen s.context.asOf "Das konkrete Auskunftsverlangen ist zugegangen" [informationSource],
  dates s.context.concluded q.received Moment.noLaterThan informationSource
    "Die Aufforderung betrifft den zeitlich zugeordneten Werkvertrag",
  dates p.agreedAt q.received Moment.noLaterThan informationSource
    "Die Aufforderung bezieht sich auf das bereits begründete nachgelagerte Versprechen",
  fact informationSource "Das Verlangen betrifft die nachgelagerte Zahlung und Abnahme" q.asksForStatutoryFacts,
  fact informationSource "Die gesetzte Auskunftsfrist ist für das konkrete Verlangen angemessen" q.periodReasonable,
  fact informationSource "Die einschlägige Auskunft blieb bis zum bestimmten Ablauf nach überprüfter Akte aus"
    q.fullyReviewedFailureToProvideInformation,
  match q.firstAfterDeadline with
  | .found endAt => .all [
    dates q.received (.occurred endAt) earlier informationSource "Die rechtlich bestimmte Frist endet nach dem Zugang",
    .check "Der bestimmte Ablauf der Auskunftsfrist ist erreicht" (endAt.noLaterThan s.context.asOf)]
  | .unknown => gap informationSource "Rechtlich bestimmter Ablauf der Auskunftsfrist"
  | .disputed => fact informationSource "Rechtlich bestimmter Ablauf der Auskunftsfrist ist streitig" .disputed]

inductive Acceleration where
  | thirdPaid (event : DownstreamEvent)
  | thirdAccepted (event : DownstreamEvent) (actualOrDeemedAcceptance : Evidence)
  | informationExpired (request : InformationRequest)
  deriving Repr

def Acceleration.source : Acceleration → String
  | .thirdPaid _ => thirdPaymentSource
  | .thirdAccepted _ _ => thirdAcceptanceSource
  | .informationExpired _ => informationSource

def Acceleration.trigger? : Acceleration → Option Moment
  | .thirdPaid e | .thirdAccepted e _ => e.occurred.when?
  | .informationExpired q => q.firstAfterDeadline.value?

def Acceleration.legalTrigger? (a : Acceleration) (s : Scope) : Option Moment := do
  let ground ← a.trigger?
  let agreed ← s.context.concluded.when?
  return if ground.noLaterThan agreed then agreed else ground

def Acceleration.amount? (a : Acceleration) (fee : Fee) : Option Nat :=
  match a with
  | .thirdPaid e | .thirdAccepted e _ => e.relatedFeeCents.value?
  | .informationExpired _ => fee.amountCents.value?

def Acceleration.established (a : Acceleration) (p : DownstreamPromise) (s : Scope) : Guard :=
  match a with
  | .thirdPaid payment => payment.qualified p s thirdPaymentSource
  | .thirdAccepted acceptance valid => .all [
    acceptance.qualified p s thirdAcceptanceSource,
    fact thirdAcceptanceSource "Der Dritte hat das Werk des Bestellers tatsächlich abgenommen oder es gilt als abgenommen" valid]
  | .informationExpired request => request.unsuccessful p s

structure Security where
  key : Key
  promiseId : String
  identifiedThirdPartySecurity : String
  upstreamId : String
  givenAt : Observation
  givenByContractorToCustomer : Evidence := .unknown
  correspondsToThirdPartySecurity : Evidence := .unknown
  deriving Repr

structure SecurityRequirement where
  key : Key
  promiseId : String
  assessedAt : Observation
  securityGivenByCustomerToThirdForPossibleDefects : Datum (Option String) := .unknown
  equivalent : Datum (Option Security) := .unknown
  deriving Repr

def SecurityRequirement.met (x : SecurityRequirement) (p : DownstreamPromise) (s : Scope)
    (ground : Acceleration) : Guard := .all [
  s.bound x.key securitySource,
  .check "Sicherheitenprüfung betrifft gerade das nachgelagerte Versprechen" (x.promiseId == p.id),
  match ground.legalTrigger? s with
  | some trigger => dates x.assessedAt (.occurred trigger) (fun a b => a.noLaterThan b && b.noLaterThan a)
      securitySource "Zeit der Mängelsicherheit wird beim konkreten Fälligkeitsanlass festgestellt"
  | none => gap securitySource "Zeit des vergütungsrelevanten Vorgangs für die Sicherheitenprüfung",
  match x.securityGivenByCustomerToThirdForPossibleDefects with
  | .found none => fact securitySource "Der Besteller hat dem Dritten hierfür nachweislich keine Mängelsicherheit geleistet" .yes
  | .found (some original) =>
    match x.equivalent with
    | .found (some z) => .all [s.bound z.key securitySource,
       .check "Die Sicherheit des Unternehmers ist zur konkret geleisteten Mängelsicherheit zugeordnet"
         (!original.isEmpty && !z.upstreamId.isEmpty && z.promiseId == p.id && z.identifiedThirdPartySecurity == original),
       z.givenAt.seen s.context.asOf "Der Unternehmer leistete die konkret bezeichnete Sicherheit" [securitySource],
       dates s.context.concluded z.givenAt Moment.noLaterThan securitySource
         "Die Sicherheit steht mit dem geprüften Werkvertrag in zeitlichem Zusammenhang",
       fact securitySource "Der Unternehmer leistete die Sicherheit an den Besteller" z.givenByContractorToCustomer,
       fact securitySource "Die Sicherheit ist rechtlich der Mängelsicherheit des Bestellers entsprechend"
         z.correspondsToThirdPartySecurity]
    | .found none => fact securitySource "Trotz Mängelsicherheit des Bestellers wurde keine entsprechende Sicherheit geleistet" .no
    | .unknown => gap securitySource "Entsprechende Sicherheit des Unternehmers ist belegt"
    | .disputed => fact securitySource "Leistung der entsprechenden Sicherheit ist streitig" .disputed
  | .unknown => gap securitySource "Mängelsicherheit des Bestellers gegenüber dem Dritten festgestellt"
  | .disputed => fact securitySource "Mängelsicherheit des Bestellers gegenüber dem Dritten ist streitig" .disputed]

def SecurityRequirement.maturityFrom (x : SecurityRequirement) (a : Acceleration) (s : Scope) : Option Moment := do
  let original ← x.securityGivenByCustomerToThirdForPossibleDefects.value?
  let trigger ← a.legalTrigger? s
  if original.isNone then some trigger else do
    let security ← x.equivalent.value?.join
    let afterSecurity ← security.givenAt.when?
    return if trigger.noLaterThan afterSecurity then afterSecurity else trigger

def Fee.accelerated (fee : Fee) (s : Scope) (promise : DownstreamPromise)
    (ground : Acceleration) (security : SecurityRequirement) : Maturity :=
  let amount := ground.amount? fee
  let bounded := match amount,fee.amountCents.value? with
    | some n,some total => .check "Der erfasste Teil übersteigt die zugeordnete Vergütung nicht" (n > 0 && n ≤ total)
    | some n,none => .check "Der bezifferte Vergütungsbetrag ist positiv" (n > 0)
    | none,_ => .top
  ⟨fee.key,fee.id,security.maturityFrom ground s,amount,.all [
    fee.bound s ground.source,ground.established promise s,security.met promise s ground,bounded]⟩

inductive ReasonablePart where
  | regularDouble (fitsThisCase : Evidence)
  | specificallyDetermined (amountCents : Datum Nat) (departureBasedOnThisCase : Evidence)
  | unknown
  deriving Repr

structure Withholding where
  key : Key
  feeId : String
  defect : String
  defectRemovalClaimAvailable : Evidence := .unknown
  necessaryRepairCostsCents : Datum Nat := .unknown
  remainingMatureFeeCents : Datum Nat := .unknown
  measure : ReasonablePart := .unknown
  deriving Repr

def Withholding.eligible (w : Withholding) (m : Maturity) (s : Scope) : Guard :=
  let date := match m.payableBy with
  | some time => .check "Die Fälligkeit des bezeichneten Vergütungsanspruchs ist erreicht" (time.noLaterThan s.context.asOf)
  | none => gap withheldSource "Fälligkeit für den konkreten Vergütungsanspruch"
  .all [m.guard,s.bound w.key withheldSource,.check "Einrede betrifft denselben bezifferten Vergütungsanspruch und Mangel"
    (w.key == m.fee && w.feeId == m.feeId && !w.defect.isEmpty),date,
    match w.remainingMatureFeeCents with
    | .found n => .check "Ein Teil der fälligen Vergütung ist noch offen" (n > 0)
    | .unknown => gap withheldSource "Der offene Betrag der fälligen Vergütung steht fest"
    | .disputed => fact withheldSource "Der offene Betrag der fälligen Vergütung ist streitig" .disputed,
    fact withheldSource "Der Besteller kann Beseitigung gerade dieses Mangels verlangen" w.defectRemovalClaimAvailable]

def Withholding.allowedCents (w : Withholding) (m : Maturity) (s : Scope) : Option Nat := do
  if !(w.eligible m s).established then none else do
    let remaining ← w.remainingMatureFeeCents.value?
    let payable ← m.appliesToFeeCents
    if remaining > payable then none else do
      let n ← match w.measure with
        | .regularDouble .yes => (2 * ·) <$> w.necessaryRepairCostsCents.value?
        | .specificallyDetermined amount .yes => amount.value?
        | _ => none
      return min remaining n

structure InterestReview where
  key : Key
  feeId : String
  stillUnpaidAtAcceptance : Evidence := .unknown
  paymentDeferredAtAcceptance : Evidence := .unknown
  deriving Repr

def InterestReview.fromAcceptance (x : InterestReview) (fee : Fee) (s : Scope) (a : Acceptance) : Guard := .all [
  fee.bound s interestSource,a.checked s interestSource,s.bound x.key interestSource,
  .check "Die Zinsfrage ist demselben Vergütungsanspruch zugeordnet" (x.key == fee.key && x.feeId == fee.id),
  fact interestSource "Die Vergütung ist in Geld festgesetzt" fee.fixedInMoney,
  fact interestSource "Die Geldvergütung ist bei der Abnahme noch nicht vollständig entrichtet" x.stillUnpaidAtAcceptance,
  .deny (fact interestSource "Die konkrete Geldvergütung ist seit der Abnahme gestundet" x.paymentDeferredAtAcceptance)]

end GermanLegalLean.BGB.WorkRemuneration
