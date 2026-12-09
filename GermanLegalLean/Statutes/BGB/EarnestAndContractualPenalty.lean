import GermanLegalLean.Statutes.BGB.PerformanceBreach

namespace GermanLegalLean.BGB.EarnestAndContractualPenalty

open PerformanceBreach (Occurrence Record)

abbrev earnestSign := "bgb.336.1.1.earnest-shows-conclusion"
abbrev notWithdrawalFee := "bgb.336.2.1.no-withdrawal-fee-in-doubt"
abbrev earnestCredit := "bgb.337.1.1.credit-to-giver-performance"
abbrev earnestReturn := "bgb.337.1.1.return-on-performance-if-no-credit"
abbrev endingReturn := "bgb.337.2.1.return-on-dissolution"
abbrev impossibleRetention := "bgb.338.1.attributable-impossibility"
abbrev faultyEndingRetention := "bgb.338.1.faulty-dissolution"
abbrev damagesCredit := "bgb.338.2.credit-to-nonperformance-damages"
abbrev damagesReturn := "bgb.338.2.return-on-damages-payment"
abbrev defaultPenalty := "bgb.339.1.forfeiture-on-default"
abbrev omissionPenalty := "bgb.339.2.forfeiture-on-violation"
abbrev alternativePenalty := "bgb.340.1.1.penalty-in-lieu"
abbrev exclusionByDemand := "bgb.340.1.2.demand-excludes-performance"
abbrev minimumDamage := "bgb.340.2.1.penalty-as-minimum-damage"
abbrev additionalDamage := "bgb.340.2.2.additional-damage"
abbrev alongsidePerformance := "bgb.341.1.1.penalty-alongside-performance"
abbrev analogousDamages := "bgb.341.2.1.corresponding-damages-rules"
abbrev acceptanceReservation := "bgb.341.3.1.reservation-at-acceptance"
abbrev nonMoneyAnalogy := "bgb.342.1.corresponding-nonmoney-penalties"
abbrev nonMoneyDamageBar := "bgb.342.1.demand-bars-damages"
abbrev courtReduction := "bgb.343.1.1.judicial-reduction-on-application"
abbrev relevantInterests := "bgb.343.1.2.all-legitimate-interests"
abbrev paidBar := "bgb.343.1.3.reduction-bar-after-payment"
abbrev standAlone := "bgb.343.2.1.other-punishable-act-or-omission"
abbrev invalidPromise := "bgb.344.1.nonenforceable-underlying-promise"
abbrev knownInvalid := "bgb.344.1.knowledge-does-not-cure"
abbrev burden := "bgb.345.1.burden-to-show-performance"
abbrev burdenException := "bgb.345.1.omission-exception"

private def premise (label : String) (value : Evidence) (source : String) : Guard := .fact label value [source]
private def finding (id : String) (sources : List String) (target outcome : String) (guard : Guard)
    (eventAt : Option Tick := none) : Branch String := ⟨id, sources, target, outcome, guard, eventAt⟩

structure Key where
  transaction : String
  duty : String
  liable : String
  beneficiary : String
  deriving BEq, Repr

def Key.scope (k : Key) : Guard := .check "Geschäft, Leistung und voneinander verschiedene beteiligte Personen sind bezeichnet"
  (!k.transaction.isEmpty && !k.duty.isEmpty && !k.liable.isEmpty && !k.beneficiary.isEmpty && k.liable != k.beneficiary)

structure LinkedEvent where
  key : Key
  instrument : String
  event : Occurrence
  legallyRelevant : Evidence := .unknown
  deriving Repr

def LinkedEvent.bound (e : LinkedEvent) (key : Key) (instrument : String) (time : Tick)
    (label source : String) : Guard := .all [
  .check s!"{label} betrifft genau dieses Geschäft, seine Beteiligten, die Leistung und {instrument}"
    (!e.event.name.isEmpty && e.key == key && e.instrument == instrument && !instrument.isEmpty),
  e.event.observed time label [source],
  premise s!"{label} ist im konkret bezeichneten rechtlichen Sinn festgestellt" e.legallyRelevant source]

namespace Earnest

structure Dissolution where
  occurrence : LinkedEvent
  giverCausedCulpably : Evidence := .unknown
  deriving Repr

structure Impossibility where
  occurrence : LinkedEvent
  giverResponsible : Evidence := .unknown
  deriving Repr

structure Account where
  applicableDoubt : Evidence := .unknown
  canCredit : Evidence := .unknown
  deriving Repr

structure LossClaim where
  request : LinkedEvent
  requestedBy : String
  independentClaimOwed : Evidence := .unknown
  account : Account := {}
  settlement : Record LinkedEvent := {}
  deriving Repr

structure Facts where
  key : Key
  token : String
  asOf : Tick
  applicableText : Evidence := .unknown
  given : LinkedEvent
  inConnectionWithConclusion : Evidence := .unknown
  effectiveContract : Evidence := .unknown
  giverOwesThisPerformance : Evidence := .unknown
  withdrawalFeeInDoubt : Evidence := .unknown
  accountForPerformance : Account := {}
  fulfilment : Record LinkedEvent := {}
  dissolution : Record Dissolution := {}
  impossibility : Record Impossibility := {}
  damages : Record LossClaim := {}
  deriving Repr

def Facts.signContext (f : Facts) (source : String) : Guard := .all [
  f.key.scope,
  premise "Gepinnte BGB-Fassung ist auf diesen Sachverhalt anwendbar" f.applicableText source,
  f.given.bound f.key f.token f.asOf "Draufgabe tatsächlich vom Geber an den Empfänger geleistet" source,
  premise "Die Leistung war als Draufgabe bei der Eingehung des bezeichneten Vertrags erfolgt"
    f.inConnectionWithConclusion source]

def Facts.base (f : Facts) (source : String) : Guard := .all [
  f.signContext source, premise "Zustandekommen und Wirksamkeit des bezeichneten Vertrags sind eigenständig festgestellt"
    f.effectiveContract source]

def Facts.termination (f : Facts) (source : String) (qualified : Dissolution → Guard := fun _ => .top) : Guard :=
  f.dissolution.guard "Tatsächlich wirksame Wiederaufhebung des konkreten Vertrags" [source] (fun d => .all [
    d.occurrence.bound f.key f.token f.asOf "Wiederaufhebung des Vertrags" source,
    .check "Wiederaufhebung erfolgte frühestens mit der tatsächlichen Draufgabe"
      (f.given.event.atTime ≤ d.occurrence.event.atTime), qualified d])

def Facts.heldForImpossibility (f : Facts) : Guard := .all [
  f.base impossibleRetention,
  premise "Gerade diese Leistung ist vom Geber geschuldet" f.giverOwesThisPerformance impossibleRetention,
  f.impossibility.guard "Unmöglichkeit der vom Geber geschuldeten konkreten Leistung" [impossibleRetention] fun i => .all [
    i.occurrence.bound f.key f.token f.asOf "Rechtlich einschlägige Unmöglichkeit" impossibleRetention,
    .check "Eintritt der Unmöglichkeit fällt frühestens mit der tatsächlichen Draufgabe zusammen"
      (f.given.event.atTime ≤ i.occurrence.event.atTime),
    premise "Geber hat den Umstand zu vertreten, aus dem diese Unmöglichkeit folgt" i.giverResponsible impossibleRetention]]

def Facts.heldForEnding (f : Facts) : Guard := .all [f.base faultyEndingRetention,
  f.termination faultyEndingRetention (fun d =>
    premise "Geber verschuldet gerade diese Wiederaufhebung" d.giverCausedCulpably faultyEndingRetention)]

def Facts.mayRetain (f : Facts) : Guard := .any [f.heldForImpossibility, f.heldForEnding]

def Facts.interpretationRules (f : Facts) : List (Branch String) := [
  finding "earnest-sign-of-conclusion" [earnestSign] f.token
    "Die Draufgabe gilt als Zeichen des Vertragsschlusses. Die weiteren Vertragsschluss- und Wirksamkeitsvoraussetzungen werden eigenständig geprüft."
    (f.signContext earnestSign) (some f.given.event.atTime),
  finding "earnest-not-withdrawal-fee-in-doubt" [notWithdrawalFee] f.token
    "Die Draufgabe wird im belegten Zweifelsfall ohne die Rechtsfunktion eines Reugeldes eingeordnet."
    (.all [f.signContext notWithdrawalFee,
      premise "Rechtlich geprüfter Zweifelsfall zur Einordnung als Reugeld" f.withdrawalFeeInDoubt notWithdrawalFee])
    (some f.given.event.atTime)]

def Facts.accountRules (f : Facts) : List (Branch String) :=
  let provisional := Guard.all [f.base earnestCredit, .deny (f.termination endingReturn), .deny f.mayRetain,
    premise "Geber schuldet die bezeichnete Leistung weiterhin" f.giverOwesThisPerformance earnestCredit,
    premise "Gesetzlicher Zweifelsfall der Anrechnung oder Rückgabe" f.accountForPerformance.applicableDoubt earnestCredit]
  let canCredit := premise "Die Draufgabe ist auf die Leistung des Gebers anrechenbar"
    f.accountForPerformance.canCredit earnestCredit
  let performed := f.fulfilment.guard "Tatsächliche Erfüllung des konkreten Vertrags" [earnestReturn] (fun e => .all [
    e.bound f.key f.token f.asOf "Tatsächliche Erfüllung" earnestReturn,
    .check "Erfüllung liegt frühestens bei der Draufgabe" (f.given.event.atTime ≤ e.event.atTime)])
  let ended := Guard.all [f.base endingReturn, f.termination endingReturn]
  let endedAt := f.dissolution.selected.map (·.occurrence.event.atTime)
  [finding "earnest-credit-to-giver-performance" [earnestCredit] f.token
      "Die anrechenbare Draufgabe wird im Zweifelsfall auf die geschuldete Leistung des Gebers angerechnet."
      (.all [provisional, canCredit]),
   finding "uncreditable-earnest-return-on-performance" [earnestReturn] f.token
      "Die nicht anrechenbare Draufgabe ist bei der tatsächlichen Vertragserfüllung zurückzugeben."
      (.all [provisional, .deny canCredit, performed]) (f.fulfilment.selected.map (·.event.atTime)),
   finding "earnest-return-candidate-on-dissolution" [endingReturn] f.token
      "Die Wiederaufhebung eröffnet den gesetzlichen Rückgabeansatz für die Draufgabe."
      ended endedAt,
   finding "earnest-return-on-dissolution" [endingReturn, impossibleRetention, faultyEndingRetention] f.token
      "Nach der wirksamen Wiederaufhebung ist die Draufgabe zurückzugeben."
      (.all [ended, .deny f.mayRetain]) endedAt,
   finding "earnest-return-on-dissolution-displaced" [endingReturn, impossibleRetention, faultyEndingRetention] f.token
      "Das belegte Behaltendürfen nach § 338 verdrängt im geprüften Umfang die Rückgabe nach § 337 Abs. 2."
      (.all [ended, f.mayRetain]) endedAt]

def Facts.damagesRules (f : Facts) : List (Branch String) :=
  let claim (source : String) (route : LossClaim → Guard) :=
    f.damages.guard "Zu dieser Leistung geltend gemachter Schadensersatz wegen Nichterfüllung" [source] (fun loss => .all [
      loss.request.bound f.key f.token f.asOf "Wirksames Verlangen nach Schadensersatz wegen Nichterfüllung" source,
      .check "Empfänger gerade dieser Draufgabe verlangt den Schadensersatz" (loss.requestedBy == f.key.beneficiary),
      .check "Schadensersatzverlangen liegt frühestens bei der Draufgabe" (f.given.event.atTime ≤ loss.request.event.atTime),
      premise "Empfänger hat einen eigenen Anspruch auf den bezeichneten Schadensersatz"
        loss.independentClaimOwed source,
      premise "Rechtlich geprüfter Zweifelsfall zum Umgang mit der Draufgabe bei Schadensersatz"
        loss.account.applicableDoubt source, route loss])
  let due (source : String) (loss : LossClaim) := premise "Die Draufgabe ist auf den konkreten Schadensersatz anrechenbar"
    loss.account.canCredit source
  let credit := Guard.all [f.mayRetain, claim damagesCredit (due damagesCredit)]
  let settle := Guard.all [f.mayRetain, claim damagesReturn (fun loss => .all [
    .deny (due damagesReturn loss), loss.settlement.guard "Tatsächliche Schadensersatzleistung" [damagesReturn]
      (fun e => .all [e.bound f.key f.token f.asOf "Leistung des einschlägigen Schadensersatzes" damagesReturn,
        .check "Schadensersatz wird frühestens bei seinem Verlangen geleistet" (loss.request.event.atTime ≤ e.event.atTime)])])]
  [finding "earnest-retained-for-attributable-impossibility" [impossibleRetention] f.token
      "Die zu vertretende Unmöglichkeit begründet das Behaltendürfen nach § 338 Satz 1. Die Abrechnung bei Schadensersatz wird gesondert geprüft."
      f.heldForImpossibility (f.impossibility.selected.map (·.occurrence.event.atTime)),
   finding "earnest-retained-for-faulty-dissolution" [faultyEndingRetention] f.token
      "Die verschuldete Wiederaufhebung begründet das Behaltendürfen nach § 338 Satz 1. Die Abrechnung bei Schadensersatz wird gesondert geprüft."
      f.heldForEnding (f.dissolution.selected.map (·.occurrence.event.atTime)),
   finding "earnest-credited-to-nonperformance-damages" [damagesCredit] f.token
      "Die anrechenbare Draufgabe ist im Zweifelsfall auf den geltend gemachten Schadensersatz anzurechnen."
      credit (f.damages.selected.map (·.request.event.atTime)),
   finding "earnest-returned-when-damages-paid" [damagesReturn] f.token
      "Bei tatsächlicher Schadensersatzleistung ist die nicht anrechenbare Draufgabe zurückzugeben."
      settle (f.damages.selected.bind (fun loss => loss.settlement.selected.map (·.event.atTime))),
   finding "earnest-retention-effective-under-current-account" [impossibleRetention, faultyEndingRetention, damagesReturn] f.token
      "Nach der abgeprüften Schadensersatzabrechnung kann der Empfänger die Draufgabe behalten. Eine einschlägige Anrechnung bleibt gesondert ausgewiesen."
      (.all [f.mayRetain, .deny settle])]

def Facts.rules (f : Facts) : List (Branch String) :=
  f.interpretationRules ++ f.accountRules ++ f.damagesRules

end Earnest

namespace Penalty

inductive Medium where
  | money (cents : Nat)
  | nonmoney (performance : String)
  | unknown | disputed
  deriving BEq, Repr

def Medium.nonMoney : Medium → Evidence
  | .money .. => .no | .nonmoney .. => .yes | .unknown => .unknown | .disputed => .disputed

def Medium.identified (m : Medium) : Guard := match m with
  | .money cents => .check "Zahlungsbetrag für das Strafversprechen ist positiv bezeichnet" (0 < cents)
  | .nonmoney named => .check "Andere Strafleistung ist konkret bezeichnet" !named.isEmpty
  | .unknown => premise "Art der Strafleistung" .unknown nonMoneyAnalogy
  | .disputed => premise "Art der Strafleistung" .disputed nonMoneyAnalogy

inductive TriggerKind where
  | nonPerformance | improperPerformance | actionOnly | omissionOnly | unknown | disputed
  deriving BEq, Repr

def TriggerKind.test (kind : TriggerKind) (predicate : TriggerKind → Bool) : Evidence := match kind with
  | .unknown => .unknown | .disputed => .disputed
  | _ => if predicate kind then .yes else .no

def TriggerKind.ordinary (kind : TriggerKind) : Evidence :=
  kind.test (fun k => k == .nonPerformance || k == .improperPerformance)

inductive DutyKind where
  | positive | omission | unknown | disputed
  deriving Repr

def DutyKind.omits : DutyKind → Evidence
  | .positive => .no | .omission => .yes | .unknown => .unknown | .disputed => .disputed

structure Clause where
  key : Key
  penalty : String
  agreedAt : Tick
  asOf : Tick
  applicableText : Evidence := .unknown
  made : Evidence := .unknown
  otherwiseEffective : Evidence := .unknown
  principalDutyExists : Evidence := .unknown
  principalInvalidByLaw : Evidence := .unknown
  partiesKnewInvalidity : Evidence := .unknown
  trigger : TriggerKind
  principalKind : DutyKind := .unknown
  medium : Medium
  deriving Repr

def Clause.named (c : Clause) (source : String) : Guard := .all [
  c.key.scope, .check "Strafversprechen ist konkret bezeichnet" !c.penalty.isEmpty,
  .check s!"Strafversprechen bei t={c.agreedAt} bis t={c.asOf}" (c.agreedAt ≤ c.asOf),
  premise "Gepinnte BGB-Fassung ist anwendbar" c.applicableText source,
  premise "Schuldner hat dem Gläubiger diese Strafe versprochen" c.made source]

def Clause.analogySources (c : Clause) (sources : List String) : List String :=
  if c.medium.nonMoney == .yes then sources ++ [nonMoneyAnalogy] else sources

def Clause.invalidByPrincipal (c : Clause) : Guard := .all [
  c.named invalidPromise,
  premise "Strafversprechen knüpft an Nichterfüllung des Hauptversprechens an"
    (c.trigger.test (· == .nonPerformance)) invalidPromise,
  premise "Gesetz macht gerade dieses Leistungsversprechen unwirksam" c.principalInvalidByLaw invalidPromise]

def Clause.effective (c : Clause) (source : String) : Guard := .all [c.named source, c.medium.identified,
  premise "Strafversprechen ist im bezeichneten Umfang im Übrigen wirksam, etwa nach einschlägiger AGB-Kontrolle"
    c.otherwiseEffective source,
  .deny c.invalidByPrincipal]

def Clause.invalidityRules (c : Clause) : List (Branch String) := [
  finding "penalty-invalid-with-principal-promise" [invalidPromise] c.penalty
    "Die für Nichterfüllung vereinbarte Vertragsstrafe ist wegen der gesetzlichen Unwirksamkeit des Hauptversprechens unwirksam."
    c.invalidByPrincipal (some c.agreedAt),
  finding "penalty-invalid-despite-known-principal-invalidity" [knownInvalid] c.penalty
    "Die festgestellte Kenntnis beider Parteien von der gesetzlichen Unwirksamkeit lässt die Folge unberührt."
    (.all [c.invalidByPrincipal,
      premise "Beide Parteien kannten die gesetzliche Unwirksamkeit des Leistungsversprechens" c.partiesKnewInvalidity knownInvalid])
    (some c.agreedAt)]

structure LinkedDefault where
  key : Key
  review : PerformanceBreach.Facts
  concernsThisDuty : Evidence := .unknown
  startsAtReview : Evidence := .unknown
  deriving Repr

def LinkedDefault.guard (d : LinkedDefault) (c : Clause) (through : Tick) : Guard :=
  let time := d.review.asOf
  .all [
    .check "§ 286-Akte betrifft genau diese Verpflichtung, ihre Parteien und den sanktionierten Zeitraum"
      (d.key == c.key && d.review.obligation == c.key.duty && d.review.debtor == c.key.liable &&
        d.review.creditor == c.key.beneficiary && c.agreedAt ≤ time && time ≤ through),
    premise "Leistung und tatsächlicher Störungsumfang fallen in den Anwendungsbereich dieser Strafabrede"
      d.concernsThisDuty defaultPenalty,
    premise "Diese Zeitmarke ist der rechtlich festgestellte Eintritt des konkreten Verzugs, der zur Strafabrede gehört"
      d.startsAtReview defaultPenalty,
    .any (PerformanceBreach.triggers.map (fun path => d.review.defaultBy path time))]

structure OmissionViolation where
  observation : LinkedEvent
  culpableUnderApplicableStandard : Evidence := .unknown
  deriving Repr

structure BreachHistory where
  defaults : Record LinkedDefault := {}
  prohibited : Record OmissionViolation := {}
  autonomousAct : Record LinkedEvent := {}
  deriving Repr

def BreachHistory.forfeitures (h : BreachHistory) (c : Clause) (through : Tick) : List (Branch String) :=
  let ordinary (source : String) := Guard.all [c.effective source,
    premise "Abrede fällt als Strafe für Nichterfüllung oder nicht gehörige Erfüllung in § 339 oder § 342"
      c.trigger.ordinary source,
    premise "Die konkret bezeichnete gesicherte Hauptverpflichtung besteht" c.principalDutyExists source]
  let delay := Guard.all [ordinary defaultPenalty,
    .deny (premise "Die geschuldete Leistung ist ein Unterlassen" c.principalKind.omits defaultPenalty),
    h.defaults.guard "Verzugsfall aus § 286 für genau diese Leistung" [defaultPenalty] (fun d => d.guard c through)]
  let omission := Guard.all [ordinary omissionPenalty,
    premise "Die geschuldete Leistung ist ein Unterlassen" c.principalKind.omits omissionPenalty,
    h.prohibited.guard "Zuwiderhandlung des Schuldners gegen genau diese Unterlassungspflicht" [omissionPenalty] (fun b => .all [
      b.observation.bound c.key c.penalty through "Tatsächliche Zuwiderhandlung" omissionPenalty,
      .check "Zuwiderhandlung liegt während des Geltungszeitraums der Abrede"
        (c.agreedAt ≤ b.observation.event.atTime),
      premise "Schuldner ist nach dem einschlägigen Haftungsmaßstab für die Zuwiderhandlung verantwortlich"
        b.culpableUnderApplicableStandard omissionPenalty])]
  let separate := Guard.all [c.effective standAlone,
    premise "Selbständiger Strafanlass außerhalb der §§ 339 und 342: Vornahme oder Unterlassen"
      (c.trigger.test (fun k => k == .actionOnly || k == .omissionOnly)) standAlone,
    h.autonomousAct.guard "Rechtlich festgestellte Verwirkung außerhalb des § 339" [standAlone] (fun e => .all [
      e.bound c.key c.penalty through "Die besondere Strafbedingung ist eingetreten" standAlone,
      .check "Der gesetzte Vorgang liegt während des Geltungszeitraums der selbständigen Abrede"
        (c.agreedAt ≤ e.event.atTime)])]
  [finding "penalty-forfeited-on-debtor-default" (c.analogySources [defaultPenalty]) c.penalty
      "Die Vertragsstrafe ist im bezeichneten Umfang mit dem geprüften § 286-Verzug verwirkt."
      delay (h.defaults.selected.map (·.review.asOf)),
   finding "penalty-forfeited-on-omission-violation" (c.analogySources [omissionPenalty]) c.penalty
      "Die Vertragsstrafe ist wegen Zuwiderhandlung gegen die geschuldete Unterlassung verwirkt."
      omission (h.prohibited.selected.map (·.observation.event.atTime)),
   finding "independent-penalty-qualifies-for-reduction-review" [standAlone] c.penalty
      "Die eigenständig festgestellte Verwirkung einer Rechtsfolge außerhalb der §§ 339 und 342 ist für die entsprechende Herabsetzungsprüfung verwendbar."
      separate (h.autonomousAct.selected.map (·.event.atTime))]

def BreachHistory.forfeited (h : BreachHistory) (c : Clause) (through : Tick) : Guard :=
  .any ((h.forfeitures c through).map (·.guard))

structure Demand where
  declaration : LinkedEvent
  claimant : String
  recipient : String
  receivedAt : Option Tick := none
  legallyEffectiveAccess : Evidence := .unknown
  deriving Repr

def Demand.receipt (d : Demand) (c : Clause) (through : Tick) (source : String) : Guard := .all [
  d.declaration.bound c.key c.penalty through "Abgegebene Anforderung der Vertragsstrafe" source,
  .check "Gläubiger verlangt die Strafe gegenüber genau dem Schuldner dieses Strafversprechens"
    (d.claimant == c.key.beneficiary && d.recipient == c.key.liable),
  premise "Zugang und Wirksamkeit der Erklärung sind rechtlich festgestellt" d.legallyEffectiveAccess source,
  match d.receivedAt with
  | none => premise "Rechtlich maßgeblicher Empfangszeitpunkt" .unknown source
  | some time => .check s!"Wirksamer Zugang t={time} frühestens bei Abgabe und spätestens bei t={through}"
      (c.agreedAt ≤ d.declaration.event.atTime && d.declaration.event.atTime ≤ time && time ≤ through)]

structure Acceptance where
  performance : LinkedEvent
  reservation : Record LinkedEvent := {}
  reservationMaintainedAtAcceptance : Evidence := .unknown
  deriving Repr

def Acceptance.acceptedAt (a : Acceptance) (c : Clause) (through : Tick) : Guard := .all [
  a.performance.bound c.key c.penalty through "Annahme der betreffenden Erfüllungsleistung durch den Gläubiger" acceptanceReservation,
  .check "Annahme liegt während des Geltungszeitraums der Abrede" (c.agreedAt ≤ a.performance.event.atTime)]

def Acceptance.reserved (a : Acceptance) (c : Clause) : Guard := .all [
  premise "Vorbehalt ist für diese konkrete Annahme wirksam und aufrechterhalten"
    a.reservationMaintainedAtAcceptance acceptanceReservation,
  a.reservation.guard "Bezeichneter Vorbehalt der Vertragsstrafe bei Annahme" [acceptanceReservation] (fun r => .all [
    r.bound c.key c.penalty a.performance.event.atTime "Mitgeteilter Vorbehalt der Vertragsstrafe" acceptanceReservation,
    .check "Vorbehalt stammt aus dem Zeitraum der Strafabrede" (c.agreedAt ≤ r.event.atTime)])]

structure DamageClaim where
  key : Key
  penalty : String
  claim : String
  independentlyOwed : Evidence := .unknown
  beyondMinimum : Evidence := .unknown
  correspondingNonMoneyMinimum : Evidence := .unknown
  legallyAssessedNonMoneyMinimum : Option Nat := none
  deriving Repr

def DamageClaim.granted (d : DamageClaim) (c : Clause) (source : String) : Guard := .all [
  .check "Selbständiger Schadensersatzanspruch betrifft gerade die gesicherte Verpflichtung und deren Verletzung"
    (d.key == c.key && d.penalty == c.penalty && !d.claim.isEmpty),
  premise "Ersatzanspruch ist wegen dieser Nichterfüllung oder dieser nicht gehörigen Erfüllung rechtlich begründet"
    d.independentlyOwed source]

structure Enforcement where
  clause : Clause
  breach : BreachHistory := {}
  demands : Record Demand := {}
  acceptance : Record Acceptance := {}
  damages : Option DamageClaim := none
  deriving Repr

def Enforcement.nonperformance (f : Enforcement) (source : String) : Guard :=
  premise "Strafe wurde gerade für Nichterfüllung versprochen" (f.clause.trigger.test (· == .nonPerformance)) source

def Enforcement.improper (f : Enforcement) (source : String) : Guard :=
  premise "Strafe erfasst nicht gehörige Erfüllung einschließlich erfasster Verspätung"
    (f.clause.trigger.test (· == .improperPerformance)) source

def Enforcement.accepted (f : Enforcement) (through : Tick) (check : Acceptance → Guard := fun _ => .top) : Guard :=
  f.acceptance.guard "Annahme genau der Erfüllungsleistung" [acceptanceReservation]
    (fun a => .all [a.acceptedAt f.clause through, check a])

def Enforcement.withReservation (f : Enforcement) (through : Tick) : Guard :=
  .any [.deny (f.accepted through), f.accepted through (fun a => a.reserved f.clause)]

def Enforcement.atDemand (f : Enforcement) (source : String) (route : Tick → Guard) : Guard :=
  f.demands.guard "Wirksames Verlangen nach der konkreten Vertragsstrafe" [source] (fun d => .all [
    d.receipt f.clause f.clause.asOf source,
    match d.receivedAt with
    | none => premise "Verwirkung und Wahlwirkung zum rechtlich belegten Zugang" .unknown source
    | some received => .all [f.breach.forfeited f.clause received, route received]])

def Enforcement.nonMoneyDemand (f : Enforcement) : Guard := .all [
  premise "Für diesen Vorgang wurde eine andere Leistung als Geld als Vertragsstrafe versprochen"
    f.clause.medium.nonMoney nonMoneyDamageBar,
  f.atDemand nonMoneyDamageBar (fun t => .any [f.nonperformance alternativePenalty,
    .all [f.improper alongsidePerformance, f.withReservation t]])]

def Enforcement.performanceRules (f : Enforcement) : List (Branch String) :=
  let c := f.clause
  let now := c.asOf
  let forfeited := f.breach.forfeited c now
  let inLieu := Guard.all [f.nonperformance alternativePenalty, forfeited]
  let alongside := Guard.all [f.improper alongsidePerformance, forfeited]
  let demandedAt := f.demands.selected.bind (·.receivedAt)
  [finding "forfeited-penalty-may-be-claimed-in-lieu" (c.analogySources [alternativePenalty]) c.penalty
      "Die verwirkte Strafe kann anstelle der Erfüllung verlangt werden."
      inLieu,
   finding "demand-in-lieu-excludes-performance" (c.analogySources [exclusionByDemand]) c.key.duty
      "Der Erfüllungsanspruch ist seit dem wirksamen Verlangen nach der verwirkten Strafe ausgeschlossen."
      (f.atDemand exclusionByDemand (fun _ => f.nonperformance exclusionByDemand)) demandedAt,
   finding "penalty-in-addition-to-performance" (c.analogySources [alongsidePerformance, acceptanceReservation]) c.penalty
      "Die verwirkte Strafe kann neben der Erfüllung verlangt werden."
      (.all [alongside, f.withReservation now]),
   finding "accepted-performance-preserves-reserved-penalty" (c.analogySources [acceptanceReservation]) c.penalty
      "Der bei dieser Annahme wirksame Vorbehalt erhält die Forderbarkeit der verwirkten Strafe."
      (.all [alongside, f.accepted now (fun a => a.reserved c)]),
   finding "acceptance-without-reservation-bars-penalty" (c.analogySources [acceptanceReservation]) c.penalty
      "Nach dieser Annahme ohne wirksamen Vorbehalt kann die Vertragsstrafe aus § 341 für dieselbe Leistung nicht verlangt werden."
      (.all [alongside, f.accepted now (fun a => .deny (a.reserved c))]),
   finding "application-of-339-to-341-to-nonmoney-penalties" [nonMoneyAnalogy] c.penalty
      "Die Vorschriften über Verwirkung und Geltendmachung gelten entsprechend für die bezeichnete Strafleistung."
      (.all [c.effective nonMoneyAnalogy,
        premise "Abrede fällt als Strafe für Nichterfüllung oder nicht gehörige Erfüllung in die §§ 339 bis 341"
          c.trigger.ordinary nonMoneyAnalogy,
        premise "Die Strafe ist eine andere Leistung als Geld" c.medium.nonMoney nonMoneyAnalogy]),
   finding "nonmoney-penalty-demand-bars-damages" [nonMoneyDamageBar] c.key.duty
      "Seit dem Verlangen nach der verwirkten anderen Strafleistung ist der Schadensersatzanspruch in diesem Umfang ausgeschlossen."
      f.nonMoneyDemand demandedAt]

private def Enforcement.damageRulesAt (f : Enforcement) (level : Medium) (levelScope : Guard)
    (additionalSources : List String := []) : List (Branch String) :=
  let c := f.clause
  let scope := Guard.all [f.breach.forfeited c c.asOf,
    .any [f.nonperformance minimumDamage, .all [f.improper analogousDamages, f.withReservation c.asOf]]]
  let independent := match f.damages with
    | none => premise "Eigenständig begründeter einschlägiger Schadensersatzanspruch" .unknown minimumDamage
    | some d => d.granted c minimumDamage
  let minimum : String × Guard := match level with
    | .money cents => (s!"{cents} Cent verwirkte Geldstrafe bilden den Mindestbetrag dieses Schadens.", .top)
    | .nonmoney _ => match f.damages with
      | some d => (match d.legallyAssessedNonMoneyMinimum with
          | some minimum => s!"{minimum} Cent als eigenständig beurteilte Mindestbetragsfolge der nichtmonetären Abrede."
          | none => "Mindestschaden nach entsprechender eigenständiger Wertprüfung.",
        .all [premise "Rechtlich vorgeprüfte entsprechende Mindestbetragswirkung einer anderen Strafleistung"
          d.correspondingNonMoneyMinimum nonMoneyAnalogy,
          match d.legallyAssessedNonMoneyMinimum with
          | some value => .check "Gesondert bestätigter positiver Wert der Mindestbetragswirkung" (0 < value)
          | none => premise "Rechtlich bestätigter Mindestbetrag" .unknown minimumDamage])
      | none => ("Mindestschaden nach entsprechender eigenständiger Wertprüfung.",
          premise "Entsprechende Mindestbetragswirkung der anderen Strafleistung" .unknown nonMoneyAnalogy)
    | _ => ("Mindestbetrag des Schadens", premise "Art der verwirkten Strafleistung" .unknown minimumDamage)
  let unbarred := Guard.all [scope, independent, .deny f.nonMoneyDemand]
  let beyond := match f.damages with
    | none => premise "Beleg des über den Mindestbetrag hinausreichenden Schadens" .unknown additionalDamage
    | some d => premise "Geprüfter weiterer ersatzfähiger Schaden oberhalb des Mindestbetrags" d.beyondMinimum additionalDamage
  [finding "penalty-minimum-damage" ([minimumDamage, analogousDamages, nonMoneyDamageBar] ++ additionalSources) c.penalty
      minimum.1 (.all [unbarred, minimum.2, levelScope]),
   finding "further-damage-remains-claimable" ([additionalDamage, analogousDamages, nonMoneyDamageBar] ++ additionalSources) c.key.duty
      "Ein gesondert begründeter weiterer Schaden oberhalb des Mindestbetrags kann geltend gemacht werden."
      (.all [unbarred, minimum.2, beyond, levelScope]),
   finding "independent-damage-claim-without-penalty-minimum" [additionalDamage, analogousDamages, nonMoneyDamageBar] c.key.duty
      "Der selbständig begründete Schadensersatz bleibt von einer fehlenden Strafberechtigung nach der Annahme unberührt."
      (.all [c.named additionalDamage, f.improper analogousDamages, independent, .deny f.nonMoneyDemand])]

def Enforcement.damageRules (f : Enforcement) : List (Branch String) := f.damageRulesAt f.clause.medium .top

structure Commerce where
  commercialLawApplies : Evidence := .unknown
  promisorIsMerchant : Evidence := .unknown
  madeInOperationOfItsBusiness : Evidence := .unknown
  deriving Repr

def Commerce.barsReduction (c : Commerce) : Guard := .all [
  premise "§ 348 HGB ist auf dieses Strafversprechen zeitlich und sachlich anwendbar" c.commercialLawApplies courtReduction,
  premise "Versprechender war bei der Strafabrede Kaufmann" c.promisorIsMerchant courtReduction,
  premise "Strafversprechen gehört zum Betrieb gerade seines Handelsgewerbes" c.madeInOperationOfItsBusiness courtReduction]

structure Payment where
  receipt : LinkedEvent
  penaltyFullyDischarged : Evidence := .unknown
  deriving Repr

structure Proportionality where
  reviewed : LinkedEvent
  disproportionate : Evidence := .unknown
  allLegitimateInterests : Evidence := .unknown
  nonFinancialInterestsConsidered : Evidence := .unknown
  proper : Medium
  correctionAppropriate : Evidence := .unknown
  deriving Repr

def Medium.description : Medium → String
  | .money cents => s!"{cents} Cent"
  | .nonmoney what => what
  | .unknown | .disputed => "noch festzustellender Umfang"

def Medium.reducedFrom (new old : Medium) : Guard := match new, old with
  | .money now, .money previous => .check "Bezeichneter Betrag ist niedriger als die verwirkte Geldstrafe" (now < previous)
  | .nonmoney new, .nonmoney orig => .check "Konkreter geringerer Umfang der Strafleistung ist bezeichnet"
      (!new.isEmpty && new != orig)
  | .unknown, _ | _, .unknown => premise "Gesetzlich zulässiger, angemessener geringerer Umfang" .unknown courtReduction
  | .disputed, _ | _, .disputed => premise "Umfang der neuen oder bisherigen Strafleistung" .disputed courtReduction
  | _, _ => premise "Umstellung der Art der versprochenen Vertragsstrafe" .unknown courtReduction

structure ReductionJudgment where
  occurrence : LinkedEvent
  outcome : Medium
  deriving Repr

structure ReductionFacts where
  enforcement : Enforcement
  commerce : Commerce := {}
  petition : Record LinkedEvent := {}
  payments : Record Payment := {}
  proportionality : Record Proportionality := {}
  judgment : Record ReductionJudgment := {}
  deriving Repr

def ReductionFacts.paid (f : ReductionFacts) (time : Tick) (strict : Bool) : Guard :=
  let c := f.enforcement.clause
  f.payments.guard "Entrichtung gerade der verwirkten Strafe" [paidBar] (fun p => .all [
    p.receipt.bound c.key c.penalty c.asOf "Entrichtung der Strafe" paidBar,
    .check "Bezeichnete Strafe ist im Geltungszeitraum entrichtet" (c.agreedAt ≤ p.receipt.event.atTime),
    .check s!"Entrichtung t={p.receipt.event.atTime} fällt {if strict then "vor" else "bis"} t={time}"
      (if strict then p.receipt.event.atTime < time else p.receipt.event.atTime ≤ time),
    premise "Gerade diese Vertragsstrafe ist vollständig entrichtet" p.penaltyFullyDischarged paidBar])

def ReductionFacts.review (f : ReductionFacts) (time : Tick) (decision : Bool)
    (ordered : Medium → Guard := fun _ => .top) : Guard :=
  let c := f.enforcement.clause
  let timing := if decision && (f.paid time false).established && !(f.paid time true).established then
    premise "Zeitgleiche Entrichtung und Urteilswirkung: rechtliche Reihenfolge offen" .unknown paidBar
    else .deny (f.paid time false)
  .all [f.enforcement.breach.forfeited c time, .deny f.commerce.barsReduction, timing,
    f.petition.guard "Antrag des Schuldners auf gerichtliche Herabsetzung" [courtReduction] (fun p => .all [
      p.bound c.key c.penalty time "Wirksam gestellter Schuldnerantrag" courtReduction,
      .check "Antrag auf Herabsetzung liegt nicht vor der Strafabrede" (c.agreedAt ≤ p.event.atTime)]),
    f.proportionality.guard "Rechtlich einschlägige Verhältnismäßigkeitsprüfung" [courtReduction, relevantInterests]
      (fun r => .all [r.reviewed.bound c.key c.penalty time "Verhältnismäßigkeitsprüfung" courtReduction,
        .check "Verhältnismäßigkeit ist im Geltungszeitraum dieser Strafabrede beurteilt"
          (c.agreedAt ≤ r.reviewed.event.atTime),
        premise "Jedes rechtlich berechtigte Gläubigerinteresse wurde einbezogen"
          r.allLegitimateInterests relevantInterests,
        premise "Auch die berechtigten nichtvermögensrechtlichen Interessen wurden berücksichtigt"
          r.nonFinancialInterestsConsidered relevantInterests,
        premise "Verwirkte Strafe ist unverhältnismäßig hoch" r.disproportionate courtReduction,
        premise "Der beschriebene niedrigere Umfang ist rechtlich angemessen" r.correctionAppropriate courtReduction,
        r.proper.reducedFrom c.medium, ordered r.proper])]

def ReductionFacts.decision (f : ReductionFacts) : Guard :=
  let c := f.enforcement.clause
  f.judgment.guard "Wirksames Urteil zur Herabsetzung gerade dieser Strafe" [courtReduction] (fun j => .all [
    j.occurrence.bound c.key c.penalty c.asOf "Wirksames gerichtliches Urteil setzt diese Strafe herab" courtReduction,
    f.review j.occurrence.event.atTime true (fun amount =>
      if j.outcome == amount then .top else
        premise "Bezeugter Urteilsspruch und geprüfte Herabsetzung weichen in Betrag oder Umfang voneinander ab"
          .disputed courtReduction)])

def reductionRules (f : ReductionFacts) : List (Branch String) :=
  let c := f.enforcement.clause
  let time := c.asOf
  let forfeited := f.enforcement.breach.forfeited c time
  let amount := (f.proportionality.selected.map (·.proper.description)).getD "noch festzustellender Umfang"
  let decided := f.decision
  let decidedExtent := (f.judgment.selected.map (·.outcome.description)).getD "noch festzustellenden Umfang"
  [finding "all-legitimate-creditor-interests-required" [relevantInterests] c.penalty
      "Die Angemessenheitsprüfung berücksichtigt jedes berechtigte Interesse des Gläubigers einschließlich berechtigter nichtvermögensrechtlicher Interessen."
      (.all [forfeited, .deny f.commerce.barsReduction, .deny (f.paid time false)]),
   finding "judicial-reduction-available" [courtReduction, relevantInterests] c.penalty
      s!"Die festgestellten Voraussetzungen tragen eine gerichtliche Herabsetzung auf {amount}."
      (f.review time false),
   finding "judgment-effectively-reduces-penalty" [courtReduction, relevantInterests] c.penalty
      s!"Das wirksame gerichtliche Urteil setzt die Vertragsstrafe auf {decidedExtent} herab."
      decided (f.judgment.selected.map (·.occurrence.event.atTime)),
   finding "fully-paid-penalty-bars-later-reduction" [paidBar] c.penalty
      "Nach der belegten Entrichtung ist eine spätere Herabsetzung der Vertragsstrafe ausgeschlossen."
      (.all [forfeited, f.paid time false]) (f.payments.selected.map (·.receipt.event.atTime)),
   finding "commercial-penalty-excludes-section-343-reduction" [courtReduction] c.penalty
      "§ 348 HGB schließt die Herabsetzung dieser kaufmännischen Vertragsstrafe gerade auf Grundlage von § 343 BGB aus."
      (.all [forfeited, f.commerce.barsReduction])]

structure Dispute where
  objection : LinkedEvent
  madeBy : String
  saysObligationWasPerformed : Evidence := .unknown
  deriving Repr

def burdenRules (c : Clause) (d : Dispute) : List (Branch String) :=
  let challenged := Guard.all [c.named burden,
    d.objection.bound c.key c.penalty c.asOf "Bestreiten der Verwirkung im konkreten Streit" burden,
    .check "Die Einwendung wird nach der Strafabrede durch ihren Schuldner erhoben"
      (d.madeBy == c.key.liable && c.agreedAt ≤ d.objection.event.atTime),
    premise "Schuldner wendet ein, die gesicherte Verpflichtung erfüllt zu haben" d.saysObligationWasPerformed burden,
    premise "Streit betrifft gerade eine gesicherte Verpflichtung des Schuldners" c.trigger.ordinary burden]
  let omission := premise "Die gesicherte Verpflichtung besteht in einem Unterlassen" c.principalKind.omits burdenException
  [finding "debtor-bears-proof-of-alleged-performance" [burden, burdenException] c.penalty
      "Der Schuldner muss im konkret bezeichneten Streit die von ihm behauptete Erfüllung beweisen."
      (.all [challenged, .deny omission]) (some d.objection.event.atTime),
   finding "burden-rule-excepts-omission" [burdenException] c.penalty
      "Für die Unterlassungsverpflichtung greift diese spezielle Beweislast des Schuldners nicht."
      (.all [challenged, omission]) (some d.objection.event.atTime)]

private def Enforcement.ordinaryRules (f : Enforcement) : List (Branch String) :=
  f.clause.invalidityRules ++ f.breach.forfeitures f.clause f.clause.asOf ++ f.performanceRules

def Enforcement.rules (f : Enforcement) : List (Branch String) := f.ordinaryRules ++ f.damageRules

/-- Ein wirksamer Rechtsspruch ändert den Bezugsbetrag. Die Bewertung einer
    herabgesetzten anderen Strafleistung muss gesondert festgestellt werden. -/
def ReductionFacts.effectiveMedium (f : ReductionFacts) : Medium :=
  let decision := f.decision
  if decision.established then
    match f.judgment.selected with
    | some j => match j.outcome with | .money cents => .money cents | _ => .unknown
    | none => .unknown
  else if decision.established false then f.enforcement.clause.medium
  else .unknown

def ReductionFacts.rules (f : ReductionFacts) : List (Branch String) :=
  let decision := f.decision
  let amountScope := .any [decision, .deny decision]
  let damage := f.enforcement.damageRulesAt f.effectiveMedium amountScope [courtReduction]
  f.enforcement.ordinaryRules ++ damage ++ reductionRules f

end Penalty


namespace Examples

open PerformanceBreach.Examples (absentRecord recorded occurred)
open Penalty

def earnestKey : Key := ⟨"Vertrag E", "Geschuldete Leistung des Gebers", "Geber A", "Empfänger B"⟩
def debtKey : Key := ⟨"Vertrag K", "Geschuldete Hauptleistung L", "Schuldner S", "Gläubiger G"⟩

private def dated (key : Key) (instrument title : String) (time : Tick) : LinkedEvent :=
  ⟨key, instrument, occurred title time, .yes⟩

def aDeposit (title : String) (time : Tick) : LinkedEvent := dated earnestKey "Draufgabe D" title time

def aPenalty (title : String) (time : Tick) : LinkedEvent := dated debtKey "Versprechen P" title time

def earnest : Earnest.Facts := {
  key := earnestKey
  token := "Draufgabe D"
  asOf := 60
  applicableText := .yes
  given := aDeposit "Tatsächlich übergebene und angenommene Draufgabe" 10
  inConnectionWithConclusion := .yes
  effectiveContract := .yes
  giverOwesThisPerformance := .yes
  withdrawalFeeInDoubt := .yes
  accountForPerformance := ⟨.yes, .yes⟩
  fulfilment := absentRecord
  dissolution := absentRecord
  impossibility := absentRecord
  damages := absentRecord }

def fulfilledEarnest : Earnest.Facts := {
  earnest with
  accountForPerformance := ⟨.yes, .no⟩
  fulfilment := recorded (aDeposit "Tatsächliche Vertragserfüllung" 25) }

def ending : Earnest.Dissolution := ⟨aDeposit "Wirksame Wiederaufhebung des Vertrags" 25, .no⟩

def impossible : Earnest.Impossibility := ⟨aDeposit "Nachträgliche rechtserhebliche Unmöglichkeit" 20, .yes⟩

def loss : Earnest.LossClaim := ⟨aDeposit "Empfänger verlangt eigenen Schadensersatz wegen Nichterfüllung" 30,
  earnestKey.beneficiary, .yes, ⟨.yes, .yes⟩, absentRecord⟩

def lossAlreadyPaid : Earnest.LossClaim := {
  loss with
  account := ⟨.yes, .no⟩
  settlement := recorded (aDeposit "Tatsächliche Zahlung des geschuldeten Schadensersatzes" 40) }

def clause : Clause := {
  key := debtKey
  penalty := "Versprechen P"
  agreedAt := 4
  asOf := 60
  applicableText := .yes
  made := .yes
  otherwiseEffective := .yes
  principalDutyExists := .yes
  principalInvalidByLaw := .no
  trigger := .nonPerformance
  principalKind := .positive
  medium := .money 10000 }

def linkedDefault : LinkedDefault := {
  key := debtKey
  review := { PerformanceBreach.Examples.standard with
    obligation := debtKey.duty
    creditor := debtKey.beneficiary
    debtor := debtKey.liable
    asOf := 25
    delay := { PerformanceBreach.Examples.noDelayTrigger with reminder := recorded (occurred "Mahnung zu L" 25) } }
  concernsThisDuty := .yes
  startsAtReview := .yes }

def actionable : Enforcement := {
  clause
  breach := ⟨recorded linkedDefault, absentRecord, absentRecord⟩
  demands := absentRecord
  acceptance := absentRecord }

def omissionCase : Enforcement := {
  actionable with
  clause := { clause with principalKind := .omission }
  breach := ⟨absentRecord, recorded ⟨aPenalty "Zuwiderhandlung des Schuldners" 22, .yes⟩, absentRecord⟩ }

def claimPenalty : Demand := ⟨aPenalty "Gläubiger verlangt bei t30 die Strafe" 30,
  debtKey.beneficiary, debtKey.liable, some 35, .yes⟩

def damages : DamageClaim := {
  key := debtKey
  penalty := clause.penalty
  claim := "Schadensersatz H für diese Verletzung"
  independentlyOwed := .yes
  beyondMinimum := .yes }

def monetaryChoice : Enforcement := {
  actionable with demands := recorded claimPenalty, damages := some damages }

def improper : Enforcement := { actionable with clause := { clause with trigger := .improperPerformance }, damages := some damages }

def performanceAccepted : Acceptance := ⟨aPenalty "Annahme der verspäteten Erfüllung" 40, absentRecord, .no⟩

def reserved : Acceptance := {
  performanceAccepted with
  reservation := recorded (aPenalty "Bei der Annahme wirksam erklärter Vorbehalt" 40)
  reservationMaintainedAtAcceptance := .yes }

def nonmoney : Enforcement := {
  monetaryChoice with
  clause := { clause with medium := .nonmoney "Übergabe des bezeichneten Geräts als Strafe" }
  damages := some { damages with correspondingNonMoneyMinimum := .yes, legallyAssessedNonMoneyMinimum := some 8500 } }

def nonmerchant : Commerce := ⟨.yes, .no, .unknown⟩

def commercial : Commerce := ⟨.yes, .yes, .yes⟩

def fullPayment : Payment := ⟨aPenalty "Vollständige Entrichtung der Strafe" 37, .yes⟩

def proportionality : Proportionality := ⟨aPenalty "Vollständige rechtliche Verhältnismäßigkeitsprüfung" 33,
  .yes, .yes, .yes, .money 2500, .yes⟩

def reduction : ReductionFacts := {
  enforcement := actionable
  commerce := nonmerchant
  petition := recorded (aPenalty "Wirksamer Antrag des Schuldners auf Herabsetzung" 29)
  payments := absentRecord
  proportionality := recorded proportionality
  judgment := absentRecord }

def judgment : ReductionJudgment := ⟨aPenalty "Wirksames Urteil reduziert die Strafe" 42, .money 2500⟩

def paidAfterJudgment : Payment := ⟨aPenalty "Nach dem Urteil entrichtete Strafe" 44, .yes⟩

def autonomous : Enforcement := {
  actionable with
  clause := { clause with trigger := .actionOnly, principalDutyExists := .unknown, principalKind := .unknown }
  breach := ⟨absentRecord, absentRecord, recorded (aPenalty "Eigenständig festgestellte Strafbedingung" 22)⟩ }

def objection : Dispute := ⟨aPenalty "Bestreiten der Verwirkung unter Hinweis auf Erfüllung" 35, debtKey.liable, .yes⟩

def status (rules : List (Branch String)) (id : String) : Option Evidence :=
  (rules.find? (·.id == id)).map fun branch =>
    if branch.supported then .yes else if branch.guard.established false then .no else .unknown

def timeOf (rules : List (Branch String)) (id : String) : Option Tick :=
  (rules.find? (fun branch => branch.id == id && branch.supported)).bind (·.eventAt)

set_option maxHeartbeats 3200000

theorem depositIndicatesConclusionWithoutDecidingValidity :
    status ({ earnest with effectiveContract := .unknown : Earnest.Facts }).rules "earnest-sign-of-conclusion" = some .yes ∧
    status ({ earnest with effectiveContract := .unknown : Earnest.Facts }).rules "earnest-credit-to-giver-performance" = some .unknown ∧
    status earnest.rules "earnest-not-withdrawal-fee-in-doubt" = some .yes ∧
    status ({ earnest with withdrawalFeeInDoubt := .no : Earnest.Facts }).rules "earnest-not-withdrawal-fee-in-doubt" = some .no ∧
    status ({ earnest with inConnectionWithConclusion := .no : Earnest.Facts }).rules "earnest-sign-of-conclusion" = some .no := by decide

theorem depositAccountingDependsOnPerformanceAndDissolution :
    status earnest.rules "earnest-credit-to-giver-performance" = some .yes ∧
    timeOf fulfilledEarnest.rules "uncreditable-earnest-return-on-performance" = some 25 ∧
    status ({ fulfilledEarnest with fulfilment := absentRecord : Earnest.Facts }).rules
      "uncreditable-earnest-return-on-performance" = some .no ∧
    timeOf ({ earnest with dissolution := recorded ending : Earnest.Facts }).rules "earnest-return-on-dissolution" = some 25 ∧
    status ({ earnest with dissolution := recorded { ending with giverCausedCulpably := .yes } : Earnest.Facts }).rules
      "earnest-return-on-dissolution-displaced" = some .yes ∧
    status ({ earnest with dissolution := recorded { ending with giverCausedCulpably := .unknown } : Earnest.Facts }).rules
      "earnest-return-on-dissolution" = some .unknown := by decide

theorem depositDamageAccountingPreservesFaultAndActualPayment :
    status ({ earnest with impossibility := recorded impossible : Earnest.Facts }).rules
      "earnest-retained-for-attributable-impossibility" = some .yes ∧
    status ({ earnest with impossibility := recorded { impossible with giverResponsible := .no } : Earnest.Facts }).rules
      "earnest-retained-for-attributable-impossibility" = some .no ∧
    status ({ earnest with impossibility := recorded impossible, damages := recorded loss : Earnest.Facts }).rules
      "earnest-credited-to-nonperformance-damages" = some .yes ∧
    status ({ earnest with impossibility := recorded impossible, damages := recorded { loss with requestedBy := earnestKey.liable } : Earnest.Facts }).rules
      "earnest-credited-to-nonperformance-damages" = some .no ∧
    timeOf ({ earnest with impossibility := recorded impossible, damages := recorded lossAlreadyPaid : Earnest.Facts }).rules
      "earnest-returned-when-damages-paid" = some 40 ∧
    status ({ earnest with impossibility := recorded impossible, damages := recorded lossAlreadyPaid : Earnest.Facts }).rules
      "earnest-retention-effective-under-current-account" = some .no := by decide

theorem penaltyStartsWithMatchingDefaultOrOmissionViolation :
    timeOf actionable.rules "penalty-forfeited-on-debtor-default" = some 25 ∧
    status ({ actionable with breach := { actionable.breach with defaults := recorded { linkedDefault with
      review := { linkedDefault.review with creditor := "Fremder Gläubiger" } } } : Enforcement }).rules
      "penalty-forfeited-on-debtor-default" = some .no ∧
    status ({ actionable with breach := { actionable.breach with defaults := recorded { linkedDefault with startsAtReview := .unknown } } : Enforcement }).rules
      "penalty-forfeited-on-debtor-default" = some .unknown ∧
    timeOf omissionCase.rules "penalty-forfeited-on-omission-violation" = some 22 ∧
    status ({ omissionCase with breach := { omissionCase.breach with prohibited := absentRecord } : Enforcement }).rules
      "penalty-forfeited-on-omission-violation" = some .no := by decide

theorem choiceFollowsEffectiveRequestOfTheForfeitedPenalty :
    status actionable.rules "forfeited-penalty-may-be-claimed-in-lieu" = some .yes ∧
    status actionable.rules "demand-in-lieu-excludes-performance" = some .no ∧
    timeOf monetaryChoice.rules "demand-in-lieu-excludes-performance" = some 35 ∧
    status ({ monetaryChoice with demands := recorded { claimPenalty with receivedAt := some 61 } : Enforcement }).rules
      "demand-in-lieu-excludes-performance" = some .no ∧
    status ({ monetaryChoice with demands := recorded { claimPenalty with recipient := "Fremde Person" } : Enforcement }).rules
      "demand-in-lieu-excludes-performance" = some .no ∧
    status ({ improper with demands := recorded claimPenalty : Enforcement }).rules
      "demand-in-lieu-excludes-performance" = some .no := by decide

theorem damagesNeedTheirOwnBasisAndTheCorrectPenaltyChoice :
    status monetaryChoice.rules "penalty-minimum-damage" = some .yes ∧
    status monetaryChoice.rules "further-damage-remains-claimable" = some .yes ∧
    status ({ monetaryChoice with damages := some { damages with independentlyOwed := .no } : Enforcement }).rules
      "penalty-minimum-damage" = some .no ∧
    status improper.rules "penalty-minimum-damage" = some .yes ∧
    status nonmoney.rules "application-of-339-to-341-to-nonmoney-penalties" = some .yes ∧
    timeOf nonmoney.rules "nonmoney-penalty-demand-bars-damages" = some 35 ∧
    status nonmoney.rules "penalty-minimum-damage" = some .no ∧
    status ({ nonmoney with demands := absentRecord : Enforcement }).rules "penalty-minimum-damage" = some .yes := by decide

theorem acceptanceRequiresATimelyReservation :
    status improper.rules "penalty-in-addition-to-performance" = some .yes ∧
    status ({ improper with acceptance := recorded performanceAccepted : Enforcement }).rules "acceptance-without-reservation-bars-penalty" = some .yes ∧
    status ({ improper with acceptance := recorded performanceAccepted : Enforcement }).rules "penalty-minimum-damage" = some .no ∧
    status ({ improper with acceptance := recorded performanceAccepted : Enforcement }).rules
      "independent-damage-claim-without-penalty-minimum" = some .yes ∧
    status ({ improper with acceptance := recorded reserved : Enforcement }).rules "accepted-performance-preserves-reserved-penalty" = some .yes ∧
    status ({ improper with acceptance := recorded { reserved with reservation := recorded (aPenalty "Erst nach der Annahme mitgeteilter Vorbehalt" 41) } : Enforcement }).rules
      "penalty-in-addition-to-performance" = some .no ∧
    status ({ improper with acceptance := recorded { reserved with reservationMaintainedAtAcceptance := .unknown } : Enforcement }).rules
      "penalty-in-addition-to-performance" = some .unknown := by decide

theorem reductionNeedsDisproportionalityAndEachLegitimateInterest :
    status (reductionRules reduction) "judicial-reduction-available" = some .yes ∧
    status (reductionRules reduction) "judgment-effectively-reduces-penalty" = some .no ∧
    timeOf (reductionRules { reduction with judgment := recorded judgment }) "judgment-effectively-reduces-penalty" = some 42 ∧
    status (reductionRules { reduction with judgment := recorded { judgment with outcome := .money 3500 } })
      "judgment-effectively-reduces-penalty" = some .unknown ∧
    status (reductionRules { reduction with petition := absentRecord }) "judicial-reduction-available" = some .no ∧
    status (reductionRules { reduction with proportionality := recorded { proportionality with nonFinancialInterestsConsidered := .unknown } })
      "judicial-reduction-available" = some .unknown ∧
    status (reductionRules { reduction with commerce := commercial }) "commercial-penalty-excludes-section-343-reduction" = some .yes ∧
    status (reductionRules { reduction with commerce := commercial }) "judicial-reduction-available" = some .no := by decide

set_option maxRecDepth 8192 in
theorem moneyMinimumUsesTheAmountSetByEffectiveJudgment :
    (({ reduction with enforcement := monetaryChoice, judgment := recorded judgment } : ReductionFacts).effectiveMedium == .money 2500) = true ∧
    status ({ reduction with enforcement := monetaryChoice, judgment := recorded judgment } : ReductionFacts).rules
      "penalty-minimum-damage" = some .yes ∧
    status ({ reduction with enforcement := monetaryChoice, judgment := {} } : ReductionFacts).rules
      "penalty-minimum-damage" = some .unknown := by decide

theorem paymentBarsLaterJudgmentAndLeavesEarlierJudgmentEffective :
    timeOf (reductionRules { reduction with payments := recorded fullPayment, judgment := recorded judgment })
      "fully-paid-penalty-bars-later-reduction" = some 37 ∧
    status (reductionRules { reduction with payments := recorded fullPayment, judgment := recorded judgment })
      "judgment-effectively-reduces-penalty" = some .no ∧
    timeOf (reductionRules { reduction with payments := recorded paidAfterJudgment, judgment := recorded judgment })
      "judgment-effectively-reduces-penalty" = some 42 ∧
    status (reductionRules { reduction with payments := recorded { fullPayment with penaltyFullyDischarged := .no } })
      "judicial-reduction-available" = some .yes ∧
    status (reductionRules { reduction with payments := recorded ⟨aPenalty "Zeitgleiche Entrichtung" 42, .yes⟩, judgment := recorded judgment })
      "judgment-effectively-reduces-penalty" = some .unknown := by decide

theorem autonomousPenaltyCanBeReducedWithoutTheStatutoryDefaultRoute :
    status autonomous.rules "independent-penalty-qualifies-for-reduction-review" = some .yes ∧
    status autonomous.rules "penalty-forfeited-on-debtor-default" = some .no ∧
    status (reductionRules { reduction with enforcement := autonomous }) "judicial-reduction-available" = some .yes ∧
    status (reductionRules { reduction with enforcement := { autonomous with
      clause := { autonomous.clause with trigger := .omissionOnly } } }) "judicial-reduction-available" = some .yes := by decide

theorem legalInvalidityTransfersButKnowledgeDoesNotRescueTheClause :
    status ({ actionable with clause := { clause with principalInvalidByLaw := .yes, partiesKnewInvalidity := .yes } : Enforcement }).rules
      "penalty-invalid-despite-known-principal-invalidity" = some .yes ∧
    status ({ actionable with clause := { clause with principalInvalidByLaw := .yes, partiesKnewInvalidity := .no } : Enforcement }).rules
      "penalty-invalid-with-principal-promise" = some .yes ∧
    status ({ actionable with clause := { clause with principalInvalidByLaw := .yes } : Enforcement }).rules
      "penalty-forfeited-on-debtor-default" = some .no ∧
    status ({ actionable with clause := { clause with principalInvalidByLaw := .unknown } : Enforcement }).rules
      "penalty-invalid-with-principal-promise" = some .unknown := by decide

theorem burdenIsForTheAssertionOfPerformanceAndHasAnOmissionException :
    status (burdenRules clause objection) "debtor-bears-proof-of-alleged-performance" = some .yes ∧
    status (burdenRules clause { objection with saysObligationWasPerformed := .no }) "debtor-bears-proof-of-alleged-performance" = some .no ∧
    status (burdenRules { clause with principalKind := .omission } objection) "debtor-bears-proof-of-alleged-performance" = some .no ∧
    status (burdenRules { clause with principalKind := .omission } objection) "burden-rule-excepts-omission" = some .yes := by decide

private def demo (id description : String) (time : Tick) (rules : List (Branch String))
    (issues : List String := []) : PackageCase :=
  ⟨"ecp-" ++ id, description, rules, some time, [], issues⟩

private def earnestCase (id description : String) (f : Earnest.Facts) : PackageCase := demo id description f.asOf f.rules

private def penaltyCase (id description : String) (f : Enforcement) : PackageCase := demo id description f.clause.asOf f.rules

private def reductionCase (id description : String) (f : ReductionFacts) : PackageCase :=
  demo id description f.enforcement.clause.asOf f.rules

private def burdenCase (id description : String) (c : Clause) (d : Dispute) : PackageCase :=
  demo id description c.asOf (burdenRules c d)

def cases : List PackageCase := [
  earnestCase "earnest-sign" "Die als Draufgabe tatsächlich geleistete Sache gilt als Zeichen des Vertragsschlusses. Die Wirksamkeit des Vertrags bleibt offen."
    { earnest with effectiveContract := .unknown },
  earnestCase "earnest-other-transfer" "Der Gegenstand wurde unabhängig vom Vertragsschluss gegeben."
    { earnest with inConnectionWithConclusion := .no },
  earnestCase "earnest-withdrawal-fee" "Der Fall trägt für die Draufgabe eine verbindliche Regelung zur Rücktrittsvergütung. Der Zweifelsfall ist ausdrücklich ausgeschlossen."
    { earnest with withdrawalFeeInDoubt := .no },
  earnestCase "earnest-credit" "Die als Draufgabe erbrachte Leistung kann im belegten Zweifelsfall auf die Schuld des Gebers angerechnet werden." earnest,
  earnestCase "earnest-return-on-performance" "Die Draufgabe kann nach dem bezeugten Leistungszuschnitt nicht angerechnet werden. Der Vertrag wird bei t25 erfüllt." fulfilledEarnest,
  earnestCase "earnest-before-performance" "Eine Anrechnung ist rechtlich ausgeschlossen. Die Erfüllung des Vertrags wird in der vollständigen Akte nicht festgestellt."
    { fulfilledEarnest with fulfilment := absentRecord },
  earnestCase "earnest-return-on-ending" "Der Vertrag wird bei t25 wirksam wieder aufgehoben. Der Geber verschuldet die Aufhebung nicht."
    { earnest with dissolution := recorded ending },
  earnestCase "earnest-keep-for-faulty-ending" "Der Geber verschuldet die wirksame Wiederaufhebung. Dieser Beleg trägt das Behaltendürfen und verdrängt die Rückgabe nach § 337 Abs. 2."
    { earnest with dissolution := recorded { ending with giverCausedCulpably := .yes } },
  earnestCase "earnest-faulty-ending-open" "Die Wiederaufhebung ist wirksam. Ob der Geber sie verschuldet hat, bleibt offen."
    { earnest with dissolution := recorded { ending with giverCausedCulpably := .unknown } },
  earnestCase "earnest-keep-for-impossibility" "Die vom Geber geschuldete Leistung wird bei t20 aus einem von ihm zu vertretenden Umstand unmöglich."
    { earnest with impossibility := recorded impossible },
  earnestCase "earnest-impossibility-without-responsibility" "Bei t20 wird die geschuldete Leistung ohne Verantwortlichkeit des Gebers unmöglich."
    { earnest with impossibility := recorded { impossible with giverResponsible := .no } },
  earnestCase "earnest-account-for-damages" "Bei wirksamer Schadensersatzforderung des Empfängers ist die zunächst zurückbehaltene Draufgabe auf den Schaden anrechenbar."
    { earnest with impossibility := recorded impossible, damages := recorded loss },
  earnestCase "earnest-damages-return-while-paid" "Anrechnung auf den geschuldeten Schadensersatz ist ausgeschlossen. Der Empfänger erhält tatsächlichen Ersatz bei t40 und muss die Draufgabe zurückgeben."
    { earnest with impossibility := recorded impossible, damages := recorded lossAlreadyPaid },
  earnestCase "earnest-damages-return-before-payment" "Der Schadensersatz ist geschuldet und begehrt. Die tatsächliche Ersatzleistung steht bei fehlender Anrechenbarkeit noch aus."
    { earnest with impossibility := recorded impossible, damages := recorded { lossAlreadyPaid with settlement := absentRecord } },
  penaltyCase "forfeiture-default" "Die Mahnung trifft bei t25 zu. Die § 286-Akte beantwortet den Eintritt des Verzugs für genau diesen Schuldner und diese Leistung." actionable,
  penaltyCase "forfeiture-default-open-start" "Die Akte belegt einen Verzugszustand bei ihrer Prüfung. Der Eintrittszeitpunkt für die Vertragsstrafe ist offen."
    { actionable with breach := { actionable.breach with defaults := recorded { linkedDefault with startsAtReview := .unknown } } },
  penaltyCase "forfeiture-default-other-duty" "Die § 286-Akte gehört zu einer anderen konkret bezeichneten Verpflichtung."
    { actionable with breach := { actionable.breach with defaults := recorded { linkedDefault with review := { linkedDefault.review with obligation := "Andere Verpflichtung L2" } } } },
  penaltyCase "forfeiture-omission" "Der Schuldner ist für die bei t22 belegte Zuwiderhandlung gegen seine Unterlassungsverpflichtung verantwortlich." omissionCase,
  penaltyCase "forfeiture-omission-open-fault" "Die Zuwiderhandlung ist belegt. Verantwortlichkeit nach der einschlägigen Regel bleibt offen."
    { omissionCase with breach := { omissionCase.breach with prohibited := recorded ⟨aPenalty "Zuwiderhandlung" 22, .unknown⟩ } },
  penaltyCase "choose-penalty" "Wegen Nichterfüllung ist die Strafe verwirkt. Der Gläubiger hat sie noch nicht verlangt." actionable,
  penaltyCase "election-effective" "Der Gläubiger verlangt bei t30 die Strafe. Der wirksame Zugang beim Schuldner fällt auf t35." monetaryChoice,
  penaltyCase "election-future" "Die Erklärung bei t30 erreicht den Schuldner erst nach dem Bewertungszeitpunkt t60."
    { monetaryChoice with demands := recorded { claimPenalty with receivedAt := some 61 } },
  penaltyCase "election-wrong-recipient" "Die Erklärung wird einer nicht als Schuldner beteiligten Person zugeordnet."
    { monetaryChoice with demands := recorded { claimPenalty with recipient := "Andere Person" } },
  penaltyCase "minimum-money" "Eine verwirkte Geldstrafe und ein selbständig begründeter Nichterfüllungsschaden sind belegt."
    monetaryChoice,
  penaltyCase "minimum-money-no-damage" "Die Strafe ist verwirkt. Ein eigenständiger Schadensersatzanspruch wurde ausdrücklich verneint."
    { monetaryChoice with damages := some { damages with independentlyOwed := .no } },
  penaltyCase "alongside-and-minimum" "Die Strafe wurde auch für Verspätung versprochen. Annahme der Erfüllungsleistung ist noch nicht erfolgt und der unabhängige Schaden ist belegt."
    improper,
  penaltyCase "accept-without-reservation" "Der Gläubiger nimmt die verspätete Erfüllung bei t40 ohne Vorbehalt an. Der selbständige Schadensersatz ist weiterhin belegt."
    { improper with acceptance := recorded performanceAccepted },
  penaltyCase "accept-with-reservation" "Der Gläubiger bringt bei der Annahme wirksam zum Ausdruck, dass er die Strafe vorbehält."
    { improper with acceptance := recorded reserved },
  penaltyCase "accept-very-late-reservation" "Die Erfüllungsleistung wird bei t40 angenommen. Der erklärte Vorbehalt wird erst bei t41 mitgeteilt."
    { improper with acceptance := recorded { reserved with reservation := recorded (aPenalty "Verspäteter Vorbehalt" 41) } },
  penaltyCase "accept-reservation-open" "Eine Erklärung ist belegt. Ihre Wirksamkeit als Vorbehalt bei der Annahme ist ungeklärt."
    { improper with acceptance := recorded { reserved with reservationMaintainedAtAcceptance := .unknown } },
  penaltyCase "nonmoney-wahl" "Als Strafe ist die Übergabe eines anderen Gegenstands vereinbart. Der Gläubiger verlangt diese Leistung wirksam bei t35."
    nonmoney,
  penaltyCase "nonmoney-valuation" "Die andere Strafleistung wurde noch nicht verlangt. Die entsprechende Mindestbetragswirkung ist als eigenständige rechtliche Beurteilung vorgegeben."
    { nonmoney with demands := absentRecord },
  reductionCase "reduction-request" "Ein Schuldner beantragt die Herabsetzung. Die Strafe ist unverhältnismäßig hoch und ein angemessener geringerer Betrag ist festgestellt."
    reduction,
  reductionCase "reduction-judgment" "Das wirksame Urteil bei t42 setzt die Strafe auf den angemessenen geringeren Betrag herab."
    { reduction with judgment := recorded judgment },
  reductionCase "reduction-amount-mismatch" "Der vorbewertete angemessene Betrag und der Betrag des eingereichten Urteilsspruchs sind verschieden."
    { reduction with judgment := recorded { judgment with outcome := .money 3500 } },
  reductionCase "reduction-minimum-after-judgment" "Das wirksame Herabsetzungsurteil bestimmt den Geldbetrag der Vertragsstrafe. Für den unabhängig begründeten Schadensersatz gilt der geminderte Mindestbetrag."
    { reduction with enforcement := monetaryChoice, judgment := recorded judgment },
  reductionCase "reduction-no-petition" "Unbillige Höhe ist belegt. Der Schuldner stellte ausweislich vollständiger Akte keinen Antrag."
    { reduction with petition := absentRecord },
  reductionCase "reduction-interests-open" "Die Prüfung der berechtigten nichtvermögensrechtlichen Interessen bleibt offen."
    { reduction with proportionality := recorded { proportionality with nonFinancialInterestsConsidered := .unknown } },
  reductionCase "reduction-merchant" "Der Strafe unterworfene Kaufmann versprach sie im Betrieb seines Handelsgewerbes. § 348 HGB sperrt die Herabsetzung nach § 343."
    { reduction with commerce := commercial },
  reductionCase "reduction-paid-before" "Die belegte vollständige Entrichtung bei t37 liegt vor dem gerichtlichen Urteil bei t42."
    { reduction with payments := recorded fullPayment, judgment := recorded judgment },
  reductionCase "reduction-paid-after" "Wirksames Urteil bei t42. Die Strafe wird erst bei t44 vollständig entrichtet."
    { reduction with payments := recorded paidAfterJudgment, judgment := recorded judgment },
  reductionCase "reduction-partly-paid" "Ein Teil der Strafe ist bezahlt. Die vollständige Entrichtung ist ausdrücklich verneint."
    { reduction with payments := recorded { fullPayment with penaltyFullyDischarged := .no } },
  reductionCase "reduction-standalone" "Eine selbständige Strafe knüpft an die belegte Vornahme einer Handlung an. Das Gericht prüft die Herabsetzung nach § 343 Abs. 2."
    { reduction with enforcement := autonomous },
  reductionCase "reduction-standalone-omission" "Eine selbständige Strafe knüpft außerhalb der §§ 339 und 342 an das bezeugte Unterlassen einer Handlung an."
    { reduction with enforcement := { autonomous with clause := { autonomous.clause with trigger := .omissionOnly } } },
  penaltyCase "invalid-known" "Die gesetzliche Unwirksamkeit des Hauptversprechens und die Kenntnis beider Parteien von der Unwirksamkeit sind belegt."
    { actionable with clause := { clause with principalDutyExists := .no, principalInvalidByLaw := .yes, partiesKnewInvalidity := .yes } },
  penaltyCase "invalid-unaware" "Das Hauptversprechen ist gesetzlich unwirksam. Die Vertragschließenden hatten davon keine Kenntnis."
    { actionable with clause := { clause with principalDutyExists := .no, principalInvalidByLaw := .yes, partiesKnewInvalidity := .no } },
  penaltyCase "invalidity-open" "Ob das Hauptversprechen gesetzlich unwirksam ist, bleibt nach den Rechtsbefunden offen."
    { actionable with clause := { clause with principalDutyExists := .unknown, principalInvalidByLaw := .unknown } },
  burdenCase "burden-performance" "Der Schuldner bestreitet die Verwirkung mit der Behauptung tatsächlicher Erfüllung der bezeichneten Hauptverpflichtung."
    clause objection,
  burdenCase "burden-other-defense" "Der Schuldner bestreitet die Verwirkung aus einem anderen Grund."
    clause { objection with saysObligationWasPerformed := .no },
  burdenCase "burden-omission" "Der Schuldner bestreitet die Zuwiderhandlung gegen die geschuldete Unterlassung."
    { clause with principalKind := .omission } objection]

end Examples

def package : Package :=
  ⟨"earnest-and-contractual-penalty", "Draufgabe und Vertragsstrafe nach §§ 336–345 BGB", Examples.cases⟩

end GermanLegalLean.BGB.EarnestAndContractualPenalty
