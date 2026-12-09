import GermanLegalLean.Statutes.BGB.MortgageEstablishmentAndScope

namespace GermanLegalLean.BGB.MortgageProtection

open AvoidanceGrounds (Moment Observation)
open FindCompletion (Deadline)
open MortgageEstablishmentAndScope (ActiveSecurity MortgageRef EncumberedChattel Money chattelScopeRules)

abbrev remedyPeriodSource := "bgb.1133.1.reasonable-cure-period"
abbrev satisfactionSource := "bgb.1133.2.immediate-satisfaction-after-period"
abbrev improvementSource := "bgb.1133.2.improvement-removes-danger"
abbrev replacementMortgageSource := "bgb.1133.2.another-mortgage-removes-danger"
abbrev discountSource := "bgb.1133.3.discount-for-interest-free-undue-claim"
abbrev injunctionSource := "bgb.1134.1.1.injunction-against-interference"
abbrev courtMeasuresSource := "bgb.1134.2.1.court-measures-on-request"
abbrev omittedProtectionSource := "bgb.1134.2.2.court-measures-for-omitted-protection"
abbrev accessoryDamageSource := "bgb.1135.1.deterioration-of-encumbered-accessory"
abbrev accessoryRemovalSource := "bgb.1135.1.improper-removal-of-encumbered-accessory"
abbrev noSalePromiseSource := "bgb.1136.1.owner-nonalienation-promise-void"
abbrev noEncumbrancePromiseSource := "bgb.1136.1.owner-nonencumbrance-promise-void"

private def premise (label : String) (value : Evidence) (refs : List String) : Guard := .fact label value refs
private def openFact (label : String) (refs : List String) : Guard := premise label .unknown refs
private def branch (id : String) (refs : List String) (subject outcome : String) (guard : Guard)
    (event : Observation := .unknown) : Branch String := ⟨id, refs, subject, outcome, guard, event.when?.bind Moment.tick?⟩

private def ordered (earlier later : Observation) (strict : Bool) (refs : List String) : Guard :=
  let label := if strict then "Vorgang geht dem Bezugsvorgang voraus" else "Vorgang liegt spätestens beim Bezugsvorgang vor"
  match earlier, later with
  | .occurred a, .occurred b =>
    if strict && a.noLaterThan b && b.noLaterThan a then openFact (label ++ ". Reihenfolge bei gleicher Zeitmarke ist offen") refs
    else .check label (a.noLaterThan b)
  | .disputed, _ | _, .disputed => premise label .disputed refs
  | .absent, _ | _, .absent => premise label .no refs
  | _, _ => openFact label refs

inductive RiskObject where
  | land (id : String)
  | accessoryDeteriorates (item : EncumberedChattel) (coverageContinuesAtIncident : Evidence)
  | accessoryRemovedImproperly (item : EncumberedChattel) (coverageContinuesAtIncident : Evidence)
      (contraryToOrdinaryManagement : Evidence)
  | unknown | disputed
  deriving Repr

private def accessoryCovered (s : ActiveSecurity) (a : EncumberedChattel) (incident : Observation)
    (continues : Evidence) (source : String) : Guard :=
  let refs := [source, MortgageEstablishmentAndScope.accessorySource]
  .all [(match (chattelScopeRules s a).find? (·.id == "1120-owner-acquired-accessory-covered") with
    | some result => result.guard
    | none => openFact "Anfängliche Haftung des konkret bezeichneten Zubehörs im § 1120-Ausschnitt" refs),
    ordered a.attachedSince incident false refs,
    premise "Das identische Zubehörstück unterlag dem konkreten Hypothekenhaftungsverband auch am maßgeblichen Vorgang"
      continues refs]

private def RiskObject.observedSubject (s : ActiveSecurity) (object : RiskObject) (incident : Observation) : Guard :=
  match object with
  | .land id => .check "Wirkung betrifft das mit dieser Hypothek belastete Grundstück" (id == s.mortgage.land.id)
  | .accessoryDeteriorates item continues => accessoryCovered s item incident continues accessoryDamageSource
  | .accessoryRemovedImproperly item continues improper => .all [accessoryCovered s item incident continues accessoryRemovalSource,
      premise "Entfernen genau dieses Zubehörs widerspricht ordnungsmäßiger Wirtschaft" improper [accessoryRemovalSource]]
  | .unknown => openFact "Betroffenes Grundstück oder ihm zugeordnetes Zubehör im Sinne von § 1135" [remedyPeriodSource]
  | .disputed => premise "Von der Einwirkung betroffenes Objekt ist streitig" .disputed [remedyPeriodSource]

inductive Interference where
  | ownerAct (actor : String) (verified : Evidence)
  | thirdPartyAct (actor : String) (verified : Evidence)
  | ownerOmitsProtectionAgainstThird (third : String) (precautionRequiredAndOmitted : Evidence)
  | ownerOmitsProtectionAgainstDamage (precautionRequiredAndOmitted : Evidence)
  | noKnownActor | unknown | disputed
  deriving Repr

structure Hazard where
  id : String
  mortgage : String
  land : String
  subject : RiskObject
  incident : Observation := .unknown
  activeHypothecAtIncident : Evidence := .unknown
  actualDeterioration : Evidence := .unknown
  actualDangerCausallyEstablished : Evidence := .unknown
  threatenedDeteriorationCausallyEstablished : Evidence := .unknown
  threatStillCallsForProtection : Evidence := .unknown
  interference : Interference := .unknown
  deriving Repr

private def Hazard.context (h : Hazard) (s : ActiveSecurity) (ref : String) : Guard := .all [s.guard,
  .check "Gefährdungsakte gehört zu genau dieser Hypothek und diesem Grundstück"
    (!h.id.isEmpty && h.mortgage == s.mortgage.id && h.land == s.mortgage.land.id),
  h.incident.seen s.mortgage.asOf "Maßgeblicher Gefährdungsvorgang ist zeitlich festgestellt" [ref],
  ordered s.began h.incident false [ref],
  premise "Genau diese Hypothek bestand bereits beim einschlägigen Vorgang" h.activeHypothecAtIncident [ref],
  h.subject.observedSubject s h.incident]

def Hazard.actual (h : Hazard) (s : ActiveSecurity) : Guard := .all [h.context s remedyPeriodSource,
  premise "Grundstück oder gleichgestelltes Zubehör ist im geprüften Sinne tatsächlich beeinträchtigt"
    h.actualDeterioration [remedyPeriodSource],
  premise "Gerade diese Verschlechterung gefährdet die Sicherheit dieser Hypothek"
    h.actualDangerCausallyEstablished [remedyPeriodSource]]

def Hazard.feared (h : Hazard) (s : ActiveSecurity) : Guard := .all [h.context s injunctionSource,
  premise "Wegen des konkret zugeordneten Vorgangs ist eine die Hypothekensicherheit gefährdende Verschlechterung zu besorgen"
    h.threatenedDeteriorationCausallyEstablished [injunctionSource],
  premise "Die Gefährdung besteht im geprüften Umfang zum Zeitpunkt der vorbeugenden Beurteilung fort"
    h.threatStillCallsForProtection [injunctionSource]]

structure Demand where
  hazard : String
  mortgage : String
  issuedBy : String
  receivedBy : String
  received : Observation := .unknown
  concernsRemovalOfThisDanger : Evidence := .unknown
  exclusiveDeadline : Deadline := .unknown
  adequateAndOtherwiseEffective : Evidence := .unknown
  deriving Repr

private def Demand.valid (d : Demand) (s : ActiveSecurity) (h : Hazard) : Guard :=
  let refs := [remedyPeriodSource]
  let m := s.mortgage
  .all [.check "Fristbestimmung geht vom Hypothekengläubiger an den richtigen Grundstückseigentümer wegen derselben Gefahr"
      (d.hazard == h.id && d.mortgage == m.id && d.issuedBy == m.creditor && d.receivedBy == m.owner),
    d.received.seen m.asOf "Fristbestimmung ist dem Eigentümer nachweislich zugegangen" refs,
    ordered h.incident d.received false refs,
    ordered d.received d.exclusiveDeadline.observation true refs,
    premise "Fristbestimmung verlangt Beseitigung genau dieser Gefährdung"
      d.concernsRemovalOfThisDanger refs,
    premise "Die Frist ist unter den rechtlich bewerteten Umständen angemessen und wirksam bestimmt"
      d.adequateAndOtherwiseEffective refs]

inductive RemedyKind where
  | improvement (improvementEffectiveForThisLand : Evidence)
  | replacementMortgage (id parcel : String) (reallyEstablished : Evidence)
  | other | unknown | disputed
  deriving Repr

structure Remedy where
  id : String
  hazard : String
  mortgage : String
  event : Observation := .unknown
  kind : RemedyKind
  removesThisSecurityDanger : Evidence := .unknown
  deriving Repr

private def Remedy.form (r : Remedy) (s : ActiveSecurity) : Guard :=
  match r.kind with
  | .improvement qualifies => premise "Verbesserung betrifft das belastete Grundstück und ist rechtlich einschlägig"
      qualifies [improvementSource]
  | .replacementMortgage id parcel established => .all [
      .check "Anderweitige Hypothek und betroffenes Grundstück sind identifiziert" (!id.isEmpty && id != s.mortgage.id && !parcel.isEmpty),
      premise "Anderweitige geeignete Hypothek ist rechtlich wirksam bestellt" established [replacementMortgageSource]]
  | .other => .bottom
  | .unknown => openFact "Vorgang kann einschlägige Verbesserung oder anderweitige Hypothekenbestellung sein" [satisfactionSource]
  | .disputed => premise "Zugeordneter Befreiungsvorgang ist streitig" .disputed [satisfactionSource]

private def Remedy.effectiveAt (r : Remedy) (s : ActiveSecurity) (h : Hazard) (time : Moment) : Guard :=
  let refs := [improvementSource, replacementMortgageSource]
  .all [.check "Verbesserung oder anderweitige Sicherheit ist demselben Gefährdungsvorgang zugeordnet"
      (!r.id.isEmpty && r.hazard == h.id && r.mortgage == h.mortgage),
    r.event.seen time "Konkrete Verbesserung oder anderweitige Bestellung ist bis zum relevanten Zeitpunkt vollzogen" refs,
    ordered h.incident r.event false refs, r.form s,
    premise "Die Maßnahme beseitigt gerade die festgestellte Gefahr für diese Hypothek" r.removesThisSecurityDanger refs]

structure RemedyHistory where
  entries : List Remedy := []
  assessedThrough : Option Moment := none
  relevantFactsExhausted : Evidence := .unknown
  deriving Repr

private def RemedyHistory.removedBy (d : RemedyHistory) (s : ActiveSecurity) (h : Hazard) (time : Moment) : Guard :=
  let refs := [satisfactionSource]
  let absentElsewhere := match d.assessedThrough with
    | some horizon => if time.noLaterThan horizon && horizon.noLaterThan s.mortgage.asOf then
        .all [.deny (premise "Alle für den Zeitraum einschlägigen Beseitigungsvorgänge sind erfasst" d.relevantFactsExhausted refs),
          openFact "Weitere rechtlich erhebliche Beseitigung der Gefahr bis zum Bezugspunkt" refs]
      else openFact "Die Akte deckt nicht den gesamten maßgeblichen Zeitraum der Gefährdung ab" refs
    | none => openFact "Chronik zum Fortbestand der Gefahr ist unvollständig" refs
  .any (absentElsewhere :: d.entries.map fun r => r.effectiveAt s h time)

private def notCuredBy (d : RemedyHistory) (s : ActiveSecurity) (h : Hazard) (time : Observation) : Guard :=
  match time with
  | .occurred t => .deny (d.removedBy s h t)
  | .disputed => premise "Zeitlicher Bezug zur Beseitigung der Gefahr ist streitig" .disputed [satisfactionSource]
  | _ => openFact "Zeitlicher Bezug zur Beseitigung der Gefahr" [satisfactionSource]

def satisfactionRules (s : ActiveSecurity) (h : Hazard) (d : Demand) (history : RemedyHistory) : List (Branch String) :=
  let m := s.mortgage
  let valid := Guard.all [h.actual s, d.valid s h, notCuredBy history s h d.received]
  let after := Guard.all [valid, d.exclusiveDeadline.elapsed m.asOf [satisfactionSource],
    notCuredBy history s h d.exclusiveDeadline.observation]
  [branch "1133-creditor-can-set-reasonable-period" [remedyPeriodSource] h.id
      "Der Hypothekengläubiger ist beim festgestellten Gefährdungsvorgang zur angemessenen Fristbestimmung gegenüber dem Eigentümer berechtigt."
      (h.actual s) h.incident,
   branch "1133-cure-period-effectively-set" [remedyPeriodSource] h.id
      "Eine angemessene Frist zur Beseitigung gerade dieser fortbestehenden Gefahr ist wirksam gesetzt."
      valid d.received,
   branch "1133-immediate-satisfaction-became-available-at-expiry" [satisfactionSource] h.id
      "Bei Ablauf der wirksam gesetzten Frist konnte der Gläubiger aus diesem Grundstück sofort Befriedigung suchen."
      after d.exclusiveDeadline.observation,
   branch "1133-immediate-satisfaction-available-now" [satisfactionSource] h.id
      "Der Gläubiger kann im Bewertungszeitpunkt aus diesem Grundstück sofort Befriedigung suchen."
      (.all [after, notCuredBy history s h (.occurred m.asOf)]) (.occurred m.asOf)] ++
  (history.entries.flatMap fun r =>
    let effective := Guard.all [h.actual s, r.effectiveAt s h m.asOf]
    match r.kind with
    | .improvement _ => [branch "1133-improvement-removes-danger" [improvementSource] h.id
        "Die Verbesserung beseitigt die konkrete Gefährdung der Hypothek." effective r.event]
    | .replacementMortgage .. => [branch "1133-replacement-mortgage-removes-danger" [replacementMortgageSource] h.id
        "Die tatsächlich bestellte anderweitige Hypothek beseitigt die bezeichnete Gefährdung." effective r.event]
    | _ => [])

structure StatutoryAccrual where
  interestNumerator : Nat
  interestDenominator : Nat
  deriving Repr

structure ExactPayment where
  numerator : Nat
  denominator : Nat
  unit : String
  deriving Repr

def discountedPayment (principal : Money) (interest : StatutoryAccrual) : ExactPayment :=
  ⟨principal.units * interest.interestDenominator, interest.interestDenominator + interest.interestNumerator,
    principal.currencyUnit⟩

def ExactPayment.reachesWithLegalInterest (payment : ExactPayment) (principal : Money) (interest : StatutoryAccrual) : Prop :=
  0 < payment.denominator ∧ payment.unit = principal.currencyUnit ∧
  payment.numerator * (interest.interestDenominator + interest.interestNumerator) =
    principal.units * payment.denominator * interest.interestDenominator

theorem discountedPaymentBalancesWithStatutoryAccrual (principal : Money) (interest : StatutoryAccrual)
    (denominatorPositive : 0 < interest.interestDenominator) :
    (discountedPayment principal interest).reachesWithLegalInterest principal interest := by
  refine ⟨Nat.lt_of_lt_of_le denominatorPositive (Nat.le_add_right _ _), rfl, ?_⟩
  simp [discountedPayment, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]

structure DiscountCase where
  mortgage : String
  securedClaim : String
  principal : Money
  interestFreeClaim : Evidence := .unknown
  exactOutstandingPrincipalEstablished : Evidence := .unknown
  proposedPaymentAt : Moment
  legalDueAt : Observation := .unknown
  accrual : Option StatutoryAccrual := none
  accrualLegallyDeterminedForThatInterval : Evidence := .unknown
  deriving Repr

def discountRule (s : ActiveSecurity) (h : Hazard) (d : Demand) (history : RemedyHistory) (q : DiscountCase) : Branch String :=
  let refs := [discountSource]
  let time := Observation.occurred q.proposedPaymentAt
  let gate := Guard.all [h.actual s, d.valid s h, notCuredBy history s h d.received,
    d.exclusiveDeadline.elapsed q.proposedPaymentAt [satisfactionSource], notCuredBy history s h time,
    .check "Zahlungszeitpunkt liegt spätestens beim Bewertungszeitpunkt dieser Fallprüfung"
      (q.proposedPaymentAt.noLaterThan s.mortgage.asOf),
    .check "Berechnung bezieht sich auf genau die gesicherte Forderung und denselben Grundpfandrechtsfall"
      (q.mortgage == s.mortgage.id && q.securedClaim == s.mortgage.securedClaim && q.principal.positive),
    premise "Für die Summe liegt eine bezifferte unverzinsliche Restforderung vor"
      q.interestFreeClaim refs,
    premise "Bezifferte Hauptforderung ist für diesen konkreten Befriedigungsweg rechtlich maßgeblich"
      q.exactOutstandingPrincipalEstablished refs,
    ordered time q.legalDueAt true refs,
    premise "Gesetzlicher Zinsfaktor für die bezeichnete Zeit von Zahlung bis Fälligkeit ist rechtlich ermittelt"
      q.accrualLegallyDeterminedForThatInterval refs]
  let (value, math) := match q.accrual with
    | some accrual =>
      let amount := discountedPayment q.principal accrual
      (s!"Der Betrag {amount.numerator}/{amount.denominator} {amount.unit} erreicht mit den gesetzlichen Zinsen bis zur Fälligkeit die offene Forderung.",
        Guard.check "Der Nenner des Zinsfaktors ist positiv" (0 < accrual.interestDenominator))
    | none => ("Der Abschlag richtet sich nach den gesetzlichen Zinsen im Zeitraum von Zahlung bis Fälligkeit.",
        openFact "Genau vergleichbarer Zinsfaktor für das Zahlungs- bis Fälligkeitsintervall" refs)
  branch "1133-discounted-amount-for-interest-free-undue-claim" refs h.id value (.all [gate, math]) time

private def Interference.byOwner (i : Interference) (m : MortgageRef) : Guard :=
  let refs := [injunctionSource, courtMeasuresSource]
  match i with
  | .ownerAct actor verified => .all [.check "Auf das Grundstück wirkt gerade der maßgebliche Eigentümer ein" (actor == m.owner),
      premise "Der Eigentümer nimmt diese Einwirkung in der behaupteten Weise vor" verified refs]
  | .unknown => openFact "Die ursächliche Einwirkung kann vom Eigentümer ausgehen" refs
  | .disputed => premise "Urheberschaft des Eigentümers für die Einwirkung ist streitig" .disputed refs
  | _ => .bottom

private def Interference.byThird (i : Interference) (m : MortgageRef) : Guard :=
  let refs := [injunctionSource]
  match i with
  | .thirdPartyAct actor verified => .all [.check "Einwirkender ist konkret als vom Eigentümer verschiedener Dritter bezeichnet"
        (!actor.isEmpty && actor != m.owner), premise "Dieser Dritte nimmt die gefahrbegründende Einwirkung vor" verified refs]
  | .unknown => openFact "Ein konkret bezeichneter Dritter kann als Einwirkender in Betracht kommen" refs
  | .disputed => premise "Urheberschaft einer dritten Person für die Einwirkung ist streitig" .disputed refs
  | _ => .bottom

private def Interference.omission (i : Interference) (m : MortgageRef) : Guard :=
  let refs := [omittedProtectionSource]
  match i with
  | .ownerOmitsProtectionAgainstThird actor omitted => .all [
      .check "Erforderliche Schutzvorkehr betrifft die Einwirkung einer konkret bezeichneten dritten Person"
        (!actor.isEmpty && actor != m.owner),
      premise "Der Eigentümer unterlässt die erforderliche Vorkehr gegen diese Einwirkung" omitted refs]
  | .ownerOmitsProtectionAgainstDamage omitted =>
    premise "Der Eigentümer unterlässt die erforderliche Vorkehr gegen andere Beschädigungen" omitted refs
  | .unknown => openFact "Eine unterlassene erforderliche Vorkehr des Eigentümers kommt in Betracht" refs
  | .disputed => premise "Unterlassen der erforderlichen Vorkehr ist streitig" .disputed refs
  | _ => .bottom

structure CourtRequest where
  hazard : String
  mortgage : String
  requestingCreditor : String
  court : String
  filed : Observation := .unknown
  properAndAttributedToThisDanger : Evidence := .unknown
  deriving Repr

private def CourtRequest.valid (p : CourtRequest) (s : ActiveSecurity) (h : Hazard) : Guard :=
  let refs := [courtMeasuresSource]
  .all [.check "Antrag stammt vom Gläubiger und ist dem Grundstück, derselben Gefahr und dem bezeichneten Gericht zugeordnet"
      (p.hazard == h.id && p.mortgage == h.mortgage && p.requestingCreditor == s.mortgage.creditor && !p.court.isEmpty),
    p.filed.seen s.mortgage.asOf "Antrag des Gläubigers ist tatsächlich gestellt" refs,
    ordered h.incident p.filed false refs,
    premise "Antrag ist im geprüften Verfahren ordnungsgemäß und für diese Gefährdung wirksam"
      p.properAndAttributedToThisDanger refs]

def preventiveRules (s : ActiveSecurity) (h : Hazard) (request : CourtRequest) : List (Branch String) :=
  let m := s.mortgage
  let feared := h.feared s
  let owner := h.interference.byOwner m
  let third := h.interference.byThird m
  let measures := Guard.all [feared, request.valid s h]
  let ownerName := match h.interference with | .ownerAct actor _ => actor | _ => m.owner
  let thirdName := match h.interference with | .thirdPartyAct actor _ => actor | _ => h.id
  [branch "1134-injunction-against-owner" [injunctionSource] ownerName
      "Der Gläubiger kann gegen den einwirkenden Eigentümer wegen der besorgten Gefährdung auf Unterlassung klagen."
      (.all [feared, owner]),
   branch "1134-injunction-against-third-party" [injunctionSource] thirdName
      "Der Gläubiger kann gegen den einwirkenden Dritten wegen der besorgten Gefährdung auf Unterlassung klagen."
      (.all [feared, third]),
   branch "1134-court-must-order-measures-against-owner-interference" [courtMeasuresSource] request.court
      "Auf den wirksamen Antrag hat das Gericht die zur Gefahrenabwehr erforderlichen Maßnahmen anzuordnen."
      (.all [measures, owner]),
   branch "1134-court-must-order-measures-for-omitted-protection" [omittedProtectionSource, courtMeasuresSource] request.court
      "Auf den wirksamen Antrag hat das Gericht Maßnahmen gegen die Gefährdung durch unterlassene erforderliche Vorkehrungen anzuordnen."
      (.all [measures, h.interference.omission m])]

def accessoryEquivalenceRules (s : ActiveSecurity) (h : Hazard) : List (Branch String) :=
  let gate := Guard.all [h.context s accessoryDamageSource,
    .any [premise "Die bezeichnete Veränderung am Zubehör ist eingetreten" h.actualDeterioration [accessoryDamageSource],
      premise "Die bezeichnete Veränderung am Zubehör ist im gesetzlichen Gefährdungszusammenhang zu besorgen"
        h.threatenedDeteriorationCausallyEstablished [accessoryDamageSource]]]
  match h.subject with
  | .accessoryDeteriorates a _ => [branch "1135-covered-accessory-deterioration-is-equivalent" [accessoryDamageSource]
      a.item.id "Die Verschlechterung des haftenden Zubehörs wird im geprüften Gefährdungszusammenhang der Grundstücksverschlechterung gleichgestellt."
      gate h.incident]
  | .accessoryRemovedImproperly a _ _ => [branch "1135-improper-removal-of-covered-accessory-is-equivalent" [accessoryRemovalSource]
      a.item.id "Die wirtschaftswidrige Entfernung des haftenden Zubehörs wird im geprüften Gefährdungszusammenhang der Grundstücksverschlechterung gleichgestellt."
      gate h.incident]
  | _ => []

structure OwnerRestriction where
  id : String
  mortgage : String
  land : String
  byOwner : String
  inFavourOf : String
  agreement : Observation := .unknown
  relatedOwnerAndCreditorRolesProved : Evidence := .unknown
  validAgreementApartFrom1136 : Evidence := .unknown
  obligationNotToAlienate : Evidence := .unknown
  obligationNotToFurtherEncumber : Evidence := .unknown
  deriving Repr

def ownerRestrictionRules (m : MortgageRef) (a : OwnerRestriction) : List (Branch String) :=
  let refs := [noSalePromiseSource, noEncumbrancePromiseSource]
  let gate := Guard.all [m.guard,
    .check "Klausel betrifft das Grundstück, den Eigentümer und dessen Hypothekengläubiger im bezeichneten Verhältnis"
      (!a.id.isEmpty && a.mortgage == m.id && a.land == m.land.id && a.byOwner == m.owner && a.inFavourOf == m.creditor),
    a.agreement.seen m.asOf "Vereinbarung ist im geprüften Zeitraum tatsächlich geschlossen" refs,
    premise "Die Parteien nehmen in der konkreten Vereinbarung rechtlich die Eigentümer- und Gläubigerrollen ein"
      a.relatedOwnerAndCreditorRolesProved refs,
    premise "Abgesehen von § 1136 läge eine wirksame vertragliche Verpflichtung vor" a.validAgreementApartFrom1136 refs]
  [branch "1136-owner-promise-not-to-sell-void" [noSalePromiseSource] a.id
      "Die Verpflichtung des Eigentümers gegenüber dem Hypothekengläubiger, dieses Grundstück nicht zu veräußern, ist nichtig."
      (.all [gate, premise "Die Vereinbarung enthält gerade das Veräußerungsverbot" a.obligationNotToAlienate [noSalePromiseSource]])
      a.agreement,
   branch "1136-owner-promise-not-to-encumber-void" [noEncumbrancePromiseSource] a.id
      "Die Verpflichtung des Eigentümers gegenüber dem Hypothekengläubiger, dieses Grundstück nicht weiter zu belasten, ist nichtig."
      (.all [gate, premise "Die Vereinbarung enthält gerade das weitere Belastungsverbot" a.obligationNotToFurtherEncumber [noEncumbrancePromiseSource]])
      a.agreement]

private def has (rules : List (Branch String)) (id : String) : Bool :=
  rules.any fun b => b.id == id && b.supported

private def refuted (rules : List (Branch String)) (id : String) : Bool :=
  rules.any fun b => b.id == id && b.guard.established false

private def openBy (rules : List (Branch String)) (id : String) : Bool :=
  rules.any fun b => b.id == id && !b.supported && !(b.guard.established false)

private def day (month : Std.Time.Month.Ordinal) (date : Std.Time.Day.Ordinal) : Moment :=
  ⟨Std.Time.PlainDate.ofYearMonthDayClip 2026 month date, 0⟩

private def happened (month : Std.Time.Month.Ordinal) (date : Std.Time.Day.Ordinal) : Observation :=
  .occurred (day month date)

private def site : MortgageRef := ⟨"Hypothek P", ⟨"Grundstück A", .land⟩, "Berta", "Gabriel", "Forderung F", .yes, day 2 20⟩
private def mortgageHeld : ActiveSecurity := ⟨site, happened 1 3, .yes, .yes⟩
private def damage : Hazard := {
  id := "Gefährdung D"
  mortgage := site.id
  land := site.land.id
  subject := .land site.land.id
  incident := happened 1 20
  activeHypothecAtIncident := .yes
  actualDeterioration := .yes
  actualDangerCausallyEstablished := .yes
  threatenedDeteriorationCausallyEstablished := .yes
  threatStillCallsForProtection := .yes
  interference := .ownerAct site.owner .yes }
private def threatOnly : Hazard := { damage with actualDeterioration := .no, actualDangerCausallyEstablished := .no }
private def demand : Demand := ⟨damage.id, site.id, site.creditor, site.owner,
  happened 1 22, .yes, .known (day 2 5).day, .yes⟩
private def emptyHistory : RemedyHistory := ⟨[], some site.asOf, .yes⟩
private def improvement : Remedy := ⟨"Verbesserung V", damage.id, site.id, happened 2 2, .improvement .yes, .yes⟩
private def anotherMortgage : Remedy := ⟨"Sicherheit E", damage.id, site.id, happened 2 2,
  .replacementMortgage "Hypothek Q" "Grundstück Q" .yes, .yes⟩
private def finished (r : Remedy) : RemedyHistory := { emptyHistory with entries := [r] }
private def application : CourtRequest := ⟨damage.id, site.id, site.creditor, "Zuständiges Gericht", happened 1 23, .yes⟩
private def outsideActor : Hazard := { threatOnly with interference := .thirdPartyAct "Dritte D" .yes }
private def omittedThirdProtection : Hazard := { threatOnly with interference := .ownerOmitsProtectionAgainstThird "Dritte D" .yes }
private def omittedOtherProtection : Hazard := { threatOnly with interference := .ownerOmitsProtectionAgainstDamage .yes }
private def appurtenanceFixture : EncumberedChattel := ⟨⟨"Pumpe Z", .movable⟩, site.land.id, site.id,
  .accessory .yes .yes, happened 1 5, .yes⟩
private def accessoryDamage : Hazard := { damage with subject := .accessoryDeteriorates appurtenanceFixture .yes }
private def accessoryRemoval : Hazard := { damage with subject := .accessoryRemovedImproperly appurtenanceFixture .yes .yes }
private def nonThreateningAccessoryDamage : Hazard := { accessoryDamage with
  actualDangerCausallyEstablished := .no
  threatenedDeteriorationCausallyEstablished := .no }
private def quote : DiscountCase := ⟨site.id, site.securedClaim, ⟨10000, "EUR-Cent"⟩, .yes, .yes,
  day 2 10, .occurred ⟨Std.Time.PlainDate.ofYearMonthDayClip 2027 2 10, 0⟩, some ⟨1, 25⟩, .yes⟩
private def promised : OwnerRestriction := ⟨"Darlehensklausel K", site.id, site.land.id, site.owner, site.creditor,
  happened 1 2, .yes, .yes, .yes, .yes⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem immediateSatisfactionRequiresAnUncuredActualHazardAndExpiredPeriod :
    has (satisfactionRules mortgageHeld damage demand emptyHistory) "1133-creditor-can-set-reasonable-period" = true ∧
    has (satisfactionRules mortgageHeld damage demand emptyHistory) "1133-immediate-satisfaction-available-now" = true ∧
    refuted (satisfactionRules mortgageHeld threatOnly demand emptyHistory) "1133-creditor-can-set-reasonable-period" = true ∧
    refuted (satisfactionRules mortgageHeld damage { demand with receivedBy := "Persönlicher Schuldner" } emptyHistory)
      "1133-immediate-satisfaction-available-now" = true ∧
    refuted (satisfactionRules mortgageHeld damage { demand with exclusiveDeadline := .known (day 2 21).day } emptyHistory)
      "1133-immediate-satisfaction-available-now" = true ∧
    openBy (satisfactionRules mortgageHeld damage demand { emptyHistory with relevantFactsExhausted := .no })
      "1133-immediate-satisfaction-available-now" = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem curedHazardChangesTheTimeOfAvailableRelief :
    has (satisfactionRules mortgageHeld damage demand (finished improvement)) "1133-improvement-removes-danger" = true ∧
    refuted (satisfactionRules mortgageHeld damage demand (finished improvement)) "1133-immediate-satisfaction-available-now" = true ∧
    has (satisfactionRules mortgageHeld damage demand (finished anotherMortgage)) "1133-replacement-mortgage-removes-danger" = true ∧
    refuted (satisfactionRules mortgageHeld damage demand (finished anotherMortgage)) "1133-immediate-satisfaction-available-now" = true ∧
    has (satisfactionRules mortgageHeld damage demand (finished { improvement with event := happened 2 7 }))
      "1133-immediate-satisfaction-became-available-at-expiry" = true ∧
    refuted (satisfactionRules mortgageHeld damage demand (finished { improvement with event := happened 2 7 }))
      "1133-immediate-satisfaction-available-now" = true ∧
    has (satisfactionRules mortgageHeld damage demand (finished { improvement with hazard := "Andere Gefährdung" }))
      "1133-immediate-satisfaction-available-now" = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem onlyAnUndueInterestFreeClaimUsesTheDiscount :
    (discountRule mortgageHeld damage demand emptyHistory quote).supported = true ∧
    (discountedPayment quote.principal ⟨1, 25⟩).numerator = 250000 ∧
    (discountedPayment quote.principal ⟨1, 25⟩).denominator = 26 ∧
    (discountRule mortgageHeld damage demand emptyHistory { quote with interestFreeClaim := .no }).supported = false ∧
    (discountRule mortgageHeld damage demand emptyHistory { quote with legalDueAt := happened 2 8 }).supported = false ∧
    openBy [discountRule mortgageHeld damage demand emptyHistory { quote with accrual := none }]
      "1133-discounted-amount-for-interest-free-undue-claim" = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem injunctionAndCourtMeasuresUseTheCorrectActorAndRequest :
    has (preventiveRules mortgageHeld threatOnly application) "1134-injunction-against-owner" = true ∧
    has (preventiveRules mortgageHeld outsideActor application) "1134-injunction-against-third-party" = true ∧
    refuted (preventiveRules mortgageHeld outsideActor application) "1134-court-must-order-measures-against-owner-interference" = true ∧
    has (preventiveRules mortgageHeld threatOnly application) "1134-court-must-order-measures-against-owner-interference" = true ∧
    refuted (preventiveRules mortgageHeld threatOnly { application with filed := .absent })
      "1134-court-must-order-measures-against-owner-interference" = true ∧
    has (preventiveRules mortgageHeld omittedThirdProtection application) "1134-court-must-order-measures-for-omitted-protection" = true ∧
    has (preventiveRules mortgageHeld omittedOtherProtection application) "1134-court-must-order-measures-for-omitted-protection" = true ∧
    refuted (preventiveRules mortgageHeld { threatOnly with threatStillCallsForProtection := .no } application)
      "1134-injunction-against-owner" = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem onlyCoveredQualifyingAccessoryActsAreEquivalent :
    has (accessoryEquivalenceRules mortgageHeld accessoryDamage) "1135-covered-accessory-deterioration-is-equivalent" = true ∧
    has (accessoryEquivalenceRules mortgageHeld accessoryRemoval) "1135-improper-removal-of-covered-accessory-is-equivalent" = true ∧
    refuted (accessoryEquivalenceRules mortgageHeld { accessoryRemoval with
      subject := .accessoryRemovedImproperly appurtenanceFixture .yes .no })
      "1135-improper-removal-of-covered-accessory-is-equivalent" = true ∧
    refuted (accessoryEquivalenceRules mortgageHeld { accessoryDamage with
      subject := .accessoryDeteriorates { appurtenanceFixture with origin := .accessory .yes .no } .yes })
      "1135-covered-accessory-deterioration-is-equivalent" = true ∧
    openBy (accessoryEquivalenceRules mortgageHeld { accessoryDamage with subject := .accessoryDeteriorates appurtenanceFixture .unknown })
      "1135-covered-accessory-deterioration-is-equivalent" = true ∧
    has (accessoryEquivalenceRules mortgageHeld nonThreateningAccessoryDamage) "1135-covered-accessory-deterioration-is-equivalent" = true ∧
    refuted (satisfactionRules mortgageHeld nonThreateningAccessoryDamage demand emptyHistory)
      "1133-immediate-satisfaction-available-now" = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem ownershipAndDirectionConfineTheVoidCovenants :
    has (ownerRestrictionRules site promised) "1136-owner-promise-not-to-sell-void" = true ∧
    has (ownerRestrictionRules site promised) "1136-owner-promise-not-to-encumber-void" = true ∧
    refuted (ownerRestrictionRules site { promised with byOwner := "Persönlicher Schuldner" }) "1136-owner-promise-not-to-encumber-void" = true ∧
    refuted (ownerRestrictionRules site { promised with inFavourOf := "Andere Gläubigerin" }) "1136-owner-promise-not-to-sell-void" = true ∧
    openBy (ownerRestrictionRules site { promised with obligationNotToFurtherEncumber := .unknown })
      "1136-owner-promise-not-to-encumber-void" = true := by decide

private def demo (id description : String) (findings : List (Branch String)) : PackageCase :=
  { id := "HS-" ++ id, description, findings, asOf := site.asOf.tick? }

def package : Package where
  id := "mortgage-protection"
  title := "Schutz der Hypothek bei Grundstücksgefährdung (§§ 1133–1136 BGB)"
  cases := [
    demo "1133-DAMAGE-AND-PERIOD-ELAPSED" "Das Grundstück ist erheblich verschlechtert. Die konkrete Sicherheit der Hypothek ist gefährdet. Die rechtlich angemessene Beseitigungsfrist wurde Berta bestimmt und ist am Bewertungszeitpunkt abgelaufen."
      (satisfactionRules mortgageHeld damage demand emptyHistory),
    demo "1133-THREAT-ONLY" "Eine die Sicherheit gefährdende Verschlechterung wird befürchtet. Eine bereits eingetretene Verschlechterung wird ausdrücklich verneint."
      (satisfactionRules mortgageHeld threatOnly demand emptyHistory ++ preventiveRules mortgageHeld threatOnly application),
    demo "1133-DEADLINE-OPEN" "Die Fristsetzung ist im Übrigen erklärt. Ihr rechtsbestimmtes Ende ist ungeklärt."
      (satisfactionRules mortgageHeld damage { demand with exclusiveDeadline := .unknown } emptyHistory),
    demo "1133-NOTICE-TO-WRONG-RECIPIENT" "Die Fristbestimmung ging lediglich dem persönlichen Schuldner zu. Berta ist eine andere Person und Grundstückseigentümerin."
      (satisfactionRules mortgageHeld damage { demand with receivedBy := "Persönlicher Schuldner" } emptyHistory),
    demo "1133-PERIOD-STILL-RUNNING" "Die angemessene Frist läuft am gegebenen Bewertungszeitpunkt noch."
      (satisfactionRules mortgageHeld damage { demand with exclusiveDeadline := .known (day 2 21).day } emptyHistory),
    demo "1133-DANGER-ELIMINATED-BY-IMPROVEMENT" "Die Verbesserung beseitigt die konkrete Gefährdung vor Ablauf der Frist."
      (satisfactionRules mortgageHeld damage demand (finished improvement)),
    demo "1133-DANGER-ELIMINATED-BY-OTHER-MORTGAGE" "Eine anderweitige Hypothek wird rechtlich wirksam bestellt und stellt vor Fristablauf den gefährdeten Sicherheitswert wieder her."
      (satisfactionRules mortgageHeld damage demand (finished anotherMortgage)),
    demo "1133-ONLY-PROPOSED-REPLACEMENT" "Eine Ersatzhypothek war vorgesehen. Eine tatsächliche wirksame Bestellung ist verneint und die festgestellte Gefahr besteht fort."
      (satisfactionRules mortgageHeld damage demand (finished { anotherMortgage with
        kind := .replacementMortgage "Hypothek Q" "Grundstück Q" .no })),
    demo "1133-IMPROVEMENT-AFTER-DEADLINE" "Bei Ablauf der Frist bestand die Gefahr fort. Eine wirksame Verbesserung beseitigte sie erst danach und vor dem Bewertungszeitpunkt."
      (satisfactionRules mortgageHeld damage demand (finished { improvement with event := happened 2 7 })),
    demo "1133-REMEDY-CHRONOLOGY-INCOMPLETE" "Die vorliegende Akte enthält keine Abhilfe. Es ist aber offen, ob die Akte alle Vorgänge enthält."
      (satisfactionRules mortgageHeld damage demand { emptyHistory with relevantFactsExhausted := .no }),
    demo "1133-INTEREST-FREE-CLAIM-DISCOUNT" "Die nicht fällige Restforderung beträgt 10.000 Cent und ist unverzinslich. Für genau ein Jahr zwischen dem angenommenen Zahlungs- und Fälligkeitszeitpunkt ist der gesetzliche Zinsfaktor 1/25 als rechtliche Fallprämisse gegeben."
      (satisfactionRules mortgageHeld damage demand emptyHistory ++ [discountRule mortgageHeld damage demand emptyHistory quote]),
    demo "1133-CLAIM-ALREADY-DUE" "Die sonst gleichen Prämissen tragen eine sofortige Befriedigung, die Forderung ist jedoch schon vor dem angenommenen Zahlungszeitpunkt fällig."
      [discountRule mortgageHeld damage demand emptyHistory { quote with legalDueAt := happened 2 8 }],
    demo "1133-LEGAL-INTEREST-FACTOR-UNKNOWN" "Die Forderung ist unverzinslich und noch nicht fällig. Ein konkreter rechtlich maßgeblicher Zinsfaktor für das Zahlungs- bis Fälligkeitsintervall fehlt."
      [discountRule mortgageHeld damage demand emptyHistory { quote with accrual := none }],
    demo "1134-OWNER-ACT-AND-COURT-REQUEST" "Von der Eigentümerin geht die fortdauernde gefährdende Einwirkung aus. Der Gläubiger stellt einen wirksamen gerichtlichen Antrag."
      (preventiveRules mortgageHeld threatOnly application),
    demo "1134-ACT-BY-THIRD-PARTY" "Die gefahrbegründende Einwirkung wird einer Dritten zugeordnet. Ein für gerichtliche Maßnahmen eigens einschlägiges Tun oder Unterlassen der Eigentümerin ist nicht belegt."
      (preventiveRules mortgageHeld outsideActor application),
    demo "1134-NO-COURT-REQUEST" "Die Eigentümerin wirkt auf das Grundstück ein. Ein gerichtlicher Antrag wurde ausdrücklich nicht gestellt."
      (preventiveRules mortgageHeld threatOnly { application with filed := .absent }),
    demo "1134-OMITTED-PROTECTION-AGAINST-THIRD" "Die Eigentümerin unterlässt erforderliche Vorkehrungen gegen die konkret zugeordnete Einwirkung einer Dritten."
      (preventiveRules mortgageHeld omittedThirdProtection application),
    demo "1134-OMITTED-PROTECTION-AGAINST-DAMAGE" "Die Eigentümerin unterlässt erforderliche Vorkehrungen gegen einen rechtlich als relevant beurteilten anderen Schaden."
      (preventiveRules mortgageHeld omittedOtherProtection application),
    demo "1134-DANGER-NO-LONGER-CONTINUES" "Für die Bewertung ist festgestellt, dass die zugeordnete Gefahr nicht fortbesteht."
      (preventiveRules mortgageHeld { threatOnly with threatStillCallsForProtection := .no } application),
    demo "1135-COVERED-ACCESSORY-DETERIORATES" "Ein unter die Hypothek fallendes Zubehörstück verschlechtert sich und gefährdet die Sicherheit."
      (accessoryEquivalenceRules mortgageHeld accessoryDamage ++ satisfactionRules mortgageHeld accessoryDamage demand emptyHistory),
    demo "1135-COVERED-ACCESSORY-REMOVED-IMPROPERLY" "Haftendes Zubehör wird entgegen ordnungsmäßiger Wirtschaft entfernt. Die zugeordnete Gefährdung besteht fort."
      (accessoryEquivalenceRules mortgageHeld accessoryRemoval ++ preventiveRules mortgageHeld accessoryRemoval application),
    demo "1135-REMOVAL-IN-ORDINARY-MANAGEMENT" "Haftendes Zubehör wird entfernt. Der konkrete Vorgang entspricht nach der rechtlichen Fallprämisse ordnungsmäßiger Wirtschaft."
      (accessoryEquivalenceRules mortgageHeld { accessoryRemoval with
        subject := .accessoryRemovedImproperly appurtenanceFixture .yes .no }),
    demo "1135-ACCESSORY-OWNERSHIP-ELSEWHERE" "Das bezeichnete Stück ist Zubehör, blieb aber Eigentum eines Dritten. Die behauptete Erstreckung nach § 1120 hat daher keinen belegten Ausgangstatbestand."
      (accessoryEquivalenceRules mortgageHeld { accessoryDamage with
        subject := .accessoryDeteriorates { appurtenanceFixture with origin := .accessory .yes .no } .yes }),
    demo "1135-COVERAGE-AT-INCIDENT-OPEN" "Die Anlage war zunächst haftendes Zubehör. Fortdauer der Haftung beim späteren Gefährdungsvorgang ist offen."
      (accessoryEquivalenceRules mortgageHeld { accessoryDamage with subject := .accessoryDeteriorates appurtenanceFixture .unknown }),
    demo "1135-ACCESSORY-CHANGE-WITHOUT-SECURITY-DANGER" "Zubehör des Haftungsverbands verschlechtert sich. Die Hypothekensicherheit wird dadurch nach der Fallprämisse nicht gefährdet."
      (accessoryEquivalenceRules mortgageHeld nonThreateningAccessoryDamage ++
        satisfactionRules mortgageHeld nonThreateningAccessoryDamage demand emptyHistory),
    demo "1136-BOTH-OWNER-COVENANTS" "Die Eigentümerin verspricht dem Hypothekengläubiger vertraglich sowohl die Unterlassung der Veräußerung als auch die Unterlassung einer weiteren Belastung."
      (ownerRestrictionRules site promised),
    demo "1136-PERSONAL-DEBTOR-NOT-PARCEL-OWNER" "Der persönliche Schuldner verspricht die weitere Belastung zu unterlassen. Ihm gehört das Grundstück nicht."
      (ownerRestrictionRules site { promised with byOwner := "Persönlicher Schuldner" }),
    demo "1136-UNKNOWN-COVENANT-CONTENT" "Die übrige Vereinbarung steht fest. Ob sie auch genau dieses Belastungsverbot enthält, bleibt offen."
      (ownerRestrictionRules site { promised with obligationNotToFurtherEncumber := .unknown })]

end GermanLegalLean.BGB.MortgageProtection
