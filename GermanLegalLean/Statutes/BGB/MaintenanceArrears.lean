import GermanLegalLean.Statutes.BGB.MaintenancePerformance

namespace GermanLegalLean.BGB.MaintenanceArrears

open MaintenancePerformance (DatedClaimEvent atOrBefore sameMonth monthBeginning)
open RelativeSupport (AtClaim Review Measured)
open Deadlines (Date)
open FamilySupport (fact gap)
open Obligations (Datum)

abbrev informationSource := "bgb.1613.1.1.income-and-assets-request-for-maintenance"
abbrev delaySource := "bgb.1613.1.1.debtors-default-opens-retrospective-recovery"
abbrev litigationSource := "bgb.1613.1.1.pending-maintenance-claim-opens-retrospective-recovery"
abbrev monthSource := "bgb.1613.1.2.from-first-day-if-basis-already-existed"
abbrev specialNeedSource := "bgb.1613.2.1.1.exception-for-irregular-extraordinarily-high-need"
abbrev oneYearSource := "bgb.1613.2.1.1.after-one-year-previous-default-or-pendency"
abbrev legalObstacleSource := "bgb.1613.2.1.2.a.legal-hindrance-period"
abbrev factualObstacleSource := "bgb.1613.2.1.2.b.factual-hindrance-in-debtors-responsibility"
abbrev hardshipSource := "bgb.1613.3.1.unfair-burden-may-limit-deny-or-defer-enforcement"
abbrev thirdPersonSource := "bgb.1613.3.2.same-hardship-rule-on-substitute-reimbursement"

inductive RecoveryKind where | performance | damagesForNonPerformance
  deriving BEq, Repr

structure RetrospectiveClaim where
  context : AtClaim
  dayOfClaimedPortion : Date
  calendarAssignmentOfThisPortion : Evidence := .unknown
  asserted : DatedClaimEvent
  assertionCoversThisPortion : Evidence := .unknown
  kind : RecoveryKind
  deriving Repr

def RetrospectiveClaim.bound (q : RetrospectiveClaim) (r : Review) (source : String) : Guard :=
  if !q.context.matches r then gap source "Geltendmachung betrifft genau diesen Unterhaltsabschnitt, Berechtigten und Verpflichteten"
  else
    let eligible := Guard.all [r.bound source,
      q.asserted.bound r source "Tatsächliche Geltendmachung des konkret geprüften Unterhalts",
      fact source "Der Kalendertag entspricht gerade dem rechtlich geprüften Abschnitt des Unterhalts" q.calendarAssignmentOfThisPortion,
      fact source "Die tatsächlich vorgenommene Geltendmachung bezeichnet gerade den geprüften Unterhaltsabschnitt" q.assertionCoversThisPortion]
    if !eligible.established then eligible
    else .all [eligible,
      .check "Es geht um eine rechtlich vergangene Unterhaltsposition gegenüber der Geltendmachung"
        (atOrBefore q.dayOfClaimedPortion q.asserted.date && r.claimedAt < q.asserted.event.atTime)]

inductive TriggerKind where | demandForInformation | default | pendingLawsuit
  deriving BEq, Repr

def TriggerKind.source : TriggerKind → String
  | .demandForInformation => informationSource
  | .default => delaySource
  | .pendingLawsuit => litigationSource

structure PriorTrigger where
  dated : DatedClaimEvent
  kind : TriggerKind
  actor : String
  reference : String
  triggeredByOrForThisClaim : Evidence := .unknown
  afterSpecialNeedAroseAtSharedMarker : Evidence := .unknown
  proceedingCoversThisSpecialNeedDespiteEarlierPendency : Evidence := .unknown
  deriving Repr

def PriorTrigger.relevantActor (t : PriorTrigger) (r : Review) : Bool :=
  match t.kind with
  | .demandForInformation => t.actor == r.key.creditor
  | .default => t.actor == r.key.debtor
  | .pendingLawsuit => t.actor == r.key.creditor

def PriorTrigger.bound (t : PriorTrigger) (r : Review) : Guard :=
  let s := t.kind.source
  if !t.dated.context.matches r then gap s "Auslöser betrifft einen anderen Anspruch oder noch ungeklärten Unterhaltsteil"
  else .all [
    t.dated.bound r s "Konkret bezeichneter Auslöser für Unterhalt in der Vergangenheit",
    .check "Auslöser hat die diesem Anspruch zugeordnete Person und einen konkreten Rechtsvorgang" (t.relevantActor r && !t.reference.isEmpty),
    match t.kind with
    | .demandForInformation => fact s "Dem Verpflichteten ist eine Auskunftsaufforderung über Einkünfte und Vermögen zum Zwecke genau dieser Unterhaltsforderung rechtlich wirksam zugegangen"
        t.triggeredByOrForThisClaim
    | .default => fact s "Der konkret Verpflichtete ist hinsichtlich genau der beurteilten Unterhaltspflicht rechtlich in Verzug geraten"
        t.triggeredByOrForThisClaim
    | .pendingLawsuit => fact s "Der konkret bezeichnete Unterhaltsanspruch ist gegenüber dem Verpflichteten tatsächlich rechtshängig geworden"
        t.triggeredByOrForThisClaim]

structure FirstOfMonthGround where
  context : AtClaim
  firstOfMonth : Date
  liabilityAlreadyExistedInPrincipleOnThisDay : Evidence := .unknown
  deriving Repr

def FirstOfMonthGround.forTrigger (a : FirstOfMonthGround) (q : RetrospectiveClaim) (r : Review) (t : PriorTrigger) : Guard :=
  if !a.context.matches r || a.firstOfMonth != monthBeginning t.dated.date then
    gap monthSource "Feststellung des Anspruchsgrundes betrifft den Monat dieses Auslösers"
  else .all [
    .check "Der zu prüfende Leistungsabschnitt liegt im Monat des qualifizierten Auslösers" (sameMonth q.dayOfClaimedPortion t.dated.date),
    fact monthSource "Dieser konkret beurteilte Anspruch bestand bereits am Ersten des Monats dem Grunde nach"
      a.liabilityAlreadyExistedInPrincipleOnThisDay]

def PriorTrigger.opensAt (t : PriorTrigger) (q : RetrospectiveClaim) (r : Review)
    (beginning : List FirstOfMonthGround) : Guard :=
  let base := t.bound r
  if !base.established then base
  else if atOrBefore t.dated.date q.dayOfClaimedPortion && t.dated.event.atTime ≤ r.claimedAt then .all [base,.top]
  else
    let alternatives := beginning.filter fun x => x.context.matches r && x.firstOfMonth == monthBeginning t.dated.date
    .all [base,
      if !sameMonth q.dayOfClaimedPortion t.dated.date then .check "Anspruch liegt jedenfalls im rechtlich eröffneten Zeitraum" false
      else match alternatives.filter (fun a => a.liabilityAlreadyExistedInPrincipleOnThisDay != .unknown) with
        | [] => gap monthSource "Ob der Anspruch am Ersten des Auslösermonats dem Grunde nach bestand"
        | first :: rest => if rest.all (fun a =>
          a.liabilityAlreadyExistedInPrincipleOnThisDay == first.liabilityAlreadyExistedInPrincipleOnThisDay) then
            first.forTrigger q r t
          else fact monthSource "Gegenläufige Anspruchsgrundlagen am selben Ersten des konkret geprüften Auslösermonats" .disputed]

structure TriggerFile where
  context : AtClaim
  events : List PriorTrigger
  allLegallyRelevantEventsThroughAssertionChecked : Evidence := .unknown
  deriving Repr

private def TriggerFile.chronology (events : List PriorTrigger) (r : Review) (q : RetrospectiveClaim) (s : String)
    (additional : List DatedClaimEvent) : Guard :=
  let actual := q.asserted :: additional ++ (events.filter fun t => (t.bound r).established).map (·.dated)
  if actual.all (fun a => actual.all (fun b =>
      (a.event.name != b.event.name || (a.event.atTime == b.event.atTime && a.date == b.date)) &&
      (!(a.event.atTime < b.event.atTime) || atOrBefore a.date b.date))) then .top
  else fact s "Die tatsächlich zugeordneten Ereignisse und Kalenderdaten der Auslöser widersprechen einander" .disputed

private def TriggerFile.adequate (f : TriggerFile) (r : Review) (q : RetrospectiveClaim)
    (s : String) (next : PriorTrigger → Guard) (additional : List DatedClaimEvent := []) : Guard :=
  if !f.context.matches r then gap s "Die Auslöserakte betrifft denselben Unterhaltsanspruch und Bezugszeitpunkt"
  else
    let events := f.events.filter (·.dated.context.matches r)
    let chronology := TriggerFile.chronology events r q s additional
    if !chronology.established then chronology
    else
      let beforeAssertion := events.filter fun t => atOrBefore t.dated.date q.asserted.date && t.dated.event.atTime ≤ q.asserted.event.atTime
      let accepted := Guard.any (beforeAssertion.map next)
      if accepted.established || !accepted.established false then accepted
      else match f.allLegallyRelevantEventsThroughAssertionChecked with
        | .yes => accepted
        | .disputed => fact s "Vollständigkeit der konkret einschlägigen Akte ist streitig" .disputed
        | _ => gap s "Eine vollständige Akte über andere mögliche, früher wirksame Auslöser ist noch nicht bestätigt"

def TriggerFile.ordinaryRecovery (f : TriggerFile) (q : RetrospectiveClaim) (r : Review)
    (b : MaintenancePerformance.Basis) (beginning : List FirstOfMonthGround) : Guard :=
  let base := Guard.all [q.bound r informationSource,b.owed r informationSource]
  if !base.established then base
  else f.adequate r q informationSource (fun t => t.opensAt q r beginning)

structure SpecialNeed where
  context : AtClaim
  arose : DatedClaimEvent
  position : String
  irregular : Evidence := .unknown
  exceptionallyHigh : Evidence := .unknown
  calendarOfOneYearCorrection : Datum Date := .unknown
  correctionLegallyAppliesToThisRecognizedLimit : Evidence := .unknown
  deriving Repr

def SpecialNeed.qualifies (n : SpecialNeed) (q : RetrospectiveClaim) (r : Review) : Guard :=
  if !n.context.matches r then gap specialNeedSource "Sonderbedarf betrifft genau die beurteilte Leistungsposition"
  else .all [
    q.bound r specialNeedSource,n.arose.bound r specialNeedSource "Konkret bezeichneter Sonderbedarf ist entstanden",
    .check "Genau der geltend gemachte Sonderbedarf ist bezeichnet und wird als Erfüllung verlangt"
      (!n.position.isEmpty && q.kind == .performance && q.dayOfClaimedPortion == n.arose.date && r.claimedAt == n.arose.event.atTime),
    fact specialNeedSource "Der Mehrbedarf tritt unregelmäßig auf" n.irregular,
    fact specialNeedSource "Der Mehrbedarf ist rechtlich beurteilt außergewöhnlich hoch" n.exceptionallyHigh]

private def SpecialNeed.beforeOrEarlierTrigger (n : SpecialNeed) (f : TriggerFile) (q : RetrospectiveClaim) (r : Review) (limit : Date) : Guard :=
  if atOrBefore q.asserted.date limit then .top
  else f.adequate r q oneYearSource (fun t =>
    let inTime := Guard.check "Verzug oder Rechtshängigkeit dieses Sonderbedarfs wurde bis zum Ablauf des konkret beurteilten Jahres ausgelöst"
      (atOrBefore t.dated.date limit)
    match t.kind with
    | .demandForInformation => .bottom
    | .default => .all [t.bound r,inTime,
      if t.dated.event.name == n.arose.event.name then
        fact oneYearSource "Entstehung des Sonderbedarfs und der dazu behauptete spätere Verzug werden mit derselben Ereigniskennung belegt" .disputed
      else if t.dated.event.atTime == n.arose.event.atTime then
        fact oneYearSource "Der Schuldner geriet bei gemeinsamer Marke für den bereits entstandenen Sonderbedarf in Verzug" t.afterSpecialNeedAroseAtSharedMarker
      else .check "Verzug ist für denselben Sonderbedarf erst nach dessen tatsächlicher Entstehung eingetreten"
          (atOrBefore n.arose.date t.dated.date && n.arose.event.atTime < t.dated.event.atTime)]
    | .pendingLawsuit => .all [t.bound r,inTime,
      if atOrBefore n.arose.date t.dated.date && n.arose.event.atTime ≤ t.dated.event.atTime then .top
      else fact oneYearSource "Der rechtshängige Antrag umfasst diesen konkreten Sonderbedarf wirksam trotz vor seiner Entstehung begründeter Rechtshängigkeit"
        t.proceedingCoversThisSpecialNeedDespiteEarlierPendency]) [n.arose]

def SpecialNeed.mayDemandForPast (n : SpecialNeed) (f : TriggerFile) (q : RetrospectiveClaim) (r : Review)
    (b : MaintenancePerformance.Basis) : Guard :=
  let base := Guard.all [n.qualifies q r,b.owed r specialNeedSource,TriggerFile.chronology [] r q specialNeedSource [n.arose]]
  if !base.established then base
  else match Deadlines.periodEnd n.arose.date .duringDay (.years 1) with
    | .error _ => gap oneYearSource "Kalendarische Jahresgrenze nach Entstehung dieses Sonderbedarfs"
    | .ok ordinary =>
      let standard := ordinary.lastDay
      let withinOrdinary := n.beforeOrEarlierTrigger f q r standard
      if withinOrdinary.established then .all [base,withinOrdinary]
      else
        match n.correctionLegallyAppliesToThisRecognizedLimit with
        | .no => .all [base,withinOrdinary]
        | .yes => .all [base,n.calendarOfOneYearCorrection.checked
          "Ende der konkret geprüften korrigierten Einjahresgrenze" [oneYearSource] fun adjusted =>
            .all [.check "Die ausgewiesene rechtliche Fristkorrektur unterschreitet die gewöhnliche Grenze nicht"
              (atOrBefore standard adjusted),n.beforeOrEarlierTrigger f q r adjusted]]
        | .unknown => gap oneYearSource "Etwaige rechtliche Verschiebung des Ablaufs der Einjahresgrenze"
        | .disputed => fact oneYearSource "Rechtlich erhebliche Verschiebung der Einjahresgrenze ist streitig" .disputed

inductive HindranceKind where
  | legal (specificObstacle : String) (preventedClaimingThisVeryPart : Evidence)
  | factual (specificObstacle : String) (preventedClaimingThisVeryPart : Evidence)
      (fellWithinThisDebtorsResponsibility : Evidence)
  | unknown | disputed
  deriving Repr

structure Hindrance where
  context : AtClaim
  scopeId : String
  firstDay : Date
  lastDay : Date
  specificallyBoundInterval : Evidence := .unknown
  kind : HindranceKind
  deriving Repr

def Hindrance.refersTo (n : Hindrance) (q : RetrospectiveClaim) (r : Review) : Guard :=
  if !n.context.matches r then gap legalObstacleSource "Hindernis ist hinsichtlich genau dieses Unterhalts und dieser Beteiligten geprüft"
  else
    let s := match n.kind with | .factual .. => factualObstacleSource | _ => legalObstacleSource
    let bound := Guard.all [
      q.bound r s,
      .check "Zeitraum des Hindernisses ist konkret bezeichnet und es wird Erfüllung verlangt" (!n.scopeId.isEmpty && q.kind == .performance),
      fact s "Die angegebenen Kalendertage sind als Grenzen des Hindernisses für den konkret beurteilten Anspruch festgestellt"
        n.specificallyBoundInterval]
    if !bound.established then bound
    else .all [bound,
      .check "Der rechtlich geprüfte Unterhaltsabschnitt fällt in den Zeitraum der Verhinderung"
        (atOrBefore n.firstDay q.dayOfClaimedPortion && atOrBefore q.dayOfClaimedPortion n.lastDay),
      match n.kind with
      | .legal name prevented => .all [
        .check "Der konkret am Anspruch hindernde Rechtsgrund ist bezeichnet" !name.isEmpty,
        fact s "Der Berechtigte konnte wegen dieses konkreten rechtlichen Hindernisses den Anspruch nicht geltend machen" prevented]
      | .factual name prevented responsible => .all [
        .check "Das konkret an der Geltendmachung hindernde tatsächliche Geschehen ist bezeichnet" !name.isEmpty,
        fact s "Dieses tatsächliche Hindernis verhinderte gerade die Geltendmachung des konkreten Anspruchs" prevented,
        fact s "Das konkrete tatsächliche Hindernis fällt rechtlich in den Verantwortungsbereich dieses Verpflichteten" responsible]
      | .unknown => gap s "Art und Zurechnung des Hindernisses sind offen"
      | .disputed => fact s "Art oder Zurechnung des Hindernisses sind streitig" .disputed]

def Hindrance.mayDemandForPast (n : Hindrance) (q : RetrospectiveClaim) (r : Review)
    (b : MaintenancePerformance.Basis) : Guard :=
  .all [n.refersTo q r,b.owed r legalObstacleSource]

inductive Payee where
  | originalRecipient
  | reimbursement (third : String) (substitutePerformanceId : String) (actuallyProvidedAsSubstitute : Evidence)
      (claimForThisActualSubstitution : Evidence) (providedForThisPartCents : Nat)
  deriving Repr

structure Installment where
  due : Date
  cents : Nat
  deriving Repr

inductive Enforcement where
  | entirelyDue | withheld | installments (amounts : List Installment) | firstMayRecoverOn (due : Date)
  deriving Repr

structure HardshipAssessment where
  context : AtClaim
  obstacleId : String
  payee : Payee
  amountBeforePossibleRestriction : Measured
  result : Datum Enforcement
  actualLegallyUndueBurdenExplainsThisExactExtent : Evidence := .unknown
  deriving Repr

def HardshipAssessment.withEnforcement (a : HardshipAssessment) (n : Hindrance) (q : RetrospectiveClaim) (r : Review)
    (b : MaintenancePerformance.Basis) (next : Enforcement → Guard) : Guard :=
  if !a.context.matches r || a.obstacleId != n.scopeId then gap hardshipSource "Härteprüfung umfasst den konkret beurteilten Anspruch und gerade dieses Hindernis"
  else
    let base := Guard.all [n.mayDemandForPast q r b,a.amountBeforePossibleRestriction.checked r hardshipSource "Ursprünglich konkret zugeordneter Anspruchsbetrag",
      .check "Der eigene konkret beurteilte ursprüngliche Leistungsbetrag ist positiv" (a.amountBeforePossibleRestriction.cents > 0),
      match a.payee with
      | .originalRecipient => .top
      | .reimbursement third provided substituted pertains amount => .all [
        .check "Ersatz verlangt genau der andere konkret ausgewiesene Leistende mit zugeordnetem eigenen Vorgang"
          (!third.isEmpty && third != r.key.creditor && third != r.key.debtor && !provided.isEmpty),
        fact thirdPersonSource "Der Dritte gewährte den konkreten Unterhalt tatsächlich anstelle des Verpflichteten" substituted,
        fact thirdPersonSource "Der konkret beurteilte Ersatzanspruch betrifft genau diese tatsächlich zugeordnete Drittleistung" pertains,
        .check "Der für Ersatz beurteilte Betrag übersteigt die konkret ersatzweise erbrachte Leistung nicht"
          (a.amountBeforePossibleRestriction.cents ≤ amount)]]
    if !base.established then base
    else a.result.checked "Rechtlich bestimmte konkrete Vollstreckbarkeit des Hindernisanspruchs" [hardshipSource] fun course => .all [
      fact hardshipSource "Die konkrete Bewertung einer unbilligen Härte trägt genau den festgelegten Umfang und den Zeitpunkt der verlangbaren Erfüllung"
        a.actualLegallyUndueBurdenExplainsThisExactExtent,
      (match course with
      | .entirelyDue | .withheld => .top
      | .installments rows =>
        let total := rows.foldl (fun count installment => count + installment.cents) 0
        .check "Die bezeichneten Teilbeträge sind positiv und überschreiten zusammen nicht den grundsätzlich zugeordneten Betrag"
          (!rows.isEmpty && rows.all (fun amount => amount.cents > 0) && total ≤ a.amountBeforePossibleRestriction.cents)
      | .firstMayRecoverOn moment => .check "Die ausdrücklich zugewiesene spätere Fälligkeit liegt nach der konkreten Geltendmachung"
          (moment != q.asserted.date && atOrBefore q.asserted.date moment)),
      next course]

end GermanLegalLean.BGB.MaintenanceArrears
