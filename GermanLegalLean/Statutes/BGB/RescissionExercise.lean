import GermanLegalLean.Statutes.BGB.RescissionEffects
import GermanLegalLean.Statutes.BGB.Receipt

namespace GermanLegalLean.BGB.RescissionExercise

open PerformanceBreach (Occurrence Record)
open RescissionEffects (AgreementKey Activation)

abbrev declarationSource := "bgb.349.1.declaration-to-other-party"
abbrev appointSource := "bgb.350.1.contractual-right-deadline"
abbrev expirySource := "bgb.350.2.expiry-without-timely-declaration"
abbrev jointlySource := "bgb.351.1.jointly-by-and-against-all"
abbrev jointExpirySource := "bgb.351.2.expiry-for-other-holders"
abbrev setoffSource := "bgb.352.1.prompt-setoff-after-withdrawal"
abbrev feeSource := "bgb.353.1.nonpayment-and-prompt-rejection"
abbrev feeCureSource := "bgb.353.2.prompt-late-payment-cures"
abbrev forfeitureSource := "bgb.354.1.contractual-forfeiture-entitles-withdrawal"
abbrev accessSource := "bgb.130.1.1.absence-and-receipt"

private def premise (label : String) (value : Evidence) (source : String) : Guard := .fact label value [source]
private def finding (id : String) (sources : List String) (subject outcome : String) (guard : Guard)
    (eventAt : Option Tick := none) : Branch String := ⟨id, sources, subject, outcome, guard, eventAt⟩

structure Roster where
  entitled : List String
  opposite : List String
  lawfullyAssigned : Evidence := .unknown
  complete : Evidence := .unknown
  deriving Repr

def Roster.known (r : Roster) (k : AgreementKey) : Guard := .all [
  premise "Beteiligte der Vertragsseiten sind für den bezeichneten Rücktrittsumfang rechtlich zugeordnet"
    r.lawfullyAssigned jointlySource,
  .check "Beteiligte sind benannt und nur auf einer Seite erfasst"
    (!r.entitled.isEmpty && !r.opposite.isEmpty &&
      (r.entitled ++ r.opposite).all (!·.isEmpty) &&
      (r.entitled ++ r.opposite).eraseDups.length == r.entitled.length + r.opposite.length),
  .check "Eine allein beteiligte Partei hat dieselbe Kennung wie die bezeichnete Vertragsseite"
    ((r.entitled.length != 1 || r.entitled.head? == some k.withdrawingParty) &&
      (r.opposite.length != 1 || r.opposite.head? == some k.otherParty))]

def Roster.member (r : Roster) (person : String) (holders : Bool) (source : String) : Guard :=
  let side := if holders then r.entitled else r.opposite
  premise s!"{person} gehört zum bezeichneten rechtlich betroffenen Beteiligtenkreis"
    (if side.contains person then .yes else absentEvidence r.complete) source

inductive Ground where
  | nonperformance (debt : String) | other | unknown | disputed
  deriving Repr

structure Context where
  key : AgreementKey
  roster : Roster
  rightBasis : RescissionEffects.Basis
  rightExistsFrom : Tick
  asOf : Tick
  applicableText : Evidence := .unknown
  rightOtherwiseAvailable : Evidence := .unknown
  ground : Ground := .unknown
  deriving Repr

def Context.identity (c : Context) (source : String) : Guard := .all [c.key.named, c.roster.known c.key,
  premise "Zeitliche Anwendbarkeit der ausgewerteten BGB-Fassung" c.applicableText source]

def Context.right (c : Context) (time : Tick) (source : String) : Guard := .all [c.identity source,
  premise "Rücktrittsrecht ist als vertraglich oder gesetzlich eingeordnet" c.rightBasis.qualifies source,
  .check "Betrachteter Zeitpunkt liegt im geprüften Zeitraum dieses Rücktrittsrechts"
    (c.rightExistsFrom ≤ time && time ≤ c.asOf),
  premise "Bezeichnetes Rücktrittsrecht besteht unter den gesondert geprüften übrigen Voraussetzungen"
    c.rightOtherwiseAvailable source]

inductive AccessProof where
  | verified (time : Tick) (legallyEffective : Evidence)
  | fromReceipt (ledger : Receipt.Case)
  | absent | unknown | disputed
  deriving Repr

def AccessProof.firstAt (access : AccessProof) (name recipient : String) : Option Tick := match access with
  | .verified time _ => some time
  | .fromReceipt ledger => (ledger.toStamp? name recipient).map (·.time)
  | _ => none

def AccessProof.qualification (access : AccessProof) (made : Occurrence) (recipient : String) (time : Tick)
    (source : String) : Guard := match access with
  | .verified received valid => .all [
      .check "Bezeugter Empfang folgt auf Abgabe oder fällt mit ihr zusammen und liegt bis zum Bezugspunkt"
        (made.atTime ≤ received && received ≤ time),
      premise s!"Eigener Prüfbeleg bestätigt rechtlich wirksamen Zugang bei {recipient}" valid source]
  | .fromReceipt ledger =>
    let certainlyAbsent := time ≤ ledger.asOf && (Receipt.Case.findings { ledger with asOf := time }).any
      (fun result => result.id == "receipt-no-effect-by" && result.supported)
    .all [
      .check "Empfangsakte betrifft dieselbe Erklärung, ihre Abgabezeit und genau diesen Adressaten"
        (ledger.declaration == made.name && ledger.addressee == recipient && ledger.madeAt == made.atTime),
      if certainlyAbsent then premise "Geschlossene Zugangsakte weist bis zur Bewertung keinen wirksamen Zugang aus" .no accessSource
      else match access.firstAt made.name recipient with
        | none => premise "Erster wirksamer Zugang nach der zugeordneten §§ 130 und 131-Akte" .unknown accessSource
        | some received => .check "Geprüfter erster wirksamer Zugang liegt bis zum Bezugspunkt"
            (made.atTime ≤ received && received ≤ time)]
  | .absent => premise s!"Ein wirksamer Zugang bei {recipient} liegt vor" .no source
  | .unknown => premise s!"Ein wirksamer Zugang bei {recipient} liegt vor" .unknown source
  | .disputed => premise s!"Ein wirksamer Zugang bei {recipient} liegt vor" .disputed source

structure Notice where
  key : AgreementKey
  made : Occurrence
  unmistakablyExercisesRight : Evidence := .unknown
  participants : List (String × Evidence) := []
  participantsComplete : Evidence := .unknown
  addressed : List (String × AccessProof) := []
  addresseesComplete : Evidence := .unknown
  countsForTimeLimit : Evidence := .unknown
  deriving Repr

def Notice.participant (notice : Notice) (person : String) : Guard :=
  let relevant := notice.participants.filter (·.1 == person)
  premise s!"Rücktrittserklärung ist für {person} abgegeben oder wirksam zuzurechnen"
    (match relevant with
      | [(_, value)] => value
      | [] => absentEvidence notice.participantsComplete
      | _ => .disputed) jointlySource

def Notice.accessFor (notice : Notice) (person : String) : AccessProof :=
  match notice.addressed.filter (·.1 == person) with
  | [(_, access)] => access
  | [] => match notice.addresseesComplete with
    | .yes => .absent | .disputed => .disputed | _ => .unknown
  | _ => .disputed

def Notice.words (n : Notice) (c : Context) (through : Tick) : Guard := .all [c.identity declarationSource,
  .check "Rücktrittserklärung erfasst genau diesen Vertrag, die Vertragsseiten und den geprüften Umfang"
    (n.key == c.key && !n.made.name.isEmpty),
  n.made.observed through "Rücktrittserklärung" [declarationSource],
  premise "Konkrete Erklärung ist als Ausübung des Rücktrittsrechts rechtlich festgestellt"
    n.unmistakablyExercisesRight declarationSource]

def Notice.addresses (n : Notice) (c : Context) (through : Tick) : Guard :=
  .all (c.roster.opposite.map (fun member => (n.accessFor member).qualification n.made member through declarationSource))

def Notice.qualified (n : Notice) (c : Context) (through : Tick) : Guard := .all [
  n.words c through,
  premise "Sämtliche auf beiden Vertragsseiten beteiligten Personen sind erfasst" c.roster.complete jointlySource,
  .all (c.roster.entitled.map n.participant), n.addresses c through]

def Notice.fullAccessAt (n : Notice) (c : Context) (through : Tick) : Option Tick :=
  if (n.qualified c through).established then
    (c.roster.opposite.filterMap (fun p => (n.accessFor p).firstAt n.made.name p)).max?
  else none

structure Deadline where
  key : AgreementKey
  notice : Occurrence
  setBy : String
  receivedByAllAt : Tick
  legallyNotified : Evidence := .unknown
  appropriate : Evidence := .unknown
  firstExcluded : Tick
  endLegallyDetermined : Evidence := .unknown
  deriving Repr

structure DeadlineFacts where
  noContractuallyAgreedDeadline : Evidence := .unknown
  appointed : Record Deadline := {}
  deriving Repr

def DeadlineFacts.maySet (f : DeadlineFacts) (c : Context) (time : Tick) : Guard := .all [
  c.right time appointSource,
  .deny (premise "Es handelt sich um ein gesetzliches Rücktrittsrecht" c.rightBasis.statutoryRight appointSource),
  premise "Eine Frist für die Ausübung des vertraglichen Rücktrittsrechts wurde nicht vereinbart"
    f.noContractuallyAgreedDeadline appointSource]

def DeadlineFacts.terms (f : DeadlineFacts) (c : Context) (ordered : Deadline → Guard := fun _ => .top) : Guard := .all [
  .deny (premise "Es handelt sich um ein gesetzliches Rücktrittsrecht" c.rightBasis.statutoryRight appointSource),
  premise "Eine Frist für die Ausübung des vertraglichen Rücktrittsrechts wurde nicht vereinbart"
    f.noContractuallyAgreedDeadline appointSource,
  f.appointed.guard "Wirksam von der anderen Seite gesetzte angemessene Ausübungsfrist" [appointSource] (fun d => .all [
    f.maySet c d.receivedByAllAt,
    .check "Fristsetzung betrifft gerade dieses Recht und ist konkret bezeichnet" (d.key == c.key && !d.notice.name.isEmpty),
    c.roster.member d.setBy false appointSource,
    d.notice.observed d.receivedByAllAt "Abgabe der Fristsetzung" [appointSource],
    premise "Fristsetzung ist namens der anderen Seite gegenüber den Berechtigten rechtlich wirksam bekannt gemacht"
      d.legallyNotified appointSource,
    premise "Frist ist im konkreten Fall angemessen" d.appropriate appointSource,
    premise "Fristablauf ist als erster ausgeschlossener Zeitpunkt rechtlich bestimmt" d.endLegallyDetermined expirySource,
    .check "Angemessene Frist beginnt vor dem ersten ausgeschlossenen Zeitpunkt" (d.receivedByAllAt < d.firstExcluded),
    ordered d])]

def DeadlineFacts.noticeAfterBoundary (f : DeadlineFacts) (c : Context) (time : Tick) : Guard :=
  f.terms c (fun d => .check s!"Rücktrittszugang t={time} ist ab Fristablauf t={d.firstExcluded}" (d.firstExcluded ≤ time))

def timedExercise (c : Context) (actions : Record Notice) (cutoff : Tick) : Guard :=
  actions.guard "Rechtlich für § 350 zählende Rücktrittserklärung vor Fristablauf" [expirySource] (fun n => .all [
    n.qualified c c.asOf,
    premise "Konkrete Erklärung zählt rechtlich als rechtzeitige Ausübung, einschließlich einschlägiger Sonderfragen"
      n.countsForTimeLimit expirySource,
    match n.fullAccessAt c c.asOf with
    | none => premise "Für den Fristvergleich benötigter letzter Zugang bei den notwendigen Beteiligten" .unknown expirySource
    | some received => .check s!"Letzter qualifizierter Zugang t={received} liegt strikt vor Ablauf t={cutoff}" (c.rightExistsFrom ≤ received && received < cutoff)])

def DeadlineFacts.elapsed (f : DeadlineFacts) (c : Context) (actions : Record Notice) : Guard :=
  f.terms c (fun d => .all [
    .check "Erster ausgeschlossener Zeitpunkt liegt bis zur Bewertung vor" (d.firstExcluded ≤ c.asOf),
    .deny (timedExercise c actions d.firstExcluded)])

structure MemberExtinction where
  key : AgreementKey
  holder : String
  occurred : Occurrence
  thisRightLegallyExtinguished : Evidence := .unknown
  deriving Repr

def MemberExtinction.bound (e : MemberExtinction) (c : Context) (through : Tick) : Guard := .all [
  c.identity jointExpirySource,
  .check "Erlöschensbefund ist dem konkreten gemeinsamen Rücktrittsrecht zugeordnet"
    (e.key == c.key && !e.occurred.name.isEmpty && c.rightExistsFrom ≤ e.occurred.atTime),
  c.roster.member e.holder true jointExpirySource,
  e.occurred.observed through "Erlöschen für die bezeichnete rücktrittsberechtigte Person" [jointExpirySource],
  premise "Gerade das bisher für diese Person bestehende Recht ist rechtlich erloschen" e.thisRightLegallyExtinguished jointExpirySource]

def jointExtinction (c : Context) (record : Record MemberExtinction) (through : Tick) : Guard :=
  record.guard "Einschlägiges Erlöschen für einen Mitberechtigten" [jointExpirySource] (fun e => e.bound c through)

structure Setoff where
  key : AgreementKey
  declaration : Occurrence
  madeBy : String
  toOtherSide : String
  effectiveReceiptAt : Tick
  suitableAt : Tick
  groundedDebt : String
  counterclaim : String
  wouldDischargeThisDebt : Evidence := .unknown
  legallyEffectiveDeclaration : Evidence := .unknown
  promptlyAfterWithdrawal : Evidence := .unknown
  deriving Repr

def Setoff.affects (s : Setoff) (c : Context) (effectiveWithdrawal : Tick) : Guard :=
  let grounded := match c.ground with
    | .nonperformance original => .check "Aufrechnung betrifft genau die den Rücktritt auslösende Nichterfüllung"
        (!original.isEmpty && s.groundedDebt == original)
    | .other => .bottom
    | .unknown => premise "Rücktrittsgrund ist die Nichterfüllung der bezeichneten Verbindlichkeit" .unknown setoffSource
    | .disputed => premise "Rücktrittsgrund ist die Nichterfüllung der bezeichneten Verbindlichkeit" .disputed setoffSource
  .all [c.identity setoffSource, grounded,
    .check "Aufrechnung und Rücktritt beziehen sich auf dieselbe Leistungsbeziehung"
      (s.key == c.key && !s.counterclaim.isEmpty && !s.declaration.name.isEmpty),
    c.roster.member s.madeBy false setoffSource, c.roster.member s.toOtherSide true setoffSource,
    .check "Rechtlich belegte Aufrechnungslage bestand vor oder bei dem wirksamen Rücktritt"
      (c.rightExistsFrom ≤ effectiveWithdrawal && s.suitableAt ≤ effectiveWithdrawal),
    premise "Schuldner konnte sich durch diese Aufrechnung von genau der den Rücktritt tragenden Verbindlichkeit befreien"
      s.wouldDischargeThisDebt setoffSource,
    s.declaration.observed s.effectiveReceiptAt "Abgabe der Aufrechnungserklärung" [setoffSource],
    .check "Wirksame Aufrechnungserklärung erfolgt nach dem Rücktritt und spätestens bei Bewertung"
      (effectiveWithdrawal < s.effectiveReceiptAt && s.effectiveReceiptAt ≤ c.asOf),
    premise "Aufrechnung ist gegenüber der anderen Vertragsseite im bezeichneten Umfang rechtswirksam erklärt"
      s.legallyEffectiveDeclaration setoffSource,
    premise "Aufrechnung ist nach dem konkreten Rücktritt unverzüglich erklärt" s.promptlyAfterWithdrawal setoffSource]

structure FeePayment where
  key : AgreementKey
  payment : Occurrence
  paidBy : String
  paidTo : String
  paidThisFeeInFull : Evidence := .unknown
  answersRejection : Option String := none
  promptAsToThatRejection : Evidence := .unknown
  effectFrom : Option Tick := none
  effectFromLegallyDetermined : Evidence := .unknown
  deriving Repr

def FeePayment.bound (p : FeePayment) (c : Context) (through : Tick) (source : String) : Guard := .all [
  .check "Zahlung ist genau dem Reugeld dieses Vertrags und Rücktritts zugeordnet"
    (p.key == c.key && !p.payment.name.isEmpty),
  c.roster.member p.paidBy true source, c.roster.member p.paidTo false source,
  p.payment.observed through "Entrichtung des Reugelds" [source],
  premise "Das in diesem Rücktrittskontext geschuldete Reugeld wurde vollständig entrichtet"
    p.paidThisFeeInFull source]

structure FeeRejection where
  key : AgreementKey
  noticeName : String
  declaration : Occurrence
  madeBy : String
  toWithdrawingSide : String
  effectiveReceiptAt : Tick
  legallyEffective : Evidence := .unknown
  dueToLackOfFee : Evidence := .unknown
  promptlyAfterNotice : Evidence := .unknown
  deriving Repr

def FeeRejection.qualifies (r : FeeRejection) (c : Context) (n : Notice) (originalAccess : Tick) : Guard := .all [
  .check "Zurückweisung betrifft den bezeichneten Vertrag und genau diese Rücktrittserklärung"
    (r.key == c.key && r.noticeName == n.made.name && !r.declaration.name.isEmpty),
  c.roster.member r.madeBy false feeSource, c.roster.member r.toWithdrawingSide true feeSource,
  r.declaration.observed r.effectiveReceiptAt "Abgabe der Zurückweisung" [feeSource],
  .check "Zurückweisung begründet ihren Wirksamkeitszeitpunkt frühestens beim Zugang des Rücktritts"
    (originalAccess ≤ r.declaration.atTime && r.effectiveReceiptAt ≤ c.asOf),
  premise "Zurückweisung gegenüber der anderen Vertragsseite im konkreten Umfang ist rechtlich wirksam"
    r.legallyEffective feeSource,
  premise "Zurückweisung gerade wegen des nicht entrichteten Reugelds" r.dueToLackOfFee feeSource,
  premise "Zurückweisung ist nach Zugang dieser Erklärung unverzüglich" r.promptlyAfterNotice feeSource]

structure FeeFacts where
  requiredForThisRight : Evidence := .unknown
  anchorAt : Option Tick := none
  anchorLegallyDetermined : Evidence := .unknown
  payments : List FeePayment := []
  paymentRecordClosedThrough : Option Tick := none
  paymentRecordClosed : Evidence := .unknown
  rejection : Record FeeRejection := {}
  rejectionWindowEnded : Evidence := .unknown
  deriving Repr

def FeeFacts.applies (f : FeeFacts) : Guard :=
  premise "Gerade dieses Rücktrittsrecht ist gegen Zahlung eines Reugelds vorbehalten" f.requiredForThisRight feeSource

def FeeFacts.paymentsBy (f : FeeFacts) (c : Context) (time : Tick) (source : String) : Guard :=
  let covered := f.paymentRecordClosedThrough.any (time ≤ ·)
  let other := premise "In vollständiger Akte fehlende anderweitige bezeugte Reugeldzahlung bis zum maßgeblichen Zeitpunkt"
    (if covered then absentEvidence f.paymentRecordClosed else .unknown) source
  .any (other :: f.payments.map (fun p => p.bound c time source))

def FeeFacts.early (f : FeeFacts) (c : Context) (n : Notice) (originalAccess : Tick) : Guard :=
  match f.anchorAt with
  | none => premise "Rechtlich einschlägiger Zeitpunkt der Erklärung für das Reugeld" .unknown feeSource
  | some time => .all [
    premise "Für vor oder bei der Erklärung ist die bezeugte Zeitmarke rechtlich einschlägig"
      f.anchorLegallyDetermined feeSource,
    .check "Zeitmarke bezeichnet Abgabe oder Wirksamwerden gerade dieser Erklärung"
      (time == n.made.atTime || time == originalAccess), f.paymentsBy c time feeSource]

def FeeFacts.qualifiedRejection (f : FeeFacts) (c : Context) (n : Notice) (originalAccess : Tick)
    (extra : FeeRejection → Guard := fun _ => .top) : Guard :=
  f.rejection.guard "Rechtlich wirksame zurückweisende Erklärung wegen fehlenden Reugelds" [feeSource]
    (fun r => .all [r.qualifies c n originalAccess, extra r])

def FeeFacts.defect (f : FeeFacts) (c : Context) (n : Notice) (originalAccess : Tick) : Guard :=
  .all [f.applies, .deny (f.early c n originalAccess), f.qualifiedRejection c n originalAccess]

def FeeFacts.ordinaryEffect (f : FeeFacts) (c : Context) (n : Notice) (originalAccess : Tick) : Guard :=
  .any [.deny f.applies, f.early c n originalAccess,
    .all [premise "Möglichkeit einer unverzüglichen Zurückweisung ist zeitlich abgeschlossen"
      f.rejectionWindowEnded feeSource, .deny (f.qualifiedRejection c n originalAccess)]]

def FeeFacts.cures (f : FeeFacts) (c : Context) (n : Notice) (originalAccess : Tick) : List (FeePayment × Guard) :=
  f.payments.map fun p => (p, .all [f.applies, .deny (f.early c n originalAccess),
    p.bound c c.asOf feeCureSource,
    f.qualifiedRejection c n originalAccess (fun r => .all [
      .check "Entrichtung betrifft gerade diese Zurückweisung und folgt auf deren wirksamen Zugang"
        (p.answersRejection == some r.declaration.name && r.effectiveReceiptAt < p.payment.atTime),
      premise "Entrichtung erfolgt in rechtlich ausreichender Unverzüglichkeit nach dieser Zurückweisung"
        p.promptAsToThatRejection feeCureSource]),
    premise "Wirkungsbeginn nach bezeugter Heilung ist rechtlich bestimmt"
      p.effectFromLegallyDetermined feeCureSource,
    match p.effectFrom with
    | none => premise "Zeitlicher Wirkungsbeginn der geheilten Erklärung" .unknown feeCureSource
    | some t => .check "Bezeugter Wirkungsbeginn entspricht dem ursprünglichen Zugang oder dem tatsächlichen Heilungsereignis"
        (t == originalAccess || t == p.payment.atTime)])

structure ForfeitureClause where
  key : AgreementKey
  obligation : String
  relevantDebtor : String
  potentialClaimant : String
  consequence : String
  effectiveForfeitureTerm : Evidence := .unknown
  agreedAt : Tick
  condition : Occurrence
  nonperformanceMatchesClause : Evidence := .unknown
  deriving Repr

def ForfeitureClause.entitles (f : ForfeitureClause) (c : Context) : Guard := .all [
  c.identity forfeitureSource,
  .check "Verwirkungsklausel bezeichnet dieses Schuldverhältnis, die Verbindlichkeit und betroffene Rechte"
    (f.key == c.key && !f.obligation.isEmpty && !f.consequence.isEmpty && !f.condition.name.isEmpty),
  c.roster.member f.potentialClaimant true forfeitureSource,
  c.roster.member f.relevantDebtor false forfeitureSource,
  premise "Vertrag ist mit wirksamem Vorbehalt des Rechtsverlusts gerade wegen Nichtleistung geschlossen"
    f.effectiveForfeitureTerm forfeitureSource,
  f.condition.observed c.asOf "Eintritt des vereinbarten Falls der Nichterfüllung" [forfeitureSource],
  .check "Auslösende Nichterfüllung liegt frühestens beim wirksamen Vorbehalt" (f.agreedAt ≤ f.condition.atTime),
  premise "Gerade die nicht erfüllte Verpflichtung löst diesen vertraglichen Vorbehalt aus"
    f.nonperformanceMatchesClause forfeitureSource]

/-- § 354 supplies the right after the stated event. Its classification for
    other provisions remains part of the context. -/
def ForfeitureClause.toContext? (f : ForfeitureClause) (c : Context) : Option Context :=
  if (f.entitles c).established && c.rightOtherwiseAvailable != .no && c.rightOtherwiseAvailable != .disputed then
    some { c with
      rightExistsFrom := f.condition.atTime
      rightOtherwiseAvailable := .yes
      ground := .nonperformance f.obligation }
  else none

def clauseRule (c : Context) (f : ForfeitureClause) : Branch String :=
  finding "forfeiture-clause-gives-creditor-right-to-withdraw" [forfeitureSource] c.key.contract
    "Der Gläubiger kann aufgrund des eingetretenen Vorbehalts zurücktreten. Die Ausübung wird gesondert geprüft."
    (f.entitles c) (some f.condition.atTime)

structure ExerciseFacts where
  context : Context
  notices : Record Notice := {}
  deadline : DeadlineFacts := {}
  individualExtinction : Record MemberExtinction := {}
  setoff : Record Setoff := {}
  fee : FeeFacts := {}
  deriving Repr

def ExerciseFacts.multipleHolders (f : ExerciseFacts) : Guard := .all [
  f.context.identity jointExpirySource,
  premise "Mehr als eine Person ist in dieser Rolle rücktrittsberechtigt"
    (if 1 < f.context.roster.entitled.length then .yes else absentEvidence f.context.roster.complete) jointExpirySource]

def ExerciseFacts.groupExpiry (f : ExerciseFacts) (time : Tick) : Guard :=
  .all [f.multipleHolders, jointExtinction f.context f.individualExtinction time]

def ExerciseFacts.expiredAt (f : ExerciseFacts) (time : Tick) : Guard :=
  f.deadline.terms f.context (fun d => .all [
    .check "Ausübungsfrist ist beim geprüften Zeitpunkt abgelaufen" (d.firstExcluded ≤ time),
    .deny (timedExercise f.context f.notices d.firstExcluded)])

def ExerciseFacts.setoffBy (f : ExerciseFacts) (orig : Tick) : Guard :=
  let relevant := match f.context.ground with
    | .nonperformance _ => Guard.top
    | .other => Guard.bottom
    | .unknown => premise "Rücktritt beruht auf Nichterfüllung" .unknown setoffSource
    | .disputed => premise "Rücktritt beruht auf Nichterfüllung" .disputed setoffSource
  .all [relevant, f.setoff.guard "Aufrechnung des Schuldners nach dem konkreten Rücktritt" [setoffSource]
    (fun s => s.affects f.context orig)]

private def ExerciseFacts.effectivePath (f : ExerciseFacts) (n : Notice) (received : Tick) (time : Option Tick)
    (fee : Guard) : Guard := .all [n.qualified f.context f.context.asOf,
  f.context.right received declarationSource,
  .deny (f.deadline.noticeAfterBoundary f.context received),
  .deny (f.groupExpiry received), fee,
  match time with
  | none => premise "Rechtlich bestimmter Beginn der Wirkungen" .unknown declarationSource
  | some t => .all [f.context.right t declarationSource, .deny (f.expiredAt t), .deny (f.groupExpiry t)]]

private def ExerciseFacts.candidates (f : ExerciseFacts) : List (Option Tick × Guard) :=
  match f.notices.selected with
  | none => [(none, premise "Rechtlich zugeordnete Rücktrittserklärung"
      (absentEvidence f.notices.closed) declarationSource)]
  | some n => match n.fullAccessAt f.context f.context.asOf with
    | none => [(none, f.notices.guard "Zugang der wirksamen Rücktrittserklärung" [declarationSource]
        (fun v => .all [v.qualified f.context f.context.asOf,
          premise "Letzter für § 349 oder § 351 erforderlicher Zugangszeitpunkt" .unknown declarationSource]))]
    | some received =>
      let ordinary := (some received, f.effectivePath n received (some received) (f.fee.ordinaryEffect f.context n received))
      ordinary :: (f.fee.cures f.context n received).map (fun (p, evidence) =>
        (p.effectFrom, f.effectivePath n received p.effectFrom evidence))

def ExerciseFacts.coherentTime (f : ExerciseFacts) : Guard :=
  let times := (f.candidates.filterMap (fun (time, guard) => if guard.established then time else none)).eraseDups
  if times.length ≤ 1 then .top else
    premise "Für denselben Rücktritt sind unterschiedliche rechtliche Wirkungszeitpunkte belegt"
      .disputed declarationSource

def ExerciseFacts.affectedBySetoff (f : ExerciseFacts) : Guard :=
  .all [f.coherentTime, .any (f.candidates.map (fun (time, basis) => .all [basis,
    match time with
    | some t => f.setoffBy t
    | none => premise "Zeitpunkt eines zunächst wirksamen Rücktritts für die § 352-Prüfung" .unknown setoffSource]))]

def ExerciseFacts.effectiveCandidates (f : ExerciseFacts) : List (Option Tick × Guard) :=
  f.candidates.map (fun (time, basis) => (time, .all [basis, f.coherentTime,
    match time with
    | some t => .deny (f.setoffBy t)
    | none => premise "Zeitlicher Bezug einer möglichen Aufrechnungswirkung" .unknown setoffSource]))

def ExerciseFacts.effectiveAt (f : ExerciseFacts) : Option Tick :=
  match (f.effectiveCandidates.filterMap (fun (time,basis) => if basis.established then time else none)).eraseDups with
  | [time] => some time
  | _ => none

/-- Die derzeitige Aktivierungsschnittstelle der Rückgewähr ist auf zwei
    individualisierte Parteien zugeschnitten. Die Ausübung in Mehrpersonenfällen
    ist unabhängig davon nach § 351 auswertbar. -/
def ExerciseFacts.toActivation? (f : ExerciseFacts) : Option Activation :=
  if f.context.roster.entitled == [f.context.key.withdrawingParty] && f.context.roster.opposite == [f.context.key.otherParty] then
    f.effectiveAt.map (fun time => ⟨f.context.key, ⟨"Belegte Wirksamkeit des ausgeübten Rücktritts", time, .yes⟩,
      f.context.rightBasis, .yes, .yes, f.context.applicableText⟩)
  else none

def ExerciseFacts.noticeRules (f : ExerciseFacts) : List (Branch String) :=
  let c := f.context
  let declaration := f.notices.guard "Qualifizierte Rücktrittserklärung für die bezeichneten Vertragsparteien"
    [declarationSource, jointlySource] (fun n => n.qualified c c.asOf)
  let received := f.notices.selected.bind (fun n => n.fullAccessAt c c.asOf)
  let joint := premise "Auf mindestens einer Vertragsseite sind mehrere Personen beteiligt"
    (if 1 < c.roster.entitled.length || 1 < c.roster.opposite.length then .yes else absentEvidence c.roster.complete) jointlySource
  [finding "withdrawal-notice-delivered-to-other-side" [declarationSource] c.key.contract
      "Die Rücktrittserklärung ist der anderen Vertragsseite rechtlich wirksam zugegangen."
      declaration received,
   finding "joint-exercise-by-and-against-all" [jointlySource] c.key.contract
      "Alle erforderlichen Berechtigten haben die Ausübung erklärt. Die Erklärung ist allen erforderlichen Gegenseiten zugegangen."
      (.all [joint, declaration]) received,
   finding "one-holders-expiry-extends-to-others" [jointExpirySource] c.key.contract
      "Das für einen Mitberechtigten eingetretene Erlöschen erfasst die übrigen Berechtigten desselben Rücktrittsrechts."
      (f.groupExpiry c.asOf) (f.individualExtinction.selected.map (·.occurred.atTime))]

def ExerciseFacts.deadlineRules (f : ExerciseFacts) : List (Branch String) :=
  let c := f.context
  let last := f.deadline.appointed.selected.map (·.firstExcluded)
  [finding "counterparty-may-set-contractual-withdrawal-deadline" [appointSource] c.key.contract
      "Bei fehlender vereinbarter Frist kann die andere Vertragsseite eine angemessene Ausübungsfrist bestimmen."
      (f.deadline.maySet c c.asOf),
   finding "contractual-withdrawal-expired-after-deadline" [expirySource] c.key.contract
      "Das vertragliche Recht ist seit dem belegten Ablauf erloschen, weil keine für § 350 rechtzeitig zählende Erklärung vorliegt."
      (f.deadline.elapsed c f.notices) last]

def ExerciseFacts.feeRules (f : ExerciseFacts) : List (Branch String) :=
  let c := f.context
  match f.notices.selected, f.notices.selected.bind (fun n => n.fullAccessAt c c.asOf) with
  | some n, some received =>
    let defect := f.fee.defect c n received
    let cures := f.fee.cures c n received
    [finding "withdrawal-initially-ineffective-after-fee-rejection" [feeSource] c.key.contract
        "Fehlende rechtzeitige Reugeldentrichtung und unverzügliche Zurückweisung aus diesem Grund hindern die Wirksamkeit des Rücktritts zunächst."
        defect (f.fee.rejection.selected.map (·.effectiveReceiptAt))] ++
    cures.zipIdx.map (fun ((p, evidence), index) => finding s!"withdrawal-fee-cure-{index}" [feeCureSource] c.key.contract
      "Der bezeugte rechtzeitige Zahlungsvorgang nach der einschlägigen Zurückweisung heilt diesen Einwand gegen die Erklärung. Andere Ausübungsvoraussetzungen werden eigenständig geprüft."
      evidence (some p.payment.atTime))
  | _, _ => [finding "withdrawal-initially-ineffective-after-fee-rejection" [feeSource] c.key.contract
      "Fehlende rechtzeitige Reugeldentrichtung und unverzügliche Zurückweisung aus diesem Grund hindern die Wirksamkeit des Rücktritts zunächst."
      (.all [f.fee.applies, premise "Rechtlich zugeordneter Zugang der Rücktrittserklärung für die Reugeldprüfung" .unknown feeSource])]

def ExerciseFacts.rules (f : ExerciseFacts) : List (Branch String) :=
  let c := f.context
  f.noticeRules ++ f.deadlineRules ++ f.feeRules ++ [
    finding "prompt-setoff-invalidates-withdrawal-for-nonperformance" [setoffSource] c.key.contract
      "Die wirksame unverzügliche Aufrechnung lässt den zuvor aus genau dieser Nichterfüllung ausgeübten Rücktritt unwirksam werden."
      f.affectedBySetoff (f.setoff.selected.map (·.effectiveReceiptAt)),
    finding "withdrawal-effective-in-checked-scope"
      [declarationSource, expirySource, jointExpirySource, setoffSource, feeSource, feeCureSource] c.key.contract
      "Die Rücktrittserklärung ist im geprüften Umfang zum bezeichneten rechtlichen Zeitpunkt wirksam."
      (.any (f.effectiveCandidates.map (·.2))) f.effectiveAt]


namespace Examples

open PerformanceBreach.Examples (absentRecord recorded occurred)

def key : AgreementKey := RescissionEffects.Examples.agreement

def parties : Roster := ⟨[key.withdrawingParty], [key.otherParty], .yes, .yes⟩

def context : Context := ⟨key, parties, .contractual, 10, 60, .yes, .yes, .other⟩

def receipt : Receipt.Case := {
  Receipt.Examples.normal with
  declaration := "Erklärung R"
  addressee := key.otherParty
  madeAt := 23
  asOf := 60
  deliveries := [{ time := 30, reachedControl := .yes, ordinaryKnowledgePossible := .yes }] }

def notice : Notice := {
  key
  made := occurred "Erklärung R" 23
  unmistakablyExercisesRight := .yes
  participants := [(key.withdrawingParty, .yes)]
  participantsComplete := .yes
  addressed := [(key.otherParty, .fromReceipt receipt)]
  addresseesComplete := .yes
  countsForTimeLimit := .yes }

def directAt (time : Tick) : Notice :=
  { notice with addressed := [(key.otherParty, .verified time .yes)] }

def withoutFee : FeeFacts := { requiredForThisRight := .no, rejection := absentRecord }

def ordinary : ExerciseFacts := {
  context
  notices := recorded notice
  deadline := ⟨.yes, absentRecord⟩
  individualExtinction := absentRecord
  setoff := absentRecord
  fee := withoutFee }

def deadline : Deadline := ⟨key, occurred "Angemessene Ausübungsfrist gesetzt" 20, key.otherParty, 21, .yes, .yes, 35, .yes⟩

def withDeadline : ExerciseFacts := { ordinary with deadline := ⟨.yes, recorded deadline⟩ }

def groupKey : AgreementKey := ⟨"Vertrag G", "Gemeinsames Rücktrittsrecht", "Berechtigte Seite A", "Andere Seite B"⟩

def groupRoster : Roster := ⟨["A1", "A2"], ["B1", "B2"], .yes, .yes⟩

def groupNotice : Notice := {
  notice with
  key := groupKey
  participants := [("A1", .yes), ("A2", .yes)]
  addressed := [("B1", .verified 28 .yes), ("B2", .verified 33 .yes)] }

def joint : ExerciseFacts := {
  ordinary with
  context := { context with key := groupKey, roster := groupRoster }
  notices := recorded groupNotice }

def extinctOne : MemberExtinction := ⟨groupKey, "A2", occurred "Recht eines Mitberechtigten erloschen" 31, .yes⟩

def netting : Setoff := {
  key
  declaration := occurred "Aufrechnungserklärung mit unbedingter Gegenforderung" 34
  madeBy := key.otherParty
  toOtherSide := key.withdrawingParty
  effectiveReceiptAt := 37
  suitableAt := 25
  groundedDebt := "Zahlungsverbindlichkeit Z"
  counterclaim := "Aufrechenbare Gegenforderung D"
  wouldDischargeThisDebt := .yes
  legallyEffectiveDeclaration := .yes
  promptlyAfterWithdrawal := .yes }

def withSetoff : ExerciseFacts := {
  ordinary with
  context := { context with ground := .nonperformance netting.groundedDebt }
  setoff := recorded netting }

def objection : FeeRejection := ⟨key, notice.made.name, occurred "Reugeldzurückweisung W" 31,
  key.otherParty, key.withdrawingParty, 32, .yes, .yes, .yes⟩

def feePaid (time : Tick) : FeePayment := {
  key
  payment := occurred "Tatsächliche Zahlung des vollen Reugeldes" time
  paidBy := key.withdrawingParty
  paidTo := key.otherParty
  paidThisFeeInFull := .yes }

def feeDue : FeeFacts := {
  requiredForThisRight := .yes
  anchorAt := some 30
  anchorLegallyDetermined := .yes
  payments := []
  paymentRecordClosedThrough := some 60
  paymentRecordClosed := .yes
  rejection := recorded objection
  rejectionWindowEnded := .yes }

def withFee : ExerciseFacts := { ordinary with fee := feeDue }

def promptlyPaid : FeePayment := {
  feePaid 35 with
  answersRejection := some objection.declaration.name
  promptAsToThatRejection := .yes
  effectFrom := some 35
  effectFromLegallyDetermined := .yes }

def forfeiture : ForfeitureClause := ⟨key, "Zahlungsverbindlichkeit Z", key.otherParty, key.withdrawingParty,
  "Vorbehalt über Verlust des schuldnerischen Rechts aus Vertrag K", .yes, 10, occurred "Auslösende Nichterfüllung" 18, .yes⟩

def status (rules : List (Branch String)) (id : String) : Option Evidence :=
  (rules.find? (·.id == id)).map fun branch =>
    if branch.supported then .yes else if branch.guard.established false then .no else .unknown

def timeOf (rules : List (Branch String)) (id : String) : Option Tick :=
  (rules.find? (fun branch => branch.id == id && branch.supported)).bind (·.eventAt)

set_option maxHeartbeats 3200000

theorem noticeRequiresAccessToTheCorrectOtherParty :
    timeOf ordinary.rules "withdrawal-notice-delivered-to-other-side" = some 30 ∧
    ordinary.effectiveAt = some 30 ∧
    status ({ ordinary with notices := recorded { notice with addressed := [(key.withdrawingParty, .verified 30 .yes)] } } : ExerciseFacts).rules
      "withdrawal-notice-delivered-to-other-side" = some .no ∧
    status ({ ordinary with notices := recorded { notice with addressed := [(key.otherParty, .fromReceipt { receipt with deliveryHistoryClosed := .unknown })] } } : ExerciseFacts).rules
      "withdrawal-notice-delivered-to-other-side" = some .unknown := by decide

theorem deadlineRequiresContractualRightAndStrictTimeliness :
    status withDeadline.rules "counterparty-may-set-contractual-withdrawal-deadline" = some .yes ∧
    withDeadline.effectiveAt = some 30 ∧
    ({ withDeadline with notices := recorded (directAt 34) } : ExerciseFacts).effectiveAt = some 34 ∧
    timeOf ({ withDeadline with notices := recorded (directAt 35) } : ExerciseFacts).rules
      "contractual-withdrawal-expired-after-deadline" = some 35 ∧
    ({ withDeadline with notices := recorded (directAt 35) } : ExerciseFacts).effectiveAt = none ∧
    status ({ withDeadline with context := { context with rightBasis := .statutory } } : ExerciseFacts).rules
      "counterparty-may-set-contractual-withdrawal-deadline" = some .no ∧
    ({ withDeadline with context := { context with rightBasis := .statutory }, deadline := {} } : ExerciseFacts).effectiveAt = some 30 ∧
    status ({ withDeadline with notices := {} } : ExerciseFacts).rules
      "contractual-withdrawal-expired-after-deadline" = some .unknown := by decide

theorem groupNeedsAllAddressedAndActingParties :
    joint.effectiveAt = some 33 ∧
    status joint.rules "joint-exercise-by-and-against-all" = some .yes ∧
    joint.toActivation?.isNone = true ∧
    status ({ joint with notices := recorded { groupNotice with participants := [("A1", .yes)] } } : ExerciseFacts).rules
      "joint-exercise-by-and-against-all" = some .no ∧
    status ({ joint with notices := recorded { groupNotice with addressed := [("B1", .verified 28 .yes)] } } : ExerciseFacts).rules
      "joint-exercise-by-and-against-all" = some .no ∧
    status ({ joint with notices := recorded { groupNotice with addressed := [("B1", .verified 28 .yes)], addresseesComplete := .unknown } } : ExerciseFacts).rules
      "joint-exercise-by-and-against-all" = some .unknown := by decide

theorem groupExpiryMattersWhenItPrecedesExercise :
    timeOf ({ joint with individualExtinction := recorded extinctOne } : ExerciseFacts).rules
      "one-holders-expiry-extends-to-others" = some 31 ∧
    ({ joint with individualExtinction := recorded extinctOne } : ExerciseFacts).effectiveAt = none ∧
    ({ joint with individualExtinction := recorded { extinctOne with occurred := occurred "Späterer Befund" 38 } } : ExerciseFacts).effectiveAt = some 33 ∧
    status ({ joint with individualExtinction := recorded { extinctOne with holder := "Fremde Person" } } : ExerciseFacts).rules
      "one-holders-expiry-extends-to-others" = some .no := by decide

theorem onlyTheMatchedPromptSetoffInvalidatesThisWithdrawal :
    timeOf withSetoff.rules "prompt-setoff-invalidates-withdrawal-for-nonperformance" = some 37 ∧
    withSetoff.effectiveAt = none ∧
    ({ withSetoff with setoff := recorded { netting with promptlyAfterWithdrawal := .no } } : ExerciseFacts).effectiveAt = some 30 ∧
    ({ withSetoff with setoff := recorded { netting with groundedDebt := "Andere Verbindlichkeit" } } : ExerciseFacts).effectiveAt = some 30 ∧
    ({ withSetoff with setoff := recorded { netting with suitableAt := 35 } } : ExerciseFacts).effectiveAt = some 30 ∧
    ({ withSetoff with context := context } : ExerciseFacts).effectiveAt = some 30 ∧
    status ({ withSetoff with setoff := recorded { netting with wouldDischargeThisDebt := .unknown } } : ExerciseFacts).rules
      "prompt-setoff-invalidates-withdrawal-for-nonperformance" = some .unknown := by decide

theorem onlyMissingFeeAndPromptMatchedRejectionBlockEffect :
    timeOf withFee.rules "withdrawal-initially-ineffective-after-fee-rejection" = some 32 ∧
    withFee.effectiveAt = none ∧
    ({ withFee with fee := { feeDue with payments := [feePaid 30] } } : ExerciseFacts).effectiveAt = some 30 ∧
    ({ withFee with fee := { feeDue with rejection := recorded { objection with dueToLackOfFee := .no } } } : ExerciseFacts).effectiveAt = some 30 ∧
    ({ withFee with fee := { feeDue with rejection := recorded { objection with promptlyAfterNotice := .no } } } : ExerciseFacts).effectiveAt = some 30 ∧
    status ({ withFee with fee := { feeDue with paymentRecordClosedThrough := some 28 } } : ExerciseFacts).rules
      "withdrawal-initially-ineffective-after-fee-rejection" = some .unknown ∧
    status ({ withFee with fee := { feeDue with rejection := absentRecord, rejectionWindowEnded := .unknown } } : ExerciseFacts).rules
      "withdrawal-effective-in-checked-scope" = some .unknown := by decide

set_option maxRecDepth 8192 in
theorem promptReugeldCureHasItsOwnTemporalAnchor :
    timeOf ({ withFee with fee := { feeDue with payments := [promptlyPaid] } } : ExerciseFacts).rules
      "withdrawal-fee-cure-0" = some 35 ∧
    ({ withFee with fee := { feeDue with payments := [promptlyPaid] } } : ExerciseFacts).effectiveAt = some 35 ∧
    ({ withFee with fee := { feeDue with payments := [feePaid 31] } } : ExerciseFacts).effectiveAt = none ∧
    ({ withFee with fee := { feeDue with payments := [{ promptlyPaid with promptAsToThatRejection := .no }] } } : ExerciseFacts).effectiveAt = none ∧
    ({ withFee with fee := { feeDue with payments := [{ promptlyPaid with effectFrom := some 30 }] } } : ExerciseFacts).effectiveAt = some 30 ∧
    ({ withFee with fee := { feeDue with payments := [promptlyPaid, { promptlyPaid with effectFrom := some 30 }] } } : ExerciseFacts).effectiveAt = none := by decide

theorem forfeitureCreatesARightAndStillNeedsExercise :
    (clauseRule context forfeiture).supported = true ∧
    (clauseRule context { forfeiture with nonperformanceMatchesClause := .no }).supported = false ∧
    (forfeiture.toContext? { context with rightOtherwiseAvailable := .unknown }).any (fun c => c.rightExistsFrom == 18) = true ∧
    ({ ordinary with notices := absentRecord } : ExerciseFacts).toActivation?.isNone = true := by decide

set_option maxRecDepth 8192 in
theorem exercisedWithdrawalActivatesTheMatchedRestitution :
    (ordinary.toActivation?.map (·.event.atTime)) = some 30 ∧
    (ordinary.toActivation?.map (fun a =>
      let original := RescissionEffects.Examples.returnItem
      let integrated := { original with slice := { original.slice with activation := a } }
      integrated.inKind.established)) = some true ∧
    withSetoff.toActivation?.isNone = true := by decide

private def demo (id description : String) (c : Context) (rules : List (Branch String))
    (issues : List String := []) : PackageCase := ⟨"rxa-" ++ id, description, rules, some c.asOf, [], issues⟩

private def exerciseDemo (id description : String) (f : ExerciseFacts) : PackageCase := demo id description f.context f.rules

private def actualReturn (f : ExerciseFacts) : List (Branch String) :=
  match f.toActivation? with
  | none => []
  | some activation =>
    let r := RescissionEffects.Examples.returnItem
    ({ r with slice := { r.slice with activation } } : RescissionEffects.ReturnCase).rules

private def exerciseAfterClause : ExerciseFacts :=
  let c := { context with rightOtherwiseAvailable := .unknown }
  { ordinary with context := (forfeiture.toContext? c).getD c }

private def clauseAndSetoff (debt : String) : ExerciseFacts :=
  let original := { context with ground := .nonperformance "Andere frühere Verpflichtung", rightOtherwiseAvailable := .unknown }
  { ordinary with
    context := (forfeiture.toContext? original).getD original
    setoff := recorded { netting with groundedDebt := debt } }

theorem forfeitureBindsTheOnlyDebtThatCanSupportSetoff :
    (clauseAndSetoff "Andere frühere Verpflichtung").effectiveAt = some 30 ∧
    status (clauseAndSetoff "Andere frühere Verpflichtung").rules
      "prompt-setoff-invalidates-withdrawal-for-nonperformance" = some .no ∧
    (clauseAndSetoff forfeiture.obligation).effectiveAt = none ∧
    status (clauseAndSetoff forfeiture.obligation).rules
      "prompt-setoff-invalidates-withdrawal-for-nonperformance" = some .yes := by decide

def cases : List PackageCase := [
  exerciseDemo "ordinary-notice" "Der Rücktritt geht dem richtigen Vertragsteil bei t30 zu. Die Abgabe erfolgte bei t23." ordinary,
  exerciseDemo "wrong-recipient" "Die zurücktretende Person adressiert die Erklärung allein an die eigene Seite."
    { ordinary with notices := recorded { notice with addressed := [(key.withdrawingParty, .verified 30 .yes)] } },
  exerciseDemo "receipt-access-open" "Zugang bei t30 ist beobachtet. Die Zugangsakte konnte den rechtlich ersten Zugang noch nicht abschließend bestimmen."
    { ordinary with notices := recorded { notice with addressed := [(key.otherParty, .fromReceipt { receipt with deliveryHistoryClosed := .unknown })] } },
  demo "integrated-restitution" "Mit der wirksamen Ausübung wird das Rückgewährverhältnis in §§ 346 bis 348 für den bezeichneten Vertrag aktiviert."
    context (ordinary.rules ++ actualReturn ordinary),
  exerciseDemo "contractual-deadline-before-end" "Die andere Seite bestimmt eine angemessene Ausübungsfrist. Der Rücktritt geht bei t34 und damit vor dem ersten ausgeschlossenen Zeitpunkt t35 zu."
    { withDeadline with notices := recorded (directAt 34) },
  exerciseDemo "contractual-deadline-at-end" "Die Erklärung geht bei t35 ein. Dies ist der rechtlich bestimmte erste ausgeschlossene Zeitpunkt."
    { withDeadline with notices := recorded (directAt 35) },
  exerciseDemo "contractual-deadline-unknown-notices" "Die Ausübungsfrist für das vertragliche Recht ist abgelaufen. Die Akte zum tatsächlichen Eingang einer Erklärung ist noch offen."
    { withDeadline with notices := {} },
  exerciseDemo "agreed-deadline-excludes-special-set" "Die Vertragsparteien hatten bereits eine Ausübungsfrist vereinbart. § 350 trägt keine eigene Fristsetzung der Gegenseite."
    { withDeadline with deadline := { withDeadline.deadline with noContractuallyAgreedDeadline := .no } },
  exerciseDemo "statutory-deadline-does-not-apply" "Die Rücktrittsgrundlage ist gesetzlich. Eine § 350-Akte ist weder Voraussetzung der wirksamen Ausübung noch Grundlage einer Ersatzfrist."
    { withDeadline with context := { context with rightBasis := .statutory }, deadline := {} },
  exerciseDemo "joint-exercise" "Zwei Berechtigte erklären für beide Seiten vollständig. Die letzte benötigte Empfangszeit bei der Gegenseite ist t33." joint,
  exerciseDemo "joint-holder-missing" "Die abgeschlossene Beteiligungsakte weist nur die Ausübung durch einen von zwei Berechtigten aus."
    { joint with notices := recorded { groupNotice with participants := [("A1", .yes)] } },
  exerciseDemo "joint-recipient-missing" "Die Erklärung erreicht nur eine von zwei Personen der anderen Vertragsseite."
    { joint with notices := recorded { groupNotice with addressed := [("B1", .verified 28 .yes)] } },
  exerciseDemo "joint-reception-open" "Der rechtlich gebundene Zugang beim zweiten Adressaten bleibt offen."
    { joint with notices := recorded { groupNotice with addressed := [("B1", .verified 28 .yes)], addresseesComplete := .unknown } },
  exerciseDemo "joint-expiry-first" "Das gemeinsame Rücktrittsrecht erlischt für den Mitberechtigten A2 bei t31 vor dem letzten erforderlichen Zugang bei t33."
    { joint with individualExtinction := recorded extinctOne },
  exerciseDemo "joint-expiry-later" "Der vorgegebene Erlöschensbefund für A2 liegt erst nach der bezeugten Ausübung."
    { joint with individualExtinction := recorded { extinctOne with occurred := occurred "Späterer Befund zu A2" 38 } },
  exerciseDemo "joint-expiry-foreign-person" "Der dokumentierte Erlöschensvorgang betrifft eine fremde Person außerhalb des vollständig erfassten Berechtigtenkreises."
    { joint with individualExtinction := recorded { extinctOne with holder := "Fremde Person" } },
  exerciseDemo "setoff-same-debt" "Bei t30 wird wegen Nichterfüllung einer Geldverbindlichkeit zurückgetreten. Der Schuldner hätte sie mit seiner Gegenforderung tilgen können und erklärt bei t37 unverzüglich wirksam die Aufrechnung." withSetoff,
  exerciseDemo "setoff-different-debt" "Aufrechnung und Rücktritt beziehen sich auf verschiedene Verbindlichkeiten."
    { withSetoff with setoff := recorded { netting with groundedDebt := "Andere Verbindlichkeit" } },
  exerciseDemo "setoff-later-eligibility" "Die Möglichkeit der Aufrechnung entsteht erst nach dem wirksamen Rücktritt."
    { withSetoff with setoff := recorded { netting with suitableAt := 35 } },
  exerciseDemo "setoff-not-prompt" "Der wirksame Zugang der Aufrechnung liegt nach Ablauf der rechtlich einschlägigen Unverzüglichkeitsgrenze."
    { withSetoff with setoff := recorded { netting with promptlyAfterWithdrawal := .no } },
  exerciseDemo "setoff-coverage-open" "Ob die einzelne Gegenforderung den Rücktrittsgrund vollständig beseitigen könnte, bleibt offen."
    { withSetoff with setoff := recorded { netting with wouldDischargeThisDebt := .unknown } },
  exerciseDemo "setoff-other-ground" "Die wirksame Aufrechnung betrifft eine Geldverbindlichkeit. Der Rücktritt wurde aus einem anderen Rechtsgrund erklärt."
    { withSetoff with context := context },
  exerciseDemo "fee-missing-and-rejected" "Das Reugeld ist bei der maßgeblichen Erklärung nicht entrichtet. Gerade deswegen weist die Gegenseite nachweisbar unverzüglich bei t32 zurück." withFee,
  exerciseDemo "fee-paid-by-declaration" "Die volle Reugeldzahlung fällt mit dem rechtlich maßgeblichen Zeitpunkt der Rücktrittserklärung zusammen."
    { withFee with fee := { feeDue with payments := [feePaid 30] } },
  exerciseDemo "fee-refusal-other-ground" "Die Gegenseite weist aus einem anderen als dem mitunterbliebenen Reugeld zusammenhängenden Grund zurück."
    { withFee with fee := { feeDue with rejection := recorded { objection with dueToLackOfFee := .no } } },
  exerciseDemo "fee-refusal-late" "Die Zurückweisung ist gerade auf die fehlende Zahlung gestützt, erfolgt jedoch nach der rechtlich bestimmten Gelegenheit zur unverzüglichen Reaktion."
    { withFee with fee := { feeDue with rejection := recorded { objection with promptlyAfterNotice := .no } } },
  exerciseDemo "fee-payment-history-open" "Die Zahlungen vor dem rechtlichen Stichtag sind nur bis t28 und damit nur teilweise vollständig erfasst."
    { withFee with fee := { feeDue with paymentRecordClosedThrough := some 28 } },
  exerciseDemo "fee-refusal-window-open" "Die frühe Zahlung fehlt. Bisher liegt keine Zurückweisung vor. Die rechtlich mögliche unverzügliche Reaktion ist noch offen."
    { withFee with fee := { feeDue with rejection := absentRecord, rejectionWindowEnded := .unknown } },
  exerciseDemo "fee-cure-prompt" "Nach wirksamer Zurückweisung bei t32 wird das volle Reugeld unverzüglich bei t35 entrichtet. Der Fall bezeugt den Wirkungsbeginn bei t35."
    { withFee with fee := { feeDue with payments := [promptlyPaid] } },
  exerciseDemo "fee-payment-before-objection" "Die Zahlung bei t31 liegt nach dem einschlägigen Erklärungszeitpunkt, aber vor der Zurückweisung bei t32."
    { withFee with fee := { feeDue with payments := [feePaid 31] } },
  exerciseDemo "fee-cure-too-late" "Die nach der Zurückweisung entrichtete Zahlung war ausdrücklich nicht unverzüglich."
    { withFee with fee := { feeDue with payments := [{ promptlyPaid with promptAsToThatRejection := .no }] } },
  exerciseDemo "fee-separate-legal-effect-time" "Tatsächliche Zahlung bei t35. Für diesen synthetischen Fall ist der vom Zahlungsereignis getrennte rechtliche Wirkungsbeginn t30 gesondert bestätigt."
    { withFee with fee := { feeDue with payments := [{ promptlyPaid with effectFrom := some 30 }] } },
  exerciseDemo "fee-conflicting-effect-times" "Dieselbe Heilung ist mit zwei rechtlichen Wirkungszeitpunkten bezeugt. Die widersprüchliche Zeitzuordnung bleibt offen."
    { withFee with fee := { feeDue with payments := [promptlyPaid, { promptlyPaid with effectFrom := some 30 }] } },
  demo "forfeiture-clause" "Ein wirksamer Vorbehalt knüpft an den belegten Fall der Nichterfüllung an. Der Gläubiger konnte ab t18 zurücktreten."
    context [clauseRule context forfeiture],
  demo "forfeiture-clause-with-exercise" "Der Gläubiger übt das nach dem belegten Eintritt der Verwirkungsklausel entstandene Rücktrittsrecht wirksam aus."
    exerciseAfterClause.context (clauseRule context forfeiture :: exerciseAfterClause.rules),
  exerciseDemo "forfeiture-setoff-other-debt" "Nach Ausübung des auf eine konkrete Forderung gestützten § 354-Rücktritts wird gegen eine andere, zuvor in der Akte genannte Schuld aufgerechnet."
    (clauseAndSetoff "Andere frühere Verpflichtung"),
  exerciseDemo "forfeiture-setoff-same-debt" "Die unverzügliche, im Übrigen wirksame Aufrechnung betrifft genau die durch die Verwirkungsklausel gesicherte Forderung."
    (clauseAndSetoff forfeiture.obligation),
  demo "forfeiture-clause-mismatch" "Die beobachtete Nichtleistung wird vom vertraglichen Vorbehalt ausdrücklich nicht erfasst."
    context [clauseRule context { forfeiture with nonperformanceMatchesClause := .no }]]

end Examples

def package : Package :=
  ⟨"rescission-exercise", "Ausübung, Erlöschen und besondere Rücktrittswege nach §§ 349–354 BGB", Examples.cases⟩

end GermanLegalLean.BGB.RescissionExercise
