import GermanLegalLean.Statutes.BGB.InstalmentDeliveryContracts
import GermanLegalLean.Statutes.BGB.ConstructionWithdrawalClock

namespace GermanLegalLean.BGB.InstalmentWithdrawalPeriods

open AvoidanceGrounds (Moment)
open InstalmentDeliveryContracts (DeliveryCase)
open LoanObligations (LoanRef)
open PurchaseDefectRemediesAndLimitation (DatedOccurrence)
open ConstructionWithdrawalClock (EndTreatment)
open WorkContracts (fact gap)

abbrev advisorySource := "bgb.356d.1.start-requires-instalment-withdrawal-instruction"
abbrev websiteSource := "bgb.356d.2.1.corresponding-online-withdrawal-route"
abbrev expirySource := "bgb.356d.2.2.twelve-months-and-fourteen-days-from-conclusion"

structure NoticeContent where
  clearAndAdaptedToChannel : Evidence := .unknown
  mentionsWithdrawalRight : Evidence := .unknown
  explainsAddressedDeclarationWithoutReasons : Evidence := .unknown
  correctNameAndLegalPostalAddress : Evidence := .unknown
  durationAndStartOfApplicablePeriod : Evidence := .unknown
  timelyDispatchSuffices : Evidence := .unknown
  deriving Repr

def NoticeContent.compliant (p : NoticeContent) : Guard := .all [
  fact advisorySource "Belehrung ist deutlich und dem Kommunikationsmittel angemessen gestaltet" p.clearAndAdaptedToChannel,
  fact advisorySource "Belehrung nennt das gesetzliche Widerrufsrecht" p.mentionsWithdrawalRight,
  fact advisorySource "Belehrung erklärt Widerruf durch Erklärung gegenüber dem Unternehmer ohne Begründung"
    p.explainsAddressedDeclarationWithoutReasons,
  fact advisorySource "Belehrung nennt zutreffenden Namen und ladungsfähige Anschrift des Widerrufsempfängers"
    p.correctNameAndLegalPostalAddress,
  fact advisorySource "Belehrung nennt Dauer und Beginn der für diesen Vertrag geltenden Widerrufsfrist"
    p.durationAndStartOfApplicablePeriod,
  fact advisorySource "Belehrung nennt Fristwahrung durch rechtzeitige Absendung" p.timelyDispatchSuffices]

structure Instruction where
  contract : LoanRef
  sender : String
  recipient : String
  document : String
  receipt : DatedOccurrence
  legalAccessToThisDocument : Evidence := .unknown
  form : Form.DeclarationFacts := {}
  content : NoticeContent := {}
  firstCompliantInstruction : Evidence := .unknown
  deriving Repr

def Instruction.delivered (n : Instruction) (c : DeliveryCase) : Guard :=
  c.context.sameLoan n.contract advisorySource "Widerrufsbelehrung für den Ratenlieferungsvertrag" (.all [
    .check "Bezeichnete Widerrufsbelehrung geht vom konkreten Unternehmer an seinen Verbraucher"
      (!n.document.isEmpty && n.sender == c.ref.lender && n.recipient == c.ref.borrower),
    n.receipt.scope c.transaction.asOf "Erhalt der konkret bezeichneten Widerrufsbelehrung" advisorySource,
    fact advisorySource "Dem Verbraucher ist das bezeichnete Dokument rechtlich zugegangen" n.legalAccessToThisDocument,
    Form.textForm {declarations := .single n.form},n.content.compliant])

def Instruction.applies (n : Instruction) (c : DeliveryCase) : Guard := .all [n.delivered c,
  fact advisorySource "Die zugeordnete Empfangsakte weist dieses Dokument als erste wirksame Belehrung aus"
    n.firstCompliantInstruction]

inductive InstructionHistory where
  | received (n : Instruction)
  | confirmedNone (contract : LoanRef) (through : Moment) (verified : Evidence)
  | unknown | disputed
  deriving Repr

structure Clock where
  delivery : DeliveryCase
  history : InstructionHistory
  regularEnd : EndTreatment
  absoluteEnd : EndTreatment
  independentlyWithdrawable : Evidence := .unknown
  deriving Repr

def Clock.scope (x : Clock) (source : String) : Guard := .all [x.delivery.withdrawalRight,
  .any [fact source "Ratenlieferungsvertrag ist im Übrigen wirksam" x.delivery.transaction.contract.otherwiseEffective,
    fact source "Das Widerrufsrecht kann trotz ungeklärter oder verneinter sonstiger Wirksamkeit eigenständig ausgeübt werden"
      x.independentlyWithdrawable]]

private def regularCalendar (start : Moment) : Option Deadlines.CalendarEnd :=
  (Deadlines.periodEnd start.day .event (.days 14)).toOption

private def absoluteCalendar (start : Moment) : Option Deadlines.CalendarEnd := do
  let afterYear ← (Deadlines.periodEnd start.day .event (.months 12)).toOption
  let afterDays ← (Deadlines.periodEnd afterYear.lastDay .event (.days 14)).toOption
  return ⟨afterDays.lastDay,afterYear.sources ++ afterDays.sources⟩

def Clock.absoluteLimit (x : Clock) : Guard × Option Deadlines.Date :=
  let basis := x.scope expirySource
  match absoluteCalendar x.delivery.concluded with
  | none => (.all [basis,gap expirySource "Kalendertag des spätesten Widerrufs nach zwölf Monaten und vierzehn Tagen"],none)
  | some computed =>
    let (legal,day) := x.absoluteEnd.last computed expirySource
    let g := Guard.all [basis,legal]
    (g,if g.established then day else none)

private def InstructionHistory.fullNegative (h : InstructionHistory) (c : DeliveryCase) (through : Moment) : Guard :=
  match h with
  | .received notice =>
    let proof := notice.applies c
    if proof.established then .all [proof,
      .check "Die erste wirksame Belehrung ist zum geprüften Zeitpunkt noch nicht zugegangen"
        (!notice.receipt.calendar.noLaterThan through)]
    else .any [proof,gap advisorySource "Zeit der ersten ordnungsgemäßen Belehrung ist offen"]
  | .confirmedNone contract verifiedThrough verified =>
    c.context.sameLoan contract advisorySource "Vollständige Historie der Widerrufsbelehrung" (.all [
      .check "Vollständige Akte deckt den konkreten Zeitpunkt ab und liegt spätestens zum Bewertungszeitpunkt vor"
        (through.noLaterThan verifiedThrough && verifiedThrough.noLaterThan c.asOf),
      fact advisorySource "Abgeschlossene Empfangsakte schließt eine qualifizierte Belehrung für diesen Zeitraum aus"
        (if verified == .no then .unknown else verified)])
  | _ => gap advisorySource "Vollständiges Fehlen einer einschlägigen Belehrung im konkreten Zeitraum"

def Clock.ordinaryStart (x : Clock) : Guard × Option Moment :=
  let c := x.delivery
  let eligible := x.scope advisorySource
  match x.history with
  | .received letter =>
    let proof := letter.applies c
    let start := if c.concluded.noLaterThan letter.receipt.calendar then letter.receipt.calendar else c.concluded
    let notExpired := match x.absoluteLimit with
      | (_,some last) => .check "Erste wirksame Belehrung liegt spätestens am Tag der äußersten Fristgrenze"
          (compare start.day last != .gt)
      | (unknown,none) =>
        if (absoluteCalendar c.concluded).any (fun possible => compare start.day possible.lastDay != .gt) then .top
        else .all [unknown,gap expirySource "Die Widerrufsmöglichkeit bestand bei Zugang der Belehrung noch"]
    let account := if proof.established then .all [proof,notExpired]
      else .any [proof,gap advisorySource "Erste ordnungsgemäße Belehrung des konkreten Vertrags ist bestimmt"]
    let checked := Guard.all [eligible,account]
    (checked,if checked.established then some start else none)
  | .confirmedNone .. =>
    let absent := x.history.fullNegative c c.asOf
    (.all [eligible,
      if absent.established then .deny absent
      else .all [gap advisorySource "Geschlossene Empfangsakte bis zum Bewertungszeitpunkt",if absent.established false then .top else absent]],none)
  | .unknown => (.all [eligible,gap advisorySource "Vollständige Belehrung nach Art. 246 Abs. 3 EGBGB und Zeitpunkt ihres Zugangs"],none)
  | .disputed => (.all [eligible,fact advisorySource "Erster ordnungsgemäßer Belehrungsvorgang ist streitig" .disputed],none)

def Clock.ordinaryLimit (x : Clock) : Guard × Option Deadlines.Date :=
  let (proof,start) := x.ordinaryStart
  match start.bind regularCalendar with
  | none => (proof,none)
  | some day =>
    let (legal,last) := x.regularEnd.last day advisorySource
    (.all [proof,legal],last)

def Clock.timelyDispatch (x : Clock) (sent : DatedOccurrence) : Guard :=
  let c := x.delivery
  let checked := sent.scope c.transaction.asOf "Zeitpunkt der tatsächlich abgesandten Widerrufserklärung" advisorySource
  let date := sent.calendar
  let atMost (bound : Guard × Option Deadlines.Date) (earliest : Option Deadlines.CalendarEnd) (source : String) :=
    match bound with
    | (proof,some last) => .all [proof,.check s!"Absendung spätestens am {Deadlines.dateText last}" (compare date.day last != .gt)]
    | (proof,none) =>
      if earliest.any (fun candidate => compare date.day candidate.lastDay != .gt) then .top
      else .all [if proof.established false then .top else proof,gap source "Der rechtlich maßgebliche Endtag liegt vor"]
  let presumedEarliest := (x.ordinaryStart.2).getD c.concluded
  let ordinary := atMost x.ordinaryLimit (regularCalendar presumedEarliest) advisorySource
  let noEarlierAdvice := x.history.fullNegative c date
  .all [x.scope advisorySource,checked,
    .check "Die bezeichnete Widerrufserklärung wird nach oder bei Vertragsschluss abgegeben"
      (c.concluded.noLaterThan date),
    atMost x.absoluteLimit (absoluteCalendar c.concluded) expirySource,
    .any [ordinary,if noEarlierAdvice.established false then .bottom else noEarlierAdvice]]

end GermanLegalLean.BGB.InstalmentWithdrawalPeriods
