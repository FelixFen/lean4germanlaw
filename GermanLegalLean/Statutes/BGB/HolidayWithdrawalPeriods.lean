import GermanLegalLean.Statutes.BGB.HolidayWithdrawalAndPayments

namespace GermanLegalLean.BGB.HolidayWithdrawalPeriods

open HolidayWithdrawalAndPayments
open AvoidanceGrounds (Moment)

private def gap (source label : String) : Guard := .fact label .unknown [source]

abbrev formSource := "bgb.356c.1.text-form-for-holiday-withdrawal"
abbrev formationSource := "bgb.356c.2.1.anchor-at-contract-or-binding-precontract"
abbrev copySource := "bgb.356c.2.2.later-receipt-shifts-anchor"
abbrev informationSource := "bgb.356c.3.1.wait-for-complete-prior-information"
abbrev informationLimitSource := "bgb.356c.3.2.three-months-and-fourteen-days"
abbrev advisorySource := "bgb.356c.4.1.wait-for-complete-withdrawal-advice"
abbrev advisoryLimitSource := "bgb.356c.4.2.twelve-months-and-fourteen-days"
abbrev jointSource := "bgb.356c.5.1.shared-anchor-for-simultaneously-offered-contracts"
abbrev jointDisclosuresSource := "bgb.356c.5.2.corresponding-disclosure-protection"

def formOfWithdrawal (c : WithdrawalClock) (act : WithdrawalAct) : Guard :=
  let s := c.main.subject
  .all [c.main.birthGuard, act.contract.scope s,
    .check "Geprüfte Erklärung ist an diesem Ferienvertrag und den Beteiligten eindeutig bezeichnet"
      (!act.id.isEmpty && act.consumer == s.ref.consumer && act.trader == s.ref.trader),
    act.dispatched.scope s.asOf "Absendung der konkret als Widerruf bezeichneten Erklärung" formSource,
    Form.textForm {declarations := .single act.form}]

def formationAnchor (c : WithdrawalClock) : Guard × Option Tick :=
  (c.main.birthGuard,c.main.birth?.bind Moment.tick?)

def shiftedCopyAnchor (c : WithdrawalClock) : Guard × Option Tick :=
  let copy := c.main.contractDocument.selected
  let relation := match c.main.birth?, copy with
    | some birth, some received => .check "Urkunde oder Abschrift geht nach dem maßgeblichen Abschluss zu"
        (!received.actual.calendar.noLaterThan birth)
    | _, _ => gap copySource "Abschluss und tatsächlicher Empfang sind zeitlich vergleichbar"
  let checked := Guard.all [c.main.birthGuard,c.main.firstCopyReceipt,relation]
  (checked,if checked.established then c.main.baseStart?.bind Moment.tick? else none)

def mustAwaitCorrection (c : WithdrawalClock) (kind : ReadingPacket) : Guard :=
  .all [c.main.birthGuard,.deny (c.disclosuresBeforeFormation kind)]

def firstCompleteStart (c : WithdrawalClock) (kind : ReadingPacket) : Guard × Option Tick :=
  let source := match kind with | .priorInformation => informationSource | .withdrawalAdvisory => advisorySource
  let start := (c.window.bind (·.ordinaryStart)).bind Moment.tick?
  let verified := if start.isSome then .top
    else if c.window.any (·.correctionAfterExpiry) then .bottom
    else gap source "Erhalt aller maßgeblichen Unterlagen und Fristlage zum Zeitpunkt seiner Vervollständigung"
  let checked := Guard.all [mustAwaitCorrection c kind,verified]
  (checked,if checked.established then start else none)

def disclosureCeiling (c : WithdrawalClock) (kind : ReadingPacket) : Guard × Option Tick :=
  let (source,disclosures) := match kind with
    | .priorInformation => (informationLimitSource, Guard.all [mustAwaitCorrection c .priorInformation,
        c.disclosuresBeforeFormation .withdrawalAdvisory])
    | .withdrawalAdvisory => (advisoryLimitSource,mustAwaitCorrection c .withdrawalAdvisory)
  let ending := c.window.bind (·.applicableCap)
  let evidence := if ending.isSome then .top
    else gap source "Grundanker und zeitliche Behandlung des äußersten Fristendes stehen fest"
  let checked := Guard.all [disclosures,evidence]
  (checked,if checked.established then ending else none)

def jointClock (c : WithdrawalClock) : Guard :=
  let family := c.main.subject.family
  .all [c.main.birthGuard,
    .check "Geprüftes Geschäft ist ein Teilzeit-Wohnrechtevertrag oder Tauschsystemvertrag"
      (family == .timeshare || family == .exchangeSystem),
    match c.pairing with
    | .simultaneous p => p.qualifies c.main
    | .independent evidence => .deny (.fact "Ein gemeinsames Angebot ist ausgeschlossen" evidence [jointSource])
    | .unknown => gap jointSource "Zeitgleiche Angebote und Belege über beide Verträge"
    | .disputed => .fact "Zuordnung des gemeinsamen Angebots ist streitig" .disputed [jointSource]]

def sharedAnchor (c : WithdrawalClock) : Guard × Option Tick :=
  let anchor := (c.window.bind (·.base)).bind Moment.tick?
  let checked := Guard.all [jointClock c,
    if anchor.isSome then .top else gap jointSource "Anker aus der Urkunde oder Abschrift des Teilzeit-Wohnrechtevertrags"]
  (checked,if checked.established then anchor else none)

def jointDisclosureProtection (c : WithdrawalClock) (kind : ReadingPacket) : Guard × Option Tick :=
  let (ceiling,ending) := disclosureCeiling c kind
  let checked := Guard.all [jointClock c,ceiling]
  (checked,if checked.established then ending else none)

def jointAwaitsDisclosure (c : WithdrawalClock) (kind : ReadingPacket) : Guard :=
  .all [jointClock c,mustAwaitCorrection c kind]

end GermanLegalLean.BGB.HolidayWithdrawalPeriods
