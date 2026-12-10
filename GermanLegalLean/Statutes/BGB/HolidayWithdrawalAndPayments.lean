import GermanLegalLean.Statutes.BGB.HolidayContractFormAndLanguage

namespace GermanLegalLean.BGB.HolidayWithdrawalAndPayments

open HolidayRightsContracts (Family)
open HolidayConsumerInformation (RelativeOrder Negotiation Conclusion PriorInformation WithdrawalNotice)
open HolidayContractFormAndLanguage (LanguageBasis Document DocumentKind ContractCopy)
open PurchaseDefectRemediesAndLimitation (DatedOccurrence)
open AvoidanceGrounds (Moment)
open PerformanceBreach (Occurrence Record)

abbrev rightSource := "bgb.485.1.withdrawal-for-four-holiday-contract-types"
abbrev earlyDemandSource := "bgb.486.1.1.cannot-request-payment-before-withdrawal-end"
abbrev earlyAcceptanceSource := "bgb.486.1.1.cannot-accept-payment-before-withdrawal-end"
abbrev mediationDemandSource := "bgb.486.2.1.cannot-request-brokerage-payment-before-fulfilment-or-end"
abbrev mediationAcceptanceSource := "bgb.486.2.1.cannot-accept-brokerage-payment-before-fulfilment-or-end"
abbrev planSource := "bgb.486a.1.1.standard-form-contains-installment-plan"
abbrev planBindingSource := "bgb.486a.1.2.no-departure-from-installment-plan"
abbrev dueSource := "bgb.486a.1.3.only-due-annual-installment-after-text-request"
abbrev reminderSource := "bgb.486a.1.4.received-at-least-two-weeks-before-due-date"
abbrev terminateSource := "bgb.486a.2.1.terminate-for-due-date-starting-with-second-installment"
abbrev nonDerogationSource := "bgb.487.1.consumer-protection-mandatory"
abbrev circumventionSource := "bgb.487.2.application-preserved-against-circumvention"

private def premise (source label : String) (value : Evidence) : Guard := .fact label value [source]
private def unresolved (source label : String) : Guard := premise source label .unknown
private def finding (id : String) (sources : List String) (subject outcome : String) (g : Guard)
    (t : Option Tick := none) : Branch String := ⟨id, sources, subject, outcome, g, if g.established then t else none⟩

structure ContractRef where
  id : String
  consumer : String
  trader : String
  deriving Repr, BEq

structure Subject where
  classification : HolidayRightsContracts.Facts
  family : Family
  deriving Repr

def Subject.ref (s : Subject) : ContractRef :=
  let c := s.classification.context.contract
  ⟨c.id,c.customer,c.business⟩

def Subject.asOf (s : Subject) : Tick := s.classification.context.asOf

def Subject.scope (s : Subject) : Guard := s.classification.offered s.family

def Subject.closed (s : Subject) : Guard := s.classification.concluded s.family

def ContractRef.scope (r : ContractRef) (s : Subject) : Guard :=
  .check "Befund betrifft denselben Vertrag, Verbraucher und Unternehmer" (r == s.ref)

def Subject.negotiationIdentity (s : Subject) (n : Negotiation) : Guard :=
  let classified := s.classification.context.contract
  let family := HolidayConsumerInformation.ContractClass.fromFamily s.family
  .all [
    .check "Anbahnungsakte betrifft denselben Vertrag, dieselben Parteien, dieselbe Hauptleistung und dieselbe Bewertung"
      (n.parties.id == s.ref.id && n.parties.customer == s.ref.consumer && n.parties.business == s.ref.trader &&
       n.offer.id == s.ref.id && n.offer.object == s.classification.obligation && n.offer.asOf == s.asOf),
    n.offer.classGuard (· == family) rightSource "Anbahnungsakte betrifft genau die für den Widerruf geprüfte Vertragsart",
    if classified.concluded == .yes && n.parties.concluded == .yes && classified.atTime != n.parties.atTime then
      premise rightSource "Zwei zugeordnete Vertragsakten nennen verschiedene Abschlusszeitpunkte" .disputed
    else .top]

private def respectCorroboration (g : Guard) (stated : Evidence) (label : String) : Guard :=
  if stated == .disputed || (stated == .no && g.established) then premise rightSource label .disputed else g

structure ProvenClosing where
  target : ContractRef
  preliminaryAgreement : String
  reached : DatedOccurrence
  bindsThisConsumerForThisContract : Evidence := .unknown
  deriving Repr

def ProvenClosing.preliminary (a : ProvenClosing) (s : Subject) : Guard := .all [a.target.scope s,
  .check "Verbindlicher Vorvertrag ist als eigener Vorgang bezeichnet" (!a.preliminaryAgreement.isEmpty && a.preliminaryAgreement != s.ref.id),
  a.reached.scope s.asOf "Zugeordneter Abschluss des Vorvertrags" rightSource,
  premise rightSource "Der Vorvertrag erzeugt die konkrete rechtlich erhebliche Bindung für dieses Verbraucherprodukt"
    a.bindsThisConsumerForThisContract]

inductive Formation where
  | mainAgreementOnly (noEarlierBindingPrecontract : Evidence)
  | earlierBindingAgreement (preliminary : ProvenClosing)
  | unknown | disputed
  deriving Repr

structure CopyEvidence where
  negotiation : Negotiation
  closing : Conclusion
  proof : ContractCopy
  deriving Repr

structure DatedHandover where
  contract : ContractRef
  document : String
  recipient : String
  actual : DatedOccurrence
  isConsumerReceiptOfThisContractDocumentOrCopy : Evidence := .unknown
  inspectedCopy : Option CopyEvidence := none
  deriving Repr

def DatedHandover.qualifies (d : DatedHandover) (s : Subject) : Guard := .all [d.contract.scope s,
  .check "Urkunde oder Abschrift und tatsächlicher Empfänger sind dem Geschäft zugeordnet"
    (!d.document.isEmpty && d.recipient == s.ref.consumer),
  d.actual.scope s.asOf "Tatsächlicher Erhalt dieser Vertragsurkunde oder Vertragsabschrift" rightSource,
  match d.inspectedCopy with
  | none => premise rightSource "Es handelt sich um den rechtlich relevanten Erhalt der Urkunde oder Abschrift dieses Vertrags"
      d.isConsumerReceiptOfThisContractDocumentOrCopy
  | some evidence =>
    let n := evidence.negotiation
    let copy := evidence.proof.transmission
    let conclusion := evidence.closing
    let document := (HolidayContractFormAndLanguage.contractCopyDeliveredRule n conclusion evidence.proof).guard
    .all [.check "Der geprüfte Überlassungsvorgang ist genau dieser tatsächliche Empfang durch diese Partei"
        (copy.document == d.document && copy.recipient == d.recipient &&
          copy.available.name == d.actual.occurrence.name && copy.available.atTime == d.actual.occurrence.atTime),
      s.negotiationIdentity n,
      if s.classification.context.contract.concluded == .yes && (conclusion.scope n).established &&
        conclusion.occurred.atTime != s.classification.context.contract.atTime then
        premise rightSource "Geprüfte Vertragsabschrift beruht auf einer abweichenden belegten Abschlusszeit" .disputed
      else .top,
      respectCorroboration document d.isConsumerReceiptOfThisContractDocumentOrCopy
        "Befund aus der Vertragsakte und Überlassungsbeleg zum Erhalt widersprechen einander"]]

structure ReceivedAt where
  contract : ContractRef
  declaration : String
  recipient : String
  received : DatedOccurrence
  isLegalReceiptByIntendedAddressee : Evidence := .unknown
  deriving Repr

def ReceivedAt.qualifies (a : ReceivedAt) (s : Subject) (declaration recipient source : String) : Guard :=
  .all [a.contract.scope s, .check "Zugang betrifft genau diese Erklärung und ihren bezeichneten Empfänger"
      (!declaration.isEmpty && a.declaration == declaration && a.recipient == recipient),
    a.received.scope s.asOf "Rechtlich erheblicher Zugang am bezeichneten Zeitpunkt" source,
    premise source "Erklärung ist gerade beim gesetzlichen Empfänger dieses Geschäfts wirksam zugegangen"
      a.isLegalReceiptByIntendedAddressee]

inductive ReadingPacket where
  | priorInformation | withdrawalAdvisory
  deriving Repr, BEq

structure PacketLanguage where
  negotiation : Negotiation
  basis : LanguageBasis
  primary : Document
  separateDetails : Option Document := none
  deriving Repr

def PacketLanguage.qualifies (p : PacketLanguage) (s : Subject) (kind : ReadingPacket) (document : String) : Guard :=
  let n := p.negotiation
  let expected : DocumentKind := match kind with | .priorInformation => .information | .withdrawalAdvisory => .withdrawalNotice
  .all [.check "Sprachprüfung betrifft denselben Verbraucher, denselben Unternehmer und das tatsächlich empfangene Dokument"
      (p.primary.id == document && p.primary.kind == expected),
    s.negotiationIdentity n,
    (HolidayContractFormAndLanguage.documentLanguageRule n p.basis p.primary).guard,
    match p.separateDetails with
    | none => .top
    | some details => .all [.check "Gesonderte Angaben sind ebenfalls dem einschlägigen Dokumenttyp zugeordnet"
        (details.id != document && details.kind == expected),
      (HolidayContractFormAndLanguage.documentLanguageRule n p.basis details).guard]]

structure Disclosure where
  target : ContractRef
  receiver : String
  sourceId : String
  packet : ReadingPacket
  received : DatedOccurrence
  languageFitsSection483 : Evidence := .unknown
  fullRequiredContentAndForm : Evidence := .unknown
  firstCompleteReceiptForThisKind : Evidence := .unknown
  beforeTheAgreementAtSharedTick : RelativeOrder := .unknown
  inspectedLanguage : Option PacketLanguage := none
  deriving Repr

def Disclosure.qualifies (d : Disclosure) (s : Subject) (kind : ReadingPacket) : Guard := .all [d.target.scope s,
  .check "Unterlagen sind für diesen Verbraucher bestimmt und der richtige Belegtyp ist bezeichnet"
    (d.receiver == s.ref.consumer && !d.sourceId.isEmpty && d.packet == kind),
  d.received.scope s.asOf "Vollständiger Empfang der betreffenden Vertragsinformation" rightSource,
  premise rightSource "Vollständige gesetzliche Inhalte und das zutreffende Formblatt liegen vor" d.fullRequiredContentAndForm,
  (match d.inspectedLanguage with
   | none => premise rightSource "Die erhaltenen Unterlagen entsprechen der nach § 483 gegebenen Sprache" d.languageFitsSection483
   | some language => respectCorroboration (language.qualifies s kind d.sourceId) d.languageFitsSection483
       "Befund aus der Vertragsakte und Sprachprüfung zu diesem Erhalt widersprechen einander"),
  premise rightSource "Erster Empfang einer tatsächlich vollständigen und gesetzeskonformen Fassung ist festgestellt"
    d.firstCompleteReceiptForThisKind]

/-- The caller may use the earlier § 482 inspection even if receipt occurred after contract conclusion.
The separately determined § 356c chronology is then evaluated from the actual receipt time. -/
def Disclosure.priorPacket (d : Disclosure) (s : Subject) (n : Negotiation) (p : PriorInformation) : Guard :=
  .all [d.qualifies s .priorInformation, n.scope rightSource, s.negotiationIdentity n,
    .check "Informationsprüfung und Erhalt betreffen dasselbe Geschäft und dasselbe Formblatt"
      (d.sourceId == p.transmission.document && p.packet.document == d.sourceId &&
        d.received.occurrence.atTime == p.lastProvisionStamp),
    p.transmission.scope n rightSource, p.transmission.textForm, p.packet.scope n.offer, p.detailScope n rightSource,
    (match p.packet.details, p.separatelyTransmittedDetails with
     | .otherwiseProvided .., some extra => .all [extra.textForm, match d.inspectedLanguage with
       | none => .top
       | some language =>
         if (language.separateDetails.map (·.id)) == some extra.document then .top else
           unresolved rightSource "Zutreffende Amtssprache der tatsächlich gesondert empfangenen Angaben"]
     | _, _ => .top),
    premise rightSource "Vorvertragliche Angaben sind in dieser Fassung klar und verständlich" p.clearAndUnderstandable]

def Disclosure.advisoryPayload (d : Disclosure) (s : Subject) (n : Negotiation) (w : WithdrawalNotice) : Guard :=
  .all [d.qualifies s .withdrawalAdvisory, n.scope rightSource, s.negotiationIdentity n,
    .check "Widerrufsbelehrung und Erhalt betreffen dieselbe erfolgte Übermittlung in diesem Geschäft"
      (d.sourceId == w.transmission.document &&
        d.received.occurrence.atTime == w.transmission.available.atTime),
    w.transmission.scope n rightSource,w.transmission.textForm,
    premise rightSource "Belehrung enthält das einschlägige Widerrufsrecht" w.informsAboutRight,
    premise rightSource "Belehrung enthält die einschlägige Widerrufsfrist" w.informsAboutLegallyApplicableDeadline,
    premise rightSource "Belehrung enthält das einschlägige Anzahlungsverbot" w.informsAboutSection486AdvancePaymentBan]

inductive DisclosureEvidence where
  | external (record : Disclosure)
  | fromPrior (record : Disclosure) (negotiation : Negotiation) (proof : PriorInformation)
  | fromAdvisory (record : Disclosure) (negotiation : Negotiation) (proof : WithdrawalNotice)
  deriving Repr

def DisclosureEvidence.record : DisclosureEvidence → Disclosure
  | .external d | .fromPrior d _ _ | .fromAdvisory d _ _ => d

def DisclosureEvidence.scope (e : DisclosureEvidence) (s : Subject) (kind : ReadingPacket) : Guard :=
  match e with
  | .external d => d.qualifies s kind
  | .fromPrior d n p => .all [.check "Der Anschlussbeleg prüft die vorvertragliche Information" (kind == .priorInformation), d.priorPacket s n p]
  | .fromAdvisory d n w => .all [.check "Der Anschlussbeleg prüft die Widerrufsbelehrung" (kind == .withdrawalAdvisory), d.advisoryPayload s n w]

inductive DeliveryHistory where
  | firstProven (receipt : DisclosureEvidence)
  | notYetComplete (verifiedThrough : Tick) (clearlyNoEarlierFullReceipt : Evidence)
  | unknown | disputed
  deriving Repr

def DeliveryHistory.first? (history : DeliveryHistory) (s : Subject) (kind : ReadingPacket) : Option Moment :=
  match history with
  | .firstProven d => if (d.scope s kind).established then some d.record.received.calendar else none
  | _ => none

def DeliveryHistory.beforeFormation (history : DeliveryHistory) (s : Subject) (kind : ReadingPacket) (formation : Moment) : Guard :=
  match formation.tick? with
  | none => unresolved rightSource "Vertragsschluss für den Vergleich der Informationslage ist kalendarisch bestimmt"
  | some t => match history with
    | .firstProven d =>
      if (d.scope s kind).established then
        RelativeOrder.strictlyBefore d.record.received.occurrence.atTime t d.record.beforeTheAgreementAtSharedTick rightSource
          "Vollständiger Erhalt des richtigen Unterlagenpakets erfolgte vor dem rechtlich maßgeblichen Vertragsschluss"
      else .any [d.scope s kind,unresolved rightSource "Frühester geeigneter Zugang für die konkret bezeichnete Information"]
    | .notYetComplete throughTick verified =>
      if t ≤ throughTick && throughTick ≤ s.asOf && verified == .yes then .bottom else
      premise rightSource "Vollständigkeit der Empfangshistorie bis zum bezeichneten Vertragsschluss bleibt offen"
        (if verified == .disputed then .disputed else .unknown)
    | .unknown => unresolved rightSource "Ob das richtige Unterlagenpaket vor Vertragsschluss vollständig empfangen war"
    | .disputed => premise rightSource "Zeit oder Vollständigkeit des Erhalts ist streitig" .disputed

structure ContractChronology where
  subject : Subject
  formation : Formation
  contractDocument : Record DatedHandover := {}
  priorInformation : DeliveryHistory := .unknown
  advisory : DeliveryHistory := .unknown
  withdrawableDespiteOtherValidityIssue : Evidence := .unknown
  deriving Repr

def ContractChronology.mainConclusionForWithdrawal (x : ContractChronology) : Guard :=
  let s := x.subject
  let terms := s.classification.context.contract
  let facts : ConsumerContractScope.Facts := {contract := terms,asOf := s.asOf}
  .all [facts.closed,.any [
    premise rightSource "Der konkret geschlossene Ferienvertrag ist im Übrigen wirksam" terms.otherwiseEffective,
    premise rightSource "Das Widerrufsrecht ist trotz offener sonstiger Wirksamkeit oder festgestellter anderweitiger Unwirksamkeit ausübbar"
      x.withdrawableDespiteOtherValidityIssue]]

def ContractChronology.birthGuard (x : ContractChronology) : Guard :=
  let sub := x.subject
  let main := sub.classification.context.contract
  let date := sub.classification.context.legalReferenceDate
  let byCurrentRules (d : DatedOccurrence) := Guard.all [d.scope sub.asOf "Vertragsschluss im für §§ 355 und 356c geprüften Regime" rightSource,
    .check "Vertrag ist ab dem 13. Juni 2014 geschlossen. Art. 229 § 32 EGBGB bleibt im Übrigen gesondert"
      ((compare (Std.Time.PlainDate.ofYearMonthDayClip 2014 6 13) d.calendar.day).isLE)]
  .all [sub.scope, match x.formation with
    | .mainAgreementOnly absent => .all [x.mainConclusionForWithdrawal,
        premise rightSource "Ein eigener früherer bindender Vorvertrag ist ausgeschlossen" absent,
        match date with | some entry => byCurrentRules entry | none => unresolved rightSource "Beleg des endgültigen Vertragsschlusses"]
    | .earlierBindingAgreement p => .all [p.preliminary sub, byCurrentRules p.reached,
        if main.concluded == .yes then .check "Der bindende Vorvertrag ging dem endgültigen Vertragsschluss voraus"
          (p.reached.occurrence.atTime < main.atTime)
        else .top]
    | .unknown => unresolved rightSource "Vertragsschluss oder Abschluss eines rechtlich bindenden Vorvertrags"
    | .disputed => premise rightSource "Maßgeblicher bindender Vertragsschluss ist streitig" .disputed]

def ContractChronology.birth? (x : ContractChronology) : Option Moment :=
  if !x.birthGuard.established then none else match x.formation with
  | .mainAgreementOnly _ => x.subject.classification.context.legalReferenceDate.map (·.calendar)
  | .earlierBindingAgreement p => some p.reached.calendar
  | _ => none

private def later (a b : Moment) : Moment := if a.noLaterThan b then b else a

def ContractChronology.firstCopyReceipt (x : ContractChronology) : Guard :=
  .all [x.contractDocument.guard "Tatsächlicher Empfang der ersten Urkunde oder Abschrift" [rightSource]
      (·.qualifies x.subject),
    premise rightSource "Akte schließt einen früheren qualifizierten Empfang einer Vertragsurkunde oder Abschrift aus"
      (match x.contractDocument.closed with | .no => .unknown | other => other)]

def ContractChronology.baseStart? (x : ContractChronology) : Option Moment := do
  let birth ← x.birth?
  let document ← x.contractDocument.selected
  if !x.firstCopyReceipt.established then none else some (later birth document.actual.calendar)

structure PairedDetails where
  other : ContractChronology
  offeredThis : Occurrence
  offeredOther : Occurrence
  belongsToThoseContractsAndSameTransaction : Evidence := .unknown
  simultaneousLegalOffer : Evidence := .unknown
  deriving Repr

inductive ClockPairing where
  | independent (legallyNoCommonOffer : Evidence)
  | simultaneous (details : PairedDetails)
  | unknown | disputed
  deriving Repr

structure CalendarPolicy where
  declarationPurpose : Deadlines.Purpose := .unknown
  extinctionPurpose : Deadlines.Purpose := .unknown
  holidays : Deadlines.Holidays := []
  deriving Repr

structure WithdrawalClock where
  main : ContractChronology
  pairing : ClockPairing := .unknown
  calendar : CalendarPolicy := {}
  deriving Repr

def PairedDetails.qualifies (p : PairedDetails) (a : ContractChronology) : Guard :=
  let first := a.subject
  let second := p.other.subject
  .all [a.mainConclusionForWithdrawal,p.other.mainConclusionForWithdrawal,a.birthGuard,p.other.birthGuard,
    .check "Teilzeit-Wohnrecht und Tauschsystem sind zwei verschiedene Verträge dieses Verbrauchers und beziehen sich auf dieselbe Bewertungszeit"
      (((first.family == .timeshare && second.family == .exchangeSystem) ||
        (first.family == .exchangeSystem && second.family == .timeshare)) &&
        first.ref.id != second.ref.id && first.ref.consumer == second.ref.consumer && first.asOf == second.asOf),
    p.offeredThis.observed first.asOf "Angebot zu diesem Vertrag" [rightSource],
    p.offeredOther.observed second.asOf "Angebot zum anderen Vertrag" [rightSource],
    .check "Beide Angebote sind bezeichnet und teilen die maßgebliche Zeitmarke"
      (!p.offeredThis.name.isEmpty && !p.offeredOther.name.isEmpty && p.offeredThis.atTime == p.offeredOther.atTime),
    .check "Keines der beiden Angebote liegt nach dem bindenden Abschluss seines Vertrags"
      ((a.birth?.bind Moment.tick?).any (p.offeredThis.atTime ≤ ·) &&
        (p.other.birth?.bind Moment.tick?).any (p.offeredOther.atTime ≤ ·)),
    premise rightSource "Die Angebote sind genau diesen beiden Verträgen und demselben Vorgang zugeordnet"
      p.belongsToThoseContractsAndSameTransaction,
    premise rightSource "Beide genannten Verträge sind diesem Verbraucher tatsächlich gleichzeitig angeboten worden"
      p.simultaneousLegalOffer]

private structure ClockBasis where
  origin : ContractChronology
  included : List ContractChronology

def WithdrawalClock.selection (c : WithdrawalClock) : Option ClockBasis :=
  let family := c.main.subject.family
  if family == .longTermHolidayProduct || family == .mediation then some ⟨c.main,[c.main]⟩
  else match c.pairing with
  | .independent .yes => some ⟨c.main,[c.main]⟩
  | .simultaneous p =>
    if (p.qualifies c.main).established then
      let timeshare := if family == .timeshare then c.main else p.other
      some ⟨timeshare,[c.main,p.other]⟩
    else none
  | _ => none

private def history (x : ContractChronology) (kind : ReadingPacket) : DeliveryHistory :=
  match kind with | .priorInformation => x.priorInformation | .withdrawalAdvisory => x.advisory

private def availableBeforeFormation (x : ContractChronology) (kind : ReadingPacket) : Guard :=
  match x.birth? with
  | some formation => (history x kind).beforeFormation x.subject kind formation
  | none => unresolved rightSource "Abschlusszeit des Vertrags für die Prüfung der Erhaltsreihenfolge"

def WithdrawalClock.disclosuresBeforeFormation (c : WithdrawalClock) (kind : ReadingPacket) : Guard :=
  match c.selection with
  | none => unresolved rightSource "Regelungsbereich der zugeordneten Vertragsunterlagen"
  | some chosen => .all (chosen.included.map (availableBeforeFormation · kind))

private def incompleteAt (h : DeliveryHistory) (s : Subject) (kind : ReadingPacket) (atTime : Tick) : Bool :=
  match h with
  | .notYetComplete throughTick .yes => atTime ≤ throughTick && throughTick ≤ s.asOf
  | _ => ((h.first? s kind).bind Moment.tick?).any (atTime < ·)

structure Window where
  birth : Moment
  base : Option Moment := none
  ordinaryStart : Option Moment := none
  ordinaryEnd : Option Tick := none
  actualEnd : Option Tick := none
  applicableCap : Option Tick := none
  earliestPossibleEnd : Option Tick := none
  earliestPossibleCap : Option Tick := none
  correctionAfterExpiry : Bool := false
  deriving Repr

private def exclusiveEnd (m : Moment) (days : Nat) (purpose : Deadlines.Purpose)
    (holidays : Deadlines.Holidays) : Option Tick := do
  let day ← (Deadlines.evaluate .statute (.period m.day .event (.days days) purpose) holidays).firstAfter?
  (⟨day,0⟩ : Moment).tick?

private def absoluteEnd (m : Moment) (months : Nat) (purpose : Deadlines.Purpose)
    (holidays : Deadlines.Holidays) : Option Tick := do
  let interim ← (Deadlines.evaluate .statute (.period m.day .event (.months months) .other)).lastDay?
  let day ← (Deadlines.evaluate .statute (.extended interim (.days 14) purpose) holidays).firstAfter?
  (⟨day,0⟩ : Moment).tick?

def WithdrawalClock.window (c : WithdrawalClock) : Option Window := do
  let input ← c.selection
  let birth ← input.origin.birth?
  let base := input.origin.baseStart?
  let earliestPossibleEnd := exclusiveEnd (base.getD birth) 14 .other []
  let earliestPossibleCap := absoluteEnd (base.getD birth) 3 .other []
  let candidateStart := base.bind fun start => do
    let observations := input.included.flatMap fun x =>
      [x.priorInformation.first? x.subject .priorInformation,x.advisory.first? x.subject .withdrawalAdvisory]
    let receipts ← observations.mapM id
    some (receipts.foldl later start)
  let candidateEnd := candidateStart.bind (fun start => exclusiveEnd start 14 c.calendar.declarationPurpose c.calendar.holidays)
  let information := c.disclosuresBeforeFormation .priorInformation
  let advisory := c.disclosuresBeforeFormation .withdrawalAdvisory
  let absoluteMonths := if advisory.established false then some 12
    else if advisory.established && information.established false then some 3 else none
  let applicableCap := base.bind fun start => absoluteMonths.bind
    (fun months => absoluteEnd start months c.calendar.extinctionPurpose c.calendar.holidays)
  let correctionAfterExpiry := (candidateStart.bind Moment.tick?).any
    (fun start => applicableCap.any (· ≤ start))
  let ordinaryStart := candidateStart.filter fun start =>
    !correctionAfterExpiry &&
      (applicableCap.isSome || (information.established && advisory.established) ||
        (start.tick?).any (fun t => earliestPossibleCap.any (t < ·)))
  let ordinaryEnd := if ordinaryStart.isSome then candidateEnd else none
  let actualEnd := match candidateEnd, applicableCap with
    | some regular, some cap => some (min regular cap)
    | some regular, none =>
      if information.established && advisory.established then some regular
      else if (earliestPossibleCap.any (regular ≤ ·)) then some regular else none
    | none, some cap =>
      if correctionAfterExpiry || input.included.any (fun x => incompleteAt x.priorInformation x.subject .priorInformation cap ||
        incompleteAt x.advisory x.subject .withdrawalAdvisory cap) then some cap else none
    | _, _ => none
  some ⟨birth,base,ordinaryStart,ordinaryEnd,actualEnd,applicableCap,earliestPossibleEnd,earliestPossibleCap,correctionAfterExpiry⟩

def WithdrawalClock.beforeEnd (c : WithdrawalClock) (atTime : Tick) : Guard :=
  let s := c.main.subject
  .all [c.main.birthGuard, .check "Beurteiltes Ereignis liegt im beobachteten Zeitraum" (atTime ≤ s.asOf),
    .check "Geprüftes Ereignis liegt nach Entstehen der konkreten Vertragsbindung"
      ((c.main.birth?.bind Moment.tick?).any (· ≤ atTime)),
    match c.window, c.selection with
    | some period, some input =>
      if (period.birth.tick?).any (atTime < ·) then .bottom else
      match period.actualEnd with
      | some boundary => .check s!"Ereignis liegt vor der exklusiven Grenze der Widerrufsfrist t={boundary}" (atTime < boundary)
      | none =>
        if period.applicableCap.any (· ≤ atTime) then .bottom
        else if period.earliestPossibleEnd.any (atTime < ·) then .top
        else if period.earliestPossibleCap.any (atTime < ·) && input.included.any (fun x =>
          incompleteAt x.priorInformation x.subject .priorInformation atTime || incompleteAt x.advisory x.subject .withdrawalAdvisory atTime) then .top
        else unresolved rightSource "Ablauf der einschlägigen Widerrufsfrist im beurteilten Zeitpunkt"
    | _, _ => unresolved rightSource "Vertragsschluss, Erhalt oder gleichzeitiges Angebot des verbunden geprüften Vertragspaars"]

structure OnlineUse where
  contract : ContractRef
  declaration : String
  interface : String
  distanceContractThroughThisInterface : Evidence := .unknown
  usedConfirmationFunctionAsIn356aThree : Evidence := .unknown
  section356aAppliesToThisContractAndDate : Evidence := .unknown
  deriving Repr

def OnlineUse.supportsReceipt (e : OnlineUse) (s : Subject) (id : String) : Guard := .all [e.contract.scope s,
  .check "Erklärungskennung und benutzte Online-Benutzeroberfläche sind konkret zugeordnet"
    (e.declaration == id && !e.interface.isEmpty),
  premise rightSource "Der bezeichnete Fernabsatzvertrag wurde über genau diese Online-Benutzeroberfläche geschlossen"
    e.distanceContractThroughThisInterface,
  premise rightSource "Seriell zugeordnete Übermittlung über die Bestätigungsfunktion im Sinne von § 356a Absatz 3"
    e.usedConfirmationFunctionAsIn356aThree,
  premise rightSource "§ 356a ist sachlich und zeitlich für genau diesen Online-Widerruf anwendbar"
    e.section356aAppliesToThisContractAndDate]

inductive DispatchMode where
  | ordinary | statutoryOnline (record : OnlineUse) | unknown | disputed
  deriving Repr

structure WithdrawalAct where
  contract : ContractRef
  id : String
  consumer : String
  trader : String
  dispatched : DatedOccurrence
  form : Form.DeclarationFacts := {}
  clearlyWithdrawsThisContract : Evidence := .unknown
  receipt : Record ReceivedAt := {}
  channel : DispatchMode := .unknown
  deriving Repr

def WithdrawalAct.scope (a : WithdrawalAct) (c : WithdrawalClock) : Guard :=
  let s := c.main.subject
  .all [c.main.birthGuard, a.contract.scope s,
    .check "Widerruf ist diesem Verbraucher, Unternehmer und Vertrag zugeordnet"
      (a.consumer == s.ref.consumer && a.trader == s.ref.trader && !a.id.isEmpty),
    a.dispatched.scope s.asOf "Absendung gerade dieser Widerrufserklärung" rightSource,
    Form.textForm { declarations := .single a.form },
    premise rightSource "Widerruf gerade dieser Vertragserklärung geht aus dem Inhalt eindeutig hervor"
      a.clearlyWithdrawsThisContract]

def WithdrawalAct.timelyDispatch (a : WithdrawalAct) (c : WithdrawalClock) : Guard := .all [
  a.scope c, c.beforeEnd a.dispatched.occurrence.atTime]

def WithdrawalAct.receiptGuard (a : WithdrawalAct) (c : WithdrawalClock) : Guard :=
  let s := c.main.subject
  a.receipt.guard "Zugang derselben Widerrufserklärung beim zuständigen Unternehmer" [rightSource]
    (fun r => .all [r.qualifies s a.id s.ref.trader rightSource,
      .check "Empfang derselben Erklärung folgt auf ihre Absendung" (a.dispatched.occurrence.atTime ≤ r.received.occurrence.atTime)])

def WithdrawalAct.fictionGuard (a : WithdrawalAct) (c : WithdrawalClock) : Guard :=
  match a.channel with
  | .statutoryOnline evidence => .all [a.timelyDispatch c,evidence.supportsReceipt c.main.subject a.id]
  | .ordinary => .bottom
  | .unknown => unresolved rightSource "Online-Kanal und Voraussetzungen einer gesetzlichen Zugangsfiktion"
  | .disputed => premise rightSource "Rechtlich erheblicher Übermittlungsweg ist streitig" .disputed

def WithdrawalAct.effective (a : WithdrawalAct) (c : WithdrawalClock) : Guard :=
  .all [a.timelyDispatch c, .any [a.receiptGuard c,a.fictionGuard c]]

def withdrawalRules (c : WithdrawalClock) (a : Option WithdrawalAct) : List (Branch String) :=
  let subject := c.main.subject.ref.id
  let act (test : WithdrawalAct → Guard) := match a with
    | some chosen => test chosen
    | none => unresolved rightSource "Tatsächliche Widerrufserklärung für diesen Vertrag"
  let time (pick : Window → Option Tick) := c.window.bind pick
  let included := c.disclosuresBeforeFormation
  let firstCopy := match c.selection with
    | none => unresolved rightSource "Zugeordnete Vertragsakte zum Erhalt der Urkunde oder Abschrift"
    | some chosen => chosen.origin.firstCopyReceipt
  [finding "holiday-withdrawal-right-statutory-basis" [rightSource] subject
    "Mit der konkret bezeichneten Bindung entsteht das gesetzliche Widerrufsrecht nach § 355"
    c.main.birthGuard,
   finding "holiday-withdrawal-base-clock-start" [rightSource] subject
    "Grundankerdatum nach § 356c Absatz 2 wird aus bindendem Vertragsschluss und Erhalt der Urkunde oder Abschrift bestimmt"
    (.all [c.main.birthGuard, premise rightSource "Der Grundanker ist anhand der vollständigen Akte ermittelt"
       (if (time (fun x => x.base.bind Moment.tick?)).isSome then .yes else .unknown)]) (time (fun x => x.base.bind Moment.tick?)),
   finding "holiday-withdrawal-first-contract-copy-receipt-confirmed" [rightSource] subject
    "Der früheste tatsächliche Erhalt der Urkunde oder Abschrift des für die Frist maßgeblichen Vertrags ist bestätigt"
    (.all [c.main.birthGuard,firstCopy]),
   finding "holiday-withdrawal-complete-prior-information-before-formation" [rightSource] subject
    "Vor dem maßgeblichen Vertragsschluss sind die zugeordneten vollständigen Vertragsinformationen und das Formblatt in der vorgeschriebenen Sprache empfangen"
    (.all [c.main.birthGuard, included .priorInformation]),
   finding "holiday-withdrawal-complete-advisory-before-formation" [rightSource] subject
    "Vor dem maßgeblichen Vertragsschluss ist die vollständige Widerrufsbelehrung in der vorgeschriebenen Sprache empfangen"
    (.all [c.main.birthGuard,included .withdrawalAdvisory]),
   finding "holiday-withdrawal-regular-period-start" [rightSource] subject
    "Die reguläre Widerrufsfrist beginnt erst mit den für dieses Geschäft vollständigen Voraussetzungen"
    (.all [c.main.birthGuard, premise rightSource "Vollständiger geeigneter Erhalt liegt vor einem etwaigen Erlöschen nach § 356c Absatz 3 oder 4"
      (if (time (fun x => x.ordinaryStart.bind Moment.tick?)).isSome then .yes
       else if (c.window.any (·.correctionAfterExpiry)) then .no else .unknown)])
      (time (fun x => x.ordinaryStart.bind Moment.tick?)),
   finding "holiday-withdrawal-statutory-expiry-limit" [rightSource] subject
    "Für das ursprünglich unvollständig unterrichtete Geschäft ist der besondere späteste Fristablauf nach § 356c Absatz 3 oder 4 ermittelt"
    (.all [c.main.birthGuard, .any [.deny (included .priorInformation), .deny (included .withdrawalAdvisory)],
      premise rightSource "Maßgebliche Höchstfrist und ihr gesetzlicher Grundanker sind kalendarisch bestimmt"
        (if (time (·.applicableCap)).isSome then .yes else .unknown)]) (time (·.applicableCap)),
   finding "holiday-withdrawal-window-first-excluded-instant" [rightSource] subject
    "Erster ausgeschlossener Zeitpunkt der Widerrufsfrist ist aus dem regulären Ablauf und einer etwaigen gesetzlichen Höchstgrenze ermittelt"
    (.all [c.main.birthGuard, premise rightSource "Der konkrete Ablauf ist ermittelt"
       (if (time (·.actualEnd)).isSome then .yes else .unknown)]) (time (·.actualEnd)),
   finding "holiday-withdrawal-common-timeshare-exchange-clock" [rightSource] subject
    "Gleichzeitig angebotene und tatsächlich abgeschlossene Teilzeit-Wohnrechte- und Tauschsystemverträge teilen den Grundanker des Wohnrechts"
    (match c.pairing with
     | .simultaneous paired => paired.qualifies c.main
     | .independent e => .deny (premise rightSource "Für dieses Geschäft ist ein gemeinsames Angebot ausgeschlossen" e)
     | .unknown => unresolved rightSource "Ob ein gemeinsamer Fristbeginn gemäß § 356c Absatz 5 gilt"
     | .disputed => premise rightSource "Zuordnung der beiden gleichzeitig angebotenen Verträge bleibt streitig" .disputed),
   finding "holiday-withdrawal-dispatch-preserves-the-period" [rightSource] subject
    "Die textförmige und eindeutige Widerrufserklärung ist für dieses Geschäft fristgerecht abgesandt"
    (act (·.timelyDispatch c)) (a.map (·.dispatched.occurrence.atTime)),
   finding "holiday-withdrawal-deemed-receipt-under-356a" [rightSource] subject
    "Für die nach § 356a einschlägige elektronische Übermittlung gilt die abgegebene Erklärung als fristgerecht zugegangen"
    (act (·.fictionGuard c)),
   finding "holiday-withdrawal-releases-the-contract-declarations" [rightSource] subject
    "Der wirksame Widerruf löst beide Parteien von der Bindung an ihre auf diesen Vertrag gerichteten Erklärungen"
    (act (·.effective c)) (a.bind fun w => if (w.receiptGuard c).established then w.receipt.selected.map (·.received.occurrence.atTime) else none),
   finding "holiday-withdrawal-triggers-separate-settlement-review" [rightSource] subject
    "Die Rückgewähr nach § 355 Absatz 3, die Besonderheiten des § 357c und Wirkungen auf eine etwaige verbundene Finanzierung oder einen zusammenhängenden Vertrag sind zu prüfen"
    (act (·.effective c))]

inductive PaymentStage where
  | demand | acceptance
  deriving Repr, BEq

inductive PaymentMedium where
  | payment
  | economicallyEquivalent (legallyBalancesAsAnAdvance : Evidence)
  | outside | unknown | disputed
  deriving Repr

def PaymentMedium.scope (m : PaymentMedium) (source : String) : Guard := match m with
  | .payment => .top
  | .economicallyEquivalent qualifies => premise source
      "Gestaltung entzieht dem Verbraucher wirtschaftlich in entsprechender Weise die Verfügungsmöglichkeit und ist rechtlich erfasst"
      qualifies
  | .outside => .bottom
  | .unknown => unresolved source "Zahlung oder rechtlich erfasste wirtschaftlich gleichstehende Leistung"
  | .disputed => premise source "Einordnung der Zahlungsform ist streitig" .disputed

structure PaymentAttempt where
  contract : ContractRef
  position : String
  payer : String
  actor : String
  stage : PaymentStage
  event : DatedOccurrence
  medium : PaymentMedium
  belongsToThisContract : Evidence := .unknown
  legallyAttributedToTrader : Evidence := .unknown
  amount : Option Nat := none
  currency : String := ""
  otherDepartureFromThisPlan : Evidence := .unknown
  deriving Repr

def PaymentAttempt.applies (p : PaymentAttempt) (s : Subject) (source : String) : Guard := .all [p.contract.scope s,
  .check "Zahlungsvorgang, Schuldposten und zahlender Verbraucher sind genau bezeichnet"
    (!p.position.isEmpty && !p.actor.isEmpty && p.payer == s.ref.consumer),
  p.event.scope s.asOf "Zeitpunkt der tatsächlichen Zahlungsforderung oder -annahme" source,
  p.medium.scope source,
  premise source "Zahlungsvorgang steht mit genau diesem Geschäft in Verbindung" p.belongsToThisContract]

def PaymentAttempt.attributed (p : PaymentAttempt) (s : Subject) (source : String) : Guard :=
  if p.actor == s.ref.trader then .top else
    premise source "Forderung oder Annahme durch den Dritten ist diesem Unternehmer rechtlich zuzurechnen" p.legallyAttributedToTrader

structure BrokerageMilestone where
  contract : ContractRef
  event : DatedOccurrence
  legallySatisfiesThisEndingCondition : Evidence := .unknown
  beforeOrAtPaymentAtSharedTick : Evidence := .unknown
  deriving Repr

def BrokerageMilestone.beforePayment (m : BrokerageMilestone) (s : Subject) (p : PaymentAttempt) (source label : String) : Guard :=
  .all [m.contract.scope s, m.event.scope s.asOf label source,
    premise source label m.legallySatisfiesThisEndingCondition,
    premise source "Der bezeichnete Befund ist spätestens bei diesem Zahlungsvorgang rechtlich eingetreten"
      (let occurred := m.event.occurrence.atTime
       let act := p.event.occurrence.atTime
       if occurred < act then .yes else if occurred == act then m.beforeOrAtPaymentAtSharedTick else .no)]

structure BrokerageStatus where
  fullyPerformed : Record BrokerageMilestone := {}
  ended : Record BrokerageMilestone := {}
  deriving Repr

def BrokerageStatus.noLongerBlocks (b : BrokerageStatus) (s : Subject) (p : PaymentAttempt) (source : String) : Guard :=
  .any [b.fullyPerformed.guard "Unternehmer hat seine Pflichten aus diesem Vermittlungsvertrag vollständig erfüllt" [source]
      (fun m => m.beforePayment s p source "Rechtlich vollständige Erfüllung der Pflichten aus genau diesem Vermittlungsvertrag"),
    b.ended.guard "Die konkrete Vermittlungsbeziehung ist bereits beendet" [source]
      (fun m => m.beforePayment s p source "Wirksame Beendigung genau dieser Vermittlungsbeziehung")]

def PaymentAttempt.prohibitedBeforeWithdrawalEnd (p : PaymentAttempt) (c : WithdrawalClock) (source : String) : Guard :=
  let s := c.main.subject
  let atTime := p.event.occurrence.atTime
  let beforeFormation := match c.main.birth?.bind Moment.tick? with
    | some birth => .check "Zahlungsvorgang für diesen Vertrag war bereits vor seinem rechtlich bindenden Abschluss" (atTime < birth)
    | none => unresolved source "Zusammenhang der Vorleistung mit dem zu prüfenden bindenden Abschluss"
  .all [s.scope,p.applies s source,p.attributed s source,.any [beforeFormation,c.beforeEnd atTime]]

def PaymentAttempt.prohibitedInBrokerage (p : PaymentAttempt) (c : WithdrawalClock) (b : BrokerageStatus) (source : String) : Guard :=
  let s := c.main.subject
  .all [s.classification.concluded .mediation,
    p.applies s source,.deny (b.noLongerBlocks s p source)]

def paymentBanRules (c : WithdrawalClock) (p : PaymentAttempt) (b : BrokerageStatus) : List (Branch String) :=
  let subject := c.main.subject.ref.id ++ ", Vorgang " ++ p.position
  let action (stage : PaymentStage) := Guard.check "Der geprüfte Zahlungsvorgang entspricht der bezeichneten Handlungsart" (p.stage == stage)
  let time := some p.event.occurrence.atTime
  [finding "holiday-payment-demand-barred-during-withdrawal-window" [earlyDemandSource] subject
    "Der Unternehmer darf vor dem Ablauf der Widerrufsfrist diese Zahlung vom Verbraucher nicht fordern"
    (.all [action .demand,p.prohibitedBeforeWithdrawalEnd c earlyDemandSource]) time,
   finding "holiday-payment-acceptance-barred-during-withdrawal-window" [earlyAcceptanceSource] subject
    "Der Unternehmer darf vor Ablauf der Widerrufsfrist diese Verbraucherzahlung nicht annehmen"
    (.all [action .acceptance,p.prohibitedBeforeWithdrawalEnd c earlyAcceptanceSource]) time,
   finding "holiday-mediation-demand-barred-until-performance-or-ending" [mediationDemandSource] subject
    "Die Zahlung im Zusammenhang mit der Vermittlung darf vor vollständiger Erfüllung oder Beendigung nicht gefordert werden"
    (.all [action .demand,p.prohibitedInBrokerage c b mediationDemandSource]) time,
   finding "holiday-mediation-acceptance-barred-until-performance-or-ending" [mediationAcceptanceSource] subject
    "Die Zahlung im Zusammenhang mit der Vermittlung darf vor vollständiger Erfüllung oder Beendigung nicht angenommen werden"
    (.all [action .acceptance,p.prohibitedInBrokerage c b mediationAcceptanceSource]) time]

structure Instalment where
  id : String
  ordinal : Nat
  due : Moment
  amount : Nat
  currency : String
  isThisAnnualInstalmentAndItsLegalDueDate : Evidence := .unknown
  deriving Repr

structure InstalmentPlan where
  contract : ContractRef
  document : String
  relatedFormIsAnnexIIAsRequired : Evidence := .unknown
  containsTheApplicableLegalPlan : Evidence := .unknown
  instalments : List Instalment
  deriving Repr

def InstalmentPlan.scope (plan : InstalmentPlan) (s : Subject) : Guard := .all [s.closed,plan.contract.scope s,
  .check "Der bezeichnete Vertrag ist ein langfristiges Urlaubsprodukt und sein Formblatt ist identifiziert"
    (s.family == .longTermHolidayProduct && !plan.document.isEmpty),
  premise planSource "Das bezeichnete Formblatt entspricht Art. 242 § 1 Absatz 2 EGBGB und Anhang II für dieses Produkt" plan.relatedFormIsAnnexIIAsRequired,
  premise planSource "Der verbindliche Ratenzahlungsplan steht in genau diesem Formblatt" plan.containsTheApplicableLegalPlan]

def InstalmentPlan.selected (plan : InstalmentPlan) (id : String) : Option Instalment :=
  match plan.instalments.filter (·.id == id) with | [row] => some row | _ => none

def InstalmentPlan.rate (plan : InstalmentPlan) (s : Subject) (id : String) : Guard := .all [plan.scope s,
  match plan.selected id with
  | some entry => .all [.check "Ratenkennung, positive laufende Nummer, Betrag und Einheit sind bezeichnet"
        (!id.isEmpty && entry.ordinal > 0 && entry.amount > 0 && !entry.currency.isEmpty),
      .check "Die Jahresrate ist nach ihrer Nummer einmalig im bezeichneten Plan vorhanden"
        ((plan.instalments.filter (·.ordinal == entry.ordinal)).length == 1),
      premise dueSource "Jahresrate, Nummer und Fälligkeitszeitpunkt sind für diesen verbindlichen Plan rechtlich festgestellt"
        entry.isThisAnnualInstalmentAndItsLegalDueDate]
  | none =>
    if (plan.instalments.filter (·.id == id)).length > 1 then
      premise dueSource "Mehrere Einträge zur selben jährlichen Rate im Zahlungsplan" .disputed
    else unresolved dueSource "Konkret bezeichnete Jahresrate im tatsächlich einschlägigen Zahlungsplan"]

structure PaymentReminder where
  contract : ContractRef
  id : String
  plan : String
  rate : String
  requestingTrader : String
  consumer : String
  received : ReceivedAt
  form : Form.DeclarationFacts := {}
  asksForExactlyThisAnnualAmount : Evidence := .unknown
  deriving Repr

def PaymentReminder.qualified (r : PaymentReminder) (s : Subject) (plan : InstalmentPlan) (rate : String) : Guard :=
  .all [r.contract.scope s,plan.rate s rate,
    .check "Zahlungsaufforderung betrifft dieselbe Jahresrate, denselben Plan und dieselben Parteien"
      (r.plan == plan.document && r.rate == rate && r.requestingTrader == s.ref.trader && r.consumer == s.ref.consumer),
    r.received.qualifies s r.id s.ref.consumer reminderSource, Form.textForm { declarations := .single r.form },
    premise dueSource "Aufforderung richtet sich auf Zahlung exakt des vorgesehenen jährlichen Teilbetrags"
      r.asksForExactlyThisAnnualAmount]

def PaymentReminder.twoWeeksBefore (r : PaymentReminder) (s : Subject) (plan : InstalmentPlan) (rate : String) : Guard :=
  .all [r.qualified s plan rate,
    match plan.selected rate with
    | none => unresolved reminderSource "Fälligkeitstag der konkret bezeichneten Jahresrate"
    | some instalment =>
      match (Deadlines.evaluate .statute (.period r.received.received.calendar.day .event (.weeks 2) .other)).lastDay? with
      | some boundary => .check s!"Zwei Wochen ab Zugang der Aufforderung reichen längstens bis zur Fälligkeit am {Deadlines.dateText instalment.due.day}"
          (compare boundary instalment.due.day).isLE
      | none => unresolved reminderSource "Berechneter kalendarischer Abstand zwischen Zugang und Fälligkeit"]

structure InstalmentAssessment where
  plan : InstalmentPlan
  rateId : String
  attempted : Option PaymentAttempt := none
  reminder : Record PaymentReminder := {}
  deriving Repr

def InstalmentAssessment.attemptBelongs (f : InstalmentAssessment) (s : Subject) (p : PaymentAttempt) : Guard :=
  .all [f.plan.rate s f.rateId,p.applies s dueSource,p.attributed s dueSource,
    .check "Zahlung ist genau dieser Jahresrate zugeordnet" (p.position == f.rateId)]

def InstalmentAssessment.paidInAccordance (f : InstalmentAssessment) (s : Subject) (p : PaymentAttempt) : Guard :=
  .all [f.attemptBelongs s p,
    .deny (premise planBindingSource "Der bezeichnete Vorgang weicht von weiteren Modalitäten dieses Plans ab" p.otherDepartureFromThisPlan),
    match f.plan.selected f.rateId, p.amount with
    | some rate, some amount => .check "Zahlung entspricht Teilbetrag und Einheit im gesetzlichen Plan"
        (rate.amount == amount && rate.currency == p.currency)
    | _, _ => unresolved planBindingSource "Vergleichbarer Betrag der Jahresrate und des Zahlungsvorgangs"]

def InstalmentAssessment.paymentProcess (f : InstalmentAssessment) (s : Subject) (p : PaymentAttempt) : Guard := .all [
  f.paidInAccordance s p,
  match f.plan.selected f.rateId with
  | some rate => rate.due.tick?.elim (unresolved dueSource "Kalenderzeitpunkt der Fälligkeit")
      (fun due => .check "Jahresrate ist beim geprüften Forderungs- oder Annahmevorgang bereits fällig" (due ≤ p.event.occurrence.atTime))
  | none => unresolved dueSource "Fälligkeit der bezeichneten Jahresrate",
  f.reminder.guard "Vorherige und fristgerechte Zahlungsaufforderung zur selben Rate" [dueSource,reminderSource]
    (fun r => .all [r.twoWeeksBefore s f.plan f.rateId,
      RelativeOrder.strictlyBefore r.received.received.occurrence.atTime p.event.occurrence.atTime .unknown dueSource
        "Die Aufforderung war vor dem gesondert bezeichneten Zahlungsvorgang wirksam zugegangen"])]

structure TerminationAct where
  contract : ContractRef
  id : String
  rate : String
  consumer : String
  trader : String
  dispatch : DatedOccurrence
  receipt : ReceivedAt
  effectiveDeclarationForThisDueDate : Evidence := .unknown
  deriving Repr

def TerminationAct.scope (t : TerminationAct) (f : InstalmentAssessment) (s : Subject) : Guard := .all [
  t.contract.scope s,.check "Kündigung betrifft denselben Verbraucher und Unternehmer sowie diese Jahresrate"
    (t.consumer == s.ref.consumer && t.trader == s.ref.trader && t.rate == f.rateId),
  t.dispatch.scope s.asOf "Abgabe der Kündigungserklärung" terminateSource,
  t.receipt.qualifies s t.id s.ref.trader terminateSource,
  .check "Zugang dieser Kündigung folgt auf ihre Abgabe" (t.dispatch.occurrence.atTime ≤ t.receipt.received.occurrence.atTime),
  premise terminateSource "Tatsächlich zugegangene Kündigung richtet sich auf den bezeichneten Fälligkeitstermin"
    t.effectiveDeclarationForThisDueDate]

def InstalmentAssessment.qualifyingCallForTermination (f : InstalmentAssessment) (s : Subject) : Guard := .all [
  f.plan.rate s f.rateId,
  match f.plan.selected f.rateId with
  | some rate => .check "Kündigungsweg betrifft die zweite oder eine darauf folgende geplante Rate" (2 ≤ rate.ordinal)
  | none => unresolved terminateSource "Laufende Nummer des konkret fälligen Teilbetrags",
  f.reminder.guard "Aufforderung für genau diese Jahresrate nach Absatz 1 ist zugegangen" [terminateSource]
    (fun r => r.twoWeeksBefore s f.plan f.rateId)]

def InstalmentAssessment.termination (f : InstalmentAssessment) (s : Subject) (a : TerminationAct) (calendar : CalendarPolicy) : Guard :=
  .all [f.qualifyingCallForTermination s, a.scope f s,
    f.reminder.guard "Derselbe Jahresratenzugang bestimmt das Kündigungsfenster" [terminateSource] fun r => .all [
      r.twoWeeksBefore s f.plan f.rateId,
      .check "Zugang der Kündigung liegt nicht vor Zugang dieser Zahlungsaufforderung"
        (r.received.received.occurrence.atTime ≤ a.receipt.received.occurrence.atTime),
      match exclusiveEnd r.received.received.calendar 14 calendar.declarationPurpose calendar.holidays with
      | some boundary => .check "Kündigungserklärung ist dem Unternehmer innerhalb von zwei Wochen ab Aufforderung zugegangen"
          (a.receipt.received.occurrence.atTime < boundary)
      | none => unresolved terminateSource "Kalendarische Kündigungsfrist einschließlich der maßgeblichen Werktagsprüfung"]]

def instalmentRules (c : WithdrawalClock) (f : InstalmentAssessment) (a : Option TerminationAct) : List (Branch String) :=
  let s := c.main.subject
  let q := s.ref.id ++ ", Jahresrate " ++ f.rateId
  let source := planSource
  let ruleScope := Guard.all [s.closed,.check "Vertrag ist ein langfristiges Urlaubsprodukt" (s.family == .longTermHolidayProduct)]
  let attempted (test : PaymentAttempt → Guard) := match f.attempted with
    | some p => test p
    | none => unresolved dueSource "Tatsächliche Forderung oder Annahme für diese Jahresrate"
  let action (stage : PaymentStage) := attempted (fun p => .all [
    .check "Die Handlung entspricht dem geprüften Zahlungsweg" (p.stage == stage),f.paymentProcess s p])
  let blocked (stage : PaymentStage) := attempted (fun p => .all [
    f.attemptBelongs s p,.check "Die Handlung entspricht dem geprüften Zahlungsweg" (p.stage == stage),.deny (f.paymentProcess s p)])
  let effective := match a with
    | some notice => f.termination s notice c.calendar
    | none => unresolved terminateSource "Tatsächlich zugegangene Kündigungserklärung des Verbrauchers"
  [finding "holiday-installment-form-must-include-plan" [source] q
    "Das einschlägige Formblatt für das langfristige Urlaubsprodukt enthält einen Ratenzahlungsplan" ruleScope,
   finding "holiday-installment-plan-identified" [source] q
    "Für genau dieses langfristige Urlaubsprodukt ist das einschlägige Formblatt mit dem gesetzlich relevanten Plan belegt"
    (f.plan.scope s),
   finding "holiday-installment-payment-departs-from-mandatory-plan" [planBindingSource] q
    "Der bezeichnete Zahlungsvorgang weicht von den verpflichtenden Modalitäten des Ratenplans ab"
    (attempted fun p => .all [f.attemptBelongs s p,.deny (f.paidInAccordance s p)]) (f.attempted.map (·.event.occurrence.atTime)),
   finding "holiday-installment-due-demand-requirements-met" [dueSource] q
    "Für die Forderung genau der fälligen Jahresrate sind die Voraussetzungen des § 486a Absatz 1 erfüllt"
    (action .demand) (f.attempted.map (·.event.occurrence.atTime)),
   finding "holiday-installment-due-acceptance-requirements-met" [dueSource] q
    "Für die Annahme genau der fälligen Jahresrate sind die Voraussetzungen des § 486a Absatz 1 erfüllt"
    (action .acceptance) (f.attempted.map (·.event.occurrence.atTime)),
   finding "holiday-installment-demand-barred-by-missing-prerequisites" [dueSource] q
    "Bei dieser Forderung auf die bezeichnete Jahresrate fehlt eine Voraussetzung des § 486a Absatz 1 Satz 3"
    (blocked .demand) (f.attempted.map (·.event.occurrence.atTime)),
   finding "holiday-installment-acceptance-barred-by-missing-prerequisites" [dueSource] q
    "Bei dieser Annahme auf die bezeichnete Jahresrate fehlt eine Voraussetzung des § 486a Absatz 1 Satz 3"
    (blocked .acceptance) (f.attempted.map (·.event.occurrence.atTime)),
   finding "holiday-installment-payment-reminder-two-weeks-before-due" [reminderSource] q
    "Aufforderung zur Zahlung der vorgesehenen Jahresrate ist in Textform mindestens zwei Wochen vor Fälligkeit zugegangen"
    (f.reminder.guard "Konkret qualifizierte und rechtzeitige Zahlungsaufforderung" [reminderSource]
      (fun r => r.twoWeeksBefore s f.plan f.rateId)) (f.reminder.selected.map (·.received.received.occurrence.atTime)),
   finding "holiday-installment-later-rates-open-special-termination" [terminateSource] q
    "Die bereits zugegangene Aufforderung zur zweiten oder einer weiteren fälligen Rate trägt den gesetzlichen Kündigungsweg zum Fälligkeitstermin"
    (f.qualifyingCallForTermination s),
   finding "holiday-installment-termination-effective-at-due-date" [terminateSource] q
    "Die qualifizierte Kündigung ist fristgerecht zugegangen und beendet den Vertrag zum bezeichneten Fälligkeitstermin"
    effective ((f.plan.selected f.rateId).bind (·.due.tick?))]

inductive ProtectedProvision where
  | section481 | section481a | section481b | section482 | section482a | section483 | section484
  | section485 | section486 | section486a | section487 | outside | unknown | disputed
  deriving Repr

def ProtectedProvision.inTitle : ProtectedProvision → Guard
  | .section481 | .section481a | .section481b | .section482 | .section482a | .section483 | .section484 | .section485 |
    .section486 | .section486a | .section487 => .top
  | .outside => .bottom
  | .unknown => unresolved nonDerogationSource "Betroffene Vorschrift gehört zum Schutzbereich dieses Titels"
  | .disputed => premise nonDerogationSource "Betroffene Vorschrift oder Rechtsfolge ist streitig" .disputed

structure ProtectionReview where
  contract : ContractRef
  position : String
  affected : ProtectedProvision
  operation : Occurrence
  derogationToDisadvantage : Evidence := .unknown
  alternativeDesignCircumventsThisProtection : Evidence := .unknown
  differentSpecialRule : Evidence := .unknown
  deriving Repr

def ProtectionReview.scope (r : ProtectionReview) (s : Subject) (source : String) : Guard := .all [
  s.scope,r.contract.scope s,.check "Die eingehend geprüfte Abrede oder Gestaltung ist identifiziert" !r.position.isEmpty,
  r.operation.observed s.asOf "Konkrete Abrede oder anderweitige Gestaltung" [source],r.affected.inTitle]

def ProtectionReview.rules (r : ProtectionReview) (s : Subject) : List (Branch String) :=
  let subject := s.ref.id ++ ", Gestaltung " ++ r.position
  [finding "holiday-detrimental-derogation-prohibited" [nonDerogationSource] subject
    "Die für den Verbraucher nachteilige Abweichung von der bezeichneten Schutzvorschrift ist nach § 487 Satz 1 unzulässig"
    (.all [r.scope s nonDerogationSource,premise nonDerogationSource
      "Die konkrete Abrede weicht von der bezeichneten Regel zum Nachteil des Verbrauchers ab" r.derogationToDisadvantage]),
   finding "holiday-protection-applies-despite-circumvention" [circumventionSource] subject
    "Die bezeichnete Schutzvorschrift bleibt für die konkrete anderweitige Umgehung anwendbar, soweit keine andere Spezialregel greift"
    (.all [r.scope s circumventionSource,premise circumventionSource
      "Diese anderweitige Gestaltung umgeht gerade die bezeichnete Vorschrift" r.alternativeDesignCircumventsThisProtection,
      .deny (premise circumventionSource "Eine andere ausdrücklich maßgebliche Spezialregel ist einschlägig" r.differentSpecialRule)])]

namespace Examples

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

private def day := Std.Time.PlainDate.ofYearMonthDayClip
private def moment (y : Std.Time.Year.Offset) (m : Std.Time.Month.Ordinal) (d : Std.Time.Day.Ordinal) : Moment :=
  ⟨day y m d,0⟩
private def tick (y : Std.Time.Year.Offset) (m : Std.Time.Month.Ordinal) (d : Std.Time.Day.Ordinal) : Tick :=
  (moment y m d).tick?.getD 0
private def date (y : Std.Time.Year.Offset) (m : Std.Time.Month.Ordinal) (d : Std.Time.Day.Ordinal) (label : String) : DatedOccurrence :=
  ⟨⟨label,tick y m d,.yes⟩,moment y m d,.yes⟩
private def only (event : α) : Record α := ⟨some event,.yes⟩
private def noneProved : Record α := ⟨none,.yes⟩
private def text : Form.DeclarationFacts := {
  readable := .yes, declarantNamed := .yes, declarationOnMedium := .yes,
  personallyAddressed := .yes, sufficientlyAccessibleRetention := .yes, unchangedReproduction := .yes }
private def consumer := "Lea"
private def trader := "Residenzservice N"
private def assessment := tick 2028 10 5
private def formed := date 2026 8 3 "Gepinnter Vertragsschluss wird wirksam"
private def context (family : Family) (contract : String) (closing : DatedOccurrence := formed)
    (binding : Evidence := .yes) : Subject :=
  let scope : HolidayRightsContracts.ContractContext :=
    ⟨⟨contract,consumer,trader,closing.occurrence.atTime,binding,binding,.given .yes,.given .yes,.yes⟩,assessment,some closing⟩
  let price : HolidayRightsContracts.AggregatePrice := ⟨contract,consumer,.yes⟩
  let length : HolidayRightsContracts.ContractDuration := ⟨.legalMonths 30 .yes,[],.yes⟩
  let lodging : HolidayRightsContracts.TimeshareTerms := {
    price, grant := .promised .yes, duration := length, dwelling := .direct (.building "Ferienhaus am See" .yes),
    title := .otherRight, conveyedThisLegalUseRight := .yes, repeatedlyUsable := .yes, useForOvernightStays := .yes,
    period := .specified }
  let holiday : HolidayRightsContracts.HolidayProductTerms :=
    ⟨price,.promised .yes,length,⟨"Verbindlicher Preisvorteil",.priceDiscount,"Ferienhaus am See",.yes,.yes,.yes⟩⟩
  let identified : HolidayRightsContracts.TargetTransaction :=
    ⟨"Nachgewiesene Veräußerungsmöglichkeit","Teilzeit-Wohnrecht K",consumer,.named .timeshare .yes,.contractualPosition .yes,.dispose .yes⟩
  let mediation : HolidayRightsContracts.BrokingTerms := ⟨contract,identified,.proveOpportunity .yes,.yes⟩
  let exchange := { mediation with agreement := { identified with extent := .individualRights ["Recht für Kalenderwoche W"] .yes } }
  let terms := match family with
    | .timeshare => HolidayRightsContracts.Terms.timeshare lodging
    | .longTermHolidayProduct => .longTermHolidayProduct holiday
    | .mediation => .dealingWithRights mediation
    | .exchangeSystem => .dealingWithRights exchange
  ⟨⟨scope,"Konkret geschuldetes entgeltliches Ferienrecht",terms⟩,family⟩
private def property := context .timeshare "Wohnrecht P"
private def vacation := context .longTermHolidayProduct "Urlaubsprodukt U"
private def broker := context .mediation "Vermittlung V"
private def exchanged := context .exchangeSystem "Tauschsystem T" (date 2026 8 5 "Tauschvertrag abgeschlossen")
private def timelyInformation := date 2026 8 1 "Vollständiges Formblatt mit Vorinformation empfangen"
private def timelyAdvice := date 2026 8 2 "Vollständige gesetzliche Widerrufsbelehrung empfangen"
private def disclosure (s : Subject) (kind : ReadingPacket) (when : DatedOccurrence) : Disclosure :=
  ⟨s.ref,consumer,"Eindeutig bezeichnete Information",kind,when,.yes,.yes,.yes,.unknown,none⟩
private def handedOver (s : Subject) (when : DatedOccurrence) : DatedHandover :=
  ⟨s.ref,"Urkunde zum bezeichneten Ferienvertrag",consumer,when,.yes,none⟩
private def chronology (s : Subject) (when : DatedOccurrence := formed) : ContractChronology :=
  ⟨s,.mainAgreementOnly .yes,only (handedOver s when),
    .firstProven (.external (disclosure s .priorInformation timelyInformation)),
    .firstProven (.external (disclosure s .withdrawalAdvisory timelyAdvice)),.unknown⟩
private abbrev cleanCalendar : CalendarPolicy := ⟨.other,.other,[]⟩
private def clockFor (s : Subject) (when : DatedOccurrence := formed) : WithdrawalClock :=
  ⟨chronology s when,.independent .yes,cleanCalendar⟩
private def regular := clockFor property
private def laterDocument := clockFor property (date 2026 8 9 "Erst jetzt erhielt die Verbraucherin die Vertragsabschrift")
private def weekendDeadline : WithdrawalClock := { laterDocument with
  calendar := ⟨.declaration (some "Prüfort W"),.other,[⟨day 2026 8 24,"Prüfort W",.no⟩]⟩ }
private def holidayRecordOpen : WithdrawalClock := { weekendDeadline with calendar := { weekendDeadline.calendar with holidays := [] } }
private def separatePrecontract := date 2026 7 28 "Gegenständlich gebundener wirksamer Vorvertrag"
private def viaPrecontract : WithdrawalClock := { regular with main := { regular.main with
  formation := .earlierBindingAgreement ⟨property.ref,"Eigenständiger Vorvertrag P",separatePrecontract,.yes⟩,
  contractDocument := only (handedOver property separatePrecontract),
  priorInformation := .firstProven (.external (disclosure property .priorInformation (date 2026 7 25 "Vorinformation zum Vorvertrag"))),
  advisory := .firstProven (.external (disclosure property .withdrawalAdvisory (date 2026 7 26 "Vorherige Widerrufsbelehrung zum Vorvertrag"))) } }
private def incompleteInformation : WithdrawalClock := { regular with main := { regular.main with
  priorInformation := .notYetComplete assessment .yes } }
private def incompleteAdvisory : WithdrawalClock := { regular with main := { regular.main with
  advisory := .notYetComplete assessment .yes } }
private def bothIncomplete : WithdrawalClock := { incompleteInformation with main := { incompleteInformation.main with
  advisory := .notYetComplete assessment .yes } }
private def recordsOpen : WithdrawalClock := { regular with main := { regular.main with priorInformation := .unknown, advisory := .unknown } }
private def legalLanguageMissing : WithdrawalClock := { regular with main := { regular.main with
  advisory := .firstProven (.external { disclosure property .withdrawalAdvisory timelyAdvice with languageFitsSection483 := .no }) } }
private def lateInfo : WithdrawalClock := { regular with main := { regular.main with
  priorInformation := .firstProven (.external (disclosure property .priorInformation (date 2026 9 2 "Nachgereichte vollständige Vorinformation"))) } }
private def lateAdviceAfterLimitForInfo : WithdrawalClock := { incompleteInformation with main := { incompleteInformation.main with
  advisory := .firstProven (.external (disclosure property .withdrawalAdvisory (date 2026 11 20 "Späte, erstmals vollständige Belehrung"))) } }
private def postCapCorrection : WithdrawalClock := { regular with main := { regular.main with
  priorInformation := .firstProven (.external (disclosure property .priorInformation (date 2027 1 1 "Erst nach der gesetzlichen Kappung vervollständigt"))) } }
private def pair : PairedDetails := ⟨regular.main,⟨"Online-Angebot Tauschsystem",tick 2026 7 30,.yes⟩,
  ⟨"Gleichzeitig abgegebenes Angebot Teilzeit-Wohnrecht",tick 2026 7 30,.yes⟩,.yes,.yes⟩
private def genuinePair : WithdrawalClock := { (clockFor exchanged (date 2026 8 24 "Tausch-Vertragsurkunde")) with pairing := .simultaneous pair }
private def wrongPair : WithdrawalClock := { genuinePair with pairing := .simultaneous { pair with
  offeredThis := ⟨"Verzögertes zweites Angebot",tick 2026 7 31,.yes⟩ } }
private def offersAfterBinding : WithdrawalClock := { genuinePair with pairing := .simultaneous { pair with
  offeredThis := ⟨"Gemeinsames Angebot nach Bindung",tick 2026 8 6,.yes⟩
  offeredOther := ⟨"Gemeinsames Angebot nach Bindung",tick 2026 8 6,.yes⟩ } }
private def historical : WithdrawalClock := clockFor (context .timeshare "Wohnrecht Alt" (date 2014 6 12 "Früherer Vertrag"))
  (date 2014 6 12 "Vertragsurkunde zum Altvertrag")

private def normalDispatch := date 2026 8 17 "Eindeutige Widerrufserklärung abgesandt"
private def normalReceipt := date 2026 8 20 "Widerruf dem Unternehmer zugegangen"
private def act (s : Subject := property) (sent : DatedOccurrence := normalDispatch) : WithdrawalAct := {
  contract := s.ref, id := "Erklärung W1", consumer, trader, dispatched := sent, form := text,
  clearlyWithdrawsThisContract := .yes,
  receipt := only ⟨s.ref,"Erklärung W1",trader,normalReceipt,.yes⟩, channel := .ordinary }
private def lateDispatch := act property (date 2026 8 18 "Nach Ablauf abgesandt")
private def preFormationDispatch := act property (date 2026 8 2 "Vor bindendem Vertrag abgesandt")
private def withoutReceipt : WithdrawalAct := { act property with receipt := noneProved }
private def wrongReceipt : WithdrawalAct := { act property with receipt := only ⟨property.ref,"Andere Erklärung",trader,normalReceipt,.yes⟩ }
private def uncertainReceipt : WithdrawalAct := { act property with receipt := {} }
private def nonText : WithdrawalAct := { act property with form := { text with declarantNamed := .no } }
private def web : OnlineUse := ⟨property.ref,"Erklärung W1","Buchungsoberfläche M1",.yes,.yes,.yes⟩
private def webAction : WithdrawalAct := { withoutReceipt with channel := .statutoryOnline web }
private def unknownWeb : WithdrawalAct := { withoutReceipt with channel := .statutoryOnline { web with section356aAppliesToThisContractAndDate := .unknown } }
private def otherWeb : WithdrawalAct := { withoutReceipt with channel := .statutoryOnline { web with declaration := "Erklärung W4" } }
private def status (g : Guard) : Evidence :=
  if g.established then .yes else if g.established false then .no else
  if g.gaps.any (·.evidence == .disputed) then .disputed else .unknown
private def result (rs : List (Branch String)) (id : String) : Option Evidence :=
  (rs.find? (·.id == id)).map (fun r => status r.guard)
private def ordinaryTick (w : WithdrawalClock) := w.window.bind (fun v => v.ordinaryStart.bind Moment.tick?)
private def endTick (w : WithdrawalClock) := w.window.bind (·.actualEnd)
private def capTick (w : WithdrawalClock) := w.window.bind (·.applicableCap)

private def payment (s : Subject) (position : String) (stage : PaymentStage) (when : DatedOccurrence) : PaymentAttempt := {
  contract := s.ref, position, payer := consumer, actor := trader, stage, event := when, medium := .payment,
  belongsToThisContract := .yes, amount := some 14900, currency := "Cent", otherDepartureFromThisPlan := .no }
private def requested := payment property "Ausgleich P" .demand (date 2026 8 13 "Vorauszahlung verlangt")
private def beforeContractRequested := payment property "Ausgleich P" .demand (date 2026 8 2 "Vorauszahlung vor Unterzeichnung verlangt")
private def realAcceptance := payment property "Ausgleich P" .acceptance (date 2026 8 13 "Vorauszahlung angenommen")
private def afterWindow := payment property "Ausgleich P" .demand (date 2026 8 18 "Zahlungsaufforderung nach Ablauf")
private def throughThird := { requested with
  actor := "Rechtlich zugeordnetes Treuhandkonto"
  medium := .economicallyEquivalent .yes
  legallyAttributedToTrader := .yes }
private def otherThird := { throughThird with legallyAttributedToTrader := .no }
private def brokeragePayment := payment broker "Vermittlungsprämie" .acceptance (date 2026 9 1 "Teilprämie nach Ablauf des Widerrufsfensters")
private def stillBrokerage : BrokerageStatus := ⟨noneProved,noneProved⟩
private def completedBroking : BrokerageMilestone := ⟨broker.ref,date 2026 8 29 "Vollständige Erfüllung der Vermittlungspflichten",.yes,.unknown⟩
private def endedBroking : BrokerageMilestone := ⟨broker.ref,date 2026 8 30 "Vermittlungsverhältnis wirksam beendet",.yes,.unknown⟩
private def completionIncomplete : BrokerageStatus := { stillBrokerage with fullyPerformed := only { completedBroking with
  legallySatisfiesThisEndingCondition := .no } }
private def laterCompletion := { stillBrokerage with fullyPerformed := only { completedBroking with
  event := date 2026 9 7 "Erfüllung nach dem Zahlungsvorgang" } }
private def completeBrokerage := { stillBrokerage with fullyPerformed := only completedBroking }
private def endedBrokerage := { stillBrokerage with ended := only endedBroking }
private def otherBrokerage := { stillBrokerage with fullyPerformed := only { completedBroking with
  contract := { broker.ref with id := "Anderer Vermittlungsvertrag" } } }
private def overlappingPayment := payment exchanged "Prämie für Vermittlung einzelner Rechte" .demand (date 2026 9 10 "Nach Ablauf gefordert")

private def termPlan : InstalmentPlan := ⟨vacation.ref,"Fassung des gesetzlichen Plans U",.yes,.yes,[
  ⟨"U-1",1,moment 2026 9 10,14900,"Cent",.yes⟩, ⟨"U-2",2,moment 2027 9 10,14900,"Cent",.yes⟩,
  ⟨"U-3",3,moment 2028 9 10,14900,"Cent",.yes⟩]⟩
private def reminder (rate : String) (received : DatedOccurrence) : PaymentReminder :=
  ⟨vacation.ref,"Aufforderung an Lea",termPlan.document,rate,trader,consumer,
    ⟨vacation.ref,"Aufforderung an Lea",consumer,received,.yes⟩,text,.yes⟩
private def noticeSecond := reminder "U-2" (date 2027 8 27 "Zugang genau zwei Wochen vor Fälligkeit")
private def secondPayment := payment vacation "U-2" .demand (date 2027 9 10 "Jahresrate am Fälligkeitstag gefordert")
private def confirmingPlan : InstalmentAssessment := ⟨termPlan,"U-2",some secondPayment,only noticeSecond⟩
private def acceptedPlan := { confirmingPlan with attempted := some { secondPayment with stage := .acceptance } }
private def tooEarlyPay := { confirmingPlan with attempted := some { secondPayment with event := date 2027 9 9 "Jahresrate zu früh gefordert" } }
private def otherRate := { confirmingPlan with attempted := some { secondPayment with position := "U-1" } }
private def wrongAmount := { confirmingPlan with attempted := some { secondPayment with amount := some 15900 } }
private def otherPlanCondition := { confirmingPlan with attempted := some { secondPayment with otherDepartureFromThisPlan := .yes } }
private def noFormPlan := { confirmingPlan with plan := { termPlan with relatedFormIsAnnexIIAsRequired := .no } }
private def wrongPlanReminder := { confirmingPlan with reminder := only { noticeSecond with plan := "Alter Plan im falschen Formblatt" } }
private def missingReminder := { confirmingPlan with reminder := noneProved }
private def openReminder := { confirmingPlan with reminder := {} }
private def oralReminder := { confirmingPlan with reminder := only { noticeSecond with form := { text with declarationOnMedium := .no } } }
private def oneDayLate := { confirmingPlan with reminder := only (reminder "U-2" (date 2027 8 28 "Ein Tag zu spät erreicht")) }
private def firstPlan : InstalmentAssessment := ⟨termPlan,"U-1",none,only (reminder "U-1" (date 2026 8 26 "Aufforderung zur ersten Jahresrate"))⟩
private def thirdPlan : InstalmentAssessment := ⟨termPlan,"U-3",none,only (reminder "U-3" (date 2028 8 25 "Aufforderung zur dritten Jahresrate"))⟩
private def quit (rate : String) (sent received : DatedOccurrence) : TerminationAct :=
  ⟨vacation.ref,"Kündigung Q",rate,consumer,trader,sent,⟨vacation.ref,"Kündigung Q",trader,received,.yes⟩,.yes⟩
private def effectiveQuit := quit "U-2" (date 2027 8 28 "Kündigung abgegeben") (date 2027 8 29 "Kündigung vor Fälligkeit zugegangen")
private def lateQuit := quit "U-2" (date 2027 9 10 "Am letzten Tag abgegeben") (date 2027 9 11 "Kündigung zu spät zugegangen")
private def earlyQuit := quit "U-2" (date 2027 8 22 "Kündigung vor Aufforderung abgegeben") (date 2027 8 23 "Kündigung vor Aufforderung erhalten")
private def wrongQuit := quit "U-1" (date 2027 8 28 "Anderer Fälligkeitstermin genannt") (date 2027 8 29 "Kündigung zum anderen Termin zugegangen")

private def adverse : ProtectionReview := ⟨property.ref,"Nachteilige Zusatzabrede",.section486,
  formed.occurrence,.yes,.no,.no⟩
private def favorable := { adverse with derogationToDisadvantage := .no }
private def legalBlind := { adverse with affected := .outside }
private def evasion := { adverse with derogationToDisadvantage := .no, alternativeDesignCircumventsThisProtection := .yes }
private def capturedByException := { evasion with differentSpecialRule := .yes }
private def openEvasion := { evasion with alternativeDesignCircumventsThisProtection := .unknown }
private def wrongEvasion := { evasion with contract := { property.ref with id := "Anderer Vertrag" } }

private def negotiationFor (s : Subject) : Negotiation :=
  let market : HolidayConsumerInformation.MarketOffer :=
    ⟨s.ref.id,s.classification.obligation,s.ref.trader,
      HolidayConsumerInformation.ContractClass.fromFamily s.family,s.asOf,.yes,.unknown,.yes,
      some ⟨s.classification,s.family⟩⟩
  ⟨market,s.classification.context.contract,.yes⟩
private def negotiation := negotiationFor property
private def negotiationRef := HolidayConsumerInformation.NegotiationRef.from negotiation
private def identifiedDocument (id : String) (kind : DocumentKind) : Document :=
  ⟨negotiationRef,id,kind,"Deutsch",.yes,.yes⟩
private def transmission (doc : String) (when : DatedOccurrence) : HolidayConsumerInformation.Transmission :=
  ⟨negotiationRef,doc,trader,consumer,when.occurrence,.yes,.yes,text⟩
private def copyAt := date 2026 8 9 "Geprüfte Vertragsabschrift zugänglich gemacht"
private def copyProof : CopyEvidence := ⟨negotiation,⟨negotiationRef,formed.occurrence,.yes⟩,
  ⟨identifiedDocument "Vertragsabschrift P" .contract,transmission "Vertragsabschrift P" copyAt,.copy,.yes⟩⟩
private def dCopy : DatedHandover :=
  ⟨property.ref,"Vertragsabschrift P",consumer,copyAt,.unknown,some copyProof⟩
private def derivedCopy := { regular with main := { regular.main with contractDocument := only dCopy } }
private def wrongDerivedCopy := { regular with main := { regular.main with contractDocument := only { dCopy with
  document := "Vertragsabschrift aus anderem Vorgang" } } }
private def alternateNegotiation (object : String) (kind : HolidayConsumerInformation.ContractClass)
    (atTime : Tick) : Negotiation := {
  negotiation with
  offer := { negotiation.offer with object, contractClass := kind, classifiedForThisOffer := .yes, qualification := none }
  parties := { negotiation.parties with atTime } }
private def copyWithDifferentNegotiation (n : Negotiation) (close : Occurrence) : DatedHandover :=
  let newRef := HolidayConsumerInformation.NegotiationRef.from n
  { dCopy with inspectedCopy := some ⟨n,⟨newRef,close,.yes⟩,
    { copyProof.proof with
      contract := { copyProof.proof.contract with negotiation := newRef }
      transmission := { copyProof.proof.transmission with negotiation := newRef } }⟩ }
private def foreignObligation := copyWithDifferentNegotiation
  (alternateNegotiation "Unverbundene andere Hauptleistung" .timeshare formed.occurrence.atTime) formed.occurrence
private def foreignObligationCopy := { regular with main := { regular.main with contractDocument := only foreignObligation } }
private def otherDate := date 2026 8 4 "Gleiches Geschäft mit anderem belegtem Abschluss"
private def contradictoryCopy := copyWithDifferentNegotiation
  (alternateNegotiation property.classification.obligation .timeshare otherDate.occurrence.atTime) otherDate.occurrence
private def contradictoryClosing := { regular with main := { regular.main with contractDocument := only contradictoryCopy } }
private def docChronologyUnclosed := { regular with main := { regular.main with contractDocument := ⟨some dCopy,.unknown⟩ } }
private def properLanguage : PacketLanguage :=
  ⟨negotiation,⟨negotiationRef,formed.occurrence.atTime,.yes,
    ⟨"Deutschland",.eu,["Deutsch"],formed.occurrence.atTime,.yes⟩,.yes,.residence .yes,none,.unknown⟩,
    identifiedDocument "Widerrufsbelehrung P" .withdrawalNotice,none⟩
private def receivedNotice : WithdrawalNotice := ⟨transmission "Widerrufsbelehrung P" timelyAdvice,.yes,.yes,.yes,.unknown⟩
private def checkedAdvisory (language : PacketLanguage) : DeliveryHistory :=
  .firstProven (.fromAdvisory { disclosure property .withdrawalAdvisory timelyAdvice with
    sourceId := "Widerrufsbelehrung P"
    languageFitsSection483 := .unknown
    inspectedLanguage := some language } negotiation receivedNotice)
private def derivedLanguage := { regular with main := { regular.main with advisory := checkedAdvisory properLanguage } }
private def wrongLanguage := { regular with main := { regular.main with advisory := checkedAdvisory { properLanguage with
  primary := { properLanguage.primary with inLanguage := "Italienisch" } } } }
private def otherLanguageDocument := { regular with main := { regular.main with advisory := checkedAdvisory { properLanguage with
  primary := { properLanguage.primary with id := "Eine andere Belehrung" } } } }
private def wrongFamilyNegotiation := alternateNegotiation property.classification.obligation .intermediation formed.occurrence.atTime
private def wrongFamilyLanguage : PacketLanguage := { properLanguage with negotiation := wrongFamilyNegotiation }
private def wrongFamilyCase := { regular with main := { regular.main with advisory := checkedAdvisory wrongFamilyLanguage } }
private def advisoryFromWrongScope : Disclosure := { disclosure property .withdrawalAdvisory timelyAdvice with
  sourceId := receivedNotice.transmission.document }
private def priorForThisDeed : PriorInformation :=
  ⟨transmission "Passendes Formblatt P" timelyInformation,
    ⟨HolidayConsumerInformation.OfferRef.from negotiation.offer,.timeshareI,"Passendes Formblatt P",.yes,.yes,.inForm .yes⟩,
    none,.yes,.yes,.unknown,.unknown⟩
private def priorFromWrongScope : Disclosure := { disclosure property .priorInformation timelyInformation with
  sourceId := priorForThisDeed.transmission.document }

theorem right_belongs_to_each_covered_contract_in_the_current_regime :
    (regular.main.birthGuard.established && (clockFor vacation).main.birthGuard.established &&
      (clockFor broker).main.birthGuard.established && (clockFor exchanged).main.birthGuard.established &&
      historical.main.birthGuard.established false) = true := by decide

theorem binding_agreement_and_document_receipt_are_distinct_calendar_anchors :
    (ordinaryTick regular == some (tick 2026 8 3) && endTick regular == some (tick 2026 8 18) &&
      ordinaryTick laterDocument == some (tick 2026 8 9) && endTick laterDocument == some (tick 2026 8 24) &&
      endTick weekendDeadline == some (tick 2026 8 25) && endTick holidayRecordOpen == none &&
      ordinaryTick viaPrecontract == some (tick 2026 7 28) && endTick viaPrecontract == some (tick 2026 8 12)) = true := by decide

theorem copied_agreement_and_required_language_reuse_linked_statutory_findings :
    (ordinaryTick derivedCopy == some (tick 2026 8 9) && endTick derivedCopy == some (tick 2026 8 24) &&
      ordinaryTick wrongDerivedCopy == none && ordinaryTick derivedLanguage == some (tick 2026 8 3) &&
      ordinaryTick wrongLanguage == none && ordinaryTick otherLanguageDocument == none) = true := by decide

theorem supporting_contract_acts_match_the_portion_date_and_contract_family :
    ((foreignObligation.qualifies property).established false &&
      status (contradictoryCopy.qualifies property) == .disputed &&
      status docChronologyUnclosed.main.firstCopyReceipt == .unknown &&
      (wrongFamilyLanguage.qualifies property .withdrawalAdvisory "Widerrufsbelehrung P").established false &&
      (advisoryFromWrongScope.advisoryPayload property negotiation receivedNotice).established &&
      (advisoryFromWrongScope.advisoryPayload property wrongFamilyNegotiation receivedNotice).established false &&
      (priorFromWrongScope.priorPacket property negotiation priorForThisDeed).established &&
      (priorFromWrongScope.priorPacket property wrongFamilyNegotiation priorForThisDeed).established false) = true := by decide

theorem corrections_and_two_distinct_statutory_caps_keep_their_own_dates :
    (ordinaryTick lateInfo == some (tick 2026 9 2) && endTick lateInfo == some (tick 2026 9 17) &&
      capTick incompleteInformation == some (tick 2026 11 18) && endTick incompleteInformation == some (tick 2026 11 18) &&
      capTick incompleteAdvisory == some (tick 2027 8 18) && endTick incompleteAdvisory == some (tick 2027 8 18) &&
      capTick bothIncomplete == some (tick 2027 8 18) && endTick bothIncomplete == some (tick 2027 8 18) &&
      (lateAdviceAfterLimitForInfo.beforeEnd (tick 2026 12 1)).established &&
      (postCapCorrection.beforeEnd (tick 2027 1 1)).established false &&
      ordinaryTick postCapCorrection == none && endTick postCapCorrection == some (tick 2026 11 18)) = true := by decide

theorem open_delivery_records_preserve_only_proved_time_conclusions :
    ((recordsOpen.beforeEnd (tick 2026 8 5)).established &&
      status (recordsOpen.beforeEnd (tick 2026 10 1)) == .unknown &&
      ordinaryTick legalLanguageMissing == none) = true := by decide

theorem common_clock_requires_both_simultaneous_offers_for_the_concluded_agreements :
    (ordinaryTick genuinePair == some (tick 2026 8 3) && endTick genuinePair == some (tick 2026 8 18) &&
      ordinaryTick wrongPair == none && ordinaryTick offersAfterBinding == none &&
      ((act exchanged (date 2026 8 4 "Widerruf vor dem Tauschvertrag")).timelyDispatch genuinePair).established false &&
      ((act exchanged (date 2026 8 6 "Widerruf nach dem Tauschvertrag")).timelyDispatch genuinePair).established) = true := by decide

theorem dispatch_preserves_the_period_but_preserves_the_separate_receipt_requirement :
    (((act property).timelyDispatch regular).established &&
      ((act property).effective regular).established &&
      (lateDispatch.timelyDispatch regular).established false &&
      (preFormationDispatch.timelyDispatch regular).established false &&
      (withoutReceipt.timelyDispatch regular).established &&
      (withoutReceipt.effective regular).established false &&
      (wrongReceipt.effective regular).established false &&
      status (uncertainReceipt.effective regular) == .unknown &&
      (nonText.timelyDispatch regular).established false) = true := by decide

theorem separate_online_receipt_fiction_is_bounded_to_this_activity_and_regime :
    ((webAction.effective regular).established && (otherWeb.effective regular).established false &&
      status (unknownWeb.effective regular) == .unknown &&
      ((withdrawalRules regular (some webAction)).find?
        (·.id == "holiday-withdrawal-releases-the-contract-declarations")).bind (·.eventAt) == none) = true := by decide

theorem withdrawal_effect_requires_timely_dispatch (a : WithdrawalAct) (c : WithdrawalClock) :
    (a.effective c).established = true → (a.timelyDispatch c).established = true := by
  intro effective
  unfold WithdrawalAct.effective Guard.established at effective
  exact (Bool.and_eq_true_iff.mp effective).1

private def demandEarly := "holiday-payment-demand-barred-during-withdrawal-window"
private def acceptEarly := "holiday-payment-acceptance-barred-during-withdrawal-window"
private def askBroker := "holiday-mediation-demand-barred-until-performance-or-ending"
private def acceptBroker := "holiday-mediation-acceptance-barred-until-performance-or-ending"
private def outcome (rules : List (Branch String)) (id : String) (e : Evidence) : Bool := result rules id == some e

theorem each_covered_payment_stage_uses_the_withdrawal_clock_and_correct_actor :
    (outcome (paymentBanRules regular requested stillBrokerage) demandEarly .yes &&
      outcome (paymentBanRules regular requested stillBrokerage) acceptEarly .no &&
      outcome (paymentBanRules regular beforeContractRequested stillBrokerage) demandEarly .yes &&
      outcome (paymentBanRules regular realAcceptance stillBrokerage) acceptEarly .yes &&
      outcome (paymentBanRules regular afterWindow stillBrokerage) demandEarly .no &&
      outcome (paymentBanRules regular throughThird stillBrokerage) demandEarly .yes &&
      outcome (paymentBanRules regular otherThird stillBrokerage) demandEarly .no) = true := by decide

theorem unfinished_brokerage_protects_independently_of_the_withdrawal_period :
    (outcome (paymentBanRules (clockFor broker) brokeragePayment stillBrokerage) acceptEarly .no &&
      outcome (paymentBanRules (clockFor broker) brokeragePayment stillBrokerage) acceptBroker .yes &&
      outcome (paymentBanRules (clockFor broker) brokeragePayment completionIncomplete) acceptBroker .yes &&
      outcome (paymentBanRules (clockFor broker) brokeragePayment laterCompletion) acceptBroker .yes &&
      outcome (paymentBanRules (clockFor broker) brokeragePayment otherBrokerage) acceptBroker .yes &&
      outcome (paymentBanRules (clockFor broker) brokeragePayment completeBrokerage) acceptBroker .no &&
      outcome (paymentBanRules (clockFor broker) brokeragePayment endedBrokerage) acceptBroker .no &&
      outcome (paymentBanRules (clockFor broker) brokeragePayment {}) acceptBroker .unknown &&
      outcome (paymentBanRules (clockFor exchanged) overlappingPayment stillBrokerage) askBroker .yes) = true := by decide

private def rateRules := instalmentRules (clockFor vacation)
private def duty := "holiday-installment-form-must-include-plan"
private def planIdentified := "holiday-installment-plan-identified"
private def departure := "holiday-installment-payment-departs-from-mandatory-plan"
private def demandDue := "holiday-installment-due-demand-requirements-met"
private def acceptDue := "holiday-installment-due-acceptance-requirements-met"
private def blockedDemand := "holiday-installment-demand-barred-by-missing-prerequisites"
private def remind := "holiday-installment-payment-reminder-two-weeks-before-due"
private def quitRight := "holiday-installment-later-rates-open-special-termination"
private def quitEffective := "holiday-installment-termination-effective-at-due-date"

theorem annual_payments_are_checked_against_the_identified_mandatory_plan :
    (outcome (rateRules confirmingPlan none) demandDue .yes &&
      outcome (rateRules acceptedPlan none) acceptDue .yes &&
      outcome (rateRules tooEarlyPay none) blockedDemand .yes &&
      outcome (rateRules otherRate none) demandDue .no && outcome (rateRules otherRate none) blockedDemand .no &&
      outcome (rateRules wrongAmount none) departure .yes && outcome (rateRules wrongAmount none) blockedDemand .yes &&
      outcome (rateRules otherPlanCondition none) departure .yes &&
      outcome (rateRules noFormPlan none) duty .yes && outcome (rateRules noFormPlan none) planIdentified .no) = true := by decide

theorem notice_must_reach_this_consumer_in_text_form_at_least_two_weeks_before_due :
    (outcome (rateRules confirmingPlan none) remind .yes &&
      outcome (rateRules wrongPlanReminder none) remind .no &&
      outcome (rateRules missingReminder none) blockedDemand .yes &&
      outcome (rateRules oralReminder none) remind .no &&
      outcome (rateRules openReminder none) demandDue .unknown &&
      outcome (rateRules oneDayLate none) blockedDemand .yes) = true := by decide

theorem second_and_later_notices_open_termination_for_their_identified_due_dates :
    (outcome (rateRules firstPlan none) quitRight .no &&
      outcome (rateRules confirmingPlan (some effectiveQuit)) quitRight .yes &&
      outcome (rateRules thirdPlan none) quitRight .yes &&
      outcome (rateRules confirmingPlan (some effectiveQuit)) quitEffective .yes &&
      ((rateRules confirmingPlan (some effectiveQuit)).find? (·.id == quitEffective)).bind (·.eventAt) == some (tick 2027 9 10) &&
      outcome (rateRules confirmingPlan (some lateQuit)) quitEffective .no &&
      outcome (rateRules confirmingPlan (some earlyQuit)) quitEffective .no &&
      outcome (rateRules confirmingPlan (some wrongQuit)) quitEffective .no) = true := by decide

private def derogation := "holiday-detrimental-derogation-prohibited"
private def circumvention := "holiday-protection-applies-despite-circumvention"

theorem disadvantage_and_circumvention_have_distinct_grounds_and_exceptions :
    (outcome (adverse.rules property) derogation .yes && outcome (adverse.rules property) circumvention .no &&
      outcome (favorable.rules property) derogation .no &&
      outcome (legalBlind.rules property) derogation .no &&
      outcome (evasion.rules property) derogation .no && outcome (evasion.rules property) circumvention .yes &&
      outcome (capturedByException.rules property) circumvention .no &&
      outcome (openEvasion.rules property) circumvention .unknown &&
      outcome (wrongEvasion.rules property) circumvention .no) = true := by decide

private def demo (id description : String) (s : Subject) (findings : List (Branch String)) : PackageCase :=
  { id := "FERIEN-" ++ id, description, findings, asOf := some s.asOf,
    issues := ["Geprüft sind die ausdrücklich bezeichneten Folgen nach §§ 485–487 BGB im gepinnten Modell. Andere Anspruchs- und Rückabwicklungsfragen werden gesondert beurteilt."] }

private def clockCase (id description : String) (c : WithdrawalClock) (a : Option WithdrawalAct := none) : PackageCase :=
  demo id description c.main.subject (withdrawalRules c a)

private def banCase (id description : String) (c : WithdrawalClock) (p : PaymentAttempt)
    (b : BrokerageStatus := stillBrokerage) : PackageCase :=
  demo id description c.main.subject (paymentBanRules c p b)

private def rateCase (id description : String) (f : InstalmentAssessment) (a : Option TerminationAct := none) : PackageCase :=
  demo id description vacation (rateRules f a)

private def protectionCase (id description : String) (f : ProtectionReview) : PackageCase :=
  demo id description property (f.rules property)

def cases : List PackageCase := [
  clockCase "REVOCATION-NORMAL" "Teilzeit-Wohnrecht. Beide Unterlagen liegen vollständig vor, die Urkunde wird am 3. August 2026 empfangen. Absenden am letzten regulären Tag genügt bei späterem Zugang zur Fristwahrung." regular (some (act property)),
  clockCase "REVOCATION-HOLIDAY-PRODUCT" "Langfristiges Urlaubsprodukt mit vollständig belegter Unterrichtung und Regeltermin." (clockFor vacation),
  clockCase "REVOCATION-INTERMEDIATION" "Vermittlungsvertrag mit den für dieses Geschäft belegten vollständigen Unterlagen." (clockFor broker),
  clockCase "REVOCATION-EXCHANGE-SYSTEM" "Selbständig gebuchter Tauschsystemvertrag. Der spätere Vertragsschluss bestimmt den Start." (clockFor exchanged),
  clockCase "REVOCATION-OLDER-REGIME" "Vertragsschluss am 12. Juni 2014. Frühere Widerrufsvorschriften bleiben gesondert zu prüfen." historical,
  clockCase "REVOCATION-COPY-LATER" "Die Abschrift wird erst am 9. August 2026 erhalten. Erst der erfolgte Erhalt bestimmt das Grundankerdatum." laterDocument,
  clockCase "REVOCATION-WEEKEND-LIMIT" "Die kalendarische Regelgrenze fällt auf einen Sonntag. Der folgende Montag ist am bezeichneten Prüfort als Werktag belegt." weekendDeadline,
  clockCase "REVOCATION-HOLIDAY-RECORD-OPEN" "Die kalendarische Regelgrenze fällt auf einen Sonntag. Die Feiertagslage am folgenden Montag bleibt offen." holidayRecordOpen,
  clockCase "REVOCATION-BINDING-PRELIMINARY" "Ein eigenständiger, bereits bindender Vorvertrag vom 28. Juli 2026 und seine Unterlagen sind genau zugeordnet." viaPrecontract,
  clockCase "REVOCATION-VERIFIED-COPY" "Der spätere Empfang wird mit der für genau diesen Vertrag geprüften Überlassung gemäß § 484 Satz 2 belegt." derivedCopy,
  clockCase "REVOCATION-FOREIGN-COPY" "Derselben Überlassung wird eine andere Urkundenkennung zugeschrieben. Das belegt keinen Grundanker." wrongDerivedCopy,
  clockCase "REVOCATION-FOREIGN-OBLIGATION-COPY" "Die Dokumentenprüfung betrifft bei gleich bezeichneten Parteien und Geschäftsnummer eine andere Hauptleistung." foreignObligationCopy,
  clockCase "REVOCATION-CONTRADICTORY-CLOSING" "Beide zugeordneten Vertragsakten weisen denselben Vertrag, aber unterschiedliche bindende Abschlusszeitpunkte aus." contradictoryClosing,
  clockCase "REVOCATION-EARLIEST-COPY-OPEN" "Der Erhalt einer Abschrift ist belegt. Ein früherer rechtlich erheblicher Erhalt ist in der offenen Akte nicht ausgeschlossen." docChronologyUnclosed,
  clockCase "REVOCATION-VERIFIED-LANGUAGE" "Für genau die erhaltene Belehrung ist die maßgebliche Amtssprache nach § 483 geprüft." derivedLanguage,
  clockCase "REVOCATION-FOREIGN-LANGUAGE" "Die geprüfte Belehrung ist in anderer als der maßgeblichen Sprache abgefasst. Der reguläre Beginn bleibt offen." wrongLanguage,
  clockCase "REVOCATION-UNRELATED-LANGUAGE" "Die gutachtlich eingeordnete Sprache betrifft eine andere Belehrung als die tatsächlich erhaltene." otherLanguageDocument,
  clockCase "REVOCATION-WRONG-FAMILY-LANGUAGE" "Die beigebrachte Prüfung behandelt die Belehrung zum Vermittlungstyp, während die für diesen Zeitkanal zu beurteilende Akte das Teilzeit-Wohnrecht betrifft." wrongFamilyCase,
  clockCase "REVOCATION-LATE-PRIOR-INFORMATION" "Die vollständige einschlägige Information wird erstmals am 2. September erhalten und startet die gewöhnliche Frist." lateInfo,
  clockCase "REVOCATION-MISSING-PRIOR-INFORMATION" "Die Information bleibt unvollständig, die Belehrung liegt vor. Die Dreimonatsgrenze mit weiteren vierzehn Tagen ist belegt." incompleteInformation,
  clockCase "REVOCATION-MISSING-ADVISORY" "Eine vollständige Belehrung fehlt während des gesamten Zeitfensters. Die Höchstgrenze beträgt zwölf Monate und vierzehn Tage." incompleteAdvisory,
  clockCase "REVOCATION-BOTH-PACKETS-MISSING" "Beide Unterlagen fehlen nach der vollständigen Akte. Die längere Höchstgrenze für die Belehrung greift." bothIncomplete,
  clockCase "REVOCATION-VERY-LATE-ADVICE" "Die erstmals vollständige Belehrung wird nach der Drei-Monats-Grenze erhalten, die übrige Information fehlt weiter. Das längere Höchstfenster bleibt einschlägig." lateAdviceAfterLimitForInfo,
  clockCase "REVOCATION-CORRECTION-AFTER-CAP" "Die vollständige Information wird erst nach Erlöschen nachgereicht und eröffnet keine neue Widerrufsfrist." postCapCorrection,
  clockCase "REVOCATION-PACKET-RECORD-OPEN" "Frühere Unterrichtung und ihre Vollständigkeit sind unbelegt. Ein genaues Ablaufdatum bleibt offen." recordsOpen,
  clockCase "REVOCATION-LEGAL-LANGUAGE-MISSING" "Die einzige bezeichnete Belehrung entspricht nach ausdrücklichem Befund nicht der gesetzlich maßgeblichen Sprache." legalLanguageMissing,
  clockCase "REVOCATION-COMMON-CLOCK" "Tausch und Teilzeit-Wohnrecht werden gleichzeitig angeboten und beide geschlossen. Das spätere Tausch-Vertragsdokument ändert den gemeinsamen Grundanker nicht." genuinePair,
  clockCase "REVOCATION-COMMON-CLOCK-BEFORE-OWN-BINDING" "Der Widerruf des Tauschvertrags ist nach Beginn der gemeinsamen Uhr abgesandt, aber vor der eigenen bindenden Vereinbarung." genuinePair
    (some (act exchanged (date 2026 8 4 "Vor Bindung des Tauschvertrags abgesandt"))),
  clockCase "REVOCATION-NON-SIMULTANEOUS" "Die nachgewiesenen Angebotsereignisse liegen an unterschiedlichen Tagen. Der verbundene Zeitkanal trägt nicht." wrongPair,
  clockCase "REVOCATION-OFFERS-AFTER-BINDING" "Beide Angebotstatbestände sind auf einen späteren Tag als der bindende Abschluss datiert. Ein gemeinsamer Fristbeginn wird nicht daraus hergeleitet." offersAfterBinding,
  clockCase "REVOCATION-DISPATCH-LATE" "Die textförmige Erklärung wird erst am ersten ausgeschlossenen Kalendertag abgesandt." regular (some lateDispatch),
  clockCase "REVOCATION-DISPATCH-PREMATURE" "Absendung am Tag vor wirksam bindendem Vertrag." regular (some preFormationDispatch),
  clockCase "REVOCATION-RECEIPT-EXPRESSLY-MISSING" "Fristgerecht abgesandt, nach vollständiger Akte aber nie zugegangen." regular (some withoutReceipt),
  clockCase "REVOCATION-RECEIPT-WRONG-DECLARATION" "Empfang ist festgestellt, betrifft aber eine andere Erklärung." regular (some wrongReceipt),
  clockCase "REVOCATION-RECEIPT-UNEXAMINED" "Zugang derselben Erklärung beim Unternehmer bleibt offen." regular (some uncertainReceipt),
  clockCase "REVOCATION-FORM-DEFECT" "Das lesbare Dokument bezeichnet den Erklärenden nicht. Die Textform ist nicht erfüllt." regular (some nonText),
  clockCase "REVOCATION-ONLINE-FICTION" "Anwendungsbereich und rechtzeitige Abgabe über die gesetzliche Widerrufsfunktion sind für genau diesen Vertrag und Vorgang belegt." regular (some webAction),
  clockCase "REVOCATION-UNRELATED-ONLINE-FICTION" "Die vorgelegte Bestätigung bezieht sich auf eine andere Widerrufserklärung." regular (some otherWeb),
  clockCase "REVOCATION-ONLINE-APPLICABILITY-OPEN" "Anwendbarkeit der aktuellen Online-Regel ist offen. Zugang oder Zugangsfiktion werden nicht unterstellt." regular (some unknownWeb),
  banCase "PAYMENT-BAR-DEMAND" "Unternehmer verlangt Vorauszahlung für das konkrete Wohnrecht vor Ablauf." regular requested,
  banCase "PAYMENT-BAR-BEFORE-CONCLUSION" "Unternehmer verlangt Vorauszahlung für genau dieses Angebot vor dem Vertragsschluss." regular beforeContractRequested,
  banCase "PAYMENT-BAR-ACCEPTANCE" "Unternehmer nimmt die Verbraucherleistung noch im gesetzlichen Zeitfenster an." regular realAcceptance,
  banCase "PAYMENT-BAR-EXPIRED" "Forderung am ersten ausgeschlossenen Kalendertag. Dieser Sperrgrund greift nicht mehr." regular afterWindow,
  banCase "PAYMENT-BAR-ECONOMIC-EQUIVALENT" "Sicherheitsleistung an einen rechtlich zugeordneten Dritten ist ausdrücklich als zahlungsgleich für diesen Vorgang beurteilt." regular throughThird,
  banCase "PAYMENT-BAR-UNRELATED-THIRD-PARTY" "Dem Unternehmer ist der Vorgang beim Dritten nach ausdrücklicher Einordnung nicht zurechenbar." regular otherThird,
  banCase "BROKERAGE-INDEPENDENT-HOLD" "Nach Ablauf der Widerrufsfrist sind weder vollständige Vermittlungserfüllung noch Beendigung belegt und in der vollständigen Akte ausgeschlossen." (clockFor broker) brokeragePayment,
  banCase "BROKERAGE-PARTIAL-PERFORMANCE" "Teilaktivität erfüllt ausdrücklich nicht alle Pflichten aus demselben Vermittlungsvertrag." (clockFor broker) brokeragePayment completionIncomplete,
  banCase "BROKERAGE-LATER-PERFORMANCE" "Die vollständige Erfüllung folgt erst nach der geprüften Zahlung." (clockFor broker) brokeragePayment laterCompletion,
  banCase "BROKERAGE-OTHER-PERFORMANCE" "Der belegte Abschluss betrifft eine andere Vermittlung." (clockFor broker) brokeragePayment otherBrokerage,
  banCase "BROKERAGE-FULL-PERFORMANCE" "Vollständige Erfüllung desselben Vertrags geht dem Zahlungsvorgang voraus." (clockFor broker) brokeragePayment completeBrokerage,
  banCase "BROKERAGE-ENDED" "Derselbe Vermittlungsvertrag wurde vor dem Zahlungsvorgang wirksam beendet." (clockFor broker) brokeragePayment endedBrokerage,
  banCase "BROKERAGE-COMPLETION-OPEN" "Erfüllung und Beendigung sind in der offenen Vermittlungsakte ungeklärt." (clockFor broker) brokeragePayment {},
  banCase "BROKERAGE-OVERLAPPING-CLASSIFICATION" "Beim entgeltlichen Nachweis der Veräußerung eines einzelnen Rechts trägt die Akte auch im Tauschsystem-Paket gleichzeitig den Vermittlungstyp." (clockFor exchanged) overlappingPayment,
  rateCase "INSTALMENT-VERIFIED-DEMAND" "Der Vertragsunternehmer verlangt die bezeichnete fällige Jahresrate. Textförmige Aufforderung genau zwei Wochen zuvor." confirmingPlan,
  rateCase "INSTALMENT-VERIFIED-ACCEPTANCE" "Der Unternehmer nimmt genau die gesetzeskonform fällige Zahlung an." acceptedPlan,
  rateCase "INSTALMENT-BEFORE-DUE" "Die konkrete Jahresrate wird am Vortag ihres Fälligkeitsdatums gefordert." tooEarlyPay,
  rateCase "INSTALMENT-UNRELATED-PAYMENT" "Der bezeichnete Zahlungsvorgang ist einer anderen Jahresrate zugeordnet." otherRate,
  rateCase "INSTALMENT-INCORRECT-AMOUNT" "Für die richtige Rate wird ein höherer als der Planbetrag verlangt." wrongAmount,
  rateCase "INSTALMENT-OTHER-DEPARTURE" "Betrag identisch; die Zahlung weicht nach konkret zugeordnetem Befund von einer anderen vorgeschriebenen Rate-Modalität ab." otherPlanCondition,
  rateCase "INSTALMENT-FORM-NOT-ESTABLISHED" "Das bezeichnete Formblatt entspricht ausdrücklich nicht den gesetzlichen Anforderungen. Die Pflicht, einen Plan im richtigen Formblatt anzuführen, besteht fort." noFormPlan,
  rateCase "INSTALMENT-WRONG-REMINDER-PLAN" "Die einzige Zahlungsaufforderung verweist auf einen anderen Plan." wrongPlanReminder,
  rateCase "INSTALMENT-NO-REMINDER" "Die vollständige Akte schließt eine Zahlungsaufforderung aus." missingReminder,
  rateCase "INSTALMENT-REMINDER-RECORD-OPEN" "Der Eingang einer qualifizierten Aufforderung ist weder festgestellt noch ausgeschlossen." openReminder,
  rateCase "INSTALMENT-ORAL-REMINDER" "Die bloß mündliche Aufforderung wahrt die Textform nicht." oralReminder,
  rateCase "INSTALMENT-NOTICE-THIRTEEN-DAYS" "Zwischen Empfang und Fälligkeit liegen kalendarisch nur dreizehn Tage." oneDayLate,
  rateCase "INSTALMENT-FIRST-NO-SPECIAL-TERMINATION" "Die Aufforderung betrifft allein die erste Jahresrate." firstPlan,
  rateCase "INSTALMENT-SECOND-EFFECTIVE-TERMINATION" "Kündigung der Verbraucherin geht nach der Aufforderung innerhalb von zwei Wochen vor dem zweiten Fälligkeitstermin zu. Wirkung erst zur Fälligkeit." confirmingPlan (some effectiveQuit),
  rateCase "INSTALMENT-THIRD-TERMINATION-AVAILABLE" "Auch eine ordnungsgemäße Aufforderung zur dritten Jahresrate eröffnet den besonderen Weg." thirdPlan,
  rateCase "INSTALMENT-TERMINATION-LATE-RECEIPT" "Kündigung am letzten Tag abgegeben, Zugang erst danach." confirmingPlan (some lateQuit),
  rateCase "INSTALMENT-TERMINATION-BEFORE-REMINDER" "Kündigung ist bereits vor der Aufforderung zu dieser Jahresrate zugegangen." confirmingPlan (some earlyQuit),
  rateCase "INSTALMENT-TERMINATION-WRONG-RATE" "Kündigung ist einem anderen Zahlungszeitpunkt und einer anderen Rate zugeordnet." confirmingPlan (some wrongQuit),
  protectionCase "TITLE-PROTECTION-DETRIMENTAL" "Konkrete Abrede verschlechtert den Verbraucherstatus in der bezeichneten Vorschrift dieses Titels." adverse,
  protectionCase "TITLE-PROTECTION-FAVOURABLE" "Eine Benachteiligung durch die Abrede ist ausdrücklich ausgeschlossen." favorable,
  protectionCase "TITLE-PROTECTION-OTHER-LAW" "Die geprüfte Regel liegt außerhalb des Titels." legalBlind,
  protectionCase "TITLE-PROTECTION-CIRCUMVENTION" "Geprüfte andere Gestaltung umgeht gerade den vorzeitigen Zahlungsschutz." evasion,
  protectionCase "TITLE-PROTECTION-SPECIAL-RULE" "Einschlägige abweichende Spezialregel ist als selbständiger Befund belegt." capturedByException,
  protectionCase "TITLE-PROTECTION-OPEN-EQUIVALENCE" "Ob die konkrete wirtschaftliche Gestaltung den bezeichneten Schutz umgeht, bleibt offen." openEvasion,
  protectionCase "TITLE-PROTECTION-UNRELATED-TRANSACTION" "Der Befund betrifft einen anderen Vertrag." wrongEvasion]

end Examples

def package : Package where
  id := "holiday-withdrawal-and-payments"
  title := "Widerruf, Zahlungssperren, Jahresraten und Abweichungsschutz bei Ferienrechten (§§ 485–487 BGB)"
  cases := Examples.cases

end GermanLegalLean.BGB.HolidayWithdrawalAndPayments
