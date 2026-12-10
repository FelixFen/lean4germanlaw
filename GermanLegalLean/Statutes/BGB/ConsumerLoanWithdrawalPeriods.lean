import GermanLegalLean.Statutes.BGB.ConsumerLoanWithdrawal
import GermanLegalLean.Statutes.BGB.ConsumerLoanFormAndContent
import GermanLegalLean.Statutes.BGB.ConsumerLoanDefectsAndCure

namespace GermanLegalLean.BGB.ConsumerLoanWithdrawalPeriods

open AvoidanceGrounds (Moment Observation)
open ConsumerLoanPrecontractInformation (Medium)
open ConsumerLoanFormAndContent (EarlierDocumentKind)
open ConsumerLoanScope (Assessment)
open LoanObligations (LoanRef)

abbrev LoanCommunication := ConsumerLoanPrecontractInformation.Communication

private def fact (source label : String) (value : Evidence) : Guard := .fact label value [source]
private def gap (source label : String) : Guard := fact source label .unknown

abbrev instrumentSource := "bgb.356b.1.1.provision-of-contract-instrument-application-or-copy"
abbrev mediumSource := "bgb.356b.1a.1.paper-or-designated-durable-medium"
abbrev substituteMediumSource := "bgb.356b.1a.2.other-durable-medium-insufficient-to-invalidate"
abbrev generalCorrectionSource := "bgb.356b.2.1.general-loan-waits-for-relevant-correction"
abbrev mortgageCorrectionSource := "bgb.356b.2.2.mortgage-waits-for-withdrawal-information-correction"
abbrev monthSource := "bgb.356b.2.3.one-month-after-correction"
abbrev mortgageLimitSource := "bgb.356b.2.4.mortgage-absolute-term-from-later-anchor"
abbrev generalLimitSource := "bgb.356b.2.5.general-loan-absolute-term-if-informed"
abbrev revisedSource := "bgb.356b.3.1.general-loan-period-waits-for-revised-copy"
abbrev preservedLimitSource := "bgb.356b.3.2.preserve-general-loan-absolute-expiry"

inductive Family where
  | general | immovable
  deriving Repr, BEq

structure Context where
  withdrawalRight : ConsumerLoanWithdrawal.Facts
  family : Family
  specialTimingOfOrdinaryWithdrawalApplies : Evidence := .unknown
  deriving Repr

def Context.loan (c : Context) : ConsumerLoanScope.Facts := c.withdrawalRight.loan

def Context.scope (c : Context) (source : String) : Guard := .all [
  c.withdrawalRight.ordinaryRight,
  (match c.family with | .general => c.loan.general | .immovable => c.loan.immovable),
  fact source "Die für diesen gesetzlich widerruflichen Kredit einschlägige Fassung von § 356b ist zugeordnet"
    c.specialTimingOfOrdinaryWithdrawalApplies]

private def later (a b : Moment) : Moment := if a.noLaterThan b then b else a

private def openIfUnproved (a : Guard) (source label : String) : Guard :=
  if a.established false then .any [a,gap source label] else a

private def deliveryTimesAgree (source : String) (a b : LoanCommunication) : Guard :=
  match a.received.when?,b.received.when? with
  | some aTime,some bTime =>
    if a.id == b.id && aTime.tick? != bTime.tick? then
      fact source "Die gleiche Übermittlungskennung ist in zugeordneten Belegen mit verschiedenen Empfangszeiten festgestellt"
        .disputed
    else .top
  | _,_ => .top

structure InitialDocument where
  handedOver : LoanCommunication
  document : String
  kind : EarlierDocumentKind
  isFirstQualifyingInstrument : Evidence := .unknown
  properInstrumentOfThisType : Evidence := .unknown
  allLegallyRequiredGeneralInformationContained : Evidence := .unknown
  mortgageWithdrawalInformationContained : Evidence := .unknown
  deriving Repr

def InitialDocument.qualifies (d : InitialDocument) (c : Context) : Guard := .all [
  c.scope instrumentSource,
  d.handedOver.guard c.loan.context .lenderToBorrower instrumentSource,
  .check "Übermittelte Vertragsurkunde, Antrag oder Abschrift ist als Dokument bezeichnet" !d.document.isEmpty,
  fact instrumentSource (match d.kind with
    | .contractInstrumentForBorrower => "Vertragsurkunde ist für diesen Darlehensnehmer bestimmt"
    | .borrowerWrittenApplication => "Es handelt sich um den schriftlichen Antrag dieses Darlehensnehmers"
    | .copyOfContract => "Es handelt sich um eine zugeordnete Vertragsabschrift"
    | .copyOfBorrowerApplication => "Es handelt sich um die Abschrift des Antrags dieses Darlehensnehmers")
    d.properInstrumentOfThisType,
  fact instrumentSource "Akte weist genau das erste bereitgestellte geeignete Instrument aus" d.isFirstQualifyingInstrument]

def InitialDocument.informationSource (c : Context) : String :=
  match c.family with | .general => generalCorrectionSource | .immovable => mortgageCorrectionSource

def InitialDocument.informationComplete (d : InitialDocument) (c : Context) : Guard :=
  match c.family with
  | .general => fact generalCorrectionSource "Dieses Dokument enthält die einschlägigen vertraglichen Pflichtangaben nach § 492 Abs. 2"
      d.allLegallyRequiredGeneralInformationContained
  | .immovable => fact mortgageCorrectionSource
      "Dieses Dokument enthält die Angaben zum Widerrufsrecht nach § 492 Abs. 2 BGB i.V.m. Art. 247 § 6 Abs. 2 EGBGB"
      d.mortgageWithdrawalInformationContained

structure MediumUse where
  statement : LoanCommunication
  made : Observation
  used : Medium
  designatedInThisContract : Evidence := .unknown
  chosenByBorrower : Evidence := .unknown
  unambiguouslyExpressesWithdrawal : Evidence := .unknown
  deriving Repr

def MediumUse.statementGuard (u : MediumUse) (c : Context) (source : String) : Guard := .all [
  c.scope source,.check "Es geht um ein Allgemein-Verbraucherdarlehen" (c.family == .general),
  c.loan.context.sameLoan u.statement.reference source "Bezeichneter Widerruf" (.all [
    .check "Die konkrete Erklärung bezieht sich auf Darlehensnehmer und Darlehensgeber"
      (!u.statement.id.isEmpty && u.statement.fromParty == c.loan.context.reference.borrower &&
        u.statement.toParty == c.loan.context.reference.lender),
    u.made.seen c.loan.context.asOf "Abgabe der konkret bezeichneten Widerrufserklärung" [source]]),
  fact source "Die bezeichnete Erklärung ist auf diesen Kredit als Widerruf gerichtet" u.unambiguouslyExpressesWithdrawal]

def MediumUse.primary (u : MediumUse) (c : Context) : Guard := .all [
  u.statementGuard c mediumSource,
  fact mediumSource "Verwendetes Medium entspricht der Wahl des Darlehensnehmers" u.chosenByBorrower,
  u.used.durable mediumSource,
  match u.used with
  | .paper => .top
  | _ => fact mediumSource "Der konkret verwendete dauerhafte Datenträger ist im Darlehensvertrag bezeichnet"
      u.designatedInThisContract]

def MediumUse.otherDurableNoInvalidityForThatReason (u : MediumUse) (c : Context) : Guard := .all [
  u.statementGuard c substituteMediumSource,
  (match u.used with | .paper => .bottom | _ => u.used.durable substituteMediumSource),
  .deny (fact substituteMediumSource "Der verwendete dauerhafte Datenträger ist im konkreten Vertrag bezeichnet"
    u.designatedInThisContract)]

structure CorrectionFinding where
  communication : LoanCommunication
  correctsRequiredInformationInDocument : String
  correctionSatisfiesSection492Six : Evidence := .unknown
  deriving Repr

inductive Correction where
  | checked (supply : ConsumerLoanFormAndContent.Supplement) (notice : ConsumerLoanFormAndContent.MonthNotice)
  | external (finding : CorrectionFinding)
  | absent | unknown | disputed
  deriving Repr

private def Correction.delivery : Correction → Option LoanCommunication
  | .checked supply _ => some supply.communication
  | .external finding => some finding.communication
  | _ => none

def Correction.time (fix : Correction) (d : InitialDocument) (c : Context) : Guard × Option Moment :=
  let src := InitialDocument.informationSource c
  let (condition,corrected,communication) := match fix with
    | .checked supply notice => (Guard.all [
        .check "Nachholung gehört zur rechtlich beanstandeten Ausgangsurkunde" (supply.missingFrom.document == d.document),
        (ConsumerLoanFormAndContent.possibleLateSupplyRule c.loan supply).guard,
        (ConsumerLoanFormAndContent.monthNoticeProvidedRule c.loan supply notice).guard],
        supply.communication.received.when?,some supply.communication)
    | .external finding => (Guard.all [
        .check "Nachholung gehört zur rechtlich beanstandeten Ausgangsurkunde"
          (finding.correctsRequiredInformationInDocument == d.document),
        finding.communication.guard c.loan.context .lenderToBorrower src,
        fact src "Diese übermittelte Nachholung erfüllt § 492 Abs. 6 einschließlich des Hinweisbefunds"
          finding.correctionSatisfiesSection492Six],finding.communication.received.when?,some finding.communication)
    | .absent => (fact src "Die zugeordnete Nachholung ist nach vollständiger Prüfung ausgeblieben" .no,none,none)
    | .unknown => (gap src "Rechtsgültige Nachholung der ursprünglich fehlenden Angaben",none,none)
    | .disputed => (fact src "Nachholung der ursprünglich fehlenden Pflichtangaben ist streitig" .disputed,none,none)
  let coherent := match d.handedOver.received.when?,corrected,communication with
    | some a,some b,some event =>
      if d.handedOver.id == event.id && a.tick? != b.tick? then
        fact src "Akte ordnet derselben Übermittlung von Ausgangsurkunde und Nachholung verschiedene Zeiten zu" .disputed
      else .check "Nachholung liegt frühestens bei Bereitstellung der Ausgangsurkunde" (a.noLaterThan b)
    | _,_,_ => gap src "Ausgangsurkunde und Nachholung sind zeitlich zugeordnet"
  let applied := Guard.all [d.qualifies c,.deny (d.informationComplete c),condition,coherent]
  (applied,if applied.established then corrected else none)

structure RevisedFinding where
  communication : LoanCommunication
  originalDocument : String
  correctedCopyPresentAsIn494Seven : Evidence := .unknown
  deriving Repr

inductive Revision where
  | noneRequired (notWithin494Seven : Evidence)
  | checked (caseFile : ConsumerLoanDefectsAndCure.DefectCase)
      (revision : ConsumerLoanDefectsAndCure.ContractRevision)
      (copy : Assessment ConsumerLoanDefectsAndCure.RevisedCopy)
  | external (whetherSection494SevenApplies : Evidence) (document : Assessment RevisedFinding)
  | unknown | disputed
  deriving Repr

private def Revision.delivery : Revision → Option LoanCommunication
  | .checked _ _ (.recorded copy) => some copy.communication
  | .external _ (.recorded copy) => some copy.communication
  | _ => none

private def revisedAfterOriginal (original : InitialDocument) (revised : LoanCommunication) : Guard :=
  match original.handedOver.received.when?,revised.received.when? with
  | some a,some b =>
    if original.handedOver.id == revised.id && a.tick? != b.tick? then
      fact revisedSource "Ausgangsurkunde und berichtigte Abschrift nennen für dieselbe Übermittlungskennung zwei Zeitpunkte" .disputed
    else .check "Berichtigte Abschrift ging frühestens beim Empfang der Ausgangsurkunde zu" (a.noLaterThan b)
  | _,_ => gap revisedSource "Zeitliche Zuordnung der berichtigten Abschrift und der Ausgangsurkunde"

def Revision.copies (r : Revision) (c : Context) (original : InitialDocument) : Guard × Option Moment :=
  match r with
  | .noneRequired proof => (openIfUnproved
    (fact revisedSource "Kein Fall einer zusätzlichen Abschrift nach § 494 Abs. 7" proof)
    revisedSource "Wenn eine berichtigte Abschrift erforderlich ist, bleibt ihr Empfang noch zu ermitteln",none)
  | .checked defect revision recorded =>
    let applies := (ConsumerLoanDefectsAndCure.revisedCopyDutyRule c.loan defect revision).guard
    let verified := Guard.all [applies,
      .check "Festgestellte Änderung betrifft genau die ursprüngliche Darlehensurkunde"
        (revision.evidenceForInstrument == original.document),
      recorded.guard revisedSource "Berichtigte Abschrift wurde dem Darlehensnehmer zur Verfügung gestellt"
        (fun proof => .all [(ConsumerLoanDefectsAndCure.revisedCopyProvidedRule c.loan defect revision proof).guard,
          revisedAfterOriginal original proof.communication])]
    let received := match recorded with | .recorded proof => proof.communication.received.when? | _ => none
    (verified,if verified.established then received else none)
  | .external applies supplied =>
    let verified := Guard.all [
      fact revisedSource "Fall der nach § 494 Abs. 7 erforderlichen berichtigten Vertragsabschrift" applies,
      supplied.guard revisedSource "Zugeordnete Abschrift mit allen tatsächlich wirksamen Änderungen" (fun proof => .all [
        .check "Berichtigung ist der Ausgangsurkunde zugeordnet"
          (proof.originalDocument == original.document && !proof.communication.id.isEmpty),
        proof.communication.guard c.loan.context .lenderToBorrower revisedSource,
        revisedAfterOriginal original proof.communication,
        fact revisedSource "Der tatsächliche Empfang der zutreffend berichtigten Abschrift ist geprüft"
          proof.correctedCopyPresentAsIn494Seven])]
    let received := match supplied with | .recorded proof => proof.communication.received.when? | _ => none
    (verified,if verified.established then received else none)
  | .unknown => (gap revisedSource "Erfordernis und Erhalt einer Abschrift nach § 494 Abs. 7",none)
  | .disputed => (fact revisedSource "Erhalt oder gesetzliches Erfordernis der berichtigten Abschrift ist streitig" .disputed,none)

structure AdviceForGeneralLimit where
  delivery : LoanCommunication
  compliantArt247Six : Evidence := .unknown
  firstCompliantInformation : Evidence := .unknown
  deriving Repr

def AdviceForGeneralLimit.qualifies (a : AdviceForGeneralLimit) (c : Context) : Guard := .all [
  a.delivery.guard c.loan.context .lenderToBorrower generalLimitSource,
  fact generalLimitSource "Belehrung ist für diesen Kredit nach Art. 247 § 6 Abs. 1 S. 1 Nr. 17 und Abs. 2 S. 1 und 2 EGBGB ordnungsgemäß"
    a.compliantArt247Six,
  fact generalLimitSource "Kein früherer qualifizierter Eingang vor dieser belegten Belehrung" a.firstCompliantInformation]

inductive LateGeneralAdvice where
  | openInterpretation
  | onlyInformationByOrdinaryCap
  | effectiveFromLaterInformation
  deriving Repr

structure Clock where
  context : Context
  initial : Assessment InitialDocument := .unknown
  correction : Correction := .unknown
  revision : Revision := .unknown
  generalAdvice : Assessment AdviceForGeneralLimit := .unknown
  afterOrdinaryCap : LateGeneralAdvice := .openInterpretation
  normalPurpose : Deadlines.Purpose := .unknown
  extinctionPurpose : Deadlines.Purpose := .unknown
  holidays : Deadlines.Holidays := []
  deriving Repr

def Clock.initialTime (w : Clock) : Guard × Option Moment :=
  let scope := w.initial.guard instrumentSource "Erste einschlägige bereitgestellte Darlehensurkunde, Antrag oder Abschrift" (·.qualifies w.context)
  let t := match w.initial with | .recorded d => d.handedOver.received.when? | _ => none
  (scope,if scope.established then t else none)

def Clock.correctionTime (w : Clock) : Guard × Option Moment :=
  match w.initial with
  | .recorded original => w.correction.time original w.context
  | _ => (gap monthSource "Ausgangsurkunde und konkreter inhaltlicher Mangel sind belegt",none)

def Clock.revisedTime (w : Clock) : Guard × Option Moment :=
  match w.initial with
  | .recorded original => w.revision.copies w.context original
  | _ => (gap revisedSource "Die berichtigte Abschrift ist der ursprünglichen Darlehensurkunde zugeordnet",none)

private def limitDay (base : Moment) (purpose : Deadlines.Purpose) (holidays : Deadlines.Holidays) :
    Option Deadlines.Date := do
  let anniversary ← (Deadlines.evaluate .statute (.period base.day .event (.months 12) .other)).lastDay?
  (Deadlines.evaluate .statute (.extended anniversary (.days 14) purpose) holidays).lastDay?

private def lastTick (day : Deadlines.Date) : Option Tick := (⟨day,86399⟩ : Moment).tick?

def Clock.absoluteLast (w : Clock) : Guard × Option Tick :=
  let scope := w.context.scope (if w.context.family == .general then generalLimitSource else mortgageLimitSource)
  let closing := w.context.loan.context.atTime
  if w.context.family == .immovable then
    let (start,startAt) := w.initialTime
    let endAt := do
      let document ← startAt
      let day ← limitDay (later closing document) w.extinctionPurpose w.holidays
      lastTick day
    let proven := Guard.all [scope,start,
      if endAt.isSome then .top else gap mortgageLimitSource "Höchstzeit aus Vertragsschluss und maßgeblichem Dokumentenempfang"]
    (proven,if proven.established then endAt else none)
  else
    let advised := w.generalAdvice.guard generalLimitSource "Belehrung für die Höchstfrist des Allgemein-Verbraucherdarlehens"
      (fun advice => openIfUnproved (advice.qualifies w.context) generalLimitSource "Erste ordnungsgemäße Belehrung ist noch zu bestimmen")
    let (timing,last) := match w.generalAdvice, (limitDay closing w.extinctionPurpose w.holidays).bind lastTick with
      | .recorded a,some last =>
        match a.delivery.received.when?.bind Moment.tick? with
        | some when =>
          if when ≤ last then (.top,some last)
          else match w.afterOrdinaryCap with
            | .openInterpretation => (.atom ⟨"Anwendbarkeit der Höchstfrist bei erstmaliger ordnungsgemäßer Belehrung erst nach ihrem rechnerischen Endtag",
                .unknown,.interpretation,[generalLimitSource]⟩,none)
            | .onlyInformationByOrdinaryCap =>
              (.assumed "In diesem Modell greift die Höchstfrist nur bei Belehrung bis zum errechneten Endtag" false [generalLimitSource],none)
            | .effectiveFromLaterInformation =>
              (.assumed "In diesem Modell wirkt die Höchstfrist bei später Belehrung erst zum tatsächlich späteren Belehrungszeitpunkt"
                true [generalLimitSource],some (when - 1))
        | none => (gap generalLimitSource "Zeitpunkt des belegt ordnungsgemäßen Belehrungsereignisses",none)
      | _,_ => (gap generalLimitSource "Belehrung und rechtlich maßgeblicher letzter Tag sind bestimmt",none)
    let chronology := match w.initial,w.generalAdvice with
      | .recorded first,.recorded a =>
        if (w.initialTime.1.established && advised.established) then
          deliveryTimesAgree generalLimitSource first.handedOver a.delivery
        else .top
      | _,_ => .top
    let guarded := Guard.all [scope,advised,chronology,timing]
    (guarded,if guarded.established then last else none)

def Clock.candidateStart (w : Clock) : Guard × Option (Moment × Deadlines.Span) :=
  let closing := w.context.loan.context.atTime
  let (doc,first) := w.initialTime
  let (contents,kind) := match w.initial with
    | .recorded original =>
      let complete := original.informationComplete w.context
      if complete.established then (complete,first.map (fun d => (later closing d,Deadlines.Span.days 14)))
      else if complete.established false then
        let (cured,when) := w.correctionTime
        (cured,when.map (fun arrival => (later closing arrival,Deadlines.Span.months 1)))
      else (Guard.any [complete,Guard.deny complete],none)
    | _ => (gap monthSource "Einschlägige Unterlagen und deren Vollständigkeit",none)
  let (revised,received) := if w.context.family == .general then w.revisedTime else (.top,none)
  let chronology := match w.correction.delivery,w.revision.delivery,received with
    | some correction,some copy,some _ =>
      if w.correctionTime.1.established then deliveryTimesAgree revisedSource correction copy else .top
    | _,_,_ => .top
  let due := kind.map (fun (d,length) => ((received.map (later d)).getD d,length))
  let holds := Guard.all [doc,contents,revised,chronology]
  (holds,if holds.established then due else none)

def Clock.periodStart (w : Clock) : Guard × Option (Moment × Deadlines.Span) :=
  let (estimated,value) := w.candidateStart
  match value with
  | none => (estimated,none)
  | some (begins,_) =>
    let (cap,last) := w.absoluteLast
    let within := match last,begins.tick? with
      | some endpoint,some starts => .check "Regulärer Beginn liegt spätestens beim Zeitpunkt des gesetzlichen Erlöschens"
          (starts ≤ endpoint)
      | _,_ =>
        let minimum := limitDay w.context.loan.context.atTime .other []
        if minimum.any (fun last => (compare begins.day last).isLE) then
          .assumed "Eine tragfähige Höchstfrist kann durch späteren Dokumentenempfang oder einen Feiertagsanschluss nicht vor dem rechnerischen Mindesttermin liegen"
            true [generalLimitSource,mortgageLimitSource]
        else if w.context.family == .general && cap.established false then .top
        else .all [openIfUnproved cap monthSource "Rechtlich geltende Höchstgrenze",
          gap monthSource "Ob das Widerrufsrecht bei der späten Vervollständigung schon erloschen war"]
    let proven := Guard.all [estimated,within]
    (proven,if proven.established then value else none)

def Clock.calendarEnd (w : Clock) : Guard × Option Tick :=
  let (begun,start) := w.periodStart
  let (cap,absolute) := w.absoluteLast
  let earliestCap := (limitDay w.context.loan.context.atTime .other []).bind lastTick
  let possible := do
    let (stamp,length) ← start
    let regular ← (Deadlines.evaluate .statute (.period stamp.day .event length w.normalPurpose) w.holidays).lastDay?
    let reg ← lastTick regular
    match absolute with
    | some last => some (min reg last)
    | none =>
      if (w.context.family == .general && cap.established false) || earliestCap.any (reg ≤ ·) then some reg
      else none
  let condition := Guard.all [begun,
    if possible.isSome then .top else gap monthSource "Kalendarischer Endtag der jeweils einschlägigen Frist"]
  (condition,if condition.established then possible else none)

end GermanLegalLean.BGB.ConsumerLoanWithdrawalPeriods
