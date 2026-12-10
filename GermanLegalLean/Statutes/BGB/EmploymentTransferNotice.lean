import GermanLegalLean.Statutes.BGB.EmploymentTransfer
import GermanLegalLean.Statutes.BGB.Form
import GermanLegalLean.Statutes.BGB.LeaseNoticeEvidence

namespace GermanLegalLean.BGB.EmploymentTransferNotice

open AvoidanceGrounds (Moment Observation)
open ServiceContracts (ServiceRef)
open EmploymentTransfer (TransferRef Review ObjectionReview strictlyBefore objectionSource)
open LeaseNoticeEvidence (Access)
open Obligations (Datum)

abbrev informationSource := "bgb.613a.5.1.prior-information-in-text-form"
abbrev timingSource := "bgb.613a.5.1.time-or-planned-time"
abbrev reasonsSource := "bgb.613a.5.2.reasons-for-transfer"
abbrev effectsSource := "bgb.613a.5.3.legal-economic-and-social-effects"
abbrev measuresSource := "bgb.613a.5.4.measures-envisaged-for-employees"
abbrev recipientSource := "bgb.613a.6.2.objection-to-former-or-incoming-employer"

private def premise (src label : String) (evidence : Evidence) : Guard := .fact label evidence [src]
private def gap (src label : String) : Guard := premise src label .unknown

structure NoticeContext where
  transfer : TransferRef
  employment : ServiceRef
  asOf : Moment
  contemplatedOrRealTransferOfThisUnit : Evidence := .unknown
  workerAffectedByThisTransfer : Evidence := .unknown
  pinnedProvisionApplies : Evidence := .unknown
  deriving Repr

def NoticeContext.affected (c : NoticeContext) (source : String) : Guard := .all [
  .check "Alter und neuer Inhaber, Vorgang und betroffenes Arbeitsverhältnis sind bestimmt"
    (!c.transfer.id.isEmpty && !c.transfer.undertaking.isEmpty && !c.transfer.previous.isEmpty &&
      !c.transfer.incoming.isEmpty && c.transfer.previous != c.transfer.incoming &&
      c.employment.recipient == c.transfer.previous && !c.employment.provider.isEmpty && !c.employment.agreement.isEmpty),
  premise source "Der rechtlich einschlägige Betriebsübergang ist für diese Einheit konkret beabsichtigt oder eingetreten"
    c.contemplatedOrRealTransferOfThisUnit,
  premise source "Genau dieser Arbeitnehmer ist von dem bezeichneten Übergang betroffen" c.workerAffectedByThisTransfer,
  premise source "Die gepinnte Vorschrift gilt für diesen Vorgang" c.pinnedProvisionApplies]

def NoticeContext.assignedToReview (c : NoticeContext) (r : Review) : Guard :=
  if c.transfer == r.transfer.ref && c.employment == r.employee.contract && c.asOf.noLaterThan r.transfer.asOf then
    c.affected informationSource
  else gap informationSource "Unterrichtung und Betriebsübergang sind sachlich und zeitlich demselben Arbeitsverhältnis zugeordnet"

structure Information where
  transfer : TransferRef
  employment : ServiceRef
  id : String
  communicatingEmployer : String
  recipient : String
  textFormFacts : Form.DeclarationFacts
  access : Option Access := none
  disclosesKnownOrPlannedTransferTime : Evidence := .unknown
  disclosesReasonForThisTransfer : Evidence := .unknown
  disclosesEmploymentLawConsequences : Evidence := .unknown
  disclosesFinancialConsequences : Evidence := .unknown
  disclosesSocialConsequences : Evidence := .unknown
  disclosesAllEnvisagedMeasures : Evidence := .unknown
  qualifiesUnderRelevantRulesForClockStart : Evidence := .unknown
  earliestRelevantNoticeForThisObjection : Evidence := .unknown
  receivedBeforeTransferAtCommonTime : Evidence := .unknown
  deriving Repr

def Information.identity (i : Information) (c : NoticeContext) (src : String) : Guard :=
  if i.transfer != c.transfer || i.employment != c.employment || i.id.isEmpty || i.recipient != c.employment.provider ||
      (i.communicatingEmployer != c.transfer.previous && i.communicatingEmployer != c.transfer.incoming) then
    gap src "Unterrichtung durch einen der beiden Arbeitgeber gegenüber genau diesem betroffenen Arbeitnehmer"
  else c.affected src

def Information.accessed (i : Information) (c : NoticeContext) (source : String) : Guard × Option Tick :=
  match c.asOf.tick? with
  | some now => Access.recorded i.access i.id i.recipient now source
  | none => (gap source "Prüfzeitpunkt ist im Modell für den Zugang darstellbar",none)

def Information.generalBasis (i : Information) (c : NoticeContext) (src : String) : Guard := .all [
  i.identity c src, (i.accessed c src).1, Form.textForm {declarations := .single i.textFormFacts}]

def Information.timing (i : Information) (c : NoticeContext) : Guard := .all [
  i.generalBasis c timingSource,
  premise timingSource "Der Zeitpunkt oder der geplante Zeitpunkt des konkreten Übergangs ist zutreffend mitgeteilt"
    i.disclosesKnownOrPlannedTransferTime]

def Information.reasons (i : Information) (c : NoticeContext) : Guard := .all [
  i.generalBasis c reasonsSource,premise reasonsSource "Der Grund gerade dieses Betriebsübergangs ist mitgeteilt" i.disclosesReasonForThisTransfer]

def Information.consequences (i : Information) (c : NoticeContext) : Guard := .all [
  i.generalBasis c effectsSource,
  premise effectsSource "Die einschlägigen rechtlichen Folgen sind mitgeteilt" i.disclosesEmploymentLawConsequences,
  premise effectsSource "Die einschlägigen wirtschaftlichen Folgen sind mitgeteilt" i.disclosesFinancialConsequences,
  premise effectsSource "Die einschlägigen sozialen Folgen sind mitgeteilt" i.disclosesSocialConsequences]

def Information.measures (i : Information) (c : NoticeContext) : Guard := .all [
  i.generalBasis c measuresSource,
  premise measuresSource "Die für die Arbeitnehmer in Aussicht genommenen Maßnahmen sind zutreffend und vollständig mitgeteilt"
    i.disclosesAllEnvisagedMeasures]

def Information.contentsComplete (i : Information) (c : NoticeContext) : Guard := .all [
  i.timing c,i.reasons c,i.consequences c,i.measures c]

def Information.completedBeforeTransfer (i : Information) (c : NoticeContext) (r : Review) : Guard := .all [
  c.assignedToReview r,i.contentsComplete c,
  {r.transfer with asOf := c.asOf}.qualified informationSource,
  match (i.accessed c informationSource).2,r.transfer.effective.when? with
  | some arrival,some occurrence =>
    match occurrence.tick? with
    | some transferTick =>
      if arrival == transferTick then premise informationSource "Unterrichtung ging bei gleicher Zeitmarke dem Übergang voraus"
          i.receivedBeforeTransferAtCommonTime
      else .check "Vollständige Unterrichtung ist vor dem Betriebsübergang zugegangen" (arrival < transferTick)
    | none => gap informationSource "Zeitpunkt des rechtlich maßgeblichen Übergangs ist darstellbar"
  | _,_ => gap informationSource "Zugang der Unterrichtung und tatsächlicher Übergang sind zeitlich zugeordnet"]

def Information.startsClock (i : Information) (c : NoticeContext) : Guard := .all [i.contentsComplete c,
  premise objectionSource "Gerade diese Unterrichtung erfüllt die Anforderungen an den Beginn der Widerspruchsfrist"
    i.qualifiesUnderRelevantRulesForClockStart,
  premise objectionSource "Ausgewertet wird die früheste rechtlich wirksame Unterrichtung für diesen Widerspruch"
    i.earliestRelevantNoticeForThisObjection]

structure ObjectionClock where
  transfer : TransferRef
  employment : ServiceRef
  noticeId : String
  calendarDayOfInformationReceipt : Deadlines.Date
  place : String
  placeLegallyRelevantForThisDeadline : Evidence := .unknown
  holidays : Deadlines.Holidays := []
  deriving Repr

def ObjectionClock.firstLateTick (o : ObjectionClock) (i : Information) (c : NoticeContext) : Option Tick := do
  if o.transfer != i.transfer || o.employment != i.employment || o.noticeId != i.id ||
      o.place.isEmpty || o.placeLegallyRelevantForThisDeadline != .yes || !(i.startsClock c).established then none else do
    let receipt ← (i.accessed c objectionSource).2
    let startOfDay ← (⟨o.calendarDayOfInformationReceipt,0⟩ : Moment).tick?
    let nextDay ← (⟨o.calendarDayOfInformationReceipt.addDays 1,0⟩ : Moment).tick?
    if receipt < startOfDay || nextDay ≤ receipt then none else do
      let expiry ← (Deadlines.evaluate .statute
        (.period o.calendarDayOfInformationReceipt .event (.months 1) (.declaration (some o.place))) o.holidays).firstAfter?
      (⟨expiry,0⟩ : Moment).tick?

structure Objection where
  transfer : TransferRef
  employment : ServiceRef
  id : String
  employee : String
  recipient : String
  form : Form.Facts
  access : Option Access := none
  legallyOpposesThisIndividualTransfer : Evidence := .unknown
  followsNoticeAtCommonTime : Evidence := .unknown
  deriving Repr

def Objection.subject (o : Objection) (c : NoticeContext) : Guard :=
  if o.transfer != c.transfer || o.employment != c.employment || o.id.isEmpty || o.employee != c.employment.provider then
    gap objectionSource "Widerspruch dieser Person zu genau diesem Übergang des Arbeitsverhältnisses"
  else .all [c.affected objectionSource,
    premise objectionSource "Die konkret bezeichnete Erklärung widerspricht dem Übergang dieses Arbeitsverhältnisses"
      o.legallyOpposesThisIndividualTransfer]

def Objection.directedToEither (o : Objection) (c : NoticeContext) : Guard := .all [o.subject c,
  .check "Widerspruch ist gegenüber bisherigem Arbeitgeber oder neuem Inhaber erklärt"
    (o.recipient == c.transfer.previous || o.recipient == c.transfer.incoming)]

def Objection.receipt (o : Objection) (c : NoticeContext) : Guard × Option Tick :=
  match c.asOf.tick? with
  | some now => Access.recorded o.access o.id o.recipient now objectionSource
  | none => (gap objectionSource "Prüfzeitpunkt ist im Modell für den Widerspruchszugang darstellbar",none)

def Objection.inMonthlyWindow (o : Objection) (c : NoticeContext) (i : Information) (calendar : ObjectionClock) : Guard :=
  let (access,arrived) := o.receipt c
  .all [o.directedToEither c, access,
    .check "Schriftformprüfung betrifft die einseitige Widerspruchserklärung" (!o.form.declarations.isContract),
    Form.writtenForm o.form, i.startsClock c,
    match calendar.firstLateTick i c, (i.accessed c objectionSource).2, arrived with
    | some cutoff,some notified,some objected => .all [
        (if notified == objected then
          premise objectionSource "Bei gleicher Zeitmarke ging die Unterrichtung vor dem Widerspruch zu" o.followsNoticeAtCommonTime
         else .check "Der Widerspruch wurde nach Zugang dieser Unterrichtung wirksam erklärt" (notified < objected)),
        .check s!"Widerspruch ist vor der ersten Zeitmarke nach Fristende {cutoff} zugegangen" (objected < cutoff)]
    | _,_,_ => gap objectionSource "Anwendbarer Fristbeginn, Monatsende und Zeitpunkt des Widerspruchszugangs"]

def withVerifiedObjection (r : Review) (c : NoticeContext) (i : Information) (calendar : ObjectionClock)
    (o : Objection) : Review :=
  if (c.assignedToReview r).established && (o.inMonthlyWindow c i calendar).established then
    let earlier := r.objection.preventsSuccession r.transfer r.employee
    let result := if earlier.established false || earlier.gaps.any (·.evidence == .disputed) then
      ObjectionReview.disputed
    else .documented ⟨r.transfer.ref,r.employee.contract,r.transfer.asOf,.yes⟩
    {r with objection := result}
  else r

end GermanLegalLean.BGB.EmploymentTransferNotice
