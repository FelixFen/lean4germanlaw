import GermanLegalLean.Statutes.BGB.GuardianshipExemptionsAndRemoval

namespace GermanLegalLean.BGB.GuardianshipReplacementAndClose

open GuardianshipAppointment
  (WardCase CaseAct GuardianshipNeed guardianshipRequired Candidate CandidateKind Appointment
   effectiveDefinitiveAppointment definitiveEffectTime volunteerCategory professionalCategory
   associationEmployeeCategory associationInterimCategory youthOfficeCategory)
open GuardianshipDutiesAndCare (WardOffice activeOffice MatterAct)
open GuardianshipExemptionsAndRemoval
  (RemovalOrder actualRemovalOrderEffective MandatoryRemovalFacts RequestedRemovalFacts
   employeeLeavesAssociation associationRequestsEmployeeRemoval)
open KinshipAndParentage (Event)

private def replacementId := "bgb.1805.1.1.court-promptly-appoints-new-guardian"
private def selectionId := "bgb.1805.1.2.corresponding-candidate-selection-and-appointment"
private def continuingId := "bgb.1805.2.1.association-guardian-can-continue-as-private-person"
private def terminatesId := "bgb.1806.1.ends-when-ground-for-guardianship-ceases"
private def closingId := "bgb.1807.1.corresponding-handover-accounting-and-business-continuation"
private def gratuitousId := "bgb.1808.1.1.guardianship-generally-gratuitous"
private def expensesId := "bgb.1808.2.1.voluntary-expense-reimbursement-or-allowance"
private def volunteerPayId := "bgb.1808.2.2.court-can-grant-proportionate-volunteer-remuneration"
private def volunteerConditionsId := "bgb.1808.2.3.corresponding-conditions-for-exceptional-remuneration"
private def professionalId := "bgb.1808.3.1.professional-guardianship-exception"
private def vbvgId := "bgb.1808.3.2.professional-guardian-or-association-claims-under-vbvg"

private def fact (source label : String) (value : Evidence) : Guard := .fact label value [source]
private def gap (source label : String) : Guard := fact source label .unknown
private def absent (source label : String) (value : Evidence) : Guard :=
  .deny (fact source label value)

private def sameCase (a b : WardCase) : Bool := a.ward == b.ward && a.docket == b.docket

private def distinctEarlier (before after : Option Tick) (source label : String) : Guard :=
  match before, after with
  | some a, some b => if a == b then gap source (label ++ ". Reihenfolge an derselben Zeitmarke ist offen.")
      else .check label (a < b)
  | _, _ => gap source (label ++ ". Beide Zeitpunkte sind festgestellt.")

private def branch (subject id : String) (sources : List String) (outcome : String) (guard : Guard)
    (eventAt : Option Tick := none) : Branch String :=
  ⟨"guardianship-close-" ++ id, sources, subject, outcome, guard, if guard.established then eventAt else none⟩

private def continuingNeedAt (c : WardCase) (time : Option Tick) (finding : Option GuardianshipNeed)
    (source : String) : Guard :=
  match time, finding with
  | some t, some need => .all [
    .check "Fortbestehender Bedarf ist für denselben Mündel und genau zum relevanten Zeitpunkt geprüft"
      (sameCase c need.case && t == need.case.asOf),
    guardianshipRequired need]
  | _, _ => gap source "Fortbestehender Bedarf ist dem maßgeblichen Zeitpunkt der Vormundschaft zugeordnet"

namespace Replacement

inductive VacancyCause where
  | removed (order : RemovalOrder)
  | died (death : MatterAct)
  | unknown | disputed
  deriving Repr

structure Facts where
  case : WardCase
  incident : String
  priorOffice : WardOffice
  endedBy : VacancyCause := .unknown
  heldImmediatelyBeforeIncident : Evidence := .unknown
  continuingNeed : GuardianshipNeed
  successor : Option Appointment := none
  appointmentPromptInCircumstances : Evidence := .unknown
  selectionRulesConsideredForSuccessor : Evidence := .unknown
  sameMarkSuccessionLegallyOrdered : Evidence := .unknown
  needWhenSuccessorTakesOffice : Option GuardianshipNeed := none
  deriving Repr

def Facts.vacancyTime (f : Facts) : Option Tick := match f.endedBy with
  | .removed order => order.effective.act.event.time
  | .died event => event.act.event.time
  | _ => none

def Facts.vacancy (f : Facts) : Guard :=
  let c := f.case
  let old := f.priorOffice
  let source := replacementId
  .all [.check "Bisherige Vormundschaft und Wechselverfahren sind für denselben Mündel bezeichnet"
      (!f.incident.isEmpty && sameCase old.case c),
    activeOffice old source,
    distinctEarlier (some old.case.asOf) f.vacancyTime source
      "Der historische Amtsbefund liegt vor dem Ende dieses Amtes",
    fact source "Dasselbe Amt bestand bis unmittelbar vor dem Eintritt des konkreten Endigungsereignisses"
      f.heldImmediatelyBeforeIncident,
    match f.endedBy with
    | .removed order => .all [
        .check "Entlassung gehört zu dieser Akte, demselben Vormund und zum Bewertungszeitpunkt"
          (sameCase order.context.office.case c && order.context.office.holder.id == old.holder.id &&
            order.context.office.holder.kind == old.holder.kind && order.context.id == f.incident &&
            order.reviewedAt == c.asOf),
        actualRemovalOrderEffective order]
    | .died death => death.by c old.holder.id f.incident source "Tod dieses bisherigen Vormunds ist belegt"
    | .unknown => gap source "Wirksame Entlassung oder Tod des bisherigen Vormunds ist belegt"
    | .disputed => fact source "Der Grund für die Beendigung dieses Amtes ist streitig" .disputed]

def Facts.mustReplace (f : Facts) : Guard := .all [f.vacancy,
  continuingNeedAt f.case f.vacancyTime (some f.continuingNeed) replacementId]

def Facts.appointed (f : Facts) : Guard :=
  .all [f.mustReplace, match f.successor with
  | some successor => .all [
    .check "Neue Bestellung betrifft dieselbe Vormundschaft und eine andere Person oder Stelle"
      (sameCase successor.case f.case && successor.candidate.id != f.priorOffice.holder.id),
    effectiveDefinitiveAppointment successor f.case.asOf,
    continuingNeedAt f.case (definitiveEffectTime successor) f.needWhenSuccessorTakesOffice replacementId,
    match f.vacancyTime, definitiveEffectTime successor with
    | some ended, some started =>
      if ended == started then fact replacementId
        "Wirksame Entlassung oder Tod und Nachbestellung sind bei gleicher Zeitmarke rechtlich als unmittelbare Nachfolge zugeordnet"
        f.sameMarkSuccessionLegallyOrdered
      else .check "Die neue Bestellung wurde nach dem Freiwerden des Amtes wirksam" (ended < started)
    | _, _ => gap replacementId "Zeitfolge des Freiwerdens und der wirksamen Nachbestellung ist geklärt"]
  | none => gap replacementId "Rechtlich wirksame neue Bestellung und ihr Datum sind belegt"]

def Facts.appointedPromptly (f : Facts) : Guard := .all [f.appointed,
  fact replacementId "Die neue Bestellung erfolgte unter den festgestellten Umständen unverzüglich"
    f.appointmentPromptInCircumstances]

def Facts.selectionReviewed (f : Facts) : Guard := .all [f.appointed,
  fact selectionId "Auswahl, gegebenenfalls Benennung, Bereitschaft und übrige Voraussetzungen der §§ 1778 bis 1785 sind für diesen neuen Vormund geprüft"
    f.selectionRulesConsideredForSuccessor]

def Facts.findings (f : Facts) : List (Branch String) :=
  let label := f.case.ward ++ ", " ++ f.incident
  let tookOfficeAt := f.successor.bind definitiveEffectTime
  [branch label "replacement-required" [replacementId] "Das Familiengericht hat bei fortbestehendem Bedarf unverzüglich einen neuen Vormund zu bestellen."
      f.mustReplace f.vacancyTime,
   branch label "new-guardian-took-office" [replacementId] "Die neue gerichtliche Bestellung des bezeichneten Vormunds wurde wirksam."
      f.appointed tookOfficeAt,
   branch label "replacement-promptly-appointed" [replacementId] "Die wirksame Neubestellung ist als unverzüglich eingeordnet."
      f.appointedPromptly tookOfficeAt,
   branch label "corresponding-selection-requirements-reviewed" [selectionId] "Für die konkrete Neubestellung wurden die §§ 1778 bis 1785 entsprechend geprüft."
      f.selectionReviewed tookOfficeAt]

structure PrivateContinuation where
  case : WardCase
  originallyAppointed : WardOffice
  incident : String
  employmentEnded : Option MandatoryRemovalFacts := none
  associationRequestedRemoval : Option RequestedRemovalFacts := none
  changeServesWardsWelfare : Evidence := .unknown
  ordersPrivateContinuation : MatterAct := {}
  previouslyDismissedEffectively : Evidence := .unknown
  needWhenContinuationTakesEffect : Option GuardianshipNeed := none
  deriving Repr

private def PrivateContinuation.sameOrigin (f : PrivateContinuation) (office : WardOffice) (id : String) : Guard :=
  .check "Entlassungsgrund gehört zu diesem Verfahren und genau demselben Vereinsvormund"
    (!f.incident.isEmpty && id == f.incident && sameCase f.case office.case &&
      sameCase office.case f.originallyAppointed.case && f.originallyAppointed.holder.id == office.holder.id)

def PrivateContinuation.ground (f : PrivateContinuation) : Guard := .any [
  match f.employmentEnded with
  | some evidence => .all [f.sameOrigin evidence.context.office evidence.context.id, employeeLeavesAssociation evidence]
  | none => gap continuingId "Ende des Arbeitsverhältnisses nach § 1804 Absatz 1 Nummer 3 ist geprüft",
  match f.associationRequestedRemoval with
  | some evidence => .all [f.sameOrigin evidence.context.office evidence.context.id, associationRequestsEmployeeRemoval evidence]
  | none => gap continuingId "Antrag des Vereins nach § 1804 Absatz 2 Nummer 2 ist geprüft"]

def PrivateContinuation.possible (f : PrivateContinuation) : Guard := .all [
  associationEmployeeCategory f.originallyAppointed.holder,
  f.ground, fact continuingId "Fortführung als Privatperson dient im genau bezeichneten Fall dem Wohl des Mündels"
    f.changeServesWardsWelfare]

def PrivateContinuation.ordered (f : PrivateContinuation) : Guard := .all [f.possible,
  f.ordersPrivateContinuation.by f.case f.originallyAppointed.holder.id f.incident continuingId
    "Gerichtliche Feststellung der künftigen Fortführung als Privatperson ist wirksam",
  continuingNeedAt f.case f.ordersPrivateContinuation.act.event.time f.needWhenContinuationTakesEffect continuingId,
  absent continuingId "Die Entlassung desselben Vereinsvormunds war bereits vor dieser Entscheidung wirksam"
    f.previouslyDismissedEffectively,
  .any [
    f.employmentEnded.elim (gap continuingId "Arbeitsplatzverlust im maßgeblichen Zeitpunkt ist geklärt") (fun e => .all [f.sameOrigin e.context.office e.context.id, employeeLeavesAssociation e,
      distinctEarlier e.endOfAssociationEmployment.act.event.time f.ordersPrivateContinuation.act.event.time continuingId
        "Ausscheiden aus dem Verein liegt vor der wirksamen Feststellung"]),
    f.associationRequestedRemoval.elim (gap continuingId "Entlassungsantrag im maßgeblichen Zeitpunkt ist geklärt") (fun e => .all [f.sameOrigin e.context.office e.context.id, associationRequestsEmployeeRemoval e,
      distinctEarlier e.associationRequest.act.event.time f.ordersPrivateContinuation.act.event.time continuingId
        "Entlassungsantrag des Vereins liegt vor der wirksamen Feststellung"])]]

def PrivateContinuation.findings (f : PrivateContinuation) : List (Branch String) :=
  [branch f.originallyAppointed.holder.id "private-continuation-permitted" [continuingId]
      "Das Gericht kann statt der Entlassung die Fortführung als Privatperson feststellen."
      f.possible,
   branch f.originallyAppointed.holder.id "private-continuation-ordered" [continuingId]
      "Für dieselbe Person ist die künftige private Führung der Vormundschaft gerichtlich wirksam festgestellt."
      f.ordered f.ordersPrivateContinuation.act.event.time]

end Replacement

namespace Ending

inductive Cause where
  | deathOfWard | majorityOrOtherLegalChange | unknown | disputed
  deriving BEq, Repr

structure Facts where
  case : WardCase
  priorNeed : GuardianshipNeed
  afterChange : GuardianshipNeed
  change : CaseAct
  endedBy : Cause := .unknown
  guardianshipPreviouslyInForce : Evidence := .unknown
  causeEstablishedForThisWard : Evidence := .unknown
  deriving Repr

def Facts.ends (f : Facts) : Guard :=
  let source := terminatesId
  .all [.check "Die früheren und späteren Feststellungen gehören zur selben Vormundschaft"
      (sameCase f.case f.priorNeed.case && sameCase f.case f.afterChange.case),
    guardianshipRequired f.priorNeed,
    fact source "Die Vormundschaft bestand vor dem geprüften Ereignis rechtlich"
      f.guardianshipPreviouslyInForce,
    f.change.by f.case source "Rechtlich maßgeblicher Wegfalltatbestand ist eingetreten" f.case.asOf,
    distinctEarlier (some f.priorNeed.case.asOf) f.change.event.time source
      "Früherer Vormundschaftsbedarf lag vor dem statusverändernden Ereignis",
    match f.change.event.time with
    | some t => .check "Der Wegfall der Voraussetzungen ist für genau diese Zeit geprüft" (t == f.afterChange.case.asOf)
    | none => gap source "Zeitbezug des späteren Vormundschaftsbedarfs ist geklärt",
    .deny (guardianshipRequired f.afterChange)]

def Facts.died (f : Facts) : Guard := .all [f.ends,
  fact closingId "Dieses endgültige Ende beruht auf dem Tod des Mündels"
    (match f.endedBy with
      | .deathOfWard => f.causeEstablishedForThisWard | .majorityOrOtherLegalChange => .no
      | .unknown => .unknown | .disputed => .disputed)]

def Facts.finding (f : Facts) : Branch String :=
  branch f.case.ward "guardianship-ended" [terminatesId]
    "Beim festgestellten Wegfall der Voraussetzungen nach § 1773 endet die Vormundschaft."
    f.ends f.change.event.time

end Ending

namespace WindingUp

inductive Route where
  | changesGuardian (vacancy : Replacement.Facts)
  | endsGuardianship (ending : Ending.Facts)
  | unknown | disputed
  deriving Repr

inductive Exemption where
  | statutory1801One | parents1801Three | judicial1801Two | none | unknown | disputed
  deriving BEq, Repr

structure Facts where
  case : WardCase
  former : WardOffice
  record : String
  route : Route := .unknown
  managedPropertyAndDocumentsInThisScope : Evidence := .unknown
  managedUntilEndOfThisOffice : Evidence := .unknown
  finalRecipient : String := ""
  receivesAsWardHeirOrOtherEntitledPerson : Evidence := .unknown
  demandForAccount : MatterAct := {}
  exemptionAtOfficeEnd : Exemption := .unknown
  activityAfterEnd : MatterAct := {}
  deriving Repr

def Facts.closedAt (f : Facts) : Option Tick := match f.route with
  | .changesGuardian r => r.successor.bind definitiveEffectTime
  | .endsGuardianship e => e.change.event.time
  | _ => none

private def Facts.formerOfficeEndedAt (f : Facts) : Option Tick := match f.route with
  | .changesGuardian r => r.vacancyTime
  | .endsGuardianship e => e.change.event.time
  | _ => none

private def Facts.belonging (f : Facts) : Guard := .all [
  .check "Abwicklungsakte, bisheriger Vormund und derselbe Mündel sind identifiziert"
    (!f.record.isEmpty && sameCase f.former.case f.case),
  activeOffice f.former closingId,
  distinctEarlier (some f.former.case.asOf) f.formerOfficeEndedAt closingId
    "Der frühere Verwaltungsbefund liegt vor dem Ende dieses Amtes",
  fact closingId "Der bisherige Vormund war bis zur Beendigung seines Amtes für diese Verwaltung zuständig"
    f.managedUntilEndOfThisOffice]

def Facts.endPath (f : Facts) : Guard := .all [f.belonging, match f.route with
  | .endsGuardianship e => .all [.check "Ende und Abwicklung liegen in derselben Akte zum selben Stichtag"
      (sameCase f.case e.case && f.case.asOf == e.case.asOf), e.ends]
  | .changesGuardian _ => .bottom
  | .unknown => gap closingId "Ende der Vormundschaft ist vom bloßen Wechsel des Vormunds abgegrenzt"
  | .disputed => fact closingId "Die Einordnung als Ende der Vormundschaft ist streitig" .disputed]

def Facts.changePath (f : Facts) : Guard := .all [f.belonging, match f.route with
  | .changesGuardian r => .all [.check "Neubestellung und Abwicklung betreffen dieselbe Akte und dieselbe bisherige Amtsperson"
      (sameCase r.case f.case && r.case.asOf == f.case.asOf && r.priorOffice.holder.id == f.former.holder.id),
      r.appointed]
  | .endsGuardianship _ => .bottom
  | .unknown => gap closingId "Wirksamer Wechsel zum neuen Vormund ist belegt"
  | .disputed => fact closingId "Wirksamer Wechsel zum neuen Vormund ist streitig" .disputed]

def Facts.handoverOnEnd (f : Facts) : Guard := .all [f.endPath,
  .check "Zur Herausgabe bestimmter Empfänger ist bezeichnet" !f.finalRecipient.isEmpty,
  fact closingId "Empfänger ist der frühere Mündel, dessen Erbe oder sonst Herausgabeberechtigter"
    f.receivesAsWardHeirOrOtherEntitledPerson,
  fact closingId "Das verwaltete Vermögen und die in diesem Umfang erlangten Unterlagen sind dem früheren Amt zugeordnet"
    f.managedPropertyAndDocumentsInThisScope]

def Facts.accountOnDemand (f : Facts) : Guard := .all [f.endPath,
  fact closingId "Dieser Empfänger ist hinsichtlich der bezeichneten Verwaltung rechenschaftsberechtigt"
    f.receivesAsWardHeirOrOtherEntitledPerson,
  f.demandForAccount.by f.case f.finalRecipient f.record closingId "Berechtigter verlangte Rechenschaft über diese Verwaltung",
  distinctEarlier f.closedAt f.demandForAccount.act.event.time closingId
    "Verlangen betrifft die Verwaltung des beendeten Amts"]

def Facts.handoverToSuccessor (f : Facts) : Guard := .all [f.changePath,
  fact closingId "Vermögen und erlangte Unterlagen des früheren Amts sind dem konkreten Verwaltungsumfang zugeordnet"
    f.managedPropertyAndDocumentsInThisScope]

def Facts.simplifiedAccount (f : Facts) : Guard :=
  fact closingId "Beim Ende des konkreten Amts wirkte die gesetzliche oder elterliche Befreiung aus § 1801 Absatz 1 oder 3"
    (match f.exemptionAtOfficeEnd with
     | .statutory1801One | .parents1801Three => .yes | .none | .judicial1801Two => .no
     | .unknown => .unknown | .disputed => .disputed)

def Facts.finalNoticeIncludesActions (f : Facts) : Guard := .all [f.endPath,
  f.activityAfterEnd.by f.case f.former.holder.id f.record closingId
    "Tätigkeit nach dem Ende ist zu genau dieser Vormundschaft nach § 1874 festgestellt",
  distinctEarlier f.closedAt f.activityAfterEnd.act.event.time closingId
    "Die Tätigkeit ist zeitlich nach dem Ende der Vormundschaft festgestellt"]

def Facts.findings (f : Facts) : List (Branch String) :=
  let label := f.case.ward ++ ", " ++ f.record
  [branch label "handover-on-end" [closingId] "Bei Ende sind das zugeordnete verwaltete Vermögen und die erlangten Unterlagen dem Berechtigten herauszugeben."
      f.handoverOnEnd f.closedAt,
   branch label "account-on-request" [closingId] "Über die frühere Verwaltung ist dem Berechtigten auf sein Verlangen Rechenschaft abzulegen."
      f.accountOnDemand f.demandForAccount.act.event.time,
   branch label "end-overview-to-court" [closingId]
      "Dem Gericht ist nach Ende der Vormundschaft eine Vermögensübersicht mit Versicherungen über Richtigkeit und Vollständigkeit einzureichen. Sie soll regelmäßige Einnahmen und Ausgaben enthalten."
      f.endPath f.closedAt,
   branch label "end-final-notice-to-court" [closingId]
      "Die Schlussmitteilung an das Gericht muss die Herausgabe des verwalteten Vermögens und der erlangten Unterlagen darstellen."
      f.endPath f.closedAt,
   branch label "end-final-notice-includes-later-affairs" [closingId]
      "Die Schlussmitteilung muss die nach Ende besorgten Angelegenheiten erfassen."
      f.finalNoticeIncludesActions f.activityAfterEnd.act.event.time,
   branch label "handover-to-successor" [closingId] "Bei einem Wechsel sind das verwaltete Vermögen und die erlangten Unterlagen dem neuen Vormund herauszugeben."
      f.handoverToSuccessor f.closedAt,
   branch label "change-account-to-court" [closingId]
      "Die Schlussrechnung seit der letzten eingereichten Rechnungslegung ist beim Familiengericht einzureichen."
      (.all [f.changePath, .deny f.simplifiedAccount]) f.closedAt,
   branch label "change-exempt-guardian-overview-suffices" [closingId]
      "Für den am Amtsende gesetzlich oder elterlich befreiten Vormund genügt die Vermögensübersicht anstelle der Schlussrechnung."
      (.all [f.changePath, f.simplifiedAccount]) f.closedAt,
   branch label "court-checks-and-sends-change-account" [closingId]
      "Das Gericht hat Schlussrechnung oder Vermögensübersicht sachlich und rechnerisch zu prüfen, erforderliche Ergänzungen herbeizuführen und dem neuen Vormund das Ergebnis mitzuteilen."
      f.changePath f.closedAt]

structure TransitionalAction where
  closure : Facts
  matter : String
  act : MatterAct := {}
  belongedToFormerScope : Evidence := .unknown
  guardianKnewEndAtAct : Evidence := .unknown
  guardianOughtToKnowEndAtAct : Evidence := .unknown
  thirdParty : String := ""
  wasExactCounterparty : Evidence := .unknown
  thirdPartyKnewEndAtAct : Evidence := .unknown
  thirdPartyOughtToKnowEndAtAct : Evidence := .unknown
  cannotBeDeferred : Evidence := .unknown
  heirCouldAlreadyAct : Evidence := .unknown
  deriving Repr

def TransitionalAction.actionScope (f : TransitionalAction) : Guard := .all [f.closure.endPath,
  f.act.by f.closure.case f.closure.former.holder.id f.matter closingId
    "Die einzelne Rechtshandlung gehört zu diesem früheren Amt",
  distinctEarlier f.closure.closedAt f.act.act.event.time closingId
    "Die Handlung fand nach dem Ende der Vormundschaft statt",
  fact closingId "Angelegenheit fiel in den überlassenen Aufgabenbereich des bisherigen Vormunds" f.belongedToFormerScope]

def TransitionalAction.mayContinue (f : TransitionalAction) : Guard := .all [f.actionScope,
  absent closingId "Bisheriger Vormund kannte das Ende bei der Handlung" f.guardianKnewEndAtAct,
  absent closingId "Bisheriger Vormund musste bei der Handlung das Ende kennen" f.guardianOughtToKnowEndAtAct]

def TransitionalAction.thirdMayRely (f : TransitionalAction) : Guard := .all [f.mayContinue,
  .check "Dritter ist bestimmt und vom früheren Vormund verschieden"
    (!f.thirdParty.isEmpty && f.thirdParty != f.closure.former.holder.id),
  fact closingId "Dritter war bei Vornahme Partei des konkreten Geschäfts" f.wasExactCounterparty,
  absent closingId "Der Dritte kannte bei Vornahme das Ende" f.thirdPartyKnewEndAtAct,
  absent closingId "Der Dritte musste bei Vornahme das Ende kennen" f.thirdPartyOughtToKnowEndAtAct]

def TransitionalAction.mustHandleUrgencyAfterDeath (f : TransitionalAction) : Guard := .all [f.actionScope,
  match f.closure.route with
  | .endsGuardianship e => e.died
  | .changesGuardian _ => .bottom
  | .unknown => gap closingId "Beendigung durch Tod gerade dieses Mündels ist geklärt"
  | .disputed => fact closingId "Tod als Beendigungsgrund ist streitig" .disputed,
  fact closingId "Die Angelegenheit duldet bei der konkreten Handlung keinen Aufschub" f.cannotBeDeferred,
  absent closingId "Die Erben konnten die Angelegenheit bereits besorgen" f.heirCouldAlreadyAct]

def TransitionalAction.findings (f : TransitionalAction) : List (Branch String) :=
  let t := f.act.act.event.time
  [branch f.matter "former-guardian-may-continue-without-knowledge" [closingId]
      "Die geprüfte Angelegenheit darf bis zur Kenntnis oder zum Kennenmüssen des Endes fortgeführt werden." f.mayContinue t,
   branch f.matter "third-party-can-rely-in-reviewed-transaction" [closingId]
      "Der konkret zugeordnete gutgläubige Dritte kann sich im ausgewiesenen Geschäftsfall auf diese Fortführungsbefugnis berufen." f.thirdMayRely t,
   branch f.matter "death-urgent-affair-must-be-handled-until-heir-can-act" [closingId]
      "Nach dem Tod muss der frühere Vormund diese unaufschiebbare Angelegenheit solange besorgen, bis der Erbe handeln kann."
      f.mustHandleUrgencyAfterDeath t]

end WindingUp

namespace Remuneration

inductive ExpenseKind where
  | advance | reimbursement | allowance | unknown | disputed
  deriving BEq, Repr

structure Expenses where
  officeAtService : WardOffice
  evaluatedAt : Tick
  claim : String
  kind : ExpenseKind := .unknown
  necessityOrAllowancePrerequisitesEstablished : Evidence := .unknown
  entitledUnderCorresponding1877Or1878 : Evidence := .unknown
  remunerationForSamePeriod : Evidence := .unknown
  impecuniousUnder1880 : Evidence := .unknown
  deriving Repr

def Expenses.scope (f : Expenses) : Guard := .all [activeOffice f.officeAtService expensesId,
  .check "Aufwendungsposition und der vor der Bewertung liegende Amtsbezug sind bestimmt"
    (!f.claim.isEmpty && f.officeAtService.case.asOf ≤ f.evaluatedAt),
  volunteerCategory f.officeAtService.holder]

def Expenses.entitled (f : Expenses) : Guard := .all [f.scope,
  match f.kind with
  | .advance | .reimbursement => .top
  | .allowance => absent expensesId "Für dieselbe Vormundschaft und denselben Zeitraum wird Vergütung bezogen" f.remunerationForSamePeriod
  | .unknown => gap expensesId "Vorschuss, Ersatz oder Aufwandspauschale sind der Forderung eindeutig zugeordnet"
  | .disputed => fact expensesId "Arten und Umfang der Aufwendungsforderung sind streitig" .disputed,
  fact expensesId "Erforderlichkeit der Aufwendung oder Voraussetzungen der Pauschale sind rechtlich festgestellt"
    f.necessityOrAllowancePrerequisitesEstablished,
  fact expensesId "Für genau die Forderung sind Anspruch, Umfang, gegebenenfalls Anrechnung und Geltendmachung nach § 1877 oder § 1878 geprüft"
    f.entitledUnderCorresponding1877Or1878]

def Expenses.owedBy (f : Expenses) (publicFunds : Bool) : Guard :=
  .all [f.entitled, if publicFunds then fact expensesId "Mündel gilt für diesen Anspruch nach § 1880 als mittellos" f.impecuniousUnder1880
    else absent expensesId "Mündel gilt für diesen Anspruch nach § 1880 als mittellos" f.impecuniousUnder1880]

def Expenses.findings (f : Expenses) : List (Branch String) :=
  [branch f.claim "voluntary-expense-method-available" [expensesId]
      (match f.kind with
       | .advance => "Für die erforderliche Aufwendung besteht der konkret geprüfte Vorschussanspruch."
       | .reimbursement => "Für die erforderliche Aufwendung besteht der konkret geprüfte Ersatzanspruch."
       | .allowance => "Für die unvergütete Vormundschaft besteht im geprüften Zeitraum der konkrete Anspruch auf Aufwandspauschale."
       | _ => "Art und Umfang der betreffenden Aufwendungsforderung sind zu prüfen.") f.entitled,
   branch f.claim "ward-owes-voluntary-expense-method" [expensesId]
      "Die geprüfte Forderung richtet sich bei verneinter Mittellosigkeit gegen den Mündel." (f.owedBy false),
   branch f.claim "public-funds-for-voluntary-expense-method" [expensesId]
      "Bei rechtlich festgestellter Mittellosigkeit kann die Forderung aus der Staatskasse verlangt werden." (f.owedBy true)]

structure VolunteerPay where
  officeAtService : WardOffice
  reviewAt : Tick
  claim : String
  scopeOrDifficultyJustifiesPay : Evidence := .unknown
  wardIsImpecunious : Evidence := .unknown
  courtActuallyAllowed : MatterAct := {}
  authorizedAmountAppropriate : Evidence := .unknown
  deriving Repr

def VolunteerPay.normalRule (f : VolunteerPay) : Guard := .all [activeOffice f.officeAtService gratuitousId,
  .check "Geprüfte Dienstzeit liegt bis zum Bewertungszeitpunkt" (f.officeAtService.case.asOf ≤ f.reviewAt),
  volunteerCategory f.officeAtService.holder]

def VolunteerPay.mayBeGranted (f : VolunteerPay) : Guard := .all [f.normalRule,
  fact volunteerConditionsId "Umfang oder Schwierigkeit der konkreten Angelegenheiten rechtfertigen Vergütung"
    f.scopeOrDifficultyJustifiesPay,
  absent volunteerConditionsId "Der bezeichnete Mündel ist mittellos" f.wardIsImpecunious]

def VolunteerPay.wasGranted (f : VolunteerPay) : Guard := .all [f.mayBeGranted,
  f.courtActuallyAllowed.by { f.officeAtService.case with asOf := f.reviewAt } f.officeAtService.holder.id f.claim volunteerPayId
    "Das Familiengericht hat die Vergütung für diese Angelegenheiten rechtlich wirksam bewilligt",
  fact volunteerPayId "Gerichtlich bewilligte Vergütung ist angemessen" f.authorizedAmountAppropriate]

def VolunteerPay.findings (f : VolunteerPay) : List (Branch String) :=
  [branch f.claim "voluntary-management-generally-without-pay" [gratuitousId]
      "Bei ehrenamtlicher Amtsführung gilt grundsätzlich Unentgeltlichkeit." f.normalRule,
   branch f.claim "voluntary-exceptional-pay-allowed" [volunteerPayId, volunteerConditionsId]
      "Das Familiengericht kann im rechtlich bestimmten Fall eine angemessene Vergütung bewilligen." f.mayBeGranted,
   branch f.claim "voluntary-exceptional-pay-actually-allowed" [volunteerPayId]
      "Für die bezeichnete Vormundschaft hat das Familiengericht eine angemessene Vergütung bewilligt."
      f.wasGranted f.courtActuallyAllowed.act.event.time]

inductive ProfessionalClaim where
  | remuneration | advance | reimbursement
  deriving BEq, Repr

structure ProfessionalEntry where
  officeAtService : WardOffice
  reviewAt : Tick
  claim : String
  claimant : String
  kind : ProfessionalClaim
  courtFoundProfessionalUnderVBVG : Evidence := .unknown
  pinnedVBVGAppliesToService : Evidence := .unknown
  claimAndConditionsLegallyCheckedUnderVBVG : Evidence := .unknown
  deriving Repr

def ProfessionalEntry.professionalOffice (f : ProfessionalEntry) : Guard := .all [
  activeOffice f.officeAtService professionalId,
  .check "Abrechnungsposition und früherer Dienstausschnitt sind bezeichnet"
    (!f.claim.isEmpty && f.officeAtService.case.asOf ≤ f.reviewAt),
  fact vbvgId "Für genau diese erbrachte Leistung gilt die gepinnte VBVG-Fassung" f.pinnedVBVGAppliesToService,
  match f.officeAtService.holder.kind with
  | .selfEmployed => .all [professionalCategory f.officeAtService.holder,
      fact vbvgId "Gericht hat die Berufsmäßigkeit bei diesem Vormund nach § 1 Absatz 1 VBVG festgestellt"
        f.courtFoundProfessionalUnderVBVG]
  | .associationEmployee => associationEmployeeCategory f.officeAtService.holder
  | .recognizedAssociation => associationInterimCategory f.officeAtService.holder
  | .youthOffice => youthOfficeCategory f.officeAtService.holder vbvgId
  | .volunteer | .other => .bottom
  | .unknown => gap professionalId "Berufsmäßige Amtsführung ist rechtlich eingeordnet"
  | .disputed => fact professionalId "Berufsmäßige Amtsführung ist streitig" .disputed]

def ProfessionalEntry.claimByCorrectPerson (f : ProfessionalEntry) : Guard :=
  let holder := f.officeAtService.holder
  let source := vbvgId
  .all [f.professionalOffice, .check "Anspruchsteller ist bezeichnet" !f.claimant.isEmpty,
    match holder.kind with
    | .associationEmployee => .check "Der Anspruch steht dem Verein zu, dem der bestellte Vereinsvormund angehört"
        (holder.associatedOrganization == f.claimant && holder.id != f.claimant)
    | .youthOffice => .check "Für das Jugendamt kommt im VBVG-Ausschnitt allein konkreter Ersatz in Betracht"
        (holder.id == f.claimant && f.kind == .reimbursement)
    | .selfEmployed | .recognizedAssociation => .check "Anspruch wird durch den bestellten Berufsvormund oder Verein erhoben"
        (holder.id == f.claimant)
    | .unknown => gap source "Für diesen beruflichen Vergütungszweig zuständiger Gläubiger"
    | .disputed => fact source "Anspruchsteller und Amtsträgerzuordnung sind streitig" .disputed
    | .volunteer | .other => .bottom,
    fact source "Konkreter Anspruch, Umfang, Geltendmachung und anwendbare VBVG-Voraussetzungen sind rechtlich festgestellt"
      f.claimAndConditionsLegallyCheckedUnderVBVG]

def ProfessionalEntry.findings (f : ProfessionalEntry) : List (Branch String) :=
  [branch f.claim "professional-office-assessed-under-vbvg" [professionalId, vbvgId]
      "Die konkrete Amtsführung ist im zeitlich zugeordneten Ausschnitt berufsmäßig." f.professionalOffice,
   branch f.claim "professional-claim-attributed-under-vbvg" [vbvgId]
      "Der geprüfte Vergütungs- oder Aufwendungsanspruch ist dem bezeichneten Anspruchsteller nach dem VBVG zugeordnet."
      f.claimByCorrectPerson]

end Remuneration

namespace Examples

private def ward : WardCase := ⟨"Fam Z-12", "Lea", 93⟩
private def caseAct (t : Tick) : CaseAct := ⟨ward.docket, ward.ward, Event.known t, .yes⟩
private def missingAct : CaseAct := ⟨ward.docket, ward.ward, { occurred := .no }, .no⟩
private def act (actor key : String) (t : Tick) : MatterAct := ⟨actor, key, caseAct t⟩
private def noAct (actor key : String) : MatterAct := ⟨actor, key, missingAct⟩

private def volunteer : Candidate := { id := "Nils", kind := .volunteer, naturalPerson := .yes, actingVoluntarily := .yes }
private def successor : Candidate := { volunteer with id := "Derya" }
private def employed : Candidate := {
  id := "Miguel", kind := .associationEmployee, naturalPerson := .yes, associatedOrganization := "Betreuungsverein J7",
  recognizedBySupraLocalYouthAuthority := .yes, isEmployeeOfThisOrganization := .yes,
  worksExclusivelyOrPartlyAsGuardian := .yes }
private def youth : Candidate := { id := "Jugendamt A", kind := .youthOffice, competentYouthOffice := .yes }

private def appointment (person : Candidate) (id : String) (issued effective : Tick) : Appointment := {
  case := ward, candidate := person, id, kind := .regular, pronounced := caseAct issued,
  legallyIssuedInThisFormAndScope := .yes, notificationMode := .announcementToGuardian,
  notice := caseAct effective, noticeConcernsThisDecision := .yes, noticeDecision := id, noticeRecipient := person.id }

private def officeAt (person : Candidate) (time : Tick) : WardOffice :=
  ⟨{ ward with asOf := time }, person, .judicial (appointment person "Bisherige Bestellung B20" 5 8), .yes⟩

private def needAt (t : Tick) : GuardianshipNeed := {
  case := { ward with asOf := t }, bornMinor := .yes, parentalCustodyExists := .no, priorToBirthAtReview := .no }

private def removalContext : GuardianshipExemptionsAndRemoval.RemovalContext :=
  ⟨officeAt volunteer 20, "Verfahren Z31", caseAct 8, .yes⟩
private def removal : RemovalOrder := {
  context := removalContext, reviewedAt := ward.asOf,
  pronounced := act volunteer.id removalContext.id 31,
  effective := act volunteer.id removalContext.id 35,
  legallyIssuedAndEffectiveForThisOffice := .yes, priorOfficeAtDecision := some (officeAt volunteer 31) }

private def newOffice : Replacement.Facts := {
  case := ward, incident := removalContext.id, priorOffice := officeAt volunteer 20,
  endedBy := .removed removal, heldImmediatelyBeforeIncident := .yes, continuingNeed := needAt 35,
  successor := some (appointment successor "Neubestellung N12" 39 46),
  appointmentPromptInCircumstances := .yes, selectionRulesConsideredForSuccessor := .yes,
  needWhenSuccessorTakesOffice := some (needAt 46) }

private def incumbentDied : Replacement.Facts :=
  { newOffice with endedBy := .died (act volunteer.id newOffice.incident 35) }
private def sameMarkReplacement : Replacement.Facts :=
  { newOffice with
    successor := some (appointment successor "Neubestellung N13" 34 35)
    needWhenSuccessorTakesOffice := some (needAt 35) }
private def employeeContext : GuardianshipExemptionsAndRemoval.RemovalContext :=
  ⟨officeAt employed 36, "Verfahren J88", caseAct 8, .yes⟩
private def employment : MandatoryRemovalFacts := {
  context := employeeContext, endOfAssociationEmployment := act employed.id employed.associatedOrganization 25 }
private def request : RequestedRemovalFacts := {
  context := employeeContext, associationRequest := act employed.associatedOrganization employeeContext.id 24 }
private def continued : Replacement.PrivateContinuation := {
  case := ward, originallyAppointed := officeAt employed 20, incident := employeeContext.id,
  employmentEnded := some employment, changeServesWardsWelfare := .yes,
  ordersPrivateContinuation := act employed.id employeeContext.id 41, previouslyDismissedEffectively := .no,
  needWhenContinuationTakesEffect := some (needAt 41) }

private def majorityEnd : Ending.Facts := {
  case := ward, priorNeed := needAt 40, afterChange := { needAt 54 with bornMinor := .no },
  change := caseAct 54, endedBy := .majorityOrOtherLegalChange,
  guardianshipPreviouslyInForce := .yes, causeEstablishedForThisWard := .yes }
private def childDied : Ending.Facts := { majorityEnd with endedBy := .deathOfWard }

private def closeEnd : WindingUp.Facts := {
  case := ward, former := officeAt volunteer 21, record := "Abwicklung W23", route := .endsGuardianship majorityEnd,
  managedPropertyAndDocumentsInThisScope := .yes, managedUntilEndOfThisOffice := .yes,
  finalRecipient := ward.ward, receivesAsWardHeirOrOtherEntitledPerson := .yes,
  demandForAccount := act ward.ward "Abwicklung W23" 80,
  activityAfterEnd := act volunteer.id "Abwicklung W23" 64 }

private def closeChange : WindingUp.Facts :=
  { closeEnd with route := .changesGuardian newOffice, exemptionAtOfficeEnd := .none }

private def transition : WindingUp.TransitionalAction := {
  closure := closeEnd, matter := "Vorübergehende Verwaltungsangelegenheit F9",
  act := act volunteer.id "Vorübergehende Verwaltungsangelegenheit F9" 64,
  belongedToFormerScope := .yes, guardianKnewEndAtAct := .no, guardianOughtToKnowEndAtAct := .no,
  thirdParty := "Caro", wasExactCounterparty := .yes, thirdPartyKnewEndAtAct := .no,
  thirdPartyOughtToKnowEndAtAct := .no }

private def urgentAfterDeath : WindingUp.TransitionalAction := {
  transition with
  closure := { closeEnd with route := .endsGuardianship childDied }
  cannotBeDeferred := .yes, heirCouldAlreadyAct := .no, guardianKnewEndAtAct := .yes }

private def expenses : Remuneration.Expenses := {
  officeAtService := officeAt volunteer 27, evaluatedAt := ward.asOf, claim := "Aufwendungsposition R9", kind := .reimbursement,
  necessityOrAllowancePrerequisitesEstablished := .yes, entitledUnderCorresponding1877Or1878 := .yes,
  remunerationForSamePeriod := .no, impecuniousUnder1880 := .no }

private def honoraryPay : Remuneration.VolunteerPay := {
  officeAtService := officeAt volunteer 27, reviewAt := ward.asOf, claim := "Aufwandsintensives Ehrenamt H3",
  scopeOrDifficultyJustifiesPay := .yes, wardIsImpecunious := .no,
  courtActuallyAllowed := act volunteer.id "Aufwandsintensives Ehrenamt H3" 41,
  authorizedAmountAppropriate := .yes }

private def associationPay : Remuneration.ProfessionalEntry := {
  officeAtService := officeAt employed 22, reviewAt := ward.asOf, claim := "Vereinsanspruch K4",
  claimant := employed.associatedOrganization, kind := .remuneration, pinnedVBVGAppliesToService := .yes,
  claimAndConditionsLegallyCheckedUnderVBVG := .yes }

private def publicPay : Remuneration.ProfessionalEntry := {
  associationPay with
  officeAtService := officeAt youth 22,
  claim := "Aufwendungsersatz des Jugendamts B5", claimant := youth.id, kind := .reimbursement }

private def individualProfessional : Candidate := {
  id := "Layla", kind := .selfEmployed, naturalPerson := .yes, selfEmployedProfessional := .yes }
private def individualPay : Remuneration.ProfessionalEntry := {
  associationPay with
  officeAtService := officeAt individualProfessional 22,
  claim := "Berufsvergütung Y83", claimant := individualProfessional.id, courtFoundProfessionalUnderVBVG := .yes }

private def yes (g : Guard) : Prop := g.established true = true
private def no (g : Guard) : Prop := g.established false = true
private def openBy (g : Guard) : Prop := g.established true = false ∧ g.established false = false
private instance (g : Guard) : Decidable (yes g) := inferInstanceAs (Decidable (g.established true = true))
private instance (g : Guard) : Decidable (no g) := inferInstanceAs (Decidable (g.established false = true))
private instance (g : Guard) : Decidable (openBy g) := inferInstanceAs (Decidable (g.established true = false ∧ g.established false = false))

theorem replacement_distinguishes_vacancy_duty_and_effective_appointment :
    yes newOffice.mustReplace ∧ yes newOffice.appointedPromptly ∧ yes newOffice.selectionReviewed ∧
    yes incumbentDied.mustReplace ∧
    openBy ({ newOffice with endedBy := .unknown } : Replacement.Facts).mustReplace ∧
    yes ({ newOffice with successor := none } : Replacement.Facts).mustReplace ∧
    openBy ({ newOffice with successor := none } : Replacement.Facts).appointed ∧
    no ({ newOffice with continuingNeed := { needAt 35 with bornMinor := .no } } : Replacement.Facts).mustReplace ∧
    no ({ newOffice with successor := some (appointment successor "Zu früh" 28 30) } : Replacement.Facts).appointed ∧
    no ({ newOffice with needWhenSuccessorTakesOffice := some { needAt 46 with bornMinor := .no } } : Replacement.Facts).appointed ∧
    openBy ({ newOffice with needWhenSuccessorTakesOffice := none } : Replacement.Facts).appointed ∧
    openBy sameMarkReplacement.appointed ∧
    yes ({ sameMarkReplacement with sameMarkSuccessionLegallyOrdered := .yes } : Replacement.Facts).appointed := by decide

theorem private_continuation_depends_on_statutory_ground_and_welfare_without_prior_dismissal :
    yes continued.possible ∧ yes continued.ordered ∧
    yes ({ continued with employmentEnded := none, associationRequestedRemoval := some request } :
      Replacement.PrivateContinuation).ordered ∧
    no ({ continued with changeServesWardsWelfare := .no } : Replacement.PrivateContinuation).ordered ∧
    no ({ continued with previouslyDismissedEffectively := .yes } : Replacement.PrivateContinuation).ordered ∧
    no ({ continued with needWhenContinuationTakesEffect := some { needAt 41 with bornMinor := .no } } : Replacement.PrivateContinuation).ordered ∧
    openBy ({ continued with changeServesWardsWelfare := .unknown } : Replacement.PrivateContinuation).ordered ∧
    openBy ({ continued with employmentEnded := none } : Replacement.PrivateContinuation).possible := by decide

theorem entire_guardianship_ends_only_on_proved_loss_of_the_ground :
    yes majorityEnd.ends ∧
    no ({ majorityEnd with afterChange := needAt 54 } : Ending.Facts).ends ∧
    openBy ({ majorityEnd with afterChange := { needAt 54 with bornMinor := .unknown } } : Ending.Facts).ends ∧
    no ({ majorityEnd with afterChange := { needAt 56 with bornMinor := .no } } : Ending.Facts).ends ∧
    yes childDied.died := by decide

theorem winding_up_distinguishes_successor_end_and_statutory_or_parental_exemption :
    yes closeEnd.handoverOnEnd ∧ yes closeEnd.accountOnDemand ∧
    no closeEnd.handoverToSuccessor ∧ yes closeEnd.finalNoticeIncludesActions ∧
    yes closeChange.handoverToSuccessor ∧ no closeChange.handoverOnEnd ∧
    yes (Guard.all [closeChange.changePath, .deny closeChange.simplifiedAccount]) ∧
    yes ({ closeChange with exemptionAtOfficeEnd := .statutory1801One } : WindingUp.Facts).simplifiedAccount ∧
    yes ({ closeChange with exemptionAtOfficeEnd := .parents1801Three } : WindingUp.Facts).simplifiedAccount ∧
    no ({ closeChange with exemptionAtOfficeEnd := .judicial1801Two } : WindingUp.Facts).simplifiedAccount ∧
    openBy ({ closeChange with exemptionAtOfficeEnd := .unknown } : WindingUp.Facts).simplifiedAccount := by decide

theorem later_actions_and_reliance_have_independent_knowledge_and_death_routes :
    yes transition.mayContinue ∧ yes transition.thirdMayRely ∧
    no ({ transition with thirdPartyOughtToKnowEndAtAct := .yes } : WindingUp.TransitionalAction).thirdMayRely ∧
    openBy ({ transition with guardianKnewEndAtAct := .unknown } : WindingUp.TransitionalAction).mayContinue ∧
    no urgentAfterDeath.mayContinue ∧ yes urgentAfterDeath.mustHandleUrgencyAfterDeath ∧
    no ({ urgentAfterDeath with heirCouldAlreadyAct := .yes } : WindingUp.TransitionalAction).mustHandleUrgencyAfterDeath := by decide

theorem expense_route_and_exceptional_voluntary_pay_remain_separate :
    yes (expenses.owedBy false) ∧ no (expenses.owedBy true) ∧
    yes (({ expenses with impecuniousUnder1880 := .yes } : Remuneration.Expenses).owedBy true) ∧
    openBy (({ expenses with impecuniousUnder1880 := .unknown } : Remuneration.Expenses).owedBy true) ∧
    yes ({ expenses with kind := .allowance } : Remuneration.Expenses).entitled ∧
    no ({ expenses with kind := .allowance, remunerationForSamePeriod := .yes } : Remuneration.Expenses).entitled ∧
    yes honoraryPay.normalRule ∧ yes honoraryPay.wasGranted ∧
    no ({ honoraryPay with wardIsImpecunious := .yes } : Remuneration.VolunteerPay).mayBeGranted ∧
    openBy ({ honoraryPay with scopeOrDifficultyJustifiesPay := .unknown } : Remuneration.VolunteerPay).mayBeGranted := by decide

theorem professional_claim_requires_applicable_vbvg_and_proper_claimant :
    yes associationPay.professionalOffice ∧ yes associationPay.claimByCorrectPerson ∧
    no ({ associationPay with claimant := employed.id } : Remuneration.ProfessionalEntry).claimByCorrectPerson ∧
    yes publicPay.claimByCorrectPerson ∧
    no ({ publicPay with kind := .advance } : Remuneration.ProfessionalEntry).claimByCorrectPerson ∧
    no ({ publicPay with kind := .remuneration } : Remuneration.ProfessionalEntry).claimByCorrectPerson ∧
    yes individualPay.claimByCorrectPerson ∧
    openBy ({ individualPay with pinnedVBVGAppliesToService := .unknown } : Remuneration.ProfessionalEntry).claimByCorrectPerson ∧
    no ({ individualPay with courtFoundProfessionalUnderVBVG := .no } : Remuneration.ProfessionalEntry).claimByCorrectPerson := by decide

private def demo (id description : String) (findings : List (Branch String)) : PackageCase :=
  ⟨"VORMUNDENDE-" ++ id, description, findings, some ward.asOf, [], []⟩

def cases : List PackageCase := [
  demo "REMOVAL-AND-REPLACEMENT" "Der bisherige Vormund ist t35 wirksam entlassen. Der Bedarf besteht weiter und Deryas rechtlich geprüfte Bestellung wird t46 wirksam."
    newOffice.findings,
  demo "DEATH-OF-FORMER-GUARDIAN" "Der bisherige Vormund verstirbt t35. Die Vormundschaft bleibt erforderlich."
    incumbentDied.findings,
  demo "NEW-APPOINTMENT-OPEN" "Die Entlassung t35 und fortbestehender Bedarf sind belegt. Ein neuer Bestellungsbeschluss ist noch nicht belegt."
    ({ newOffice with successor := none } : Replacement.Facts).findings,
  demo "NEED-HAS-ENDED" "Nach dem Entlassungsereignis greift die Vormundschaftsvoraussetzung im belegten Ausschnitt nicht mehr."
    ({ newOffice with continuingNeed := { needAt 35 with bornMinor := .no } } : Replacement.Facts).findings,
  demo "NEED-CEASED-BEFORE-NEW-OFFICE" "Beim Freiwerden des Amts t35 besteht Bedarf. Im Zeitpunkt der später vorgesehenen Neubestellung t46 ist der Mündel bereits volljährig."
    ({ newOffice with needWhenSuccessorTakesOffice := some { needAt 46 with bornMinor := .no } } : Replacement.Facts).findings,
  demo "SAME-MARK-OPEN" "Entlassung und Neubestellung tragen dieselbe Zeitmarke. Die rechtliche Koordinierung der Nachfolge ist offen."
    sameMarkReplacement.findings,
  demo "CONTINUATION-PRIVATE" "Miguel scheidet beim bestellungsbezogenen Verein aus. Das Familiengericht stellt zum Wohl des Mündels die künftige private Fortführung fest."
    continued.findings,
  demo "CONTINUATION-ASSOCIATION-REQUEST" "Der bestellungsbezogene Verein beantragt die Entlassung seines Vereinsvormunds. Der gerichtliche Befund zur privaten Fortführung ist belegt."
    ({ continued with employmentEnded := none, associationRequestedRemoval := some request } : Replacement.PrivateContinuation).findings,
  demo "CONTINUATION-AFTER-DISMISSAL" "Die Entlassung war bereits rechtswirksam. Es liegt ferner eine spätere Erklärung zur privaten Fortführung vor."
    ({ continued with previouslyDismissedEffectively := .yes } : Replacement.PrivateContinuation).findings,
  demo "CONTINUATION-WELFARE-OPEN" "Der Grund für die Entlassung ist belegt. Ob die private Fortführung dem Wohl des Mündels dient, bleibt offen."
    ({ continued with changeServesWardsWelfare := .unknown } : Replacement.PrivateContinuation).findings,
  demo "END-WITH-MAJORITY" "Der Wegfall des bis dahin bestehenden Vormundschaftsbedarfs ist beim Eintritt der Volljährigkeit belegt."
    [majorityEnd.finding],
  demo "GROUND-STILL-PRESENT" "Zum behaupteten Endigungszeitpunkt ist die Vormundschaft weiterhin erforderlich."
    [({ majorityEnd with afterChange := needAt 54 } : Ending.Facts).finding],
  demo "NEED-AT-EVENT-OPEN" "Der tatsächliche Fortbestand des maßgeblichen Bedarfs ist zum Zeitpunkt des behaupteten Endes ungeklärt."
    [({ majorityEnd with afterChange := { needAt 54 with bornMinor := .unknown } } : Ending.Facts).finding],
  demo "HANDOVER-ON-END" "Die Vormundschaft endet t54. Die Berechtigung der Empfängerin ist belegt, sie verlangt t80 Rechenschaft. Eine zugeordnete Tätigkeit nach dem Ende ist festgestellt."
    closeEnd.findings,
  demo "HANDOVER-ON-CHANGE" "Die neue Bestellung ist t46 wirksam. Beim Ende des früheren Amts ist eine Befreiung ausgeschlossen."
    closeChange.findings,
  demo "CHANGE-STATUTORY-EXEMPTION" "Beim Ende des früheren Amts wirkte die gesetzliche Befreiung aus § 1801 Absatz 1."
    ({ closeChange with exemptionAtOfficeEnd := .statutory1801One } : WindingUp.Facts).findings,
  demo "CHANGE-PARENTAL-EXEMPTION" "Beim Ende des früheren Amts wirkte die elterliche Befreiung aus § 1801 Absatz 3."
    ({ closeChange with exemptionAtOfficeEnd := .parents1801Three } : WindingUp.Facts).findings,
  demo "CHANGE-JUDICIAL-EXEMPTION" "Festgestellt ist allein eine gerichtliche Befreiung aus § 1801 Absatz 2."
    ({ closeChange with exemptionAtOfficeEnd := .judicial1801Two } : WindingUp.Facts).findings,
  demo "CONTINUATION-WITHOUT-KNOWLEDGE" "Bisheriger Vormund und Dritter kannten das Ende bei der bezeichneten Rechtshandlung weder noch mussten sie es kennen."
    transition.findings,
  demo "COUNTERPARTY-KNOWLEDGE" "Der Dritte musste das Ende bei der Rechtshandlung kennen. Der bisherige Vormund hatte weder Kenntnis noch Kennenmüssen."
    ({ transition with thirdPartyOughtToKnowEndAtAct := .yes } : WindingUp.TransitionalAction).findings,
  demo "URGENCY-AFTER-WARDS-DEATH" "Das Ende beruht auf dem Tod des Mündels. Die konkret übertragene Angelegenheit duldet keinen Aufschub. Der Erbe kann noch nicht handeln."
    urgentAfterDeath.findings,
  demo "EXPENSES-FROM-WARD" "Erforderliche Aufwendungen sind als ersatzfähig geprüft. Mittellosigkeit im rechtlich bestimmten Sinn liegt nicht vor."
    expenses.findings,
  demo "EXPENSES-FROM-PUBLIC-FUNDS" "Erforderliche Auslagen und Mittellosigkeit sind im geprüften Ausschnitt festgestellt."
    ({ expenses with impecuniousUnder1880 := .yes } : Remuneration.Expenses).findings,
  demo "ALLOWANCE-UNPAID" "Für den geprüften Zeitraum der ehrenamtlichen Vormundschaft liegt der Anspruch auf Aufwandspauschale vor."
    ({ expenses with kind := .allowance } : Remuneration.Expenses).findings,
  demo "ALLOWANCE-PAID-ELSEWHERE" "Für denselben Zeitraum wurde Vergütung bezogen. Geprüft wird die Aufwandspauschale."
    ({ expenses with kind := .allowance, remunerationForSamePeriod := .yes } : Remuneration.Expenses).findings,
  demo "VOLUNTARY-EXCEPTION-APPROVED" "Der Umfang der ehrenamtlichen Angelegenheiten rechtfertigt Vergütung, Mittellosigkeit ist verneint und die angemessene Vergütung gerichtlich bewilligt."
    honoraryPay.findings,
  demo "VOLUNTARY-EXCEPTION-WARDS-MEANS-OPEN" "Die Voraussetzungen einer ausnahmsweisen Vergütung sind bis auf die Mittellosigkeit eingeordnet."
    ({ honoraryPay with wardIsImpecunious := .unknown } : Remuneration.VolunteerPay).findings,
  demo "ASSOCIATION-CLAIM" "Der bestellungsbezogene Verein ist Anspruchsteller für die geprüfte Vergütung des Vereinsvormunds."
    associationPay.findings,
  demo "EMPLOYEE-NOT-CLAIMANT" "Der bestellte Vereinsvormund macht eine Vergütung in eigenem Namen geltend."
    ({ associationPay with claimant := employed.id } : Remuneration.ProfessionalEntry).findings,
  demo "YOUTH-OFFICE-EXPENSES" "Das Jugendamt verlangt Ersatz konkret zugeordneter Aufwendungen unter den geprüften VBVG-Voraussetzungen."
    publicPay.findings,
  demo "YOUTH-OFFICE-PAY" "Das Jugendamt verlangt Vergütung für die bezeichnete Amtsführung."
    ({ publicPay with kind := .remuneration } : Remuneration.ProfessionalEntry).findings,
  demo "PROFESSIONAL-INDIVIDUAL-CLAIM" "Die Berufsmäßigkeit wurde gerichtlich festgestellt. Die vorgesehene VBVG-Fassung und der konkrete Anspruch sind geprüft."
    individualPay.findings,
  demo "PROFESSIONAL-TRANSITION-OPEN" "Das Datum der anspruchsbegründenden Leistung ist für die Übergangsvorschrift des VBVG noch nicht eingeordnet."
    ({ individualPay with pinnedVBVGAppliesToService := .unknown } : Remuneration.ProfessionalEntry).findings]

end Examples

def package : Package := {
  id := "guardianship-replacement-and-close"
  title := "Nachbestellung, Ende, Abwicklung und Vergütung der Vormundschaft nach §§ 1805–1808 BGB"
  cases := Examples.cases
}

end GermanLegalLean.BGB.GuardianshipReplacementAndClose
