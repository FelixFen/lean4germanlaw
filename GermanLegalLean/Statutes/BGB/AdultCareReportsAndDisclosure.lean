import GermanLegalLean.Statutes.BGB.AdultCareJudicialOversight
import GermanLegalLean.Statutes.BGB.AdultCareAssetInventory

namespace GermanLegalLean.BGB.AdultCareReportsAndDisclosure

open AdultCareAppointment
open AdultCareApprovalProcedure (CaseFile before)
open AdultCareDepositBlocking (verifiedEvent verifiedAt)
open AdultCareJudicialOversight (OfficeKey HolderReview HolderKind)
open AdultCareAssetInventory (InventoryDuty InitialFiling)
open AdultCareTransactionApprovals (report fact gap)
open KinshipAndParentage (Event)

abbrev initialId := "bgb.1863.1.1.prepare-initial-report-at-takeover"
abbrev initialContentsId := "bgb.1863.1.2.required-contents-of-initial-report"
abbrev initialPersonalId := "bgb.1863.1.2.1.personal-situation"
abbrev initialObjectivesId := "bgb.1863.1.2.2.objectives-and-actual-and-planned-measures"
abbrev initialWishesId := "bgb.1863.1.2.3.wishes-about-the-care"
abbrev attachId := "bgb.1863.1.3.attach-required-initial-asset-inventory"
abbrev threeMonthsId := "bgb.1863.1.4.send-initial-report-within-three-months-as-a-rule"
abbrev discussInitialId := "bgb.1863.1.5.court-may-discuss-initial-report-personally"
abbrev closeVolunteerId := "bgb.1863.2.1.exception-for-connected-volunteer"
abbrev openingDiscussionId := "bgb.1863.2.2.initial-meeting-with-resident-if-wanted-or-suitable"
abbrev volunteerParticipationId := "bgb.1863.2.3.volunteer-should-participate-in-initial-meeting"
abbrev inventoryUnaffectedId := "bgb.1863.2.4.inventory-duty-unaffected"
abbrev annualId := "bgb.1863.3.1.annual-report-on-personal-circumstances"
abbrev discussAnnualId := "bgb.1863.3.2.discuss-annual-report-with-resident"
abbrev discussExceptionId := "bgb.1863.3.2.health-or-obvious-inability-exception"
abbrev annualContentsId := "bgb.1863.3.3.required-contents-of-annual-report"
abbrev contactId := "bgb.1863.3.3.1.personal-contacts-and-impression"
abbrev goalsId := "bgb.1863.3.3.2.objectives-and-measures-including-against-residents-will"
abbrev needId := "bgb.1863.3.3.3.reasons-and-extent-of-continuing-care-or-reservation"
abbrev voluntaryFutureId := "bgb.1863.3.3.4.professional-care-future-volunteer-assessment"
abbrev perspectiveId := "bgb.1863.3.3.5.residents-view-of-required-matters"
abbrev finalId := "bgb.1863.4.1.former-caretaker-reports-changes-on-succession"
abbrev finalContentsId := "bgb.1863.4.2.final-report-on-contacts-measures-perspective-and-handover"
abbrev sendFinalId := "bgb.1863.4.3.send-final-report-to-court"
abbrev answerId := "bgb.1864.1.1.provide-information-on-demand-of-the-court"
abbrev changeId := "bgb.1864.2.1.report-material-changes-without-delay"
abbrev otherChangeId := "bgb.1864.2.2.report-specified-further-circumstances-without-delay"
abbrev revokeId := "bgb.1864.2.2.1.possibility-of-ending-care-or-reservation"
abbrev restrictId := "bgb.1864.2.2.2.possibility-of-narrowing-the-assigned-scope"
abbrev broadenId := "bgb.1864.2.2.3.need-to-expand-the-assigned-scope"
abbrev addId := "bgb.1864.2.2.4.need-for-another-caretaker"
abbrev reservationId := "bgb.1864.2.2.5.need-for-reservation-of-consent"
abbrev changeVolunteerId := "bgb.1864.2.2.6.future-volunteer-care-in-currently-professional-care"

private def officeAt (office : Scope.Facts) (atDate : Tick) : Scope.Facts :=
  { office with order := { office.order with context := { office.order.context with asOf := atDate } } }

structure ReportRef where
  office : OfficeKey
  id : String
  assignedScope : String
  exactScope : Evidence := .unknown
  deriving Repr

def ReportRef.matchesOffice (r : ReportRef) (office : Scope.Facts) (src : String) : Guard :=
  if r.office != OfficeKey.of office || r.id.isEmpty || r.assignedScope.isEmpty then
    gap src "Bericht und der tatsächlich beurteilte Aufgabenkreis sind der konkret bezeichneten Bestellung zugeordnet"
  else fact src "Bericht erstreckt sich auf genau den Aufgabenkreis des bezeichneten Betreuers" r.exactScope

def ReportRef.preparedBy (r : ReportRef) (e : CaseEvent) (assessment : CaseRef) (start : Option Tick)
    (src : String) (includeBoundary : Bool := false) : Guard := .all [
  (verifiedEvent e).forSubject assessment r.office.holder r.id src "Der genau bezeichnete Bericht ist erstellt" assessment.asOf,
  before src "Der Bericht ist innerhalb des ab dem Anknüpfungszeitpunkt erfassten Zeitraums erstellt"
    start (verifiedAt e) includeBoundary]

inductive TransmissionKind where
  | dispatched | receivedByCourt
  deriving Repr, BEq

structure ReportSubmission where
  record : CaseEvent
  includesThisReport : Evidence := .unknown
  kind : TransmissionKind
  deriving Repr

def ReportSubmission.proved (f : ReportSubmission) (r : ReportRef) (c : CaseRef) (prepared : CaseEvent)
    (expected : TransmissionKind) (src : String) : Guard := .all [
  if f.kind == expected then .top else gap src "Der Beleg muss zur hier geprüften Übersendung oder zum hier geprüften Gerichtseingang gehören",
  (verifiedEvent f.record).forSubject c r.office.holder r.id src "Die Übersendung oder Berichterstattung für dasselbe Dokument ist belegt" c.asOf,
  f.record.forRecipient r.office.court src,
  before src "Erstellung und Übermittlung betreffen diesen Bericht in der belegten Reihenfolge" (verifiedAt prepared) (verifiedAt f.record) false,
  fact src "Die Übermittlung betrifft den vollständigen bezeichneten Bericht" f.includesThisReport]

structure InitialContents where
  personalSituation : Evidence := .unknown
  goals : Evidence := .unknown
  stepsTaken : Evidence := .unknown
  stepsPlanned : Evidence := .unknown
  supportingRecoveryOfAbility : Evidence := .unknown
  wishesForTheCare : Evidence := .unknown
  deriving Repr

def InitialContents.personal (c : InitialContents) : Guard := fact initialPersonalId
  "Persönliche Situation der betreuten Person bei der Übernahme ist im Anfangsbericht erfasst" c.personalSituation

def InitialContents.objectives (c : InitialContents) : Guard := .all [
  fact initialObjectivesId "Die Ziele der Betreuung sind dargestellt" c.goals,
  fact initialObjectivesId "Bereits durchgeführte Maßnahmen sind dargestellt" c.stepsTaken,
  fact initialObjectivesId "Beabsichtigte Maßnahmen sind dargestellt" c.stepsPlanned,
  fact initialObjectivesId "Förderung der Fähigkeit zur Besorgung eigener Angelegenheiten ist einbezogen, soweit einschlägig" c.supportingRecoveryOfAbility]

def InitialContents.wishes (c : InitialContents) : Guard := fact initialWishesId
  "Die Wünsche der betreuten Person bezüglich ihrer Betreuung sind im geprüften Umfang dargestellt" c.wishesForTheCare

def InitialContents.complete (c : InitialContents) : Guard := .all [c.personal,c.objectives,c.wishes]

structure PreexistingBond where
  holder : OfficeKey
  familialAtAppointment : Evidence := .unknown
  closePersonalAtAppointment : Evidence := .unknown
  deriving Repr

def PreexistingBond.applies (r : PreexistingBond) (office : Scope.Facts) : Guard :=
  if r.holder != OfficeKey.of office then gap closeVolunteerId "Die Beziehung besteht genau zwischen den Personen der Bestellung"
  else .any [fact closeVolunteerId "Bei der Bestellung bestand eine familiäre Beziehung zwischen Betreuer und Betreutem" r.familialAtAppointment,
    fact closeVolunteerId "Bei der Bestellung bestand eine persönliche Bindung zwischen Betreuer und Betreutem" r.closePersonalAtAppointment]

inductive InitialInventory where
  | examined (duty : InventoryDuty)
  | notRequired (reviewedScopeDoesNotRequireInventory : Evidence)
  | unknown | disputed
  deriving Repr

def InitialInventory.obligation (f : InitialInventory) (office : Scope.Facts) : Guard :=
  match f with
  | .examined inventory =>
    if OfficeKey.of inventory.appointedAt.office != OfficeKey.of office ||
      inventory.reference.case.asOf != office.order.context.asOf then
      gap attachId "Pflicht zum Vermögensverzeichnis betrifft dieselbe Bestellung und denselben Bewertungszeitpunkt"
    else inventory.owed
  | .notRequired .yes => fact attachId "Die Bestellung löst die Pflicht zur Erstellung des Vermögensverzeichnisses aus" .no
  | .notRequired .disputed | .disputed => fact attachId "Die Pflicht zur Erstellung eines Vermögensverzeichnisses ist streitig" .disputed
  | _ => gap attachId "Die Pflicht zur Erstellung eines Vermögensverzeichnisses ist nach § 1835 geprüft"

structure AssetAttachment where
  report : String
  inventory : InitialFiling
  sentWithReport : Evidence := .unknown
  deriving Repr

def AssetAttachment.proved (f : AssetAttachment) (d : InventoryDuty) (r : ReportRef) (submission : ReportSubmission) : Guard :=
  if f.report != r.id || f.inventory.duty.reference != d.reference || f.inventory.court != r.office.court ||
    OfficeKey.of f.inventory.duty.appointedAt.office != r.office then
    gap attachId "Die Beifügung betrifft die für diese Bestellung erstellte Vermögensaufstellung und den konkreten Anfangsbericht"
  else .all [f.inventory.preparedAtCorrectDate,
    before attachId "Bei der Übersendung des Anfangsberichts war das beigefügte Vermögensverzeichnis erstellt"
      (verifiedAt f.inventory.prepared) (verifiedAt submission.record) false,
    fact attachId "Das zugeordnete Vermögensverzeichnis war genau diesem Bericht beigefügt" f.sentWithReport]

structure InitialWindow where
  office : OfficeKey
  appointmentEffective : Option Tick
  firstOutsideThreeMonths : Option Tick
  legallyCalculated : Evidence := .unknown
  deriving Repr

def InitialWindow.met (f : InitialWindow) (o : Scope.Facts) (sent : CaseEvent) : Guard :=
  if f.office != OfficeKey.of o || f.appointmentEffective != o.effectTime || f.appointmentEffective.isNone then
    gap threeMonthsId "Dreimonatsgrenze ist nach der konkreten wirksamen Bestellung bestimmt"
  else .all [fact threeMonthsId "Die Dreimonatsgrenze ist im Fall rechtlich berechnet" f.legallyCalculated,
    match f.appointmentEffective, f.firstOutsideThreeMonths, verifiedAt sent with
    | some start, some stop, some atDate => .check "Die Übersendung erfolgte in der belegten Dreimonatsfrist" (start ≤ atDate && atDate < stop)
    | _, _, _ => gap threeMonthsId "Dreimonatsgrenze und Zeitpunkt der Übersendung stehen fest"]

structure OpeningConversation where
  happened : CaseEvent
  personallyDiscussed : Evidence := .unknown
  triedToEstablishInitialFacts : Evidence := .unknown
  caretaker : String := ""
  caretakerParticipated : Evidence := .unknown
  deriving Repr

structure InitialReview where
  office : Scope.Facts
  role : HolderReview
  ref : ReportRef
  takeover : CaseFile CaseEvent := .unknown
  bond : Option PreexistingBond := none
  prepared : CaseFile CaseEvent := .unknown
  contents : InitialContents := {}
  inventory : InitialInventory := .unknown
  attached : CaseFile AssetAttachment := .unknown
  submission : CaseFile ReportSubmission := .unknown
  window : Option InitialWindow := none
  residentRequestsOpeningConversation : Evidence := .unknown
  otherwiseSuitableForOpeningConversation : Evidence := .unknown
  conversation : CaseFile OpeningConversation := .unknown
  volunteerDepartureJustified : Evidence := .unknown
  lateReportExceptionJustified : Evidence := .unknown
  deriving Repr

def InitialReview.tookOver (r : InitialReview) : Guard := .all [r.office.active initialId,r.ref.matchesOffice r.office initialId,
  r.takeover.check initialId "Diese Betreuung wurde im bezeichneten Umfang übernommen" fun start => .all [
    (verifiedEvent start).forSubject r.office.order.context r.office.order.holder r.office.order.reference initialId
      "Übernahme dieses Aufgabenkreises durch den bestellten Betreuer ist belegt" r.office.order.context.asOf,
    before initialId "Die Übernahme kann beim oder nach dem Wirksamwerden der Bestellung stattfinden" r.office.effectTime (verifiedAt start) false]]

def InitialReview.connectedVolunteer (r : InitialReview) : Guard := .all [r.tookOver,
  (match r.takeover.data?.bind verifiedAt with
   | some t => r.role.isKind (officeAt r.office t) .volunteer closeVolunteerId
   | none => gap closeVolunteerId "Ehrenamtliche Führung bei der tatsächlichen Übernahme ist bestimmt"),
  r.bond.map (·.applies r.office) |>.getD (gap closeVolunteerId "Familiäre Beziehung oder persönliche Bindung bei Bestellung sind geprüft")]

def InitialReview.reportRequired (r : InitialReview) : Guard := .all [r.tookOver,.deny r.connectedVolunteer]

def InitialReview.written (r : InitialReview) : Guard := .all [r.reportRequired,
  r.prepared.check initialId "Der Anfangsbericht für genau diesen Aufgabenkreis ist tatsächlich erstellt" fun f =>
    r.ref.preparedBy f r.office.order.context (r.takeover.data?.bind verifiedAt) initialId]

def InitialReview.included (r : InitialReview) (item : InitialContents → Guard) : Guard := .all [r.written,item r.contents]

def InitialReview.attachmentOwed (r : InitialReview) : Guard := .all [r.reportRequired,r.inventory.obligation r.office]

def InitialReview.inventoryStillOwed (r : InitialReview) : Guard := .all [r.connectedVolunteer,r.inventory.obligation r.office]

def InitialReview.sent (r : InitialReview) : Guard := .all [r.written,
  r.submission.check threeMonthsId "Der Anfangsbericht ist an das zuständige Gericht übersandt" fun sent =>
    match r.prepared.data? with
    | some prepared => sent.proved r.ref r.office.order.context prepared .dispatched threeMonthsId
    | none => gap threeMonthsId "Übersendung betrifft den nachgewiesenen Anfangsbericht"]

def InitialReview.attachmentProved (r : InitialReview) : Guard := .all [r.attachmentOwed,r.sent,
  r.attached.check attachId "Das nach § 1835 erforderliche Verzeichnis wurde beigefügt" fun attachment =>
    match r.inventory,r.submission.data? with
    | .examined inventory, some sent => attachment.proved inventory r.ref sent
    | _, _ => gap attachId "Das geschuldete Vermögensverzeichnis und die Übersendung sind belegt"]

def InitialReview.sollSend (r : InitialReview) : Guard := .all [r.reportRequired,
  .deny (fact threeMonthsId "Ein Grund für eine gesetzlich zulässige spätere Übersendung ist für den Fall rechtlich festgestellt"
    r.lateReportExceptionJustified)]

def InitialReview.sentWithinThreeMonths (r : InitialReview) : Guard := .all [r.sent,
  r.submission.check threeMonthsId "Übersendung innerhalb der Dreimonatsfrist ist dokumentiert" fun filing =>
    r.window.map (·.met r.office filing.record) |>.getD (gap threeMonthsId "Rechtliche Dreimonatsgrenze ist vorgegeben")]

def InitialReview.mayDiscussWrittenReport (r : InitialReview) : Guard := r.written

def InitialReview.openingConversationOwed (r : InitialReview) : Guard := .all [r.connectedVolunteer,
  .any [fact openingDiscussionId "Die betreute Person wünscht ein Anfangsgespräch in dieser Betreuung" r.residentRequestsOpeningConversation,
    fact openingDiscussionId "Die Beurteilung ergibt sonst einen für dieses Anfangsgespräch geeigneten Fall" r.otherwiseSuitableForOpeningConversation]]

def InitialReview.conversationWithResident (r : InitialReview) (src : String) (form : OpeningConversation → Guard) : Guard :=
  r.conversation.check src "Das konkret bezeichnete Gespräch mit der betreuten Person ist erfolgt" fun meeting => .all [
    (verifiedEvent meeting.happened).forSubject r.office.order.context r.office.order.court r.ref.id src
      "Betreuungsgericht führt das Gespräch über die bezeichnete Betreuung" r.office.order.context.asOf,
    meeting.happened.forRecipient r.office.order.context.person src,
    before src "Das Gespräch liegt beim oder nach Beginn der Betreuung" (r.takeover.data?.bind verifiedAt) (verifiedAt meeting.happened) false,
    form meeting]

def OpeningConversation.withCaretaker (r : OpeningConversation) (office : Scope.Facts) (src : String) : Guard :=
  if r.caretaker != office.order.holder then gap src "Die Teilnahme des konkret bestellten Betreuers ist zugeordnet"
  else fact src "Der konkret bestellte Betreuer nahm an genau diesem Gespräch teil" r.caretakerParticipated

def InitialReview.writtenReportDiscussed (r : InitialReview) : Guard := .all [r.mayDiscussWrittenReport,
  r.conversationWithResident discussInitialId (fun m => .all [m.withCaretaker r.office discussInitialId,
    before discussInitialId "Der genau erörterte Anfangsbericht war vor dem Gespräch erstellt"
      (r.prepared.data?.bind verifiedAt) (verifiedAt m.happened) false,
    fact discussInitialId "Gericht hat den Anfangsbericht persönlich mit Betreutem und Betreuer erörtert" m.personallyDiscussed])]

def InitialReview.openingConversationHeld (r : InitialReview) : Guard := .all [r.openingConversationOwed,
  r.conversationWithResident openingDiscussionId (fun m => fact openingDiscussionId
    "Gespräch versucht persönliche Ausgangslage, Betreuungsschritte und Wünsche zu ermitteln" m.triedToEstablishInitialFacts)]

def InitialReview.volunteerShouldAttend (r : InitialReview) : Guard := .all [r.openingConversationOwed,
  .deny (fact volunteerParticipationId "Ein begründeter Ausnahmefall rechtfertigt die Nichtteilnahme des Ehrenamtlichen" r.volunteerDepartureJustified)]

def InitialReview.volunteerAttended (r : InitialReview) : Guard := .all [r.openingConversationHeld,
  r.conversation.check volunteerParticipationId "Teilnahme des Ehrenamtlichen ist festgestellt" (·.withCaretaker r.office volunteerParticipationId)]

structure ProfessionalStatus where
  office : OfficeKey
  asOf : Tick
  conductedProfessionally : Evidence := .unknown
  deriving Repr

def ProfessionalStatus.applies (r : ProfessionalStatus) (office : Scope.Facts) (src : String) : Guard :=
  if r.office != OfficeKey.of office || r.asOf != office.order.context.asOf then
    gap src "Berufliche Führung ist für dieselbe Bestellung und denselben Zeitpunkt rechtlich eingeordnet"
  else fact src "Die bezeichnete Betreuung wird beruflich geführt" r.conductedProfessionally

structure ContactsContents where
  kinds : Evidence := .unknown
  extent : Evidence := .unknown
  reasons : Evidence := .unknown
  personalImpression : Evidence := .unknown
  deriving Repr

def ContactsContents.accounted (f : ContactsContents) (src : String) : Guard := .all [
  fact src "Arten des persönlichen Kontakts sind für den Berichtszeitraum dargestellt" f.kinds,
  fact src "Umfang des persönlichen Kontakts ist dargestellt" f.extent,
  fact src "Anlässe des konkreten Kontakts sind dargestellt" f.reasons,
  fact src "Der persönliche Eindruck des Betreuers von der betreuten Person ist dargestellt" f.personalImpression]

structure MeasuresContents where
  previousGoalsImplementation : Evidence := .unknown
  measuresTaken : Evidence := .unknown
  measuresPlanned : Evidence := .unknown
  measuresAgainstWillCovered : Evidence := .unknown
  deriving Repr

def MeasuresContents.accounted (f : MeasuresContents) (src : String) : Guard := .all [
  fact src "Der Stand der Umsetzung der bisherigen Betreuungsziele wird dargestellt" f.previousGoalsImplementation,
  fact src "Die bereits durchgeführten Maßnahmen und die Vorhaben werden dargestellt" f.measuresTaken,
  fact src "Die beabsichtigten Maßnahmen werden dargestellt" f.measuresPlanned,
  fact src "Maßnahmen gegen den Willen sind im Bericht erfasst oder ausdrücklich ausgeschlossen" f.measuresAgainstWillCovered]

inductive PerspectiveContents where
  | reported (contacts goals need futureVolunteer : Evidence)
  | noDirectView (notAscertainableDespitePossibilities reasonsExplained : Evidence)
  | unknown | disputed
  deriving Repr

def PerspectiveContents.accounted (f : PerspectiveContents) (coverage : Guard) (annual : Bool) (src : String) : Guard :=
  match f with
  | .reported contacts goals need future => .all [
    fact src "Sichtweise der betreuten Person über persönliche Kontakte und Eindruck ist erfasst" contacts,
    fact src "Sichtweise der betreuten Person über Betreuungsziele und Maßnahmen ist erfasst" goals,
    if annual then .all [
      fact src "Sichtweise der betreuten Person über weitere Betreuung und deren Umfang ist erfasst" need,
      .any [.deny coverage,fact src "Sichtweise über künftige ehrenamtliche Führung ist erfasst" future]] else .top]
  | .noDirectView inability reasons => .all [
    fact src "Die Sichtweise war trotz angemessener Ermittlung im konkreten Umfang nicht feststellbar" inability,
    fact src "Der Bericht nennt nachvollziehbar die Gründe der fehlenden Feststellbarkeit" reasons]
  | .unknown => gap src "Sichtweise der betreuten Person oder Grund fehlender Feststellbarkeit ist dargestellt"
  | .disputed => fact src "Inhalt der Darstellung der Sichtweise ist streitig" .disputed

structure AnnualContents where
  contacts : ContactsContents := {}
  measures : MeasuresContents := {}
  reasonsForNeedAndScope : Evidence := .unknown
  reasonsForConsentReservationWhenRelevant : Evidence := .unknown
  assessmentOfPossibleVolunteerInFuture : Evidence := .unknown
  perspective : PerspectiveContents := .unknown
  deriving Repr

def AnnualContents.reasons (f : AnnualContents) : Guard := .all [
  fact needId "Weitere Erforderlichkeit und Umfang der Betreuung sind begründet" f.reasonsForNeedAndScope,
  fact needId "Die weitere Erforderlichkeit und der Umfang des Einwilligungsvorbehalts sind, soweit einschlägig, erörtert"
    f.reasonsForConsentReservationWhenRelevant]

structure AnnualPeriod where
  office : OfficeKey
  id : String
  firstIncluded : Option Tick
  firstAfter : Option Tick
  annualPeriodLegallyDetermined : Evidence := .unknown
  deriving Repr

def AnnualPeriod.identified (p : AnnualPeriod) (office : Scope.Facts) : Guard :=
  if p.office != OfficeKey.of office || p.id.isEmpty then gap annualId "Der Jahreszeitraum ist der konkret bezeichneten Bestellung zugeordnet"
  else .all [fact annualId "Die jährliche Berichtsperiode ist rechtlich bestimmt" p.annualPeriodLegallyDetermined,
    match p.firstIncluded,p.firstAfter with
    | some start,some stop => .check "Rechtlich geprüfter Jahresabschnitt hat geordneten Anfang und Ende" (start < stop)
    | _, _ => gap annualId "Beide Grenzen des Jahresabschnitts sind rechtlich bestimmt"]

structure AnnualDiscussion where
  record : CaseEvent
  discussedContents : Evidence := .unknown
  deriving Repr

structure AnnualReview where
  office : Scope.Facts
  ref : ReportRef
  period : AnnualPeriod
  prepared : CaseFile CaseEvent := .unknown
  reportedToCourt : CaseFile ReportSubmission := .unknown
  coversContemporaneousCircumstancesForPeriod : Evidence := .unknown
  contents : AnnualContents := {}
  professional : ProfessionalStatus
  seriousHealthDisadvantage : Evidence := .unknown
  obviousInabilityToTakeNotice : Evidence := .unknown
  discussion : CaseFile AnnualDiscussion := .unknown
  deriving Repr

def AnnualReview.owed (r : AnnualReview) : Guard := .all [r.office.active annualId,r.ref.matchesOffice r.office annualId]

def AnnualReview.written (r : AnnualReview) : Guard := .all [r.owed,r.period.identified r.office,
  r.prepared.check annualId "Der Bericht für diesen Jahresabschnitt ist erstellt" fun e => .all [
    r.ref.preparedBy e r.office.order.context r.period.firstIncluded annualId true,
    before annualId "Die Erstellung des Berichts fällt nach das Wirksamwerden der konkreten Bestellung"
      r.office.effectTime (verifiedAt e),
    fact annualId "Die geschilderten persönlichen Verhältnisse sind diesem Jahresabschnitt zugeordnet" r.coversContemporaneousCircumstancesForPeriod]]

def AnnualReview.receivedInOffice (r : AnnualReview) : Guard := .all [r.written,
  r.reportedToCourt.check annualId "Der bezeichnete Jahresbericht ging beim zuständigen Gericht ein" fun filed =>
    match r.prepared.data? with
    | some prepared => .all [filed.proved r.ref r.office.order.context prepared .receivedByCourt annualId,
        before annualId "Der Gerichtseingang fällt nach das Wirksamwerden der konkreten Bestellung"
          r.office.effectTime (verifiedAt filed.record)]
    | none => gap annualId "Der Gerichtseingang ist der belegten Berichtserstellung zugeordnet"]

def AnnualReview.inPeriod (r : AnnualReview) : Guard := .all [r.receivedInOffice,
  match r.reportedToCourt.data?.bind (verifiedAt ·.record),r.period.firstAfter with
  | some received,some cutoff => .check "Der Jahresbericht ging vor Ablauf des Jahresabschnitts zu" (received < cutoff)
  | _,_ => gap annualId "Gerichtseingang und Ende des maßgeblichen Jahresabschnitts sind eingeordnet"]

def AnnualReview.entered (r : AnnualReview) (item : AnnualContents → Guard) : Guard := .all [r.written,item r.contents]

def AnnualReview.professionalCare (r : AnnualReview) : Guard := r.professional.applies r.office voluntaryFutureId

def AnnualReview.volunteerStatementOwed (r : AnnualReview) : Guard := .all [r.owed,r.professionalCare]

def AnnualReview.volunteerStatementMade (r : AnnualReview) : Guard := .all [r.volunteerStatementOwed,r.written,
  fact voluntaryFutureId "Der Bericht teilt mit, ob die Betreuung künftig ehrenamtlich geführt werden kann"
    r.contents.assessmentOfPossibleVolunteerInFuture]

def AnnualReview.perspectiveShown (r : AnnualReview) : Guard := r.entered fun c =>
  c.perspective.accounted r.professionalCare true perspectiveId

def AnnualReview.completeContents (r : AnnualReview) : Guard := .all [r.entered (·.contacts.accounted contactId),
  r.entered (·.measures.accounted goalsId),r.entered AnnualContents.reasons,
  .any [.deny r.professionalCare,r.volunteerStatementMade],r.perspectiveShown]

def AnnualReview.discussionException (r : AnnualReview) : Guard := .all [r.owed,
  .any [fact discussExceptionId "Im maßgeblichen Zeitraum lässt diese Besprechung erhebliche gesundheitliche Nachteile für die betreute Person befürchten" r.seriousHealthDisadvantage,
    fact discussExceptionId "Im maßgeblichen Zeitraum kann die betreute Person den Inhalt dieses Berichts offensichtlich nicht zur Kenntnis nehmen" r.obviousInabilityToTakeNotice]]

def AnnualReview.shouldDiscuss (r : AnnualReview) : Guard := .all [r.owed,.deny r.discussionException]

def AnnualReview.discussionHeld (r : AnnualReview) : Guard := .all [r.owed,
  r.discussion.check discussAnnualId "Dieser Jahresbericht wurde mit dem Betreuten besprochen" fun d => .all [
    (verifiedEvent d.record).forSubject r.office.order.context r.office.order.holder r.ref.id discussAnnualId
      "Besprechung durch den dafür bestellten Betreuer ist festgestellt" r.office.order.context.asOf,
    d.record.forRecipient r.office.order.context.person discussAnnualId,
    before discussAnnualId "Die Besprechung fällt nach das Wirksamwerden der konkreten Bestellung"
      r.office.effectTime (verifiedAt d.record),
    fact discussAnnualId "Besprochen wurden die für diesen eigenständigen Jahresbericht bezeichneten Inhalte" d.discussedContents]]

def AnnualReview.discussionPrecedesReceipt (r : AnnualReview) (discussionAt : Tick) : Guard :=
  match r.reportedToCourt with
  | .absentAfterReview => .top
  | .documented receipt _ =>
    let firstReceipt := r.receivedInOffice
    if firstReceipt.established then
      before discussAnnualId "Die Besprechung erfolgte vor der Berichterstattung beim Betreuungsgericht"
        (some discussionAt) (verifiedAt receipt.record)
    else fact discussAnnualId "Der erste maßgebliche Eingang dieses Jahresberichts ist festgestellt"
      (if firstReceipt.gaps.any (·.evidence == .disputed) then .disputed else .unknown)
  | .unknown => gap discussAnnualId "Ob oder wann der Jahresbericht beim Gericht einging, ist offen"
  | .disputed => fact discussAnnualId "Zeitpunkt der Berichterstattung beim Betreuungsgericht ist streitig" .disputed

def AnnualReview.discussed (r : AnnualReview) : Guard := .all [r.shouldDiscuss,r.discussionHeld,r.period.identified r.office,
  match r.discussion.data?.bind (verifiedAt ·.record),r.period.firstIncluded,r.period.firstAfter with
  | some discussedAt,some first,some cutoff => .all [
    .check "Die Besprechung erfolgte innerhalb des zugeordneten Jahresabschnitts" (first ≤ discussedAt && discussedAt < cutoff),
    r.discussionPrecedesReceipt discussedAt]
  | _,_,_ => gap discussAnnualId "Besprechungszeitpunkt und beide Grenzen des Jahresabschnitts sind eingeordnet"]

structure Succession where
  formerOffice : Scope.Facts
  successorOffice : Scope.Facts
  effectiveChange : CaseEvent
  transferOfThisAssignedScope : Evidence := .unknown
  deriving Repr

def Succession.occurred (f : Succession) (r : ReportRef) (c : CaseRef) : Guard :=
  let former := f.formerOffice.order
  let next := f.successorOffice.order
  .all [r.matchesOffice f.formerOffice finalId, f.formerOffice.active finalId, f.successorOffice.active finalId,
    .check "Beide Bestellungen und der Bewertungszeitpunkt betreffen dieselbe Betreuung"
      (sameCase former.context c && sameCase next.context c && next.context.asOf == c.asOf),
    .check "Die neu bestellte Person und der neue Beschluss unterscheiden sich von der bisherigen Betreuungsperson und Bestellung"
      (former.holder != next.holder && former.reference != next.reference),
    (verifiedEvent f.effectiveChange).forSubject c next.court next.reference finalId
      "Der Wechsel genau dieses ehemaligen Betreuers zum bezeichneten Nachfolger ist erfolgt" c.asOf,
    f.effectiveChange.forRecipient next.holder finalId,
    before finalId "Der geprüfte Amtszeitpunkt des früheren Betreuers liegt beim oder vor dem Wechsel"
      (some former.context.asOf) (verifiedAt f.effectiveChange) false,
    (match f.successorOffice.effectTime, verifiedAt f.effectiveChange with
     | some appointment, some changed => .check "Wirksamwerden der neuen Bestellung entspricht dem geprüften Betreuerwechsel" (appointment == changed)
     | _, _ => gap finalId "Wirksamwerden der neuen Bestellung und des Wechsels sind zugeordnet"),
    fact finalId "Die Änderung überträgt den konkreten Aufgabenbereich auf den Nachfolger" f.transferOfThisAssignedScope]

inductive EndOfRole where
  | succession (change : Succession)
  | terminationWithoutSuccessor (effectiveEndConfirmed : Evidence)
  | continues (confirmed : Evidence)
  | unknown | disputed
  deriving Repr

def EndOfRole.change (f : EndOfRole) (r : ReportRef) (c : CaseRef) : Guard :=
  match f with
  | .succession s => s.occurred r c
  | .terminationWithoutSuccessor .yes | .continues .yes => fact finalId "Bei dieser Betreuung ist ein Betreuerwechsel erfolgt" .no
  | .terminationWithoutSuccessor .disputed | .continues .disputed | .disputed =>
    fact finalId "Ob ein Betreuerwechsel eingetreten ist, ist streitig" .disputed
  | _ => gap finalId "Das Wirksamwerden eines Betreuerwechsels ist belegt"

def EndOfRole.succession? : EndOfRole → Option Succession
  | .succession f => some f
  | _ => none

inductive FinalBaseline where
  | annualReport (reference : ReportRef) (lastReportTime : Tick) (wasLatestForThisScope : Evidence)
  | noPriorAnnual (firstCareAssessment : Tick) (lackOfPriorReportAndUseOfInitialBaseline : Evidence)
  | unknown | disputed
  deriving Repr

def FinalBaseline.fits (b : FinalBaseline) (s : Succession) (r : ReportRef) : Guard :=
  let validDate := fun (t : Tick) => Guard.all [
    before finalId "Beginn des abschließend berichteten Zeitraums folgt auf die frühere Bestellung"
      s.formerOffice.effectTime (some t) false,
    before finalId "Beginn des abschließend berichteten Zeitraums liegt vor dem Betreuerwechsel"
      (some t) (verifiedAt s.effectiveChange)]
  match b with
  | .annualReport ref atDate latest =>
    if ref.office != r.office || ref.assignedScope != r.assignedScope || ref.id.isEmpty || ref.id == r.id then
      gap finalId "Letzter Jahresbericht gehört zum selben Amt und sachlichen Umfang"
    else .all [validDate atDate,
      fact finalId "Der vorausgehende Jahresbericht ist für diesen Aufgabenkreis erfasst" ref.exactScope,
      fact finalId "Der zugeordnete Jahresbericht war der letzte Bericht vor dem Wechsel" latest]
  | .noPriorAnnual initial justified => .all [validDate initial,
    fact finalId "Ohne vorherigen Jahresbericht bezieht sich der Bericht nach ausgewiesener Fallbeurteilung auf die Änderungen seit Übernahme"
      justified]
  | .unknown => gap finalId "Zeitlicher Ausgangspunkt des Schlussberichts ist dokumentiert"
  | .disputed => fact finalId "Zeitlicher Ausgangspunkt für Änderungen der persönlichen Verhältnisse ist streitig" .disputed

structure HandoverStatement where
  former : OfficeKey
  successor : OfficeKey
  reportId : String
  concernsTheseAssetsAndRecords : Evidence := .unknown
  assetTransferCompleted : Evidence := .unknown
  recordsTransferCompleted : Evidence := .unknown
  bothOutcomesAccuratelyReported : Evidence := .unknown
  deriving Repr

def HandoverStatement.reported (f : HandoverStatement) (r : ReportRef) (next : Scope.Facts) : Guard :=
  if f.former != r.office || f.successor != OfficeKey.of next || f.reportId != r.id then
    gap finalContentsId "Herausgabeauskunft betrifft genau den früheren Betreuer, Nachfolger und Schlussbericht"
  else
    let status := fun (description : String) (completed : Evidence) => Guard.any [
      fact finalContentsId (description ++ " ist als erfolgt belegt") completed,
      .deny (fact finalContentsId (description ++ " ist als erfolgt belegt") completed)]
    .all [fact finalContentsId "Der Bericht erfasst das verwaltete Vermögen und sämtliche im Rahmen der Betreuung erlangten Unterlagen"
        f.concernsTheseAssetsAndRecords,
      status "Herausgabe des Vermögens" f.assetTransferCompleted,
      status "Herausgabe der Unterlagen" f.recordsTransferCompleted,
      fact finalContentsId "Die Angaben über Erfüllung oder Ausstehen beider Herausgaben sind richtig und vollständig"
        f.bothOutcomesAccuratelyReported]

structure FinalReview where
  assessment : CaseRef
  ref : ReportRef
  endOfRole : EndOfRole
  baseline : FinalBaseline := .unknown
  wrote : CaseFile CaseEvent := .unknown
  reportsPersonalChanges : Evidence := .unknown
  contents : AnnualContents := {}
  professionalAtEnd : Option ProfessionalStatus := none
  handover : CaseFile HandoverStatement := .unknown
  submission : CaseFile ReportSubmission := .unknown
  deriving Repr

def FinalReview.owed (r : FinalReview) : Guard := r.endOfRole.change r.ref r.assessment

def FinalReview.written (r : FinalReview) : Guard := .all [r.owed,
  r.wrote.check finalId "Der frühere Betreuer hat den Schlussbericht erstellt" fun e =>
    r.ref.preparedBy e r.assessment (r.endOfRole.succession?.bind (verifiedAt ·.effectiveChange)) finalId]

def FinalReview.changesDescribed (r : FinalReview) : Guard := .all [r.written,
  match r.endOfRole.succession? with
  | some s => .all [r.baseline.fits s r.ref,
    fact finalId "Seit dem zeitlich maßgeblichen Bericht eingetretene Änderungen der persönlichen Verhältnisse sind mitgeteilt"
      r.reportsPersonalChanges]
  | none => gap finalId "Die seit dem letzten Jahresbericht eingetretenen Änderungen sind genau diesem Betreuerwechsel zugeordnet"]

def FinalReview.completeContents (r : FinalReview) : Guard := .all [r.written,
  r.contents.contacts.accounted finalContentsId, r.contents.measures.accounted finalContentsId,
  match r.endOfRole.succession? with
  | some s => .all [
    r.contents.perspective.accounted (r.professionalAtEnd.map (·.applies s.formerOffice finalContentsId) |>.getD
      (gap finalContentsId "Berufliche Führung ist für die erfassten Sachverhalte geprüft")) true finalContentsId,
    r.handover.check finalContentsId "Erfüllung der Herausgabepflicht nach § 1872 Absatz 3 Satz 1 ist im Schlussbericht bezeichnet"
      (·.reported r.ref s.successorOffice)]
  | none => gap finalContentsId "Persönliche Verhältnisse und Übergabeangaben sind dem Betreuerwechsel zugeordnet"]

def FinalReview.sentToCourt (r : FinalReview) : Guard := .all [r.written,
  r.submission.check sendFinalId "Der Schlussbericht ist dem Betreuungsgericht übersandt" fun filed =>
    match r.wrote.data? with
    | some prepared => filed.proved r.ref r.assessment prepared .dispatched sendFinalId
    | none => gap sendFinalId "Die Übersendung bezieht sich auf den zugeordneten Schlussbericht"]

inductive InformationTopic where
  | management | personal | economic
  deriving BEq, Repr

structure CourtDemand where
  id : String
  recipientScope : ReportRef
  requestedTopics : List InformationTopic
  received : CaseEvent := {}
  isDemandForInformationOnThisCare : Evidence := .unknown
  deriving Repr

def CourtDemand.established (f : CourtDemand) (office : Scope.Facts) : Guard := .all [office.active answerId,
  f.recipientScope.matchesOffice office answerId,
  .check "Ein Auskunftsverlangen und seine betroffenen Themen sind konkret benannt" (!f.id.isEmpty && !f.requestedTopics.isEmpty),
  (verifiedEvent f.received).forSubject office.order.context office.order.court f.id answerId
    "Verlangen des zuständigen Betreuungsgerichts ist beim konkret bestellten Betreuer angekommen" office.order.context.asOf,
  f.received.forRecipient office.order.holder answerId,
  before answerId "Das Begehren erreicht den Betreuer beim oder nach seinem Amtsbeginn" office.effectTime (verifiedAt f.received) false,
  fact answerId "Das bezeichnete Verlangen betrifft Führung, persönliche oder wirtschaftliche Verhältnisse in der konkreten Betreuung"
    f.isDemandForInformationOnThisCare]

structure CourtReply where
  provided : CaseEvent
  addressedTopics : List InformationTopic
  sufficientlyAnswersInformationDemand : Evidence := .unknown
  deriving Repr

def CourtReply.satisfies (r : CourtReply) (f : CourtDemand) (office : Scope.Facts) : Guard := .all [
  (verifiedEvent r.provided).forSubject office.order.context f.recipientScope.office.holder f.id answerId
    "Der Betreuer hat zu diesem Verlangen Auskunft gegeben" office.order.context.asOf,
  r.provided.forRecipient f.recipientScope.office.court answerId,
  before answerId "Die Auskunft erfolgte bei oder nach dem Zugang des bezeichneten Verlangens"
    (verifiedAt f.received) (verifiedAt r.provided) false,
  .check "Die Auskunft deckt die verlangten Themen ab" (f.requestedTopics.all (r.addressedTopics.contains ·)),
  fact answerId "Die Auskunft beantwortet das bezeichnete Verlangen im erforderlichen Umfang" r.sufficientlyAnswersInformationDemand]

structure InformationReview where
  office : Scope.Facts
  demand : CaseFile CourtDemand := .unknown
  reply : CaseFile CourtReply := .unknown
  deriving Repr

def InformationReview.owed (r : InformationReview) : Guard := .all [r.office.active answerId,
  r.demand.check answerId "Ein zugeordnetes Auskunftsverlangen ist festgestellt" (·.established r.office)]

def InformationReview.provided (r : InformationReview) : Guard := .all [r.owed,
  r.reply.check answerId "Der Betreuer hat dem zuständigen Gericht Auskunft erteilt" fun reply =>
    match r.demand.data? with
    | some demand => reply.satisfies demand r.office
    | none => gap answerId "Die Auskunft ist dem festgestellten Verlangen zugeordnet"]

inductive ChangeGround where
  | personalOrEconomic | possibleEndOfCare | possibleEndOfReservation | possibleScopeRestriction
  | requiredScopeExpansion | requiredAdditionalCaretaker | requiredConsentReservation | futureVolunteer
  deriving BEq, Repr

def ChangeGround.source : ChangeGround → String
  | .personalOrEconomic => changeId
  | .possibleEndOfCare | .possibleEndOfReservation => revokeId
  | .possibleScopeRestriction => restrictId
  | .requiredScopeExpansion => broadenId
  | .requiredAdditionalCaretaker => addId
  | .requiredConsentReservation => reservationId
  | .futureVolunteer => changeVolunteerId

def ChangeGround.outcome : ChangeGround → String
  | .personalOrEconomic => "Eine wesentliche Änderung der persönlichen oder wirtschaftlichen Verhältnisse ist unverzüglich mitzuteilen."
  | .possibleEndOfCare => "Der Umstand, der die Aufhebung der Betreuung ermöglicht, ist unverzüglich mitzuteilen."
  | .possibleEndOfReservation => "Der Umstand, der die Aufhebung des Einwilligungsvorbehalts ermöglicht, ist unverzüglich mitzuteilen."
  | .possibleScopeRestriction => "Der Umstand, der die Einschränkung des Aufgabenkreises ermöglicht, ist unverzüglich mitzuteilen."
  | .requiredScopeExpansion => "Der Umstand, der die Erweiterung des Aufgabenkreises erfordert, ist unverzüglich mitzuteilen."
  | .requiredAdditionalCaretaker => "Der Umstand, der die Bestellung eines weiteren Betreuers erfordert, ist unverzüglich mitzuteilen."
  | .requiredConsentReservation => "Der Umstand, der die Anordnung eines Einwilligungsvorbehalts erfordert, ist unverzüglich mitzuteilen."
  | .futureVolunteer => "Bei beruflich geführter Betreuung ist unverzüglich mitzuteilen, dass künftig ehrenamtliche Betreuung möglich ist."

def ChangeGround.suffix : ChangeGround → String
  | .personalOrEconomic => "material-change"
  | .possibleEndOfCare => "can-end-care"
  | .possibleEndOfReservation => "can-end-reservation"
  | .possibleScopeRestriction => "can-restrict-scope"
  | .requiredScopeExpansion => "must-expand-scope"
  | .requiredAdditionalCaretaker => "needs-additional-caretaker"
  | .requiredConsentReservation => "requires-consent-reservation"
  | .futureVolunteer => "future-volunteer"

structure ChangeAssessment where
  ground : ChangeGround
  qualifies : Evidence := .unknown
  deriving Repr

structure ChangeNotice where
  sent : CaseEvent
  promptForThisChange : Evidence := .unknown
  accuratelyDisclosesChange : Evidence := .unknown
  deriving Repr

structure ChangeReview where
  office : Scope.Facts
  change : ReportRef
  occurrence : CaseFile CaseEvent := .unknown
  knowledge : CaseFile CaseEvent := .unknown
  assessments : List ChangeAssessment
  professional : ProfessionalStatus
  notice : CaseFile ChangeNotice := .unknown
  deriving Repr

def ChangeReview.occurs (r : ChangeReview) : Guard := .all [r.office.active changeId,r.change.matchesOffice r.office changeId,
  r.occurrence.check changeId "Die konkret bezeichnete Änderung oder der sonstige Umstand ist festgestellt" fun e => .all [
    (verifiedEvent e).by r.office.order.context changeId "Die Änderung oder der sonstige Umstand ist eingetreten" r.office.order.context.asOf,
    .check "Das dokumentierte Ereignis betrifft genau den meldepflichtigen Umstand" (e.subject == r.change.id),
    before changeId "Die Änderung betrifft die laufende Betreuung" r.office.effectTime (verifiedAt e) false]]

def ChangeReview.classified (r : ChangeReview) (kind : ChangeGround) : Guard :=
  match r.assessments.filter (·.ground == kind) with
  | [entry] => fact kind.source ("Rechtlich eingeordneter Auslöser · " ++ kind.outcome) entry.qualifies
  | [] => gap kind.source "Ob die genau bezeichnete Änderung den gesetzlichen Auslöser erfüllt, ist offen"
  | _ => fact kind.source "Der gesetzliche Auslöser wurde im Sachverhalt mehrfach und mehrdeutig eingeordnet" .disputed

def ChangeReview.owedFor (r : ChangeReview) (kind : ChangeGround) : Guard := .all [r.occurs,r.classified kind,
  if kind == .futureVolunteer then
    match r.occurrence.data?.bind verifiedAt with
    | some t => r.professional.applies (officeAt r.office t) changeVolunteerId
    | none => gap changeVolunteerId "Berufliche Betreuung ist am Zeitpunkt des mitteilungspflichtigen Umstands festgestellt"
  else .top]

def ChangeReview.additionalGround (r : ChangeReview) : Guard := Guard.any
  ([.possibleEndOfCare,.possibleEndOfReservation,.possibleScopeRestriction,.requiredScopeExpansion,
    .requiredAdditionalCaretaker,.requiredConsentReservation,.futureVolunteer].map r.owedFor)

def ChangeReview.owed (r : ChangeReview) : Guard := .any [r.owedFor .personalOrEconomic,r.additionalGround]

def ChangeReview.notified (r : ChangeReview) : Guard := .all [r.owed,
  r.knowledge.check changeId "Wann der Betreuer den bezeichneten Umstand erfuhr, ist belegt" fun e => .all [
    (verifiedEvent e).forSubject r.office.order.context r.office.order.holder r.change.id changeId
      "Zeitpunkt der Kenntnis des Betreuers ist dem Umstand genau zugeordnet" r.office.order.context.asOf,
    before changeId "Festgestellter Umstand liegt bei oder vor der auf ihn bezogenen Kenntnis"
      (r.occurrence.data?.bind verifiedAt) (verifiedAt e) false],
  r.notice.check changeId "Der Betreuer hat die gebotene unverzügliche Mitteilung erteilt" fun n => .all [
    (verifiedEvent n.sent).forSubject r.office.order.context r.office.order.holder r.change.id changeId
      "Mitteilung des Betreuers ist genau diesem festgestellten Umstand zugeordnet" r.office.order.context.asOf,
    n.sent.forRecipient r.office.order.court changeId,
    before changeId "Die Mitteilung erfolgt bei oder nach Kenntnis vom konkreten Umstand"
      (r.knowledge.data?.bind verifiedAt) (verifiedAt n.sent) false,
    fact changeId "Mitteilung war nach rechtlicher Einordnung unverzüglich" n.promptForThisChange,
    fact changeId "Mitteilung stellt den bezeichneten Umstand im erforderlichen Umfang richtig dar" n.accuratelyDisclosesChange]]

def InitialReview.findings (r : InitialReview) : List (Branch String) :=
  let emit := report "adult-care-reports-and-disclosure" r.ref.id
  let prepared := r.prepared.data?.bind verifiedAt
  let sent := r.submission.data?.bind (verifiedAt ·.record)
  let conversation := r.conversation.data?.bind (verifiedAt ·.happened)
  [emit "initial-owed" [initialId] "Bei Übernahme muss der Betreuer für seinen Aufgabenkreis den Anfangsbericht erstellen." r.reportRequired none,
   emit "initial-complete" [initialContentsId] "Der Anfangsbericht enthält die gesetzlich genannten Mindestangaben." (r.included InitialContents.complete) prepared,
   emit "initial-personal" [initialPersonalId] "Die persönliche Situation bei Übernahme ist im Bericht erfasst." (r.included InitialContents.personal) prepared,
   emit "initial-objectives" [initialObjectivesId] "Ziele sowie durchgeführte und geplante Maßnahmen einschließlich einschlägiger Unterstützung sind erfasst." (r.included InitialContents.objectives) prepared,
   emit "initial-wishes" [initialWishesId] "Der Bericht stellt die Wünsche der betreuten Person zur Betreuung dar." (r.included InitialContents.wishes) prepared,
   emit "initial-attachment-owed" [attachId] "Das für diese Bestellung nach § 1835 geschuldete Verzeichnis ist dem Anfangsbericht beizufügen." r.attachmentOwed none,
   emit "initial-attachment-included" [attachId] "Das zugeordnete Vermögensverzeichnis wurde dem Anfangsbericht beigefügt." r.attachmentProved sent,
   emit "initial-soll-deadline" [threeMonthsId] "Der Anfangsbericht soll innerhalb von drei Monaten ab Bestellung an das Gericht übersandt werden." r.sollSend none,
   emit "initial-sent-on-time" [threeMonthsId] "Der Anfangsbericht wurde innerhalb der rechtlich bestimmten Drei-Monats-Grenze übersandt." r.sentWithinThreeMonths sent,
   emit "may-discuss-initial-report" [discussInitialId] "Das Betreuungsgericht kann den Anfangsbericht persönlich mit den Beteiligten erörtern." r.mayDiscussWrittenReport none,
   emit "discussed-written-report" [discussInitialId] "Das Gericht hat den Anfangsbericht persönlich mit dem Betreuten und Betreuer besprochen." r.writtenReportDiscussed conversation,
   emit "connected-volunteer" [closeVolunteerId] "Bei der ehrenamtlich geführten Betreuung mit familiärer oder persönlicher Bindung entfallen die Pflichten zum Anfangsbericht." r.connectedVolunteer none,
   emit "opening-discussion-owed" [openingDiscussionId] "Das Betreuungsgericht muss mit der betreuten Person ein Anfangsgespräch zur Ermittlung der Anfangsangaben führen." r.openingConversationOwed none,
   emit "opening-discussion-held" [openingDiscussionId] "Das Gericht hat das zugeordnete Anfangsgespräch mit der betreuten Person geführt." r.openingConversationHeld conversation,
   emit "volunteer-should-attend" [volunteerParticipationId] "Der ehrenamtliche Betreuer soll am Anfangsgespräch teilnehmen." r.volunteerShouldAttend none,
   emit "volunteer-attended" [volunteerParticipationId] "Der ehrenamtliche Betreuer hat am konkret zugeordneten Anfangsgespräch teilgenommen." r.volunteerAttended conversation,
   emit "initial-inventory-still-owed" [inventoryUnaffectedId] "Die Pflicht zum bezeichneten Vermögensverzeichnis besteht auch ohne Pflicht zum Anfangsbericht." r.inventoryStillOwed none]

def AnnualReview.findings (r : AnnualReview) : List (Branch String) :=
  let emit := report "adult-care-reports-and-disclosure" r.ref.id
  let entered := r.prepared.data?.bind verifiedAt
  [emit "annual-owed" [annualId] "Der Betreuer muss mindestens einmal jährlich über die persönlichen Verhältnisse berichten." r.owed none,
   emit "annual-provided-in-period" [annualId] "Das Gericht hat den bezeichneten Jahresbericht im maßgeblichen Zeitraum erhalten." r.inPeriod (r.reportedToCourt.data?.bind (verifiedAt ·.record)),
   emit "discuss-annual-owed" [discussAnnualId] "Der Betreuer muss die Inhalte dieses Jahresberichts mit der betreuten Person besprechen." r.shouldDiscuss none,
   emit "discuss-annual-occurred" [discussAnnualId] "Die konkreten Inhalte wurden von dem zuständigen Betreuer mit der betreuten Person besprochen." r.discussionHeld (r.discussion.data?.bind (verifiedAt ·.record)),
   emit "discuss-annual-fulfilled" [discussAnnualId] "Die gesetzlich geschuldete Besprechung erfolgte rechtzeitig im Jahresabschnitt und vor der Berichterstattung bei Gericht." r.discussed (r.discussion.data?.bind (verifiedAt ·.record)),
   emit "discuss-annual-exception" [discussExceptionId] "Die persönliche Besprechungspflicht entfällt im geprüften Fall aus dem gesetzlich genannten Grund." r.discussionException none,
   emit "annual-content-complete" [annualContentsId] "Die gesetzlich bezeichneten Mindestinhalte des Jahresberichts sind festgestellt." r.completeContents entered,
   emit "annual-contacts" [contactId] "Persönliche Kontakte und Eindruck sind erfasst." (r.entered (·.contacts.accounted contactId)) entered,
   emit "annual-objectives-measures" [goalsId] "Zielumsetzung und Maßnahmen einschließlich solcher gegen den Willen sind erfasst." (r.entered (·.measures.accounted goalsId)) entered,
   emit "annual-continued-need" [needId] "Weitere Erforderlichkeit der Betreuung und einschlägiger Einwilligungsvorbehalt sind begründet." (r.entered AnnualContents.reasons) entered,
   emit "annual-volunteer-statement-owed" [voluntaryFutureId] "Bei der beruflich geführten Betreuung muss über eine mögliche ehrenamtliche Fortführung berichtet werden." r.volunteerStatementOwed none,
   emit "annual-volunteer-statement-made" [voluntaryFutureId] "Der Bericht enthält die Einschätzung der künftigen ehrenamtlichen Betreuung." r.volunteerStatementMade entered,
   emit "annual-perspective" [perspectiveId] "Die Sichtweise der betreuten Person und etwaige Ermittlungshindernisse sind im geprüften Umfang dargestellt." r.perspectiveShown entered]

def FinalReview.findings (r : FinalReview) : List (Branch String) :=
  let emit := report "adult-care-reports-and-disclosure" r.ref.id
  let written := r.wrote.data?.bind verifiedAt
  [emit "final-owed" [finalId] "Wegen des Betreuerwechsels muss der für den Aufgabenkreis bisher bestellte Betreuer einen Schlussbericht erstellen." r.owed none,
   emit "final-changes" [finalId] "Der Schlussbericht erfasst die Änderungen der persönlichen Verhältnisse seit dem maßgeblichen vorigen Bericht." r.changesDescribed written,
   emit "final-content" [finalContentsId] "Kontakte, Betreuungsschritte, Sichtweise und die Angaben zur Erfüllung der Herausgabepflicht sind enthalten." r.completeContents written,
   emit "final-sent" [sendFinalId] "Der frühere Betreuer hat den Schlussbericht an das zuständige Betreuungsgericht übersandt." r.sentToCourt (r.submission.data?.bind (verifiedAt ·.record))]

def InformationReview.findings (r : InformationReview) : List (Branch String) :=
  let emit := report "adult-care-reports-and-disclosure" r.office.order.reference
  [emit "court-demand-obligation" [answerId] "Das bezeichnete Verlangen des Gerichts löst eine Auskunftspflicht in der laufenden Betreuung aus." r.owed none,
   emit "court-demand-answered" [answerId] "Der Betreuer hat dem zuständigen Gericht zu den verlangten Themen Auskunft gegeben." r.provided (r.reply.data?.bind (verifiedAt ·.provided))]

def ChangeReview.findings (r : ChangeReview) : List (Branch String) :=
  let emit := report "adult-care-reports-and-disclosure" r.change.id
  let list : List ChangeGround := [.personalOrEconomic,.possibleEndOfCare,.possibleEndOfReservation,.possibleScopeRestriction,
    .requiredScopeExpansion,.requiredAdditionalCaretaker,.requiredConsentReservation,.futureVolunteer]
  [emit "further-change-ground" [otherChangeId] "Mindestens ein weiterer gesetzlich bezeichneter Umstand muss unverzüglich mitgeteilt werden." r.additionalGround none,
   emit "prompt-change-notice" [changeId,otherChangeId] "Der konkret eingetretene und bekannt gewordene Umstand wurde dem Gericht unverzüglich mitgeteilt." r.notified
     (r.notice.data?.bind (verifiedAt ·.sent))] ++
  list.map (fun kind => emit kind.suffix [kind.source] kind.outcome (r.owedFor kind) none)

namespace Examples

private def c : CaseRef := ⟨"AG See XVII 34","Iris Fischer",125⟩
private def court := "Betreuungsgericht See"
private def holder := "Hedi Weiss"
private def area : Area := .ordinary "Vermögensangelegenheiten"
private def scope := "Verwaltung des Vermögens im Aufgabenkreis S35"
private def event (id actor recipient subject : String) (atDate : Tick) : CaseEvent :=
  ⟨c.docket,c.person,id,actor,recipient,subject,Event.known atDate,.yes⟩
private def makesOffice (who orderId : String) (issued effective reviewed : Tick) : Scope.Facts :=
  let o : CourtOrder := {
    context := {c with asOf := reviewed},court := court,holder := who,reference := orderId,
    issued := event ("Erlass " ++ orderId) court "Betreuungsakte" orderId issued, appointsThisHolderInThisCase := .yes,
    notice := .ordinary (event ("Bekanntgabe " ++ orderId) court who orderId effective)}
  {
    order := o,assignments := [⟨area,.yes,.no⟩],completeAssignmentList := .yes,
    effectBasis := .ordinary ⟨{c with asOf := issued},court,o.reference,o.issued.eventId,some 57,.yes⟩,stillOperativeInThisCase := .yes}
private def o := makesOffice holder "Bestellung B14" 17 20 c.asOf
private def key := OfficeKey.of o
private def role (kind : HolderKind) : HolderReview := ⟨key,22,kind,.yes⟩
private def ref (id : String) : ReportRef := ⟨key,id,scope,.yes⟩
private def initialRef := ref "Anfangsbericht A88"
private def yearRef := ref "Jahresbericht J56"
private def finalRef := ref "Schlussbericht S88"
private def initialDate := event "A88 erstellt" holder "Betreuungsakte" initialRef.id 37
private def initialSent := event "A88 übersandt" holder court initialRef.id 39
private def assetRef : AdultCareAssetInventory.InventoryRef := ⟨c,"Vermögensverzeichnis V55",key.reference,area⟩
private def assetMatter : AdultCareDutiesAndWishes.Matter := ⟨officeAt o 20,area,assetRef.inventory,"",.yes⟩
private def inventoryDuty : InventoryDuty := ⟨assetRef,assetMatter,.yes⟩
private def inventory : InitialFiling := {
  duty := inventoryDuty,court := court,snapshotDate := some 20,
  prepared := event "V55 erstellt" holder "Betreuungsakte" assetRef.inventory 34,
  inventoryScopeExactlyCoversAssignedAssets := .yes}
private def meeting : OpeningConversation := ⟨event "Ausgangsgespräch" court c.person initialRef.id 54,.yes,.yes,holder,.yes⟩
private def initial : InitialReview := {
  office := o,role := role .otherProfessional,ref := initialRef,
  takeover := .documented (event "Übernahme der Aufgaben" holder c.person key.reference 22) .yes,
  bond := some ⟨key,.no,.no⟩,prepared := .documented initialDate .yes,
  contents := ⟨.yes,.yes,.yes,.yes,.yes,.yes⟩,inventory := .examined inventoryDuty,
  attached := .documented ⟨initialRef.id,inventory,.yes⟩ .yes,
  submission := .documented ⟨initialSent,.yes,.dispatched⟩ .yes,window := some ⟨key,some 20,some 60,.yes⟩,
  residentRequestsOpeningConversation := .no,otherwiseSuitableForOpeningConversation := .no,
  conversation := .documented meeting .yes, volunteerDepartureJustified := .no,lateReportExceptionJustified := .no}
private def relative : InitialReview := { initial with
  role := role .volunteer,bond := some ⟨key,.yes,.no⟩,
  residentRequestsOpeningConversation := .yes,prepared := .absentAfterReview,submission := .absentAfterReview }
private def friend : InitialReview := {relative with
  bond := some ⟨key,.no,.yes⟩,residentRequestsOpeningConversation := .no,otherwiseSuitableForOpeningConversation := .yes}
private def noBond : InitialReview := {initial with role := role .volunteer}
private def bondOpen : InitialReview := {relative with bond := some ⟨key,.unknown,.no⟩}
private def proRelative : InitialReview := {initial with bond := some ⟨key,.yes,.no⟩}
private def roleAfterStart : InitialReview := {relative with role := {relative.role with asOf := 60}}
private def missingAttachment : InitialReview := {initial with attached := .absentAfterReview}
private def inventoryUnrelated : InitialReview := {initial with
  attached := .documented ⟨"Fremder Bericht",inventory,.yes⟩ .yes}
private def sendLate : InitialReview := {initial with
  submission := .documented ⟨{initialSent with event := Event.known 61},.yes,.dispatched⟩ .yes}
private def sendOnlyProvedAtArrival : InitialReview := {initial with
  submission := .documented ⟨initialSent,.yes,.receivedByCourt⟩ .yes}
private def earlyDiscretionaryDelay : InitialReview := {sendLate with lateReportExceptionJustified := .yes}
private def personalWishOpen : InitialReview := {initial with contents := {initial.contents with wishesForTheCare := .unknown}}

private def professional (reviewed : Tick) (isProfessional : Evidence) : ProfessionalStatus := ⟨key,reviewed,isProfessional⟩
private def allYear : AnnualContents := ⟨⟨.yes,.yes,.yes,.yes⟩,⟨.yes,.yes,.yes,.yes⟩,.yes,.yes,.yes,.reported .yes .yes .yes .yes⟩
private def annualDiscussion : AnnualDiscussion := ⟨event "Besprechung J56" holder c.person yearRef.id 92,.yes⟩
private def annual : AnnualReview := {
  office := o,ref := yearRef,period := ⟨key,"Periode J56",some 50,some 111,.yes⟩,
  prepared := .documented (event "Erstellt J56" holder "Betreuungsakte" yearRef.id 94) .yes,
  reportedToCourt := .documented ⟨event "Gerichtseingang J56" holder court yearRef.id 96,.yes,.receivedByCourt⟩ .yes,
  coversContemporaneousCircumstancesForPeriod := .yes,contents := allYear,professional := professional c.asOf .yes,
  seriousHealthDisadvantage := .no,obviousInabilityToTakeNotice := .no,discussion := .documented annualDiscussion .yes}
private def annualOnlySent : AnnualReview := {annual with
  reportedToCourt := .documented ⟨event "Versand J56" holder court yearRef.id 96,.yes,.dispatched⟩ .yes}
private def beforeOffice : AnnualReview := {annual with
  period := {annual.period with firstIncluded := some 1},
  prepared := .documented (event "Früh erstellt" holder "Betreuungsakte" yearRef.id 15) .yes,
  reportedToCourt := .documented ⟨event "Früher Eingang" holder court yearRef.id 17,.yes,.receivedByCourt⟩ .yes,
  discussion := .documented {annualDiscussion with record := {annualDiscussion.record with event := Event.known 18}} .yes}
private def discussionAt (atDate : Tick) : AnnualReview := {annual with
  discussion := .documented {annualDiscussion with record := {annualDiscussion.record with event := Event.known atDate}} .yes}
private def filingPending : AnnualReview := {annual with reportedToCourt := .absentAfterReview}
private def risk : AnnualReview := {annual with seriousHealthDisadvantage := .yes,discussion := .absentAfterReview}
private def discussionDespiteException : AnnualReview := {risk with discussion := annual.discussion}
private def cannotRead : AnnualReview := {annual with obviousInabilityToTakeNotice := .yes,discussion := .absentAfterReview}
private def riskOpen : AnnualReview := {annual with seriousHealthDisadvantage := .unknown,discussion := .absentAfterReview}
private def annualVolunteer : AnnualReview := {annual with
  professional := professional c.asOf .no,
  contents := {allYear with assessmentOfPossibleVolunteerInFuture := .unknown,perspective := .reported .yes .yes .yes .unknown}}
private def annualMissingPerspective : AnnualReview := {annual with contents := {allYear with perspective := .unknown}}
private def annualPerspectiveExcept : AnnualReview := {annual with
  contents := {allYear with perspective := .noDirectView .yes .yes}}
private def annualOmittedCompulsion : AnnualReview := {annual with
  contents := {allYear with measures := {allYear.measures with measuresAgainstWillCovered := .no}}}

private def old := officeAt o 79
private def new := makesOffice "Adnan Roth" "Bestellung B51" 75 80 c.asOf
private def change : Succession := ⟨old,new,event "Wechsel nach B51" court new.order.holder new.order.reference 80,.yes⟩
private def transfer : HandoverStatement := ⟨key,OfficeKey.of new,finalRef.id,.yes,.yes,.no,.yes⟩
private def finalReview : FinalReview := {
  assessment := c,ref := finalRef,endOfRole := .succession change,
  baseline := .annualReport yearRef 66 .yes,wrote := .documented (event "Erstellt S88" holder "Betreuungsakte" finalRef.id 85) .yes,
  reportsPersonalChanges := .yes,contents := allYear,professionalAtEnd := some (professional old.order.context.asOf .yes),
  handover := .documented transfer .yes,
  submission := .documented ⟨event "Versand S88" holder court finalRef.id 89,.yes,.dispatched⟩ .yes}
private def noSuccessor : FinalReview := {finalReview with endOfRole := .terminationWithoutSuccessor .yes}
private def baselineOpen : FinalReview := {finalReview with baseline := .unknown}
private def noAnnualYet : FinalReview := {finalReview with baseline := .noPriorAnnual 22 .yes}
private def wrongSuccessor : FinalReview := {finalReview with
  handover := .documented {transfer with successor := {transfer.successor with holder := "Fremde Person"}} .yes}
private def finalDispatchedByWrong : FinalReview := {finalReview with
  submission := .documented ⟨event "Versand S88" new.order.holder court finalRef.id 89,.yes,.dispatched⟩ .yes}

private def request : CourtDemand := ⟨"Verlangen V77",ref "Vorlage der Auskunft",[.management,.economic],
  event "V77 erhalten" court holder "Verlangen V77" 72,.yes⟩
private def actualReply : CourtReply := ⟨event "Auskunft V77" holder court request.id 76,[.management,.economic],.yes⟩
private def demanded : InformationReview := ⟨o,.documented request .yes,.documented actualReply .yes⟩
private def askedByStranger : InformationReview := {demanded with
  demand := .documented {request with received := {request.received with actor := "Privatperson"}} .yes}
private def answerMissingEconomic : InformationReview := {demanded with
  reply := .documented {actualReply with addressedTopics := [.management]} .yes}
private def demandOpen : InformationReview := {demanded with demand := .unknown}

private def changeRef := ref "Umstand U99"
private def allKinds : List ChangeGround := [.personalOrEconomic,.possibleEndOfCare,.possibleEndOfReservation,
  .possibleScopeRestriction,.requiredScopeExpansion,.requiredAdditionalCaretaker,.requiredConsentReservation,.futureVolunteer]
private def reportChange : ChangeNotice := ⟨event "Umstand mitgeteilt" holder court changeRef.id 77,.yes,.yes⟩
private def circumstances (kinds : List ChangeGround) : ChangeReview := ⟨o,changeRef,
  .documented (event "Umstand eingetreten" "Sachverhalt" "Akte" changeRef.id 73) .yes,
  .documented (event "Umstand bekannt" holder "Akte" changeRef.id 75) .yes,
  allKinds.map (fun kind => ⟨kind,if kinds.contains kind then .yes else .no⟩),professional 73 .yes,.documented reportChange .yes⟩
private def materialChange := circumstances [.personalOrEconomic]
private def canEnd := circumstances [.possibleEndOfCare,.possibleEndOfReservation]
private def narrow := circumstances [.possibleScopeRestriction]
private def broaden := circumstances [.requiredScopeExpansion]
private def additional := circumstances [.requiredAdditionalCaretaker]
private def mustReserve := circumstances [.requiredConsentReservation]
private def volunteerPossible := circumstances [.futureVolunteer]
private def alreadyVolunteer : ChangeReview := {volunteerPossible with professional := professional 73 .no}
private def professionAfterChange : ChangeReview := {volunteerPossible with professional := professional c.asOf .yes}
private def unknownKnowledge : ChangeReview := {materialChange with knowledge := .unknown}
private def delayed : ChangeReview := {materialChange with notice := .documented {reportChange with promptForThisChange := .no} .yes}
private def multiple : ChangeReview := circumstances [.possibleScopeRestriction,.requiredConsentReservation]

private def yes (g : Guard) : Prop := g.established = true
private def no (g : Guard) : Prop := g.established false = true
private def openBy (g : Guard) : Prop := g.established = false ∧ g.established false = false
private instance (g : Guard) : Decidable (yes g) := inferInstanceAs (Decidable (g.established = true))
private instance (g : Guard) : Decidable (no g) := inferInstanceAs (Decidable (g.established false = true))
private instance (g : Guard) : Decidable (openBy g) := inferInstanceAs (Decidable (g.established = false ∧ g.established false = false))
set_option maxRecDepth 4096
set_option maxHeartbeats 8000000

theorem initial_report_has_separate_content_attachment_and_dispatch_proofs :
  yes initial.reportRequired ∧ yes (initial.included InitialContents.complete) ∧
  yes initial.attachmentOwed ∧ yes initial.attachmentProved ∧ yes initial.sollSend ∧ yes initial.sentWithinThreeMonths ∧
  yes initial.writtenReportDiscussed ∧ no missingAttachment.attachmentProved ∧ openBy inventoryUnrelated.attachmentProved ∧
  yes sendLate.sent ∧ no sendLate.sentWithinThreeMonths ∧ openBy sendOnlyProvedAtArrival.sentWithinThreeMonths ∧
  no earlyDiscretionaryDelay.sollSend ∧ openBy (personalWishOpen.included InitialContents.wishes) := by decide

theorem connected_volunteer_relieved_from_report_can_still_owe_asset_inventory :
  yes relative.connectedVolunteer ∧ no relative.reportRequired ∧ no relative.attachmentOwed ∧ yes relative.inventoryStillOwed ∧
  yes relative.openingConversationOwed ∧ yes relative.openingConversationHeld ∧ yes relative.volunteerShouldAttend ∧
  yes relative.volunteerAttended ∧ yes friend.openingConversationOwed ∧ yes noBond.reportRequired ∧ yes proRelative.reportRequired ∧
  openBy roleAfterStart.reportRequired ∧ openBy bondOpen.reportRequired := by decide

theorem annual_reporting_discussion_and_content_have_independent_conditions :
  yes annual.owed ∧ yes annual.inPeriod ∧ openBy annualOnlySent.inPeriod ∧ yes annual.completeContents ∧
  yes annual.shouldDiscuss ∧ yes annual.discussed ∧ yes risk.owed ∧ yes risk.discussionException ∧ no risk.shouldDiscuss ∧
  yes cannotRead.discussionException ∧ openBy riskOpen.shouldDiscuss ∧ yes annual.volunteerStatementOwed ∧
  no annualVolunteer.volunteerStatementOwed ∧ yes annualVolunteer.completeContents ∧
  openBy annualMissingPerspective.perspectiveShown ∧ yes annualPerspectiveExcept.perspectiveShown ∧ no annualOmittedCompulsion.completeContents := by decide

theorem annual_acts_follow_the_appointment_and_discussion_precedes_court_reporting :
  no beforeOffice.written ∧ no beforeOffice.receivedInOffice ∧ no beforeOffice.inPeriod ∧ no beforeOffice.discussionHeld ∧
  no beforeOffice.discussed ∧ yes annual.discussed ∧ yes filingPending.discussed ∧
  yes (discussionAt 100).discussionHeld ∧ no (discussionAt 100).discussed ∧
  yes (discussionAt 120).discussionHeld ∧ no (discussionAt 120).discussed ∧
  yes (discussionAt 96).discussionHeld ∧ openBy (discussionAt 96).discussed ∧
  yes annualOnlySent.discussionHeld ∧ openBy annualOnlySent.discussed ∧
  yes discussionDespiteException.discussionException ∧ yes discussionDespiteException.discussionHeld ∧
  no discussionDespiteException.discussed := by decide

theorem final_report_is_from_the_former_caretaker_on_succession_and_may_disclose_pending_delivery :
  yes finalReview.owed ∧ yes finalReview.changesDescribed ∧ yes finalReview.completeContents ∧ yes finalReview.sentToCourt ∧
  no noSuccessor.owed ∧ yes baselineOpen.owed ∧ openBy baselineOpen.changesDescribed ∧ yes noAnnualYet.changesDescribed ∧
  openBy wrongSuccessor.completeContents ∧ no finalDispatchedByWrong.sentToCourt := by decide

theorem demand_is_court_specific_and_each_requested_topic_must_be_addressed :
  yes demanded.owed ∧ yes demanded.provided ∧ no askedByStranger.owed ∧ openBy demandOpen.owed ∧
  yes answerMissingEconomic.owed ∧ no answerMissingEconomic.provided := by decide

theorem listed_notification_grounds_remain_independent_and_prompt_reply_needs_knowledge :
  yes (materialChange.owedFor .personalOrEconomic) ∧ yes materialChange.notified ∧
  yes (canEnd.owedFor .possibleEndOfCare) ∧ yes (canEnd.owedFor .possibleEndOfReservation) ∧
  yes (narrow.owedFor .possibleScopeRestriction) ∧ no (narrow.owedFor .requiredScopeExpansion) ∧
  yes (broaden.owedFor .requiredScopeExpansion) ∧ yes (additional.owedFor .requiredAdditionalCaretaker) ∧
  yes (mustReserve.owedFor .requiredConsentReservation) ∧ yes (volunteerPossible.owedFor .futureVolunteer) ∧
  no (alreadyVolunteer.owedFor .futureVolunteer) ∧ openBy (professionAfterChange.owedFor .futureVolunteer) ∧
  yes multiple.additionalGround ∧ yes (multiple.owedFor .possibleScopeRestriction) ∧ yes (multiple.owedFor .requiredConsentReservation) ∧
  yes unknownKnowledge.owed ∧ openBy unknownKnowledge.notified ∧ no delayed.notified := by decide

private def row (id narrative : String) (findings : List (Branch String)) : PackageCase :=
  ⟨"BETREUUNGSBERICHT-" ++ id,narrative,findings,some c.asOf,[],[]⟩

def cases : List PackageCase := [
  row "INITIAL-REPORT-COMPLETE" "Anfangsbericht und zugeordnetes Vermögensverzeichnis werden innerhalb der rechtlich bestimmten Frist übersandt und später persönlich erörtert." initial.findings,
  row "INITIAL-REPORT-NO-ATTACHMENT" "Ein für diese Bestellung geschuldetes Vermögensverzeichnis wurde dem Anfangsbericht nicht beigefügt." missingAttachment.findings,
  row "INITIAL-REPORT-WRONG-ATTACHMENT" "Das erstellte Vermögensverzeichnis ist im belegten Vorgang einem anderen Bericht beigefügt." inventoryUnrelated.findings,
  row "INITIAL-DISPATCH-LATE" "Der Anfangsbericht wurde nach Ablauf der Drei-Monats-Grenze übersandt." sendLate.findings,
  row "INITIAL-DISPATCH-DATE-UNKNOWN" "Dokumentiert ist allein der Eingang des Anfangsberichts beim Gericht. Der Zeitpunkt der Übersendung ist offen." sendOnlyProvedAtArrival.findings,
  row "JUSTIFIED-INITIAL-REPORT-DELAY" "Eine rechtlich begründete Ausnahme trägt die spätere Übersendung." earlyDiscretionaryDelay.findings,
  row "INITIAL-REPORT-WISHES-UNKNOWN" "Die Angaben zu den Wünschen der betreuten Person sind nicht belegt." personalWishOpen.findings,
  row "CONNECTED-VOLUNTEER-WISHES-MEETING" "Ein ehrenamtliches Familienmitglied übernimmt die Betreuung. Die betreute Person wünscht ein Anfangsgespräch. Das Vermögensverzeichnis ist weiterhin geschuldet." relative.findings,
  row "PERSONALLY-CONNECTED-VOLUNTEER-SUITABLE-MEETING" "Es besteht eine persönliche Bindung. Ein entsprechender Wunsch der betreuten Person liegt nicht vor. Das Gericht stellt die Eignung eines Anfangsgesprächs für den Fall fest." friend.findings,
  row "VOLUNTEER-WITHOUT-BOND" "Eine ehrenamtliche Betreuung ohne familiäre oder persönliche Bindung wird übernommen." noBond.findings,
  row "PROFESSIONAL-WITH-FAMILIAL-BOND" "Ein Familienmitglied übernimmt die Betreuung im Rahmen seiner beruflichen Tätigkeit." proRelative.findings,
  row "ROLE-ONLY-AT-LATER-DATE" "Ob die Betreuung bereits bei Übernahme ehrenamtlich geführt wurde, lässt sich dem erst später erhobenen Rollenbefund nicht entnehmen." roleAfterStart.findings,
  row "CONNECTION-UNKNOWN" "Eine enge persönliche Bindung ist verneint. Ob ein familiäres Verhältnis besteht, bleibt offen." bondOpen.findings,
  row "ANNUAL-REPORT-PROFESSIONAL" "Der Jahresbericht geht im rechtlich bestimmten Zeitraum ein. Der Betreuer hat die betreffenden Inhalte mit der betreuten Person vor der fertigen Fassung besprochen." annual.findings,
  row "ANNUAL-REPORT-ONLY-DISPATCHED" "Der Jahresbericht wurde abgeschickt. Ein rechtzeitiger Eingang beim Gericht ist offen." annualOnlySent.findings,
  row "ANNUAL-ACTS-BEFORE-APPOINTMENT" "Ein gerichtlich bestimmter Jahresabschnitt beginnt vor der Bestellung. Die vorgelegten Berichts- und Gesprächsvorgänge liegen ebenfalls vor dem Amtsbeginn." beforeOffice.findings,
  row "ANNUAL-DISCUSSION-AFTER-COURT-RECEIPT" "Der Betreuer bespricht den Bericht nach dem belegten Gerichtseingang, noch während des Jahresabschnitts." (discussionAt 100).findings,
  row "ANNUAL-DISCUSSION-AFTER-END-OF-PERIOD" "Das tatsächliche Nachgespräch liegt nach Gerichtseingang und Ende des Jahresabschnitts." (discussionAt 120).findings,
  row "ANNUAL-DISCUSSION-AND-RECEIPT-SAME-TIME" "Besprechung und Gerichtseingang haben dieselbe Zeitmarke. Ihre Reihenfolge ist offen." (discussionAt 96).findings,
  row "ANNUAL-DISCUSSION-WITH-FILING-PENDING" "Der Betreuer hat rechtzeitig besprochen. Der Jahresbericht ist am Stichtag nachweislich noch nicht beim Gericht eingegangen." filingPending.findings,
  row "ANNUAL-DISCUSSION-DESPITE-EXCEPTION" "Der Betreuer hat den Bericht trotz festgestellter gesetzlicher Ausnahme mit der betreuten Person besprochen." discussionDespiteException.findings,
  row "HEALTH-EXCEPTION-DISCUSSION" "Die Besprechung wäre mit erheblichen gesundheitlichen Nachteilen verbunden. Die Pflicht zur Berichterstattung besteht fort." risk.findings,
  row "OBVIOUS-INABILITY-DISCUSSION" "Die betreute Person ist offensichtlich nicht in der Lage, den Jahresbericht zur Kenntnis zu nehmen." cannotRead.findings,
  row "HEALTH-EXCEPTION-OPEN" "Ob die Besprechung erhebliche Gesundheitsnachteile befürchten lässt, bleibt offen." riskOpen.findings,
  row "ANNUAL-REPORT-VOLUNTEER" "Die Betreuung wird ehrenamtlich geführt. Der Bericht enthält die dafür einschlägigen Inhalte." annualVolunteer.findings,
  row "PERSPECTIVE-NOT-DOCUMENTED" "Die Perspektive der betreuten Person ist in der vorgelegten Akte nicht dokumentiert und die Gründe sind offen." annualMissingPerspective.findings,
  row "PERSPECTIVE-NOT-ASCERTAINABLE" "Die Sichtweise ließ sich trotz angemessener Ermittlung nicht feststellen. Der Bericht erklärt das Hindernis." annualPerspectiveExcept.findings,
  row "MEASURES-AGAINST-WILL-OMITTED" "Der Jahresbericht lässt bestätigte Maßnahmen gegen den Willen der betreuten Person aus." annualOmittedCompulsion.findings,
  row "FINAL-REPORT-AFTER-SUCCESSION" "Nach einem Betreuerwechsel berichtet die frühere Betreuerin über die Änderungen seit dem Jahresbericht. Der Schlussbericht legt die noch ausstehende Herausgabe der Unterlagen offen." finalReview.findings,
  row "END-OF-CARE-WITHOUT-SUCCESSION" "Die Betreuung wurde ohne Nachfolgebestellung beendet." noSuccessor.findings,
  row "FINAL-REPORT-BASELINE-UNKNOWN" "Der Wechsel löst die Pflicht aus. Der zeitlich maßgebliche vorherige Jahresbericht ist ungeklärt." baselineOpen.findings,
  row "FINAL-REPORT-NO-PRIOR-ANNUAL" "Der Wechsel findet vor dem ersten Jahresbericht statt. Der Schlussbericht beschreibt nach ausdrücklicher Fallbeurteilung die Änderungen seit Übernahme." noAnnualYet.findings,
  row "HANDOVER-FOR-DIFFERENT-SUCCESSOR" "Der Beleg zum Stand der Herausgabe betrifft eine andere Nachfolgeperson." wrongSuccessor.findings,
  row "FINAL-REPORT-BY-THE-WRONG-PERSON" "Der dokumentierte Versand geht auf den Nachfolger anstelle der bisherigen Betreuerin zurück." finalDispatchedByWrong.findings,
  row "COURT-DEMAND-ANSWERED" "Das Gericht verlangt Auskunft über Amtsführung und wirtschaftliche Verhältnisse. Die Auskunft deckt beide Themen ab." demanded.findings,
  row "NO-COURT-DEMAND" "Die Anfrage stammt von einer Privatperson." askedByStranger.findings,
  row "INCOMPLETE-COURT-REPLY" "Die verlangte Information zu den wirtschaftlichen Verhältnissen fehlt in der Antwort." answerMissingEconomic.findings,
  row "COURT-DEMAND-UNCONFIRMED" "Ein Auskunftsverlangen des zuständigen Gerichts bleibt unbekannt." demandOpen.findings,
  row "SIGNIFICANT-CHANGE-NOTIFIED" "Die wesentliche Änderung wurde vom Betreuer erfahren und dem Gericht unverzüglich mitgeteilt." materialChange.findings,
  row "POSSIBLE-END-OF-CARE-OR-RESERVATION" "Die neuen Umstände ermöglichen nach rechtlicher Prüfung die Aufhebung der Betreuung und des Einwilligungsvorbehalts." canEnd.findings,
  row "POSSIBLE-SCOPE-NARROWING" "Der festgestellte Umstand ermöglicht eine Einschränkung des Aufgabenkreises." narrow.findings,
  row "REQUIRED-SCOPE-EXPANSION" "Der festgestellte Umstand erfordert eine Erweiterung des Aufgabenkreises." broaden.findings,
  row "REQUIRED-ADDITIONAL-CARETAKER" "Der festgestellte Umstand erfordert die Bestellung einer weiteren Betreuungsperson." additional.findings,
  row "REQUIRED-CONSENT-RESERVATION" "Die neue Lage erfordert nach rechtlicher Beurteilung die Anordnung eines Einwilligungsvorbehalts." mustReserve.findings,
  row "PROFESSIONAL-CARE-CAN-BECOME-VOLUNTARY" "Die Betreuung wurde zum Zeitpunkt des Umstands beruflich geführt und kann künftig ehrenamtlich geführt werden." volunteerPossible.findings,
  row "ALREADY-VOLUNTARY" "Beim Eintritt des Umstands wurde die Betreuung bereits ehrenamtlich geführt." alreadyVolunteer.findings,
  row "PROFESSIONAL-STATUS-AT-WRONG-TIME" "Berufliche Betreuung ist allein für einen späteren Zeitpunkt dokumentiert." professionAfterChange.findings,
  row "CHANGE-KNOWLEDGE-TIMING-OPEN" "Der Umstand ist belegt. Wann die betreuende Person von ihm erfuhr, ist offen." unknownKnowledge.findings,
  row "CHANGE-NOTIFIED-LATE" "Die betreuende Person hat die Änderung mitgeteilt. Die Mitteilung ist nach rechtlicher Einordnung verspätet." delayed.findings,
  row "MULTIPLE-INDEPENDENT-NOTIFICATION-GROUNDS" "Die neue Lage ermöglicht eine Einschränkung und erfordert zugleich die Anordnung eines Einwilligungsvorbehalts." multiple.findings]

end Examples

def package : Package := ⟨"adult-care-reports-and-disclosure", "Betreuungsberichte und Auskünfte nach §§ 1863–1864 BGB", Examples.cases⟩

end GermanLegalLean.BGB.AdultCareReportsAndDisclosure
