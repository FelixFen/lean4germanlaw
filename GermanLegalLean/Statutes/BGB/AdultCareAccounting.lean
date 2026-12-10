import GermanLegalLean.Statutes.BGB.AdultCareRelief
import GermanLegalLean.Statutes.BGB.AdultCareJudicialOversight
import GermanLegalLean.Statutes.BGB.AvoidanceGrounds

namespace GermanLegalLean.BGB.AdultCareAccounting

open AdultCareAppointment (CaseRef CaseEvent)
open AdultCareDutiesAndWishes (Matter)
open AdultCareJudicialOversight (OfficeKey)
open AdultCareRelief (ReliefDossier ReliefQuery)
open AdultCareApprovalProcedure (CaseFile before)
open AdultCareDepositBlocking (verifiedAt verifiedEvent)
open AdultCareTransactionApprovals (fact gap report)
open Obligations (Datum)
open KinshipAndParentage (Event)
open AvoidanceGrounds (Moment)

abbrev dutyId := "bgb.1865.1.1.account-to-court-for-assigned-asset-management"
abbrev annualId := "bgb.1865.2.1.render-account-annually"
abbrev yearId := "bgb.1865.2.2.court-determines-accounting-year"
abbrev orderlyId := "bgb.1865.3.1.account-states-ordered-income-and-expense-and-asset-changes"
abbrev arrangementsId := "bgb.1865.3.2.court-determines-details-of-compilation"
abbrev waiveVouchersId := "bgb.1865.3.3.court-may-waive-vouchers-in-suitable-cases"
abbrev selfAdminId := "bgb.1865.3.4.report-residents-own-management-in-assigned-scope"
abbrev residentDeclarationId := "bgb.1865.3.5.prove-notice-by-residents-declaration"
abbrev affidavitId := "bgb.1865.3.5.affidavit-when-residents-declaration-cannot-be-obtained"
abbrev yearlyBooksId := "bgb.1865.4.1.commercial-year-end-account-is-sufficient"
abbrev requestBooksId := "bgb.1865.4.2.court-may-demand-books-and-vouchers"
abbrev verifyId := "bgb.1866.1.1.review-the-account-by-substance-and-arithmetic"
abbrev rectifyId := "bgb.1866.1.1.procure-necessary-correction-and-supplement"
abbrev contestedId := "bgb.1866.2.1.civil-action-remains-open-for-disputed-claims"
abbrev beforeCloseId := "bgb.1866.2.2.action-possible-before-care-ends"

inductive AdministrationKind where
  | soleCaretaker | jointCaretaker | residentAlone | thirdPartyAlone | unknown | disputed
  deriving Repr

def AdministrationKind.caretakerAdministers (kind : AdministrationKind) : Evidence :=
  match kind with
  | .soleCaretaker | .jointCaretaker => .yes
  | .residentAlone | .thirdPartyAlone => .no
  | .unknown => .unknown
  | .disputed => .disputed

structure AccountScope where
  matter : Matter
  portfolio : String
  statement : String
  year : String
  coversAssetsInAssignedScope : Evidence := .unknown
  administration : AdministrationKind := .unknown
  deriving Repr

def AccountScope.office (r : AccountScope) : OfficeKey := OfficeKey.of r.matter.office

def AccountScope.context (r : AccountScope) : CaseRef := r.matter.context

def AccountScope.identified (r : AccountScope) (src : String) : Guard := .all [r.matter.covered src,
  .check "Vermögensbereich, Abrechnung und Rechnungsjahr sind eindeutig bezeichnet"
    (!r.portfolio.isEmpty && !r.statement.isEmpty && !r.year.isEmpty),
  fact src "Der konkret beurteilte Vermögensausschnitt liegt im gerichtlich zugewiesenen Aufgabenkreis" r.coversAssetsInAssignedScope]

def AccountScope.reliefQuery (r : AccountScope) : ReliefQuery :=
  ⟨r.matter,⟨.accountToCourt,r.portfolio,r.statement,r.year⟩⟩

def AccountScope.duty (r : AccountScope) (relief : ReliefDossier) : Guard := .all [r.identified dutyId,
  fact dutyId "Der Betreuer verwaltet oder mitverwaltet das konkret beurteilte Vermögen" r.administration.caretakerAdministers,
  .deny (relief.applies r.reliefQuery)]

def AccountScope.caretakerAct (r : AccountScope) (e : CaseEvent) (subject recipient src label : String) : Guard := .all [
  (verifiedEvent e).forSubject r.context r.office.holder subject src label r.context.asOf,e.forRecipient recipient src,
  before src "Die Handlung fällt nach den nachgewiesenen Beginn der konkreten Bestellung"
    r.matter.office.effectTime (verifiedAt e)]

structure CourtRecord where
  office : OfficeKey
  statement : String
  year : String
  reference : String
  issued : CaseEvent := {}
  effective : CaseEvent := {}
  legallyOperative : Evidence := .unknown
  deriving Repr

def CourtRecord.inForce (f : CourtRecord) (r : AccountScope) (src : String) : Guard :=
  if f.office != r.office || f.statement != r.statement || f.year != r.year || f.reference.isEmpty then
    gap src "Die gerichtliche Anordnung betrifft genau die Bestellung, Rechnung und das Jahr"
  else .all [r.identified src,
    (verifiedEvent f.issued).forSubject r.context r.office.court f.reference src "Das zuständige Gericht hat den Beschluss erlassen" r.context.asOf,
    (verifiedEvent f.effective).forSubject r.context r.office.court f.reference src "Der genau bezeichnete Beschluss ist bekanntgegeben und wirksam" r.context.asOf,
    f.effective.forRecipient r.office.holder src,
    before src "Der Erlass liegt beim oder vor dem Wirksamwerden" (verifiedAt f.issued) (verifiedAt f.effective) true,
    fact src "Die gerichtliche Anordnung ist für den bezeichneten Umfang rechtlich wirksam" f.legallyOperative]

inductive ReportingSpan where
  | fullYear
  | shortYear (reason : String) (legallyApplicable : Evidence)
  | unknown | disputed
  deriving Repr

structure ReportingCalendar where
  firstDay : Deadlines.Date
  firstExcludedDay : Deadlines.Date
  span : ReportingSpan
  deriving Repr

def ReportingCalendar.establish (c : ReportingCalendar) (start finish : Option Tick) : Guard :=
  let annualEnd := (Deadlines.evaluate .courtOrder (.period c.firstDay .dayStart (.years 1) .other)).firstAfter?
  match start,finish,(⟨c.firstDay,0⟩ : Moment).tick?,(⟨c.firstExcludedDay,0⟩ : Moment).tick?,annualEnd with
  | some a,some b,some da,some db,some fullEnd =>
    if a != da || b != db then
      fact yearId "Die belegten Kalenderdaten und Zeitmarken des Rechnungsjahres widersprechen einander" .disputed
    else .all [.check "Der gerichtlich bestimmte Abschnitt hat geordneten Anfang und Ende" (a < b),
      match c.span with
      | .fullYear => .check
          s!"Das Rechnungsjahr ab {Deadlines.dateText c.firstDay} hat den erwarteten ersten ausgeschlossenen Tag {Deadlines.dateText fullEnd}"
          (c.firstExcludedDay == fullEnd)
      | .shortYear reason lawful => .all [
          .check "Das Rumpfrechnungsjahr ist kürzer als ein volles Rechnungsjahr und sein Grund ist bezeichnet"
            ((compare c.firstExcludedDay fullEnd).isLT && !reason.isEmpty),
          fact yearId ("Das verkürzte Rechnungsjahr ist mit diesem Grund rechtlich einschlägig · " ++ reason) lawful]
      | .unknown => gap yearId "Volles Rechnungsjahr oder rechtlich zulässiges Rumpfrechnungsjahr ist eingeordnet"
      | .disputed => fact yearId "Rechtliche Einordnung des Rechnungsjahres ist streitig" .disputed]
  | _,_,_,_,_ => gap yearId "Kalendertage und Zeitmarken des Rechnungsjahres sind bestimmt und darstellbar"

structure AccountYear where
  determinedBy : CourtRecord
  firstIncluded : Option Tick
  firstOutside : Option Tick
  firstLateForFiling : Option Tick
  annualPeriodLegallyDetermined : Evidence := .unknown
  filingDeadlineLegallyDetermined : Evidence := .unknown
  calendar : Option ReportingCalendar := none
  deriving Repr

def AccountYear.applies (f : AccountYear) (r : AccountScope) : Guard := .all [f.determinedBy.inForce r yearId,
  fact yearId "Das rechtliche Rechnungsjahr ist für genau diese Rechnung bestimmt" f.annualPeriodLegallyDetermined,
  f.calendar.map (·.establish f.firstIncluded f.firstOutside) |>.getD
    (gap yearId "Rechnungsjahr mit Anfang, Ende und Einordnung als volles Jahr oder Rumpfjahr ist nachgewiesen")]

def AccountYear.afterPeriod (f : AccountYear) (filed : CaseEvent) : Guard :=
  before annualId "Der Jahresabschluss ist dem Gericht ab dem ersten Tag außerhalb des Rechnungsjahres zugegangen"
    f.firstOutside (verifiedAt filed) true

def AccountYear.filingInTime (f : AccountYear) (filed : CaseEvent) : Guard := .all [
  f.afterPeriod filed,
  fact annualId "Die Frist für Einreichung der Jahresrechnung ist rechtlich bestimmt" f.filingDeadlineLegallyDetermined,
  match f.firstLateForFiling,verifiedAt filed with
  | some cutoff,some received => .check "Die Abrechnung ging vor Ablauf der Einreichungsfrist ein" (received < cutoff)
  | _,_ => gap annualId "Einreichungszeitpunkt und Fristende sind festgestellt"]

inductive CashFlow where
  | incoming | outgoing
  deriving BEq, Repr

structure MoneyLine where
  reference : String
  account : String
  portfolio : String
  whenRecorded : Event := {}
  kind : CashFlow
  cents : Datum Nat := .unknown
  actuallyOccurredUnderThisAdministration : Evidence := .unknown
  deriving Repr

def MoneyLine.boundTo (f : MoneyLine) (r : AccountScope) (y : AccountYear) (src : String) : Guard :=
  if f.portfolio != r.portfolio || f.account.isEmpty || f.reference.isEmpty then
    gap src "Buchung betrifft den genau bezeichneten Vermögensausschnitt und ein bestimmtes Konto"
  else .all [f.whenRecorded.byCutoff src "Die Buchung ist im Prüfzeitraum tatsächlich erfolgt" r.context.asOf,
    fact src "Die Buchung ist für die Verwaltung dieses Betreuers tatsächlich erfasst" f.actuallyOccurredUnderThisAdministration,
    f.cents.checked "Der Betrag dieser Buchung in Eurocent ist belegt" [src] (fun n => .check "Ein gebuchter Geldfluss hat einen positiven Betrag" (0 < n)),
    match f.whenRecorded.occurred,f.whenRecorded.time,r.matter.office.effectTime,y.firstIncluded,y.firstOutside with
    | .yes,some t,some appointed,some start,some stop => .all [
      before src "Die konkrete Verwaltungsbewegung liegt nach Beginn der Bestellung" (some appointed) (some t),
      .check "Die Buchung liegt im bezeichneten Rechnungsjahr" (start ≤ t && t < stop)]
    | _,_,_,_,_ => gap src "Buchungszeitpunkt und Beginn der laufenden Bestellung sind für dieses Rechnungsjahr eingeordnet"]

inductive AssetDirection where
  | added | removed
  deriving Repr

structure AssetMovement where
  movement : String
  asset : String
  portfolio : String
  direction : AssetDirection
  whenMoved : Event
  legallyQualifiesAsChange : Evidence := .unknown
  deriving Repr

structure Ledger where
  scope : OfficeKey
  statement : String
  year : String
  portfolio : String
  lines : List MoneyLine
  otherMovements : List AssetMovement := []
  openingCash : Datum Nat := .unknown
  closingCash : Datum Nat := .unknown
  accountExactlyCoversAllInflowsOutflows : Evidence := .unknown
  assetChangesDisclosed : Evidence := .unknown
  orderlyForThisCase : Evidence := .unknown
  deriving Repr

def Ledger.matches (l : Ledger) (r : AccountScope) (src : String) : Guard :=
  if l.scope == r.office && l.statement == r.statement && l.year == r.year && l.portfolio == r.portfolio then .top
  else gap src "Die Rechnungsdaten gehören zur genau bezeichneten Bestellung, Rechnung, verwalteten Position und Periode"

def Ledger.cashTotal (l : Ledger) (k : CashFlow) : Option Nat :=
  (l.lines.filter fun line => line.kind == k).foldl (fun total line => do
    let sum ← total
    let amount ← line.cents.value?
    pure (sum + amount)) (some 0)

def Ledger.moneyCertified (l : Ledger) (r : AccountScope) (y : AccountYear) (src : String) : Guard :=
  let references := l.lines.map (·.reference)
  .all [l.matches r src,
    if references.length == references.eraseDups.length then .top
    else fact src "Mehrere Buchungen beanspruchen dieselbe Kennung" .disputed,
    fact src "Die Einnahmen und Ausgaben des geprüften Bereichs sind vollständig erfasst" l.accountExactlyCoversAllInflowsOutflows,
    Guard.all (l.lines.map (·.boundTo r y src))]

def Ledger.balanceCheck (l : Ledger) (r : AccountScope) (y : AccountYear) (expectBalance : Bool) : Guard := .all [l.moneyCertified r y verifyId,
  l.openingCash.checked "Anfangsbestand dieser Konten ist belegt" [verifyId] fun initial =>
    l.closingCash.checked "Schlussbestand derselben Konten ist belegt" [verifyId] fun final =>
      match l.cashTotal .incoming,l.cashTotal .outgoing with
      | some income,some expenses =>
        let balanced := initial + income == final + expenses
        .check (if expectBalance then "Anfangsbestand plus Einnahmen entspricht Schlussbestand plus Ausgaben"
          else "Belegte Geldbeträge haben eine rechnerische Differenz") (balanced == expectBalance)
      | _,_ => gap verifyId "Sämtliche zur Abstimmung benötigten Geldbeträge sind belegt"]

def Ledger.balances (l : Ledger) (r : AccountScope) (y : AccountYear) : Guard := l.balanceCheck r y true

def Ledger.ordinaryContents (l : Ledger) (r : AccountScope) (y : AccountYear) : Guard :=
  let refs := l.otherMovements.map (·.movement)
  .all [l.moneyCertified r y orderlyId,
    fact orderlyId "Zusammenstellung der Einnahmen und Ausgaben ist für diese Rechnung geordnet" l.orderlyForThisCase,
    fact orderlyId "Die Rechnung gibt im geprüften Umfang Auskunft über Zu- und Abgang des verwalteten Vermögens" l.assetChangesDisclosed,
    if refs.length == refs.eraseDups.length then .top else fact orderlyId "Mehrere Vermögensbewegungen haben dieselbe Kennung" .disputed,
    Guard.all (l.otherMovements.map fun mov => .all [
      .check "Eine benannte Vermögensposition ist dem genauen Verwaltungsumfang zugeordnet"
        (mov.portfolio == r.portfolio && !mov.asset.isEmpty && !mov.movement.isEmpty),
      mov.whenMoved.byCutoff orderlyId "Zu- oder Abgang ist tatsächlich eingetreten" r.context.asOf,
      (match mov.whenMoved.occurred,mov.whenMoved.time,r.matter.office.effectTime,y.firstIncluded,y.firstOutside with
      | .yes,some t,some appoint,some start,some stop => .all [
        before orderlyId "Vermögensbewegung liegt nach Beginn der konkret beurteilten Bestellung" (some appoint) (some t),
        .check "Vermögensbewegung liegt im bezeichneten Rechnungsjahr" (start ≤ t && t < stop)]
      | _,_,_,_,_ => gap orderlyId "Zeitlicher Bezug der konkreten Vermögensbewegung ist bekannt"),
      fact orderlyId "Zu- oder Abgang dieser Vermögensposition ist rechtlich eingeordnet" mov.legallyQualifiesAsChange])]

inductive PresentationMethod where
  | chronological | groupedByAccount | bespoke (particularity : String) (compliance : Evidence)
  deriving Repr

structure PresentationOrder where
  court : CourtRecord
  method : PresentationMethod
  instructsJustThisCompilation : Evidence := .unknown
  deriving Repr

def PresentationOrder.covers (f : PresentationOrder) (r : AccountScope) : Guard := .all [f.court.inForce r arrangementsId,
  fact arrangementsId "Die gerichtliche Vorgabe regelt Einzelheiten der vorgesehenen Zusammenstellung" f.instructsJustThisCompilation]

private def accountRuns (tags : List String) : List String :=
  tags.foldr (fun tag groups => if groups.head? == some tag then groups else tag :: groups) []

def PresentationOrder.satisfied (f : PresentationOrder) (r : AccountScope) (l : Ledger) (y : AccountYear) : Guard := .all [
  f.covers r,l.moneyCertified r y arrangementsId,
  match f.method with
  | .chronological =>
    let times := l.lines.filterMap (·.whenRecorded.time)
    .check "Die Zeitpunkte sind vollständig und chronologisch geordnet"
      (times.length == l.lines.length && (List.zip times (times.drop 1)).all (fun (a,b) => a ≤ b))
  | .groupedByAccount =>
    let runs := accountRuns (l.lines.map (·.account))
    .check "Die Buchungen jedes Kontos bilden eine zusammenhängende Gruppe" (runs.length == runs.eraseDups.length)
  | .bespoke text complies => .all [.check "Die geprüfte Vorgabe ist konkret bezeichnet" !text.isEmpty,
    fact arrangementsId "Die Rechnung entspricht der genau bezeichneten Vorgabe im geprüften Umfang" complies]]

structure VoucherWaiver where
  court : CourtRecord
  waivedEntries : List String
  suitableCase : Evidence := .unknown
  waivesTheListedRequirements : Evidence := .unknown
  deriving Repr

def VoucherWaiver.authorized (f : VoucherWaiver) (r : AccountScope) (line : MoneyLine) (y : AccountYear) : Guard := .all [
  r.identified waiveVouchersId,line.boundTo r y waiveVouchersId,
  fact waiveVouchersId "Für die konkrete vorzulegende Urkunde liegt ein zum Verzicht geeigneter Fall vor" f.suitableCase]

def VoucherWaiver.applies (f : VoucherWaiver) (r : AccountScope) (line : MoneyLine) : Guard := .all [f.court.inForce r waiveVouchersId,
  .check "Genau die bezeichnete Buchung ist vom wirksamen Verzicht erfasst" (f.waivedEntries.contains line.reference),
  fact waiveVouchersId "Der Beschluss verzichtet genau im bezeichneten Umfang auf die Vorlage" f.waivesTheListedRequirements]

structure Filing where
  received : CaseEvent
  accountingYear : String
  relatesToThisAccount : Evidence := .unknown
  deriving Repr

def Filing.proved (f : Filing) (r : AccountScope) : Guard := .all [
  r.caretakerAct f.received r.statement r.office.court annualId "Der Eingang der Rechnung beim zuständigen Gericht ist belegt",
  .check "Eingegangene Rechnung betrifft das bezeichnete Rechnungsjahr" (f.accountingYear == r.year),
  fact annualId "Die Eingangsakte enthält genau die bezeichnete Rechnung" f.relatesToThisAccount]

structure AccountsReview where
  scope : AccountScope
  relief : ReliefDossier
  accountingYear : CaseFile AccountYear := .unknown
  ordinary : Option Ledger := none
  received : CaseFile Filing := .unknown
  arrangements : CaseFile PresentationOrder := .unknown
  ordinarySollException : Evidence := .unknown
  deriving Repr

def AccountsReview.owed (r : AccountsReview) : Guard := r.scope.duty r.relief

def AccountsReview.yearDefined (r : AccountsReview) : Guard := .all [r.owed,
  r.accountingYear.check yearId "Das zuständige Gericht hat das Rechnungsjahr bestimmt" (·.applies r.scope)]

def AccountsReview.filingRecorded (r : AccountsReview) : Guard := .all [r.scope.identified annualId,
  r.received.check annualId "Das Betreuungsgericht hat die bezeichnete Rechnung erhalten" (·.proved r.scope)]

def AccountsReview.filingAfterPeriod (r : AccountsReview) : Guard := .all [r.filingRecorded,r.yearDefined,
  match r.accountingYear.data?,r.received.data? with
  | some y,some f => y.afterPeriod f.received
  | _,_ => gap annualId "Abschluss der Periode und Eingang der Rechnung sind zeitlich zugeordnet"]

def AccountsReview.timelyFiled (r : AccountsReview) : Guard := .all [r.owed,r.yearDefined,r.filingRecorded,
  match r.accountingYear.data?,r.received.data? with
  | some y,some f => y.filingInTime f.received
  | _,_ => gap annualId "Vorgegebenes Rechnungsjahr und Eingang der Rechnung sind zeitlich genau eingeordnet"]

def AccountsReview.ordinarySoll (r : AccountsReview) : Guard := .all [r.owed,r.yearDefined,
  .deny (fact orderlyId "Ein rechtlicher Grund erlaubt eine Abweichung von der gesetzlichen Sollform" r.ordinarySollException)]

def AccountsReview.ordinaryProvided (r : AccountsReview) : Guard := .all [r.ordinarySoll,r.filingAfterPeriod,
  match r.ordinary,r.accountingYear.data? with
  | some l,some y => l.ordinaryContents r.scope y
  | _,_ => gap orderlyId "Die ordentliche Rechnung mit Einnahmen, Ausgaben und Vermögensbewegungen ist vorgelegt"]

def AccountsReview.arrangementsOrdered (r : AccountsReview) : Guard := .all [r.owed,r.yearDefined,
  r.arrangements.check arrangementsId "Das Gericht hat die konkrete Zusammenstellung näher bestimmt" (·.covers r.scope)]

def AccountsReview.arrangementsMet (r : AccountsReview) : Guard := .all [r.arrangementsOrdered,r.filingAfterPeriod,
  match r.arrangements.data?,r.ordinary,r.accountingYear.data? with
  | some f,some l,some y => f.satisfied r.scope l y
  | _,_,_ => gap arrangementsId "Vorgabe, Zusammenstellung und Rechnungsjahr sind genau zugeordnet"]

structure VoucherReview where
  accounts : AccountsReview
  entry : MoneyLine
  coveredVoucherRequired : Evidence := .unknown
  waiver : CaseFile VoucherWaiver := .unknown
  voucher : CaseFile CaseEvent := .unknown
  exactVoucherForEntry : Evidence := .unknown
  deriving Repr

def VoucherReview.basis (r : VoucherReview) : Guard := .all [r.accounts.owed,r.accounts.yearDefined,
  match r.accounts.ordinary,r.accounts.accountingYear.data? with
  | some l,some y => .all [l.matches r.accounts.scope waiveVouchersId,r.entry.boundTo r.accounts.scope y waiveVouchersId,
    match l.lines.filter (·.reference == r.entry.reference) with
    | [line] => .all [line.boundTo r.accounts.scope y waiveVouchersId,
      if line.portfolio == r.entry.portfolio && line.account == r.entry.account && line.kind == r.entry.kind &&
        line.whenRecorded.time == r.entry.whenRecorded.time && line.cents.value? == r.entry.cents.value? then .top
      else fact waiveVouchersId "Einzelbeleg und Rechnungsakte geben verschiedene Merkmale für dieselbe Buchung an" .disputed]
    | [] => gap waiveVouchersId "Eine zur Belegprüfung passend bezeichnete Buchung ist in der Abrechnung enthalten"
    | _ => fact waiveVouchersId "Mehrere Buchungen verwenden dieselbe Belegzuordnung" .disputed]
  | _,_ => gap waiveVouchersId "Unterlagen zu einer Buchung der konkret geprüften Jahresrechnung sind eingeordnet",
  fact waiveVouchersId "Für genau diese Buchung ist grundsätzlich eine Rechnungsunterlage vorzulegen" r.coveredVoucherRequired]

def VoucherReview.mayWaive (r : VoucherReview) : Guard := .all [r.basis,
  match r.waiver.data?,r.accounts.accountingYear.data? with
  | some w,some y => w.authorized r.accounts.scope r.entry y
  | _,_ => gap waiveVouchersId "Die Eignung des genauen Falls für einen Verzicht ist geprüft"]

def VoucherReview.waived (r : VoucherReview) : Guard := .all [r.basis,
  r.waiver.check waiveVouchersId "Ein wirksamer Verzicht auf genau diese Urkunde ist belegt" (·.applies r.accounts.scope r.entry)]

def VoucherReview.owed (r : VoucherReview) : Guard := .all [r.basis,.deny r.waived]

def VoucherReview.provided (r : VoucherReview) : Guard := .all [r.owed,
  r.voucher.check waiveVouchersId "Vorgelegte Urkunde belegt die genau erfasste Buchung" fun e => .all [
    r.accounts.scope.caretakerAct e r.entry.reference r.accounts.scope.office.court waiveVouchersId "Zugeordnete Unterlage wurde dem Gericht vorgelegt",
    fact waiveVouchersId "Die Urkunde betrifft tatsächlich die Zahlung derselben Parteien und in der erfassten Höhe" r.exactVoucherForEntry]]

structure ResidentManagement where
  accounts : AccountsReview
  part : String
  notification : String
  partWithinAssignedAssetScope : Evidence := .unknown
  residentActuallyManagesPartAlone : Evidence := .unknown
  observed : CaseEvent := {}
  disclosed : CaseFile CaseEvent := .unknown
  accuratelyReportedPart : Evidence := .unknown
  deriving Repr

def ResidentManagement.inScope (r : ResidentManagement) : Guard :=
  let scope := r.accounts.scope
  .all [scope.identified selfAdminId,
    .check "Eigenverwaltete Position und ihre Mitteilung sind eigenständig bezeichnet" (!r.part.isEmpty && !r.notification.isEmpty),
    fact selfAdminId "Die Position gehört zum vermögensrechtlich übertragenen Aufgabenkreis" r.partWithinAssignedAssetScope,
    fact selfAdminId "Die betreute Person verwaltet den ausgewiesenen Teil selbst" r.residentActuallyManagesPartAlone,
    (verifiedEvent r.observed).forSubject scope.context scope.context.person r.part selfAdminId
      "Eigenverwaltung der konkreten Position ist festgehalten" scope.context.asOf,
    before selfAdminId "Die der Rechnung zugeordnete Eigenverwaltung betrifft die laufende Bestellung"
      scope.matter.office.effectTime (verifiedAt r.observed)]

def ResidentManagement.noticeOwed (r : ResidentManagement) : Guard :=
  .all [r.inScope,.deny (r.accounts.relief.applies r.accounts.scope.reliefQuery)]

def ResidentManagement.notified (r : ResidentManagement) : Guard := .all [r.noticeOwed,
  r.disclosed.check selfAdminId "Der Betreuer hat die konkrete Eigenverwaltung dem Gericht mitgeteilt" fun sent => .all [
    r.accounts.scope.caretakerAct sent r.notification r.accounts.scope.office.court selfAdminId "Mitteilung über Eigenverwaltung ist beim Gericht belegt",
    before selfAdminId "Mitteilung folgt dem der Eigenverwaltung zugeordneten Tatsachenbefund" (verifiedAt r.observed) (verifiedAt sent) true,
    fact selfAdminId "Die Mitteilung bezeichnet genau den tatsächlich selbst verwalteten Vermögensteil" r.accuratelyReportedPart]]

structure ResidentDeclaration where
  managementNotice : String
  assetPart : String
  declared : CaseEvent := {}
  submitted : CaseEvent := {}
  actuallyConfirmsTruthOfThisDisclosure : Evidence := .unknown
  deriving Repr

def ResidentDeclaration.proves (f : ResidentDeclaration) (r : ResidentManagement) : Guard :=
  let scope := r.accounts.scope
  if f.managementNotice != r.notification || f.assetPart != r.part then
    gap residentDeclarationId "Erklärung bestätigt genau den Teil der Eigenverwaltung aus der Mitteilung"
  else .all [
    (verifiedEvent f.declared).forSubject scope.context scope.context.person r.notification residentDeclarationId
      "Die tatsächlich abgegebene Erklärung stammt von der betreuten Person" scope.context.asOf,
    .any [f.declared.forRecipient scope.office.holder residentDeclarationId,f.declared.forRecipient scope.office.court residentDeclarationId],
    before residentDeclarationId "Die Erklärung bezieht sich auf die bereits erfasste tatsächliche Eigenverwaltung"
      (verifiedAt r.observed) (verifiedAt f.declared) true,
    scope.caretakerAct f.submitted r.notification scope.office.court residentDeclarationId "Die einschlägige Erklärung ist dem Gericht vorgelegt",
    before residentDeclarationId "Die Erklärung liegt vor ihrer Vorlage beim Gericht" (verifiedAt f.declared) (verifiedAt f.submitted),
    fact residentDeclarationId "Die Erklärung bestätigt die Richtigkeit der genau zugeordneten Angaben" f.actuallyConfirmsTruthOfThisDisclosure]

structure Affidavit where
  managementNotice : String
  assetPart : String
  declaration : CaseEvent := {}
  legallySufficientAssuranceInLieuOfOath : Evidence := .unknown
  affirmsTruthOfThisDisclosure : Evidence := .unknown
  deriving Repr

def Affidavit.proves (f : Affidavit) (r : ResidentManagement) : Guard :=
  if f.managementNotice != r.notification || f.assetPart != r.part then
    gap affidavitId "Versicherung betrifft genau die Mitteilung und den bezeichneten Teil der Eigenverwaltung"
  else .all [r.accounts.scope.caretakerAct f.declaration r.notification r.accounts.scope.office.court affidavitId
    "Der Betreuer hat die betreffende Versicherung gegenüber dem zuständigen Gericht abgegeben",
    before affidavitId "Die Versicherung betrifft den bereits erfassten Befund der Eigenverwaltung"
      (verifiedAt r.observed) (verifiedAt f.declaration) true,
    fact affidavitId "Die Erklärung ist in diesem Verfahren als Versicherung an Eides statt rechtlich wirksam" f.legallySufficientAssuranceInLieuOfOath,
    fact affidavitId "Die Erklärung versichert die Richtigkeit derselben Angaben" f.affirmsTruthOfThisDisclosure]

structure ProofOfSelfManagement where
  management : ResidentManagement
  declaration : CaseFile ResidentDeclaration := .unknown
  declarationObtainable : Evidence := .unknown
  substitute : CaseFile Affidavit := .unknown
  deriving Repr

def ProofOfSelfManagement.byResident (r : ProofOfSelfManagement) : Guard := .all [r.management.notified,
  r.declaration.check residentDeclarationId "Der Betreute hat die Richtigkeit der Mitteilung erklärt" (·.proves r.management)]

def ProofOfSelfManagement.fallbackAllowed (r : ProofOfSelfManagement) : Guard := .all [r.management.notified,
  if r.declarationObtainable == .no && r.byResident.established then
    fact affidavitId "Die belegte Erklärung widerspricht dem Befund, sie lasse sich nicht beibringen" .disputed
  else .deny (fact affidavitId "Eine einschlägige Erklärung des Betreuten kann beigebracht werden" r.declarationObtainable)]

def ProofOfSelfManagement.byAffidavit (r : ProofOfSelfManagement) : Guard := .all [r.fallbackAllowed,
  r.substitute.check affidavitId "Der Betreuer hat die fehlende Erklärung wirksam durch eine Versicherung ersetzt" (·.proves r.management)]

structure BusinessYearEnd where
  office : OfficeKey
  year : String
  statement : String
  portfolio : String
  business : String
  operatedByResident : Evidence := .unknown
  commercialBooks : Evidence := .unknown
  calculatedFromThoseBooks : Evidence := .unknown
  accountsForEntireRequiredBusiness : Evidence := .unknown
  deriving Repr

def BusinessYearEnd.qualifies (f : BusinessYearEnd) (r : AccountScope) : Guard :=
  if f.office != r.office || f.year != r.year || f.statement != r.statement || f.portfolio != r.portfolio || f.business.isEmpty then
    gap yearlyBooksId "Jahresabschluss betrifft dasselbe Erwerbsgeschäft, dieselbe Bestellung und Abrechnung"
  else .all [
    fact yearlyBooksId "Die betreute Person betreibt das konkret erfasste Erwerbsgeschäft" f.operatedByResident,
    fact yearlyBooksId "Für dieses Erwerbsgeschäft wird kaufmännisch Buch geführt" f.commercialBooks,
    fact yearlyBooksId "Der konkrete Jahresabschluss ist aus genau diesen Büchern gezogen" f.calculatedFromThoseBooks,
    fact yearlyBooksId "Der Abschluss erfasst das gesamte in diesem Ausschnitt rechnungspflichtige Erwerbsgeschäft" f.accountsForEntireRequiredBusiness]

structure BooksOrder where
  court : CourtRecord
  business : String
  demandsCommercialBooks : Evidence := .unknown
  demandsFurtherVouchers : Evidence := .unknown
  madeAConcreteDemandForThisBusiness : Evidence := .unknown
  deriving Repr

def BooksOrder.matches (f : BooksOrder) (r : AccountScope) (b : BusinessYearEnd) : Guard :=
  if f.business != b.business then gap requestBooksId "Vorlageverlangen bezieht sich auf das für die Rechnung maßgebliche Erwerbsgeschäft"
  else .all [f.court.inForce r requestBooksId,
    fact requestBooksId "Beschluss enthält ein wirksames konkretes Verlangen nach Buchungsunterlagen" f.madeAConcreteDemandForThisBusiness,
    .any [fact requestBooksId "Das Gericht verlangt die Bücher für dieses Geschäft" f.demandsCommercialBooks,
      fact requestBooksId "Das Gericht verlangt sonstige Belege für dieses Geschäft" f.demandsFurtherVouchers]]

structure BusinessAccountsReview where
  accounts : AccountsReview
  closing : BusinessYearEnd
  booksOrder : CaseFile BooksOrder := .unknown
  response : CaseFile CaseEvent := .unknown
  exactlyTheRequestedBooksAndVouchers : Evidence := .unknown
  deriving Repr

def BusinessAccountsReview.acceptable (r : BusinessAccountsReview) : Guard := .all [r.accounts.owed,r.accounts.yearDefined,
  r.closing.qualifies r.accounts.scope]

def BusinessAccountsReview.sufficientWhenSubmitted (r : BusinessAccountsReview) : Guard := .all [
  r.acceptable,r.accounts.filingAfterPeriod]

def BusinessAccountsReview.stillNeedsOrdinaryForm (r : BusinessAccountsReview) : Guard := .all [
  r.accounts.ordinarySoll,.deny r.sufficientWhenSubmitted]

def BusinessAccountsReview.mayDemandBooks (r : BusinessAccountsReview) : Guard := r.sufficientWhenSubmitted

def BusinessAccountsReview.demanded (r : BusinessAccountsReview) : Guard := .all [r.mayDemandBooks,
  r.booksOrder.check requestBooksId "Gericht hat zu diesem Jahresabschluss Bücher oder sonstige Belege verlangt"
    (·.matches r.accounts.scope r.closing)]

def BusinessAccountsReview.produced (r : BusinessAccountsReview) : Guard := .all [r.demanded,
  r.response.check requestBooksId "Betreuer hat die konkret verlangten Bücher oder Belege vorgelegt" fun produced =>
    match r.booksOrder.data? with
    | some order => .all [
      r.accounts.scope.caretakerAct produced order.court.reference r.accounts.scope.office.court requestBooksId
        "Nachweise sind beim Gericht aufgrund dieser Anordnung belegt",
      before requestBooksId "Vorlage erfolgt nach Wirksamwerden des konkreten Verlangens"
        (verifiedAt order.court.effective) (verifiedAt produced),
      fact requestBooksId "Genau die bezeichneten Bücher oder weiteren Unterlagen sind vollständig vorgelegt" r.exactlyTheRequestedBooksAndVouchers]
    | none => gap requestBooksId "Vorlage ist dem genau bezeichneten Verlangen zugeordnet"]

inductive Remedy where
  | correction | supplement
  deriving BEq, Repr

def Remedy.description : Remedy → String
  | .correction => "Berichtigung"
  | .supplement => "Ergänzung"

structure AuditReview where
  accounts : AccountsReview
  inspection : CaseFile CaseEvent := .unknown
  courtReviewedArithmetic : Evidence := .unknown
  courtReviewedSubstance : Evidence := .unknown
  requireFurtherCorrection : Evidence := .unknown
  requireSupplement : Evidence := .unknown
  deriving Repr

def AuditReview.owed (r : AuditReview) : Guard := r.accounts.filingRecorded

def AuditReview.inspected (r : AuditReview) (assessment : Evidence) (what : String) : Guard := .all [r.owed,
  r.inspection.check verifyId "Gericht hat die genau bezeichnete Rechnung geprüft" fun e => .all [
    (verifiedEvent e).forSubject r.accounts.scope.context r.accounts.scope.office.court r.accounts.scope.statement verifyId
      "Prüfhandlung des zuständigen Gerichts ist für dieselbe Rechnung belegt" r.accounts.scope.context.asOf,
    before verifyId "Gerichtliche Prüfung folgt dem Eingang der Rechnung"
      (r.accounts.received.data?.bind (verifiedAt ·.received)) (verifiedAt e),
    fact verifyId what assessment]]

def AuditReview.byArithmetic (r : AuditReview) : Guard := r.inspected r.courtReviewedArithmetic
  "Gericht überprüft die Rechnung auf rechnerische Richtigkeit"

def AuditReview.bySubstance (r : AuditReview) : Guard := r.inspected r.courtReviewedSubstance
  "Gericht überprüft die Rechnung in der Sache"

def AuditReview.reconcileSubmittedLedger (r : AuditReview) (expectBalance : Bool) : Guard := .all [r.owed,
  match r.accounts.ordinary,r.accounts.accountingYear.data? with
  | some ledger,some year => .all [
    ledger.balanceCheck r.accounts.scope year expectBalance,
    .all (ledger.lines.map fun line =>
      let bookedAt := if line.whenRecorded.occurred == .yes && line.actuallyOccurredUnderThisAdministration == .yes
        then line.whenRecorded.time else none
      before verifyId "Eine erfasste tatsächliche Buchung liegt beim oder vor Eingang der konkreten Abrechnung"
        bookedAt (r.accounts.received.data?.bind (verifiedAt ·.received)) true)]
  | _,_ => gap verifyId "Rechnerisch überprüfbarer Ausschnitt und Rechnungsjahr liegen vor"]

def AuditReview.ledgerBalanced (r : AuditReview) : Guard := r.reconcileSubmittedLedger true

def AuditReview.knownImbalance (r : AuditReview) : Guard := r.reconcileSubmittedLedger false

def AuditReview.needed (r : AuditReview) (kind : Remedy) : Guard := .all [r.owed,
  match kind with
  | .correction => .any [r.knownImbalance,fact rectifyId "Eine weitere Berichtigung dieser Rechnung ist erforderlich" r.requireFurtherCorrection]
  | .supplement => fact rectifyId "Eine Ergänzung dieser Rechnung um erforderliche Angaben ist nötig" r.requireSupplement]

structure RemedialRequest where
  audit : AuditReview
  remedy : Remedy
  direction : CaseFile CourtRecord := .unknown
  pertinentToThisRemedy : Evidence := .unknown
  receivedRepair : CaseFile CaseEvent := .unknown
  actuallyRemediesProblem : Evidence := .unknown
  deriving Repr

def RemedialRequest.directed (r : RemedialRequest) : Guard := .all [r.audit.needed r.remedy,
  r.direction.check rectifyId "Das Gericht hat dieselbe Berichtigung oder Ergänzung vom Betreuer veranlasst" fun d => .all [
    d.inForce r.audit.accounts.scope rectifyId,
    before rectifyId "Die Aufforderung erging nach Eingang der geprüften Rechnung"
      (r.audit.accounts.received.data?.bind (verifiedAt ·.received)) (verifiedAt d.issued),
    fact rectifyId "Die gerichtliche Aufforderung betrifft den genau festgestellten Mangel" r.pertinentToThisRemedy]]

def RemedialRequest.procured (r : RemedialRequest) : Guard := .all [r.directed,
  r.receivedRepair.check rectifyId "Der Betreuer hat die verlangte Änderung derselben Rechnung vorgelegt" fun received =>
    match r.direction.data? with
    | some d => .all [
      r.audit.accounts.scope.caretakerAct received d.reference r.audit.accounts.scope.office.court rectifyId "Berichtigung oder Ergänzung ist durch den Betreuer eingereicht",
      before rectifyId "Änderung erfolgt nach Wirksamwerden der gerichtlichen Aufforderung" (verifiedAt d.effective) (verifiedAt received),
      fact rectifyId "Die eingereichte Änderung behebt den bezeichneten Mangel im verlangten Umfang" r.actuallyRemediesProblem]
    | none => gap rectifyId "Berichtigung oder Ergänzung ist genau der gerichtlichen Aufforderung zugeordnet"]

structure DisputedClaim where
  caseRef : CaseRef
  office : OfficeKey
  id : String
  claimant : String
  opponent : String
  materialClaimRemainsDisputed : Evidence := .unknown
  careOngoingAtAssessment : Evidence := .unknown
  confirmedOffice : Option AdultCareAppointment.Scope.Facts := none
  deriving Repr

def DisputedClaim.participationEstablished (r : DisputedClaim) : Guard :=
  match r.confirmedOffice with
  | some office =>
    if OfficeKey.of office != r.office then
      gap contestedId "Die nachgewiesene Bestellung gehört zum konkret bezeichneten Betreuer dieses Streitfalls"
    else .all [office.active contestedId,
      .check "Der Zeitpunkt des wirksam nachgewiesenen Amts liegt spätestens am Prüfzeitpunkt des Streitfalls"
        (office.order.context.asOf ≤ r.caseRef.asOf)]
  | none => gap contestedId "Für die Rolle als Betreuer liegt ein wirksamer Bestellungsnachweis vor"

def DisputedClaim.civilRoute (r : DisputedClaim) : Guard := .all [r.caseRef.identified,
  .check "Streitiger Anspruch ist eindeutig den Parteien des Betreuungsvorgangs zugeordnet"
    (!r.id.isEmpty && r.office.docket == r.caseRef.docket && r.office.person == r.caseRef.person &&
      !r.office.holder.isEmpty && r.office.holder != r.office.person &&
      ((r.claimant == r.office.holder && r.opponent == r.office.person) ||
       (r.claimant == r.office.person && r.opponent == r.office.holder))),
  r.participationEstablished,
  fact contestedId "Der konkret bezeichnete Anspruch zwischen den Beteiligten ist streitig geblieben" r.materialClaimRemainsDisputed]

def DisputedClaim.duringCare (r : DisputedClaim) : Guard := .all [r.civilRoute,
  fact beforeCloseId "Die Betreuung läuft am bewerteten Zeitpunkt fort" r.careOngoingAtAssessment]

def AccountsReview.findings (r : AccountsReview) : List (Branch String) :=
  let emit := report "adult-care-accounting" r.scope.statement
  let filed := r.received.data?.bind (verifiedAt ·.received)
  let periodSources := [Deadlines.scopeSource,Deadlines.dayStartSource,Deadlines.monthsSource,Deadlines.clipSource]
  [emit "account-owed" [dutyId] "Der Betreuer hat für den genau erfassten Bereich seiner Vermögensverwaltung Rechnung zu legen." r.owed none,
   emit "year-fixed" (yearId :: periodSources) "Das Gericht hat den maßgeblichen Jahresabschnitt der Rechnungslegung wirksam bestimmt." r.yearDefined none,
   emit "filing-recorded" [annualId] "Die Abrechnung ist dem Gericht für die bezeichnete Periode zugegangen." r.filingRecorded filed,
   emit "annual-account-timely" (annualId :: periodSources) "Die Rechnung ging für genau das bestimmte Rechnungsjahr zur rechtlich vorgegebenen Zeit beim Gericht ein." r.timelyFiled filed,
   emit "ordinary-form-required" [orderlyId] "Die Rechnung soll im bezeichneten Umfang Einnahmen, Ausgaben und Vermögensänderungen geordnet ausweisen." r.ordinarySoll none,
   emit "ordinary-form-filed" [orderlyId] "Die eingereichte Rechnung enthält die gesetzlich beschriebenen Angaben." r.ordinaryProvided filed,
   emit "court-instruction-recorded" [arrangementsId] "Das Gericht hat Details der geordneten Zusammenstellung für diese Rechnung bestimmt." r.arrangementsOrdered none,
   emit "court-instruction-satisfied" [arrangementsId] "Die vorgelegte Zusammenstellung entspricht der konkret zugeordneten gerichtlichen Vorgabe." r.arrangementsMet filed]

def VoucherReview.findings (r : VoucherReview) : List (Branch String) :=
  let emit := report "adult-care-accounting" r.entry.reference
  [emit "voucher-may-waive" [waiveVouchersId] "Für diese Buchung kommt ein gerichtlicher Verzicht auf Vorlage der Urkunde in Betracht." r.mayWaive none,
   emit "voucher-waiver" [waiveVouchersId] "Ein wirksamer gerichtlicher Verzicht hebt für die genau bezeichnete Buchung die Belegpflicht auf." r.waived none,
   emit "voucher-due" [waiveVouchersId] "Die Rechnungsunterlage ist für genau diese Buchung vorzulegen." r.owed none,
   emit "voucher-provided" [waiveVouchersId] "Die rechtlich erforderliche Rechnungsunterlage wurde für die genau bezeichnete Buchung eingereicht." r.provided (r.voucher.data?.bind verifiedAt)]

def ProofOfSelfManagement.findings (r : ProofOfSelfManagement) : List (Branch String) :=
  let emit := report "adult-care-accounting" r.management.part
  [emit "notice-of-own-management-due" [selfAdminId] "Der Betreuer muss die Selbstverwaltung des genau zugeordneten Vermögensteils dem Gericht mitteilen." r.management.noticeOwed none,
   emit "own-management-reported" [selfAdminId] "Der Betreuer hat die Selbstverwaltung des genau bezeichneten Teils mitgeteilt." r.management.notified (r.management.disclosed.data?.bind verifiedAt),
   emit "resident-declaration" [residentDeclarationId] "Die Erklärung der betreuten Person bestätigt die Angaben zur eigenen Verwaltung." r.byResident (r.declaration.data?.bind (verifiedAt ·.submitted)),
   emit "affidavit-is-available" [affidavitId] "Eine Versicherung an Eides statt kommt mangels erreichbarer einschlägiger Erklärung als Ersatznachweis in Betracht." r.fallbackAllowed none,
   emit "affidavit-is-provided" [affidavitId] "Die zugeordnete Versicherung des Betreuers weist die Richtigkeit der Mitteilung im Ersatzweg nach." r.byAffidavit (r.substitute.data?.bind (verifiedAt ·.declaration))]

def BusinessAccountsReview.findings (r : BusinessAccountsReview) : List (Branch String) :=
  let emit := report "adult-care-accounting" r.closing.business
  [emit "closing-acceptable" [yearlyBooksId] "Ein aus den Büchern gezogener Jahresabschluss ist für das belegte Erwerbsgeschäft eine zulässige Rechnungsform." r.acceptable none,
   emit "closing-sufficient" [yearlyBooksId] "Der vorgelegte kaufmännische Jahresabschluss genügt für den bezeichneten Geschäftsbereich als Rechnung." r.sufficientWhenSubmitted (r.accounts.received.data?.bind (verifiedAt ·.received)),
   emit "regular-form-still-needed" [orderlyId,yearlyBooksId] "Für den geprüften Geschäftsbereich ist die gewöhnliche gesetzliche Form weiterhin maßgeblich." r.stillNeedsOrdinaryForm none,
   emit "can-demand-accounts-books" [requestBooksId] "Das Betreuungsgericht kann für den geprüften Jahresabschluss Bücher und sonstige Belege verlangen." r.mayDemandBooks none,
   emit "business-books-demanded" [requestBooksId] "Das Gericht hat konkret bezeichnete Unterlagen zu diesem Jahresabschluss verlangt." r.demanded none,
   emit "business-books-produced" [requestBooksId] "Die aufgrund des gerichtlichen Verlangens vorzulegenden Bücher oder sonstigen Belege sind eingereicht." r.produced (r.response.data?.bind verifiedAt)]

def AuditReview.findings (r : AuditReview) : List (Branch String) :=
  let emit := report "adult-care-accounting" r.accounts.scope.statement
  [emit "review-owed" [verifyId] "Das Gericht muss die eingegangene Rechnung sachlich und rechnerisch prüfen." r.owed none,
   emit "arithmetic-inspected" [verifyId] "Die rechnerische Prüfung des Gerichts ist für die konkrete Rechnung dokumentiert." r.byArithmetic (r.inspection.data?.bind verifiedAt),
   emit "substance-inspected" [verifyId] "Die sachliche Prüfung des Gerichts ist für die konkrete Rechnung dokumentiert." r.bySubstance (r.inspection.data?.bind verifiedAt),
   emit "ledger-balanced" [verifyId] "Anfangsbestand, Einnahmen, Ausgaben und Schlussbestand der belegten Geldrechnung stimmen rechnerisch überein." r.ledgerBalanced none]

def RemedialRequest.findings (r : RemedialRequest) : List (Branch String) :=
  let emit := report "adult-care-accounting" r.audit.accounts.scope.statement
  [emit "remedy-owed" [rectifyId] s!"Das Gericht muss für die bezeichnete Rechnung eine {r.remedy.description} herbeiführen." (r.audit.needed r.remedy) none,
   emit "remedy-directed" [rectifyId] s!"Das Gericht hat die genau zugeordnete {r.remedy.description} vom Betreuer veranlasst." r.directed (r.direction.data?.bind (verifiedAt ·.issued)),
   emit "remedy-procured" [rectifyId] s!"Der Betreuer hat die gebotene {r.remedy.description} für die Rechnung vorgenommen." r.procured (r.receivedRepair.data?.bind verifiedAt)]

def DisputedClaim.findings (r : DisputedClaim) : List (Branch String) :=
  let emit := report "adult-care-accounting" r.id
  [emit "civil-route-for-disputed-claim" [contestedId] "Der streitige Anspruch kann im dafür eröffneten Rechtsweg geltend gemacht werden." r.civilRoute none,
   emit "civil-route-during-care" [beforeCloseId] "Der streitige Anspruch kann bereits während der laufenden Betreuung geltend gemacht werden." r.duringCare none]

namespace Examples
open AdultCareAppointment
open AdultCareRelief (AppointmentKey AutomaticRelief)
open Std.Time

private def firstDay := PlainDate.ofYearMonthDayClip 2023 10 1
private def firstOutside := PlainDate.ofYearMonthDayClip 2024 10 1
private def day (mark : Nat) : Deadlines.Date :=
  if mark < 90 then firstDay.addDays (Day.Offset.ofInt ((Int.ofNat mark) - 15))
  else firstOutside.addDays (Day.Offset.ofNat (mark - 90))
private def civilTick (date : Deadlines.Date) : Tick := (⟨date,0⟩ : Moment).tick?.getD 0
private def stamp (mark : Nat) : Tick := civilTick (day mark)
private def ctx : CaseRef := ⟨"AG Hain XVII 718","Mie Le",stamp 125⟩
private def court := "Betreuungsgericht Hain"
private def keeper := "Cem Wiebe"
private def area : Area := .ordinary "Vermögensverwaltung"
private def e (ref actor recipient topic : String) (atDate : Tick) : CaseEvent :=
  ⟨ctx.docket,ctx.person,ref,actor,recipient,topic,Event.known (stamp atDate),.yes⟩
private def office : Scope.Facts :=
  let order : CourtOrder := {
    context := ctx,court,holder := keeper,reference := "BESTELLUNG H7",
    issued := e "ERLASS H7" court "Akte" "BESTELLUNG H7" 6,appointsThisHolderInThisCase := .yes,
    notice := .ordinary (e "BEKANNTGABE H7" court keeper "BESTELLUNG H7" 12)}
  {order,assignments := [⟨area,.yes,.no⟩],completeAssignmentList := .yes,
    effectBasis := .ordinary ⟨{ctx with asOf := stamp 6},court,order.reference,order.issued.eventId,some 46,.yes⟩,
    stillOperativeInThisCase := .yes}
private def account : AccountScope := ⟨⟨office,area,"Rechnung H7","",.yes⟩,"Verwalteter Teil A","RECHNUNG H7","JAHR H7",.yes,.soleCaretaker⟩
private def noRelief : ReliefDossier := ⟨none,none,[],.yes⟩
private def ordered (reference : String) (when : Tick) : CourtRecord := ⟨account.office,account.statement,account.year,reference,
  e ("Erlass " ++ reference) court "Akte" reference when,e ("Zugang " ++ reference) court keeper reference (when + 1),.yes⟩
private def year : AccountYear :=
  ⟨ordered "RECHNUNGSJAHR H7" 14,some (stamp 15),some (stamp 90),some (stamp 115),.yes,.yes,
    some ⟨firstDay,firstOutside,.fullYear⟩⟩
private def incoming : MoneyLine := ⟨"Einnahme E9","Giro A",account.portfolio,Event.known (stamp 20),.incoming,.found 100005,.yes⟩
private def outgoing : MoneyLine := ⟨"Ausgabe A7","Giro B",account.portfolio,Event.known (stamp 59),.outgoing,.found 20005,.yes⟩
private def additional : MoneyLine := ⟨"Ausgabe B7","Giro A",account.portfolio,Event.known (stamp 62),.outgoing,.found 10000,.yes⟩
private def books : Ledger := ⟨account.office,account.statement,account.year,account.portfolio,[incoming,outgoing],
  [⟨"WECHSEL L9","Sammlungsstück L9",account.portfolio,.removed,Event.known (stamp 29),.yes⟩],.found 100000,.found 180000,.yes,.yes,.yes⟩
private def filing : Filing := ⟨e "Eingang H7" keeper court account.statement 101,account.year,.yes⟩
private def orderPresentation : PresentationOrder := ⟨ordered "FORM H7" 49,.chronological,.yes⟩
private def ordinary : AccountsReview := ⟨account,noRelief,.documented year .yes,some books,.documented filing .yes,
  .documented orderPresentation .yes,.no⟩
private def joint : AccountsReview := {ordinary with scope := {account with administration := .jointCaretaker}}
private def noControl : AccountsReview := {ordinary with scope := {account with administration := .thirdPartyAlone}}
private def offScope : AccountsReview := {ordinary with scope := {account with coversAssetsInAssignedScope := .no}}
private def exempt : AutomaticRelief := ⟨AppointmentKey.of account.matter,ctx.asOf,.spouse .yes,.absentAfterReview⟩
private def exemptAccounts : AccountsReview := {ordinary with relief := {noRelief with automatic := some exempt}}
private def noYear : AccountsReview := {ordinary with accountingYear := .unknown}
private def lateAccount : AccountsReview := {ordinary with
  received := .documented {filing with received := {filing.received with event := Event.known (stamp 115)}} .yes}
private def prematureYear : AccountsReview := {ordinary with
  received := .documented {filing with received := {filing.received with event := Event.known (stamp 89)}} .yes}
private def beforeMovements : AccountsReview := {ordinary with
  received := .documented {filing with received := {filing.received with event := Event.known (stamp 45)}} .yes}
private def shortYear : AccountsReview :=
  let finalDay := PlainDate.ofYearMonthDayClip 2024 1 1
  {ordinary with
    accountingYear := .documented {year with
      firstOutside := some (civilTick finalDay),
      firstLateForFiling := some (civilTick (finalDay.addDays 31)),
      calendar := some ⟨firstDay,finalDay,.shortYear "Gerichtlich festgelegter Übergang zum Kalenderjahr" .yes⟩} .yes,
    received := .documented {filing with received := {filing.received with event := Event.known (civilTick (finalDay.addDays 11))}} .yes}
private def threeYears : AccountsReview :=
  let finalDay := PlainDate.ofYearMonthDayClip 2026 10 1
  let lateOffice : Scope.Facts := { office with order := {office.order with
    context := {ctx with asOf := civilTick (finalDay.addDays 35)}} }
  {ordinary with
    scope := { account with matter := {account.matter with office := lateOffice}},
    accountingYear := .documented {year with
      firstOutside := some (civilTick finalDay),
      firstLateForFiling := some (civilTick (finalDay.addDays 25)),
      calendar := some ⟨firstDay,finalDay,.fullYear⟩} .yes,
    received := .documented {filing with received := {filing.received with event := Event.known (civilTick (finalDay.addDays 11))}} .yes}
private def chronologyDispute : AccountsReview := {ordinary with
  accountingYear := .documented {year with firstOutside := some (stamp 91)} .yes}
private def badChronology : AccountsReview := {ordinary with ordinary := some {books with lines := [outgoing,incoming]}}
private def repeatedAccountGroup : AccountsReview := {ordinary with
  ordinary := some {books with lines := [incoming,outgoing,additional]},
  arrangements := .documented {orderPresentation with method := .groupedByAccount} .yes}
private def duplicateLines : AccountsReview := {ordinary with ordinary := some {books with lines := incoming :: books.lines}}
private def beforeOffice : AccountsReview :=
  let adjustedEnd := PlainDate.ofYearMonthDayClip 2024 9 17
  {ordinary with
    accountingYear := .documented {year with
      firstIncluded := some (stamp 1)
      firstOutside := some (civilTick adjustedEnd)
      calendar := some ⟨day 1,adjustedEnd,.fullYear⟩} .yes,
    ordinary := some {books with lines := [{incoming with whenRecorded := Event.known (stamp 8)},outgoing]}}
private def requirement : VoucherReview := ⟨ordinary,outgoing,.yes,.absentAfterReview,
  .documented (e "Beleg A7" keeper court outgoing.reference 101) .yes,.yes⟩
private def waived : VoucherReview := {requirement with waiver := .documented ⟨ordered "VERZICHT H7" 71,[outgoing.reference],.yes,.yes⟩ .yes}
private def otherWaiver : VoucherReview := {requirement with waiver := .documented ⟨ordered "VERZICHT H8" 71,[incoming.reference],.yes,.yes⟩ .yes}
private def waiverOpen : VoucherReview := {requirement with waiver := .unknown,voucher := .unknown}
private def voucherAmountDispute : VoucherReview := {waived with entry := {outgoing with cents := .found 88899}}

private def ownedPart : ResidentManagement := ⟨ordinary,"Sparguthaben D97","MITTEILUNG D97",.yes,.yes,
  e "Eigene Verwaltung D97" ctx.person "Akte" "Sparguthaben D97" 53,
  .documented (e "D97 mitgeteilt" keeper court "MITTEILUNG D97" 88) .yes,.yes⟩
private def statement : ResidentDeclaration := ⟨ownedPart.notification,ownedPart.part,
  e "Erklärung D97" ctx.person keeper ownedPart.notification 72,e "Erklärung zur Akte" keeper court ownedPart.notification 89,.yes⟩
private def assurance : Affidavit := ⟨ownedPart.notification,ownedPart.part,
  e "Versicherung D97" keeper court ownedPart.notification 89,.yes,.yes⟩
private def selfProof : ProofOfSelfManagement := ⟨ownedPart,.documented statement .yes,.yes,.unknown⟩
private def oath : ProofOfSelfManagement := ⟨ownedPart,.absentAfterReview,.no,.documented assurance .yes⟩
private def obtainable : ProofOfSelfManagement := {oath with declarationObtainable := .yes}
private def possibilityOpen : ProofOfSelfManagement := {oath with declarationObtainable := .unknown}
private def badAffirmation : ProofOfSelfManagement := {oath with substitute := .documented {assurance with assetPart := "Fremdes Guthaben"} .yes}

private def closing : BusinessYearEnd := ⟨account.office,account.year,account.statement,account.portfolio,"Reparaturbetrieb H7",.yes,.yes,.yes,.yes⟩
private def demand : BooksOrder := ⟨ordered "BÜCHER H7" 106,closing.business,.yes,.yes,.yes⟩
private def company : BusinessAccountsReview := ⟨{ordinary with ordinary := none},closing,.documented demand .yes,
  .documented (e "Bücher eingegangen" keeper court demand.court.reference 119) .yes,.yes⟩
private def noCommercialBooks : BusinessAccountsReview := {company with closing := {closing with commercialBooks := .no}}
private def wrongBusiness : BusinessAccountsReview := {company with booksOrder := .documented {demand with business := "Fremdes Unternehmen"} .yes}

private def inspection := e "Geprüft H7" court "Akte" account.statement 109
private def audit : AuditReview := ⟨ordinary,.documented inspection .yes,.yes,.yes,.no,.no⟩
private def mismatch : AuditReview := {audit with accounts := {ordinary with ordinary := some {books with closingCash := .found 175000}}}
private def unknownEnding : AuditReview := {audit with accounts := {ordinary with ordinary := some {books with closingCash := .unknown}}}
private def unknownIncome : AuditReview := {audit with accounts := {ordinary with ordinary := some {books with lines := [{incoming with cents := .unknown},outgoing]}}}
private def arithmeticOnly : AuditReview := {audit with courtReviewedSubstance := .no}
private def missingPart : AuditReview := {audit with requireSupplement := .yes}
private def rectification : RemedialRequest := ⟨mismatch,.correction,.documented (ordered "BERICHTIGUNG H7" 110) .yes,.yes,
  .documented (e "Berichtigung eingegangen" keeper court "BERICHTIGUNG H7" 119) .yes,.yes⟩
private def inappropriateJudicialRepair : RemedialRequest := {rectification with
  receivedRepair := .documented (e "Gericht ändert Rechnung" court court "BERICHTIGUNG H7" 119) .yes}
private def addition : RemedialRequest := ⟨missingPart,.supplement,.documented (ordered "ERGÄNZUNG H7" 110) .yes,.yes,
  .documented (e "Ergänzung eingegangen" keeper court "ERGÄNZUNG H7" 119) .yes,.yes⟩
private def claim : DisputedClaim := ⟨ctx,account.office,"Aufwendungsersatz S13",keeper,ctx.person,.yes,.yes,some office⟩
private def unconnectedClaim : DisputedClaim := {claim with opponent := "Kreditbank K2"}
private def unauthorizedClaim : DisputedClaim := {claim with
  office := {claim.office with holder := "Fremdperson",reference := "Nur behauptete Bestellung X89"},
  claimant := "Fremdperson"}
private def afterCare : DisputedClaim := {claim with caseRef := {ctx with asOf := stamp 140},careOngoingAtAssessment := .no}

private def yes (g : Guard) : Prop := g.established = true
private def no (g : Guard) : Prop := g.established false = true
private def openBy (g : Guard) : Prop := g.established = false ∧ g.established false = false
private instance (g : Guard) : Decidable (yes g) := inferInstanceAs (Decidable (g.established = true))
private instance (g : Guard) : Decidable (no g) := inferInstanceAs (Decidable (g.established false = true))
private instance (g : Guard) : Decidable (openBy g) := inferInstanceAs (Decidable (g.established = false ∧ g.established false = false))
set_option maxRecDepth 4096
set_option maxHeartbeats 12000000

theorem financial_accounting_is_for_administered_assets_and_a_court_defined_year :
  yes ordinary.owed ∧ yes joint.owed ∧ no noControl.owed ∧ no offScope.owed ∧ no exemptAccounts.owed ∧
  yes ordinary.yearDefined ∧ yes ordinary.timelyFiled ∧ openBy noYear.timelyFiled ∧
  no lateAccount.timelyFiled ∧ no prematureYear.timelyFiled ∧ yes ordinary.ordinaryProvided ∧
  openBy duplicateLines.ordinaryProvided ∧ no beforeOffice.ordinaryProvided := by decide

theorem the_period_and_the_actual_filing_are_independently_checked :
  yes ordinary.yearDefined ∧ yes shortYear.yearDefined ∧ yes shortYear.timelyFiled ∧ no threeYears.yearDefined ∧
  no threeYears.timelyFiled ∧ openBy chronologyDispute.yearDefined ∧ no beforeMovements.ordinaryProvided ∧
  no prematureYear.ordinaryProvided ∧ no prematureYear.arrangementsMet ∧ yes prematureYear.filingRecorded ∧
  yes lateAccount.ordinaryProvided ∧ no lateAccount.timelyFiled := by decide

theorem details_and_waiver_apply_to_the_exact_compilation_and_booking :
  yes ordinary.arrangementsOrdered ∧ yes ordinary.arrangementsMet ∧ no badChronology.arrangementsMet ∧
  no repeatedAccountGroup.arrangementsMet ∧ yes requirement.owed ∧ yes requirement.provided ∧
  yes waived.mayWaive ∧ yes waived.waived ∧ no waived.owed ∧ yes otherWaiver.owed ∧
  openBy waiverOpen.owed ∧ openBy voucherAmountDispute.waived := by decide

theorem resident_declaration_has_priority_over_the_affidavit_for_the_same_notice :
  yes ownedPart.noticeOwed ∧ yes ownedPart.notified ∧ yes selfProof.byResident ∧ no selfProof.fallbackAllowed ∧
  yes oath.fallbackAllowed ∧ yes oath.byAffidavit ∧ no obtainable.byAffidavit ∧
  openBy possibilityOpen.byAffidavit ∧ openBy badAffirmation.byAffidavit := by decide

theorem commercial_close_can_replace_form_but_does_not_remove_the_power_to_seek_books :
  yes company.sufficientWhenSubmitted ∧ no company.stillNeedsOrdinaryForm ∧ yes company.mayDemandBooks ∧
  yes company.demanded ∧ yes company.produced ∧ no noCommercialBooks.sufficientWhenSubmitted ∧
  yes noCommercialBooks.stillNeedsOrdinaryForm ∧ openBy wrongBusiness.demanded ∧
  no ({company with accounts := prematureYear} : BusinessAccountsReview).sufficientWhenSubmitted := by decide

theorem actual_mathematical_error_requires_correction_but_unknown_numbers_do_not :
  books.cashTotal .incoming = some 100005 ∧ books.cashTotal .outgoing = some 20005 ∧
  yes audit.owed ∧ yes audit.byArithmetic ∧ yes audit.bySubstance ∧ no arithmeticOnly.bySubstance ∧
  yes audit.ledgerBalanced ∧ no mismatch.ledgerBalanced ∧ yes (mismatch.needed .correction) ∧
  no (audit.needed .correction) ∧ openBy (unknownEnding.needed .correction) ∧ openBy (unknownIncome.needed .correction) ∧
  yes rectification.directed ∧ yes rectification.procured ∧ no inappropriateJudicialRepair.procured ∧
  yes (missingPart.needed .supplement) ∧ yes addition.procured ∧
  yes ({audit with accounts := beforeMovements} : AuditReview).owed ∧
  no ({audit with accounts := beforeMovements} : AuditReview).ledgerBalanced := by decide

theorem review_preserves_the_route_for_a_disputed_claim_during_care :
  yes audit.bySubstance ∧ yes claim.civilRoute ∧ yes claim.duringCare ∧ no unconnectedClaim.civilRoute ∧
  openBy unauthorizedClaim.civilRoute ∧ yes afterCare.civilRoute ∧ no afterCare.duringCare := by decide

private def row (id narrative : String) (branches : List (Branch String)) : PackageCase :=
  ⟨"BETREUUNGSRECHNUNG-" ++ id,narrative,branches,some ctx.asOf,[],[]⟩

def cases : List PackageCase := [
  row "COMPLETE-ACCOUNT" "Die bestellte Person verwaltet das bezeichnete Vermögen. Die geordnete Rechnung geht für das bestimmte Rechnungsjahr innerhalb der vorgegebenen Frist ein." ordinary.findings,
  row "JOINT-ADMINISTRATION" "Der Betreuer verwaltet die betroffene Position gemeinsam mit einer anderen Person." joint.findings,
  row "ADMINISTRATION-BY-THIRD-PARTY-ONLY" "Die konkrete Position wird ausschließlich durch einen Dritten verwaltet." noControl.findings,
  row "MANAGEMENT-OUTSIDE-ASSIGNMENT" "Dieser Vermögensausschnitt gehört nicht zum gerichtlich zugewiesenen Aufgabenkreis." offScope.findings,
  row "STATUTORY-EXEMPTION-FROM-ACCOUNTING" "Eine bestätigte §-1859-Befreiung betrifft dieselbe Bestellung und genau den erfassten Umfang der Rechnungslegung." exemptAccounts.findings,
  row "ACCOUNTING-YEAR-OPEN" "Für die Abrechnung wurde die Festlegung des Rechnungsjahrs noch nicht dokumentiert." noYear.findings,
  row "ANNUAL-ACCOUNT-LATE" "Die Rechnung geht genau an der ersten nach der vorgegebenen Frist ausgeschlossenen Zeitmarke ein." lateAccount.findings,
  row "FILING-BEFORE-YEAR-END" "Das Gericht erhält die Rechnung vor Ende des Jahresabschnitts." prematureYear.findings,
  row "FILING-PRIOR-TO-STATED-BOOKING" "Die eingereichte Jahresrechnung trägt eine Buchung, die erst nach dem gerichtlichen Eingang eingetreten sein soll." beforeMovements.findings,
  row "SHORT-FISCAL-YEAR" "Für den Wechsel des gerichtlich festgelegten Rechnungsjahres ist der rechtliche Grund des kürzeren Rumpfjahres belegt." shortYear.findings,
  row "THREE-YEAR-NOT-ANNUAL" "Der Zeitraum vom 1. Oktober 2023 bis zum 1. Oktober 2026 überschreitet die Dauer des Rechnungsjahres nach § 1865 Absatz 2." threeYears.findings,
  row "ACCOUNT-PERIOD-CONTRADICTORY-DATES" "Gerichtlich dokumentiertes Datum und gespeicherte Zeitmarke bezeichnen unterschiedliche Tage als Ende desselben Rechnungsjahres." chronologyDispute.findings,
  row "DUPLICATE-ACCOUNT-ENTRIES" "Die Rechnung weist eine Buchungskennung mehrfach aus." duplicateLines.findings,
  row "BOOKING-BEFORE-APPOINTMENT" "Der Rechnungszeitraum beginnt früh. Die konkrete angeblich vom Betreuer erfasste Buchung liegt vor dem Amtsbeginn." beforeOffice.findings,
  row "OUT-OF-ORDER-DESPITE-COURT-INSTRUCTION" "Das Gericht hat chronologische Reihenfolge vorgeschrieben. Die Zusammenstellung enthält umgekehrt angeordnete Zeitpunkte." badChronology.findings,
  row "NONCONTIGUOUS-ACCOUNT-GROUP" "Für ein Konto gibt es zwei voneinander getrennte Buchungsgruppen, obwohl nach Konten zusammengefasst werden muss." repeatedAccountGroup.findings,
  row "VOUCHER-PRESENT" "Die erforderliche Urkunde zu genau dieser Buchung ist beim Gericht vorgelegt." requirement.findings,
  row "VALID-WAIVER" "Die wirksame gerichtliche Anordnung befreit von der Vorlage genau der bezeichneten Urkunde." waived.findings,
  row "WAIVER-OF-DIFFERENT-VOUCHER" "Das Gericht hat auf die Vorlage für eine andere Buchung verzichtet." otherWaiver.findings,
  row "WAIVER-STATUS-OPEN" "Ob eine gerichtliche Verzichtsanordnung vorliegt, bleibt offen." waiverOpen.findings,
  row "SAME-BOOKING-DIFFERENT-AMOUNT" "Belegprüfakte und Rechnungsbuchung geben für dieselbe Kennung verschiedene Beträge an." voucherAmountDispute.findings,
  row "RESIDENT-DECLARES-OWN-MANAGEMENT" "Der Betreute verwaltet den konkret bezeichneten Vermögensteil selbst. Seine Erklärung bestätigt die Mitteilung des Betreuers." selfProof.findings,
  row "AFFIDAVIT-AFTER-FAILED-DECLARATION" "Die einschlägige Erklärung der betreuten Person kann nicht beigebracht werden. Der Betreuer versichert die Richtigkeit an Eides statt." oath.findings,
  row "DECLARATION-STILL-OBTAINABLE" "Eine Erklärung des Betreuten kann beigebracht werden. Die eidesstattliche Versicherung ist in diesem Fall kein Ersatznachweis." obtainable.findings,
  row "OBTAINABILITY-OPEN" "Ob die passende Erklärung beigebracht werden kann, ist ungeklärt." possibilityOpen.findings,
  row "AFFIDAVIT-ON-OTHER-ACCOUNT" "Die eidesstattliche Versicherung betrifft ein anderes Guthaben." badAffirmation.findings,
  row "COMMERCIAL-ACCOUNTS-SUFFICIENT" "Das Erwerbsgeschäft des Betreuten führt kaufmännische Bücher. Der konkrete Jahresabschluss genügt. Die auf Verlangen eingegebenen weiteren Unterlagen sind belegt." company.findings,
  row "NO-COMMERCIAL-BOOKS" "Für das Erwerbsgeschäft werden ausdrücklich keine kaufmännischen Bücher geführt." noCommercialBooks.findings,
  row "DEMAND-FOR-OTHER-BUSINESS" "Die gerichtliche Anordnung zum Nachreichen von Büchern betrifft ein anderes Geschäft." wrongBusiness.findings,
  row "SUBSTANTIVE-AND-MATHEMATICAL-REVIEW" "Die Rechnung wurde sachlich und rechnerisch geprüft. Anfangs- und Schlussbestand stimmen mit Einnahmen und Ausgaben überein." audit.findings,
  row "ARITHMETIC-ONLY" "Eine rechnerische Prüfung ist dokumentiert. Die ebenfalls geschuldete Sachprüfung ist ausdrücklich ausgeblieben." arithmeticOnly.findings,
  row "KNOWN-IMBALANCE-AND-REPAIR" "Eine Rechnung weist einen belegten rechnerischen Fehlbetrag auf. Das Gericht veranlasst eine vom Betreuer vorgenommene Berichtigung." (mismatch.findings ++ rectification.findings),
  row "ACCOUNT-CORRECTED-BY-COURT-INSTEAD" "Nur das Gericht selbst hat die Rechnung geändert. Eine vom Betreuer vorgenommene Berichtigung ist ausgeschlossen." inappropriateJudicialRepair.findings,
  row "UNKNOWN-TOTAL-KEEPS-NEED-OPEN" "Der Schlussbestand ist unbekannt. Die Frage einer hierauf gestützten Berichtigung bleibt offen." (unknownEnding.findings ++ ({rectification with audit := unknownEnding} : RemedialRequest).findings),
  row "SPECIFIC-SUPPLEMENT" "Die Rechnung benötigt eine Ergänzung, die das Gericht beim Betreuer veranlasst." addition.findings,
  row "DISPUTED-CLAIM-DURING-CARE" "Nach der Rechnungsprüfung bleibt zwischen Betreuer und betreuter Person ein Anspruch streitig. Die Betreuung dauert an." claim.findings,
  row "DISPUTED-CLAIM-AFTER-CARE" "Die Beteiligten des damaligen Amts sind belegt. Die Betreuung ist inzwischen beendet." afterCare.findings,
  row "OFFICE-CLAIMED-WITHOUT-PROOF" "Eine dritte Person beruft sich auf ein angebliches Amt ohne passenden Bestellungsnachweis." unauthorizedClaim.findings,
  row "CLAIM-INVOLVES-THIRD-PARTY" "Der geprüfte Anspruch richtet sich gegen eine dritte Bank." unconnectedClaim.findings]

end Examples

def package : Package := ⟨"adult-care-accounting", "Rechnungslegung und Rechnungsprüfung nach §§ 1865–1866 BGB", Examples.cases⟩

end GermanLegalLean.BGB.AdultCareAccounting
