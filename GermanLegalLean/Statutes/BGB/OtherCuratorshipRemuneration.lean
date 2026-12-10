import GermanLegalLean.Statutes.BGB.OtherCuratorshipOffice
import GermanLegalLean.Statutes.BGB.AdultCareExpenseDeadlines
import GermanLegalLean.Statutes.BGB.AdultCareClosingAccounts

namespace GermanLegalLean.BGB.OtherCuratorshipRemuneration

open PaidBusinessManagement (chronology fact gap ordered)
open PerformanceBreach (Occurrence)
open OtherCuratorshipOffice (OfficeKey witnessed)
open Obligations (Datum)

abbrev Subject := OtherCuratorshipOffice.Subject
abbrev Decision := OtherCuratorshipOffice.Decision

abbrev correspondenceSource := "bgb.1888.1.1.apply-compatible-adult-care-provisions"
abbrev paymentSource := "bgb.1888.2.1.professional-payment-and-expense-claims-under-vbvg-one-to-six"
abbrev nonIndigentSource := "bgb.1888.2.2.non-indigent-hourly-rate-uses-the-concrete-qualifications-and-task"
abbrev handoverSource := AdultCareClosingAccounts.endHandoverId

inductive Rule where
  | handoverAfterEnd | automaticEndOnActualDeath | adultCareProfessionalFees
  | anotherAdultCareRule (citation : String)
  deriving BEq, Repr

inductive SpecialRules where
  | absentAfterReview (reviewOfAllApplicableSpecialProvisions : Evidence)
  | excludes (citation : String) (determinedForThisExactQuestion : Evidence)
  | unresolved | disputed
  deriving Repr

def SpecialRules.allows : SpecialRules → Guard
  | .absentAfterReview evidence => fact correspondenceSource
      "Keine abweichende gesetzliche Sondervorschrift für genau diese Frage festgestellt" evidence
  | .excludes citation evidence => .all [
      .check "Die konkret verdrängende Vorschrift ist bezeichnet" !citation.isEmpty,
      .deny (fact correspondenceSource ("Spezielle Regelung verdrängt die entsprechende Anwendung: " ++ citation) evidence)]
  | .unresolved => gap correspondenceSource "Eine gesetzliche Sonderregel für genau diese Frage bleibt zu prüfen"
  | .disputed => fact correspondenceSource "Reichweite der abweichenden Spezialregel ist streitig" .disputed

structure Analogy where
  office : OfficeKey
  analogue : Rule
  issue : String
  atTime : Tick
  matchingRolesAndPurpose : Evidence := .unknown
  specialRules : SpecialRules := .unresolved
  deriving Repr

def Analogy.applies (a : Analogy) (d : Decision) (c : Subject) : Guard :=
  if a.office != d.key || a.atTime != c.assessedAt then
    gap correspondenceSource "Betreuungsrechtlicher Anschluss bezieht sich auf Wirksamkeit und Gegenstand derselben Pflegschaft"
  else .all [
    d.operates c correspondenceSource,
    .check "Konkrete Frage für die entsprechende Anwendung ist bezeichnet" !a.issue.isEmpty,
    match a.analogue with
    | .automaticEndOnActualDeath =>
      if d.classification.absentee.isSome then .fact
        "Tatsächlicher Tod führt bei dieser Abwesenheitspflegschaft zur Aufhebungspflicht nach § 1886 Abs. 1 Nr. 2" .no
        [correspondenceSource,OtherCuratorshipOffice.deathSource]
      else gap correspondenceSource "Wirkung des Todes im konkreten anderen Pflegschaftsverhältnis erfordert eigene Prüfung"
    | .adultCareProfessionalFees => .fact
        "Berufliche Vergütung dieser Pflegschaft richtet sich nach der speziell bezeichneten VBVG-Verweisung" .no
        [correspondenceSource,paymentSource]
    | .anotherAdultCareRule citation =>
      gap correspondenceSource (if citation.isEmpty then "Konkrete betreuungsrechtliche Anschlussnorm und ihre entsprechende Anwendung"
        else "Die beabsichtigte Anwendung der angegebenen Norm ist als eigener betreuungsrechtlicher Anschluss zu prüfen · " ++ citation)
    | .handoverAfterEnd => .all [
        fact correspondenceSource "Der gesetzlich gebotene vergleichbare Sinn und die entsprechenden Rollen dieser konkreten Norm sind festgestellt"
          a.matchingRolesAndPurpose, a.specialRules.allows]]

inductive EndEvidence where
  | byOrder (order : OtherCuratorshipOffice.LiftingOrder) (ground : OtherCuratorshipOffice.LiftingGround)
  | byDeathDecision (decision : OtherCuratorshipOffice.DeathDecision)
  | byCompletion (completion : OtherCuratorshipOffice.Completion)
  deriving Repr

def EndEvidence.proven (e : EndEvidence) (d : Decision) (c : Subject) : Guard :=
  match e with
  | .byOrder l g => l.endsOffice d c g
  | .byDeathDecision evidence => evidence.endsOffice d c
  | .byCompletion evidence => evidence.endsOffice d c

inductive ItemKind where | administeredAsset | obtainedDocument
  deriving BEq, Repr

structure ExitTransfer where
  office : OfficeKey
  item : String
  kind : ItemKind
  recipient : String
  correspondsToAdministeredPropertyOrCollectedDocument : Evidence := .unknown
  recipientLegallyEntitledAfterEnd : Evidence := .unknown
  deriving Repr

def ExitTransfer.owed (x : ExitTransfer) (a : Analogy) (d : Decision) (c : Subject) (endProof : EndEvidence) : Guard :=
  let itemDescription := match x.kind with
    | .administeredAsset => "Das Vermögen unterlag der konkreten Amtsverwaltung"
    | .obtainedDocument => "Das Dokument wurde im Rahmen genau dieser Amtsführung erlangt"
  if x.office != d.key then gap correspondenceSource "Herausgabe betrifft dieselbe Pflegschaft"
  else .all [
    .check "Geprüft wird die zum Ende befugnisbeschränkte Herausgabe nach § 1872 Abs. 1" (a.analogue == .handoverAfterEnd),
    a.applies d c,endProof.proven d c,
    .check "Genau bezeichneter Gegenstand und Empfänger der Herausgabe sind festgestellt"
      (!x.item.isEmpty && !x.recipient.isEmpty),
    .fact itemDescription x.correspondsToAdministeredPropertyOrCollectedDocument [handoverSource,correspondenceSource],
    .fact "Diese Person ist nach der Beendigung für die konkrete Herausgabe berechtigt"
      x.recipientLegallyEntitledAfterEnd [handoverSource,correspondenceSource]]

inductive FeeKind where | hourlyFee | installment | expenseAdvance | expenseRefund | professionalServiceRefund
  deriving BEq, Repr

inductive Category where | independent | associationOfficer | interimAssociation | publicAuthority
  deriving BEq, Repr

structure ClaimKey where
  office : OfficeKey
  reference : String
  personUnderCuratorship : String
  payee : String
  kind : FeeKind
  deriving BEq, Repr

structure ProfessionalStatus where
  office : OfficeKey
  category : Category
  employerOrOffice : String
  professionalRoleEstablishedUnderSectionOne : Evidence := .unknown
  applicableEquivalentOfStatutoryRole : Evidence := .unknown
  deriving Repr

def ProfessionalStatus.checkFor (p : ProfessionalStatus) (k : ClaimKey) (d : Decision) : Guard :=
  if p.office != d.key then gap paymentSource "Berufsmäßigkeits- und Rollenfeststellung für dieses Amt"
  else .all [
    fact paymentSource (if p.category == .independent then
      "Berufsmäßigkeit für dieses konkrete Amt ist gerichtlich festgestellt (§ 1 Abs. 1 VBVG)"
      else "Die konkret zugeordnete Bestellung fällt unter die Berufsmäßigkeit der Institution (§ 1 Abs. 2 VBVG)")
      p.professionalRoleEstablishedUnderSectionOne,
    fact paymentSource "Die ausgeübte Pflegschaftsrolle entspricht im konkreten Fall der bezeichneten Kategorie der §§ 1 bis 6 VBVG"
      p.applicableEquivalentOfStatutoryRole,
    .check (if p.category == .associationOfficer then
      "Beim bestellten Vereinspfleger steht der Anspruch dem Verein zu (§ 5 Abs. 2 VBVG)" else "Anspruchsteller und einschlägige Amtsrolle stimmen überein")
      (match p.category with
       | .independent => k.payee == d.key.curator
       | _ => !p.employerOrOffice.isEmpty && k.payee == p.employerOrOffice)]

inductive ResourceFinding where | indigent | notIndigent | unresolved | disputed
  deriving BEq, Repr

structure Resources where
  claim : ClaimKey
  evaluatedAt : Tick
  status : ResourceFinding
  legallyDeterminedUnder1880ForThisClaim : Evidence := .unknown
  deriving Repr

def Resources.matches (r : Resources) (k : ClaimKey) (c : Subject) (desired : ResourceFinding) (source : String) : Guard :=
  if r.claim != k || r.evaluatedAt != c.assessedAt then gap source "Geprüfte Mittellosigkeit betrifft genau diese Anspruchsposition zu diesem Stichtag"
  else match r.legallyDeterminedUnder1880ForThisClaim with
  | .yes => .all [
      fact source "Einzusetzendes Vermögen und Aufbringbarkeit sind nach § 1880 BGB und § 90 SGB XII für diese Position eingeordnet" .yes,
      match r.status with
      | .unresolved => gap source "Mittellosigkeit zum entscheidenden Zeitpunkt ist noch nicht eingeordnet"
      | .disputed => fact source "Mittellosigkeit ist widersprüchlich beurteilt" .disputed
      | actual => .check "Die nach § 1880 BGB konkret festgestellte Vermögenslage trägt diesen Zweig" (actual == desired)]
  | .disputed => fact source "Verlässlichkeit der Beurteilung für diesen Anspruch ist streitig" .disputed
  | .unknown | .no => gap source "Ausreichende Mittellosigkeitsprüfung für genau diese Forderung und den Stichtag"

inductive Payer where | protectedPerson | treasury (office : String) | unknown
  deriving BEq, Repr

structure Review where
  subject : Subject
  appointment : Decision
  key : ClaimKey
  status : ProfessionalStatus
  remunerationActCurrentForThisDefinedTimeSlice : Evidence := .unknown
  resourceAssessment : Option Resources := none
  identityOfTheProtectedPersonFromTheOfficeFile : Evidence := .unknown
  deriving Repr

def Review.applies (r : Review) : Guard :=
  if r.key.office != r.appointment.key then gap paymentSource "Anspruchsposition gehört zur konkret bezeichneten Bestellung"
  else .all [
    r.appointment.operates r.subject paymentSource,
    .check "Anspruch, Pflegling und Anspruchsteller sind bezeichnet"
      (!r.key.reference.isEmpty && !r.key.personUnderCuratorship.isEmpty && !r.key.payee.isEmpty),
    (match r.appointment.classification.absentee with
     | some person => .check "Pflegling ist die bestimmte abwesende Person der Bestellungsurkunde"
         (person == r.key.personUnderCuratorship)
     | none => fact paymentSource "Der zutreffende Pflegling ist genau der Bestellungsakte zugeordnet"
         r.identityOfTheProtectedPersonFromTheOfficeFile),
    fact paymentSource "Das aktuelle VBVG ist auf den bezeichneten Leistungszeitraum gemäß § 19 VBVG anwendbar"
      r.remunerationActCurrentForThisDefinedTimeSlice,
    r.status.checkFor r.key r.appointment]

def Review.resource (r : Review) (desired : ResourceFinding) (source : String) : Guard :=
  r.resourceAssessment.elim (gap source "Eine konkrete Vermögensbeurteilung für den Pflegling fehlt")
    (fun resources => resources.matches r.key r.subject desired source)

def Review.owesFrom (r : Review) (payer : Payer) : Guard :=
  match payer with
  | .protectedPerson => r.resource .notIndigent paymentSource
  | .treasury office => .all [
      .check "Die für die Zahlung in Anspruch genommene Staatskasse ist bezeichnet" !office.isEmpty,
      r.resource .indigent paymentSource]
  | .unknown => gap paymentSource "Zuständiger Zahlungsschuldner ist offen"

inductive Training where
  | baseTier (noHigherRateAfterIndividualReview : Evidence)
  | vocational (completedAndRelevant : Evidence)
  | university (completedAndRelevant : Evidence)
  | unreviewed
  deriving Repr

inductive UsefulKnowledge where
  | actual (usefulnessForThisMatter : Evidence)
  | presumed (showsGeneralUsefulnessAtAppointment : Evidence) (courtDidNotDepartAtAppointment : Evidence)
  | unresolved | disputed
  deriving Repr

def UsefulKnowledge.fits : UsefulKnowledge → Guard
  | .actual evidence => fact paymentSource "Die besonderen Kenntnisse sind für genau diesen Aufgabenkreis nutzbar" evidence
  | .presumed generally noDeparture => .all [
      fact paymentSource "Bei Bestellung waren die gesetzlich vorausgesetzten allgemein nutzbaren Ausbildungskenntnisse belegt" generally,
      fact paymentSource "Das Gericht hat bei Bestellung keine besondere Ausnahme von dieser Vermutung angeordnet" noDeparture]
  | .unresolved => gap paymentSource "Nutzbarkeit erworbener Kenntnisse im konkreten Amt ist ungeklärt"
  | .disputed => fact paymentSource "Nutzbarkeit der Kenntnisse ist widersprüchlich" .disputed

structure RateAssessment where
  claim : ClaimKey
  centsPerHour : Nat
  assessedAt : Tick
  usefulKnowledgeSpecificallyWeighed : Evidence := .unknown
  extentSpecificallyWeighed : Evidence := .unknown
  complexitySpecificallyWeighed : Evidence := .unknown
  amountLegallyDeterminedFollowingThoseCriteria : Evidence := .unknown
  deriving Repr

def RateAssessment.forThis (a : RateAssessment) (r : Review) : Guard :=
  if a.claim != r.key || a.assessedAt != r.subject.assessedAt then
    gap nonIndigentSource "Individueller Stundensatz betrifft genau diese Anspruchsposition und diesen Stichtag"
  else .all [
    r.resource .notIndigent nonIndigentSource,
    .check "Der für diesen Anspruch ermittelte Stundensatz ist positiv" (0 < a.centsPerHour),
    fact nonIndigentSource "Nutzbare Fachkenntnisse in dieser Pflegschaft sind für den Stundensatz individuell gewichtet"
      a.usefulKnowledgeSpecificallyWeighed,
    fact nonIndigentSource "Konkreter Umfang der Geschäfte ist in den Stundensatz eingeflossen" a.extentSpecificallyWeighed,
    fact nonIndigentSource "Schwierigkeit der Geschäfte ist in den Stundensatz eingeflossen" a.complexitySpecificallyWeighed,
    fact nonIndigentSource "Der bestimmte Betrag ist aufgrund genau dieser gesetzlichen Kriterien rechtlich festgestellt"
      a.amountLegallyDeterminedFollowingThoseCriteria]

inductive Rate where
  | statutoryTier (training : Training) (knowledge : UsefulKnowledge)
  | individual (determination : RateAssessment)
  | unresolved
  deriving Repr

def Rate.amountAndProof (rate : Rate) (r : Review) : Option Nat × Guard :=
  match rate with
  | .individual a => (some a.centsPerHour,a.forThis r)
  | .unresolved => (none,gap paymentSource "Anwendbarer Stundensatz für diese Person und diese Amtsführung")
  | .statutoryTier training knowledge =>
    let (amount,tier) := if r.status.category == .interimAssociation then
      (some 4400,.top)
      else match training with
      | .baseTier evidence => (some 2600,fact paymentSource "Kein höherer Ausbildungssatz nach vollständiger Feststellung" evidence)
      | .vocational evidence => (some 3300,.all [
          fact paymentSource "Einschlägige abgeschlossene Lehre oder gleichwertige Ausbildung" evidence,knowledge.fits])
      | .university evidence => (some 4400,.all [
          fact paymentSource "Einschlägige abgeschlossene Hochschulausbildung oder gleichwertige Ausbildung" evidence,knowledge.fits])
      | .unreviewed => (none,gap paymentSource "Nachweis der maßgeblichen Ausbildungsstufe")
    (amount,.all [r.resource .indigent paymentSource,tier])

inductive VAT where
  | notCharged (legallyUncharged : Evidence)
  | applicable (cents : Nat) (legallyDeterminedForThisFee : Evidence)
  | unknown
  deriving Repr

def VAT.amountAndProof : VAT → Option Nat × Guard
  | .notCharged e => (some 0,fact paymentSource "Kein zusätzlicher Umsatzsteuerersatz für diese Vergütung" e)
  | .applicable cents e => (some cents,fact paymentSource "Für diese Vergütung fällt Umsatzsteuer in der nachgewiesenen Höhe an" e)
  | .unknown => (none,gap paymentSource "Umsatzsteuer für die Vergütung ist individuell geklärt")

structure Service where
  claim : ClaimKey
  supplied : Occurrence
  minutes : Nat
  work : String
  actualNecessaryTimeSpentInThisOffice : Evidence := .unknown
  stillAppointedAtActualPerformance : Evidence := .unknown
  vat : VAT := .unknown
  deriving Repr

def Service.qualifies (s : Service) (r : Review) : Guard :=
  if s.claim != r.key then gap paymentSource "Dauer, Notwendigkeit und Entstehung betreffen die beanspruchte Tätigkeit"
  else .all [
    .check "Eine Vergütung oder Abschlagszahlung wird für konkret bezeichnete Tätigkeitszeit beansprucht"
      ((r.key.kind == .hourlyFee || r.key.kind == .installment) && !s.work.isEmpty && 0 < s.minutes),
    .check "Das Jugendamt kann in dieser Rolle keine Vergütung beanspruchen (§ 6 Abs. 1 VBVG)"
      (r.status.category != .publicAuthority),
    witnessed s.supplied r.subject.assessedAt paymentSource "Arbeit tatsächlich erbracht",
    .check "Amtsführung liegt frühestens ab Wirksamwerden der Bestellung"
      (r.appointment.effective.atTime ≤ s.supplied.atTime),
    chronology paymentSource [r.appointment.appointment,r.appointment.effective,s.supplied],
    fact paymentSource "Vorgegebene Minuten sind tatsächlich aufgewandt und für die konkrete Amtsführung erforderlich"
      s.actualNecessaryTimeSpentInThisOffice,
    fact paymentSource "Die bezeichnete Bestellung trug genau diese Tätigkeit in ihrem rechtlichen Umfang"
      s.stillAppointedAtActualPerformance]

/-- Geldbetrag ohne Rundungsannahme in Cent-Bruchteilen mit festem Nenner 60. -/
structure Amount where
  sixtiethsOfCent : Nat
  deriving BEq, DecidableEq, Repr

def Amount.ofCents (cents : Nat) : Amount := ⟨60 * cents⟩

def Amount.text (a : Amount) : String :=
  if a.sixtiethsOfCent % 60 == 0 then s!"{a.sixtiethsOfCent / 60} Cent"
  else s!"{a.sixtiethsOfCent}/60 Cent"

def Service.fee (s : Service) (r : Review) (rate : Rate) : Option Amount × Guard :=
  let (hourly,rateProof) := rate.amountAndProof r
  let (tax,taxProof) := s.vat.amountAndProof
  (hourly.bind (fun cents => tax.map (fun vat => ⟨s.minutes * cents + 60 * vat⟩)),
   .all [r.applies,s.qualifies r,rateProof,taxProof])

structure Expense where
  claim : ClaimKey
  occasion : Occurrence
  paidOrExpectedCents : Nat
  expense : String
  incurredForThisOfficeOrNecessarilyUpcoming : Evidence := .unknown
  actuallyIncurred : Evidence := .unknown
  professionalServiceInLieuOfFee : Evidence := .unknown
  generalAdministrativeCosts : Evidence := .unknown
  deriving Repr

def Expense.qualifies (e : Expense) (r : Review) (payer : Payer) : Guard :=
  if e.claim != r.key then gap paymentSource "Aufwand, Anspruchsteller und konkretes Amt sind einander zugeordnet"
  else .all [
    r.applies,r.owesFrom payer,
    .check "Aufwand und Betrag sind präzise bezeichnet" (!e.expense.isEmpty && 0 < e.paidOrExpectedCents),
    witnessed e.occasion r.subject.assessedAt paymentSource "Konkreter Aufwendungsanlass ist festgestellt",
    chronology paymentSource [r.appointment.appointment,r.appointment.effective,e.occasion],
    .check "Der zugeordnete Ausgabenanlass liegt frühestens mit Amtsbeginn" (r.appointment.effective.atTime ≤ e.occasion.atTime),
    fact paymentSource "Die Aufwendung ist für diese Amtsführung erforderlich" e.incurredForThisOfficeOrNecessarilyUpcoming,
    (if r.status.category == .independent then .top else
      .deny (fact paymentSource "Aufwendung betrifft ausgeschlossene allgemeine Verwaltungskosten" e.generalAdministrativeCosts)),
    match r.key.kind with
    | .expenseAdvance => .all [
        .check "Kein Vorschuss des Jugendamts in entsprechender Anwendung von § 6 Abs. 2 VBVG"
          (r.status.category != .publicAuthority),
        .deny (fact paymentSource "Genau dieser beanspruchte Vorschussbetrag ist bereits aufgewendet" e.actuallyIncurred)]
    | .expenseRefund => .all [
        fact paymentSource "Eigener tatsächlicher Aufwand ist in diesem Umfang entstanden" e.actuallyIncurred,
        if r.status.category == .publicAuthority then r.resource .notIndigent paymentSource else .top]
    | .professionalServiceRefund => .all [
        .check "Berufsdienst als Aufwendungsersatz steht in diesem Zweig nur dem selbstständigen Berufspfleger zu"
          (r.status.category == .independent),
        fact paymentSource "Der zu Gewerbe oder Beruf gehörende Dienst wurde tatsächlich erbracht" e.actuallyIncurred,
        fact paymentSource "Dieser konkrete Betrag wird für den Berufsdienst anstelle der Vergütung beansprucht"
          e.professionalServiceInLieuOfFee]
    | .hourlyFee | .installment => .bottom]

structure DatedClaimEvent where
  event : Occurrence
  date : Deadlines.Date
  legallyMappedDate : Evidence := .unknown
  deriving Repr

def DatedClaimEvent.known (e : DatedClaimEvent) (c : Subject) : Guard := .all [
  witnessed e.event c.assessedAt paymentSource "Fristbezogener Vorgang",
  fact paymentSource ("Für den konkreten Vorgang rechtlich maßgeblicher Tag: " ++ Deadlines.dateText e.date) e.legallyMappedDate]

inductive FilingRoute where
  | atCuratorshipCourt (court : String)
  | againstProtectedPerson (person : String)
  | againstTreasury (office : String)
  deriving Repr

def FilingRoute.relatesTo (route : FilingRoute) (r : Review) (payer : Payer) : Guard :=
  match route,payer with
  | .atCuratorshipCourt court,.protectedPerson | .atCuratorshipCourt court,.treasury _ =>
    .check "Geltendmachung bei dem Gericht dieser Pflegschaft wirkt gegen Pflegling und Staatskasse"
      (!court.isEmpty && court == r.appointment.key.orderingCourt)
  | .againstProtectedPerson person,.protectedPerson | .againstProtectedPerson person,.treasury _ =>
    .check "Geltendmachung gegen genau den Pflegling wirkt auch gegenüber der Staatskasse"
      (!person.isEmpty && person == r.key.personUnderCuratorship)
  | .againstTreasury office,.treasury payerOffice =>
    .check "Die gerichtliche Geltendmachung betrifft die begehrte Staatskasse"
      (!office.isEmpty && office == payerOffice)
  | .againstTreasury _,.protectedPerson =>
    .check "Eine allein gegen die Staatskasse gerichtete Forderung wirkt in diesem Modell unmittelbar gegen den Pflegling" false
  | _,.unknown => gap paymentSource "Empfängerprüfung verlangt den konkret beanspruchten Schuldner"

structure Filing where
  claim : ClaimKey
  received : DatedClaimEvent
  route : FilingRoute
  validJudicialFilingForThisExactClaim : Evidence := .unknown
  entireClaimAsserted : Evidence := .unknown
  determinedAmount : Datum Amount := .unknown
  afterAccrualAtSharedMark : Evidence := .unknown
  deriving Repr

structure CourtDeadline where
  claim : ClaimKey
  order : DatedClaimEvent
  deadlineDay : Deadlines.Date
  lawfullyDeterminedOrExtendedWithRequiredWarning : Evidence := .unknown
  deriving Repr

inductive DeadlineRoute where
  | ordinary (noSpecialDeadlineVerified : Evidence)
  | setByCourt (order : CourtDeadline)
  | unresolved | disputed
  deriving Repr

structure FilingReview where
  claim : ClaimKey
  accrual : DatedClaimEvent
  checkedAccrualOfExactClaim : Evidence := .unknown
  asOf : Deadlines.Date
  actualAsOfDate : Evidence := .unknown
  calendar : AdultCareExpenseDeadlines.FilingCalendar
  term : DeadlineRoute
  filing : Option Filing := none
  fileCompleteAsToAnyOtherTimelyFiling : Evidence := .unknown
  deriving Repr

def FilingReview.base (w : FilingReview) (r : Review) : Guard :=
  if w.claim != r.key then gap paymentSource "Fristakte und Anspruchsgrund stimmen überein"
  else .all [
    w.accrual.known r.subject,
    .check "Anspruch entsteht frühestens mit Wirksamwerden der Bestellung"
      (r.appointment.effective.atTime ≤ w.accrual.event.atTime),
    fact paymentSource "Die konkrete Vergütungs- oder Aufwendungsersatzforderung entstand am belegten Anfangstag"
      w.checkedAccrualOfExactClaim,
    fact paymentSource "Bewertungszeitpunkt ist demselben rechtlich maßgeblichen Kalender zugeordnet" w.actualAsOfDate,
    .check "Die Entstehung ist bis zum rechtlichen Bewertungsdatum festgestellt" (compare w.accrual.date w.asOf != .gt)]

private def confirmedDate (day : Deadlines.Date) (grounds : Guard) : Option Deadlines.Date × Guard :=
  (if grounds.established then some day else none,grounds)

def FilingReview.boundary (w : FilingReview) (r : Review) : Option Deadlines.Date × Guard :=
  let common := w.base r
  match w.term with
  | .ordinary checked =>
    confirmedDate (w.accrual.date.addMonthsClip (Std.Time.Month.Offset.ofNat 15)) (.all [common,
      fact paymentSource "Die gesetzliche Frist gilt nach Prüfung etwaiger abweichender Gerichtsentscheidungen"
        (if checked == .no then .unknown else checked)])
  | .setByCourt order =>
    if order.claim != r.key then (none,gap paymentSource "Gerichtliche Fristbestimmung für dieselbe Anspruchsposition")
    else confirmedDate order.deadlineDay (.all [common,order.order.known r.subject,
      chronology paymentSource [w.accrual.event,order.order.event],
      .check "Die wirksam gesetzte Grenze folgt wenigstens der Entstehung und dem Beschluss"
        (compare w.accrual.date order.deadlineDay != .gt && compare order.order.date order.deadlineDay != .gt),
      fact paymentSource "Gericht hat die Frist einschließlich notwendiger Belehrung oder Verlängerung konkret rechtmäßig bestimmt"
        (if order.lawfullyDeterminedOrExtendedWithRequiredWarning == .no then .unknown
         else order.lawfullyDeterminedOrExtendedWithRequiredWarning)])
  | .unresolved => (none,gap paymentSource "Maßgebliche gesetzliche oder gerichtliche Frist muss noch feststehen")
  | .disputed => (none,fact paymentSource "Maßgebliche Fristentscheidung wird widersprüchlich dokumentiert" .disputed)

def FilingReview.saved (w : FilingReview) (r : Review) (payer : Payer) (amount : Amount) : Guard :=
  if w.claim != r.key then gap paymentSource "Eingangsakte muss die konkret geprüfte Forderung betreffen"
  else match w.filing with
  | none => if w.fileCompleteAsToAnyOtherTimelyFiling == .yes then
      fact paymentSource "Die vollständige Akte bestätigt, dass rechtzeitige gerichtliche Geltendmachung unterblieb" .no
    else gap paymentSource "Gerichtliche Geltendmachung in der maßgeblichen Frist noch festzustellen"
  | some filed =>
    if filed.claim != r.key then gap paymentSource "Gerichtlicher Eingang betrifft diese konkrete Anspruchsposition"
    else
      let (lastDay,termApplies) := w.boundary r
      let chosenOrder := match w.term with
        | .setByCourt order => if order.claim == r.key then [order.order.event] else []
        | _ => []
      .all [termApplies,
        filed.received.known r.subject,
        chronology paymentSource ([w.accrual.event,filed.received.event] ++ chosenOrder),
        ordered paymentSource "Geltendmachung folgt der Anspruchsentstehung" w.accrual.event
          filed.received.event filed.afterAccrualAtSharedMark,
        .check "Gerichtliches Eingangsdatum und Entstehungsdatum sind zeitlich vereinbar"
          (compare w.accrual.date filed.received.date != .gt && compare filed.received.date w.asOf != .gt),
        filed.route.relatesTo r payer,
        fact paymentSource "Es liegt eine wirksame gerichtliche Geltendmachung gerade dieser Forderung vor"
          filed.validJudicialFilingForThisExactClaim,
        fact paymentSource "Geltendmachung erfasst den gesamten zur Prüfung vorgelegten Betrag" filed.entireClaimAsserted,
        (match w.term,filed.determinedAmount with
         | _,.found money =>
            if filed.entireClaimAsserted == .yes && money.sixtiethsOfCent < amount.sixtiethsOfCent then
              fact paymentSource "Positive Vollgeltendmachung widerspricht dem geringeren bezifferten Betrag" .disputed
            else .top
         | _,.disputed => fact paymentSource "Historischer Umfang der Anspruchsbezifferung ist streitig" .disputed
         | .setByCourt _,.unknown => gap paymentSource "Der Anspruch muss bei gerichtlich bestimmter Frist beziffert sein"
         | _,.unknown => .top),
        lastDay.elim (gap paymentSource "Gesetzlich einschlägiger letzter Tag") (fun day =>
          w.calendar.within filed.received.date day paymentSource)]

def FilingReview.survives (w : FilingReview) (r : Review) (payer : Payer) (amount : Amount) : Guard :=
  if r.key.kind == .expenseAdvance then .top
  else
    let (lastDay,termApplies) := w.boundary r
    let stillOpen := .all [termApplies,lastDay.elim (gap paymentSource "Fristgrenze kann noch nicht berechnet werden")
      (fun day => w.calendar.within w.asOf day paymentSource)]
    let filed := w.saved r payer amount
    if filed.established || stillOpen.established then .any [stillOpen,filed]
    else if w.fileCompleteAsToAnyOtherTimelyFiling == .yes then .any [stillOpen,filed]
    else .any [stillOpen,filed,gap paymentSource "Weitere fristwahrende Geltendmachung bleibt unaufgeklärt"]

private def Review.amountDue (r : Review) (payer : Payer) (candidate : Option Amount × Guard)
    (underlying : Occurrence) (timeline : Option FilingReview) : Guard := match candidate with
  | (none,assessment) => .all [assessment,gap paymentSource "Ein konkreter Geldbetrag ist noch nicht ermittelt"]
  | (some amount,assessment) => .all [
      assessment,r.owesFrom payer,
      if r.key.kind == .expenseAdvance then .top
      else timeline.elim (gap paymentSource "Zeitlicher Bestand des konkreten Anspruchs nach § 2 Abs. 2 VBVG")
        (fun evidence =>
          if evidence.claim != r.key then gap paymentSource "Entstehungs- und Gerichtsakte betrifft diese konkrete Forderung"
          else .all [
            (match evidence.checkedAccrualOfExactClaim with
             | .yes => .all [
               chronology paymentSource [r.appointment.effective,underlying,evidence.accrual.event],
               .check "Forderung ist frühestens mit der jeweiligen bereits erbrachten Arbeits- oder Ersatzleistung entstanden"
                 (underlying.atTime ≤ evidence.accrual.event.atTime)]
             | .disputed => fact paymentSource "Maßgebliche Entstehung derselben Forderung ist streitig" .disputed
             | .no | .unknown => gap paymentSource "Die Entstehung dieser Forderung ist für den angegebenen Vorgang noch zu prüfen"),
            evidence.survives r payer amount])]

def Review.feeDue (r : Review) (s : Service) (rate : Rate) (payer : Payer)
    (timeline : Option FilingReview) : Guard :=
  r.amountDue payer (s.fee r rate) s.supplied timeline

def Review.expenseDue (r : Review) (e : Expense) (payer : Payer)
    (timeline : Option FilingReview) : Guard :=
  r.amountDue payer (some (.ofCents e.paidOrExpectedCents),e.qualifies r payer) e.occasion timeline

structure Award where
  claim : ClaimKey
  order : Occurrence
  court : String
  payer : Payer
  approved : Amount
  legallyGrantedForThisClaimAndDebtor : Evidence := .unknown
  deriving Repr

def Award.effective (a : Award) (r : Review) (payer : Payer) : Guard :=
  if a.claim != r.key then gap paymentSource "Bewilligung betrifft die konkret geltend gemachte Anspruchsposition"
  else .all [
    r.appointment.operates r.subject paymentSource,
    .check "Gerichtliche Bewilligung muss Gericht und genau den bezeichneten Schuldner erfassen"
      (!a.court.isEmpty && a.court == r.appointment.key.orderingCourt && a.payer == payer),
    witnessed a.order r.subject.assessedAt paymentSource "Gerichtlicher Zahlungsbeschluss für die bezeichnete Forderung",
    chronology paymentSource [r.appointment.appointment,r.appointment.effective,a.order],
    .check "Die gerichtliche Bewilligung folgt wenigstens auf die Bestellung" (r.appointment.effective.atTime ≤ a.order.atTime),
    .check "Der gerichtliche Beschluss bewilligt einen positiven Betrag" (0 < a.approved.sixtiethsOfCent),
    fact paymentSource "Die konkrete Zahlungsbewilligung ist rechtlich wirksam" a.legallyGrantedForThisClaimAndDebtor]

end GermanLegalLean.BGB.OtherCuratorshipRemuneration
