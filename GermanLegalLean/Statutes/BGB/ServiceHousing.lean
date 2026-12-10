import GermanLegalLean.Statutes.BGB.ResidentialHardship

namespace GermanLegalLean.BGB.ServiceHousing

open AvoidanceGrounds (Moment)
open LeaseObligationsAndRentReduction (LeaseRef)
open LeaseTermEndAndRenewal (CivilOccurrence)
open PerformanceBreach (Occurrence Record)
open ResidentialHardship (Review Procedure Continuation)
open ResidentialNoticePeriods (Timing DeliveryHistory AdverseClause monthStart monthEnd)
open ResidentialTerminationForm (fact gap emit)
open ResidentialTerminationGrounds (LandlordReview sameNotice)
open Std.Time

abbrev leaseLinkSource := "bgb.576.1.1.service-linked-housing-lease-after-end-of-service"
abbrev ordinaryNeedSource := "bgb.576.1.1.1.under-ten-years-to-second-following-month-for-other-worker"
abbrev workplaceNeedSource := "bgb.576.1.1.2.workplace-linked-housing-to-same-month-for-other-worker"
abbrev noticeProtectionSource := "bgb.576.2.1.adverse-departure-invalid"
abbrev balanceSource := "bgb.576a.1.1.balance-service-recipients-interests-in-hardship-review"
abbrev specialNoticeBarSource := "bgb.576a.2.1.1.no-hardship-rules-after-workplace-linked-notice"
abbrev serviceConductBarSource := "bgb.576a.2.1.2.no-hardship-on-unjustified-worker-exit-or-worker-conduct"
abbrev hardshipProtectionSource := "bgb.576a.3.1.adverse-departure-invalid"
abbrev serviceHousingSource := "bgb.576b.1.1.corresponding-lease-law-for-termination-of-qualifying-service-housing"
abbrev housingProtectionSource := "bgb.576b.2.1.adverse-departure-invalid"

structure ServiceRef where
  instrument : String
  worker : String
  recipient : String
  deriving Repr, BEq

def ServiceRef.identified (s : ServiceRef) : Bool :=
  !s.instrument.isEmpty && !s.worker.isEmpty && !s.recipient.isEmpty && s.worker != s.recipient

structure LeaseConnection where
  lease : LeaseRef
  formed : Tick
  service : ServiceRef
  employedAtFormation : Evidence := .unknown
  madeLeaseInConsiderationOfService : Evidence := .unknown
  deriving Repr

def LeaseConnection.bound (l : LeaseConnection) (t : Timing) (source : String) : Guard := .all [
  t.scope.residential source,
  .check "Werkmiete, Mieter als Dienstverpflichteter und konkretes Dienstverhältnis sind zugeordnet"
    (l.lease == t.lease.key && l.formed == t.lease.formation.atTime && l.service.identified &&
     l.service.worker == t.lease.key.tenant),
  fact source "Das bezeichnete Dienstverhältnis bestand bei Abschluss der Wohnraummiete" l.employedAtFormation,
  fact source "Die Wohnung wurde mit Rücksicht auf dieses Dienstverhältnis vermietet" l.madeLeaseInConsiderationOfService]

structure EndOfService where
  service : ServiceRef
  firstAfter : CivilOccurrence
  relationshipLegallyEndedAtPoint : Evidence := .unknown
  deriving Repr

def EndOfService.onTerminationReceipt (e : EndOfService) (l : LeaseConnection) (t : Timing) : Guard := .all [
  .check "Beleg zum tatsächlichen Dienstende betrifft das mit der Werkmiete verbundene Dienstverhältnis"
    (e.service == l.service),
  e.firstAfter.verifiedThrough t.asOf leaseLinkSource "Gesicherter tatsächlicher Endzeitpunkt des Dienstverhältnisses",
  fact leaseLinkSource "Das Dienstverhältnis endete rechtlich zu diesem ersten ausgeschlossenen Zeitpunkt"
    e.relationshipLegallyEndedAtPoint,
  .check "Die Wohnraumkündigung geht nach dem Ende des Dienstverhältnisses zu"
    (e.firstAfter.event.atTime ≤ t.scope.atTime)]

structure SubsequentNeed where
  service : ServiceRef
  dwelling : String
  nextRequiredService : String
  nominatedWorker : Option String
  specificNeedForDifferentPersonRequiredToPerformService : Evidence := .unknown
  deriving Repr

def SubsequentNeed.applies (n : SubsequentNeed) (l : LeaseConnection) (source : String) : Guard := .all [
  .check "Betriebsbedarf und konkreter Dienst des künftigen Nutzers sind dieser Wohnung zugeordnet"
    (n.service == l.service && n.dwelling == l.lease.thing && !n.nextRequiredService.isEmpty &&
      (n.nominatedWorker.all fun person => !person.isEmpty && person != l.service.worker)),
  fact source "Die Räume werden für eine andere Person mit der konkreten Dienstverpflichtung benötigt"
    n.specificNeedForDifferentPersonRequiredToPerformService]

inductive WorkplaceRelation where
  | immediateFunctional | immediateLocal | distant | unknown | disputed
  deriving Repr

structure WorkplaceUse where
  service : ServiceRef
  dwelling : String
  worksite : String
  relation : WorkplaceRelation
  originalServiceNatureRequiredThisHousing : Evidence := .unknown
  successorNeedsThisHousingForSameReason : Evidence := .unknown
  deriving Repr

def WorkplaceUse.applies (w : WorkplaceUse) (l : LeaseConnection) : Guard := .all [
  .check "Die Arbeitsstätte und der Raum betreffen dasselbe Dienstverhältnis"
    (w.service == l.service && w.dwelling == l.lease.thing && !w.worksite.isEmpty),
  (match w.relation with
   | .immediateFunctional | .immediateLocal => .top
   | .distant => .bottom
   | .unknown => gap workplaceNeedSource "Unmittelbare Beziehung oder Nähe zur Arbeitsstätte"
   | .disputed => fact workplaceNeedSource "Unmittelbare Beziehung oder Nähe zur Arbeitsstätte ist streitig" .disputed),
  fact workplaceNeedSource "Die Art des Dienstes erforderte die Überlassung des bezeichneten arbeitsplatzbezogenen Wohnraums"
    w.originalServiceNatureRequiredThisHousing,
  fact workplaceNeedSource "Der andere Dienstverpflichtete benötigt die Wohnung aus demselben Funktionsgrund"
    w.successorNeedsThisHousingForSameReason]

structure NoticeReview where
  connection : LeaseConnection
  timing : Timing
  serviceEnd : EndOfService
  needed : SubsequentNeed
  indefiniteTenancy : Evidence := .unknown
  deriving Repr

def NoticeReview.base (r : NoticeReview) : Guard :=
  r.timing.byReceipt leaseLinkSource fun _ => .all [
    r.connection.bound r.timing leaseLinkSource,r.serviceEnd.onTerminationReceipt r.connection r.timing,
    .check "Der Vermieter kündigt den bezeichneten Werkmietvertrag"
      (r.timing.notice.partyGivingNotice == r.timing.lease.key.landlord),
    fact leaseLinkSource "Dieser Werkmietvertrag kann als unbefristete Miete ordentlich gekündigt werden" r.indefiniteTenancy]

private def underTenByBasis (delivery access : Moment) (basis : Deadlines.StartBasis) : Guard :=
  let checkEnd basis :=
    match (Deadlines.periodEnd delivery.day basis (.years 10)).toOption with
    | some tenth => .check "Bei Zugang sind zehn Jahre seit der maßgeblichen Überlassung noch nicht abgelaufen"
        ((compare access.day tenth.lastDay).isLE)
    | none => gap ordinaryNeedSource "Kalendermäßig bestimmter Ablauf von zehn Jahren seit Überlassung"
  match basis with
  | .event | .duringDay => checkEnd .event
  | .dayStart => .all [
      .check "Der rechtlich zugrunde gelegte Tagesbeginn stimmt mit dem belegten Zeitpunkt überein"
        (delivery.second.val == 0),checkEnd .dayStart]
  | .unknown =>
    if delivery.second.val != 0 then checkEnd .event
    else
      let byEvent := checkEnd .event
      let byDayStart := checkEnd .dayStart
      if byEvent.established == byDayStart.established &&
          byEvent.established false == byDayStart.established false then byEvent
      else gap ordinaryNeedSource "Ob die Überlassung als Ereignis oder bereits der Tagesbeginn den Lauf von zehn Jahren bestimmt"
  | .disputed => fact ordinaryNeedSource "Maßgeblicher Beginn der zehn Jahre ist streitig" .disputed

def NoticeReview.underTen (r : NoticeReview) (delivery : DeliveryHistory) (basis : Deadlines.StartBasis := .unknown) : Guard :=
  r.timing.byReceipt ordinaryNeedSource fun access => .all [
    delivery.checked r.timing access,
    .check "Die tatsächliche Überlassung ist bei Zugang bereits erfolgt"
      (access.tick?.any (delivery.occurred.event.atTime ≤ ·)),
    underTenByBasis delivery.occurred.civil access basis]

def NoticeReview.shortOrdinary (r : NoticeReview) (delivery : DeliveryHistory) (basis : Deadlines.StartBasis := .unknown) : Guard :=
  r.timing.byReceipt ordinaryNeedSource fun reached => .all [
    r.base,r.underTen delivery basis,r.needed.applies r.connection ordinaryNeedSource,
    r.timing.monthlyWith 0 ordinaryNeedSource reached]

def NoticeReview.sameMonth (r : NoticeReview) (workplace : WorkplaceUse) : Guard :=
  r.timing.byReceipt workplaceNeedSource fun reached => .all [
    r.base,r.needed.applies r.connection workplaceNeedSource,workplace.applies r.connection,
    .check "Für die Funktionswohnung ist zum Ablauf des bezeichneten Monats gekündigt"
      (r.timing.lastDay == monthEnd r.timing.lastDay),
    r.timing.calendar.third (monthStart r.timing.lastDay) reached workplaceNeedSource]

inductive SpecialPeriod where
  | secondFollowingMonth (delivery : DeliveryHistory) (basis : Deadlines.StartBasis := .unknown)
  | currentMonth (workplace : WorkplaceUse)
  deriving Repr

def NoticeReview.substantive (r : NoticeReview) (ordinary : LandlordReview) : Guard := .all [
  .check "Der berechtigte Grund ist für genau dieselbe Werkmietkündigung geprüft"
    (sameNotice r.timing ordinary.timing),
  r.timing.notice.meetsWrittenForm r.timing.lease r.timing.asOf,ordinary.core]

def NoticeReview.effective (r : NoticeReview) (basis : SpecialPeriod) (ordinary : LandlordReview) : Guard :=
  .all [r.substantive ordinary,match basis with
    | .secondFollowingMonth delivery startingBasis => r.shortOrdinary delivery startingBasis
    | .currentMonth w => r.sameMonth w]

def NoticeReview.findings (r : NoticeReview) (delivery : Option DeliveryHistory := none)
    (workplace : Option WorkplaceUse := none) (clause : Option AdverseClause := none)
    (basis : Deadlines.StartBasis := .unknown) : List (Branch String) :=
  let subject := r.timing.lease.key.subject
  [emit "576-service-lease-after-service-ended" [leaseLinkSource] subject
    "Die Beendigung des Dienstverhältnisses eröffnet für die bezeichnete Werkmiete die Prüfung der besonderen Fristen." r.base] ++
  delivery.toList.map (fun d => emit "576-less-than-ten-years-and-other-worker" [ordinaryNeedSource] subject
    "Nach weniger als zehn Jahren Überlassung und bei Betriebsbedarf ist die Frist zum Ablauf des übernächsten Monats gewahrt."
    (r.shortOrdinary d basis)) ++
  workplace.toList.map (fun w => emit "576-functional-home-same-month" [workplaceNeedSource] subject
    "Wegen des arbeitsplatzbezogenen Funktionsbedarfs ist die besondere Frist bis zum Ablauf dieses Monats gewahrt."
    (r.sameMonth w)) ++
  clause.toList.map fun a => emit "576-adverse-agreement-invalid" [noticeProtectionSource] subject
    "Die zum Nachteil des Mieters von § 576 BGB abweichende Vereinbarung ist unwirksam."
    (.all [r.connection.bound r.timing noticeProtectionSource,a.ineffective r.timing.lease r.timing.asOf noticeProtectionSource])

inductive HousingNoticeBasis where
  | shortened (ordinary : LandlordReview) (basis : SpecialPeriod)
  | another (legallyEffectiveOrdinaryNotice : Evidence)
  | unknown | disputed
  deriving Repr

structure ExitCause where
  service : ServiceRef
  legalCauseOfUnjustifiedExit : Occurrence
  exitedThroughWorker : Evidence := .unknown
  recipientGaveWorkerLegallyJustifyingCause : Evidence := .unknown
  workerConductGaveRecipientLegallyJustifyingCause : Evidence := .unknown
  deriving Repr

def ExitCause.excludes (x : ExitCause) (l : LeaseConnection) (t : Timing) : Guard := .all [
  .check "Auflösung oder Anlass betrifft das bezeichnete Dienstverhältnis"
    (x.service == l.service && !x.legalCauseOfUnjustifiedExit.name.isEmpty &&
      x.legalCauseOfUnjustifiedExit.atTime ≤ t.scope.atTime),
  x.legalCauseOfUnjustifiedExit.observed t.asOf "Der maßgebliche Auflösungsvorgang oder gesetzlich begründete Anlass ist festgestellt"
    [serviceConductBarSource],
  .any [
    .all [fact serviceConductBarSource "Der Mieter hat dieses Dienstverhältnis gelöst" x.exitedThroughWorker,
      .deny (fact serviceConductBarSource "Der Dienstberechtigte hat hierzu gesetzlich begründeten Anlass gegeben"
        x.recipientGaveWorkerLegallyJustifyingCause)],
    fact serviceConductBarSource "Das Verhalten des Mieters gab dem Dienstberechtigten gesetzlich begründeten Anlass zur Auflösung"
      x.workerConductGaveRecipientLegallyJustifyingCause]]

structure HardshipReview where
  notice : NoticeReview
  basis : HousingNoticeBasis
  exitCause : Record ExitCause := {}
  interestsAssessedFor : String
  serviceRecipientInterestsLawfullyWeighed : Evidence := .unknown
  deriving Repr

def HardshipReview.base (r : HardshipReview) (source : String) : Guard :=
  r.notice.timing.byReceipt source fun _ => .all [
    r.notice.connection.bound r.notice.timing source,
    r.notice.timing.scope.withinForProvision .hardshipObjection,
    .check "Das Härteverfahren betrifft die Kündigung des Werkmietvermieters"
      (r.notice.timing.notice.partyGivingNotice == r.notice.timing.lease.key.landlord),
    match r.basis with
    | .shortened ordinary basis => r.notice.effective basis ordinary
    | .another e => fact source "Die konkret zugeordnete anderweitige ordentliche Werkmietkündigung ist rechtlich maßgeblich" e
    | .unknown => gap source "Maßgeblicher Kündigungsweg der Werkmiete"
    | .disputed => fact source "Maßgeblicher Kündigungsweg der Werkmiete ist streitig" .disputed]

def HardshipReview.functionalBar (r : HardshipReview) : Guard := .all [
  r.base specialNoticeBarSource,
  match r.basis with
  | .shortened _ (.currentMonth _) => .top
  | .shortened _ (.secondFollowingMonth _ _) | .another _ => .bottom
  | .unknown => gap specialNoticeBarSource "Kündigung nach § 576 Abs. 1 Nr. 2 BGB"
  | .disputed => fact specialNoticeBarSource "Rechtsgrund der Werkmietkündigung ist streitig" .disputed]

def HardshipReview.causedBar (r : HardshipReview) : Guard := .all [
  r.base serviceConductBarSource,
  r.exitCause.guard "Gesetzlicher Ausschluss wegen Auflösung oder Verhaltens in diesem Dienstverhältnis"
    [serviceConductBarSource] (fun cause => cause.excludes r.notice.connection r.notice.timing)]

def HardshipReview.considerRecipient (r : HardshipReview) : Guard := .all [
  r.base balanceSource,.deny r.functionalBar,.deny r.causedBar,
  .check "Die abzuwägenden Belange gehören dem konkret bezeichneten Dienstberechtigten"
    (r.interestsAssessedFor == r.notice.connection.service.recipient),
  fact balanceSource "Die Belange dieses Dienstberechtigten sind zusätzlich rechtlich berücksichtigt"
    r.serviceRecipientInterestsLawfullyWeighed]

def HardshipReview.continues (r : HardshipReview) (h : Review) (p : Procedure) (d : Continuation) : Guard := .all [
  r.considerRecipient,
  .check "Interessenabwägung, Werkmietkündigung und Härtewiderspruch betreffen dieselbe Kündigung"
    (sameNotice r.notice.timing h.context.timing),
  d.demand h p]

def HardshipReview.findings (r : HardshipReview) (clause : Option AdverseClause := none) : List (Branch String) :=
  let subject := r.notice.timing.lease.key.subject
  [emit "576a-consider-service-recipients-interests" [balanceSource] subject
    "Bei der Härteprüfung sind die Belange des bezeichneten Dienstberechtigten zusätzlich berücksichtigt."
    r.considerRecipient,
   emit "576a-functional-termination-excludes-hardship" [specialNoticeBarSource] subject
    "Die nach § 576 Abs. 1 Nr. 2 erklärte Kündigung schließt §§ 574 bis 574c BGB aus." r.functionalBar,
   emit "576a-service-exit-or-conduct-excludes-hardship" [serviceConductBarSource] subject
    "Der festgestellte Auflösungsgrund des Dienstverhältnisses schließt §§ 574 bis 574c BGB aus." r.causedBar] ++
  clause.toList.map fun a => emit "576a-adverse-agreement-invalid" [hardshipProtectionSource] subject
    "Die zum Nachteil des Mieters von § 576a BGB abweichende Vereinbarung ist unwirksam."
    (.all [r.notice.connection.bound r.notice.timing hardshipProtectionSource,
      r.notice.timing.scope.withinForProvision .hardshipObjection,
      a.ineffective r.notice.timing.lease r.notice.timing.asOf hardshipProtectionSource])

structure ServiceHousingRef where
  service : ServiceRef
  dwelling : String
  agreement : String
  deriving Repr, BEq

structure ServiceHousingFacts where
  ref : ServiceHousingRef
  delivery : CivilOccurrence
  review : Tick
  housingGrantedAsPartOfServiceRatherThanSeparateLease : Evidence := .unknown
  residentialUnderPinnedRegime : Evidence := .unknown
  deriving Repr

def ServiceHousingFacts.bound (f : ServiceHousingFacts) (source : String) : Guard := .all [
  .check "Dienstverhältnis und überlassene Werkdienstwohnung sind einzeln bezeichnet"
    (f.ref.service.identified && !f.ref.dwelling.isEmpty && !f.ref.agreement.isEmpty),
  f.delivery.verifiedThrough f.review source "Überlassung der konkret bezeichneten Werkdienstwohnung",
  fact source "Die Werkdienstwohnung wurde im Rahmen des bezeichneten Dienstverhältnisses überlassen"
    f.housingGrantedAsPartOfServiceRatherThanSeparateLease,
  fact source "Die Wohnung und ihre Überlassung fallen unter die geprüfte Fassung des Wohnraummietrechts"
    f.residentialUnderPinnedRegime]

structure HousingEnd where
  ref : ServiceHousingRef
  examinedEnd : Occurrence
  endingConcernsHousingRelationship : Evidence := .unknown
  workerFurnishedPredominantly : Evidence := .unknown
  workerResidesWithFamily : Evidence := .unknown
  workerResidesWithLastingHousehold : Evidence := .unknown
  deriving Repr

def HousingEnd.protectedUse (e : HousingEnd) (f : ServiceHousingFacts) : Guard := .all [
  f.bound serviceHousingSource,
  .check "Ausstattung und Haushalt betreffen gerade die bezeichnete Werkdienstwohnung" (e.ref == f.ref),
  .any [
    fact serviceHousingSource "Der Dienstverpflichtete hat den Wohnraum überwiegend mit Einrichtungsgegenständen ausgestattet"
      e.workerFurnishedPredominantly,
    fact serviceHousingSource "Der Dienstverpflichtete wohnt in diesem Wohnraum mit seiner Familie"
      e.workerResidesWithFamily,
    fact serviceHousingSource "Der Dienstverpflichtete wohnt dort in einem auf Dauer angelegten gemeinsamen Haushalt"
      e.workerResidesWithLastingHousehold]]

def HousingEnd.appliesLeaseRules (e : HousingEnd) (f : ServiceHousingFacts) : Guard := .all [
  e.protectedUse f,
  .check "Geprüfte Beendigung betrifft dieselbe Werkdienstwohnung nach ihrer Überlassung"
    (!e.examinedEnd.name.isEmpty && f.delivery.event.atTime ≤ e.examinedEnd.atTime),
  e.examinedEnd.observed f.review "Beendigungsvorgang bezüglich dieser Werkdienstwohnung ist nachgewiesen" [serviceHousingSource],
  fact serviceHousingSource "Die rechtlich untersuchte Beendigung betrifft die Gebrauchsüberlassung des Wohnraums"
    e.endingConcernsHousingRelationship]

structure ServiceHousingClause where
  ref : ServiceHousingRef
  agreed : Occurrence
  adverselyDepartsFromProtection : Evidence := .unknown
  deriving Repr

def ServiceHousingClause.ineffective (a : ServiceHousingClause) (f : ServiceHousingFacts) (e : HousingEnd) : Guard := .all [
  e.protectedUse f,
  .check "Vereinbarung und Beendigung betreffen genau das bezeichnete Wohndienstverhältnis"
    (a.ref == f.ref && !a.agreed.name.isEmpty),
  a.agreed.observed f.review "Die konkret geprüfte Abweichung ist vereinbart" [housingProtectionSource],
  fact housingProtectionSource "Die Abweichung von der entsprechenden Beendigungsschutzregel benachteiligt den Dienstverpflichteten"
    a.adverselyDepartsFromProtection]

def HousingEnd.findings (e : HousingEnd) (f : ServiceHousingFacts) (clause : Option ServiceHousingClause := none) :
    List (Branch String) :=
  let subject := f.ref.agreement ++ " · " ++ f.ref.dwelling
  emit "576b-lease-termination-rules-apply-correspondingly" [serviceHousingSource] subject
    "Für die Beendigung dieser Werkdienstwohnung gelten die mietrechtlichen Vorschriften entsprechend."
    (e.appliesLeaseRules f) :: clause.toList.map fun a =>
      emit "576b-adverse-agreement-invalid" [housingProtectionSource] subject
        "Die zum Nachteil des Dienstverpflichteten von § 576b BGB abweichende Vereinbarung ist unwirksam."
        (a.ineffective f e)

namespace Examples

open LeaseObligationsAndRentReduction (LeaseContext)
open ResidentialNoticePeriods (Calendar)
open ResidentialTerminationGrounds (Ground)

private def moment (year : Year.Offset) (month : Month.Ordinal) (day : Day.Ordinal)
    (seconds : Fin 86400 := 0) : Moment :=
  ⟨PlainDate.ofYearMonthDayClip year month day,seconds⟩
private def clock (m : Moment) : Tick := m.tick?.getD 0
private def event (name : String) (m : Moment) : Occurrence := ⟨name,clock m,.yes⟩
private def civil (name : String) (m : Moment) : CivilOccurrence := ⟨event name m,m⟩
private def formed := clock (moment 2018 4 16)
private def reviewed := clock (moment 2032 1 18)
private def key : LeaseRef := ⟨"Werkmietvertrag W46","Werftstraße 53, Wohnung 4","Eda Jordan","Milad Mertens"⟩
private def residence : LeaseContext :=
  ⟨key,⟨"Abschluss Werkmiete W46",formed,.yes⟩,⟨formed,none,reviewed,.yes⟩,reviewed,
    .residential,.yes,.yes,.yes⟩
private def job : ServiceRef := ⟨"Dienstverhältnis Nr. H4","Milad Mertens","Hafendienst HPS GmbH"⟩
private def connection : LeaseConnection := ⟨key,formed,job,.yes,.yes⟩
private def finish : EndOfService := ⟨job,civil "Dienstende H4" (moment 2031 8 31 2500),.yes⟩
private def need : SubsequentNeed := ⟨job,key.thing,"Hafendienst H5",some "Mei Tran",.yes⟩
private def workplace : WorkplaceUse := ⟨job,key.thing,"Hafentor 5",.immediateLocal,.yes,.yes⟩
private def calendar : Calendar :=
  ⟨"Bremen",.yes,[⟨(moment 2031 9 1).day,"Bremen",.no⟩,⟨(moment 2031 9 2).day,"Bremen",.no⟩,
    ⟨(moment 2031 9 3).day,"Bremen",.no⟩],.unknown⟩
private def signed : Form.Facts := {declarations := .single {actualDocument := .yes,handwrittenNameSignature := .yes}}
private def timing (made received : Moment) (last : PlainDate) : Timing :=
  let id := "Ordentliche Kündigung der Werkmiete T46"
  let receipt := clock received
  let issued := clock made
  ⟨⟨residence,receipt,⟨none,.yes⟩,⟨none,.yes⟩,⟨none,.yes⟩,⟨none,.yes⟩⟩,
    ⟨key,formed,⟨id,issued,.yes⟩,key.landlord,key.tenant,.yes,.yes,signed⟩,
    reviewed,.occurred received,some (.assessed ⟨id,key.tenant,⟨issued,receipt,.yes,.yes⟩,.yes⟩),last,calendar⟩
private def notice : NoticeReview :=
  ⟨connection,timing (moment 2031 9 2) (moment 2031 9 3 86399) (moment 2031 11 30).day,finish,need,.yes⟩
private def functionNotice : NoticeReview :=
  {notice with timing := {notice.timing with lastDay := (moment 2031 9 30).day}}
private def lateFunction : NoticeReview :=
  {notice with timing := timing (moment 2031 9 2) (moment 2031 9 4) (moment 2031 9 30).day}
private def handover (when : Moment) : DeliveryHistory :=
  let happened := civil "Tatsächliche Erstübergabe Werkmiete W46" when
  ⟨key,⟨key,key.thing,happened.event,.yes⟩,happened,.yes⟩
private def lessThanTen := handover (moment 2024 2 11)
private def atTenthYearEnd := handover (moment 2021 9 3)
private def moreThanTen := handover (moment 2021 9 2)
private def landlordGround (t : Timing) (credible : Evidence := .yes) : LandlordReview :=
  let ground : Ground := ⟨⟨key,formed,t.notice.made.name,"Betriebsbedarf für Dienst H5"⟩,
    event "Konkreter Betriebsbedarf entstanden" (moment 2031 8 28),
    .otherLegitimate "Berechtigtes Interesse wegen betrieblichen Wohnraumbedarfs" credible,.inOriginalNotice .yes⟩
  ⟨t,[ground],.yes,.no,.yes,.yes⟩
private def adverse : AdverseClause := ⟨key,formed,⟨"Nachteilige Vereinbarung W46",formed,.yes⟩,.yes,.yes⟩

private def balanced : HardshipReview :=
  ⟨notice,.another .yes,⟨none,.yes⟩,job.recipient,.yes⟩
private def excludedFunction : HardshipReview :=
  ⟨functionNotice,.shortened (landlordGround functionNotice.timing) (.currentMonth workplace),⟨none,.yes⟩,job.recipient,.yes⟩
private def exit : ExitCause :=
  ⟨job,event "Dienstlösung auf Initiative des Mieters" (moment 2031 8 29),.yes,.no,.no⟩
private def unexcusedWorkerExit : HardshipReview := {balanced with exitCause := ⟨some exit,.yes⟩}
private def employerLegallyCaused : HardshipReview :=
  {balanced with exitCause := ⟨some {exit with exitedThroughWorker := .no,workerConductGaveRecipientLegallyJustifyingCause := .yes},.yes⟩}

private def lodging : ServiceHousingFacts :=
  ⟨⟨job,"Hafentor 5, Bereitschaftswohnung 3","Wohnraumüberlassung zu Dienst H4"⟩,
    civil "An Dienstverpflichteten übergeben" (moment 2025 7 14),reviewed,.yes,.yes⟩
private def exitLodging : HousingEnd :=
  ⟨lodging.ref,event "Beendigung der Wohnraumüberlassung" (moment 2031 10 15),.yes,.no,.no,.yes⟩
private def housingClause : ServiceHousingClause :=
  ⟨lodging.ref,event "Klausel zur Räumung vereinbart" (moment 2025 7 12),.yes⟩

set_option maxHeartbeats 25000000
set_option maxRecDepth 17000

theorem shortened_three_month_period_requires_actual_service_end_and_under_ten_years :
    (notice.shortOrdinary lessThanTen).established ∧
    (notice.shortOrdinary atTenthYearEnd .event).established ∧
    (notice.shortOrdinary atTenthYearEnd .dayStart).established false ∧
    (notice.shortOrdinary atTenthYearEnd).established = false ∧
    (notice.shortOrdinary atTenthYearEnd).established false = false ∧
    (notice.effective (.secondFollowingMonth atTenthYearEnd .event) (landlordGround notice.timing)).established ∧
    (notice.effective (.secondFollowingMonth atTenthYearEnd .dayStart) (landlordGround notice.timing)).established false ∧
    (notice.shortOrdinary moreThanTen).established false ∧
    ({notice with serviceEnd := {finish with firstAfter := civil "Späteres Dienstende" (moment 2031 9 4)}}.base).established false ∧
    ({notice with needed := {need with nominatedWorker := some key.tenant}}.shortOrdinary lessThanTen).established false := by decide

theorem functional_housing_needs_same_workplace_reason_and_underlying_lawful_notice :
    (functionNotice.sameMonth workplace).established ∧
    (lateFunction.sameMonth workplace).established false ∧
    (functionNotice.sameMonth {workplace with successorNeedsThisHousingForSameReason := .no}).established false ∧
    (functionNotice.effective (.currentMonth workplace) (landlordGround functionNotice.timing)).established ∧
    (functionNotice.effective (.currentMonth workplace) (landlordGround functionNotice.timing .no)).established false := by decide

theorem hardship_includes_service_recipients_separate_interests_except_for_two_exclusions :
    balanced.considerRecipient.established ∧
    ({balanced with interestsAssessedFor := key.landlord}.considerRecipient).established false ∧
    excludedFunction.functionalBar.established ∧ excludedFunction.considerRecipient.established false ∧
    unexcusedWorkerExit.causedBar.established ∧ employerLegallyCaused.causedBar.established ∧
    ({balanced with exitCause := ⟨some {exit with recipientGaveWorkerLegallyJustifyingCause := .yes},.yes⟩}.causedBar).established false := by decide

theorem service_housing_ends_under_lease_rules_if_furnishings_or_family_or_lasting_household :
    (exitLodging.appliesLeaseRules lodging).established ∧
    ({exitLodging with workerResidesWithLastingHousehold := .no,workerFurnishedPredominantly := .yes}.appliesLeaseRules lodging).established ∧
    ({exitLodging with workerResidesWithLastingHousehold := .no,workerResidesWithFamily := .yes}.appliesLeaseRules lodging).established ∧
    ({exitLodging with workerResidesWithLastingHousehold := .no}.appliesLeaseRules lodging).established false ∧
    (exitLodging.appliesLeaseRules {lodging with housingGrantedAsPartOfServiceRatherThanSeparateLease := .no}).established false ∧
    (housingClause.ineffective lodging exitLodging).established := by decide

private def demo (id text : String) (results : List (Branch String)) : PackageCase :=
  ⟨"SWH-" ++ id,text,results,some reviewed,[],[]⟩

def cases : List PackageCase := [
  demo "576-WERKMIETE-DIENSTENDE-UND-ERSATZKRAFT" "Das Dienstverhältnis ist beendet. Die Werkmietwohnung war seit weniger als zehn Jahren überlassen und wird für eine andere Dienstkraft benötigt."
    (notice.findings (some lessThanTen) none (some adverse)),
  demo "576-ZEHN-JAHRE-BEI-ZUGANG-ABGELAUFEN" "Bei Zugang sind seit der nachgewiesenen Erstüberlassung bereits zehn Jahre abgelaufen."
    (notice.findings (some moreThanTen)),
  demo "576-ZEHNJAHRESSTICHTAG-EREIGNIS" "Die Überlassung ist nachweislich ein Ereignis im Sinn des § 187 Abs. 1. Der Zugang erfolgt am kalendarischen Zehnjahresstichtag."
    (notice.findings (some atTenthYearEnd) none none .event),
  demo "576-ZEHNJAHRESSTICHTAG-TAGESBEGINN" "Die Dauer zählt nachweislich ab dem Beginn des Überlassungstags nach § 187 Abs. 2. Der Zugang erfolgt am kalendarischen Zehnjahresstichtag."
    (notice.findings (some atTenthYearEnd) none none .dayStart),
  demo "576-ZEHNJAHRESSTICHTAG-BEGINN-OFFEN" "Die Überlassung ist mit 0 Uhr erfasst. Ob ein Ereignis oder der Tagesbeginn rechtlich maßgeblich ist, bleibt offen."
    (notice.findings (some atTenthYearEnd)),
  demo "576-ARBEITSPLATZNAHE-FUNKTIONSWOHNUNG" "Die Wohnung war für den Dienst aus arbeitsplatzbezogenen Gründen erforderlich und wird aus demselben Grund für eine andere Kraft benötigt."
    (functionNotice.findings none (some workplace)),
  demo "576-FUNKTIONSWOHNUNG-ZUGANG-ZU-SPAET" "Der vierte September liegt nach dem dritten örtlich bestätigten Werktag. Die Kündigung ist zum Ablauf desselben Monats erklärt."
    (lateFunction.findings none (some workplace)),
  demo "576A-BELANGE-DES-DIENSTBERECHTIGTEN" "Der Dienstberechtigte ist vom Vermieter verschieden. Seine für die Härteabwägung einschlägigen Belange sind rechtlich berücksichtigt."
    (balanced.findings (some adverse)),
  demo "576A-FUNKTIONSKUENDIGUNG-SPERRT-HAERTE" "Der Vermieter kündigt wirksam nach der gesetzlichen Frist für die Funktionswohnung."
    excludedFunction.findings,
  demo "576A-DIENSTLOESUNG-DURCH-MIETER" "Der Mieter löst das Dienstverhältnis ohne gesetzlich begründeten Anlass des Dienstberechtigten."
    unexcusedWorkerExit.findings,
  demo "576A-VERHALTEN-GIBT-AUFLOESUNGSGRUND" "Das Verhalten des Mieters gibt dem Dienstberechtigten gesetzlich begründeten Anlass zur Auflösung."
    employerLegallyCaused.findings,
  demo "576B-DAUERHAFTER-HAUSHALT-IN-DIENSTWOHNUNG" "Der Dienstverpflichtete lebt mit seinem auf Dauer angelegten Haushalt in der Werkdienstwohnung."
    (exitLodging.findings lodging (some housingClause)),
  demo "576B-DIENSTVERPFLICHTETER-UEBERWIEGEND-EINGERICHTET" "Der Dienstverpflichtete hat den im Rahmen des Dienstes überlassenen Wohnraum überwiegend selbst eingerichtet."
    ({exitLodging with workerResidesWithLastingHousehold := .no,workerFurnishedPredominantly := .yes}.findings lodging),
  demo "576B-KEINE-AUSSTATTUNG-ODER-HAUSHALT" "Der allein lebende Dienstverpflichtete hat die Werkdienstwohnung nachweislich kaum eingerichtet."
    ({exitLodging with workerResidesWithLastingHousehold := .no}.findings lodging)]

end Examples

def package : Package :=
  ⟨"service-housing","Beendigung der Werkmiet- und Werkdienstwohnung (§§ 576–576b BGB)",Examples.cases⟩

end GermanLegalLean.BGB.ServiceHousing
