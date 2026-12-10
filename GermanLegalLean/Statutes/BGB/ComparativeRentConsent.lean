import GermanLegalLean.Statutes.BGB.ComparativeRentNotice
import GermanLegalLean.Statutes.BGB.ComparativeRentIncrease
import GermanLegalLean.Statutes.BGB.ModernisationFollowUp

namespace GermanLegalLean.BGB.ComparativeRentConsent

open ResidentialRentAgreements (Scope ProtectedRentClause)
open LeaseObligationsAndRentReduction (LeaseRef)
open AvoidanceGrounds (Moment Observation)
open ComparativeRentNotice (Demand NoticeFile premise missing issue)
open ModernisationFollowUp (CalendarPolicy DeadlineWindow closeOfFollowingMonth)
open Obligations (Datum)
open Deadlines (Date dateText)

abbrev consentSource := "bgb.558b.1.1.approved-rent-from-start-of-third-calendar-month"
abbrev actionSource := "bgb.558b.2.1.suit-for-remaining-consent-after-second-calendar-month"
abbrev filingSource := "bgb.558b.2.2.action-within-three-further-months"
abbrev cureSource := "bgb.558b.3.1.complete-or-correct-deficient-demand-in-pending-action"
abbrev renewedSource := "bgb.558b.3.2.new-tenant-consent-period-after-cure"
abbrev protectionSource := "bgb.558b.4.1.adverse-consent-and-litigation-agreement-ineffective"

private def exactTime (a b : Moment) : Bool := a.noLaterThan b && b.noLaterThan a

private def during (s : Scope) (t : Moment) (source : String) : Guard := s.during (.occurred t) source

private def withAccess (f : NoticeFile) (s : Scope) (source : String) (test : Moment → Guard) : Guard :=
  let received := f.demand.accessGuard s source
  if received.established then
    match f.demand.claimedAccess.when? with
    | some t => .all [received,test t]
    | none => missing source "Kalenderzeitpunkt des Zugangs der konkret geprüften Erklärung"
  else received

def firstIncreasedRentDay (received : Date) : Date := (closeOfFollowingMonth received 2).lastDay.addDays 1

structure Approval where
  lease : LeaseRef
  notice : String
  tenant : String
  component : String
  given : Observation
  approvedMonthlyCents : Datum Nat := .unknown
  legallyEffectiveConsentToThisDemand : Evidence := .unknown
  effectNotPrecludedForThisPart : Evidence := .unknown
  statutoryCommencementAppliesToThisConsent : Evidence := .unknown
  deriving Repr

def Approval.bound (a : Approval) (d : Demand) (s : Scope) : Guard :=
  if a.lease != d.base.lease || a.notice != d.base.id || a.tenant != d.base.tenant || a.component != d.monthlyComponent then
    missing consentSource "Zustimmung betrifft genau diese Erhöhung, Erklärung und Mietkomponente"
  else .all [a.given.seen s.atTime "Zustimmung des bezeichneten Mieters ist erfolgt" [consentSource],
    premise consentSource "Die wirksame Zustimmung ist für den bezeichneten Umfang diesem konkreten Erhöhungsverlangen zugeordnet"
      a.legallyEffectiveConsentToThisDemand,
    premise consentSource "Gesondert wirksame Sperren, insbesondere eine Sonderkündigung nach § 561, hindern diese Erhöhung im geprüften Umfang nicht"
      a.effectNotPrecludedForThisPart,
    premise consentSource "Für die Zustimmung gilt der gesetzliche Erhöhungsbeginn ohne abweichend bestimmten späteren Zeitpunkt"
      a.statutoryCommencementAppliesToThisConsent]

def Approval.applies (a : Approval) (f : NoticeFile) (s : Scope) : Guard :=
  withAccess f s consentSource fun receipt => .all [a.bound f.demand s,
    (match a.given.when? with
     | some t => .check "Die bezeugte Zustimmung liegt seit dem Zugang des konkreten Erhöhungsverlangens" (receipt.noLaterThan t)
     | none => missing consentSource "Zustimmungszeitpunkt in Bezug auf den Zugang"),
    (match (⟨firstIncreasedRentDay receipt.day,0⟩ : Moment).tick? with
     | some day => s.lease.period.contains day consentSource "Das Mietverhältnis beim Eintritt der Erhöhung"
     | none => missing consentSource "Beginn der erhöhten Miete ist dem Mietzeitraum zugeordnet"),
    f.demand.withAmounts consentSource fun old requested =>
      a.approvedMonthlyCents.checked "Bezeugte neue monatliche Miete im zugestimmten Umfang" [consentSource] fun approved =>
        if approved > requested then
          premise consentSource "Zustimmungsakte und gestelltes Verlangen weisen verschiedene Höchstumfänge aus" .disputed
        else .check "Der Mieter stimmt einer höheren Miete bis zu diesem Umfang zu" (old < approved)]

def Approval.finding (a : Approval) (f : NoticeFile) (s : Scope) : Branch String :=
  let g := a.applies f s
  let first := f.demand.claimedAccess.when?.map (fun received => firstIncreasedRentDay received.day)
  let outcome := match a.approvedMonthlyCents.value?,first with
    | some monthly,some day => s!"Die erhöhte Miete von {monthly} Cent monatlich ist im Umfang der Zustimmung ab {dateText day} geschuldet."
    | _,_ => "Im Umfang wirksamer Zustimmung gilt die erhöhte Miete ab Beginn des dritten Kalendermonats nach Zugang."
  issue "558b-approved-rent" [consentSource] f.demand.subject outcome g
    (first.bind fun day => (⟨day,0⟩ : Moment).tick?)

structure ConsentCalendar where
  lease : LeaseRef
  notice : String
  access : Moment
  tenantsResponse : CalendarPolicy := .unknown
  courtFiling : CalendarPolicy := .unknown
  fifthCalendarMonthIsLegalFilingReference : Evidence := .unknown
  deriving Repr

def ConsentCalendar.bound (c : ConsentCalendar) (d : Demand) (access : Moment) (source : String) : Guard :=
  if c.lease == d.base.lease && c.notice == d.base.id && exactTime c.access access then .top
  else missing source "Fristbeurteilung ist genau diesem Erhöhungsverlangen und Zugangstag samt Uhrzeit zugeordnet"

def ConsentCalendar.responseWindow (c : ConsentCalendar) (access : Moment) : DeadlineWindow :=
  ⟨closeOfFollowingMonth access.day 2,c.tenantsResponse⟩

def ConsentCalendar.suitWindow (c : ConsentCalendar) (access : Moment) : DeadlineWindow :=
  ⟨closeOfFollowingMonth access.day 5,c.courtFiling⟩

def ConsentCalendar.allowsFiling (c : ConsentCalendar) (d : Demand) (access filing : Moment) : Guard := .all [
  c.bound d access actionSource,
  (c.responseWindow access).elapsed filing actionSource,
  premise filingSource "Der Ablauf des fünften Kalendermonats ist der für diese Falllage beurteilte Bezug der drei weiteren Monate"
    c.fifthCalendarMonthIsLegalFilingReference,
  (c.suitWindow access).timely filing filingSource]

/-- Complete evidence of all legally effective consent through the stated instant.
    An explicit amount equal to the old rent records zero assent to the increase. -/
structure ApprovalStatus where
  lease : LeaseRef
  notice : String
  tenant : String
  component : String
  examinedThrough : Moment
  totalApprovedMonthlyCents : Datum Nat := .unknown
  completeLegalHistoryForThisDeadline : Evidence := .unknown
  deriving Repr

def ApprovalStatus.unapproved (a : ApprovalStatus) (d : Demand) (testedAt : Moment)
    (target : Nat) : Guard :=
  if a.lease != d.base.lease || a.notice != d.base.id || a.tenant != d.base.tenant ||
      a.component != d.monthlyComponent || !exactTime a.examinedThrough testedAt then
    missing actionSource "Vollständiger Zustimmungsverlauf zum Stichtag genau dieses Erhöhungsverlangens"
  else .all [premise actionSource "Rechtlich wirksame Zustimmungen zu dieser Erhöhung sind bis zum Prüfzeitpunkt vollständig erfasst"
      a.completeLegalHistoryForThisDeadline,
    d.withAmounts actionSource fun old requested =>
      a.totalApprovedMonthlyCents.checked "Bezeugter Gesamtumfang der Zustimmung bis zum Prüfzeitpunkt" [actionSource] fun approved =>
        if approved < old || requested < approved then
          premise actionSource "Zustimmungsumfang liegt außerhalb der bezeugten Ausgangs- und Erhöhungsbeträge" .disputed
        else .check s!"Ein Teil bis zum beantragten Gesamtbetrag {target} Cent ist noch nicht erteilt" (approved < target && target ≤ requested)]

inductive RemainingLegalBasis where
  | checked (material : ComparativeRentIncrease.Review) (sameRentComponent otherBarsExcluded : Evidence)
  | assessed (rightForThisRemainingAmount : Evidence)
  | unknown | disputed
  deriving Repr

def RemainingLegalBasis.rightFor (proof : RemainingLegalBasis) (d : Demand) (s : Scope)
    (received : Moment) (effectiveFrom : Date) (selectedAmount : Nat) : Guard :=
  match proof with
  | .checked comparison sameComponent otherBars => .all [
    comparison.demand.sameDemand d.base.lease d.base.id actionSource,
    (match comparison.demand.received.when?,comparison.demand.base.made.when?,d.base.made.when? with
     | some actual,some original,some expected =>
       if exactTime received actual && exactTime original expected then .top
       else premise actionSource "Formeller und materieller Prüfteil geben für dieselbe Mieterhöhung verschiedene Erklärungszeiten an" .disputed
     | _,_,_ => missing actionSource "Materielle Prüfung hat dieselbe Abgabe und denselben Zugang des Erhöhungsverlangens"),
    premise actionSource "Formeller und materieller Prüfteil betreffen dieselbe Mietkomponente" sameComponent,
    premise actionSource "Die untersuchte Klage ist insbesondere nicht wegen einer Sonderkündigung nach § 561 gesperrt" otherBars,
    d.withAmounts actionSource fun previous _ => comparison.amounts.currentMonthlyCents.checked
      "Betrag bisheriger Miete in der materiellen Prüfung nach § 558" [actionSource] fun fromMaterial =>
        if previous == fromMaterial then .top
        else premise actionSource "Formeller und materieller Prüfteil enthalten verschiedene bisherige Mieten" .disputed,
    comparison.demand.intendedStart.checked "Beginn der Erhöhung in der materiellen Prüfung nach § 558" [actionSource] (fun materialStart =>
      if (compare effectiveFrom materialStart).isEq then .top
      else premise actionSource "Materielle Prüfung und Klage verwenden für denselben Betrag verschiedene Erhöhungsbeginne" .disputed),
    comparison.demand.requestedMonthlyCents.checked "Materiell nach § 558 geprüfter Restanspruch als monatlicher Gesamtbetrag"
      [actionSource] (fun materialAmount =>
        if materialAmount == selectedAmount then comparison.materialConsent s
        else missing actionSource "Beleg einer materiellen Prüfung nach § 558 für genau den noch eingeklagten Teil")]
  | .assessed evaluation => premise actionSource
      "Die materiellen Grenzen und möglichen Sperren nach §§ 557, 558 und 561 sind für diesen Restbetrag und Erhöhungsbeginn rechtlich beurteilt" evaluation
  | .unknown => missing actionSource "Materieller Anspruch für genau den noch eingeklagten Teil"
  | .disputed => premise actionSource "Materieller Anspruch im geprüften Umfang ist streitig" .disputed

structure RemainingClaim where
  lease : LeaseRef
  notice : String
  component : String
  desiredMonthlyCents : Datum Nat := .unknown
  effectiveFrom : Datum Date := .unknown
  startLegallyBelongsToRemainingClaim : Evidence := .unknown
  legalBasis : RemainingLegalBasis := .unknown
  deriving Repr

def RemainingClaim.applies (claim : RemainingClaim) (f : NoticeFile) (s : Scope) (calendar : ConsentCalendar)
    (status : ApprovalStatus) (atTime : Moment) : Guard :=
  if claim.lease != f.demand.base.lease || claim.notice != f.demand.base.id || claim.component != f.demand.monthlyComponent then
    missing actionSource "Gerichtlich geprüfter Umfang gehört genau zur bezeichneten Mieterhöhung"
  else withAccess f s actionSource fun received => .all [
    f.complies s,
    .check "Der Prüfungstag des offenen Klageanspruchs liegt spätestens am Bewertungszeitpunkt" (atTime.noLaterThan s.atTime),
    calendar.allowsFiling f.demand received atTime,
    premise actionSource "Der Erhöhungsbeginn ist gerade dem noch eingeklagten Teil rechtlich zugeordnet"
      claim.startLegallyBelongsToRemainingClaim,
    claim.effectiveFrom.checked "Erhöhungsbeginn des noch eingeklagten Teils" [actionSource] fun effectiveFrom => .all [
      .check "Der geprüfte Beginn liegt frühestens am Anfang des dritten Kalendermonats nach Zugang"
        (compare (firstIncreasedRentDay received.day) effectiveFrom).isLE,
      during s ⟨effectiveFrom,0⟩ actionSource,
      claim.desiredMonthlyCents.checked "Monatlicher Gesamtbetrag, bis zu dem auf Zustimmung geklagt wird" [actionSource] fun amount =>
        .all [status.unapproved f.demand atTime amount,claim.legalBasis.rightFor f.demand s received effectiveFrom amount]]]

structure Filing where
  lease : LeaseRef
  notice : String
  plaintiff : String
  defendant : String
  proceeding : String
  raised : Observation
  legallyBroughtForThisClaim : Evidence := .unknown
  claimMonthlyCents : Datum Nat := .unknown
  deriving Repr

def Filing.bound (a : Filing) (d : Demand) (s : Scope) (source : String) : Guard :=
  if a.lease != d.base.lease || a.notice != d.base.id || a.plaintiff != d.base.landlord || a.defendant != d.base.tenant then
    missing source "Klage gehört genau zu diesem Erhöhungsverlangen und seinen Parteien"
  else .all [.check "Der konkrete Rechtsstreit ist bezeichnet" !a.proceeding.isEmpty,
    a.raised.seen s.atTime "Rechtlich maßgeblicher Zeitpunkt der Klageerhebung ist belegt" [source],
    premise source "Prozessrechtliche Einordnung der Klageerhebung ist für dieses Verfahren festgestellt"
      a.legallyBroughtForThisClaim]

def Filing.within (a : Filing) (claim : RemainingClaim) (f : NoticeFile) (s : Scope)
    (calendar : ConsentCalendar) : Guard := .all [a.bound f.demand s filingSource,
    if claim.lease == f.demand.base.lease && claim.notice == f.demand.base.id && claim.component == f.demand.monthlyComponent then .top
    else missing filingSource "Die Klagefrist betrifft den bezeichneten Teil desselben Erhöhungsverlangens",
    f.demand.withAmounts filingSource fun former requested =>
      a.claimMonthlyCents.checked "Bezifferter Umfang der konkret erhobenen Klage" [filingSource] fun amount =>
        claim.desiredMonthlyCents.checked "Für die Fristprüfung zugeordneter Umfang der Klage" [filingSource] fun target =>
          if amount != target then missing filingSource "Genau der bezeichnete Teilbetrag wurde gerichtlich geltend gemacht"
          else .check "Der eingeklagte Umfang gehört zum ursprünglich verlangten Erhöhungsbetrag" (former < amount && amount ≤ requested),
    match a.raised.when? with
    | some filed => withAccess f s filingSource fun receipt => calendar.allowsFiling f.demand receipt filed
    | none => missing filingSource "Rechtlich festgestellter Klagezeitpunkt"]

def RemainingClaim.finding (claim : RemainingClaim) (f : NoticeFile) (s : Scope)
    (calendar : ConsentCalendar) (status : ApprovalStatus) : Branch String :=
  issue "558b-suit-after-consent-period" [actionSource,filingSource] f.demand.subject
    "Der Vermieter kann nach Ablauf der Zustimmungsfrist die Zustimmung im konkret noch offenen Umfang einklagen."
    (claim.applies f s calendar status s.atTime) s.atTime.tick?

def Filing.finding (a : Filing) (claim : RemainingClaim) (f : NoticeFile) (s : Scope)
    (calendar : ConsentCalendar) : Branch String :=
  issue "558b-timely-filed" [filingSource] (f.demand.subject ++ " · " ++ a.proceeding)
    "Die Klageerhebung für den konkret geltend gemachten Umfang liegt innerhalb der beurteilten drei weiteren Monate."
    (a.within claim f s calendar) (a.raised.when?.bind Moment.tick?)

structure Cure where
  preceding : NoticeFile
  action : Filing
  corrected : NoticeFile
  pendingAtThisRemedy : Evidence := .unknown
  remedyLegallyBelongsToThisDeficientDemand : Evidence := .unknown
  deriving Repr

def Cure.amountsConcernProceeding (c : Cure) : Guard :=
  let old := c.preceding.demand
  c.corrected.demand.withAmounts cureSource fun former newRequest =>
    c.action.claimMonthlyCents.checked "Bezifferter Umfang des Rechtsstreits zur ursprünglichen Erhöhung" [cureSource] fun litigated =>
      .all [
        .check "Das Verfahren betrifft gegenüber der bisherigen Miete eine Erhöhung" (former < litigated),
        (match old.formerMonthlyCents with
         | .found previous =>
           if previous == former then .top
           else premise cureSource "Die beiden Akten weisen verschiedene bisherige Mieten aus" .disputed
         | .disputed => premise cureSource "Die bisherige Miete ist in der ursprünglichen Akte streitig" .disputed
         | .unknown => .top),
        (match old.requestedMonthlyCents with
         | .found original => .check "Klage und Nachholung liegen im ursprünglich verlangten Umfang"
             (litigated ≤ original && newRequest ≤ original)
         | .disputed => premise cureSource "Der Umfang des ursprünglichen Verlangens ist streitig" .disputed
         | .unknown => .top)]

def Cure.belongs (c : Cure) (s : Scope) : Guard :=
  let old := c.preceding.demand
  let new := c.corrected.demand
  if old.base.lease != new.base.lease || old.base.landlord != new.base.landlord || old.base.tenant != new.base.tenant ||
      old.monthlyComponent != new.monthlyComponent || old.base.id == new.base.id then
    missing cureSource "Nachholung oder Behebung in einer eigenen Erklärung für dasselbe Mietverhältnis und dieselbe Erhöhung"
  else withAccess c.preceding s cureSource fun oldReceived =>
    withAccess c.corrected s cureSource fun newReceived => .all [
      c.action.bound old s cureSource,
      match c.action.raised.when?,new.base.made.when? with
      | some filed,some given =>
        if exactTime oldReceived filed then missing cureSource "Reihenfolge des ursprünglichen Zugangs und der zeitgleich erfassten Klageerhebung"
        else .check "Ursprünglicher Zugang und Erhebung der Klage gehen der neuen Abgabe im Prozess voraus"
          (oldReceived.noLaterThan filed && filed.noLaterThan given && given.noLaterThan newReceived)
      | _,_ => missing cureSource "Verfahrenseinleitung, Nachbesserung und Zugang sind zeitlich zugeordnet",
      premise cureSource "Der konkrete Rechtsstreit ist im Zeitpunkt der Nachholung oder Behebung anhängig"
        c.pendingAtThisRemedy,
      premise cureSource "Die neue Erklärung ist rechtlich als Nachholung oder Behebung genau dieses fehlerhaften Verlangens einzuordnen"
        c.remedyLegallyBelongsToThisDeficientDemand,
      c.amountsConcernProceeding,
      .deny (c.preceding.complies s),c.corrected.complies s]

def Cure.renewedSubmissionPeriod (c : Cure) (s : Scope) (calendar : ConsentCalendar) : Guard := .all [c.belongs s,
  withAccess c.corrected s renewedSource fun received => .all [calendar.bound c.corrected.demand received renewedSource,
    (calendar.responseWindow received).rawEvidence renewedSource]]

def Cure.withinRenewedResponseTime (c : Cure) (s : Scope) (calendar : ConsentCalendar) : Guard := .all [
  c.renewedSubmissionPeriod s calendar,
  withAccess c.corrected s renewedSource fun received => (calendar.responseWindow received).timely s.atTime renewedSource]

def Cure.findings (c : Cure) (s : Scope) (calendar : ConsentCalendar) : List (Branch String) :=
  let subject := c.preceding.demand.subject ++ " · " ++ c.corrected.demand.base.id
  let time := c.corrected.demand.claimedAccess.when?.bind Moment.tick?
  let baseline := match c.corrected.demand.claimedAccess.when? with
    | some receipt => s!"Nach Zugang der Behebung steht dem Mieter die Zustimmungsfrist erneut zu. Unverschobener Monatsablauf ist {dateText (closeOfFollowingMonth receipt.day 2).lastDay}."
    | none => "Bei Nachholung oder Behebung steht dem Mieter die Zustimmungsfrist erneut zu."
  [issue "558b-cure-within-proceeding" [cureSource] subject
      "Die vorausgegangene Erklärung wurde im konkreten Rechtsstreit nachgeholt oder ihr Form- oder Begründungsmangel behoben."
      (c.belongs s) time,
   issue "558b-response-period-renewed" [renewedSource,actionSource] subject baseline
      (c.renewedSubmissionPeriod s calendar) time,
   issue "558b-renewed-response-period-running" [renewedSource,actionSource] subject
      "Im Bewertungszeitpunkt ist die nach Behebung erneut eingeräumte Zustimmungsfrist noch nicht abgelaufen."
      (c.withinRenewedResponseTime s calendar) s.atTime.tick?]

def adverseClause (clause : ProtectedRentClause) (s : Scope) : Branch String :=
  issue "558b-adverse-clause" [protectionSource] (clause.agreement.lease.subject ++ " · " ++ clause.agreement.id)
    "Die geprüfte zum Nachteil des Mieters von § 558b abweichende Abrede ist unwirksam."
    (clause.ineffectiveUnder s protectionSource) s.atTime.tick?

namespace Examples

open ComparativeRentNotice.Examples (atDate instant key scopeAt received document durableText baseDemand notice protective)

private def firstDay := atDate 2027 6 1
private def lastResponse := atDate 2027 5 31 86399
private def courtDeadline := atDate 2027 8 31 86399
private def afterCourtDeadline := atDate 2027 9 1
private def scopeForFiling := scopeAt (atDate 2027 9 3)
private def noChange : CalendarPolicy := .unadjusted .yes

private def calendarFor (d : Demand) (access : Moment) : ConsentCalendar :=
  ⟨key,d.base.id,access,noChange,noChange,.yes⟩

private def calendar := calendarFor baseDemand received

private def partialApproval : Approval :=
  ⟨key,baseDemand.base.id,key.tenant,baseDemand.monthlyComponent,.occurred (atDate 2027 5 14),.found 86000,.yes,.yes,.yes⟩

private def approvalHistory : ApprovalStatus :=
  ⟨key,baseDemand.base.id,key.tenant,baseDemand.monthlyComponent,firstDay,.found 86000,.yes⟩

private def place : RentCapAndDesignation.Area := ⟨.sachsen,"Fiktivstadt am Fluss",some "Nord"⟩
private def baseline := (atDate 2025 2 1).day

private def material : ComparativeRentIncrease.Review :=
  { demand := ⟨{baseDemand.base with excludedByAgreement := .no,excludedByCircumstances := .no},
      .occurred received,.yes,.found firstDay.day,.found 93000,.yes⟩
    history := ⟨key,baseDemand.base.id,.found baseline,.yes,[],.yes,.yes⟩
    market := ⟨key,baseDemand.base.id,place,received.day,.yes,.yes,.yes,.found 95000,.yes,
      .identifiedLocalIndex "Vergleichsauswertung für Wohnung L2" .yes⟩
    area := ⟨key,baseDemand.base.id,place,.yes,.demonstrablyNone "Vollständig geprüfter Verordnungsbestand für Nord" .yes,
      .demandReceipt .yes⟩
    amounts := ⟨key,baseDemand.base.id,.found baseline,.found baseline,.found 78000,.found 78000,.found 0,.yes,.yes⟩
    relief := .explicitlyAbsent key baseDemand.base.id .yes
    funds := ⟨key,baseDemand.base.id,[],.yes⟩ }

private def rest : RemainingClaim :=
  ⟨key,baseDemand.base.id,baseDemand.monthlyComponent,.found 93000,.found firstDay.day,.yes,.checked material .yes .yes⟩

private def filingAt (day : Moment) : Filing :=
  ⟨key,baseDemand.base.id,key.landlord,key.tenant,"Geschäftszeichen M12",.occurred day,.yes,.found 93000⟩

private def weekendReceipt := atDate 2026 3 30 43200
private def weekendDemand := document "Erhöhung W5" (atDate 2026 3 29 43200) weekendReceipt
private def firstWorkday := atDate 2026 6 1
private def weekendCalendar : ConsentCalendar := {calendarFor weekendDemand weekendReceipt with
  tenantsResponse := .section193 (some "Fiktivstadt am Fluss") [⟨firstWorkday.day,"Fiktivstadt am Fluss",.no⟩]}

private def repairDeclared := atDate 2027 7 2 36000
private def repairReceived := atDate 2027 7 5 36000
private def repairDemand := document "Berichtigung B5" repairDeclared repairReceived
private def repaired : NoticeFile := {notice with
  demand := repairDemand
  qualifiedMirror := .noApplicable ⟨key,repairDemand.base.id,repairDeclared⟩ .yes}
private def broken : NoticeFile := {notice with text := {durableText with readable := .no}}
private def incomplete : NoticeFile := {notice with demand := {baseDemand with
  requestedMonthlyCents := .unknown,amountsReferToThisComponent := .no}}
private def repair : Cure := ⟨broken,filingAt (atDate 2027 6 7),repaired,.yes,.yes⟩
private def renewedCalendar := calendarFor repairDemand repairReceived

private def openBy (g : Guard) : Bool := !g.established && !g.established false

set_option maxHeartbeats 12000000
set_option maxRecDepth 8192

theorem assent_binds_only_the_granted_amount_from_the_third_calendar_month :
    let review := scopeAt firstDay
    let full : Approval := {partialApproval with approvedMonthlyCents := .found 93000}
    firstIncreasedRentDay received.day = firstDay.day ∧
    firstIncreasedRentDay (atDate 2027 11 30).day = (atDate 2028 2 1).day ∧
    firstIncreasedRentDay (atDate 2028 2 29).day = (atDate 2028 5 1).day ∧
    (partialApproval.finding notice review).eventAt = some (instant firstDay) ∧
    (full.applies notice review).established = true ∧
    ({partialApproval with approvedMonthlyCents := .found 78000}.applies notice review).established false = true ∧
    openBy ({partialApproval with notice := "Anderes Schreiben"}.applies notice review) = true ∧
    (partialApproval.applies notice (scopeAt (atDate 2027 5 13))).established false = true := by decide

theorem only_the_unapproved_material_part_can_be_claimed_after_the_response_window :
    let review := scopeAt firstDay
    let fullyApproved := {approvalHistory with totalApprovedMonthlyCents := .found 93000}
    let requestedTooLittle : RemainingClaim := {rest with desiredMonthlyCents := .found 84000}
    let earlyPart : RemainingClaim := {rest with effectiveFrom := .found lastResponse.day}
    let otherStart : RemainingClaim := {rest with effectiveFrom := .found (atDate 2027 7 1).day}
    (rest.applies notice review calendar approvalHistory firstDay).established = true ∧
    (rest.applies notice review calendar fullyApproved firstDay).established false = true ∧
    (requestedTooLittle.applies notice review calendar approvalHistory firstDay).established false = true ∧
    (earlyPart.applies notice review calendar approvalHistory firstDay).established false = true ∧
    openBy (otherStart.applies notice review calendar approvalHistory firstDay) = true ∧
    (otherStart.applies notice review calendar approvalHistory firstDay).gaps.any (·.evidence == .disputed) = true ∧
    openBy (rest.applies notice review calendar {approvalHistory with completeLegalHistoryForThisDeadline := .unknown} firstDay) =
      true := by decide

theorem court_filing_has_its_own_time_and_respects_year_month_and_workday_boundaries :
    let early := filingAt lastResponse
    let final := filingAt courtDeadline
    let expired := filingAt afterCourtDeadline
    (early.within rest notice scopeForFiling calendar).established false = true ∧
    (final.within {rest with legalBasis := .unknown} notice scopeForFiling calendar).established = true ∧
    (expired.within rest notice scopeForFiling calendar).established false = true ∧
    openBy ({final with notice := "Fremde Erhöhung"}.within rest notice scopeForFiling calendar) = true ∧
    (weekendCalendar.allowsFiling weekendDemand weekendReceipt firstWorkday).established false = true ∧
    (weekendCalendar.allowsFiling weekendDemand weekendReceipt (atDate 2026 6 2)).established = true := by decide

theorem remediation_requires_the_same_pending_case_and_renews_the_tenants_window :
    let within := scopeAt (atDate 2027 9 30 86399)
    let nextDay := scopeAt (atDate 2027 10 1)
    (repair.belongs within).established = true ∧
    ({repair with preceding := incomplete}.belongs within).established = true ∧
    ({repair with pendingAtThisRemedy := .no}.belongs within).established false = true ∧
    openBy ({repair with action := {repair.action with notice := "Andere Klage"}}.belongs within) = true ∧
    ({repair with preceding := notice}.belongs within).established false = true ∧
    (repair.renewedSubmissionPeriod within renewedCalendar).established = true ∧
    (repair.withinRenewedResponseTime within renewedCalendar).established = true ∧
    (repair.withinRenewedResponseTime nextDay renewedCalendar).established false = true := by decide

theorem adverse_departure_requires_a_bound_agreement_and_a_legal_disadvantage :
    let review := scopeAt firstDay
    let clause := protective "Ausschluss des Zustimmungsmonats"
    (adverseClause clause review).supported = true ∧
    (adverseClause {clause with harmsTenantByDepartingFromThisProvision := .no} review).guard.established false = true :=
  by decide

private def demo (id description : String) (s : Scope) (findings : List (Branch String)) : PackageCase :=
  ⟨"RC-" ++ id,description,findings,s.atTime.tick?,[],[]⟩

def cases : List PackageCase :=
  let start := scopeAt firstDay
  let duringRenewal := scopeAt (atDate 2027 9 30 86399)
  let afterRenewal := scopeAt (atDate 2027 10 1)
  [
    demo "TEILZUSTIMMUNG" "Das Erhöhungsverlangen von 780 auf 930 Euro geht am 31. März zu. Die Mieterin stimmt für 860 Euro zu. Die Wirkung wird zum 1. Juni und im zugestimmten Umfang geprüft."
      start [partialApproval.finding notice start],
    demo "WIRKUNG-GESPERRT" "Die wirksame Zustimmung zur erhöhten Miete liegt vor. Die einschlägige Sonderkündigung hindert die Erhöhung im geprüften Zeitraum."
      start [({partialApproval with effectNotPrecludedForThisPart := .no}).finding notice start],
    demo "OFFENER-RESTANSPRUCH" "Nach Ablauf von Mai fehlt ein Teil der Zustimmung. Für den Rest bis 930 Euro und den Beginn am 1. Juni ist § 558 für dieselbe Wohnung geprüft."
      start [rest.finding notice start calendar approvalHistory],
    demo "VOLLE-ZUSTIMMUNG" "Der volle Erhöhungsbetrag von 930 Euro ist wirksam angenommen. Der Vermieter prüft eine zusätzliche Zustimmungsklage."
      start [rest.finding notice start calendar {approvalHistory with totalApprovedMonthlyCents := .found 93000}],
    demo "MATERIELLER-STICHTAG-STREITIG" "Die Klage nimmt für den Restbetrag einen anderen Beginn als die zum identischen Verlangen erstellte materielle Beurteilung an."
      start [({rest with effectiveFrom := .found (atDate 2027 7 1).day}).finding notice start calendar approvalHistory],
    demo "KLAGE-ZU-FRUEH" "Für das im März zugegangene Verlangen wird die Klage noch am letzten Tag der Zustimmungsfrist erhoben."
      scopeForFiling [(filingAt lastResponse).finding rest notice scopeForFiling calendar],
    demo "KLAGE-AM-LETZTEN-TAG" "Die Klage wird am 31. August innerhalb der auf das im März zugegangene Verlangen folgenden drei weiteren Monate erhoben."
      scopeForFiling [(filingAt courtDeadline).finding rest notice scopeForFiling calendar],
    demo "KLAGE-ZU-SPAET" "Die auf die im März zugegangene Erhöhung bezogene Klage wird erst am 1. September erhoben."
      scopeForFiling [(filingAt afterCourtDeadline).finding rest notice scopeForFiling calendar],
    demo "SONNTAG-AM-FRISTENDE" "Der zweite auf den Zugang folgende Monat endet sonntags. Der rechtlich belegte nächste Werktag bleibt für die Zustimmung verfügbar."
      (scopeAt (atDate 2026 6 2)) [issue "558b-suit-after-extended-response-period" [actionSource,filingSource]
        weekendDemand.subject "Für die Klage ist auch das aufgrund des Sonntags verschobene Ende der Zustimmungsfrist überschritten."
        (weekendCalendar.allowsFiling weekendDemand weekendReceipt (atDate 2026 6 2)) (atDate 2026 6 2).tick?],
    demo "HEILUNG-IM-VERFAHREN" "Ein lesbarer Ersatz für die vorausgegangene mangelhafte Erklärung geht im noch anhängigen Rechtsstreit im Juli zu. Ende September kann die Mieterin weiterhin zustimmen."
      duringRenewal (repair.findings duringRenewal renewedCalendar),
    demo "NACHHOLUNG-MIETBETRAG" "Das vorausgegangene Verlangen bezeichnete die Höhe der Erhöhung nicht hinreichend. Das rechtlich zugeordnete Schreiben im laufenden Prozess holt die bezifferte Erklärung nach."
      duringRenewal (({repair with preceding := incomplete}).findings duringRenewal renewedCalendar),
    demo "NACHHOLUNG-KEIN-ANHAENGIGES-VERFAHREN" "Die Berichtigung wird erst vorgenommen, nachdem das bezeichnete Verfahren nach der Akte erledigt ist."
      duringRenewal (({repair with pendingAtThisRemedy := .no}).findings duringRenewal renewedCalendar),
    demo "NEUE-FRIST-ABGELAUFEN" "Die im Juli zugegangene Behebung löst erneut die Frist aus. Anfang Oktober ist ihr im Einzelfall festgestellter Ablauf überschritten."
      afterRenewal (repair.findings afterRenewal renewedCalendar),
    demo "FRISTABKÜRZUNG" "Die vertragliche Abkürzung der Zustimmungsfrist weicht zum konkret beurteilten Nachteil der Mieterin von § 558b ab."
      start [adverseClause (protective "Abkürzung der Zustimmungsfrist") start]
  ]

end Examples

def package : Package := ⟨"comparative-rent-consent", "Zustimmung, Klage und Nachholung bei Vergleichsmiete § 558b BGB", Examples.cases⟩

end GermanLegalLean.BGB.ComparativeRentConsent
