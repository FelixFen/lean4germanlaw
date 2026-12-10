import GermanLegalLean.Statutes.BGB.LandPachtSuccession
import GermanLegalLean.Statutes.BGB.PachtEnding

namespace GermanLegalLean.BGB.LandPachtTerms

open AvoidanceGrounds (Moment Observation)
open Deadlines (Date)
open PachtContracts (branch fact gap relate sameMoment)
open LandPachtUseChanges (LandMatter MatterRef RelatedAct before)
open PachtEnding (PachtYear WorkdayCalendar)

abbrev expirySource := "bgb.594.1.1.fixed-time-expiry"
abbrev renewalSource := "bgb.594.1.2.indefinite-continuation-after-qualified-inquiry"
abbrev inquiryFormSource := "bgb.594.1.3.inquiry-and-refusal-in-writing"
abbrev qualifiedInquirySource := "bgb.594.1.4.notice-of-effect-and-third-last-year"
abbrev ordinarySource := "bgb.594a.1.1.third-workday-for-next-pacht-year-end"
abbrev defaultYearSource := "bgb.594a.1.2.calendar-year-where-pacht-year-in-doubt"
abbrev shorterSource := "bgb.594a.1.3.shorter-agreed-notice-in-text-form"
abbrev statutorySource := "bgb.594a.2.1.extraordinary-notice-by-third-workday-of-last-half-year"
abbrev longSource := "bgb.594b.1.1.notice-after-thirty-years-for-longer-contract"
abbrev lifeSource := "bgb.594b.1.2.no-thirty-year-notice-for-life-lease"
abbrev disabilitySource := "bgb.594c.1.1.tenant-disability-and-refusal-of-qualified-third-user"
abbrev disabilityClauseSource := "bgb.594c.1.2.invalid-departure-from-disability-rule"
abbrev signedSource := "bgb.594f.1.1.notice-must-be-in-writing"

structure Declaration where
  id : String
  act : RelatedAct
  form : Evidence := .unknown
  deriving Repr

/-- The assessment of form belongs to the identified declaration.
    Its legal content and the relevant form type are supplied by the caller. -/
def Declaration.received (d : Declaration) (f : LandMatter) (actor target source label : String) : Guard := .all [
  .check "Eine konkrete Erklärung mit eigener Kennung ist bezeichnet" !d.id.isEmpty,
  d.act.applies f actor target source label,
  relate f.lease.conclusion d.act.event Moment.noLaterThan source "Die Erklärung betrifft den schon geschlossenen Vertrag"]

def Declaration.formMet (d : Declaration) (source formName : String) : Guard :=
  fact source (s!"Die {formName} ist für genau die Erklärung {d.id} rechtlich geprüft") d.form

def otherParty (f : LandMatter) (actor : String) : String :=
  if actor == f.lease.ref.tenant then f.lease.ref.landlord else f.lease.ref.tenant

def party (f : LandMatter) (actor : String) : Bool :=
  actor == f.lease.ref.tenant || actor == f.lease.ref.landlord

def dayPeriodEnd (start : Date) (span : Deadlines.Span) : Option Date :=
  (Deadlines.evaluate .statute (.period start .dayStart span .other)).firstAfter?

structure FixedTerm where
  key : MatterRef
  termBegins : Moment
  firstMomentAfterTerm : Moment
  legallyAgreedFixedTerm : Evidence := .unknown
  deriving Repr

def FixedTerm.verified (t : FixedTerm) (f : LandMatter) (src : String) : Guard :=
  if t.key != f.matter then gap src "Vereinbarte Pachtzeit ist derselben Pacht zuzuordnen"
  else .all [f.scope src,
    relate f.lease.conclusion (.occurred t.termBegins) Moment.noLaterThan src "Vereinbarte Pachtzeit setzt seit Vertragsschluss ein",
    if t.termBegins.noLaterThan t.firstMomentAfterTerm && !sameMoment t.termBegins t.firstMomentAfterTerm then .top
    else gap src "Beginn und Ablaufzeitpunkt der festen Pachtzeit sind in eine stimmige Reihenfolge zu bringen",
    fact src "Beginn und Ablauf der rechtlich wirksam vereinbarten festen Dauer sind für diesen Vertrag bestimmt" t.legallyAgreedFixedTerm]

def FixedTerm.atLeastYears (t : FixedTerm) (f : LandMatter) (n : Nat) (strict : Bool) (src : String) : Guard :=
  .all [t.verified f src,
    match dayPeriodEnd t.termBegins.day (.years n) with
    | some bound =>
      let milestone : Moment := ⟨bound,t.termBegins.second⟩
      .check (s!"Vereinbarter Ablauf {t.firstMomentAfterTerm.display} erreicht die {n}-Jahresgrenze im geprüften Sinn")
        (milestone.noLaterThan t.firstMomentAfterTerm && (!strict || !sameMoment milestone t.firstMomentAfterTerm))
    | none => gap src "Rechtlich maßgebliche Jahresgrenze der festen Pachtzeit"]

def FixedTerm.expired (t : FixedTerm) (f : LandMatter) : Guard := .all [t.verified f expirySource,
  .check "Ablauf der vereinbarten festen Pachtzeit ist erreicht" (t.firstMomentAfterTerm.noLaterThan f.lease.asOf)]

inductive Refusal where
  | delivered (answer : Declaration) (afterExaminingAnyEarlierReplies : Evidence)
  | noneThroughDeadline (reviewed : Evidence)
  | unknown | disputed
  deriving Repr

structure RenewalReview where
  link : LandMatter
  term : FixedTerm
  inquiry : Declaration
  yearOfInquiry : PachtYear
  warnsOfIndefiniteRenewal : Evidence := .unknown
  effectOfSingleMissingInquiryCondition : Evidence := .unknown
  placeOfReply : Option String := none
  holidays : Deadlines.Holidays := []
  refusal : Refusal := .unknown
  deriving Repr

def RenewalReview.inThirdLastYear (r : RenewalReview) : Guard := .all [
  r.yearOfInquiry.applies r.link.lease qualifiedInquirySource,
  match r.inquiry.act.event.when?,dayPeriodEnd r.yearOfInquiry.yearStart (.years 3) with
  | some actual,some endAt => .check "Die Anfrage fällt in das drittletzte Jahr der vereinbarten Pachtzeit"
      (endAt == r.term.firstMomentAfterTerm.day && r.term.firstMomentAfterTerm.second == 0 &&
        (compare r.yearOfInquiry.yearStart actual.day).isLE && (compare actual.day r.yearOfInquiry.firstDateAfterYear).isLT)
  | _,_ => gap qualifiedInquirySource "Zeitpunkt der Anfrage und Grenzen des drittletzten Pachtjahrs"]

def RenewalReview.contentAndYear (r : RenewalReview) : Guard :=
  let warning := fact qualifiedInquirySource "In der Anfrage wird ausdrücklich auf die Folge der Nichtbeachtung hingewiesen"
    r.warnsOfIndefiniteRenewal
  let year := r.inThirdLastYear
  .any [.all [warning,year],
    .all [.any [.all [warning,.deny year],.all [.deny warning,year]],
      fact qualifiedInquirySource "Ein einzelnes Defizit lässt die konkrete Anfrage nach rechtlicher Fallbeurteilung wirksam"
        r.effectOfSingleMissingInquiryCondition]]


def RenewalReview.validInquiry (r : RenewalReview) : Guard :=
  let actor := r.inquiry.act.actor
  .all [r.term.atLeastYears r.link 3 false renewalSource,
    .check "Anfrage geht von einem Vertragsteil aus" (party r.link actor),
    r.inquiry.received r.link actor (otherParty r.link actor) renewalSource "Zugegangene Anfrage zur Fortsetzung",
    (match r.inquiry.act.event.when? with
     | some t => r.link.lease.interval.includes t renewalSource
     | none => gap renewalSource "Beim Zugang der Anfrage besteht dieses Landpachtverhältnis"),
    r.inquiry.formMet inquiryFormSource "Schriftform",r.contentAndYear]

def RenewalReview.noTimelyRefusal (r : RenewalReview) : Guard :=
  match r.inquiry.act.event.when? with
  | none => gap renewalSource "Zugang der Anfrage für die Antwortfrist"
  | some actual =>
    let deadline := Deadlines.evaluate .statute (.period actual.day .event (.months 3) (.declaration r.placeOfReply)) r.holidays
    match deadline.firstAfter? with
    | none => gap renewalSource "Dreimonatsfrist für die schriftliche Ablehnung einschließlich der örtlich maßgeblichen Feiertage"
    | some firstAfter =>
      let closed := .check "Die Frist für den Ablehnungszugang ist vollständig abgelaufen"
        ((compare firstAfter r.link.lease.asOf.day).isLE)
      match r.refusal with
      | .delivered a complete =>
        .all [closed,fact renewalSource "Andere fristgerechte Ablehnungen sind für genau diese Anfrage geprüft" complete,
          .deny (.all [a.received r.link (otherParty r.link r.inquiry.act.actor) r.inquiry.act.actor renewalSource "Ablehnung genau dieser Fortsetzungsanfrage",
            a.formMet inquiryFormSource "Schriftform",
            relate r.inquiry.act.event a.act.event Moment.noLaterThan renewalSource "Die Ablehnung folgt auf den Anfragezugang",
            match a.act.event.when? with
            | some t => .check "Schriftliche Ablehnung geht vor Ablauf der Dreimonatsfrist zu" ((compare t.day firstAfter).isLT)
            | none => gap renewalSource "Zugangstag der Ablehnung"])]
      | .noneThroughDeadline confirmed => .all [closed,fact renewalSource "Bis zum Fristablauf ging keine wirksame schriftliche Ablehnung ein" confirmed]
      | .unknown => gap renewalSource "Zugang oder Fehlen einer schriftlichen Ablehnung bis Fristablauf"
      | .disputed => fact renewalSource "Rechtzeitige Ablehnung ist streitig" .disputed

def RenewalReview.renewed (r : RenewalReview) : Guard := .all [
  r.validInquiry,r.noTimelyRefusal,
  match r.link.lease.interval.ended with
  | some ending => .check "Das rechtlich festgestellte Pachtende liegt frühestens am vereinbarten Ablauf der festen Dauer"
      (r.term.firstMomentAfterTerm.noLaterThan ending)
  | none => .top]

def RenewalReview.endedByExpiry (r : RenewalReview) (otherContinuationsExcluded : Evidence) : Guard := .all [
  r.term.expired r.link,.deny r.renewed,
  (match r.link.lease.interval.ended with
   | some ending => .check "Der rechtlich festgestellte Endzeitpunkt entspricht dem Ablauf der vereinbarten Dauer"
       (sameMoment ending r.term.firstMomentAfterTerm)
   | none => .top),
  fact expirySource "Weitere gesetzliche oder vereinbarte Fortsetzungsgründe wurden ausgeschlossen" otherContinuationsExcluded]

structure LeadTime where
  key : MatterRef
  firstMomentAfterPacht : Moment
  lastDayForDeclaration : Date
  legallyDeterminedForThisKindOfPeriod : Evidence := .unknown
  deriving Repr

def LeadTime.met (l : LeadTime) (f : LandMatter) (expectedEnd : Moment) (declared : Observation) (src label : String) : Guard :=
  if l.key != f.matter || !sameMoment l.firstMomentAfterPacht expectedEnd then
    gap src "Fristbeurteilung gehört zu genau dieser Pacht und deren einschlägigem Ablauf"
  else .all [fact src label l.legallyDeterminedForThisKindOfPeriod,
    .check "Der letzte Zugangstag der Vorlauffrist liegt vor dem maßgeblichen Pachtende"
      ((compare l.lastDayForDeclaration expectedEnd.day).isLT),
    match declared with
    | .occurred t => .check s!"Die Erklärung liegt spätestens am {Deadlines.dateText l.lastDayForDeclaration} vor"
        ((compare t.day l.lastDayForDeclaration).isLE)
    | .absent => fact src "Die zu prüfende Erklärung ist tatsächlich zugegangen" .no
    | .disputed => fact src "Zugangstag der zu prüfenden Erklärung ist streitig" .disputed
    | .unknown => gap src "Zugangstag der zu prüfenden Erklärung"]

inductive PachtYearBasis where
  | determined (year : PachtYear)
  | calendarInDoubt (year : PachtYear) (actualDoubtAsToDifferentYear : Evidence)
  deriving Repr

def PachtYearBasis.year : PachtYearBasis → PachtYear
  | .determined y | .calendarInDoubt y _ => y

def PachtYearBasis.matches (b : PachtYearBasis) (f : LandMatter) (src : String) : Guard := .all [
  b.year.applies f.lease src,
  match b with
  | .determined _ => .top
  | .calendarInDoubt y confirmed => .all [
    fact defaultYearSource "Ein vom Kalenderjahr abweichendes Pachtjahr lässt sich nach Prüfung nicht bestimmen" confirmed,
    .check "Das geprüfte Pachtjahr beginnt am 1. Januar" (y.yearStart.month.val == 1 && y.yearStart.day.val == 1)]]

structure PachtNotice where
  link : LandMatter
  notice : Declaration
  effectiveEnd : Moment
  deriving Repr

def PachtNotice.written (n : PachtNotice) (actor target : String) : Guard := .all [
  n.link.scope signedSource,
  n.notice.received n.link actor target signedSource "Zurechenbarer Zugang der konkret bezeichneten Kündigung",
  n.notice.formMet signedSource "Schriftform",
  relate n.notice.act.event (.occurred n.effectiveEnd) Moment.noLaterThan signedSource "Das geprüfte Ende liegt nicht vor Zugang der Kündigung"]

def PachtNotice.partyWriting (n : PachtNotice) : Guard := .all [
  .check "Kündigung wird von einem der beiden Vertragsteile erklärt" (party n.link n.notice.act.actor),
  n.written n.notice.act.actor (otherParty n.link n.notice.act.actor)]

def PachtNotice.during (n : PachtNotice) (src : String) : Guard :=
  match n.notice.act.event.when? with
  | some t => n.link.lease.interval.includes t src
  | none => gap src "Pachtverhältnis ist beim Zugang der Kündigung noch in Kraft"

def PachtNotice.byThirdWorkday (n : PachtNotice) (b : PachtYearBasis) (c : WorkdayCalendar)
    (lastHalf : Bool) (src : String) : Guard :=
  let y := b.year
  let year := b.matches n.link src
  if year.established then .all [year,n.during src,
    (if lastHalf then .check "Kündigung erfolgt zum Schluss des bezeichneten Pachtjahrs"
      (sameMoment n.effectiveEnd ⟨y.firstDateAfterYear,0⟩)
     else match dayPeriodEnd y.firstDateAfterYear (.years 1) with
     | some endAt => .check "Kündigung erfolgt zum Schluss des nächsten Pachtjahrs"
        (sameMoment n.effectiveEnd ⟨endAt,0⟩)
     | none => gap src "Schluss des auf das Kündigungsjahr folgenden Pachtjahrs"),
    c.withNth n.link.lease .ordinaryPachtNotice src (if lastHalf then y.secondHalfStarts else y.yearStart) 3 fun last =>
      match n.notice.act.event.when? with
      | some t => .check s!"Kündigungszugang spätestens am dritten Werktag {Deadlines.dateText last}"
          ((compare t.day last).isLE)
      | none => gap src "Tag des Kündigungszugangs für die Prüfung des dritten Werktags"]
  else year

def PachtNotice.ordinary (n : PachtNotice) (b : PachtYearBasis) (c : WorkdayCalendar)
    (termIndefinite : Evidence) : Guard := .all [n.partyWriting,
  fact ordinarySource "Pachtzeit der gekündigten Landpacht ist rechtlich unbestimmt" termIndefinite,
  n.byThirdWorkday b c false ordinarySource]

structure ShorterAgreement where
  key : MatterRef
  agreed : Observation
  isAgreementOfShorterNotice : Evidence := .unknown
  textForm : Evidence := .unknown
  appliesToThisNoticeDateAndEnd : Evidence := .unknown
  deriving Repr

def ShorterAgreement.formMet (a : ShorterAgreement) (n : PachtNotice) : Guard :=
  if a.key != n.link.matter then gap shorterSource "Fristabrede ist der tatsächlich gekündigten Pacht zuzuordnen"
  else .all [n.link.scope shorterSource,a.agreed.seen n.link.lease.asOf "Vereinbarung über eine kürzere Kündigungsfrist" [shorterSource],
    fact shorterSource "Vertragsteile haben eine kürzere Kündigungsfrist vereinbart" a.isAgreementOfShorterNotice,
    fact shorterSource "Vereinbarung entspricht der Textform" a.textForm]

def ShorterAgreement.permits (a : ShorterAgreement) (n : PachtNotice) (termIndefinite : Evidence) : Guard := .all [
  n.partyWriting,n.during shorterSource,a.formMet n,fact shorterSource "Diese Landpacht dauert auf unbestimmte Zeit" termIndefinite,
  relate a.agreed n.notice.act.event Moment.noLaterThan shorterSource "Vereinbarung gilt bereits vor oder bei der Kündigung",
  fact shorterSource "Zugang und Beendigungszeit entsprechen genau der vereinbarten wirksamen kürzeren Frist"
    a.appliesToThisNoticeDateAndEnd]

def PachtNotice.extraordinary (n : PachtNotice) (b : PachtYearBasis) (c : WorkdayCalendar) (ground : Guard) : Guard :=
  .all [n.partyWriting,ground,n.byThirdWorkday b c true statutorySource]

def PachtNotice.afterThirtyYears (n : PachtNotice) (t : FixedTerm) (b : PachtYearBasis) (c : WorkdayCalendar)
    (forLifeOfEitherParty : Evidence) : Guard := .all [n.partyWriting,t.atLeastYears n.link 30 true longSource,
  .deny (fact lifeSource "Der Vertrag wurde für die Lebenszeit des Pächters oder Verpächters geschlossen" forLifeOfEitherParty),
  match dayPeriodEnd t.termBegins.day (.years 30) with
  | some bound => relate (.occurred ⟨bound,t.termBegins.second⟩) n.notice.act.event Moment.noLaterThan longSource
       "Im Zeitpunkt der Kündigung sind mindestens 30 Jahre der vereinbarten Pachtzeit abgelaufen"
  | none => gap longSource "Zeitpunkt des Ablaufs von 30 Jahren",
  n.byThirdWorkday b c false longSource]

structure DisabilityReview where
  link : LandMatter
  hasBecomeDisabled : Observation
  disabilityWithinStatutoryPensionRules : Evidence := .unknown
  thirdUser : String
  proposedUse : Declaration
  guaranteesProperManagement : Evidence := .unknown
  objection : Declaration
  deriving Repr

def DisabilityReview.ground (d : DisabilityReview) : Guard :=
  let r := d.link.lease
  .all [d.link.scope disabilitySource,
    d.hasBecomeDisabled.seen r.asOf "Eintritt der Berufsunfähigkeit beim Pächter" [disabilitySource],
    fact disabilitySource "Diese Berufsunfähigkeit entspricht den Vorschriften der gesetzlichen Rentenversicherung"
      d.disabilityWithinStatutoryPensionRules,
    .check "Der zur Nutzung vorgeschlagene Dritte ist bezeichnet" (!d.thirdUser.isEmpty && d.thirdUser != r.ref.tenant && d.thirdUser != r.ref.landlord),
    d.proposedUse.received d.link r.ref.tenant r.ref.landlord disabilitySource "Überlassung der Pachtsache gerade an diesen Dritten ist vorgeschlagen",
    fact disabilitySource "Der konkret vorgeschlagene Dritte gewährleistet ordnungsmäßige Bewirtschaftung"
      d.guaranteesProperManagement,
    d.objection.received d.link r.ref.landlord r.ref.tenant disabilitySource "Verpächter widerspricht gerade dieser Gebrauchsüberlassung",
    relate d.proposedUse.act.event d.objection.act.event Moment.noLaterThan disabilitySource "Der Widerspruch folgt auf den Vorschlag"]

def DisabilityReview.permits (d : DisabilityReview) (n : PachtNotice) (b : PachtYearBasis) (c : WorkdayCalendar) : Guard := .all [
  if d.link.matter == n.link.matter && sameMoment d.link.lease.asOf n.link.lease.asOf then d.ground
  else gap disabilitySource "Das Berufsunfähigkeitsrecht betrifft genau diese Pacht und diesen Prüfzeitpunkt",
  n.written d.link.lease.ref.tenant d.link.lease.ref.landlord,
  relate d.objection.act.event n.notice.act.event Moment.noLaterThan disabilitySource "Widerspruch liegt bei Kündigung vor",
  relate d.hasBecomeDisabled n.notice.act.event Moment.noLaterThan disabilitySource "Berufsunfähigkeit ist bei Kündigung eingetreten",
  n.byThirdWorkday b c true statutorySource]

def disabilityClause (f : LandMatter) (agreed : Observation) (departsFromRight : Evidence) : Guard := .all [
  f.scope disabilityClauseSource,agreed.seen f.lease.asOf "Betroffene Vertragsvereinbarung ist abgeschlossen" [disabilityClauseSource],
  fact disabilityClauseSource "Vereinbarung weicht vom Berufsunfähigkeitsrecht des § 594c Satz 1 ab" departsFromRight]

def renewalFindings (r : RenewalReview) (otherContinuationsExcluded : Evidence := .unknown) : List (Branch String) :=
  let emit := fun id label src g => branch "land-pacht-terms" id label r.link.lease src g
  [emit "inquiry-preconditions" "Die Anfrage zur Fortsetzung erfüllt die geprüften Anforderungen an Inhalt, Zeitpunkt und Schriftform."
      [renewalSource,inquiryFormSource,qualifiedInquirySource] r.validInquiry,
   emit "fixed-expiry" "Das Pachtverhältnis hat mit Ablauf der vereinbarten festen Pachtzeit geendet." [expirySource] (r.endedByExpiry otherContinuationsExcluded),
   emit "indefinite-renewal" "Die Pacht verlängert sich nach rechtlich wirksamer Anfrage ohne fristgerechte Ablehnung auf unbestimmte Zeit."
      [renewalSource,inquiryFormSource,qualifiedInquirySource] r.renewed]

def termFinding (f : LandMatter) (id label : String) (sources : List String) (g : Guard) : Branch String :=
  branch "land-pacht-terms" id label f.lease sources g

def ordinaryFindings (n : PachtNotice) (y : PachtYearBasis) (c : WorkdayCalendar) (a : ShorterAgreement)
    (unfixed : Evidence) : List (Branch String) :=
  let emit := termFinding n.link
  [emit "writing" "Die zugegangene Kündigung hält die gesetzliche Schriftform ein." [signedSource] n.partyWriting,
   emit "ordinary" "Die unbestimmte Pacht kann unter der gesetzlichen Frist zum Schluss des nächsten Pachtjahrs gekündigt werden."
      [ordinarySource,defaultYearSource] (n.ordinary y c unfixed),
   emit "short-agreement" "Die Vereinbarung einer kürzeren Kündigungsfrist wahrt die Textform." [shorterSource] (a.formMet n),
   emit "shorter-notice" "Diese Kündigung ist nach der wirksam vereinbarten kürzeren Frist möglich."
      [shorterSource,signedSource] (a.permits n unfixed)]

def extendedFindings (n : PachtNotice) (y : PachtYearBasis) (c : WorkdayCalendar) (t : FixedTerm)
    (forLife : Evidence) : List (Branch String) :=
  let emit := termFinding n.link
  [emit "thirty-years" "Diese Kündigung nach Ablauf von 30 Jahren erfüllt die gesetzlichen Voraussetzungen."
      [longSource,ordinarySource,signedSource] (n.afterThirtyYears t y c forLife),
   emit "lifetime-exclusion" "Der Abschluss auf Lebenszeit schließt die Kündigung nach der Dreißigjahresregel aus."
      [lifeSource] (.all [n.link.scope lifeSource,fact lifeSource "Vertrag ist auf Lebenszeit des Pächters oder Verpächters geschlossen" forLife])]

def disabilityFindings (d : DisabilityReview) (n : PachtNotice) (y : PachtYearBasis) (c : WorkdayCalendar)
    (clauseAt : Observation) (departs : Evidence) : List (Branch String) :=
  let emit := termFinding n.link
  [emit "disability-ground" "Berufsunfähigkeit und Widerspruch gegen die Überlassung an den geeigneten Dritten begründen das außerordentliche Kündigungsrecht."
      [disabilitySource] d.ground,
   emit "disability-notice" "Die Kündigung des berufsunfähigen Pächters hält Schriftform und gesetzliche Frist ein."
      [disabilitySource,statutorySource,signedSource] (d.permits n y c),
   emit "disability-clause-invalid" "Die von diesem Kündigungsrecht abweichende Vereinbarung ist unwirksam."
      [disabilityClauseSource] (disabilityClause d.link clauseAt departs)]

namespace Examples

open PachtContracts.Examples (review parcel)
open LandPachtUseChanges.Examples (link openBy)
open PachtEnding.Examples (civil)

private def r := {review with asOf := civil 2027 8 7,conclusion := .occurred (civil 1990 12 1),interval :=
  {review.interval with begins := .occurred (civil 1991 1 1),statusThrough := civil 2031 1 1}}
private def m := link "Landpachtfrist" r
private def y : PachtYear := ⟨parcel,r.asOf,(civil 2027 1 1).day,(civil 2027 7 1).day,(civil 2028 1 1).day,.yes⟩
private def calendar : PachtYearBasis := .calendarInDoubt y .yes
private def work (month : Std.Time.Month.Ordinal) : WorkdayCalendar := ⟨parcel,r.asOf,.ordinaryPachtNotice,"Dresden",
  [⟨(civil 2027 month 1).day,.no⟩,⟨(civil 2027 month 2).day,.yes⟩,⟨(civil 2027 month 3).day,.no⟩,
   ⟨(civil 2027 month 4).day,.yes⟩,⟨(civil 2027 month 5).day,.yes⟩],.yes⟩
private def a (id actor target : String) (time : Moment) : Declaration :=
  ⟨id,⟨m.matter,actor,target,.occurred time,.yes⟩,.yes⟩
private def n : PachtNotice := ⟨m,a "K-1" parcel.tenant parcel.landlord (civil 2027 1 5),civil 2029 1 1⟩
private def later := {n with notice := a "K-2" parcel.tenant parcel.landlord (civil 2027 1 6)}
private def short : ShorterAgreement := ⟨m.matter,.occurred (civil 2026 8 1),.yes,.yes,.yes⟩
private def t : FixedTerm := ⟨m.matter,civil 1991 1 1,civil 2030 1 1,.yes⟩
private def exactly30 : FixedTerm := {t with firstMomentAfterTerm := civil 2021 1 1}
private def renewal : RenewalReview := {
  link := m,term := t,inquiry := a "FRAGE" parcel.landlord parcel.tenant (civil 2027 1 5),
  yearOfInquiry := y,warnsOfIndefiniteRenewal := .yes,placeOfReply := some "Dresden",
  holidays := [⟨(civil 2027 4 5).day,"Dresden",.no⟩],refusal := .noneThroughDeadline .yes }
private def stoppedBeforeInquiry : RenewalReview := {renewal with
  link.lease.interval.ended := some (civil 2027 1 4)}
private def stoppedAfterInquiry : RenewalReview := {renewal with
  link.lease.interval.ended := some (civil 2027 3 1)}
private def refusal := a "ABSAGE" parcel.tenant parcel.landlord (civil 2027 4 5)
private def refusalLate := a "ABSAGE" parcel.tenant parcel.landlord (civil 2027 4 6)
private def disability : DisabilityReview := ⟨m,.occurred (civil 2027 6 3),.yes,"Sanaa",
  a "UEBERLASSUNGSANTRAG" parcel.tenant parcel.landlord (civil 2027 6 7),.yes,
  a "WIDERSPRUCH" parcel.landlord parcel.tenant (civil 2027 6 15)⟩
private def dnotice : PachtNotice := ⟨m,a "K-BU" parcel.tenant parcel.landlord (civil 2027 7 5),civil 2028 1 1⟩

set_option maxHeartbeats 8500000
set_option maxRecDepth 8192

theorem renewalDependsOnIndividualInquiryAndRefusalConditions :
    renewal.renewed.established = true ∧
    stoppedBeforeInquiry.validInquiry.established false = true ∧
    stoppedBeforeInquiry.renewed.established false = true ∧
    stoppedAfterInquiry.validInquiry.established = true ∧
    stoppedAfterInquiry.renewed.established false = true ∧
    {renewal with refusal := .delivered refusal .yes}.renewed.established false = true ∧
    {renewal with refusal := .delivered refusalLate .yes}.renewed.established = true ∧
    {renewal with refusal := .delivered {refusal with form := .no} .yes}.renewed.established = true ∧
    {renewal with inquiry := {renewal.inquiry with form := .no}}.renewed.established false = true ∧
    openBy {renewal with warnsOfIndefiniteRenewal := .no}.renewed = true ∧
    {renewal with warnsOfIndefiniteRenewal := .no,term := {t with firstMomentAfterTerm := civil 2031 1 1}}.renewed.established false = true ∧
    (t.expired m).established false = true ∧
    ({t with firstMomentAfterTerm := civil 2027 8 1}.expired m).established = true ∧
    ({renewal with
      term := {t with firstMomentAfterTerm := civil 2027 8 1}
      inquiry := {renewal.inquiry with form := .no}}.endedByExpiry .yes).established = true := by decide

theorem statutoryNoticeComputesDifferentWorkdayWindowsAndUsesDistinctForms :
    (n.ordinary calendar (work 1) .yes).established = true ∧
    (later.ordinary calendar (work 1) .yes).established false = true ∧
    ({n with notice := {n.notice with form := .no}}.ordinary calendar (work 1) .yes).established false = true ∧
    (short.permits later .yes).established = true ∧
    ({short with textForm := .no}.permits later .yes).established false = true ∧
    (dnotice.extraordinary calendar (work 7) .top).established = true ∧
    (dnotice.ordinary calendar (work 1) .yes).established false = true ∧
    openBy (n.ordinary (.calendarInDoubt y .unknown) (work 1) .yes) = true := by decide

theorem longFixedPachtAndLifetimeExceptionHaveTheirOwnScope :
    (n.afterThirtyYears t calendar (work 1) .no).established = true ∧
    (n.afterThirtyYears exactly30 calendar (work 1) .no).established false = true ∧
    (n.afterThirtyYears t calendar (work 1) .yes).established false = true ∧
    openBy (n.afterThirtyYears t calendar (work 1) .unknown) = true := by decide

theorem professionalDisabilityRequiresPensionCriterionObjectionAndSuitableThirdUser :
    (disability.permits dnotice calendar (work 7)).established = true ∧
    ({disability with disabilityWithinStatutoryPensionRules := .no}.permits dnotice calendar (work 7)).established false = true ∧
    ({disability with guaranteesProperManagement := .no}.permits dnotice calendar (work 7)).established false = true ∧
    ({disability with objection := {disability.objection with act := {disability.objection.act with event := .absent}}}.permits dnotice calendar (work 7)).established false = true ∧
    (disabilityClause m (.occurred (civil 2027 1 6)) .yes).established = true ∧
    (disabilityClause m (.occurred (civil 2027 1 6)) .no).established false = true := by decide

private def row (id description : String) (findings : List (Branch String)) : PackageCase :=
  ⟨"LPT-" ++ id,description,findings,r.asOf.tick?,[],[]⟩

def cases : List PackageCase := [
  row "SCHWEIGEN-AUF-ANFRAGE" "Die schriftliche Anfrage mit Hinweis geht im drittletzten Pachtjahr zu. Bis zum Fristablauf geht keine Ablehnung ein." (renewalFindings renewal),
  row "ANFRAGE-NACH-PACHTENDE" "Das Landpachtverhältnis wurde bereits vor Zugang der schriftlichen Fortsetzungsanfrage wirksam beendet."
    (renewalFindings stoppedBeforeInquiry),
  row "PACHTENDE-NACH-ANFRAGE" "Die Anfrage war beim Zugang wirksam. Vor Ablauf der Antwortfrist wurde die Pacht aus einem anderen Rechtsgrund vorzeitig beendet."
    (renewalFindings stoppedAfterInquiry),
  row "ABLEHNUNG-FRISTGERECHT" "Die andere Partei lehnt am letzten Tag der Frist schriftlich ab." (renewalFindings {renewal with refusal := .delivered refusal .yes}),
  row "ABLEHNUNG-VERSPAETET" "Die schriftliche Ablehnung geht einen Tag zu spät zu." (renewalFindings {renewal with refusal := .delivered refusalLate .yes}),
  row "ABLEHNUNG-OHNE-SCHRIFTFORM" "Die rechtzeitig zugegangene Mitteilung der Ablehnung wahrt die Schriftform nicht." (renewalFindings {renewal with refusal := .delivered {refusal with form := .no} .yes}),
  row "ANFRAGE-OHNE-SCHRIFTFORM" "Die Fortsetzungsanfrage wahrt die Schriftform nicht." (renewalFindings {renewal with inquiry := {renewal.inquiry with form := .no}}),
  row "NUR-HINWEIS-FEHLT" "Die schriftliche Anfrage erfolgt im drittletzten Pachtjahr. Die Rechtsfolge des allein fehlenden Hinweises ist in der Fallakte offen." (renewalFindings {renewal with warnsOfIndefiniteRenewal := .no}),
  row "BEIDE-VORAUSSETZUNGEN-FEHLEN" "Der Hinweis fehlt und die Anfrage fällt nicht in das drittletzte Pachtjahr."
    (renewalFindings {renewal with warnsOfIndefiniteRenewal := .no,term := {t with firstMomentAfterTerm := civil 2031 1 1}}),
  row "FESTE-DAUER-ABGELAUFEN" "Die vereinbarte Laufzeit ist erreicht. Die Anfrage ist formwidrig."
    (renewalFindings {renewal with
      term := {t with firstMomentAfterTerm := civil 2027 8 1}
      inquiry := {renewal.inquiry with form := .no}} .yes),
  row "DRITTER-WERKTAG" "Zum Ende des nächsten Pachtjahrs geht die schriftliche Kündigung der unbestimmten Landpacht am dritten rechtlichen Werktag zu." (ordinaryFindings n calendar (work 1) short .yes),
  row "KUERZERE-FRIST" "Der gesetzliche dritte Werktag ist verstrichen. Die vereinbarte kürzere Frist ist in Textform belegt." (ordinaryFindings later calendar (work 1) short .yes),
  row "KUERZERE-FRIST-OHNE-TEXTFORM" "Die kürzere Frist ist lediglich mündlich abgesprochen." (ordinaryFindings later calendar (work 1) {short with textForm := .no} .yes),
  row "KUENDIGUNG-OHNE-SCHRIFTFORM" "Die unbestimmte Pacht wird innerhalb der Frist ohne Schriftform gekündigt." (ordinaryFindings {n with notice := {n.notice with form := .no}} calendar (work 1) short .yes),
  row "KALENDERJAHR-OFFEN" "Die Akte hat nicht geklärt, ob wirklich Zweifel über ein anderes Pachtjahr bestehen." (ordinaryFindings n (.calendarInDoubt y .unknown) (work 1) short .yes),
  row "NACH-DREISSIG-JAHREN" "Eine auf mehr als dreißig Jahre fest vereinbarte Pacht wird nach Ablauf von dreißig Jahren fristgerecht gekündigt." (extendedFindings n calendar (work 1) t .no),
  row "VERTRAG-GENAU-DREISSIG-JAHRE" "Die ursprünglich vereinbarte Pachtzeit beträgt exakt dreißig Jahre." (extendedFindings n calendar (work 1) exactly30 .no),
  row "LEBENSZEITPACHT" "Für die spezielle Kündigung nach dreißig Jahren ist der Abschluss auf Lebenszeit festgestellt." (extendedFindings n calendar (work 1) t .yes),
  row "BERUFSUNFAEHIGKEIT" "Die einschlägige Berufsunfähigkeit ist belegt. Der Verpächter widerspricht der Überlassung an die Person, die ordnungsmäßige Bewirtschaftung gewährleistet." (disabilityFindings disability dnotice calendar (work 7) (.occurred (civil 2027 1 6)) .yes),
  row "DRITTER-UNGEEIGNET" "Der Verpächter widerspricht der Überlassung an den vorgeschlagenen Dritten, der eine ordnungsmäßige Bewirtschaftung nicht gewährleistet."
    (disabilityFindings {disability with guaranteesProperManagement := .no} dnotice calendar (work 7) (.occurred (civil 2027 1 6)) .no)]

end Examples

def package : Package := ⟨"land-pacht-terms","Ablauf, Kündigungsfrist und Form der Landpacht nach §§ 594–594c und 594f BGB",Examples.cases⟩

end GermanLegalLean.BGB.LandPachtTerms
