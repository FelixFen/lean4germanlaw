import GermanLegalLean.Statutes.BGB.ResidentialHardship

namespace GermanLegalLean.BGB.ResidentialFixedTerm

open AvoidanceGrounds (Moment Observation)
open Deadlines (Date)
open LeaseObligationsAndRentReduction (LeaseRef)
open LeaseNoticeEvidence (Access)
open LeaseTermEndAndRenewal (startOfDayTick)
open PerformanceBreach (Occurrence Record)
open ResidentialNoticePeriods (Timing Calendar AdverseClause)
open ResidentialTerminationForm (fact gap emit)
open ResidentialTerminationGrounds (LandlordReview EasedReview StatutoryRoute sameNotice)
open Std.Time

abbrev formationSource := "bgb.575.1.1.qualified-fixed-term-needs-contemporaneous-written-specific-ground"
abbrev personalSource := "bgb.575.1.1.1.intended-use-as-home-for-landlord-family-or-household"
abbrev buildingSource := "bgb.575.1.1.2.lawful-substantial-work-significantly-hindered-by-continuation"
abbrev serviceSource := "bgb.575.1.1.3.intended-letting-to-a-person-obliged-to-provide-services"
abbrev indefiniteSource := "bgb.575.1.2.otherwise-contract-is-indefinite"
abbrev inquirySource := "bgb.575.2.1.inquiry-four-months-before-end-answer-within-one-month"
abbrev replyDelaySource := "bgb.575.2.2.extension-equal-to-delay-in-reply"
abbrev reasonDelaySource := "bgb.575.3.1.extension-equal-to-delay-in-original-ground"
abbrev reasonCeasesSource := "bgb.575.3.2.indefinite-extension-if-original-ground-ceases"
abbrev burdenSource := "bgb.575.3.3.landlord-bears-proof-of-onset-and-duration-of-delay"
abbrev setupProtectionSource := "bgb.575.4.1.adverse-departure-invalid"

abbrev analogySource := "bgb.575a.1.1.sections-573-and-573a-correspond-with-exception-for-section-564"
abbrev hardshipCapSource := "bgb.575a.2.1.hardship-continuation-capped-at-contractual-end"
abbrev regularSource := "bgb.575a.3.1.third-working-day-to-end-of-second-following-month"
abbrev furnishedSource := "bgb.575a.3.1.fifteenth-to-month-end-for-qualifying-furnished-space"
abbrev noExtraSource := "bgb.575a.3.2.section-573a-three-month-increase-excluded"
abbrev noticeProtectionSource := "bgb.575a.4.1.adverse-departure-invalid"

private def daysBetween (first last : Date) : Nat :=
  (last.toDaysSinceUNIXEpoch.val - first.toDaysSinceUNIXEpoch.val).toNat

inductive Occupant where
  | landlord | family (legalRelationship : Evidence) | household (legalRelationship : Evidence)
  | other | unknown | disputed
  deriving Repr

inductive Works where
  | demolition
  | alteration (substantial : Evidence)
  | repair (substantial : Evidence)
  | unknown | disputed
  deriving Repr

inductive PurposeKind where
  | personal (occupant : String) (relationship : Occupant) (willUseAsHome : Evidence)
  | works (proposedWork : Works) (lawful : Evidence) (continuationSignificantlyHinders : Evidence)
  | service (proposedService : String) (willLetToPersonObligedToPerform : Evidence)
  | other | unknown | disputed
  deriving Repr

structure Purpose where
  id : String
  dwelling : String
  concreteCircumstances : String
  kind : PurposeKind
  intendedAtConclusionAfterContractualEnd : Evidence := .unknown
  deriving Repr

def Purpose.category (p : Purpose) : String :=
  match p.kind with
  | .personal .. => personalSource
  | .works .. => buildingSource
  | .service .. => serviceSource
  | _ => formationSource

def Purpose.eligible (p : Purpose) (l : LeaseRef) : Guard := .all [
  .check "Befristungsgrund bezeichnet dieselbe Wohnung und einen überprüfbaren Sachverhalt"
    (!p.id.isEmpty && p.dwelling == l.thing && !p.concreteCircumstances.isEmpty),
  fact formationSource "Der konkret bezeichnete Verwendungswille des Vermieters bestand bei Vertragsschluss für die Zeit nach Mietablauf"
    p.intendedAtConclusionAfterContractualEnd,
  match p.kind with
  | .personal person role useAsHome => .all [
      .check "Der vorgesehene Wohnungsnutzer ist bezeichnet" !person.isEmpty,
      fact personalSource "Die bezeichnete Person soll die Räume als Wohnung nutzen" useAsHome,
      match role with
      | .landlord => .check "Nutzer ist der Vermieter" (person == l.landlord)
      | .family e => fact personalSource "Nutzer gehört rechtlich zur Familie des Vermieters" e
      | .household e => fact personalSource "Nutzer gehört rechtlich zum Haushalt des Vermieters" e
      | .other => .bottom
      | .unknown => gap personalSource "Rechtlich erfasste Beziehung des Nutzers"
      | .disputed => fact personalSource "Rechtlich erfasste Beziehung des Nutzers ist streitig" .disputed]
  | .works work lawful hinders => .all [
      fact buildingSource "Die konkret geplante Maßnahme ist rechtlich zulässig" lawful,
      fact buildingSource "Die Fortsetzung des Mietverhältnisses würde die Maßnahme erheblich erschweren" hinders,
      match work with
      | .demolition => .top
      | .alteration e | .repair e => fact buildingSource "Geplante Änderung oder Instandsetzung ist wesentlich" e
      | .unknown => gap buildingSource "Beseitigung, wesentliche Veränderung oder wesentliche Instandsetzung"
      | .disputed => fact buildingSource "Art der Maßnahme ist streitig" .disputed]
  | .service service intends => .all [
      .check "Der Dienstleistungsbezug der künftigen Vermietung ist bezeichnet" !service.isEmpty,
      fact serviceSource "Die Räume sollen an eine für diesen Einsatz zur Dienstleistung verpflichtete Person vermietet werden" intends]
  | .other => .bottom
  | .unknown => gap formationSource "Gesetzlich anerkannter Befristungsgrund"
  | .disputed => fact formationSource "Gesetzlich anerkannter Befristungsgrund ist streitig" .disputed]

structure Message where
  lease : LeaseRef
  formed : Tick
  made : Occurrence
  issuer : String
  recipient : String
  received : Observation
  access : Option Access
  deriving Repr

def Message.delivered (m : Message) (l : LeaseRef) (formed asOf : Tick) (issuer recipient source : String)
    (test : Moment → Tick → Guard) : Guard := .all [
  .check "Erklärung ist genau diesem Vertrag und diesen Erklärungsparteien zugeordnet"
    (m.lease == l && m.formed == formed && m.issuer == issuer && m.recipient == recipient && !m.made.name.isEmpty),
  m.made.observed asOf "Die konkret zugeordnete Erklärung ist abgegeben" [source],
  match m.received with
  | .occurred when =>
    let (received, confirmed) := Access.recorded m.access m.made.name recipient asOf source
    .all [received,match m.access,confirmed,when.tick? with
      | some evidence,some a,some b =>
        let issued := match evidence with
          | .fromReceipt e => e.madeAt | .assessed e => e.stamp.madeAt
        if a == b && issued == m.made.atTime then test when a
        else fact source "Abgabe oder Zugang widersprechen dem Beleg zur selben Erklärung" .disputed
      | _,_,_ => gap source "Belegte Daten der Abgabe und des Zugangs"]
  | .absent => .bottom
  | .unknown => gap source "Zugang der konkret bezeichneten Erklärung"
  | .disputed => fact source "Zugang der konkret bezeichneten Erklärung ist streitig" .disputed]

structure GroundNotification where
  purpose : String
  communication : Message
  form : Form.Facts
  communicatesSpecificPurposeAtConclusion : Evidence := .unknown
  deriving Repr

structure Setup where
  scope : ResidentialLeaseScope.Review
  asOf : Tick
  fixedTermAgreed : Evidence := .unknown
  lastDay : Date
  purposes : List (Purpose × Record GroundNotification) := []
  recordsComplete : Evidence := .unknown
  deriving Repr

def Setup.lease (s : Setup) := s.scope.lease

def Setup.scheduled (s : Setup) (source : String) : Guard := .all [
  s.lease.contract s.asOf source,
  .check "Die Ursprungsbefristung wird beim Vertragsschluss beurteilt"
    (s.scope.atTime == s.lease.formation.atTime),
  fact source "Die Parteien haben für dieses Mietverhältnis genau diesen Endtermin bestimmt"
    s.fixedTermAgreed,
  match startOfDayTick (s.lastDay.addDays 1) with
  | some last => .check "Der vereinbarte Mietablauf liegt nach dem Vertragsschluss und dem Mietzeitbeginn"
      (s.lease.formation.atTime < last && s.lease.period.beginsAt < last)
  | none => gap source "Kalenderzeit des vereinbarten Endes"]

def Setup.base (s : Setup) (source : String) : Guard := .all [
  s.scheduled source,s.scope.withinForProvision .fixedTerm]

def GroundNotification.valid (n : GroundNotification) (p : Purpose) (s : Setup) : Guard := .all [
  .check "Die schriftliche Mitteilung bezeichnet genau den geprüften Befristungsgrund" (n.purpose == p.id),
  fact formationSource "Die konkrete schriftliche Mitteilung wurde bei diesem Vertragsschluss gegeben"
    n.communicatesSpecificPurposeAtConclusion,
  Form.writtenForm n.form,
  n.communication.delivered s.lease.key s.lease.formation.atTime s.asOf
    s.lease.key.landlord s.lease.key.tenant formationSource fun _ atTime =>
      .check "Der bestimmte schriftliche Befristungsgrund lag dem Mieter spätestens bei Vertragsschluss vor"
        (atTime ≤ s.lease.formation.atTime)]

def Setup.qualifiedPurpose (s : Setup) (entry : Purpose × Record GroundNotification) : Guard :=
  .all [entry.1.eligible s.lease.key,entry.2.guard "Zugeordnete schriftliche Mitteilung beim Vertragsschluss"
    [formationSource] (fun n => n.valid entry.1 s)]

def Setup.qualified (s : Setup) : Guard :=
  let leftover := if s.recordsComplete == .yes then .bottom else gap formationSource "Vollständigkeit der Befristungsgründe"
  .all [s.base formationSource,.any (s.purposes.map s.qualifiedPurpose ++ [leftover])]

def Setup.indefinite (s : Setup) : Guard :=
  .all [s.base indefiniteSource,.deny s.qualified]

def Setup.citedPurpose (s : Setup) (id : String) (source : String) : Guard :=
  .all [.check "Der ursprünglich mitgeteilte Befristungsgrund ist bezeichnet" !id.isEmpty,
    .any (s.purposes.map (fun entry =>
      .all [.check "Es handelt sich um gerade den bezeichneten ursprünglichen Grund" (entry.1.id == id),s.qualifiedPurpose entry]) ++
      [if s.recordsComplete == .yes then .bottom else gap source "Näherer Beleg zum ursprünglichen Befristungsgrund"])]

def Setup.findings (s : Setup) (clause : Option AdverseClause := none) : List (Branch String) :=
  let subject := s.lease.key.subject
  [emit "575-qualified-fixed-term" [formationSource] subject
    "Das Wohnraummietverhältnis ist wirksam bis zum angegebenen Vertragsablauf befristet." s.qualified,
   emit "575-otherwise-indefinite" [indefiniteSource] subject
    "Das Mietverhältnis gilt als auf unbestimmte Zeit abgeschlossen." s.indefinite] ++
  s.purposes.filterMap (fun entry =>
    let source := entry.1.category
    if source == formationSource then none else some <| emit ("575-ground-" ++ entry.1.id) [source] subject
      "Der überprüfte Sachverhalt trägt gerade diesen bei Vertragsschluss angegebenen gesetzlichen Befristungsgrund."
      (.all [s.base source,s.qualifiedPurpose entry])) ++
  clause.toList.map fun a => emit "575-adverse-agreement-invalid" [setupProtectionSource] subject
    "Die zum Nachteil des Mieters von § 575 BGB abweichende Vereinbarung ist unwirksam."
    (.all [s.base setupProtectionSource,a.ineffective s.lease s.asOf setupProtectionSource])

def earliestInquiry (lastDay : Date) : Date :=
  (lastDay.addDays 1).addMonthsClip (-(Month.Offset.ofNat 4))

structure Inquiry where
  communication : Message
  reasonForQuestion : String
  asksWhetherThisGroundContinues : Evidence := .unknown
  calendar : Calendar
  deriving Repr

def Inquiry.forReply (q : Inquiry) (s : Setup) (source : String) (test : Moment → Guard) : Guard := .all [
  s.qualified,s.citedPurpose q.reasonForQuestion source,
  fact source "Der Mieter verlangt Auskunft über den Fortbestand dieses ursprünglichen Befristungsgrundes"
    q.asksWhetherThisGroundContinues,
  q.communication.delivered s.lease.key s.lease.formation.atTime s.asOf s.lease.key.tenant s.lease.key.landlord
    source fun reached atTime => .all [
      s.lease.during atTime source,
      .check "Das Auskunftsverlangen geht frühestens vier Monate vor dem vereinbarten Ablauf zu"
        ((compare (earliestInquiry s.lastDay) reached.day).isLE),
      test reached]]

def Inquiry.due (q : Inquiry) (s : Setup) : Guard := q.forReply s inquirySource fun _ => .top

def Inquiry.replyDeadline (q : Inquiry) (asked : Moment) : Option Date := do
  let raw ← (Deadlines.periodEnd asked.day .event (.months 1)).toOption
  if q.calendar.certifiedWeekday raw.lastDay then some raw.lastDay
  else match q.calendar.adjustment with
    | .originalDay .yes => some raw.lastDay
    | .section193 .yes horizon =>
      if !(q.calendar.scope inquirySource).established then none
      else ((Deadlines.adjustEnd .period raw (.declaration (some q.calendar.place)) q.calendar.holidays horizon).adjusted.final.toOption)
    | _ => none

structure Reply where
  inquiry : String
  purpose : String
  communication : Message
  answersWhetherGroundContinues : Evidence := .unknown
  deriving Repr

def Reply.forInquiry (a : Reply) (q : Inquiry) (s : Setup) (source : String)
    (test : Moment → Moment → Guard) : Guard :=
  q.forReply s source fun asked => .all [
    .check "Antwort betrifft genau dieses Auskunftsverlangen und den geprüften Befristungsgrund"
      (a.inquiry == q.communication.made.name && a.purpose == q.reasonForQuestion),
    fact source "Die Antwort gibt Auskunft, ob dieser Befristungsgrund weiter besteht" a.answersWhetherGroundContinues,
    a.communication.delivered s.lease.key s.lease.formation.atTime s.asOf s.lease.key.landlord s.lease.key.tenant
      source fun received atTime => .all [
        .check "Die Antwort geht nach dem zugeordneten Verlangen zu"
          (asked.tick?.any (· ≤ atTime)),test asked received]]

def Reply.timely (a : Reply) (q : Inquiry) (s : Setup) : Guard :=
  a.forInquiry q s inquirySource fun asked received =>
    match (Deadlines.periodEnd asked.day .event (.months 1)).toOption with
    | some raw => q.calendar.byDay raw.lastDay received inquirySource
    | none => gap inquirySource "Kalendarisches Monatsende der Antwortfrist"

def Reply.lateness (a : Reply) (q : Inquiry) : Option Nat := do
  let .occurred asked := q.communication.received | none
  let .occurred received := a.communication.received | none
  let last ← q.replyDeadline asked
  return daysBetween last received.day

def Reply.extends (a : Reply) (q : Inquiry) (s : Setup) : Guard :=
  a.forInquiry q s replyDelaySource fun _ _ =>
    match a.lateness q with
    | some days => .check "Die über das maßgebliche Fristende hinausgehende Verspätung ist festgestellt" (days > 0)
    | none => gap replyDelaySource "Rechtlich maßgebliche Antwortfrist und entsprechende Verspätung"

def Reply.extensionDays (a : Reply) (q : Inquiry) (s : Setup) : Option Nat :=
  if (a.extends q s).established then a.lateness q else none

def Inquiry.findings (q : Inquiry) (s : Setup) (reply : Option Reply := none) : List (Branch String) :=
  let subject := s.lease.key.subject
  [emit "575-inquiry-available" [inquirySource] subject
    "Auf das wirksame Verlangen hat der Vermieter binnen eines Monats über den Fortbestand des Befristungsgrundes Auskunft zu geben."
    (q.due s)] ++ reply.toList.flatMap fun a => [
      emit "575-reply-within-month" [inquirySource] subject
        "Die konkret zugeordnete Antwort ging innerhalb der Monatsfrist zu." (a.timely q s),
      emit "575-late-reply-extends" [replyDelaySource] subject
        s!"Der Mieter kann Verlängerung um {a.extensionDays q s |>.getD 0} Kalendertage der Verspätung verlangen."
        (a.extends q s)]

inductive SubsequentGround where
  | stillOnTime
  | delayed (entryAt : Moment) (laterOnsetAndDurationLegallyEstablished : Evidence)
  | permanentlyCeased (cessationLegallyEstablished : Evidence)
  | unknown | disputed
  deriving Repr

structure GroundProgress where
  lease : LeaseRef
  formed : Tick
  purpose : String
  assessed : Occurrence
  status : SubsequentGround
  pertainsToSameLegalGround : Evidence := .unknown
  deriving Repr

def GroundProgress.bound (x : GroundProgress) (s : Setup) (source : String) : Guard := .all [
  s.qualified,s.citedPurpose x.purpose source,
  .check "Spätere Entwicklung betrifft denselben Vertrag und seinen ursprünglichen Befristungsgrund"
    (x.lease == s.lease.key && x.formed == s.lease.formation.atTime &&
     s.lease.formation.atTime ≤ x.assessed.atTime && !x.assessed.name.isEmpty),
  x.assessed.observed s.asOf "Spätere Entwicklung des Befristungsgrundes ist für den Fall festgestellt" [source],
  fact source "Es wird der fortbestehende ursprüngliche Befristungsgrund geprüft"
    x.pertainsToSameLegalGround]

private def GroundProgress.otherGrounds (x : GroundProgress) (s : Setup) (source : String)
    (assessments : List GroundProgress) (supportsExtension : GroundProgress → Guard) : Guard :=
  let originalIds := s.purposes.map (·.1.id)
  .all [
    (match s.recordsComplete with
     | .yes => fact source "Die Akte erfasst alle bei Vertragsschluss angeführten Befristungsgründe" .yes
     | .disputed => fact source "Vollständigkeit der ursprünglichen Befristungsgründe ist streitig" .disputed
     | _ => gap source "Vollständigkeit der ursprünglichen Befristungsgründe"),
    if originalIds.eraseDups.length == originalIds.length then .top
    else fact source "Verschiedene ursprüngliche Gründe sind unter derselben Kennung erfasst" .disputed,
    .all ((s.purposes.filter (fun entry => entry.1.id != x.purpose)).map fun entry =>
      let originallyQualified := s.qualifiedPurpose entry
      .any [.deny originallyQualified,.all [originallyQualified,
        match assessments.filter (fun a => a.purpose == entry.1.id &&
            a.lease == s.lease.key && a.formed == s.lease.formation.atTime) with
        | [a] =>
          let bound := a.bound s source
          if bound.established then .all [bound,supportsExtension a]
          else if bound.established false then gap source ("Passender Beleg zur Entwicklung des weiteren Befristungsgrunds " ++ entry.1.id)
          else bound
        | [] => gap source ("Spätere Entwicklung des weiteren ursprünglichen Befristungsgrunds " ++ entry.1.id)
        | _ => fact source ("Mehrere Bewertungen des weiteren Befristungsgrunds " ++ entry.1.id) .disputed]])]

private def GroundProgress.ceasedStatus (x : GroundProgress) (source : String) : Guard :=
  match x.status with
  | .permanentlyCeased e => fact source "Der bezeichnete Befristungsgrund ist auf Dauer entfallen" e
  | .stillOnTime | .delayed .. => .bottom
  | .unknown => gap source "Fortbestand des bezeichneten Befristungsgrundes"
  | .disputed => fact source "Fortbestand des bezeichneten Befristungsgrundes ist streitig" .disputed

private def GroundProgress.noEarlierGround (a : GroundProgress) (entry : Moment) : Guard :=
  match a.status with
  | .stillOnTime => .bottom
  | .delayed other legal => .all [
      fact burdenSource "Der Vermieter hat auch den Eintritt und die Verzögerung dieses weiteren Grundes nachgewiesen" legal,
      .check "Dieser weitere Befristungsgrund tritt nicht vor dem Ende der begehrten Verlängerung ein"
        ((compare entry.day other.day).isLE)]
  | _ => a.ceasedStatus reasonDelaySource

def GroundProgress.delayed (x : GroundProgress) (s : Setup) (otherProgress : List GroundProgress := []) : Guard := .all [
  x.bound s reasonDelaySource,
  match x.status with
  | .delayed entry legal => .all [
      .check "Der ursprüngliche Befristungsgrund tritt erst nach dem vereinbarten Ablauf ein"
        ((compare (s.lastDay.addDays 1) entry.day).isLT),
      fact burdenSource "Der Vermieter hat den späteren Eintritt und die Dauer der Verzögerung für diesen Grund nachgewiesen" legal,
      x.otherGrounds s reasonDelaySource otherProgress (·.noEarlierGround entry)]
  | .stillOnTime | .permanentlyCeased _ => .bottom
  | .unknown => gap reasonDelaySource "Eintrittszeit des ursprünglichen Befristungsgrundes"
  | .disputed => fact reasonDelaySource "Eintrittszeit des ursprünglichen Befristungsgrundes ist streitig" .disputed]

def GroundProgress.extensionDays (x : GroundProgress) (s : Setup) (otherProgress : List GroundProgress := []) : Option Nat :=
  match x.status with
  | .delayed entry _ =>
    if (x.delayed s otherProgress).established then some (daysBetween (s.lastDay.addDays 1) entry.day) else none
  | _ => none

def GroundProgress.ceased (x : GroundProgress) (s : Setup) (otherProgress : List GroundProgress := []) : Guard := .all [
  x.bound s reasonCeasesSource,x.ceasedStatus reasonCeasesSource,
  x.otherGrounds s reasonCeasesSource otherProgress (·.ceasedStatus reasonCeasesSource)]

def GroundProgress.findings (x : GroundProgress) (s : Setup) (otherProgress : List GroundProgress := []) : List (Branch String) :=
  let subject := s.lease.key.subject
  [emit "575-later-onset-extends" [reasonDelaySource] subject
    s!"Der Mieter kann Verlängerung um die Verzögerung von {x.extensionDays s otherProgress |>.getD 0} Kalendertagen verlangen."
    (x.delayed s otherProgress),
   emit "575-disappeared-ground-can-extend-indefinitely" [reasonCeasesSource] subject
    "Sind die maßgeblichen Befristungsgründe entfallen, kann der Mieter Verlängerung auf unbestimmte Zeit verlangen."
    (x.ceased s otherProgress),
   emit "575-landlord-must-prove-onset-and-delay" [burdenSource] subject
    "Der Vermieter trägt für diesen Befristungsgrund die Beweislast hinsichtlich Eintritt und Verzögerungsdauer."
    (x.bound s burdenSource)]

inductive FixedBasis where
  | qualified (original : Setup)
  | excludedFrom575 (original : Setup) (legallyFixedUnderOtherwiseApplicableRules : Evidence)
  deriving Repr

def FixedBasis.original : FixedBasis → Setup
  | .qualified s | .excludedFrom575 s _ => s

def FixedBasis.established (k : FixedBasis) (source : String) : Guard :=
  match k with
  | .qualified s => s.qualified
  | .excludedFrom575 s legal => .all [
      s.scheduled source,s.scope.excludes .fixedTerm,
      fact source "Außerhalb von § 575 BGB ist das Mietverhältnis nach den sonst anwendbaren Vorschriften wirksam befristet" legal]

structure NoticeReview where
  timing : Timing
  fixed : FixedBasis
  route : StatutoryRoute
  actualSpecialRightEstablished : Evidence := .unknown
  deriving Repr

def NoticeReview.available (r : NoticeReview) (source : String) : Guard :=
  let s := r.fixed.original
  r.timing.byReceipt source fun _ => .all [
    r.fixed.established source,
    r.timing.scope.withinForProvision .otherFixedTermSpecialRules,
    .check "Kündigung betrifft den befristeten Vertrag und bezeichnet ein Ende vor seinem ursprünglich vereinbarten Ablauf"
      (r.timing.lease.key == s.lease.key && r.timing.lease.formation.atTime == s.lease.formation.atTime &&
        s.asOf == r.timing.asOf && (compare r.timing.lastDay s.lastDay).isLT),
    fact source "Das konkret ausgeübte außerordentliche Kündigungsrecht mit gesetzlicher Frist steht dieser Partei zu"
      r.actualSpecialRightEstablished,
    match r.route with
    | .heirOfTenant564 proper => .all [
        .check "Bei § 564 kündigt der Vermieter gegenüber dem gebundenen Mietererben"
          (r.timing.notice.partyGivingNotice == r.timing.lease.key.landlord),
        fact source "Die Person auf Mieterseite ist als verpflichteter Erbe richtiger Empfänger nach § 564 BGB" proper]
    | .other id => .check "Eigenständige Rechtsgrundlage des außerordentlichen Kündigungsrechts ist bezeichnet" !id.isEmpty
    | .unknown => gap source "Eigenständige gesetzliche Grundlage der außerordentlichen Kündigung"
    | .disputed => fact source "Eigenständige gesetzliche Grundlage der außerordentlichen Kündigung ist streitig" .disputed]

def NoticeReview.analogy (r : NoticeReview) : Guard := .all [
  r.available analogySource,r.timing.scope.withinForProvision .fixedTermSpecialNotice,
  .check "Für die entsprechende Anwendung der Vermietergründe kündigt der Vermieter"
    (r.timing.notice.partyGivingNotice == r.timing.lease.key.landlord),
  match r.route with | .heirOfTenant564 _ => .bottom | _ => .top]

def NoticeReview.regular (r : NoticeReview) : Guard :=
  r.timing.byReceipt regularSource fun received =>
    .all [r.available regularSource,.deny r.timing.scope.furnishedCondition,
      r.timing.monthlyWith 0 regularSource received]

def NoticeReview.furnished (r : NoticeReview) : Guard :=
  r.timing.byReceipt furnishedSource fun received =>
    .all [r.available furnishedSource,r.timing.furnishedWith furnishedSource received]

def NoticeReview.effective (r : NoticeReview) (ordinary : Option LandlordReview := none)
    (eased : Option EasedReview := none) : Guard := .all [
  r.available analogySource,r.timing.notice.meetsWrittenForm r.timing.lease r.timing.asOf,
  .any [r.regular,r.furnished],
  .any [.deny r.analogy,.all [r.analogy,.any [
    match ordinary with
    | some o => .all [.check "Berechtigtes Interesse ist gerade für dieselbe Kündigung geprüft" (sameNotice r.timing o.timing),o.core]
    | none => gap analogySource "Berechtigtes Interesse nach § 573 BGB",
    match eased with
    | some e => .all [.check "Erleichterter Grund ist gerade für dieselbe Kündigung geprüft" (sameNotice r.timing e.timing),e.core]
    | none => gap analogySource "Erleichtertes Kündigungsrecht nach § 573a BGB"]]]]

def NoticeReview.withinCap (r : NoticeReview) (h : ResidentialHardship.Review)
    (p : ResidentialHardship.Procedure) (d : ResidentialHardship.Continuation)
    (ordinary : Option LandlordReview := none) (eased : Option EasedReview := none) : Guard := .all [
  r.effective ordinary eased,
  .check "Härtewiderspruch und Fortsetzung betreffen gerade diese außerordentliche Vermieterkündigung"
    (sameNotice h.context.timing r.timing),
  d.demand h p,
  match d.requestedDuration with
  | .limited last => .check "Die Fortsetzung geht höchstens bis zum ursprünglich vereinbarten Mietablauf"
      ((compare last r.fixed.original.lastDay).isLE)
  | .indefinite => .bottom
  | .unknown => gap hardshipCapSource "Bis zum bestimmten Vertragsablauf begrenzte Dauer"
  | .disputed => fact hardshipCapSource "Dauer der beanspruchten Fortsetzung ist streitig" .disputed]

def NoticeReview.furtherWithinCap (r : NoticeReview) (h : ResidentialHardship.Context)
    (prior : ResidentialHardship.PriorContinuation) (change : ResidentialHardship.ChangedCircumstances)
    (lastDay : Date) (ordinary : Option LandlordReview := none) (eased : Option EasedReview := none) : Guard := .all [
  r.effective ordinary eased,r.timing.scope.withinForProvision .hardshipObjection,
  .check "Frühere Fortsetzung und weiterer Antrag gehören zu dieser außerordentlichen Vermieterkündigung"
    (sameNotice h.timing r.timing && prior.original == h.ref && r.timing.scope.atTime ≤ prior.instrument.atTime),
  change.furtherFixed prior h,
  match prior.duration with
  | .limited oldEnd => .all [
      .check "Der weitere Antrag reicht über die bereits bestimmte Fortsetzungsdauer hinaus"
        ((compare oldEnd lastDay).isLT),
      .check "Die weitere Fortsetzung reicht höchstens bis zum ursprünglich vereinbarten Vertragsablauf"
        ((compare lastDay r.fixed.original.lastDay).isLE)]
  | .indefinite => .bottom
  | .unknown => gap hardshipCapSource "Bestimmter Endtag der früheren befristeten Fortsetzung"
  | .disputed => fact hardshipCapSource "Endtag der früheren befristeten Fortsetzung ist streitig" .disputed]

def NoticeReview.findings (r : NoticeReview) (clause : Option AdverseClause := none) : List (Branch String) :=
  let subject := r.timing.lease.key.subject
  [emit "575a-landlord-rules-correspond" [analogySource] subject
    "Auf diese außerordentliche Vermieterkündigung sind §§ 573 und 573a BGB entsprechend anzuwenden."
    r.analogy,
   emit "575a-ordinary-statutory-period-met" [regularSource] subject
    "Zugang und bezeichneter Monatsablauf wahren die gesetzliche Frist bis zum übernächsten Monat." r.regular,
   emit "575a-furnished-statutory-period-met" [furnishedSource] subject
    "Die Kündigung für erfassten möblierten Wohnraum ging zum Monatsablauf spätestens am 15. zu." r.furnished,
   emit "575a-no-three-month-increase" [noExtraSource] subject
    "Die Dreimonatsverlängerung nach § 573a Abs. 1 Satz 2 BGB findet hier keine Anwendung."
    (r.available noExtraSource)] ++
  clause.toList.map fun a => emit "575a-adverse-agreement-invalid" [noticeProtectionSource] subject
    "Die zum Nachteil des Mieters von § 575a BGB abweichende Vereinbarung ist unwirksam."
    (.all [r.fixed.established noticeProtectionSource,r.timing.scope.withinForProvision .otherFixedTermSpecialRules,
      a.ineffective r.timing.lease r.timing.asOf noticeProtectionSource])

def NoticeReview.capFinding (r : NoticeReview) (h : ResidentialHardship.Review)
    (p : ResidentialHardship.Procedure) (d : ResidentialHardship.Continuation)
    (ordinary : Option LandlordReview := none) (eased : Option EasedReview := none) : Branch String :=
  emit "575a-hardship-continuation-within-contractual-end" [hardshipCapSource]
    r.timing.lease.key.subject "Der Härtewiderspruch kann Fortsetzung bis höchstens zum ursprünglich bestimmten Mietablauf tragen."
    (r.withinCap h p d ordinary eased)

def NoticeReview.furtherCapFinding (r : NoticeReview) (h : ResidentialHardship.Context)
    (prior : ResidentialHardship.PriorContinuation) (change : ResidentialHardship.ChangedCircumstances)
    (lastDay : Date) (ordinary : Option LandlordReview := none) (eased : Option EasedReview := none) : Branch String :=
  emit "575a-further-hardship-continuation-within-contractual-end" [hardshipCapSource]
    r.timing.lease.key.subject "Auch die weitere Fortsetzung nach § 574c reicht höchstens bis zum ursprünglich bestimmten Mietablauf."
    (r.furtherWithinCap h prior change lastDay ordinary eased)

namespace Examples

open LeaseObligationsAndRentReduction (LeaseContext)

private def date (y : Year.Offset) (m : Month.Ordinal) (d : Day.Ordinal) (seconds : Fin 86400 := 0) : Moment :=
  ⟨PlainDate.ofYearMonthDayClip y m d,seconds⟩
private def tick (m : Moment) : Tick := m.tick?.getD 0
private def formed := tick (date 2028 2 11 32400)
private def examined := tick (date 2032 4 1)
private def key : LeaseRef := ⟨"Mietvertrag K62","Hafenstraße 61, Wohnung 8","Naima Barth","Rolf Elmas"⟩
private def endOfLease := (date 2031 12 31).day
private def lease : LeaseContext :=
  ⟨key,⟨"Abschluss K62",formed,.yes⟩,⟨formed,some (tick (date 2032 1 1)),examined,.yes⟩,
    examined,.residential,.yes,.yes,.yes⟩
private def scopeAt (target : Tick) : ResidentialLeaseScope.Review :=
  ⟨lease,target,⟨none,.yes⟩,⟨none,.yes⟩,⟨none,.yes⟩,⟨none,.yes⟩⟩
private def signed : Form.Facts := {declarations := .single {actualDocument := .yes,handwrittenNameSignature := .yes}}
private def doc (ident issuer recipient : String) (received : Moment) : Message :=
  let stamp := tick received
  let issue := stamp - 3600
  ⟨key,formed,⟨ident,issue,.yes⟩,issuer,recipient,.occurred received,
    some (.assessed ⟨ident,recipient,⟨issue,stamp,.yes,.yes⟩,.yes⟩)⟩
private def purpose : Purpose :=
  ⟨"Bedarf D62",key.thing,"Einzug der Tochter nach Ende ihrer befristeten Auslandsabordnung",
    .personal "Ebru Barth" (.family .yes) .yes,.yes⟩
private def workPurpose : Purpose :=
  {purpose with
    id := "Umbau J62"
    concreteCircumstances := "Grundrissänderung und Austausch tragender Teile nach Mietablauf"
    kind := .works (.alteration .yes) .yes .yes}
private def servicePurpose : Purpose :=
  {purpose with
    id := "Hausmeisterdienst KS8"
    concreteCircumstances := "Vermietung an die nächste Hausmeisterkraft des Gebäudeverbunds"
    kind := .service "Hausmeisterdienst KS8" .yes}
private def setup (p : Purpose := purpose) : Setup :=
  let given : GroundNotification := ⟨p.id,doc "Schriftlicher Grund K62" key.landlord key.tenant (date 2028 2 11 32400),signed,.yes⟩
  ⟨scopeAt formed,examined,.yes,endOfLease,[(p,⟨some given,.yes⟩)],.yes⟩
private def lateGround : Setup :=
  let n : GroundNotification := ⟨purpose.id,doc "Schriftlicher Grund K62" key.landlord key.tenant (date 2028 2 12),signed,.no⟩
  {setup with purposes := [(purpose,⟨some n,.yes⟩)]}
private def endedEarly : Setup :=
  {setup with scope := {setup.scope with lease := {lease with
    period := {lease.period with endsBefore := some (tick (date 2031 8 1))}}}}
private def twoGrounds : Setup := {setup with purposes := setup.purposes ++ (setup workPurpose).purposes}
private def cal : Calendar :=
  ⟨"Bremen",.yes,[⟨(date 2031 9 1).day,"Bremen",.no⟩,⟨(date 2031 9 2).day,"Bremen",.no⟩,
    ⟨(date 2031 9 3).day,"Bremen",.no⟩],.originalDay .yes⟩
private def inquiry (d : Moment) : Inquiry :=
  ⟨doc "Auskunftsverlangen A62" key.tenant key.landlord d,purpose.id,.yes,cal⟩
private def timelyInquiry := inquiry (date 2031 9 1)
private def reply (d : Moment) : Reply :=
  ⟨timelyInquiry.communication.made.name,purpose.id,doc "Antwort B28" key.landlord key.tenant d,.yes⟩
private def progress : GroundProgress :=
  ⟨key,formed,purpose.id,⟨"Neuer Nachweis zu Bedarf D62",tick (date 2032 2 13),.yes⟩,
    .delayed (date 2032 2 12) .yes,.yes⟩
private def daughterCeased : GroundProgress := {progress with status := .permanentlyCeased .yes}
private def workSurvives : GroundProgress :=
  {progress with
    purpose := workPurpose.id
    assessed := {progress.assessed with name := "Umbau J62 erneut bestätigt"}
    status := .stillOnTime}
private def workCeased : GroundProgress :=
  {workSurvives with
    assessed := {workSurvives.assessed with name := "Umbau J62 endgültig aufgegeben"}
    status := .permanentlyCeased .yes}
private def foreignWorks : GroundProgress := {workSurvives with lease := {key with contract := "Anderer Mietvertrag"}}
private def clause : AdverseClause := ⟨key,formed,⟨"Nachteilsvereinbarung N62",formed,.yes⟩,.yes,.yes⟩
private def timing (received : Moment) (leaseLastDay : Date) : Timing :=
  let sent := doc "Außerordentliche Kündigung AK62" key.landlord key.tenant received
  ⟨scopeAt (tick received),⟨key,formed,sent.made,key.landlord,key.tenant,.yes,.yes,signed⟩,
    examined,sent.received,sent.access,leaseLastDay,cal⟩
private def ordinary : NoticeReview :=
  ⟨timing (date 2031 9 3) (date 2031 11 30).day,.qualified setup,
    .other "Anderweitiges gesetzliches außerordentliches Kündigungsrecht",.yes⟩
private def furnished : NoticeReview :=
  let base := timing (date 2031 10 15 45123) (date 2031 10 31).day
  let eligible : ResidentialLeaseScope.FurnishedRoom :=
    ⟨⟨key,base.scope.atTime⟩,.yes,.yes,.no,.no⟩
  let atFormation : ResidentialLeaseScope.FurnishedRoom :=
    ⟨⟨key,formed⟩,.yes,.yes,.no,.no⟩
  let s : Setup := {setup with scope := {setup.scope with furnished := ⟨some atFormation,.yes⟩}}
  ⟨{base with scope := {base.scope with furnished := ⟨some eligible,.yes⟩}},.excludedFrom575 s .yes,ordinary.route,.yes⟩
private def eased : EasedReview :=
  ⟨ordinary.timing,.building "Hafenstraße 61" 2 .yes .yes .yes,
    ⟨key,formed,ordinary.timing.notice.made.name,"§ 573a im Zweifamilienhaus"⟩,.yes,.no,.no⟩
private def hardshipContext : ResidentialHardship.Context := ⟨ordinary.timing,.yes,.no⟩
private def hardship : ResidentialHardship.Review :=
  ⟨hardshipContext,⟨hardshipContext.ref,key.tenant,.tenant,.replacementHousing .yes⟩,⟨hardshipContext.ref,[],.yes,.yes⟩⟩
private def procedure : ResidentialHardship.Procedure :=
  let text : Form.DeclarationFacts := {
    readable := .yes, declarantNamed := .yes, declarationOnMedium := .yes,
    personallyAddressed := .yes, sufficientlyAccessibleRetention := .yes, unchangedReproduction := .yes}
  let communication := doc "Härtewiderspruch HA19" key.tenant key.landlord (date 2031 9 29)
  ⟨⟨hardshipContext.ref,communication.made,key.tenant,key.landlord,communication.access,
    communication.received,.text text,.yes⟩,⟨none,.yes⟩,none⟩
private def withinTerm : ResidentialHardship.Continuation :=
  ⟨hardshipContext.ref,.limited endOfLease,.unchanged,.yes,.no⟩
private def previousContinuation : ResidentialHardship.PriorContinuation :=
  ⟨hardshipContext.ref,⟨"Vergleich nach Härtewiderspruch HA19",tick (date 2031 11 25),.yes⟩,
    .agreement,.limited (date 2031 12 15).day,.yes⟩
private def changed : ResidentialHardship.ChangedCircumstances :=
  ⟨hardshipContext.ref,previousContinuation.instrument.name,"Erwartete Überlassung der Ersatzwohnung",
    ⟨"Verzögerung bei der Ersatzwohnung festgestellt",tick (date 2031 12 14),.yes⟩,.no,.yes,.no⟩

set_option maxHeartbeats 29000000
set_option maxRecDepth 24000

theorem written_and_timely_reason_requires_one_of_the_three_legal_purposes :
    setup.qualified.established ∧ (setup workPurpose).qualified.established ∧
    (setup servicePurpose).qualified.established ∧
    lateGround.qualified.established false ∧ lateGround.indefinite.established ∧
    ({setup with purposes := [],recordsComplete := .unknown}.indefinite).established = false ∧
    (setup {workPurpose with kind := .works (.repair .no) .yes .yes}).indefinite.established := by decide

theorem inquiry_and_reply_windows_are_bound_to_the_original_ground_and_access :
    earliestInquiry endOfLease = (date 2031 9 1).day ∧
    ((inquiry (date 2031 8 31)).due setup).established false ∧
    (timelyInquiry.due setup).established ∧
    ((reply (date 2031 10 1 86399)).timely timelyInquiry setup).established ∧
    ((reply (date 2031 10 19)).extensionDays timelyInquiry setup) = some 18 ∧
    (timelyInquiry.due endedEarly).established false ∧
    ((reply (date 2031 10 19)).extends timelyInquiry endedEarly).established false ∧
    ({reply (date 2031 10 19) with purpose := "Anderer Bedarf"}.extensionDays timelyInquiry setup) = none := by decide

theorem delay_cessation_and_burden_keep_the_same_contemporaneous_reason :
    progress.extensionDays setup = some 42 ∧
    (daughterCeased.ceased setup).established ∧
    ({progress with purpose := "Neuer unbekannter Grund"}.ceased setup).established false ∧
    ({progress with status := .delayed (date 2032 2 12) .unknown}.extensionDays setup) = none ∧
    (progress.delayed twoGrounds [workSurvives]).established false ∧
    progress.extensionDays twoGrounds [workCeased] = some 42 ∧
    (daughterCeased.ceased twoGrounds).established = false ∧
    (daughterCeased.ceased twoGrounds).established false = false ∧
    (daughterCeased.ceased twoGrounds [foreignWorks]).established = false ∧
    (daughterCeased.ceased twoGrounds [foreignWorks]).established false = false ∧
    (daughterCeased.ceased {setup with recordsComplete := .no}).established = false ∧
    (daughterCeased.ceased {setup with recordsComplete := .no}).established false = false ∧
    (daughterCeased.ceased twoGrounds [workSurvives]).established false ∧
    (daughterCeased.ceased twoGrounds [workCeased]).established ∧
    (progress.bound setup burdenSource).established := by decide

theorem extraordinary_fixed_term_notice_uses_regular_and_furnished_periods_without_extra_months :
    ordinary.analogy.established ∧ (ordinary.effective none (some eased)).established ∧
    (ordinary.effective).established = false ∧
    ({ordinary with route := .heirOfTenant564 .yes}.effective).established ∧
    furnished.furnished.established ∧ furnished.regular.established false ∧
    furnished.analogy.established false := by decide

theorem hardship_stops_at_the_agreed_fixed_end_and_remains_notice_specific :
    (ordinary.withinCap hardship procedure withinTerm none (some eased)).established ∧
    (ordinary.withinCap hardship procedure {withinTerm with requestedDuration := .limited (date 2032 1 1).day}
      none (some eased)).established false ∧
    (ordinary.withinCap hardship procedure {withinTerm with requestedDuration := .indefinite}
      none (some eased)).established false := by decide

theorem further_hardship_continuation_respects_same_end_and_prior_title :
    (ordinary.furtherWithinCap hardshipContext previousContinuation changed endOfLease none (some eased)).established ∧
    (ordinary.furtherWithinCap hardshipContext previousContinuation changed (date 2032 1 1).day
      none (some eased)).established false ∧
    (ordinary.furtherWithinCap hardshipContext previousContinuation changed (date 2031 12 15).day
      none (some eased)).established false ∧
    (ordinary.furtherWithinCap hardshipContext previousContinuation {changed with instrument := "Anderer Vergleich"}
      endOfLease none (some eased)).established false := by decide

private def demo (id text : String) (results : List (Branch String)) : PackageCase :=
  ⟨"RFT-" ++ id,text,results,some examined,[],[]⟩

def cases : List PackageCase := [
  demo "575-SCHRIFTLICHER-EIGENNUTZUNGSGRUND" "Bei Abschluss liegt dem Mieter die schriftliche Mitteilung über den geplanten Einzug der Tochter vor."
    (setup.findings (some clause)),
  demo "575-WESENTLICHE-BAULICHE-MASSNAHME" "Die Wohnung ist für eine rechtlich zulässige wesentliche bauliche Maßnahme vorgesehen. Eine Fortsetzung würde die Arbeiten erheblich erschweren."
    ((setup workPurpose).findings),
  demo "575-KUENFTIGE-VERMIETUNG-FUER-DIENST" "Der bei Vertragsschluss genannte Grund ist die anschließende Vermietung an eine Person, die den konkret bezeichneten Dienst leisten muss."
    ((setup servicePurpose).findings),
  demo "575-NACHTRAEGLICHER-BEFRISTUNGSGRUND" "Die schriftliche Mitteilung geht erst am Tag nach dem Vertragsschluss zu."
    lateGround.findings,
  demo "575-AUSKUNFT-INNERHALB-MONATSFRIST" "Das Auskunftsverlangen geht genau vier Monate vor Ablauf zu. Die zugeordnete Antwort geht am letzten Tag der Monatsfrist zu."
    (timelyInquiry.findings setup (some (reply (date 2031 10 1 86399)))),
  demo "575-ANTWORT-ACHTZEHN-TAGE-ZU-SPAET" "Die inhaltlich passende Antwort geht dem Mieter 18 Kalendertage verspätet zu."
    (timelyInquiry.findings setup (some (reply (date 2031 10 19)))),
  demo "575-AUSKUNFT-NACH-MIETENDE" "Das Mietverhältnis ist nachweislich vorzeitig zu Ende gegangen. Das Auskunftsverlangen geht erst danach zu."
    (timelyInquiry.findings endedEarly (some (reply (date 2031 10 19)))),
  demo "575-SPAETERER-EINTRITT-DES-GRUNDES" "Der Vermieter weist den späteren Eintritt des ursprünglichen Befristungsgrundes und die Verzögerung um 42 Tage nach."
    (progress.findings setup),
  demo "575-ENDGUELTIGER-WEGFALL-DES-GRUNDES" "Die ursprünglich als Nutzerin vorgesehene Tochter hat dauerhaft anderweitig Wohnraum bezogen."
    (daughterCeased.findings setup),
  demo "575-ZWEITER-GRUND-BESTEHT-FORT" "Die angekündigte Eigennutzung entfällt. Die zweite schon beim Vertragsschluss tragende Baumaßnahme besteht rechtzeitig fort."
    (daughterCeased.findings twoGrounds [workSurvives]),
  demo "575-ZWEITER-GRUND-UNGEKLAERT" "Die angekündigte Eigennutzung entfällt. Die spätere Entwicklung der ebenfalls ursprünglich tragenden Baumaßnahme ist offen."
    (daughterCeased.findings twoGrounds),
  demo "575-UNVOLLSTAENDIGE-AKTE-ZUM-URSPRUNG" "Die angekündigte Eigennutzung entfällt. Eine vollständige Akte zu den beim Vertragsschluss mitgeteilten Gründen fehlt nachweislich."
    (daughterCeased.findings {setup with recordsComplete := .no}),
  demo "575-FREMDER-FORTBESTANDSBELEG" "Die angekündigte Eigennutzung entfällt. Der vorgelegte Nachweis zum zweiten Grund betrifft einen anderen Vertrag."
    (daughterCeased.findings twoGrounds [foreignWorks]),
  demo "575-BEIDE-GRUENDE-ENDGUELTIG-ENTFALLEN" "Die angekündigte Eigennutzung und die ursprünglich ebenfalls tragende Baumaßnahme entfallen beide endgültig."
    (daughterCeased.findings twoGrounds [workCeased]),
  demo "575A-GESETZLICHE-FRIST-UND-ENTSPRECHENDE-GRUENDE" "Das außerordentliche Kündigungsrecht wird zum Ablauf des übernächsten Monats ausgeübt. Die Kündigung beruft sich auf die Voraussetzungen des § 573a."
    (ordinary.findings (some clause)),
  demo "575A-MOEBLIERTER-RAUM" "Bei wirksam befristetem möbliertem Wohnraum geht die außerordentliche Kündigung am 15. für das Monatsende zu."
    furnished.findings,
  demo "575A-ERBE-DES-MIETERS" "Die Kündigung mit gesetzlicher Frist richtet sich an den nach § 564 rechtlich zuständigen Erben des Mieters."
    ({ordinary with route := .heirOfTenant564 .yes}.findings),
  demo "575A-HAERTE-FORTSETZUNG-BIS-VERTRAGSENDE" "Wegen einer rechtlich relevanten Härte verlangt der Mieter Fortsetzung bis zum ursprünglich vereinbarten Ablauf."
    [ordinary.capFinding hardship procedure withinTerm none (some eased)],
  demo "575A-KEINE-FORTSETZUNG-UEBER-VERTRAGSENDE" "Trotz ausreichender Härte geht die begehrte Fortsetzung um einen Tag über den bestimmten Vertragsablauf hinaus."
    [ordinary.capFinding hardship procedure
      {withinTerm with requestedDuration := .limited (date 2032 1 1).day} none (some eased)],
  demo "575A-WEITERE-FORTSETZUNG-BIS-VERTRAGSENDE" "Der für die bisherige Fortsetzungsdauer maßgebliche Einzug ist ausgeblieben. Die weitere Fortsetzung bleibt auf den vereinbarten Vertragsablauf begrenzt."
    [ordinary.furtherCapFinding hardshipContext previousContinuation changed endOfLease none (some eased)]]

end Examples

def package : Package :=
  ⟨"residential-fixed-term","Zeitmietvertrag und gesetzliche Kündigung des befristeten Wohnraums (§§ 575–575a BGB)",Examples.cases⟩

end GermanLegalLean.BGB.ResidentialFixedTerm
