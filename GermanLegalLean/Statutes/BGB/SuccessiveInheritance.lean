import GermanLegalLean.Statutes.BGB.TestamentarySubstitution
import GermanLegalLean.Statutes.BGB.FoundationRecognition

namespace GermanLegalLean.BGB.SuccessiveInheritance

open InheritanceAcceptance (Observed)
open TestamentaryDesignations
open Std.Internal (Rat)

private def successiveId := "bgb.2100.1.successive-appointment"
private def unbornId := "bgb.2101.1.1.unconceived-appointed-as-successive-heir-in-doubt"
private def contraryId := "bgb.2101.1.2.ineffective-if-successive-inheritance-contradicts-intent"
private def corporateId := "bgb.2101.2.1.later-created-legal-person"
private def foundationId := "bgb.2101.2.1.settlor-gift-foundation-fiction-preserved"
private def impliedSubstituteId := "bgb.2102.1.1.successive-appointment-includes-substitute-in-doubt"
private def ambiguousSubstituteId := "bgb.2102.2.1.prefer-substitute-when-roles-are-ambiguous"
private def handoverId := "bgb.2103.1.later-handover-of-estate-implies-successive-appointment"
private def laterStatutoryId := "bgb.2104.1.hypothetical-statutory-heirs-at-specified-event"
private def fiscalExceptionId := "bgb.2104.2.fiscal-heir-excluded"
private def initialStatutoryId := "bgb.2105.1.1.statutory-heirs-as-initial-heirs"
private def identityInitialId := "bgb.2105.2.1.later-event-determines-person"
private def specialInitialId := "bgb.2105.2.1.2101-appointments-use-statutory-initial-heirs"
private def defaultTimeId := "bgb.2106.1.1.initial-heir-death-in-absence-of-specified-trigger"
private def birthTimeId := "bgb.2106.2.1.birth-of-unconceived-successive-heir"
private def creationTimeId := "bgb.2106.2.2.formation-of-legal-person"
private def substitutionRef := "bgb.2096.1.substitute-appointment-for-vacancy"
private def foundationRef := FoundationRecognition.deathFictionSource
private def stateRef := "bgb.1936.1.land-and-residence"
private def federalRef := "bgb.1936.2.federal-residual-heir"
private def capacityRef := "bgb.2108.1.1.capacity-at-successive-succession-reference"
private def effectiveChangeRef := "bgb.2139.1.successive-heir-acquisition-and-end-of-initial-status-reference"

private def fact (label : String) (evidence : Evidence) (refs : List String) : Guard := .fact label evidence refs
private def gap (label : String) (refs : List String) (evidence : Evidence := .unknown) : Guard :=
  fact label (if evidence == .disputed then .disputed else .unknown) refs
private def before (earlier later : Tick) (label : String) (refs : List String) : Guard :=
  if earlier == later then gap (label ++ " · Reihenfolge an gemeinsamer Zeitmarke ist geklärt") refs
  else .check s!"{label}, t={earlier} < t={later}" (earlier < later)
private def occurredBefore (first : Tick) (event : Observed) (label : String) (refs : List String) : Guard :=
  match event.time with
  | some time => before first time label refs
  | none => gap label refs
private def emit (id subject outcome : String) (refs : List String) (guard : Guard)
    (time : Option Tick := none) : Branch String := ⟨id, refs, subject, outcome, guard, time⟩

structure Link where
  testament : String
  estate : String
  clause : String
  position : String
  deriving Repr, BEq

structure Matter where
  gift : Gift
  position : String
  positionQualified : Evidence := .unknown
  deriving Repr

def Matter.link (m : Matter) : Link := ⟨m.gift.will.id, m.gift.estate, m.gift.clause, m.position⟩

def Matter.guard (m : Matter) (refs : List String) : Guard := .all [m.gift.guard refs,
  .check "Der geprüfte Erbteil oder Gesamtnachlass ist bezeichnet" !m.position.isEmpty,
  fact "Geprüfter Ausschnitt gehört zu dieser Anordnung über den bezeichneten Nachlass" m.positionQualified refs]

structure Event where
  link : Link
  id : String
  person : String
  observed : Observed := {}
  legallyIdentified : Evidence := .unknown
  deriving Repr

def Event.bound (e : Event) (m : Matter) (subject id label : String) (refs : List String) : Guard := .all [
  .check "Ereignis gehört derselben Klausel, demselben Ausschnitt und genau der bezeichneten Person an"
    (e.link == m.link && e.person == subject && e.id == id && !e.id.isEmpty),
  fact "Ereignis ist mit der jeweils verlangten rechtlichen Bedeutung festgestellt" e.legallyIdentified refs,
  e.observed.byTime label m.gift.will.review.asOf refs]

inductive SubjectAtOpening where
  | natural (conceivedAtOpening : Evidence)
  | legalEntity (formedAtOpening : Evidence)
  | unclear | disputed
  deriving Repr

inductive FoundationRelation where
  | notWithinFiction (reviewed : Evidence)
  | recorded (foundation : FoundationRecognition.FoundationCase)
  | unclear | disputed
  deriving Repr

structure Candidate where
  link : Link
  name : String
  qualificationAtOpening : Option Tick := none
  status : SubjectAtOpening := .unclear
  assignedToThisAppointment : Evidence := .unknown
  creation : Option Event := none
  foundationRelation : FoundationRelation := .unclear
  deriving Repr

def Candidate.guard (c : Candidate) (m : Matter) (refs : List String) : Guard := .all [
  .check "Die bezeichnete Person und der gewählte Nachlassausschnitt stimmen überein"
    (c.link == m.link && !c.name.isEmpty && c.name != m.gift.will.testator),
  fact "Identität der bereits benannten oder nach dem Testament bestimmbaren Person ist dieser Klausel zugeordnet"
    c.assignedToThisAppointment refs]

def Candidate.datedAtOpening (c : Candidate) (m : Matter) (refs : List String) : Guard := .all [c.guard m refs,
  match c.qualificationAtOpening with
  | some t => .check "Beurteilung der Person erfolgt beim tatsächlichen Erbfall" (t == m.gift.deathAt)
  | none => gap "Der zeitliche Bezug des Personenbefunds auf den tatsächlichen Erbfall ist geklärt" refs]

def Candidate.foundationFiction (c : Candidate) (m : Matter) : Guard :=
  let refs := [foundationId, foundationRef]
  .all [c.guard m refs,
    match c.status with
    | .legalEntity _ => .top
    | .natural _ => .bottom
    | .unclear => gap "Die bedachte Person ist im Ausgangsbefund als Stiftung oder andere juristische Person eingeordnet" refs
    | .disputed => fact "Art der bedachten Person ist streitig" .disputed refs,
    match c.foundationRelation with
    | .notWithinFiction reviewed => if reviewed == .yes then .bottom else
        gap "Das Ausscheiden der Fiktion für eine Zuwendung des Stifters ist geprüft" refs reviewed
    | .recorded f => .all [
        .check "Erblasser ist derselbe Stifter und die Stiftung ist die konkret eingesetzte juristische Person"
          (f.foundation == c.name && f.settlor == m.gift.will.testator && f.asOf == m.gift.will.review.asOf),
        f.recognition,
        f.recognised.guard "Wirksame Anerkennung der konkret bedachten Stiftung" refs fun recognition => .all [
          f.settlorDeath.guard "Tatsächlicher Tod des Stifters" refs fun death => .all [
            death.observed recognition.atTime "Tod des Stifters bis zur Anerkennung" refs,
            .check "Tod des Stifters ist derselbe tatsächliche Erbfall" (death.atTime == m.gift.deathAt),
            before death.atTime recognition.atTime "Anerkennung liegt nach dem Tod des Stifters" refs],
          match c.creation with
          | none => .top
          | some formation => match formation.observed.time with
            | some t => if formation.link == m.link && formation.person == c.name && formation.observed.occurred == .yes &&
                  formation.legallyIdentified == .yes && t != recognition.atTime then
                fact "Tatsächlich bezeugte Stiftungserrichtung und wirksame Anerkennung tragen verschiedene Zeitpunkte" .disputed refs
              else .top
            | none => .top],
        fact "Die geprüfte Zuwendung stammt gerade von diesem Stifter" f.founderGiftInQuestion refs]
    | .unclear => gap "Schutz der Zuwendung nach § 80 Abs. 2 Satz 2 ist für diese Person und Klausel geklärt" refs
    | .disputed => fact "Anwendung der Stiftungsfiktion auf die Zuwendung ist streitig" .disputed refs]

def Candidate.actualCreation (c : Candidate) (m : Matter) (id label : String) (refs : List String) : Guard :=
  match c.creation with
  | some e => .all [e.bound m c.name id label refs,
      occurredBefore m.gift.deathAt e.observed "Der Vorgang liegt nach dem tatsächlichen Erbfall" refs]
  | none => gap (label ++ " · Rechtsereignis dieser Person ist festgestellt") refs

def Candidate.consistentLateStatus (c : Candidate) (m : Matter) (id : String) (refs : List String) : Guard :=
  match c.creation with
  | some e => match e.observed.time with
    | some t => if e.link == m.link && e.person == c.name && e.id == id && e.observed.occurred == .yes &&
          e.legallyIdentified == .yes && t ≤ m.gift.deathAt then
        fact "Der dokumentierte frühere Vorgang widerspricht dem eingegebenen späten Personenstatus" .disputed refs
      else .top
    | none => .top
  | none => .top

def Candidate.unconceived (c : Candidate) (m : Matter) : Guard :=
  let refs := [unbornId, contraryId]
  .all [c.datedAtOpening m refs, match c.status with
    | .natural conceived => .all [
        .deny (fact "Die natürliche Person war beim tatsächlichen Erbfall bereits gezeugt" conceived refs),
        c.consistentLateStatus m "Lebendgeburt" refs]
    | .legalEntity _ => .bottom
    | .unclear => gap "Natürliche Person und deren Zeugungsstatus sind beim Erbfall eingeordnet" refs
    | .disputed => fact "Rechtlich erheblicher Personenstatus beim Erbfall ist streitig" .disputed refs]

def Candidate.lateEntity (c : Candidate) (m : Matter) : Guard :=
  let refs := [corporateId, foundationId]
  .all [c.datedAtOpening m refs, match c.status with
    | .legalEntity formed => .all [
        .deny (fact "Die juristische Person war beim tatsächlichen Erbfall schon entstanden" formed refs),
        c.consistentLateStatus m "Entstehung" refs, .deny (c.foundationFiction m)]
    | .natural _ => .bottom
    | .unclear => gap "Juristische Person und deren Bestehen beim Erbfall sind eingeordnet" refs
    | .disputed => fact "Rechtlich erheblicher Personenstatus beim Erbfall ist streitig" .disputed refs]

inductive InitialDesignation where
  | named (person appointmentClause : String) (identified : Evidence)
  | leftUnspecified (checked : Evidence)
  | unclear | disputed
  deriving Repr

inductive LaterDesignation where
  | named (candidate : Candidate)
  | identityByLaterEvent (description : String) (identified : Evidence)
  | leftUnspecified (checked : Evidence)
  | unclear | disputed
  deriving Repr

inductive EndRule where
  | specified (id subject : String) (legallyApplicable : Evidence)
  | leftUnspecified (checked : Evidence)
  | unclear | disputed
  deriving Repr

inductive Wording where
  | laterEstateHandover (recipient : String) (checked : Evidence)
  | firstOnlyUntilEvent (checked : Evidence)
  | laterOnlyFromEvent (checked : Evidence)
  | other
  | unclear | disputed
  deriving Repr

structure Intent where
  expresslySuccessive : Evidence := .unknown
  excludesSuccessive : Evidence := .unknown
  ambiguousBetweenSubstituteAndSuccessor : Evidence := .unknown
  excludesImpliedReplacement : Evidence := .unknown
  deriving Repr

structure Arrangement where
  matter : Matter
  first : InitialDesignation := .unclear
  later : LaterDesignation := .unclear
  timing : EndRule := .unclear
  wording : Wording := .unclear
  intent : Intent := {}
  deriving Repr

def Arrangement.candidate (a : Arrangement) : Option Candidate := match a.later with
  | .named c => some c
  | _ => none

def Arrangement.hasNamedInitial (a : Arrangement) (refs : List String) : Guard := match a.first with
  | .named person clause checked => .all [
      .check "Vorerbe und seine Einsetzungsklausel sind bezeichnet" (!person.isEmpty && !clause.isEmpty && person != a.matter.gift.will.testator &&
        a.candidate.all (·.name != person)),
      fact "Dieser Erbe ist in dieser Stellung vorweg bestimmt" checked refs]
  | .leftUnspecified checked => .deny (fact "Das Fehlen eines ausdrücklich bestimmten Erben für die erste Stufe ist festgestellt" checked refs)
  | .unclear => gap "Ein namentlich oder anderweitig fest bezeichneter erster Erbe ist bestimmt" refs
  | .disputed => fact "Ausdrückliche Bestimmung des ersten Erben ist streitig" .disputed refs

def Arrangement.omitsInitial (a : Arrangement) (refs : List String) : Guard := match a.first with
  | .leftUnspecified checked => fact "Die Verfügung legt keine Person für die erste Stufe fest" checked refs
  | .named _ _ checked => .deny (fact "Der Erblasser hat selbst den ersten Erben festgelegt" checked refs)
  | .unclear => gap "Ob ein Erbe für die erste Stufe bestimmt wurde, ist geklärt" refs
  | .disputed => fact "Ausdrückliche Bestimmung des ersten Erben ist streitig" .disputed refs

def Arrangement.omitsLater (a : Arrangement) (refs : List String) : Guard := match a.later with
  | .leftUnspecified checked => fact "Die Verfügung legt keine Person für die nachfolgende Stufe fest" checked refs
  | .named c => .deny (c.guard a.matter refs)
  | .identityByLaterEvent _ checked => .deny (fact "Die Verfügung bestimmt einen späteren Vorgang zur Identifikation des Erben" checked refs)
  | .unclear => gap "Ob ein Nacherbe bestimmt wurde, ist geklärt" refs
  | .disputed => fact "Bestimmung eines Nacherben ist streitig" .disputed refs

def Arrangement.namedLater (a : Arrangement) (refs : List String) : Guard := match a.later with
  | .named c => c.guard a.matter refs
  | .identityByLaterEvent description verified => .all [
      .check "Der spätere personenauswählende Vorgang ist bezeichnet" !description.isEmpty,
      fact "Letztwillig angeordnet ist die Bestimmung der Person durch genau den nach dem Erbfall eintretenden Vorgang" verified refs]
  | .leftUnspecified checked => .deny (fact "Ein von der Verfügung selbst bestimmter Nacherbe fehlt" checked refs)
  | .unclear => gap "Ausdrücklich vorgesehener oder bestimmbarer Nacherbe ist geklärt" refs
  | .disputed => fact "Bezeichnung eines Nacherben ist streitig" .disputed refs

def Arrangement.precluded (a : Arrangement) (refs : List String) : Guard :=
  fact "Nacherbfolge widerspricht in diesem Verfügungsausschnitt dem ermittelten Willen des Erblassers"
    a.intent.excludesSuccessive refs

def Arrangement.roleDoubt (a : Arrangement) : Guard := .all [a.matter.guard [ambiguousSubstituteId],
  a.namedLater [ambiguousSubstituteId], a.matter.gift.inDoubt [ambiguousSubstituteId],
  .deny (fact "Die Nacherbenstellung ist ausdrücklich und eindeutig angeordnet" a.intent.expresslySuccessive [ambiguousSubstituteId]),
  fact "Nach Auslegung bleibt gerade die Wahl zwischen Ersatzerben- und Nacherbenstellung offen"
    a.intent.ambiguousBetweenSubstituteAndSuccessor [ambiguousSubstituteId]]

def Arrangement.explicit (a : Arrangement) : Guard := .all [a.matter.guard [successiveId],
  a.namedLater [successiveId], .any [a.hasNamedInitial [successiveId], a.omitsInitial [successiveId]],
  fact "Die ausgewählte Verfügung setzt eine Person als Erben für die Zeit nach der Erbenstellung einer anderen Person ein"
    a.intent.expresslySuccessive [successiveId], .deny (a.precluded [successiveId])]

def Arrangement.specialStatus (a : Arrangement) (corporate : Bool) : Guard :=
  let refs := if corporate then [corporateId, foundationId] else [unbornId]
  .all [a.matter.guard refs, match a.later with
    | .named c => if corporate then c.lateEntity a.matter else c.unconceived a.matter
    | .leftUnspecified _ | .identityByLaterEvent _ _ => .bottom
    | .unclear => gap "Die Erbeinsetzung ist genau einer für § 2101 beurteilten Person zugeordnet" refs
    | .disputed => fact "Zuordnung der Erbeinsetzung zur Person ist streitig" .disputed refs]

def Arrangement.specialPresumption (a : Arrangement) (corporate : Bool) : Guard :=
  let refs := if corporate then [corporateId] else [unbornId]
  .all [a.specialStatus corporate, a.matter.gift.inDoubt refs, .deny (a.precluded refs), .deny a.roleDoubt]

def Arrangement.contraryAvoidsAppointment (a : Arrangement) : Guard := .all [
  .any [a.specialStatus false, a.specialStatus true], a.precluded [contraryId, corporateId]]

def Arrangement.selectedTrigger (a : Arrangement) (refs : List String) : Guard := match a.timing with
  | .specified id subject checked => .all [.check "Der angeordnete Zeitpunkt oder das Ereignis ist bezeichnet"
      (!id.isEmpty && !subject.isEmpty),
      fact "Der bezeichnete Zeitpunkt oder das Ereignis ist der für diese Nachlassposition maßgebliche Auslöser" checked refs]
  | .leftUnspecified checked => .deny (fact "Die Verfügung hat keinen späteren Zeitpunkt und kein späteres Ereignis angegeben" checked refs)
  | .unclear => gap "Maßgebende zeitliche Anordnung des Erblassers ist geklärt" refs
  | .disputed => fact "Maßgebende zeitliche Anordnung des Erblassers ist streitig" .disputed refs

def Arrangement.handover (a : Arrangement) : Guard :=
  let refs := [handoverId]
  .all [a.matter.guard refs, .any [a.hasNamedInitial refs, a.omitsInitial refs],
    a.selectedTrigger refs, .deny (a.precluded refs), .deny a.roleDoubt,
    match a.wording with
    | .laterEstateHandover recipient checked => .all [
        fact "Testament verlangt die spätere Herausgabe gerade der Erbschaft oder des ausgewiesenen Erbteils" checked refs,
        match a.candidate with
        | some c => .all [c.guard a.matter refs, .check "Herausgabe und Erbeinsetzung betreffen denselben Empfänger" (recipient == c.name)]
        | none => gap "Der Empfänger der Herausgabe ist der bezeichneten letztwilligen Klausel zugeordnet" refs]
    | .unclear => gap "Inhalt der Anordnung über eine spätere Herausgabe ist geklärt" refs
    | .disputed => fact "Anordnung über eine spätere Herausgabe ist streitig" .disputed refs
    | _ => .bottom]

def Arrangement.firstLimited (a : Arrangement) : Guard :=
  let refs := [laterStatutoryId]
  .all [a.matter.guard refs, .any [a.hasNamedInitial refs, a.omitsInitial refs],
    a.omitsLater refs, a.selectedTrigger refs, .deny (a.precluded refs),
    match a.wording with
    | .firstOnlyUntilEvent verified => fact "Nach der Klausel endet gerade die Erbenstellung beim ausgewiesenen Zeitpunkt oder Ereignis" verified refs
    | .unclear => gap "Ob die erste Erbenstellung nach der Klausel zeitlich endet, ist geklärt" refs
    | .disputed => fact "Zeitliche Begrenzung der ersten Erbenstellung ist streitig" .disputed refs
    | _ => .bottom]

def Arrangement.laterFromEvent (a : Arrangement) : Guard :=
  let refs := [initialStatutoryId]
  .all [a.matter.guard refs, a.namedLater refs, a.omitsInitial refs, a.selectedTrigger refs, .deny (a.precluded refs), .deny a.roleDoubt,
    match a.wording with
    | .laterOnlyFromEvent verified => fact "Nach der Klausel erhält der Eingesetzte die Erbschaft erst beim bezeichneten Zeitpunkt oder Ereignis" verified refs
    | .laterEstateHandover _ _ => a.handover
    | .unclear => gap "Eine erst später wirksame Anordnung über den Erbteil ist geklärt" refs
    | .disputed => fact "Anordnung über den späten Erwerb ist streitig" .disputed refs
    | _ => .bottom]

def Arrangement.identityByLaterEvent (a : Arrangement) : Guard :=
  let refs := [identityInitialId]
  .all [a.matter.guard refs, a.omitsInitial refs, .deny (a.precluded refs), .deny a.roleDoubt,
    match a.later with
    | .identityByLaterEvent description verified => .all [
        .check "Ereignis zur späteren Identitätsbestimmung ist konkret bezeichnet" !description.isEmpty,
        fact "Der nach dem Erbfall eintretende Vorgang soll nach der Klausel die Person des Erben bestimmen" verified refs]
    | .unclear => gap "Spätere Identitätsbestimmung durch testamentarisch bezeichneten Vorgang ist geklärt" refs
    | .disputed => fact "Einsetzung durch spätere Identitätsbestimmung ist streitig" .disputed refs
    | _ => .bottom]

def Arrangement.specialNeedsInitial (a : Arrangement) : Guard := .all [a.omitsInitial [specialInitialId],
  .any [a.specialPresumption false, a.specialPresumption true]]

def Arrangement.regularSuccessive (a : Arrangement) : Guard :=
  .any [a.explicit, a.handover, a.firstLimited, a.laterFromEvent, a.identityByLaterEvent]

def Arrangement.asSuccessive (a : Arrangement) : Guard :=
  .any [a.regularSuccessive, a.specialPresumption false, a.specialPresumption true]

def Arrangement.includesReplacement (a : Arrangement) : Guard := .all [
  a.asSuccessive, a.namedLater [impliedSubstituteId], a.matter.gift.inDoubt [impliedSubstituteId],
  .deny (fact "Eine zusätzliche Ersatzberufung ist für diese Nacherbeneinsetzung ausdrücklich oder durch Auslegung ausgeschlossen"
    a.intent.excludesImpliedReplacement [impliedSubstituteId])]

def Arrangement.observedTrigger (a : Arrangement) (event : Option Event) (refs : List String) : Guard := .all [
  a.selectedTrigger refs,
  match a.timing, event with
  | .specified id subject _, some e => .all [
      e.bound a.matter subject id "Eintritt des testamentarisch bestimmten Auslösers" refs,
      occurredBefore a.matter.gift.deathAt e.observed "Bestimmter Auslöser liegt nach dem tatsächlichen Erbfall" refs]
  | _, _ => gap "Der für diesen Nachlassausschnitt bestimmte Auslöser ist eingetreten" refs]

inductive StatutoryRole where
  | privateHeir | fiscus | unclear | disputed
  deriving Repr, BEq

structure Roster where
  snapshot : StatutoryDesignation.Snapshot
  classifications : List (String × StatutoryRole)
  deriving Repr

def Roster.shareOf (r : Roster) (person : String) : Rat :=
  IntestateSuccession.shareSum ((r.snapshot.lines.map (·.share)).filter (·.person == person))

def Roster.role (r : Roster) (person : String) : StatutoryRole :=
  match (r.classifications.filter (·.1 == person)).map (·.2) with
  | [role] => role
  | [] => .unclear
  | _ => .disputed

def Roster.roleVerified (r : Roster) (person : String) (role : StatutoryRole) (refs : List String) : Guard :=
  fact s!"Gesetzliche Stellung der konkret bezeichneten Person {person} ist für diesen Bezugszeitpunkt eingeordnet"
    (match r.role person with
    | .unclear => .unknown | .disputed => .disputed
    | actual => if actual == role then .yes else .no) refs

def Roster.reviewed (r : Roster) (m : Matter) (kind : Timing.Kind) (time : Option Tick) (refs : List String) : Guard :=
  let frame : Timing.Frame := ⟨kind, time, .top⟩
  let persons := (r.snapshot.lines.map (·.share.person)).eraseDups
  .all [
    match time with
    | none => gap "Der tatsächliche oder hypothetische Bezugszeitpunkt der Quotenberechnung ist bestimmt" refs
    | some _ => .check "Erbenliste betrifft denselben Erblasser, Nachlass und genau diesen tatsächlichen oder hypothetischen Bezugszeitpunkt"
        (r.snapshot.matches m.gift frame),
    r.snapshot.guards refs,
    .all (persons.map fun name => .any [r.roleVerified name .privateHeir refs, r.roleVerified name .fiscus refs]),
    if persons.length > 1 && persons.any (fun name => r.role name == .fiscus) then
      fact "Die Erbenliste nennt den Fiskus nach § 1936 zusammen mit weiteren gesetzlichen Erben" .disputed (refs ++ [stateRef, federalRef])
    else .top]

structure LegalHeirs where
  arrangement : Arrangement
  trigger : Option Event := none
  atActualOpening : Option Roster := none
  atHypotheticalDeath : Option Roster := none
  deriving Repr

def LegalHeirs.statutoryInitial (f : LegalHeirs) : Guard :=
  .any [f.arrangement.laterFromEvent, f.arrangement.identityByLaterEvent, f.arrangement.specialNeedsInitial]

def LegalHeirs.initialShare (f : LegalHeirs) (person : String) : Guard :=
  let refs := [initialStatutoryId, identityInitialId, specialInitialId]
  let m := f.arrangement.matter
  .all [f.statutoryInitial, match f.atActualOpening with
    | some r => .all [r.reviewed m .atDeath (some m.gift.deathAt) refs,
        .check "Person hat eine positive Quote unter den gesetzlich berufenen Vorerben" (0 < r.shareOf person)]
    | none => gap "Vollständiger Kreis der gesetzlichen Erben beim tatsächlichen Erbfall ist für diese Position geprüft" refs]

def LegalHeirs.laterRoster (f : LegalHeirs) : Guard :=
  let refs := [laterStatutoryId, fiscalExceptionId]
  .all [f.arrangement.firstLimited, f.arrangement.observedTrigger f.trigger refs,
    match f.atHypotheticalDeath with
    | some r => r.reviewed f.arrangement.matter .hypotheticalAtTrigger (f.trigger.bind (·.observed.time)) refs
    | none => gap "Gesetzliche Erben im ausdrücklich nur hypothetischen Todeszeitpunkt sind vollständig festgestellt" refs]

def LegalHeirs.laterShare (f : LegalHeirs) (person : String) : Guard :=
  let refs := [laterStatutoryId, fiscalExceptionId]
  .all [f.laterRoster, match f.atHypotheticalDeath with
    | some r => .all [.check "Person hat eine positive Quote in der hypothetischen gesetzlichen Erbfolge" (0 < r.shareOf person),
        r.roleVerified person .privateHeir refs]
    | none => gap "Person ist in der vollständigen hypothetischen Erbenliste erfasst" refs]

def LegalHeirs.fiscExcluded (f : LegalHeirs) (person : String) : Guard :=
  .all [f.laterRoster, match f.atHypotheticalDeath with
    | some r => .all [r.roleVerified person .fiscus [fiscalExceptionId],
        .check "Person wäre gesetzlicher Fiskalerbe im hypothetischen Bezugszeitpunkt" (0 < r.shareOf person)]
    | none => gap "Hypothetische Fiskalerbschaft ist geprüft" [fiscalExceptionId]]

def LegalHeirs.findings (f : LegalHeirs) : List (Branch String) :=
  let m := f.arrangement.matter
  let time := f.trigger.bind (·.observed.time)
  let refs := [initialStatutoryId, identityInitialId, specialInitialId]
  let initial := f.atActualOpening.elim [] fun r =>
    ((r.snapshot.lines.map (·.share.person)).eraseDups.zipIdx).map fun (person, i) =>
      emit s!"2105-initial-statutory-share-{i}" person
        s!"Die Person ist beim tatsächlichen Erbfall mit der gesetzlich bestimmten relativen Quote {r.shareOf person} als Vorerbe berufen."
        refs (f.initialShare person) (some m.gift.deathAt)
  let later := f.atHypotheticalDeath.elim [] fun r =>
    ((r.snapshot.lines.map (·.share.person)).eraseDups.zipIdx).flatMap fun (person, i) =>
      [emit s!"2104-successive-statutory-share-{i}" person
        s!"Als nach der hypothetischen Erbfolge zum angeordneten Zeitpunkt berufen gilt die Person mit der relativen Quote {r.shareOf person}."
        [laterStatutoryId, fiscalExceptionId] (f.laterShare person) time,
       emit s!"2104-fiscal-heir-excluded-{i}" person
        "Der nach dem gesetzlichen Vergleichsbefund allein berufene Fiskus gehört für § 2104 nicht zum Kreis der Nacherben."
        [fiscalExceptionId, stateRef, federalRef] (f.fiscExcluded person) time]
  [emit "2104-later-statutory-heirs-identified-at-hypothetical-death" m.position
      "Die gesetzliche Vergleichserbfolge bezieht sich auf den angeordneten späteren Zeitpunkt. Der tatsächliche Erbfall behält sein eigenes Datum."
      [laterStatutoryId] f.laterRoster time,
   emit "2105-1-statutory-heirs-designated-for-first-phase" m.position
      "Die gesetzlichen Erben zum tatsächlichen Erbfall sind als Vorerben berufen. Die Auswahl der einzelnen Personen erfordert den Erbenbefund dieses Zeitpunkts."
      [initialStatutoryId] f.arrangement.laterFromEvent (some m.gift.deathAt),
   emit "2105-2-statutory-first-phase-for-later-identity" m.position
      "Die gesetzlichen Erben des Erblassers sind Vorerben, weil erst der bezeichnete spätere Vorgang die Person des eingesetzten Erben bestimmt."
      [identityInitialId] f.arrangement.identityByLaterEvent (some m.gift.deathAt),
   emit "2105-2-statutory-first-phase-for-2101-appointment" m.position
      "Bei nach § 2101 als Nacherben berufener Person sind die gesetzlichen Erben des Erblassers Vorerben."
      [specialInitialId, unbornId, corporateId] f.arrangement.specialNeedsInitial (some m.gift.deathAt)] ++ initial ++ later

namespace Replacement

private abbrev PriorFacts := TestamentarySubstitution.Substitute.Facts

private def attachments (a : Arrangement) (s : PriorFacts) : Guard :=
  let refs := [substitutionRef, impliedSubstituteId, ambiguousSubstituteId]
  let slot := s.appointment.slot
  .all [a.matter.guard refs, slot.scope refs, s.vacancy.qualified refs,
    .check "Ersatzakte und erste testamentarische Stellung sind demselben Ausschnitt und Vorgang zugeordnet"
      (a.matter.position == slot.origClause && s.matches s.vacancy),
    match a.first, a.candidate with
    | .named p clause checked, some c => .all [
        .check "Ersatz- und Nacherbenfrage betreffen dieselbe ausgewiesene erste und spätere Person und dieselbe Erbanordnung"
          (slot.identifies a.matter.gift p clause s.vacancy.slot.group && s.appointment.recipient == c.name &&
            c.link == a.matter.link && s.appointment.clause == a.matter.gift.clause),
        fact "Die bezeichnete Person ist ausdrücklich für die erste Stufe bestimmt" checked refs]
    | .leftUnspecified _, _ => gap "Der Ersatzanschluss für einen gesetzlichen Vorerben erfordert eine rechtlich zugeordnete erste Stellung" refs
    | _, _ => gap "Ausdrückliche erste und spätere Einsetzung sind demselben Ausschnitt zugeordnet" refs]

def linkedRole (a : Arrangement) (s : PriorFacts) : Option TestamentarySubstitution.Substitute.Role :=
  if !(attachments a s).established then none
  else if a.roleDoubt.established then some .substitute
  else if a.includesReplacement.established then some .expressSubstituteAndSuccessiveHeir
  else none

def applyToSubstitution (a : Arrangement) (s : PriorFacts) : Option PriorFacts := do
  let role ← linkedRole a s
  return { s with appointment := { s.appointment with role, legallyAppointedInThisRole := .yes } }

theorem preservesActualVacancyAndQualifiedCapacity (a : Arrangement) (s result : PriorFacts)
    (h : applyToSubstitution a s = some result) : result.vacancy = s.vacancy ∧ result.qualification = s.qualification := by
  cases hr : linkedRole a s with
  | none => simp [applyToSubstitution, hr] at h
  | some role => simp [applyToSubstitution, hr] at h
                 cases h
                 exact ⟨rfl, rfl⟩

def finding (a : Arrangement) (s : PriorFacts) : Branch String :=
  let refs := [substitutionRef, impliedSubstituteId, ambiguousSubstituteId]
  emit "2102-2096-replacement-right-on-the-identified-vacancy" s.appointment.recipient
    "Die nach § 2102 eingeordnete Ersatzberufung trägt im konkret geprüften Wegfall die Stellung als Ersatzerbe."
    refs
    (match applyToSubstitution a s with
     | some adjusted => adjusted.coveredRight
     | none => .all [attachments a s, .any [a.includesReplacement, a.roleDoubt],
         gap "Vollständige Ersatzakte zur so eingeordneten Berufung ist zugeordnet" refs])
    s.vacancy.happened.time

end Replacement

inductive ClockKind where
  | specified | deathOfInitial | birth | formation
  deriving Repr, BEq

structure Holding where
  link : Link
  initialPerson : String
  acquired : Observed := {}
  acquiredExactlyThisPosition : Evidence := .unknown
  deriving Repr

structure LaterCapacity where
  link : Link
  person : String
  asOfEvent : Option Tick := none
  legallyDeterminedCapacity : Evidence := .unknown
  remainingEligibility : Evidence := .unknown
  deriving Repr

structure TimingFacts where
  legal : LegalHeirs
  initial : Option Holding := none
  deathOfInitial : Option Event := none
  identification : Option Event := none
  acquiredByLater : Option LaterCapacity := none
  deriving Repr

def TimingFacts.actualFirstHolding (f : TimingFacts) (refs : List String) : Guard :=
  let a := f.legal.arrangement
  let m := a.matter
  match f.initial with
  | none => gap "Vorangegangener Erwerb der bezeichneten Erbenstellung beim tatsächlichen Erbfall ist geprüft" refs
  | some h => .all [
      .check "Erste erworbene Erbenstellung und ausgewählter Nachlassausschnitt stimmen überein"
        (h.link == m.link && !h.initialPerson.isEmpty && h.initialPerson != m.gift.will.testator),
      h.acquired.byTime "Erster Erwerb der ausgewählten Erbenstellung" m.gift.will.review.asOf refs,
      match h.acquired.time with
      | some atTime => .check "Der geprüfte Ersterwerb liegt beim tatsächlichen Erbfall" (atTime == m.gift.deathAt)
      | none => gap "Erwerb der geprüften ersten Erbenstellung fällt auf den tatsächlichen Erbfall" refs,
      fact "Person erwarb genau diese rechtlich bezeichnete erste Erbenstellung" h.acquiredExactlyThisPosition refs,
      match a.first with
      | .named person _ _ => .all [a.hasNamedInitial refs,
          .check "Erwerb ist gerade dem eingesetzten Vorerben zugeordnet" (person == h.initialPerson)]
      | .leftUnspecified _ => f.legal.initialShare h.initialPerson
      | .unclear => gap "Einsetzungsgrund des bezeichneten ersten Erben ist geklärt" refs
      | .disputed => fact "Einsetzungsgrund des bezeichneten ersten Erben ist streitig" .disputed refs]

private def Event.timeIfBound (e : Event) (m : Matter) (subject id source : String) : Option Tick :=
  if (e.bound m subject id "Identifizierter Zeitpunkt" [source]).established then e.observed.time else none

def TimingFacts.moment (f : TimingFacts) (kind : ClockKind) : Option Tick :=
  let a := f.legal.arrangement
  match kind with
  | .specified => match a.timing with
    | .specified id subject _ => f.legal.trigger.bind (·.timeIfBound a.matter subject id successiveId)
    | _ => none
  | .deathOfInitial => f.initial.bind fun first =>
    f.deathOfInitial.bind (·.timeIfBound a.matter first.initialPerson "Tod des Vorerben" defaultTimeId)
  | .birth => a.candidate.bind fun c =>
    c.creation.bind (·.timeIfBound a.matter c.name "Lebendgeburt" birthTimeId)
  | .formation => a.candidate.bind fun c =>
    c.creation.bind (·.timeIfBound a.matter c.name "Entstehung" creationTimeId)

def TimingFacts.explicitlyTimed (f : TimingFacts) : Guard :=
  let a := f.legal.arrangement
  let refs := [successiveId, defaultTimeId]
  .all [a.regularSuccessive, a.observedTrigger f.legal.trigger refs, f.actualFirstHolding refs,
    .deny (.any [a.specialPresumption false, a.specialPresumption true])]

def TimingFacts.defaultDeath (f : TimingFacts) : Guard :=
  let a := f.legal.arrangement
  let refs := [defaultTimeId]
  .all [a.regularSuccessive, f.actualFirstHolding refs,
    match a.timing with
    | .leftUnspecified checked => fact "Für diese Nacherbfolge ist weder ein Zeitpunkt noch ein Ereignis bestimmt" checked refs
    | .specified _ _ checked => .deny (fact "Für die Nacherbfolge ist ein bestimmter Zeitpunkt oder ein Ereignis angeordnet" checked refs)
    | .unclear => gap "Ob der Erblasser einen späteren Eintritt bestimmt hat, ist geklärt" refs
    | .disputed => fact "Zeitbestimmung des Erblassers ist streitig" .disputed refs,
    .deny (.any [a.specialPresumption false, a.specialPresumption true]),
    match f.initial, f.deathOfInitial with
    | some first, some death => .all [death.bound a.matter first.initialPerson "Tod des Vorerben"
        "Tatsächlicher Tod genau des Vorerben dieser Nachlassposition" refs,
        occurredBefore a.matter.gift.deathAt death.observed "Der Tod des Vorerben liegt nach dem Erbfall des Erblassers" refs]
    | _, _ => gap "Tod des für diese Erbenstellung bestimmten Vorerben ist festgestellt" refs]

def TimingFacts.specialEvent (f : TimingFacts) (corporate : Bool) : Guard :=
  let a := f.legal.arrangement
  let refs := if corporate then [creationTimeId, corporateId] else [birthTimeId, unbornId]
  .all [a.specialPresumption corporate, f.actualFirstHolding refs,
    match a.timing with
    | .leftUnspecified checked => fact "Kein abweichender Eintritt ist für denselben Ausschnitt bestimmt" checked refs
    | .disputed => fact "Verhältnis des gesetzlichen Zeitpunkts zu einer abweichenden Anordnung ist streitig" .disputed refs
    | _ => gap "Verhältnis des gesetzlichen Zeitpunkts zu einer weiteren möglichen Anordnung ist rechtlich geklärt" refs,
    match a.candidate with
    | some c => c.actualCreation a.matter (if corporate then "Entstehung" else "Lebendgeburt")
        (if corporate then "Rechtlich erhebliche Entstehung der juristischen Person" else "Tatsächliche Lebendgeburt der eingesetzten Person") refs
    | none => gap "Das besondere Eintrittsereignis gehört derselben eingesetzten Person" refs]

def TimingFacts.path (f : TimingFacts) (kind : ClockKind) : Guard := match kind with
  | .specified => f.explicitlyTimed
  | .deathOfInitial => f.defaultDeath
  | .birth => f.specialEvent false
  | .formation => f.specialEvent true

def TimingFacts.designatesLater (f : TimingFacts) (person : String) (time : Option Tick) (refs : List String) : Guard :=
  let a := f.legal.arrangement
  match a.later with
  | .named c => .all [c.guard a.matter refs, .check "Anfall wird für genau die eingesetzte spätere Person geprüft" (c.name == person)]
  | .leftUnspecified _ => f.legal.laterShare person
  | .identityByLaterEvent id checked => .all [
      fact "Die Verfügung weist den bezeichneten späteren Vorgang zur Bestimmung des Erben aus" checked refs,
      match f.identification with
      | some event => .all [event.bound a.matter person id "Erbe wurde durch den bezeichneten späteren Vorgang bestimmt" refs,
          occurredBefore a.matter.gift.deathAt event.observed "Bestimmung der Person liegt nach dem tatsächlichen Erbfall" refs,
          match event.observed.time, time with
          | some namedAt, some fallAt => .check "Die spätere Person ist beim Eintritt der Nacherbfolge bestimmt" (namedAt ≤ fallAt)
          | _, _ => gap "Zeit der Personenbestimmung im Verhältnis zum Nacherbfall ist geklärt" refs]
      | none => gap "Rechtlich maßgebliche Identifizierung der später bestimmten Person ist gesondert geprüft" refs]
  | .unclear => gap "Die als späterer Erbe bezeichnete Person ist identifiziert" refs
  | .disputed => fact "Zuordnung der späteren Erbenstellung ist streitig" .disputed refs

def TimingFacts.acquisition (f : TimingFacts) (kind : ClockKind) : Guard :=
  let refs := [capacityRef, effectiveChangeRef]
  .all [f.path kind, match f.acquiredByLater with
    | some c => .all [f.designatesLater c.person (f.moment kind) refs,
        .check "Weitere Rechtsbefunde betreffen dieselbe Person und genau dieselbe Nachlassposition"
          (c.link == f.legal.arrangement.matter.link && !c.person.isEmpty && f.initial.all (·.initialPerson != c.person)),
        match f.moment kind, c.asOfEvent with
        | some time, some recorded => .check "Erbfähigkeit und verbleibende Voraussetzungen sind zum Eintritt der Nacherbfolge geprüft" (time == recorded)
        | _, _ => gap "Rechtlich maßgeblicher Zeitpunkt für die Erbfähigkeit und weitere Voraussetzungen ist geklärt" refs,
        fact "Erbfähigkeit im erfassten Zeitpunkt ist rechtlich vorgeprüft" c.legallyDeterminedCapacity refs,
        fact "Weitere Voraussetzungen und mögliche Sperren sind für genau diesen Erwerbsweg rechtlich geprüft" c.remainingEligibility refs]
    | none => gap "Erbfähigkeit und weitere Voraussetzungen der konkret eingesetzten Person sind geprüft" refs]

private def ClockKind.tag : ClockKind → String
  | .specified => "specified" | .deathOfInitial => "initial-death" | .birth => "birth" | .formation => "formation"

private def ClockKind.reference : ClockKind → String
  | .specified => successiveId | .deathOfInitial => defaultTimeId | .birth => birthTimeId | .formation => creationTimeId

def TimingFacts.findings (f : TimingFacts) : List (Branch String) :=
  [ClockKind.specified, .deathOfInitial, .birth, .formation].flatMap fun kind =>
    let position := f.legal.arrangement.matter.position
    let subject := f.acquiredByLater.elim position (·.person)
    let time := f.moment kind
    let ref := kind.reference
    [emit ("2106-successive-clock-" ++ kind.tag) position
        (match kind with
        | .specified => "Der ausdrücklich angeordnete Eintrittszeitpunkt für diese Nacherbfolge ist festgestellt."
        | .deathOfInitial => "Mangels anderer Anordnung ist der festgestellte Tod des Vorerben der Zeitpunkt dieser Nacherbfolge."
        | .birth => "Die Lebendgeburt der zunächst ungezeugten Person ist der besondere Eintrittszeitpunkt dieser Nacherbfolge."
        | .formation => "Die Entstehung der juristischen Person ist der besondere Eintrittszeitpunkt dieser Nacherbfolge.")
        [ref] (f.path kind) time,
     emit ("2106-successive-acquisition-" ++ kind.tag) subject
        "Unter den ausgewiesenen weiteren rechtlichen Befunden fällt dieser Person die bezeichnete Position zum geprüften Zeitpunkt als Nacherbe an."
        [ref, capacityRef, effectiveChangeRef] (f.acquisition kind) time]

def Arrangement.findings (a : Arrangement) : List (Branch String) :=
  let who := a.candidate.elim a.matter.position (·.name)
  [emit "2100-explicit-successive-appointment" who
    "Die letztwillige Verfügung bestimmt den Erben für die Zeit nach der Erbenstellung einer anderen Person."
    [successiveId] a.explicit,
   emit "2101-unconceived-person-presumed-successive" who
    "Die beim Erbfall noch ungezeugte Person gilt im Auslegungszweifel als Nacherbe eingesetzt."
    [unbornId] (a.specialPresumption false),
   emit "2101-later-legal-person-presumed-successive" who
    "Die später entstehende juristische Person gilt im ausgewiesenen Auslegungszweifel als Nacherbe eingesetzt."
    [corporateId, foundationId] (a.specialPresumption true),
   emit "2101-contrary-intent-makes-late-appointment-ineffective" who
    "Die geprüfte Erbeinsetzung ist wegen des entgegenstehenden Willens nach § 2101 im bezeichneten Umfang unwirksam."
    [contraryId, corporateId] a.contraryAvoidsAppointment,
   emit "2101-preserves-foundation-fiction-for-settlor-gift" who
    "Für die nachgewiesene Zuwendung dieses Stifters gilt die später anerkannte Stiftung als vor dessen Tod entstanden."
    [foundationId, foundationRef] (a.candidate.elim .bottom (·.foundationFiction a.matter)),
   emit "2102-successive-appointment-includes-replacement-in-doubt" who
    "Die nachfolgende Erbeinsetzung umfasst im geprüften Auslegungszweifel auch eine Berufung als Ersatzerbe."
    [impliedSubstituteId] a.includesReplacement,
   emit "2102-ambiguous-role-decided-as-replacement" who
    "Der nach Auslegung verbleibende Zweifel zwischen Ersatzerbe und Nacherbe wird für diese Einsetzung als Ersatzberufung aufgelöst."
    [ambiguousSubstituteId] a.roleDoubt,
   emit "2103-later-handover-of-estate-implies-successive-appointment" who
    "Die Anordnung der späteren Herausgabe der bezeichneten Erbschaft trägt die Nacherbeneinsetzung des ausgewiesenen Empfängers."
    [handoverId] a.handover]

structure Case where
  timing : TimingFacts
  replacement : Option TestamentarySubstitution.Substitute.Facts := none
  deriving Repr

def Case.findings (f : Case) : List (Branch String) :=
  let a := f.timing.legal.arrangement
  a.findings ++ f.timing.legal.findings ++ f.timing.findings ++ f.replacement.elim [] (fun s => [Replacement.finding a s])

def Case.toPackageCase (f : Case) : PackageCase :=
  f.timing.legal.arrangement.matter.gift.will.review.toCase f.findings [
    "Der tatsächliche Erbfall, der ggf. hypothetische gesetzliche Vergleich und das tatsächliche Ereignis der Nacherbfolge werden gesondert geführt.",
    "Für Aussagen zur gesetzlichen Erbenliste und zum schließlichen Anfall bleiben die im Fall vorgeprüften Quoten und weiteren Erwerbsvoraussetzungen maßgeblich."]

namespace Examples

private def baseline (id description : String) : Matter :=
  ⟨⟨⟨⟨id, description, 143, .yes⟩, "Testament O", "Otto", .at 14⟩, "Klausel N", "Nachlass Otto",
    57, .yes, .yes, .unknown, .yes⟩, "Hofanteil L", .yes⟩

private def event (m : Matter) (id who : String) (t : Tick) : Event := ⟨m.link, id, who, .at t, .yes⟩
private def natural (m : Matter) (who : String) (conceived : Evidence := .yes) : Candidate := {
  link := m.link, name := who, qualificationAtOpening := some m.gift.deathAt, status := .natural conceived,
  assignedToThisAppointment := .yes }
private def legalEntity (m : Matter) (who : String) (relation : FoundationRelation) : Candidate := {
  link := m.link, name := who, qualificationAtOpening := some m.gift.deathAt, status := .legalEntity .no,
  assignedToThisAppointment := .yes, creation := some (event m "Entstehung" who 97), foundationRelation := relation }
private def express (m : Matter) (c : Candidate := natural m "Nora") : Arrangement :=
  ⟨m, .named "Lara" m.position .yes, .named c, .leftUnspecified .yes, .other, ⟨.yes, .no, .no, .no⟩⟩
private def expressTiming (id description : String) : TimingFacts :=
  let m := baseline id description
  { legal := { arrangement := express m }, initial := some ⟨m.link, "Lara", .at 57, .yes⟩,
    deathOfInitial := some (event m "Tod des Vorerben" "Lara" 82), acquiredByLater := some ⟨m.link, "Nora", some 82, .yes, .yes⟩ }

private def defaultSuccessive := expressTiming "T2100-2106-two-stages-and-default-death-clock"
  "Otto stirbt bei t57, Lara erwirbt die erste Stellung. Nora ist ausdrücklich als Nacherbin eingesetzt. Lara stirbt bei t82. Die weiteren Voraussetzungen von Noras Anfall sind für t82 geprüft."
private def defaultOpen : TimingFacts := {
  expressTiming "T2106-eligibility-remains-open-at-estate-clock"
    "Laras Tod bei t82 bestimmt den Nacherbfallzeitpunkt. Für Nora ist ungeklärt, ob die weiteren Voraussetzungen des Anfalls im Hofanteil vorliegen." with
  acquiredByLater := some ⟨defaultSuccessive.legal.arrangement.matter.link, "Nora", some 82, .yes, .unknown⟩ }
private def questionedDeath : TimingFacts := {
  expressTiming "T2106-death-of-different-initial-heir-does-not-trigger"
    "Das Dossier enthält bei t82 den Tod von Till. Die erste Erbenstellung im Hofanteil hat Lara erworben." with
  deathOfInitial := some (event defaultSuccessive.legal.arrangement.matter "Tod des Vorerben" "Till" 82) }
private def sameTick : TimingFacts := {
  expressTiming "T2106-coarse-same-timestamp-does-not-establish-order"
    "Für den Tod von Otto und Lara steht allein die gemeinsame Zeitmarke t57 fest. Die Reihenfolge für die betrachtete Nacherbfolge bleibt offen." with
  deathOfInitial := some (event defaultSuccessive.legal.arrangement.matter "Tod des Vorerben" "Lara" 57) }

private def replacementFacts (a : Arrangement) (stage : TestamentarySubstitution.Vacancy.Stage)
    (time : Tick) : TestamentarySubstitution.Substitute.Facts :=
  let m := a.matter
  let slot : TestamentarySubstitution.Slot := ⟨m.gift, "Lara", m.position, none⟩
  { appointment := ⟨slot, m.gift.clause, "Nora", .successiveHeirOnly, .anyQualifiedVacancy, .yes, .unknown⟩,
    vacancy := ⟨slot, .at time, .cannotBeHeir, stage, .yes⟩,
    qualification := ⟨"Nora", m.gift.will.id, m.gift.estate, "Lara", m.position, none, m.gift.clause,
      some time, some 57, .availableForThisVacancy, .yes, .yes⟩,
    extent := .wholeVacantPosition, extentVerified := .yes }
private def replacementIncluded : Case :=
  let m := baseline "T2102-presumed-replacement-uses-original-vacancy"
    "Die als Nacherbin eingesetzte Nora ist im Zweifel auch Ersatzerbin. Lara fällt bereits vor dem Erbfall als zuerst berufene Erbin weg."
  let a := express m
  ⟨{ legal := { arrangement := a } }, some (replacementFacts a .originalAppointmentFallsAway 41)⟩
private def replacementDoubt : Case :=
  let m := baseline "T2102-ambiguity-is-resolved-as-replacement-only"
    "Nach Auslegung bleibt genau die Wahl zwischen Ersatz- und Nacherbeneinsetzung offen. Lara fällt bei t41 aus ihrer ursprünglichen Berufung weg."
  let a := { express m with intent := ⟨.no, .no, .yes, .unknown⟩ }
  ⟨{ legal := { arrangement := a } }, some (replacementFacts a .originalAppointmentFallsAway 41)⟩
private def replacementBlocked : Case :=
  let m := baseline "T2102-later-succession-is-not-an-original-vacancy"
    "Lara hat ihre Erbenstellung erworben. Der spätere Nacherbfall bei t82 fällt in eine andere Nachlassstufe."
  let a := express m
  ⟨{ defaultSuccessive with legal := { arrangement := a } }, some (replacementFacts a .subsequentSuccessionAfterFirstHeir 82)⟩
private def replacementExcluded : Case :=
  let m := baseline "T2102-testators-exclusion-prevents-implied-replacement"
    "Nora ist ausdrücklich Nacherbin. Der festgestellte Wille schließt eine zusätzliche Ersatzberufung aus."
  let a := { express m with intent := ⟨.yes, .no, .no, .yes⟩ }
  ⟨{ legal := { arrangement := a } }, some (replacementFacts a .originalAppointmentFallsAway 41)⟩

private def limited (m : Matter) : Arrangement := {
  express m with
  later := .leftUnspecified .yes, timing := .specified "Kursabschluss" "Noah" .yes,
  wording := .firstOnlyUntilEvent .yes, intent := ⟨.no, .no, .no, .unknown⟩ }
private def oneLine (m : Matter) (kind : Timing.Kind) (t : Tick) (who : String) (role : StatutoryRole) : Roster :=
  ⟨⟨m.gift.will.testator, m.gift.estate, kind, t, [⟨⟨who, [], 1⟩, .unknown⟩], .yes, .yes⟩, [(who, role)]⟩
private def laterStatutory (id description : String) (person : String := "Ella") (role : StatutoryRole := .privateHeir)
    (kind : Timing.Kind := .hypotheticalAtTrigger) (snapshotAt : Tick := 94) : TimingFacts :=
  let m := baseline id description
  { legal := {
      arrangement := limited m, trigger := some (event m "Kursabschluss" "Noah" 94),
      atHypotheticalDeath := some (oneLine m kind snapshotAt person role) },
    initial := some ⟨m.link, "Lara", .at 57, .yes⟩, acquiredByLater := some ⟨m.link, person, some 94, .yes, .yes⟩ }
private def statutoryLater := laterStatutory "T2104-hypothetical-death-at-later-event"
  "Otto starb bei t57. Lara soll bis zum Kursabschluss t94 erben. Die ohne namentliche Einsetzung erfasste Ella wäre bei einem unterstellten Tod Ottos bei t94 Alleinerbin."
private def statutoryWrongPoint := laterStatutory "T2104-real-death-roster-is-not-later-hypothetical-roster"
  "Vorhanden ist nur eine Quotenakte für den tatsächlichen Erbfall bei t57. Gesucht sind die gesetzlichen Nacherben beim späteren Kursabschluss t94."
  "Ella" .privateHeir .atDeath 57
private def statutoryFisc := laterStatutory "T2104-fiscus-excluded-at-hypothetical-date"
  "Der gesondert geprüfte Erbenvergleich zum Kursabschluss bezeichnet allein das Land Hessen als gesetzlichen Fiskalerben."
  "Land Hessen" .fiscus
private def statutoryIncomplete : TimingFacts :=
  let f := laterStatutory "T2104-hypothetical-heir-list-is-unavailable"
    "Der Kursabschluss liegt bei t94. Der dafür benötigte vollständige gesetzliche Erbenkreis ist noch nicht ermittelt."
  { f with legal := { f.legal with atHypotheticalDeath := none } }

private def directlyTimed (id description : String) (recipient : String := "Nora") : TimingFacts :=
  let m := baseline id description
  { legal := {
      arrangement := {
        express m with
        timing := .specified "Kursabschluss" "Noah" .yes,
        wording := .laterEstateHandover recipient .yes, intent := ⟨.no, .no, .no, .unknown⟩ },
      trigger := some (event m "Kursabschluss" "Noah" 94) },
    initial := some ⟨m.link, "Lara", .at 57, .yes⟩,
    deathOfInitial := some (event m "Tod des Vorerben" "Lara" 82), acquiredByLater := some ⟨m.link, "Nora", some 94, .yes, .yes⟩ }
private def handoverCase := directlyTimed "T2103-whole-estate-handed-over-at-specified-event"
  "Lara soll Nora den Hofanteil beim Kursabschluss herausgeben. Der festgelegte Auslöser tritt bei t94 ein."
private def handoverWrong := directlyTimed "T2103-handover-to-other-person-fails-link"
  "Der gesonderte Herausgabebefund nennt Ella, während die geprüfte Erbeinsetzung Nora betrifft." "Ella"

private def statutoryFirst (id description : String) (who : String) (role : StatutoryRole)
    (laterByIdentity : Bool) : TimingFacts :=
  let m := baseline id description
  let a := {
    express m with
    first := .leftUnspecified .yes,
    later := if laterByIdentity then .identityByLaterEvent "Studienerfolg" .yes else .named (natural m "Nora"),
    timing := .specified "Kursabschluss" "Noah" .yes, wording := if laterByIdentity then .other else .laterOnlyFromEvent .yes,
    intent := ⟨.no, .no, .no, .unknown⟩ }
  { legal := {
      arrangement := a, atActualOpening := some (oneLine m .atDeath 57 who role),
      trigger := some (event m "Kursabschluss" "Noah" 94) }, initial := some ⟨m.link, who, .at 57, .yes⟩,
    acquiredByLater := some ⟨m.link, "Nora", some 94, .yes, .yes⟩,
    identification := if laterByIdentity then some (event m "Studienerfolg" "Nora" 88) else none }
private def firstStatutory := statutoryFirst "T2105-statutory-heirs-at-actual-opening-prevail-in-first-phase"
  "Nora soll den Nachlass erst beim Kursabschluss erhalten. Den vorherigen Erben nennt die Verfügung nicht. Ella ist die zum tatsächlichen Erbfall geprüfte gesetzliche Erbin."
  "Ella" .privateHeir false
private def firstStatutoryFisc := statutoryFirst "T2105-fiscus-as-initial-statutory-heir"
  "Der vollständig geprüfte gesetzliche Erbenbefund weist beim tatsächlichen Erbfall ausschließlich das Land Hessen aus."
  "Land Hessen" .fiscus false
private def firstWithLaterIdentity := statutoryFirst "T2105-initial-heirs-when-the-later-person-is-selected-by-event"
  "Der Erblasser bezeichnet erst einen späteren überprüften Studienerfolg als Auswahlmaßstab. Lara ist beim tatsächlichen Erbfall gesetzliche Erbin. Das Auswahlereignis bestimmt Nora bei t88."
  "Lara" .privateHeir true

private def special (id description : String) (candidate : Matter → Candidate) : TimingFacts :=
  let m := baseline id description
  let c := candidate m
  let a := { express m c with first := .leftUnspecified .yes, intent := ⟨.no, .no, .no, .unknown⟩ }
  { legal := { arrangement := a, atActualOpening := some (oneLine m .atDeath 57 "Lara" .privateHeir) },
    initial := some ⟨m.link, "Lara", .at 57, .yes⟩, deathOfInitial := some (event m "Tod des Vorerben" "Lara" 82),
    acquiredByLater := some ⟨m.link, c.name, c.creation.bind (·.observed.time), .yes, .yes⟩ }
private def born (m : Matter) (conceived : Evidence := .no) (t : Tick := 88) : Candidate :=
  { natural m "Pia" conceived with creation := some (event m "Lebendgeburt" "Pia" t) }
private def atBirth := special "T2101-2106-unconceived-later-born-acquires-at-own-birth"
  "Pia war bei t57 noch ungezeugt. Lara ist gesetzliche Vorerbin. Pias Lebendgeburt liegt bei t88. Im ausgewiesenen Zweifel wird ihre Erbeinsetzung als Nacherbeneinsetzung gelesen."
  (fun m => born m)
private def earlierConception := special "T2101-already-conceived-at-opening-does-not-qualify"
  "Pia wurde erst bei t88 geboren, war beim tatsächlichen Erbfall aber bereits gezeugt." (fun m => born m .yes)
private def unclearConception := special "T2101-missing-conception-evidence-remains-open"
  "Pias Geburt steht fest. Ob Pia beim tatsächlichen Erbfall bereits gezeugt war, ist ungeklärt." (fun m => born m .unknown)
private def contradictoryBirth := special "T2101-birth-before-opening-conflicts-with-unconceived-status"
  "Für dieselbe Pia enthält die Akte eine festgestellte Lebendgeburt bei t49 und die Angabe, sie sei beim Erbfall t57 ungezeugt gewesen."
  (fun m => born m .no 49)
private def contraryDisposition : TimingFacts :=
  let f := special "T2101-contrary-intent-makes-otherwise-eligible-appointment-ineffective"
    "Pia war beim Erbfall ungezeugt. Der ausgewiesene Wille Ottos schließt ihre Berufung als Nacherbin ausdrücklich aus." (fun m => born m)
  { f with legal := { f.legal with arrangement := { f.legal.arrangement with intent := ⟨.no, .yes, .no, .unknown⟩ } } }
private def atFormation := special "T2101-2106-ordinary-late-entity-acquires-at-formation"
  "Eine für diese Erbeinsetzung genau bezeichnete Gesellschaft entsteht bei t97. Bei t57 war sie noch nicht entstanden. Die Zuwendung fällt außerhalb der Stifterfiktion."
  (fun m => legalEntity m "N-Gesellschaft" (.notWithinFiction .yes))
private def founderCase (m : Matter) : FoundationRecognition.FoundationCase := {
  FoundationRecognition.ordinary with
  foundation := "Stiftung O", settlor := m.gift.will.testator, asOf := m.gift.will.review.asOf,
  recognised := ⟨some ⟨"Stiftung O anerkannt", 97, .yes⟩, .yes⟩,
  settlorDeath := ⟨some ⟨"Tod Otto", 57, .yes⟩, .yes⟩, founderGiftInQuestion := .yes }
private def foundGift := special "T2101-preserves-the-deceased-founders-own-foundation-fiction"
  "Otto hat die Stiftung O dotiert. Sie wird erst bei t97 nach Ottos Tod anerkannt. Geprüft ist die Zuwendung gerade ihres Stifters."
  (fun m => legalEntity m "Stiftung O" (.recorded (founderCase m)))
private def foundByAnother := special "T2101-late-foundation-established-by-another-settlor"
  "Die Stiftung entsteht bei t97. Der bescheinigte Stifter ist Uwe. Das Testament stammt von Otto."
  (fun m => legalEntity m "Stiftung O" (.recorded { founderCase m with settlor := "Uwe" }))
private def foundationUnclear := special "T2101-foundation-scope-open-before-presuming-late-entity"
  "Die Gründung bei t97 ist festgestellt. Ob die geprüfte Zuwendung unter die gesetzliche Stifterfiktion fällt, ist ungeklärt."
  (fun m => legalEntity m "Stiftung O" .unclear)

private def demos : List Case :=
  ([defaultSuccessive, defaultOpen, questionedDeath, sameTick, statutoryLater, statutoryWrongPoint, statutoryFisc,
    statutoryIncomplete, handoverCase, handoverWrong, firstStatutory, firstStatutoryFisc, firstWithLaterIdentity,
    atBirth, earlierConception, unclearConception, contradictoryBirth, contraryDisposition, atFormation, foundGift,
    foundByAnother, foundationUnclear] : List TimingFacts).map (fun f => ⟨f, none⟩) ++
    [replacementIncluded, replacementDoubt, replacementBlocked, replacementExcluded]

def cases : List PackageCase := demos.map Case.toPackageCase

end Examples

private def status (g : Guard) : Evidence := if g.established then .yes else if g.established false then .no else .unknown

open Examples in
set_option maxHeartbeats 3700000 in
set_option maxRecDepth 8192 in
theorem original_and_successive_positions_require_separate_events :
    status defaultSuccessive.legal.arrangement.explicit = .yes ∧
    status defaultSuccessive.defaultDeath = .yes ∧ defaultSuccessive.moment .deathOfInitial = some 82 ∧
    status (defaultSuccessive.acquisition .deathOfInitial) = .yes ∧
    status (defaultOpen.acquisition .deathOfInitial) = .unknown ∧
    status questionedDeath.defaultDeath = .no ∧ status sameTick.defaultDeath = .unknown ∧
    status handoverCase.legal.arrangement.handover = .yes ∧ status handoverCase.explicitlyTimed = .yes ∧
    status handoverCase.defaultDeath = .no ∧ status handoverWrong.legal.arrangement.handover = .no := by decide

open Examples in
set_option maxHeartbeats 4500000 in
set_option maxRecDepth 8192 in
theorem unborn_successor_and_late_entity_use_their_own_trigger_and_settlor_exception :
    status (atBirth.legal.arrangement.specialPresumption false) = .yes ∧
    status (atBirth.specialEvent false) = .yes ∧ atBirth.moment .birth = some 88 ∧
    status (atBirth.acquisition .birth) = .yes ∧ status atBirth.defaultDeath = .no ∧
    status (earlierConception.legal.arrangement.specialPresumption false) = .no ∧
    status (unclearConception.legal.arrangement.specialPresumption false) = .unknown ∧
    status (contradictoryBirth.legal.arrangement.specialPresumption false) = .unknown ∧
    status contraryDisposition.legal.arrangement.contraryAvoidsAppointment = .yes ∧
    status (contraryDisposition.specialEvent false) = .no ∧
    status (atFormation.specialEvent true) = .yes ∧ atFormation.moment .formation = some 97 ∧
    status (foundGift.specialEvent true) = .no ∧ status (foundByAnother.specialEvent true) = .yes ∧
    status (foundationUnclear.specialEvent true) = .unknown := by decide

open Examples in
set_option maxHeartbeats 4500000 in
set_option maxRecDepth 8192 in
theorem statutory_rosters_bind_to_actual_or_hypothetical_opening_with_distinct_fiscal_scope :
    status (statutoryLater.legal.laterShare "Ella") = .yes ∧
    status (statutoryLater.acquisition .specified) = .yes ∧
    status (statutoryWrongPoint.legal.laterShare "Ella") = .no ∧
    status (statutoryIncomplete.legal.laterShare "Ella") = .unknown ∧
    status (statutoryFisc.legal.fiscExcluded "Land Hessen") = .yes ∧
    status (statutoryFisc.acquisition .specified) = .no ∧
    status (firstStatutory.legal.initialShare "Ella") = .yes ∧
    status (firstStatutoryFisc.legal.initialShare "Land Hessen") = .yes ∧
    status (firstWithLaterIdentity.legal.initialShare "Lara") = .yes ∧
    status (firstWithLaterIdentity.acquisition .specified) = .yes := by decide

open Examples in
set_option maxHeartbeats 4500000 in
set_option maxRecDepth 8192 in
theorem linked_replacement_requires_the_original_vacancy_and_an_applicable_interpretation :
    let checking (f : Case) := f.replacement.elim .bottom (fun s => (Replacement.finding f.timing.legal.arrangement s).guard)
    status replacementIncluded.timing.legal.arrangement.includesReplacement = .yes ∧ status (checking replacementIncluded) = .yes ∧
    status replacementDoubt.timing.legal.arrangement.roleDoubt = .yes ∧ status (checking replacementDoubt) = .yes ∧
    status replacementDoubt.timing.legal.arrangement.asSuccessive = .no ∧
    status (checking replacementBlocked) = .no ∧ status (checking replacementExcluded) = .no := by decide

def package : Package :=
  ⟨"successive-inheritance", "BGB §§ 2100–2106 – Nacherbeinsetzung, gesetzliche Rollen und Nacherbfall", Examples.cases⟩

end GermanLegalLean.BGB.SuccessiveInheritance
