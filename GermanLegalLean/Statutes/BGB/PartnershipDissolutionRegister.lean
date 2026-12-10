import GermanLegalLean.Statutes.BGB.PartnershipDissolutionNotice
import GermanLegalLean.Statutes.BGB.PartnershipQualifiedResolutions
import GermanLegalLean.Statutes.BGB.PartnershipRegistration

namespace GermanLegalLean.BGB.PartnershipDissolutionRegister

open PartnershipFormationAndSeat (Company Ref RegisterReview Registration distinctPeople)
open PartnershipDissolutionGrounds (AdditionalGround Ground GroundKey GroundEvidence EstablishedGround)
open PartnershipDissolutionNotice (Invocation Permission)
open PartnershipQualifiedResolutions (Motion Regime)
open PartnershipRegistration (Filing FilingParticipation)
open PaidBusinessManagement (chronology fact gap ordered)
open PerformanceBreach (Occurrence)
open Obligations (Datum)

abbrev ordinarySource := "bgb.733.1.1.all-partners-file-the-dissolution-of-a-registered-company"
abbrev insolvencyExceptionSource := "bgb.733.1.2.member-application-excluded-on-insolvency-route"
abbrev insolventSource := "bgb.733.1.2.court-records-dissolution-and-ground-ex-officio"
abbrev noRecordSource := "bgb.733.1.3.no-separate-dissolution-record-on-deletion-for-lack-of-assets"
abbrev noHeirsSource := "bgb.733.2.1.application-without-heirs-if-special-obstacles"

inductive Basis where
  | externalFacts (proof : GroundEvidence)
  | notice (declaration : Invocation) (right : Permission)
  | resolution (decision : Motion) (regime : Regime)
  deriving Repr

def Basis.evaluate (b : Basis) (c : Company) : EstablishedGround :=
  match b with
  | .externalFacts proof => proof.evaluate c
  | .notice declaration right => declaration.ground c right
  | .resolution decision regime => decision.dissolutionGround c regime

def Basis.memberDeath (b : Basis) : Option String :=
  match b with
  | .externalFacts (.additional d) => match d.cause with
    | .death person _ => some person
    | _ => none
  | _ => none

structure Dissolution where
  company : Company
  evidence : Basis
  exactOriginalDissolutionForThisAssessment : Evidence := .unknown
  deriving Repr

def Dissolution.key (d : Dissolution) : GroundKey := (d.evidence.evaluate d.company).id

def Dissolution.effect (d : Dissolution) (source : String) : Guard := .all [
  (d.evidence.evaluate d.company).conditions,
  fact source "Die konkret belegte Auflösung ist gerade der zu beurteilende Auflösungsvorgang derselben Gesellschaft"
    d.exactOriginalDissolutionForThisAssessment]

def Dissolution.occurrence (d : Dissolution) : Occurrence := ⟨d.key.event,d.key.time,.yes⟩

inductive RegisterMode where
  | partiesApply | exOfficio | omittedOnDeletion
  deriving BEq, Repr

def Ground.registerMode : Ground → RegisterMode
  | .insolvencyOpening | .finalRefusalWithoutAssets => .exOfficio
  | .registryDeletionWithoutAssets => .omittedOnDeletion
  | _ => .partiesApply

structure RegisterMatter where
  dissolution : Dissolution
  registered : RegisterReview
  assessedAt : Tick
  deriving Repr

def RegisterMatter.company (m : RegisterMatter) : Company := m.dissolution.company

def RegisterMatter.isRegistered (m : RegisterMatter) (source : String) : Guard := .all [
  .check "Der für die Anmeldeprüfung maßgebliche Registerzeitpunkt liegt seit der Auflösung im bekannten Lebenslauf"
    (m.dissolution.key.time ≤ m.assessedAt && m.assessedAt ≤ m.company.formation.asOf),
  m.registered.activeAt m.company.formation .society m.assessedAt source]

def RegisterMatter.partnersOweFiling (m : RegisterMatter) : Guard := .all [
  m.dissolution.effect ordinarySource,
  .check "Dieser bestätigte Auflösungsgrund gehört zum Anmeldepfad sämtlicher Gesellschafter"
    (Ground.registerMode m.dissolution.key.ground == .partiesApply),
  m.isRegistered ordinarySource]

def RegisterMatter.courtMustEnter (m : RegisterMatter) : Guard := .all [
  m.dissolution.effect insolventSource,
  .check "Der tatsächlich auflösende Grund ist die wirksame Gesellschaftsinsolvenz oder die hierzu ergangene rechtskräftige Ablehnung mangels Masse"
    (Ground.registerMode m.dissolution.key.ground == .exOfficio),
  m.isRegistered insolventSource]

def RegisterMatter.membersExcusedInInsolvencyRoute (m : RegisterMatter) : Guard := .all [
  m.courtMustEnter,
  fact insolvencyExceptionSource "Bei der konkreten Auflösung durch Gesellschaftsinsolvenz entfällt die sonst erforderliche Anmeldung durch die Gesellschafter" .yes]

def RegisterMatter.entryDispensedWith (m : RegisterMatter) : Guard := .all [
  m.dissolution.effect noRecordSource,
  .check "Gesellschaft ist durch vollzogene Löschung wegen Vermögenslosigkeit aufgelöst"
    (Ground.registerMode m.dissolution.key.ground == .omittedOnDeletion)]

def RegisterMatter.withRegistry (m : RegisterMatter) (source : String) (answer : Registration → Guard) : Guard :=
  match m.registered with
  | .entered record => .all [m.isRegistered source,answer record]
  | _ => .all [m.isRegistered source,gap source "Der konkret betroffene Gesellschaftsregistereintrag und sein Gericht sind festzustellen"]

structure OfficeEntry where
  dissolution : GroundKey
  court : String
  registryNumber : String
  entered : Occurrence
  exOfficioAndEffectiveForThisRegistry : Evidence := .unknown
  announcesDissolution : Evidence := .unknown
  recordsIndividuallyIdentifiedGround : Evidence := .unknown
  afterDissolutionAtSharedTime : Evidence := .unknown
  deriving Repr

def OfficeEntry.performed (r : OfficeEntry) (m : RegisterMatter) : Guard := .all [
  m.courtMustEnter,
  m.withRegistry insolventSource fun registered => .all [
    .check "Die konkrete amtliche Ergänzung bezieht sich auf dieselbe Auflösung und dasselbe zuständige Gesellschaftsregister"
      (r.dissolution == m.dissolution.key && r.court == registered.court && r.registryNumber == registered.number && !r.entered.name.isEmpty),
    r.entered.observed m.company.formation.asOf "Eintragung der Auflösung und ihres Grundes" [insolventSource],
    registered.activeAt m.company.formation .society r.entered.atTime insolventSource,
    chronology insolventSource [m.company.formation.founded,registered.entered,m.dissolution.occurrence,r.entered],
    ordered insolventSource "Die deklaratorische Eintragung folgt auf diese Auflösung" m.dissolution.occurrence r.entered r.afterDissolutionAtSharedTime,
    fact insolventSource "Das zuständige Gericht hat den Registerzusatz von Amts wegen tatsächlich wirksam eingetragen" r.exOfficioAndEffectiveForThisRegistry,
    fact insolventSource "Die konkret eingetragene Angabe umfasst die Auflösung der Gesellschaft" r.announcesDissolution,
    fact insolventSource "Die eingetragene Angabe umfasst den rechtlich zugeordneten konkreten Auflösungsgrund" r.recordsIndividuallyIdentifiedGround]]

inductive FilingSubject where
  | dissolution (origin : GroundKey)
  | continuation (origin : GroundKey) (motion : String) (occurred : String) (voteTime : Tick)
  deriving BEq, Repr

structure FilingRoster where
  company : Ref
  filing : String
  asOf : Tick
  otherPartners : List String
  affectedHeirs : List String := []
  allRequiredParticipantsForThisActAreKnown : Evidence := .unknown
  deriving Repr

def FilingRoster.bound (r : FilingRoster) (a : Filing) (source : String) : Guard := .all [
  .check "Rolle, Prüfzeitpunkt und konkrete Anmeldung sind exakt zugeordnet"
    (r.company == a.ref && r.filing == a.identity && r.asOf == a.atTime),
  .check "Sämtliche angegebenen Anmeldenden sind eindeutig bezeichnet und einer Rolle zugeordnet"
    (!r.otherPartners.isEmpty && distinctPeople (r.otherPartners ++ r.affectedHeirs)),
  fact source "Sämtliche für diese konkrete Anmeldung rechtlich erforderlichen Gesellschafter und Personen in Erbenstellung sind festgestellt"
    r.allRequiredParticipantsForThisActAreKnown]

structure FilingRecord where
  act : Filing
  concerns : FilingSubject
  roster : FilingRoster
  participations : List FilingParticipation
  recordOfRelevantParticipantActsIsComplete : Evidence := .unknown
  registerFormAndRemainingRequirementsAreMet : Evidence := .unknown
  afterEffectAtSharedTime : Evidence := .unknown
  deriving Repr

private def opposingReports (first second : Evidence) : Bool :=
  (first == .yes && second == .no) || (first == .no && second == .yes)

def FilingRecord.conflictingParticipation (p : FilingParticipation) (related : List FilingParticipation) : Bool :=
  related.any fun q => p.forParty == q.forParty && p.acted.name == q.acted.name &&
    (opposingReports p.acted.established q.acted.established ||
     opposingReports p.legallyActsForPartyHere q.legallyActsForPartyHere ||
     ((p.acted.atTime != q.acted.atTime) && p.acted.established == .yes && q.acted.established == .yes))

def FilingRecord.counts (a : FilingRecord) (subject : FilingSubject) (c : Company) (registryCourt : String)
    (start : Occurrence) (source : String) (omitHeirs : Bool) : Guard := .all [
  .check "Die Anmeldung bezeichnet das zuständige Registergericht und genau diese rechtliche Änderung der Gesellschaft"
    (a.concerns == subject && a.act.court == registryCourt),
  a.roster.bound a.act source,
  let parties := if omitHeirs then a.roster.otherPartners else a.roster.otherPartners ++ a.roster.affectedHeirs
  let relevant := a.participations.filter (fun p => p.ref == a.act.ref && p.filing == a.act.identity && parties.contains p.forParty)
  let evidenceFor (who : String) :=
    let checked := (relevant.filter (·.forParty == who)).map fun act =>
      if FilingRecord.conflictingParticipation act relevant then
        fact source s!"Gegensätzliche Belege zur gleichen Mitwirkung von {who} an dieser konkreten Anmeldung" .disputed
      else act.countsFor a.act c who source
    let further := if a.recordOfRelevantParticipantActsIsComplete == .yes then .bottom
      else if a.recordOfRelevantParticipantActsIsComplete == .disputed then fact source "Vollständigkeit der Mitwirkungsakte ist streitig" .disputed
      else gap source s!"Weitere Mitwirkung von {who} ist noch nicht geklärt"
    Guard.any (checked ++ [further])
  a.act.receivedAt c source fun receipt => .all [
    chronology source (c.formation.founded :: start :: receipt :: (relevant.map (·.acted))),
    ordered source "Der Antrag wurde nach dem konkret beurteilten Wirkungseintritt gestellt" start receipt a.afterEffectAtSharedTime,
    .all (parties.map evidenceFor),
    fact source "Die wirksame Einreichungsform und übrigen Anforderungen für die konkret eingereichte Anmeldung sind festgestellt"
      a.registerFormAndRemainingRequirementsAreMet]]

structure HeirObstacle where
  original : GroundKey
  member : String
  application : String
  affectedHeirs : List String
  specialObstaclesForAllTheseHeirsAtFiling : Evidence := .unknown
  deriving Repr

def HeirObstacle.mayOmit (x : HeirObstacle) (m : RegisterMatter) (a : FilingRecord) : Guard := .all [
  m.partnersOweFiling,
  a.roster.bound a.act noHeirsSource,
  m.withRegistry noHeirsSource (fun reg => .check "Anmeldung betrifft diese Gesellschaft und das zuständige Gericht"
    (a.act.ref == m.company.formation.ref && a.act.court == reg.court && m.dissolution.key.time ≤ a.act.atTime)),
  .check "Gesellschaft wird aufgrund der Vertragsabrede durch den Tod des hier bezeichneten Gesellschafters aufgelöst"
    (m.dissolution.evidence.memberDeath == some x.member && x.original == m.dissolution.key),
  .check "Hindernisse betreffen genau die beteiligten Erben, die konkrete Anmeldung und den wirksamen Auflösungsvorgang"
    (x.application == a.act.identity && a.concerns == .dissolution x.original && !x.affectedHeirs.isEmpty &&
      distinctPeople x.affectedHeirs && x.affectedHeirs.length == a.roster.affectedHeirs.length && x.affectedHeirs.all a.roster.affectedHeirs.contains),
  fact noHeirsSource "Besondere Hindernisse stehen bei dieser konkreten Anmeldung der Mitwirkung gerade der bezeichneten Erben entgegen"
    x.specialObstaclesForAllTheseHeirsAtFiling]

def RegisterMatter.partnersFiled (m : RegisterMatter) (a : FilingRecord) : Guard := .all [
  m.partnersOweFiling,
  m.withRegistry ordinarySource fun reg => .all [reg.activeAt m.company.formation .society a.act.atTime ordinarySource,
    a.counts (.dissolution m.dissolution.key) m.company reg.court m.dissolution.occurrence ordinarySource false]]

def RegisterMatter.filedWithoutHeirs (m : RegisterMatter) (a : FilingRecord) (x : HeirObstacle) : Guard := .all [
  x.mayOmit m a,
  m.withRegistry noHeirsSource fun reg => .all [reg.activeAt m.company.formation .society a.act.atTime noHeirsSource,
    a.counts (.dissolution m.dissolution.key) m.company reg.court m.dissolution.occurrence noHeirsSource true]]

end GermanLegalLean.BGB.PartnershipDissolutionRegister
