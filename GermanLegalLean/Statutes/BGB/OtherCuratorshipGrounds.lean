import GermanLegalLean.Statutes.BGB.PaidBusinessManagement

namespace GermanLegalLean.BGB.OtherCuratorshipGrounds

open PaidBusinessManagement (chronology fact gap ordered)
open PerformanceBreach (Occurrence)
open Obligations (Datum)

abbrev participantSource := "bgb.1882.0.1.unknown-or-uncertain-participant"
abbrev successionSource := "bgb.1882.0.2.unconceived-or-future-determined-remainderman"
abbrev collectedSource := "bgb.1883.0.1.care-for-publicly-collected-assets-after-loss-of-responsible-people"
abbrev absenteeSource := "bgb.1884.1.1.absent-adult-with-confirmed-unknown-whereabouts"
abbrev precautionSource := "bgb.1884.1.2.prior-arrangements-and-grounds-for-revocation"
abbrev impedimentSource := "bgb.1884.2.1.known-whereabouts-with-inability-to-return-and-manage"
abbrev majoritySource := "bgb.2.1.adult"

structure CaseKey where
  docket : String
  interest : String
  deriving BEq, Repr

inductive Scope where
  | individualAffair (matter : String)
  | collectedAssets (fund : String)
  | propertyAffair (person matter : String)
  | otherAffair (matter : String)
  deriving BEq, Repr

def Scope.named : Scope → Bool
  | .individualAffair matter | .collectedAssets matter | .otherAffair matter => !matter.isEmpty
  | .propertyAffair person matter => !person.isEmpty && !matter.isEmpty

def Scope.subject : Scope → String
  | .individualAffair matter | .collectedAssets matter | .otherAffair matter => matter
  | .propertyAffair person matter => person ++ " · " ++ matter

structure Context where
  key : CaseKey
  scope : Scope
  assessedAt : Tick
  governingBgbAppliesToThisMatter : Evidence := .unknown
  deriving Repr

def Context.identified (c : Context) (source : String) : Guard := .all [
  .check "Gerichtsakte, konkret geschütztes Interesse und Aufgabenbereich sind identifiziert"
    (!c.key.docket.isEmpty && !c.key.interest.isEmpty && c.scope.named),
  fact source "Der gepinnte BGB-Stand ist am Rechtszeitpunkt für diese konkrete Pflegschaftsfrage anwendbar"
    c.governingBgbAppliesToThisMatter]

structure SubjectReview where
  caseKey : CaseKey
  scope : Scope
  atTime : Tick
  deriving BEq, Repr

def SubjectReview.bound (p : SubjectReview) (c : Context) (source : String) : Guard :=
  if p.scope != c.scope || p.atTime != c.assessedAt || p.caseKey != c.key then
    gap source "Die vorliegende Beurteilung ist dieser Angelegenheit und dem maßgeblichen Zeitpunkt zuzuordnen"
  else c.identified source

inductive ParticipantState where
  | confirmedUnknown (searchFile : String) (legalIdentityStillUnknown : Evidence)
  | confirmedUncertain (statusFile : String) (whichPersonIsTheParticipantIsLegallyUncertain : Evidence)
  | established (person : String) (legallyThisPersonIsDetermined : Evidence)
  | unresolved | disputed
  deriving Repr

def ParticipantState.qualifies : ParticipantState → Guard
  | .confirmedUnknown search proof => .all [
      .check "Die Sachakte zur Identität des Beteiligten ist bezeichnet" !search.isEmpty,
      fact participantSource "Für diese Angelegenheit ist der Beteiligte nach geprüfter Sachlage unbekannt" proof]
  | .confirmedUncertain status uncertain => .all [
      .check "Die Akte der Ungewissheit zur Beteiligtenstellung ist bezeichnet" !status.isEmpty,
      fact participantSource "Es ist konkret ungewiss, welche Person in dieser Angelegenheit der Beteiligte ist" uncertain]
  | .established name confirmed =>
    if name.isEmpty || confirmed == .unknown || confirmed == .no then gap participantSource "Rechtliche Identität des Beteiligten bleibt zu klären"
    else .deny (fact participantSource "Für diese Angelegenheit steht der Beteiligte nach konkreter Prüfung fest" confirmed)
  | .unresolved => gap participantSource "Unbekanntheit oder Ungewissheit des Beteiligten ist konkret zu beurteilen"
  | .disputed => fact participantSource "Bestimmung des Beteiligten in dieser Angelegenheit ist widersprüchlich" .disputed

structure Need where
  file : SubjectReview
  necessaryCareForExactlyThisInterest : Evidence := .unknown
  deriving Repr

def Need.qualifies (n : Need) (c : Context) (source : String) : Guard := .all [n.file.bound c source,
  fact source "Fürsorge ist innerhalb des konkret bewerteten Gegenstands rechtlich erforderlich" n.necessaryCareForExactlyThisInterest]

structure UnknownParticipant where
  need : Need
  status : ParticipantState
  deriving Repr

def UnknownParticipant.eligible (a : UnknownParticipant) (c : Context) : Guard := .all [
  a.need.qualifies c participantSource,
  a.status.qualifies]

inductive FutureIdentity where
  | notYetConceived (actuallyNotConceivedAtTheReferenceTime : Evidence)
  | namesLater (futureDeterminingEvent : String) (legallyDeterminedOnlyByThatFutureEvent : Evidence)
  | alreadyDetermined (person : String) (actuallyDeterminedAlready : Evidence)
  | unknown | disputed
  deriving Repr

def FutureIdentity.qualifies : FutureIdentity → Guard
  | .notYetConceived condition => fact successionSource "Der beurteilte Nacherbe ist tatsächlich noch nicht gezeugt" condition
  | .namesLater event condition => .all [
    .check "Das für die Person bestimmende Ereignis ist bezeichnet" !event.isEmpty,
    fact successionSource "Die Person des Nacherben bestimmt sich erst durch genau dieses zukünftige Ereignis" condition]
  | .alreadyDetermined person positive =>
    if person.isEmpty || positive == .no then gap successionSource "Der persönliche Status des Nacherben bleibt offen"
    else .deny (fact successionSource "Die Person dieses Nacherben steht bereits konkret fest" positive)
  | .unknown => gap successionSource "Entstehung und künftige Bestimmung der Person des Nacherben bleiben zu prüfen"
  | .disputed => fact successionSource "Bestimmung der Person des Nacherben ist streitig" .disputed

structure FutureSuccessor where
  need : Need
  estate : String
  remaindermanPosition : String
  futureIdentity : FutureIdentity
  validRelationshipOfPriorAndSubsequentInheritance : Evidence := .unknown
  subsequentInheritanceStillPending : Evidence := .unknown
  deriving Repr

def FutureSuccessor.eligible (a : FutureSuccessor) (c : Context) : Guard := .all [
  a.need.qualifies c successionSource,
  .check "Nachlass und individuell geprüfte Nacherbenposition sind bestimmt"
    (!a.estate.isEmpty && !a.remaindermanPosition.isEmpty && a.remaindermanPosition == c.key.interest),
  fact successionSource "Diese genau bezeichnete Position beruht auf einer bestehenden konkreten Nacherbenanordnung"
    a.validRelationshipOfPriorAndSubsequentInheritance,
  a.futureIdentity.qualifies,
  fact successionSource "Die für diese Nacherbenstellung maßgebliche Nacherbfolge ist bis zum Prüfzeitpunkt noch nicht eingetreten"
    a.subsequentInheritanceStillPending]

inductive FundPower where | administration | application | both
  deriving BEq, Repr

inductive EntrustedStatus where
  | relinquished (loss : Occurrence) (actuallyCeasedForThisFund : Evidence) (afterAssignmentAtSharedTime : Evidence)
  | continues (legallyHelpsWithAdministrationOrApplication : Evidence)
  | unknown | disputed
  deriving Repr

structure EntrustedDuty where
  review : SubjectReview
  party : String
  mandate : String
  charged : Occurrence
  authority : FundPower
  wasResponsibleForThisSpecificFundUnderItsPurpose : Evidence := .unknown
  status : EntrustedStatus
  deriving Repr

def EntrustedDuty.lost (d : EntrustedDuty) (c : Context) : Guard := .all [
  d.review.bound c collectedSource,
  .check "Beauftragte Person, konkrete Beauftragung und ihre Ereigniskennung sind bezeichnet"
    (!d.party.isEmpty && !d.mandate.isEmpty && !d.charged.name.isEmpty),
  d.charged.observed c.assessedAt "Tatsächliche Berufung zur Verwaltung oder Verwendung im konkret verbundenen Sammlungszweck" [collectedSource],
  fact collectedSource (match d.authority with
      | .administration => "Diese Person war bei dieser Sammlung wirksam für die Verwaltung berufen"
      | .application => "Diese Person war bei dieser Sammlung wirksam für die zweckgemäße Verwendung berufen"
      | .both => "Diese Person war bei dieser Sammlung wirksam für Verwaltung und zweckgemäße Verwendung berufen")
    d.wasResponsibleForThisSpecificFundUnderItsPurpose,
  match d.status with
  | .relinquished event actual shared => .all [
    .check "Wegfall der konkreten Sammlungszuständigkeit ist als eigener Vorgang bestimmt" !event.name.isEmpty,
    event.observed c.assessedAt "Tatsächlicher Wegfall genau der belegten Zuständigkeit" [collectedSource],
    ordered collectedSource "Die Zuständigkeit endete nach ihrer übertragenen Übernahme" d.charged event shared,
    fact collectedSource "Die auf genau diese Aufgabe bezogene Befugnis ist rechtlich entfallen" actual]
  | .continues stillValid =>
    if stillValid == .no then gap collectedSource "Ein rechtlich bestimmter Wegfall dieses Aufgabenmandats fehlt"
    else .deny (fact collectedSource "Eine berufene Person führt die konkret zugeordnete Verantwortung rechtlich weiter" stillValid)
  | .unknown => gap collectedSource "Fortgeltung oder Wegfall gerade dieser Sammlungsbefugnis ist offen"
  | .disputed => fact collectedSource "Wegfall der entsprechenden Verantwortlichkeit ist streitig" .disputed]

structure PublicCampaign where
  review : SubjectReview
  appeal : String
  fund : String
  temporaryPurpose : String
  collected : Occurrence
  actuallyPublicCollection : Evidence := .unknown
  assetsActuallyCollectedThroughThisCampaign : Evidence := .unknown
  purposeIsTemporary : Evidence := .unknown
  delegations : List EntrustedDuty
  completeLegallyRelevantRegisterOfEarlierAndCurrentAssignments : Evidence := .unknown
  deriving Repr

def PublicCampaign.eligible (p : PublicCampaign) (c : Context) : Guard := .all [
  p.review.bound c collectedSource,
  .check "Öffentlicher Sammlungsaufruf, Sammelvermögen, Sammlungsvorgang und konkreter vorübergehender Zweck sind bezeichnet"
    (!p.appeal.isEmpty && !p.collected.name.isEmpty && !p.temporaryPurpose.isEmpty && c.scope == .collectedAssets p.fund),
  p.collected.observed c.assessedAt "Das konkrete Sammlungsvermögen ist tatsächlich zusammengebracht" [collectedSource],
  fact collectedSource "Die betreffende Sammlung war öffentlich" p.actuallyPublicCollection,
  fact collectedSource "Das identifizierte Vermögen stammt aus genau der rechtlich bezeichneten öffentlichen Sammlung"
    p.assetsActuallyCollectedThroughThisCampaign,
  fact collectedSource "Der konkret bezeichnete gesetzliche Sammlungszweck ist vorübergehend" p.purposeIsTemporary,
  fact collectedSource "Die vorgelegte Akte umfasst den früheren und aktuell zuständigen Bestand einschließlich etwaiger Nachbesetzungen"
    p.completeLegallyRelevantRegisterOfEarlierAndCurrentAssignments,
  (if p.delegations.isEmpty then gap collectedSource "Ein früher berufener und dann weggefallener Zuständigkeitsbestand ist noch nicht belegt"
    else .top),
  (if (p.delegations.map (·.mandate)).eraseDups.length != p.delegations.length then
    fact collectedSource "Derselbe Auftrag der Sammlung wird mehrfach in seinem Bestand beurteilt" .disputed
    else .top),
  chronology collectedSource (p.collected :: p.delegations.flatMap (fun d => d.charged ::
    match d.status with | .relinquished loss _ _ => [loss] | _ => [])),
  .all (p.delegations.map (·.lost c))]

inductive LocationState where
  | confirmedUnknown (whereaboutsFile : String) (searchedAndWhereaboutsActuallyUnknown : Evidence)
  | known (location : String) (locationEstablished : Evidence) (cannotReturn : Evidence) (cannotManageThisPropertyAffair : Evidence)
  | unresolved | disputed
  deriving Repr

inductive AbsenceRoute where | unknownWhereabouts | cannotReturnAndManage
  deriving BEq, Repr

def AbsenceRoute.source : AbsenceRoute → String
  | .unknownWhereabouts => absenteeSource
  | .cannotReturnAndManage => impedimentSource

structure AbsentPerson where
  need : Need
  person : String
  completedYears : Datum Nat
  actualAgeForThisPersonAtThisTime : Evidence := .unknown
  currentlyAbsent : Evidence := .unknown
  whereabouts : LocationState
  deriving Repr

def LocationState.qualifies (l : LocationState) (route : AbsenceRoute) : Guard :=
  let s := route.source
  match l,route with
  | .confirmedUnknown file verified,.unknownWhereabouts => .all [
      .check "Die für diese Person abgeglichene Aufenthaltsakte ist bezeichnet" !file.isEmpty,
      fact s "Der tatsächliche Aufenthalt ist in der konkret geprüften Lage unbekannt" verified]
  | .known loc verified cannotReturn cannotManage,.cannotReturnAndManage => .all [
      .check "Bekannter Aufenthalt des Abwesenden ist konkret bezeichnet" !loc.isEmpty,
      fact s "Dieser tatsächliche Aufenthalt ist bestätigt" verified,
      fact s "Die abwesende Person ist an der Rückkehr verhindert" cannotReturn,
      fact s "Die abwesende Person ist an der Besorgung gerade dieser Vermögensangelegenheit verhindert" cannotManage]
  | .known loc verified _ _,.unknownWhereabouts =>
    if loc.isEmpty || verified == .no then gap s "Der konkrete Aufenthaltsort ist noch festzustellen"
    else .deny (fact s "Der konkret bezeichnete Aufenthalt ist tatsächlich bekannt" verified)
  | .confirmedUnknown file verified,.cannotReturnAndManage =>
    if file.isEmpty || verified == .no then gap s "Ein feststehender Aufenthaltsort ist für diesen Weg noch zu klären"
    else .deny (fact s "Der tatsächliche Aufenthaltsort ist nach geprüfter Fallakte unbekannt" verified)
  | .unresolved,_ => gap s "Ob der tatsächliche Aufenthalt bekannt oder unbekannt ist, ist rechtlich festzustellen"
  | .disputed,_ => fact s "Tatsächlicher Aufenthalt und seine Feststellung im Fall sind streitig" .disputed

def AbsentPerson.qualifies (a : AbsentPerson) (c : Context) (route : AbsenceRoute) : Guard :=
  let s := route.source
  .all [a.need.qualifies c s,
    (match c.scope with
    | .propertyAffair subject _ => .check "Beurteilt wird die Vermögensangelegenheit gerade der festgestellten abwesenden Person" (subject == a.person)
    | _ => .check "Abwesenheitspflegschaft ist für genau diese Vermögensangelegenheit vorgesehen" false),
    fact s "Die konkret betroffene Person ist zum Prüfzeitpunkt tatsächlich abwesend" a.currentlyAbsent,
    fact s "Das vollendete Lebensalter ist für genau diese Person und diesen Prüfzeitpunkt rechtlich bestimmt" a.actualAgeForThisPersonAtThisTime,
    a.completedYears.checked "Rechtlich bestimmtes vollendetes Lebensalter gerade dieser Person" [s,majoritySource] (fun years =>
      fact majoritySource s!"Vollendetes Lebensalter von {years} Jahren am Bezugspunkt erfüllt die gesetzliche Volljährigkeitsgrenze"
        (if 18 ≤ years then .yes else .no)),
    a.whereabouts.qualifies route]

inductive InstrumentKind where | mandate | powerOfAttorney
  deriving BEq, Repr

structure PriorSafeguard where
  review : SubjectReview
  fromAbsentee : String
  caregiver : String
  instrument : String
  kind : InstrumentKind
  granted : Occurrence
  change : Occurrence
  genuinePriorProvisionInThisMatter : Evidence := .unknown
  theseChangedCircumstancesJustifyRevokingThisInstrument : Evidence := .unknown
  afterGrantAtSameTime : Evidence := .unknown
  deriving Repr

def PriorSafeguard.revocationGround (r : PriorSafeguard) (c : Context) (a : AbsentPerson) : Guard := .all [
  r.review.bound c precautionSource,
  .check "Frühere Vorsorge betrifft den Abwesenden, denselben Vermögensgegenstand und einen individuell bevollmächtigten oder beauftragten Dritten"
    (r.fromAbsentee == a.person && r.caregiver != a.person && !r.caregiver.isEmpty && !r.instrument.isEmpty &&
      !r.granted.name.isEmpty && !r.change.name.isEmpty),
  r.granted.observed c.assessedAt "Im Voraus getroffene einschlägige Vorsorge" [precautionSource],
  r.change.observed c.assessedAt "Tatsächlich veränderter Sachverhalt seit der Vorsorge" [precautionSource],
  ordered precautionSource "Die konkret bezeichneten neuen Umstände sind nach der vorsorgenden Erteilung eingetreten"
    r.granted r.change r.afterGrantAtSameTime,
  fact precautionSource (match r.kind with
    | .mandate => "Auftrag betrifft die konkrete fürsorgebedürftige Vermögensangelegenheit"
    | .powerOfAttorney => "Vollmacht betrifft die konkrete fürsorgebedürftige Vermögensangelegenheit") r.genuinePriorProvisionInThisMatter,
  fact precautionSource "Die neu festgestellten konkreten Umstände geben rechtlich Anlass zum Widerruf genau dieser Vorsorge"
    r.theseChangedCircumstancesJustifyRevokingThisInstrument]

inductive GroundKind where
  | uncertainParticipant | futureSuccessor | collectedProperty | absentee (route : AbsenceRoute) | despitePriorSafeguard (route : AbsenceRoute)
  deriving BEq, Repr

def GroundKind.source : GroundKind → String
  | .uncertainParticipant => participantSource
  | .futureSuccessor => successionSource
  | .collectedProperty => collectedSource
  | .absentee route => route.source
  | .despitePriorSafeguard _ => precautionSource

inductive AppointmentMeasure where | discretionary | required
  deriving BEq, DecidableEq, Repr

def GroundKind.measure : GroundKind → AppointmentMeasure
  | .uncertainParticipant | .futureSuccessor | .collectedProperty => .discretionary
  | .absentee _ | .despitePriorSafeguard _ => .required

inductive GroundEvidence where
  | participant (p : UnknownParticipant)
  | future (f : FutureSuccessor)
  | collected (p : PublicCampaign)
  | absent (a : AbsentPerson) (route : AbsenceRoute)
  | precaution (a : AbsentPerson) (route : AbsenceRoute) (review : PriorSafeguard)
  deriving Repr

def GroundEvidence.kind : GroundEvidence → GroundKind
  | .participant _ => .uncertainParticipant
  | .future _ => .futureSuccessor
  | .collected _ => .collectedProperty
  | .absent _ route => .absentee route
  | .precaution _ route _ => .despitePriorSafeguard route

def GroundEvidence.conditions (a : GroundEvidence) (c : Context) : Guard :=
  match a with
  | .participant p => p.eligible c
  | .future f => f.eligible c
  | .collected p => p.eligible c
  | .absent p route => p.qualifies c route
  | .precaution p route safeguard => .all [p.qualifies c route,safeguard.revocationGround c p]

structure Qualification where
  context : Context
  basis : GroundKind
  measure : AppointmentMeasure
  conditions : Guard
  deriving Repr

def GroundEvidence.evaluate (a : GroundEvidence) (c : Context) : Qualification :=
  ⟨c,a.kind,a.kind.measure,a.conditions c⟩

def Qualification.supports (q : Qualification) : Bool := q.conditions.established

theorem Qualification.supports_iff (q : Qualification) : q.supports = true ↔ q.conditions.Holds true :=
  Guard.established_iff _ _

end GermanLegalLean.BGB.OtherCuratorshipGrounds
