import GermanLegalLean.Statutes.BGB.PartnershipFormationAndSeat
import GermanLegalLean.Statutes.BGB.Deadlines

namespace GermanLegalLean.BGB.PartnershipRegistration

open PartnershipFormationAndSeat
open PaidBusinessManagement (fact gap chronology ordered)
open PerformanceBreach (Occurrence)
open Obligations (Datum)

abbrev applySource := "bgb.707.1.1.members-may-apply-to-court-at-the-seat"
abbrev nameSource := "bgb.707.2.1.1.a.company-name-required"
abbrev seatSource := "bgb.707.2.1.1.b.company-seat-required"
abbrev addressSource := "bgb.707.2.1.1.c.address-in-eu-member-state-required"
abbrev naturalPersonSource := "bgb.707.2.1.2.a.natural-person-partner-identification"
abbrev entitySource := "bgb.707.2.1.2.b.legal-entity-partner-identification"
abbrev authoritySource := "bgb.707.2.1.3.members-representation-authority-required"
abbrev assuranceSource := "bgb.707.2.1.4.assurance-of-no-commercial-or-partnership-registration-required"
abbrev updateCompanySource := "bgb.707.3.1.company-details-or-representation-change-must-be-filed"
abbrev updateMembershipSource := "bgb.707.3.2.departure-and-entry-must-be-filed"
abbrev allMembersSource := "bgb.707.4.1.all-members-file-subject-to-exceptions"
abbrev deathSource := "bgb.707.4.2.heirs-may-be-omitted-when-special-obstacles"
abbrev addressActorSource := "bgb.707.4.3.company-files-address-only-change"

structure Filing where
  ref : Ref
  identity : String
  court : String
  atTime : Tick
  received : Datum (Option Occurrence) := .unknown
  deriving Repr

def Filing.bound (a : Filing) (c : Company) (_source : String) : Guard := .all [
  c.canHoldRightsAndDebts a.atTime,
  .check "Konkret beurteilte Anmeldung, Gesellschaft und vorgesehenes Registergericht sind eindeutig bestimmt"
    (a.ref == c.formation.ref && !a.identity.isEmpty && !a.court.isEmpty)]

def Filing.receivedAt (a : Filing) (c : Company) (source : String) (answer : Occurrence → Guard) : Guard := .all [
  a.bound c source,
  a.received.checked "Tatsächlicher Eingang dieser Anmeldung beim bezeichneten Gericht" [source] fun
    | none => .bottom
    | some entry => .all [
      .check "Angemeldeter Zeitpunkt und tatsächlicher Zugang bezeichnen denselben konkret bewerteten Vorgang"
        (!entry.name.isEmpty && entry.atTime == a.atTime),
      entry.observed c.formation.asOf "Anmeldung wurde beim bezeichneten Gericht tatsächlich entgegengenommen" [source],
      chronology source [c.formation.founded,entry],answer entry]]

structure CourtDistrict where
  ref : Ref
  filing : String
  court : String
  localSeat : Location
  districtActuallyIncludesSeat : Evidence := .unknown
  courtLegallyKeepsThisRegisterForDistrict : Evidence := .unknown
  initialApplicationForDifferingSeatRequiresSeparateReview : Evidence := .unknown
  deriving Repr

def CourtDistrict.forFiling (d : CourtDistrict) (a : Filing) (c : Company) (seats : SeatReview) : Guard := .all [
  a.bound c applySource,
  .check "Gerichtsbezirk gehört zu genau diesem Registergericht und Anmeldevorgang" (d.ref == a.ref && d.filing == a.identity && d.court == a.court),
  if d.initialApplicationForDifferingSeatRequiresSeparateReview == .yes then
    gap applySource "Zuständigkeit der Erstanmeldung beim erst vorgesehenen abweichenden Vertragssitz bleibt eine eigene Rechtsfrage"
  else if d.initialApplicationForDifferingSeatRequiresSeparateReview == .disputed then
    fact applySource "Zuständigkeit der Erstanmeldung ist streitig" .disputed
  else .all [seats.withSeat c a.atTime fun place => .check "Der gesetzliche Sitz liegt im geprüften Gerichtsbezirk" (place == d.localSeat),
    fact applySource "Der konkret zuständige Gerichtsbezirk umfasst den ermittelten Sitz" d.districtActuallyIncludesSeat,
    fact applySource "Genau dieses Gericht ist für die Führung des Gesellschaftsregisters dieses Bezirks rechtlich zuständig"
      d.courtLegallyKeepsThisRegisterForDistrict]]

structure StreetAddress where
  street : String
  place : Location
  countryWasEuMemberAtFiling : Evidence := .unknown
  isAddressOfThisSociety : Evidence := .unknown
  deriving Repr

def StreetAddress.requiredContent (a : StreetAddress) : Guard := .all [a.place.identified addressSource,
  .check "Vollständige Anschrift der Gesellschaft ist bezeichnet" !a.street.isEmpty,
  (match a.place.country with
  | .germany => .top
  | .other _ => fact addressSource "Der Staat der konkreten Anschrift war beim Anmeldevorgang EU-Mitglied" a.countryWasEuMemberAtFiling
  | .unknown | .disputed => a.place.country.identified addressSource),
  fact addressSource "Anschrift ist dieser Gesellschaft rechtlich und tatsächlich zugeordnet" a.isAddressOfThisSociety]

structure NaturalPartnerFields where
  familyName : String
  givenNames : String
  dateOfBirth : Datum Deadlines.Date
  domicile : Location
  identifiedAsThisNaturalPerson : Evidence := .unknown
  deriving Repr

def NaturalPartnerFields.complete (n : NaturalPartnerFields) : Guard := .all [
  .check "Name und Vornamen der genau bezeichneten natürlichen Person sind angegeben"
    (!n.familyName.isEmpty && !n.givenNames.isEmpty),
  n.dateOfBirth.checked "Für die identifizierte Person angegebenes gültiges Kalenderdatum der Geburt" [naturalPersonSource] (fun _ => .top),
  n.domicile.identified naturalPersonSource,
  fact naturalPersonSource "Personenangaben sind konkret dieser natürlichen Person zugeordnet" n.identifiedAsThisNaturalPerson]

inductive PartnerRegistryDetails where
  | legallyRequired (registerName number : String) (forExactlyThisPartner : Evidence)
  | notPrescribed (affirmativelyChecked : Evidence)
  | unknown | disputed
  deriving Repr

def PartnerRegistryDetails.complete (r : PartnerRegistryDetails) : Guard :=
  match r with
  | .legallyRequired name number assigned => .all [
    .check "Gesetzlich vorgesehenes zuständiges Register und Registernummer sind angegeben" (!name.isEmpty && !number.isEmpty),
    fact entitySource "Register und Nummer betreffen gerade den als Gesellschafter angegebenen Rechtsträger" assigned]
  | .notPrescribed checked =>
    if checked == .yes then fact entitySource "Nach Prüfung verlangt das Gesetz für diesen Rechtsträger keinen Registereintrag als Angabe" .yes
    else if checked == .disputed then fact entitySource "Registerangabe für diesen Rechtsträger ist streitig" .disputed
    else gap entitySource "Gesetzliches Erfordernis einer Registerangabe für diesen Rechtsträger"
  | .unknown => gap entitySource "Gesetzlich vorgesehenes Register und Registernummer oder Prüfung der Ausnahme"
  | .disputed => fact entitySource "Gesetzliches Erfordernis der Registerangabe ist streitig" .disputed

structure EntityPartnerFields where
  legalName : String
  legalForm : String
  seat : Location
  registeredAs : PartnerRegistryDetails
  identifiedAsLegalPersonOrCapablePartnership : Evidence := .unknown
  deriving Repr

def EntityPartnerFields.complete (e : EntityPartnerFields) : Guard := .all [
  .check "Firma oder Name und die Rechtsform des Rechtsträgers sind angegeben" (!e.legalName.isEmpty && !e.legalForm.isEmpty),
  e.seat.identified entitySource,e.registeredAs.complete,
  fact entitySource "Eingetragene Angaben bezeichnen gerade die juristische Person oder rechtsfähige Personengesellschaft"
    e.identifiedAsLegalPersonOrCapablePartnership]

inductive PartnerDetails where
  | naturalPerson (fields : NaturalPartnerFields)
  | entity (fields : EntityPartnerFields)
  | unknown | disputed
  deriving Repr

structure PartnerRow where
  person : String
  details : PartnerDetails
  deriving Repr

def PartnerRow.complete (p : PartnerRow) : Guard :=
  match p.details with
  | .naturalPerson fields => fields.complete
  | .entity fields => fields.complete
  | .unknown => gap naturalPersonSource "Rechtsform und Identifizierungsangaben des konkreten Gesellschafters"
  | .disputed => fact entitySource "Rechtsform oder Identifizierungsangaben des konkreten Gesellschafters sind streitig" .disputed

structure AuthorityRow where
  person : String
  representation : String
  actualScopeAtFiling : Evidence := .unknown
  deriving Repr

def reportCovers (members reported : List String) : Bool :=
  distinctPeople reported && members.length == reported.length && members.all (fun person => reported.contains person)

structure Disclosure where
  ref : Ref
  forFiling : String
  name : Datum String
  seat : Datum Location
  address : Datum StreetAddress
  membership : Members
  partners : List PartnerRow
  powers : List AuthorityRow
  assuranceNoPriorCommercialOrPartnershipRegistration : Evidence := .unknown
  deriving Repr

def Disclosure.assigned (d : Disclosure) (a : Filing) (c : Company) (source : String) : Guard := .all [a.bound c source,
  .check "Die Angaben stehen in der tatsächlich geprüften Akte für genau diese beabsichtigte Anmeldung"
    (d.ref == a.ref && d.forFiling == a.identity)]

def Disclosure.namesCompany (d : Disclosure) (a : Filing) (c : Company) : Guard := .all [d.assigned a c nameSource,
  d.name.checked "Name der konkret anzumeldenden Gesellschaft" [nameSource] fun name =>
    .check "Name der konkret anzumeldenden Gesellschaft wurde angegeben" !name.isEmpty]

def Disclosure.statesSeat (d : Disclosure) (a : Filing) (c : Company) (seats : SeatReview) : Guard := .all [d.assigned a c seatSource,
  d.seat.checked "Als Sitz angemeldeter Ort" [seatSource] fun claimed =>
    seats.withSeat c a.atTime fun place => .check "Der rechtlich maßgebliche Sitz der Gesellschaft ist wie angegeben"
      (place == claimed)]

def Disclosure.statesAddress (d : Disclosure) (a : Filing) (c : Company) : Guard := .all [d.assigned a c addressSource,
  d.address.checked "Konkrete Anschrift der anzumeldenden Gesellschaft" [addressSource] StreetAddress.requiredContent]

def Disclosure.detailsFor (d : Disclosure) (a : Filing) (c : Company) (person : String) : Guard := .all [
  d.assigned a c naturalPersonSource,d.membership.matches c.formation a.atTime naturalPersonSource,
  .check "Identifizierungsangaben beziehen sich auf einen rechtlich beteiligten Gesellschafter" (d.membership.people.contains person),
  (match d.partners.filter (·.person == person) with
  | [] => .check "Identifizierungsangaben dieses Gesellschafters sind in der geprüften Anmeldung enthalten" false
  | [row] => row.complete
  | _ => fact naturalPersonSource "Mehrfache nicht zusammengeführte Identifizierungsangaben für denselben Gesellschafter" .disputed)]

def Disclosure.statesRepresentatives (d : Disclosure) (a : Filing) (c : Company) : Guard := .all [
  d.assigned a c authoritySource,d.membership.matches c.formation a.atTime authoritySource,
  .check "Vertretungsangaben sind genau dem vollständigen Kreis der aktuellen Gesellschafter zugeordnet"
    (reportCovers d.membership.people (d.powers.map (·.person))),
  .all (d.powers.map fun item => .all [
    .check "Vertretungsbefugnis ist für diese Person konkret beschrieben" !item.representation.isEmpty,
    fact authoritySource "Angegebene Vertretungsbefugnis entspricht der konkret zu diesem Zeitpunkt bestehenden Rechtslage" item.actualScopeAtFiling])]

def Disclosure.statesAllPublicDetails (d : Disclosure) (a : Filing) (c : Company) (seats : SeatReview) : Guard := .all [
  d.namesCompany a c,d.statesSeat a c seats,d.statesAddress a c,d.statesRepresentatives a c,
  .check "Die angegebenen Gesellschafter entsprechen vollständig dem in der Akte festgestellten Mitgliederkreis"
    (reportCovers d.membership.people (d.partners.map (·.person))),
  .all (d.membership.people.map (d.detailsFor a c))]

def Disclosure.containsAssurance (d : Disclosure) (a : Filing) (c : Company) : Guard := .all [
  d.assigned a c assuranceSource,
  fact assuranceSource "Anmeldung enthält die konkrete Versicherung, dass die Gesellschaft nicht bereits im Handels- oder Partnerschaftsregister eingetragen ist"
    d.assuranceNoPriorCommercialOrPartnershipRegistration]

def Disclosure.completeOrdinaryFiling (d : Disclosure) (a : Filing) (c : Company) (seats : SeatReview) : Guard :=
  .all [d.statesAllPublicDetails a c seats,d.containsAssurance a c]

inductive ChangeKind where
  | companyName (earlier later : String)
  | seat (earlier later : Location)
  | address (earlier later : String)
  | representation (member earlier later : String)
  | departure (member : String) (dueToDeath : Evidence)
  | admission (member : String)
  deriving Repr

def ChangeKind.source (k : ChangeKind) : String := match k with
  | .departure .. | .admission .. => updateMembershipSource
  | _ => updateCompanySource

def ChangeKind.addressOnly : ChangeKind → Bool
  | .address .. => true
  | _ => false

def ChangeKind.death : ChangeKind → Evidence
  | .departure _ cause => cause
  | _ => .no

def ChangeKind.meaningful (k : ChangeKind) : Guard :=
  let replaced := fun (before after : String) => !before.isEmpty && !after.isEmpty && before != after
  match k with
  | .companyName before after | .address before after => .check "Neue Angabe unterscheidet sich von der bisherigen Angabe" (replaced before after)
  | .seat before after => .all [before.identified updateCompanySource,after.identified updateCompanySource,
    .check "Der Sitz wurde an einen anderen Ort verlegt" (before != after)]
  | .representation member before after => .check "Vertretungsänderung ist für einen konkreten Gesellschafter bezeichnet"
    (!member.isEmpty && replaced before after)
  | .departure who _ | .admission who => .check "Ein- oder austretende Person ist konkret bezeichnet" !who.isEmpty

structure Change where
  ref : Ref
  happened : Occurrence
  kind : ChangeKind
  legallyChangedAtThatOccurrence : Evidence := .unknown
  deriving Repr

def Change.mustRegister (x : Change) (c : Company) (registration : RegisterReview) : Guard :=
  let source := x.kind.source
  let earlierEntries := match registration with
    | .entered entry => if entry.ref == x.ref && entry.register == .society then [entry.entered] else []
    | _ => []
  let coherent := chronology source (c.formation.founded :: x.happened :: earlierEntries)
  if !coherent.established then coherent
  else .all [c.canHoldRightsAndDebts x.happened.atTime,
    .check "Die konkrete Änderung ist derselben Gesellschaft und einem Vorgang zugeordnet" (x.ref == c.formation.ref && !x.happened.name.isEmpty),
    x.happened.observed c.formation.asOf "Die konkret bezeichnete Änderung ist tatsächlich eingetreten" [source],
    registration.activeAt c.formation .society x.happened.atTime source,
    x.kind.meaningful,
    fact source "Genau die konkret beschriebene Änderung ist für die eingetragene Gesellschaft wirksam eingetreten"
      x.legallyChangedAtThatOccurrence]

structure ChangesForFiling where
  items : List Change
  completeForExactlyThisFiling : Evidence := .unknown
  deriving Repr

inductive FilingReason where | initial | changes (file : ChangesForFiling)
  deriving Repr

def FilingReason.assigned (r : FilingReason) (a : Filing) (c : Company) (registration : RegisterReview) (source : String) : Guard :=
  match r with
  | .initial => a.bound c source
  | .changes f => .all [a.bound c source,
    .check "Die Änderungsanmeldung bezeichnet mindestens eine konkrete Änderung" !f.items.isEmpty,
    fact source "Die Akte enthält sämtliche mit genau dieser Anmeldung einzutragenden Änderungen" f.completeForExactlyThisFiling,
    .all (f.items.map fun x => .all [x.mustRegister c registration,
      .check "Festgestellte Änderung ist vor oder bei dem Anmeldevorgang eingetreten" (x.happened.atTime ≤ a.atTime)]),
    chronology source (c.formation.founded :: ((match a.received with
      | .found (some reached) => [reached]
      | _ => []) ++ f.items.map (·.happened)))]

def FilingReason.onlyAddress (r : FilingReason) : Guard :=
  match r with
  | .initial => .bottom
  | .changes f =>
    if f.completeForExactlyThisFiling == .yes then .check "Alle in dieser Anmeldung erfassten Änderungen betreffen ausschließlich die Anschrift"
      (!f.items.isEmpty && f.items.all (·.kind.addressOnly))
    else if f.completeForExactlyThisFiling == .disputed then fact addressActorSource "Vollständigkeit der Änderungsanmeldung ist streitig" .disputed
    else gap addressActorSource "Ob außer der Anschrift eine weitere Änderung bei derselben Anmeldung zu erfassen ist"

def FilingReason.membersRequired (r : FilingReason) (a : Filing) (c : Company) (registration : RegisterReview) : Guard :=
  .all [r.assigned a c registration allMembersSource,.deny r.onlyAddress]

def FilingReason.companyRequiredForAddress (r : FilingReason) (a : Filing) (c : Company) (registration : RegisterReview) : Guard :=
  .all [r.assigned a c registration addressActorSource,r.onlyAddress]

structure FilingParticipation where
  ref : Ref
  filing : String
  forParty : String
  acted : Occurrence
  legallyActsForPartyHere : Evidence := .unknown
  effectiveAtFilingSharedMarker : Evidence := .unknown
  deriving Repr

def FilingParticipation.countsFor (p : FilingParticipation) (a : Filing) (c : Company) (who source : String) : Guard := .all [
  .check "Anmeldungshandlung ist der konkreten Anmeldung und genau dieser rechtlich beteiligten Person zugeordnet"
    (p.ref == a.ref && p.filing == a.identity && p.forParty == who && !p.acted.name.isEmpty),
  p.acted.observed a.atTime "Anmeldungshandlung dieser Person ist konkret vollzogen" [source],
  a.receivedAt c source fun reached => .all [chronology source [c.formation.founded,p.acted,reached],
    followsOrSameEvent source "Belegte Mitwirkung war vor oder bei Eingang für diese Anmeldung wirksam"
      p.acted reached p.effectiveAtFilingSharedMarker],
  fact source "Die konkrete Anmeldungshandlung wirkt rechtlich für diese Person bei diesem Registervorgang" p.legallyActsForPartyHere]

structure Dispensation where
  court : String
  granted : Occurrence
  coversOmittingTheNecessaryHeirsOfThisMember : Evidence := .unknown
  deriving Repr

structure DeathFilingReview where
  ref : Ref
  deceasedPartner : String
  filing : String
  nextPartiesAsHeirs : List String
  legallyNecessaryHeirsIdentified : Evidence := .unknown
  specialObstaclesToTheirInvolvement : Evidence := .unknown
  continuesWithAllHeirs : Evidence := .unknown
  courtDispensation : Datum (Option Dispensation) := .unknown
  deriving Repr

def DeathFilingReview.matches (r : DeathFilingReview) (a : Filing) (f : FilingReason) : Guard :=
  if r.ref != a.ref || r.filing != a.identity then gap deathSource "Erbenprüfung gehört zu derselben Gesellschaft und Anmeldung"
  else match f with
    | .initial => .bottom
    | .changes file => .any (file.items.map fun change =>
      match change.kind with
      | .departure who cause => .all [.check "Prüfung betrifft den abgegangenen Gesellschafter" (who == r.deceasedPartner),
        fact deathSource "Gerade dieser Gesellschafter ist durch Tod ausgeschieden" cause]
      | _ => .bottom)

def DeathFilingReview.eligibleToOmit (r : DeathFilingReview) : Guard := .all [
  .deny (fact deathSource "Die Gesellschaft wird mit sämtlichen Erben dieses Gesellschafters fortgeführt" r.continuesWithAllHeirs),
  fact deathSource "Besondere Hindernisse stehen gerade der Mitwirkung dieser Erben entgegen" r.specialObstaclesToTheirInvolvement]

def DeathFilingReview.deathEvents (r : DeathFilingReview) (cause : FilingReason) : List Occurrence :=
  match cause with
  | .initial => []
  | .changes changes => changes.items.filterMap (fun event => match event.kind with
    | .departure name .yes => if name == r.deceasedPartner && event.ref == r.ref then some event.happened else none
    | _ => none)

def DeathFilingReview.actuallyDispensed (r : DeathFilingReview) (a : Filing) (c : Company) (cause : FilingReason) : Guard := .all [
  r.eligibleToOmit,
  r.courtDispensation.checked "Ermessensentscheidung über den konkreten Verzicht auf die Mitwirkung im Registerverfahren" [deathSource] fun
    | none => .bottom
    | some dispens => .all [
      .check "Entscheidung stammt vom Registergericht dieser konkret zugeordneten Anmeldung" (dispens.court == a.court && !dispens.granted.name.isEmpty),
      dispens.granted.observed c.formation.asOf "Das Registergericht hat den Verzicht auf die Erbenmitwirkung konkret bestätigt" [deathSource],
      a.receivedAt c deathSource (fun actual => chronology deathSource ([c.formation.founded,actual,dispens.granted] ++ r.deathEvents cause)),
      fact deathSource "Die konkrete gerichtliche Entscheidung erfasst das beantragte Weglassen der betroffenen Erben"
        dispens.coversOmittingTheNecessaryHeirsOfThisMember]]

structure DepartureFilingReview where
  ref : Ref
  filing : String
  departed : String
  ownParticipationStillLegallyRequired : Evidence := .unknown
  deriving Repr

structure FilingActors where
  members : Members
  participants : List FilingParticipation
  allRequiredParticipantsVerified : Evidence := .unknown
  deaths : Datum (List DeathFilingReview) := .unknown
  livingDepartures : Datum (List DepartureFilingReview) := .unknown
  deriving Repr

def FilingActors.participationFor (p : FilingActors) (a : Filing) (c : Company) (who source : String) : Guard :=
  let relevant := p.participants.filter (fun item => item.ref == a.ref && item.filing == a.identity && item.forParty == who)
  if relevant.isEmpty then
    if p.allRequiredParticipantsVerified == .yes then .check "Beteiligter hat an der vollständig geprüften Anmeldung mitgewirkt" false
    else gap source "Wirksame Anmeldungshandlung der konkret benötigten Person ist noch nicht vollständig belegt"
  else .all [chronology source (c.formation.founded :: relevant.map (·.acted)),
    .any (relevant.map (fun item => item.countsFor a c who source))]

def FilingActors.deathReview (p : FilingActors) (a : Filing) (cause : FilingReason) (who : String)
    (next : DeathFilingReview → Guard) : Guard :=
  p.deaths.checked "Rechtliche Beteiligung der Erben gerade des bezeichneten ausgeschiedenen Gesellschafters" [deathSource] fun reviews =>
    match reviews.filter (fun r => r.ref == a.ref && r.filing == a.identity && r.deceasedPartner == who) with
    | [] => gap deathSource "Pflicht zur Mitwirkung der konkret betroffenen Erben oder deren gesetzliche Ausnahme ist zu prüfen"
    | [review] => .all [review.matches a cause,next review]
    | _ => fact deathSource "Erbenakten zur Mitwirkung bei derselben Anmeldung sind nicht eindeutig zugeordnet" .disputed

def FilingActors.accountsForHeirs (p : FilingActors) (a : Filing) (c : Company) (cause : FilingReason) : Guard :=
  match cause with
  | .initial => .top
  | .changes file => .all (file.items.map fun x => match x.kind with
    | .departure person .yes => p.deathReview a cause person fun review => .any [
      review.actuallyDispensed a c cause,
      .all [fact deathSource "Der rechtlich notwendige Kreis der Erben ist vollständig festgestellt"
               review.legallyNecessaryHeirsIdentified,
        .check "Geprüfte Erben sind eindeutig bezeichnet" (distinctPeople review.nextPartiesAsHeirs),
        .all (review.nextPartiesAsHeirs.map (fun heir => p.participationFor a c heir deathSource))]]
    | .departure _ .unknown => gap deathSource "Ausscheiden durch Tod und mögliche Erbenmitwirkung sind offen"
    | .departure _ .disputed => fact deathSource "Ob der Gesellschafter durch Tod ausgeschieden ist, ist streitig" .disputed
    | _ => .top)

def FilingActors.accountsForLivingDepartures (p : FilingActors) (a : Filing) (c : Company) (cause : FilingReason) : Guard :=
  match cause with
  | .initial => .top
  | .changes changes => .all (changes.items.map fun change => match change.kind with
    | .departure person .no =>
      p.livingDepartures.checked "Rechtliches Erfordernis der Mitwirkung der tatsächlich ausgeschiedenen Person" [allMembersSource] fun reviews =>
        match reviews.filter (fun r => r.ref == a.ref && r.filing == a.identity && r.departed == person) with
        | [] => gap allMembersSource "Eigene Mitwirkung des konkret ausgeschiedenen Gesellschafters bei dieser Anmeldung"
        | [review] =>
          match review.ownParticipationStillLegallyRequired with
          | .yes => p.participationFor a c person allMembersSource
          | value => .deny (fact allMembersSource "Die bereits ausgeschiedene Person muss bei genau dieser Anmeldung weiter mitwirken" value)
        | _ => fact allMembersSource "Anwendbarkeit der Mitwirkungspflicht für diese bereits ausgeschiedene Person ist streitig" .disputed
    | _ => .top)

def FilingActors.membersFile (p : FilingActors) (a : Filing) (c : Company) (cause : FilingReason) (registration : RegisterReview) : Guard :=
  let deathFiles : List DeathFilingReview := match p.deaths with
    | .found files => files.filter (fun review => (review.matches a cause).established)
    | _ => []
  let heirs := deathFiles.flatMap (·.nextPartiesAsHeirs)
  let declaredDispensations : List Occurrence := deathFiles.filterMap (fun r => match r.courtDispensation with
    | .found (some decision) => if r.eligibleToOmit.established && decision.court == a.court &&
        decision.coversOmittingTheNecessaryHeirsOfThisMember == .yes then some decision.granted else none
    | _ => none)
  let departed := match p.livingDepartures with
    | .found files => files.filter (fun r => r.ref == a.ref && r.filing == a.identity && r.ownParticipationStillLegallyRequired == .yes) |>.map (·.departed)
    | _ => []
  let covered := p.members.people ++ heirs ++ departed
  let used := p.participants.filter (fun r => r.ref == a.ref && r.filing == a.identity && covered.contains r.forParty &&
    r.legallyActsForPartyHere == .yes)
  let events := match a.received with | .found (some reached) => reached :: used.map (·.acted) | _ => used.map (·.acted)
  let coherent := chronology allMembersSource (c.formation.founded :: (events ++ declaredDispensations))
  if !coherent.established then coherent
  else .all [cause.membersRequired a c registration,
    p.members.matches c.formation a.atTime allMembersSource,
    .all (p.members.people.map (fun person => p.participationFor a c person allMembersSource)),
    p.accountsForHeirs a c cause,p.accountsForLivingDepartures a c cause]

def FilingActors.heirsMayBeOmitted (p : FilingActors) (a : Filing) (c : Company) (cause : FilingReason)
    (registration : RegisterReview) (deceased : String) : Guard := .all [
  cause.assigned a c registration deathSource,
  p.deathReview a cause deceased DeathFilingReview.eligibleToOmit]

def FilingActors.companyFilesAddress (p : FilingActors) (a : Filing) (c : Company) (cause : FilingReason) (registration : RegisterReview) : Guard := .all [
  cause.companyRequiredForAddress a c registration,p.participationFor a c a.ref.company addressActorSource]

end GermanLegalLean.BGB.PartnershipRegistration
