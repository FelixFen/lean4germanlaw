import GermanLegalLean.Statutes.BGB.PaidBusinessManagement

namespace GermanLegalLean.BGB.PartnershipFormationAndSeat

open PaidBusinessManagement (fact gap chronology ordered)
open PerformanceBreach (Occurrence)
open Obligations (Datum)

abbrev formationSource := "bgb.705.1.1.formation-by-binding-agreement-to-further-common-purpose"
abbrev externalSource := "bgb.705.2.1.external-company-can-hold-rights-and-debts"
abbrev internalSource := "bgb.705.2.1.internal-company-organizes-members-relationship"
abbrev presumptionSource := "bgb.705.3.1.common-company-name-and-enterprise-presume-participation"
abbrev managementSeatSource := "bgb.706.0.1.actual-administrative-seat"
abbrev agreedSeatSource := "bgb.706.0.2.registered-company-can-have-agreed-domestic-seat"

structure Ref where
  company : String
  agreement : String
  deriving BEq, Repr

def Ref.identified (r : Ref) : Guard := .check "Gesellschaft und konkret geprüfter Gesellschaftsvertrag sind bezeichnet"
  (!r.company.isEmpty && !r.agreement.isEmpty)

def distinctPeople (people : List String) : Bool :=
  people.all (fun name => !name.isEmpty) && people.eraseDups.length == people.length

structure Formation where
  ref : Ref
  founded : Occurrence
  founders : List String
  purpose : String
  asOf : Tick
  boundToFurtherCommonPurposeAsAgreed : Evidence := .unknown
  concludedEffectiveSocietyAgreement : Evidence := .unknown
  lawApplies : Evidence := .unknown
  deriving Repr

def Formation.existsAt (c : Formation) (evaluated : Tick) : Guard := .all [
  c.ref.identified,
  .check "Mindestens zwei verschiedene Gründer und der gemeinsam gebundene Zweck sind konkret bezeichnet"
    (2 ≤ c.founders.length && distinctPeople c.founders && !c.purpose.isEmpty),
  .check "Gründungsvorgang und Bewertungszeitpunkt sind innerhalb der Fallakte bestimmt"
    (!c.founded.name.isEmpty && evaluated ≤ c.asOf),
  c.founded.observed evaluated "Der konkret zugeordnete Gesellschaftsvertrag ist tatsächlich geschlossen" [formationSource],
  fact formationSource "Die Gründer haben sich rechtlich verpflichtet, den gemeinsamen Zweck in der vereinbarten Weise zu fördern"
    c.boundToFurtherCommonPurposeAsAgreed,
  fact formationSource "Der konkret zugeordnete Gesellschaftsvertrag wurde wirksam geschlossen" c.concludedEffectiveSocietyAgreement,
  fact formationSource "Der gepinnte Rechtsstand gilt für diese Gesellschaft zum beurteilten Zeitpunkt" c.lawApplies]

def followsOrSameEvent (source label : String) (earlier later : Occurrence) (shared : Evidence) : Guard :=
  if earlier.name == later.name && earlier.atTime == later.atTime then .top
  else ordered source label earlier later shared

structure Members where
  ref : Ref
  atTime : Tick
  people : List String
  completeCurrentMembership : Evidence := .unknown
  deriving Repr

def Members.matches (m : Members) (c : Formation) (atTime : Tick) (source : String) : Guard := .all [
  c.existsAt atTime,
  .check "Mitgliederakte betrifft Gesellschaft und aktiven Mitgliederbestand genau zu diesem Zeitpunkt"
    (m.ref == c.ref && m.atTime == atTime && 2 ≤ m.people.length && distinctPeople m.people),
  fact source "Sämtliche zu diesem Zeitpunkt rechtlich beteiligten Gesellschafter sind eindeutig festgestellt" m.completeCurrentMembership]

structure ActualWill where
  ref : Ref
  establishedIn : Occurrence
  stillBindsAtEvaluation : Evidence := .unknown
  afterFormationAtSharedMarker : Evidence := .unknown
  participationAsSociety : Evidence := .unknown
  servesOnlyRelationsAmongMembers : Evidence := .unknown
  earlierCommonWillAdoptedInThisAgreement : Evidence := .unknown
  deriving Repr

def ActualWill.matches (p : ActualWill) (c : Formation) (atTime : Tick) : Guard :=
  if p.ref != c.ref then gap externalSource "Willensakte gehört nicht zu diesem Gesellschaftsvertrag"
  else .all [c.existsAt atTime,
    .check "Vorgang zur gemeinschaftlichen Willensbildung ist identifiziert" !p.establishedIn.name.isEmpty,
    p.establishedIn.observed atTime "Gemeinschaftlicher Wille für diese Gesellschaft ist tatsächlich ermittelt" [externalSource,internalSource],
    chronology externalSource [c.founded,p.establishedIn],
    (if p.establishedIn.atTime < c.founded.atTime then
      fact externalSource "Der zuvor gebildete gemeinsame Wille wurde wirksam in genau diesen Gesellschaftsvertrag übernommen"
        p.earlierCommonWillAdoptedInThisAgreement
    else followsOrSameEvent externalSource "Willensbildung trägt beim oder nach dem wirksamen Abschluss dieses Gesellschaftsvertrags"
      c.founded p.establishedIn p.afterFormationAtSharedMarker),
    fact externalSource "Diese konkrete Willensfeststellung ist für den Bewertungszeitpunkt rechtlich einschlägig" p.stillBindsAtEvaluation]

structure EnterprisePurpose where
  ref : Ref
  statedIn : Occurrence
  commonName : Datum String
  operatingAnEnterpriseIsCommonPurpose : Evidence := .unknown
  nameUsedForThisJointEnterprise : Evidence := .unknown
  relatesToCurrentPurposeAtEvaluation : Evidence := .unknown
  afterFormationAtSharedMarker : Evidence := .unknown
  earlierPurposeAdoptedInThisAgreement : Evidence := .unknown
  deriving Repr

def EnterprisePurpose.qualifies (p : EnterprisePurpose) (c : Formation) (atTime : Tick) : Guard :=
  if p.ref != c.ref then gap presumptionSource "Unternehmensakte gehört nicht zu diesem Gesellschaftsvertrag"
  else .all [c.existsAt atTime,
    .check "Vorgang zur Bestimmung des Unternehmenszwecks ist identifiziert" !p.statedIn.name.isEmpty,
    p.statedIn.observed atTime "Bestimmung des gemeinsamen Geschäftszwecks ist tatsächlich festgestellt" [presumptionSource],
    chronology presumptionSource [c.founded,p.statedIn],
    (if p.statedIn.atTime < c.founded.atTime then
      fact presumptionSource "Der früher gemeinsam bestimmte Unternehmenszweck wurde in den wirksamen Gesellschaftsvertrag übernommen"
        p.earlierPurposeAdoptedInThisAgreement
    else followsOrSameEvent presumptionSource "Der Unternehmenszweck gehört zu dieser wirksam gegründeten Gesellschaft"
      c.founded p.statedIn p.afterFormationAtSharedMarker),
    fact presumptionSource "Gegenstand der Gesellschaft ist am Prüfzeitpunkt der gemeinsam festgelegte Betrieb eines Unternehmens"
      p.operatingAnEnterpriseIsCommonPurpose,
    fact presumptionSource "Der konkret ermittelte Zweck gilt für diese Gesellschaft am Bewertungszeitpunkt" p.relatesToCurrentPurposeAtEvaluation,
    p.commonName.checked "Gemeinschaftlicher Name für den Betrieb des konkreten Unternehmens" [presumptionSource] fun name =>
      .check "Gemeinschaftlicher Unternehmensname ist bestimmt" !name.isEmpty,
    fact presumptionSource "Genau dieses Unternehmen soll unter diesem gemeinschaftlichen Namen betrieben werden"
      p.nameUsedForThisJointEnterprise]

structure Company where
  formation : Formation
  actual : Datum (Option ActualWill)
  enterprise : Datum (Option EnterprisePurpose)
  deriving Repr

def Company.actualWillAt (c : Company) (atTime : Tick) (external : Bool) : Guard :=
  let source := if external then externalSource else internalSource
  .all [c.formation.existsAt atTime,
    c.actual.checked "Rechtlich maßgeblicher von allen Beteiligten gebildeter Wille" [source] fun
      | none => gap source "Ein konkreter rechtserheblicher gemeinsamer Wille ist nicht belegt"
      | some p =>
        let scope := p.matches c.formation atTime
        if scope.established then
          let probed := if external then p.participationAsSociety else p.servesOnlyRelationsAmongMembers
          let other := if external then p.servesOnlyRelationsAmongMembers else p.participationAsSociety
          if probed == .disputed || other == .disputed || (probed == .yes && other == .yes) then
            fact source "Teilnahme als Gesellschaft und ausschließliches Innenverhältnis sind in dieser Akte widersprüchlich festgestellt" .disputed
          else if other == .yes then
            .deny (fact source "Für genau diesen Zeitpunkt ist die ausschließende andere gemeinschaftliche Organisationsform tatsächlich festgestellt" other)
          else fact source (if external then "Die Gesellschaft soll nach dem gemeinsamen Willen selbst am Rechtsverkehr teilnehmen"
            else "Der gemeinsame Wille richtet sich ausschließlich auf die Rechtsbeziehungen der Gesellschafter untereinander") probed
        else if scope.established false then gap source "Eine sachlich oder zeitlich fremde Willensfeststellung klärt diese Gesellschaftsform nicht"
        else scope]

def Company.presumesParticipation (c : Company) (atTime : Tick) : Guard := .all [c.formation.existsAt atTime,
  c.enterprise.checked "Gegenstand, gemeinschaftlicher Name und Betreiberrolle dieses Unternehmens" [presumptionSource] fun
    | none => .bottom
    | some purpose => purpose.qualifies c.formation atTime]

def Company.willChronology (c : Company) (atTime : Tick) : Guard :=
  let events := match c.actual,c.enterprise with
    | .found (some will),.found (some enterprise) =>
      if (will.matches c.formation atTime).established && (enterprise.qualifies c.formation atTime).established then
        [will.establishedIn,enterprise.statedIn]
      else []
    | _,_ => []
  chronology presumptionSource (c.formation.founded :: events)

def Company.presumptionRebutted (c : Company) (atTime : Tick) : Guard := .all [
  c.presumesParticipation atTime,
  c.willChronology atTime,
  let actual := c.actualWillAt atTime true
  if actual.established false && (c.formation.existsAt atTime).established then .deny actual
  else if actual.established then .bottom
  else gap presumptionSource "Ein positiv belegter Gegenbeleg zum vermuteten Teilnahme-Willen fehlt"]

def Company.canHoldRightsAndDebts (c : Company) (atTime : Tick) : Guard :=
  let coherent := c.willChronology atTime
  let actual := c.actualWillAt atTime true
  if !coherent.established then coherent
  else if actual.established || actual.established false then actual
  else if (actual.premises.any fun p => p.evidence == .disputed) then actual
  else .any [actual,c.presumesParticipation atTime]

def Company.internalOnly (c : Company) (atTime : Tick) : Guard :=
  let coherent := c.willChronology atTime
  if coherent.established then c.actualWillAt atTime false else coherent

/-- The listed rules for members also apply to the internal form under § 740(2). -/
def Company.memberRulesApply (c : Company) (atTime : Tick) : Guard := c.formation.existsAt atTime

inductive Register where
  | society | commercial | partnership
  deriving BEq, Repr

structure Registration where
  ref : Ref
  register : Register
  court : String
  number : String
  entered : Occurrence
  legallyEffective : Evidence := .unknown
  remainsEnteredThrough : Datum Tick := .unknown
  noPriorEffectiveEntry : Evidence := .unknown
  effectiveAtEqualMarker : Evidence := .unknown
  afterFormationAtSharedMarker : Evidence := .unknown
  deriving Repr

def Registration.identified (r : Registration) (c : Formation) (expected : Register) (source : String) : Guard :=
  if r.ref != c.ref || r.register != expected then gap source "Vorliegender Registerbeleg passt nicht zu dieser Gesellschaft und Registerart"
  else .all [c.existsAt r.entered.atTime,
    .check "Zuständiges Gericht, Registernummer und tatsächlicher Eintragungsvorgang sind bezeichnet"
      (!r.court.isEmpty && !r.number.isEmpty && !r.entered.name.isEmpty),
    r.entered.observed c.asOf "Konkrete Eintragung in dieses Register ist tatsächlich vollzogen" [source],
    chronology source [c.founded,r.entered],
    followsOrSameEvent source "Dieselbe Gesellschaft ist bei oder nach ihrem wirksamen Vertragsabschluss eingetragen"
      c.founded r.entered r.afterFormationAtSharedMarker,
    fact source "Die konkrete Eintragung entfaltet die für diese Registerart maßgebliche rechtliche Wirkung" r.legallyEffective]

def Registration.activeAt (r : Registration) (c : Formation) (expected : Register) (atTime : Tick) (source : String) : Guard :=
  let identified := r.identified c expected source
  if !identified.established then
    if identified.established false then gap source "Dieser unzureichende Eintragungsbeleg beweist kein vollständiges Fehlen einer Eintragung"
    else identified
  else if atTime < r.entered.atTime then
    if r.noPriorEffectiveEntry == .yes then .deny (fact source "Bis zur ersten Eintragung bestand kein rechtlich wirksamer Eintrag" .yes)
    else if r.noPriorEffectiveEntry == .disputed then fact source "Frühere Eintragung in diesem Register ist streitig" .disputed
    else gap source "Ob die spätere Eintragung die erste wirksame in diesem Register war"
  else .all [c.existsAt atTime,
    (if atTime == r.entered.atTime then fact source "Eintragung war im rechtlich bewerteten Moment bei gleicher Zeitmarke bereits wirksam"
      r.effectiveAtEqualMarker else .top),
    r.remainsEnteredThrough.checked "Zeitlich bestätigtes Fortbestehen gerade dieses Registereintrags" [source] fun through =>
      if atTime ≤ through then .top else gap source "Bis zum Prüfzeitpunkt bestätigtes Fortbestehen der Eintragung"]

inductive RegisterReview where
  | entered (entry : Registration)
  | notEntered (ref : Ref) (register : Register) (verifiedAt : Tick) (checkedAndNoEffectiveEntry : Evidence)
  | unknown | disputed
  deriving Repr

def RegisterReview.activeAt (a : RegisterReview) (c : Formation) (register : Register) (atTime : Tick) (source : String) : Guard :=
  match a with
  | .entered entry => entry.activeAt c register atTime source
  | .notEntered r i verified checked =>
    if r != c.ref || i != register || atTime != verified then gap source "Konkreter Registerbestand dieser Gesellschaft und dieser Zeit"
    else if checked == .yes then .deny (fact source "Maßgebliche Eintragung war zu diesem Zeitpunkt ausdrücklich nicht vorhanden" checked)
    else if checked == .disputed then fact source "Eintragung zu diesem Zeitpunkt ist streitig" checked
    else gap source "Für das konkrete Register ist noch kein abschließender Prüfungsausgang belegt"
  | .unknown => gap source "Konkreter Registerbestand zum entscheidenden Zeitpunkt"
  | .disputed => fact source "Eintragung im konkret bezeichneten Register ist streitig" .disputed

inductive Country where
  | germany | other (name : String) | unknown | disputed
  deriving BEq, Repr

def Country.identified (country : Country) (source : String) : Guard :=
  match country with
  | .germany => .top
  | .other name => .check "Ausländischer Staat ist konkret bezeichnet" !name.isEmpty
  | .unknown => gap source "Staat des maßgeblichen Orts ist noch nicht bestimmt"
  | .disputed => fact source "Staat des maßgeblichen Orts ist streitig" .disputed

def Country.domestic (country : Country) : Guard :=
  match country with
  | .germany => .top
  | .other _ => .all [country.identified agreedSeatSource,
    .check "Ein nachweislich ausländischer Sitz erfüllt die gesetzliche Inlandsvoraussetzung" false]
  | .unknown | .disputed => country.identified agreedSeatSource

structure Location where
  municipality : String
  country : Country
  deriving BEq, Repr

def Location.identified (p : Location) (source : String) : Guard := .all [
  .check "Politische Gemeinde ist eindeutig bestimmt" !p.municipality.isEmpty,
  p.country.identified source]

structure ManagementLocation where
  ref : Ref
  location : Location
  actualAt : Tick
  managedHereAtLegalTime : Evidence := .unknown
  deriving Repr

structure AgreedLocation where
  ref : Ref
  location : Location
  agreed : Occurrence
  legallyOperativeForSeatAtEvaluation : Evidence := .unknown
  afterFormationAtSharedMarker : Evidence := .unknown
  effectiveAtEqualMarker : Evidence := .unknown
  noEarlierEffectiveSeatAgreement : Evidence := .unknown
  earlierAgreementAdoptedInThisCompany : Evidence := .unknown
  deriving Repr

structure SeatReview where
  administration : Datum ManagementLocation
  agreement : Datum (Option AgreedLocation)
  registration : RegisterReview
  deriving Repr

def SeatReview.withContractSeat (s : SeatReview) (c : Company) (atTime : Tick) (next : Location → Guard) : Guard := .all [
  c.canHoldRightsAndDebts atTime,
  s.registration.activeAt c.formation .society atTime agreedSeatSource,
  s.agreement.checked "Ein wirksamer inländischer Vertragssitz ist bezeichnet" [agreedSeatSource] fun
    | none => .bottom
    | some chosen =>
      if chosen.ref != c.formation.ref then gap agreedSeatSource "Sitzvereinbarung für genau diese eingetragene Gesellschaft"
      else if atTime < chosen.agreed.atTime then
        if chosen.noEarlierEffectiveSeatAgreement == .yes then
          .deny (fact agreedSeatSource "Bis zur späteren Vereinbarung bestand nach der geprüften Akte kein anderer wirksamer Vertragssitz" .yes)
        else if chosen.noEarlierEffectiveSeatAgreement == .disputed then
          fact agreedSeatSource "Ein früherer wirksamer Vertragssitz der eingetragenen Gesellschaft ist streitig" .disputed
        else gap agreedSeatSource "Die spätere Sitzvereinbarung klärt einen vorher gültigen Vertragssitz noch nicht"
      else .all [chosen.location.identified agreedSeatSource,
        .check "Vorgang zur Festlegung des vereinbarten Sitzes ist eindeutig bestimmt" !chosen.agreed.name.isEmpty,
        chosen.agreed.observed atTime "Gesellschafter haben den Sitz wirksam vereinbart" [agreedSeatSource],
        chronology agreedSeatSource (c.formation.founded :: chosen.agreed :: (match s.registration with
          | .entered entry => if entry.ref == c.formation.ref && entry.register == .society then [entry.entered] else []
          | _ => [])),
        (if chosen.agreed.atTime < c.formation.founded.atTime then
          fact agreedSeatSource "Die vor Gründung getroffene Sitzabrede wurde wirksam in genau diesen Gesellschaftsvertrag übernommen"
            chosen.earlierAgreementAdoptedInThisCompany
        else followsOrSameEvent agreedSeatSource "Die Sitzvereinbarung gehört bei oder nach Gründung zu diesem Gesellschaftsvertrag"
          c.formation.founded chosen.agreed chosen.afterFormationAtSharedMarker),
        (if chosen.agreed.atTime == atTime then fact agreedSeatSource "Sitzvereinbarung war im geprüften Moment bereits wirksam"
          chosen.effectiveAtEqualMarker else .top),
        chosen.location.country.domestic,
        fact agreedSeatSource "Sitzvereinbarung ist für die Gesellschaft am Prüfzeitpunkt rechtlich bindend"
          chosen.legallyOperativeForSeatAtEvaluation,next chosen.location]]

def SeatReview.withAdministrativeSeat (s : SeatReview) (c : Company) (atTime : Tick) (next : Location → Guard) : Guard := .all [
  c.canHoldRightsAndDebts atTime,
  .deny (s.withContractSeat c atTime (fun _ => .top)),
  s.administration.checked "Ort der tatsächlichen Geschäftsführung zu diesem Zeitpunkt" [managementSeatSource] fun actual =>
    if actual.ref != c.formation.ref || actual.actualAt != atTime then
      gap managementSeatSource "Der ermittelte Verwaltungsort muss dieselbe Gesellschaft und den Prüfzeitpunkt betreffen"
    else .all [actual.location.identified managementSeatSource,
      fact managementSeatSource "Die Geschäfte dieser Gesellschaft wurden in diesem Ort zum geprüften Zeitpunkt tatsächlich geführt"
        actual.managedHereAtLegalTime,next actual.location]]

def SeatReview.withSeat (s : SeatReview) (c : Company) (atTime : Tick) (next : Location → Guard) : Guard :=
  .any [s.withContractSeat c atTime next,s.withAdministrativeSeat c atTime next]

structure PublicParticipation where
  ref : Ref
  action : Occurrence
  authority : Members
  companyActuallyActedInLegalRelations : Evidence := .unknown
  everyMemberConsentedToThisParticipation : Evidence := .unknown
  afterFormationAtSharedMarker : Evidence := .unknown
  deriving Repr

def PublicParticipation.showsOutwardExistence (p : PublicParticipation) (c : Company) (atTime : Tick) : Guard :=
  let source := externalSource
  if p.ref != c.formation.ref then gap source "Auftreten im Rechtsverkehr betrifft eine andere Gesellschaft"
  else .all [c.canHoldRightsAndDebts atTime,
    p.authority.matches c.formation p.action.atTime source,
    .check "Konkretes Auftreten im Rechtsverkehr ist eindeutig identifiziert" !p.action.name.isEmpty,
    p.action.observed atTime "Die Gesellschaft ist als solche tatsächlich im Rechtsverkehr aufgetreten" [source],
    chronology source [c.formation.founded,p.action],
    followsOrSameEvent source "Das Unternehmen ist als konkret gegründete Gesellschaft aufgetreten"
      c.formation.founded p.action p.afterFormationAtSharedMarker,
    fact source "Die Gesellschaft hat in dem festgestellten Vorgang tatsächlich nach außen teilgenommen"
      p.companyActuallyActedInLegalRelations,
    fact source "Sämtliche zu diesem Zeitpunkt beteiligten Gesellschafter haben dem konkreten Auftreten nach § 719 Absatz 1 zugestimmt"
      p.everyMemberConsentedToThisParticipation]

def Company.existsOutwardlyBy (c : Company) (p : Datum (Option PublicParticipation))
    (registration : RegisterReview) (atTime : Tick) : Guard := .all [c.canHoldRightsAndDebts atTime,
  .any [p.checked "Tatsächliche Teilnahme am Rechtsverkehr mit Zustimmung sämtlicher Gesellschafter" [externalSource] fun
      | none => .bottom
      | some appeared => appeared.showsOutwardExistence c atTime,
    registration.activeAt c.formation .society atTime externalSource]]

end GermanLegalLean.BGB.PartnershipFormationAndSeat
