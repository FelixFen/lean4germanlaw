import GermanLegalLean.Statutes.BGB.CustodyAgreements

namespace GermanLegalLean.BGB.InnkeeperLiability

open PaidBusinessManagement (fact gap chronology)
open CustodyAgreements (sameEvent followsOrCoincides)
open PerformanceBreach (Occurrence)
open Obligations (Datum)

abbrev liabilitySource := "bgb.701.1.1.commercial-innkeeper-compensates-damage-to-guests-introduced-property"
abbrev insideSource := "bgb.701.2.1.1.brought-to-inn-during-guest-admission"
abbrev designatedSource := "bgb.701.2.1.1.taken-to-designated-outside-location-during-admission"
abbrev custodyDuringSource := "bgb.701.2.1.1.taken-into-external-custody-during-admission"
abbrev custodyAroundSource := "bgb.701.2.1.2.taken-into-custody-within-reasonable-interval-around-admission"
abbrev staffSource := "bgb.701.2.2.staff-appointed-or-reasonably-appearing-appointed"
abbrev guestCauseSource := "bgb.701.3.1.loss-caused-by-guest-companion-or-admitted-person"
abbrev intrinsicCauseSource := "bgb.701.3.1.loss-caused-by-nature-of-property"
abbrev forceCauseSource := "bgb.701.3.1.loss-caused-by-force-majeure"
abbrev vehicleSource := "bgb.701.4.1.exclude-vehicles"
abbrev inVehicleSource := "bgb.701.4.1.exclude-property-left-in-vehicle"
abbrev animalSource := "bgb.701.4.1.exclude-living-animals"

structure StayRef where
  booking : String
  establishment : String
  innkeeper : String
  guest : String
  deriving BEq, Repr

structure Stay where
  ref : StayRef
  admitted : Occurrence
  left : Datum (Option Occurrence)
  asOf : Tick
  innkeeperProfessionallyOffersLodging : Evidence := .unknown
  actuallyAcceptedThisGuestInThatBusiness : Evidence := .unknown
  pinnedLawApplies : Evidence := .unknown
  deriving Repr

def Stay.bound (s : Stay) (source : String) : Guard := .all [
  .check "Beherbergungsbetrieb, konkreter Aufenthalt und die beiden unterschiedlichen Beteiligten sind bezeichnet"
    (!s.ref.booking.isEmpty && !s.ref.establishment.isEmpty && !s.ref.innkeeper.isEmpty && !s.ref.guest.isEmpty &&
      s.ref.innkeeper != s.ref.guest && !s.admitted.name.isEmpty),
  s.admitted.observed s.asOf "Genau dieser Gast wurde tatsächlich zur Beherbergung aufgenommen" [source],
  fact source "Der bezeichnete Gastwirt nimmt in diesem konkreten Betrieb gewerbsmäßig fremde Gäste zur Beherbergung auf" s.innkeeperProfessionallyOffersLodging,
  fact source "Diese Person wurde im Betrieb des bezeichneten Gastwirts tatsächlich als Gast aufgenommen"
    s.actuallyAcceptedThisGuestInThatBusiness,
  fact source "Für die konkrete Rechtsfrage ist der gepinnte Normenstand zeitlich und sachlich einschlägig" s.pinnedLawApplies]

def Stay.withEnd (s : Stay) (source : String) (answer : Option Occurrence → Guard) : Guard :=
  s.left.checked "Rechtlich maßgebliches tatsächliches Ende des aufgenommenen Aufenthalts" [source] fun
    | none => answer none
    | some leave => .all [
      .check "Der tatsächlich beendete Aufenthalt ist einem konkreten Ende zugeordnet" !leave.name.isEmpty,
      leave.observed s.asOf "Ende dieser tatsächlichen Aufnahme ist konkret nachgewiesen" [source],
      chronology source [s.admitted,leave],
      .check "Die konkrete Aufnahme liegt vor Beendigung dieses Aufenthalts" (s.admitted.atTime ≤ leave.atTime),answer (some leave)]

def Stay.during (s : Stay) (whenBrought : Occurrence) (afterAdmissionAtSharedMark beforeEndAtSharedMark : Evidence)
    (source : String) : Guard := .all [s.bound source,
  followsOrCoincides source "Sache wurde bereits während der tatsächlichen Aufnahme als Gast eingebracht"
    s.admitted whenBrought afterAdmissionAtSharedMark,
  s.withEnd source fun
    | none => .top
    | some leave => .all [chronology source [s.admitted,whenBrought,leave],
      PaidBusinessManagement.ordered source "Einbringung fällt vor das tatsächliche Ende dieser Aufnahme" whenBrought leave beforeEndAtSharedMark]]

inductive PropertyKind where
  | ordinary | money | securities | precious | otherValuable | vehicle | livingAnimal | unknown | disputed
  deriving BEq, Repr

structure PropertyRef where
  stay : StayRef
  item : String
  deriving BEq, Repr

structure Property where
  ref : PropertyRef
  kind : PropertyKind
  kindActuallyAssignedToItem : Evidence := .unknown
  deriving Repr

def Property.bound (p : Property) (s : Stay) (source : String) : Guard := .all [
  .check "Konkreter Gegenstand gehört zu genau diesem Aufenthalt" (p.ref.stay == s.ref && !p.ref.item.isEmpty),
  fact source "Sachliche Einordnung betrifft den rechtlich geprüften konkreten Gegenstand" p.kindActuallyAssignedToItem]

inductive StaffAuthority where
  | assignedToTask (wasActuallyAppointedForThisTask : Evidence)
  | apparent (reasonablyAppearedAppointedForThisTask : Evidence)
  | neither (bothAffirmativelyExcluded : Evidence)
  | unknown | disputed
  deriving Repr

def StaffAuthority.qualifies (r : StaffAuthority) : Guard :=
  match r with
  | .assignedToTask known => fact staffSource "Person war für die konkrete Anweisung oder Obhutsübernahme bestellt" known
  | .apparent known => fact staffSource "Person war nach den bestätigten Umständen für genau diese Handlung als bestellt anzusehen" known
  | .neither known => if known == .yes then .deny (fact staffSource "Bestellung und zurechenbarer Anschein sind ausdrücklich ausgeschlossen" known)
    else if known == .disputed then fact staffSource "Bestellung oder zurechenbarer Anschein sind streitig" known
    else gap staffSource "Bestellung oder konkrete zugerechnete Erscheinung als zur Handlung bestellte Person"
  | .unknown => gap staffSource "Bestellung oder zurechenbarer Anschein für diese Anweisung oder Obhutsübernahme"
  | .disputed => fact staffSource "Bestellung für die konkrete Handlung ist streitig" .disputed

inductive UndertakingActor where
  | innkeeper (who : String)
  | staff (who : String) (ofInn : String) (worksForInnInThisMatter : Evidence) (authority : StaffAuthority)
  deriving Repr

def UndertakingActor.qualifies (a : UndertakingActor) (s : Stay) (source : String) : Guard :=
  match a with
  | .innkeeper who => fact source "Anweisung oder Obhut stammt vom tatsächlichen Gastwirt"
      (if who == s.ref.innkeeper then .yes else .no)
  | .staff who inn related authority => .all [
    .check "Die handelnde Person gehört gerade zu dem in diesem Aufenthalt betroffenen Gastwirt"
      (!who.isEmpty && who != s.ref.guest && inn == s.ref.innkeeper),
    fact staffSource "Person zählt hinsichtlich genau dieser Handlung tatsächlich zu den Leuten dieses Gastwirts" related,
    authority.qualifies]

structure Designation where
  ref : StayRef
  outdoorsPlace : String
  timeslot : Occurrence
  instructedBy : UndertakingActor
  actualInstructionBelongsToThisBringing : Evidence := .unknown
  legallyOperativeByPlacementAtSharedMark : Evidence := .unknown
  generalDeterminationByInnkeeper : Datum (Option Evidence) := .found none
  deriving Repr

def Designation.bound (d : Designation) (s : Stay) (broughtTo : String) (bringing : Occurrence) : Guard := .all [
  .check "Bezeichnete Stelle außerhalb der Gastwirtschaft gehört zum selben Aufenthalt und tatsächlichen Ort"
    (d.ref == s.ref && !broughtTo.isEmpty && d.outdoorsPlace == broughtTo),
  d.timeslot.observed s.asOf "Konkrete Anweisung oder allgemeine Bestimmung eines Orts durch den Gastwirt ist belegt" [designatedSource],
  chronology designatedSource [s.admitted,d.timeslot,bringing],
  followsOrCoincides designatedSource "Die durch den Gastwirt oder zuständige Leute bestimmte Stelle galt bereits bei Einbringen"
    d.timeslot bringing d.legallyOperativeByPlacementAtSharedMark,
  d.instructedBy.qualifies s designatedSource,
  d.generalDeterminationByInnkeeper.checked "Konkrete Ortsanweisung oder allgemeine Bestimmung des Ortes" [designatedSource] fun
    | none => .top
    | some attributable => fact designatedSource "Allgemeine Bestimmung dieses Ortes stammt rechtlich vom Gastwirt selbst"
        attributable,
  fact designatedSource "Bezeichnete Anweisung oder allgemeine Bestimmung deckt genau die hiervon betroffene Einbringung"
    d.actualInstructionBelongsToThisBringing]

inductive AroundStay where
  | before (reasonableTime : Evidence) (beforeAdmissionAtSharedMark : Evidence)
  | after (reasonableTime : Evidence) (afterEndAtSharedMark : Evidence)
  deriving Repr

inductive BringingRoute where
  | withinInn (physicallyInsideThisEstablishment : Evidence)
  | designatedOutside (place : String) (designation : Designation)
  | takenOutside (who : UndertakingActor) (actualCustodyOfThisItem : Evidence)
  | takenAroundAdmission (who : UndertakingActor) (actualCustodyOfThisItem : Evidence) (which : AroundStay)
  | unknown | disputed
  deriving Repr

structure Bringing where
  ref : PropertyRef
  occurred : Occurrence
  route : BringingRoute
  afterAdmissionAtSharedMark : Evidence := .unknown
  beforeEndAtSharedMark : Evidence := .unknown
  attributableToThisGuestAndStay : Evidence := .unknown
  deriving Repr

def Bringing.source (b : Bringing) : String :=
  match b.route with
  | .withinInn _ => insideSource | .designatedOutside _ _ => designatedSource
  | .takenOutside _ _ => custodyDuringSource | .takenAroundAdmission _ _ _ => custodyAroundSource
  | _ => liabilitySource

def Bringing.relatedEvents (b : Bringing) (s : Stay) : List Occurrence :=
  let stayDates := match s.left with | .found (some leave) => [s.admitted,leave] | _ => [s.admitted]
  b.occurred :: stayDates ++
    (match b.route with
    | .designatedOutside _ condition => if condition.ref == s.ref then [condition.timeslot] else []
    | _ => [])

def Bringing.introduced (b : Bringing) (p : Property) (s : Stay) : Guard :=
  let source := b.source
  .all [s.bound source,p.bound s source,
    .check "Nachweis betrifft diese Sache, den konkreten Aufenthaltsbezug und den tatsächlichen Einbringungsvorgang"
      (b.ref == p.ref && !b.occurred.name.isEmpty),
    b.occurred.observed s.asOf "Sache wurde tatsächlich an die bezeichnete Stelle gebracht oder wirksam in Obhut genommen" [source],
    fact source "Vorgang ist der Aufnahme genau dieses Gastes in dem Betrieb rechtlich und tatsächlich zugeordnet" b.attributableToThisGuestAndStay,
    match b.route with
    | .withinInn known => .all [s.during b.occurred b.afterAdmissionAtSharedMark b.beforeEndAtSharedMark source,
      fact source "Sache wurde an eine Stelle innerhalb genau dieser Gastwirtschaft gebracht" known]
    | .designatedOutside place condition => .all [s.during b.occurred b.afterAdmissionAtSharedMark b.beforeEndAtSharedMark source,
      condition.bound s place b.occurred]
    | .takenOutside who known => .all [s.during b.occurred b.afterAdmissionAtSharedMark b.beforeEndAtSharedMark source,
      who.qualifies s source,fact source "Sache wurde außerhalb der Gastwirtschaft tatsächlich für diesen Gast in Obhut genommen" known]
    | .takenAroundAdmission who known phase => .all [who.qualifies s source,
      fact source "Sache wurde nachweislich gerade im Zusammenhang mit diesem Aufenthalt vom zuständigen Betrieb in Obhut genommen" known,
      match phase with
      | .before reasonable shared => .all [chronology source [s.admitted,b.occurred],
        PaidBusinessManagement.ordered source "Obhutsübernahme erfolgte vor der rechtlich zugeordneten Aufnahme" b.occurred s.admitted shared,
        fact source "Zeitspanne der Obhutsübernahme vor Aufnahme ist für diesen Aufenthalt rechtlich angemessen" reasonable]
      | .after reasonable shared => s.withEnd source fun
        | none => .bottom
        | some leave => .all [chronology source [s.admitted,leave,b.occurred],
          PaidBusinessManagement.ordered source "Obhutsübernahme erfolgte nach dem tatsächlichen Ende dieses Aufenthalts" leave b.occurred shared,
          fact source "Zeitspanne der Obhutsübernahme nach Aufnahmeende ist für diesen Aufenthalt rechtlich angemessen" reasonable]]
    | .unknown => gap source "Zutreffender Weg der Einbringung oder Obhutsübernahme"
    | .disputed => fact source "Einbringung oder Obhutsübernahme ist für diesen Gegenstand streitig" .disputed]

inductive DamageKind where | loss | destruction | damage | unknown | disputed
  deriving BEq, Repr

inductive ProtectionAtDamage where
  | persists (legallyStillInTheScopeOfThisIntroduction : Evidence)
  | alreadyReturned (object : PropertyRef) (actualReturn : Occurrence)
      (returnEndedExposureForThisItem : Evidence) (returnedBeforeDamageAtSharedMark : Evidence)
      (afterThisIntroductionAtSharedMark : Evidence := .unknown)
  | outsideForAnotherReason (positivelyOutsideProtectedScope : Evidence)
  | unknown | disputed
  deriving Repr

structure Damage where
  ref : PropertyRef
  lossId : String
  claimant : String
  occurred : Occurrence
  kind : DamageKind
  cents : Datum Nat
  legallyCausedThisDamageToThisGuest : Evidence := .unknown
  happenedAfterIntroductionAtSharedMark : Evidence := .unknown
  protection : ProtectionAtDamage := .unknown
  deriving Repr

def Damage.inProtectedScope (l : Damage) (b : Bringing) (s : Stay) : Guard :=
  match l.protection with
  | .persists established => fact liabilitySource "Die eingeführte Sache stand gerade bei diesem Verlust oder Schaden weiterhin im rechtlich erfassten Zusammenhang mit dem Einbringen" established
  | .alreadyReturned item returnEvent closed shared afterIntro =>
    if item != b.ref then gap liabilitySource "Beendigung des Schutzbereichs muss dieselbe konkret eingebrachte Sache betreffen"
    else
      let release := .all [returnEvent.observed s.asOf "Tatsächliche Rückgabe genau dieser zuvor eingebrachten Sache" [liabilitySource],
        chronology liabilitySource (l.occurred :: returnEvent :: b.relatedEvents s),
        PaidBusinessManagement.ordered liabilitySource "Die konkret verwertete Rückgabe erfolgte erst nach genau dieser Einbringung"
          b.occurred returnEvent afterIntro,
        PaidBusinessManagement.ordered liabilitySource "Die Rückgabe lag vor dem tatsächlich danach erlittenen Verlust oder Schaden" returnEvent l.occurred shared,
        fact liabilitySource "Die konkret erfolgte Rückgabe beendete den gesetzlichen Schutzbereich dieser Einbringung" closed]
      if release.established false then gap liabilitySource "Aus einer nicht wirksamen oder späteren Rückgabe folgt nicht automatisch fortdauernder Schutz"
      else .deny release
  | .outsideForAnotherReason established =>
    if established == .yes then .deny (fact liabilitySource "Konkreter Schaden geschah eindeutig außerhalb des erfassten Zusammenhangs zur Einbringung" established)
    else if established == .disputed then fact liabilitySource "Geprüfter zeitlicher Schutzbereich ist streitig" established
    else gap liabilitySource "Fortdauernder Zusammenhang des konkreten Schadens mit dieser Einbringung"
  | .unknown => gap liabilitySource "Zugehörigkeit der Sache zum konkret relevanten Schutzbereich im Zeitpunkt des Schadens"
  | .disputed => fact liabilitySource "Schutzbereich für die eingebrachte Sache im Zeitpunkt des konkreten Schadens ist streitig" .disputed

def Damage.bound (l : Damage) (b : Bringing) (p : Property) (s : Stay) : Guard := .all [
  b.introduced p s,
  .check "Schaden ist der eingebrachten Sache, dem individuellen Schaden und dem betroffenen Gast zugeordnet"
    (l.ref == p.ref && !l.lossId.isEmpty && l.claimant == s.ref.guest && !l.occurred.name.isEmpty),
  l.occurred.observed s.asOf "Konkreter Verlust, die Zerstörung oder Beschädigung trat tatsächlich ein" [liabilitySource],
  chronology liabilitySource (l.occurred :: b.relatedEvents s),
  followsOrCoincides liabilitySource "Schadensereignis betrifft die tatsächlich bereits eingebrachte Sache"
    b.occurred l.occurred l.happenedAfterIntroductionAtSharedMark,
  (match l.kind with
  | .loss | .destruction | .damage => .top
  | .unknown => gap liabilitySource "Einordnung des konkret geltend gemachten Schadens als Verlust, Zerstörung oder Beschädigung"
  | .disputed => fact liabilitySource "Einschlägige Schadensart ist streitig" .disputed),
  fact liabilitySource "Genau dieser Verlust, diese Zerstörung oder Beschädigung verursachte dem konkreten Gast den angegebenen Schaden"
    l.legallyCausedThisDamageToThisGuest,l.inProtectedScope b s]

structure ExcludedCauses where
  ref : PropertyRef
  lossId : String
  guestCaused : Evidence := .unknown
  companionOfGuestCaused : Evidence := .unknown
  personAdmittedByGuestCaused : Evidence := .unknown
  inherentNatureCaused : Evidence := .unknown
  forceMajeureCaused : Evidence := .unknown
  deriving Repr

def ExcludedCauses.blocks (e : ExcludedCauses) (l : Damage) : Guard :=
  if e.ref != l.ref || e.lossId != l.lossId then gap guestCauseSource "Ursachenprüfung für genau diesen konkreten eingetretenen Schaden und Gegenstand"
  else .any [
    fact guestCauseSource "Derselbe Verlust oder Schaden wurde rechtlich zurechenbar vom Gast verursacht" e.guestCaused,
    fact guestCauseSource "Derselbe Verlust oder Schaden wurde rechtlich zurechenbar von einem konkreten Begleiter des Gastes verursacht" e.companionOfGuestCaused,
    fact guestCauseSource "Derselbe Verlust oder Schaden wurde rechtlich zurechenbar von einer vom Gast aufgenommenen Person verursacht" e.personAdmittedByGuestCaused,
    fact intrinsicCauseSource "Derselbe Verlust oder Schaden wird kausal durch konkrete Beschaffenheit der eingebrachten Sache verursacht" e.inherentNatureCaused,
    fact forceCauseSource "Höhere Gewalt war im konkreten Fall rechtlich maßgebliche Ursache desselben Verlustes oder Schadens" e.forceMajeureCaused]

structure VehiclePlacement where
  ref : PropertyRef
  lossId : String
  vehicle : String
  atDamage : Occurrence
  propertyWasLeftInThisVehicle : Evidence := .unknown
  deriving Repr

inductive VehicleReview where
  | notLeft (actuallyReviewedForItemAndDamage : Evidence)
  | placement (review : VehiclePlacement)
  | unknown | disputed
  deriving Repr

def VehicleReview.excludes (r : VehicleReview) (l : Damage) : Guard :=
  match r with
  | .notLeft known =>
    if known == .yes then .deny (fact inVehicleSource "Gerade diese Sache wurde zum relevanten Zeitpunkt nicht in einem Fahrzeug belassen" known)
    else if known == .disputed then fact inVehicleSource "Ob die Sache im Fahrzeug belassen war, ist streitig" known
    else gap inVehicleSource "Ob konkret diese Sache bei Eintritt des Schadens im Fahrzeug belassen war"
  | .placement v =>
    if v.ref != l.ref || v.lossId != l.lossId || !sameEvent v.atDamage l.occurred then
      gap inVehicleSource "Tatsächliche Position der Sache im konkret relevanten Schadenereignis"
    else .all [
      .check "Das bezeichnete organisierte Fahrzeuglager ist identifiziert" !v.vehicle.isEmpty,
      (if v.atDamage.established == .no && l.occurred.established == .yes then
        fact inVehicleSource "Fahrzeugakte verneint das positiv belegte konkrete Schadenereignis" .disputed else .top),
      fact inVehicleSource "Tatsächlich befand sich dieser Gegenstand bei Schadenseintritt im Fahrzeug und war dort belassen"
        v.propertyWasLeftInThisVehicle]
  | .unknown => gap inVehicleSource "Ob der konkret eingebrachte Gegenstand im Fahrzeug belassen wurde"
  | .disputed => fact inVehicleSource "Rechtliche oder tatsächliche Zuordnung des Gegenstands zum Fahrzeug ist streitig" .disputed

def Property.excludedFromReplacement (p : Property) (s : Stay) (l : Damage) (vehicles : VehicleReview) : Guard := .all [
  p.bound s liabilitySource,
  match p.kind with
  | .vehicle => fact vehicleSource "Eingebrachter Gegenstand ist das Fahrzeug selbst" .yes
  | .livingAnimal => fact animalSource "Eingebrachter Gegenstand ist ein lebendes Tier" .yes
  | .unknown => .any [vehicles.excludes l,gap vehicleSource "Ausschluss des konkreten Falls als Fahrzeug oder lebendes Tier"]
  | .disputed => .any [vehicles.excludes l,fact vehicleSource "Sachen- oder Tierart des eingebrachten Gegenstands ist streitig" .disputed]
  | _ => vehicles.excludes l]

def Damage.entitlement (l : Damage) (p : Property) (s : Stay) (b : Bringing) (causes : ExcludedCauses) (vehicles : VehicleReview) : Guard := .all [
  l.bound b p s,
  .deny (causes.blocks l),.deny (p.excludedFromReplacement s l vehicles)]

end GermanLegalLean.BGB.InnkeeperLiability
