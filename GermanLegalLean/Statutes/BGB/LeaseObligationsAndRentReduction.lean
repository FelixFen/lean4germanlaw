import GermanLegalLean.Statutes.BGB.Deadlines
import GermanLegalLean.Statutes.BGB.Obligations
import GermanLegalLean.Statutes.BGB.PerformanceBreach

namespace GermanLegalLean.BGB.LeaseObligationsAndRentReduction

open Deadlines (Date)
open Obligations (Datum)
open PerformanceBreach (Occurrence)
open Std.Internal (Rat mkRat)

abbrev useSource := "bgb.535.1.1.grant-use-during-tenancy"
abbrev handoverSource := "bgb.535.1.2.handover-in-contractually-usable-condition"
abbrev maintenanceSource := "bgb.535.1.2.maintain-contractually-usable-condition"
abbrev encumbranceSource := "bgb.535.1.3.landlord-bears-encumbrances"
abbrev rentSource := "bgb.535.2.1.pay-agreed-rent"
abbrev originalDefectSource := "bgb.536.1.1.defect-at-handover"
abbrev laterDefectSource := "bgb.536.1.1.defect-arising-during-tenancy"
abbrev exemptionSource := "bgb.536.1.1.rent-exemption-during-complete-loss"
abbrev reductionSource := "bgb.536.1.2.appropriately-reduced-rent-during-partial-loss"
abbrev negligibleSource := "bgb.536.1.3.negligible-impairment-disregarded"
abbrev energySource := "bgb.536.1a.1.temporary-energy-modernisation-exception"
abbrev promisedMissingSource := "bgb.536.2.1.missing-guaranteed-characteristic"
abbrev promisedLostSource := "bgb.536.2.1.subsequent-loss-of-guaranteed-characteristic"
abbrev thirdRightSource := "bgb.536.3.1.loss-of-use-through-third-party-right"
abbrev residentialTermSource := "bgb.536.4.1.adverse-residential-agreement-ineffective"

private def fact (src label : String) (value : Evidence) : Guard := .fact label value [src]
private def question (src label : String) : Guard := fact src label .unknown
private def emit (id : String) (refs : List String) (subject outcome : String) (g : Guard)
    (time : Option Tick := none) : Branch String :=
  ⟨"lease-" ++ id,refs,subject,outcome,g,if g.established then time else none⟩

structure LeaseRef where
  contract : String
  thing : String
  landlord : String
  tenant : String
  deriving BEq, Repr

def LeaseRef.subject (r : LeaseRef) : String := r.contract ++ " · " ++ r.thing

/-- `observedThrough` is the latest assessment supported by this interval
    record. A missing end covers only that recorded horizon. -/
structure Interval where
  beginsAt : Tick
  endsBefore : Option Tick := none
  observedThrough : Tick
  legallyCoversThisExtent : Evidence := .unknown
  deriving Repr

def Interval.contains (w : Interval) (atTime : Tick) (src label : String) : Guard := .all [
  .check (label ++ " beginnt spätestens am Bezugspunkt") (w.beginsAt ≤ atTime),
  (match w.endsBefore with
   | some e => .check (label ++ " endet erst nach dem Bezugspunkt") (w.beginsAt < e && atTime < e)
   | none => .top),
  (if atTime ≤ w.observedThrough then .top else question src (label ++ " ist bis zum konkreten Bezugspunkt nachgewiesen")),
  fact src (label ++ " ist für den konkreten Umfang rechtlich bestimmt") w.legallyCoversThisExtent]

inductive LeaseKind where
  | residential | nonResidentialRooms | otherProperty | unresolved | disputed
  deriving BEq, Repr

structure LeaseContext where
  key : LeaseRef
  formation : Occurrence
  period : Interval
  asOf : Tick
  kind : LeaseKind
  identifiedKind : Evidence := .unknown
  legallyAConcludedLease : Evidence := .unknown
  pinnedRegimeApplies : Evidence := .unknown
  deriving Repr

def LeaseContext.contract (f : LeaseContext) (time : Tick) (src : String) : Guard := .all [
  .check "Rechtlich bezeichneter Mietvertrag, Sache, Vermieter und Mieter sind zugeordnet"
    (!f.key.contract.isEmpty && !f.key.thing.isEmpty && !f.key.landlord.isEmpty && !f.key.tenant.isEmpty &&
      f.key.landlord != f.key.tenant && !f.formation.name.isEmpty),
  f.formation.observed time "Maßgeblicher Vertragsschluss" [src],
  (if time ≤ f.asOf then .top else question src "Fallakte reicht bis zum geprüften Zeitpunkt"),
  fact src "Ein konkreter rechtlich geschlossener Mietvertrag mit diesen Parteien liegt vor" f.legallyAConcludedLease,
  fact src "Die gepinnte Vorschrift ist für den konkret bezeichneten Vorgang zeitlich und sachlich anwendbar"
    f.pinnedRegimeApplies]

def LeaseContext.during (f : LeaseContext) (time : Tick) (src : String) : Guard := .all [
  f.contract time src, f.period.contains time src "Mietzeit für diese Sache"]

def LeaseContext.residential (f : LeaseContext) (src : String) : Guard :=
  match f.kind with
  | .residential => fact src "Gerade dieses Mietverhältnis ist rechtlich ein Mietverhältnis über Wohnraum"
      f.identifiedKind
  | .nonResidentialRooms | .otherProperty =>
      fact src "Der Mietgegenstand fällt unter Wohnraummietrecht" (absentEvidence f.identifiedKind)
  | .unresolved => question src "Rechtliche Einordnung des konkreten Mietverhältnisses über Wohnraum"
  | .disputed => fact src "Wohnraumeigenschaft ist streitig" .disputed

structure RentalCondition where
  lease : LeaseRef
  item : String
  atTime : Tick
  contractUse : String
  legallyDeterminedAsTheAgreedUse : Evidence := .unknown
  deriving Repr

def RentalCondition.applies (r : RentalCondition) (f : LeaseContext) (atTime : Tick) (src : String) : Guard := .all [
  .check "Geschuldeter Gebrauch ist für dieselbe Mietsache und den geprüften Zeitpunkt bestimmt"
    (r.lease == f.key && r.item == f.key.thing && r.atTime == atTime && !r.contractUse.isEmpty),
  fact src "Angaben zur Beschaffenheit und zum Verwendungszweck bestimmen den vertragsgemäßen Gebrauch rechtlich"
    r.legallyDeterminedAsTheAgreedUse]

structure Handover where
  lease : LeaseRef
  item : String
  event : Occurrence
  deliveredByLandlordToThisTenant : Evidence := .unknown
  deriving Repr

def Handover.qualified (h : Handover) (f : LeaseContext) (time : Tick) (src : String) : Guard := .all [
  f.contract h.event.atTime src,
  .check "Überlassung betrifft genau die im bezeichneten Vertrag geschuldete Mietsache"
    (h.lease == f.key && h.item == f.key.thing && !h.event.name.isEmpty),
  h.event.observed time "Tatsächliche Überlassung der Mietsache an den Mieter" [src],
  fact src "Die erkennbare tatsächliche Besitz- oder Gebrauchsüberlassung ist diesem Mietverhältnis zugeordnet und rechtlich einschlägig"
    h.deliveredByLandlordToThisTenant]

structure AgreedRent where
  lease : LeaseRef
  periodId : String
  observedAt : Tick
  amount : Datum Nat := .unknown
  unit : String := ""
  reallyAgreedForThisPeriod : Evidence := .unknown
  actualLegalReductionBase : Evidence := .unknown
  deriving Repr

def AgreedRent.known (p : AgreedRent) (f : LeaseContext) (time : Tick) : Guard := .all [
  .check "Mietzinsabrede betrifft denselben Vertrag und den geltenden Mietzeitabschnitt"
    (p.lease == f.key && !p.periodId.isEmpty && p.observedAt == time),
  fact rentSource "Die gerade für diesen Zeitraum geschuldete Gegenleistung ist als vereinbarte Miete rechtlich bestimmt"
    p.reallyAgreedForThisPeriod]

structure Charge where
  lease : LeaseRef
  id : String
  actualAt : Tick
  legallyRestsOnThisRentalThing : Evidence := .unknown
  fallsToLandlordUnderTheApplicableAllocation : Evidence := .unknown
  deriving Repr

def Charge.borneByLandlord (p : Charge) (f : LeaseContext) (time : Tick) : Guard := .all [
  f.during time encumbranceSource,
  .check "Bestimmte Last betrifft das konkrete Mietobjekt und den maßgeblichen Zeitraum"
    (p.lease == f.key && !p.id.isEmpty && p.actualAt == time),
  fact encumbranceSource "Die genau bezeichnete Last ruht rechtlich auf der Mietsache" p.legallyRestsOnThisRentalThing,
  fact encumbranceSource "Die Last fällt nach Prüfung möglicher spezieller Umlage und Zuweisung dem Vermieter zu"
    p.fallsToLandlordUnderTheApplicableAllocation]

structure ObligationsReview where
  lease : LeaseContext
  atTime : Tick
  condition : RentalCondition
  dueInitialHandover : Evidence := .unknown
  identifiedCharge : Option Charge := none
  agreedRent : Option AgreedRent := none
  deriving Repr

def ObligationsReview.grantUse (r : ObligationsReview) : Guard :=
  .all [r.lease.during r.atTime useSource,r.condition.applies r.lease r.atTime useSource]

def ObligationsReview.initialHandover (r : ObligationsReview) : Guard := .all [
  r.lease.contract r.atTime handoverSource,r.condition.applies r.lease r.atTime handoverSource,
  fact handoverSource "Der Vermieter hat zum geprüften Zeitpunkt die konkret bevorstehende oder fällige Überlassung zu bewirken"
    r.dueInitialHandover]

def ObligationsReview.maintain (r : ObligationsReview) : Guard :=
  .all [r.lease.during r.atTime maintenanceSource,r.condition.applies r.lease r.atTime maintenanceSource]

def ObligationsReview.rentBase (r : ObligationsReview) : Guard := .all [
  r.lease.during r.atTime rentSource,
  (match r.agreedRent with
   | some p => p.known r.lease r.atTime
   | none => question rentSource "Mietzinsabrede für den konkret untersuchten Zeitraum")]

def ObligationsReview.findings (r : ObligationsReview) : List (Branch String) :=
  let subject := r.lease.key.subject
  let time := some r.atTime
  [emit "535-landlord-grants-use" [useSource] subject
    "Der Vermieter ist während der festgestellten Mietzeit verpflichtet, dem Mieter den vertragsgemäßen Gebrauch zu gewähren."
    r.grantUse time,
   emit "535-landlord-hands-over-usable-thing" [handoverSource] subject
    "Der Vermieter schuldet die Überlassung der Mietsache in einem zum vertragsgemäßen Gebrauch geeigneten Zustand."
    r.initialHandover time,
   emit "535-landlord-maintains-agreed-condition" [maintenanceSource] subject
    "Der Vermieter hat die Mietsache während der Mietzeit in einem zum vertragsgemäßen Gebrauch geeigneten Zustand zu erhalten."
    r.maintain time,
   emit "535-agreed-rent-is-contractual-base" [rentSource] subject
    "Die vereinbarte Miete ist der vertragliche Ausgangsbetrag des Zahlungsanspruchs für den untersuchten Abschnitt."
    r.rentBase time] ++
  match r.identifiedCharge with
  | none => []
  | some charge => [emit "535-landlord-bears-specific-encumbrance" [encumbranceSource] (subject ++ " · " ++ charge.id)
      "Der Vermieter hat die rechtlich zugeordnete bezeichnete Last der Mietsache im untersuchten Abschnitt zu tragen."
      (charge.borneByLandlord r.lease r.atTime) time]

structure PromisedFeature where
  lease : LeaseRef
  id : String
  stated : Occurrence
  qualifiesAsThisSpecificGuarantee : Evidence := .unknown
  deriving Repr

def PromisedFeature.guaranteed (p : PromisedFeature) (f : LeaseContext) (t : Tick) (src : String) : Guard := .all [
  .check "Zusage bezieht sich auf die konkrete Sache im geprüften Mietvertrag"
    (p.lease == f.key && !p.id.isEmpty),
  p.stated.observed t "Zusage genau der bezeichneten Eigenschaft" [src],
  fact src "Die konkrete Abrede ist als rechtlich wirksame Zusicherung genau dieser Eigenschaft festgestellt"
    p.qualifiesAsThisSpecificGuarantee]

structure ThirdRightInterference where
  lease : LeaseRef
  holder : String
  right : String
  dispossession : Occurrence
  rightLegallyExists : Evidence := .unknown
  thisRightDeprivesContractualUseInThisExtent : Evidence := .unknown
  deriving Repr

def ThirdRightInterference.qualifies (s : ThirdRightInterference) (f : LeaseContext) (time : Tick) : Guard := .all [
  f.during s.dispossession.atTime thirdRightSource,
  .check "Drittrecht und Entzug gehören zu derselben Mietsache und einem konkret bezeichneten Dritten"
    (s.lease == f.key && !s.holder.isEmpty && s.holder != f.key.tenant && s.holder != f.key.landlord && !s.right.isEmpty),
  s.dispossession.observed time "Vollständiger oder teilweiser Entzug des vertragsgemäßen Gebrauchs" [thirdRightSource],
  fact thirdRightSource "Ein das konkrete Mietobjekt betreffendes Recht des Dritten besteht rechtlich" s.rightLegallyExists,
  fact thirdRightSource "Gerade dieses Recht entzieht den vertragsgemäßen Gebrauch in dem tatsächlich untersuchten Umfang"
    s.thisRightDeprivesContractualUseInThisExtent]

inductive DefectOrigin where
  | atHandover (delivered : Handover) (alreadyDeficient : Evidence)
  | duringTenancy (arose : Occurrence)
  | missingPromise (property : PromisedFeature) (lack : Occurrence)
  | lostPromise (property : PromisedFeature) (loss : Occurrence)
  | thirdRight (interference : ThirdRightInterference)
  | unknown | disputed
  deriving Repr

def DefectOrigin.source : DefectOrigin → String
  | .atHandover .. => originalDefectSource | .duringTenancy _ => laterDefectSource
  | .missingPromise .. => promisedMissingSource | .lostPromise .. => promisedLostSource
  | .thirdRight _ => thirdRightSource | _ => exemptionSource

def DefectOrigin.date? : DefectOrigin → Option Tick
  | .atHandover h _ => some h.event.atTime | .duringTenancy e => some e.atTime
  | .missingPromise _ e | .lostPromise _ e => some e.atTime
  | .thirdRight e => some e.dispossession.atTime | _ => none

def DefectOrigin.promised : DefectOrigin → Bool
  | .missingPromise .. | .lostPromise .. => true
  | _ => false

def DefectOrigin.qualifies (origin : DefectOrigin) (f : LeaseContext) (time : Tick) : Guard :=
  let src := origin.source
  match origin with
  | .atHandover h e => .all [h.qualified f time src,fact src "Der geprüfte Mangel bestand bereits bei Überlassung" e]
  | .duringTenancy arose => .all [f.during arose.atTime src,arose.observed time "Entstehung des Mangels in der Mietzeit" [src]]
  | .missingPromise property lack => .all [f.during lack.atTime src,property.guaranteed f lack.atTime src,
    lack.observed time "Belegtes Fehlen der zugesicherten Eigenschaft" [src]]
  | .lostPromise property loss => .all [f.during loss.atTime src,property.guaranteed f loss.atTime src,
    loss.observed time "Belegter späterer Wegfall der zugesicherten Eigenschaft" [src],
    .check "Wegfall liegt nach der konkret zugeordneten Zusicherung" (property.stated.atTime < loss.atTime)]
  | .thirdRight evidence => evidence.qualifies f time
  | .unknown => question src "Zeitlich und sachlich einschlägiger Ursprung des Mangels oder Entzugs"
  | .disputed => fact src "Entstehung oder Art des Mangels ist streitig" .disputed

structure DefectRef where
  lease : LeaseRef
  id : String
  deriving BEq, Repr

structure Defect where
  ref : DefectRef
  origin : DefectOrigin
  qualifyingInLeaseDefectLaw : Evidence := .unknown
  deriving Repr

def Defect.identified (d : Defect) (f : LeaseContext) (src : String) : Guard := .all [
  .check "Konkreter Mangel oder Gebrauchsverlust gehört genau zur bezeichneten Mietsache"
    (d.ref.lease == f.key && !d.ref.id.isEmpty),
  fact src "Die für diese Mietsache rechtlich bestimmte Beeinträchtigung ist als Mangel im Sinne des Mietmängelrechts eingeordnet"
    d.qualifyingInLeaseDefectLaw]

def Defect.forReduction (d : Defect) (f : LeaseContext) (time : Tick) : Guard := .all [
  d.identified f d.origin.source,d.origin.qualifies f time]

inductive Degree where
  | stoppedUse (completelyUnusableInThisExtent : Evidence)
  | limitedUse (thisIsActualPartialLoss significant : Evidence) (appropriateReduction : Datum Rat := .unknown)
  | noLoss (legallyAssessed : Evidence)
  | unknown | disputed
  deriving Repr

def Degree.complete : Degree → Guard
  | .stoppedUse e => fact exemptionSource "Der vertragsgemäße Gebrauch ist in diesem Zeitraum im geprüften Umfang völlig aufgehoben" e
  | .limitedUse e .. | .noLoss e => fact exemptionSource "Vollständige Gebrauchsaufhebung ist in der abgegrenzten Beeinträchtigung ausgeschlossen" (absentEvidence e)
  | .unknown => question exemptionSource "Vollständiger Ausfall des vertragsgemäßen Gebrauchs"
  | .disputed => fact exemptionSource "Maßgeblicher Umfang des Gebrauchsverlusts ist streitig" .disputed

def Degree.partial (d : Degree) : Guard :=
  match d with
  | .limitedUse e .. => fact reductionSource "Vertragsgemäßer Gebrauch ist in einem Teilumfang beeinträchtigt" e
  | .stoppedUse e | .noLoss e => fact reductionSource "Teilbeeinträchtigung ist für diesen Umfang ausgeschlossen" (absentEvidence e)
  | .unknown => question reductionSource "Teilweise Beeinträchtigung des vertragsgemäßen Gebrauchs"
  | .disputed => fact reductionSource "Vorliegen einer Teilbeeinträchtigung ist streitig" .disputed

def Degree.significance (d : Degree) : Guard :=
  match d with
  | .limitedUse _ significant _ => fact negligibleSource "Die festgestellte Teilbeeinträchtigung ist erheblich"
      significant
  | _ => question negligibleSource "Erheblichkeit der Teilbeeinträchtigung"

def Degree.factor? (d : Degree) : Option Rat :=
  match d with
  | .limitedUse _ _ factor => factor.value?
  | _ => none

structure Impairment where
  defect : DefectRef
  component : String
  during : Interval
  use : RentalCondition
  grade : Degree
  certifiedConnection : Evidence := .unknown
  deriving Repr

def Impairment.at (i : Impairment) (d : Defect) (f : LeaseContext) (t : Tick) (src : String) : Guard := .all [
  f.during t src,d.forReduction f t,i.during.contains t src "Beeinträchtigungsabschnitt dieser Mietsache",
  .check "Beeinträchtigung betrifft genau diesen Mangel und einen eigens bestimmten Wirkungsumfang"
    (!i.component.isEmpty && i.defect == d.ref),
  i.use.applies f t src,
  fact src "Der genau bezeichnete Mangel verursacht diese Beeinträchtigung des vereinbarten Gebrauchs"
    i.certifiedConnection]

structure ProjectRef where
  lease : LeaseRef
  works : String
  deriving BEq, Repr

structure DatedIncident where
  event : Occurrence
  calendarDay : Date
  correspondingLocalDate : Evidence := .unknown
  deriving Repr

def DatedIncident.matters (d : DatedIncident) (t : Tick) (src label : String) : Guard := .all [
  d.event.observed t label [src],
  fact src (label ++ " und örtlich maßgeblicher Kalendertag " ++ Deadlines.dateText d.calendarDay ++ " sind einander zugeordnet")
    d.correspondingLocalDate]

structure DatedAssessment where
  time : Tick
  calendarDay : Date
  correspondingLocalDate : Evidence := .unknown
  deriving Repr

def DatedAssessment.matches (d : DatedAssessment) (t : Tick) (src : String) : Guard := .all [
  .check "Kalendertag ist für genau diesen Bezugspunkt bestimmt" (d.time == t),
  fact src ("Örtlich maßgeblicher Kalendertag der Bewertung ist zugeordnet · " ++ Deadlines.dateText d.calendarDay)
    d.correspondingLocalDate]

private def dayBefore (a b : Date) : Bool := compare a b == .lt
private def dayAtMost (a b : Date) : Bool := compare a b != .gt
private def reformDay : Date := Std.Time.PlainDate.ofYearMonthDayClip 2013 5 1

inductive OldModernisationRoute where
  | announcement (receipt : DatedIncident) (rightAnnouncementUnderOld554 : Evidence)
  | exemptFromAnnouncement (legalExemptionUnderOld554 : Evidence)
  | noOldRoute (bothAlternativesInvestigatedAndRuledOut : Evidence)
  | unknown | disputed
  deriving Repr

structure RegimeReview where
  project : ProjectRef
  formation : DatedIncident
  worksBegan : DatedIncident
  assessment : DatedAssessment
  route : OldModernisationRoute := .unknown
  legalLinkBetweenDocumentsAndWorks : Evidence := .unknown
  deriving Repr

def RegimeReview.valid (r : RegimeReview) (f : LeaseContext) (p : ProjectRef) (t : Tick) : Guard := .all [
  .check "Überleitungsbefund betrifft genau dieses Mietverhältnis und dieselbe Modernisierungsmaßnahme"
    (r.project == p && p.lease == f.key && !p.works.isEmpty &&
      r.formation.event.name == f.formation.name && r.formation.event.atTime == f.formation.atTime &&
      r.formation.event.atTime ≤ r.worksBegan.event.atTime),
  r.formation.matters t energySource "Entstehung des konkreten Mietverhältnisses",
  r.worksBegan.matters t energySource "Ausführungsbeginn genau dieser Modernisierung",
  r.assessment.matches t energySource,
  .check "Die Kalendertage stimmen chronologisch mit Entstehung, Ausführung und Bewertung überein"
    (dayAtMost r.formation.calendarDay r.worksBegan.calendarDay && dayAtMost r.worksBegan.calendarDay r.assessment.calendarDay),
  fact energySource "Ankündigungs- und Baubelege beziehen sich auf dieselbe beurteilte Modernisierungsmaßnahme"
    r.legalLinkBetweenDocumentsAndWorks]

def RegimeReview.oldProtected (r : RegimeReview) : Guard :=
  let src := energySource
  .all [.check "Ein Altvorgang vor dem Stichtag kann in diesem bereits entstandenen Mietverhältnis zeitlich liegen"
      (dayBefore r.formation.calendarDay reformDay),
    (match r.route with
     | .announcement receipt legal =>
       if legal == .yes then .all [
         receipt.matters r.assessment.time src "Zugang der zugeordneten Modernisierungsmitteilung nach § 554 Abs. 3 Satz 1 a. F.",
         (if r.formation.event.atTime ≤ receipt.event.atTime && receipt.event.atTime < r.worksBegan.event.atTime &&
             dayAtMost r.formation.calendarDay receipt.calendarDay && dayBefore receipt.calendarDay r.worksBegan.calendarDay then
            .check "Rechtlich geprüfter Zugang der Altmitteilung lag vor dem Stichtag" (dayBefore receipt.calendarDay reformDay)
          else fact src "Zugangsdaten widersprechen der als ordnungsgemäß belegten Vorabmitteilung in diesem Mietverhältnis"
            .disputed)]
       else fact src "Die konkrete Modernisierungsmitteilung erfüllt die Voraussetzung nach altem § 554; Alternativweg ist gegebenenfalls gesondert zu prüfen"
         (if legal == .disputed then .disputed else .unknown)
     | .exemptFromAnnouncement legal =>
       if legal == .yes then .check "Nach altem Recht ankündigungsfreie Modernisierung begann vor dem Stichtag"
         (dayBefore r.worksBegan.calendarDay reformDay)
       else fact src "Die konkrete Maßnahme unterfällt der Ausnahme nach altem § 554 für fehlende Mitteilung"
         (if legal == .disputed then .disputed else .unknown)
     | .noOldRoute complete => fact src "Beide Überleitungsalternativen sind für genau diese Maßnahme ausgeschlossen" (absentEvidence complete)
     | .unknown => question src "Rechtlich einschlägiger Weg der Überleitung nach Artikel 229 § 29 Absatz 1 EGBGB"
     | .disputed => fact src "Überleitung nach Artikel 229 § 29 Absatz 1 EGBGB ist streitig" .disputed)]

def RegimeReview.modernRule (r : RegimeReview) (f : LeaseContext) (p : ProjectRef) (t : Tick) : Guard := .all [
  r.valid f p t,.check "Der Prüfungstag liegt seit dem grundsätzlichen Beginn des Mietrechtsänderungsgesetzes"
    (dayAtMost reformDay r.assessment.calendarDay),
  .deny r.oldProtected]

inductive RegimeFinding where
  | individuallyQualified (thisModernisationFallsUnderNewSection536 : Evidence)
  | withTransitionEvidence (review : RegimeReview)
  | unknown | disputed
  deriving Repr

def RegimeFinding.newEnergyRule (e : RegimeFinding) (f : LeaseContext) (p : ProjectRef) (t : Tick) : Guard :=
  match e with
  | .individuallyQualified e => fact energySource "§ 536 Abs. 1a ist für die konkrete Modernisierung unter Prüfung des Übergangsrechts anwendbar" e
  | .withTransitionEvidence r => r.modernRule f p t
  | .unknown => question energySource "Zeitliche Anwendbarkeit von § 536 Abs. 1a unter Prüfung des Übergangsrechts"
  | .disputed => fact energySource "Vom Modernisierungsfall maßgebliche Gesetzesfassung ist streitig" .disputed

structure EnergyClock where
  project : ProjectRef
  firstRelevantImpact : DatedIncident
  assessment : DatedAssessment
  throughBasis : Deadlines.StartBasis
  qualifiesAsContiguousLimitForThisProject : Evidence := .unknown
  deriving Repr

def EnergyClock.lastDay? (c : EnergyClock) : Option Date :=
  (Deadlines.periodEnd c.firstRelevantImpact.calendarDay c.throughBasis (.months 3)).toOption.map (·.lastDay)

def EnergyClock.within (c : EnergyClock) (p : ProjectRef) (t : Tick) : Guard :=
  let src := energySource
  .all [.check "Dreimonatsfrist gehört derselben Modernisierungsmaßnahme" (c.project == p),
    c.firstRelevantImpact.matters t src "Erste rechtlich erhebliche Beeinträchtigung dieser Maßnahme",
    c.assessment.matches t src,
    fact src "Anker, für § 536 Abs. 1a geltende Berechnungsart und zusammenhängender Dreimonatszeitraum sind für diese Maßnahme rechtlich bestimmt"
      c.qualifiesAsContiguousLimitForThisProject,
    (match Deadlines.periodEnd c.firstRelevantImpact.calendarDay c.throughBasis (.months 3) with
     | .ok cutoff => .check ("Bewertung liegt vom ersten Beeinträchtigungstag bis zum letzten erfassten Tag " ++ Deadlines.dateText cutoff.lastDay)
         (dayAtMost c.firstRelevantImpact.calendarDay c.assessment.calendarDay && dayAtMost c.assessment.calendarDay cutoff.lastDay)
     | .error .startDisputed => fact src "Art des rechtlich maßgeblichen Fristbeginns ist streitig" .disputed
     | .error _ => question src "Rechtlich geltende Fristanknüpfung nach Kalenderrecht")]

structure EnergyModernisation where
  project : ProjectRef
  affectedDefect : DefectRef
  component : String
  scopeAt : Tick
  dateOfWorksBegan : Occurrence
  isStructuralChange : Evidence := .unknown
  achievesSustainedFinalEnergySavingForThisRentalThing : Evidence := .unknown
  thisDegreeOfLossIsCausedByThisMeasure : Evidence := .unknown
  clock : EnergyClock
  applicableRegime : RegimeFinding := .unknown
  deriving Repr

def EnergyModernisation.excludesPartial (e : EnergyModernisation) (f : LeaseContext) (i : Impairment) (time : Tick) : Guard := .all [
  i.grade.partial,
  .check "Projekt, Ursache, Zeitraum und konkrete Teilwirkung gehören genau zu derselben Mietsache"
    (e.project.lease == f.key && !e.project.works.isEmpty && e.affectedDefect == i.defect &&
      e.component == i.component && e.scopeAt == time && e.dateOfWorksBegan.atTime ≤ e.clock.firstRelevantImpact.event.atTime),
  e.dateOfWorksBegan.observed time "Beginn der konkret geprüften baulichen Veränderung" [energySource],
  fact energySource "Bauliche Veränderung ist für diese Maßnahme festgestellt" e.isStructuralChange,
  fact energySource "Die Maßnahme spart nachhaltig Endenergie in Bezug auf die konkret vermietete Sache nach § 555b Nr. 1"
    e.achievesSustainedFinalEnergySavingForThisRentalThing,
  fact energySource "Gerade der abgegrenzte Teil der Minderung beruht nach der Ursachenzuordnung auf dieser energetischen Maßnahme"
    e.thisDegreeOfLossIsCausedByThisMeasure,
  (match e.applicableRegime with
   | .withTransitionEvidence r => .all [
     .check "Die Ausführung in der Überleitungsakte bezeichnet genau dasselbe Maßnahmenereignis und denselben Bewertungstag"
       (r.worksBegan.event.atTime == e.dateOfWorksBegan.atTime && r.worksBegan.event.name == e.dateOfWorksBegan.name &&
        compare r.assessment.calendarDay e.clock.assessment.calendarDay == .eq),
     if r.worksBegan.correspondingLocalDate == .yes && e.clock.firstRelevantImpact.correspondingLocalDate == .yes &&
         !dayAtMost r.worksBegan.calendarDay e.clock.firstRelevantImpact.calendarDay then
       fact energySource "Die Kalenderdaten von Maßnahme und erster Beeinträchtigung widersprechen der belegten Ereignisreihenfolge"
         .disputed
     else .top]
   | _ => .top),
  e.applicableRegime.newEnergyRule f e.project time,e.clock.within e.project time]

structure ModernisationDossier where
  affectedDefect : DefectRef
  component : String
  assessedAt : Tick
  inspected : List EnergyModernisation := []
  noUnrecordedPotentiallyQualifyingCause : Evidence := .unknown
  deriving Repr

def ModernisationDossier.temporaryExclusion (r : ModernisationDossier) (f : LeaseContext) (i : Impairment) (t : Tick) : Guard :=
  if r.affectedDefect != i.defect || r.component != i.component || r.assessedAt != t then
    question energySource "Modernisierungsakte passt zu der konkreten Beeinträchtigung und dem Bewertungszeitpunkt"
  else
    .any (r.inspected.map (·.excludesPartial f i t) ++
      [fact energySource "Eine weitere insoweit einschlägige energetische Modernisierung ist möglich"
          (absentEvidence r.noUnrecordedPotentiallyQualifyingCause)])

structure ReductionReview where
  lease : LeaseContext
  defect : Defect
  impairment : Impairment
  time : Tick
  energy : Option ModernisationDossier := none
  priceBase : Option AgreedRent := none
  deriving Repr

def ReductionReview.base (r : ReductionReview) (src : String) : Guard :=
  r.impairment.at r.defect r.lease r.time src

def ReductionReview.exemption (r : ReductionReview) : Guard :=
  .all [r.base exemptionSource,r.impairment.grade.complete]

def ReductionReview.eligiblePartial (r : ReductionReview) : Guard :=
  .all [r.base reductionSource,r.impairment.grade.partial,
    (if r.defect.origin.promised then .top else r.impairment.grade.significance)]

def ReductionReview.energyBlocked (r : ReductionReview) : Guard :=
  match r.energy with
  | some e => e.temporaryExclusion r.lease r.impairment r.time
  | none => question energySource "Ob § 536 Abs. 1a auf diesen Umfang der konkreten Teilminderung anzuwenden ist"

def ReductionReview.energyException (r : ReductionReview) : Guard :=
  .all [r.eligiblePartial,r.energyBlocked]

def ReductionReview.partial (r : ReductionReview) : Guard :=
  .all [r.eligiblePartial,.deny r.energyBlocked]

def ReductionReview.negligible (r : ReductionReview) : Guard := .all [
  r.base negligibleSource,r.impairment.grade.partial,
  .check "Die Prüfung der unerheblichen Beeinträchtigung folgt hier aus Absatz 1 Satz 3" (!r.defect.origin.promised),
  .deny r.impairment.grade.significance]

def ReductionReview.quantified (r : ReductionReview) : Guard :=
  let src := reductionSource
  .all [r.partial,
    match r.priceBase with
    | none => question src "Für die Minderung im Zuge dieser Auswertung maßgeblicher voller Mietbetrag"
    | some base => .all [base.known r.lease r.time,
      fact src "Der rechtlich maßgebliche volle Mietbetrag entspricht genau diesem Zeitabschnitt und der rechnerischen Bemessungsgrundlage"
        base.actualLegalReductionBase,
      base.amount.checked "Voller vereinbarter Mietbetrag fehlt" [src] fun amount =>
        .check s!"Positiver voller Mietbetrag von {amount} {base.unit}" (0 < amount && !base.unit.isEmpty),
      match r.impairment.grade with
      | .limitedUse _ _ q => q.checked "Rechtlich angemessene Minderungsquote für diesen Abschnitt ist offen" [src] fun rate =>
          .check s!"Rechtlich bestimmte Minderungsquote {rate} liegt zwischen null und eins" (0 < rate && rate < 1)
      | _ => question src "Rechtlich angemessene Minderungsquote für diesen Abschnitt"]]

def ReductionReview.calculation (r : ReductionReview) : Option (Rat × String) := do
  let base ← r.priceBase
  let n ← base.amount.value?
  let portion ← r.impairment.grade.factor?
  if r.quantified.established then some (mkRat n 1 * (1 - portion),base.unit) else none

def ReductionReview.findings (r : ReductionReview) : List (Branch String) :=
  let subj := r.lease.key.subject ++ " · " ++ r.defect.ref.id ++ " · " ++ r.impairment.component
  let src := r.defect.origin.source
  let sourceResult (id content : String) (guard : Guard) (more : List String) : Branch String :=
    emit id (src :: more) subj content guard (some r.time)
  let display := match r.calculation with
    | some (money,unit) => s!"Der angemessen geminderte Betrag im abgegrenzten Abschnitt beträgt {money} {unit}."
    | none => "Angemessen herabgesetzte Miete ist zum geprüften Abschnitt zu bestimmen."
  [sourceResult "536-factual-ground-for-rent-relief" "Die konkret bezeichnete Ursache ist als Grundlage für eine Mietminderung oder Mietbefreiung nach § 536 festgestellt."
      (r.base src) [],
   sourceResult "536-total-failure-exempts-from-rent-in-that-period"
      "Bei nachgewiesener Aufhebung der Gebrauchstauglichkeit greift für diesen Zeitraum der Befreiungstatbestand des § 536."
      r.exemption [exemptionSource],
   sourceResult "536-rent-reduced-after-statutory-exception-check"
      "Für die konkret nachgewiesene Dauer der Teilminderung greift der Tatbestand der angemessen herabgesetzten Miete nach § 536."
      r.partial [reductionSource,energySource],
   sourceResult "536-rent-reduction-quantified-from-proved-component" display r.quantified [reductionSource,energySource],
   sourceResult "536-negligible-partial-loss-does-not-reduce-rent"
      "Die unerhebliche Teilbeeinträchtigung bleibt in der geprüften Konstellation nach § 536 Absatz 1 Satz 3 außer Betracht."
      r.negligible [negligibleSource],
   sourceResult "536-temporary-exclusion-for-final-energy-modernisation"
      "Dieser abgegrenzte Teil der Gebrauchsminderung bleibt im nachgewiesenen Dreimonatszeitraum nach § 536 Absatz 1a außer Betracht."
      r.energyException [energySource]]

structure ClauseRef where
  lease : LeaseRef
  id : String
  version : String
  deriving BEq, Repr

structure LeaseDefectClause where
  ref : ClauseRef
  affectedDefect : DefectRef
  agreed : Occurrence
  providedForPeriod : Interval
  materiallyRestrictsSpecifiedDefectRights : Evidence := .unknown
  disadvantageForTenantInThisScope : Evidence := .unknown
  legallySubjectToSection536Four : Evidence := .unknown
  deriving Repr

def LeaseDefectClause.applies (c : LeaseDefectClause) (f : LeaseContext) (d : Defect) (t : Tick) (src : String) : Guard := .all [
  f.contract t src,d.identified f src,
  .check "Bezeichnete Klauselfassung bezieht sich auf diesen Mietvertrag und genau den konkret geprüften Mangel"
    (c.ref.lease == f.key && c.affectedDefect == d.ref && !c.ref.id.isEmpty && !c.ref.version.isEmpty),
  c.agreed.observed t "Abschluss der konkret bezeichneten Vereinbarung" [src],
  c.providedForPeriod.contains t src "Ausgewiesener Wirkungszeitraum der geprüften Klausel",
  fact src "Vereinbarung schließt oder beschränkt gerade das untersuchte Recht des Mieters wegen dieses Mangels"
    c.materiallyRestrictsSpecifiedDefectRights]

def LeaseDefectClause.ineffectiveForResidentialLease (c : LeaseDefectClause) (f : LeaseContext) (d : Defect) (t : Tick) : Guard := .all [
  c.applies f d t residentialTermSource,f.residential residentialTermSource,
  fact residentialTermSource "Der konkret nachteilige Abweichungsgehalt erfasst die Mieterschutzregel des § 536"
    c.disadvantageForTenantInThisScope,
  fact residentialTermSource "Die besondere Kontrolle nach § 536 Abs. 4 ist für diese konkrete Klausel einschließlich einschlägiger gesetzlicher Schnittstellen anwendbar"
    c.legallySubjectToSection536Four]

def residentialClauseRule (c : LeaseDefectClause) (f : LeaseContext) (d : Defect) (t : Tick) : Branch String :=
  emit "536-adverse-residential-clause-is-ineffective-in-scope" [residentialTermSource]
    (f.key.subject ++ " · " ++ c.ref.id ++ " · " ++ c.ref.version)
    "Die nachteilige abweichende Vereinbarung ist im geprüften Umfang nach § 536 Absatz 4 unwirksam."
    (c.ineffectiveForResidentialLease f d t) (some t)

theorem qualifiedEnergyCauseSuppressesThatPartialReduction (r : ReductionReview)
    (cause : r.energyException.established = true) : r.partial.established false = true := by
  have establishes : (r.eligiblePartial.established && r.energyBlocked.established) = true := cause
  have blocked := (Bool.and_eq_true_iff.mp establishes).2
  simp [ReductionReview.partial, Guard.all, Guard.established, Guard.deny, blocked]

namespace Examples

private def event (name : String) (time : Tick) : Occurrence := ⟨name,time,.yes⟩
private def date := Std.Time.PlainDate.ofYearMonthDayClip
private def dwelling : LeaseRef := ⟨"Wohnraummietvertrag W","Wohnung im Haus H","Noa","Ramin"⟩
private def lease : LeaseContext := ⟨dwelling,event "Mietvertrag wirksam geschlossen" 10,⟨20,some 91,100,.yes⟩,
  100,.residential,.yes,.yes,.yes⟩
private def agreedUse (t : Tick) : RentalCondition := ⟨dwelling,dwelling.thing,t,"Bewohnbarkeit als Wohnung",.yes⟩
private def rent (t : Tick) : AgreedRent := ⟨dwelling,"Juliabschnitt J",t,.found 100000,"Cent",.yes,.yes⟩
private def due : ObligationsReview := ⟨lease,24,agreedUse 24,.yes,
  some ⟨dwelling,"Erhobene Grundstückslast G",24,.yes,.yes⟩,some (rent 24)⟩
private def handover : Handover := ⟨dwelling,dwelling.thing,event "Mietsache überlassen" 22,.yes⟩
private def atDelivery : Defect := ⟨⟨dwelling,"Mangel H"⟩,.atHandover handover .yes,.yes⟩
private def physical : Defect := ⟨⟨dwelling,"Mangel P"⟩,.duringTenancy (event "Mangel eingetreten" 27),.yes⟩
private def property : PromisedFeature := ⟨dwelling,"Eigenständige Eigenschaft E",event "Eigenschaft zugesichert" 10,.yes⟩
private def lack : Defect := ⟨⟨dwelling,"Zugesicherte Eigenschaft fehlt"⟩,.missingPromise property (event "Fehlen festgestellt" 25),.yes⟩
private def laterLoss : Defect := ⟨⟨dwelling,"Zugesicherte Eigenschaft weggefallen"⟩,.lostPromise property (event "Wegfall festgestellt" 31),.yes⟩
private def actualThirdRight : ThirdRightInterference :=
  ⟨dwelling,"Manu","Drittrecht N",event "Gebrauch durch Drittrecht entzogen" 27,.yes,.yes⟩
private def third : Defect := ⟨⟨dwelling,"Rechtsmangel D"⟩,.thirdRight actualThirdRight,.yes⟩
private def significant : Degree := .limitedUse .yes .yes (.found (mkRat 1 4))
private def insignificant : Degree := .limitedUse .yes .no (.found (mkRat 1 100))
private def total : Degree := .stoppedUse .yes
private def impairment (d : Defect) (grade : Degree) (t : Tick) : Impairment :=
  ⟨d.ref,"Wirkung laut Feststellung F",⟨22,some 84,100,.yes⟩,agreedUse t,grade,.yes⟩
private def review (d : Defect) (grade : Degree) (t : Tick) : ReductionReview :=
  let i := impairment d grade t
  ⟨lease,d,i,t,some ⟨d.ref,i.component,t,[],.yes⟩,some (rent t)⟩

private def ordinary := review physical significant 50
private def totalAtDelivery := review atDelivery total 22
private def energySensitiveProject : ProjectRef := ⟨dwelling,"Nachweislich Endenergie sparende Fassade"⟩
private def physicalWorks := event "Fassadenmaßnahme beginnt" 28
private def clock (t : Tick) (onDay : Date) (began : Date) : EnergyClock :=
  ⟨energySensitiveProject,⟨event "Belegte erste Beeinträchtigung dieser Fassade" 29,began,.yes⟩,
    ⟨t,onDay,.yes⟩,.event,.yes⟩
private def modern (t : Tick) (day : Date) (began : Date := date 2026 4 5) : EnergyModernisation :=
  ⟨energySensitiveProject,physical.ref,ordinary.impairment.component,t,physicalWorks,.yes,.yes,.yes,
    clock t day began,.individuallyQualified .yes⟩
private def withReview (r : ReductionReview) (e : EnergyModernisation) : ReductionReview :=
  {r with energy := some ⟨r.impairment.defect,r.impairment.component,r.time,[e],.yes⟩}
private def applyEnergy (t : Tick) (day : Date) : ReductionReview :=
  withReview (review physical significant t) (modern t day)

private def oldRegime (mode : OldModernisationRoute) (works : Date := date 2013 5 2)
    (formationOnDay : Date := date 2013 4 1) : RegimeReview :=
  ⟨energySensitiveProject,⟨lease.formation,formationOnDay,.yes⟩,⟨physicalWorks,works,.yes⟩,
    ⟨50,date 2013 5 20,.yes⟩,mode,.yes⟩
private def oldNotice : OldModernisationRoute := .announcement ⟨event "Altmitteilung geht zu" 23,date 2013 4 19,.yes⟩ .yes
private def newerNotice : OldModernisationRoute := .announcement ⟨event "Mitteilung geht zu" 26,date 2013 5 1,.yes⟩ .yes
private def historic (r : RegimeReview) : ReductionReview :=
  withReview ordinary {modern 50 (date 2013 5 20) r.worksBegan.calendarDay with applicableRegime := .withTransitionEvidence r}

private def lateOldNotice : OldModernisationRoute :=
  .announcement ⟨event "Altmitteilung nach Ausführungsbeginn" 29,date 2013 4 24,.yes⟩ .yes
private def inconsistentOldNotice := historic (oldRegime lateOldNotice (date 2013 4 10))
private def formedOnReformDay := historic (oldRegime .unknown (date 2013 5 2) (date 2013 5 1))
private def inconsistentFirstImpact := withReview ordinary {modern 50 (date 2013 5 20) (date 2013 4 19) with
  applicableRegime := .withTransitionEvidence (oldRegime (.noOldRoute .yes)) }

private def clause : LeaseDefectClause := ⟨⟨dwelling,"Haftungsabrede K","Fassung F"⟩,physical.ref,
  event "Vereinbarung wirksam geschlossen" 31,⟨32,some 82,100,.yes⟩,.yes,.yes,.yes⟩

private def unresolved (g : Guard) : Bool := !g.established && !g.established false

theorem leasePerformanceAndChargesAreIndependentOfActualRentReduction :
    due.grantUse.established = true ∧ due.initialHandover.established = true ∧ due.maintain.established = true ∧
    due.rentBase.established = true ∧ (due.identifiedCharge.any (fun item => (item.borneByLandlord lease 24).established)) = true ∧
    ({due with identifiedCharge := some ⟨dwelling,"Betriebskosten B",24,.yes,.no⟩} : ObligationsReview).maintain.established = true ∧
    ({due with dueInitialHandover := .no} : ObligationsReview).initialHandover.established false = true ∧
    ordinary.partial.established = true := by decide

theorem initialDefectCoversCompleteFailureAndASeparateTimingWindow :
    totalAtDelivery.exemption.established = true ∧ totalAtDelivery.partial.established false = true ∧
    (review atDelivery total 21).exemption.established false = true ∧
    (review atDelivery total 84).exemption.established false = true ∧
    (review physical total 26).exemption.established false = true ∧
    (review physical total 27).exemption.established = true := by decide

theorem partialLossAndGuaranteedFeaturesApplyTheCorrectSignificanceBranch :
    ordinary.partial.established = true ∧ ordinary.negligible.established false = true ∧
    ordinary.calculation == some (mkRat 75000 1,"Cent") ∧
    (review physical insignificant 50).negligible.established = true ∧
    (review physical insignificant 50).partial.established false = true ∧
    (review lack insignificant 50).partial.established = true ∧
    (review laterLoss insignificant 50).partial.established = true ∧
    (review laterLoss insignificant 29).partial.established false = true := by decide

theorem completeOrPartialLegalDefectNeedsAnActualRightAndUseInterference :
    (review third total 50).exemption.established = true ∧ (review third significant 50).partial.established = true ∧
    (review {third with origin := .thirdRight {actualThirdRight with rightLegallyExists := .no}} total 50).exemption.established false = true ∧
    unresolved (review {third with origin := .thirdRight {actualThirdRight with thisRightDeprivesContractualUseInThisExtent := .unknown}} significant 50).partial = true := by decide

theorem temporaryExclusionPreservesTotalFailureAndExpiresAfterCalendarLimit :
    (applyEnergy 56 (date 2026 7 5)).energyException.established = true ∧
    (applyEnergy 56 (date 2026 7 5)).partial.established false = true ∧
    (applyEnergy 57 (date 2026 7 6)).partial.established = true ∧
    (applyEnergy 57 (date 2026 7 6)).energyException.established false = true ∧
    (withReview (review physical total 56) (modern 56 (date 2026 7 5))).exemption.established = true ∧
    (withReview (review physical total 56) (modern 56 (date 2026 7 5))).energyException.established false = true := by decide

theorem energyCauseDoesNotExtendToAnotherComponentOrAnotherTypeOfSavings :
    (withReview ordinary {modern 50 (date 2026 6 14) with thisDegreeOfLossIsCausedByThisMeasure := .no}).partial.established = true ∧
    (withReview ordinary {modern 50 (date 2026 6 14) with achievesSustainedFinalEnergySavingForThisRentalThing := .no}).partial.established = true ∧
    (withReview ordinary {modern 50 (date 2026 6 14) with component := "Andere getrennte Beeinträchtigung"}).partial.established = true ∧
    unresolved (withReview ordinary {modern 50 (date 2026 6 14) with thisDegreeOfLossIsCausedByThisMeasure := .unknown}).partial = true ∧
    unresolved ({ordinary with energy := none} : ReductionReview).partial = true := by decide

theorem reformTransitionDependsOnCorrectlyAssociatedOldNoticeOrExemptWork :
    (historic (oldRegime oldNotice)).partial.established = true ∧
    (historic (oldRegime newerNotice)).energyException.established = true ∧
    (historic (oldRegime (.exemptFromAnnouncement .yes) (date 2013 4 30))).partial.established = true ∧
    (historic (oldRegime (.exemptFromAnnouncement .yes))).energyException.established = true ∧
    unresolved (historic (oldRegime .unknown)).partial = true ∧
    (historic (oldRegime .unknown (date 2013 5 12) (date 2013 5 11))).energyException.established = true := by decide

theorem conflictingModernisationCalendarsDoNotSupportEitherRentConclusion :
    unresolved inconsistentOldNotice.energyException = true ∧
    unresolved inconsistentOldNotice.partial = true ∧
    inconsistentOldNotice.partial.gaps.any (·.evidence == .disputed) = true ∧
    formedOnReformDay.energyException.established = true ∧
    unresolved inconsistentFirstImpact.energyException = true ∧
    unresolved inconsistentFirstImpact.partial = true ∧
    inconsistentFirstImpact.energyException.gaps.any (·.evidence == .disputed) = true := by decide

theorem residentialClauseProtectionRequiresItsOwnLeaseClassificationAndExactScope :
    (clause.ineffectiveForResidentialLease lease physical 55).established = true ∧
    (clause.ineffectiveForResidentialLease {lease with kind := .nonResidentialRooms} physical 55).established false = true ∧
    unresolved (clause.ineffectiveForResidentialLease {lease with kind := .unresolved} physical 55) = true ∧
    (clause.ineffectiveForResidentialLease lease atDelivery 55).established false = true ∧
    (({clause with disadvantageForTenantInThisScope := .no} : LeaseDefectClause).ineffectiveForResidentialLease lease physical 55).established false = true := by decide

private def caseOf (id description : String) (atTime : Tick) (rows : List (Branch String)) : PackageCase :=
  { id := "LR-" ++ id, description, findings := rows, asOf := some atTime,
    issues := ["Die Kenntnis- und Anzeigeregeln nach §§ 536b und 536c sowie sonstige Anspruchsvoraussetzungen werden gesondert geprüft."] }
private def obligationsCase (id description : String) (r : ObligationsReview) := caseOf id description r.atTime r.findings
private def reductionCase (id description : String) (r : ReductionReview) := caseOf id description r.time r.findings
private def clauseCase (id description : String) (f : LeaseContext) (c : LeaseDefectClause := clause)
    (d : Defect := physical) := caseOf id description 55 [residentialClauseRule c f d 55]

def cases : List PackageCase := [
  obligationsCase "MIETE-PFLICHTEN" "Der Vertrag bezeichnet Wohnnutzung, Zustand, Lasten und Mietzins zur laufenden Mietzeit. Überlassung ist zum Bezugspunkt geschuldet." due,
  obligationsCase "MIETE-LASTEN-ZUGEORDNET" "Die betrachtete Last ist nach eigener Prüfung dem Vermieter zugeordnet." due,
  obligationsCase "MIETE-LAST-ANDERE-UMLAGE" "Die berücksichtigte laufende Last ist für diesen Teil nach eigener gesetzlicher und vertraglicher Prüfung anders zugewiesen." {
    due with identifiedCharge := some ⟨dwelling,"Anderweitig zu beurteilende laufende Kosten",24,.yes,.no⟩ },
  obligationsCase "MIETE-UEBERLASSUNG-NOCH-NICHT-FAELLIG" "Die konkret zugeordnete Pflicht zur Überlassung ist zum ausgewiesenen Zeitpunkt nach der Prüfung noch nicht fällig." {
    due with dueInitialHandover := .no },
  obligationsCase "MIETE-ZWECK-OFFEN" "Welcher Zustand für genau diesen Mietgebrauch geschuldet ist, bleibt offen." {
    due with condition := {due.condition with legallyDeterminedAsTheAgreedUse := .unknown} },
  obligationsCase "MIETE-NACH-MIETZEIT" "Die Mietzeit ist zum Bezugspunkt bereits beendet." {
    due with atTime := 92, condition := agreedUse 92,agreedRent := some (rent 92),dueInitialHandover := .no },
  reductionCase "MANGEL-BEI-UEBERLASSUNG" "Die Gebrauchstauglichkeit war bei tatsächlicher Überlassung vollständig aufgehoben." totalAtDelivery,
  reductionCase "MANGEL-VOR-UEBERLASSUNG" "Zum geprüften früheren Zeitpunkt ist die Überlassung noch nicht eingetreten." (review atDelivery total 21),
  reductionCase "MANGEL-WAEHREND-MIETZEIT-VOLL" "In der Mietzeit ist der Mangel entstanden. Er hebt den vertragsgemäßen Gebrauch im untersuchten Abschnitt völlig auf." (review physical total 45),
  reductionCase "MANGEL-WAEHREND-MIETZEIT-ANTEILIG" "Eine erhebliche Teilminderung von einem Viertel und 100.000 Cent Bemessungsgrundlage sind im abgegrenzten Abschnitt rechtlich bestimmt." ordinary,
  reductionCase "MANGEL-VOR-ENTSTEHUNG" "Der erst später entstandene Mangel lässt sich bei dem früheren Bezugspunkt noch nicht unterlegen." (review physical significant 26),
  reductionCase "MANGEL-NACH-ENDE-DER-WIRKUNG" "Der frühere Mangel beeinträchtigt den Gebrauch an der ersten ausgeschlossenen Zeitmarke nicht mehr." (review physical significant 84),
  reductionCase "MINDERUNG-UNERHEBLICH" "Die Störung des Gebrauchs ist als unerheblich eingeordnet und es fehlt eine einschlägige Zusicherung." (review physical insignificant 50),
  reductionCase "MINDERUNG-QUOTENBASIS-OFFEN" "Der Teilminderungstatbestand ist erfüllt. Die rechtlich maßgebliche Bemessungsgrundlage und damit der konkrete Betrag bleiben offen." {
    ordinary with priceBase := none },
  reductionCase "ZUSICHERUNG-FEHLT" "Die konkret zugesicherte Eigenschaft fehlt. Die als gering eingeordnete Teilbeeinträchtigung fällt in den gesonderten Abs. 2." (review lack insignificant 50),
  reductionCase "ZUSICHERUNG-SPAETER-ENTFALLEN" "Die Eigenschaft wurde zugesichert und tatsächlich später verloren." (review laterLoss insignificant 50),
  reductionCase "ZUSICHERUNG-ENTFALL-NOCH-NICHT" "Bei der Bewertung vor dem Wegfall ist der spätere Verlust noch nicht eingetreten." (review laterLoss insignificant 29),
  reductionCase "DRITTRECHT-VOLLER-GEBRAUCHSENTZUG" "Für die Mietsache ist ein Recht Dritter mit vollständigem Entzug des vereinbarten Gebrauchs belegt." (review third total 50),
  reductionCase "DRITTRECHT-TEILENTZUG" "Ein Drittrecht entzieht nur einen konkret abgegrenzten Teil des vereinbarten Gebrauchs." (review third significant 50),
  reductionCase "RECHTSANMASSUNG-OHNE-RECHT" "Ein Dritter behauptet ein Recht, das nach der rechtlichen Feststellung nicht besteht." (review {third with origin := .thirdRight {actualThirdRight with rightLegallyExists := .no}} total 50),
  reductionCase "DRITTRECHT-ENTZUG-OFFEN" "Das Recht eines Dritten ist belegt. Die Auswirkung auf den Gebrauch bleibt ungeklärt." (review {third with origin := .thirdRight {actualThirdRight with thisRightDeprivesContractualUseInThisExtent := .unknown}} significant 50),
  reductionCase "ENERGIE-LETZTER-KALENDERTAG" "Festgestellter Ereignisanker 5. April, gleiche energetische Maßnahme und letzter Tag 5. Juli nach der belegten Kalenderberechnung." (applyEnergy 56 (date 2026 7 5)),
  reductionCase "ENERGIE-TAG-NACH-FRIST" "Dieselbe Beeinträchtigung besteht am ersten ausgeschlossenen Kalendertag 6. Juli fort." (applyEnergy 57 (date 2026 7 6)),
  reductionCase "ENERGIE-BEI-VOLLAUSFALL" "Vollständige Gebrauchsaufhebung auch während der ersten drei Monate der beurteilten energetischen Maßnahme." (withReview (review physical total 56) (modern 56 (date 2026 7 5))),
  reductionCase "ENERGIE-ANDERE-MASSNAHME" "Nachgewiesene andere, getrennte Beeinträchtigung während derselben Bauarbeiten." (withReview ordinary { modern 50 (date 2026 6 14) with thisDegreeOfLossIsCausedByThisMeasure := .no }),
  reductionCase "ENERGIE-GESONDERTES-BAUTEIL" "Die bestimmte energetische Beeinträchtigung betrifft einen anderen abgrenzbaren und gesondert geprüften Teil." (withReview ordinary { modern 50 (date 2026 6 14) with component := "Andere getrennte Beeinträchtigung" }),
  reductionCase "ENERGIE-NICHT-ENDENERGIE" "Die geprüfte Maßnahme führt nach rechtlicher Würdigung nicht zu nachhaltiger Einsparung von Endenergie in Bezug auf die Mietsache." (withReview ordinary { modern 50 (date 2026 6 14) with achievesSustainedFinalEnergySavingForThisRentalThing := .no }),
  reductionCase "ENERGIE-KAUSALITAET-OFFEN" "Ob die konkrete Beeinträchtigung dieser Maßnahme zugerechnet werden kann, ist unklar." (withReview ordinary { modern 50 (date 2026 6 14) with thisDegreeOfLossIsCausedByThisMeasure := .unknown }),
  reductionCase "ENERGIE-RECHTSANWENDUNG-OFFEN" "Die Einordnung unter die zeitlich einschlägige Fassung der Energieausnahme ist offen." (withReview ordinary { modern 50 (date 2026 6 14) with applicableRegime := .unknown }),
  reductionCase "UEBERLEITUNG-ALTMITTEILUNG" "Für die bei Reformbeginn bestehende Miete geht die rechtlich erfasste Altmitteilung vor dem Stichtag zu." (historic (oldRegime oldNotice)),
  reductionCase "UEBERLEITUNG-MITTEILUNG-AM-STICHTAG" "Der Zugang erfolgt am Stichtag. Die bezeichnete Maßnahme unterfällt nicht dem Mitteilungsübergang." (historic (oldRegime newerNotice)),
  reductionCase "UEBERLEITUNG-ALTER-MASSNAHMENBEGINN" "Die konkrete nach altem Recht ankündigungsfreie Maßnahme beginnt vor dem Stichtag." (historic (oldRegime (.exemptFromAnnouncement .yes) (date 2013 4 30))),
  reductionCase "UEBERLEITUNG-SPAETER-MASSNAHMENBEGINN" "Die konkrete nach altem Recht ankündigungsfreie Maßnahme beginnt nach dem Stichtag." (historic (oldRegime (.exemptFromAnnouncement .yes))),
  reductionCase "UEBERLEITUNG-ALTMITTEILUNG-NACH-BAUBEGINN" "Die als ordnungsgemäß ausgewiesene Altmitteilung ging nach belegtem Baubeginn zu. Die Angaben zum Altvorrang widersprechen sich." inconsistentOldNotice,
  reductionCase "UEBERLEITUNG-VERTRAG-AM-STICHTAG" "Der Mietvertrag entsteht genau am Stichtag. Beide rechtlich an dieses Mietverhältnis geknüpften Altwege setzen ein Ereignis vor diesem Tag voraus." formedOnReformDay,
  reductionCase "ENERGIE-BEEINTRAECHTIGUNG-VOR-BAUBEGINN" "Die kalendarisch vor Baubeginn eingeordnete Beeinträchtigung und die belegte Ereignisreihenfolge derselben energetischen Maßnahme widersprechen sich." inconsistentFirstImpact,
  reductionCase "UEBERLEITUNG-TATBESTAND-OFFEN" "Ob ein einschlägiger Übergangsweg für diesen älteren Mietvertrag und genau diese Modernisierung greift, ist nicht festgestellt." (historic (oldRegime .unknown)),
  clauseCase "WOHNRAUM-KLAUSEL-NACHTEILIG" "Die rechtlich zugeordnete Wohnraumklausel beschränkt den Schutz für genau diesen Mangel nachteilig." lease,
  clauseCase "GEWERBERAUM-GESONDERTE-PRUEFUNG" "Für die erfassten nicht als Wohnraum vermieteten Räume ist die besondere Wohnraumnorm nicht einschlägig." {lease with kind := .nonResidentialRooms},
  clauseCase "WOHNRAUM-KLAUSEL-KEIN-NACHTEIL" "Die Vereinbarung weicht in diesem Umfang nicht zum Nachteil des Mieters ab." lease {clause with disadvantageForTenantInThisScope := .no},
  clauseCase "WOHNRAUM-KLAUSEL-FREMDER-MANGEL" "Die vorgelegte Klausel betrifft einen anderen konkreten Mangel." lease clause atDelivery,
  clauseCase "WOHNRAUM-RECHTLICHE-EINORDNUNG-OFFEN" "Die rechtliche Einordnung des Mietobjekts als Wohnraum bleibt offen." {lease with kind := .unresolved} ]

end Examples

def package : Package where
  id := "lease-obligations-and-rent-reduction"
  title := "Pflichten aus dem Mietvertrag und zeitbezogene Mietminderung"
  cases := Examples.cases

end GermanLegalLean.BGB.LeaseObligationsAndRentReduction
