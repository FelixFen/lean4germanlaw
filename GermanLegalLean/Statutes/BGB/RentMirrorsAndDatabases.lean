import GermanLegalLean.Statutes.BGB.RentCapAndDesignation
import GermanLegalLean.Statutes.BGB.AvoidanceGrounds
import GermanLegalLean.Statutes.BGB.Obligations
import GermanLegalLean.Statutes.BGB.LeaseObligationsAndRentReduction

namespace GermanLegalLean.BGB.RentMirrorsAndDatabases

open AvoidanceGrounds (Moment Observation)
open Deadlines (Date dateText)
open LeaseObligationsAndRentReduction (LeaseRef)
open Obligations (Datum)
open RentCapAndDesignation (Area)

abbrev mirrorSource := "bgb.558c.1.1.mirror-overview-created-or-recognised-by-authorised-bodies"
abbrev territorySource := "bgb.558c.2.1.municipalities-and-municipal-parts"
abbrev simpleUpdateSource := "bgb.558c.3.1.regular-two-year-market-adaptation"
abbrev needSource := "bgb.558c.4.1.authority-should-create-if-needed-and-proportionate"
abbrev populationSource := "bgb.558c.4.2.required-for-more-than-fifty-thousand-residents"
abbrev publishSource := "bgb.558c.4.3.publish-mirrors-and-amendments"
abbrev regulationSource := "bgb.558c.5.1.federal-regulation-with-bundesrat-consent"
abbrev scientificSource := "bgb.558d.1.1.qualified-mirror-scientific-and-recognised"
abbrev statutoryPresumptionSource := "bgb.558d.1.2.scientific-presumption-from-regulation-compliance"
abbrev jointPresumptionSource := "bgb.558d.1.3.scientific-presumption-from-both-recognitions"
abbrev qualifiedUpdateSource := "bgb.558d.2.1.qualified-mirror-must-be-adapted-every-two-years"
abbrev methodSource := "bgb.558d.2.2.sample-or-official-federal-price-index"
abbrev newEditionSource := "bgb.558d.2.3.qualified-mirror-newly-prepared-after-four-years"
abbrev surveySource := "bgb.558d.2.4.data-survey-cutoff-governs-adaptation-and-renewal"
abbrev qualifiedPublishSource := "bgb.558d.2.5.same-reference-date-for-publication"
abbrev rentsPresumptionSource := "bgb.558d.3.1.timely-qualified-mirror-rents-presumed-comparable"
abbrev runningDatabaseSource := "bgb.558e.1.continuously-maintained-rent-database"
abbrev databaseActorsSource := "bgb.558e.1.municipal-or-jointly-represented-operation-or-recognition"
abbrev extractSource := "bgb.558e.1.information-allows-inference-for-individual-dwellings"

private def fact (source label : String) (value : Evidence) : Guard := .fact label value [source]
private def missing (source label : String) : Guard := fact source label .unknown
private def issue (id : String) (sources : List String) (subject outcome : String) (guard : Guard)
    (time : Option Tick := none) : Branch String :=
  ⟨id,sources,subject,outcome,guard,if guard.established then time else none⟩

private def onOrBefore (a b : Date) : Bool := (compare a b).isLE
private def before (a b : Date) : Bool := (compare a b).isLT

private def sameRecord (fits : Bool) (source label : String) : Guard :=
  if fits then .top else missing source label

private def withTime (event : Observation) (source label : String) (use : Moment → Guard) : Guard :=
  match event with
  | .occurred time => use time
  | .absent => fact source label .no
  | .unknown => missing source label
  | .disputed => fact source label .disputed

structure VersionRef where
  name : String
  edition : String
  deriving BEq, Repr

def VersionRef.identified (v : VersionRef) : Bool := !v.name.isEmpty && !v.edition.isEmpty

def VersionRef.subject (v : VersionRef) : String := v.name ++ " · " ++ v.edition

structure AuthorityAct where
  version : VersionRef
  office : String
  when : Observation := .unknown
  competentUnderStateLaw : Evidence := .unknown
  performedTheIdentifiedAct : Evidence := .unknown
  deriving Repr

def AuthorityAct.qualifies (a : AuthorityAct) (v : VersionRef) (asOf : Moment) (source : String) : Guard := .all [
  sameRecord (a.version == v) source "Behördenakt gehört zu genau dieser Fassung",
  .check "Die handelnde Behörde ist bezeichnet" !a.office.isEmpty,
  a.when.seen asOf "Der konkret beurteilte Behördenakt liegt vor" [source],
  fact source "Die Behörde ist nach Landesrecht für den konkret bezeichneten Gegenstand zuständig" a.competentUnderStateLaw,
  fact source "Die Behörde hat die bezeichnete Handlung für diese Fassung vorgenommen" a.performedTheIdentifiedAct]

structure JointAct where
  version : VersionRef
  landlords : String
  tenants : String
  when : Observation := .unknown
  bothLegallyRepresentTheirInterests : Evidence := .unknown
  actedJointlyForThisVersion : Evidence := .unknown
  deriving Repr

def JointAct.qualifies (a : JointAct) (v : VersionRef) (asOf : Moment) (source : String) : Guard := .all [
  sameRecord (a.version == v) source "Gemeinsamer Akt gehört zu genau dieser Fassung",
  .check "Interessenvertretungen beider Seiten sind konkret und getrennt bezeichnet"
    (!a.landlords.isEmpty && !a.tenants.isEmpty && a.landlords != a.tenants),
  a.when.seen asOf "Der gemeinsame Akt der bezeichneten Interessenvertretungen liegt vor" [source],
  fact source "Die bezeichneten Stellen vertreten rechtlich Vermieter- und Mieterinteressen" a.bothLegallyRepresentTheirInterests,
  fact source "Die beiden Vertretungen haben die konkret beurteilte Handlung gemeinsam vorgenommen" a.actedJointlyForThisVersion]

structure MirrorActors where
  authority : Option AuthorityAct := none
  representatives : Option JointAct := none
  deriving Repr

def MirrorActors.authorityGuard (a : MirrorActors) (v : VersionRef) (asOf : Moment) (source : String) : Guard :=
  match a.authority with
  | some office => office.qualifies v asOf source
  | none => missing source "Einschlägiger institutioneller Befund der zuständigen Behörde"

def MirrorActors.jointGuard (a : MirrorActors) (v : VersionRef) (asOf : Moment) (source : String) : Guard :=
  match a.representatives with
  | some joint => joint.qualifies v asOf source
  | none => missing source "Einschlägiger gemeinsamer Befund beider Interessenvertretungen"

structure RentMirror where
  version : VersionRef
  territories : List Area
  territoryLegallyAssigned : Evidence := .unknown
  overviewOfLocalComparableRents : Evidence := .unknown
  creationOrRecognition : MirrorActors := {}
  deriving Repr

def RentMirror.coverage (m : RentMirror) : Guard := .all [
  .check "Der Mietspiegel bezeichnet eine oder mehrere Gemeinden oder Gemeindeteile eindeutig"
    (!m.territories.isEmpty && m.territories.all Area.identified && m.territories.eraseDups.length == m.territories.length),
  fact territorySource "Die bezeichnete örtliche Abgrenzung ist dieser Fassung rechtlich zugeordnet" m.territoryLegallyAssigned]

def RentMirror.qualifies (m : RentMirror) (asOf : Moment) : Guard := .all [
  .check "Übersicht und Fassung sind ausdrücklich bezeichnet" m.version.identified,
  m.coverage,
  fact mirrorSource "Die Übersicht enthält im geprüften Umfang die ortsübliche Vergleichsmiete" m.overviewOfLocalComparableRents,
  .any [m.creationOrRecognition.authorityGuard m.version asOf mirrorSource,
    m.creationOrRecognition.jointGuard m.version asOf mirrorSource]]

structure Publication where
  edition : VersionRef
  published : Observation := .unknown
  publicationOfThisText : Evidence := .unknown
  deriving Repr

def Publication.qualifies (p : Publication) (v : VersionRef) (asOf : Moment) (source : String) : Guard := .all [
  sameRecord (p.edition == v) source "Veröffentlichung gehört genau zu dieser Mietspiegelfassung",
  p.published.seen asOf "Veröffentlichung dieser Mietspiegelfassung ist eingetreten" [source],
  fact source "Die bezeichnete Veröffentlichung erfasste den tatsächlichen Inhalt dieser Fassung" p.publicationOfThisText]

structure MirrorChange where
  initial : VersionRef
  version : VersionRef
  adopted : Observation := .unknown
  legallyUpdatesTheOriginalMirror : Evidence := .unknown
  adaptedToMarketEvolution : Evidence := .unknown
  deriving Repr

def MirrorChange.bound (a : MirrorChange) (m : RentMirror) (asOf : Moment) (source : String) : Guard := .all [
  sameRecord (a.initial == m.version) source "Anpassung betrifft genau diesen ursprünglichen Mietspiegel",
  .check "Anpassung und ursprüngliche Fassung sind als verschiedene Fassungen desselben Mietspiegels bezeichnet"
    (a.version.identified && a.version.name == a.initial.name && a.version.edition != a.initial.edition),
  a.adopted.seen asOf "Der konkret bezeichnete Änderungsvorgang ist tatsächlich erfolgt" [source],
  fact source "Die bezeichnete Fassung ändert diesen Mietspiegel rechtlich wirksam" a.legallyUpdatesTheOriginalMirror]

def MirrorChange.qualifies (a : MirrorChange) (m : RentMirror) (asOf : Moment) (source : String) : Guard := .all [
  a.bound m asOf source,
  fact source "Die Anpassung entspricht fachlich der Marktentwicklung im geprüften Umfang" a.adaptedToMarketEvolution]

private def publishAfter (p : Publication) (action : Observation) (source : String) : Guard :=
  withTime p.published source "Veröffentlichungszeitpunkt der bezeichneten Fassung" fun published =>
    withTime action source "Zeitpunkt der bezeichneten Anpassung" fun prepared =>
      .check "Die geprüfte Fassung ist seit ihrer Anpassung veröffentlicht" (prepared.noLaterThan published)

def MirrorChange.published (a : MirrorChange) (m : RentMirror) (p : Publication) (asOf : Moment) : Guard := .all [
  m.qualifies asOf, a.bound m asOf publishSource, p.qualifies a.version asOf publishSource, publishAfter p a.adopted publishSource]

def twoOrFourYearsAfter (start : Date) (years : Nat) : Option Date :=
  (Deadlines.periodEnd start .dayStart (.years years)).toOption.map (·.lastDay.addDays 1)

structure OrdinaryRevision where
  mirror : RentMirror
  referenceDay : Datum Date := .unknown
  referenceLegallyStartsTheTwoYears : Evidence := .unknown
  alteration : Option MirrorChange := none
  noQualifyingChangeByReviewDate : Evidence := .unknown
  deriving Repr

def OrdinaryRevision.timely (r : OrdinaryRevision) (asOf : Moment) : Guard := .all [r.mirror.qualifies asOf,
  fact simpleUpdateSource "Der bezeichnete Anfangstag ist für diese Zweijahresprüfung rechtlich maßgeblich"
    r.referenceLegallyStartsTheTwoYears,
  r.referenceDay.checked "Rechtlicher Ausgangstag der Zweijahresprüfung" [simpleUpdateSource] fun first =>
    .all [.check "Der rechtlich maßgebliche Ausgangstag liegt spätestens am Prüftag" (onOrBefore first asOf.day),
    match twoOrFourYearsAfter first 2 with
    | some boundary =>
      if before asOf.day boundary then .check s!"Der Zweijahrespunkt {dateText boundary} ist noch nicht erreicht" true
      else match r.alteration with
        | some action => .all [action.qualifies r.mirror asOf simpleUpdateSource,
          withTime action.adopted simpleUpdateSource "Zeitpunkt dieser Anpassung" fun when =>
            .check s!"Anpassung liegt zwischen Ausgangstag und Zweijahrespunkt {dateText boundary}"
              (onOrBefore first when.day && onOrBefore when.day boundary)]
        | none => match r.noQualifyingChangeByReviewDate with
          | .yes => fact simpleUpdateSource "Nach geprüftem Befund fehlt eine rechtzeitige Marktanpassung" .no
          | .disputed => fact simpleUpdateSource "Rechtzeitigkeit der Marktanpassung ist streitig" .disputed
          | _ => missing simpleUpdateSource "Rechtzeitige Marktanpassung für diese Fassung"
    | none => missing simpleUpdateSource "Zweijahrespunkt zum rechtlich maßgeblichen Ausgangstag"]]

structure MunicipalDuty where
  wholeMunicipality : Area
  responsibleAuthority : String
  responsibilityUnderStateLaw : Evidence := .unknown
  regimeAppliesAtReviewDate : Evidence := .unknown
  needForAMirror : Evidence := .unknown
  reasonableExpense : Evidence := .unknown
  population : Datum Nat := .unknown
  populationDeterminedForThisMunicipality : Evidence := .unknown
  deriving Repr

def MunicipalDuty.scope (r : MunicipalDuty) (source : String) : Guard := .all [
  .check "Gemeinde und die für sie bezeichnete Behörde sind konkret bestimmt"
    (r.wholeMunicipality.identified && r.wholeMunicipality.identifiedPart.isNone && !r.responsibleAuthority.isEmpty),
  fact source "Die benannte Behörde ist für die Gemeinde nach Landesrecht zuständig" r.responsibilityUnderStateLaw,
  fact source "Die gepinnte Fassung und gegebenenfalls Art. 229 § 62 EGBGB sind für diesen Zeitpunkt geprüft" r.regimeAppliesAtReviewDate]

def MunicipalDuty.shouldPrepare (r : MunicipalDuty) : Guard := .all [r.scope needSource,
  fact needSource "Für die Erstellung des Mietspiegels besteht ein Bedürfnis" r.needForAMirror,
  fact needSource "Die Erstellung ist mit vertretbarem Aufwand möglich" r.reasonableExpense]

def MunicipalDuty.mustPrepare (r : MunicipalDuty) : Guard := .all [r.scope populationSource,
  fact populationSource "Die maßgebliche Einwohnerzahl ist gerade für diese Gemeinde festgestellt"
    r.populationDeterminedForThisMunicipality,
  r.population.checked "Einwohnerzahl der bezeichneten Gemeinde" [populationSource] fun residents =>
    .check s!"Die Gemeinde hat {residents} Einwohner und überschreitet die Schwelle von 50.000" (50000 < residents)]

inductive RegulationTopic where
  | content | creation | adaptation | documentation | publication
  deriving BEq, Repr

structure FederalMirrorRegulation where
  regulation : VersionRef
  topics : List RegulationTopic
  issued : Observation := .unknown
  startsOn : Datum Date := .unknown
  federalGovernmentIssued : Evidence := .unknown
  bundesratConsented : Evidence := .unknown
  enactedUnderSection558cAsRegulation : Evidence := .unknown
  exactVersionLegallyApplies : Evidence := .unknown
  deriving Repr

def FederalMirrorRegulation.authorised (r : FederalMirrorRegulation) (asOf : Moment) : Guard := .all [
  .check "Rechtsverordnung, Fassung und Regelungsgegenstände sind bezeichnet"
    (r.regulation.identified && !r.topics.isEmpty && r.topics.eraseDups.length == r.topics.length),
  r.issued.seen asOf "Erlass der konkret bezeichneten Rechtsverordnung" [regulationSource],
  fact regulationSource "Die Bundesregierung hat die bezeichnete Regelung erlassen" r.federalGovernmentIssued,
  fact regulationSource "Der Bundesrat hat dieser Rechtsverordnung zugestimmt" r.bundesratConsented,
  fact regulationSource "Die bezeichneten Regelungsteile sind Rechtsverordnung nach § 558c Abs. 5" r.enactedUnderSection558cAsRegulation]

def FederalMirrorRegulation.inForce (r : FederalMirrorRegulation) (asOf : Moment) : Guard := .all [r.authorised asOf,
  r.startsOn.checked "Inkrafttreten der bezeichneten Verordnungsfassung" [regulationSource] fun start =>
    .check "Der einschlägige Beginn der Verordnung liegt spätestens am Prüftag" (onOrBefore start asOf.day),
  fact regulationSource "Gerade die geprüfte Verordnungsfassung gilt für diesen Fall" r.exactVersionLegallyApplies]

structure RegulationCompliance where
  mirror : VersionRef
  applicableRegulation : FederalMirrorRegulation
  meetsQualifiedMirrorRequirements : Evidence := .unknown
  deriving Repr

def RegulationCompliance.presumption (r : RegulationCompliance) (m : RentMirror) (asOf : Moment) : Guard := .all [
  m.qualifies asOf,
  sameRecord (r.mirror == m.version) statutoryPresumptionSource "Verordnungsprüfung gehört genau zu dieser Mietspiegelfassung",
  r.applicableRegulation.inForce asOf,
  fact statutoryPresumptionSource "Die Mietspiegelfassung erfüllt die einschlägigen Anforderungen an qualifizierte Mietspiegel"
    r.meetsQualifiedMirrorRequirements]

structure QualifiedMirror where
  mirror : RentMirror
  recognitionAsQualified : MirrorActors := {}
  scientificMethodDirectlyEstablished : Evidence := .unknown
  regulationCompliance : Option RegulationCompliance := none
  scientificPresumptionRebutted : Evidence := .unknown
  deriving Repr

def QualifiedMirror.regulatoryPresumption (q : QualifiedMirror) (asOf : Moment) : Guard :=
  match q.regulationCompliance with
  | some compliance => compliance.presumption q.mirror asOf
  | none => missing statutoryPresumptionSource "Befund zur konkret einschlägigen Mietspiegelverordnung"

def QualifiedMirror.jointPresumption (q : QualifiedMirror) (asOf : Moment) : Guard := .all [q.mirror.qualifies asOf,
  q.recognitionAsQualified.authorityGuard q.mirror.version asOf jointPresumptionSource,
  q.recognitionAsQualified.jointGuard q.mirror.version asOf jointPresumptionSource]

def QualifiedMirror.scientificMethod (q : QualifiedMirror) (asOf : Moment) : Guard :=
  let direct := fact scientificSource "Erstellung nach anerkannten wissenschaftlichen Grundsätzen ist fachlich beurteilt"
    q.scientificMethodDirectlyEstablished
  let failed := fact scientificSource "Gegenbeweis gegen die Vermutung der wissenschaftlichen Erstellung ist geführt" q.scientificPresumptionRebutted
  match q.scientificMethodDirectlyEstablished with
  | .yes => if q.scientificPresumptionRebutted == .yes then
      fact scientificSource "Direkter Nachweis und Gegenbeweis zur wissenschaftlichen Erstellung widersprechen sich" .disputed
    else direct
  | .no | .disputed => direct
  | .unknown => .all [.any [q.regulatoryPresumption asOf,q.jointPresumption asOf],.deny failed]

def QualifiedMirror.qualifies (q : QualifiedMirror) (asOf : Moment) : Guard := .all [q.mirror.qualifies asOf,
  .any [q.recognitionAsQualified.authorityGuard q.mirror.version asOf scientificSource,
    q.recognitionAsQualified.jointGuard q.mirror.version asOf scientificSource],
  q.scientificMethod asOf]

inductive AdjustmentMethod where
  | sample (legallyAppropriateSample : Evidence)
  | federalIndex (series : String) (statutorySeriesAndChangeAreApplicable : Evidence)
  | different | unknown | disputed
  deriving Repr

def AdjustmentMethod.qualifies : AdjustmentMethod → Guard
  | .sample appropriate => fact methodSource "Eine rechtlich geeignete Stichprobe trägt die Anpassung" appropriate
  | .federalIndex series appropriate => .all [
      .check "Der maßgebliche Preisindex des Statistischen Bundesamts ist konkret bezeichnet" !series.isEmpty,
      fact methodSource "Die Entwicklung des bundesweiten Preisindexes für die Lebenshaltung aller privaten Haushalte trägt diese Anpassung" appropriate]
  | .different => .bottom
  | .unknown => missing methodSource "Anpassungsmethode des qualifizierten Mietspiegels"
  | .disputed => fact methodSource "Anpassungsmethode ist streitig" .disputed

structure QualifiedAdjustment where
  change : MirrorChange
  method : AdjustmentMethod := .unknown
  referenceDate : Datum Date := .unknown
  dateBelongsToSampleOrIndexUsed : Evidence := .unknown
  publication : Publication
  deriving Repr

structure QualifiedTimeline where
  qualification : QualifiedMirror
  surveyed : Datum Date := .unknown
  actualSurveyCutoffForThisEdition : Evidence := .unknown
  calendarProfileApplies : Evidence := .unknown
  originalPublication : Publication
  adjustment : Option QualifiedAdjustment := none
  /-- Vollständiger Befund, dass keine Marktanpassung auf rechtzeitiger Datengrundlage vorliegt. -/
  qualifiedAdjustmentIsAbsent : Evidence := .unknown
  deriving Repr

def QualifiedTimeline.withCutoff (t : QualifiedTimeline) (asOf : Moment) (source : String)
    (read : Date → Date → Date → Guard) : Guard := .all [
  fact surveySource "Der bezeichnete Stichtag ist der tatsächliche Datenerhebungsstichtag dieser ursprünglichen Fassung"
    t.actualSurveyCutoffForThisEdition,
  fact source "Die Zweijahres- und Vierjahresgrenzen werden nach diesem tagesbezogenen Kalenderprofil berechnet" t.calendarProfileApplies,
  t.surveyed.checked "Stichtag der für diesen Mietspiegel erhobenen Daten" [source,surveySource] fun surveyed =>
    .all [.check "Der Erhebungsstichtag liegt spätestens am Prüftag" (onOrBefore surveyed asOf.day),
      match twoOrFourYearsAfter surveyed 2,twoOrFourYearsAfter surveyed 4 with
      | some two,some four => read surveyed two four
      | _,_ => missing source "Berechnete Grenzen der Marktanpassung und Neuerstellung"]]

def QualifiedAdjustment.timelyReference (r : QualifiedAdjustment) (m : RentMirror)
    (surveyed two : Date) (asOf : Moment) : Guard := .all [
  r.change.qualifies m asOf qualifiedUpdateSource, r.method.qualifies,
  fact surveySource "Der bezeichnete Datenstichtag gehört zur tatsächlich verwendeten Stichprobe oder zum Indexstand"
    r.dateBelongsToSampleOrIndexUsed,
  r.referenceDate.checked "Stichtag der Stichprobe oder des Indexstands der konkreten Anpassung" [surveySource] fun used =>
    withTime r.change.adopted qualifiedUpdateSource "Zeitpunkt der Feststellung der konkreten Marktanpassung" fun adopted =>
      .check s!"Der für die Anpassung verwendete Datenstichtag liegt bis zum {dateText two} und vor oder an ihrem Feststellungstag"
        (onOrBefore surveyed used && onOrBefore used two && onOrBefore used adopted.day)]

def QualifiedTimeline.updateAt (t : QualifiedTimeline) (asOf : Moment) : Guard :=
  t.withCutoff asOf qualifiedUpdateSource fun surveyed two _ =>
    if before asOf.day two then .check s!"Der Zweijahrespunkt der Datengrundlage liegt am {dateText two}" true
    else match t.adjustment with
      | some revised =>
        match revised.change.adopted.when? with
        | some adopted =>
          if adopted.noLaterThan asOf then revised.timelyReference t.qualification.mirror surveyed two asOf
          else missing qualifiedUpdateSource "Am historischen Prüfzeitpunkt ist die spätere Anpassung anhand der rechtzeitig erhobenen Daten noch nicht nachgewiesen"
        | none => revised.timelyReference t.qualification.mirror surveyed two asOf
      | none => match t.qualifiedAdjustmentIsAbsent with
        | .yes => fact qualifiedUpdateSource "Eine Marktanpassung auf rechtzeitiger Datengrundlage fehlt" .no
        | .disputed => fact qualifiedUpdateSource "Rechtzeitige Datengrundlage der Marktanpassung ist streitig" .disputed
        | _ => missing qualifiedUpdateSource "Marktanpassung auf rechtzeitiger Datengrundlage"

def QualifiedTimeline.newEditionRequired (t : QualifiedTimeline) (asOf : Moment) : Guard :=
  t.withCutoff asOf newEditionSource fun _ _ four =>
    .check s!"Seit der Datenerhebung sind vier Jahre verstrichen. Die Grenze liegt am {dateText four}"
      (onOrBefore four asOf.day)

def QualifiedTimeline.withPublicationDates (t : QualifiedTimeline) (asOf : Moment)
    (read : Moment → Date → Date → Guard) : Guard :=
  t.withCutoff asOf qualifiedPublishSource fun surveyed _ _ => .all [
    t.originalPublication.qualifies t.qualification.mirror.version asOf qualifiedPublishSource,
    withTime t.originalPublication.published qualifiedPublishSource "Veröffentlichungstag der ursprünglichen Fassung" fun published =>
      .all [.check "Die ursprüngliche Veröffentlichung liegt seit dem Erhebungsstichtag" (onOrBefore surveyed published.day),
        match twoOrFourYearsAfter published.day 2,twoOrFourYearsAfter published.day 4 with
        | some two, some four => read published two four
        | _,_ => missing qualifiedPublishSource "Zwei und vier Jahre seit Veröffentlichung der Ausgangsfassung"]]

def QualifiedTimeline.publicationAt (t : QualifiedTimeline) (v : VersionRef) (asOf : Moment) : Guard :=
  t.withPublicationDates asOf fun originalRelease publishBy _ =>
    let first := t.qualification.mirror.version
    if v == first then .top
    else match t.adjustment with
    | some adjusted => .all [
      adjusted.change.qualifies t.qualification.mirror asOf qualifiedPublishSource,
      adjusted.publication.qualifies v asOf qualifiedPublishSource,
      sameRecord (adjusted.change.version == v) qualifiedPublishSource "Veröffentlichung gehört zur konkret geprüften Marktanpassung",
      publishAfter adjusted.publication adjusted.change.adopted qualifiedPublishSource,
      withTime adjusted.publication.published qualifiedPublishSource "Veröffentlichung der konkret geprüften Anpassung" fun issued =>
        .all [.check "Die Veröffentlichung der Anpassung liegt seit der Veröffentlichung der zugehörigen Grundfassung"
            (originalRelease.noLaterThan issued),
          .check s!"Die Anpassung wurde bis zum {dateText publishBy} veröffentlicht, zwei Jahre seit der ursprünglichen Veröffentlichung"
            (onOrBefore issued.day publishBy)]]
    | none => missing qualifiedPublishSource "Veröffentlichung der genau bezeichneten Anpassung"

def QualifiedTimeline.current (t : QualifiedTimeline) (v : VersionRef) (asOf : Moment) : Guard := .all [
  t.qualification.qualifies asOf, t.publicationAt v asOf,
  t.withPublicationDates asOf fun _ two four =>
    if v == t.qualification.mirror.version then
      .all [t.updateAt asOf,
        .check "Die Zweijahresgrenze der ursprünglichen Veröffentlichung ist noch offen" (before asOf.day two)]
    else .all [
      t.withCutoff asOf qualifiedUpdateSource fun surveyed dataLimit _ =>
        match t.adjustment with
        | some revised => revised.timelyReference t.qualification.mirror surveyed dataLimit asOf
        | none => missing qualifiedUpdateSource "Marktanpassung der konkret geprüften Fassung",
      .check "Die Vierjahresgrenze der ursprünglichen Veröffentlichung ist noch offen" (before asOf.day four)]]

structure QualifiedRenewal where
  previous : QualifiedTimeline
  successor : QualifiedTimeline
  newCreationForThisMirror : Evidence := .unknown
  deriving Repr

def QualifiedRenewal.timely (r : QualifiedRenewal) (asOf : Moment) : Guard := .all [
  r.previous.qualification.qualifies asOf, r.successor.qualification.qualifies asOf,
  .check "Die Datenerhebung gehört zu einer eigenen neu erstellten Mietspiegelausgabe"
    (r.previous.qualification.mirror.version != r.successor.qualification.mirror.version),
  fact newEditionSource "Der neue qualifizierte Mietspiegel tritt durch Neuerstellung an die Stelle des bezeichneten alten Mietspiegels"
    r.newCreationForThisMirror,
  r.previous.withCutoff asOf newEditionSource fun oldDate _ byDate =>
    r.successor.withCutoff asOf newEditionSource fun newDate _ _ =>
      .check s!"Der neue Erhebungsstichtag liegt nach dem alten Stichtag und bis zum {dateText byDate}"
        (before oldDate newDate && onOrBefore newDate byDate),
  r.previous.withPublicationDates asOf fun oldDate _ byDate =>
    r.successor.withPublicationDates asOf fun newDate _ _ =>
      .check s!"Die neue Ausgabe wurde nach der alten veröffentlicht. Die Vierjahresgrenze ist der {dateText byDate}"
        (!newDate.noLaterThan oldDate && onOrBefore newDate.day byDate)]

structure MirrorRentEntry where
  lease : LeaseRef
  version : VersionRef
  row : String
  belongsToThisDwellingAndRateComponent : Evidence := .unknown
  usedVersionApplicableToDwellingAtReview : Evidence := .unknown
  belongsToTheQualifiedPart : Evidence := .unknown
  comparableMonthlyCents : Datum Nat := .unknown
  presumptionOfComparableRateRebutted : Evidence := .unknown
  deriving Repr

def MirrorRentEntry.presumption (e : MirrorRentEntry) (t : QualifiedTimeline) (asOf : Moment) : Guard := .all [
  t.current e.version asOf,
  .check "Wohnung und konkrete Mietspiegelangabe sind individualisiert" (!e.lease.thing.isEmpty && !e.row.isEmpty),
  fact rentsPresumptionSource "Die konkret angegebene Mieteinordnung gehört zu dieser Wohnung und Mietkomponente"
    e.belongsToThisDwellingAndRateComponent,
  fact rentsPresumptionSource "Die verwendete Mietspiegelfassung erfasst die Wohnung im geprüften Zeitpunkt"
    e.usedVersionApplicableToDwellingAtReview,
  fact rentsPresumptionSource "Die Angabe gehört rechtlich zum qualifizierten Teil der Fassung"
    e.belongsToTheQualifiedPart,
  e.comparableMonthlyCents.checked "Bezifferter Mietspiegelwert dieser Wohnung" [rentsPresumptionSource] (fun _ => .top)]

def MirrorRentEntry.reliance (e : MirrorRentEntry) (t : QualifiedTimeline) (asOf : Moment) : Guard := .all [
  e.presumption t asOf,
  .deny (fact rentsPresumptionSource "Gegenbeweis gegen die Wiedergabe der ortsüblichen Vergleichsmiete gerade für diese Einordnung"
    e.presumptionOfComparableRateRebutted)]

structure MunicipalDatabaseAct where
  database : VersionRef
  municipality : Area
  when : Observation := .unknown
  municipalConductOrRecognition : Evidence := .unknown
  actionCoversThisDatabase : Evidence := .unknown
  deriving Repr

def MunicipalDatabaseAct.qualifies (a : MunicipalDatabaseAct) (v : VersionRef) (asOf : Moment) : Guard := .all [
  sameRecord (a.database == v) databaseActorsSource "Gemeindeakt betrifft genau diese Mietdatenbank",
  .check "Die im Rechtssinne konkret zuständige Gemeinde ist bezeichnet" (a.municipality.identified && a.municipality.identifiedPart.isNone),
  a.when.seen asOf "Die Gemeinde hat die Datenbank geführt oder anerkannt" [databaseActorsSource],
  fact databaseActorsSource "Die konkret bezeichnete Handlung ist der Gemeinde zuzurechnen" a.municipalConductOrRecognition,
  fact databaseActorsSource "Die konkret geprüfte Datenbank wird von diesem Führen oder Anerkennen erfasst" a.actionCoversThisDatabase]

structure RentDatabase where
  version : VersionRef
  rentsCollectedForLocalComparableRent : Evidence := .unknown
  maintainedContinuouslyThroughReview : Evidence := .unknown
  municipality : Option MunicipalDatabaseAct := none
  representatives : Option JointAct := none
  yieldsInquiriesForIndividualDwellings : Evidence := .unknown
  deriving Repr

def RentDatabase.continuousCollection (r : RentDatabase) : Guard := .all [
  .check "Mietensammlung und geprüfte Fassung sind identifiziert" r.version.identified,
  fact runningDatabaseSource "Die Sammlung von Mieten dient der Ermittlung der ortsüblichen Vergleichsmiete"
    r.rentsCollectedForLocalComparableRent,
  fact runningDatabaseSource "Die Sammlung von Mieten wird bis zum Bewertungszeitpunkt fortlaufend geführt"
    r.maintainedContinuouslyThroughReview]

def RentDatabase.authorship (r : RentDatabase) (asOf : Moment) : Guard := .any [
  (match r.municipality with
   | some city => city.qualifies r.version asOf
   | none => missing databaseActorsSource "Bezogene Führung oder Anerkennung durch die Gemeinde"),
  (match r.representatives with
   | some both => both.qualifies r.version asOf databaseActorsSource
   | none => missing databaseActorsSource "Bezogene Führung oder Anerkennung durch beide Interessenvertretungen")]

def RentDatabase.qualifies (r : RentDatabase) (asOf : Moment) : Guard := .all [
  r.continuousCollection, r.authorship asOf,
  fact extractSource "Aus der Sammlung werden für einzelne Wohnungen vergleichsmietbezogene Auskünfte erteilt"
    r.yieldsInquiriesForIndividualDwellings]

structure DatabaseExtract where
  database : VersionRef
  lease : LeaseRef
  id : String
  supplied : Observation := .unknown
  informationForExactlyThisDwelling : Evidence := .unknown
  allowsInferenceOnLocalComparableRent : Evidence := .unknown
  deriving Repr

def DatabaseExtract.qualifies (e : DatabaseExtract) (r : RentDatabase) (expected : LeaseRef) (asOf : Moment) : Guard := .all [
  r.qualifies asOf,
  sameRecord (e.database == r.version && e.lease == expected) extractSource "Die Auskunft gehört zur geprüften Datenbank und Wohnung",
  .check "Konkrete Auskunft und Wohnung sind bezeichnet" (!e.id.isEmpty && !expected.thing.isEmpty),
  e.supplied.seen asOf "Die konkret bezeichnete Mietdatenbankauskunft wurde erteilt" [extractSource],
  fact extractSource "Diese Auskunft enthält Angaben für die konkret bezeichnete Einzelwohnung" e.informationForExactlyThisDwelling,
  fact extractSource "Die Auskunft lässt für diese Wohnung einen Schluss auf die ortsübliche Vergleichsmiete zu"
    e.allowsInferenceOnLocalComparableRent]

def RentMirror.findings (m : RentMirror) (asOf : Moment) (p : Publication) : List (Branch String) :=
  let subject := m.version.subject
  let valid := m.qualifies asOf
  [issue "558c-overview-is-a-rent-mirror" [mirrorSource] subject
    "Die geprüfte Übersicht über die ortsübliche Vergleichsmiete ist ein Mietspiegel." valid asOf.tick?,
   issue "558c-mirror-has-admissible-territorial-coverage" [territorySource] subject
    "Der Mietspiegel erfasst die konkret bezeichneten Gemeinden oder Gemeindeteile." (.all [valid,m.coverage]) asOf.tick?,
   issue "558c-mirror-must-be-published" [publishSource] subject
    "Für diese Fassung besteht die gesetzliche Veröffentlichungspflicht." valid asOf.tick?,
   issue "558c-mirror-was-published" [publishSource] subject
    "Der konkret bezeichnete Mietspiegel wurde veröffentlicht." (.all [valid,p.qualifies m.version asOf publishSource])
    (p.published.when?.bind Moment.tick?)]

def MirrorChange.findings (a : MirrorChange) (m : RentMirror) (p : Publication) (asOf : Moment) : List (Branch String) :=
  [issue "558c-mirror-amendment-must-be-published" [publishSource] a.version.subject
    "Die bezeichnete Änderung eines Mietspiegels ist zu veröffentlichen."
    (.all [m.qualifies asOf,a.bound m asOf publishSource]) (a.adopted.when?.bind Moment.tick?),
   issue "558c-mirror-amendment-was-published" [publishSource] a.version.subject
    "Die Veröffentlichung erfasst die geprüfte Änderung dieses Mietspiegels."
    (a.published m p asOf) (p.published.when?.bind Moment.tick?)]

def OrdinaryRevision.finding (r : OrdinaryRevision) (asOf : Moment) : Branch String :=
  issue "558c-two-year-adaptation-profile" [simpleUpdateSource] r.mirror.version.subject
    "Die Fassung wahrt im bezeichneten Zweijahreszeitraum den gesetzlichen Anpassungsrhythmus."
    (r.timely asOf) asOf.tick?

def MunicipalDuty.findings (r : MunicipalDuty) : List (Branch String) :=
  let subject := r.wholeMunicipality.label ++ " · " ++ r.responsibleAuthority
  [issue "558c-competent-authority-should-create-mirror" [needSource] subject
    "Die nach Landesrecht zuständige Behörde soll einen Mietspiegel erstellen. Bedürfnis und vertretbarer Aufwand sind belegt."
    r.shouldPrepare,
   issue "558c-creation-required-in-municipality-over-fifty-thousand" [populationSource] subject
    "Für die Gemeinde mit mehr als 50.000 Einwohnern besteht die Pflicht zur Erstellung eines Mietspiegels." r.mustPrepare]

def FederalMirrorRegulation.finding (r : FederalMirrorRegulation) (asOf : Moment) : Branch String :=
  issue "558c-federal-enabling-conditions-for-mirror-regulation" [regulationSource] r.regulation.subject
    "Die bezeichnete Mietspiegelverordnung beruht auf dem Erlass durch die Bundesregierung, der Zustimmung des Bundesrates und der geprüften Ermächtigung."
    (r.authorised asOf) (r.issued.when?.bind Moment.tick?)

def QualifiedMirror.findings (q : QualifiedMirror) (asOf : Moment) : List (Branch String) :=
  let subject := q.mirror.version.subject
  [issue "558d-mirror-is-qualified" [scientificSource] subject
    "Die geprüfte Fassung erfüllt die Anforderungen an die Anerkennung und wissenschaftliche Erstellung eines qualifizierten Mietspiegels."
    (q.qualifies asOf) asOf.tick?,
   issue "558d-regulation-triggers-presumption-of-scientific-method" [statutoryPresumptionSource] subject
    "Die erfüllten Verordnungsanforderungen lösen die gesetzliche Vermutung der wissenschaftlichen Erstellung aus."
    (q.regulatoryPresumption asOf) asOf.tick?,
   issue "558d-both-recognitions-trigger-presumption-of-scientific-method" [jointPresumptionSource] subject
    "Die zuständige Behörde und die Interessenvertretungen beider Seiten haben die Fassung als qualifiziert anerkannt. Die gesetzliche Vermutung der wissenschaftlichen Erstellung greift ihrem Tatbestand nach."
    (q.jointPresumption asOf) asOf.tick?]

def QualifiedTimeline.findings (t : QualifiedTimeline) (v : VersionRef) (asOf : Moment) : List (Branch String) :=
  let scope := t.qualification.qualifies asOf
  [issue "558d-qualified-two-year-adaptation-checked" [qualifiedUpdateSource] v.subject
    "Die Anforderungen an den Zweijahreszeitraum für die Datengrundlage der Anpassung sind eingehalten."
    (.all [scope,t.updateAt asOf]) asOf.tick?,
   issue "558d-qualified-four-year-renewal-required" [newEditionSource] t.qualification.mirror.version.subject
    "Seit dem ursprünglichen Erhebungsstichtag sind vier Jahre verstrichen. Für die Neuerstellung ist eine eigene Datenerhebung erforderlich."
    (.all [scope,t.newEditionRequired asOf]) asOf.tick?,
   issue "558d-actual-data-survey-reference-date" [surveySource] t.qualification.mirror.version.subject
    "Der maßgebliche Stichtag der ursprünglichen Datenerhebung steuert die Grenzen der Anpassung und Neuerstellung."
    (.all [scope,t.withCutoff asOf surveySource (fun _ _ _ => .top)]) asOf.tick?,
   issue "558d-publication-uses-its-own-calendar" [qualifiedPublishSource] v.subject
    "Die Veröffentlichung der bezeichneten Fassung erfüllt die anhand der ursprünglichen Veröffentlichung geprüften zeitlichen Voraussetzungen."
    (.all [scope,t.publicationAt v asOf]) asOf.tick?] ++
  match t.adjustment with
  | some revised => [issue "558d-qualified-adaptation-uses-sample-or-index" [methodSource] revised.change.version.subject
      "Die konkrete Marktanpassung stützt sich auf eine geeignete Stichprobe oder den bezeichneten amtlichen Preisindex."
      (.all [scope,revised.change.qualifies t.qualification.mirror asOf methodSource,revised.method.qualifies])
      (revised.change.adopted.when?.bind Moment.tick?)]
  | none => []

def QualifiedRenewal.finding (r : QualifiedRenewal) (asOf : Moment) : Branch String :=
  issue "558d-renewal-survey-and-publication-within-four-years" [newEditionSource,surveySource,qualifiedPublishSource]
    r.successor.qualification.mirror.version.subject
    "Die Datenerhebung und Veröffentlichung der neu erstellten Fassung wahren ihre jeweiligen Vierjahresgrenzen."
    (r.timely asOf) (r.successor.originalPublication.published.when?.bind Moment.tick?)

def MirrorRentEntry.findings (e : MirrorRentEntry) (t : QualifiedTimeline) (asOf : Moment) : List (Branch String) :=
  let subject := e.lease.subject ++ " · " ++ e.version.subject ++ " · " ++ e.row
  [issue "558d-presumption-of-comparability-triggered" [rentsPresumptionSource] subject
    "Für die konkret ausgewiesene Miete sind die Voraussetzungen der gesetzlichen Vermutung der Ortsüblichkeit erfüllt."
    (e.presumption t asOf) asOf.tick?,
   issue "558d-rely-on-unrebutted-presumption-of-comparability" [rentsPresumptionSource] subject
    (match e.comparableMonthlyCents.value? with
     | some cents => s!"Im geprüften Fall trägt die unwiderlegte Vermutung den ausgewiesenen Betrag von {cents} Cent monatlich."
     | none => "Die unwiderlegte Vermutung ist auf die konkret ausgewiesene ortsübliche Vergleichsmiete bezogen.")
    (e.reliance t asOf) asOf.tick?]

def RentDatabase.findings (r : RentDatabase) (asOf : Moment) : List (Branch String) :=
  let subject := r.version.subject
  [issue "558e-continuous-collection-for-comparable-rent" [runningDatabaseSource] subject
    "Die bezeichnete Sammlung von Mieten wird fortlaufend zur Ermittlung der ortsüblichen Vergleichsmiete geführt."
    r.continuousCollection asOf.tick?,
   issue "558e-municipal-or-joint-operation-or-recognition" [databaseActorsSource] subject
    "Für diese Datenbank ist die Führung oder Anerkennung durch die Gemeinde oder beide Interessenvertretungen gemeinsam belegt."
    (r.authorship asOf) asOf.tick?,
   issue "558e-individual-inquiries-from-a-statutory-rent-database" [runningDatabaseSource,databaseActorsSource,extractSource] subject
    "Die bezeichnete Datenbank stellt wohnungsbezogene Auskünfte für die Ermittlung der ortsüblichen Vergleichsmiete bereit."
    (r.qualifies asOf) asOf.tick?]

def DatabaseExtract.finding (e : DatabaseExtract) (r : RentDatabase) (expected : LeaseRef) (asOf : Moment) : Branch String :=
  issue "558e-concrete-extract-allows-apartment-specific-inference" [extractSource] (expected.subject ++ " · " ++ e.id)
    "Die konkrete erteilte Auskunft lässt für die bezeichnete Wohnung einen Schluss auf die ortsübliche Vergleichsmiete zu."
    (e.qualifies r expected asOf) (e.supplied.when?.bind Moment.tick?)

namespace Examples

open Std.Time

set_option maxHeartbeats 9000000
set_option maxRecDepth 12000

private def date (year : Year.Offset) (month : Month.Ordinal) (day : Day.Ordinal) : Date :=
  PlainDate.ofYearMonthDayClip year month day
private def time (year : Year.Offset) (month : Month.Ordinal) (day : Day.Ordinal) : Moment := ⟨date year month day,0⟩
private def city : Area := ⟨.sachsen,"Fiktivstadt an der Elster",none⟩
private def borough : Area := {city with identifiedPart := some "Stadtteil Hafen"}
private def neighbour : Area := ⟨.sachsen,"Fiktivstadt Waldheim",none⟩
private def key : LeaseRef := ⟨"Mietakte A42","Wohnung Nordufer 18, 2. OG","Sora","Dani"⟩
private def initial : VersionRef := ⟨"Fiktiver Mietspiegel Elster","Grundfassung 2023"⟩
private def revised : VersionRef := {initial with edition := "Stichprobenfortschreibung 2025"}
private def fresh : VersionRef := {initial with edition := "Neuerstellung 2027"}
private def originalRelease := time 2023 6 1
private def revisedRelease := time 2025 6 1
private def afterUpdate := time 2025 7 5
private def afterReplacement := time 2027 6 5
private def authority (v : VersionRef) (t : Moment) : AuthorityAct :=
  ⟨v,"Fiktive zuständige Landesbehörde",.occurred t,.yes,.yes⟩
private def jointly (v : VersionRef) (t : Moment) : JointAct :=
  ⟨v,"Fiktiver Vermieterverband","Fiktiver Mieterbund",.occurred t,.yes,.yes⟩
private def mirror : RentMirror := ⟨initial,[borough,neighbour],.yes,.yes,⟨some (authority initial originalRelease),none⟩⟩
private def publication (v : VersionRef) (t : Moment) : Publication := ⟨v,.occurred t,.yes⟩
private def whatChanged : MirrorChange := ⟨initial,revised,.occurred (time 2025 4 1),.yes,.yes⟩
private def ordinary : OrdinaryRevision := ⟨mirror,.found (date 2023 6 1),.yes,some whatChanged,.no⟩
private def smallCity : MunicipalDuty := ⟨city,"Fiktive Landesbehörde",.yes,.yes,.yes,.yes,.found 50000,.yes⟩
private def bigCity : MunicipalDuty := {smallCity with needForAMirror := .no, reasonableExpense := .no, population := .found 50001}
private def msv : FederalMirrorRegulation := ⟨⟨"Mietspiegelverordnung","BGBl. I 2021 S. 4779"⟩,
  [.content,.creation,.adaptation,.documentation,.publication],.occurred (time 2021 10 28),.found (date 2022 7 1),.yes,.yes,.yes,.yes⟩
private def qualified : QualifiedMirror := ⟨mirror,⟨some (authority initial originalRelease),none⟩,.unknown,some ⟨initial,msv,.yes⟩,.no⟩
private def jointQualification : QualifiedMirror := {qualified with
  regulationCompliance := none
  recognitionAsQualified := ⟨some (authority initial originalRelease),some (jointly initial originalRelease)⟩}
private def qualifiedChange : QualifiedAdjustment := ⟨whatChanged,.sample .yes,.found (date 2025 1 1),.yes,publication revised revisedRelease⟩
private def timeline : QualifiedTimeline := ⟨qualified,.found (date 2023 1 1),.yes,.yes,
  publication initial originalRelease,some qualifiedChange,.no⟩
private def otherTimeline (newSurvey : Date) (newPublication : Moment) : QualifiedTimeline := {
  qualification := {qualified with
    mirror := {mirror with version := fresh, creationOrRecognition := ⟨some (authority fresh newPublication),none⟩}
    scientificMethodDirectlyEstablished := .yes
    recognitionAsQualified := ⟨some (authority fresh newPublication),none⟩
    regulationCompliance := none}
  surveyed := .found newSurvey
  actualSurveyCutoffForThisEdition := .yes
  calendarProfileApplies := .yes
  originalPublication := publication fresh newPublication}
private def renewal : QualifiedRenewal := ⟨timeline,otherTimeline (date 2027 1 1) (time 2027 6 1),.yes⟩
private def entry : MirrorRentEntry := ⟨key,revised,"Zeile Hafen, 2. OG",.yes,.yes,.yes,.found 87500,.no⟩
private def noChange : QualifiedTimeline := {timeline with adjustment := none, qualifiedAdjustmentIsAbsent := .yes}
private def badData : QualifiedTimeline := {timeline with
  adjustment := some {qualifiedChange with referenceDate := .found (date 2025 1 2)}}
private def latePublication : QualifiedTimeline := {timeline with
  adjustment := some {qualifiedChange with publication := publication revised (time 2025 6 2)}}
private def outOfOrderPublication : QualifiedTimeline := {timeline with
  adjustment := some {qualifiedChange with
    change := {whatChanged with adopted := .occurred (time 2023 4 1)}
    referenceDate := .found (date 2023 3 1)
    publication := publication revised (time 2023 5 1)}}
private def databaseKey : VersionRef := ⟨"Fiktive Mietdatenbank Elster","Stand Juli 2025"⟩
private def db : RentDatabase := ⟨databaseKey,.yes,.yes,some ⟨databaseKey,city,.occurred (time 2025 5 1),.yes,.yes⟩,none,.yes⟩
private def dbExtract : DatabaseExtract := ⟨databaseKey,key,"Beauskunftung E28",.occurred (time 2025 7 2),.yes,.yes⟩
private def openResult (g : Guard) : Bool := !g.established && !g.established false

theorem mirror_actors_and_geography_require_the_designated_version :
    let cooperative := {mirror with creationOrRecognition := ⟨none,some (jointly initial originalRelease)⟩}
    let withoutTenants := {cooperative with creationOrRecognition := ⟨none,some {jointly initial originalRelease with tenants := ""}⟩}
    let foreign := {mirror with creationOrRecognition := ⟨some (authority revised originalRelease),none⟩}
    let repeated := {mirror with territories := [borough,borough]}
    (mirror.qualifies afterUpdate).established ∧ (cooperative.qualifies afterUpdate).established ∧
    openResult (withoutTenants.qualifies afterUpdate) ∧ openResult (foreign.qualifies afterUpdate) ∧
    (repeated.coverage).established false := by decide

theorem ordinary_update_publication_and_municipal_duties_are_distinct :
    let skipped := {ordinary with alteration := none,noQualifyingChangeByReviewDate := .yes}
    let wrongPublication := publication initial revisedRelease
    (ordinary.timely afterUpdate).established ∧ (skipped.timely afterUpdate).established false ∧
    (whatChanged.published mirror (publication revised revisedRelease) afterUpdate).established ∧
    openResult (whatChanged.published mirror wrongPublication afterUpdate) ∧
    smallCity.shouldPrepare.established ∧ smallCity.mustPrepare.established false ∧
    bigCity.shouldPrepare.established false ∧ bigCity.mustPrepare.established := by decide

theorem regulation_and_unanimous_recognition_are_distinct_rebuttable_grounds :
    let withoutConsent := {qualified with regulationCompliance := some ⟨initial,{msv with bundesratConsented := .no},.yes⟩}
    let disproved := {jointQualification with scientificPresumptionRebutted := .yes}
    let uncertain := {qualified with scientificPresumptionRebutted := .unknown}
    let beforeForce := time 2022 6 30
    (msv.authorised beforeForce).established ∧ (msv.inForce beforeForce).established false ∧
    (qualified.regulatoryPresumption afterUpdate).established ∧ openResult (qualified.jointPresumption afterUpdate) ∧
    (withoutConsent.regulatoryPresumption afterUpdate).established false ∧
    (jointQualification.jointPresumption afterUpdate).established ∧
    (jointQualification.qualifies afterUpdate).established ∧
    (disproved.jointPresumption afterUpdate).established ∧ (disproved.qualifies afterUpdate).established false ∧
    openResult (uncertain.qualifies afterUpdate) := by decide

theorem the_survey_and_publication_dates_for_adaptation_have_separate_deadlines :
    let index : QualifiedAdjustment := {qualifiedChange with
      method := .federalIndex "VPI Deutschland, einschlägige Destatis-Reihe" .yes}
    let unprovenMethod := {timeline with adjustment := some {index with method := .federalIndex "Fremde Reihe" .no}}
    let beforePublishing := time 2025 5 31
    (timeline.updateAt afterUpdate).established ∧ (timeline.publicationAt revised afterUpdate).established ∧
    ({timeline with adjustment := some index}.current revised afterUpdate).established ∧
    (badData.updateAt afterUpdate).established false ∧ (badData.publicationAt revised afterUpdate).established ∧
    (latePublication.updateAt afterUpdate).established ∧ (latePublication.publicationAt revised afterUpdate).established false ∧
    (unprovenMethod.current revised afterUpdate).established false ∧
    (timeline.current initial beforePublishing).established ∧ (timeline.current revised beforePublishing).established false ∧
    (timeline.current initial afterUpdate).established false ∧ (noChange.updateAt afterUpdate).established false := by decide

theorem the_original_edition_needs_timely_data_once_the_survey_period_ends :
    let historical := time 2024 12 31
    let dataPeriodEnded := time 2025 3 1
    let unknownChange := {noChange with qualifiedAdjustmentIsAbsent := .unknown}
    let originalEntry := {entry with version := initial}
    (originalEntry.presumption timeline historical).established ∧
    (originalEntry.presumption noChange historical).established ∧
    openResult (originalEntry.presumption timeline dataPeriodEnded) ∧
    openResult (originalEntry.presumption unknownChange dataPeriodEnded) ∧
    (originalEntry.presumption noChange dataPeriodEnded).established false := by decide

theorem adjusted_publication_must_follow_the_publication_of_its_own_original :
    (outOfOrderPublication.updateAt afterUpdate).established ∧
    (outOfOrderPublication.publicationAt revised afterUpdate).established false ∧
    (entry.presumption outOfOrderPublication afterUpdate).established false := by decide

theorem a_new_edition_respects_both_four_year_deadlines :
    let tooLateData := {renewal with successor := otherTimeline (date 2027 1 2) (time 2027 6 1)}
    let tooLateRelease := {renewal with successor := otherTimeline (date 2027 1 1) (time 2027 6 2)}
    (renewal.timely afterReplacement).established ∧ (tooLateData.timely afterReplacement).established false ∧
    (tooLateRelease.timely afterReplacement).established false ∧ (timeline.newEditionRequired afterReplacement).established ∧
    (timeline.current revised afterReplacement).established false ∧ (renewal.successor.current fresh afterReplacement).established := by decide

theorem statutory_rent_presumption_binds_the_actual_entry_and_can_be_rebutted :
    let opposed := {entry with presumptionOfComparableRateRebutted := .yes}
    let differentEntry := {entry with belongsToThisDwellingAndRateComponent := .no}
    let supplementary := {entry with belongsToTheQualifiedPart := .no}
    (entry.presumption timeline afterUpdate).established ∧ (entry.reliance timeline afterUpdate).established ∧
    (opposed.presumption timeline afterUpdate).established ∧ (opposed.reliance timeline afterUpdate).established false ∧
    (differentEntry.presumption timeline afterUpdate).established false ∧
    (supplementary.presumption timeline afterUpdate).established false ∧
    (entry.presumption latePublication afterUpdate).established false := by decide

theorem database_is_continuous_recognised_and_gives_apartment_specific_information :
    let jointOnly := {db with municipality := none,representatives := some (jointly databaseKey afterUpdate)}
    let singleSnapshot := {db with maintainedContinuouslyThroughReview := .no}
    let noInference := {dbExtract with allowsInferenceOnLocalComparableRent := .no}
    (db.qualifies afterUpdate).established ∧ (jointOnly.qualifies afterUpdate).established ∧
    (singleSnapshot.qualifies afterUpdate).established false ∧
    (dbExtract.qualifies db key afterUpdate).established ∧
    (noInference.qualifies db key afterUpdate).established false ∧
    openResult (dbExtract.qualifies db {key with thing := "Andere Wohnung am Kai"} afterUpdate) := by decide

private def demo (id description : String) (asOf : Moment) (findings : List (Branch String)) : PackageCase :=
  ⟨"RM-" ++ id,description,findings,asOf.tick?,[],[]⟩

def cases : List PackageCase := [
  demo "558C-BEHOERDE-UND-GEBIET" "Eine zuständige Behörde erstellt die Übersicht für einen Gemeindeteil und eine weitere Gemeinde."
    afterUpdate (mirror.findings afterUpdate (publication initial originalRelease)),
  demo "558C-VERBANDSHANDLUNG-GEMEINSAM" "Mieter- und Vermietervertreter erkennen die geprüfte Ausgabe gemeinsam an."
    afterUpdate ({mirror with creationOrRecognition := ⟨none,some (jointly initial originalRelease)⟩}.findings afterUpdate
      (publication initial originalRelease)),
  demo "558C-VEROEFFENTLICHTE-AENDERUNG" "Der gewöhnliche Mietspiegel wurde im Zweijahreszeitraum angepasst. Die Änderung ist veröffentlicht."
    afterUpdate ([ordinary.finding afterUpdate] ++ whatChanged.findings mirror (publication revised revisedRelease) afterUpdate),
  demo "558C-ANPASSUNG-FEHLT" "Die zuständige Stelle hat nach dem geprüften Zweijahreszeitraum keine rechtzeitige Marktanpassung festgestellt."
    afterUpdate [({ordinary with alteration := none,noQualifyingChangeByReviewDate := .yes}).finding afterUpdate],
  demo "558C-GEMEINDE-50000" "Eine Gemeinde hat genau 50.000 Einwohner. Bedürfnis und vertretbarer Aufwand sind belegt."
    afterUpdate smallCity.findings,
  demo "558C-GEMEINDE-50001" "Eine Gemeinde hat 50.001 Einwohner. Ein gesondertes Bedürfnis oder vertretbarer Aufwand sind ausdrücklich verneint."
    afterUpdate bigCity.findings,
  demo "558C-MIETSPIEGELVERORDNUNG" "Eingangs- und Schlussformel der Mietspiegelverordnung belegen Bundesregierung, gesetzliche Grundlage und Zustimmung des Bundesrates."
    afterUpdate [msv.finding afterUpdate],
  demo "558D-VERORDNUNGSVERMUTUNG" "Eine fiktive Mietspiegelfassung erfüllt nach dem beigebrachten Befund die einschlägigen Anforderungen der Mietspiegelverordnung."
    afterUpdate (qualified.findings afterUpdate),
  demo "558D-GEMEINSAME-ANERKENNUNG" "Die nach Landesrecht zuständige Behörde und beide Interessenvertretungen erkennen die Fassung als qualifiziert an."
    afterUpdate (jointQualification.findings afterUpdate),
  demo "558D-GEGENBEWEIS-WISSENSCHAFT" "Die maßgeblichen Anerkennungen liegen vor. Der Gegenbeweis gegen die wissenschaftliche Erstellung ist geführt."
    afterUpdate ({jointQualification with scientificPresumptionRebutted := .yes}.findings afterUpdate),
  demo "558D-ZWEI-DATUMSGRENZEN" "Der Stichtag der Stichprobe liegt am Ende des Datenzeitraums. Die Veröffentlichung erfolgt genau zwei Jahre nach der Ausgangsveröffentlichung."
    afterUpdate (timeline.findings revised afterUpdate ++ entry.findings timeline afterUpdate),
  demo "558D-DATENSTICHTAG-ZU-SPAET" "Die Anpassung erscheint rechtzeitig. Der Stichtag ihrer Stichprobe liegt einen Tag nach der datenerhebungsbezogenen Zweijahresgrenze."
    afterUpdate (badData.findings revised afterUpdate ++ entry.findings badData afterUpdate),
  demo "558D-PUBLIKATION-ZU-SPAET" "Der Stichprobenstichtag ist rechtzeitig. Die Veröffentlichung liegt einen Tag nach ihrer Zweijahresgrenze."
    afterUpdate (latePublication.findings revised afterUpdate ++ entry.findings latePublication afterUpdate),
  demo "558D-PUBLIKATION-VOR-GRUNDFASSUNG" "Die angebliche Fortschreibung erschien vor Veröffentlichung des zugehörigen Grundmietspiegels."
    afterUpdate (outOfOrderPublication.findings revised afterUpdate ++ entry.findings outOfOrderPublication afterUpdate),
  demo "558D-GRUNDFASSUNG-DATENFRIST-VERSAEUMT" "Die Datenfrist ist abgelaufen, die Publikationsfrist läuft. Der Befund zur fehlenden rechtzeitigen Datengrundlage ist vollständig."
    (time 2025 3 1) (noChange.findings initial (time 2025 3 1) ++
      {entry with version := initial}.findings noChange (time 2025 3 1)),
  demo "558D-NEUERSTELLUNG" "Ein neuer qualifizierter Mietspiegel ist erhoben und veröffentlicht. Beide Vierjahresgrenzen sind eingehalten."
    afterReplacement (timeline.findings revised afterReplacement ++ [renewal.finding afterReplacement]),
  demo "558D-GEGENBEWEIS-MIETHOEHE" "Die betreffende Einordnung entstammt einem regelgerecht aktualisierten qualifizierten Mietspiegel. Gegen die vermutete Miethöhe ist der Gegenbeweis geführt."
    afterUpdate ({entry with presumptionOfComparableRateRebutted := .yes}.findings timeline afterUpdate),
  demo "558D-NUR-ERGAENZENDE-ANGABE" "Ein zusätzlicher Wert aus Sekundärdaten steht in derselben Veröffentlichung. Er ist rechtlich als ergänzende, einfache Angabe eingeordnet."
    afterUpdate ({entry with belongsToTheQualifiedPart := .no}.findings timeline afterUpdate),
  demo "558E-DATENBANKAUSKUNFT" "Eine Gemeinde führt eine laufende Mietensammlung mit rechtlich zugeordneten Auskünften für einzelne Wohnungen."
    afterUpdate (db.findings afterUpdate ++ [dbExtract.finding db key afterUpdate]),
  demo "558E-EINMALIGE-ERHEBUNG" "Für die Einzelauskunft liegt eine einmalige Preiserhebung vor. Eine fortlaufend geführte Mietensammlung ist ausdrücklich ausgeschlossen."
    afterUpdate ({db with maintainedContinuouslyThroughReview := .no}.findings afterUpdate ++
      [dbExtract.finding {db with maintainedContinuouslyThroughReview := .no} key afterUpdate]),
  demo "558E-AUSKUNFT-FREMDER-WOHNUNG" "Die Gemeinde führt die anerkannte Mietdatenbank. Der vorgelegte Auszug ist für eine andere Einzelwohnung ausgestellt."
    afterUpdate [dbExtract.finding db {key with thing := "Wohnung am Waldweg"} afterUpdate]]

end Examples

def package : Package := ⟨"rent-mirrors-and-databases", "Mietspiegel, qualifizierter Mietspiegel und Mietdatenbank §§ 558c–558e BGB", Examples.cases⟩

end GermanLegalLean.BGB.RentMirrorsAndDatabases
