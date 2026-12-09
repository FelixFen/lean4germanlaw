import GermanLegalLean.Statutes.BGB.PachtContracts

namespace GermanLegalLean.BGB.LandPachtDescription

open AvoidanceGrounds (Moment Observation)
open PachtContracts (PachtRef Review LandReview PachtEnding branch fact gap relate sameMoment)
open Std.Internal (Rat mkRat)

abbrev initialSource := "bgb.585b.1.1.initial-joint-description-of-scope-and-condition"
abbrev finalSource := "bgb.585b.1.2.joint-description-at-end"
abbrev dateSource := "bgb.585b.1.3.record-day-of-preparation"
abbrev signatureSource := "bgb.585b.1.3.both-parties-sign"
abbrev expertSource := "bgb.585b.2.1.expert-on-refusal-or-factual-disagreement-within-period"
abbrev appointmentSource := "bgb.585b.2.1.appointment-by-agricultural-court-on-application"
abbrev costSource := "bgb.585b.2.2.each-party-bears-half-of-expert-cost"
abbrev presumptionSource := "bgb.585b.3.1.inter-party-presumption-of-correctness"

inductive Phase where
  | start (ref : PachtRef) (handover : Observation) (legalHandoverOfThisHolding : Evidence)
  | finish (ending : PachtEnding)
  deriving Repr

def Phase.source : Phase → String
  | .start .. => initialSource
  | .finish _ => finalSource

def Phase.event : Phase → Observation
  | .start _ t _ => t
  | .finish e => e.ended

def Phase.months : Phase → Nat
  | .start .. => 9
  | .finish _ => 3

def Phase.inScope (p : Phase) (land : LandReview) (r : Review) (source : String) : Guard :=
  .all [land.land r,
    match p with
    | .start ref time legallyThis =>
      if ref != r.ref then gap source "Überlassung der konkret bezeichneten Landpachtsache"
      else .all [time.seen r.asOf "Tatsächliche Überlassung dieser Pachtsache" [source],
        relate r.conclusion time Moment.noLaterThan source "Überlassung liegt seit Abschluss dieses Vertrags",
        fact source "Überlassungsereignis betrifft genau die Sache der bezeichneten Landpacht" legallyThis]
    | .finish ending => ending.proven r source]

structure DescriptionFile where
  ref : PachtRef
  descriptionId : String
  snapshot : Observation
  prepared : Observation
  statesExtentAndConditionOfThisHolding : Evidence := .unknown
  preparedJointly : Evidence := .unknown
  statesItsOwnPreparationDate : Evidence := .unknown
  landlordSigned : Evidence := .unknown
  tenantSigned : Evidence := .unknown
  phaseRelationshipEstablished : Evidence := .unknown
  subsequentlyConfirmedAt : Observation := .unknown
  deriving Repr

def DescriptionFile.phaseLinked (d : DescriptionFile) (p : Phase) (r : Review) (source : String) : Guard :=
  let reviewed := fact source "Konkrete Beschreibung beruht auf dem rechtlich maßgeblichen tatsächlichen Zustand" d.phaseRelationshipEstablished
  match d.prepared.when?,p.event.when? with
  | some preparation,some phase =>
    if !phase.noLaterThan preparation then
      .all [reviewed,
        d.subsequentlyConfirmedAt.seen r.asOf "Die ältere Beschreibung ist für den tatsächlichen Stichtagszustand rechtlich bestätigt" [source],
        relate p.event d.subsequentlyConfirmedAt Moment.noLaterThan source "Die Bestätigung liegt seit dem tatsächlichen Stichtag vor"]
    else if preparation.day == phase.day && d.phaseRelationshipEstablished == .unknown then .top
    else reviewed
  | _,_ => gap source "Anfertigung und maßgeblicher Stichtag sind zeitlich verknüpft"

def DescriptionFile.identified (d : DescriptionFile) (p : Phase) (land : LandReview) (r : Review)
    (source : String) : Guard :=
  if d.ref != r.ref then gap source "Beschreibung gehört zu genau dieser Landpachtsache"
  else
    let snapshot := match d.snapshot,p.event with
      | .occurred a,.occurred t =>
        if sameMoment a t then .top else gap source "Die Beschreibung bezieht sich auf den tatsächlichen Überlassungs- oder Beendigungszustand"
      | .disputed,_ | _,.disputed => fact source "Bezugszeitpunkt der Beschreibung ist streitig" .disputed
      | _,_ => gap source "Bezugszeitpunkt der Beschreibung ist belegt"
    .all [p.inScope land r source,snapshot,
      .check "Die konkrete Beschreibung ist bezeichnet" !d.descriptionId.isEmpty,
      d.prepared.seen r.asOf "Die Beschreibung ist tatsächlich angefertigt" [source],
      d.phaseLinked p r source,
      fact source "Umfang und tatsächlicher Zustand dieser Pachtsache sind beschrieben" d.statesExtentAndConditionOfThisHolding]

def DescriptionFile.dateRecorded (d : DescriptionFile) (p : Phase) (land : LandReview) (r : Review) : Guard :=
  .all [d.identified p land r dateSource,
    fact dateSource "Die Beschreibung enthält ihren konkret geprüften Tag der Anfertigung" d.statesItsOwnPreparationDate]

def DescriptionFile.signed (d : DescriptionFile) (p : Phase) (land : LandReview) (r : Review) : Guard :=
  .all [d.identified p land r signatureSource,
    fact signatureSource "Diese Beschreibung ist vom Verpächter unterschrieben" d.landlordSigned,
    fact signatureSource "Diese Beschreibung ist vom Pächter unterschrieben" d.tenantSigned]

inductive PreparationObstacle where
  | refusal (person : String) (refusedToCooperate : Evidence)
  | factualDisagreement (concreteFactualDispute : Evidence)
  | noneFound | unknown | disputed
  deriving Repr

def PreparationObstacle.applies (o : PreparationObstacle) (r : Review) : Guard :=
  match o with
  | .refusal person refused => .all [
    .check "Die Verweigerung betrifft einen der beiden Vertragsteile"
      (person == r.ref.landlord || person == r.ref.tenant),
    fact expertSource "Der bezeichnete Vertragsteil verweigert die Mitwirkung bei der Beschreibung" refused]
  | .factualDisagreement concernsFacts =>
    fact expertSource "Die konkret bezeichnete Meinungsverschiedenheit bei der Beschreibung betrifft Tatsachen" concernsFacts
  | .noneFound => .bottom
  | .unknown => gap expertSource "Mitwirkungsverweigerung oder tatsächliche Meinungsverschiedenheit bei der Beschreibung"
  | .disputed => fact expertSource "Mitwirkungsverweigerung oder Tatsachenstreit sind streitig" .disputed

structure ExpertRequest where
  ref : PachtRef
  id : String
  claimant : String
  made : Observation
  obstacle : PreparationObstacle
  requestAndPeriodAssessmentLegallyAssigned : Evidence := .unknown
  deriving Repr

def deadline (p : Phase) (startingDay : Deadlines.Date) : Option Deadlines.Date :=
  (Deadlines.evaluate .statute (.period startingDay .event (.months p.months) .other)).firstAfter?

def ExpertRequest.permitted (q : ExpertRequest) (p : Phase) (land : LandReview) (r : Review) : Guard :=
  if q.ref != r.ref then gap expertSource "Verlangen nach sachverständiger Beschreibung gehört zu dieser Pacht"
  else .all [
    p.inScope land r expertSource,q.obstacle.applies r,
    .check "Beantragende Partei und ihr konkretes Verlangen sind benannt"
      (!q.id.isEmpty && (q.claimant == r.ref.landlord || q.claimant == r.ref.tenant)),
    q.made.seen r.asOf "Verlangen nach sachverständiger Beschreibung liegt vor" [expertSource],
    fact expertSource "Das bezeichnete Verlangen und der maßgebliche Ablauf sind für diesen Sachverhalt rechtlich geprüft"
      q.requestAndPeriodAssessmentLegallyAssigned,
    relate p.event q.made Moment.noLaterThan expertSource "Das Verlangen liegt seit dem maßgeblichen Anlass",
    match p.event.when?,q.made.when? with
    | some atStart,some requested =>
      match deadline p atStart.day with
      | some boundary => .check s!"Das Verlangen erfolgt vor Ablauf der gesetzlichen Höchstzeit am {Deadlines.dateText boundary}"
          ((compare requested.day boundary).isLT)
      | none => gap expertSource "Ablauf der einschlägigen kalenderbezogenen Höchstzeit"
    | _,_ => gap expertSource "Kalendertage des maßgeblichen Beginns und des Verlangens"]

structure CourtPetition where
  ref : PachtRef
  request : String
  petitionId : String
  applicant : String
  court : String
  filed : Observation
  legallyCompetentAgriculturalCourt : Evidence := .unknown
  deriving Repr

def CourtPetition.permitsAppointment (a : CourtPetition) (q : ExpertRequest) (p : Phase)
    (land : LandReview) (r : Review) : Guard :=
  if a.ref != q.ref || a.request != q.id then gap appointmentSource "Gerichtsantrag hängt mit demselben Verlangen zusammen"
  else .all [q.permitted p land r,
    .check "Antrag, Antragsteller und Landwirtschaftsgericht sind bezeichnet"
      (!a.petitionId.isEmpty && a.applicant == q.claimant && !a.court.isEmpty),
    a.filed.seen r.asOf "Antrag beim zuständigen Landwirtschaftsgericht" [appointmentSource],
    relate q.made a.filed Moment.noLaterThan appointmentSource "Der Antrag liegt seit dem zugeordneten Verlangen",
    fact appointmentSource "Das bezeichnete Gericht ist für diesen Antrag als Landwirtschaftsgericht zuständig"
      a.legallyCompetentAgriculturalCourt]

structure AppointedExpert where
  petition : CourtPetition
  person : String
  appointed : Observation
  effectiveOrderForThisDescription : Evidence := .unknown
  deriving Repr

def AppointedExpert.proven (a : AppointedExpert) (q : ExpertRequest) (p : Phase) (land : LandReview) (r : Review) : Guard :=
  .all [a.petition.permitsAppointment q p land r,
    .check "Der für diese Beschreibung ernannte Sachverständige ist benannt" !a.person.isEmpty,
    a.appointed.seen r.asOf "Sachverständiger wurde für diese Beschreibung ernannt" [appointmentSource],
    relate a.petition.filed a.appointed Moment.noLaterThan appointmentSource "Ernennung erfolgte seit dem maßgeblichen Antrag",
    fact appointmentSource "Die gerichtliche Ernennung wirkt für den bezeichneten Beschreibungsumfang"
      a.effectiveOrderForThisDescription]

structure Costs where
  ref : PachtRef
  order : String
  charged : Observation
  euroCents : Nat
  causedByThisExpertDescription : Evidence := .unknown
  deriving Repr

def Costs.each (c : Costs) : Rat := mkRat (Int.ofNat c.euroCents) 2

def Costs.established (c : Costs) (a : AppointedExpert) (q : ExpertRequest) (p : Phase)
    (land : LandReview) (r : Review) : Guard :=
  if c.ref != q.ref || c.order != a.petition.petitionId then gap costSource "Kostennachweis zu genau dieser beauftragten Beschreibung"
  else .all [
    a.proven q p land r,c.charged.seen r.asOf "Konkret bezifferte Kosten sind entstanden" [costSource],
    relate a.appointed c.charged Moment.noLaterThan costSource "Ermittelte Kosten entstanden seit der Ernennung",
    fact costSource "Der bezifferte Aufwand ist als Kosten dieser sachverständigen Beschreibung rechtlich zugeordnet"
      c.causedByThisExpertDescription]

inductive RecordKind where
  | joint
  | expert (request : ExpertRequest) (appointed : AppointedExpert) (actuallyPreparedByThisExpert : Evidence)
  deriving Repr

structure PresumptionReview where
  description : DescriptionFile
  basis : RecordKind
  fromParty : String
  againstParty : String
  deriving Repr

def PresumptionReview.applies (f : PresumptionReview) (p : Phase) (land : LandReview) (r : Review) : Guard := .all [
  f.description.identified p land r presumptionSource,
  .check "Die Vermutung wird im Verhältnis der beiden konkreten Vertragsparteien geprüft"
    ((f.fromParty == r.ref.landlord && f.againstParty == r.ref.tenant) ||
      (f.fromParty == r.ref.tenant && f.againstParty == r.ref.landlord)),
  match f.basis with
  | .joint => .all [f.description.signed p land r,
    fact presumptionSource "Diese Beschreibung wurde von den beiden Parteien gemeinsam angefertigt" f.description.preparedJointly]
  | .expert q appointed actual => .all [appointed.proven q p land r,
    relate appointed.appointed f.description.prepared Moment.noLaterThan presumptionSource "Sachverständige Beschreibung liegt seit der Ernennung vor",
    fact presumptionSource "Die konkret geeignete Beschreibung stammt von dem dafür ernannten Sachverständigen" actual]]

def preparationRule (p : Phase) (land : LandReview) (r : Review) : Branch String :=
  branch "land-description" "joint-description-recommended"
    "Die Pachtparteien sollen Umfang und Zustand der Pachtsache zum maßgeblichen Anlass gemeinsam beschreiben."
    r [p.source] (p.inScope land r p.source)

def dateRule (d : DescriptionFile) (p : Phase) (land : LandReview) (r : Review) : Branch String :=
  branch "land-description" "joint-description-preparation-date" "Die Beschreibung soll ihren Anfertigungstag angeben. Die konkrete Angabe ist geprüft."
    r [dateSource] (d.dateRecorded p land r)

def signatureRule (d : DescriptionFile) (p : Phase) (land : LandReview) (r : Review) : Branch String :=
  branch "land-description" "description-signed" "Die konkret bezeichnete Beschreibung ist wie gesetzlich vorgesehen von beiden Seiten unterschrieben."
    r [signatureSource] (d.signed p land r)

def expertRule (q : ExpertRequest) (p : Phase) (land : LandReview) (r : Review) : Branch String :=
  branch "land-description" "expert-description-permitted" "Die Vertragspartei kann nach dem bezeugten Anlass innerhalb der Höchstzeit eine sachverständige Beschreibung verlangen."
    r [expertSource] (q.permitted p land r)

def appointmentRule (a : CourtPetition) (q : ExpertRequest) (p : Phase) (land : LandReview) (r : Review) : Branch String :=
  branch "land-description" "appointment-agricultural-court" "Auf den konkret zugeordneten Antrag hat das Landwirtschaftsgericht den Sachverständigen zu ernennen."
    r [appointmentSource] (a.permitsAppointment q p land r)

def costsRule (c : Costs) (a : AppointedExpert) (q : ExpertRequest) (p : Phase) (land : LandReview) (r : Review) : Branch String :=
  let applicable := c.established a q p land r
  let text := if applicable.established then
    s!"Jede Vertragspartei trägt die Hälfte der rechtlich festgestellten Kosten in Höhe von genau {c.each} Cent."
    else "Jede Partei trägt die Hälfte der rechtlich zugeordneten Kosten bei erwiesenem Kostengrund."
  branch "land-description" "half-costs-each" text r [costSource] applicable

def presumptionRule (f : PresumptionReview) (p : Phase) (land : LandReview) (r : Review) : Branch String :=
  branch "land-description" "presumed-correct-between-parties" "Für genau die beurteilte Beschreibung gilt zwischen den Pachtparteien die Vermutung ihrer Richtigkeit."
    r [presumptionSource] (f.applies p land r)

namespace Examples

open PachtContracts.Examples (review farmland parcel)
def civil (y : Std.Time.Year.Offset) (m : Std.Time.Month.Ordinal) (d : Std.Time.Day.Ordinal) : Moment :=
  ⟨Std.Time.PlainDate.ofYearMonthDayClip y m d,0⟩
private def r : Review := {review with asOf := civil 2027 9 15}
private def land : LandReview := {farmland with examinedAt := r.asOf}
private def start : Phase := .start parcel (.occurred (civil 2026 12 3)) .yes
private def final : Phase := .finish ⟨parcel,.occurred (civil 2027 6 3),"Wirksames Pachtende",.yes⟩
private def described : DescriptionFile :=
  ⟨parcel,"Gemeinsame Beschreibung H26",start.event,.occurred (civil 2026 12 4),.yes,.yes,.yes,.yes,.yes,.yes,.unknown⟩
private def documentRule := PresumptionReview.mk described .joint parcel.tenant parcel.landlord
private def earlier := {described with prepared := .occurred (civil 2026 9 1)}
private def request : ExpertRequest := ⟨parcel,"Verlangen E2",parcel.tenant,.occurred (civil 2027 9 3),
  .factualDisagreement .yes,.yes⟩
private def expired : ExpertRequest := {request with made := .occurred (civil 2027 9 4)}
private def court : CourtPetition := ⟨parcel,request.id,"Antrag H5",parcel.tenant,"Landwirtschaftsgericht L",.occurred (civil 2027 9 4),.yes⟩
private def appointee : AppointedExpert := ⟨court,"Aron",.occurred (civil 2027 9 5),.yes⟩
private def assessment : Costs := ⟨parcel,court.petitionId,.occurred (civil 2027 9 11),12301,.yes⟩
private def expertDescription : DescriptionFile :=
  {described with prepared := .occurred (civil 2027 9 10), preparedJointly := .no, landlordSigned := .no, tenantSigned := .no}
private def openBy (g : Guard) : Bool := !g.established && !g.established false

set_option maxHeartbeats 8500000
set_option maxRecDepth 8192

theorem deadlineAndExpertAppointmentDistinguishTheBeginningAndEnd :
    (preparationRule start land r).supported = true ∧ (preparationRule final land r).supported = true ∧
    (expertRule request start land r).supported = true ∧ (expertRule request final land r).supported = true ∧
    (expertRule expired start land r).guard.established false = true ∧ (expertRule expired final land r).guard.established false = true ∧
    (expertRule {request with obstacle := .refusal parcel.landlord .yes} start land r).supported = true ∧
    (appointmentRule court request start land r).supported = true ∧
    openBy (appointmentRule {court with legallyCompetentAgriculturalCourt := .unknown} request start land r).guard = true := by decide

theorem descriptionsAndCostsOnlyActOnTheirOwnLegalScope :
    (dateRule described start land r).supported = true ∧ (signatureRule described start land r).supported = true ∧
    (signatureRule {described with tenantSigned := .no} start land r).guard.established false = true ∧
    (costsRule assessment appointee request start land r).supported = true ∧
    (assessment.each == mkRat 12301 2) = true ∧ (presumptionRule documentRule start land r).supported = true ∧
    openBy (presumptionRule {documentRule with description := earlier} start land r).guard = true ∧
    (presumptionRule {documentRule with description := {earlier with subsequentlyConfirmedAt := .occurred (civil 2026 12 4)}} start land r).supported = true ∧
    (presumptionRule ⟨expertDescription,.expert request appointee .yes,parcel.tenant,parcel.landlord⟩ start land r).supported = true ∧
    (presumptionRule {documentRule with againstParty := "Fremder Eigentümer"} start land r).guard.established false = true := by decide

private def demo (id description : String) (findings : List (Branch String)) : PackageCase :=
  ⟨"LB-" ++ id,description,findings,r.asOf.tick?,[],
    ["Die Ausschlusszeit wird mit bezeugter maßgeblicher Erklärung und Kalenderdaten berechnet. Die Vermutung betrifft nur das Verhältnis der bezeichneten Parteien."]⟩

def cases : List PackageCase := [
  demo "GEMEINSAME-BESCHREIBUNG-ANFANG" "Die Beschreibung erfasst Umfang und Zustand bei Überlassung. Anfertigungstag und beide Unterschriften sind überprüft."
    [preparationRule start land r,dateRule described start land r,signatureRule described start land r,
     presumptionRule documentRule start land r],
  demo "GEMEINSAME-BESCHREIBUNG-ENDE" "Für das rechtlich festgestellte Pachtende gilt die Empfehlung zur gemeinsamen Beschreibung entsprechend."
    [preparationRule final land r],
  demo "UNTERSCHRIFT-FEHLT" "Die Beschreibung wurde angefertigt. Die Unterschrift des Pächters fehlt belegt."
    [signatureRule {described with tenantSigned := .no} start land r],
  demo "AELTERES-PAPIER-OHNE-BESTAETIGUNG" "Eine ältere Beschreibung nennt den späteren Stichtag. Eine den tatsächlichen Zustand erfassende Bestätigung fehlt in den Fallbelegen."
    [presumptionRule {documentRule with description := earlier} start land r],
  demo "AELTERES-PAPIER-BESTAETIGT" "Die ältere gemeinsame Beschreibung ist seit Beginn von den Parteien für den tatsächlichen Stichtagszustand bestätigt."
    [presumptionRule {documentRule with description := {earlier with subsequentlyConfirmedAt := .occurred (civil 2026 12 4)}} start land r],
  demo "SACHVERSTAENDIGER-NEUN-MONATE" "Die tatsächliche Meinungsverschiedenheit ist belegt. Das Verlangen wird am letzten Tag des Neunmonatszeitraums ausgeübt."
    [expertRule request start land r],
  demo "SACHVERSTAENDIGER-DREI-MONATE" "Das tatsächliche Verlangen geht am letzten Tag des Dreimonatszeitraums seit Beendigung ein."
    [expertRule request final land r],
  demo "SACHVERSTAENDIGER-VERSPAETET" "Das Verlangen wählt den ersten Tag nach Ablauf des einschlägigen Dreimonatszeitraums."
    [expertRule expired final land r],
  demo "GERICHTLICHE-ERNENNUNG" "Das Verlangen ist rechtzeitig. Der auf dieselbe Beschreibung bezogene Antrag beim Landwirtschaftsgericht ist belegt."
    [appointmentRule court request start land r],
  demo "GERICHT-ZUSTAENDIGKEIT-OFFEN" "Der Name des Gerichts ist bekannt. Ob es als Landwirtschaftsgericht im konkreten Fall zuständig ist, ist noch zu klären."
    [appointmentRule {court with legallyCompetentAgriculturalCourt := .unknown} request start land r],
  demo "SACHVERSTAENDIGENKOSTEN-HALBIERT" "Die rechtlich zugeordneten Sachverständigenkosten sind als konkreter Geldbetrag belegt."
    [costsRule assessment appointee request start land r],
  demo "DRITTER-KEINE-VERMUTUNG" "Ein Dritter möchte sich in eigenem Verhältnis auf die Beschreibung berufen."
    [presumptionRule {documentRule with againstParty := "Fremder Eigentümer"} start land r]
]

end Examples

def package : Package := ⟨"land-pacht-description","Beschreibung der Landpachtsache nach § 585b BGB",Examples.cases⟩

end GermanLegalLean.BGB.LandPachtDescription
