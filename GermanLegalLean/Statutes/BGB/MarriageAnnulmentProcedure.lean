import GermanLegalLean.Statutes.BGB.MarriageAnnulmentExclusions
import GermanLegalLean.Statutes.BGB.LimitationSuspension

namespace GermanLegalLean.BGB.MarriageAnnulmentProcedure

open MarriageImpediments (Key)
open MarriageAnnulmentExclusions (Ground GroundReview Confirmation)
open AvoidanceGrounds (Moment Observation)
open Deadlines (Date)
open LimitationSuspension (DayFact)

abbrev generalStandingSource := "bgb.1316.1.1.1.spouses-competent-authority-and-third-party"
abbrev designationSource := "bgb.1316.1.2.1.state-government-identifies-competent-authority"
abbrev delegationSource := "bgb.1316.1.3.1.state-government-may-delegate-designation"
abbrev affectedStandingSource := "bgb.1316.1.1.2.specified-affected-spouse"
abbrev representationSource := "bgb.1316.2.1.legal-representative-of-incapable-spouse"
abbrev minorPersonalSource := "bgb.1316.2.2.minor-files-personally-without-consent"
abbrev publicShouldSource := "bgb.1316.3.1.authority-should-apply-unless-serious-hardship"
abbrev publicMustSource := "bgb.1316.3.2.authority-must-apply-for-minority-unless-confirmed"
abbrev deadlineSource := "bgb.1317.1.1.one-year-for-error-or-fraud-three-for-threat"
abbrev triggerSource := "bgb.1317.1.2.discovery-or-end-of-coercion"
abbrev repAwarenessSource := "bgb.1317.1.2.knowledge-of-legal-representative"
abbrev suspensionSource := "bgb.1317.1.3.corresponding-application-of-206-and-210"
abbrev restoredCapacitySource := "bgb.1317.2.1.six-months-after-restored-capacity"
abbrev dissolutionSource := "bgb.1317.3.1.no-application-after-marriage-dissolved"

private def fact (refs : List String) (label : String) (value : Evidence) : Guard := .fact label value refs

private def emit (id subject outcome : String) (refs : List String) (guard : Guard) (time : Option Tick := none) :
    Branch String :=
  ⟨id, refs, subject, outcome, guard, if guard.established then time else none⟩

def generalGrounds : List Ground :=
  [.minorFromSixteen, .incapacity, .priorUnion, .prohibitedKinship, .personalForm,
    .unconsciousOrTransientDisturbance, .noMaritalObligations]

def personalGrounds : List Ground := [.unawareOfWedding, .fraud, .threat]
def ordinaryAuthorityDutyGrounds : List Ground :=
  [.incapacity, .priorUnion, .prohibitedKinship, .unconsciousOrTransientDisturbance, .noMaritalObligations]

inductive DesignationRoute where
  | stateGovernment
  | highestStateAuthority (governmentDelegation : String) (effectivelyDelegatedByGovernmentRegulation : Evidence)
  | unknown | disputed
  deriving Repr

structure AuthorityDesignation where
  marriage : Key
  authority : String
  regulation : String
  state : String
  route : DesignationRoute
  designatedForThisMarriageProcedure : Evidence := .unknown
  deriving Repr

def AuthorityDesignation.competent (a : AuthorityDesignation) (r : GroundReview) (actor : String) : Guard :=
  let refs := [designationSource, delegationSource]
  .all [r.scope refs,
    .check "Stelle, Land und Rechtsverordnung sind der betroffenen Eheschließung zugeordnet"
      (a.marriage == r.marriage.key && a.authority == actor && !a.authority.isEmpty &&
        !a.regulation.isEmpty && !a.state.isEmpty),
    fact refs "Nach dieser rechtlich wirksamen Rechtsverordnung ist die Stelle für das konkrete Verfahren zuständig"
      a.designatedForThisMarriageProcedure,
    match a.route with
    | .stateGovernment => .top
    | .highestStateAuthority delegation e => .all [
        .check "Übertragung durch Rechtsverordnung der Landesregierung ist bezeichnet" !delegation.isEmpty,
        fact refs "Die Landesregierung hat die Ermächtigung durch wirksame Rechtsverordnung übertragen" e]
    | .unknown => fact refs "Verordnungszuständigkeit ist festgestellt" .unknown
    | .disputed => fact refs "Verordnungszuständigkeit ist streitig" .disputed]

inductive Standing where
  | spouse (personalFilingCapacity youthAtFiling : Evidence)
  | legalRepresentative (spouse : String) (representedIsIncapable representedIsMinor lawfulRepresentation : Evidence)
  | authority (designation : AuthorityDesignation)
  | earlierSpouseOrPartner (previousUnion : String) (isRelevantThirdPersonUnderSection1306 : Evidence)
  | other | unknown | disputed
  deriving Repr

structure Petition where
  marriage : Key
  caseId : String
  id : String
  applicant : String
  court : String
  filed : Moment
  specificallyFiledInThisAnnulmentProceeding : Evidence := .unknown
  role : Standing := .unknown
  deriving Repr

def Petition.filing (p : Petition) (r : GroundReview) (refs : List String) : Guard := .all [
  r.scope refs,
  .check "Antragsteller, Gericht, Ehe und konkretes Verfahren sind bezeichnet"
    (p.marriage == r.marriage.key && p.caseId == r.id && !p.id.isEmpty && !p.court.isEmpty && !p.applicant.isEmpty),
  fact refs "Genau dieser Antrag ist dem Gericht rechtlich maßgeblich für diese Ehe zugegangen"
    p.specificallyFiledInThisAnnulmentProceeding,
  match p.filed.tick? with
  | some t => .check "Antrag ist seit der Eheschließung bis zum Prüfzeitpunkt gestellt"
      (r.marriage.atTime ≤ t && t ≤ r.marriage.asOf)
  | none => fact refs "Der Zeitpunkt der Antragstellung ist einordnungsfähig" .unknown]

def GroundReview.partyEntitled (r : GroundReview) (who : String) : Guard := .any [
  r.matches generalGrounds [generalStandingSource],
  .all [r.matches personalGrounds [affectedStandingSource], r.concernsAffected who [affectedStandingSource]]]

def Petition.standing (p : Petition) (r : GroundReview) : Guard :=
  let refs := [generalStandingSource, affectedStandingSource, representationSource, minorPersonalSource]
  .all [p.filing r refs,
    match p.role with
    | .spouse capacity _ => .all [.check "Der Antragsteller ist selbst Ehegatte" (r.marriage.key.contains p.applicant),
        GroundReview.partyEntitled r p.applicant,
        fact refs "Die Person kann den Antrag in der konkreten persönlichen Lage selbst stellen" capacity]
    | .legalRepresentative who incapable minor power => .all [
        .check "Die vertretene Person ist Ehegatte und vom Vertreter verschieden"
          (r.marriage.key.contains who && who != p.applicant),
        GroundReview.partyEntitled r who,
        fact [representationSource] "Der vertretene Ehegatte ist zum maßgeblichen Zeitpunkt geschäftsunfähig" incapable,
        fact [representationSource] "Die gesetzliche Vertretungsmacht umfasst genau diesen Antrag" power,
        .deny (.all [r.matches [.minorFromSixteen] refs,
          fact [minorPersonalSource] "Der in dieser Sache vertretene Ehegatte ist bei Antragstellung minderjährig" minor])]
    | .authority a => .all [r.matches generalGrounds [generalStandingSource], a.competent r p.applicant]
    | .earlierSpouseOrPartner prior e => .all [r.matches [.priorUnion] [generalStandingSource],
        .check "Vorherige Verbindung und dritte Person sind genau bezeichnet"
          (!prior.isEmpty && !r.marriage.key.contains p.applicant),
        fact [generalStandingSource] "Der Antragsteller ist die betroffene dritte Person der vorbestehenden Verbindung" e]
    | .other => .bottom
    | .unknown => fact refs "Rechtliche Rolle des Antragstellers ist geprüft" .unknown
    | .disputed => fact refs "Rechtliche Rolle des Antragstellers ist streitig" .disputed]

def Petition.minorActsPersonally (p : Petition) (r : GroundReview) : Guard :=
  let refs := [minorPersonalSource]
  .all [r.matches [.minorFromSixteen] refs, p.standing r,
    match p.role with
    | .spouse _ minor => fact refs "Der selbst antragstellende Ehegatte ist minderjährig" minor
    | .unknown => fact refs "Eigener Antrag des minderjährigen Ehegatten" .unknown
    | .disputed => fact refs "Eigener Antrag des minderjährigen Ehegatten ist streitig" .disputed
    | _ => .bottom]

def petitionRules (r : GroundReview) (p : Petition) : List (Branch String) :=
  let atTime := p.filed.tick?
  let general := .all [p.standing r, r.matches generalGrounds [generalStandingSource]]
  let representative := match p.role with
    | .legalRepresentative .. => p.standing r
    | .unknown => fact [representationSource] "Rolle als gesetzlicher Vertreter geklärt" .unknown
    | .disputed => fact [representationSource] "Rolle als gesetzlicher Vertreter streitig" .disputed
    | _ => .bottom
  let designation := match p.role with
    | .authority authority => authority.competent r p.applicant
    | .unknown => fact [designationSource] "Behördenzuständigkeit festgestellt" .unknown
    | .disputed => fact [designationSource] "Behördenzuständigkeit streitig" .disputed
    | _ => .bottom
  let delegated := match p.role with
    | .authority ⟨_, _, _, _, .highestStateAuthority .., _⟩ => designation
    | .authority ⟨_, _, _, _, .unknown, _⟩ | .authority ⟨_, _, _, _, .disputed, _⟩
    | .unknown | .disputed => designation
    | _ => .bottom
  [
    emit "1316-standing-on-general-grounds" p.applicant
      "Für diesen gesetzlichen Aufhebungsgrund ist die bezeichnete Person oder Behörde antragsberechtigt."
      [generalStandingSource] general atTime,
    emit "1316-state-regulation-designates-the-competent-authority" p.applicant
      "Die zuständige Verwaltungsbehörde ist für dieses Verfahren durch Rechtsverordnung bestimmt."
      [designationSource] designation atTime,
    emit "1316-state-government-regulation-delegates-designation" p.applicant
      "Eine Rechtsverordnung der Landesregierung räumt der obersten Landesbehörde die Bestimmung der zuständigen Behörde ein."
      [delegationSource] delegated atTime,
    emit "1316-affected-spouse-has-standing-for-personal-ground" p.applicant
      "Dieser Antrag ist dem vom persönlichen Aufhebungsgrund betroffenen Ehegatten rechtlich zugeordnet."
      [affectedStandingSource] (.all [p.standing r, r.matches personalGrounds [affectedStandingSource]]) atTime,
    emit "1316-legal-representative-may-file-for-incapable-spouse" p.applicant
      "Der gesetzliche Vertreter kann den Antrag für den geschäftsunfähigen Ehegatten stellen."
      [representationSource] representative atTime,
    emit "1316-minor-personally-files-without-representative-consent" p.applicant
      "Der minderjährige Ehegatte stellt den Antrag in dieser Sache selbst und bedarf keiner Vertreterzustimmung."
      [minorPersonalSource] (p.minorActsPersonally r) atTime]

structure AuthorityInitiative where
  designation : AuthorityDesignation
  exceptionalHardshipToSpouseOrTheirChildRequiresKeepingMarriage : Evidence := .unknown
  effectiveAdulthoodConfirmation : Option Confirmation := none
  absenceOfAdulthoodConfirmationReviewed : Evidence := .unknown
  deriving Repr

def AuthorityInitiative.shouldPetition (a : AuthorityInitiative) (r : GroundReview) : Guard :=
  let refs := [publicShouldSource]
  .all [r.initiallyMet ordinaryAuthorityDutyGrounds refs, a.designation.competent r a.designation.authority,
    .deny (fact refs "Schwere Härte für Ehegatten oder aus der Ehe hervorgegangene Kinder gebietet ausnahmsweise die Fortführung"
      a.exceptionalHardshipToSpouseOrTheirChildRequiresKeepingMarriage)]

def AuthorityInitiative.mustPetition (a : AuthorityInitiative) (r : GroundReview) : Guard :=
  let refs := [publicMustSource]
  let absence := fact refs "Nach der abgeschlossenen Prüfung liegt keine wirksame Bestätigung nach Volljährigkeit vor"
    a.absenceOfAdulthoodConfirmationReviewed
  .all [r.initiallyMet [.minorFromSixteen] refs, a.designation.competent r a.designation.authority,
    match a.effectiveAdulthoodConfirmation with
    | some c => .all [.deny (c.effective r [.minorFromSixteen] refs), absence]
    | none => absence]

def authorityRules (r : GroundReview) (a : AuthorityInitiative) : List (Branch String) := [
  emit "1316-authority-should-apply-unless-exceptional-hardship" a.designation.authority
    "Die zuständige Verwaltungsbehörde soll den Aufhebungsantrag nach der einschlägigen Sollregel stellen."
    [publicShouldSource] (a.shouldPetition r) (some r.marriage.asOf),
  emit "1316-authority-must-apply-on-minority-ground" a.designation.authority
    "Die zuständige Verwaltungsbehörde muss den Antrag wegen des Minderjährigenverstoßes stellen."
    [publicMustSource] (a.mustPetition r) (some r.marriage.asOf)]

inductive TriggerKind where
  | discoveryOfError | discoveryOfFraud | coercionCeased | unknown | disputed
  deriving Repr

def TriggerKind.matches (t : TriggerKind) (g : Ground) : Guard :=
  let refs := [triggerSource]
  match t, g with
  | .discoveryOfError, .unawareOfWedding | .discoveryOfFraud, .fraud | .coercionCeased, .threat => .top
  | .unknown, _ => fact refs "Art des maßgeblichen Fristauslösers festgestellt" .unknown
  | .disputed, _ => fact refs "Art des maßgeblichen Fristauslösers streitig" .disputed
  | _, _ => .bottom

structure StatutoryTrigger where
  marriage : Key
  caseId : String
  affected : String
  kind : TriggerKind
  startEvent : Observation := .unknown
  representativeAwareness : Observation := .unknown
  identifiedOccurrenceOfThisGround : Evidence := .unknown
  awarenessConcernsThisRepresentative : Evidence := .unknown
  deriving Repr

def StatutoryTrigger.discoveryOfTheWedding (t : StatutoryTrigger) (r : GroundReview) : Guard :=
  match t.kind with
  | .discoveryOfError =>
    match t.startEvent.when?.bind Moment.tick? with
    | some discovered => .check "Die Entdeckung des Irrtums über den tatsächlichen Eheschließungsvorgang liegt bei oder nach dieser Eheschließung"
        (r.marriage.atTime ≤ discovered)
    | none => fact [triggerSource] "Entdeckung betreffend genau diese Eheschließung ist zeitlich eingeordnet" .unknown
  | _ => .top

def StatutoryTrigger.legallyStarted (t : StatutoryTrigger) (r : GroundReview) (p : Petition) (asOf : Moment) : Guard :=
  let refs := [triggerSource]
  .all [r.matches personalGrounds refs, r.concernsAffected t.affected refs,
    .check "Fristauslösender Umstand und Antrag sind derselben Ehe zugeordnet"
      (t.marriage == r.marriage.key && t.caseId == r.id && asOf.tick? == some r.marriage.asOf),
    t.kind.matches r.kind,
    t.startEvent.seen asOf "Umstand, der für den festgestellten Aufhebungsgrund die Frist auslöst" refs,
    t.discoveryOfTheWedding r,
    fact refs "Dieser konkrete Umstand ist das fristauslösende Ereignis des betroffenen Ehegatten"
      t.identifiedOccurrenceOfThisGround,
    match p.role with
    | .legalRepresentative .. => .all [
        t.representativeAwareness.seen asOf "Der gesetzliche Vertreter erlangte Kenntnis vom fristauslösenden Umstand" [repAwarenessSource],
        fact [repAwarenessSource] "Die Kenntnis betrifft den konkret antragstellenden gesetzlichen Vertreter"
          t.awarenessConcernsThisRepresentative]
    | .unknown => fact refs "Maßgebliche Person für die Frist ist festgestellt" .unknown
    | .disputed => fact refs "Maßgebliche Person für die Frist ist streitig" .disputed
    | _ => .top]

def StatutoryTrigger.start (t : StatutoryTrigger) (p : Petition) : Option Moment := do
  let start ← t.startEvent.when?
  match p.role with
  | .legalRepresentative .. => do
    let aware ← t.representativeAwareness.when?
    return if start.noLaterThan aware then aware else start
  | _ => return start

structure RestoredCapacityWindow where
  marriage : Key
  caseId : String
  spouse : String
  recovered : Observation := .unknown
  incapacityAndRestorationLegallyConfirmed : Evidence := .unknown
  representativeHadNotPetitionedInTime : Evidence := .unknown
  additionalTimeProtectionAppliesCorrespondingly : Evidence := .unknown
  deriving Repr

def RestoredCapacityWindow.qualifies (w : RestoredCapacityWindow) (r : GroundReview) (p : Petition)
    (asOf : Moment) : Guard :=
  let refs := [restoredCapacitySource]
  .all [r.matches personalGrounds refs, r.concernsAffected w.spouse refs,
    .check "Die frühere Geschäftsunfähigkeit und der eigene Antrag betreffen diesen Ehegatten und diese Ehe"
      (w.marriage == r.marriage.key && w.caseId == r.id && w.spouse == p.applicant &&
        asOf.tick? == some r.marriage.asOf),
    match p.role with
    | .spouse .. => .top
    | _ => .bottom,
    w.recovered.seen asOf "Wegfall der Geschäftsunfähigkeit ist beim konkret bezeichneten Ehegatten festgestellt" refs,
    match w.recovered.when? with
    | some recovery => .check "Die eigene Antragstellung folgt dem Wegfall der Geschäftsunfähigkeit"
        (recovery.noLaterThan p.filed && recovery.tick?.any (r.marriage.atTime ≤ ·))
    | none => fact refs "Zeitliche Zuordnung des Wegfalls der Geschäftsunfähigkeit" .unknown,
    fact refs "Gerade dieser Ehegatte war geschäftsunfähig und hat seine Geschäftsfähigkeit wiedererlangt"
      w.incapacityAndRestorationLegallyConfirmed,
    fact refs "Der gesetzliche Vertreter hat den Antrag nicht rechtzeitig gestellt"
      w.representativeHadNotPetitionedInTime]

structure ForceObstruction where
  caseId : String
  petitionId : String
  episode : String
  first : DayFact
  exclusiveEnd : DayFact
  relevantLastSixMonthsBegin : DayFact
  preventedPursuitByForce : Evidence := .unknown
  reachesStatutoryFinalSixMonths : Evidence := .unknown
  deriving Repr

def ForceObstruction.normalized (f : ForceObstruction) (r : GroundReview) (p : Petition) :
    LimitationSuspension.Episode :=
  let key := r.id ++ " · " ++ p.id
  let q := LimitationSuspension.forceMajeure
    ⟨key,key,.yes,r.marriage.pinnedRulesApply⟩ f.first f.exclusiveEnd f.relevantLastSixMonthsBegin
    f.preventedPursuitByForce f.reachesStatutoryFinalSixMonths
  let refs := [suspensionSource]
  let checked :=
    if f.caseId == r.id && f.petitionId == p.id && !f.episode.isEmpty then q.start.guard
    else fact refs "Hemmungsabschnitt ist genau diesem Aufhebungsantrag zugeordnet" .unknown
  {q with start := {q.start with id := f.episode, guard := checked}}

inductive CompletionProtection where
  | noneReviewed (evidence : Evidence)
  | afterLegalCapacityOrRepresentationRestored (release : Date)
      (qualifiedMissingRepresentationUnderSection210 : Evidence)
      (releaseIsFirstEffectiveRestorationOrRepresentation : Evidence)
  | unknown | disputed
  deriving Repr

structure TimeFile where
  marriage : Key
  caseId : String
  petitionId : String
  force : List ForceObstruction := []
  minimum : CompletionProtection := .unknown
  wholeDayNormalizationEstablished : Evidence := .unknown
  completeForDeterminingDeadline : Evidence := .unknown
  interactionOfForceAndMinimumResolved : Evidence := .unknown
  courtPlace : String := ""
  calendarPlaceLegallyDetermined : Evidence := .unknown
  holidays : Deadlines.Holidays := []
  calendarDayHorizon : Nat := 15000
  workingDayHorizon : Nat := 7
  deriving Repr

private def TimeFile.bound (q : TimeFile) (r : GroundReview) (p : Petition) : Guard :=
  let refs := [suspensionSource]
  .all [.check "Zeitakte, Ehe und zu prüfender Antrag sind genau zugeordnet"
      (q.marriage == r.marriage.key && q.caseId == r.id && q.petitionId == p.id && !q.courtPlace.isEmpty),
    fact refs "Die rechtlich relevanten Zeitpunkte sind als Kalendertage eingeordnet" q.wholeDayNormalizationEstablished,
    fact refs "Die Zeitakte ist für die Ermittlung der endgültigen Frist vollständig" q.completeForDeterminingDeadline,
    fact refs "Der rechtlich maßgebliche Ort für das Feiertags- und Werktagsrecht ist bestimmt"
      q.calendarPlaceLegallyDetermined]

private def laterDate (a b : Date) : Date := if compare a b == .lt then b else a

def TimeFile.adjustedEnd (q : TimeFile) (r : GroundReview) (p : Petition)
    (start : Date) (length : Deadlines.Span) : Option Date := do
  let true := (q.bound r p).established | none
  let original ← (Deadlines.periodEnd start .event length).toOption
  let periods := q.force.map (·.normalized r p)
  let .closed afterCount _ := LimitationSuspension.computeClock
    ⟨r.id ++ " · " ++ p.id,start.addDays 1,original.lastDay.addDays 1,
      q.completeForDeterminingDeadline,q.calendarDayHorizon⟩ periods |
    none
  let count := afterCount.subDays 1
  let floor ← match q.minimum with
    | .noneReviewed .yes => some count
    | .afterLegalCapacityOrRepresentationRestored day .yes .yes =>
      let minimumDay := (Deadlines.periodEnd day .event (.months 6)).toOption.map (·.lastDay)
      minimumDay.map (laterDate count)
    | _ => none
  if compare count floor == .lt && !periods.isEmpty && q.interactionOfForceAndMinimumResolved != .yes then none
  else ((Deadlines.adjustEnd .period ⟨floor,[suspensionSource]⟩ (.declaration (some q.courtPlace))
    q.holidays q.workingDayHorizon).adjusted.final).toOption

structure DissolutionAtFiling where
  marriage : Key
  petitionId : String
  alreadyDissolvedWhenFiled : Evidence := .unknown
  deriving Repr

def DissolutionAtFiling.existing (d : DissolutionAtFiling) (r : GroundReview) (p : Petition) : Guard :=
  let refs := [dissolutionSource]
  if d.marriage == r.marriage.key && d.petitionId == p.id then
    .deny (fact refs "Die Ehe war beim konkret beurteilten Antrag bereits aufgelöst" d.alreadyDissolvedWhenFiled)
  else fact refs "Fortbestand oder Auflösung ist beim konkret bezeichneten Antrag geprüft" .unknown

def Ground.ordinaryDuration (g : Ground) : Option Deadlines.Span :=
  match g with
  | .unawareOfWedding | .fraud => some (.years 1)
  | .threat => some (.years 3)
  | _ => none

def filingInTime (p : Petition) (r : GroundReview) (q : TimeFile) (start : Option Moment)
    (length : Option Deadlines.Span) : Guard :=
  let refs := [deadlineSource, suspensionSource]
  match start, length with
  | some a, some span =>
    let regular := (Deadlines.periodEnd a.day .event span).toOption.map (·.lastDay)
    if regular.any (fun last => compare p.filed.day last != .gt) then
      .check "Der Antrag ging bis zum regulären letzten Kalendertag ein" true
    else match q.adjustedEnd r p a.day span with
      | some final => .check "Antrag ging bis zum gesetzlich angepassten letzten Kalendertag ein"
          (compare p.filed.day final != .gt)
      | none => fact refs "Das rechtlich angepasste Fristende ist bekannt" .unknown
  | _, _ => fact refs "Die Zeitberechnung beruht auf einem rechtlich bestimmten Fristbeginn und Fristtyp" .unknown

private def TimeFile.forRestoredCapacity (q : TimeFile) (w : RestoredCapacityWindow) : TimeFile :=
  match w.additionalTimeProtectionAppliesCorrespondingly, q.force, q.minimum with
  | .yes, _, _ | _, [], .noneReviewed .yes => q
  | .no, _, _ => {q with force := [], minimum := .noneReviewed .yes}
  | _, _, _ => {q with completeForDeterminingDeadline := .unknown}

def deadlineRules (r : GroundReview) (p : Petition) (d : DissolutionAtFiling) (q : TimeFile)
    (t : StatutoryTrigger) (w : RestoredCapacityWindow) (asOf : Moment) : List (Branch String) :=
  let refs := [deadlineSource, triggerSource, repAwarenessSource, suspensionSource]
  let start := t.start p
  let base := .all [p.standing r,d.existing r p]
  let limit := Ground.ordinaryDuration r.kind
  let initialStart := t.legallyStarted r p asOf
  let adjusted := match start, limit with
    | some day, some span => q.adjustedEnd r p day.day span
    | _, _ => none
  let reset := w.recovered.when?
  [
    emit "1317-marriage-still-existed-when-the-application-was-filed" p.applicant
      "Die Ehe bestand beim bezeichneten Antrag noch. Ein bereits aufgelöstes Eheverhältnis sperrt den Antrag."
      [dissolutionSource] (.all [p.filing r [dissolutionSource],d.existing r p]) p.filed.tick?,
    emit "1317-already-dissolved-marriage-bars-annulment-application" p.applicant
      "Die bereits eingetretene Auflösung dieser Ehe sperrt den bezeichneten Aufhebungsantrag."
      [dissolutionSource] (.all [p.filing r [dissolutionSource],.deny (d.existing r p)]) p.filed.tick?,
    emit "1317-trigger-and-start-of-ordinary-period" p.applicant
      "Fristauslöser und rechtlich zugeordneter Fristbeginn sind bestimmt."
      [triggerSource, repAwarenessSource] (.all [p.standing r, initialStart]) (start.bind (·.tick?)),
    emit "1317-adjusted-ordinary-deadline" p.applicant
      (match adjusted with
      | some date => "Der letzte Tag der angepassten Antragsfrist ist der " ++ Deadlines.dateText date ++ "."
      | none => "Das endgültige Fristende bleibt offen.")
      [suspensionSource] (.all [base, initialStart,
        fact [suspensionSource] "Fristende nach geprüfter Hemmung und Werktagsregel ist bestimmbar"
          (if adjusted.isSome then .yes else .unknown)]) none,
    emit "1317-ordinary-annulment-application-is-timely" p.applicant
      "Der Aufhebungsantrag wahrt die auf diesen Grund zugeschnittene Frist."
      refs (.all [base, initialStart, filingInTime p r q start limit]) p.filed.tick?,
    emit "1317-own-petition-within-six-months-after-capacity-restored" p.applicant
      "Der Ehegatte konnte innerhalb von sechs Monaten nach dem Wegfall der Geschäftsunfähigkeit selbst den Antrag stellen."
      [restoredCapacitySource] (.all [base,w.qualifies r p asOf,
        filingInTime p r (q.forRestoredCapacity w) reset (some (.months 6))]) p.filed.tick?]

namespace Examples

open Std.Time

private def date := PlainDate.ofYearMonthDayClip
private def wedding : Moment := ⟨date 2023 1 5, 0⟩
private def through : Moment := ⟨date 2026 12 31, 0⟩
private def key : Key := ⟨"Ehe E13", "Elif", "Luan"⟩
private def asOf := through.tick?.getD 0
private def ground (kind : Ground) : GroundReview :=
  ⟨⟨key,wedding.tick?.getD 0,asOf,.yes,.yes⟩,"Aufhebungsgrund A3",kind,key.first,.yes,.yes⟩
private def court := "Familiengericht West"
private def authority := "Verwaltungsbehörde im Land A"
private def filed (applicant : String) (role : Standing) (day : Date) : Petition :=
  ⟨key,"Aufhebungsgrund A3","Antrag P41",applicant,court,⟨day,0⟩,.yes,role⟩
private def ownPetition (day : Date) := filed key.first (.spouse .yes .no) day
private def assigned (route : DesignationRoute := .stateGovernment) : AuthorityDesignation :=
  ⟨key,authority,"Verordnung V13","Land A",route,.yes⟩
private def initiative (hardship : Evidence := .no) : AuthorityInitiative :=
  ⟨assigned .stateGovernment,hardship,none,.yes⟩
private def knownFraud : Moment := ⟨date 2024 3 1,0⟩
private def fraudTrigger : StatutoryTrigger :=
  ⟨key,"Aufhebungsgrund A3",key.first,.discoveryOfFraud,.occurred knownFraud,.unknown,.yes,.unknown⟩
private def extant : DissolutionAtFiling := ⟨key,"Antrag P41",.no⟩
private def restored : RestoredCapacityWindow :=
  ⟨key,"Aufhebungsgrund A3",key.first,.occurred ⟨date 2025 1 31,0⟩,.yes,.yes,.unknown⟩
private def calendars : List Deadlines.HolidayFact := [
  ⟨date 2025 3 3,court,.no⟩,⟨date 2025 3 6,court,.no⟩,
  ⟨date 2025 7 31,court,.no⟩,⟨date 2025 12 10,court,.no⟩,
  ⟨date 2026 3 2,court,.no⟩]
private def calendar : TimeFile :=
  ⟨key,"Aufhebungsgrund A3","Antrag P41",[],.noneReviewed .yes,.yes,.yes,.no,court,.yes,calendars,2600,7⟩
private def force : ForceObstruction :=
  ⟨"Aufhebungsgrund A3","Antrag P41","Höhere Gewalt V14",
    .known (date 2025 2 27),.known (date 2025 3 4),.known (date 2024 9 1),.yes,.yes⟩
private def remedy (p : Petition) (r := ground .fraud) (q := calendar) (starts := fraudTrigger)
    (d := extant) (w := restored) := deadlineRules r p d q starts w through

private def result (rows : List (Branch String)) (id : String) (polarity : Bool := true) : Bool :=
  rows.any fun row => row.id == id && row.guard.established polarity
private def timeOf (rows : List (Branch String)) (id : String) : Option Tick :=
  (rows.find? (·.id == id)).bind (·.eventAt)
private def undecided (g : Guard) : Bool := !g.established && !g.established false

set_option maxHeartbeats 42000000
set_option maxRecDepth 24000

theorem standing_distinguishes_spouses_individual_grounds_and_the_earlier_partner :
    let day := date 2025 1 10
    let otherSpouse := filed key.second (.spouse .yes .no) day
    let third := filed "Dritte Person aus früherer Verbindung" (.earlierSpouseOrPartner "Vorehe P1" .yes) day
    ((ownPetition day).standing (ground .fraud)).established &&
    (otherSpouse.standing (ground .fraud)).established false &&
    (otherSpouse.standing (ground .unconsciousOrTransientDisturbance)).established &&
    (third.standing (ground .priorUnion)).established &&
    (third.standing (ground .prohibitedKinship)).established false := by decide

theorem authority_designation_and_statutory_representation_are_independently_proved :
    let day := date 2025 1 10
    let lawfullyDelegated := assigned (.highestStateAuthority "Übertragungsverordnung L9" .yes)
    let delegated := filed authority (.authority lawfullyDelegated) day
    let notDelegated := {lawfullyDelegated with route := .highestStateAuthority "Übertragungsverordnung L9" .no}
    let representative := filed "Gesetzliche Vertreterin" (.legalRepresentative key.first .yes .no .yes) day
    let minorRepresentative := {representative with role := .legalRepresentative key.first .yes .yes .yes}
    let youngSpouse := filed key.first (.spouse .yes .yes) day
    (delegated.standing (ground .prohibitedKinship)).established &&
    ({delegated with role := .authority notDelegated}.standing (ground .prohibitedKinship)).established false &&
    (delegated.standing (ground .threat)).established false &&
    (representative.standing (ground .fraud)).established &&
    (minorRepresentative.standing (ground .minorFromSixteen)).established false &&
    (youngSpouse.minorActsPersonally (ground .minorFromSixteen)).established := by decide

theorem the_public_authority_has_a_should_duty_and_a_distinct_minority_must_duty :
    let m := ground .minorFromSixteen
    let requirement := initiative .no
    let atTime := m.marriage.atTime
    let adulthood : Confirmation := ⟨key,m.id,key.first,"Bestätigung B3",.adulthood,atTime + 80000, atTime + 90000,.yes,.yes,.yes⟩
    (requirement.shouldPetition (ground .incapacity)).established &&
    ((initiative .yes).shouldPetition (ground .incapacity)).established false &&
    (requirement.shouldPetition (ground .personalForm)).established false &&
    (requirement.mustPetition m).established &&
    ({requirement with effectiveAdulthoodConfirmation := some adulthood}.mustPetition m).established false &&
    undecided ({requirement with absenceOfAdulthoodConfirmationReviewed := .unknown}.mustPetition m) := by decide

theorem ordinary_petition_period_uses_the_ground_and_the_representatives_later_awareness :
    let id := "1317-ordinary-annulment-application-is-timely"
    let hire := "1317-trigger-and-start-of-ordinary-period"
    let threatTrigger := {fraudTrigger with kind := .coercionCeased, startEvent := .occurred ⟨date 2023 3 1,0⟩}
    let rep := filed "Vertreterin X" (.legalRepresentative key.first .yes .no .yes) (date 2025 4 10)
    let learned : Moment := ⟨date 2024 6 8,0⟩
    let forRep := {fraudTrigger with representativeAwareness := .occurred learned, awarenessConcernsThisRepresentative := .yes}
    result (remedy (ownPetition (date 2025 3 1))) id &&
    result (remedy (ownPetition (date 2025 3 3))) id &&
    result (remedy (ownPetition (date 2025 3 4))) id false &&
    result (remedy (ownPetition (date 2026 3 1)) (ground .threat) calendar threatTrigger) id &&
    result (remedy rep (ground .fraud) calendar forRep) id &&
    timeOf (remedy rep (ground .fraud) calendar forRep) hire == learned.tick? := by decide

theorem discovery_of_the_ceremony_begins_at_or_after_the_actual_wedding :
    let r := ground .unawareOfWedding
    let p := ownPetition (date 2023 8 1)
    let prior := {fraudTrigger with kind := .discoveryOfError,startEvent := .occurred ⟨wedding.day.subDays 1,0⟩}
    let same := {prior with startEvent := .occurred wedding}
    let later := {prior with startEvent := .occurred ⟨wedding.day.addDays 1,0⟩}
    let id := "1317-trigger-and-start-of-ordinary-period"
    (prior.legallyStarted r p through).established false &&
    (same.legallyStarted r p through).established && (later.legallyStarted r p through).established &&
    timeOf (remedy p r calendar prior) id == none &&
    timeOf (remedy p r calendar same) id == wedding.tick? := by decide

theorem force_majeure_pauses_the_count_and_completion_protection_sets_a_floor :
    let p := ownPetition (date 2025 3 5)
    let q := {calendar with force := [force]}
    let recorded := {calendar with
      minimum := .afterLegalCapacityOrRepresentationRestored (date 2025 6 10) .yes .yes}
    let id := "1317-ordinary-annulment-application-is-timely"
    (q.adjustedEnd (ground .fraud) p knownFraud.day (.years 1)).any (fun value => compare value (date 2025 3 6) == .eq) &&
    result (remedy p (ground .fraud) q) id &&
    result (remedy p) id false &&
    (recorded.adjustedEnd (ground .fraud) p knownFraud.day (.years 1)).any (fun value => compare value (date 2025 12 10) == .eq) &&
    result (remedy (ownPetition (date 2025 12 9)) (ground .fraud) recorded) id := by decide

theorem restored_capacity_has_a_separate_six_month_period_and_dissolution_still_bars_filing :
    let id := "1317-own-petition-within-six-months-after-capacity-restored"
    let p := ownPetition (date 2025 7 31)
    let after := ownPetition (date 2025 8 1)
    let dissolved := {extant with alreadyDissolvedWhenFiled := .yes}
    result (remedy p) id &&
    result (remedy after) id false &&
    result (remedy p (ground .fraud) calendar fraudTrigger dissolved) id false &&
    result (remedy p (ground .fraud) calendar fraudTrigger dissolved)
      "1317-already-dissolved-marriage-bars-annulment-application" &&
    result (remedy p (ground .fraud) calendar fraudTrigger extant
      {restored with representativeHadNotPetitionedInTime := .no}) id false := by decide

private def demo (id description : String) (rows : List (Branch String)) : PackageCase :=
  ⟨"MAP-" ++ id, description, rows, some asOf, [], []⟩

def cases : List PackageCase := [
  let p := filed "Dritte Person aus früherer Verbindung" (.earlierSpouseOrPartner "Vorehe P1" .yes) (date 2025 1 10)
  demo "THIRD-PERSON" "Die betroffene dritte Person aus der früheren Verbindung stellt den Antrag wegen des § 1306."
    (petitionRules (ground .priorUnion) p),
  let p := filed authority (.authority (assigned (.highestStateAuthority "Übertragungsverordnung L9" .yes))) (date 2025 1 10)
  demo "DESIGNATED-AUTHORITY" "Nach der belegten Übertragung hat die oberste Landesbehörde die konkret zuständige Verwaltungsbehörde durch Rechtsverordnung bestimmt."
    (petitionRules (ground .prohibitedKinship) p),
  demo "AFFECTED-SPOUSE" "Der selbst von der Täuschung betroffene Ehegatte stellt den Antrag."
    (petitionRules (ground .fraud) (ownPetition (date 2025 1 10))),
  demo "LEGAL-REPRESENTATIVE" "Die gesetzliche Vertreterin stellt den Antrag für den geschäftsunfähigen und getäuschten Ehegatten."
    (petitionRules (ground .fraud)
      (filed "Gesetzliche Vertreterin" (.legalRepresentative key.first .yes .no .yes) (date 2025 1 10))),
  demo "MINOR-PERSONAL" "Der betroffene minderjährige Ehegatte stellt den Antrag wegen des Minderjährigenverstoßes selbst."
    (petitionRules (ground .minorFromSixteen) (filed key.first (.spouse .yes .yes) (date 2025 1 10))),
  demo "SHOULD-PETITION" "Die Behörde hat einen Aufhebungsgrund wegen Geschäftsunfähigkeit geprüft. Eine außergewöhnliche Härte ist ausgeschlossen."
    (authorityRules (ground .incapacity) (initiative .no)),
  demo "EXCEPTIONAL-HARDSHIP" "Die Aufhebung wäre für einen Ehegatten oder ein Kind aus der Ehe unzumutbar hart."
    (authorityRules (ground .incapacity) (initiative .yes)),
  demo "MUST-PETITION-FOR-MINORITY" "Ein Minderjährigenverstoß steht fest. Eine wirksame Bestätigung nach Volljährigkeit ist ausgeschlossen."
    (authorityRules (ground .minorFromSixteen) (initiative .no)),
  demo "FRAUD-WEEKEND-BOUNDARY" "Die Jahresfrist nach Entdeckung der Täuschung endet rechnerisch an einem Samstag. Der Antrag geht am folgenden Werktag ein."
    (remedy (ownPetition (date 2025 3 3))),
  let t := {fraudTrigger with kind := .coercionCeased, startEvent := .occurred ⟨date 2023 3 1,0⟩}
  demo "THREAT-THREE-YEAR-PERIOD" "Der Antrag wegen Drohung ist während der Dreijahresfrist nach Ende der Zwangslage gestellt."
    (remedy (ownPetition (date 2026 3 1)) (ground .threat) calendar t),
  let p := filed "Vertreterin X" (.legalRepresentative key.first .yes .no .yes) (date 2025 4 10)
  let starts := {fraudTrigger with representativeAwareness := .occurred ⟨date 2024 6 8,0⟩, awarenessConcernsThisRepresentative := .yes}
  demo "REPRESENTATIVE-KNOWLEDGE" "Die Jahresfrist der gesetzlichen Vertreterin beginnt erst mit ihrer späteren Kenntnis."
    (remedy p (ground .fraud) calendar starts),
  let t := {fraudTrigger with kind := .discoveryOfError,startEvent := .occurred ⟨wedding.day.subDays 1,0⟩}
  demo "APPARENT-DISCOVERY-BEFORE-WEDDING" "Die Akte nennt einen Zeitpunkt vor der tatsächlichen Eheschließung als Entdeckung des Irrtums über gerade diese Eheschließung."
    (remedy (ownPetition (date 2023 8 1)) (ground .unawareOfWedding) calendar t),
  demo "FORCE-MAJEURE-SUSPENSION" "Die höherer Gewalt zugerechnete Hinderung liegt in den letzten sechs Monaten und ist kalendermäßig erfasst."
    (remedy (ownPetition (date 2025 3 5)) (ground .fraud) {calendar with force := [force]}),
  demo "REPRESENTATION-PROTECTION" "Der maßgebliche Wegfall des Schutzgrunds wegen fehlender Vertretung bestimmt einen späteren Mindestablauf."
    (remedy (ownPetition (date 2025 12 9)) (ground .fraud)
      {calendar with minimum := .afterLegalCapacityOrRepresentationRestored (date 2025 6 10) .yes .yes}),
  demo "RESTORED-CAPACITY" "Ein Ehegatte stellt innerhalb von sechs Monaten nach Wegfall seiner Geschäftsunfähigkeit selbst den Antrag, nachdem sein Vertreter die alte Frist versäumt hatte."
    (remedy (ownPetition (date 2025 7 31))),
  demo "ALREADY-DISSOLVED" "Die betreffende Ehe war beim geprüften Antrag bereits aufgelöst."
    (remedy (ownPetition (date 2025 3 1)) (ground .fraud) calendar fraudTrigger
      {extant with alreadyDissolvedWhenFiled := .yes})]

end Examples

def package : Package :=
  ⟨"marriage-annulment-procedure", "Antragsberechtigung und Fristen der Eheaufhebung (§§ 1316–1317 BGB)", Examples.cases⟩

end GermanLegalLean.BGB.MarriageAnnulmentProcedure
