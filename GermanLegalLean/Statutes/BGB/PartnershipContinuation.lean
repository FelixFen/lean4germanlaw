import GermanLegalLean.Statutes.BGB.PartnershipDissolutionRegister

namespace GermanLegalLean.BGB.PartnershipContinuation

open PartnershipFormationAndSeat (Company Ref Registration)
open PartnershipDissolutionGrounds (Ground GroundKey)
open PartnershipDissolutionRegister (Dissolution FilingRecord FilingSubject)
open PartnershipQualifiedResolutions (Motion Regime continuanceVoteSource)
open PaidBusinessManagement (chronology fact gap ordered)
open PerformanceBreach (Occurrence)

abbrev continuationSource := "bgb.734.1.1.continuation-resolution-after-elimination-of-dissolution-ground"
abbrev filingSource := "bgb.734.3.1.all-partners-file-if-the-company-was-registered-before-dissolution"

inductive RemovalKind where
  | newBusinessPurpose (description : String)
  | insolvencyEnded (court proceeding : String)
  | importantGroundRemoved (initialGround : String)
  | otherLegallyEstablishedRemoval (description : String)
  deriving Repr

def RemovalKind.fits (kind : RemovalKind) (cause : Ground) : Bool :=
  match kind,cause with
  | .newBusinessPurpose description,.achievedPurpose | .newBusinessPurpose description,.impossiblePurpose => !description.isEmpty
  | .insolvencyEnded court proceeding,.insolvencyOpening => !court.isEmpty && !proceeding.isEmpty
  | .importantGroundRemoved description,.termination => !description.isEmpty
  | .otherLegallyEstablishedRemoval description,_ => !description.isEmpty
  | _,_ => false

def RemovalKind.matchesBasis (kind : RemovalKind) (evidence : PartnershipDissolutionRegister.Basis) : Guard :=
  match kind,evidence with
  | .insolvencyEnded court procedure,.externalFacts (.opening first) =>
    .check "Eingestelltes oder aufgehobenes Insolvenzverfahren ist exakt das Verfahren, dessen Eröffnung diese Auflösung bewirkte"
      (court == first.court && procedure == first.proceeding)
  | .insolvencyEnded _ _,_ => gap continuationSource "Eröffnetes Verfahren am konkreten ursprünglichen Auflösungsereignis ist nicht bestimmt"
  | .importantGroundRemoved namedReason,.notice _ right =>
    .check "Die Beseitigung betrifft genau den wichtigen Grund der konkret ausgeübten Kündigung" (namedReason == right.key.occurrence)
  | _,_ => .top

inductive Removal where
  | byContinuationVote (cause : GroundKey) (exactResolution : String) (lawAppliesToThisSituation : Evidence)
  | withNewPurposeInContinuation (cause : GroundKey) (exactResolution resolutionEvent newPurpose : String)
      (sameActualDecisionValidlyChangesPurposeAndContinues : Evidence)
  | independent (cause : GroundKey) (occurred : Occurrence) (kind : RemovalKind)
      (legallyRemovesExactlyThisCause : Evidence) (afterDissolutionAtSharedTime : Evidence) (alreadyRemovedAtSharedTime : Evidence)
  deriving Repr

def Removal.key : Removal → GroundKey
  | .byContinuationVote cause _ _ | .withNewPurposeInContinuation cause _ _ _ _ | .independent cause _ _ _ _ _ => cause

def Removal.event (r : Removal) (m : Motion) : Occurrence :=
  match r with
  | .byContinuationVote _ _ _ | .withNewPurposeInContinuation _ _ _ _ _ => m.vote.adopted
  | .independent _ moment _ _ _ _ => moment

def Removal.clears (r : Removal) (evidence : PartnershipDissolutionRegister.Basis) (d : Dissolution) (m : Motion) : Guard :=
  let cause := (evidence.evaluate d.company).id
  let s := continuationSource
  .all [
    .check "Beseitigung betrifft gerade denselben Auflösungsgrund" (r.key == cause && cause.company == d.company.formation.ref),
    match r with
    | .byContinuationVote _ expected law => .all [
      .check "Ein Fortsetzungsbeschluss kann den Zeitablauf oder den früheren Auflösungsbeschluss beseitigen und ist genau hier zugeordnet"
        (expected == m.vote.motion && (cause.ground == .term || cause.ground == .resolution)),
      fact s "Nach konkreter rechtlicher Beurteilung können die Gesellschafter diesen Grund durch genau diesen Fortsetzungsbeschluss beseitigen" law]
    | .withNewPurposeInContinuation _ expected occurrence purpose valid => .all [
      .check "Der kombinierte Beschluss über neue Zweckbestimmung und Fortsetzung ist inhaltlich und zeitlich genau bestimmt"
        (expected == m.vote.motion && occurrence == m.vote.adopted.name && !purpose.isEmpty &&
          (cause.ground == .achievedPurpose || cause.ground == .impossiblePurpose)),
      fact s "Genau dieser tatsächlich gefasste Beschluss enthält eine wirksame Neufestlegung des Gesellschaftszwecks zusammen mit der Fortsetzung"
        valid]
    | .independent id moment kind fully later already => .all [
      .check "Bezeichneter Beseitigungsvorgang und Art sind dem konkreten Grund zugeordnet"
        (!moment.name.isEmpty && kind.fits cause.ground),
      moment.observed d.company.formation.asOf "Tatsächlich eingetretene Beseitigung des konkreten Auflösungsgrunds" [s],
      kind.matchesBasis evidence,
      fact s "Diese tatsächliche Änderung beseitigt den konkreten Auflösungsgrund rechtlich im erforderlichen Umfang" fully,
      ordered s "Dieser Auflösungsgrund ist nach seinem besonderen Eintritt beseitigt worden" ⟨id.event,id.time,.yes⟩ moment later,
      ordered s "Der konkrete Auflösungsgrund war bei der Fortsetzungsentscheidung bereits beseitigt" moment m.vote.adopted already]]

structure FurtherGround where
  evidence : PartnershipDissolutionRegister.Basis
  actuallyStillLegallyRelevantForTheContinuation : Evidence := .unknown
  deriving Repr

structure Review where
  dissolution : Dissolution
  continuation : Motion
  vote : Regime
  relevantFurtherGrounds : List FurtherGround
  grounds : List Removal
  allPotentiallyOperativeGroundsForThisContinuationAreDetermined : Evidence := .unknown
  stillExistsInLiquidationAtTheDecision : Evidence := .unknown
  afterDissolutionAtSharedTime : Evidence := .unknown
  deriving Repr

def Review.relevantBases (r : Review) : List PartnershipDissolutionRegister.Basis :=
  r.dissolution.evidence :: (r.relevantFurtherGrounds.filter (·.actuallyStillLegallyRelevantForTheContinuation == .yes) |>.map (·.evidence))

def Review.removalFor (r : Review) (cause : GroundKey) : Guard :=
  match r.grounds.filter (·.key == cause),r.relevantBases.filter (fun p => (p.evaluate r.dissolution.company).id == cause) with
  | [],_ => gap continuationSource "Beseitigung gerade dieses Auflösungsgrunds ist noch nicht rechtlich festgestellt"
  | [chosen],[evidence] => chosen.clears evidence r.dissolution r.continuation
  | _,_ => fact continuationSource "Mehrere ungeklärte Ursprungs- oder Beseitigungsakten für denselben Auflösungsgrund" .disputed

def Review.knownGroundKeys (r : Review) : List GroundKey :=
  r.relevantBases.map (fun p => (p.evaluate r.dissolution.company).id)

def Review.cleared (r : Review) : Guard :=
  let s := continuationSource
  let subject := r.dissolution
  let vote := r.continuation.vote.adopted
  let keys := r.knownGroundKeys
  let relevantRemovals := r.grounds.filter (fun x => keys.contains x.key)
  .all [
    fact s "Alle Auflösungsgründe, die sich im Zeitpunkt der Fortsetzung noch rechtlich auswirken, sind für diese Gesellschaft bereits festgestellt"
      r.allPotentiallyOperativeGroundsForThisContinuationAreDetermined,
    .all (r.relevantFurtherGrounds.map fun x =>
      match x.actuallyStillLegallyRelevantForTheContinuation with
      | .no => .top
      | .yes => let cause := x.evidence.evaluate subject.company
        .all [cause.conditions,.check "Zusätzlich zu berücksichtigender Grund liegt spätestens bei der Fortsetzung vor" (cause.id.time ≤ vote.atTime)]
      | .unknown => gap s "Ob der weitere benannte Auflösungsgrund im Zeitpunkt der Fortsetzung noch entgegensteht"
      | .disputed => fact s "Rechtliche Zuordnung des weiteren konkret benannten Auflösungsgrunds streitig" .disputed),
    chronology s (subject.company.formation.founded :: vote :: (keys.map (fun key => ⟨key.event,key.time,.yes⟩) ++
      relevantRemovals.map (·.event r.continuation))),
    .all (keys.eraseDups.map r.removalFor)]

def Review.canContinue (r : Review) : Guard := .all [
  r.dissolution.effect continuationSource,
  fact continuationSource "Die aufgelöste Gesellschaft ist bei der konkret beurteilten Entscheidung noch nicht vollbeendet"
    r.stillExistsInLiquidationAtTheDecision,
  ordered continuationSource "Die konkret zugeordnete Fortsetzungsentscheidung wird nach Auflösung getroffen"
    r.dissolution.occurrence r.continuation.vote.adopted r.afterDissolutionAtSharedTime,
  r.cleared]

def Review.continued (r : Review) : Guard := .all [r.canContinue,r.continuation.adopted r.dissolution.company .continuation r.vote]

def Review.continuedAt (r : Review) : Option Tick :=
  if r.continued.established then some r.continuation.vote.adopted.atTime else none

inductive PriorRegistration where
  | recorded (registration : Registration) (validImmediatelyBeforeTheDissolution : Evidence)
      (entryPrecedesDissolutionAtSharedTime : Evidence)
  | absent (forDissolution : GroundKey) (noEntryBeforeThisDissolutionChecked : Evidence)
  | unknown | disputed
  deriving Repr

def PriorRegistration.beforeDissolution (p : PriorRegistration) (d : Dissolution) : Guard :=
  match p with
  | .recorded entry stillValid sameMoment =>
    let earlier := entry.identified d.company.formation .society filingSource
    if !earlier.established then
      if earlier.established false then gap filingSource "Der vorgelegte mangelhafte Registerbeleg entscheidet den historischen Registerbestand nicht"
      else earlier
    else if d.key.time < entry.entered.atTime then
      if stillValid == .yes && entry.noPriorEffectiveEntry == .yes then
        fact filingSource "Erste Eintragung liegt nach der Auflösung, obwohl gerade ihr rechtlicher Bestand vor der Auflösung behauptet wird" .disputed
      else if entry.noPriorEffectiveEntry == .yes then .deny (fact filingSource "Erste Eintragung erfolgte erst nach der Auflösung" .yes)
      else gap filingSource "Vorhandener späterer Eintrag entscheidet den älteren Registerbestand nicht"
    else .all [earlier,
      chronology filingSource [d.company.formation.founded,entry.entered,d.occurrence],
      ordered filingSource "Genau diese Eintragung ging der Auflösung voraus" entry.entered d.occurrence sameMoment,
      fact filingSource "Die konkret belegte frühere Eintragung gilt registerrechtlich unmittelbar vor der Auflösung" stillValid]
  | .absent cause established =>
    if cause != d.key then gap filingSource "Fehlender Eintrag wurde für einen anderen Vorgang geprüft"
    else if established == .yes then .deny (fact filingSource "Vor dieser Auflösung war die Gesellschaft nach geprüfter Akte nicht im Gesellschaftsregister eingetragen" .yes)
    else if established == .disputed then fact filingSource "Historischer Registerbestand der Gesellschaft ist streitig" .disputed
    else gap filingSource "Eintragung der Gesellschaft vor der konkreten Auflösung bleibt zu klären"
  | .unknown => gap filingSource "Der Registerstand dieser Gesellschaft vor der Auflösung ist offen"
  | .disputed => fact filingSource "Der Registerstand dieser Gesellschaft vor der Auflösung ist streitig" .disputed

def Review.filingOwed (r : Review) (prior : PriorRegistration) : Guard := .all [
  r.continued,prior.beforeDissolution r.dissolution]

def Review.filingScope (r : Review) : FilingSubject :=
  let vote := r.continuation.vote
  .continuation r.dissolution.key vote.motion vote.adopted.name vote.adopted.atTime

def Review.filed (r : Review) (prior : PriorRegistration) (application : FilingRecord) : Guard := .all [
  r.filingOwed prior,
  match prior with
  | .recorded entry _ _ => .all [
    entry.activeAt r.dissolution.company.formation .society application.act.atTime filingSource,
    application.counts r.filingScope r.dissolution.company entry.court r.continuation.vote.adopted filingSource false]
  | _ => gap filingSource "Für den Vollzug der Anmeldung fehlt der bestimmte frühere Gesellschaftsregisterdatensatz"]

end GermanLegalLean.BGB.PartnershipContinuation
