import GermanLegalLean.Statutes.BGB.PartnershipFormationAndSeat

namespace GermanLegalLean.BGB.PartnershipDissolutionGrounds

open PartnershipFormationAndSeat (Company Ref Registration)
open PaidBusinessManagement (chronology fact gap ordered)
open PerformanceBreach (Occurrence)
open Obligations (Datum)

abbrev termSource := "bgb.729.1.1.1.expiration-of-the-agreed-term"
abbrev openingSource := "bgb.729.1.1.2.opening-of-insolvency-of-the-company"
abbrev terminationSource := "bgb.729.1.1.3.effective-termination-of-the-company"
abbrev resolutionSource := "bgb.729.1.1.4.effective-dissolution-resolution"
abbrev achievedSource := "bgb.729.2.1.achievement-of-the-company-purpose"
abbrev impossibleSource := "bgb.729.2.1.impossibility-of-the-company-purpose"
abbrev refusalSource := "bgb.729.3.1.1.final-insolvency-refusal-for-insufficient-assets"
abbrev deletionSource := "bgb.729.3.1.2.deletion-for-lack-of-assets"
abbrev protectedSource := "bgb.729.3.2.exception-for-partnership-with-natural-personal-liability"
abbrev agreedSource := "bgb.729.4.1.further-contractual-dissolution-grounds"

inductive Ground where
  | term | insolvencyOpening | termination | resolution | achievedPurpose | impossiblePurpose
  | finalRefusalWithoutAssets | registryDeletionWithoutAssets | contractual
  deriving BEq, Repr

def Ground.source : Ground → String
  | .term => termSource
  | .insolvencyOpening => openingSource
  | .termination => terminationSource
  | .resolution => resolutionSource
  | .achievedPurpose => achievedSource
  | .impossiblePurpose => impossibleSource
  | .finalRefusalWithoutAssets => refusalSource
  | .registryDeletionWithoutAssets => deletionSource
  | .contractual => agreedSource

structure GroundKey where
  company : Ref
  ground : Ground
  event : String
  time : Tick
  deriving BEq, Repr

/-- Jedes Tatbestandsereignis bleibt auf die rechtsfähige Gesellschaft und den
    tatsächlichen Vorgang bezogen. Ein Ereignis kann später bei § 734 referenziert werden. -/
structure CompanyEvent where
  company : Ref
  occurrence : Occurrence
  afterFormationAtSharedTime : Evidence := .unknown
  deriving Repr

def CompanyEvent.key (e : CompanyEvent) (g : Ground) : GroundKey :=
  ⟨e.company,g,e.occurrence.name,e.occurrence.atTime⟩

def CompanyEvent.appliesAt (e : CompanyEvent) (c : Company) (source label : String) : Guard := .all [
  .check "Maßgebliches Ereignis und rechtsfähige Gesellschaft sind eindeutig zusammen zugeordnet"
    (e.company == c.formation.ref && !e.occurrence.name.isEmpty),
  c.canHoldRightsAndDebts e.occurrence.atTime,
  e.occurrence.observed c.formation.asOf label [source],
  chronology source [c.formation.founded,e.occurrence],
  ordered source "Das konkret beurteilte Ereignis folgt auf die wirksame Gründung" c.formation.founded
    e.occurrence e.afterFormationAtSharedTime]

structure Expiration where
  endOfTerm : CompanyEvent
  contractTerm : String
  currentlyApplicableAgreedTermEndsWithThisEvent : Evidence := .unknown
  deriving Repr

def Expiration.effective (d : Expiration) (c : Company) : Guard := .all [
  d.endOfTerm.appliesAt c termSource "Ablauf der gesetzesbezogen ermittelten Dauer",
  .check "Die tatsächlich geltende befristende Vertragsbestimmung ist bezeichnet" !d.contractTerm.isEmpty,
  fact termSource "Diese Gesellschaft war für den aktuell wirksam vereinbarten Zeitraum eingegangen und dieser Zeitraum ist tatsächlich abgelaufen"
    d.currentlyApplicableAgreedTermEndsWithThisEvent]

structure Opening where
  opened : CompanyEvent
  court : String
  proceeding : String
  debtor : Ref
  actualEffectiveOpeningOfThisCompanyProceeding : Evidence := .unknown
  deriving Repr

def Opening.effective (d : Opening) (c : Company) : Guard := .all [
  d.opened.appliesAt c openingSource "Tatsächlich wirksame Eröffnung des konkret bezeichneten Insolvenzverfahrens",
  .check "Verfahren und Insolvenzgericht sind bezeichnet und betreffen gerade dieselbe Gesellschaft als Schuldnerin"
    (d.debtor == c.formation.ref && !d.court.isEmpty && !d.proceeding.isEmpty),
  fact openingSource "Das Insolvenzverfahren über das Vermögen dieser Gesellschaft ist tatsächlich wirksam eröffnet"
    d.actualEffectiveOpeningOfThisCompanyProceeding]

inductive TerminationTarget where
  | entireCompany | membership | unknown | disputed
  deriving Repr

structure Termination where
  effectiveAt : CompanyEvent
  declaration : String
  declarant : String
  target : TerminationTarget
  declarationLegallyOperativeForThisCompany : Evidence := .unknown
  deriving Repr

def Termination.effective (d : Termination) (c : Company) : Guard := .all [
  d.effectiveAt.appliesAt c terminationSource "Rechtlich wirksame Kündigung dieser Gesellschaft",
  .check "Konkrete Kündigung und erklärende Person sind bezeichnet" (!d.declaration.isEmpty && !d.declarant.isEmpty),
  (match d.target with
  | .entireCompany => .top
  | .membership => .check "Der erklärte Umfang betrifft die Auflösung der ganzen Gesellschaft" false
  | .unknown => gap terminationSource "Rechtlich ausgelegter Gegenstand der Kündigung"
  | .disputed => fact terminationSource "Kündigung der Gesellschaft oder nur einer Mitgliedschaft ist streitig" .disputed),
  fact terminationSource "Die Voraussetzungen der konkret einschlägigen Auflösungskündigung sind für den bezeichneten Vorgang geprüft"
    d.declarationLegallyOperativeForThisCompany]

structure Resolution where
  effect : CompanyEvent
  resolutionId : String
  adoptedResolutionSpecificallyDissolvesThisCompany : Evidence := .unknown
  deriving Repr

def Resolution.effective (d : Resolution) (c : Company) : Guard := .all [
  d.effect.appliesAt c resolutionSource "Wirksam zustande gekommener Auflösungsbeschluss",
  .check "Der konkrete Beschluss über die Auflösung ist bezeichnet" !d.resolutionId.isEmpty,
  fact resolutionSource "Der tatsächlich gefasste Beschluss hat die Auflösung dieser Gesellschaft zum Gegenstand und ist rechtlich wirksam"
    d.adoptedResolutionSpecificallyDissolvesThisCompany]

structure PurposeState where
  event : CompanyEvent
  activePurpose : String
  isActualGoverningPurposeAtEvent : Evidence := .unknown
  achieved : Evidence := .unknown
  impossible : Evidence := .unknown
  deriving Repr

def PurposeState.check (p : PurposeState) (c : Company) (achieved : Bool) : Guard :=
  let s := if achieved then achievedSource else impossibleSource
  .all [p.event.appliesAt c s "Rechtlich beurteilter Stand der Zweckerreichung",
    .check "Der zu beurteilende Zweck ist konkret bezeichnet" !p.activePurpose.isEmpty,
    fact s "Dieser Zweck ist genau der für diese Gesellschaft zur maßgeblichen Zeit geltende verbindliche Zweck" p.isActualGoverningPurposeAtEvent,
    if p.achieved == .yes && p.impossible == .yes then
      fact s "Die beiden Feststellungen attestieren für denselben Zweck und Zeitpunkt gleichzeitig Erfüllung und Unmöglichkeit seiner Erfüllung"
        .disputed
    else if achieved then fact s "Der Zweck ist beim konkret festgestellten Vorgang erreicht" p.achieved
    else fact s "Die Erreichung des Zwecks ist im konkret festgestellten Vorgang unmöglich geworden" p.impossible]

inductive Nature where
  | naturalPerson | legalEntity | capablePartnership (company : Ref)
  | unknown | disputed
  deriving Repr

structure Member where
  name : String
  nature : Nature
  legalMembershipAtReference : Evidence := .unknown
  personalLiabilityInThisRole : Evidence := .unknown
  deriving Repr

structure Roster where
  holder : Ref
  reference : Tick
  members : List Member
  listCompleteAtReference : Evidence := .unknown
  deriving Repr

private def memberScope (m : Member) (source : String) : Guard :=
  if m.name.isEmpty then gap source "Persönlich haftender Gesellschafter ist noch keiner Person eindeutig zugeordnet"
  else .all [fact source "Das Mitglied gehört zum bezeichneten Gesellschaftsbestand unmittelbar beim maßgeblichen Ereignis"
      m.legalMembershipAtReference,
    fact source "Dieses nachgewiesene Mitglied haftet in der bezeichneten Rolle persönlich"
      m.personalLiabilityInThisRole]

def Roster.associated (r : Roster) (which : Ref) (time : Tick) (source : String) : Guard :=
  if r.holder != which || r.reference != time then gap source "Ein Mitgliederbestand genau dieser Gesellschaft und für diesen Rechtszeitpunkt fehlt"
  else if which.company.isEmpty || which.agreement.isEmpty then gap source "Die Gesellschaft ist noch nicht eindeutig bezeichnet"
  else .top

private def Roster.noOtherEligibleMember (r : Roster) (source : String) : Guard :=
  if r.listCompleteAtReference == .disputed then
    fact source "Vollständigkeit des Gesellschafterbestands ist streitig" .disputed
  else if r.listCompleteAtReference == .yes && 2 ≤ r.members.length &&
      PartnershipFormationAndSeat.distinctPeople (r.members.map (·.name)) then .bottom
  else gap source "Der vollständige Bestand eindeutiger Gesellschafter mit möglicher persönlicher Haftung ist noch nicht belegt"

private def Roster.hasQualifiedMember (r : Roster) (source : String) (condition : Member → Guard) : Guard :=
  let qualifying := r.members.map fun m =>
    if !m.name.isEmpty && ((r.members.filter (·.name == m.name)).length > 1) then
      fact source s!"Mehrere Akten führen {m.name} als denselben Gesellschafter im selben Bestand" .disputed
    else condition m
  .any (qualifying ++ [r.noOtherEligibleMember source])

def Member.naturalLiability (m : Member) (source : String) : Guard := .all [memberScope m source,
  match m.nature with
  | .naturalPerson => .top
  | .legalEntity | .capablePartnership _ => .bottom
  | .unknown => gap source "Rechtsnatur dieses persönlich haftenden Gesellschafters"
  | .disputed => fact source "Einordnung dieser Person als natürlicher oder anderer Rechtsträger ist streitig" .disputed]

def Roster.directNatural (r : Roster) (which : Ref) (time : Tick) (source : String) : Guard := .all [
  r.associated which time source,
  r.hasQualifiedMember source (·.naturalLiability source)]

structure PartnerStructure where
  outer : Roster
  partnerRosters : List Roster := []
  deriving Repr

def PartnerStructure.namedNatural (p : PartnerStructure) (which : Ref) (time : Tick) (source : String) : Guard :=
  p.outer.directNatural which time source

def PartnerStructure.lookThrough (p : PartnerStructure) (m : Member) (time : Tick) : Guard :=
  let s := protectedSource
  .all [memberScope m s,
    match m.nature with
    | .naturalPerson | .legalEntity => .bottom
    | .capablePartnership ref =>
      if ref.company != m.name || ref == p.outer.holder || ref.agreement.isEmpty then
        gap s "Eine rechtsfähige Personengesellschaft ist noch nicht genau diesem persönlich haftenden Gesellschafter zugeordnet"
      else match p.partnerRosters.filter (fun r => r.holder == ref && r.reference == time) with
      | [] => gap s "Mitgliederbestand der konkret beteiligten rechtsfähigen Personengesellschaft am maßgeblichen Zeitpunkt"
      | [r] => r.directNatural ref time s
      | _ => fact s "Mehrere Mitgliederbestände werden für dieselbe Beteiligung und denselben Zeitpunkt behauptet" .disputed
    | .unknown => gap s "Rechtsfähigkeit und Form der auf mögliche natürliche Gesellschafter zu prüfenden Beteiligung"
    | .disputed => fact s "Form der persönlich haftenden Gesellschafterin ist streitig" .disputed]

def PartnerStructure.protectedIntermediate (p : PartnerStructure) (which : Ref) (time : Tick) : Guard := .all [
  p.outer.associated which time protectedSource,
  p.outer.hasQualifiedMember protectedSource (fun m => p.lookThrough m time)]

def PartnerStructure.appliesToSpecialRoutes (p : PartnerStructure) (which : Ref) (time : Tick)
    (source : String) : Guard := .all [
  p.outer.associated which time source,
  .deny (p.namedNatural which time source),.deny (p.protectedIntermediate which time)]

structure InsufficientAssets where
  defeatedAt : CompanyEvent
  orderTitled : String
  proceeding : String
  court : String
  debtor : Ref
  finality : CompanyEvent
  refusalWasSpecificallyForCostsNotCovered : Evidence := .unknown
  noAdvanceOrStundungLegallyPreventedRefusal : Evidence := .unknown
  hasBindingForceAsThatDecision : Evidence := .unknown
  afterDecisionAtSharedTime : Evidence := .unknown
  expectedAssetsWouldNotCoverProceduralCosts : Evidence := .unknown
  deriving Repr

def InsufficientAssets.decision (d : InsufficientAssets) (c : Company) : Guard := .all [
  d.defeatedAt.appliesAt c refusalSource "Beschluss über die Ablehnung der Eröffnung",
  .check "Beschluss, Insolvenzverfahren und Gericht sind klar bezeichnet und betreffen diese Gesellschaft"
    (!d.orderTitled.isEmpty && !d.proceeding.isEmpty && !d.court.isEmpty && d.debtor == c.formation.ref),
  fact refusalSource "Die gerichtliche Entscheidung bezeichnet mangelnde Masse als Grund der Ablehnung"
    d.refusalWasSpecificallyForCostsNotCovered]

/-- Prüfung des § 26 InsO, gesondert von der Wirkung eines bindenden Beschlusses. -/
def InsufficientAssets.refusalPrerequisites (d : InsufficientAssets) (c : Company) : Guard := .all [
  d.decision c,
  fact refusalSource "Das Vermögen deckt im konkreten Verfahren voraussichtlich nicht die gesetzlichen Insolvenzverfahrenskosten"
    d.expectedAssetsWouldNotCoverProceduralCosts,
  fact refusalSource "Ausreichender Vorschuss oder gesetzliche Stundung stehen der Ablehnung mangels Masse im Einzelfall nicht entgegen"
    d.noAdvanceOrStundungLegallyPreventedRefusal]

def InsufficientAssets.finalRefusal (d : InsufficientAssets) (c : Company) : Guard := .all [
  d.decision c,
  d.finality.appliesAt c refusalSource "Rechtskraft des konkreten Ablehnungsbeschlusses",
  (if d.defeatedAt.occurrence.established == .yes && d.finality.occurrence.established == .yes &&
       d.hasBindingForceAsThatDecision == .yes && d.finality.occurrence.atTime < d.defeatedAt.occurrence.atTime then
    fact refusalSource "Der als rechtskräftig bezeichnete Zeitpunkt liegt vor dem positiv belegten Beschluss" .disputed
  else PartnershipFormationAndSeat.followsOrSameEvent refusalSource
    "Rechtskraft tritt beim Beschluss oder danach ein" d.defeatedAt.occurrence d.finality.occurrence d.afterDecisionAtSharedTime),
  fact refusalSource "Bestätigte Rechtskraft betrifft genau diesen Ablehnungsbeschluss über das Vermögen der Gesellschaft"
    d.hasBindingForceAsThatDecision]

def InsufficientAssets.dissolves (d : InsufficientAssets) (p : PartnerStructure) (c : Company) : Guard := .all [
  d.finalRefusal c, p.appliesToSpecialRoutes c.formation.ref d.finality.occurrence.atTime refusalSource]

structure ShareholderAssets where
  participant : String
  lacksAssetsUnderRegisterTest : Evidence := .unknown
  deriving Repr

structure AssetlessRecord where
  company : Ref
  assessedAt : Tick
  actuallyLacksAssetsUnderRegisterTest : Evidence := .unknown
  members : List ShareholderAssets := []
  deriving Repr

def AssetlessRecord.forPersonalMembers (r : AssetlessRecord) (p : PartnerStructure) (time : Tick) : Guard :=
  let s := deletionSource
  .all [p.outer.associated r.company time s,
    .check "Vermögensprüfung ist für den Löschungszeitpunkt festgestellt" (r.assessedAt == time),
    fact s "Vermögenslosigkeit der Gesellschaft gemessen an § 394 FamFG ist rechtlich festgestellt"
      r.actuallyLacksAssetsUnderRegisterTest,
    fact s "Die geprüfte Mitgliederliste umfasst sämtliche zum Ereignis persönlich haftenden Personen" p.outer.listCompleteAtReference,
    (if 2 ≤ p.outer.members.length && PartnershipFormationAndSeat.distinctPeople (p.outer.members.map (·.name)) then .top
     else gap s "Die für den § 394-FamFG-Befund erforderliche, eindeutig bezeichnete Liste aller Mitglieder fehlt"),
    .all (p.outer.members.map fun m =>
      if m.personalLiabilityInThisRole == .no || m.legalMembershipAtReference == .no then .top
      else .all [memberScope m s,
        match r.members.filter (·.participant == m.name) with
        | [] => gap s s!"Vermögensfrage des konkret persönlich haftenden Gesellschafters {m.name} ist geprüft"
        | [entry] => fact s s!"Auch bei {m.name} liegen die gesetzlichen Voraussetzungen der Vermögenslosigkeit vor"
            entry.lacksAssetsUnderRegisterTest
        | _ => fact s s!"Mehrfache Vermögensakten für dieselbe Person {m.name} sind streitig" .disputed])]

structure Deletion where
  erased : CompanyEvent
  priorEntry : Registration
  deletingCourt : String
  erasureOrder : String
  effectiveDeletionForLackOfAssets : Evidence := .unknown
  sameEntryWasActuallyDeleted : Evidence := .unknown
  afterPriorEntryAtSharedTime : Evidence := .unknown
  assets : Datum AssetlessRecord := .unknown
  deriving Repr

def Deletion.effective (d : Deletion) (c : Company) : Guard := .all [
  d.erased.appliesAt c deletionSource "Rechtlich vollzogene Löschung wegen Vermögenslosigkeit",
  d.priorEntry.identified c.formation .society deletionSource,
  .check "Löschung betrifft dasselbe Gesellschaftsregister und zuständige Gericht" (!d.erasureOrder.isEmpty &&
    d.deletingCourt == d.priorEntry.court),
  ordered deletionSource "Die tatsächliche Löschung folgt der bisherigen Eintragung" d.priorEntry.entered
    d.erased.occurrence d.afterPriorEntryAtSharedTime,
  fact deletionSource "Gelöscht wurde genau der bisherige Eintrag dieser Gesellschaft" d.sameEntryWasActuallyDeleted,
  fact deletionSource "Die Löschung wurde rechtlich wirksam gerade wegen Vermögenslosigkeit nach § 394 FamFG vollzogen"
    d.effectiveDeletionForLackOfAssets]

def Deletion.assetPrerequisites (d : Deletion) (p : PartnerStructure) (c : Company) : Guard :=
  d.assets.checked "Für § 394 Abs. 4 FamFG erforderliche Vermögensprüfung" [deletionSource] fun a =>
    .all [(if a.company == c.formation.ref then .top else gap deletionSource "Vermögensakte für genau diese Gesellschaft ist nicht verfügbar"),
      a.forPersonalMembers p d.erased.occurrence.atTime]

def Deletion.dissolves (d : Deletion) (p : PartnerStructure) (c : Company) : Guard := .all [
  d.effective c,p.appliesToSpecialRoutes c.formation.ref d.erased.occurrence.atTime deletionSource]

inductive ContractCause where
  | death (member : String) (membershipAtDeath : Evidence)
  | memberInsolvency (member : String) (membershipAtOpening : Evidence)
  | memberPrivateCreditorTermination (member creditor : String) (membershipAtTermination : Evidence)
  | other (identifiedEventCoveredByClause : String)
  deriving Repr

structure AdditionalGround where
  event : CompanyEvent
  contractIdentifyingBindingClause : String
  cause : ContractCause
  legallyAgreedDissolutionForThisEvent : Evidence := .unknown
  exactEventEstablishesTheAgreedCircumstance : Evidence := .unknown
  deriving Repr

def AdditionalGround.effective (d : AdditionalGround) (c : Company) : Guard := .all [
  d.event.appliesAt c agreedSource "Tatsächlich eingetretener vertraglich bestimmter Auflösungsgrund",
  .check "Für genau dieses Ereignis ist eine auf Auflösung gerichtete Regelung im Gesellschaftsvertrag identifiziert"
    !d.contractIdentifyingBindingClause.isEmpty,
  fact agreedSource "Die konkret bezeichnete wirksame Abrede knüpft die Auflösung der Gesellschaft an diesen zusätzlichen Grund"
    d.legallyAgreedDissolutionForThisEvent,
  fact agreedSource "Der tatsächliche Vorgang entspricht genau dem bezeichneten zusätzlichen Auflösungsgrund"
    d.exactEventEstablishesTheAgreedCircumstance,
  match d.cause with
  | .death member e | .memberInsolvency member e => .all [
    .check "Betroffener Gesellschafter ist individuell bezeichnet" !member.isEmpty,
    fact agreedSource "Person ist im maßgeblichen Moment für genau diese Gesellschaft als Gesellschafter bestimmt" e]
  | .memberPrivateCreditorTermination member creditor e => .all [
    .check "Genau der Gesellschafter und sein zugeordneter Privatgläubiger sind gesondert bezeichnet"
      (!member.isEmpty && !creditor.isEmpty && member != creditor),
    fact agreedSource "Im geklärten Zeitpunkt war die von der Kündigung betroffene Person Gesellschafter" e]
  | .other description => .check "Individuell vereinbarter weiterer Grund ist bezeichnet" !description.isEmpty]

inductive GroundEvidence where
  | expiration (data : Expiration)
  | opening (data : Opening)
  | termination (data : Termination)
  | resolution (data : Resolution)
  | purposeAchieved (data : PurposeState)
  | purposeImpossible (data : PurposeState)
  | finalRefusal (data : InsufficientAssets) (participants : PartnerStructure)
  | deletion (data : Deletion) (participants : PartnerStructure)
  | additional (data : AdditionalGround)
  deriving Repr

def GroundEvidence.key : GroundEvidence → GroundKey
  | .expiration d => d.endOfTerm.key .term
  | .opening d => d.opened.key .insolvencyOpening
  | .termination d => d.effectiveAt.key .termination
  | .resolution d => d.effect.key .resolution
  | .purposeAchieved d => d.event.key .achievedPurpose
  | .purposeImpossible d => d.event.key .impossiblePurpose
  | .finalRefusal d _ => d.finality.key .finalRefusalWithoutAssets
  | .deletion d _ => d.erased.key .registryDeletionWithoutAssets
  | .additional d => d.event.key .contractual

def GroundEvidence.conditions (d : GroundEvidence) (c : Company) : Guard :=
  match d with
  | .expiration x => x.effective c
  | .opening x => x.effective c
  | .termination x => x.effective c
  | .resolution x => x.effective c
  | .purposeAchieved x => x.check c true
  | .purposeImpossible x => x.check c false
  | .finalRefusal x p => x.dissolves p c
  | .deletion x p => x.dissolves p c
  | .additional x => x.effective c

/-- Refusal and deletion have their own facts. This exception report does not claim that there
    was no dissolution on a separate, independently established ground. -/
def GroundEvidence.exception (d : GroundEvidence) (c : Company) : Guard :=
  match d with
  | .finalRefusal x p => .all [x.finalRefusal c,
      .deny (p.namedNatural c.formation.ref x.finality.occurrence.atTime refusalSource),
      p.protectedIntermediate c.formation.ref x.finality.occurrence.atTime]
  | .deletion x p => .all [x.effective c,
      .deny (p.namedNatural c.formation.ref x.erased.occurrence.atTime deletionSource),
      p.protectedIntermediate c.formation.ref x.erased.occurrence.atTime]
  | _ => .bottom

structure EstablishedGround where
  id : GroundKey
  conditions : Guard
  deriving Repr

def EstablishedGround.time (d : EstablishedGround) : Option Tick :=
  if d.conditions.established then some d.id.time else none

def GroundEvidence.evaluate (d : GroundEvidence) (c : Company) : EstablishedGround := ⟨d.key,d.conditions c⟩

theorem EstablishedGround.dated_requires_semantic_conditions (d : EstablishedGround) (aTime : Tick)
    (selected : d.time = some aTime) : d.conditions.Holds true := by
  apply (Guard.established_iff _ _).mp
  cases g : d.conditions.established with
  | false => simp [EstablishedGround.time, g] at selected
  | true => rfl

end GermanLegalLean.BGB.PartnershipDissolutionGrounds
