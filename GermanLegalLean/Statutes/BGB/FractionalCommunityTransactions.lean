import GermanLegalLean.Statutes.BGB.FractionalCommunityManagement

namespace GermanLegalLean.BGB.FractionalCommunityTransactions

open FractionalCommunity
open OwnershipProtectionAndCoownership (CoownerTerm ExactUntil FractionalOwnership SuccessionKind)
open Obligations (Datum)
open PerformanceBreach (Occurrence)
open Std.Internal (Rat mkRat)
open SuretyAgreement (fact gap)

abbrev bindingSource := "bgb.746.1.management_and_use_arrangement_works_for_and_against_particular_successors"
abbrev landSource := OwnershipProtectionAndCoownership.successorTermsSource
abbrev individualSource := "bgb.747.1.individual_participant_can_dispose_of_own_share"
abbrev wholeSource := "bgb.747.2.participants_can_only_dispose_of_the_whole_jointly"
abbrev costsSource := "bgb.748.1.burdens_and_costs_are_shared_proportionally_among_participants"

inductive EffectDirection where
  | forSuccessor | againstSuccessor
  deriving BEq, Repr

inductive EstateConnection where
  | separateRight (landOwnershipRestrictionExcluded : Evidence)
  | coownedLand (registryFile : CoownerTerm)
  | unknown | disputed
  deriving Repr

structure ManagementSuccession where
  previous : Community
  following : Community
  predecessor : String
  successor : String
  retainedShare : String
  transfer : Occurrence
  kind : SuccessionKind
  transfersThisShare : Evidence := .unknown
  arrangement : Occurrence
  arrangementCommunity : CommunityKey
  establishesManagementOrUse : Evidence := .unknown
  legallyMadeByTheParticipants : Evidence := .unknown
  validDuring : ExactUntil := .unknown
  estateConnection : EstateConnection := .unknown
  deriving Repr

def ManagementSuccession.core (file : ManagementSuccession) (prior next : StatutoryReview) : Guard :=
  .all [prior.fractionalRegime file.previous .succession, next.fractionalRegime file.following .succession,
    .check "Fortgeführtes Recht, Gegenstand und bestimmter Anteil stimmen überein"
      (file.previous.key == file.following.key && file.arrangementCommunity == file.previous.key &&
        !file.retainedShare.isEmpty && file.predecessor != file.successor),
    file.previous.membership file.predecessor bindingSource,
    file.following.membership file.successor bindingSource,
    file.previous.identifiedShare file.predecessor file.retainedShare bindingSource,
    file.following.identifiedShare file.successor file.retainedShare bindingSource,
    .check "Die bestimmten Erklärungen und der Anteilsübergang sind zeitlich geordnet"
      (!file.transfer.name.isEmpty && !file.arrangement.name.isEmpty && file.transfer.name != file.arrangement.name &&
        file.previous.asOf < file.transfer.atTime && file.arrangement.atTime ≤ file.transfer.atTime),
    file.transfer.observed file.following.asOf "Übergang des konkreten Anteils" [bindingSource],
    file.arrangement.observed file.transfer.atTime "Getroffene Regelung" [bindingSource],
    fact bindingSource "Sondernachfolge in genau diesen Anteil" file.transfersThisShare,
    fact bindingSource "Der nachgewiesene Übergang ist eine Sondernachfolge" file.kind.isParticular,
    fact bindingSource "Die bezeichnete Bestimmung regelt Verwaltung oder Benutzung dieses Gegenstands"
      file.establishesManagementOrUse,
    fact bindingSource "Die Teilhaber haben die bezeichnete Bestimmung rechtlich wirksam getroffen"
      file.legallyMadeByTheParticipants,
    file.validDuring.covers file.following.asOf "Geltungszeit derselben Bestimmung" bindingSource]

def ManagementSuccession.adverseLandGuard (file : ManagementSuccession) : Guard :=
  match file.estateConnection with
  | .separateRight excluded =>
    let notLand := match file.previous.title with
      | .jointlyHeldRight _ => .top
      | .coownership known => .deny (known.thing.isKind .land landSource)
    .all [notLand, fact landSource "Diese Sondernachfolge betrifft keinen unter § 1010 Abs. 1 fallenden Grundstücksmiteigentumsanteil"
      excluded]
  | .coownedLand record =>
    let transfer := record.succession
    let sameTitle := match file.previous.title with
      | .jointlyHeldRight _ => .bottom
      | .coownership previous => .all [previous.thing.isKind .land landSource,
          previous.shareGuard file.predecessor file.retainedShare landSource]
    .all [sameTitle, .check "Grundbuch und einzelne Verwaltungs- oder Benutzungsbestimmung betreffen dieselbe Sondernachfolge"
        (transfer.parcel == file.previous.key.subject && transfer.share == file.retainedShare &&
          transfer.predecessor == file.predecessor && transfer.successor == file.successor &&
          transfer.previous.asOf == file.previous.asOf &&
          transfer.transfer.name == file.transfer.name && transfer.transfer.atTime == file.transfer.atTime &&
          record.occurrence.name == file.arrangement.name && record.occurrence.atTime == file.arrangement.atTime &&
          (match record.kind with | .administrationOrUse => true | _ => false)),
      record.scope,
      record.enteredAt file.transfer.atTime landSource]
  | .unknown => gap landSource "Ob ein Grundstücksmiteigentumsanteil und ein Grundbucherfordernis betroffen sind"
  | .disputed => fact landSource "Einordnung der Grundstückssondernachfolge ist streitig" .disputed

def ManagementSuccession.effect (file : ManagementSuccession) (prior next : StatutoryReview)
    (direction : EffectDirection) : Guard :=
  .all [file.core prior next,
    match direction with
    | .forSuccessor => .top
    | .againstSuccessor => file.adverseLandGuard]

structure ShareDisposition where
  key : CommunityKey
  atTime : Tick
  proposedBy : String
  disposition : String
  affectedShare : String
  belongsToProposer : Evidence := .unknown
  deriving Repr

def ShareDisposition.authority (file : ShareDisposition) (community : Community) (regime : StatutoryReview) : Guard :=
  .all [regime.fractionalRegime community .disposal,
    .check "Die bezeichnete Verfügung betrifft einen bestimmten Anteil und einen bestimmten Teilhaber"
      (file.key == community.key && file.atTime == community.asOf && !file.disposition.isEmpty && !file.affectedShare.isEmpty),
    community.membership file.proposedBy individualSource,
    match community.title with
    | .jointlyHeldRight _ => fact individualSource "Der betroffene Anteil am gemeinschaftlichen Recht steht dem Handelnden zu"
        file.belongsToProposer
    | .coownership _ => community.identifiedShare file.proposedBy file.affectedShare individualSource]

structure DispositionParticipation where
  key : CommunityKey
  disposition : String
  member : String
  reviewedAt : Tick
  legallyParticipatesInThisDisposition : Evidence := .unknown
  deriving Repr

structure WholeDisposition where
  key : CommunityKey
  disposition : String
  atTime : Tick
  participants : List DispositionParticipation
  deriving Repr

def WholeDisposition.authority (file : WholeDisposition) (community : Community) (regime : StatutoryReview) : Guard :=
  if file.key != community.key || file.atTime != community.asOf || file.disposition.isEmpty then
    gap wholeSource "Gemeinschaftlicher Gegenstand und konkrete Verfügung genau zum geprüften Zeitpunkt"
  else
    let rows := file.participants.filter fun row =>
      row.key == file.key && row.disposition == file.disposition && row.reviewedAt == file.atTime
    let participation := community.members.map fun member =>
      let evidence := rows.foldl (fun known row => if row.member == member then
        CaseEvidence.merge known row.legallyParticipatesInThisDisposition else known) .unknown
      fact wholeSource (s!"{member} wirkt selbst oder durch wirksame Vertretung an genau dieser Verfügung mit") evidence
    .all ([regime.fractionalRegime community .disposal,
      fact wholeSource "Sämtliche betroffenen Teilhaber sind am Verfügungszeitpunkt festgestellt"
        (if community.rosterComplete == .no then .unknown else community.rosterComplete)] ++ participation)

inductive CostKind where
  | burdenOfObject | preservation | administration | commonUse | solelyPersonal | unrelated | unknown | disputed
  deriving Repr, BEq

def CostKind.qualifies : CostKind → Evidence
  | .burdenOfObject | .preservation | .administration | .commonUse => .yes
  | .solelyPersonal | .unrelated => .no
  | .unknown => .unknown
  | .disputed => .disputed

structure CommunityCharge where
  key : CommunityKey
  charge : String
  reviewedAt : Tick
  arose : Occurrence
  allocationTime : Datum Tick
  kind : CostKind
  incurredForThisObject : Evidence := .unknown
  chargeableAmongParticipants : Evidence := .unknown
  total : Datum Nat
  currency : String
  deriving Repr

def CommunityCharge.participantObligation (charge : CommunityCharge) (community : Community) (regime : StatutoryReview)
    (debtor : String) : Guard := .all [
  regime.fractionalRegime community .expenses,
  .check "Last oder Kosten und betroffener Teilhaber gehören zu dieser Gemeinschaft"
    (!charge.charge.isEmpty && !charge.arose.name.isEmpty && charge.key == community.key),
  community.membership debtor costsSource,
  charge.arose.observed charge.reviewedAt "Entstehung des bezeichneten Aufwands" [costsSource],
  match charge.allocationTime with
  | .found t => .check "Die Teilhaberschaft ist zum festgestellten rechtlich maßgeblichen Zeitpunkt belegt"
      (t == community.asOf && t ≤ charge.reviewedAt)
  | .unknown => gap costsSource "Zeitpunkt der rechtlich erheblichen Teilhaberschaft und Anteilsquote"
  | .disputed => fact costsSource "Zeitpunkt der maßgeblichen Teilhaberschaft ist streitig" .disputed,
  fact costsSource "Es handelt sich um eine Last des Gegenstands oder Erhaltungs-, Verwaltungs- oder gemeinschaftliche Nutzungskosten"
    charge.kind.qualifies,
  fact costsSource "Last oder Aufwand betrifft genau den gemeinschaftlichen Gegenstand" charge.incurredForThisObject,
  fact costsSource "Die konkrete Last oder Ausgabe fällt dem Grunde nach der Gemeinschaft zu"
    charge.chargeableAmongParticipants]

def CommunityCharge.contribution (charge : CommunityCharge) (community : Community) (regime allocationRegime : StatutoryReview)
    (shares : ShareReview) (debtor : String) : Datum Rat :=
  if !(charge.participantObligation community regime debtor).established || charge.currency.isEmpty then .unknown
  else match charge.total, shares.apportioned community allocationRegime debtor with
    | .found total, .found fraction => .found (mkRat total 1 * fraction)
    | .disputed, _ | _, .disputed => .disputed
    | _, _ => .unknown

end GermanLegalLean.BGB.FractionalCommunityTransactions
