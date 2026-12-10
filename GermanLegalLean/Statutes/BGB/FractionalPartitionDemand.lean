import GermanLegalLean.Statutes.BGB.FractionalCommunityTransactions

namespace GermanLegalLean.BGB.FractionalPartitionDemand

open FractionalCommunity
open FractionalCommunityTransactions (EffectDirection)
open OwnershipProtectionAndCoownership (CoownerTerm SuccessionKind)
open PerformanceBreach (Occurrence)
open PaidBusinessManagement (chronology)
open SuretyAgreement (fact gap)
open Obligations (Datum)

abbrev demandSource := "bgb.749.1.1.each_participant_may_demand_partition_at_any_time"
abbrev exclusionOverrideSource := "bgb.749.2.1.important_reason_overrides_permanent_or_fixed_exclusion"
abbrev noticeOverrideSource := "bgb.749.2.2.important_reason_overrides_a_notice_period"
abbrev invalidTermSource := "bgb.749.3.1.illegal_partition_restriction_is_void"
abbrev deathSource := "bgb.750.1.fixed_exclusion_ends_on_a_participants_death_in_doubt"
abbrev successorSource := "bgb.751.1.partition_agreement_works_for_and_against_particular_successors"
abbrev creditorSource := "bgb.751.2.attaching_creditor_with_qualifying_title_may_demand_partition"

def uncertainCompleteness (checked : Evidence) : Evidence :=
  match checked with | .yes => .no | .disputed => .disputed | _ => .unknown

private def combineDeterminations (source question : String) (readings : List Guard) : Guard :=
  let supporting := readings.filter (·.established)
  let refuting := readings.filter (·.established false)
  if (!supporting.isEmpty && !refuting.isEmpty) ||
      readings.any (fun reading => reading.gaps.any (·.evidence == .disputed)) then fact source question .disputed
  else if !supporting.isEmpty then .any supporting
  else if !refuting.isEmpty then .deny (.any (refuting.map Guard.deny))
  else .any readings

structure RequiredNotice where
  received : Datum (Option Occurrence)
  eligibleNoticeForThisTerm : Evidence := .unknown
  firstPartitionTime : Datum Tick
  noOtherQualifyingNoticeShown : Evidence := .unknown
  reachedAfterAgreementAtSharedMark : Evidence := .unknown
  deriving Repr

inductive RestrictionKind where
  | unlimitedExclusion
  | fixedExclusion (lastExcludedAt : Datum Tick)
  | noticePeriod (notice : RequiredNotice)
  | unknown | disputed
  deriving Repr

structure PartitionTerm where
  key : CommunityKey
  id : String
  agreed : Occurrence
  kind : RestrictionKind
  madeByTheParticipants : Evidence := .unknown
  otherwiseOperative : Evidence := .unknown
  purportsToOverrideTheClaimDespiteImportantReason : Evidence := .unknown
  deriving Repr

def PartitionTerm.scope (term : PartitionTerm) (community : Community) (source : String) : Guard := .all [
  .check "Einzelne Vereinbarung, tatsächliche Einigung und gemeinschaftliches Recht sind bezeichnet"
    (term.key == community.key && !term.id.isEmpty && !term.agreed.name.isEmpty),
  term.agreed.observed community.asOf "Vereinbarung der Teilhaber abgeschlossen" [source],
  fact source "Die rechtlich maßgeblichen Teilhaber haben die bestimmte Regelung vereinbart" term.madeByTheParticipants,
  fact source "Sonstige Wirksamkeitsvoraussetzungen der konkret geprüften Vereinbarung liegen vor" term.otherwiseOperative]

def PartitionTerm.impermissible (term : PartitionTerm) (community : Community) : Guard := .all [
  .check "Die Vereinbarung betrifft genau das zu teilende gemeinschaftliche Recht"
    (term.key == community.key && !term.id.isEmpty && !term.agreed.name.isEmpty),
  term.agreed.observed community.asOf "Konkrete Vereinbarung vereinbart" [invalidTermSource],
  fact invalidTermSource "Die Teilhaber haben die bezeichnete Einschränkung vereinbart" term.madeByTheParticipants,
  fact invalidTermSource "Die Vereinbarung soll den Aufhebungsanspruch auch bei wichtigem Grund ausschließen oder verzögern"
    term.purportsToOverrideTheClaimDespiteImportantReason]

inductive SurvivalReading where
  | residualDoubt (interpretationExamined : Evidence)
  | endWithDeath (expresslyApplies : Evidence)
  | persistsThroughDeath (expresslyApplies : Evidence)
  | unknown | disputed
  deriving Repr

structure ParticipantDeath where
  key : CommunityKey
  termId : String
  who : String
  death : Occurrence
  wasParticipantAtDeath : Evidence := .unknown
  followingAgreementAtSharedMark : Evidence := .unknown
  interpretation : SurvivalReading
  deriving Repr

def ParticipantDeath.endsFixedTerm (death : ParticipantDeath) (term : PartitionTerm) (community : Community) : Guard :=
  if death.key != term.key || death.termId != term.id then .bottom else
  match term.kind with
  | .fixedExclusion endTime => .all [
    term.scope community deathSource,
    .check "Sterbefall einer bestimmten Person ist erfasst" (!death.who.isEmpty && !death.death.name.isEmpty),
    fact deathSource "Die verstorbene Person war beim Tod Teilhaber am konkret betroffenen Recht" death.wasParticipantAtDeath,
    death.death.observed community.asOf "Tod des konkreten Teilhabers" [deathSource],
    chronology deathSource [term.agreed,death.death],
    PaidBusinessManagement.ordered deathSource "Der Tod fällt in die Zeit nach der konkreten Ausschlussvereinbarung"
      term.agreed death.death death.followingAgreementAtSharedMark,
    endTime.checked "Rechtlich feststehende Dauer des zeitweisen Ausschlusses" [deathSource] fun last =>
      .check "Die Vereinbarung galt beim festgestellten Tod noch" (death.death.atTime ≤ last),
    match death.interpretation with
    | .residualDoubt reviewed => fact deathSource "Trotz konkreter Auslegungsprüfung bleibt die Fortgeltung zweifelhaft" reviewed
    | .endWithDeath shown => fact deathSource "Die geprüfte Vereinbarung endet nach ihrem Inhalt beim Tod" shown
    | .persistsThroughDeath shown =>
      if shown == .yes then .bottom else fact deathSource "Auslegungsstand der Fortgeltung trotz dieses Todes" .unknown
    | .unknown => gap deathSource "Auslegung der zeitweisen Ausschlussvereinbarung für diesen Todesfall"
    | .disputed => fact deathSource "Fortgeltung bei diesem Tod ist streitig" .disputed]
  | .unlimitedExclusion | .noticePeriod _ => .bottom
  | .unknown => gap deathSource "Ob der Ausschluss zeitlich begrenzt vereinbart wurde"
  | .disputed => fact deathSource "Zeitliche Begrenzung des Aufhebungsausschlusses ist streitig" .disputed

def ParticipantDeath.endsByStatutoryDoubt (death : ParticipantDeath) (term : PartitionTerm) (community : Community) : Guard :=
  match death.interpretation with
  | .residualDoubt _ => death.endsFixedTerm term community
  | .endWithDeath _ | .persistsThroughDeath _ => .bottom
  | .unknown => gap deathSource "Ist die geprüfte Auslegung der Befristung im Todesfall noch zweifelhaft"
  | .disputed => fact deathSource "Auslegung der zeitlich befristeten Abrede ist streitig" .disputed

private def PartitionTerm.endedByAnyDeath (term : PartitionTerm) (community : Community) (deaths : List ParticipantDeath)
    (allRelevantDeathsReviewed : Evidence) : Guard :=
  let relevant := deaths.filter fun death => death.key == term.key && death.termId == term.id
  let occurrences := (relevant.map (·.death.name)).eraseDups
  let findings := occurrences.map fun identity =>
    let entries := relevant.filter (·.death.name == identity)
    .all [chronology deathSource (entries.map (·.death)),
      if (entries.map (·.who)).eraseDups.length > 1 then fact deathSource "Derselbe Todesfall ist verschiedenen Personen zugeordnet" .disputed
      else combineDeterminations deathSource "Widersprüchliche Befunde zu diesem Todesfall und dieser Abrede"
        (entries.map (·.endsFixedTerm term community))]
  .any (findings ++ [fact deathSource "Ein noch nicht geprüfter Todesfall könnte die befristete Vereinbarung beendet haben"
    (uncertainCompleteness allRelevantDeathsReviewed)])

def PartitionTerm.blocksAt (term : PartitionTerm) (community : Community) (deaths : List ParticipantDeath)
    (allRelevantDeathsReviewed : Evidence) : Guard := .all [
  term.scope community demandSource, .deny (term.impermissible community),
  match term.kind with
  | .unlimitedExclusion => .top
  | .fixedExclusion last => .all [
    last.checked "Letzter rechtlich maßgeblicher Ausschlusszeitpunkt" [demandSource] fun endTime =>
      .check "Die vereinbarte befristete Ausschlusszeit dauert noch an" (community.asOf ≤ endTime),
    .deny (term.endedByAnyDeath community deaths allRelevantDeathsReviewed)]
  | .noticePeriod notice =>
    let known := notice.received.checked "Zugang der rechtlich erforderlichen Kündigung" [noticeOverrideSource] fun
      | none => .bottom
      | some event => .all [
        .check "Kündigung trägt eine konkrete Ereigniskennung" !event.name.isEmpty,
        event.observed community.asOf "Zugang der Kündigung für diese Gemeinschaft" [noticeOverrideSource],
        fact noticeOverrideSource "Die tatsächlich zugegangene Kündigung bezog sich auf genau diese Vereinbarung" notice.eligibleNoticeForThisTerm,
        chronology noticeOverrideSource [term.agreed,event],
        PaidBusinessManagement.ordered noticeOverrideSource "Die konkrete Kündigung ging nach der Vereinbarung zu"
          term.agreed event notice.reachedAfterAgreementAtSharedMark,
        notice.firstPartitionTime.checked "Rechtlich vorgegebener Zeitpunkt des Fristablaufs" [noticeOverrideSource] fun first =>
          .check "Kündigung und Fristende sind zeitlich geordnet und das erste zulässige Datum ist erreicht"
            (event.atTime ≤ first && first ≤ community.asOf)]
    .deny (.any [known, fact noticeOverrideSource "Weitere bis zum Prüfzeitpunkt möglicherweise zugegangene Kündigung"
      (uncertainCompleteness notice.noOtherQualifyingNoticeShown)])
  | .unknown => gap demandSource "Vorhandene Ausschlussvereinbarung oder vereinbarte Kündigungsfrist konkret einordnen"
  | .disputed => fact demandSource "Rechtlicher Umfang der Beschränkung ist streitig" .disputed]

inductive RestrictionCategory where
  | exclusion | noticePeriod | both
  deriving BEq, Repr

def RestrictionKind.review (kind : RestrictionKind) (category : RestrictionCategory) : Guard :=
  match kind with
  | .unlimitedExclusion | .fixedExclusion _ => .check "Zeitweiliger oder dauernder Ausschluss" (category != .noticePeriod)
  | .noticePeriod _ => .check "Vereinbarte Kündigungsfrist" (category != .exclusion)
  | .unknown => gap demandSource "Gehört die Beschränkung zur geprüften rechtlichen Kategorie"
  | .disputed => fact demandSource "Kategorie der vereinbarten Beschränkung ist streitig" .disputed

structure PartitionRecords where
  terms : List PartitionTerm
  deaths : List ParticipantDeath
  allRelevantTermsReviewed : Evidence := .unknown
  allRelevantDeathsReviewed : Evidence := .unknown
  deriving Repr

def PartitionRecords.blocks (records : PartitionRecords) (community : Community)
    (category : RestrictionCategory := .both) : Guard :=
  let relevant := records.terms.filter (·.key == community.key)
  let identities := (relevant.map (·.id)).eraseDups
  let findings := identities.map fun identity =>
    let entries := relevant.filter (·.id == identity)
    .all [chronology demandSource (entries.map (·.agreed)),
      combineDeterminations demandSource "Rechtliche Wirkung derselben Aufhebungsvereinbarung ist streitig"
        (entries.map fun term => .all [term.kind.review category,
          term.blocksAt community records.deaths records.allRelevantDeathsReviewed])]
  .any (findings ++
    [fact demandSource "Weitere maßgebliche Ausschlussvereinbarung oder Kündigungsfrist könnte noch bestehen"
      (uncertainCompleteness records.allRelevantTermsReviewed)])

structure MemberDemand where
  key : CommunityKey
  atTime : Tick
  participant : String
  reason : String
  importantReasonForDemandAtThisTime : Evidence := .unknown
  deriving Repr

def MemberDemand.scope (request : MemberDemand) (community : Community) (regime : StatutoryReview) : Guard :=
  .all [regime.fractionalRegime community .dissolution,
    .check "Aufhebungsverlangen betrifft dasselbe Recht zum selben Zeitpunkt"
      (request.key == community.key && request.atTime == community.asOf),
    community.membership request.participant demandSource]

def MemberDemand.importantGround (request : MemberDemand) (source : String) : Guard :=
  if request.importantReasonForDemandAtThisTime == .yes && request.reason.isEmpty then
    gap source "Konkret bezeichneter wichtiger Grund für dieses Aufhebungsverlangen"
  else fact source "Ein wichtiger Grund für dieses Verlangen liegt am maßgeblichen Zeitpunkt vor"
    request.importantReasonForDemandAtThisTime

def MemberDemand.mayDemand (request : MemberDemand) (community : Community) (regime : StatutoryReview)
    (records : PartitionRecords) : Guard :=
  .all [request.scope community regime, .any [.deny (records.blocks community), request.importantGround exclusionOverrideSource]]

def MemberDemand.overrides (request : MemberDemand) (community : Community) (regime : StatutoryReview)
    (records : PartitionRecords) (category : RestrictionCategory) : Guard :=
  let source := if category == .noticePeriod then noticeOverrideSource else exclusionOverrideSource
  .all [request.scope community regime, records.blocks community category, request.importantGround source]

inductive SuccessorProperty where
  | outsideLandCoownership (section1010Inapplicable : Evidence)
  | landCoownership (record : CoownerTerm)
  | unknown | disputed
  deriving Repr

structure PartitionSuccessor where
  previous : Community
  subsequent : Community
  term : PartitionTerm
  formerParticipant : String
  newParticipant : String
  shareId : String
  transfer : Occurrence
  transferKind : SuccessionKind
  thisShareTransferred : Evidence := .unknown
  deaths : List ParticipantDeath
  allRelevantDeathsReviewed : Evidence := .unknown
  classification : SuccessorProperty
  deriving Repr

private def PartitionSuccessor.termKindMatchesRegister (f : PartitionSuccessor) (record : CoownerTerm) : Bool :=
  match f.term.kind, record.kind with
  | .unlimitedExclusion, .exclusionPermanently | .fixedExclusion _, .exclusionTemporarily |
      .noticePeriod _, .noticePeriod => true
  | _, _ => false

def PartitionSuccessor.registryForAdverseEffect (f : PartitionSuccessor) : Guard :=
  let source := OwnershipProtectionAndCoownership.successorTermsSource
  match f.classification with
  | .outsideLandCoownership excluded => .all [
    (match f.previous.title with
    | .jointlyHeldRight _ => .top
    | .coownership previous => .deny (previous.thing.isKind .land source)),
    fact source "Der übergegangene Anteil liegt außerhalb der Grundstücksmiteigentumsregel" excluded]
  | .landCoownership record =>
    let transferFile := record.succession
    .all [(match f.previous.title with
      | .jointlyHeldRight _ => .bottom
      | .coownership previous => previous.shareGuard f.formerParticipant f.shareId source),
      .check "Eintragung betrifft genau den Anteil, den Übergang und diese Art einzelner Vereinbarung"
        (record.occurrence.name == f.term.id && record.occurrence.atTime == f.term.agreed.atTime &&
          record.property == f.previous.key.subject && transferFile.share == f.shareId &&
          transferFile.predecessor == f.formerParticipant && transferFile.successor == f.newParticipant &&
          transferFile.previous.asOf == f.previous.asOf && transferFile.transfer.name == f.transfer.name &&
          transferFile.transfer.atTime == f.transfer.atTime && f.termKindMatchesRegister record),
      record.scope, record.enteredAt f.transfer.atTime source]
  | .unknown => gap source "Prüfung, ob der Sondernachfolge ein Grundstücksmiteigentumsanteil zugrunde liegt"
  | .disputed => fact source "Grundstücksmiteigentum im konkreten Übergang ist streitig" .disputed

def PartitionSuccessor.effect (f : PartitionSuccessor) (prior next : StatutoryReview) (direction : EffectDirection) : Guard :=
  .all [prior.fractionalRegime f.previous .dissolution,next.fractionalRegime f.subsequent .dissolution,
    f.previous.membership f.formerParticipant successorSource,
    f.subsequent.membership f.newParticipant successorSource,
    f.previous.identifiedShare f.formerParticipant f.shareId successorSource,
    f.subsequent.identifiedShare f.newParticipant f.shareId successorSource,
    .check "Der Übergang betrifft den konkreten Anteil an demselben gemeinschaftlichen Recht"
      (f.previous.key == f.subsequent.key && f.term.key == f.previous.key && !f.shareId.isEmpty &&
        f.formerParticipant != f.newParticipant && !f.transfer.name.isEmpty && f.term.agreed.name != f.transfer.name &&
        f.previous.asOf < f.transfer.atTime && f.term.agreed.atTime ≤ f.transfer.atTime),
    f.transfer.observed f.subsequent.asOf "Vollzogene Sondernachfolge im betroffenen Anteil" [successorSource],
    fact successorSource "Geprüfter Rechtsübergang ist eine Sondernachfolge in den konkreten Anteil" f.transferKind.isParticular,
    fact successorSource "Die konkret geprüfte Person trat in genau den veräußerten Anteil ein" f.thisShareTransferred,
    f.term.blocksAt f.subsequent f.deaths f.allRelevantDeathsReviewed,
    match direction with
    | .forSuccessor => .top
    | .againstSuccessor => f.registryForAdverseEffect]

inductive EnforcementTitle where
  | enforceableBeyondProvisional (established : Evidence)
  | provisionallyEnforceable (established : Evidence)
  | notEnforceable (established : Evidence)
  | unknown | disputed
  deriving Repr

def EnforcementTitle.permits (title : EnforcementTitle) : Guard :=
  match title with
  | .enforceableBeyondProvisional known => fact creditorSource "Der Schuldtitel ist mit mehr als vorläufiger Vollstreckbarkeit einschlägig" known
  | .provisionallyEnforceable known =>
    fact creditorSource "Mehr als nur vorläufige Vollstreckbarkeit des Schuldtitels" (uncertainCompleteness known)
  | .notEnforceable known =>
    fact creditorSource "Vollstreckbarkeit des Schuldtitels" (uncertainCompleteness known)
  | .unknown => gap creditorSource "Rechtsstand der Vollstreckbarkeit des Schuldtitels"
  | .disputed => fact creditorSource "Rechtsstand der Vollstreckbarkeit des Schuldtitels ist streitig" .disputed

structure AttachingCreditor where
  key : CommunityKey
  reviewedAt : Tick
  creditor : String
  participantDebtor : String
  shareId : String
  debtTitleId : String
  attachment : Occurrence
  communityAtAttachment : Community
  exactFractionAttachedByCreditorUnderThisTitle : Evidence := .unknown
  attachmentContinues : Evidence := .unknown
  title : EnforcementTitle
  deriving Repr

def AttachingCreditor.mayDemand (request : AttachingCreditor) (community : Community) (regime : StatutoryReview) : Guard :=
  .all [regime.fractionalRegime community .dissolution,
    .check "Beteiligter, Gläubiger, Schuldtitel, Pfändungsakt und betroffener Anteil sind bestimmt"
      (request.key == community.key && request.reviewedAt == community.asOf && request.creditor != request.participantDebtor &&
        !request.creditor.isEmpty && !request.debtTitleId.isEmpty && !request.shareId.isEmpty && !request.attachment.name.isEmpty),
    .check "Nachweis der Teilhaberschaft betrifft dieselbe Gemeinschaft bei Pfändung"
      (request.communityAtAttachment.key == community.key && request.communityAtAttachment.asOf == request.attachment.atTime),
    request.communityAtAttachment.formed creditorSource,
    request.communityAtAttachment.membership request.participantDebtor creditorSource,
    request.communityAtAttachment.identifiedShare request.participantDebtor request.shareId creditorSource,
    request.attachment.observed community.asOf "Pfändung des konkret bezeichneten Anteils" [creditorSource],
    fact creditorSource "Der Gläubiger erwirkte aus genau diesem Titel die Pfändung des bezeichneten Anteils"
      request.exactFractionAttachedByCreditorUnderThisTitle,
    fact creditorSource "Die Pfändung am geprüften Anteil gilt für das konkrete Aufhebungsverlangen fort" request.attachmentContinues,
    request.title.permits]

end GermanLegalLean.BGB.FractionalPartitionDemand
