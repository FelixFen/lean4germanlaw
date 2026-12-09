import GermanLegalLean.Statutes.BGB.FoundationConstitutionAndCapital
import GermanLegalLean.Statutes.BGB.AssociationOffices
import GermanLegalLean.Statutes.BGB.AssociationDissolution

namespace GermanLegalLean.BGB.FoundationOrgans

open PerformanceBreach (Occurrence)

abbrev boardSource := "bgb.84.1.1.required-board"
abbrev managementSource := "bgb.84.1.2.default-board-management"
abbrev representativeSource := "bgb.84.2.1.statutory-representation"
abbrev majoritySource := "bgb.84.2.2.representative-majority"
abbrev incomingSource := "bgb.84.2.3.declaration-to-one-member"
abbrev variationSource := "bgb.84.3.1.charter-deviation"
abbrev externalRestrictionSource := "bgb.84.3.1.externally-effective-restriction"
abbrev additionalOrganSource := "bgb.84.4.1.additional-organ"
abbrev provisionsSource := "bgb.84.4.2.additional-organ-provisions"
abbrev specialRepresentativeSource := "bgb.84.5.1.special-representation-analogy"
abbrev liabilitySource := "bgb.84.5.1.organ-liability-analogy"
abbrev insolvencySource := "bgb.84.5.1.insolvency-duties-analogy"
abbrev resolutionSource := "bgb.84b.1.section-32-analogy"
abbrev exclusionSource := "bgb.84b.2.member-exclusion"

def adaptedPremises : Guard → Guard
  | .atom p =>
    let label := p.label.replace "Vereinsmitglied" "Stiftungsorganmitglied"
    let label := label.replace "des Vereins" "der Stiftung"
    let label := label.replace "ein Verein" "eine Stiftung"
    .atom { p with label := label.replace "Verein" "Stiftung" }
  | .constant b => .constant b
  | .neg condition => .neg (adaptedPremises condition)
  | .conj left right => .conj (adaptedPremises left) (adaptedPremises right)
  | .disj left right => .disj (adaptedPremises left) (adaptedPremises right)

theorem adaptedPremisesPreserveSupport (guard : Guard) (polarity : Bool) :
    (adaptedPremises guard).established polarity = guard.established polarity := by
  induction guard generalizing polarity <;> simp [adaptedPremises, Guard.established, *]

structure CharterOrganizations where
  situation : FoundationConstitutionAndCapital.Situation
  organ : String
  boardExists : Evidence := .unknown
  charterAssignsManagementElsewhere : Evidence := .unknown
  charterProvidesNamedOrgan : Evidence := .unknown
  formationProvisionsPresent : Evidence := .unknown
  dutiesDefined : Evidence := .unknown
  powersDefined : Evidence := .unknown
  deriving Repr

def organizationRules (f : CharterOrganizations) : List (Branch String) :=
  let c := f.situation
  let scope := c.active [boardSource]
  let board := Guard.fact "Vorstand dieser Stiftung ist besetzt beziehungsweise vorhanden"
    f.boardExists [boardSource]
  let substitute := Guard.fact "Wirksame Satzung weist die bezeichnete Geschäftsführung abweichend zu"
    f.charterAssignsManagementElsewhere [variationSource]
  let additional := Guard.all [scope, .check "Zusätzliches Organ bezeichnet" (!f.organ.isEmpty),
    .fact "Weiteres Organ in der Stiftungssatzung vorgesehen" f.charterProvidesNamedOrgan [additionalOrganSource]]
  [⟨"foundation-must-have-a-board", [boardSource], c.foundation,
    "Die Stiftung muss einen Vorstand haben.", scope, none⟩,
   ⟨"foundation-board-exists", [boardSource], c.foundation,
    "Ein Vorstand der Stiftung ist in der aktuellen Fallakte belegt.", .all [scope, board], none⟩,
   ⟨"board-has-default-management-power", [managementSource, variationSource], c.foundation,
    "Für den geprüften Bereich führt der Vorstand die Geschäfte der Stiftung.",
    .all [scope, board, .deny substitute], none⟩,
   ⟨"management-follows-valid-charter-variation", [variationSource], c.foundation,
    "Eine wirksame Satzungsbestimmung weicht für diesen Gegenstand von der Geschäftsführung des Vorstands ab.",
    .all [scope, substitute], none⟩,
   ⟨"charter-may-create-another-organ", [additionalOrganSource], c.foundation,
    "Die Stiftungssatzung kann weitere Organe neben dem Vorstand vorsehen.", scope, none⟩,
   ⟨"charter-should-specify-formation-duties-and-powers", [provisionsSource], f.organ,
    "Für das zusätzliche Organ soll die Satzung Bestimmungen über Bildung, Aufgaben und Befugnisse enthalten.",
    additional, none⟩,
   ⟨"additional-organ-has-all-three-charter-provisions", [provisionsSource], f.organ,
    "Bildung, Aufgaben und Befugnisse des zusätzlichen Organs sind in der Satzung festgelegt.",
    .all [additional, .fact "Bildung geregelt" f.formationProvisionsPresent [provisionsSource],
      .fact "Aufgaben geregelt" f.dutiesDefined [provisionsSource],
      .fact "Befugnisse geregelt" f.powersDefined [provisionsSource]], none⟩]

inductive BoardActKind
  | judicial
  | extrajudicial
  | addressedToFoundation (recipient : String)
  | unknown
  deriving Repr

structure BoardAct where
  situation : FoundationConstitutionAndCapital.Situation
  matter : String
  act : Occurrence
  kind : BoardActKind
  rosterAtAct : List String := []
  rosterComplete : Evidence := .unknown
  actingMembers : List String := []
  recipientRemainedBoardMember : Evidence := .unknown
  charterChangesOutgoingRepresentation : Evidence := .unknown
  actuallyMeetsCharterRepresentation : Evidence := .unknown
  outwardRestrictionApplies : Evidence := .unknown
  deriving Repr

def BoardAct.outgoing (f : BoardAct) : Guard :=
  match f.kind with
  | .judicial | .extrajudicial => .top
  | .addressedToFoundation _ => .bottom
  | .unknown => .fact "Gerichtliche oder außergerichtliche aktive Vertretung liegt vor"
    .unknown [representativeSource]

def BoardAct.boardMembership (f : BoardAct) : Guard :=
  let roster := f.rosterAtAct
  let actors := f.actingMembers
  .all [.fact "Vollständiger aktbezogener Bestand der Vorstandsmitglieder"
      (match f.rosterComplete with | .no => .unknown | other => other) [majoritySource],
    .fact "Mitglieder und Handelnde sind je Person einmal identifiziert"
      (if roster.eraseDups.length == roster.length && actors.eraseDups.length == actors.length &&
          (roster ++ actors).all (fun id => !id.isEmpty) then .yes else .disputed) [majoritySource],
    if f.rosterComplete == .yes then
      .check "Die Handelnden gehören diesem Vorstand an" (actors.all roster.contains) else .top]

def BoardAct.memberMajority (f : BoardAct) : Guard := .all [
  f.boardMembership,
  if f.rosterComplete == .yes then .check
    s!"Die {f.actingMembers.length} Handelnden bilden die Mehrheit des {f.rosterAtAct.length}-köpfigen Vorstands"
    (1 < f.rosterAtAct.length && f.rosterAtAct.length < 2 * f.actingMembers.length)
  else .top]

def BoardAct.soleMemberAct (f : BoardAct) : Guard := .all [
  f.boardMembership,
  if f.rosterComplete == .yes then .check "Einziges Vorstandsmitglied nimmt die Vertretung wahr"
    (f.rosterAtAct.length == 1 && f.actingMembers.length == 1)
  else .top]

def BoardAct.incoming (f : BoardAct) : Guard :=
  match f.kind with
  | .addressedToFoundation recipient => .all [
    .check "Erklärungsempfänger ist bezeichnet" (!recipient.isEmpty),
    .fact s!"{recipient} war im maßgeblichen Empfangszeitpunkt Vorstandsmitglied"
      f.recipientRemainedBoardMember [incomingSource]]
  | .unknown => .fact "Willenserklärung gegenüber der Stiftung liegt vor" .unknown [incomingSource]
  | _ => .bottom

def representationRules (f : BoardAct) : List (Branch String) :=
  let c := f.situation
  let scope := Guard.all [c.active [representativeSource], .check "Rechtshandlung bezeichnet" (!f.matter.isEmpty),
    f.act.observed c.asOf "Konkrete Rechtshandlung für diese Stiftung" [representativeSource]]
  let active := Guard.all [scope, f.outgoing]
  let variant := Guard.fact "Wirksame Satzung weicht für die aktive Vertretung von der gesetzlichen Mehrheit ab"
    f.charterChangesOutgoingRepresentation [variationSource]
  let majority := Guard.all [.deny variant, f.memberMajority]
  let soleMember := Guard.all [.deny variant, f.soleMemberAct]
  let charterPower := Guard.all [variant, .fact "Vertretung erfüllt die konkret abweichende Satzungsregel"
    f.actuallyMeetsCharterRepresentation [variationSource]]
  let restriction := Guard.fact "Wirksame Beschränkung der Vertretungsmacht greift gerade für dieses Geschäft gegenüber Dritten"
    f.outwardRestrictionApplies [externalRestrictionSource]
  [⟨"board-is-statutory-representative", [representativeSource], c.foundation,
    "Der Vorstand ist gerichtlicher und außergerichtlicher gesetzlicher Vertreter der Stiftung.",
    c.active [representativeSource], none⟩,
   ⟨"sufficient-board-majority-by-default", [majoritySource, variationSource], f.matter,
    "Die Beteiligung der Vorstandsmitglieder genügt der gesetzlichen Mehrheitsregel.",
    .all [active, majority], some f.act.atTime⟩,
   ⟨"sole-board-member-represents-foundation", [representativeSource], f.matter,
    "Der Vorstand besteht aus einem Mitglied und dieses Mitglied handelt für die Stiftung.",
    .all [active, soleMember], some f.act.atTime⟩,
   ⟨"sufficient-outgoing-representation-under-charter", [variationSource], f.matter,
    "Die Beteiligung genügt der wirksamen abweichenden Satzungsregel.",
    .all [active, charterPower], some f.act.atTime⟩,
   ⟨"outgoing-board-representation-within-authority", [representativeSource, majoritySource, externalRestrictionSource],
    f.matter, "Die Handelnden verfügen für das bezeichnete Geschäft über die hier geprüfte gesetzliche oder satzungsmäßige Vorstandsvertretung.",
    .all [active, .any [majority, soleMember, charterPower], .deny restriction], some f.act.atTime⟩,
   ⟨"external-charter-limit-blocks-representation-of-this-act", [externalRestrictionSource], f.matter,
    "Für diese Handlung greift eine gegenüber Dritten wirksame Satzungsbeschränkung der Vorstandsvertretung.",
    .all [active, restriction], some f.act.atTime⟩,
   ⟨"one-board-member-suffices-as-recipient", [incomingSource], f.matter,
    "Die Abgabe an dieses Vorstandsmitglied genügt insoweit für die gegenüber der Stiftung abzugebende Erklärung.",
    .all [scope, f.incoming], some f.act.atTime⟩]

private def applyAnalogy (situation : FoundationConstitutionAndCapital.Situation)
    (anchor : String) (outcome : String) (branch : Branch α) : Branch String :=
  ⟨branch.id, anchor :: branch.sources, branch.subject, outcome,
    .all [situation.active [anchor], adaptedPremises branch.guard], branch.eventAt⟩

def specialRepresentation (situation : FoundationConstitutionAndCapital.Situation)
    (f : AssociationOffices.RepresentativeFacts) : List (Branch String) :=
  (AssociationOffices.representativeRules { f with
    association := situation.foundation, qualifyingAssociation := situation.existsLegally, asOf := situation.asOf }).map
    fun branch => applyAnalogy situation specialRepresentativeSource
      (if branch.id == "bylaws-create-office-of-special-representative" then
        "Die Stiftungssatzung kann für einen näher bestimmten Geschäftskreis einen besonderen Vertreter vorsehen."
       else "Das gewöhnliche Geschäft des zugewiesenen Kreises ist von der Vertretungsmacht erfasst.") branch

def organizationalLiability (situation : FoundationConstitutionAndCapital.Situation)
    (f : AssociationOffices.OrganizationDamage) : Branch String :=
  applyAnalogy situation liabilitySource "Die Stiftung haftet nach dem über § 84 Abs. 5 entsprechend geltenden § 31."
    (AssociationOffices.organizationLiabilityRule { f with
      association := situation.foundation, asOf := situation.asOf })

def insolvency (situation : FoundationConstitutionAndCapital.Situation)
    (f : AssociationDissolution.InsolvencyBoardDuty) : List (Branch String) :=
  (AssociationDissolution.boardDutyRules { f with association := situation.foundation, asOf := situation.asOf }).map
    fun branch => applyAnalogy situation insolvencySource branch.outcome branch

structure OrganDecision where
  situation : FoundationConstitutionAndCapital.Situation
  organ : String
  isCompetentOrgan : Evidence := .unknown
  moreThanOneMember : Evidence := .unknown
  charterPrescribesDifferentProcedure : Evidence := .unknown
  followsDifferentProcedure : Evidence := .unknown
  didNotCountDisqualifiedVotes : Evidence := .unknown
  resolution : AssociationDecisions.Resolution
  deriving Repr

def decisionRules (f : OrganDecision) : List (Branch String) :=
  let c := f.situation
  let resolution := { f.resolution with asOf := c.asOf, contraryAssemblyMode := .no }
  let decisionAt := some resolution.decision.atTime
  let scope := Guard.all [c.active [resolutionSource], .check "Stiftungsorgan bezeichnet" (!f.organ.isEmpty),
    resolution.occurred, .fact "Organ ist für diesen Beschluss zuständig" f.isCompetentOrgan [resolutionSource]]
  let variant := Guard.fact "Satzung bestimmt ein wirksames anderes Beschlussverfahren" f.charterPrescribesDifferentProcedure
    [resolutionSource]
  let defaultProcedure := Guard.all [scope, .fact "Das entscheidende Organ besteht aus mehreren Mitgliedern"
    f.moreThanOneMember [resolutionSource], .deny variant]
  [⟨"section-32-default-applies-to-organ", [resolutionSource], resolution.subject,
    "Für dieses mehrgliedrige Stiftungsorgan gilt das Beschlussverfahren nach § 32 entsprechend.", defaultProcedure, decisionAt⟩,
   ⟨"foundation-meeting-resolution-meets-default-procedure", [resolutionSource], resolution.subject,
    "Versammlungsform, Gegenstandsangabe in der Berufung und Mehrheit der gültigen Stimmen sind nach § 32 erfüllt.",
    .all [defaultProcedure, adaptedPremises resolution.modePermitted, adaptedPremises resolution.noticeIncludesSubject,
      adaptedPremises resolution.majority], decisionAt⟩,
   ⟨"foundation-outside-meeting-text-resolution", [resolutionSource], resolution.subject,
    "Der Beschluss außerhalb einer Versammlung erfüllt die Zustimmungs- und Textformvoraussetzungen entsprechend § 32 Abs. 3.",
    .all [defaultProcedure, .check "Beschluss außerhalb einer Versammlung" (resolution.mode == .outsideMeeting),
      adaptedPremises resolution.allText], decisionAt⟩,
   ⟨"foundation-organ-resolves-under-valid-charter-procedure", [resolutionSource], resolution.subject,
    "Das tatsächlich verwendete Beschlussverfahren genügt der rechtlich beurteilten Satzungsabweichung.",
    .all [scope, variant, .fact "Satzungsverfahren wurde für diesen Beschluss wirksam eingehalten"
      f.followsDifferentProcedure [resolutionSource],
      .fact "Das abweichende Verfahren berücksichtigt die gesetzlichen Stimmrechtsausschlüsse"
        f.didNotCountDisqualifiedVotes [exclusionSource]], decisionAt⟩] ++
  resolution.voters.map fun voter =>
    ⟨"interested-foundation-organ-member-may-not-vote", [exclusionSource], voter.id,
      "Für den geprüften Beschluss ist das bezeichnete Organmitglied wegen eigener Beteiligung vom Stimmrecht ausgeschlossen.",
      .all [scope, voter.belongs, adaptedPremises voter.conflicted], decisionAt⟩

private def occurred (name : String) (atTime : Tick) : Occurrence := ⟨name, atTime, .yes⟩

def currentFoundation := FoundationConstitutionAndCapital.existing

def organs : CharterOrganizations := {
  situation := currentFoundation, organ := "Kuratorium K", boardExists := .yes,
  charterAssignsManagementElsewhere := .no, charterProvidesNamedOrgan := .yes,
  formationProvisionsPresent := .yes, dutiesDefined := .yes, powersDefined := .yes }

def activeBoard : BoardAct := {
  situation := currentFoundation, matter := "Kaufvertrag K1", act := occurred "Unterzeichnung bei t=15" 15,
  kind := .extrajudicial, rosterAtAct := ["Ada", "Ben", "Clara"], rosterComplete := .yes,
  actingMembers := ["Ada", "Ben"], charterChangesOutgoingRepresentation := .no, outwardRestrictionApplies := .no }

def received : BoardAct := {
  activeBoard with
  matter := "Kündigung K2", kind := .addressedToFoundation "Ben",
  act := occurred "Erklärung gegenüber Ben" 15, recipientRemainedBoardMember := .yes,
  actingMembers := [] }

def concreteInsolvency : AssociationDissolution.InsolvencyBoardDuty := {
  association := currentFoundation.foundation, boardMember := "Ada", creditor := "Gläubiger G",
  asOf := currentFoundation.asOf, conditionAssessment := occurred "Zahlungsunfähigkeit" 8,
  unableToPay := .yes, overIndebted := .no, boardMembershipAtDelay := .yes,
  applicationDelayed := .yes, delayedAt := some 12, personalFault := .yes,
  creditorLoss := ⟨some (occurred "Verzögerungsschaden G" 14), .yes⟩, causedByDelay := .yes }

private def voter (name : String) (choice : AssociationDecisions.Vote) : AssociationDecisions.Voter := {
  id := name, belongsToBody := .yes, vote := choice, attended := .yes,
  transactionWithVoter := .no, litigationWithVoter := .no, expressConsent := .yes, consentInTextForm := .yes }

def meeting : OrganDecision := {
  situation := currentFoundation, organ := "Kuratorium K", isCompetentOrgan := .yes,
  moreThanOneMember := .yes, charterPrescribesDifferentProcedure := .no,
  resolution := {
    subject := "Vertrag über die Instandhaltung", asOf := currentFoundation.asOf, body := .board,
    mode := .inPerson, decision := occurred "Organbeschluss B" 15,
    notice := ⟨some (occurred "Berufung an alle Organmitglieder" 10), .yes⟩, subjectInNotice := .yes,
    votesComplete := .yes, fullRoster := .yes,
    voters := [voter "Ada" .yes, voter "Ben" .yes, voter "Clara" .no] } }

def conflictedMeeting : OrganDecision := {
  meeting with
  resolution := { meeting.resolution with voters :=
    [voter "Ada" .yes, { voter "Ben" .yes with transactionWithVoter := .yes }, voter "Clara" .no] } }

def circulating : OrganDecision := {
  meeting with resolution := {
    meeting.resolution with
    mode := .outsideMeeting, voters := [voter "Ada" .yes, voter "Ben" .yes, voter "Clara" .yes] } }

def virtualMeeting : OrganDecision := {
  meeting with resolution := {
    meeting.resolution with
    mode := .virtual, virtualEnablingDecision := ⟨some (occurred "Frühere Ermächtigung" 7), .yes⟩,
    electronicParticipationRequired := .yes, rightsInstructionsInNotice := .yes } }

private def evidence (branches : List (Branch String)) (key : String) : Option Evidence :=
  (branches.find? fun branch => branch.id == key).map fun branch =>
    if branch.supported then .yes else if branch.guard.established false then .no else .unknown

private def excluded (f : OrganDecision) (name : String) : Bool :=
  (decisionRules f).any fun branch =>
    branch.id == "interested-foundation-organ-member-may-not-vote" && branch.subject == name && branch.supported

theorem boardRequirementAndDefaultManagementDoNotBlockCharterVariation :
    evidence (organizationRules organs) "foundation-must-have-a-board" = some .yes ∧
    evidence (organizationRules organs) "board-has-default-management-power" = some .yes ∧
    evidence (organizationRules { organs with boardExists := .no }) "foundation-must-have-a-board" = some .yes ∧
    evidence (organizationRules { organs with boardExists := .no }) "foundation-board-exists" = some .no ∧
    evidence (organizationRules { organs with charterAssignsManagementElsewhere := .yes })
      "board-has-default-management-power" = some .no ∧
    evidence (organizationRules { organs with charterAssignsManagementElsewhere := .yes })
      "management-follows-valid-charter-variation" = some .yes := by decide

theorem additionalBodiesRequireSpecificProvisions :
    evidence (organizationRules organs) "charter-may-create-another-organ" = some .yes ∧
    evidence (organizationRules organs) "additional-organ-has-all-three-charter-provisions" = some .yes ∧
    evidence (organizationRules { organs with powersDefined := .no })
      "charter-should-specify-formation-duties-and-powers" = some .yes ∧
    evidence (organizationRules { organs with powersDefined := .no })
      "additional-organ-has-all-three-charter-provisions" = some .no := by decide

theorem representationChecksActualMembersAndThirdPartyLimits :
    evidence (representationRules activeBoard) "board-is-statutory-representative" = some .yes ∧
    evidence (representationRules activeBoard) "outgoing-board-representation-within-authority" = some .yes ∧
    evidence (representationRules { activeBoard with actingMembers := ["Ada"] })
      "outgoing-board-representation-within-authority" = some .no ∧
    evidence (representationRules { activeBoard with actingMembers := ["Ada", "Fremder"] })
      "outgoing-board-representation-within-authority" = some .no ∧
    evidence (representationRules { activeBoard with actingMembers := ["Ada", "Ada"] })
      "outgoing-board-representation-within-authority" = some .unknown ∧
    evidence (representationRules { activeBoard with outwardRestrictionApplies := .yes })
      "outgoing-board-representation-within-authority" = some .no ∧
    evidence (representationRules { activeBoard with
      actingMembers := ["Ada"], charterChangesOutgoingRepresentation := .yes,
      actuallyMeetsCharterRepresentation := .yes }) "outgoing-board-representation-within-authority" =
      some .yes ∧
    evidence (representationRules { activeBoard with rosterAtAct := ["Ada"], actingMembers := ["Ada"] })
      "sole-board-member-represents-foundation" = some .yes ∧
    evidence (representationRules { activeBoard with rosterAtAct := ["Ada"], actingMembers := ["Ada"] })
      "sufficient-board-majority-by-default" = some .no := by decide

theorem oneServingMemberSufficesForIncomingDeclaration :
    evidence (representationRules received) "one-board-member-suffices-as-recipient" = some .yes ∧
    evidence (representationRules received) "sufficient-board-majority-by-default" = some .no ∧
    evidence (representationRules { received with recipientRemainedBoardMember := .no })
      "one-board-member-suffices-as-recipient" = some .no ∧
    evidence (representationRules { received with recipientRemainedBoardMember := .unknown })
      "one-board-member-suffices-as-recipient" = some .unknown := by decide

theorem associationAnalogiesRetainOwnScopeAndTiming :
    evidence (specialRepresentation currentFoundation AssociationOffices.demoSpecial)
      "special-representative-usual-transaction" = some .yes ∧
    evidence (specialRepresentation currentFoundation { AssociationOffices.demoSpecial with usualTransactionOfSector := .no })
      "special-representative-usual-transaction" = some .no ∧
    (organizationalLiability currentFoundation AssociationOffices.demoDamage).supported = true ∧
    (organizationalLiability currentFoundation
      { AssociationOffices.demoDamage with role := .other }).supported = false ∧
    evidence (insolvency currentFoundation concreteInsolvency) "board-must-petition-insolvency" = some .yes ∧
    evidence (insolvency currentFoundation concreteInsolvency)
      "board-member-jointly-liable-for-delay" = some .yes ∧
    evidence (insolvency currentFoundation { concreteInsolvency with applicationDelayed := .no })
      "board-member-jointly-liable-for-delay" = some .no := by decide

theorem decisionExcludesInterestedMembersAndRequiresMajority :
    evidence (decisionRules meeting) "foundation-meeting-resolution-meets-default-procedure" = some .yes ∧
    excluded conflictedMeeting "Ben" = true ∧
    excluded conflictedMeeting "Ada" = false ∧
    evidence (decisionRules conflictedMeeting) "foundation-meeting-resolution-meets-default-procedure" = some .no ∧
    evidence (decisionRules { meeting with resolution := { meeting.resolution with subjectInNotice := .no } })
      "foundation-meeting-resolution-meets-default-procedure" = some .no ∧
    evidence (decisionRules { meeting with moreThanOneMember := .no })
      "section-32-default-applies-to-organ" = some .no := by decide

theorem textAndCharterAlternativesRemainSeparateFromVotingExclusion :
    evidence (decisionRules circulating) "foundation-outside-meeting-text-resolution" = some .yes ∧
    evidence (decisionRules circulating) "foundation-meeting-resolution-meets-default-procedure" = some .no ∧
    evidence (decisionRules { circulating with resolution := { circulating.resolution with
      voters := [voter "Ada" .yes, { voter "Ben" .yes with consentInTextForm := .no }, voter "Clara" .yes] } })
      "foundation-outside-meeting-text-resolution" = some .no ∧
    excluded { conflictedMeeting with charterPrescribesDifferentProcedure := .yes } "Ben" = true ∧
    evidence (decisionRules { conflictedMeeting with
      charterPrescribesDifferentProcedure := .yes, followsDifferentProcedure := .yes,
      didNotCountDisqualifiedVotes := .no }) "foundation-organ-resolves-under-valid-charter-procedure" = some .no ∧
    evidence (decisionRules { conflictedMeeting with
      charterPrescribesDifferentProcedure := .yes, followsDifferentProcedure := .yes,
      didNotCountDisqualifiedVotes := .yes }) "foundation-organ-resolves-under-valid-charter-procedure" = some .yes :=
  by decide

theorem virtualOrganMeetingNeedsEarlierAuthorizingDecision :
    evidence (decisionRules virtualMeeting) "foundation-meeting-resolution-meets-default-procedure" = some .yes ∧
    evidence (decisionRules { virtualMeeting with resolution := { virtualMeeting.resolution with
      virtualEnablingDecision := ⟨some (occurred "Ermächtigung nach der Berufung" 11), .yes⟩ } })
      "foundation-meeting-resolution-meets-default-procedure" = some .no ∧
    evidence (decisionRules { virtualMeeting with resolution := { virtualMeeting.resolution with
      rightsInstructionsInNotice := .unknown } }) "foundation-meeting-resolution-meets-default-procedure" =
      some .unknown := by decide

private def sample (id description : String) (findings : List (Branch String)) : PackageCase :=
  ⟨id, description, findings, some currentFoundation.asOf, [], []⟩

def cases : List PackageCase := [
  sample "fo-organs" "Vorstand und zusätzliches Kuratorium mit vollständiger Satzungsregelung." (organizationRules organs),
  sample "fo-vacancy" "Tatsächlich fehlt ein Vorstand. Die Pflicht zur Einrichtung besteht weiter."
    (organizationRules { organs with boardExists := .no }),
  sample "fo-management-departure" "Für den bezeichneten Geschäftsbereich weist die Satzung die Leitung anders zu."
    (organizationRules { organs with charterAssignsManagementElsewhere := .yes }),
  sample "fo-missing-additional-powers" "Die Satzung nennt Bildung und Aufgaben, lässt aber die Befugnisse des weiteren Organs aus."
    (organizationRules { organs with powersDefined := .no }),
  sample "fo-majority" "Zwei von drei zugeordneten Vorstandsmitgliedern handeln gemeinsam." (representationRules activeBoard),
  sample "fo-single-board" "Die Stiftung hat genau ein Vorstandsmitglied, das für sie handelt."
    (representationRules { activeBoard with rosterAtAct := ["Ada"], actingMembers := ["Ada"] }),
  sample "fo-minority" "Eines von drei zugeordneten Vorstandsmitgliedern handelt allein."
    (representationRules { activeBoard with actingMembers := ["Ada"] }),
  sample "fo-duplicate-actor" "Dieselbe handelnde Person wird zweimal als Mehrheit gezählt. Der Befund bleibt offen."
    (representationRules { activeBoard with actingMembers := ["Ada", "Ada"] }),
  sample "fo-external-limit" "Die Mehrheit handelt in einem Bereich, den eine gegenüber Dritten wirksame Beschränkung ausschließt."
    (representationRules { activeBoard with outwardRestrictionApplies := .yes }),
  sample "fo-charter-single-representative" "Die konkrete wirksame Satzung erlaubt Einzelvertretung in diesem Bereich."
    (representationRules { activeBoard with
      actingMembers := ["Ada"], charterChangesOutgoingRepresentation := .yes, actuallyMeetsCharterRepresentation := .yes }),
  sample "fo-one-recipient" "Die Erklärung gegenüber der Stiftung wird an ein Vorstandsmitglied gerichtet."
    (representationRules received),
  sample "fo-no-membership-at-receipt" "Der bezeichnete Empfänger ist zum Empfangszeitpunkt kein Vorstandsmitglied."
    (representationRules { received with recipientRemainedBoardMember := .no }),
  sample "fo-special-representative" "Wirksam bestellter besonderer Vertreter handelt im üblichen Rahmen seines Geschäftskreises."
    (specialRepresentation currentFoundation AssociationOffices.demoSpecial),
  sample "fo-special-scope-open" "Die Üblichkeit dieses Geschäfts im zugewiesenen Geschäftskreis ist offen."
    (specialRepresentation currentFoundation { AssociationOffices.demoSpecial with usualTransactionOfSector := .unknown }),
  sample "fo-organ-damage" "Ein Vorstandsmitglied verursacht in zugewiesener Funktion einen ersatzfähigen Schaden eines Dritten."
    [organizationalLiability currentFoundation AssociationOffices.demoDamage],
  sample "fo-organ-private-act" "Der Schaden geht auf eine Handlung außerhalb der zugewiesenen Funktion zurück."
    [organizationalLiability currentFoundation { AssociationOffices.demoDamage with actingWithinAssignedFunctions := .no }],
  sample "fo-insolvency-delay" "Zahlungsunfähigkeit führt zur Antragspflicht. Eine schuldhafte Verzögerung verursacht dem Gläubiger Schaden."
    (insolvency currentFoundation concreteInsolvency),
  sample "fo-without-insolvency-delay" "Trotz Insolvenzgrund wurde der gebotene Antrag ohne Verzögerung gestellt."
    (insolvency currentFoundation { concreteInsolvency with applicationDelayed := .no }),
  sample "fo-meeting" "Ordnungsgemäß einberufenes Kuratorium entscheidet mit einfacher Mehrheit." (decisionRules meeting),
  sample "fo-vote-exclusion" "Die zweite Ja-Stimme betrifft das Geschäft mit diesem Organmitglied selbst."
    (decisionRules conflictedMeeting),
  sample "fo-no-subject-in-notice" "Die Berufung bezeichnet den Beschlussgegenstand nicht."
    (decisionRules { meeting with resolution := { meeting.resolution with subjectInNotice := .no } }),
  sample "fo-text-resolution" "Alle Organmitglieder stimmen außerhalb einer Versammlung in Textform zu." (decisionRules circulating),
  sample "fo-virtual-meeting" "Die Ermächtigung zur virtuellen Versammlung liegt vor der konkret zugegangenen Berufung."
    (decisionRules virtualMeeting),
  sample "fo-virtual-authority-late" "Die Ermächtigung zum virtuellen Verfahren wurde erst nach der konkreten Berufung geschaffen."
    (decisionRules { virtualMeeting with resolution := { virtualMeeting.resolution with
      virtualEnablingDecision := ⟨some (occurred "Ermächtigung nach der Berufung" 11), .yes⟩ } }),
  sample "fo-charter-with-exclusion" "Das wirksame Satzungsverfahren hält den gesetzlichen Stimmrechtsausschluss ein."
    (decisionRules { conflictedMeeting with
      charterPrescribesDifferentProcedure := .yes, followsDifferentProcedure := .yes, didNotCountDisqualifiedVotes := .yes }),
  sample "fo-charter-illegal-count" "Das abweichende Verfahren zählt die Stimme eines gesetzlich ausgeschlossenen Organmitglieds."
    (decisionRules { conflictedMeeting with
      charterPrescribesDifferentProcedure := .yes, followsDifferentProcedure := .yes, didNotCountDisqualifiedVotes := .no })]

def package : Package := ⟨"foundation-organs", "Organe, Vertretung und Beschlussfassung der Stiftung (§§ 84, 84b BGB)", cases⟩

end GermanLegalLean.BGB.FoundationOrgans
