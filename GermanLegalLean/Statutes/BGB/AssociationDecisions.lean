import GermanLegalLean.Statutes.BGB.PerformanceBreach

namespace GermanLegalLean.BGB.AssociationDecisions

open PerformanceBreach (Occurrence Record)

abbrev boardSource := "bgb.28.1.board-decisions"
abbrev assemblySource := "bgb.32.1.1.assembly-competence"
abbrev noticeSource := "bgb.32.1.2.notified-subject"
abbrev majoritySource := "bgb.32.1.3.majority-of-votes-cast"
abbrev hybridSource := "bgb.32.2.1.hybrid-assembly"
abbrev virtualSource := "bgb.32.2.2.virtual-assembly-resolution"
abbrev electronicSource := "bgb.32.2.3.notice-of-electronic-rights"
abbrev textSource := "bgb.32.3.1.unanimous-text-resolution"
abbrev amendmentSource := "bgb.33.1.1.charter-amendment-majority"
abbrev purposeSource := "bgb.33.1.2.unanimous-purpose-change"
abbrev purposeTextSource := "bgb.33.1.2.absent-member-text-consent"
abbrev approvalSource := "bgb.33.2.1.approval-after-state-grant"
abbrev interestVoteSource := "bgb.34.1.conflicted-voter"
abbrev specialRightSource := "bgb.35.1.special-rights-consent"
abbrev dutyToCallSource := "bgb.36.1.assembly-call-duty"
abbrev minoritySource := "bgb.37.1.1.minority-request"
abbrev authorizeSource := "bgb.37.2.1.court-authorized-call"
abbrev chairSource := "bgb.37.2.1.court-chair-orders"
abbrev courtSource := "bgb.37.2.2.competent-registry-court"
abbrev referenceSource := "bgb.37.2.3.reference-to-court-authorization"
abbrev transferSource := "bgb.38.1.membership-transfer-excluded"
abbrev inheritSource := "bgb.38.1.membership-inheritance-excluded"
abbrev exerciseSource := "bgb.38.2.exercise-by-another-excluded"
abbrev exitSource := "bgb.39.1.1.right-to-leave"
abbrev exitTermSource := "bgb.39.2.1.charter-exit-timing"
abbrev exitLimitSource := "bgb.39.2.1.limit-on-notice-period"
abbrev deviationSource := "bgb.40.1.dispositive-provisions"
abbrev mandatoryVoteSource := "bgb.40.2.mandatory-board-voter-exclusion"

inductive DeviationTarget where
  | boardRepresentation | boardAppointment | boardManagement | boardDecision | organLiabilityToMembers
  | memberDecision | amendment | membership | voterExclusion | other
  deriving BEq, Repr

def DeviationTarget.dispositive : DeviationTarget → Bool
  | .boardRepresentation | .boardAppointment | .boardManagement | .boardDecision
  | .organLiabilityToMembers | .memberDecision | .amendment | .membership => true
  | .voterExclusion | .other => false

def deviationRules (subject : String) (target : DeviationTarget) (contraryClause : Evidence)
    (boardDecision : Evidence) : List (Branch String) :=
  [⟨"charter-displaces-default", [deviationSource], subject,
    "Die wirksame abweichende Satzungsbestimmung verdrängt die bezeichnete nachgiebige Vorschrift in ihrem Umfang.",
    .all [.check "Die Vorschrift steht in § 40 Satz 1" target.dispositive,
      .fact "Genau diesen Punkt regelt eine wirksame abweichende Satzungsbestimmung" contraryClause [deviationSource]], none⟩,
   ⟨"board-voter-exclusion-mandatory", [mandatoryVoteSource], subject,
    "Der Stimmrechtsausschluss nach § 34 ist bei diesem Vorstandsbeschluss unabdingbar.",
    .all [.check "Die Bestimmung betrifft § 34" (target == .voterExclusion),
      .fact "Es geht um eine Beschlussfassung des Vorstands" boardDecision [mandatoryVoteSource]], none⟩]

inductive Body where
  | members | board
  deriving BEq, Repr

inductive Mode where
  | inPerson | hybrid | virtual | outsideMeeting
  deriving BEq, Repr

inductive SubjectClass where
  | ordinary | charter | purpose
  deriving BEq, Repr

inductive Vote where
  | yes | no | abstention | noVote | unknown | disputed
  deriving BEq, Repr

structure Voter where
  id : String
  belongsToBody : Evidence := .unknown
  transactionWithVoter : Evidence := .unknown
  litigationWithVoter : Evidence := .unknown
  vote : Vote := .unknown
  attended : Evidence := .unknown
  expressConsent : Evidence := .unknown
  consentInTextForm : Evidence := .unknown
  deriving Repr

def Voter.belongs (v : Voter) : Guard := .fact s!"{v.id}: Mitglied des entscheidenden Organs" v.belongsToBody

def Voter.conflicted (v : Voter) : Guard := .any [
  .fact s!"{v.id}: Der Gegenstand ist ein Rechtsgeschäft des Vereins mit dieser Person"
    v.transactionWithVoter [interestVoteSource],
  .fact s!"{v.id}: Der Gegenstand ist die Einleitung oder Erledigung eines Rechtsstreits des Vereins mit dieser Person"
    v.litigationWithVoter [interestVoteSource]]

def Voter.canVote (v : Voter) : Guard := .all [v.belongs, .deny v.conflicted]

/-- The vote ledger admits a tally only when each potentially counted entry is resolved. -/
def Voter.boundForTally (v : Voter) : Guard :=
  match v.vote with
  | .yes | .no => .any [v.canVote, .deny v.canVote]
  | .abstention | .noVote => .top
  | .unknown => .any [.deny v.canVote, .fact s!"{v.id}: Inhalt einer möglichen Stimme" .unknown [majoritySource]]
  | .disputed => .any [.deny v.canVote, .fact s!"{v.id}: Inhalt einer möglichen Stimme" .disputed [majoritySource]]

structure Resolution where
  subject : String
  asOf : Tick
  body : Body
  mode : Mode
  classification : SubjectClass := .ordinary
  decision : Occurrence
  moreThanOneBoardMember : Evidence := .unknown
  matterInBodyCompetence : Evidence := .unknown
  contraryBoardProcedure : Evidence := .unknown
  contraryAssemblyNotice : Evidence := .unknown
  contraryAssemblyMode : Evidence := .unknown
  contraryAssemblyProcedure : Evidence := .unknown
  contraryAmendmentProcedure : Evidence := .unknown
  contraryAuthorityApproval : Evidence := .unknown
  notice : Record Occurrence := {}
  subjectInNotice : Evidence := .unknown
  hybridProvidedInNotice : Evidence := .unknown
  virtualEnablingDecision : Record Occurrence := {}
  electronicParticipationRequired : Evidence := .unknown
  rightsInstructionsInNotice : Evidence := .unknown
  votesComplete : Evidence := .unknown
  fullRoster : Evidence := .unknown
  voters : List Voter := []
  excludedMembersMustConsentOutside : Evidence := .unknown
  capacityAcquiredByGrant : Evidence := .unknown
  competentAuthorityApproval : Record Occurrence := {}
  deriving Repr

def Resolution.occurred (f : Resolution) : Guard := .all [
  .check "Beschlussgegenstand identifiziert" (!f.subject.isEmpty),
  f.decision.observed f.asOf "Beschlussfassung" []]

def Resolution.boardScope (f : Resolution) : Guard := .all [
  .check "Der Vorstand fasst den Beschluss" (f.body == .board),
  .fact "Vorstand besteht aus mehreren Personen" f.moreThanOneBoardMember [boardSource]]

def Resolution.boardReferral (f : Resolution) : Guard := .all [f.boardScope,
  .deny (.fact "Satzung bestimmt ein anderes Verfahren für diesen Vorstandsbeschluss"
    f.contraryBoardProcedure [deviationSource])]

def Resolution.competent (f : Resolution) : Guard :=
  .fact "Der konkrete Gegenstand liegt in der Zuständigkeit des entscheidenden Organs"
    f.matterInBodyCompetence [assemblySource]

def Resolution.memberScope (f : Resolution) : Guard := .check "Mitgliederversammlung entscheidet" (f.body == .members)

def Resolution.section32 (f : Resolution) : Guard := .any [f.memberScope, f.boardReferral]

def assemblyDefault (label : String) (contraryClause : Evidence) : Guard :=
  .deny (.fact label contraryClause [deviationSource])

def Resolution.meetingNotice (f : Resolution) (checkNotice : Occurrence → Guard) : Guard :=
  f.notice.guard "Einschlägige Berufung" [noticeSource] fun n => .all [
    n.observed (min f.asOf f.decision.atTime) "Berufung spätestens zur Beschlussfassung" [noticeSource], checkNotice n]

def Resolution.hybridPermission (f : Resolution) : Guard := .all [
  .check "Hybride Versammlung" (f.mode == .hybrid), f.meetingNotice fun _ =>
    .fact "Berufung eröffnet Teilnahme vor Ort und elektronische Rechtsausübung"
      f.hybridProvidedInNotice [hybridSource]]

def Resolution.virtualPermission (f : Resolution) : Guard := .all [
  .check "Rein virtuelle Versammlung" (f.mode == .virtual),
  f.meetingNotice fun call => f.virtualEnablingDecision.guard "Ermächtigender Beschluss über künftige virtuelle Versammlungen"
    [virtualSource] fun prior => .all [
      prior.observed call.atTime "Wirksamer Ermächtigungsbeschluss" [virtualSource],
      .check "Der Ermächtigungsbeschluss ging der konkreten Berufung voraus" (prior.atTime < call.atTime)],
  .fact "Teilnahme und Ausübung der übrigen Rechte erfolgen elektronisch ohne Versammlungsort für die Mitglieder"
    f.electronicParticipationRequired [virtualSource]]

def Resolution.electronicNotice (f : Resolution) : Guard := .all [
  .check "Hybride oder virtuelle Versammlung" (f.mode == .hybrid || f.mode == .virtual),
  f.meetingNotice fun _ => .fact "Die Berufung gibt den Weg zur elektronischen Ausübung der Mitgliedsrechte an"
    f.rightsInstructionsInNotice [electronicSource]]

def Resolution.noticeIncludesSubject (f : Resolution) : Guard :=
  f.meetingNotice fun _ => .fact "Der Beschlussgegenstand war in der Berufung hinreichend bezeichnet"
    f.subjectInNotice [noticeSource]

def Resolution.modePermitted (f : Resolution) : Guard :=
  match f.mode with
  | .inPerson => .top
  | .hybrid => .all [assemblyDefault "Satzung bestimmt ein anderes Hybridverfahren" f.contraryAssemblyMode,
      f.hybridPermission, f.electronicNotice]
  | .virtual => .all [assemblyDefault "Satzung bestimmt ein anderes virtuelles Verfahren" f.contraryAssemblyMode,
      f.virtualPermission, f.electronicNotice]
  | .outsideMeeting => .bottom

def Resolution.distinctVoters (f : Resolution) : Guard :=
  let ids := f.voters.map (·.id)
  .fact "Personen sind eindeutig identifiziert und je einmal erfasst"
    (if ids.all (fun id => !id.isEmpty) && ids.eraseDups.length == ids.length then .yes else .disputed)

private def completeEvidence : Evidence → Evidence
  | .no => .unknown
  | evidence => evidence

def Resolution.completeTally (f : Resolution) : Guard := .all [
  f.distinctVoters,
  .fact "Die Beweisakte erfasst alle abgegebenen Stimmen" (completeEvidence f.votesComplete) [majoritySource],
  .all (f.voters.map Voter.boundForTally)]

def Resolution.voteCount (f : Resolution) (choice : Vote) : Nat :=
  (f.voters.filter fun entry => entry.vote == choice && entry.canVote.established).length

def Resolution.majority (f : Resolution) : Guard :=
  let yes := f.voteCount .yes
  let no := f.voteCount .no
  .all [f.completeTally, if f.completeTally.established then
    .check s!"Abgegebene gültige Sachstimmen: {yes} Ja und {no} Nein. Ja überwiegt." (no < yes) else .top]

def Resolution.threeQuarters (f : Resolution) : Guard :=
  let yes := f.voteCount .yes
  let total := yes + f.voteCount .no
  .all [f.completeTally, if f.completeTally.established then
    .check s!"Mindestens drei Viertel Zustimmung unter {total} gültigen Sachstimmen"
      (0 < total && 3 * total ≤ 4 * yes) else .top]

def Resolution.roster (f : Resolution) (sources : List String) : Guard := .all [
  f.distinctVoters, .fact "Die vollständige Liste enthält zugehörige Personen"
    (if f.voters.any (fun v => v.belongs.established) then .yes else .unknown) sources,
  .fact "Alle Personen des entscheidenden Organs sind vollständig aufgeführt" (completeEvidence f.fullRoster) sources,
  .all (f.voters.map fun v => .any [v.belongs, .deny v.belongs])]

def Resolution.unanimous (f : Resolution) (sources : List String) : Guard := .all [
  f.roster sources, .all (f.voters.map fun v => .any [ .deny v.belongs,
    .fact s!"{v.id}: Zustimmung zu genau diesem Beschluss" v.expressConsent sources])]

def Resolution.allText (f : Resolution) : Guard := .all [f.roster [textSource],
  .all (f.voters.map fun v =>
    let excludedFromConsent := Guard.all [v.conflicted,
      .deny (.fact "Der Stimmrechtsausschluss lässt die Zustimmungspflicht außerhalb der Versammlung bestehen"
        f.excludedMembersMustConsentOutside [interestVoteSource, textSource])]
    .any [.deny v.belongs, excludedFromConsent, .all [
      .fact s!"{v.id}: Zustimmung zu genau diesem Beschluss" v.expressConsent [textSource],
      .fact s!"{v.id}: Zustimmung in Textform abgegeben" v.consentInTextForm [textSource]]])]

def Resolution.purposeConsents (f : Resolution) : Guard := .all [f.unanimous [purposeSource],
  .all (f.voters.map fun v => .any [
    .deny v.belongs,
    .fact s!"{v.id}: Bei der Versammlung erschienen" (if f.mode == .outsideMeeting then .no else v.attended)
      [purposeTextSource],
    .fact s!"{v.id}: Zustimmung in Textform abgegeben" v.consentInTextForm [purposeTextSource]])]

def Resolution.amendmentScope (f : Resolution) : Guard := .all [f.memberScope, f.competent,
  .check "Die Änderung betrifft Satzung oder Zweck" (f.classification != .ordinary)]

def Resolution.granted (f : Resolution) : Guard :=
  .fact "Rechtsfähigkeit des Vereins beruht auf staatlicher Verleihung" f.capacityAcquiredByGrant [approvalSource]

def Resolution.approval (f : Resolution) : Guard :=
  f.competentAuthorityApproval.guard "Wirksame Genehmigung der zuständigen Behörde für diese Änderung"
    [approvalSource] (·.observed f.asOf "Genehmigung der bezeichneten Satzungsänderung" [approvalSource])

def resolutionRules (f : Resolution) : List (Branch String) :=
  let s := f.subject
  let occurs := f.occurred
  let regular := Guard.all [occurs, f.section32, f.competent]
  let noticeScope := assemblyDefault "Satzung verdrängt die Pflicht zur Gegenstandsangabe in der Berufung"
    f.contraryAssemblyNotice
  let modeScope := Guard.all [f.section32,
    assemblyDefault "Satzung bestimmt ein anderes elektronisches Versammlungsverfahren" f.contraryAssemblyMode]
  let voteScope := assemblyDefault "Satzung verdrängt die Mehrheits- oder Zustimmungsregel für diesen Beschluss"
    f.contraryAssemblyProcedure
  let ordinaryMeeting := Guard.all [regular, f.modePermitted, noticeScope, f.noticeIncludesSubject, voteScope]
  let change := Guard.all [occurs, f.amendmentScope,
    assemblyDefault "Satzung verdrängt die Zustimmungsregel für diese Satzungs- oder Zweckänderung"
      f.contraryAmendmentProcedure]
  let approvalScope := Guard.all [occurs, f.amendmentScope, f.granted,
    assemblyDefault "Eine gerade für die behördliche Genehmigung wirksame Ausnahme steht fest"
      f.contraryAuthorityApproval]
  let purposeChange := Guard.all [change, .check "Beschluss ändert den Vereinszweck" (f.classification == .purpose)]
  let ordinaryChange := Guard.all [change,
    .check "Satzungsänderung ohne Zweckänderung" (f.classification == .charter)]
  [⟨"board-referral", [boardSource, deviationSource], s,
    "Für die Beurteilung dieses Beschlusses gelten §§ 32 und 34 entsprechend.",
    .all [occurs, f.boardReferral], some f.decision.atTime⟩,
   ⟨"assembly-competence", [assemblySource], s,
    "Die Beschlussfassung in der Mitgliederversammlung ist für diese Angelegenheit eröffnet.",
    .all [regular, f.memberScope, .check "Versammlung" (f.mode != .outsideMeeting)], some f.decision.atTime⟩,
   ⟨"subject-notified", [noticeSource], s, "Der Gegenstand war bei der Berufung bezeichnet.",
    .all [regular, noticeScope, .check "Versammlung" (f.mode != .outsideMeeting), f.noticeIncludesSubject], none⟩,
   ⟨"hybrid-assembly", [hybridSource], s, "Die Berufung eröffnet die hybride Versammlungsform.",
    .all [modeScope, f.hybridPermission], none⟩,
   ⟨"virtual-assembly", [virtualSource], s,
    "Ein vorausgegangener Beschluss und die elektronische Teilnahmebedingung tragen die virtuelle Versammlungsform.",
    .all [modeScope, f.virtualPermission], none⟩,
   ⟨"electronic-rights-notified", [electronicSource], s,
    "Die Berufung beschreibt den elektronischen Weg zur Rechtsausübung.", .all [modeScope, f.electronicNotice], none⟩,
   ⟨"ordinary-meeting-majority", [majoritySource, noticeSource], s,
    "Der gewöhnliche Versammlungsbeschluss erfüllt im Prüfbereich des § 32 die Mehrheits- und Berufungsbedingungen.",
    .all [ordinaryMeeting, .check "Gewöhnlicher Beschlussgegenstand" (f.classification == .ordinary),
      f.majority], some f.decision.atTime⟩,
   ⟨"unanimous-text-resolution", [textSource], s,
    "Alle Mitglieder haben dem Beschluss außerhalb einer Versammlung in Textform zugestimmt.",
    .all [regular, voteScope, .check "Keine Versammlung" (f.mode == .outsideMeeting), f.allText], some f.decision.atTime⟩,
   ⟨"charter-qualified-majority", [amendmentSource, noticeSource], s,
    "Die gewöhnliche Satzungsänderung erfüllt im geprüften Ausschnitt das Beschlussverfahren und die Dreiviertelanforderung.",
    .all [ordinaryChange, f.section32, .any [
      .all [f.modePermitted, noticeScope, f.noticeIncludesSubject, f.threeQuarters],
      .all [voteScope, .check "Keine Versammlung" (f.mode == .outsideMeeting), f.allText]]], some f.decision.atTime⟩,
   ⟨"purpose-unanimity", [purposeSource], s,
    "Alle Mitglieder haben der Zweckänderung zugestimmt.", .all [purposeChange, f.unanimous [purposeSource]], none⟩,
   ⟨"purpose-absent-text-consent", [purposeTextSource, purposeSource], s,
    "Die Zustimmungen aller Mitglieder und die erforderliche Textform der nicht erschienenen Mitglieder sind belegt.",
    .all [purposeChange, f.purposeConsents], none⟩,
   ⟨"charter-approval-required", [approvalSource], s,
    "Für die Satzungsänderung ist die Genehmigung der zuständigen Behörde erforderlich.", approvalScope, none⟩,
   ⟨"charter-required-approval-present", [approvalSource], s,
    "Die für diese Änderung erforderliche behördliche Genehmigung liegt vor.",
    .all [approvalScope, f.approval], none⟩] ++
  f.voters.map fun v =>
    ⟨"conflicted-voter-excluded", [interestVoteSource] ++
        (if f.body == .board then [mandatoryVoteSource] else []), v.id,
      "Diese Person ist bei dem bezeichneten Gegenstand vom Stimmrecht ausgeschlossen.",
      .all [occurs, .any [f.memberScope, f.boardScope], v.belongs, v.conflicted], some f.decision.atTime⟩

structure ProtectedRight where
  member : String
  decision : Occurrence
  asOf : Tick
  byMemberAssembly : Evidence := .unknown
  specialRightAffected : Evidence := .unknown
  memberConsented : Evidence := .unknown
  deriving Repr

def specialRightRules (f : ProtectedRight) : List (Branch String) :=
  let scope := Guard.all [.check "Betroffenes Mitglied identifiziert" (!f.member.isEmpty),
    f.decision.observed f.asOf "Mitgliederbeschluss" [specialRightSource],
    .fact "Beschluss stammt aus der Mitgliederversammlung" f.byMemberAssembly [specialRightSource],
    .fact "Das bezeichnete Sonderrecht des Mitglieds wird beeinträchtigt" f.specialRightAffected [specialRightSource]]
  let consent := Guard.fact "Betroffenes Mitglied hat dieser Beeinträchtigung zugestimmt"
    f.memberConsented [specialRightSource]
  [⟨"special-right-needs-consent", [specialRightSource], f.member,
      "Die Beeinträchtigung des Sonderrechts verlangt die Zustimmung dieses Mitglieds.", scope, none⟩,
   ⟨"special-right-consent-present", [specialRightSource], f.member,
      "Die erforderliche Zustimmung zur Beeinträchtigung des Sonderrechts liegt vor.",
      .all [scope, consent], none⟩,
   ⟨"special-right-impairment-blocked", [specialRightSource], f.member,
      "Der Beschluss kann dieses Sonderrecht mangels Zustimmung im geprüften Umfang nicht beeinträchtigen.",
      .all [scope, .deny consent], none⟩]

structure Ratio where
  numerator : Nat
  denominator : Nat
  deriving Repr

def Ratio.test (f : Ratio) (supporters members : Nat) : Guard := .all [
  .check "Gültiger positiver Anteil innerhalb der Gesamtmitgliedschaft"
    (0 < f.numerator && f.numerator ≤ f.denominator),
  .check s!"{supporters} der {members} Mitglieder erreichen mindestens {f.numerator}/{f.denominator}"
    (f.numerator * members ≤ f.denominator * supporters)]

structure MinorityCall where
  association : String
  asOf : Tick
  charterRequiresCall : Evidence := .unknown
  associationInterestRequiresCall : Evidence := .unknown
  petition : Record Occurrence := {}
  eligibleApplicants : Option Nat := none
  totalMembers : Option Nat := none
  specifiedCharterQuota : Evidence := .unknown
  charterQuota : Option Ratio := none
  inWriting : Evidence := .unknown
  specifiesPurpose : Evidence := .unknown
  specifiesReasons : Evidence := .unknown
  refusedOrUnfulfilled : Evidence := .unknown
  courtKeepsRegistryForSeat : Evidence := .unknown
  authorization : Record Occurrence := {}
  sameApplicantsAuthorized : Evidence := .unknown
  chairOrder : Record Occurrence := {}
  callByApplicants : Record Occurrence := {}
  referencesAuthorization : Evidence := .unknown
  deriving Repr

def MinorityCall.quorum (f : MinorityCall) : Guard :=
  let charter := Guard.fact "Satzung bestimmt einen Anteil für das Minderheitsverlangen"
    f.specifiedCharterQuota [minoritySource]
  match f.eligibleApplicants, f.totalMembers with
  | some yes, some all => .all [
      if all == 0 || all < yes then
        .fact "Mitglieder- und Antragstellerzahl sind widerspruchsfrei" .disputed [minoritySource]
      else .any [ .all [.deny charter, (Ratio.mk 1 10).test yes all],
        .all [charter, match f.charterQuota with
          | some share => share.test yes all
          | none => .fact "Satzungsquote festgestellt" .unknown [minoritySource]] ]]
  | _, _ => .fact "Mitgliederzahl und Zahl der beteiligten Mitglieder am Verlangen ermittelt"
      .unknown [minoritySource]

def MinorityCall.validRequest (f : MinorityCall) : Guard := .all [
  .check "Verein zum konkreten Verlangen identifiziert" (!f.association.isEmpty), f.quorum,
  f.petition.guard "Verlangen derselben Antragsteller" [minoritySource]
    (·.observed f.asOf "Minderheitsverlangen" [minoritySource]),
  .fact "Verlangen ist schriftlich" f.inWriting [minoritySource],
  .fact "Zweck ist angegeben" f.specifiesPurpose [minoritySource],
  .fact "Gründe sind angegeben" f.specifiesReasons [minoritySource]]

def MinorityCall.jurisdiction (f : MinorityCall) : Guard :=
  .fact "Amtsgericht führt für den Sitzbezirk das Vereinsregister"
    f.courtKeepsRegistryForSeat [courtSource]

def MinorityCall.courtRoute (f : MinorityCall) : Guard := .all [f.validRequest, f.jurisdiction,
  .fact "Dem konkreten Minderheitsverlangen wird nicht entsprochen" f.refusedOrUnfulfilled [authorizeSource]]

def MinorityCall.requestPrecedesOrder (f : MinorityCall) (order : Occurrence) : Guard :=
  match f.petition.selected with
  | some request => request.observed order.atTime "Dem Beschluss zugrunde liegendes Minderheitsverlangen" [authorizeSource]
  | none =>
    match f.petition.closed with
    | .yes | .disputed => .fact "Verlangensakte und zugehörige gerichtliche Entscheidung sind vereinbar"
        .disputed [authorizeSource]
    | .no | .unknown => .top

def MinorityCall.authorized (f : MinorityCall) (atTime : Tick) : Guard := .all [
  .check "Verein zum konkreten Verlangen identifiziert" (!f.association.isEmpty), f.jurisdiction,
  .fact "Die Ermächtigung betrifft dieselben Mitglieder, die das Verlangen gestellt haben"
    f.sameApplicantsAuthorized [authorizeSource],
  f.authorization.guard "Wirksame gerichtliche Ermächtigung" [authorizeSource]
    fun order => .all [order.observed atTime "Gerichtliche Ermächtigung" [authorizeSource],
      f.requestPrecedesOrder order]]

def callRules (f : MinorityCall) : List (Branch String) :=
  let s := f.association
  let authorizedCall := f.callByApplicants.guard "Berufung durch die Antragsteller" [referenceSource]
    fun call => .all [call.observed f.asOf "Berufung durch ermächtigte Antragsteller" [referenceSource],
      f.authorized call.atTime]
  [⟨"assembly-required-by-charter-or-interest", [dutyToCallSource], s,
    "Die Mitgliederversammlung ist aufgrund der Satzung oder des Vereinsinteresses zu berufen.",
    .all [.check "Verein identifiziert" (!s.isEmpty), .any [
      .fact "Satzung verlangt die Versammlung für diesen Anlass" f.charterRequiresCall [dutyToCallSource],
      .fact "Vereinsinteresse erfordert die Versammlung" f.associationInterestRequiresCall [dutyToCallSource]]], none⟩,
   ⟨"assembly-required-by-minority", [minoritySource], s,
    "Die Mitgliederversammlung ist auf das qualifizierte und schriftliche Minderheitsverlangen zu berufen.", f.validRequest, none⟩,
   ⟨"court-could-authorize-applicants", [authorizeSource, courtSource], s,
    "Das Registergericht kann die Antragsteller zur Berufung ermächtigen.", f.courtRoute, none⟩,
   ⟨"court-could-regulate-chair", [chairSource, courtSource], s,
    "Das Registergericht kann Anordnungen zur Führung des Vorsitzes treffen.", f.courtRoute, none⟩,
   ⟨"court-order-regulates-chair", [chairSource], s,
    "Eine einschlägige gerichtliche Anordnung zur Führung des Vorsitzes liegt vor.",
    .all [f.jurisdiction, f.chairOrder.guard "Wirksame Anordnung zum Vorsitz" [chairSource]
      fun order => .all [order.observed f.asOf "Gerichtliche Anordnung zum Vorsitz" [chairSource],
        f.requestPrecedesOrder order]], none⟩,
   ⟨"call-must-reference-authorization", [referenceSource], s,
    "Bei dieser Berufung durch die Antragsteller ist auf die gerichtliche Ermächtigung Bezug zu nehmen.", authorizedCall, none⟩,
   ⟨"authorized-call-references-order", [referenceSource], s,
    "Die geprüfte Berufung nimmt auf die einschlägige Ermächtigung Bezug.",
    .all [authorizedCall, .fact "Berufung verweist auf die Ermächtigung" f.referencesAuthorization [referenceSource]], none⟩]

inductive ExitRestriction where
  | unrestricted | fiscalYearEnd | noticeMonths (months : Nat) | otherNoticePeriod (withinTwoYears : Evidence)
  | unknown
  deriving Repr

structure Membership where
  member : String
  membershipExists : Evidence := .unknown
  contraryCharterOnTransfer : Evidence := .unknown
  contraryCharterOnInheritance : Evidence := .unknown
  contraryCharterOnExercise : Evidence := .unknown
  exitTiming : ExitRestriction := .unknown
  noticeElapsedAtExit : Evidence := .unknown
  fiscalYearEndAtExit : Evidence := .unknown
  deriving Repr

def Membership.scope (f : Membership) : Guard := .all [
  .check "Mitglied identifiziert" (!f.member.isEmpty), .fact "Mitgliedschaft belegt" f.membershipExists]

def ExitRestriction.cap : ExitRestriction → Guard
  | .noticeMonths n => .check s!"{n} volle Monate liegen innerhalb von 24 Monaten" (n ≤ 24)
  | .otherNoticePeriod evidence => .fact "Die rechtlich bestimmte Kündigungsfrist beträgt höchstens zwei Jahre"
      evidence [exitLimitSource]
  | .unknown => .fact "Satzungsmäßige Kündigungsfrist ist festgestellt" .unknown [exitLimitSource]
  | .unrestricted | .fiscalYearEnd => .bottom

def Membership.timedExit (f : Membership) : Guard :=
  match f.exitTiming with
  | .unrestricted => .top
  | .fiscalYearEnd => .fact "Bezeichneter Austritt erfolgt zum Schluss des Geschäftsjahrs"
      f.fiscalYearEndAtExit [exitTermSource]
  | timing@(.noticeMonths _) | timing@(.otherNoticePeriod _) => .all [timing.cap,
      .fact "Die rechtswirksame Kündigungsfrist ist zum bezeichneten Austrittszeitpunkt abgelaufen"
        f.noticeElapsedAtExit [exitTermSource]]
  | .unknown => .fact "Einschlägige zeitliche Satzungsregel zum Austritt geklärt" .unknown [exitTermSource]

def Membership.restrictionPermitted (f : Membership) : Guard :=
  match f.exitTiming with
  | .fiscalYearEnd => .top
  | timing@(.noticeMonths _) | timing@(.otherNoticePeriod _) => timing.cap
  | .unrestricted => .bottom
  | .unknown => .fact "Bezeichnete Austrittsmodalität ist geklärt" .unknown [exitTermSource]

def membershipRules (f : Membership) : List (Branch String) :=
  let s := f.member
  let ordinarily (label : String) (found : Evidence) :=
    Guard.all [f.scope, .deny (.fact label found [deviationSource])]
  [⟨"membership-not-transferable", [transferSource, deviationSource], s,
    "Die Mitgliedschaft ist im geprüften Satzungsregime nicht übertragbar.",
    ordinarily "Wirksam abweichende Satzungsbestimmung zur Übertragbarkeit" f.contraryCharterOnTransfer, none⟩,
   ⟨"membership-not-inheritable", [inheritSource, deviationSource], s,
    "Die Mitgliedschaft ist im geprüften Satzungsregime nicht vererblich.",
    ordinarily "Wirksam abweichende Satzungsbestimmung zur Vererblichkeit" f.contraryCharterOnInheritance, none⟩,
   ⟨"membership-rights-not-delegable", [exerciseSource, deviationSource], s,
    "Die Ausübung der Mitgliedschaftsrechte kann im geprüften Satzungsregime keinem anderen überlassen werden.",
    ordinarily "Wirksam abweichende Satzungsbestimmung zur Rechtsausübung" f.contraryCharterOnExercise, none⟩,
   ⟨"member-entitled-to-leave", [exitSource], s,
    "Das Mitglied ist zum Austritt aus dem Verein berechtigt.", f.scope, none⟩,
   ⟨"charter-may-limit-exit-time", [exitTermSource], s,
    "Die Satzung darf die bezeichnete zeitliche Austrittsmodalität festlegen.",
    .all [f.scope, f.restrictionPermitted], none⟩,
   ⟨"term-within-statutory-limit", [exitLimitSource], s,
    "Die bezeichnete Kündigungsfrist überschreitet die gesetzliche Höchstgrenze von zwei Jahren nicht.",
    .all [f.scope, f.exitTiming.cap], none⟩,
   ⟨"exit-time-permitted", [exitTermSource, exitSource], s,
    "Der bezeichnete Zeitpunkt erfüllt die gesetzlich zulässigen zeitlichen Austrittsbedingungen.",
    .all [f.scope, f.timedExit], none⟩]

private def taken (event : String) (atTime : Tick) : Occurrence := ⟨event, atTime, .yes⟩

private def recorded (event : Occurrence) : Record Occurrence := ⟨some event, .yes⟩

private def voter (id : String) (vote : Vote) : Voter := {
  id, vote, belongsToBody := .yes, transactionWithVoter := .no, litigationWithVoter := .no,
  attended := .yes, expressConsent := .yes, consentInTextForm := .yes }

private def ada := voter "Ada" .yes
private def ben := voter "Ben" .yes
private def clara := { voter "Clara" .no with expressConsent := .no, consentInTextForm := .no }
private def duru := voter "Duru" .abstention
private def emi := voter "Emi" .abstention

private def met : Resolution := {
  subject := "Beschluss A", asOf := 30, body := .members, mode := .inPerson,
  decision := taken "Beschluss A" 20, matterInBodyCompetence := .yes,
  notice := recorded (taken "Berufung zu A" 10), subjectInNotice := .yes,
  contraryBoardProcedure := .no, contraryAssemblyNotice := .no, contraryAssemblyMode := .no,
  contraryAssemblyProcedure := .no, contraryAmendmentProcedure := .no, contraryAuthorityApproval := .no,
  votesComplete := .yes, fullRoster := .yes, voters := [ada, ben, clara, duru, emi] }

private def board : Resolution := { met with body := .board, moreThanOneBoardMember := .yes }

private def boardClash : Resolution := { board with
  voters := [{ ada with transactionWithVoter := .yes }, ben, clara, duru, emi] }

private def hybrid : Resolution := { met with
  mode := .hybrid, hybridProvidedInNotice := .yes,
  rightsInstructionsInNotice := .yes }

private def virtual : Resolution := { hybrid with
  mode := .virtual,
  virtualEnablingDecision := recorded (taken "Ermächtigung zur virtuellen Berufung" 7),
  electronicParticipationRequired := .yes }

private def textVote : Resolution := { met with mode := .outsideMeeting, voters := [ada, ben] }

private def amendment : Resolution := { met with
  classification := .charter,
  voters := [ada, ben, clara, voter "Emi" .yes], capacityAcquiredByGrant := .yes,
  competentAuthorityApproval := recorded (taken "Behördliche Genehmigung der Änderung A" 25) }

private def purposeChange : Resolution := { amendment with
  classification := .purpose,
  voters := [ada, { ben with attended := .no }, duru, emi] }

private def purposeMissingText : Resolution := { purposeChange with
  voters := [ada, { ben with attended := .no, consentInTextForm := .no }] }

private def right : ProtectedRight := {
  member := "Ada", decision := met.decision, asOf := 30, byMemberAssembly := .yes,
  specialRightAffected := .yes, memberConsented := .no }

private def minorityRequest : MinorityCall := {
  association := "Verein V", asOf := 30, charterRequiresCall := .no,
  associationInterestRequiresCall := .no,
  petition := recorded (taken "Verlangen von Ada und Ben" 6), eligibleApplicants := some 2,
  totalMembers := some 19, specifiedCharterQuota := .no, inWriting := .yes, specifiesPurpose := .yes,
  specifiesReasons := .yes, refusedOrUnfulfilled := .yes, courtKeepsRegistryForSeat := .yes,
  authorization := recorded (taken "Ermächtigung von Ada und Ben" 14), sameApplicantsAuthorized := .yes,
  chairOrder := recorded (taken "Anordnung zum Vorsitz" 14),
  callByApplicants := recorded (taken "Berufung durch Ada und Ben" 22), referencesAuthorization := .yes }

private def quotaRequest : MinorityCall := { minorityRequest with
  specifiedCharterQuota := .yes,
  charterQuota := some ⟨1, 5⟩, totalMembers := some 10 }

private def membership : Membership := {
  member := "Ada", membershipExists := .yes, contraryCharterOnTransfer := .no,
  contraryCharterOnInheritance := .no, contraryCharterOnExercise := .no,
  exitTiming := .noticeMonths 24, noticeElapsedAtExit := .yes, fiscalYearEndAtExit := .no }

private def result (findings : List (Branch String)) (id : String) : Option Evidence :=
  (findings.find? fun b => b.id == id).map fun branch =>
    if branch.supported then .yes else if branch.guard.established false then .no else .unknown

theorem boardCountsOnlyVotedAdmissibleOptions :
    result (resolutionRules board) "board-referral" = some .yes ∧
    result (resolutionRules board) "ordinary-meeting-majority" = some .yes ∧
    result (resolutionRules boardClash) "conflicted-voter-excluded" = some .yes ∧
    result (resolutionRules boardClash) "ordinary-meeting-majority" = some .no ∧
    result (resolutionRules { boardClash with contraryBoardProcedure := .yes })
      "conflicted-voter-excluded" = some .yes ∧
    result (resolutionRules { boardClash with moreThanOneBoardMember := .no }) "board-referral" = some .no ∧
    result (resolutionRules { board with voters := [{ ada with litigationWithVoter := .unknown }, ben, clara] })
      "ordinary-meeting-majority" = some .unknown := by decide

theorem assemblyCompetenceNoticeAndTallyAreSeparate :
    result (resolutionRules met) "assembly-competence" = some .yes ∧
    result (resolutionRules { met with matterInBodyCompetence := .no }) "assembly-competence" = some .no ∧
    result (resolutionRules { met with subjectInNotice := .no }) "ordinary-meeting-majority" = some .no ∧
    result (resolutionRules { met with votesComplete := .no, voters := [clara] })
      "ordinary-meeting-majority" = some .unknown ∧
    result (resolutionRules { met with contraryAssemblyProcedure := .yes }) "subject-notified" = some .yes := by decide

theorem digitalNoticeAndAuthorizationHaveIndependentWitnesses :
    result (resolutionRules { hybrid with asOf := 15 }) "hybrid-assembly" = some .yes ∧
    result (resolutionRules { hybrid with asOf := 15 }) "ordinary-meeting-majority" = some .no ∧
    result (resolutionRules virtual) "virtual-assembly" = some .yes ∧
    result (resolutionRules { virtual with virtualEnablingDecision := recorded (taken "Zu spät" 12) })
      "virtual-assembly" = some .no ∧
    result (resolutionRules { virtual with rightsInstructionsInNotice := .no }) "virtual-assembly" = some .yes ∧
    result (resolutionRules { virtual with rightsInstructionsInNotice := .no }) "ordinary-meeting-majority" = some .no := by decide

theorem outsideMeetingConsentUsesActualMembershipAndText :
    result (resolutionRules textVote) "unanimous-text-resolution" = some .yes ∧
    result (resolutionRules { textVote with voters := [ada, { ben with consentInTextForm := .no }] })
      "unanimous-text-resolution" = some .no ∧
    result (resolutionRules { textVote with fullRoster := .no }) "unanimous-text-resolution" = some .unknown ∧
    result (resolutionRules { textVote with voters := [ada, { clara with litigationWithVoter := .yes }] })
      "unanimous-text-resolution" = some .unknown := by decide

theorem amendmentDistinguishesThresholdPurposeAndStateApproval :
    result (resolutionRules amendment) "charter-qualified-majority" = some .yes ∧
    result (resolutionRules { amendment with voters := [ada, ben, clara] })
      "charter-qualified-majority" = some .no ∧
    result (resolutionRules { amendment with contraryAmendmentProcedure := .yes }) "charter-approval-required" = some .yes ∧
    result (resolutionRules { amendment with asOf := 22 }) "charter-required-approval-present" = some .no ∧
    result (resolutionRules { amendment with capacityAcquiredByGrant := .no }) "charter-approval-required" = some .no ∧
    result (resolutionRules purposeChange) "purpose-absent-text-consent" = some .yes ∧
    result (resolutionRules purposeMissingText) "purpose-unanimity" = some .yes ∧
    result (resolutionRules purposeMissingText) "purpose-absent-text-consent" = some .no := by decide

theorem memberRightRequiresPersonalConsent :
    result (specialRightRules right) "special-right-impairment-blocked" = some .yes ∧
    result (specialRightRules { right with memberConsented := .yes }) "special-right-consent-present" = some .yes ∧
    result (specialRightRules { right with memberConsented := .yes }) "special-right-impairment-blocked" = some .no ∧
    result (specialRightRules { right with memberConsented := .unknown })
      "special-right-impairment-blocked" = some .unknown := by decide

theorem callDutiesUseAlternativeGroundsAndTheRightQuota :
    result (callRules { minorityRequest with charterRequiresCall := .yes })
      "assembly-required-by-charter-or-interest" = some .yes ∧
    result (callRules { minorityRequest with associationInterestRequiresCall := .yes })
      "assembly-required-by-charter-or-interest" = some .yes ∧
    result (callRules minorityRequest) "assembly-required-by-minority" = some .yes ∧
    result (callRules { minorityRequest with eligibleApplicants := some 1 }) "assembly-required-by-minority" = some .no ∧
    result (callRules quotaRequest) "assembly-required-by-minority" = some .yes ∧
    result (callRules { quotaRequest with eligibleApplicants := some 1 }) "assembly-required-by-minority" = some .no ∧
    result (callRules { minorityRequest with inWriting := .no }) "assembly-required-by-minority" = some .no ∧
    result (callRules { minorityRequest with specifiesReasons := .unknown })
      "assembly-required-by-minority" = some .unknown := by decide

theorem minorityCourtAuthorityTracksPartiesAndTime :
    result (callRules minorityRequest) "court-could-authorize-applicants" = some .yes ∧
    result (callRules { minorityRequest with refusedOrUnfulfilled := .no }) "court-could-authorize-applicants" = some .no ∧
    result (callRules { minorityRequest with courtKeepsRegistryForSeat := .no }) "court-could-regulate-chair" = some .no ∧
    result (callRules minorityRequest) "court-order-regulates-chair" = some .yes ∧
    result (callRules minorityRequest) "authorized-call-references-order" = some .yes ∧
    result (callRules { minorityRequest with sameApplicantsAuthorized := .no })
      "call-must-reference-authorization" = some .no ∧
    result (callRules { minorityRequest with authorization := recorded (taken "Ermächtigung vor Verlangen" 5) })
      "authorized-call-references-order" = some .no ∧
    result (callRules { minorityRequest with authorization := recorded (taken "Spätere Ermächtigung" 23) })
      "call-must-reference-authorization" = some .no := by decide

theorem membershipDefaultsApplyOnlyWithinTheirScope :
    result (membershipRules membership) "membership-not-transferable" = some .yes ∧
    result (membershipRules membership) "membership-not-inheritable" = some .yes ∧
    result (membershipRules membership) "membership-rights-not-delegable" = some .yes ∧
    result (membershipRules { membership with contraryCharterOnTransfer := .yes })
      "membership-not-transferable" = some .no ∧
    result (membershipRules { membership with contraryCharterOnTransfer := .yes })
      "membership-not-inheritable" = some .yes ∧
    result (deviationRules "Transfer" .membership .yes .no) "charter-displaces-default" = some .yes ∧
    result (deviationRules "Stimmrechtsausschluss" .voterExclusion .yes .yes)
      "charter-displaces-default" = some .no ∧
    result (deviationRules "Stimmrechtsausschluss" .voterExclusion .yes .yes)
      "board-voter-exclusion-mandatory" = some .yes := by decide

theorem withdrawalRightAndAdmissibleExitTimeAreSeparate :
    result (membershipRules membership) "term-within-statutory-limit" = some .yes ∧
    result (membershipRules membership) "exit-time-permitted" = some .yes ∧
    result (membershipRules { membership with exitTiming := .noticeMonths 25 })
      "charter-may-limit-exit-time" = some .no ∧
    result (membershipRules { membership with exitTiming := .noticeMonths 25 }) "member-entitled-to-leave" = some .yes ∧
    result (membershipRules { membership with exitTiming := .fiscalYearEnd })
      "charter-may-limit-exit-time" = some .yes ∧
    result (membershipRules { membership with exitTiming := .fiscalYearEnd }) "exit-time-permitted" = some .no ∧
    result (membershipRules { membership with noticeElapsedAtExit := .unknown }) "exit-time-permitted" = some .unknown := by decide

private def exampleCase (id description : String) (findings : List (Branch String))
    (asOf : Option Tick := some 30) : PackageCase :=
  { id := s!"ad-{id}", description, findings, asOf }

private def decisionCase (id description : String) (f : Resolution) : PackageCase :=
  exampleCase id description (resolutionRules f) (some f.asOf)

def package : Package := {
  id := "association-decisions", title := "Vereinsbeschlüsse, Minderheitsverlangen und Mitgliedschaft",
  cases := [
    decisionCase "board" "Der fünfköpfige Vorstand stimmt mit zwei Ja-Stimmen, einer Nein-Stimme und zwei Enthaltungen ab." board,
    decisionCase "board-conflict" "Die erste Ja-Stimme betrifft ein Rechtsgeschäft des Vereins mit der Abstimmenden." boardClash,
    decisionCase "board-clause" "Eine abweichende Satzungsbestimmung ändert das Vorstandsverfahren. Die ausgeschlossene Stimme bleibt gesondert sichtbar."
      { boardClash with contraryBoardProcedure := .yes },
    decisionCase "board-open" "Der Gegenstand einer möglichen Rechtsstreitigkeit mit der ersten Abstimmenden ist unklar."
      { board with voters := [{ ada with litigationWithVoter := .unknown }, ben, clara] },
    decisionCase "notice" "In einer zuständigen Mitgliederversammlung ist der rechtzeitig bezeichnete Gegenstand mit Sachstimmen mehrheitlich beschlossen." met,
    decisionCase "notice-missing" "Die Sachstimmenmehrheit ist belegt. Der Gegenstand war bei der Berufung nicht benannt."
      { met with subjectInNotice := .no },
    decisionCase "assembly-procedure-clause" "Eine wirksame Satzungsbestimmung betrifft die Mehrheit. Die Gegenstandsangabe in der Berufung wird weiter geprüft."
      { met with contraryAssemblyProcedure := .yes },
    decisionCase "competence-missing" "Die Angelegenheit fällt nach der Fallakte einem anderen Vereinsorgan zu."
      { met with matterInBodyCompetence := .no },
    decisionCase "tally-open" "Die Akte enthält eine Nein-Stimme und ist ausdrücklich unvollständig."
      { met with votesComplete := .no, voters := [clara] },
    decisionCase "hybrid" "Die hybride Berufung liegt vor. Der spätere Beschluss ist am Bewertungszeitpunkt noch nicht gefasst."
      { hybrid with asOf := 15 },
    decisionCase "virtual" "Der Beschluss zur virtuellen Versammlung ist vor ihrer Berufung gefasst. Der elektronische Teilnahmeweg ist angegeben." virtual,
    decisionCase "virtual-late" "Der ermächtigende Beschluss ist erst nach der konkreten Berufung gefasst."
      { virtual with virtualEnablingDecision := recorded (taken "Zu spät" 12) },
    decisionCase "electronic-missing" "Die virtuelle Form ist zuvor ermöglicht worden. Die Berufung erklärt die elektronische Rechtsausübung nicht."
      { virtual with rightsInstructionsInNotice := .no },
    decisionCase "text" "Alle beiden Mitglieder stimmen dem Beschluss außerhalb einer Versammlung in Textform zu." textVote,
    decisionCase "text-missing" "Die zweite Zustimmung liegt ausdrücklich ohne Textform vor."
      { textVote with voters := [ada, { ben with consentInTextForm := .no }] },
    decisionCase "text-open" "Nur ein Teil des Mitgliederbestands ist erfasst." { textVote with fullRoster := .no },
    decisionCase "text-conflict" "Die Nichtzustimmung betrifft ein ausgeschlossenes Mitglied. Der Umfang der Zustimmungsregel in dieser Kombination ist offen."
      { textVote with voters := [ada, { clara with litigationWithVoter := .yes }] },
    decisionCase "amendment" "Eine Satzungsänderung im Verein mit verliehener Rechtsfähigkeit erhält drei von vier gültigen Sachstimmen und später die behördliche Genehmigung." amendment,
    decisionCase "amendment-minority" "Für die gewöhnliche Satzungsänderung liegen zwei von drei gültigen Sachstimmen vor."
      { amendment with voters := [ada, ben, clara] },
    decisionCase "amendment-approval-later" "Der Satzungsbeschluss ist gefasst. Der Genehmigungsbescheid liegt erst nach dem Bewertungszeitpunkt."
      { amendment with asOf := 22 },
    decisionCase "amendment-clause" "Eine wirksame Abweichung zur Abstimmung ist vorgegeben. Die Genehmigungsanforderung wird separat geprüft."
      { amendment with contraryAmendmentProcedure := .yes },
    decisionCase "purpose" "Sämtliche Mitglieder stimmen der Zweckänderung zu. Das abwesende Mitglied erklärt die Zustimmung in Textform." purposeChange,
    decisionCase "purpose-text-missing" "Das abwesende Mitglied stimmt zu und wahrt die Textform ausdrücklich nicht."
      purposeMissingText,
    exampleCase "special-right" "Die Mitgliederversammlung berührt ein Sonderrecht bei ausdrücklich fehlender Zustimmung." (specialRightRules right),
    exampleCase "special-consent" "Das betroffene Mitglied stimmt der Beeinträchtigung seines Sonderrechts zu."
      (specialRightRules { right with memberConsented := .yes }),
    exampleCase "call-charter" "Die Satzung bestimmt den Berufungsanlass."
      (callRules { minorityRequest with charterRequiresCall := .yes }),
    exampleCase "call-interest" "Das Vereinsinteresse verlangt die Versammlung unabhängig von der Satzung."
      (callRules { minorityRequest with associationInterestRequiresCall := .yes }),
    exampleCase "call-minority" "Zwei von neunzehn Mitgliedern verlangen die Berufung schriftlich, mit Zweck und Gründen. Das Registergericht ermächtigt beide und ordnet den Vorsitz."
      (callRules minorityRequest),
    exampleCase "call-below-default" "Ein Mitglied von neunzehn erreicht das gesetzliche Zehntel nicht."
      (callRules { minorityRequest with eligibleApplicants := some 1 }),
    exampleCase "call-charter-quota" "Die wirksame Satzung verlangt ein Fünftel. Zwei von zehn Mitgliedern erreichen diese Quote."
      (callRules quotaRequest),
    exampleCase "call-below-charter" "Ein Mitglied von zehn erreicht die wirksam bestimmte Fünftelquote nicht."
      (callRules { quotaRequest with eligibleApplicants := some 1 }),
    exampleCase "call-writing-missing" "Das Verlangen ist in Textform belegt. Die erforderliche Schriftform ist ausdrücklich nicht gewahrt."
      (callRules { minorityRequest with inWriting := .no }),
    exampleCase "call-reasons-open" "Die Akte lässt offen, ob das Minderheitsverlangen Gründe angibt."
      (callRules { minorityRequest with specifiesReasons := .unknown }),
    exampleCase "call-wrong-court" "Das bezeichnete Amtsgericht führt das Vereinsregister für den Sitzbezirk nicht."
      (callRules { minorityRequest with courtKeepsRegistryForSeat := .no }),
    exampleCase "call-wrong-applicants" "Andere Mitglieder berufen die Versammlung als diejenigen, die das Gericht ermächtigt hat."
      (callRules { minorityRequest with sameApplicantsAuthorized := .no }),
    exampleCase "call-early-order" "Die bezeichnete Ermächtigung ist älter als das Verlangen, auf das sie sich laut Akte bezieht."
      (callRules { minorityRequest with authorization := recorded (taken "Ermächtigung vor Verlangen" 5) }),
    exampleCase "call-late-order" "Die ausgewiesene Ermächtigung wird erst nach der Berufung erlassen."
      (callRules { minorityRequest with authorization := recorded (taken "Spätere Ermächtigung" 23) }),
    exampleCase "membership" "Die Satzung sieht keine Abweichungen für die Mitgliedschaft vor. Die festgestellte Austrittsfrist von 24 Monaten ist abgelaufen."
      (membershipRules membership) none,
    exampleCase "membership-clause" "Die Satzung weicht nur bei der Übertragbarkeit von § 38 ab."
      (membershipRules { membership with contraryCharterOnTransfer := .yes } ++ deviationRules "Übertragung" .membership .yes .no) none,
    exampleCase "exit-limit" "Die Satzung bestimmt eine Kündigungsfrist von 25 Monaten."
      (membershipRules { membership with exitTiming := .noticeMonths 25 }) none,
    exampleCase "exit-year" "Ein zulässiger satzungsmäßiger Stichtag ist am bezeichneten Austrittsdatum nicht erreicht."
      (membershipRules { membership with exitTiming := .fiscalYearEnd }) none,
    exampleCase "exit-open" "Der Ablauf der satzungsmäßigen Kündigungsfrist ist offen."
      (membershipRules { membership with noticeElapsedAtExit := .unknown }) none,
    exampleCase "mandatory-exclusion" "Der Verein beruft sich auf eine Satzungsabweichung zu § 34 bei einem Vorstandsbeschluss."
      (deviationRules "Stimmrechtsausschluss" .voterExclusion .yes .yes) none] }

end GermanLegalLean.BGB.AssociationDecisions
