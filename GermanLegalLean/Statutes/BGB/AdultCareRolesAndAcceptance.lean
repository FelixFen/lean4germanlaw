import GermanLegalLean.Statutes.BGB.AdultCareAppointment

namespace GermanLegalLean.BGB.AdultCareRolesAndAcceptance

open AdultCareAppointment

private def betterTogetherId := "bgb.1817.1.1.multiple-appointments-only-for-better-care"
private def distributionId := "bgb.1817.1.2.court-distributes-areas-among-several-appointees"
private def multipleProfessionalsId := "bgb.1817.1.3.restrict-several-professionals"
private def specialConsentId := "bgb.1817.2.1.distinct-appointee-for-special-consent-decision"
private def jointActionId := "bgb.1817.3.1.same-task-joint-exercise-with-exceptions"
private def actualHindranceId := "bgb.1817.4.1.precautionary-appointee-for-factual-hindrance"
private def recognizedSubstituteId := "bgb.1817.4.2.association-standby-without-standard-condition"
private def legalHindranceId := "bgb.1817.5.1.supplementary-appointee-for-legal-hindrance"
private def associationId := "bgb.1818.1.1.recognized-association-wish-or-insufficient-natural-care"
private def associationConsentId := "bgb.1818.1.2.associations-consent"
private def humanDelegateId := "bgb.1818.2.1.assign-care-to-identified-individuals"
private def proposalId := "bgb.1818.2.2.follow-proposal-unless-important-reasons"
private def notificationId := "bgb.1818.2.3.notify-promptly-within-two-weeks"
private def delegateChangeId := "bgb.1818.2.4.corresponding-rules-for-changed-delegate"
private def improvedNaturalCareId := "bgb.1818.3.1.notify-discovered-adequate-natural-care"
private def authorityFallbackId := "bgb.1818.4.1.competent-authority-as-fallback"
private def authorityCorrespondenceId := "bgb.1818.4.2.association-administration-applies-to-authority"
private def institutionalProhibitionId := "bgb.1818.5.1.special-consent-not-for-institution"
private def acceptDutyId := "bgb.1819.1.1.selected-person-must-accept-when-reasonable"
private def priorReadinessId := "bgb.1819.2.1.personal-readiness-before-appointment"
private def employeeAssociationId := "bgb.1819.3.1.association-consents-to-employee-appointment"
private def employeeAuthorityId := "bgb.1819.3.2.authority-consents-to-employee-appointment"

private def fact (source label : String) (value : Evidence) : Guard := .fact label value [source]
private def gap (source label : String) : Guard := fact source label .unknown
private def absent (source label : String) (value : Evidence) : Guard := .deny (fact source label value)
private def eventBefore (source label : String) (a b : CaseEvent) (strict : Bool := true) : Guard :=
  match a.event.time, b.event.time with
  | some x, some y =>
    if strict && x == y then gap source (label ++ " · Reihenfolge an derselben Zeitmarke ist offen")
    else .check label (if strict then x < y else x ≤ y)
  | _, _ => gap source (label ++ " · Zeitpunkte sind festgestellt")

private def branch (subject id : String) (sources : List String) (outcome : String) (g : Guard)
    (eventAt : Option Tick := none) : Branch String :=
  ⟨"care-roles-" ++ id, sources, subject, outcome, g, if g.established then eventAt else none⟩

/-- Statutory identity of the protected personal consent decision. -/
def specialConsentArea : Area := .ordinary "Entscheidung über die Einwilligung nach § 1830 BGB"

inductive HolderKind where
  | natural (professionalUnderBtOG : Evidence)
  | recognizedAssociation (recognitionEstablished : Evidence)
  | responsibleAuthority (competenceEstablished : Evidence)
  | unknown | disputed
  deriving Repr

def HolderKind.professional : HolderKind → Evidence
  | .natural value => value
  | .recognizedAssociation _ | .responsibleAuthority _ => .no
  | .unknown => .unknown
  | .disputed => .disputed

inductive Role where
  | regular | distinctConsent | factualSubstitute | legalSupplement | unknown | disputed
  deriving BEq, Repr

structure Member where
  office : Scope.Facts
  kind : HolderKind
  role : Role
  roleEstablishedForExactAssignment : Evidence := .unknown
  deriving Repr

def Member.activeIn (f : Member) (c : CaseRef) (area : Area) (source : String) : Guard := .all [
  .check "Bestellung und Aufgabenbereich betreffen dieselbe Person, Akte und denselben Prüfzeitpunkt"
    (sameCase c f.office.order.context && c.asOf == f.office.order.context.asOf),
  f.office.active source, f.office.assignment area source]

def Member.sameOrder (first second : Member) : Bool :=
  let a := first.office.order
  let b := second.office.order
  sameCase a.context b.context && a.reference == b.reference && a.holder == b.holder && a.court == b.court &&
    a.issued.eventId == b.issued.eventId && a.issued.event.time == b.issued.event.time

def Member.specialJustification (f : Member) (source : String) : Guard :=
  match f.role with
  | .distinctConsent => .all [f.office.assignment specialConsentArea source,
      fact source "Besondere Bestellung nach § 1817 Absatz 2 ist in genau diesem Umfang festgestellt"
        f.roleEstablishedForExactAssignment]
  | .factualSubstitute | .legalSupplement =>
    fact source "Ausnahme als Verhinderungs- oder Ergänzungsbetreuer ist im konkret bezeichneten Sachbereich festgestellt"
      f.roleEstablishedForExactAssignment
  | .regular => .bottom
  | .unknown => gap source "Aufgabe des zusätzlichen Betreuers ist gesetzlich eingeordnet"
  | .disputed => fact source "Rolle des zusätzlichen Betreuers ist streitig" .disputed

namespace Multiple

structure Group where
  context : CaseRef
  reference : String
  members : List Member
  rosterComplete : Evidence := .unknown
  betterServiceOfAffairs : Evidence := .unknown
  areasAllocatedIndividually : Evidence := .unknown
  deriving Repr

def Group.memberIds (f : Group) : List String := f.members.map (·.office.order.holder)

def Group.contextMatches (f : Group) : Guard := .all [f.context.identified,
  .check "Mehrpersonenbestellung und verschiedene Personen sind bezeichnet"
    (!f.reference.isEmpty && f.memberIds.all (!·.isEmpty) && f.memberIds.length == f.memberIds.eraseDups.length),
  Guard.all (f.members.map fun member => .check "Alle Prüfbefunde betreffen dasselbe Verfahren und denselben Zeitpunkt"
    (sameCase f.context member.office.order.context && f.context.asOf == member.office.order.context.asOf))]

def Group.hasSeveral (f : Group) (source : String) : Guard :=
  if f.members.length ≥ 2 then .top else
  match f.rosterComplete with
  | .yes => .bottom
  | .disputed => fact source "Mehrere Betreuer sind streitig" .disputed
  | _ => gap source "Zahl der in diesem Fall vorgesehenen Betreuer ist vollständig erhoben"

def Group.betterAllows (f : Group) : Guard := .all [f.contextMatches, f.hasSeveral betterTogetherId,
  fact betterTogetherId "Die konkrete Betreuungsverteilung verbessert die rechtliche Besorgung der Angelegenheiten" f.betterServiceOfAffairs]

def Group.exactDistribution (f : Group) : Guard := .all [f.contextMatches, f.hasSeveral distributionId,
  fact distributionId "Verzeichnis aller betroffenen Bestellungen ist vollständig"
    (if f.rosterComplete == .no then .unknown else f.rosterComplete),
  fact distributionId "Gericht hat die Bereiche den jeweils bezeichneten Betreuern genau zugeteilt" f.areasAllocatedIndividually,
  Guard.all (f.members.map (·.office.allAreasSpecified))]

def Group.professionalLimit (f : Group) : Guard :=
  let assessments := f.members.map (fun member =>
    Guard.all [fact multipleProfessionalsId "Es handelt sich um einen beruflichen Betreuer nach § 19 Absatz 2 BtOG" member.kind.professional,
      .deny (member.specialJustification multipleProfessionalsId)])
  let knownOrdinaryProfessional := assessments.filter (·.established)
  let possibleOrdinaryProfessional := assessments.filter (fun assessment => !assessment.established false)
  .all [f.contextMatches,
    if knownOrdinaryProfessional.length > 1 then .bottom
    else if possibleOrdinaryProfessional.length ≤ 1 && f.rosterComplete == .yes then .top
    else if f.rosterComplete == .disputed then fact multipleProfessionalsId "Zusammensetzung der Mehrpersonenbetreuung ist streitig" .disputed
    else gap multipleProfessionalsId "Beruflichkeit und die auf Absatz 2, 4 oder 5 bezogene Ausnahme jedes weiteren Betreuers sind geklärt"]

def Group.findings (f : Group) : List (Branch String) :=
  [branch f.reference "better-service-permits-several-carers" [betterTogetherId]
      "Die vorgesehene Mehrpersonenbestellung erlaubt eine rechtlich bessere Besorgung." f.betterAllows,
   branch f.reference "court-distributed-areas-among-carers" [distributionId]
      "Die konkret bezeichneten gerichtlichen Bestellungen verteilen die Aufgabenbereiche auf die jeweiligen Betreuer."
      f.exactDistribution,
   branch f.reference "multiple-professional-appointments-pass-limitation" [multipleProfessionalsId]
      "Die personelle Zusammenstellung hält die Begrenzung weiterer beruflicher Betreuer in den geprüften Bereichen ein."
      f.professionalLimit]

structure SpecialDecision where
  context : CaseRef
  concernsSpecialConsentDecision : Evidence := .unknown
  regularHolder : String
  special : Option Member := none
  deriving Repr

def SpecialDecision.distinctRequired (f : SpecialDecision) : Guard := .all [f.context.identified,
  fact specialConsentId "Die rechtlich eingeordnete Frage betrifft die gesetzlich bezeichnete besondere Einwilligungsentscheidung"
    f.concernsSpecialConsentDecision]

def SpecialDecision.hasSeparateHolder (f : SpecialDecision) : Guard := .all [f.distinctRequired,
  match f.special with
  | some m => .all [m.activeIn f.context specialConsentArea specialConsentId,
    .check "Die gerichtliche Sonderbestellung betrifft eine vom regulären Betreuer verschiedene Person"
      (m.role == .distinctConsent && (f.regularHolder.isEmpty || m.office.order.holder != f.regularHolder)),
    match m.kind with
    | .natural _ => .top
    | .recognizedAssociation _ | .responsibleAuthority _ => .bottom
    | .unknown => gap specialConsentId "Die für die Sonderentscheidung bestellte natürliche Person ist eingeordnet"
    | .disputed => fact specialConsentId "Art der Sonderbestellung ist streitig" .disputed]
  | none => gap specialConsentId "Wirksame besondere Bestellung für diese Entscheidung ist belegt"]

def SpecialDecision.findings (f : SpecialDecision) : List (Branch String) :=
  [branch f.context.person "distinct-holder-required-for-special-consent" [specialConsentId]
      "Für die gesetzlich bezeichnete besondere Einwilligungsentscheidung muss ein besonderer Betreuer bestellt werden."
      f.distinctRequired,
   branch f.context.person "distinct-holder-in-exact-special-role" [specialConsentId]
      "Eine andere natürliche Person ist für genau diese gesetzlich bezeichnete Entscheidung besonders bestellt."
      f.hasSeparateHolder]

structure JointExercise where
  group : Group
  area : Area
  relevantPeople : List String
  everyoneAssignedToSameAreaIsIncluded : Evidence := .unknown
  participants : List String
  action : CaseEvent := {}
  soloCourtAuthorization : CaseEvent := {}
  responsibleCourt : String := ""
  soloCourtOrderCoversActorAndArea : Evidence := .unknown
  dangerIfDeferred : Evidence := .unknown
  deriving Repr

def JointExercise.relevantMembers (f : JointExercise) : List Member :=
  f.group.members.filter (fun m => f.relevantPeople.contains m.office.order.holder)

def JointExercise.unlistedAssignmentsChecked (f : JointExercise) : Guard :=
  let unlisted := f.group.members.filter (fun m => !f.relevantPeople.contains m.office.order.holder)
  Guard.all (unlisted.map fun member =>
    let active := member.activeIn f.group.context f.area jointActionId
    if active.established then
      fact jointActionId "Ein im selben Aufgabenbereich bestellter Betreuer fehlt im Kreis der gemeinsam Zuständigen" .disputed
    else .deny active)

def JointExercise.sharedMandate (f : JointExercise) : Guard := .all [f.group.contextMatches,
  .check "Mindestens zwei verschiedene Betreuer sind für denselben Bereich bezeichnet"
    (f.relevantPeople.length ≥ 2 && f.relevantPeople.eraseDups.length == f.relevantPeople.length &&
      f.relevantMembers.length == f.relevantPeople.length),
  fact jointActionId "Alle für den konkreten gemeinsamen Bereich maßgeblichen Betreuer sind erfasst"
    (if f.everyoneAssignedToSameAreaIsIncluded == .no then .unknown else f.everyoneAssignedToSameAreaIsIncluded),
  f.unlistedAssignmentsChecked,
  Guard.all (f.relevantMembers.map (·.activeIn f.group.context f.area jointActionId))]

def JointExercise.exercisesWithinRule (f : JointExercise) : Guard :=
  let c := f.group.context
  let members := f.relevantMembers.map (·.office.order.holder)
  .all [f.sharedMandate,
    f.action.by c jointActionId "Besorgung der konkret zugeordneten gemeinsamen Angelegenheit ist rechtlich belegt" c.asOf,
    .check "Handlung und das zugeordnete gemeinsame Amt betreffen denselben Bereich, dieselbe Zeit und dieselbe Gruppe"
      (f.action.subject == f.area.description && f.action.event.time == some c.asOf &&
        f.participants.contains f.action.actor && f.participants.all members.contains &&
        f.participants.length == f.participants.eraseDups.length),
    .any [.check "Alle im Gerichtsbeschluss gemeinsam Zuständigen handeln" (members.all f.participants.contains),
      .all [f.soloCourtAuthorization.forSubject c f.responsibleCourt
          f.group.reference jointActionId "Gericht hat für diesen Bereich wirksam eine andere Ausübungsweise bestimmt" c.asOf,
        fact jointActionId "Die gerichtliche Ausnahme erfasst genau die Handelnden und die konkrete Aufgabe"
          f.soloCourtOrderCoversActorAndArea,
        eventBefore jointActionId "Gerichtliche Ausnahme gilt vor der Rechtshandlung" f.soloCourtAuthorization f.action false],
      fact jointActionId "Der Aufschub der Handlung ist mit der rechtlich festgestellten Gefahr verbunden" f.dangerIfDeferred]]

def JointExercise.findings (f : JointExercise) : List (Branch String) :=
  [branch f.group.reference "shared-task-joint-exercise-required" [jointActionId]
    "Die konkret gemeinsam zugewiesene Angelegenheit ist grundsätzlich nur gemeinsam zu besorgen." f.sharedMandate,
   branch f.group.reference "exercise-within-joint-rule-or-exception" [jointActionId]
    "Die konkrete Besorgung erfüllt die gemeinsame Ausübungsregel oder die belegte gerichtliche beziehungsweise gesetzliche Ausnahme."
    f.exercisesWithinRule f.action.event.time]

end Multiple

namespace Institution

structure Appointment where
  member : Member
  eligibleWishForExactAssociation : Evidence := .unknown
  naturalPersonsInsufficient : Evidence := .unknown
  associationCareInsufficient : Evidence := .unknown
  institutionalConsent : CaseEvent := {}
  deriving Repr

def Appointment.associationRecognized (f : Appointment) (source : String) : Guard :=
  match f.member.kind with
  | .recognizedAssociation recognized => fact source "Der bezeichnete Betreuungsverein ist für das Gebiet anerkannt" recognized
  | .natural _ | .responsibleAuthority _ => .bottom
  | .unknown => gap source "Anerkennungsstatus des bestellten Vereins ist festgestellt"
  | .disputed => fact source "Anerkennungsstatus des bestellten Vereins ist streitig" .disputed

def Appointment.associationNormallyRequired (f : Appointment) : Guard := .all [f.associationRecognized associationId,
  .any [fact associationId "Die betroffene volljährige Person wünscht genau diesen Betreuungsverein" f.eligibleWishForExactAssociation,
    fact associationId "Eine hinreichende Betreuung durch eine oder mehrere natürliche Personen ist ausgeschlossen"
      f.naturalPersonsInsufficient]]

def Appointment.associationConsented (f : Appointment) : Guard :=
  let o := f.member.office.order
  .all [f.associationRecognized associationConsentId,
    f.institutionalConsent.forSubject o.context o.holder o.reference associationConsentId
      "Der bezeichnete Verein hat persönlich in seine Bestellung eingewilligt" o.context.asOf,
    f.institutionalConsent.forRecipient o.court associationConsentId,
    eventBefore associationConsentId "Einwilligung des Vereins liegt vor Erlass des Bestellungsbeschlusses"
      f.institutionalConsent o.issued]

def Appointment.associationActuallyAppointed (f : Appointment) : Guard := .all [f.associationNormallyRequired,
  f.associationConsented, f.member.office.active associationId]

def Appointment.authorityShouldBeAppointed (f : Appointment) : Guard := .all [
  (match f.member.kind with
  | .responsibleAuthority competent => fact authorityFallbackId "Die bezeichnete Betreuungsbehörde ist zuständig" competent
  | .recognizedAssociation _ | .natural _ => .bottom
  | .unknown => gap authorityFallbackId "Zuständige Betreuungsbehörde ist bestimmt"
  | .disputed => fact authorityFallbackId "Zuständige Betreuungsbehörde ist streitig" .disputed),
  fact authorityFallbackId "Eine hinreichende Betreuung durch eine oder mehrere natürliche Personen ist ausgeschlossen"
    f.naturalPersonsInsufficient,
  fact authorityFallbackId "Eine hinreichende Betreuung durch einen Betreuungsverein ist ausgeschlossen" f.associationCareInsufficient]

def Appointment.authorityActuallyAppointed (f : Appointment) : Guard := .all [f.authorityShouldBeAppointed,
  f.member.office.active authorityFallbackId]

def Appointment.specialDecisionProhibited (f : Appointment) (reviewedArea : Area) : Guard := .all [
  .check "Aufgabenbereich betrifft die besonders benannte gesetzliche Einwilligungsentscheidung"
    (reviewedArea == specialConsentArea),
  match f.member.kind with
  | .recognizedAssociation _ | .responsibleAuthority _ => .top
  | .natural _ => .bottom
  | .unknown => gap institutionalProhibitionId "Organisations- oder Personenstellung des Entscheidungsträgers ist eingeordnet"
  | .disputed => fact institutionalProhibitionId "Rechtliche Organisationsstellung ist streitig" .disputed]

def Appointment.findings (f : Appointment) (testedArea : Area) : List (Branch String) :=
  let o := f.member.office.order
  [branch o.holder "association-ordinary-branch" [associationId]
      "Unter der gewöhnlichen Regel ist für den bezeichneten Verein der Wunsch oder die nicht hinreichende natürliche Betreuung belegt."
      f.associationNormallyRequired,
   branch o.holder "association-consent-to-own-appointment" [associationConsentId]
      "Der Betreuungsverein hat rechtlich zugeordnet in seine eigene Bestellung eingewilligt." f.associationConsented,
   branch o.holder "association-ordinary-appointment-effective" [associationId, associationConsentId]
      "Die Bestellung des bezeichneten anerkannten Betreuungsvereins ist im gewöhnlichen Zweig wirksam geworden."
      f.associationActuallyAppointed f.member.office.effectTime,
   branch o.holder "competent-authority-fallback-required" [authorityFallbackId]
      "Die zuständige Behörde ist bei unzureichender natürlicher und vereinsbezogener Betreuung als Auffangbetreuer zu bestellen."
      f.authorityShouldBeAppointed,
   branch o.holder "competent-authority-fallback-effective" [authorityFallbackId]
      "Die Bestellung der zuständigen Betreuungsbehörde im gesetzlichen Auffangzweig ist wirksam geworden."
      f.authorityActuallyAppointed f.member.office.effectTime,
   branch testedArea.description "specific-personal-consent-cannot-be-delegated-to-institution" [institutionalProhibitionId]
      "Die gesetzlich bezeichnete Einwilligungsentscheidung darf weder Verein noch Behörde übertragen werden."
      (f.specialDecisionProhibited testedArea)]

inductive AssignmentStage where
  | first (trigger : CaseEvent)
  | changed (outgoing : String) (trigger : CaseEvent)
  | unknown | disputed
  deriving Repr

def AssignmentStage.trigger : AssignmentStage → CaseEvent
  | .first e | .changed _ e => e
  | _ => {}

structure Deadline where
  anchoredToEvent : String
  firstExcludedAt : Option Tick := none
  legallyDeterminedAsTwoWeeks : Evidence := .unknown
  deriving Repr

structure Administration where
  appointment : Appointment
  delegationId : String
  stage : AssignmentStage
  toPerson : String
  delegateIsNatural : Evidence := .unknown
  transfer : CaseEvent := {}
  proposedPerson : String := ""
  proposal : CaseEvent := {}
  proposalActuallyNamesThisPerson : Evidence := .unknown
  proposalSubmittedBeforeUnrecordedSelection : Evidence := .unknown
  importantReasonsAgainstProposal : Evidence := .unknown
  deadline : Option Deadline := none
  noticeToCourt : CaseEvent := {}
  reportedPerson : String := ""
  noticeAsSoonAsPossible : Evidence := .unknown
  detectedAdequateNaturalPersonCare : CaseEvent := {}
  actuallyAdequate : Evidence := .unknown
  changesNotifiedToCourt : CaseEvent := {}
  deriving Repr

def Administration.organizationActive (f : Administration) : Guard :=
  let a := f.appointment
  match a.member.kind with
  | .recognizedAssociation _ => .all [a.associationRecognized humanDelegateId, a.member.office.active humanDelegateId,
      a.associationConsented]
  | .responsibleAuthority competent => .all [fact authorityCorrespondenceId "Die in dieser Akte bestellte Behörde ist zuständig" competent,
      a.member.office.active authorityCorrespondenceId]
  | .natural _ => .bottom
  | .unknown => gap humanDelegateId "Die bestellte Organisationsform ist bestimmt"
  | .disputed => fact humanDelegateId "Die bestellte Organisationsform ist streitig" .disputed

def Administration.stageTriggered (f : Administration) : Guard :=
  let o := f.appointment.member.office.order
  let applies := fun (e : CaseEvent) (key : String) => e.forSubject o.context o.holder key notificationId
    "Rechtlich maßgeblicher fristauslösender Vorgang ist dem konkreten Amts- oder Personenwechsel zugeordnet" o.context.asOf
  .all [f.organizationActive,
    match f.stage with
    | .first e => .all [applies e o.reference,
      match f.appointment.member.office.effectTime, e.event.time with
      | some started, some trigger => .check "Erstmitteilungsfrist beginnt mit der rechtlich belegten Bestellung" (started == trigger)
      | _, _ => gap notificationId "Wirksamwerden der Bestellung und fristauslösender Zeitpunkt sind bestimmt"]
    | .changed outgoing e => .all [applies e f.delegationId,
      .check "Die neue und bisherige Betreuungsperson sind unterscheidbar bezeichnet"
        (!outgoing.isEmpty && !f.toPerson.isEmpty && outgoing != f.toPerson),
      match f.appointment.member.office.effectTime, e.event.time with
      | some started, some trigger => .check "Der Wechsel liegt nach dem Wirksamwerden der Bestellung" (started < trigger)
      | _, _ => gap delegateChangeId "Bestellungsbeginn und maßgeblicher Personenwechsel sind zeitlich bestimmt"]
    | .unknown => gap notificationId "Erstbestellung oder konkreter Wechsel der ausführenden Person ist eingeordnet"
    | .disputed => fact notificationId "Der fristauslösende Vorgang ist streitig" .disputed]

def Administration.naturalPersonAssigned (f : Administration) : Guard :=
  let o := f.appointment.member.office.order
  .all [f.stageTriggered,
    .check "Wahrnehmender Mensch ist vom Verein oder von der Behörde verschieden"
      (!f.toPerson.isEmpty && f.toPerson != o.holder && f.toPerson != o.context.person),
    fact humanDelegateId "Die konkret zugewiesene Person ist eine bestimmte natürliche Person" f.delegateIsNatural,
    f.transfer.forSubject o.context o.holder f.delegationId humanDelegateId
      "Organisation hat die Wahrnehmung für genau diese Betreuung übertragen" o.context.asOf,
    f.transfer.forRecipient f.toPerson humanDelegateId,
    eventBefore humanDelegateId "Wahrnehmungsübertragung liegt beim oder nach dem zugeordneten Anlass"
      f.stage.trigger f.transfer false]

def Administration.proposalMustBeFollowed (f : Administration) : Guard :=
  let o := f.appointment.member.office.order
  .all [f.stageTriggered,
    .check "Der vorgeschlagene Mensch ist namentlich bestimmt" (!f.proposedPerson.isEmpty && f.proposedPerson != o.holder),
    f.proposal.forSubject o.context o.context.person f.delegationId proposalId
      "Die betroffene Person schlägt im konkreten Vorgang eine bestimmte Person vor" o.context.asOf,
    f.proposal.forRecipient o.holder proposalId,
    fact proposalId "Die Erklärung nennt genau die im geprüften Vorschlag bezeichnete Person"
      f.proposalActuallyNamesThisPerson,
    (if f.transfer.event.time.isSome then
      eventBefore proposalId "Der Vorschlag liegt vor der konkreten Auswahlentscheidung" f.proposal f.transfer
     else fact proposalId "Vorschlag lag der Organisation vor der noch nicht belegten Auswahl rechtlich vor"
       f.proposalSubmittedBeforeUnrecordedSelection),
    absent proposalId "Wichtige Gründe stehen dem zugeordneten Vorschlag entgegen" f.importantReasonsAgainstProposal]

def Administration.proposalFulfilled (f : Administration) : Guard := .all [f.proposalMustBeFollowed,
  f.naturalPersonAssigned, .check "Wahrnehmung ist gerade der vorgeschlagenen Person übertragen" (f.proposedPerson == f.toPerson)]

def Administration.notifiedWithinTwoWeeks (f : Administration) : Guard :=
  let o := f.appointment.member.office.order
  .all [f.naturalPersonAssigned,
    f.noticeToCourt.forSubject o.context o.holder f.delegationId notificationId
      "Das zuständige Gericht ist über die konkret zugewiesene Person unterrichtet" o.context.asOf,
    f.noticeToCourt.forRecipient o.court notificationId,
    (if f.reportedPerson.isEmpty then gap notificationId "Die bezeichnete Person in der Mitteilung ist bekannt"
      else .check "Die Mitteilung nennt die tatsächlich mit der Wahrnehmung beauftragte Person" (f.reportedPerson == f.toPerson)),
    eventBefore notificationId "Mitteilung liegt beim oder nach dem zugeordneten Übertragungsvorgang" f.transfer f.noticeToCourt false,
    match f.deadline with
    | some d => .all [
      .check "Die Zweiwochenfrist bezieht sich auf genau den rechtlich bezeichneten Auslöser" (d.anchoredToEvent == f.stage.trigger.eventId),
      fact notificationId "Erste ausgeschlossene Zeit ist nach den Fristvorschriften rechtlich bestimmt" d.legallyDeterminedAsTwoWeeks,
      match f.stage.trigger.event.time, d.firstExcludedAt, f.noticeToCourt.event.time with
      | some start, some cutoff, some notice => .check "Die Mitteilung liegt ab dem maßgeblichen Ereignis vor dem ersten Ausschlusszeitpunkt"
        (start < cutoff && start ≤ notice && notice < cutoff)
      | _, _, _ => gap notificationId "Fristbeginn, erster Ausschlusszeitpunkt und tatsächliche Mitteilung sind vergleichbar"]
    | none => gap notificationId "Rechtlich bestimmtes Fristende der zwei Wochen ist belegt"]

def Administration.notifiedAsSoonAndWithinTwoWeeks (f : Administration) : Guard := .all [f.notifiedWithinTwoWeeks,
  fact notificationId "Mitteilung wurde unter den festgestellten Umständen alsbald erteilt" f.noticeAsSoonAsPossible]

def Administration.changedDelegateBranch (f : Administration) : Guard := .all [f.stageTriggered,
  match f.stage with
  | .changed _ _ => .top
  | .first _ => .bottom
  | .unknown => gap delegateChangeId "Personenwechsel ist festgestellt"
  | .disputed => fact delegateChangeId "Personenwechsel ist streitig" .disputed]

def Administration.adequateNaturalCareNowKnown (f : Administration) : Guard :=
  let o := f.appointment.member.office.order
  .all [f.organizationActive,
    f.detectedAdequateNaturalPersonCare.forSubject o.context o.holder o.reference improvedNaturalCareId
      "Die Organisation hat von den Umständen der möglichen natürlichen Betreuung Kenntnis erlangt" o.context.asOf,
    (match f.appointment.member.office.effectTime, f.detectedAdequateNaturalPersonCare.event.time with
    | some start, some knowledge => .check "Kenntnis wurde bei oder nach Beginn der Amtswahrnehmung erlangt" (start ≤ knowledge)
    | _, _ => gap improvedNaturalCareId "Amtsbeginn und Zeitpunkt der Kenntniserlangung sind bestimmt"),
    fact improvedNaturalCareId "Die Umstände ergeben eine hinreichende Betreuung durch konkret beurteilte natürliche Personen"
      f.actuallyAdequate]

def Administration.naturalCareReported (f : Administration) : Guard :=
  let o := f.appointment.member.office.order
  .all [f.adequateNaturalCareNowKnown,
    f.changesNotifiedToCourt.forSubject o.context o.holder o.reference improvedNaturalCareId
      "Die einschlägigen Umstände wurden dem zuständigen Gericht mitgeteilt" o.context.asOf,
    f.changesNotifiedToCourt.forRecipient o.court improvedNaturalCareId,
    eventBefore improvedNaturalCareId "Mitteilung folgt der Kenntniserlangung" f.detectedAdequateNaturalPersonCare f.changesNotifiedToCourt false]

def Administration.authorityAnalogue (f : Administration) : Guard := .all [f.organizationActive,
  match f.appointment.member.kind with
  | .responsibleAuthority _ => .top
  | .natural _ | .recognizedAssociation _ => .bottom
  | .unknown => gap authorityCorrespondenceId "Behördenbetreuung ist rechtlich eingeordnet"
  | .disputed => fact authorityCorrespondenceId "Behördenbetreuung ist streitig" .disputed]

def Administration.findings (f : Administration) : List (Branch String) :=
  let o := f.appointment.member.office.order
  [branch f.delegationId "organization-delegated-to-individual" [humanDelegateId]
      "Die Organisation hat die Wahrnehmung für den bezeichneten Fall einer einzelnen Person übertragen."
      f.naturalPersonAssigned f.transfer.event.time,
   branch f.delegationId "organization-must-follow-persons-proposal" [proposalId]
      "Die Organisation hat den Vorschlag der betroffenen Person mangels wichtiger entgegenstehender Gründe zu beachten."
      f.proposalMustBeFollowed,
   branch f.delegationId "organization-followed-persons-proposal" [proposalId]
      "Der Vorschlag wurde im konkret geprüften Übertragungsvorgang befolgt." f.proposalFulfilled f.transfer.event.time,
   branch f.delegationId "notice-of-delegate-within-two-weeks" [notificationId]
      "Die Mitteilung über die betreffende Person liegt innerhalb der rechtlich bestimmten Zweiwochenfrist."
      f.notifiedWithinTwoWeeks f.noticeToCourt.event.time,
   branch f.delegationId "notice-of-delegate-as-soon-as-possible" [notificationId]
      "Die Mitteilung erfolgte alsbald und innerhalb der Zweiwochenfrist."
      f.notifiedAsSoonAndWithinTwoWeeks f.noticeToCourt.event.time,
   branch f.delegationId "changed-delegate-same-proposal-and-notice-requirement" [delegateChangeId]
      "Beim nachgewiesenen Personenwechsel sind Vorschlag sowie Pflicht und Frist der Mitteilung im gesetzlich bezeichneten Umfang entsprechend zu prüfen."
      f.changedDelegateBranch f.stage.trigger.event.time,
   branch o.holder "improved-natural-care-notification-owed" [improvedNaturalCareId]
      "Die Organisation hat dem Gericht die ihr bekannt gewordenen Umstände hinreichender natürlicher Betreuung mitzuteilen."
      f.adequateNaturalCareNowKnown f.detectedAdequateNaturalPersonCare.event.time,
   branch o.holder "improved-natural-care-reported" [improvedNaturalCareId]
      "Die Organisation hat das Gericht über die konkret festgestellte hinreichende natürliche Betreuung unterrichtet."
      f.naturalCareReported f.changesNotifiedToCourt.event.time,
   branch o.holder "authority-applies-association-rules-correspondingly" [authorityCorrespondenceId]
      "Die organisatorischen Aufgaben und Pflichten nach § 1818 Absatz 2 und 3 sind für die bezeichnete Betreuungsbehörde entsprechend geprüft."
      f.authorityAnalogue]

end Institution

namespace Replacement

inductive HindranceKind where
  | factual | legal | none | unknown | disputed
  deriving BEq, Repr

structure Review where
  context : CaseRef
  primary : Member
  area : Area
  incident : String
  nature : HindranceKind := .unknown
  identifiedHindrance : CaseEvent := {}
  continuesAtAction : Evidence := .unknown
  precautionSuitsConcreteNeed : Evidence := .unknown
  concernsOneLegallyDefinedMatter : Evidence := .unknown
  replacement : Option Member := none
  associationRoute : Option Institution.Appointment := none
  authorityRoute : Option Institution.Appointment := none
  authorityFallbackCoversThisStandby : Evidence := .unknown
  deriving Repr

def Review.dueTo (f : Review) (expected : HindranceKind) (source : String) : Guard :=
  fact source "Hindernis beruht im konkreten Umfang auf dem bezeichneten Grund"
    (match f.nature with | .unknown => .unknown | .disputed => .disputed | known => if expected == known then .yes else .no)

def Review.precautionPermitted (f : Review) : Guard := .all [f.primary.activeIn f.context f.area actualHindranceId,
  .check "Der Bedarf vorsorglicher Übernahme im bezeichneten Bereich ist identifiziert" !f.incident.isEmpty,
  fact actualHindranceId "Die konkrete Vorsorgelösung betrifft zu erwartende tatsächliche Verhinderung"
    f.precautionSuitsConcreteNeed]

def Review.exactHindrance (f : Review) (kind : HindranceKind) (source : String) : Guard := .all [
  f.primary.activeIn f.context f.area source, f.dueTo kind source,
  f.identifiedHindrance.forSubject f.context f.primary.office.order.holder f.incident source
    "Genau der bisherige Betreuer ist im konkret bezeichneten Sachbereich verhindert" f.context.asOf,
  fact source "Das Hindernis besteht für die konkret geprüfte Angelegenheit im maßgeblichen Zeitpunkt"
    f.continuesAtAction]

def Review.exactReplacement (f : Review) (role : Role) (source : String) : Guard :=
  match f.replacement with
  | some member => .all [member.activeIn f.context f.area source,
    .check "Gerichtliche Bestellung betrifft die gewünschte Ersatzrolle und eine andere Person"
      (member.role == role && member.office.order.holder != f.primary.office.order.holder),
    fact source "Ersatzrolle deckt gerade den durch den bezeichneten Betreuer nicht wahrnehmbaren Bereich und Vorgang"
      member.roleEstablishedForExactAssignment]
  | none => gap source "Wirksame Ersatzbestellung ist für genau diese Rolle und Angelegenheit belegt"

def Review.associationStandbyPossible (f : Review) : Guard := .all [f.precautionPermitted,
  match f.associationRoute with
  | some association => .all [association.associationRecognized recognizedSubstituteId, association.associationConsented,
    match f.replacement with
    | some m => .all [m.activeIn f.context f.area recognizedSubstituteId,
      ({ association with member := m } : Institution.Appointment).associationRecognized recognizedSubstituteId,
      .check "Einwilligung und Anerkennung betreffen genau die Bestellung dieses Vereins als Verhinderungsbetreuer"
        (association.member.sameOrder m && m.role == .factualSubstitute)]
    | none => gap recognizedSubstituteId "Konkret in Aussicht genommener Verein ist derselben Sonderbestellung zugeordnet"]
  | none => gap recognizedSubstituteId "Anerkennung und Einwilligung des konkret vorgesehenen Vereins sind belegt"]

def Review.authorityStandbyEstablished (f : Review) : Guard := .all [f.precautionPermitted,
  fact authorityFallbackId "Der Auffangweg nach § 1818 Absatz 4 ist für genau diese behördliche Verhinderungsbetreuung rechtlich anwendbar"
    f.authorityFallbackCoversThisStandby,
  f.exactReplacement .factualSubstitute authorityFallbackId,
  match f.authorityRoute, f.replacement with
  | some a, some m => .all [
    .check "Behördlicher Auffangbefund gilt genau dem vorgesehenen Ersatzamt" (a.member.sameOrder m),
    ({ a with member := m } : Institution.Appointment).authorityActuallyAppointed]
  | _, _ => gap authorityFallbackId "Auffangvoraussetzungen und konkrete Bestellung der Behörde sind belegt"]

def Review.standbyMustHandle (f : Review) : Guard := .all [f.exactHindrance .factual actualHindranceId,
  f.exactReplacement .factualSubstitute actualHindranceId,
  match f.replacement with
  | some member =>
    match member.kind with
    | .natural _ => .top
    | .recognizedAssociation _ => f.associationStandbyPossible
    | .responsibleAuthority _ => f.authorityStandbyEstablished
    | .disputed => fact actualHindranceId "Rechtliche Einordnung der Verhinderungsbetreuung ist streitig" .disputed
    | .unknown => gap actualHindranceId "Verhinderungsbetreuung ist einer Person oder einem anerkannten Verein zugeordnet"
  | none => gap actualHindranceId "Wirksame Bestellung für den Verhinderungsfall ist festgestellt"]

def Review.supplementRequired (f : Review) : Guard := .all [f.exactHindrance .legal legalHindranceId,
  fact legalHindranceId "Das rechtliche Hindernis betrifft die konkret bezeichnete einzelne Angelegenheit"
    f.concernsOneLegallyDefinedMatter]

def Review.supplementAppointed (f : Review) : Guard := .all [f.supplementRequired,
  f.exactReplacement .legalSupplement legalHindranceId,
  match f.replacement with
  | some m => eventBefore legalHindranceId "Die Ergänzungsbestellung knüpft zeitlich an das konkrete rechtliche Hindernis an"
      f.identifiedHindrance m.office.order.issued false
  | none => gap legalHindranceId "Der zeitlich zugeordnete Beschluss über die Ergänzungsbetreuung ist belegt"]

def Review.findings (f : Review) : List (Branch String) :=
  [branch f.incident "precautionary-standby-appointment-permitted" [actualHindranceId]
      "Für mögliche tatsächliche Verhinderung im benannten Bereich kann das Gericht vorsorglich einen Betreuer bestellen."
      f.precautionPermitted,
   branch f.incident "standby-association-without-regular-institutional-preconditions" [recognizedSubstituteId]
      "Dem anerkannten und einwilligenden Verein ist der Bereich der Verhinderungsbetreuung im besonderen Zweig zugeordnet."
      f.associationStandbyPossible,
   branch f.incident "authority-standby-fallback-established-for-case" [actualHindranceId, authorityFallbackId]
      "Der behördliche Auffangweg ist für genau diese Verhinderungsbetreuung rechtlich festgestellt."
      f.authorityStandbyEstablished,
   branch f.incident "factual-hindrance-triggers-standby-duty" [actualHindranceId]
      "Der wirksam bestellte Verhinderungsbetreuer hat die Angelegenheit im Umfang der tatsächlich festgestellten Verhinderung zu besorgen."
      f.standbyMustHandle f.identifiedHindrance.event.time,
   branch f.incident "legal-hindrance-requires-supplement" [legalHindranceId]
      "Bei rechtlicher Verhinderung für die einzelne Angelegenheit hat das Gericht einen Ergänzungsbetreuer zu bestellen."
      f.supplementRequired f.identifiedHindrance.event.time,
   branch f.incident "court-appointed-exact-supplement" [legalHindranceId]
      "Für die einzelne rechtlich betroffene Angelegenheit ist ein Ergänzungsbetreuer gerichtlich bestellt."
      f.supplementAppointed (f.replacement.bind (·.office.effectTime))]

end Replacement

namespace Acceptance

inductive EmployeeRole where
  | independent
  | association (employer : String) (recognized : Evidence) (employeeForEmployer : Evidence) (servesAsCarerThere : Evidence)
  | authority (employer : String) (competent : Evidence) (employeeForEmployer : Evidence)
  | unknown | disputed
  deriving Repr

structure Entry where
  prospective : CourtOrder
  selectedByCourt : CaseEvent := {}
  selectedNaturalPerson : Evidence := .unknown
  familyCircumstancesReviewed : Evidence := .unknown
  workCircumstancesReviewed : Evidence := .unknown
  otherCircumstancesReviewed : Evidence := .unknown
  reasonablyAcceptable : Evidence := .unknown
  readiness : CaseEvent := {}
  employment : EmployeeRole := .unknown
  organizationConsent : CaseEvent := {}
  deriving Repr

def Entry.selected (f : Entry) (source : String) : Guard :=
  let o := f.prospective
  .all [o.context.identified, .check "Konkrete Auswahlperson ist bestimmt" (!o.holder.isEmpty && o.holder != o.context.person),
    fact source "Ausgewählte Person ist eine natürliche Person" f.selectedNaturalPerson,
    f.selectedByCourt.forSubject o.context o.court o.reference source "Das Gericht hat die Person zu dieser Betreuung ausgewählt"
      o.context.asOf,
    f.selectedByCourt.forRecipient o.holder source]

def Entry.mustAccept (f : Entry) : Guard := .all [f.selected acceptDutyId,
  fact acceptDutyId "Familiäre Verhältnisse sind im konkreten Fall berücksichtigt" f.familyCircumstancesReviewed,
  fact acceptDutyId "Berufliche Verhältnisse sind im konkreten Fall berücksichtigt" f.workCircumstancesReviewed,
  fact acceptDutyId "Sonstige Verhältnisse sind im konkreten Fall berücksichtigt" f.otherCircumstancesReviewed,
  fact acceptDutyId "Übernahme ist unter diesen Umständen zumutbar" f.reasonablyAcceptable]

def Entry.readinessDeclared (f : Entry) : Guard :=
  let o := f.prospective
  .all [f.selected priorReadinessId,
    f.readiness.forSubject o.context o.holder o.reference priorReadinessId
      "Die ausgewählte Person hat ihre konkrete Bereitschaft zur Übernahme erklärt" o.context.asOf,
    f.readiness.forRecipient o.court priorReadinessId]

def Entry.readinessBeforeAppointment (f : Entry) : Guard := .all [f.readinessDeclared,
  f.prospective.pronounced priorReadinessId f.prospective.context.asOf,
  eventBefore priorReadinessId "Die zugeordnete Bereitschaftserklärung liegt vor der Bestellung"
    f.readiness f.prospective.issued]

def Entry.employerConsented (f : Entry) (employer source : String) : Guard :=
  let o := f.prospective
  .all [f.selected source, .check "Organisation und Mitarbeiter sind verschieden bezeichnet" (!employer.isEmpty && employer != o.holder),
    f.organizationConsent.forSubject o.context employer o.reference source
      "Organisation willigt in die genau bezeichnete Bestellung dieses Mitarbeiters ein" o.context.asOf,
    f.organizationConsent.forRecipient o.court source,
    o.pronounced source o.context.asOf,
    eventBefore source "Einwilligung liegt vor der Bestellung" f.organizationConsent o.issued]

def Entry.associationEmployeeClearance (f : Entry) : Guard :=
  match f.employment with
  | .association employer recognized employee inCare => .all [f.employerConsented employer employeeAssociationId,
    fact employeeAssociationId "Verein ist nach § 14 BtOG im betroffenen Bereich anerkannt" recognized,
    fact employeeAssociationId "Die konkret ausgewählte Person ist Mitarbeiter dieses Vereins" employee,
    fact employeeAssociationId "Die Person ist dort ausschließlich oder teilweise als Betreuer tätig" inCare]
  | .authority .. | .independent => .bottom
  | .unknown => gap employeeAssociationId "Vereinszugehörigkeit und Funktion des Mitarbeiters sind eingeordnet"
  | .disputed => fact employeeAssociationId "Vereinszugehörigkeit und Funktion sind streitig" .disputed

def Entry.authorityEmployeeClearance (f : Entry) : Guard :=
  match f.employment with
  | .authority employer competent employee => .all [f.employerConsented employer employeeAuthorityId,
    fact employeeAuthorityId "Die konkret bezeichnete Betreuungsbehörde ist zuständig" competent,
    fact employeeAuthorityId "Die ausgewählte Person ist Mitarbeiter gerade dieser Behörde" employee]
  | .association .. | .independent => .bottom
  | .unknown => gap employeeAuthorityId "Behördenzugehörigkeit der ausgewählten Person ist eingeordnet"
  | .disputed => fact employeeAuthorityId "Behördenzugehörigkeit der ausgewählten Person ist streitig" .disputed

def Entry.findings (f : Entry) : List (Branch String) :=
  let o := f.prospective
  [branch o.holder "selected-person-must-accept-when-reasonable" [acceptDutyId]
      "Die ausgewählte Person muss die Betreuung unter den konkret als zumutbar eingeordneten Umständen übernehmen."
      f.mustAccept f.selectedByCourt.event.time,
   branch o.holder "specific-willingness-declared" [priorReadinessId]
      "Die ausgewählte Person hat die Bereitschaft zur konkret bezeichneten Betreuung erklärt."
      f.readinessDeclared f.readiness.event.time,
   branch o.holder "personal-readiness-before-appointment" [priorReadinessId]
      "Die eigene Bereitschaft lag rechtlich vor der konkreten Bestellung vor."
      f.readinessBeforeAppointment f.readiness.event.time,
   branch o.holder "association-employee-organizational-consent" [employeeAssociationId]
      "Der anerkannte Verein hat für die konkrete Bestellung seines als Betreuer tätigen Mitarbeiters eingewilligt."
      f.associationEmployeeClearance f.organizationConsent.event.time,
   branch o.holder "authority-employee-organizational-consent" [employeeAuthorityId]
      "Die Betreuungsbehörde hat in die konkrete Bestellung ihres Mitarbeiters als Betreuer eingewilligt."
      f.authorityEmployeeClearance f.organizationConsent.event.time]

end Acceptance

namespace Examples
open AdultCareAppointment
open GermanLegalLean.BGB.KinshipAndParentage (Event)

private def ctx : CaseRef := ⟨"Verfahren RT17", "Dana", 140⟩
private def court := "Betreuungsgericht T"
private def task : Area := .ordinary "Vermögensangelegenheit V7"
private def occurrence (id actor recipient subject : String) (t : Tick) : CaseEvent :=
  ⟨ctx.docket, ctx.person, id, actor, recipient, subject, Event.known t, .yes⟩
private def negativeEvent (id actor recipient subject : String) : CaseEvent :=
  ⟨ctx.docket, ctx.person, id, actor, recipient, subject, { occurred := .no }, .no⟩
private def order (person id : String) (issued effective : Tick) : CourtOrder := {
  context := ctx, holder := person, court, reference := id, appointsThisHolderInThisCase := .yes,
  issued := occurrence (id ++ "-ERLASS") court "Akte" id issued,
  notice := .ordinary (occurrence (id ++ "-BEKANNTGABE") court person id effective) }
private def member (person id : String) (issued effective : Tick) (area : Area) (kind : HolderKind) (role : Role) : Member := {
  office := {
    order := order person id issued effective, assignments := [⟨area, .yes, .yes⟩],
    completeAssignmentList := .yes,
    effectBasis := .ordinary ⟨{ ctx with asOf := issued }, court, id, id ++ "-ERLASS", some 56, .yes⟩,
    stillOperativeInThisCase := .yes },
  kind, role, roleEstablishedForExactAssignment := .yes }

private def main : Member := member "Hale" "B 31" 20 24 task (.natural .yes) .regular
private def peer : Member := member "Jon" "B 52" 21 25 task (.natural .no) .regular
private def special : Member := member "Kesi" "B 76" 27 33 specialConsentArea (.natural .yes) .distinctConsent
private def team : Multiple.Group := ⟨ctx, "Mehrpersonenbestellung Q2", [main, peer], .yes, .yes, .yes⟩
private def manyPros : Multiple.Group := { team with members := [main, { peer with kind := .natural .yes }] }
private def relevantException : Multiple.Group := { team with members := [main, special] }
private def joint : Multiple.JointExercise := {
  group := team, area := task, relevantPeople := ["Hale", "Jon"], everyoneAssignedToSameAreaIsIncluded := .yes,
  participants := ["Hale", "Jon"], action := occurrence "Handlung R7" "Hale" "Dritte" task.description ctx.asOf,
  responsibleCourt := court, soloCourtAuthorization := negativeEvent "A642" court "Akte" team.reference,
  soloCourtOrderCoversActorAndArea := .no, dangerIfDeferred := .no }
private def alone := { joint with participants := ["Hale"] }
private def urgent := { alone with dangerIfDeferred := .yes }
private def courtAuthorized := { alone with
  soloCourtAuthorization := occurrence "Ausnahme A5" court "Akte" team.reference 138,
  soloCourtOrderCoversActorAndArea := .yes }
private def thirdCoCarer : Member := member "Luis" "B 67" 22 26 task (.natural .no) .regular
private def omittedCoCarer : Multiple.JointExercise := { joint with
  group := { joint.group with members := [main, peer, thirdCoCarer] } }
private def personalQuestion : Multiple.SpecialDecision := ⟨ctx, .yes, main.office.order.holder, some special⟩

private def association : Member := member "Betreuungsverein V4" "Bestellung BV" 43 47 task (.recognizedAssociation .yes) .regular
private def authority : Member := member "Betreuungsbehörde A2" "Bestellung BA" 43 47 task (.responsibleAuthority .yes) .regular
private def associationEntry : Institution.Appointment := {
  member := association, eligibleWishForExactAssociation := .yes, naturalPersonsInsufficient := .no,
  associationCareInsufficient := .no,
  institutionalConsent := occurrence "Einwilligung IV9" association.office.order.holder court association.office.order.reference 39 }
private def authorityEntry : Institution.Appointment := {
  member := authority, naturalPersonsInsufficient := .yes, associationCareInsufficient := .yes }
private def delegated : Institution.Administration := {
  appointment := associationEntry, delegationId := "Übertragung D21", toPerson := "Mika",
  stage := .first (occurrence "Auslöser A1" association.office.order.holder "Akte" association.office.order.reference 47),
  delegateIsNatural := .yes,
  transfer := occurrence "Übertragung Ü1" association.office.order.holder "Mika" "Übertragung D21" 51,
  proposedPerson := "Mika", proposalActuallyNamesThisPerson := .yes,
  proposal := occurrence "Vorschlag VG2" ctx.person association.office.order.holder "Übertragung D21" 50,
  importantReasonsAgainstProposal := .no,
  deadline := some ⟨"Auslöser A1", some 67, .yes⟩,
  noticeToCourt := occurrence "Mitteilung M4" association.office.order.holder court "Übertragung D21" 64,
  reportedPerson := "Mika", noticeAsSoonAsPossible := .yes,
  detectedAdequateNaturalPersonCare := occurrence "Kenntnis K7" association.office.order.holder "Akte" association.office.order.reference 88,
  actuallyAdequate := .yes,
  changesNotifiedToCourt := occurrence "Mitteilung M9" association.office.order.holder court association.office.order.reference 90 }
private def afterChange : Institution.Administration := { delegated with
  delegationId := "Wechsel D22", stage := .changed "Mika" (occurrence "Auslöser A2" association.office.order.holder "Akte" "Wechsel D22" 71),
  toPerson := "Lia", proposedPerson := "Lia", reportedPerson := "Lia",
  transfer := occurrence "Übertragung Ü2" association.office.order.holder "Lia" "Wechsel D22" 72,
  proposal := occurrence "Vorschlag VG3" ctx.person association.office.order.holder "Wechsel D22" 69,
  noticeToCourt := occurrence "Mitteilung M8" association.office.order.holder court "Wechsel D22" 81,
  deadline := some ⟨"Auslöser A2", some 86, .yes⟩ }
private def authorityDelegation : Institution.Administration := { delegated with
  appointment := authorityEntry,
  stage := .first (occurrence "Auslöser A1" authority.office.order.holder "Akte" authority.office.order.reference 47),
  transfer := occurrence "Übertragung Ü1" authority.office.order.holder "Mika" "Übertragung D21" 51,
  proposal := occurrence "Vorschlag VG2" ctx.person authority.office.order.holder "Übertragung D21" 50,
  noticeToCourt := occurrence "Mitteilung M4" authority.office.order.holder court "Übertragung D21" 64,
  detectedAdequateNaturalPersonCare := occurrence "Kenntnis K7" authority.office.order.holder "Akte" authority.office.order.reference 88,
  changesNotifiedToCourt := occurrence "Mitteilung M9" authority.office.order.holder court authority.office.order.reference 90 }

private def factual : Replacement.Review := {
  context := ctx, primary := main, area := task, incident := "Verhinderung H5",
  nature := .factual, continuesAtAction := .yes, precautionSuitsConcreteNeed := .yes,
  identifiedHindrance := occurrence "HINDERNIS H1" main.office.order.holder "Akte" "Verhinderung H5" 73,
  replacement := some (member "Regina" "Ersatz C1" 29 31 task (.natural .no) .factualSubstitute) }
private def authorizedAssociation := { association with role := .factualSubstitute }
private def associationStandby : Replacement.Review := { factual with
  replacement := some authorizedAssociation,
  associationRoute := some { associationEntry with member := authorizedAssociation, eligibleWishForExactAssociation := .no } }
private def authorityReplacement : Member := { authority with role := .factualSubstitute }
private def authorityStandby : Replacement.Review := { factual with
  replacement := some authorityReplacement,
  authorityRoute := some { authorityEntry with member := authorityReplacement },
  authorityFallbackCoversThisStandby := .yes }
private def legal : Replacement.Review := { factual with
  nature := .legal, concernsOneLegallyDefinedMatter := .yes,
  replacement := some (member "Regina" "Ergänzung C2" 77 79 task (.natural .no) .legalSupplement) }

private def appointedPerson : CourtOrder := order "June" "Auswahl A6" 44 48
private def ready : Acceptance.Entry := {
  prospective := appointedPerson,
  selectedByCourt := occurrence "Auswahl X6" court appointedPerson.holder appointedPerson.reference 39,
  selectedNaturalPerson := .yes, familyCircumstancesReviewed := .yes, workCircumstancesReviewed := .yes,
  otherCircumstancesReviewed := .yes, reasonablyAcceptable := .yes,
  readiness := occurrence "Bereitschaft B1" appointedPerson.holder court appointedPerson.reference 41, employment := .independent }
private def employee : Acceptance.Entry := { ready with
  employment := .association association.office.order.holder .yes .yes .yes,
  organizationConsent := occurrence "Einwilligung E11" association.office.order.holder court appointedPerson.reference 42 }
private def authorityEmployee : Acceptance.Entry := { ready with
  employment := .authority authority.office.order.holder .yes .yes,
  organizationConsent := occurrence "Einwilligung E12" authority.office.order.holder court appointedPerson.reference 42 }

private def yes (g : Guard) : Prop := g.established true = true
private def no (g : Guard) : Prop := g.established false = true
private def openBy (g : Guard) : Prop := g.established true = false ∧ g.established false = false
private instance (g : Guard) : Decidable (yes g) := inferInstanceAs (Decidable (g.established true = true))
private instance (g : Guard) : Decidable (no g) := inferInstanceAs (Decidable (g.established false = true))
private instance (g : Guard) : Decidable (openBy g) := inferInstanceAs (Decidable (g.established true = false ∧ g.established false = false))

theorem several_appointments_require_better_care_and_exact_roles :
  yes team.betterAllows ∧ yes team.exactDistribution ∧ yes team.professionalLimit ∧ no manyPros.professionalLimit ∧
  no ({ team with betterServiceOfAffairs := .no } : Multiple.Group).betterAllows ∧
  openBy ({ team with rosterComplete := .no } : Multiple.Group).exactDistribution ∧
  yes relevantException.professionalLimit ∧
  no ({ relevantException with members := [main, special, { peer with kind := .natural .yes }] } : Multiple.Group).professionalLimit ∧
  openBy ({ team with members := [main, { peer with kind := .natural .unknown }] } : Multiple.Group).professionalLimit ∧
  yes personalQuestion.distinctRequired ∧ yes personalQuestion.hasSeparateHolder ∧
  no ({ personalQuestion with special := some (member "Hale" "Sonderbeschluss" 20 25 specialConsentArea (.natural .yes) .distinctConsent) } : Multiple.SpecialDecision).hasSeparateHolder := by decide

theorem joint_exercise_distinguishes_ordinary_rule_court_order_and_urgency :
  yes joint.sharedMandate ∧ yes joint.exercisesWithinRule ∧ no alone.exercisesWithinRule ∧
  yes urgent.exercisesWithinRule ∧ yes courtAuthorized.exercisesWithinRule ∧
  openBy ({ alone with dangerIfDeferred := .unknown } : Multiple.JointExercise).exercisesWithinRule ∧
  no ({ courtAuthorized with soloCourtAuthorization := { courtAuthorized.soloCourtAuthorization with subject := "Andere Betreuung" } } : Multiple.JointExercise).exercisesWithinRule ∧
  no ({ joint with participants := ["Hale", "Niemand"] } : Multiple.JointExercise).exercisesWithinRule ∧
  openBy ({ joint with everyoneAssignedToSameAreaIsIncluded := .no } : Multiple.JointExercise).exercisesWithinRule ∧
  openBy omittedCoCarer.exercisesWithinRule ∧
  omittedCoCarer.exercisesWithinRule.premises.any (·.evidence == .disputed) = true ∧
  no ({ omittedCoCarer with relevantPeople := ["Hale", "Jon", "Luis"] } : Multiple.JointExercise).exercisesWithinRule ∧
  yes ({ omittedCoCarer with relevantPeople := ["Hale", "Jon", "Luis"], participants := ["Hale", "Jon", "Luis"] } :
    Multiple.JointExercise).exercisesWithinRule := by decide

theorem actual_and_legal_hindrances_activate_distinct_roles :
  yes factual.precautionPermitted ∧ yes factual.standbyMustHandle ∧ no factual.supplementRequired ∧
  yes legal.supplementRequired ∧ yes legal.supplementAppointed ∧ no legal.standbyMustHandle ∧
  no ({ legal with concernsOneLegallyDefinedMatter := .no } : Replacement.Review).supplementRequired ∧
  openBy ({ factual with nature := .unknown } : Replacement.Review).standbyMustHandle ∧
  yes associationStandby.associationStandbyPossible ∧ yes associationStandby.standbyMustHandle ∧
  yes authorityStandby.authorityStandbyEstablished ∧ yes authorityStandby.standbyMustHandle ∧
  openBy ({ authorityStandby with authorityFallbackCoversThisStandby := .unknown } : Replacement.Review).standbyMustHandle ∧
  no ({ associationStandby with associationRoute := some { associationEntry with
    member := authorizedAssociation,
    institutionalConsent := occurrence "Einwilligung F1" association.office.order.holder court "Anderer Fall" 39 } } : Replacement.Review).standbyMustHandle ∧
  no ({ legal with replacement := some (member "Regina" "Ergänzung C2" 69 70 task (.natural .no) .legalSupplement) } : Replacement.Review).supplementAppointed := by decide

theorem institutional_appointment_uses_consent_fallback_and_personal_scope_limit :
  yes associationEntry.associationActuallyAppointed ∧ yes authorityEntry.authorityActuallyAppointed ∧
  no ({ associationEntry with institutionalConsent := { associationEntry.institutionalConsent with actor := "Fremder Verein" } } : Institution.Appointment).associationActuallyAppointed ∧
  openBy ({ associationEntry with institutionalConsent := {} } : Institution.Appointment).associationActuallyAppointed ∧
  no ({ authorityEntry with associationCareInsufficient := .no } : Institution.Appointment).authorityShouldBeAppointed ∧
  yes (associationEntry.specialDecisionProhibited specialConsentArea) ∧
  yes (authorityEntry.specialDecisionProhibited specialConsentArea) ∧
  no (authorityEntry.specialDecisionProhibited task) := by decide

theorem delegation_proposal_deadline_and_later_reports_keep_identity_and_time :
  yes delegated.naturalPersonAssigned ∧ yes delegated.proposalFulfilled ∧ yes delegated.notifiedAsSoonAndWithinTwoWeeks ∧
  yes afterChange.changedDelegateBranch ∧ yes afterChange.proposalFulfilled ∧ yes afterChange.notifiedAsSoonAndWithinTwoWeeks ∧
  no ({ afterChange with deadline := delegated.deadline } : Institution.Administration).notifiedWithinTwoWeeks ∧
  no ({ delegated with reportedPerson := "Andere Person" } : Institution.Administration).notifiedWithinTwoWeeks ∧
  no ({ delegated with noticeToCourt := occurrence "M5" association.office.order.holder court delegated.delegationId 67 } : Institution.Administration).notifiedWithinTwoWeeks ∧
  yes ({ delegated with noticeAsSoonAsPossible := .no } : Institution.Administration).notifiedWithinTwoWeeks ∧
  no ({ delegated with noticeAsSoonAsPossible := .no } : Institution.Administration).notifiedAsSoonAndWithinTwoWeeks ∧
  no ({ delegated with importantReasonsAgainstProposal := .yes } : Institution.Administration).proposalMustBeFollowed ∧
  yes delegated.adequateNaturalCareNowKnown ∧ yes delegated.naturalCareReported ∧
  no ({ delegated with detectedAdequateNaturalPersonCare := occurrence "K5" association.office.order.holder "Akte" association.office.order.reference 30 } : Institution.Administration).adequateNaturalCareNowKnown ∧
  yes authorityDelegation.authorityAnalogue ∧ yes authorityDelegation.naturalCareReported := by decide

theorem acceptance_is_separate_from_prior_readiness_and_external_consent :
  yes ready.mustAccept ∧ yes ready.readinessBeforeAppointment ∧
  yes ({ ready with readiness := {} } : Acceptance.Entry).mustAccept ∧
  openBy ({ ready with readiness := {} } : Acceptance.Entry).readinessBeforeAppointment ∧
  no ({ ready with reasonablyAcceptable := .no } : Acceptance.Entry).mustAccept ∧
  no ({ ready with readiness := occurrence "B2" appointedPerson.holder court appointedPerson.reference 45 } : Acceptance.Entry).readinessBeforeAppointment ∧
  openBy ({ ready with readiness := occurrence "B2" appointedPerson.holder court appointedPerson.reference 44 } : Acceptance.Entry).readinessBeforeAppointment ∧
  yes employee.associationEmployeeClearance ∧ yes authorityEmployee.authorityEmployeeClearance ∧
  no ({ employee with organizationConsent := { employee.organizationConsent with subject := "Dieselbe Person in anderer Betreuung" } } : Acceptance.Entry).associationEmployeeClearance ∧
  no ({ authorityEmployee with organizationConsent := { authorityEmployee.organizationConsent with actor := "Andere Behörde" } } : Acceptance.Entry).authorityEmployeeClearance := by decide

private def caseRow (id description : String) (findings : List (Branch String))
    (issues : List String := []) : PackageCase :=
  ⟨"BETREUERROLLEN-" ++ id, description, findings, some ctx.asOf, [], issues⟩

def cases : List PackageCase := [
  caseRow "JOINT-APPOINTMENT-BETTER-CARE" "Zwei Personen können den konkreten Fall gemeinsam besser besorgen. Die gerichtlichen Zuweisungen sind einzeln belegt." team.findings,
  caseRow "TWO-ORDINARY-PROFESSIONALS" "Beide vorgeschlagenen Personen sind berufliche Betreuer im gewöhnlichen Aufgabenbereich." manyPros.findings,
  caseRow "SPECIAL-PROFESSIONAL-EXCEPTION" "Neben einem beruflichen Betreuer für allgemeine Aufgaben ist eine weitere Person ausdrücklich im besonderen gesetzlichen Zweig bestellt." relevantException.findings,
  caseRow "TEAM-ROSTER-UNVERIFIED" "Mehrere Personen sind belegt. Vollständigkeit des Verzeichnisses ist verneint."
    ({ team with rosterComplete := .no } : Multiple.Group).findings,
  caseRow "SPECIFIC-NATURAL-PERSON-FOR-PROTECTED-DECISION" "Eine andere natürliche Person ist für die rechtlich bezeichnete besondere Einwilligungsentscheidung bestellt."
    personalQuestion.findings ["Die Voraussetzungen für die konkrete Einwilligung nach § 1830 werden gesondert beurteilt."],
  caseRow "JOINT-EXERCISE-ALL-PARTICIPATE" "Beide für V7 bestellten Betreuer nehmen die Handlung vor." joint.findings,
  caseRow "KNOWN-CO-CARER-OMITTED" "Die Akte belegt einen weiteren für V7 bestellten Betreuer. Der als vollständig bezeichnete Kreis für diese Handlung enthält ihn nicht."
    omittedCoCarer.findings ["Der bestätigte Fortbestand des dritten Amts widerspricht dem behaupteten vollständigen Kreis."],
  caseRow "SOLE-ACTION-WITHOUT-EXCEPTION" "Einer der beiden Betreuer handelt allein. Gerichtliche Ausnahme und rechtlich einschlägige Eillage sind ausgeschlossen." alone.findings,
  caseRow "SOLE-ACTION-IN-PROVED-URGENT-CASE" "Bei demselben Zuständigkeitskreis ist die Gefahr des Aufschubs konkret festgestellt." urgent.findings,
  caseRow "SOLE-ACTION-AUTHORIZED-BY-COURT" "Der zugeordnete Beschluss lässt die andere Ausübungsweise vor der Handlung zu." courtAuthorized.findings,
  caseRow "SOLE-ACTION-URGENCY-OPEN" "Belegt ist nur die alleinige Handlung. Ob der Aufschub eine Gefahr verursacht hätte, bleibt offen."
    ({ alone with dangerIfDeferred := .unknown } : Multiple.JointExercise).findings,
  caseRow "FACTUAL-STANDBY" "Vorsorgliche Bestellung und tatsächliche fortbestehende Verhinderung in V7 sind belegt." factual.findings,
  caseRow "TYPE-OF-HINDRANCE-OPEN" "Die Art des Hindernisses in der einzelnen Angelegenheit ist noch nicht festgestellt."
    ({ factual with nature := .unknown } : Replacement.Review).findings,
  caseRow "ASSOCIATION-STANDBY-WITHOUT-ORDINARY-PRECONDITIONS" "Der einwilligende anerkannte Verein ist im bedarfsbezogenen Vorsorgezweig bestellt. Weder Wunsch noch unzureichende natürliche Betreuung liegen vor."
    associationStandby.findings,
  caseRow "AUTHORITY-STANDBY-FALLBACK-SPECIFICALLY-ESTABLISHED" "Für genau die rechtlich zugeordnete Verhinderungsbetreuung ist der Auffangweg der bestellten Behörde geprüft."
    authorityStandby.findings,
  caseRow "AUTHORITY-STANDBY-FALLBACK-OPEN" "Die Behörde ist für den zeitweise verhinderten Betreuer benannt. Ob der Auffangweg auf diese Verhinderungsbetreuung anwendbar ist, bleibt offen."
    ({ authorityStandby with authorityFallbackCoversThisStandby := .unknown } : Replacement.Review).findings,
  caseRow "LEGAL-HINDRANCE-WITH-SUPPLEMENT" "Ein konkretes rechtliches Hindernis löst die Ergänzungsbestellung im einzelnen Bereich aus." legal.findings,
  caseRow "PREMATURE-SUPPLEMENT-DECISION" "Der vorgebrachte Beschluss liegt vor dem ihm zugeordneten rechtlichen Hindernis."
    ({ legal with replacement := some (member "Regina" "Ergänzung C2" 69 70 task (.natural .no) .legalSupplement) } : Replacement.Review).findings,
  caseRow "INSTITUTION-ORDINARY-WISH-AND-CONSENT" "Der anerkannte Betreuungsverein ist gewünscht und hat in seine Bestellung eingewilligt."
    (associationEntry.findings task),
  caseRow "ASSOCIATION-CONSENT-OPEN" "Der konkrete Verein ist gewünscht. Seine Einwilligung bleibt offen."
    (({ associationEntry with institutionalConsent := {} } : Institution.Appointment).findings task),
  caseRow "AUTHORITY-FALLBACK" "Natürliche Personen und der Verein können die rechtliche Betreuung nicht hinreichend wahrnehmen. Die zuständige Behörde ist bestellt."
    (authorityEntry.findings task),
  caseRow "AUTHORITY-FALLBACK-BLOCKED-BY-ASSOCIATION" "Eine ausreichende Vereinsbetreuung ist festgestellt."
    (({ authorityEntry with associationCareInsufficient := .no } : Institution.Appointment).findings task),
  caseRow "SPECIAL-CONSENT-EXCLUDED-FOR-ASSOCIATION" "Der bezeichnete Verein kann für die gesetzlich vorbehaltene Einwilligungsentscheidung nicht zuständig sein."
    (associationEntry.findings specialConsentArea),
  caseRow "SPECIAL-CONSENT-EXCLUDED-FOR-AUTHORITY" "Auch die konkret belegte Auffangbestellung der Behörde erfasst diese Entscheidung nicht."
    (authorityEntry.findings specialConsentArea),
  caseRow "FIRST-DELEGATION-DUE-NOTICE-AND-PROPOSAL" "Nach der Bestellung liegt der Vorschlag rechtzeitig vor. Der Verein folgt ihm und meldet die konkrete Person alsbald innerhalb der Frist."
    delegated.findings,
  caseRow "IMPORTANT-REASON-AGAINST-PROPOSAL" "Der rechtlich als wichtig bewertete Grund gegen den konkreten Vorschlag steht fest."
    ({ delegated with importantReasonsAgainstProposal := .yes } : Institution.Administration).findings,
  caseRow "DELEGATION-DATE-WINDOW-NOT-ESTABLISHED" "Die tatsächliche Mitteilung ist belegt. Der rechtlich bestimmte erste Ausschlusstag bleibt offen."
    ({ delegated with deadline := none } : Institution.Administration).findings,
  caseRow "AFTER-TWO-WEEKS-FIRST-EXCLUDED-MARK" "Die Mitteilung liegt bei der ersten rechtlich ausgeschlossenen Zeitmarke t67."
    ({ delegated with noticeToCourt := occurrence "M5" association.office.order.holder court delegated.delegationId 67 } : Institution.Administration).findings,
  caseRow "WITHIN-LIMIT-BUT-NOT-AS-SOON-AS-POSSIBLE" "Die Meldung ist innerhalb der Frist, nach rechtlicher Einordnung jedoch nicht alsbald erstattet."
    ({ delegated with noticeAsSoonAsPossible := .no } : Institution.Administration).findings,
  caseRow "WRONG-REPORTED-DELEGATE" "Die Meldung nennt eine andere Person als die mit der Wahrnehmung beauftragte Person."
    ({ delegated with reportedPerson := "Andere Person" } : Institution.Administration).findings,
  caseRow "CHANGED-DELEGATE-OWN-DEADLINE" "Berücksichtigung des Vorschlags und eigene Frist beim wirksamen Wechsel von Mika zu Lia."
    afterChange.findings,
  caseRow "CHANGED-DELEGATE-NOT-ORIGINAL-DEADLINE" "Die vorgelegte Frist gehört zur ursprünglichen Bestellung und betraf nicht den konkret gemeldeten Wechsel."
    ({ afterChange with deadline := delegated.deadline } : Institution.Administration).findings,
  caseRow "NEW-SUFFICIENT-NATURAL-CARE-REPORT-OPEN" "Hinreichende Betreuung durch natürliche Personen ist später bekannt geworden. Ob der Verein dies bereits mitteilte, ist offen."
    ({ delegated with changesNotifiedToCourt := {} } : Institution.Administration).findings,
  caseRow "AUTHORITY-APPLIES-DELEGATION-AND-REPORTS" "Die wirksam bestellte Betreuungsbehörde hat die personenbezogene Zuweisung und die beiden Arten von Mitteilungen entsprechend vorgenommen."
    authorityDelegation.findings,
  caseRow "REQUESTED-PERSON-MUST-ACCEPT-AND-IS-READY" "Das Gericht hat die Person ausgewählt. Die Zumutbarkeit steht nach den drei Umständen fest. Bereitschaft liegt rechtzeitig vor."
    ready.findings,
  caseRow "DUTY-WITHOUT-PROVED-READINESS" "Zumutbarkeit und Auswahl sind belegt. Ob die Person ihre Bereitschaft rechtzeitig erklärt hat, bleibt offen."
    ({ ready with readiness := {} } : Acceptance.Entry).findings,
  caseRow "READY-ONLY-AFTER-APPOINTMENT" "Die konkret zugeordnete Bereitschaft t45 liegt nach der Bestellung t44."
    ({ ready with readiness := occurrence "B2" appointedPerson.holder court appointedPerson.reference 45 } : Acceptance.Entry).findings,
  caseRow "ASSOCIATION-EMPLOYEE-CONSENT" "Der anerkannte Verein willigt in die genau zugeordnete Bestellung seines Mitarbeiters als Vereinsbetreuer ein."
    employee.findings,
  caseRow "WRONG-ORDER-FOR-ASSOCIATION-EMPLOYEE-CONSENT" "Die Einwilligung desselben Vereins betrifft eine andere Bestellung."
    ({ employee with organizationConsent := { employee.organizationConsent with subject := "Andere Bestellung" } } : Acceptance.Entry).findings,
  caseRow "AUTHORITY-EMPLOYEE-CONSENT" "Die zuständige Behörde willigt in die konkrete Bestellung ihres Mitarbeiters ein."
    authorityEmployee.findings]

end Examples

def package : Package := ⟨"adult-care-roles-and-acceptance", "Mehrere Betreuer, Organisationsbetreuung und Übernahme nach §§ 1817–1819 BGB", Examples.cases⟩

end GermanLegalLean.BGB.AdultCareRolesAndAcceptance
