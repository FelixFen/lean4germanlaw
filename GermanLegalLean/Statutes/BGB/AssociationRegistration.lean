import GermanLegalLean.Statutes.BGB.AssociationDissolution

namespace GermanLegalLean.BGB.AssociationRegistration

open AssociationDissolution (State seatIn)
open PerformanceBreach (Occurrence Record)

abbrev districtSource := "bgb.55.1.seat-district-court"
abbrev ordinanceSource := "bgb.55a.1.1.automated-register-ordinance"
abbrev dataManagementSource := "bgb.55a.1.2.1.sound-data-processing"
abbrev lossPreventionSource := "bgb.55a.1.2.1.loss-prevention"
abbrev backupSource := "bgb.55a.1.2.1.daily-copies"
abbrev safekeepingSource := "bgb.55a.1.2.1.safe-originals-and-copies"
abbrev promptStorageSource := "bgb.55a.1.2.2.prompt-storage"
abbrev durableStorageSource := "bgb.55a.1.2.2.durable-readable-reproduction"
abbrev gdprSource := "bgb.55a.1.2.3.union-data-protection"
abbrev delegationSource := "bgb.55a.1.3.delegation-to-justice-administration"
abbrev replacementSource := "bgb.55a.2.1.replace-register-page"
abbrev closingNoteSource := "bgb.55a.2.2.old-page-closing-note"
abbrev storageEffectSource := "bgb.55a.3.1.effect-of-recorded-entry"
abbrev confirmSource := "bgb.55a.3.2.confirm-effect-conditions"
abbrev recordingDaySource := "bgb.55a.3.3.record-day-of-effect"
abbrev membershipCountSource := "bgb.56.1.seven-members"
abbrev charterPurposeSource := "bgb.57.1.1.charter-purpose"
abbrev charterNameSource := "bgb.57.1.1.charter-name"
abbrev charterSeatSource := "bgb.57.1.1.charter-seat"
abbrev charterIntentSource := "bgb.57.1.1.charter-registration-intention"
abbrev nameDifferenceSource := "bgb.57.2.1.distinct-local-name"
abbrev membershipTermsSource := "bgb.58.1.1.membership-entry-and-exit"
abbrev contributionSource := "bgb.58.1.2.membership-contributions"
abbrev boardFormationSource := "bgb.58.1.3.board-formation"
abbrev meetingReasonsSource := "bgb.58.1.4.calling-conditions"
abbrev meetingFormSource := "bgb.58.1.4.form-of-call"
abbrev meetingRecordSource := "bgb.58.1.4.record-member-decisions"
abbrev boardFilingSource := "bgb.59.1.1.board-must-file"
abbrev charterCopySource := "bgb.59.2.1.charter-copies"
abbrev directorCopySource := "bgb.59.2.1.appointment-copies"
abbrev signaturesSource := "bgb.59.3.1.seven-member-signatures"
abbrev charterDateSource := "bgb.59.3.1.charter-adoption-day"
abbrev refusalSource := "bgb.60.1.refusal-with-reasons"
abbrev entryNameSource := "bgb.64.1.register-name"
abbrev entrySeatSource := "bgb.64.1.register-seat"
abbrev entryDateSource := "bgb.64.1.register-charter-creation-day"
abbrev entryBoardSource := "bgb.64.1.register-board-members"
abbrev entryPowersSource := "bgb.64.1.register-representation-powers"
abbrev suffixSource := "bgb.65.1.registered-association-suffix"

inductive OrdinanceIssuer where
  | stateGovernment | stateJusticeAdministration | other | unknown
  deriving Repr

structure StoreSafeguards where
  properProcessing : Evidence := .unknown
  preventionOfLoss : Evidence := .unknown
  copiesUpdatedDaily : Evidence := .unknown
  originalsAndCopiesKeptSafely : Evidence := .unknown
  entriesRecordedPromptly : Evidence := .unknown
  entriesDurablyReadableUnchanged : Evidence := .unknown
  gdpr24 : Evidence := .unknown
  gdpr25 : Evidence := .unknown
  gdpr32 : Evidence := .unknown
  deriving Repr

def StoreSafeguards.requirements (f : StoreSafeguards) : List (String × String × Guard) :=
  [⟨"proper-processing", dataManagementSource, .fact "Ordnungsgemäße Datenverarbeitung" f.properProcessing [dataManagementSource]⟩,
   ⟨"loss-prevention", lossPreventionSource, .fact "Vorkehrungen gegen Datenverlust getroffen" f.preventionOfLoss [lossPreventionSource]⟩,
   ⟨"daily-copies", backupSource, .fact "Erforderliche Kopien sind mindestens tagesaktuell" f.copiesUpdatedDaily [backupSource]⟩,
   ⟨"safe-storage", safekeepingSource, .fact "Originaldaten und Kopien werden sicher aufbewahrt" f.originalsAndCopiesKeptSafely [safekeepingSource]⟩,
   ⟨"prompt-entry", promptStorageSource, .fact "Eintragungen können alsbald aufgenommen werden" f.entriesRecordedPromptly [promptStorageSource]⟩,
   ⟨"durable-reproduction", durableStorageSource, .fact "Eintragungen bleiben dauerhaft unverändert lesbar" f.entriesDurablyReadableUnchanged [durableStorageSource]⟩,
   ⟨"union-data-protection", gdprSource, .all [
      .fact "Die Anforderungen von Art. 24 DSGVO sind erfüllt" f.gdpr24 [gdprSource],
      .fact "Die Anforderungen von Art. 25 DSGVO sind erfüllt" f.gdpr25 [gdprSource],
      .fact "Die Anforderungen von Art. 32 DSGVO sind erfüllt" f.gdpr32 [gdprSource]]⟩]

structure MachineRegisterScope where
  registry : String
  state : Option State := none
  asOf : Tick
  ordinance : Record Occurrence := {}
  issuer : OrdinanceIssuer := .unknown
  delegation : Record Occurrence := {}
  appliesToThisRegister : Evidence := .unknown
  safeguards : StoreSafeguards := {}
  deriving Repr

def MachineRegisterScope.authority (f : MachineRegisterScope) (issuedAt : Tick) : Guard :=
  match f.issuer with
  | .stateGovernment => .top
  | .stateJusticeAdministration =>
    f.delegation.guard "Delegation an Landesjustizverwaltung durch Rechtsverordnung" [delegationSource]
      (·.observed issuedAt "Wirksame Delegationsverordnung" [delegationSource])
  | .other => .bottom
  | .unknown => .fact "Verordnungsgeber und Befugnis festgestellt" .unknown [ordinanceSource, delegationSource]

def MachineRegisterScope.scope (f : MachineRegisterScope) : Guard := .all [
  .check "Vereinsregister identifiziert" (!f.registry.isEmpty), seatIn f.state [ordinanceSource]]

def MachineRegisterScope.operative (f : MachineRegisterScope) (atTime : Tick) : Guard := .all [
  f.scope, .fact "Die Verordnung erfasst genau dieses Register und diesen Umfang"
    f.appliesToThisRegister [ordinanceSource],
  .all (f.safeguards.requirements.map (fun (_, _, guard) => guard)),
  f.ordinance.guard "Wirksame Rechtsverordnung zur maschinellen Registerführung" [ordinanceSource] fun order => .all [
    order.observed atTime "Rechtsverordnung zur maschinellen Führung" [ordinanceSource], f.authority order.atTime]]

def ordinanceRules (f : MachineRegisterScope) : List (Branch String) :=
  [⟨"government-may-ordain-machine-register", [ordinanceSource], f.registry,
    "Die Landesregierung kann die maschinelle Registerführung und ihren Umfang durch Rechtsverordnung festlegen.", f.scope, none⟩,
   ⟨"delegation-to-state-justice-permitted", [delegationSource], f.registry,
    "Die Landesregierung kann diese Verordnungsermächtigung auf die Landesjustizverwaltung übertragen.", f.scope, none⟩,
   ⟨"machine-register-operation-authorized", [ordinanceSource, delegationSource], f.registry,
    "Der Betrieb als maschinell geführtes Vereinsregister ist im bezeichneten Umfang gestützt.",
    f.operative f.asOf, f.ordinance.selected.map (·.atTime)⟩] ++
  f.safeguards.requirements.map fun (id, source, condition) =>
    ⟨id, [source], f.registry, "Die bezeichnete Voraussetzung für die maschinelle Registerführung ist erfüllt.",
      .all [f.scope, condition], none⟩

structure PageTransition where
  register : MachineRegisterScope
  page : String
  imported : Record Occurrence := {}
  released : Record Occurrence := {}
  samePageDataAndStore : Evidence := .unknown
  closureNoteMade : Evidence := .unknown
  deriving Repr

def PageTransition.completeAt (f : PageTransition) : Option Tick := do
  let _ ← f.imported.selected
  let released ← f.released.selected
  pure released.atTime

def pageRules (f : PageTransition) : List (Branch String) :=
  let switch := Guard.all [.check "Seite des bisherigen Registers identifiziert" (!f.page.isEmpty),
    .fact "Import und Freigabe betreffen dieselben Eintragungen und den bestimmten Datenspeicher"
      f.samePageDataAndStore [replacementSource],
    f.released.guard "Freigabe als Vereinsregister" [replacementSource] fun released => .all [
      released.observed f.register.asOf "Freigabe der Registerseite" [replacementSource],
      f.register.operative released.atTime,
      f.imported.guard "Aufnahme der Seiteneinträge" [replacementSource]
        (·.observed released.atTime "Aufnahme in den bestimmten Speicher" [replacementSource])]]
  [⟨"machine-page-replaces-previous-page", [replacementSource], f.page,
    "Für diese Seite tritt das maschinelle an die Stelle des bisherigen Vereinsregisters.", switch, f.completeAt⟩,
   ⟨"old-page-needs-closing-note", [closingNoteSource], f.page,
    "Die entsprechende Seite des bisherigen Registers muss einen Schließungsvermerk erhalten.", switch, f.completeAt⟩,
   ⟨"old-page-closing-note-present", [closingNoteSource], f.page,
    "Der Schließungsvermerk auf der ersetzten Seite liegt vor.",
    .all [switch, .fact "Schließungsvermerk ist auf genau dieser Seite belegt" f.closureNoteMade [closingNoteSource]], none⟩]

structure MachineEntry where
  register : MachineRegisterScope
  association : String
  entry : String
  stored : Record Occurrence := {}
  reproducible : Record Occurrence := {}
  sameEntryInDesignatedStore : Evidence := .unknown
  conditionsChecked : Evidence := .unknown
  effectiveDaySpecified : Evidence := .unknown
  deriving Repr

def MachineEntry.effectiveAt (f : MachineEntry) : Option Tick := do
  let saved ← f.stored.selected
  let readable ← f.reproducible.selected
  pure (max saved.atTime readable.atTime)

def MachineEntry.ready (f : MachineEntry) (asOf : Tick) : Guard := .all [
  .check "Verein und konkrete Eintragung identifiziert" (!f.entry.isEmpty && !f.association.isEmpty),
  .fact "Selbe Eintragung im rechtlich bestimmten Registerdatenspeicher"
    f.sameEntryInDesignatedStore [storageEffectSource],
  f.stored.guard "Aufnahme dieser Eintragung" [storageEffectSource] fun saved => .all [
    saved.observed asOf "Aufnahme in den Datenspeicher" [storageEffectSource],
    f.reproducible.guard "Dauerhaft unveränderte und lesbare Wiedergabefähigkeit" [storageEffectSource]
      fun readable => .all [readable.observed asOf "Festgestellte Wiedergabefähigkeit" [storageEffectSource],
        f.register.operative (max saved.atTime readable.atTime)]]]

def machineEntryRules (f : MachineEntry) : List (Branch String) :=
  let s := f.entry
  let scope := Guard.all [.check "Eintragung identifiziert" (!s.isEmpty), f.register.operative f.register.asOf]
  let effect := f.ready f.register.asOf
  [⟨"machine-entry-effective", [storageEffectSource], s,
    "Die Eintragung ist mit Aufnahme und dauerhafter unveränderter lesbarer Wiedergabefähigkeit wirksam geworden.",
    effect, f.effectiveAt⟩,
   ⟨"machine-entry-conditions-must-be-checked", [confirmSource], s,
    "Der Eintritt der Wirksamkeitsbedingungen ist durch Bestätigungsanzeige oder auf andere geeignete Weise zu überprüfen.", scope, none⟩,
   ⟨"machine-entry-conditions-checked", [confirmSource], s,
    "Die Wirksamkeitsbedingungen sind auf eine geeignete Weise überprüft worden.",
    .all [scope, .fact "Geeignete Prüfung für diese Eintragung nachgewiesen" f.conditionsChecked [confirmSource]], none⟩,
   ⟨"machine-entry-should-show-day", [recordingDaySource], s,
    "Die Eintragung soll den Tag angeben, an dem sie wirksam wurde.", effect, f.effectiveAt⟩,
   ⟨"machine-entry-shows-effective-day", [recordingDaySource], s,
    "Der richtige Tag des Wirksamwerdens ist angegeben.",
    .all [effect, .fact "Der Tag des Wirksamwerdens ist zutreffend verzeichnet" f.effectiveDaySpecified [recordingDaySource]], none⟩]

structure FilingRequirement where
  present : Evidence := .unknown
  justifiedDeparture : Evidence := .unknown
  deriving Repr

def FilingRequirement.satisfied (f : FilingRequirement) (label source : String) : Guard := .any [
  .fact label f.present [source],
  .fact s!"Rechtlich zulässige Abweichung vom Soll-Erfordernis: {label}" f.justifiedDeparture [source]]

structure RegistrationFiling where
  association : String
  asOf : Tick
  nonEconomicAssociation : Evidence := .unknown
  seeksFirstRegistration : Evidence := .unknown
  courtForSeatDistrict : Evidence := .unknown
  members : Option Nat := none
  membershipCountDeparture : Evidence := .unknown
  hasCharterPurpose : Evidence := .unknown
  hasCharterName : Evidence := .unknown
  hasCharterSeat : Evidence := .unknown
  statesRegistrationIntent : Evidence := .unknown
  nameDistinctLocally : FilingRequirement := {}
  membershipEntryAndExit : FilingRequirement := {}
  ruleOnContributions : FilingRequirement := {}
  ruleOnBoardFormation : FilingRequirement := {}
  meetingCallConditions : FilingRequirement := {}
  meetingCallForm : FilingRequirement := {}
  meetingMinutes : FilingRequirement := {}
  application : Record Occurrence := {}
  filedByBoard : Evidence := .unknown
  charterCopies : Evidence := .unknown
  appointmentCopies : Evidence := .unknown
  memberSignatures : Option Nat := none
  signatureCountDeparture : Evidence := .unknown
  charterAdoptionDay : FilingRequirement := {}
  procedurallyReadyForRefusal : Evidence := .unknown
  courtRefusal : Record Occurrence := {}
  reasonsStated : Evidence := .unknown
  deriving Repr

def prescribedCount (count : Option Nat) (departure : Evidence) (label source : String) : Guard := .any [
  match count with
  | some value => .check s!"{label}: {value} erreicht die Mindestzahl sieben" (7 ≤ value)
  | none => .fact s!"{label} vollständig festgestellt" .unknown [source],
  .fact s!"Rechtlich zulässige Abweichung von der Mindestzahl: {label}" departure [source]]

def RegistrationFiling.requirements (f : RegistrationFiling) : List (String × String × Guard) :=
  [⟨"membership-count", membershipCountSource,
      prescribedCount f.members f.membershipCountDeparture "Mitglieder des Vereins" membershipCountSource⟩,
   ⟨"charter-purpose", charterPurposeSource, .fact "Vereinszweck in der Satzung genannt" f.hasCharterPurpose [charterPurposeSource]⟩,
   ⟨"charter-name", charterNameSource, .fact "Vereinsname in der Satzung genannt" f.hasCharterName [charterNameSource]⟩,
   ⟨"charter-seat", charterSeatSource, .fact "Vereinssitz in der Satzung genannt" f.hasCharterSeat [charterSeatSource]⟩,
   ⟨"charter-registration-intent", charterIntentSource,
      .fact "Aus der Satzung ergibt sich die Eintragungsabsicht" f.statesRegistrationIntent [charterIntentSource]⟩,
   ⟨"locally-distinct-name", nameDifferenceSource,
      f.nameDistinctLocally.satisfied "Der Name unterscheidet sich deutlich von den maßgeblichen örtlichen Vereinsnamen" nameDifferenceSource⟩,
   ⟨"membership-entry-and-exit", membershipTermsSource,
      f.membershipEntryAndExit.satisfied "Satzungsregeln zu Eintritt und Austritt" membershipTermsSource⟩,
   ⟨"membership-contributions", contributionSource,
      f.ruleOnContributions.satisfied "Satzung bestimmt, ob und welche Beiträge zu leisten sind" contributionSource⟩,
   ⟨"board-formation", boardFormationSource,
      f.ruleOnBoardFormation.satisfied "Satzungsregeln zur Bildung des Vorstands" boardFormationSource⟩,
   ⟨"meeting-call-conditions", meetingReasonsSource,
      f.meetingCallConditions.satisfied "Satzungsregeln zu Voraussetzungen der Berufung" meetingReasonsSource⟩,
   ⟨"meeting-call-form", meetingFormSource,
      f.meetingCallForm.satisfied "Satzungsregeln zur Form der Berufung" meetingFormSource⟩,
   ⟨"meeting-minutes", meetingRecordSource,
      f.meetingMinutes.satisfied "Satzungsregeln zur Beurkundung von Beschlüssen" meetingRecordSource⟩,
   ⟨"board-filed-application", boardFilingSource, .fact "Anmeldung stammt vom zuständigen Vorstand" f.filedByBoard [boardFilingSource]⟩,
   ⟨"charter-copy-attached", charterCopySource, .fact "Satzungsabschriften beigefügt" f.charterCopies [charterCopySource]⟩,
   ⟨"director-appointment-copies", directorCopySource,
      .fact "Abschriften der Bestellungsurkunden des Vorstands beigefügt" f.appointmentCopies [directorCopySource]⟩,
   ⟨"charter-signatures", signaturesSource,
      prescribedCount f.memberSignatures f.signatureCountDeparture "Unterzeichnende Mitglieder" signaturesSource⟩,
   ⟨"charter-adoption-day", charterDateSource, f.charterAdoptionDay.satisfied "Tag der Satzungserrichtung angegeben" charterDateSource⟩]

def materialFilingDefect (scope court filed : Guard) (requirements : List Guard) : Guard :=
  .all [scope, court, filed, .deny (.all requirements)]

def dutyToRefuseFiling (defect readiness : Guard) : Guard := .all [defect, readiness]

structure CureOrder where
  association : String
  application : String
  applicationAt : Tick
  direction : Occurrence
  givesOpportunityForThisDefect : Evidence := .unknown
  adequacyOfPeriod : Evidence := .unknown
  lastPermittedCure : Option Tick := none
  deriving Repr

inductive CureTrack where
  | nonRemediable
  | remediable (orders : Record CureOrder)
  | unknown | disputed
  deriving Repr

def CureTrack.refusalReady (track : CureTrack) (association : String) (application : Occurrence)
    (asOf : Tick) (sources : List String) : Guard :=
  match track with
  | .nonRemediable => .fact "Der Antragsteller kann den entscheidenden Mangel in diesem Verfahren nicht beheben" .yes sources
  | .remediable orders => orders.guard "Einschlägige gerichtliche Bestimmung einer Beseitigungsfrist" sources fun order =>
      .all [.check "Gerichtliche Verfügung gehört zu genau diesem Verein und dieser Anmeldung"
          (order.association == association && order.application == application.name && order.applicationAt == application.atTime),
        order.direction.observed asOf "Verfahrenswirksame gerichtliche Bestimmung der Beseitigungsfrist" sources,
        .check "Die gerichtliche Bestimmung liegt zeitlich ab der Anmeldung" (application.atTime ≤ order.direction.atTime),
        .fact "Gerichtliche Verfügung gibt für genau diesen Mangel Gelegenheit zur Beseitigung" order.givesOpportunityForThisDefect sources,
        .fact "Die gerichtlich gesetzte Frist ist für die Beseitigung angemessen" order.adequacyOfPeriod sources,
        match order.lastPermittedCure with
        | some last => .check "Letzte zulässige Zeit der Beseitigung liegt ab Fristbestimmung und vor Bewertung"
            (order.direction.atTime ≤ last && last < asOf)
        | none => .fact "Letzte zulässige Zeit der Beseitigung ist rechtlich bestimmt" .unknown sources]
  | .unknown => .fact "Behebbarkeit des Mangels und gebotener Verfahrensschritt sind ungeklärt" .unknown sources
  | .disputed => .fact "Behebbarkeit des Mangels oder gebotener Verfahrensschritt ist streitig" .disputed sources

def filingRules (f : RegistrationFiling) : List (Branch String) :=
  let s := f.association
  let scope := Guard.all [.check "Verein identifiziert" (!s.isEmpty),
    .fact "Es handelt sich um einen Verein im Sinne von § 21" f.nonEconomicAssociation [districtSource],
    .fact "Die Ersteintragung dieses Vereins wird angestrebt" f.seeksFirstRegistration [boardFilingSource]]
  let court := Guard.fact "Amtsgericht ist für den Bezirk des Vereinssitzes zuständig" f.courtForSeatDistrict [districtSource]
  let filed (time : Tick) := f.application.guard "Anmeldung zur Eintragung" [boardFilingSource]
    (·.observed time "Anmeldung beim Amtsgericht" [boardFilingSource])
  let defect := materialFilingDefect scope court (filed f.asOf) (f.requirements.map (fun (_, _, guard) => guard))
  let mustReject := dutyToRefuseFiling defect
    (.fact "Verfahrensreife für die Zurückweisung ist festgestellt, einschließlich etwa notwendiger Beseitigungsfrist"
      f.procedurallyReadyForRefusal [refusalSource])
  [⟨"seat-district-court-competent", [districtSource], s,
    "Das Amtsgericht im Sitzbezirk ist für die Eintragung dieses Vereins zuständig.", .all [scope, court], none⟩,
   ⟨"board-must-file-registration", [boardFilingSource], s,
    "Der Vorstand muss den Verein zur Eintragung anmelden.", scope, none⟩,
   ⟨"material-filing-defect", [refusalSource], s,
    "Mindestens ein Erfordernis nach §§ 56–59 ist nicht erfüllt. Ein materieller Zurückweisungsgrund liegt vor.", defect, none⟩,
   ⟨"court-must-refuse-with-reasons", [refusalSource], s,
    "Das Amtsgericht muss die Anmeldung wegen mindestens eines feststehenden Mangels nach §§ 56–59 mit Gründen zurückweisen.", mustReject, none⟩,
   ⟨"court-issued-reasoned-refusal", [refusalSource], s,
    "Die vom Gericht ausgesprochene Zurückweisung mit Angabe der Gründe liegt vor.", .all [mustReject,
      f.courtRefusal.guard "Zurückweisung dieser Anmeldung" [refusalSource] fun order => .all [
        order.observed f.asOf "Gerichtliche Zurückweisung" [refusalSource], filed order.atTime],
      .fact "Das Amtsgericht hat Gründe für die Zurückweisung angegeben" f.reasonsStated [refusalSource]],
    f.courtRefusal.selected.map (·.atTime)⟩] ++
  f.requirements.map fun (id, source, condition) =>
    ⟨id, [source], s, "Der bezeichnete Befund zur Eintragungsvoraussetzung ist gestützt.",
      .all [scope, condition], none⟩

inductive RegistrationRecord where
  | machine (entry : MachineEntry)
  | paper (entry : Record Occurrence)
  | unknown
  deriving Repr

def RegistrationRecord.entryRef : RegistrationRecord → Option (String × Tick)
  | .machine entry => entry.effectiveAt.map (entry.entry, ·)
  | .paper entry => entry.selected.map (fun recorded => (recorded.name, recorded.atTime))
  | .unknown => none

inductive EntryField where
  | name | seat | charterCreationDay | boardMembers | representationPowers
  deriving Repr, BEq

def EntryField.source : EntryField → String
  | .name => entryNameSource
  | .seat => entrySeatSource
  | .charterCreationDay => entryDateSource
  | .boardMembers => entryBoardSource
  | .representationPowers => entryPowersSource

def EntryField.label : EntryField → String
  | .name => "Vereinsname"
  | .seat => "Sitz des Vereins"
  | .charterCreationDay => "Tag der Satzungserrichtung"
  | .boardMembers => "Mitglieder des Vorstands"
  | .representationPowers => "Vertretungsmacht"

def EntryField.proof (field : EntryField) (label : String) (evidence : Evidence) : Guard :=
  .fact label evidence [field.source]

structure RegistrationInformation where
  association : String
  asOf : Tick
  name : String
  record : RegistrationRecord
  sameAssociationAndEntry : Evidence := .unknown
  correctNameRecorded : Evidence := .unknown
  correctSeatRecorded : Evidence := .unknown
  correctCharterCreationDayRecorded : Evidence := .unknown
  boardMembersRecorded : Evidence := .unknown
  representationPowersRecorded : Evidence := .unknown
  deriving Repr

def registrationRules (f : RegistrationInformation) : List (Branch String) :=
  let s := f.association
  let setup := Guard.all [.check "Verein und Vereinsname identifiziert" (!s.isEmpty && !f.name.isEmpty),
    .fact "Die konkrete Eintragung betrifft genau diesen Verein" f.sameAssociationAndEntry [entryNameSource]]
  let registered := match f.record with
    | .machine entry => Guard.all [entry.ready f.asOf,
        .check "Elektronischer Eintrag betrifft denselben Verein" (entry.association == s)]
    | .paper entry => entry.guard "Rechtlich wirksame Papierregistereintragung" [suffixSource]
        (·.observed f.asOf "Wirksame Eintragung" [suffixSource])
    | .unknown => Guard.fact "Wirksame Eintragung festgestellt" .unknown [suffixSource]
  let time := match f.record with
    | .machine entry => entry.effectiveAt
    | .paper entry => entry.selected.map (·.atTime)
    | .unknown => none
  let contents := Guard.all [setup, match f.record with
    | .machine entry => .all [.check "Elektronischer Eintrag betrifft denselben Verein" (entry.association == s),
        .fact "Aufnahme betrifft die konkrete Eintragung im rechtlich bestimmten Registerdatenspeicher"
          entry.sameEntryInDesignatedStore [storageEffectSource], entry.register.operative f.asOf,
        entry.stored.guard "Eintragung im Datenspeicher" [storageEffectSource]
          (·.observed f.asOf "Aufnahme des Eintrags" [storageEffectSource])]
    | .paper entry => entry.guard "Eintragung im Papierregister" [entryNameSource]
        (·.observed f.asOf "Aufnahme des Eintrags" [entryNameSource])
    | .unknown => .fact "Vorliegen der bezeichneten Eintragung festgestellt" .unknown [entryNameSource]]
  [⟨"entry-specifies-name", [EntryField.name.source], s,
    "Eintragung nennt den richtigen Namen des Vereins.", .all [contents,
      EntryField.name.proof "Richtiger Name eingetragen" f.correctNameRecorded], none⟩,
   ⟨"entry-specifies-seat", [EntryField.seat.source], s,
    "Eintragung nennt den richtigen Sitz des Vereins.", .all [contents,
      EntryField.seat.proof "Richtiger Sitz eingetragen" f.correctSeatRecorded], none⟩,
   ⟨"entry-specifies-charter-day", [EntryField.charterCreationDay.source], s,
    "Eintragung nennt den Tag der Errichtung der Satzung.", .all [contents,
      EntryField.charterCreationDay.proof "Richtiger Tag der Satzungserrichtung eingetragen" f.correctCharterCreationDayRecorded], none⟩,
   ⟨"entry-specifies-board-members", [EntryField.boardMembers.source], s,
    "Eintragung nennt die Mitglieder des Vorstands.", .all [contents,
      EntryField.boardMembers.proof "Mitglieder des Vorstands vollständig verzeichnet" f.boardMembersRecorded], none⟩,
   ⟨"entry-specifies-representation-powers", [EntryField.representationPowers.source], s,
    "Eintragung nennt die Vertretungsmacht der Vorstandsmitglieder.", .all [contents,
      EntryField.representationPowers.proof "Vertretungsmacht beim jeweiligen Mitglied richtig verzeichnet" f.representationPowersRecorded], none⟩,
   ⟨"name-acquires-registered-suffix", [suffixSource], s,
    s!"Der Name erhält den Zusatz ‚eingetragener Verein‘: {f.name} eingetragener Verein.",
    .all [setup, registered], time⟩]

private def actual (event : String) (time : Tick) : Occurrence := ⟨event, time, .yes⟩

private def only (event : α) : Record α := ⟨some event, .yes⟩

private def noneRecorded : Record α := ⟨none, .yes⟩

private def safeguards : StoreSafeguards := {
  properProcessing := .yes, preventionOfLoss := .yes, copiesUpdatedDaily := .yes,
  originalsAndCopiesKeptSafely := .yes, entriesRecordedPromptly := .yes,
  entriesDurablyReadableUnchanged := .yes, gdpr24 := .yes, gdpr25 := .yes, gdpr32 := .yes }

private def registry : MachineRegisterScope := {
  registry := "Vereinsregister G", state := some .berlin, asOf := 40, safeguards,
  ordinance := only (actual "Rechtsverordnung zur maschinellen Führung" 10),
  issuer := .stateGovernment, appliesToThisRegister := .yes }

private def delegated : MachineRegisterScope := { registry with
  issuer := .stateJusticeAdministration,
  delegation := only (actual "Delegierende Rechtsverordnung" 8) }

private def page : PageTransition := {
  register := registry, page := "Seite A",
  imported := only (actual "Import der bisherigen Einträge" 16),
  released := only (actual "Freigabe der Registerseite" 19),
  samePageDataAndStore := .yes, closureNoteMade := .no }

private def entry : MachineEntry := {
  register := registry, association := "Verein V", entry := "Registereintrag E",
  stored := only (actual "Aufnahme des Eintrags" 22),
  reproducible := only (actual "Dauerhaft unveränderte Wiedergabe steht fest" 24),
  sameEntryInDesignatedStore := .yes, conditionsChecked := .no, effectiveDaySpecified := .no }

private def standard : FilingRequirement := ⟨.yes, .no⟩

private def filing : RegistrationFiling := {
  association := "Verein V", asOf := 40, nonEconomicAssociation := .yes, seeksFirstRegistration := .yes,
  courtForSeatDistrict := .yes, members := some 7, membershipCountDeparture := .no,
  hasCharterPurpose := .yes, hasCharterName := .yes, hasCharterSeat := .yes, statesRegistrationIntent := .yes,
  nameDistinctLocally := standard, membershipEntryAndExit := standard, ruleOnContributions := standard,
  ruleOnBoardFormation := standard, meetingCallConditions := standard, meetingCallForm := standard,
  meetingMinutes := standard, application := only (actual "Eintragungsanmeldung" 20), filedByBoard := .yes,
  charterCopies := .yes, appointmentCopies := .yes, memberSignatures := some 7,
  signatureCountDeparture := .no, charterAdoptionDay := standard, procedurallyReadyForRefusal := .yes,
  courtRefusal := noneRecorded, reasonsStated := .no }

private def refused : RegistrationFiling := { filing with
  hasCharterSeat := .no, courtRefusal := only (actual "Begründeter Zurückweisungsbeschluss" 28), reasonsStated := .yes }

private def entryInformation : RegistrationInformation := {
  association := "Verein V", name := "Fahrradfreunde", asOf := 40, record := .machine entry,
  sameAssociationAndEntry := .yes, correctNameRecorded := .yes, correctSeatRecorded := .yes,
  correctCharterCreationDayRecorded := .yes, boardMembersRecorded := .yes, representationPowersRecorded := .yes }

private def missingSafeguards : List (String × StoreSafeguards) :=
  [("proper-processing", { safeguards with properProcessing := .no }),
   ("loss-prevention", { safeguards with preventionOfLoss := .no }),
   ("safe-storage", { safeguards with originalsAndCopiesKeptSafely := .no }),
   ("prompt-entry", { safeguards with entriesRecordedPromptly := .no }),
   ("durable-reproduction", { safeguards with entriesDurablyReadableUnchanged := .no }),
   ("union-data-protection", { safeguards with gdpr32 := .no })]

private def missingFilingConditions : List (String × RegistrationFiling) :=
  [("membership-count", { filing with members := some 6 }),
   ("charter-purpose", { filing with hasCharterPurpose := .no }),
   ("charter-name", { filing with hasCharterName := .no }),
   ("charter-registration-intent", { filing with statesRegistrationIntent := .no }),
   ("membership-entry-and-exit", { filing with membershipEntryAndExit := ⟨.no, .no⟩ }),
   ("membership-contributions", { filing with ruleOnContributions := ⟨.no, .no⟩ }),
   ("board-formation", { filing with ruleOnBoardFormation := ⟨.no, .no⟩ }),
   ("meeting-call-conditions", { filing with meetingCallConditions := ⟨.no, .no⟩ }),
   ("meeting-call-form", { filing with meetingCallForm := ⟨.no, .no⟩ }),
   ("meeting-minutes", { filing with meetingMinutes := ⟨.no, .no⟩ }),
   ("board-filed-application", { filing with filedByBoard := .no }),
   ("charter-copy-attached", { filing with charterCopies := .no }),
   ("director-appointment-copies", { filing with appointmentCopies := .no }),
   ("charter-adoption-day", { filing with charterAdoptionDay := ⟨.no, .no⟩ })]

private def result (findings : List (Branch String)) (id : String) : Option Evidence :=
  (findings.find? fun b => b.id == id).map fun branch =>
    if branch.supported then .yes else if branch.guard.established false then .no else .unknown

private def timeOf (findings : List (Branch String)) (id : String) : Option Tick :=
  (findings.find? fun b => b.id == id && b.supported).bind (·.eventAt)

theorem safeguardsAndDelegationAreSeparateRequirements :
    result (ordinanceRules registry) "machine-register-operation-authorized" = some .yes ∧
    result (ordinanceRules delegated) "machine-register-operation-authorized" = some .yes ∧
    result (ordinanceRules { delegated with delegation := only (actual "Spätere Delegation" 11) })
      "machine-register-operation-authorized" = some .no ∧
    result (ordinanceRules { registry with safeguards := { safeguards with copiesUpdatedDaily := .no } })
      "machine-register-operation-authorized" = some .no ∧
    result (ordinanceRules { registry with safeguards := { safeguards with gdpr25 := .unknown } })
      "machine-register-operation-authorized" = some .unknown := by decide

theorem individualSafeguardFailuresBlockTheSpecifiedOperation :
    (missingSafeguards.all fun (id, evidence) =>
      let findings := ordinanceRules { registry with safeguards := evidence }
      result findings id == some .no && result findings "machine-register-operation-authorized" == some .no) = true := by decide

theorem pageSwitchesOnMatchingReleaseAndImport :
    timeOf (pageRules page) "machine-page-replaces-previous-page" = some 19 ∧
    result (pageRules page) "old-page-needs-closing-note" = some .yes ∧
    result (pageRules page) "old-page-closing-note-present" = some .no ∧
    result (pageRules { page with samePageDataAndStore := .no, closureNoteMade := .yes })
      "machine-page-replaces-previous-page" = some .no ∧
    result (pageRules { page with imported := only (actual "Import nach Freigabe" 20) })
      "machine-page-replaces-previous-page" = some .no := by decide

theorem entryEffectDoesNotDependOnConfirmationOrDayLabel :
    timeOf (machineEntryRules entry) "machine-entry-effective" = some 24 ∧
    result (machineEntryRules entry) "machine-entry-conditions-checked" = some .no ∧
    result (machineEntryRules entry) "machine-entry-shows-effective-day" = some .no ∧
    result (machineEntryRules { entry with reproducible := {} }) "machine-entry-conditions-must-be-checked" = some .yes ∧
    result (machineEntryRules { entry with reproducible := {} }) "machine-entry-effective" = some .unknown ∧
    result (machineEntryRules { entry with register := { registry with asOf := 23 } })
      "machine-entry-effective" = some .no := by decide

theorem membersSignaturesAndClearNameAreIndependent :
    result (filingRules filing) "membership-count" = some .yes ∧
    result (filingRules { filing with memberSignatures := some 6 }) "membership-count" = some .yes ∧
    result (filingRules { filing with memberSignatures := some 6 }) "charter-signatures" = some .no ∧
    result (filingRules { filing with members := some 6, membershipCountDeparture := .unknown })
      "material-filing-defect" = some .unknown ∧
    result (filingRules { filing with nameDistinctLocally := ⟨.no, .no⟩ }) "material-filing-defect" = some .yes ∧
    result (filingRules { filing with meetingMinutes := ⟨.no, .yes⟩ }) "material-filing-defect" = some .no := by decide

theorem refusalNeedsCourtApplicationDefectAndProceduralReadiness :
    result (filingRules refused) "court-issued-reasoned-refusal" = some .yes ∧
    result (filingRules { refused with courtRefusal := only (actual "Verfrühte Zurückweisung" 19) })
      "court-issued-reasoned-refusal" = some .no ∧
    result (filingRules { refused with procedurallyReadyForRefusal := .no, charterCopies := .unknown })
      "material-filing-defect" = some .yes ∧
    result (filingRules { refused with procedurallyReadyForRefusal := .no }) "court-must-refuse-with-reasons" = some .no ∧
    result (filingRules { refused with courtForSeatDistrict := .no }) "material-filing-defect" = some .no ∧
    result (filingRules { filing with charterCopies := .unknown }) "material-filing-defect" = some .unknown := by decide

theorem eachEnumeratedFilingOmissionSupportsAMaterialDefect :
    (missingFilingConditions.all fun (id, input) =>
      let findings := filingRules input
      result findings id == some .no && result findings "material-filing-defect" == some .yes) = true := by decide

theorem registeredNameTracksEntryRatherThanDraftOrApplication :
    timeOf (registrationRules entryInformation) "name-acquires-registered-suffix" = some 24 ∧
    result (registrationRules { entryInformation with asOf := 23 }) "name-acquires-registered-suffix" = some .no ∧
    result (registrationRules { entryInformation with asOf := 23 }) "entry-specifies-charter-day" = some .yes ∧
    result (registrationRules { entryInformation with representationPowersRecorded := .no })
      "entry-specifies-board-members" = some .yes ∧
    result (registrationRules { entryInformation with representationPowersRecorded := .no })
      "entry-specifies-representation-powers" = some .no ∧
    result (registrationRules { entryInformation with record := .machine { entry with sameEntryInDesignatedStore := .no } })
      "entry-specifies-name" = some .no ∧
    result (registrationRules { entryInformation with record := .machine { entry with association := "Anderer Verein" } })
      "name-acquires-registered-suffix" = some .no := by decide

private def demo (id description : String) (findings : List (Branch String)) (asOf : Tick := 40) : PackageCase :=
  { id := s!"ar-{id}", description, findings, asOf := some asOf }

def package : Package := {
  id := "association-registration", title := "Vereinsregister, maschinelle Eintragung und Anmeldung",
  cases := [
    demo "ordinance" "Eine wirksame Landesverordnung erfasst das bezeichnete Vereinsregister. Alle Garantien sind belegt."
      (ordinanceRules registry),
    demo "delegation" "Die Landesjustizverwaltung handelt aufgrund einer früher wirksamen Delegationsverordnung."
      (ordinanceRules delegated),
    demo "delegation-late" "Die Delegation liegt zeitlich nach der Regelung durch die Landesjustizverwaltung."
      (ordinanceRules { delegated with delegation := only (actual "Spätere Delegation" 11) }),
    demo "backup-missing" "Die vorgeschriebenen Kopien werden ausdrücklich nicht tagesaktuell gehalten."
      (ordinanceRules { registry with safeguards := { safeguards with copiesUpdatedDaily := .no } }),
    demo "privacy-open" "Der Nachweis zum Datenschutz durch Technikgestaltung und durch datenschutzfreundliche Voreinstellungen ist offen."
      (ordinanceRules { registry with safeguards := { safeguards with gdpr25 := .unknown } }),
    demo "page" "Die importierten Einträge der Seite A sind als Vereinsregister freigegeben. Der Schließungsvermerk fehlt."
      (pageRules page),
    demo "page-wrong" "Import und Freigabe betreffen nicht dieselbe Seite. Ein Schließungsvermerk liegt vor."
      (pageRules { page with samePageDataAndStore := .no, closureNoteMade := .yes }),
    demo "page-timing" "Die bezeichnete Freigabe liegt vor Aufnahme der zugehörigen Einträge."
      (pageRules { page with imported := only (actual "Import nach Freigabe" 20) }),
    demo "entry" "Der richtige Eintrag ist aufgenommen und dauerhaft reproduzierbar. Prüfung und Wirksamkeitstag sind noch nicht vermerkt."
      (machineEntryRules entry),
    demo "entry-confirmed" "Der Wirksamkeitstag ist zutreffend vermerkt und die Bedingungen wurden geeignet überprüft."
      (machineEntryRules { entry with conditionsChecked := .yes, effectiveDaySpecified := .yes }),
    demo "entry-readable-open" "Der Eintrag liegt im bestimmten Speicher. Die unveränderte dauerhafte Wiedergabe ist offen."
      (machineEntryRules { entry with reproducible := {} }),
    demo "entry-before-effect" "Die Aufnahme liegt vor, die festgestellte Wiedergabefähigkeit erst nach der Bewertung."
      (machineEntryRules { entry with register := { registry with asOf := 23 } }) 23,
    demo "filing" "Sieben Mitglieder und sieben Unterschriften, vollständige Satzung, zuständiges Amtsgericht und beide Anlagen."
      (filingRules filing),
    demo "filing-six-members" "Sechs Mitglieder im Prüfzeitpunkt und ein offener Befund zu einer zulässigen Abweichung."
      (filingRules { filing with members := some 6, membershipCountDeparture := .unknown }),
    demo "filing-signatures-missing" "Sieben Mitglieder sind vorhanden, aber nur sechs haben unterschrieben."
      (filingRules { filing with memberSignatures := some 6 }),
    demo "filing-name-conflict" "Der Name unterscheidet sich nach der Fallakte nicht deutlich vom Namen eines örtlich maßgeblichen eingetragenen Vereins."
      (filingRules { filing with nameDistinctLocally := ⟨.no, .no⟩ }),
    demo "filing-minutes-departure" "Die Fallakte belegt eine zulässige Abweichung zum Soll-Erfordernis der Satzungsangabe über die Beurkundung von Beschlüssen."
      (filingRules { filing with meetingMinutes := ⟨.no, .yes⟩ }),
    demo "filing-court-elsewhere" "Der bezeichnete Antrag betrifft einen anderen Sitzbezirk."
      (filingRules { refused with courtForSeatDistrict := .no }),
    demo "filing-refused" "Die Satzung nennt den Vereinssitz nicht. Nach Verfahrensreife weist das Gericht die zugehörige Anmeldung mit Gründen zurück."
      (filingRules refused),
    demo "filing-refusal-too-early" "Die als Zurückweisung bezeichnete Entscheidung wurde vor der Anmeldung erlassen."
      (filingRules { refused with courtRefusal := only (actual "Verfrühte Zurückweisung" 19) }),
    demo "filing-cure" "Ein materieller Mangel liegt vor. Die notwendige Beseitigungsfrist ist noch nicht abgelaufen."
      (filingRules { refused with procedurallyReadyForRefusal := .no, courtRefusal := noneRecorded }),
    demo "filing-copy-open" "Die Satzungsabschrift ist im Registerverfahren bislang nicht geklärt."
      (filingRules { filing with charterCopies := .unknown }),
    demo "entry-information" "Alle vorgesehenen Angaben sind im aufgenommenen Eintrag. Der Namenszusatz gilt ab dessen Wirksamwerden."
      (registrationRules entryInformation),
    demo "entry-powers-missing" "Die Vorstandsmitglieder stehen im Eintrag. Die Angabe ihrer Vertretungsmacht fehlt."
      (registrationRules { entryInformation with representationPowersRecorded := .no }),
    demo "entry-in-foreign-store" "Die Daten liegen außerhalb des rechtlich bestimmten Registerdatenspeichers."
      (registrationRules { entryInformation with record := .machine { entry with sameEntryInDesignatedStore := .no } }),
    demo "entry-name-before" "Die Angaben sind im vorgesehenen Speicher. Der Aufnahme fehlt noch die dauerhafte Wiedergabefähigkeit."
      (registrationRules { entryInformation with asOf := 23 }) 23] ++
  missingSafeguards.map (fun (id, evidence) =>
    demo s!"missing-{id}" "Ein bezeichneter Schutzbefund ist ausdrücklich negativ. Die übrigen Voraussetzungen sind belegt."
      (ordinanceRules { registry with safeguards := evidence })) ++
  missingFilingConditions.map (fun (id, input) =>
    demo s!"missing-{id}" "Das bezeichnete Eintragungserfordernis fehlt bei im Übrigen vollständiger Akte."
      (filingRules input)) }

end GermanLegalLean.BGB.AssociationRegistration
