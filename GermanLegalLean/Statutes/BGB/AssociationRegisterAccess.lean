import GermanLegalLean.Statutes.BGB.AssociationRegisterProcedure

namespace GermanLegalLean.BGB.AssociationRegisterAccess

open AssociationDissolution (State)
open PerformanceBreach (Occurrence Record)

abbrev publicEntriesSource := "bgb.79.1.1.public-register-inspection"
abbrev publicDocumentsSource := "bgb.79.1.1.public-filed-documents-inspection"
abbrev copySource := "bgb.79.1.2.copy-of-entry"
abbrev certificationSource := "bgb.79.1.2.certify-copy-on-request"
abbrev printSource := "bgb.79.1.3.machine-register-print"
abbrev officialPrintSource := "bgb.79.1.3.machine-register-official-print"
abbrev automatedSource := "bgb.79.2.1.automated-retrieval-conditions"
abbrev accessBoundarySource := "bgb.79.2.1.1.retrieval-limited-to-inspection"
abbrev loggingSource := "bgb.79.2.1.2.retrieval-logging-control"
abbrev crossStateSource := "bgb.79.2.2.cross-state-system"
abbrev warningSource := "bgb.79.3.1.information-purpose-warning"
abbrev reviewSource := "bgb.79.3.2.check-for-overreach-or-misuse"
abbrev excludeSource := "bgb.79.4.1.exclude-for-danger-overreach-misuse"
abbrev excludeThreatSource := "bgb.79.4.1.exclude-for-threatened-overreach-misuse"
abbrev justiceSource := "bgb.79.5.1.state-justice-administration"
abbrev courtTerritorySource := "bgb.79.5.2.court-territory-competence"
abbrev delegationOrderSource := "bgb.79.5.3.different-competence-by-ordinance"
abbrev delegateSource := "bgb.79.5.4.delegation-of-ordinance-power"
abbrev transferSource := "bgb.79.5.5.transfer-by-state-agreement"
abbrev accessRightSource := "bgb.79a.1.1.exercise-of-data-access"
abbrev disclosureInfoSource := "bgb.79a.1.2.disclosure-information-not-owed"
abbrev correctionSource := "bgb.79a.2.1.correction-through-register-procedure"
abbrev correctionAssessmentSource := "bgb.79a.2.1.concrete-correction-assessment"
abbrev fileOnlyAssessmentSource := "bgb.79a.2.1.file-only-correction-assessment"
abbrev objectionSource := "bgb.79a.3.1.objection-right-excluded"

inductive Material where
  | register | documentFiledWithCourt | other | unresolved
  deriving Repr

structure Inspection where
  registry : String
  material : Material
  subject : String
  ifFiledKnown : Evidence := .unknown
  machineRegister : Evidence := .unknown
  copyRequested : Evidence := .unknown
  officialCopyRequested : Evidence := .unknown
  deriving Repr

def inspectionRules (f : Inspection) : List (Branch String) :=
  let scope := Guard.check "Register und bezeichnete Unterlage identifiziert"
    (!f.registry.isEmpty && !f.subject.isEmpty)
  let entries := Guard.all [scope, match f.material with
    | .register => .top
    | .unresolved => .fact "Bezeichnetes Material gehört zum Vereinsregister" .unknown [publicEntriesSource]
    | _ => .bottom]
  let documents := Guard.all [scope, match f.material with
    | .documentFiledWithCourt => .fact "Verein hat das konkrete Dokument beim Amtsgericht eingereicht"
        f.ifFiledKnown [publicDocumentsSource]
    | .unresolved => .fact "Bezeichnetes Dokument und seine Einreichung geklärt" .unknown [publicDocumentsSource]
    | _ => .bottom]
  let medium := Guard.fact "Vereinsregister wird maschinell geführt" f.machineRegister [printSource, officialPrintSource]
  let request := Guard.fact "Abschrift oder Ausdruck der bezeichneten Eintragung verlangt" f.copyRequested [copySource]
  let official := Guard.fact "Beglaubigte Abschrift oder amtlicher Ausdruck verlangt" f.officialCopyRequested [certificationSource]
  let s := f.subject
  [⟨"public-may-inspect-register", [publicEntriesSource], s, "Jeder darf das Vereinsregister einsehen.", entries, none⟩,
   ⟨"public-may-inspect-filed-document", [publicDocumentsSource], s,
    "Jeder darf das vom Verein beim Amtsgericht eingereichte Dokument einsehen.", documents, none⟩,
   ⟨"entry-transcript-can-be-requested", [copySource, printSource], s,
    "Eine Wiedergabe der Registereintragung kann in der nach der Registerform vorgesehenen Ausgabeform verlangt werden.",
    entries, none⟩,
   ⟨"entry-copy-may-be-requested", [copySource], s, "Eine Abschrift der Eintragung kann verlangt werden.",
    .all [entries, .deny medium], none⟩,
   ⟨"paper-copy-to-be-certified-on-request", [certificationSource], s,
    "Die Abschrift der Eintragung ist auf Verlangen zu beglaubigen.", .all [entries, .deny medium, official], none⟩,
   ⟨"print-replaces-paper-copy", [printSource, copySource], s,
    "Für die verlangte Abschrift aus dem maschinell geführten Register tritt ein Ausdruck an deren Stelle.",
    .all [entries, medium, request], none⟩,
   ⟨"official-print-replaces-certified-paper-copy", [officialPrintSource, certificationSource], s,
    "Für die verlangte beglaubigte Abschrift aus dem maschinell geführten Register tritt ein amtlicher Ausdruck an deren Stelle.",
    .all [entries, medium, official], none⟩]

structure AutomatedRetrieval where
  registry : String
  user : String
  asOf : Tick
  machineRegister : Evidence := .unknown
  withinPublicInspection : Evidence := .unknown
  loggingPermitsControl : Evidence := .unknown
  crossStateSystemSelected : Evidence := .unknown
  participates : Evidence := .unknown
  purposeNoticeGiven : Evidence := .unknown
  authorityIsCompetent : Evidence := .unknown
  controlPerformed : Evidence := .unknown
  endangersFunctioning : Evidence := .unknown
  exceedsInspection : Evidence := .unknown
  misusesData : Evidence := .unknown
  threatensOverreach : Evidence := .unknown
  threatensMisuse : Evidence := .unknown
  effectiveRemoval : Record Occurrence := {}
  deriving Repr

def retrievalRules (f : AutomatedRetrieval) : List (Branch String) :=
  let s := f.registry
  let automated := Guard.all [.check "Vereinsregister identifiziert" (!s.isEmpty),
    .fact "Maschinell geführtes Vereinsregister" f.machineRegister [automatedSource]]
  let protectedBoundary := Guard.fact "Automatisierter Abruf ist auf den Umfang zulässiger öffentlicher Einsicht begrenzt"
    f.withinPublicInspection [accessBoundarySource]
  let logged := Guard.fact "Kontrolle der Rechtmäßigkeit ist anhand der Abrufprotokolle möglich"
    f.loggingPermitsControl [loggingSource]
  let allowed := Guard.all [automated, protectedBoundary, logged]
  let user := Guard.all [automated, .check "Abrufnutzer identifiziert" (!f.user.isEmpty),
    .fact "Nutzer nimmt an diesem automatisierten Abrufverfahren teil" f.participates [warningSource]]
  let authority := Guard.all [automated, .fact "Die handelnde Stelle ist zuständig" f.authorityIsCompetent [reviewSource]]
  let actualReason := Guard.any [
    .fact "Der Nutzer gefährdet die Funktionsfähigkeit der Abrufeinrichtung" f.endangersFunctioning [excludeSource],
    .fact "Der Nutzer überschreitet die zulässige Einsicht" f.exceedsInspection [excludeSource],
    .fact "Der Nutzer missbraucht die erhaltenen Daten" f.misusesData [excludeSource]]
  let threat := Guard.any [
    .fact "Überschreitung der erlaubten Einsicht droht konkret" f.threatensOverreach [excludeThreatSource],
    .fact "Missbrauch der erhaltenen Daten droht konkret" f.threatensMisuse [excludeThreatSource]]
  [⟨"automated-retrieval-may-be-established", [automatedSource, accessBoundarySource, loggingSource], s,
    "Automatisierter Abruf aus dem maschinellen Register kann im bezeichneten Umfang eingerichtet werden.", allowed, none⟩,
   ⟨"states-may-select-common-system", [crossStateSource], s,
    "Die Länder können ein gemeinsames elektronisches Informations- und Kommunikationssystem bestimmen.", automated, none⟩,
   ⟨"common-system-selected", [crossStateSource], s,
    "Das länderübergreifende System wurde für das belegte Verfahren bestimmt.", .all [allowed,
      .fact "Länder haben das konkrete gemeinsame System bestimmt" f.crossStateSystemSelected [crossStateSource]], none⟩,
   ⟨"user-must-be-notified-of-information-purpose", [warningSource], f.user,
    "Der Nutzer ist auf die Verwendung der übermittelten Daten ausschließlich zu Informationszwecken hinzuweisen.", user, none⟩,
   ⟨"user-purpose-notice-given", [warningSource], f.user,
    "Der Hinweis auf den zulässigen Informationszweck ist erteilt.", .all [user,
      .fact "Hinweis auf den zulässigen Verwendungszweck erteilt" f.purposeNoticeGiven [warningSource]], none⟩,
   ⟨"authority-must-check-for-abusive-retrieval", [reviewSource], s,
    "Die zuständige Stelle muss nach Anhaltspunkten für überschießende Einsicht oder Missbrauch suchen.", authority, none⟩,
   ⟨"authority-performed-review", [reviewSource], s,
    "Eine einschlägige Kontrolle der Abrufe ist festgestellt.", .all [authority,
      .fact "Die Stelle hat die vorgeschriebene Kontrolle durchgeführt" f.controlPerformed [reviewSource]], none⟩,
   ⟨"user-may-be-excluded-for-actual-reason", [excludeSource], f.user,
    "Wegen der bezeichneten Gefährdung, Überschreitung oder missbräuchlichen Nutzung kann der Nutzer ausgeschlossen werden.",
    .all [authority, user, actualReason], none⟩,
   ⟨"user-may-be-excluded-for-threatened-misuse", [excludeThreatSource], f.user,
    "Wegen drohender Überschreitung oder drohenden Missbrauchs kann die zuständige Stelle den Nutzer ausschließen.",
    .all [authority, user, threat], none⟩,
   ⟨"user-exclusion-was-ordered", [excludeSource, excludeThreatSource], f.user,
    "Für die bezeichnete Person ist eine wirksam ergangene Ausschlussverfügung belegt.",
    .all [.check "Nutzer und betroffenes Vereinsregister identifiziert" (!f.user.isEmpty && !s.isEmpty),
      f.effectiveRemoval.guard "Wirksamer Ausschluss dieses Nutzers" [excludeSource]
        (·.observed f.asOf "Ausschluss vom automatisierten Abruf" [excludeSource])],
    f.effectiveRemoval.selected.map (·.atTime)⟩]

structure AuthorityAssignment where
  state : State
  authority : String
  instrument : Occurrence
  appliesToCourtAndActivity : Evidence := .unknown
  deriving Repr

inductive CompetenceBasis where
  | statutoryDefault
  | stateOrdinance (assignment : AuthorityAssignment) (byDelegate : Bool)
  | agreementOfStates (assignment : AuthorityAssignment)
  | unresolved
  deriving Repr

structure RetrievalCompetence where
  court : String
  courtState : Option State := none
  asOf : Tick
  basis : CompetenceBasis
  delegation : Record Occurrence := {}
  deriving Repr

def RetrievalCompetence.applies (assignment : AuthorityAssignment) (asOf : Tick) (source : String) : Guard := .all [
  .check "Andere Stelle eindeutig bestimmt" (!assignment.authority.isEmpty),
  assignment.instrument.observed asOf "Wirksame Regelung zum Zuständigkeitswechsel" [source],
  .fact "Die Regelung erfasst gerade das Amtsgericht und die bezeichnete Aufgabe" assignment.appliesToCourtAndActivity [source]]

def authorityRules (f : RetrievalCompetence) : List (Branch String) :=
  let scope := Guard.all [.check "Amtsgericht identifiziert" (!f.court.isEmpty), match f.courtState with
    | some state => .fact s!"Amtsgericht liegt im Zuständigkeitsbereich von {state.label}" .yes [courtTerritorySource]
    | none => .fact "Räumlicher Zuständigkeitsbereich des Amtsgerichts ist festgestellt" .unknown [courtTerritorySource]]
  let assigned := match f.basis with
    | .stateOrdinance assignment delegated => Guard.all [
        RetrievalCompetence.applies assignment f.asOf delegationOrderSource,
        match f.courtState with
        | some home => .check "Die Verordnung betrifft eine Stelle im eigenen Land" (assignment.state == home)
        | none => .fact "Land des zuständigen Amtsgerichts festgestellt" .unknown [delegationOrderSource],
        if delegated then f.delegation.guard "Delegation durch wirksame Rechtsverordnung" [delegateSource]
          (·.observed assignment.instrument.atTime "Delegationsverordnung" [delegateSource]) else .top]
    | .unresolved => .fact "Wirksam abweichende Bestimmung durch Rechtsverordnung festgestellt" .unknown [delegationOrderSource]
    | _ => .bottom
  let byAgreement := match f.basis with
    | .agreementOfStates assignment => Guard.all [RetrievalCompetence.applies assignment f.asOf transferSource,
        match f.courtState with
        | some home => .check "Zuständige Stelle gehört einem anderen Land an" (assignment.state != home)
        | none => .fact "Herkunftsland des Amtsgerichts festgestellt" .unknown [transferSource]]
    | .unresolved => .fact "Wirksame Ländervereinbarung festgestellt" .unknown [transferSource]
    | _ => .bottom
  let ordinary := match f.basis with
    | .statutoryDefault => Guard.top
    | .unresolved => .fact "Anwendung der gesetzlichen Zuständigkeit auf den Fall geklärt" .unknown [justiceSource]
    | _ => .bottom
  let jurisdiction := match f.basis with
    | .stateOrdinance assignment _ | .agreementOfStates assignment => s!"{assignment.authority} ({assignment.state.label})"
    | _ => "bezeichnete Stelle"
  [⟨"state-justice-administration-has-competence", [justiceSource, courtTerritorySource], f.court,
    s!"Zuständig ist die Landesjustizverwaltung am Ort des Amtsgerichts ({(f.courtState.map State.label).getD "offen"}).",
    .all [scope, ordinary], none⟩,
   ⟨"state-government-can-delegate-ordinance-power", [delegateSource], f.court,
    "Die Landesregierung kann die Ermächtigung zur Zuständigkeitsregelung durch Rechtsverordnung auf die Landesjustizverwaltung übertragen.",
    scope, none⟩,
   ⟨"different-authority-by-ordinance", [delegationOrderSource, delegateSource], f.court,
    s!"Die Rechtsverordnung weist die Zuständigkeit im bezeichneten Umfang der Stelle {jurisdiction} zu.", .all [scope, assigned], none⟩,
   ⟨"states-may-agree-to-transfer-competence", [transferSource], f.court,
    "Die Länder können die Übertragung der Zuständigkeit auf die zuständige Stelle eines anderen Landes vereinbaren.", scope, none⟩,
   ⟨"different-authority-by-state-agreement", [transferSource], f.court,
    s!"Die Ländervereinbarung weist die Zuständigkeit im bezeichneten Umfang der Stelle {jurisdiction} zu.", .all [scope, byAgreement], none⟩]

inductive DataAccessChannel where
  | inspectionUnder79 | commonSystem | anotherChannel | unknown
  deriving Repr

inductive ObjectionScope where
  | collectiveRegisterAndFiles | bothPlacesRequired | unresolved
  deriving Repr

structure RegisterProcedureAct where
  association : String
  entry : String
  recordedAt : Tick
  event : Occurrence
  legallyQualified : Evidence := .unknown
  deriving Repr

def RegisterProcedureAct.sameEntry (f : RegisterProcedureAct) (association entry : String)
    (recordedAt : Tick) : Bool :=
  f.association == association && f.entry == entry && f.recordedAt == recordedAt

def RegisterProcedureAct.belongs (f : RegisterProcedureAct) (association entry : String)
    (recordedAt asOf : Tick) (label : String) : Guard :=
  if f.sameEntry association entry recordedAt then
    .all [f.event.observed asOf label [correctionAssessmentSource],
      .check "Verfahrenshandlung folgt dem Eintrag oder dem bezeichneten Entwurf" (recordedAt ≤ f.event.atTime),
      .fact label f.legallyQualified [correctionAssessmentSource]]
  else .fact "Verfahrensbeleg gehört zu einem anderen Eintrag" .unknown [correctionAssessmentSource]

structure DeletionNotice where
  notice : RegisterProcedureAct
  lastObjection : Option Tick := none
  deadlineAppropriate : Evidence := .unknown
  deriving Repr

inductive DeletionInitiator where
  | courtExOfficio | qualifiedProfessionalBody | other | unknown
  deriving Repr

inductive DeletionObjection where
  | absentThrough (time : Tick) (recordComplete : Evidence)
  | finalRejection (order : RegisterProcedureAct)
  | pending | unknown
  deriving Repr

structure DeletionDocket where
  essentialRequirementLacking : Evidence := .unknown
  initiator : DeletionInitiator := .unknown
  notice : Option DeletionNotice := none
  objection : DeletionObjection := .unknown
  deletionEntry : Option RegisterProcedureAct := none
  deriving Repr

inductive ClericalCorrectionMode where
  | annotation | newRegisterEntry | other | unknown
  deriving Repr

inductive RegisterCorrectionTrack where
  | draftTypo (unsigned : Evidence) (typo : Evidence) (meaningUnchanged : Evidence)
      (legibleCorrection : Option RegisterProcedureAct)
  | obviousClericalError (error : Evidence) (order : Option RegisterProcedureAct)
      (actualCorrection : Option RegisterProcedureAct) (mode : ClericalCorrectionMode)
      (notice : Option RegisterProcedureAct)
  | accidentalUnderline (provedAccidental : Evidence) (correction : Option RegisterProcedureAct)
  | impermissibleEntry (facts : DeletionDocket)
  | unknown
  deriving Repr

structure RegisterCorrectionCase where
  association : String
  entry : String
  recordedAt : Tick
  person : String
  datum : String
  track : RegisterCorrectionTrack
  deriving Repr

private def correctionFact (label : String) (value : Evidence) : Guard :=
  .fact label value [correctionAssessmentSource]

def RegisterCorrectionCase.actions (f : RegisterCorrectionCase) (asOf : Tick) : List (Branch String) :=
  let isRelated (recorded : RegisterProcedureAct) := recorded.sameEntry f.association f.entry f.recordedAt
  let action (recorded : Option RegisterProcedureAct) (label : String) := match recorded with
    | some a => a.belongs f.association f.entry f.recordedAt asOf label
    | none => correctionFact label .unknown
  let occurred (recorded : Option RegisterProcedureAct) :=
    (recorded.filter (fun record => isRelated record && record.event.established == .yes)).map (·.event.atTime)
  let sequence (earlier later : Option RegisterProcedureAct) (label : String) :=
    match occurred earlier, occurred later with
    | some a, some b => .check label (a ≤ b)
    | _, _ => correctionFact label .unknown
  let finding (id text : String) (guard : Guard) (atTime : Option Tick := none) : Branch String :=
    ⟨id, [correctionAssessmentSource], f.entry, text, guard, atTime⟩
  let assessed (guard : Guard) := finding "register-correction-requirements-met"
    "Der bezeichnete Registerweg ist unter den geprüften Voraussetzungen eröffnet." guard
  match f.track with
  | .draftTypo unsigned typo unchanged correction =>
    let mayCorrect := Guard.all [correctionFact "Eintragung ist noch nicht unterschrieben" unsigned,
      correctionFact "Bei dieser Eintragung liegt ein Schreibfehler vor" typo,
      correctionFact "Berichtigung verändert den Sinn des Eintrags nicht" unchanged]
    [assessed mayCorrect, finding "unsigned-typo-corrected-in-register"
      "Der Schreibfehler wird vor Unterschrift unter Erhaltung der Lesbarkeit berichtigt."
      (.all [mayCorrect, action correction "Bezeichnete Streichung oder Einfügung lässt den alten Text lesbar"]) (occurred correction)]
  | .obviousClericalError error order correction mode notice =>
    let mustCorrect := correctionFact "Sonstiges Schreibversehen oder ähnliche offenbare Unrichtigkeit ist nachgewiesen" error
    let permittedForm := correctionFact "Die gewählte Art enthält den gebotenen Vermerk oder einen neuen Eintrag"
      (if (occurred correction).isNone then .unknown else match mode with
      | .annotation | .newRegisterEntry => .yes | .other => .no | .unknown => .unknown)
    let performed := Guard.all [mustCorrect, action order "Für diese Eintragung zuständige Person hat die Berichtigung angeordnet",
      action correction "Berichtigung ist ausgeführt", permittedForm,
      sequence order correction "Ausführung folgt auf die zugeordnete Anordnung"]
    [finding "obvious-register-error-must-be-corrected" "Die offenbare Unrichtigkeit ist nach § 12 Abs. 2 VRV zu berichtigen."
      mustCorrect,
     assessed (.all [performed, action notice "Berichtigung wurde den Beteiligten ordnungsgemäß bekanntgegeben",
       sequence correction notice "Bekanntgabe folgt auf die Berichtigung"]),
     finding "obvious-register-error-corrected" "Die zuständige Person hat die Berichtigung in der bezeichneten Form veranlasst."
       performed (occurred correction)]
  | .accidentalUnderline accidental correction =>
    let requirement := correctionFact "Unterstreichung ist nachweislich versehentlich erfolgt" accidental
    [assessed requirement, finding "accidental-underline-removed"
      "Die versehentliche rote Unterstreichung wurde durch die gesetzlich bezeichnete Durchkreuzung beseitigt."
      (.all [requirement, action correction "Die bezeichnete Unterstreichung wurde nach § 12 Abs. 4 VRV durchkreuzt"])
      (occurred correction)]
  | .impermissibleEntry facts =>
    let start := correctionFact "Registergericht handelt von Amts wegen oder aufgrund Antrags des berufsständischen Organs" (match facts.initiator with
      | .courtExOfficio | .qualifiedProfessionalBody => .yes | .other => .no | .unknown => .unknown)
    let defect := correctionFact "Eintragung ist mangels einer wesentlichen Voraussetzung unzulässig" facts.essentialRequirementLacking
    let relatedNotice := facts.notice.filter (fun notified => (occurred (some notified.notice)).isSome)
    let notice := match relatedNotice with
      | some notified => .all [action (some notified.notice) "Beteiligte sind über die beabsichtigte Löschung ordnungsgemäß benachrichtigt",
          correctionFact "Gerichtliche Frist für einen Widerspruch ist angemessen" notified.deadlineAppropriate,
          match notified.lastObjection with
          | some last => .check "Die rechtlich bestimmte Widerspruchsfrist ist abgelaufen" (notified.notice.event.atTime ≤ last && last < asOf)
          | none => correctionFact "Die letzte rechtmäßig bestimmte Zeit der Widerspruchsfrist ist festgestellt" .unknown]
      | none => correctionFact "Benachrichtigung oder einschlägige Bekanntmachung mit Fristsetzung ist belegt" .unknown
    let last := relatedNotice.bind (·.lastObjection)
    let objection := match facts.objection with
      | .absentThrough time complete => .all [correctionFact "Ausreichende Akte belegt ausgebliebenen Widerspruch"
          (if complete == .no then .unknown else complete),
          match last with
          | some endOfPeriod => if endOfPeriod ≤ time && time ≤ asOf then .top
              else correctionFact "Überblick bis zum maßgeblichen Ablauf der Widerspruchsfrist fehlt" .unknown
          | none => correctionFact "Ende der Widerspruchsfrist bekannt" .unknown]
      | .finalRejection order => .all [action (some order) "Zurückweisung des Widerspruchs ist rechtskräftig",
          sequence (relatedNotice.map (·.notice)) (some order) "Zurückweisung folgt auf die Benachrichtigung"]
      | .pending => .bottom
      | .unknown => correctionFact "Kein Widerspruch oder rechtskräftige Zurückweisung steht fest" .unknown
    let permitted := Guard.all [start, defect, notice, objection]
    let earlierOrder := match facts.objection with
      | .finalRejection order => sequence (some order) facts.deletionEntry "Löschung folgt auf die Rechtskraft der Zurückweisung"
      | _ => .top
    let lawfulEntry := Guard.all [permitted, earlierOrder, action facts.deletionEntry "Löschung wurde durch den gesetzlich erforderlichen Vermerk eingetragen",
      match last, occurred facts.deletionEntry with
      | some endOfPeriod, some deletion => .check "Eintragung der Löschung folgt auf den Fristablauf" (endOfPeriod < deletion)
      | _, _ => correctionFact "Zeitliche Zuordnung von Löschung und Widerspruchsfrist steht fest" .unknown]
    [assessed permitted, finding "register-court-may-delete-impermissible-entry"
      "Das Registergericht kann mangels wesentlicher Voraussetzung nach § 395 FamFG und den geprüften Verfahrensregeln löschen."
      permitted,
     finding "register-deletion-recorded" "Die zulässige Löschung erfolgte durch Eintragung des zugehörigen Vermerks."
      lawfulEntry (occurred facts.deletionEntry)]
  | .unknown => [assessed (correctionFact "Rechtlich einschlägiger Berichtigungs- oder Löschungsweg ist festgestellt" .unknown)]

structure DataSubjectCase where
  person : String
  record : String
  association : String := ""
  asOf : Tick := 0
  exactEntry : Option (String × Tick) := none
  personalDataOfApplicant : Evidence := .unknown
  inAssociationRegister : Evidence := .unknown
  inAssociationFiles : Evidence := .unknown
  channel : DataAccessChannel
  channelMeetsRegisterProcedure : Evidence := .unknown
  asksAboutDisclosureToThirdParties : Evidence := .unknown
  seeksCorrection : Evidence := .unknown
  article16OtherwiseApplicable : Evidence := .unknown
  correctionCase : Option RegisterCorrectionCase := none
  objectionScope : ObjectionScope := .unresolved
  deriving Repr

def dataRightsRules (f : DataSubjectCase) : List (Branch String) :=
  let s := f.record
  let ownData := Guard.all [.check "Betroffene Person und Registerdatum identifiziert" (!f.person.isEmpty && !s.isEmpty),
    .fact "Das konkrete personenbezogene Datum betrifft die antragstellende Person" f.personalDataOfApplicant]
  let inRegister := Guard.fact "Im Vereinsregister gespeichert" f.inAssociationRegister
  let inFiles := Guard.fact "In den Registerakten gespeichert" f.inAssociationFiles
  let stored := Guard.any [inRegister, inFiles]
  let scope := Guard.all [ownData, stored]
  let channel := match f.channel with
    | .inspectionUnder79 | .commonSystem => .fact "Der ausgewählte Weg entspricht den maßgeblichen Registervorschriften"
        f.channelMeetsRegisterProcedure [accessRightSource]
    | .anotherChannel => .bottom
    | .unknown => .fact "Weg der Einsicht oder des Registerabrufs festgestellt" .unknown [accessRightSource]
  let correction := Guard.all [scope,
    .fact "Antrag bezieht sich auf Berichtigung des gespeicherten personenbezogenen Datums" f.seeksCorrection [correctionSource]]
  let correctionPath := Guard.all [correction,
    correctionFact "Die übrigen Voraussetzungen des Art. 16 DSGVO für das bezeichnete Datum sind erfüllt"
      f.article16OtherwiseApplicable]
  let examined := match f.correctionCase with
    | some dossier =>
      if inRegister.established && !dossier.entry.isEmpty && !f.association.isEmpty && dossier.association == f.association &&
          dossier.person == f.person && dossier.datum == s && f.exactEntry == some (dossier.entry, dossier.recordedAt) then
        let context := Guard.all [correctionPath, inRegister,
          .check "Der Eintrag liegt zum Bewertungszeitpunkt vor" (dossier.recordedAt ≤ f.asOf)]
        (dossier.actions f.asOf).map fun branch => { branch with guard := .all [context, branch.guard] }
      else [⟨"register-correction-requirements-met", [correctionAssessmentSource], s,
        "Die Verfahrensakte ist auf das konkrete personenbezogene Datum und den dazugehörigen Eintrag zu beziehen.",
        .all [correctionPath, correctionFact "Einschlägige Verfahrensakte noch ungeklärt" .unknown], none⟩]
    | none => [⟨"register-correction-requirements-met", [correctionAssessmentSource], s,
        "Der einschlägige Berichtigungs- oder Löschungsweg ist für diesen Datensatz zu ermitteln.",
        .all [correctionPath, correctionFact "Eintrag und einschlägiges Verfahren sind noch zu bestimmen" .unknown], none⟩]
  let excluded := match f.objectionScope with
    | .collectiveRegisterAndFiles => .all [stored,
        .assumed "Vergleichslesart: Register und Registerakten bezeichnen gemeinsam beide Speicherbereiche" true [objectionSource]]
    | .bothPlacesRequired => .all [inRegister, inFiles,
        .assumed "Vergleichslesart: Das Datum muss in beiden Speicherbereichen vorliegen" true [objectionSource]]
    | .unresolved => .all [stored,
      .fact "Reichweite von ‚im Vereinsregister und in den Registerakten‘ ist für die Speicherung nur an einem Ort geklärt"
        (if inRegister.established && inFiles.established then .yes else .unknown) [objectionSource]]
  [⟨"article-15-access-via-register-channel", [accessRightSource], s,
    "Das Auskunftsrecht nach Art. 15 DSGVO wird im geprüften Ausschnitt durch Einsicht oder den länderübergreifenden Registerabruf gewährt.",
    .all [scope, channel], none⟩,
   ⟨"court-has-no-separate-duty-to-report-disclosures", [disclosureInfoSource], s,
    "Eine Auskunftspflicht des Registergerichts über die Offenlegung dieses Datums an Dritte ist in § 79a Absatz 1 Satz 2 ausgeschlossen.",
    .all [scope, .fact "Auskunft über Offenlegung an Dritte verlangt" f.asksAboutDisclosureToThirdParties [disclosureInfoSource]], none⟩,
   ⟨"article-16-correction-under-register-procedure", [correctionSource], s,
    "Die Berichtigung richtet sich nach den Voraussetzungen und dem Verfahren von FamFG und Vereinsregisterverordnung.", correction, none⟩,
   ⟨"register-file-only-correction-needs-own-assessment", [fileOnlyAssessmentSource], s,
    "Der Berichtigungsweg für das ausschließlich in der Registerakte gespeicherte Datum bleibt zu bestimmen.",
    .all [correctionPath, inFiles, .deny inRegister,
      .fact "Eigenständiges Verfahren für ausschließlich in der Registerakte gespeicherte Daten ist erschlossen"
        .unknown [fileOnlyAssessmentSource]], none⟩,
   ⟨"article-21-objection-excluded-for-register-data", [objectionSource], s,
    "Art. 21 DSGVO findet auf das personenbezogene Datum im bezeichneten Anwendungsbereich keine Anwendung.",
    .all [ownData, excluded], none⟩] ++ examined

private def actual (event : String) (time : Tick) : Occurrence := ⟨event, time, .yes⟩

private def only (event : α) : Record α := ⟨some event, .yes⟩

private def inspection : Inspection := {
  registry := "Vereinsregister G", material := .register, subject := "Eintragung A",
  machineRegister := .no, copyRequested := .yes, officialCopyRequested := .yes }

private def retrieval : AutomatedRetrieval := {
  registry := "Vereinsregister G", user := "Nutzer N", asOf := 40, machineRegister := .yes,
  withinPublicInspection := .yes, loggingPermitsControl := .yes, crossStateSystemSelected := .yes,
  participates := .yes, purposeNoticeGiven := .yes, authorityIsCompetent := .yes, controlPerformed := .yes,
  endangersFunctioning := .no, exceedsInspection := .no, misusesData := .no,
  threatensOverreach := .no, threatensMisuse := .no }

private def statutoryAuthority : RetrievalCompetence := {
  court := "Amtsgericht G", courtState := some .berlin, asOf := 40, basis := .statutoryDefault }

private def assignment : AuthorityAssignment := {
  state := .brandenburg, authority := "Stelle B", instrument := actual "Zuständigkeitsregelung" 20,
  appliesToCourtAndActivity := .yes }

private def ordinanceAuthority : RetrievalCompetence := { statutoryAuthority with
  basis := .stateOrdinance { assignment with state := .berlin, authority := "Stelle im Land Berlin" } true,
  delegation := only (actual "Rechtsverordnung zur Ermächtigung" 15) }

private def agreementAuthority : RetrievalCompetence := { statutoryAuthority with
  basis := .agreementOfStates assignment }

private def correctionAct (label : String) (time : Tick) : RegisterProcedureAct :=
  ⟨"Verein W", "Registereintrag B", 11, actual label time, .yes⟩

private def obviousCorrection : RegisterCorrectionCase := {
  association := "Verein W", entry := "Registereintrag B", recordedAt := 11,
  person := "Person D", datum := "Personenbezogenes Datum D1",
  track := .obviousClericalError .yes (some (correctionAct "Anordnung zur Berichtigung" 20))
    (some (correctionAct "Berichtigung" 22)) .annotation (some (correctionAct "Bekanntgabe an Beteiligte" 23)) }

private def correctionDeficient : RegisterCorrectionCase := { obviousCorrection with
  track := .obviousClericalError .yes (some (correctionAct "Anordnung zur Berichtigung" 20))
    (some (correctionAct "Berichtigung" 22)) .other (some (correctionAct "Bekanntgabe an Beteiligte" 23)) }

private def draftCorrection : RegisterCorrectionCase := { obviousCorrection with
  track := .draftTypo .yes .yes .yes (some (correctionAct "Lesbare Streichung vor Unterzeichnung" 14)) }

private def deletion : DeletionDocket := {
  essentialRequirementLacking := .yes, initiator := .courtExOfficio,
  notice := some ⟨correctionAct "Benachrichtigung der Beteiligten" 21, some 29, .yes⟩,
  objection := .absentThrough 29 .yes,
  deletionEntry := some (correctionAct "Vermerk der Löschung" 32) }

private def invalidEntry : RegisterCorrectionCase := { obviousCorrection with track := .impermissibleEntry deletion }

private def data : DataSubjectCase := {
  person := "Person D", record := "Personenbezogenes Datum D1", personalDataOfApplicant := .yes,
  inAssociationRegister := .yes, inAssociationFiles := .no, channel := .inspectionUnder79,
  channelMeetsRegisterProcedure := .yes, asksAboutDisclosureToThirdParties := .yes,
  seeksCorrection := .yes, article16OtherwiseApplicable := .yes,
  association := "Verein W", asOf := 40, exactEntry := some ("Registereintrag B", 11),
  correctionCase := some obviousCorrection }

private def fileOnlyData : DataSubjectCase := { data with
  inAssociationRegister := .no, inAssociationFiles := .yes, exactEntry := none, correctionCase := none }

private def result (findings : List (Branch String)) (id : String) : Option Evidence :=
  (findings.find? fun b => b.id == id).map fun branch =>
    if branch.supported then .yes else if branch.guard.established false then .no else .unknown

theorem publicInspectionAndDifferentTranscriptMediaAreSeparate :
    result (inspectionRules inspection) "public-may-inspect-register" = some .yes ∧
    result (inspectionRules inspection) "paper-copy-to-be-certified-on-request" = some .yes ∧
    result (inspectionRules { inspection with machineRegister := .yes }) "official-print-replaces-certified-paper-copy" = some .yes ∧
    result (inspectionRules { inspection with machineRegister := .yes }) "paper-copy-to-be-certified-on-request" = some .no ∧
    result (inspectionRules { inspection with machineRegister := .unknown }) "entry-transcript-can-be-requested" = some .yes ∧
    result (inspectionRules { inspection with material := .documentFiledWithCourt, ifFiledKnown := .yes })
      "public-may-inspect-filed-document" = some .yes ∧
    result (inspectionRules { inspection with material := .documentFiledWithCourt, ifFiledKnown := .no })
      "public-may-inspect-filed-document" = some .no := by decide

theorem automatedRetrievalRequiresBoundariesAndLogging :
    result (retrievalRules retrieval) "automated-retrieval-may-be-established" = some .yes ∧
    result (retrievalRules retrieval) "common-system-selected" = some .yes ∧
    result (retrievalRules { retrieval with withinPublicInspection := .no }) "automated-retrieval-may-be-established" = some .no ∧
    result (retrievalRules { retrieval with loggingPermitsControl := .unknown }) "automated-retrieval-may-be-established" = some .unknown ∧
    result (retrievalRules { retrieval with loggingPermitsControl := .unknown }) "authority-must-check-for-abusive-retrieval" = some .yes := by decide

theorem actualAndThreatenedMisuseTriggerDifferentExclusionGrounds :
    result (retrievalRules { retrieval with misusesData := .yes }) "user-may-be-excluded-for-actual-reason" = some .yes ∧
    result (retrievalRules { retrieval with threatensOverreach := .yes }) "user-may-be-excluded-for-actual-reason" = some .no ∧
    result (retrievalRules { retrieval with threatensOverreach := .yes }) "user-may-be-excluded-for-threatened-misuse" = some .yes ∧
    result (retrievalRules { retrieval with threatensOverreach := .yes }) "user-exclusion-was-ordered" = some .unknown ∧
    result (retrievalRules { retrieval with
      participates := .no, authorityIsCompetent := .no,
      effectiveRemoval := only (actual "Früherer wirksamer Ausschluss" 28) }) "user-exclusion-was-ordered" = some .yes ∧
    result (retrievalRules { retrieval with misusesData := .yes, authorityIsCompetent := .no })
      "user-may-be-excluded-for-actual-reason" = some .no := by decide

theorem assignmentRespectsTerritoryDelegationAndInterstateAgreement :
    result (authorityRules statutoryAuthority) "state-justice-administration-has-competence" = some .yes ∧
    result (authorityRules ordinanceAuthority) "different-authority-by-ordinance" = some .yes ∧
    result (authorityRules { ordinanceAuthority with basis := .stateOrdinance assignment true })
      "different-authority-by-ordinance" = some .no ∧
    result (authorityRules { ordinanceAuthority with delegation := only (actual "Spätere Delegation" 21) })
      "different-authority-by-ordinance" = some .no ∧
    result (authorityRules agreementAuthority) "different-authority-by-state-agreement" = some .yes ∧
    result (authorityRules { agreementAuthority with courtState := some .brandenburg })
      "different-authority-by-state-agreement" = some .no := by decide

theorem accessAndCorrectionAreTiedToTheirRespectiveRoutes :
    result (dataRightsRules data) "article-15-access-via-register-channel" = some .yes ∧
    result (dataRightsRules { data with channel := .commonSystem }) "article-15-access-via-register-channel" = some .yes ∧
    result (dataRightsRules { data with channel := .anotherChannel }) "article-15-access-via-register-channel" = some .no ∧
    result (dataRightsRules data) "court-has-no-separate-duty-to-report-disclosures" = some .yes ∧
    result (dataRightsRules data) "register-correction-requirements-met" = some .yes ∧
    result (dataRightsRules { data with correctionCase := some correctionDeficient })
      "register-correction-requirements-met" = some .no ∧
    result (dataRightsRules { data with personalDataOfApplicant := .no })
      "article-15-access-via-register-channel" = some .no := by decide

theorem registerDataCorrectionsRespectIdentityAndProcedure :
    result (dataRightsRules { data with correctionCase := some draftCorrection })
      "unsigned-typo-corrected-in-register" = some .yes ∧
    result (dataRightsRules { data with correctionCase := some { draftCorrection with
      track := .draftTypo .yes .yes .no none } }) "register-correction-requirements-met" = some .no ∧
    result (dataRightsRules { data with correctionCase := some { correctionDeficient with association := "Anderer Verein" } })
      "register-correction-requirements-met" = some .unknown ∧
    result (dataRightsRules { data with correctionCase := some correctionDeficient })
      "obvious-register-error-must-be-corrected" = some .yes ∧
    result (dataRightsRules { data with article16OtherwiseApplicable := .unknown })
      "register-correction-requirements-met" = some .unknown ∧
    result (dataRightsRules fileOnlyData) "article-16-correction-under-register-procedure" = some .yes ∧
    result (dataRightsRules fileOnlyData) "register-file-only-correction-needs-own-assessment" = some .unknown := by decide

theorem registerDeletionRespectsDeadlineAndObjection :
    result (dataRightsRules { data with asOf := 29, correctionCase := some invalidEntry })
      "register-court-may-delete-impermissible-entry" = some .no ∧
    result (dataRightsRules { data with asOf := 30, correctionCase := some invalidEntry })
      "register-court-may-delete-impermissible-entry" = some .yes ∧
    result (dataRightsRules { data with correctionCase := some invalidEntry }) "register-deletion-recorded" = some .yes ∧
    result (dataRightsRules { data with correctionCase := some { invalidEntry with
      track := .impermissibleEntry { deletion with objection := .pending } } })
      "register-court-may-delete-impermissible-entry" = some .no ∧
    result (dataRightsRules { data with correctionCase := some { invalidEntry with
      track := .impermissibleEntry { deletion with objection := .absentThrough 28 .yes } } })
      "register-court-may-delete-impermissible-entry" = some .unknown ∧
    result (dataRightsRules { data with correctionCase := some { invalidEntry with
      track := .impermissibleEntry { deletion with objection := .finalRejection (correctionAct "Rechtskraft des Widerspruchsbeschlusses" 35) } } })
      "register-deletion-recorded" = some .no := by decide

private def foreignAct : RegisterProcedureAct := { correctionAct "Fremde spätere Verfahrenshandlung" 36 with
  association := "Anderer Verein" }

private def foreignClericalOrder : RegisterCorrectionCase := { obviousCorrection with
  track := .obviousClericalError .yes (some foreignAct) (some (correctionAct "Berichtigung" 22))
    .annotation (some (correctionAct "Bekanntgabe" 23)) }

private def foreignObjectionOrder : RegisterCorrectionCase := { invalidEntry with
  track := .impermissibleEntry { deletion with objection := .finalRejection foreignAct } }

private def foreignDeadlineNotice : RegisterCorrectionCase := { invalidEntry with
  track := .impermissibleEntry { deletion with notice := some ⟨foreignAct, some 43, .yes⟩ } }

theorem foreignProceduralDatesDoNotRefuteTheMerits :
    result (dataRightsRules { data with correctionCase := some foreignClericalOrder })
      "register-correction-requirements-met" = some .unknown ∧
    result (dataRightsRules { data with correctionCase := some foreignObjectionOrder })
      "register-deletion-recorded" = some .unknown ∧
    result (dataRightsRules { data with correctionCase := some foreignDeadlineNotice })
      "register-court-may-delete-impermissible-entry" = some .unknown := by decide

theorem objectionProfilesDifferOnlyWhenStorageLocationsMatter :
    result (dataRightsRules data) "article-21-objection-excluded-for-register-data" = some .unknown ∧
    result (dataRightsRules { data with objectionScope := .collectiveRegisterAndFiles })
      "article-21-objection-excluded-for-register-data" = some .yes ∧
    result (dataRightsRules { data with objectionScope := .bothPlacesRequired })
      "article-21-objection-excluded-for-register-data" = some .no ∧
    result (dataRightsRules { data with inAssociationFiles := .yes })
      "article-21-objection-excluded-for-register-data" = some .yes := by decide

private def demo (id description : String) (findings : List (Branch String)) (asOf : Option Tick := none) : PackageCase :=
  { id := s!"ara-{id}", description, findings, asOf }

def package : Package := {
  id := "association-register-access", title := "Vereinsregistereinsicht, Abruf und Rechte betroffener Personen",
  cases := [
    demo "entry" "Eine Eintragung eines Papierregisters wird eingesehen und eine beglaubigte Abschrift wird verlangt."
      (inspectionRules inspection),
    demo "machine-print" "Bei maschineller Führung wird ein amtlicher Ausdruck der Eintragung verlangt."
      (inspectionRules { inspection with machineRegister := .yes }),
    demo "medium-open" "Die Eintragung ist bezeichnet. Die Registerform bleibt offen."
      (inspectionRules { inspection with machineRegister := .unknown }),
    demo "filed-document" "Das Schriftstück wurde vom Verein beim Registergericht eingereicht und wird eingesehen."
      (inspectionRules { inspection with material := .documentFiledWithCourt, ifFiledKnown := .yes }),
    demo "unfiled-document" "Das genannte Schriftstück wurde beim Registergericht nicht eingereicht."
      (inspectionRules { inspection with material := .documentFiledWithCourt, ifFiledKnown := .no }),
    demo "retrieval" "Der automatisierte Abruf ist auf öffentliche Einsicht begrenzt und kontrollierbar. Ein länderübergreifendes System ist bestimmt."
      (retrievalRules retrieval) (some 40),
    demo "retrieval-overscope" "Der Abruf ermöglicht den Zugriff über die zulässige öffentliche Einsicht hinaus."
      (retrievalRules { retrieval with withinPublicInspection := .no }) (some 40),
    demo "logging-open" "Die Akte lässt die Kontrolle anhand der erforderlichen Abrufprotokolle offen."
      (retrievalRules { retrieval with loggingPermitsControl := .unknown }) (some 40),
    demo "user-notice-absent" "Der Nutzer nimmt am Verfahren teil. Der gebotene Hinweis wurde nicht erteilt."
      (retrievalRules { retrieval with purposeNoticeGiven := .no }) (some 40),
    demo "misuse" "Der Nutzer missbraucht übermittelte Daten. Die zuständige Stelle hat wirksam einen Ausschluss verfügt."
      (retrievalRules { retrieval with misusesData := .yes, effectiveRemoval := only (actual "Wirksamer Ausschluss" 28) }) (some 40),
    demo "threat" "Eine unzulässige Ausweitung des Abrufs droht. Ein Ausschlussbeschluss ist noch offen."
      (retrievalRules { retrieval with threatensOverreach := .yes }) (some 40),
    demo "exclusion-history" "Ein wirksamer früherer Ausschluss ist belegt. Die betreffende Person nimmt heute nicht mehr am Abruf teil."
      (retrievalRules { retrieval with
        participates := .no, authorityIsCompetent := .no,
        effectiveRemoval := only (actual "Früherer wirksamer Ausschluss" 28) }) (some 40),
    demo "wrong-body" "Ein Missbrauch ist belegt. Die handelnde Stelle ist unzuständig."
      (retrievalRules { retrieval with misusesData := .yes, authorityIsCompetent := .no }) (some 40),
    demo "default-authority" "Das Amtsgericht liegt in Berlin. Die gesetzliche Grundzuständigkeit ist einschlägig."
      (authorityRules statutoryAuthority) (some 40),
    demo "ordinance" "Eine wirksame Delegationsverordnung geht der einschlägigen Zuständigkeitsverordnung voraus."
      (authorityRules ordinanceAuthority) (some 40),
    demo "delegation-late" "Die Delegationsverordnung tritt erst nach Erlass der bezeichneten Zuständigkeitsverordnung hinzu."
      (authorityRules { ordinanceAuthority with delegation := only (actual "Spätere Delegation" 21) }) (some 40),
    demo "ordinance-outside-state" "Die Verordnung soll die Zuständigkeit auf eine Stelle eines anderen Landes übertragen."
      (authorityRules { ordinanceAuthority with basis := .stateOrdinance assignment true }) (some 40),
    demo "states-agreement" "Eine wirksame Vereinbarung überträgt die Zuständigkeit an die Stelle eines anderen Landes."
      (authorityRules agreementAuthority) (some 40),
    demo "same-state" "Die bezeichnete Stelle gehört dem Land des Amtsgerichts an."
      (authorityRules { agreementAuthority with courtState := some .brandenburg }) (some 40),
    demo "personal-access" "Die Person verlangt Einsicht in eigene Registerdaten und gesonderte Auskunft über Offenlegungen."
      (dataRightsRules data),
    demo "personal-common-system" "Die Person nutzt den im Registerrecht vorgesehenen länderübergreifenden Abrufweg."
      (dataRightsRules { data with channel := .commonSystem }),
    demo "personal-outside-channel" "Die Person verlangt den Zugang über einen anderen als den gesetzlich beschriebenen Weg."
      (dataRightsRules { data with channel := .anotherChannel }),
    demo "personal-correction-procedure-missing" "Ein offenbares Schreibversehen ist belegt. Die Berichtigung wurde in einer dafür ungeeigneten Form vermerkt."
      (dataRightsRules { data with correctionCase := some correctionDeficient }) (some 40),
    demo "personal-correction-draft" "Ein unschädlicher Schreibfehler im noch nicht unterschriebenen Eintrag wurde lesbar korrigiert."
      (dataRightsRules { data with correctionCase := some draftCorrection }) (some 40),
    demo "personal-correction-other-association" "Die Berichtigungsakte gehört zu einem anderen Verein. Die Verfahrensbeurteilung für dieses Datum bleibt offen."
      (dataRightsRules { data with correctionCase := some { obviousCorrection with association := "Anderer Verein" } }) (some 40),
    demo "personal-correction-delete" "Wesentliche Eintragungsvoraussetzung fehlt. Nach der geprüften Frist ohne Widerspruch ist die Löschung vermerkt."
      (dataRightsRules { data with correctionCase := some invalidEntry }) (some 40),
    demo "personal-correction-delete-pending" "Die Frist ist abgelaufen. Ein Widerspruch ist noch anhängig."
      (dataRightsRules { data with correctionCase := some { invalidEntry with
        track := .impermissibleEntry { deletion with objection := .pending } } }) (some 40),
    demo "personal-correction-file-only" "Das personenbezogene Datum steht nur in der Registerakte. Seine Berichtigung benötigt einen eigenen Verfahrensbefund."
      (dataRightsRules fileOnlyData) (some 40),
    demo "personal-correction-foreign-order-time" "Ein späterer Beschluss betrifft einen anderen Verein. Die passende Berichtigungsanordnung ist ungeklärt."
      (dataRightsRules { data with correctionCase := some foreignClericalOrder }) (some 40),
    demo "personal-correction-foreign-objection-time" "Eine spätere rechtskräftige Zurückweisung betrifft einen anderen Verein. Der Ausgang des zugehörigen Widerspruchs bleibt offen."
      (dataRightsRules { data with correctionCase := some foreignObjectionOrder }) (some 40),
    demo "personal-correction-foreign-notice-end" "Die späte Anhörungsfrist gehört zu einem anderen Verein. Eine einschlägige Frist ist für die beabsichtigte Löschung ungeklärt."
      (dataRightsRules { data with correctionCase := some foreignDeadlineNotice }) (some 40),
    demo "objection-open" "Das Datum liegt nur im Register. Die Reichweite des Wortes ‚und‘ zur Speicherung ist offen."
      (dataRightsRules data),
    demo "objection-comparison-areas" "Künstliche Vergleichslesart. Der Wortlaut benennt die beiden Speicherbereiche gemeinsam."
      (dataRightsRules { data with objectionScope := .collectiveRegisterAndFiles }),
    demo "objection-comparison-both" "Künstliche Vergleichslesart. Das Datum muss in beiden Speicherbereichen vorliegen."
      (dataRightsRules { data with objectionScope := .bothPlacesRequired }),
    demo "objection-both-stores" "Das ausgewiesene personenbezogene Datum steht sowohl im Vereinsregister als auch in den Akten."
      (dataRightsRules { data with inAssociationFiles := .yes })] }

end GermanLegalLean.BGB.AssociationRegisterAccess
