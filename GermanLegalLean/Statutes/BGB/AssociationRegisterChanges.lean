import GermanLegalLean.Statutes.BGB.AssociationRegistration

namespace GermanLegalLean.BGB.AssociationRegisterChanges

open AssociationRegistration (RegistrationRecord EntryField CureTrack materialFilingDefect dutyToRefuseFiling)
open PerformanceBreach (Occurrence Record)

abbrev documentSource := "bgb.66.1.court-keeps-filed-documents"
abbrev changeFilingSource := "bgb.67.1.1.board-must-file-change"
abbrev changeCopySource := "bgb.67.1.2.copy-of-board-change"
abbrev exOfficioSource := "bgb.67.2.1.court-appointed-members-ex-officio"
abbrev appearanceSource := "bgb.68.1.register-or-actual-knowledge"
abbrev innocentSource := "bgb.68.2.non-negligent-ignorance"
abbrev certificateSource := "bgb.69.1.court-certificate-to-authorities"
abbrev authorityLimitSource := "bgb.70.1.reliance-on-scope-of-authority"
abbrev authorityModeSource := "bgb.70.1.reliance-on-representation-mode"
abbrev amendmentEntrySource := "bgb.71.1.1.amendment-needs-entry"
abbrev amendmentFilingSource := "bgb.71.1.2.board-must-file-amendment"
abbrev resolutionCopySource := "bgb.71.1.3.resolution-copy"
abbrev wordingSource := "bgb.71.1.3.charter-wording"
abbrev changedWordingSource := "bgb.71.1.4.changed-wording-matches-resolution"
abbrev unchangedWordingSource := "bgb.71.1.4.unchanged-wording-matches-last-full-text"
abbrev interveningWordingSource := "bgb.71.1.4.intervening-recorded-amendments"
abbrev refusalAnalogySource := "bgb.71.2.1.refusal-applies-accordingly"
abbrev contentAnalogySource := "bgb.71.2.1.register-content-applies-accordingly"
abbrev concreteContentSource := "bgb.71.2.1.concrete-entry-content-assessment"
abbrev custodyAnalogySource := "bgb.71.2.1.document-custody-applies-accordingly"

structure CourtDocument where
  association : String
  document : String
  asOf : Tick
  filing : Record Occurrence := {}
  filedWithApplication : Evidence := .unknown
  atCompetentCourt : Evidence := .unknown
  retainedByCourt : Evidence := .unknown
  deriving Repr

def CourtDocument.retentionDuty (f : CourtDocument) : Guard := .all [
  .check "Verein und Dokument eindeutig bezeichnet" (!f.association.isEmpty && !f.document.isEmpty),
  f.filing.guard "Konkrete Anmeldung" [documentSource] (·.observed f.asOf "Einreichung" [documentSource]),
  .fact "Dokument wurde mit dieser Anmeldung eingereicht" f.filedWithApplication [documentSource],
  .fact "Amtsgericht ist für diese Anmeldung zuständig" f.atCompetentCourt [documentSource]]

def documentRules (f : CourtDocument) : List (Branch String) :=
  [⟨"court-must-keep-document", [documentSource], f.document,
    "Das Amtsgericht bewahrt das mit der Anmeldung eingereichte Dokument auf.", f.retentionDuty, none⟩,
   ⟨"court-keeps-document", [documentSource], f.document,
    "Das bezeichnete Amtsgericht bewahrt dieses Dokument nach der Akte tatsächlich auf.",
    .all [f.retentionDuty, .fact "Dokument ist beim Amtsgericht in Aufbewahrung" f.retainedByCourt [documentSource]], none⟩]

structure BoardChange where
  association : String
  asOf : Tick
  change : Occurrence
  concernsRegisteredBoard : Evidence := .unknown
  appointmentByCourt : Evidence := .unknown
  filing : Record Occurrence := {}
  boardFiled : Evidence := .unknown
  changeCopyAttached : Evidence := .unknown
  deriving Repr

def boardChangeRules (f : BoardChange) : List (Branch String) :=
  let s := f.association
  let scope := Guard.all [.check "Verein identifiziert" (!s.isEmpty),
    f.change.observed f.asOf "Änderung des Vorstands" [changeFilingSource],
    .fact "Änderung betrifft den einzutragenden Vorstand dieses Vereins" f.concernsRegisteredBoard [changeFilingSource]]
  let official := Guard.fact "Vorstandsmitglied wurde gerichtlich bestellt" f.appointmentByCourt [exOfficioSource]
  let ordinary := Guard.all [scope, .deny official]
  let filed := f.filing.guard "Anmeldung der Vorstandsänderung" [changeFilingSource] fun filing => .all [
    filing.observed f.asOf "Anmeldung dieser Änderung" [changeFilingSource],
    .check "Anmeldung liegt ab der bezeichneten Änderung vor" (f.change.atTime ≤ filing.atTime),
    .fact "Die Anmeldung erfolgt durch den Vorstand" f.boardFiled [changeFilingSource]]
  [⟨"board-must-report-change", [changeFilingSource], s,
    "Der Vorstand muss die bezeichnete Änderung zur Eintragung anmelden.", ordinary, none⟩,
   ⟨"board-filed-change", [changeFilingSource], s, "Der Vorstand hat die konkrete Änderung angemeldet.",
    .all [ordinary, filed], f.filing.selected.map (·.atTime)⟩,
   ⟨"copy-of-change-must-accompany-filing", [changeCopySource], s,
    "Der Anmeldung ist eine Abschrift der Urkunde über diese Vorstandsänderung beizufügen.", ordinary, none⟩,
   ⟨"copy-of-change-accompanies-filing", [changeCopySource], s,
    "Die Anmeldung enthält die Abschrift der Urkunde über die Vorstandsänderung.", .all [ordinary, filed,
      .fact "Einschlägige Urkundenabschrift ist beigefügt" f.changeCopyAttached [changeCopySource]], none⟩,
   ⟨"court-appointee-to-be-entered-ex-officio", [exOfficioSource], s,
    "Die Eintragung des gerichtlich bestellten Vorstandsmitglieds erfolgt von Amts wegen.", .all [scope, official], none⟩]

def recordedAt (record : RegistrationRecord) : Option Tick :=
  match record with
  | .machine entry => entry.effectiveAt
  | .paper entry => entry.selected.map (·.atTime)
  | .unknown => none

def recordEffective (record : RegistrationRecord) (association : String) (asOf : Tick)
    (sources : List String) : Guard :=
  match record with
  | .machine entry => .all [.check "Registereintrag betrifft denselben Verein" (entry.association == association),
      entry.ready asOf]
  | .paper entry => entry.guard "Wirksame einschlägige Registereintragung" sources
      (·.observed asOf "Wirksame Eintragung" sources)
  | .unknown => .fact "Wirksame Registereintragung festgestellt" .unknown sources

inductive PriorAppearance where
  | boardMembers | scopeOfAuthority | representationMode | other
  deriving Repr

def PriorAppearance.sources : PriorAppearance → List String
  | .boardMembers => [appearanceSource, innocentSource]
  | .scopeOfAuthority => [authorityLimitSource, appearanceSource, innocentSource]
  | .representationMode => [authorityModeSource, appearanceSource, innocentSource]
  | .other => [authorityLimitSource, authorityModeSource]

structure RelianceCase where
  association : String
  thirdParty : String
  asOf : Tick
  transaction : Occurrence
  deviation : Occurrence
  appearance : PriorAppearance
  priorAppearanceMatchesTransaction : Evidence := .unknown
  inFactThirdParty : Evidence := .unknown
  otherSideUsesOldBoardOrAuthority : Evidence := .unknown
  register : RegistrationRecord
  entryMatchesDeviation : Evidence := .unknown
  actuallyKnows : Evidence := .unknown
  negligentIgnorance : Evidence := .unknown
  deriving Repr

def relianceRules (f : RelianceCase) : List (Branch String) :=
  let s := f.thirdParty
  let sources := f.appearance.sources
  let atTime := f.transaction.atTime
  let scope := Guard.all [
    .check "Verein und Dritter identifiziert" (!f.association.isEmpty && !s.isEmpty),
    f.transaction.observed f.asOf "Rechtsgeschäft mit diesem Dritten" sources,
    f.deviation.observed atTime "Änderung oder wirksame Bestimmung zur Vertretung" sources,
    .fact "Betroffene Person ist Dritter im konkreten Rechtsgeschäft" f.inFactThirdParty sources,
    .fact "Das Rechtsgeschäft fällt in den konkreten Rechtsschein" f.priorAppearanceMatchesTransaction sources,
    .fact (match f.appearance with
      | .boardMembers => "Das Rechtsgeschäft wurde mit den bisherigen Vorstandsmitgliedern vorgenommen"
      | .scopeOfAuthority => "Das Rechtsgeschäft betrifft die bezeichnete Beschränkung der Vertretungsmacht"
      | .representationMode => "Das Rechtsgeschäft betrifft die Abweichung von § 26 Absatz 2 Satz 1"
      | .other => "Andere Art des Rechtsscheins") f.otherSideUsesOldBoardOrAuthority sources,
    match f.appearance with | .other => .bottom | _ => .top]
  let entered := Guard.all [recordEffective f.register f.association atTime sources,
    .fact "Die Eintragung betrifft gerade die bezeichnete Änderung oder Bestimmung" f.entryMatchesDeviation sources]
  let knows := Guard.fact "Der Dritte kennt die Änderung oder Bestimmung bei diesem Rechtsgeschäft" f.actuallyKnows sources
  let negligent := Guard.fact "Unkenntnis des Dritten ist im maßgeblichen Zeitpunkt fahrlässig"
    f.negligentIgnorance [innocentSource]
  [⟨"deviation-opposable-to-this-third-party", sources, s,
    "Die konkrete Änderung oder Bestimmung kann diesem Dritten in diesem Rechtsgeschäft entgegengehalten werden.",
    .all [scope, .any [knows, .all [entered, negligent]]], some atTime⟩,
   ⟨"third-party-need-not-accept-deviation", sources, s,
    "Die konkrete Änderung oder Bestimmung braucht dieser Dritte im bezeichneten Rechtsgeschäft nicht gegen sich gelten zu lassen.",
    .all [scope, .deny knows, .any [.deny entered, .deny negligent]], some atTime⟩]

structure CertificateCase where
  association : String
  audience : String
  asOf : Tick
  addressedToAuthority : Evidence := .unknown
  certificate : Record Occurrence := {}
  byCompetentCourt : Evidence := .unknown
  certifiesBoardInRegister : Evidence := .unknown
  deriving Repr

def certificateRules (f : CertificateCase) : List (Branch String) :=
  let scope := Guard.all [.check "Verein und Adressat identifiziert" (!f.association.isEmpty && !f.audience.isEmpty),
    .fact "Der Nachweis wird gegenüber einer Behörde geführt" f.addressedToAuthority [certificateSource]]
  [⟨"court-certificate-is-board-proof-for-authority", [certificateSource], f.association,
    "Gegenüber dieser Behörde wird die registermäßige Zusammensetzung des Vorstands durch Zeugnis des Amtsgerichts nachgewiesen.",
    scope, none⟩,
   ⟨"board-shown-by-matching-certificate", [certificateSource], f.association,
    "Das vorgelegte Zeugnis des Amtsgerichts weist die im Register eingetragenen Vorstandsmitglieder nach.",
    .all [scope,
      f.certificate.guard "Vorgelegtes Zeugnis" [certificateSource] (·.observed f.asOf "Zeugnis" [certificateSource]),
      .fact "Zeugnis stammt vom zuständigen Amtsgericht" f.byCompetentCourt [certificateSource],
      .fact "Zeugnis belegt die für diesen Verein und Zeitraum eingetragenen Personen" f.certifiesBoardInRegister [certificateSource]], none⟩]

structure ClauseText where
  id : String
  text : String
  deriving Repr

structure ClauseEdit where
  id : String
  replacement : Option String
  deriving Repr

structure DatedAmendment where
  registeredAt : Tick
  changes : List ClauseEdit
  deriving Repr

structure WordingLedger where
  fullTextFiledAt : Tick
  lastFullText : List ClauseText
  interveningEntries : List DatedAmendment
  adoptedEdits : List ClauseEdit
  offeredFullText : List ClauseText
  currentComparisonComplete : Evidence := .unknown
  historyComplete : Evidence := .unknown
  deriving Repr

structure WordingChecks where
  adoptedMatches : Evidence := .unknown
  originalMatches : Evidence := .unknown
  hasIntervening : Evidence := .unknown
  interveningMatch : Evidence := .unknown
  deriving Repr

private def coherentIds (ids : List String) : Bool :=
  ids.all (!·.isEmpty) && ids.eraseDups.length == ids.length

private def orderedEntries (entries : List DatedAmendment) (previous time : Tick) : Bool :=
  match entries with
  | [] => previous < time
  | entry :: rest => previous < entry.registeredAt && coherentIds (entry.changes.map (·.id)) &&
      orderedEntries rest entry.registeredAt time

private def applyEdits (base : List ClauseText) (edits : List ClauseEdit) : List ClauseText :=
  edits.foldl (fun clauses edit =>
    let remaining := clauses.filter (·.id != edit.id)
    match edit.replacement with
    | none => remaining
    | some text => ⟨edit.id, text⟩ :: remaining) base

private def wordingAt (clauses : List ClauseText) (id : String) : Option String :=
  (clauses.find? fun clause => clause.id == id).map (·.text)

private def proofOf (holds : Bool) : Evidence := if holds then .yes else .no

def WordingLedger.check (f : WordingLedger) (filingTime : Tick) : WordingChecks :=
  let baseKeys := f.lastFullText.map (·.id)
  let newKeys := f.adoptedEdits.map (·.id)
  let offeredKeys := f.offeredFullText.map (·.id)
  let currentCoherent := !newKeys.isEmpty && coherentIds newKeys && coherentIds offeredKeys
  let historyCoherent := coherentIds baseKeys && orderedEntries f.interveningEntries f.fullTextFiledAt filingTime
  let adopted :=
    if !currentCoherent || f.currentComparisonComplete == .disputed then Evidence.disputed
    else if f.currentComparisonComplete == .yes then
      proofOf (f.adoptedEdits.all fun edit => wordingAt f.offeredFullText edit.id == edit.replacement)
    else .unknown
  let hasIntervening :=
    if !historyCoherent || f.historyComplete == .disputed then Evidence.disputed
    else if f.historyComplete == .yes then proofOf (!f.interveningEntries.isEmpty) else .unknown
  if hasIntervening == .disputed || adopted == .disputed then
    ⟨adopted, .disputed, hasIntervening, .disputed⟩
  else if f.historyComplete != .yes || f.currentComparisonComplete != .yes then
    { adoptedMatches := adopted, hasIntervening }
  else
    let previouslyChanged := (f.interveningEntries.flatMap (·.changes)).map (·.id)
    let priorText := f.interveningEntries.foldl (fun text entry => applyEdits text entry.changes) f.lastFullText
    let finalText := applyEdits priorText f.adoptedEdits
    let unchangedKeys := baseKeys.filter fun id => !newKeys.contains id && !previouslyChanged.contains id
    let priorKeys := previouslyChanged.filter fun id => !newKeys.contains id
    let matchesOffered (id : String) := wordingAt finalText id == wordingAt f.offeredFullText id
    let addedNoForeignKeys := offeredKeys.all fun id => (finalText.map (·.id)).contains id ||
      newKeys.contains id || previouslyChanged.contains id
    { adoptedMatches := adopted,
      originalMatches := proofOf (unchangedKeys.all matchesOffered && addedNoForeignKeys),
      hasIntervening,
      interveningMatch := proofOf (priorKeys.all matchesOffered) }

private def reconcile (computed assessed : Evidence) : Evidence :=
  if computed == .unknown then assessed else if assessed == .unknown || computed == assessed then computed else .disputed

structure ClauseNotice where
  clause : String
  subject : String
  deriving Repr

structure EntryFieldValue where
  field : EntryField
  value : String
  deriving Repr

structure AmendmentEntryContents where
  association : String
  resolution : String
  resolutionAt : Tick
  entry : String
  entryAt : Tick
  expectedNotices : List ClauseNotice
  observedNotices : List ClauseNotice
  expectedFields : List EntryFieldValue
  observedFields : List EntryFieldValue
  expectedScopeComplete : Evidence := .unknown
  observedEntryComplete : Evidence := .unknown
  deriving Repr

private def contentPremise (label : String) (value : Evidence) : Guard :=
  .fact label value [concreteContentSource]

def AmendmentEntryContents.belongsTo (f : AmendmentEntryContents) (association : String)
    (resolution : Occurrence) (record : RegistrationRecord) : Guard :=
  if !f.entry.isEmpty && f.association == association && f.resolution == resolution.name &&
      f.resolutionAt == resolution.atTime && record.entryRef == some (f.entry, f.entryAt) then
    .check "Inhaltsakte betrifft denselben Verein, Beschluss und Registereintrag" true
  else contentPremise "Für genau diesen Verein, Beschluss und Eintrag ist die Inhaltsakte ungeklärt" .unknown

private def missingValue (complete : Evidence) : Evidence :=
  match complete with
  | .yes => .no
  | .disputed => .disputed
  | _ => .unknown

def AmendmentEntryContents.noticeRequirements (f : AmendmentEntryContents) (wording : Option WordingLedger) : Guard :=
  let expected := f.expectedNotices.map (·.clause)
  let observed := f.observedNotices.map (·.clause)
  let expectedCoherent := coherentIds expected && f.expectedNotices.all (!·.subject.isEmpty)
  let matchesResolution := match wording with
    | some ledger =>
      if ledger.currentComparisonComplete == .yes then
        let clauses := ledger.adoptedEdits.map (·.id)
        clauses.all expected.contains && expected.all clauses.contains
      else true
    | none => true
  if !expectedCoherent || !coherentIds observed || (f.expectedScopeComplete == .yes &&
      (expected.isEmpty || !matchesResolution)) then
    contentPremise "Bezeichnete Änderungsklauseln oder vorhandene Eintragsdaten widersprechen einander" .disputed
  else if f.expectedScopeComplete == .disputed then
    contentPremise "Umfang der beschlossenen Änderung ist streitig" .disputed
  else if f.expectedScopeComplete != .yes then
    contentPremise "Vorschriften und Gegenstände der beschlossenen Änderung sind noch zu bestimmen" .unknown
  else .all [.check "Als geändert bezeichnete Registervorschriften gehören zur konkreten Änderung" (observed.all expected.contains),
      .all (f.expectedNotices.map fun notice =>
        let label := s!"Änderungsgegenstand der Vorschrift {notice.clause} ist zutreffend angegeben"
        match f.observedNotices.find? (·.clause == notice.clause) with
        | some observedNotice => .check label (observedNotice.subject == notice.subject)
        | none => contentPremise label (missingValue f.observedEntryComplete))]

def AmendmentEntryContents.fieldRequirements (f : AmendmentEntryContents) : List (EntryField × Guard) :=
  let expected := f.expectedFields.map (·.field)
  let observed := f.observedFields.map (·.field)
  let coherent := expected.eraseDups.length == expected.length && observed.eraseDups.length == observed.length
  f.expectedFields.map fun item =>
    let label := s!"Für diese Änderung erforderliche Angabe ist zutreffend: {item.field.label}"
    let assessment :=
      if !coherent || item.value.isEmpty then .disputed
      else match f.observedFields.find? (·.field == item.field) with
        | some observedItem => proofOf (observedItem.value == item.value)
        | none => missingValue f.observedEntryComplete
    (item.field, item.field.proof label assessment)

structure AmendmentDocument where
  association : String
  name : String
  application : String
  applicationAt : Tick
  attachedToApplication : Evidence := .unknown
  retainedByCourt : Evidence := .unknown
  deriving Repr

structure AmendmentRefusal where
  association : String
  application : String
  applicationAt : Tick
  order : Occurrence
  reasonsIndicated : Evidence := .unknown
  deriving Repr

structure AmendmentCase where
  association : String
  asOf : Tick
  resolution : Occurrence
  resolutionOtherwiseEffective : Evidence := .unknown
  filing : Record Occurrence := {}
  filedByBoard : Evidence := .unknown
  resolutionCopy : Evidence := .unknown
  fullWordingAttached : Evidence := .unknown
  changedTextMatchesResolution : Evidence := .unknown
  unchangedTextMatchesLastComplete : Evidence := .unknown
  interveningFiledChangesWithoutCompleteText : Evidence := .unknown
  textIncludesInterveningRegisteredChanges : Evidence := .unknown
  wordingLedger : Option WordingLedger := none
  atCompetentCourt : Evidence := .unknown
  register : RegistrationRecord
  entryMatchesAmendment : Evidence := .unknown
  entryContents : Option AmendmentEntryContents := none
  document : Option AmendmentDocument := none
  cureTrack : CureTrack := .unknown
  otherRefusalRequirements : Evidence := .unknown
  refusal : Option AmendmentRefusal := none
  deriving Repr

def AmendmentCase.custodyRecord (f : AmendmentCase) (document : AmendmentDocument) : CourtDocument := {
  association := f.association
  document := document.name
  asOf := f.asOf
  filing := f.filing
  atCompetentCourt := f.atCompetentCourt
  filedWithApplication := match f.filing.selected with
    | some application =>
      if document.association == f.association && document.application == application.name &&
          document.applicationAt == application.atTime then
        document.attachedToApplication
      else .unknown
    | none => .unknown
  retainedByCourt := document.retainedByCourt }

def amendmentRules (f : AmendmentCase) : List (Branch String) :=
  let s := f.association
  let identified := Guard.check "Verein und Satzungsänderung bezeichnet" (!s.isEmpty && !f.resolution.name.isEmpty)
  let resolution := f.resolution.observed f.asOf "Beschlossene konkrete Satzungsänderung" [amendmentEntrySource]
  let scope := Guard.all [identified, resolution,
    .fact "Satzungsänderungsbeschluss ist im Übrigen wirksam, einschließlich notwendiger Zustimmungen und Genehmigungen"
      f.resolutionOtherwiseEffective [amendmentEntrySource]]
  let rawFiling := f.filing.guard "Anmeldung desselben Satzungsänderungsbeschlusses" [amendmentFilingSource]
    (·.observed f.asOf "Anmeldung beim Amtsgericht" [amendmentFilingSource])
  let filedAfterResolution := f.filing.guard "Zeitliche Zuordnung von Anmeldung und Satzungsänderungsbeschluss" [amendmentFilingSource]
    fun application => .all [application.observed f.asOf "Anmeldung beim Amtsgericht" [amendmentFilingSource],
      .check "Die Anmeldung liegt zeitlich ab dem Beschluss" (f.resolution.atTime ≤ application.atTime)]
  let boardFiling := Guard.fact "Anmeldung durch den Vorstand festgestellt" f.filedByBoard [amendmentFilingSource]
  let filing := Guard.all [filedAfterResolution, boardFiling]
  let textChecks := match f.wordingLedger, f.filing.selected with
    | some ledger, some application => ledger.check application.atTime
    | _, _ => ({} : WordingChecks)
  let copy := Guard.fact "Abschrift des bezeichneten Änderungsbeschlusses ist beigefügt" f.resolutionCopy [resolutionCopySource]
  let wording := Guard.fact "Vollständiger Satzungswortlaut ist beigefügt" f.fullWordingAttached [wordingSource]
  let changed := Guard.fact "Geänderte Bestimmungen stimmen mit dem Beschluss überein"
    (reconcile textChecks.adoptedMatches f.changedTextMatchesResolution) [changedWordingSource]
  let unchanged := Guard.fact "Unveränderte Bestimmungen stimmen mit dem zuletzt eingereichten vollständigen Wortlaut überein"
    (reconcile textChecks.originalMatches f.unchangedTextMatchesLastComplete) [unchangedWordingSource]
  let priorNeeded := Guard.fact "Zwischenzeitlich wurden Änderungen ohne vollständigen Wortlaut eingetragen"
    (reconcile textChecks.hasIntervening f.interveningFiledChangesWithoutCompleteText) [interveningWordingSource]
  let priorMatch := Guard.fact "Vollständiger Wortlaut stimmt auch mit diesen früher eingetragenen Änderungen überein"
    (reconcile textChecks.interveningMatch f.textIncludesInterveningRegisteredChanges) [interveningWordingSource]
  let textSatisfied := Guard.all [wording, changed, unchanged, .any [.deny priorNeeded, priorMatch]]
  let registered := Guard.all [recordEffective f.register s f.asOf [amendmentEntrySource],
    .fact "Eintragung betrifft genau diese Satzungsänderung" f.entryMatchesAmendment [amendmentEntrySource],
    match recordedAt f.register with
    | some time => .check "Eintragung der Satzungsänderung liegt ab dem maßgeblichen Beschluss"
        (f.resolution.atTime ≤ time)
    | none => .fact "Zeit der einschlägigen Eintragung festgestellt" .unknown [amendmentEntrySource]]
  let court := Guard.fact "Zuständiges Amtsgericht für die bezeichnete Anmeldung" f.atCompetentCourt [refusalAnalogySource, documentSource]
  let refusalSources := [refusalAnalogySource, AssociationRegistration.refusalSource]
  let refusalGround := materialFilingDefect identified court rawFiling [resolution,
    .fact "Änderungsbeschluss im Übrigen wirksam" f.resolutionOtherwiseEffective [amendmentEntrySource],
    filedAfterResolution, boardFiling, copy, textSatisfied]
  let cure := f.filing.guard "Anmeldung zur Prüfung der Behebbarkeit" refusalSources
    fun application => f.cureTrack.refusalReady s application f.asOf refusalSources
  let refusalDuty := dutyToRefuseFiling refusalGround (.all [cure,
    .fact "Weitere mögliche Verfahrensanforderungen der Zurückweisung sind erfüllt" f.otherRefusalRequirements refusalSources])
  let actualRefusal := match f.refusal with
    | some refusal => f.filing.guard "Zugehörige Anmeldung des Zurückweisungsbeschlusses" refusalSources fun application => .all [
        .check "Zurückweisung gehört zu demselben Verein und derselben Anmeldung"
          (refusal.association == s && refusal.application == application.name && refusal.applicationAt == application.atTime),
        refusal.order.observed f.asOf "Zurückweisung durch gerichtlichen Beschluss" refusalSources,
        .check "Zurückweisung erfolgt ab dem tatsächlichen Anmeldezeitpunkt" (application.atTime ≤ refusal.order.atTime),
        .fact "Der Beschluss gibt Gründe für die Zurückweisung an" refusal.reasonsIndicated refusalSources]
    | none => .fact "Gerichtliche Zurückweisung mit Angabe der Gründe liegt vor" .unknown refusalSources
  let target := Guard.all [identified, resolution, registered]
  let (content, notices, fields) := match f.entryContents with
    | some contents =>
      let related := contents.belongsTo s f.resolution f.register
      if related.established then (related, contents.noticeRequirements f.wordingLedger, contents.fieldRequirements)
      else (related, .top, [])
    | none => (contentPremise "Inhalt des bezeichneten Änderungseintrags ist ungeklärt" .unknown, .top, [])
  let contentsScope := Guard.all [target, content]
  let documents := f.document.map f.custodyRecord
  let documentDuty := match documents with
    | some doc => doc.retentionDuty
    | none => .fact "Konkretes tatsächlich eingereichtes Dokument ist festzustellen" .unknown [custodyAnalogySource]
  [⟨"amendment-needs-register-entry", [amendmentEntrySource], s,
    "Der Satzungsänderungsbeschluss bedarf für die Wirksamkeit der Änderung der Registereintragung.", scope, none⟩,
   ⟨"charter-amendment-effective", [amendmentEntrySource], s,
    "Die Satzungsänderung ist im geprüften Ausschnitt ab der einschlägigen Registereintragung wirksam.",
    .all [scope, registered], recordedAt f.register⟩,
   ⟨"board-must-file-charter-amendment", [amendmentFilingSource], s,
    "Der Vorstand muss die konkrete Satzungsänderung zur Eintragung anmelden.", scope, none⟩,
   ⟨"amendment-filing-has-resolution-copy", [resolutionCopySource], s,
    "Die Anmeldung enthält die Abschrift des Änderungsbeschlusses.", .all [scope, filing, copy], none⟩,
   ⟨"amendment-filing-has-full-wording", [wordingSource], s,
    "Die Anmeldung enthält den vollständigen Wortlaut der Satzung.", .all [scope, filing, wording], none⟩,
   ⟨"changed-wording-matches-resolution", [changedWordingSource], s,
    "Die geänderten Bestimmungen im Wortlaut stimmen mit dem Änderungsbeschluss überein.",
    .all [scope, filing, wording, changed], none⟩,
   ⟨"unchanged-wording-matches-last-text", [unchangedWordingSource], s,
    "Die unveränderten Bestimmungen stimmen mit dem zuletzt eingereichten vollständigen Wortlaut überein.",
    .all [scope, filing, wording, unchanged], none⟩,
   ⟨"wording-includes-intervening-registered-changes", [interveningWordingSource], s,
    "Der Volltext berücksichtigt auch die zuvor ohne Volltext eingetragenen Änderungen.",
    .all [scope, filing, wording, priorNeeded, priorMatch], none⟩,
   ⟨"amendment-filing-has-refusal-ground", refusalSources, s,
    "Die Änderungsanmeldung trägt einen materiellen Zurückweisungsgrund in entsprechender Anwendung von § 60.",
    refusalGround, none⟩,
   ⟨"amendment-filing-must-be-refused-with-reasons", refusalSources, s,
    "Die Änderungsanmeldung ist bei festgestellter Verfahrensreife entsprechend § 60 begründet zurückzuweisen.",
    refusalDuty, none⟩,
   ⟨"court-issued-reasoned-amendment-refusal", refusalSources, s,
    "Ein gerichtlicher Beschluss mit Begründung zur Zurückweisung dieser Änderungsanmeldung liegt vor.",
    .all [identified, court, rawFiling, actualRefusal], f.refusal.map (·.order.atTime)⟩,
   ⟨"amendment-entry-content-rules-apply", [contentAnalogySource], s,
    "§ 64 ist auf die Registerangaben zu dieser Änderung entsprechend anzuwenden.",
    target, recordedAt f.register⟩,
   ⟨"amendment-entry-notice-matches-changes", [contentAnalogySource, concreteContentSource], s,
    "Die Eintragung nennt die geänderten Vorschriften und die Gegenstände ihrer Änderung.",
    .all [contentsScope, notices], recordedAt f.register⟩,
   ⟨"amendment-entry-contents-appropriate", [contentAnalogySource, concreteContentSource], s,
    "Die Eintragung enthält die für diese Änderung in entsprechender Anwendung von § 64 erforderlichen Angaben.",
    .all [contentsScope, notices, .all (fields.map (·.2))], recordedAt f.register⟩,
   ⟨"court-must-keep-amendment-documents", [custodyAnalogySource, documentSource], (documents.map (·.document)).getD s,
    "Das mit dieser Änderungsanmeldung eingereichte Schriftstück ist entsprechend § 66 aufzubewahren.", documentDuty, none⟩,
   ⟨"court-keeps-amendment-documents", [custodyAnalogySource, documentSource], (documents.map (·.document)).getD s,
    "Das bezeichnete Schriftstück befindet sich in gerichtlicher Aufbewahrung.",
    .all [documentDuty, .fact "Aufbewahrung des konkreten Schriftstücks nachgewiesen"
      ((documents.map (·.retainedByCourt)).getD .unknown) [custodyAnalogySource]], none⟩] ++
  fields.map fun (field, requirement) =>
    ⟨"amendment-entry-field-" ++ field.source, [contentAnalogySource, concreteContentSource, field.source], s,
      s!"Die für diese Änderung einzutragende Angabe ist zutreffend: {field.label}.",
      .all [contentsScope, requirement], recordedAt f.register⟩

private def actual (event : String) (time : Tick) : Occurrence := ⟨event, time, .yes⟩

private def only (event : α) : Record α := ⟨some event, .yes⟩

private def notRecorded : Record α := ⟨none, .yes⟩

private def doc : CourtDocument := {
  association := "Verein V", document := "Satzungsabschrift D", asOf := 40,
  filing := only (actual "Anmeldung" 20), filedWithApplication := .yes,
  atCompetentCourt := .yes, retainedByCourt := .yes }

private def board : BoardChange := {
  association := "Verein V", asOf := 40, change := actual "Vorstandswechsel" 10,
  concernsRegisteredBoard := .yes, appointmentByCourt := .no, boardFiled := .yes,
  filing := only (actual "Anmeldung des Vorstandswechsels" 12), changeCopyAttached := .yes }

private def trust : RelianceCase := {
  association := "Verein V", thirdParty := "Person D", asOf := 40, transaction := actual "Rechtsgeschäft mit D" 15,
  deviation := board.change, appearance := .boardMembers, priorAppearanceMatchesTransaction := .yes,
  inFactThirdParty := .yes, otherSideUsesOldBoardOrAuthority := .yes,
  register := .paper (only (actual "Registereintrag der Änderung" 12)), entryMatchesDeviation := .yes,
  actuallyKnows := .no, negligentIgnorance := .no }

private def courtCertificate : CertificateCase := {
  association := "Verein V", audience := "Behörde A", asOf := 40, addressedToAuthority := .yes,
  certificate := only (actual "Zeugnis aus dem Vereinsregister" 22), byCompetentCourt := .yes,
  certifiesBoardInRegister := .yes }

private def ledger : WordingLedger := {
  fullTextFiledAt := 4, lastFullText := [⟨"A", "Alt A"⟩, ⟨"B", "Alt B"⟩, ⟨"C", "Fortgeltender Text"⟩],
  interveningEntries := [⟨8, [⟨"B", some "B2"⟩]⟩, ⟨11, [⟨"B", some "B3"⟩]⟩],
  adoptedEdits := [⟨"A", some "Neu A"⟩], offeredFullText := [⟨"A", "Neu A"⟩, ⟨"B", "B3"⟩, ⟨"C", "Fortgeltender Text"⟩],
  currentComparisonComplete := .yes, historyComplete := .yes }

private def amendmentEntry : AmendmentEntryContents := {
  association := "Verein V", resolution := "Änderungsbeschluss zu A", resolutionAt := 17,
  entry := "Eintragung der Satzungsänderung", entryAt := 27,
  expectedNotices := [⟨"A", "Vereinsname"⟩], observedNotices := [⟨"A", "Vereinsname"⟩],
  expectedFields := [⟨.name, "Neuer Vereinsname"⟩], observedFields := [⟨.name, "Neuer Vereinsname"⟩],
  expectedScopeComplete := .yes, observedEntryComplete := .yes }

private def cureOrder : AssociationRegistration.CureOrder :=
  ⟨"Verein V", "Anmeldung der Satzungsänderung", 20, actual "Gerichtliche Bestimmung der Beseitigungsfrist" 29,
    .yes, .yes, some 35⟩

private def amendment : AmendmentCase := {
  association := "Verein V", asOf := 40, resolution := actual "Änderungsbeschluss zu A" 17,
  resolutionOtherwiseEffective := .yes, filing := only (actual "Anmeldung der Satzungsänderung" 20),
  filedByBoard := .yes, resolutionCopy := .yes, fullWordingAttached := .yes, wordingLedger := some ledger,
  atCompetentCourt := .yes, otherRefusalRequirements := .yes, cureTrack := .remediable (only cureOrder),
  register := .paper (only (actual "Eintragung der Satzungsänderung" 27)), entryMatchesAmendment := .yes,
  entryContents := some amendmentEntry,
  document := some ⟨"Verein V", "Abschrift der Satzungsänderung", "Anmeldung der Satzungsänderung", 20, .yes, .yes⟩ }

private def staleWording : AmendmentCase := { amendment with
  wordingLedger := some { ledger with offeredFullText := [⟨"A", "Neu A"⟩, ⟨"B", "B2"⟩, ⟨"C", "Fortgeltender Text"⟩] },
  register := .paper notRecorded }

private def wrongField : AmendmentCase := { amendment with
  entryContents := some { amendmentEntry with observedFields := [⟨.name, "Anderer Vereinsname"⟩] } }

private def wrongContentRecord : AmendmentCase := { amendment with
  entryContents := some { amendmentEntry with
    entryAt := 26, observedNotices := [⟨"X", "Fremde Bestimmung"⟩], observedFields := [] } }

private def unrelatedDocument : AmendmentCase := { amendment with
  document := amendment.document.map fun document => { document with association := "Anderer Verein" } }

private def refusalCase : AmendmentCase := { staleWording with
  refusal := some ⟨"Verein V", "Anmeldung der Satzungsänderung", 20, actual "Begründeter Beschluss" 37, .yes⟩ }

private def result (findings : List (Branch String)) (id : String) : Option Evidence :=
  (findings.find? fun b => b.id == id).map fun branch =>
    if branch.supported then .yes else if branch.guard.established false then .no else .unknown

private def timeOf (findings : List (Branch String)) (id : String) : Option Tick :=
  (findings.find? fun b => b.id == id && b.supported).bind (·.eventAt)

theorem custodyDutyRequiresActualSubmissionButNotAcceptance :
    result (documentRules doc) "court-must-keep-document" = some .yes ∧
    result (documentRules { doc with filedWithApplication := .no }) "court-must-keep-document" = some .no ∧
    result (documentRules { doc with retainedByCourt := .no }) "court-keeps-document" = some .no ∧
    result (amendmentRules { amendment with
      resolutionOtherwiseEffective := .no, register := .paper notRecorded })
      "court-must-keep-amendment-documents" = some .yes := by decide

theorem distinctBoardFilingAndExOfficioPaths :
    result (boardChangeRules board) "board-filed-change" = some .yes ∧
    result (boardChangeRules board) "copy-of-change-accompanies-filing" = some .yes ∧
    result (boardChangeRules { board with changeCopyAttached := .no }) "copy-of-change-accompanies-filing" = some .no ∧
    result (boardChangeRules { board with filing := only (actual "Anmeldung vor der Änderung" 9) })
      "board-filed-change" = some .no ∧
    result (boardChangeRules { board with appointmentByCourt := .yes, filing := notRecorded })
      "court-appointee-to-be-entered-ex-officio" = some .yes := by decide

theorem opposabilityUsesContemporaryEntryKnowledgeAndNegligence :
    result (relianceRules trust) "third-party-need-not-accept-deviation" = some .yes ∧
    result (relianceRules { trust with negligentIgnorance := .yes }) "deviation-opposable-to-this-third-party" = some .yes ∧
    result (relianceRules { trust with register := .paper notRecorded, actuallyKnows := .yes })
      "deviation-opposable-to-this-third-party" = some .yes ∧
    result (relianceRules { trust with register := .paper (only (actual "Spätere Eintragung" 16)), negligentIgnorance := .yes })
      "third-party-need-not-accept-deviation" = some .yes ∧
    result (relianceRules { trust with register := .unknown }) "third-party-need-not-accept-deviation" = some .yes ∧
    result (relianceRules { trust with negligentIgnorance := .unknown }) "third-party-need-not-accept-deviation" = some .unknown := by decide

theorem relianceExtendsOnlyToIndicatedRepresentationQuestions :
    result (relianceRules { trust with appearance := .scopeOfAuthority }) "third-party-need-not-accept-deviation" = some .yes ∧
    result (relianceRules { trust with appearance := .representationMode, actuallyKnows := .yes })
      "deviation-opposable-to-this-third-party" = some .yes ∧
    result (relianceRules { trust with appearance := .other }) "third-party-need-not-accept-deviation" = some .no ∧
    result (relianceRules { trust with inFactThirdParty := .no }) "third-party-need-not-accept-deviation" = some .no := by decide

theorem courtCertificateProofRequiresTheRelevantAuthorityAndEntry :
    result (certificateRules courtCertificate) "board-shown-by-matching-certificate" = some .yes ∧
    result (certificateRules { courtCertificate with addressedToAuthority := .no }) "board-shown-by-matching-certificate" = some .no ∧
    result (certificateRules { courtCertificate with certifiesBoardInRegister := .unknown })
      "board-shown-by-matching-certificate" = some .unknown := by decide

theorem charterEffectRequiresBothResolutionAndMatchingEntry :
    timeOf (amendmentRules amendment) "charter-amendment-effective" = some 27 ∧
    result (amendmentRules { amendment with asOf := 25 }) "charter-amendment-effective" = some .no ∧
    result (amendmentRules { amendment with resolutionOtherwiseEffective := .no }) "charter-amendment-effective" = some .no ∧
    result (amendmentRules { amendment with entryMatchesAmendment := .no }) "charter-amendment-effective" = some .no ∧
    result (amendmentRules { amendment with entryContents := none })
      "amendment-entry-content-rules-apply" = some .yes ∧
    result (amendmentRules { amendment with entryContents := none })
      "amendment-entry-contents-appropriate" = some .unknown ∧
    result (amendmentRules { amendment with register := .paper (only (actual "Eintragung vor Beschluss" 15)) })
      "charter-amendment-effective" = some .no := by decide

theorem amendmentEntryExaminesOnlyTheLocatedContent :
    result (amendmentRules amendment) "amendment-entry-contents-appropriate" = some .yes ∧
    result (amendmentRules amendment) ("amendment-entry-field-" ++ EntryField.seat.source) = none ∧
    result (amendmentRules wrongField) "amendment-entry-notice-matches-changes" = some .yes ∧
    result (amendmentRules wrongField) "amendment-entry-contents-appropriate" = some .no ∧
    result (amendmentRules wrongContentRecord) "amendment-entry-contents-appropriate" = some .unknown ∧
    result (amendmentRules { amendment with entryContents := some { amendmentEntry with observedNotices := [] } })
      "amendment-entry-notice-matches-changes" = some .no ∧
    result (amendmentRules { amendment with entryContents := some { amendmentEntry with
      observedNotices := [], observedEntryComplete := .unknown } })
      "amendment-entry-notice-matches-changes" = some .unknown := by decide

theorem refusalAndCustodyLookAtTheirOwnDocketAndTime :
    result (amendmentRules { refusalCase with asOf := 35 }) "amendment-filing-must-be-refused-with-reasons" = some .no ∧
    result (amendmentRules { refusalCase with asOf := 36 }) "amendment-filing-must-be-refused-with-reasons" = some .yes ∧
    result (amendmentRules { refusalCase with asOf := 36 }) "court-issued-reasoned-amendment-refusal" = some .no ∧
    timeOf (amendmentRules refusalCase) "court-issued-reasoned-amendment-refusal" = some 37 ∧
    result (amendmentRules { refusalCase with cureTrack := .remediable (only { cureOrder with association := "Fremd" }) })
      "amendment-filing-must-be-refused-with-reasons" = some .no ∧
    result (amendmentRules unrelatedDocument) "court-must-keep-amendment-documents" = some .unknown ∧
    result (amendmentRules refusalCase) "court-keeps-amendment-documents" = some .yes := by decide

theorem fullWordingUsesAllEarlierRegisteredEditsInOrder :
    result (amendmentRules amendment) "changed-wording-matches-resolution" = some .yes ∧
    result (amendmentRules amendment) "unchanged-wording-matches-last-text" = some .yes ∧
    result (amendmentRules amendment) "wording-includes-intervening-registered-changes" = some .yes ∧
    result (amendmentRules staleWording) "changed-wording-matches-resolution" = some .yes ∧
    result (amendmentRules staleWording) "wording-includes-intervening-registered-changes" = some .no ∧
    result (amendmentRules staleWording) "amendment-filing-has-refusal-ground" = some .yes ∧
    result (amendmentRules { staleWording with cureTrack := .remediable (only { cureOrder with lastPermittedCure := some 40 }) })
      "amendment-filing-must-be-refused-with-reasons" = some .no ∧
    result (amendmentRules { amendment with wordingLedger := some { ledger with historyComplete := .no } })
      "changed-wording-matches-resolution" = some .yes ∧
    result (amendmentRules { amendment with wordingLedger := some { ledger with historyComplete := .no } })
      "amendment-filing-has-refusal-ground" = some .unknown := by decide

private def demo (id description : String) (findings : List (Branch String)) (asOf : Tick := 40) : PackageCase :=
  { id := s!"arc-{id}", description, findings, asOf := some asOf }

def package : Package := {
  id := "association-register-changes", title := "Registeränderungen, Vertrauensschutz und Satzungswortlaut",
  cases := [
    demo "document" "Die eingereichte Satzungsabschrift wird vom zuständigen Amtsgericht aufbewahrt." (documentRules doc),
    demo "document-not-filed" "Das bezeichnete Dokument wurde ausdrücklich nicht mit der Anmeldung eingereicht."
      (documentRules { doc with filedWithApplication := .no }),
    demo "board" "Der Vorstand meldet die Vorstandsänderung an und fügt die Urkundenabschrift bei." (boardChangeRules board),
    demo "board-copy-missing" "Die Vorstandsänderung ist vom Vorstand angemeldet. Die passende Urkundenabschrift fehlt."
      (boardChangeRules { board with changeCopyAttached := .no }),
    demo "court-appointee" "Das Vorstandsmitglied ist gerichtlich bestellt worden. Eine Anmeldung des Vorstands ist ausgeschlossen."
      (boardChangeRules { board with appointmentByCourt := .yes, filing := notRecorded }),
    demo "innocent" "Der Vorstandswechsel ist eingetragen. Der Dritte kennt ihn bei dem Geschäft mit dem bisherigen Vorstand ohne Fahrlässigkeit nicht."
      (relianceRules trust),
    demo "negligent" "Der Vorstandswechsel ist rechtzeitig eingetragen und die Unkenntnis des Dritten ist fahrlässig."
      (relianceRules { trust with negligentIgnorance := .yes }),
    demo "actually-knows" "Die Änderung fehlt im Register. Der Dritte kennt sie bei Vertragsschluss."
      (relianceRules { trust with register := .paper notRecorded, actuallyKnows := .yes }),
    demo "later-entry" "Die Eintragung erfolgt erst nach dem Rechtsgeschäft. Bei diesem Geschäft fehlte trotz Fahrlässigkeit positive Kenntnis."
      (relianceRules { trust with register := .paper (only (actual "Spätere Eintragung" 16)), negligentIgnorance := .yes }),
    demo "open-register" "Der Registerstand ist offen. Fehlende Kenntnis und fehlende Fahrlässigkeit sind im geprüften Geschäft belegt."
      (relianceRules { trust with register := .unknown }),
    demo "open-fault" "Unkenntnis ist belegt. Ob sie fahrlässig war, ist ungeklärt."
      (relianceRules { trust with negligentIgnorance := .unknown }),
    demo "authority-scope" "Die eingetragene Bestimmung betrifft den Umfang der Vertretungsmacht. Der Dritte kennt sie ohne Fahrlässigkeit nicht."
      (relianceRules { trust with appearance := .scopeOfAuthority }),
    demo "authority-mode" "Die Bestimmung weicht von § 26 Abs. 2 Satz 1 ab. Der Dritte kennt sie beim Rechtsgeschäft."
      (relianceRules { trust with appearance := .representationMode, actuallyKnows := .yes }),
    demo "authority-reception" "Beurteilt wird allein die Empfangsvertretung nach § 26 Abs. 2 Satz 2."
      (relianceRules { trust with appearance := .other }),
    demo "certificate" "Der Behörde liegt ein zuständiges Amtsgerichtszeugnis über die für den Verein eingetragenen Vorstandsmitglieder vor."
      (certificateRules courtCertificate),
    demo "certificate-private" "Das Zeugnis wird einer Privatperson vorgelegt." (certificateRules { courtCertificate with addressedToAuthority := .no }),
    demo "amendment" "Eine wirksame Beschlussfassung, vollständiger Wortlaut, Änderungsabschrift und spätere Eintragung betreffen dieselbe Änderung."
      (amendmentRules amendment),
    demo "amendment-before-entry" "Der wirksame Beschluss und die Unterlagen liegen vor. Die zugehörige Eintragung wird erst nach der Bewertung wirksam."
      (amendmentRules { amendment with asOf := 25 }) 25,
    demo "amendment-invalid" "Die Änderung wurde eingetragen. Der zugrunde liegende Satzungsänderungsbeschluss ist ausdrücklich unwirksam."
      (amendmentRules { amendment with resolutionOtherwiseEffective := .no }),
    demo "amendment-copy-missing" "Die beantragte Satzungsänderung enthält keine Abschrift des Beschlusses und ist noch nicht eingetragen."
      (amendmentRules { amendment with resolutionCopy := .no, register := .paper notRecorded }),
    demo "amendment-text-missing" "Die Änderungsanmeldung enthält keinen vollständigen Satzungswortlaut."
      (amendmentRules { amendment with fullWordingAttached := .no, register := .paper notRecorded }),
    demo "amendment-stale" "Der zuletzt vollständige Text wurde durch zwei eingetragene Änderungen derselben Klausel fortgeschrieben. Die neue Fassung verwendet die vorletzte Änderung."
      (amendmentRules staleWording),
    demo "amendment-text-incomplete-record" "Die Akte lässt offen, ob die Registergeschichte des Satzungswortlauts vollständig erfasst ist."
      (amendmentRules { amendment with wordingLedger := some { ledger with historyComplete := .no } }),
    demo "amendment-refusal-not-ready" "Die vorletzte Klauselfassung ist ein materieller Mangel. Die notwendige Beseitigungsfrist ist noch nicht erfüllt."
      (amendmentRules { staleWording with cureTrack := .remediable (only { cureOrder with lastPermittedCure := some 40 }) }),
    demo "amendment-entry-content-open" "Die Änderung ist jedenfalls wirksam eingetragen. Die erforderlichen Inhaltsangaben im Register bleiben offen."
      (amendmentRules { amendment with entryContents := none }),
    demo "amendment-entry-wrong-field" "Änderung und Gegenstand sind richtig eingetragen. Der zugehörige neue Vereinsname ist falsch verzeichnet."
      (amendmentRules wrongField),
    demo "amendment-entry-other-docket" "Die vorgelegten Inhaltsangaben beziehen sich auf einen früheren Eintrag. Der Inhalt der einschlägigen Eintragung bleibt offen."
      (amendmentRules wrongContentRecord),
    demo "amendment-refusal-issued" "Die bis t35 laufende Beseitigungsfrist verstrich. Der Zurückweisungsbeschluss mit Gründen liegt bei t37 vor."
      (amendmentRules refusalCase),
    demo "amendment-document-other-association" "Die bezeichnete Abschrift gehört trotz desselben Aktenlabels zu einem anderen Verein."
      (amendmentRules unrelatedDocument)] }

end GermanLegalLean.BGB.AssociationRegisterChanges
