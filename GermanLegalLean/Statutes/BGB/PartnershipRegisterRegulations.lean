import GermanLegalLean.Statutes.BGB.Package

namespace GermanLegalLean.BGB.PartnershipRegisterRegulations

abbrev maintenanceSource := "bgb.707d.1.1.state-ordinance-electronic-register-maintenance"
abbrev applicationSource := "bgb.707d.1.1.state-ordinance-electronic-application"
abbrev submissionSource := "bgb.707d.1.1.state-ordinance-electronic-document-submission"
abbrev retentionSource := "bgb.707d.1.1.state-ordinance-electronic-document-retention"
abbrev federalReservationSource := "bgb.707d.1.1.corresponding-federal-regulation-excludes-state-competence"
abbrev transmissionSource := "bgb.707d.1.2.state-ordinance-transmission-details"
abbrev documentFormSource := "bgb.707d.1.2.state-ordinance-court-processable-document-form"
abbrev delegateTechnicalSource := "bgb.707d.1.3.delegation-of-technical-ordinance-power"
abbrev chooseSource := "bgb.707d.2.1.justice-administration-designates-access-system"
abbrev processSource := "bgb.707d.2.1.justice-administration-processes-electronic-access"
abbrev overrideSource := "bgb.707d.2.2.state-ordinance-may-change-access-responsibility"
abbrev delegateAccessSource := "bgb.707d.2.2.delegation-of-ordinance-power-to-change-access-responsibility"
abbrev sharedSource := "bgb.707d.2.3.states-can-designate-a-common-central-system"
abbrev stateAgreementSource := "bgb.707d.2.4.states-may-agree-to-transfer-processing-to-another-state"
abbrev companyAgreementSource := "bgb.707d.2.4.agreement-with-operator-may-transfer-processing-to-company-register"

private def fact (sources : List String) (text : String) (value : Evidence) : Guard :=
  .fact text value sources

private def gap (sources : List String) (text : String) : Guard :=
  fact sources text .unknown

private def checkedComplete (sources : List String) (text : String) (value : Evidence) : Guard :=
  fact sources text (if value == .no then .unknown else value)

private def emit (id subject outcome : String) (sources : List String) (guard : Guard)
    (time : Tick) : Branch String :=
  ⟨"707d-" ++ id, sources.eraseDups, subject, outcome, guard, if guard.established then some time else none⟩

inductive Land where
  | badenWuerttemberg | bavaria | berlin | brandenburg | bremen | hamburg | hesse
  | mecklenburgWesternPomerania | lowerSaxony | northRhineWestphalia | rhinelandPalatinate
  | saarland | saxony | saxonyAnhalt | schleswigHolstein | thuringia
  deriving BEq, Repr

def Land.label : Land → String
  | .badenWuerttemberg => "Baden-Württemberg"
  | .bavaria => "Bayern"
  | .berlin => "Berlin"
  | .brandenburg => "Brandenburg"
  | .bremen => "Bremen"
  | .hamburg => "Hamburg"
  | .hesse => "Hessen"
  | .mecklenburgWesternPomerania => "Mecklenburg-Vorpommern"
  | .lowerSaxony => "Niedersachsen"
  | .northRhineWestphalia => "Nordrhein-Westfalen"
  | .rhinelandPalatinate => "Rheinland-Pfalz"
  | .saarland => "Saarland"
  | .saxony => "Sachsen"
  | .saxonyAnhalt => "Sachsen-Anhalt"
  | .schleswigHolstein => "Schleswig-Holstein"
  | .thuringia => "Thüringen"

inductive TerritorialScope where
  | recordedLand (id : Land)
  | fictionalLand (id : String)
  deriving BEq, Repr

def TerritorialScope.name : TerritorialScope → String
  | .recordedLand l => l.label
  | .fictionalLand label => s!"Fiktives Land {label}"

def TerritorialScope.explicit : TerritorialScope → Bool
  | .recordedLand _ => true
  | .fictionalLand label => !label.isEmpty

structure Context where
  id : String
  legalAt : Tick
  pinnedBgbApplicable : Evidence := .unknown
  firstTimeInModelledVersion : Tick := 1704067200
  firstTimeAfterModelledVersion : Option Tick := none

def Context.applies (c : Context) (refs : List String) : Guard := .all [
  .check "Die geprüfte Rechtsfrage ist bezeichnet" !c.id.isEmpty,
  .check "Der geprüfte Zeitpunkt liegt im für diesen Fassungszweig festgestellten Zeitraum"
    (c.firstTimeInModelledVersion ≤ c.legalAt &&
      c.firstTimeAfterModelledVersion.all (fun ended => c.legalAt < ended)),
  fact refs "Anwendbarkeit der gepinnten BGB-Fassung im konkreten Ausschnitt und Zeitpunkt ist geprüft" c.pinnedBgbApplicable]

structure Period where
  first : Tick
  firstExcluded : Option Tick := none
  coveredByEnactmentAndTransitionalLaw : Evidence := .unknown
  deriving BEq, Repr

def Period.at (p : Period) (t : Tick) (refs : List String) : Guard := .all [
  .check "Thema wird im belegten Geltungsintervall betrachtet"
    (p.first ≤ t && p.firstExcluded.all (fun last => t < last)),
  fact refs "Konkreter Geltungsbeginn, gegebenenfalls Geltungsende und zeitliche Anwendbarkeit sind rechtlich bestimmt"
    p.coveredByEnactmentAndTransitionalLaw]

inductive Task where
  | designateSystem | processAccess
  deriving BEq, Repr

def Task.name : Task → String
  | .designateSystem => "Bestimmung des Abrufsystems"
  | .processAccess => "Abwicklung des elektronischen Abrufs"

inductive Field where
  | electronicMaintenance | electronicApplication | electronicSubmission | retention
  deriving BEq, Repr

def Field.source : Field → String
  | .electronicMaintenance => maintenanceSource
  | .electronicApplication => applicationSource
  | .electronicSubmission => submissionSource
  | .retention => retentionSource

def Field.name : Field → String
  | .electronicMaintenance => "Elektronische Registerführung"
  | .electronicApplication => "Elektronische Anmeldung"
  | .electronicSubmission => "Elektronische Dokumenteneinreichung"
  | .retention => "Aufbewahrung eingereichter Dokumente"

inductive Topic where
  | sheetPattern
  | recordingFields
  | electronicRegisterAndFolders
  | filingStatementOfPurpose
  | filingPartnerPriorEntry
  | submissionsTechnicalFormat
  | transmissionDetail (field : Field) (subject : String)
  | filingDetail (subject : String)
  | retentionOrdering
  | documentRetention (subject : String)
  | publicationSystem
  | systemForRetrieval
  | retrievalProcessing
  | substantiveCompanyLaw
  | unknown | disputed
  deriving BEq, Repr

def Topic.field : Topic → Option Field
  | .sheetPattern | .recordingFields | .electronicRegisterAndFolders => some .electronicMaintenance
  | .filingStatementOfPurpose | .filingPartnerPriorEntry | .filingDetail _ => some .electronicApplication
  | .submissionsTechnicalFormat => some .electronicSubmission
  | .transmissionDetail field _ => some field
  | .retentionOrdering | .documentRetention _ => some .retention
  | _ => none

def Topic.name : Topic → String
  | .sheetPattern => "Muster der elektronischen Registerblätter"
  | .recordingFields => "Inhalt der Spalten bei der Registerführung"
  | .electronicRegisterAndFolders => "Elektronische Führung von Register und Registerordnern"
  | .filingStatementOfPurpose => "Sollangabe des Gesellschaftsgegenstands in der Anmeldung"
  | .filingPartnerPriorEntry => "Voreintragung einer als Gesellschafterin einzutragenden GbR"
  | .submissionsTechnicalFormat => "Dokumentenform für elektronische Übermittlung an das Gericht"
  | .transmissionDetail f label => f.name ++ " · " ++ label
  | .filingDetail label => "Elektronische Anmeldung · " ++ label
  | .retentionOrdering => "Ordnung der im Registerordner abrufbaren Dokumente"
  | .documentRetention label => "Dokumentenaufbewahrung · " ++ label
  | .publicationSystem => "Registerrechtliche Bekanntmachung"
  | .systemForRetrieval => "Elektronisches System für den Abruf"
  | .retrievalProcessing => "Abwicklung der Abrufvorgänge"
  | .substantiveCompanyLaw => "Materielle Rechtsstellung oder Haftung der Gesellschafter"
  | .unknown => "Regelungsgegenstand offen"
  | .disputed => "Regelungsgegenstand streitig"

inductive Register where
  | partnership | commercial | cooperative | professionalPartnership | association | unknown | disputed
  deriving BEq, Repr

private def Register.indeterminate : Register → Bool
  | .unknown | .disputed => true
  | _ => false

private def Register.matches (r target : Register) (refs : List String) : Guard :=
  match r with
  | .unknown => gap refs "Die konkret betroffene Registerart ist bestimmt"
  | .disputed => fact refs "Die konkret betroffene Registerart ist streitig" .disputed
  | known => .check "Die konkret betroffene Registerart entspricht dem geprüften Register" (known == target)

inductive Authority where
  | government (land : TerritorialScope)
  | justiceAdministration (land : TerritorialScope)
  | competentAgency (land : TerritorialScope) (office : String)
  | federalJusticeMinistry
  | companyRegister (currentHolder : String)
  | privateHost (id : String)
  | unknown | disputed
  deriving BEq, Repr

def Authority.name : Authority → String
  | .government l => "Regierung " ++ l.name
  | .justiceAdministration l => "Justizverwaltung " ++ l.name
  | .competentAgency l id => l.name ++ " · " ++ id
  | .federalJusticeMinistry => "Bundesministerium der Justiz"
  | .companyRegister id => "Unternehmensregister · " ++ id
  | .privateHost id => "Technischer Betreiber · " ++ id
  | .unknown => "Stelle offen"
  | .disputed => "Stelle streitig"

inductive Basis where
  | stateTechnology | delegateTechnology | stateAccessChange | delegateAccessChange
  | federalRegisterProcedure
  | another (designation : String) | unknown | disputed
  deriving BEq, Repr

inductive Instrument where
  | ordinance | legislation | directive | technicalOperation | unknown | disputed
  deriving BEq, Repr

structure Regulation where
  id : String
  organ : Authority
  instrument : Instrument
  issuedAt : Tick
  period : Period
  citation : Basis
  contentPurposeAndExtentSupportThisUse : Evidence := .unknown
  issuedAndPublishedOrInScenarioEstablished : Evidence := .unknown
  deriving BEq, Repr

private def Regulation.asOrdinance (o : Regulation) (b : Basis) (refs : List String) : Guard :=
  match o.instrument,o.citation with
  | .disputed,_ | _,.disputed => fact refs "Rechtsform oder angegebene Grundlage der Verordnung ist streitig" .disputed
  | .unknown,_ | _,.unknown => gap refs "Rechtsform und in der Verordnung angegebene gesetzliche Grundlage sind bestimmt"
  | .legislation,_ => gap refs "Eigenständiger Landesgesetzesweg nach Art. 80 Abs. 4 GG liegt außerhalb dieses Verordnungsmodells"
  | .ordinance,cited => .all [
    .check "Die Verordnung nennt für diese konkrete Handlung genau die geprüfte Rechtsgrundlage" (cited == b),
    fact refs "Die benannte Ermächtigung deckt nach rechtlicher Prüfung Inhalt, Zweck und Ausmaß der konkret beurteilten Regelung"
      o.contentPurposeAndExtentSupportThisUse]
  | _,_ => .bottom

private def Regulation.promulgatedBy (o : Regulation) (t : Tick) (refs : List String) : Guard := .all [
  .check "Erlass und zeitlicher Geltungsbeginn der konkret identifizierten Verordnung sind chronologisch geordnet"
    (!o.id.isEmpty && o.issuedAt ≤ o.period.first && o.issuedAt ≤ t),
  fact refs "Erlass und Verkündung sind belegt oder in diesem ausdrücklich fiktiven Sachverhalt vorgegeben"
    o.issuedAndPublishedOrInScenarioEstablished,
  o.period.at t refs]

private def authorityIs (a required : Authority) (refs : List String) : Guard :=
  match a with
  | .unknown => gap refs "Zuständige erlassende oder handelnde Stelle ist identifiziert"
  | .disputed => fact refs "Erlassende oder handelnde Stelle ist streitig" .disputed
  | exact => .check "Die betroffene Stelle entspricht der gesetzlich bestimmten Rolle und dem konkreten Land" (exact == required)

inductive Power where
  | technology (fields : List Field)
  | access (tasks : List Task)
  deriving BEq, Repr

def Power.source : Power → String
  | .technology _ => delegateTechnicalSource
  | .access _ => delegateAccessSource

def Power.citation : Power → Basis
  | .technology _ => .delegateTechnology
  | .access _ => .delegateAccessChange

def Power.nonempty : Power → Bool
  | .technology fields => !fields.isEmpty && fields.eraseDups.length == fields.length
  | .access tasks => !tasks.isEmpty && tasks.eraseDups.length == tasks.length

structure Delegation where
  land : TerritorialScope
  recipient : Authority
  ordinance : Regulation
  scope : Power
  deriving Repr

def Delegation.effective (d : Delegation) (c : Context) : Guard :=
  let refs := [d.scope.source]
  .all [c.applies refs,({ c with legalAt := d.ordinance.issuedAt }).applies refs,
    .check "Land und die in der Übertragungsverordnung bezeichneten Befugnisse sind eindeutig und einzeln bestimmt"
      (d.land.explicit && d.scope.nonempty),
    authorityIs d.ordinance.organ (.government d.land) refs,
    authorityIs d.recipient (.justiceAdministration d.land) refs,
    d.ordinance.asOrdinance d.scope.citation refs,
    d.ordinance.promulgatedBy c.legalAt refs]

private def Delegation.controls (d : Delegation) (land : TerritorialScope) (o : Regulation)
    (admitted : Power → Bool) (c : Context) : Guard := .all [
  .check "Die Weiterübertragung betrifft dieses Land, den handelnden Normgeber und die konkrete Befugnis"
    (d.land == land && d.recipient == o.organ && admitted d.scope &&
      !d.ordinance.id.isEmpty && d.ordinance.id != o.id),
  d.effective { c with legalAt := o.issuedAt }]

def Delegation.finding (d : Delegation) (c : Context) : Branch String :=
  let label := match d.scope with
    | .technology _ => "technische Registerverordnung nach Absatz 1"
    | .access _ => "abweichende Abrufzuständigkeit nach Absatz 2"
  emit "authority-delegated-by-effective-state-ordinance" (d.land.name ++ " · " ++ d.ordinance.id ++ " · " ++ label)
    ("Die Landesregierung hat die konkret bezeichnete Verordnungsermächtigung zur Regelung der " ++ label ++
      " durch wirksame Rechtsverordnung auf die Landesjustizverwaltung übertragen.")
    [d.scope.source] (d.effective c) c.legalAt

private def stateOrgan (organ : Authority) (land : TerritorialScope) (o : Regulation)
    (d : Option Delegation) (admitted : Power → Bool) (c : Context) (refs : List String) : Guard :=
  match organ with
  | .government _ => authorityIs organ (.government land) refs
  | .justiceAdministration other => .all [
    .check "Justizverwaltung gehört zu dem für diese Regelung bezeichneten Land" (other == land),
    d.elim (gap refs "Wirksame zuständige und gegenstandsbezogene Weiterübertragung durch Rechtsverordnung ist nachgewiesen")
      (fun file => file.controls land o admitted c)]
  | .unknown => gap refs "Normgeber der Verordnung ist festgestellt"
  | .disputed => fact refs "Normgeber der Verordnung ist streitig" .disputed
  | _ => .bottom

inductive FederalMatter where
  | directGesRV (topic : Topic)
  | hrvByGesRV (topic : Topic)
  | assessedOther (topic : Topic) (citations : String)
  deriving BEq, Repr

def FederalMatter.topic : FederalMatter → Topic
  | .directGesRV t | .hrvByGesRV t | .assessedOther t _ => t

def FederalMatter.citation : FederalMatter → String
  | .directGesRV .sheetPattern => "GesRV § 2 Abs. 2 und Anlagen 1 bis 4"
  | .directGesRV .recordingFields => "GesRV § 4"
  | .directGesRV .filingStatementOfPurpose => "GesRV § 3 Abs. 1"
  | .directGesRV .filingPartnerPriorEntry => "GesRV § 3 Abs. 2"
  | .directGesRV .publicationSystem => "GesRV § 5 Satz 1"
  | .hrvByGesRV .electronicRegisterAndFolders => "GesRV § 1 Abs. 1 und HRV § 7"
  | .hrvByGesRV .retentionOrdering => "GesRV § 1 Abs. 1 und HRV § 9 Abs. 1"
  | .assessedOther _ reference => reference
  | _ => ""

structure FederalProvision where
  regulation : Regulation
  register : Register
  matter : FederalMatter
  bundesratAgreed : Evidence := .unknown
  exactLegalExtentVerified : Evidence := .unknown
  deriving Repr

def FederalProvision.archivedBase (f : FederalProvision) : Guard :=
  match f.matter with
  | .directGesRV _ | .hrvByGesRV _ =>
    .check "Der geprüfte GesRV-Verweis bezieht sich auf dieselbe am 1. Januar 2024 in Kraft getretene Bundesrechtsverordnung"
      (f.regulation.id == "GesRV 16.12.2022" && f.regulation.period.first == 1704067200)
  | .assessedOther .. => .top

def FederalProvision.effective (f : FederalProvision) (c : Context) : Guard :=
  let refs := [federalReservationSource]
  .all [c.applies refs,
    authorityIs f.regulation.organ .federalJusticeMinistry refs,
    f.regulation.asOrdinance .federalRegisterProcedure refs,
    f.regulation.promulgatedBy c.legalAt refs,f.archivedBase,
    fact refs "Die Bundesrechtsverordnung wurde hier mit der erforderlichen Zustimmung des Bundesrates erlassen"
      f.bundesratAgreed,
    f.register.matches .partnership refs,
    (if f.matter.citation.isEmpty then gap refs "Konkret einschlägige inhaltliche Fundstelle ist bestimmt" else .top),
    fact refs "Inhaltliche Reichweite und gegebenenfalls die begrenzte entsprechende Anwendung der HRV sind für diesen Ausschnitt rechtlich zugeordnet"
      f.exactLegalExtentVerified]

def FederalProvision.appliesTo (f : FederalProvision) (c : Context) (topic : Topic) : Guard :=
  let refs := [federalReservationSource]
  let comparison := match f.matter.topic with
    | .disputed => fact refs "Inhaltliche Zuordnung der möglicherweise entsprechenden Bundesregel ist streitig" .disputed
    | .unknown => gap refs "Inhaltliche Zuordnung der möglicherweise entsprechenden Bundesregel ist offen"
    | known => .check "Die Bundesvorschrift regelt dieselbe Teilmaterie wie die konkrete Landesregelung" (known == topic)
  .all [comparison,f.effective c]

structure DatedFederalAbsence where
  assessedAt : Tick
  topic : Topic
  absenceEstablishedAfterFullReview : Evidence := .unknown
  deriving Repr

structure FederalReview where
  provisions : List FederalProvision
  topic : Topic
  assessedAt : Tick
  completeReviewProvesNoCorrespondingProvision : Evidence := .unknown
  otherAbsenceFindings : List DatedFederalAbsence := []

def FederalReview.atTime (b : FederalReview) (when : Tick) : FederalReview :=
  if b.assessedAt == when then b
  else
    let reviewed := b.otherAbsenceFindings.filter (fun item => item.topic == b.topic && item.assessedAt == when)
    let absence := match reviewed with
      | [v] => v.absenceEstablishedAfterFullReview
      | [] => .unknown
      | _ => .disputed
    { b with assessedAt := when, completeReviewProvesNoCorrespondingProvision := absence }

def FederalReview.covered (b : FederalReview) (c : Context) (topic : Topic) : Guard :=
  let refs := [federalReservationSource]
  if b.topic != topic || b.assessedAt != c.legalAt then
    gap refs "Bundesvorschriften und Verweisungen sind für genau dieselbe Teilmaterie und ihren Geltungszeitpunkt geprüft"
  else
    let coverage := .any (b.provisions.map (·.appliesTo c topic))
    let absence := checkedComplete refs
      "Die vollständige quellenbezogene Prüfung für diesen Ausschnitt und Zeitpunkt hat keine entsprechende geltende Bundesvorschrift ergeben"
      b.completeReviewProvesNoCorrespondingProvision
    if coverage.established && absence.established then
      fact refs "Die geltende entsprechende Bundesvorschrift widerspricht der bestätigten Fehlanzeige derselben Teilmaterie" .disputed
    else .any [coverage, .deny absence]

inductive Technique where
  | detailedRegisterOperation
  | transmissionDetail
  | documentEncoding (formats : List String)
  | unknown | disputed
  deriving Repr

structure Proposal where
  land : TerritorialScope
  register : Register
  topic : Topic
  ordinance : Regulation
  delegation : Option Delegation := none
  technique : Technique
  expectedFitnessForCourtProcessing : Evidence := .unknown
  concernsElectronicProcedureWithinTechnicalExtent : Evidence := .unknown
  deriving Repr

def Proposal.technicalKind (p : Proposal) : Guard :=
  let s := (p.topic.field.map Field.source).getD federalReservationSource
  match p.topic,p.technique with
  | .disputed,_ | _,.disputed => fact [s] "Einordnung der konkreten technischen Regelung ist streitig" .disputed
  | .unknown,_ | _,.unknown => gap [s] "Der konkret geregelte technische Gegenstand ist eingeordnet"
  | .transmissionDetail _ subject,.transmissionDetail =>
    .check "Zu regelnder Ausschnitt der Datenübermittlung ist bezeichnet" !subject.isEmpty
  | .submissionsTechnicalFormat,.documentEncoding formats =>
    .all [.check "Die zu übermittelnden Formate sind eindeutig bezeichnet"
        (!formats.isEmpty && formats.all (!·.isEmpty) && formats.eraseDups.length == formats.length),
      fact [documentFormSource] "Die konkrete elektronische Dokumentenform dient der Eignung zur gerichtlichen Bearbeitung"
        p.expectedFitnessForCourtProcessing]
  | .filingDetail subject,.detailedRegisterOperation | .documentRetention subject,.detailedRegisterOperation =>
    .check "Konkret geregelter Ausschnitt der elektronischen Anmeldung oder Aufbewahrung ist bezeichnet" !subject.isEmpty
  | .transmissionDetail ..,_ | .submissionsTechnicalFormat,_ => .bottom
  | topic,.detailedRegisterOperation => .check "Die konkrete technische Regelung gehört zu einer gesetzlich eröffneten Teilmaterie" topic.field.isSome
  | _,_ => .bottom

def Proposal.federalBarrier (p : Proposal) (c : Context) (f : FederalReview) : Guard := .all [
  c.applies [federalReservationSource],
  .check "Land der geprüften Gesellschaftsregistersache ist bezeichnet" p.land.explicit,
  p.register.matches .partnership [federalReservationSource],
  f.covered c p.topic]

def Proposal.federalBarrierAtIssuance (p : Proposal) (c : Context) (f : FederalReview) : Guard :=
  p.federalBarrier { c with legalAt := p.ordinance.issuedAt } (f.atTime p.ordinance.issuedAt)

def Proposal.authorized (p : Proposal) (c : Context) (f : FederalReview) : Guard :=
  let s := (p.topic.field.map Field.source).getD federalReservationSource
  .all [c.applies [s],({ c with legalAt := p.ordinance.issuedAt }).applies [s],
    .check "Ein konkretes Land ist bezeichnet" p.land.explicit,
    p.register.matches .partnership [s],
    p.ordinance.asOrdinance .stateTechnology [s],
    p.ordinance.promulgatedBy c.legalAt [s],
    p.technicalKind,
    fact [s] "Die Regelung konkretisiert in genau diesem Umfang das elektronische Verfahren"
      p.concernsElectronicProcedureWithinTechnicalExtent,
    (match p.topic with
     | .disputed => fact [s] "Der Gegenstand der erforderlichen Verordnungsermächtigung ist streitig" .disputed
     | .unknown => gap [s] "Der Gegenstand der erforderlichen Verordnungsermächtigung ist bestimmt"
     | _ => stateOrgan p.ordinance.organ p.land p.ordinance p.delegation
         (fun power => match power,p.topic.field with
           | .technology fields,some exact => fields.contains exact
           | _,_ => false) c [s]),
    .deny (p.federalBarrierAtIssuance c f),
    .deny (p.federalBarrier c f)]

def Proposal.findings (p : Proposal) (c : Context) (f : FederalReview) : List (Branch String) :=
  let s := (p.topic.field.map Field.source).getD federalReservationSource
  let subject := p.land.name ++ " · " ++ p.ordinance.id ++ " · " ++ p.topic.name
  let allowed := p.authorized c f
  let matched := f.provisions.filter (fun row => (row.appliesTo c p.topic).established)
  let limits := String.intercalate ", " (matched.map (·.matter.citation))
  [emit "federal-rule-occupies-the-exact-matter" subject
      (if limits.isEmpty then "Für dieselbe Teilmaterie ist die entsprechende Bundesvorschrift zu prüfen."
       else "Die Teilmaterie ist durch " ++ limits ++ " bundesrechtlich geregelt.")
      [federalReservationSource] (p.federalBarrier c f) c.legalAt,
   emit "federal-rule-occupied-the-exact-matter-at-issuance" subject
      "Beim Erlass der konkret beurteilten Landesverordnung war dieselbe Teilmaterie bereits durch eine entsprechende geltende Bundesvorschrift geregelt."
      [federalReservationSource] (p.federalBarrierAtIssuance c f) p.ordinance.issuedAt,
   emit "state-technical-ordinance-authorized-in-the-exact-scope" subject
      "Die konkret bezeichnete Landesverordnung liegt für diese elektronische Teilmaterie im ausgewerteten Ermächtigungsbereich des Absatzes 1."
      [s,federalReservationSource] allowed c.legalAt] ++
  (match p.technique with
   | .transmissionDetail => [emit "regulates-exact-data-transmission-detail" subject
       "Das konkret bezeichnete Detail der Datenübermittlung liegt im ausgewerteten Landesermächtigungsbereich."
       [transmissionSource] allowed c.legalAt]
   | .documentEncoding _ => [emit "regulates-court-processable-electronic-document-form" subject
       "Die genau bezeichnete zur gerichtlichen Bearbeitung geeignete Dokumentenform liegt im ausgewerteten Landesermächtigungsbereich."
       [documentFormSource] allowed c.legalAt]
   | _ => [])

inductive Column where
  | sequence | societyIdentity | representatives | formAndEvents | dateAndRemarks
  deriving BEq, Repr

def Column.name : Column → String
  | .sequence => "laufende Eintragsnummer"
  | .societyIdentity => "Name, Sitz, Anschrift und Zweigniederlassungen"
  | .representatives => "Vertretungsregelung, Gesellschafter und Liquidatoren"
  | .formAndEvents => "Rechtsform und sonstige Rechtsverhältnisse"
  | .dateAndRemarks => "Eintragungstag und Bemerkungen"

def federalColumns : List Column :=
  [.sequence,.societyIdentity,.representatives,.formAndEvents,.dateAndRemarks]

structure PresentedLayout where
  ordinance : String
  land : TerritorialScope
  columns : List Column
  completeLayoutVerified : Evidence := .unknown
  deriving Repr

def PresentedLayout.missingColumns (l : PresentedLayout) : List Column :=
  federalColumns.filter (fun there => !l.columns.contains there)

def PresentedLayout.exactlyCompared (l : PresentedLayout) (p : Proposal) (c : Context)
    (f : FederalReview) : Guard :=
  let refs := [federalReservationSource,maintenanceSource]
  .all [.check "Die vorgelegte Einteilung ist Teil der konkret geprüften Landesregelung über Registermuster"
           (p.topic == .sheetPattern && l.ordinance == p.ordinance.id && l.land == p.land),
    checkedComplete refs "Die tatsächlich vom Entwurf vorgesehene Folge aller Spalten ist vollständig erfasst" l.completeLayoutVerified,
    .any (f.provisions.filter (fun row => row.matter == .directGesRV .sheetPattern)
      |>.map (·.appliesTo c .sheetPattern)),
    p.federalBarrier c f]

def PresentedLayout.finding (l : PresentedLayout) (p : Proposal) (c : Context)
    (f : FederalReview) : Branch String :=
  let difference := .all [l.exactlyCompared p c f,
    .check "Mindestens eine nach der Bundesverordnung vorgeschriebene Spalte fehlt" !l.missingColumns.isEmpty]
  let required := String.intercalate ", " (l.missingColumns.map Column.name)
  emit "proposed-pattern-omits-required-federal-columns" (p.land.name ++ " · " ++ p.ordinance.id)
    (if difference.established then "Im geprüften Landesmuster fehlen die bundesrechtlich vorgeschriebenen Spalten für " ++ required ++ "."
     else "Der Aufbau des konkret vorgelegten Registermusters wird mit den bundesrechtlich vorgeschriebenen Spalten verglichen.")
    [maintenanceSource,federalReservationSource] difference c.legalAt

inductive SystemUse where
  | electronicAccess | statutoryPublication | unknown | disputed
  deriving BEq, Repr

structure System where
  id : String
  use : SystemUse
  deriving BEq, Repr

def System.retrieval (system : System) (refs : List String) : Guard := .all [
  .check "Das bestimmte Informations- und Kommunikationssystem ist bezeichnet" !system.id.isEmpty,
  match system.use with
  | .electronicAccess => .top
  | .statutoryPublication => .bottom
  | .unknown => gap refs "Tatsächliche Funktion als Abrufsystem ist bestimmt"
  | .disputed => fact refs "Die Funktion des konkret bezeichneten Systems ist streitig" .disputed]

private def belongsToLand (a : Authority) (land : TerritorialScope) (refs : List String) : Guard :=
  match a with
  | .government state | .justiceAdministration state => .check "Handelnde Staatsstelle gehört zum genau bezeichneten Land" (state == land)
  | .competentAgency state id => .check "Bezeichnete Aufgabenstelle gehört zum genau bezeichneten Land"
      (state == land && !id.isEmpty)
  | .unknown => gap refs "Geprüfte Stelle des Landes ist genau bezeichnet"
  | .disputed => fact refs "Zuordnung der bezeichneten Stelle zum Land ist streitig" .disputed
  | _ => .bottom

structure AccessContext where
  context : Context
  land : TerritorialScope
  registry : Register

def AccessContext.bound (d : AccessContext) (refs : List String) : Guard := .all [
  d.context.applies refs,
  .check "Geprüfte Organisation betrifft ein bestimmtes Land" d.land.explicit,
  d.registry.matches .partnership refs]

def AccessContext.defaultAuthority (d : AccessContext) : Authority := .justiceAdministration d.land

def AccessContext.defaultFinding (d : AccessContext) (task : Task) : Branch String :=
  let s := match task with
    | .designateSystem => chooseSource
    | .processAccess => processSource
  emit "statutory-starting-point-for-access-responsibility" (d.land.name ++ " · " ++ task.name)
    ("Das Gesetz ordnet der Landesjustizverwaltung grundsätzlich die folgende Registeraufgabe zu. Geprüft wird die " ++ task.name ++ ".")
    [s] (d.bound [s]) d.context.legalAt

structure ResponsibilityChange where
  land : TerritorialScope
  registry : Register
  task : Task
  ordinance : Regulation
  nominated : Authority
  delegation : Option Delegation := none
  actualDesignatedScopeIsEstablished : Evidence := .unknown
  deriving Repr

def ResponsibilityChange.effective (r : ResponsibilityChange) (d : AccessContext) : Guard :=
  let refs := [overrideSource]
  .all [d.bound refs,({ d.context with legalAt := r.ordinance.issuedAt }).applies refs,
    .check "Abweichende Anordnung gehört zum konkret geprüften Land und zu einer anderen als der gesetzlichen Ausgangsstelle"
      (r.land == d.land && r.nominated != d.defaultAuthority),
    r.registry.matches d.registry refs,
    r.ordinance.asOrdinance .stateAccessChange refs,
    r.ordinance.promulgatedBy d.context.legalAt refs,
    stateOrgan r.ordinance.organ r.land r.ordinance r.delegation
      (fun power => match power with | .access tasks => tasks.contains r.task | _ => false) d.context refs,
    belongsToLand r.nominated r.land refs,
    fact refs "Die Rechtsverordnung hat die genau bezeichnete alternative Aufgabenzuständigkeit im geprüften Umfang angeordnet"
      r.actualDesignatedScopeIsEstablished]

def ResponsibilityChange.finding (r : ResponsibilityChange) (d : AccessContext) : Branch String :=
  emit "ordinance-changes-the-exact-domestic-access-responsibility"
    (r.land.name ++ " · " ++ r.task.name ++ " · " ++ r.nominated.name ++ " · " ++ r.ordinance.id)
    "Die wirksame Landesverordnung ordnet die genau bestimmte Aufgabe der konkret benannten Stelle zu."
    [overrideSource] (r.effective d) d.context.legalAt

structure ResponsibilityReview where
  access : AccessContext
  currentOrdinances : List ResponsibilityChange
  assessedTasks : List Task
  assessmentSpan : Period
  completeSearchForAssessedTasks : Evidence := .unknown

def ResponsibilityReview.sameScope (r : ResponsibilityReview) (task : Task) : List ResponsibilityChange :=
  r.currentOrdinances.filter (fun c =>
    c.land == r.access.land && c.task == task && (c.registry == r.access.registry || c.registry.indeterminate))

def ResponsibilityReview.conflicting (r : ResponsibilityReview) (task : Task) : Bool :=
  (((r.sameScope task).filter (fun c => (c.effective r.access).established)).map (·.nominated)).eraseDups.length > 1

def ResponsibilityReview.competent (r : ResponsibilityReview) (task : Task) (office : Authority) : Guard :=
  let source := match task with
    | .designateSystem => chooseSource
    | .processAccess => processSource
  let refs := [source,overrideSource]
  let exact := r.sameScope task
  let other := exact.filter (·.nominated != office)
  let own := exact.filter (·.nominated == office)
  let defaultCase := .all [authorityIs office r.access.defaultAuthority refs,
    .deny (.any (exact.map (·.effective r.access)))]
  .all [r.access.bound refs,
    if r.conflicting task then fact refs
      "Mehrere für dieselbe Aufgabe wirksam belegte Verordnungen weisen unterschiedlichen Stellen die Zuständigkeit zu" .disputed
    else .all [
      (if r.assessedTasks.contains task then .top
       else gap refs "Abweichende Landesverordnungen sind für genau diese Aufgabe geprüft"),
      r.assessmentSpan.at r.access.context.legalAt refs,
      checkedComplete refs "Die für diese Aufgabe und Zeit geprüften abweichenden Landesverordnungen sind vollständig erfasst"
        r.completeSearchForAssessedTasks,
      .deny (.any (other.map (·.effective r.access))),
      .any (defaultCase :: own.map (·.effective r.access))]]

def ResponsibilityReview.finding (r : ResponsibilityReview) (task : Task) (office : Authority) : Branch String :=
  let s := match task with
    | .designateSystem => chooseSource
    | .processAccess => processSource
  emit "determines-domestic-office-for-the-exact-task" (r.access.land.name ++ " · " ++ task.name ++ " · " ++ office.name)
    "Nach den landesrechtlichen Zuständigkeitsregeln des § 707d Abs. 2 Sätze 1 und 2 ist diese Stelle für die bezeichnete Abrufaufgabe zuständig."
    [s,overrideSource] (r.competent task office) r.access.context.legalAt

structure SystemDesignation where
  land : TerritorialScope
  authority : Authority
  system : System
  actId : String
  determinedAt : Tick
  legalEffect : Period
  itWasActuallyDesignated : Evidence := .unknown
  equipmentAndAccessTestPassed : Evidence := .unknown

def SystemDesignation.established (x : SystemDesignation) (r : ResponsibilityReview) : Guard :=
  let onDesignation := { r with access.context.legalAt := x.determinedAt }
  .all [
  .check "Festlegung des Abrufsystems betrifft dieses Land und liegt vor Beginn der bezeichneten Wirkung"
    (x.land == r.access.land && !x.actId.isEmpty && x.determinedAt ≤ x.legalEffect.first),
  r.access.bound [chooseSource],
  onDesignation.competent .designateSystem x.authority,x.system.retrieval [chooseSource],
  x.legalEffect.at r.access.context.legalAt [chooseSource],
  fact [chooseSource] "Die zuständige Stelle hat das genau bezeichnete Abrufsystem tatsächlich festgelegt"
    x.itWasActuallyDesignated]

def SystemDesignation.technicalReady (x : SystemDesignation) : Guard := .all [
  x.system.retrieval [],
  fact [] "Die technische Funktionsprüfung dieses genau bezeichneten Abrufsystems ist im Fall bestanden"
    x.equipmentAndAccessTestPassed]

def SystemDesignation.findings (x : SystemDesignation) (r : ResponsibilityReview) : List (Branch String) :=
  let subject := x.land.name ++ " · " ++ x.system.id ++ " · " ++ x.authority.name
  [emit "lawfully-designated-retrieval-system" subject
     "Die zuständige Stelle hat das konkret bezeichnete Informations- und Kommunikationssystem zum elektronischen Abruf bestimmt."
     [chooseSource,overrideSource] (x.established r) x.determinedAt,
   emit "technical-pilot-worked" subject
     "Die dafür gesondert erfasste technische Prüfung des bezeichneten Abrufsystems ist bestanden."
     [] x.technicalReady r.access.context.legalAt]

structure LandChoice where
  land : TerritorialScope
  authority : Authority
  system : System
  decisionAt : Tick
  validRepresentationAndConsent : Evidence := .unknown
  deriving Repr

def LandChoice.agrees (a : LandChoice) (system : System) (effectiveAt : Tick) (refs : List String) : Guard := .all [
  .check "Die Entscheidung betrifft dasselbe gemeinsame System und liegt bei Beginn der gemeinsamen Festlegung bereits vor"
    (a.land.explicit && a.system == system && a.decisionAt ≤ effectiveAt),
  belongsToLand a.authority a.land refs,
  fact refs "Das konkret beteiligte Land hat durch seine dazu befugte Stelle das bezeichnete gemeinsame System mitbestimmt"
    a.validRepresentationAndConsent]

structure CentralSystem where
  id : String
  system : System
  choices : List LandChoice
  enteredIntoEffect : Period
  participantsCompletelyIdentified : Evidence := .unknown
  deriving Repr

def CentralSystem.sharedAt (s : CentralSystem) (d : AccessContext) : Guard :=
  let refs := [sharedSource]
  let participating := s.choices.map (·.land)
  .all [d.bound refs,s.system.retrieval refs,
    .check "Ein gemeinsames System ist von mindestens zwei verschiedenen Ländern für diesen Ausschnitt bestimmt"
      (!s.id.isEmpty && participating.length ≥ 2 && participating.eraseDups.length == participating.length),
    checkedComplete refs "Die mitbestimmenden Länder sind für die bezeichnete gemeinsame Festlegung vollständig erfasst"
      s.participantsCompletelyIdentified,
    .check "Das im konkreten Fall geprüfte Land ist an genau diesem gemeinsamen Abrufsystem beteiligt"
      (participating.contains d.land),
    s.enteredIntoEffect.at d.context.legalAt refs,
    .all (s.choices.map (·.agrees s.system s.enteredIntoEffect.first refs))]

def CentralSystem.finding (s : CentralSystem) (d : AccessContext) : Branch String :=
  emit "states-designate-the-same-central-electronic-access-system"
    (d.land.name ++ " · " ++ s.system.id ++ " · " ++ s.id)
    "Das geprüfte Land und weitere beteiligte Länder haben dasselbe länderübergreifende zentrale Abrufsystem bestimmt."
    [sharedSource] (s.sharedAt d) d.context.legalAt

structure LandAssent where
  land : TerritorialScope
  representative : Authority
  namedAgreement : String
  assentedAt : Tick
  landBecameABoundParty : Evidence := .unknown
  deriving Repr

def LandAssent.establishedFor (s : LandAssent) (document : String) (land : TerritorialScope)
    (effectAt : Tick) (refs : List String) : Guard := .all [
  .check "Zustimmung ist diesem Land, derselben Vereinbarung und ihrem Wirkungsbeginn zugeordnet"
    (s.land == land && land.explicit && !document.isEmpty && s.namedAgreement == document && s.assentedAt <= effectAt),
  belongsToLand s.representative land refs,
  fact refs "Die hierzu befugte Stelle hat für das bezeichnete Land an der Vereinbarung rechtlich wirksam mitgewirkt"
    s.landBecameABoundParty]

structure InterStateAgreement where
  id : String
  source : TerritorialScope
  other : TerritorialScope
  sourceParty : LandAssent
  otherParty : LandAssent
  recipient : Authority
  scope : Task
  effect : Period
  recipientIsCompetentForTheAgreedProcessing : Evidence := .unknown
  deriving Repr

def InterStateAgreement.transfer (a : InterStateAgreement) (d : AccessContext) : Guard :=
  let refs := [stateAgreementSource]
  .all [d.bound refs,
    .check "Es geht um die Abwicklungsaufgaben des konkret bezeichneten Landes und ein anderes Land"
      (a.source == d.land && a.source != a.other && a.scope == .processAccess),
    a.sourceParty.establishedFor a.id a.source a.effect.first refs,
    a.otherParty.establishedFor a.id a.other a.effect.first refs,
    a.effect.at d.context.legalAt refs,belongsToLand a.recipient a.other refs,
    fact refs "Die bezeichnete Stelle des anderen Landes ist für die in der Vereinbarung erfasste Abwicklung zuständig"
      a.recipientIsCompetentForTheAgreedProcessing]

def InterStateAgreement.finding (a : InterStateAgreement) (d : AccessContext) : Branch String :=
  emit "two-states-agree-on-transfer-of-specific-access-processing"
    (a.source.name ++ " · " ++ a.other.name ++ " · " ++ a.recipient.name ++ " · " ++ a.id)
    "Diese Ländervereinbarung erfüllt die Voraussetzungen für die Übertragung der konkreten elektronischen Abrufabwicklung an die zuständige Stelle des anderen Landes."
    [stateAgreementSource] (a.transfer d) d.context.legalAt

structure CompanyRegisterAgreement where
  id : String
  source : TerritorialScope
  sourceParty : LandAssent
  operator : Authority
  operatorInSignedAgreement : String
  operatorAgreedAt : Tick
  scope : Task
  effect : Period
  actuallyTheOperatorOfTheCompanyRegister : Evidence := .unknown
  operatorHasValidlyAgreedToTheIdentifiedTransfer : Evidence := .unknown
  deriving Repr

def CompanyRegisterAgreement.transfer (a : CompanyRegisterAgreement) (d : AccessContext) : Guard :=
  let refs := [companyAgreementSource]
  .all [d.bound refs,
    .check "Die konkret vertraglich vorzunehmende Übertragung erfasst nur die Abwicklung des Abrufs für dieses Land"
      (a.source == d.land && a.scope == .processAccess),
    a.sourceParty.establishedFor a.id a.source a.effect.first refs,
    a.effect.at d.context.legalAt refs,
    (match a.operator with
     | .companyRegister officialHolder => .all [
       .check "Der in der konkreten Vereinbarung beteiligte Betreiber stimmt mit dem Betreiber des Unternehmensregisters überein"
         (!officialHolder.isEmpty && officialHolder == a.operatorInSignedAgreement && a.operatorAgreedAt ≤ a.effect.first),
       fact refs "Die identifizierte Person war tatsächlich Betreiber des Unternehmensregisters"
         a.actuallyTheOperatorOfTheCompanyRegister]
     | .unknown => gap refs "Betreiber des Unternehmensregisters und Mitwirkung an der konkreten Vereinbarung sind festgestellt"
     | .disputed => fact refs "Zuständiger Betreiber oder dessen Mitwirkung ist streitig" .disputed
     | _ => .bottom),
    fact refs "Genau der festgestellte Betreiber hat der Übertragung dieser Aufgabe in der bezeichneten Vereinbarung zugestimmt"
      a.operatorHasValidlyAgreedToTheIdentifiedTransfer]

def CompanyRegisterAgreement.finding (a : CompanyRegisterAgreement) (d : AccessContext) : Branch String :=
  emit "state-agrees-with-company-register-operator-on-transfer-of-access-processing"
    (d.land.name ++ " · " ++ a.operator.name ++ " · " ++ a.id)
    "Die konkrete Vereinbarung mit dem Betreiber erfüllt die Voraussetzungen für die Übertragung der bezeichneten Abrufabwicklung auf das Unternehmensregister."
    [companyAgreementSource] (a.transfer d) d.context.legalAt

inductive ProcessingAgreement where
  | interState (agreement : InterStateAgreement)
  | companyRegister (agreement : CompanyRegisterAgreement)

def ProcessingAgreement.recipient : ProcessingAgreement → Authority
  | .interState a => a.recipient
  | .companyRegister a => a.operator

def ProcessingAgreement.origin : ProcessingAgreement → TerritorialScope
  | .interState a => a.source
  | .companyRegister a => a.source

def ProcessingAgreement.transfer (p : ProcessingAgreement) (d : AccessContext) : Guard :=
  match p with
  | .interState a => a.transfer d
  | .companyRegister a => a.transfer d

structure ProcessingReview where
  access : AccessContext
  agreements : List ProcessingAgreement
  coverage : Period
  allRelevantAgreementsReviewed : Evidence := .unknown

def ProcessingReview.conflicting (p : ProcessingReview) : Bool :=
  let certified := p.agreements.filter (fun a => (a.transfer p.access).established)
  (certified.map ProcessingAgreement.recipient).eraseDups.length > 1

def ProcessingReview.transferredTo (p : ProcessingReview) (target : Authority) : Guard :=
  let refs := [stateAgreementSource,companyAgreementSource]
  let sameLand := p.agreements.filter (fun a => a.origin == p.access.land)
  .all [p.access.bound refs,p.coverage.at p.access.context.legalAt refs,
    if p.conflicting then fact refs
      "Zwei wirksam belegte Vereinbarungen übertragen dieselbe Abwicklung auf verschiedene Stellen. Die Rechtslage zwischen den Vereinbarungen ist offen."
      .disputed
    else .all [
      checkedComplete refs "Die anwendbaren Vereinbarungen für dieselbe Abwicklung, dasselbe Land und denselben Zeitraum sind vollständig geprüft"
        p.allRelevantAgreementsReviewed,
      .deny (.any ((sameLand.filter (·.recipient != target)).map (·.transfer p.access))),
      .any ((sameLand.filter (·.recipient == target)).map (·.transfer p.access))]]

def ProcessingReview.finding (p : ProcessingReview) (target : Authority) : Branch String :=
  emit "actual-processing-assignment-after-review-of-current-agreements"
    (p.access.land.name ++ " · " ++ target.name)
    "Die geprüfte elektronische Abrufabwicklung ist nach den einschlägigen Vereinbarungen der genau bezeichneten Stelle übertragen."
    [stateAgreementSource,companyAgreementSource] (p.transferredTo target) p.access.context.legalAt

theorem competentTechnicalOrdinanceExcludesPositivelyCoveredFederalMatter
    (p : Proposal) (c : Context) (f : FederalReview) (h : (p.authorized c f).Holds true) :
    (p.federalBarrier c f).Holds false := by
  exact h.2.2.2.2.2.2.2.2.2.2

private theorem polaritiesAreExclusive (g : Guard) : g.Holds true → g.Holds false → False := by
  induction g with
  | atom premise =>
    intro positive negative
    change premise.evidence = .yes at positive
    change premise.evidence = .no at negative
    rw [positive] at negative
    cases negative
  | constant value =>
    intro positive negative
    change value = true at positive
    change value = false at negative
    rw [positive] at negative
    cases negative
  | neg h ih => exact fun positive negative => ih negative positive
  | conj left right ihLeft ihRight =>
    intro positive negative
    exact negative.elim (ihLeft positive.1) (ihRight positive.2)
  | disj left right ihLeft ihRight =>
    intro positive negative
    exact positive.elim (fun checked => ihLeft checked negative.1)
      (fun checked => ihRight checked negative.2)

theorem noStateAuthorityWhenCorrespondingFederalRegulationIsPositivelyEstablished
    (p : Proposal) (c : Context) (f : FederalReview)
    (federal : (p.federalBarrier c f).established = true) :
    (p.authorized c f).established = false := by
  cases state : (p.authorized c f).established with
  | false => rfl
  | true =>
    exact False.elim (polaritiesAreExclusive (p.federalBarrier c f)
      ((Guard.established_iff _ _).mp federal)
      (competentTechnicalOrdinanceExcludesPositivelyCoveredFederalMatter p c f
        ((Guard.established_iff _ _).mp state)))

end GermanLegalLean.BGB.PartnershipRegisterRegulations
