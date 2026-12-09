import GermanLegalLean.Statutes.BGB.PerformanceBreach

namespace GermanLegalLean.BGB.ClaimReleaseAndAssignment

open PerformanceBreach (Occurrence Record)

abbrev releaseSource := "bgb.397.1.1.extinction-by-contractual-release"
abbrev acknowledgementSource := "bgb.397.2.1.extinction-by-negative-acknowledgement"
abbrev transferSource := "bgb.398.1.assignment-by-contract"
abbrev successionSource := "bgb.398.2.assignee-succeeds-on-conclusion"
abbrev changeOfContentSource := "bgb.399.1.incompatibility-with-original-content"
abbrev contractualExclusionSource := "bgb.399.1.contractual-exclusion-agreed-with-debtor"
abbrev attachabilitySource := "bgb.400.1.no-assignment-of-non-attachable-portion"

private def fact (src label : String) (value : Evidence) : Guard := .fact label value [src]
private def question (src label : String) : Guard := fact src label .unknown
private def found (id : String) (srcs : List String) (subject outcome : String) (guard : Guard)
    (event : Option Tick := none) : Branch String :=
  ⟨"claim-" ++ id,srcs,subject,outcome,guard,if guard.established then event else none⟩

structure ClaimRef where
  id : String
  legalOrigin : String
  debtor : String
  originalCreditor : String
  deriving BEq, Repr

inductive Share where
  | whole | part (id : String)
  deriving BEq, Repr

def Share.label : Share → String
  | .whole => "ganze Forderung"
  | .part id => "umgrenzter Teil " ++ id

structure PartRef where
  claim : ClaimRef
  share : Share
  deriving BEq, Repr

structure ClaimFrame where
  portion : PartRef
  asOf : Tick
  assessedAsSpecifiedShare : Evidence := .unknown
  pinnedLegalRegimeApplies : Evidence := .unknown
  deriving Repr

def ClaimFrame.claim (f : ClaimFrame) : ClaimRef := f.portion.claim

def ClaimFrame.subject (f : ClaimFrame) : String :=
  f.claim.id ++ ", " ++ f.portion.share.label ++ ", Schuldner " ++ f.claim.debtor

def ClaimFrame.scope (f : ClaimFrame) (src : String) : Guard := .all [
  .check "Angegebene Forderung hat eine eindeutige Entstehungsgrundlage und zwei bezeichnete ursprüngliche Beteiligte"
    (!f.claim.id.isEmpty && !f.claim.legalOrigin.isEmpty && !f.claim.debtor.isEmpty &&
      !f.claim.originalCreditor.isEmpty && f.claim.debtor != f.claim.originalCreditor),
  (match f.portion.share with
   | .whole => .top
   | .part id => .check "Rechtlich abzugrenzender Teil ist eigens benannt" !id.isEmpty),
  fact src "Die Forderung und der als eigener Gegenstand geprüfte Teil sind rechtlich hinreichend bestimmt oder bestimmbar"
    f.assessedAsSpecifiedShare,
  fact src "Die maßgebliche BGB-Fassung ist für den konkreten Vorgang zeitlich und sachlich anwendbar"
    f.pinnedLegalRegimeApplies]

structure Agreement where
  id : String
  left : String
  right : String
  target : PartRef
  concluded : Occurrence
  contractualDispositionEstablished : Evidence := .unknown
  legalEffectForThisSeparatelyAssessedShare : Evidence := .unknown
  deriving Repr

def Agreement.scope (a : Agreement) (f : ClaimFrame) (left right src : String) : Guard := .all [
  f.scope src,
  .check "Vertrag, Richtung der Beteiligten und konkret geprüfte Forderung stimmen überein"
    (!a.id.isEmpty && !left.isEmpty && !right.isEmpty && left != right &&
      a.left == left && a.right == right && a.target == f.portion),
  a.concluded.observed f.asOf "Abschluss des konkret bezeichneten Vertrags" [src],
  fact src "Rechtsgeschäftlich bindende Einigung und ihre sonstigen Wirksamkeitsvoraussetzungen liegen für die bezeichnete Verfügung vor"
    a.contractualDispositionEstablished,
  fact src "Vertrag trägt gerade die geprüfte Verfügung über den bezeichneten Anspruchsumfang einschließlich etwaiger Teilwirksamkeit"
    a.legalEffectForThisSeparatelyAssessedShare]

structure CreditorPosition where
  target : PartRef
  party : String
  atTime : Tick
  rightToDisposeForThisCreditorPosition : Evidence := .unknown
  deriving Repr

def CreditorPosition.scope (p : CreditorPosition) (f : ClaimFrame) (actor : String) (t : Tick)
    (src : String) : Guard := .all [
  .check "Verfügungsbefugnis betrifft die genau bezeichnete Forderung, die handelnde Person und denselben Zeitpunkt"
    (p.target == f.portion && p.party == actor && p.atTime == t && t ≤ f.asOf),
  fact src "Handelnde Person ist in der betrachteten Gläubigerposition für diese Verfügung befugt"
    p.rightToDisposeForThisCreditorPosition]

inductive ReleaseKind where
  | waiver (agreedReleaseOfThisDebt : Evidence)
  | negativeAcknowledgement (agreedThatThisObligationDoesNotExist : Evidence)
  | mereStatement | unknown | disputed
  deriving Repr

def ReleaseKind.scope (k : ReleaseKind) (acknowledgement : Bool) : Guard :=
  let src := if acknowledgement then acknowledgementSource else releaseSource
  match k with
  | .waiver e => if acknowledgement then .bottom else
      fact src "Gläubiger und Schuldner verständigen sich auf den rechtsgeschäftlichen Erlass gerade dieser Schuld" e
  | .negativeAcknowledgement e => if !acknowledgement then .bottom else
      fact src "Der Gläubiger erkennt rechtsgeschäftlich verbindlich gegenüber dem Schuldner an, dass gerade diese Schuld nicht besteht" e
  | .mereStatement => .bottom
  | .unknown => question src "Rechtsgeschäftlicher Inhalt der Erklärungen zu dieser Schuld"
  | .disputed => fact src "Die Einordnung als Erlass oder negatives Schuldanerkenntnis ist streitig" .disputed

structure Release where
  claim : ClaimFrame
  agreement : Agreement
  creditor : CreditorPosition
  kind : ReleaseKind
  liveAtRelease : Evidence := .unknown
  deriving Repr

def Release.binding (r : Release) (acknowledgement : Bool) : Guard :=
  let src := if acknowledgement then acknowledgementSource else releaseSource
  .all [r.agreement.scope r.claim r.creditor.party r.claim.claim.debtor src,
    r.creditor.scope r.claim r.agreement.left r.agreement.concluded.atTime src,
    r.kind.scope acknowledgement]

def Release.discharge (r : Release) (acknowledgement : Bool) : Guard :=
  let src := if acknowledgement then acknowledgementSource else releaseSource
  .all [r.binding acknowledgement,
    fact src "Die konkret bezeichnete Schuld bestand im geprüften Umfang im Zeitpunkt der Einigung" r.liveAtRelease]

def Release.removesOrConclusivelyDenies (r : Release) : Guard := .any [r.discharge false,r.binding true]

def Release.rules (r : Release) : List (Branch String) :=
  let event := some r.agreement.concluded.atTime
  [found "waived-by-agreement-with-debtor" [releaseSource] r.claim.subject
    "Die konkret bestehende Schuld erlischt in dem bezeichneten Umfang durch rechtsgeschäftlichen Erlass"
    (r.discharge false) event,
   found "negative-acknowledgement-binds-debtor-and-creditor" [acknowledgementSource] r.claim.subject
    "Das bindende negative Schuldanerkenntnis schließt die bezeichnete Schuld im Verhältnis der Beteiligten aus"
    (r.binding true) event,
   found "existing-debt-extinguished-by-negative-acknowledgement" [acknowledgementSource] r.claim.subject
    "Die als bestehend festgestellte Schuld erlischt in diesem Umfang durch das negative Schuldanerkenntnis"
    (r.discharge true) event]

inductive ReleaseHistory where
  | none (completeExcludesRelevantDischarge : Evidence)
  | assessed (event : Release) (otherDischargeRuledOut : Evidence)
  | unknown | disputed
  deriving Repr

def ReleaseHistory.noEarlierEffect (h : ReleaseHistory) (f : ClaimFrame) (t : Tick) : Guard :=
  let src := successionSource
  match h with
  | .none e => fact src "Vollständige Prüfung schließt vorherigen Erlass oder verbindlichen Ausschluss für dieses Recht aus"
      (if e == .no then .unknown else e)
  | .assessed r complete =>
    if r.claim.portion != f.portion || r.claim.asOf != f.asOf then
      question src "Ein früherer Erlass gerade dieser Forderung und dieses Teils ist noch nicht geprüft"
    else
      let roleOfThisEvent := if r.agreement.concluded.atTime < t then .deny r.removesOrConclusivelyDenies
        else if r.agreement.concluded.atTime == t then
          if r.removesOrConclusivelyDenies.established then
            fact src "Erlass und Abtretung werden mit demselben Zeitpunkt ausgewiesen. Die rechtlich maßgebliche Reihenfolge ist offen" .disputed
          else .deny r.removesOrConclusivelyDenies
        else .top
      .all [roleOfThisEvent,
        fact src "Weitere vorherige Erlasse oder Ausschlüsse für genau diese Forderung sind geprüft und ausgeschlossen"
          (if complete == .no then .unknown else complete)]
  | .unknown => question src "Erlass- und Bestandsakte der genau bezeichneten Forderung im Übertragungszeitpunkt"
  | .disputed => fact src "Fortbestand der konkret bezeichneten Forderung ist in der Erlassakte streitig" .disputed

inductive ClaimHistory where
  | existing (arose : Occurrence) (existsInAssessedShare : Evidence)
  | future (determinateAtAssignment : Evidence) (creation : Record Occurrence) (aroseForAssignorInRelationToThisDisposition : Evidence)
  | notExisting (established : Evidence)
  | unknown | disputed
  deriving Repr

def ClaimHistory.contractTarget (c : ClaimHistory) : Guard :=
  match c with
  | .existing .. | .notExisting .. => .top
  | .future e .. => fact transferSource "Künftige Forderung ist bereits im Abtretungszeitpunkt hinreichend bestimmt oder bestimmbar" e
  | .unknown => question transferSource "Vorhandene oder zuordenbare künftige Forderung als bestimmter Vertragsgegenstand"
  | .disputed => fact transferSource "Übertragungsgegenstand im Abtretungsvertrag ist streitig" .disputed

def ClaimHistory.transferTick (c : ClaimHistory) (agreement : Agreement) : Option Tick :=
  match c with
  | .existing .. => some agreement.concluded.atTime
  | .future _ r _ => r.selected.map (·.atTime)
  | _ => none

def ClaimHistory.ripe (c : ClaimHistory) (f : ClaimFrame) (a : Agreement) : Guard :=
  match c with
  | .existing created e => .all [
    created.observed f.asOf "Entstehung des konkret geprüften Anspruchs" [successionSource],
    .check "Der Anspruch war spätestens bei Abschluss des Abtretungsvertrags entstanden"
      (created.atTime ≤ a.concluded.atTime),
    fact successionSource "Die Forderung ist im betreffenden Umfang im Übertragungszeitpunkt vorhanden" e]
  | .future _ creation credited => creation.guard "Künftige Forderung ist nach Abschluss der Abtretung tatsächlich entstanden"
      [transferSource,successionSource] (fun created => .all [
      created.observed f.asOf "Konkrete, rechtlich zugeordnete Entstehung der zuvor abgetretenen Forderung"
        [transferSource,successionSource],
      .check "Die künftige Forderung ist nach Abschluss des Abtretungsvertrags entstanden"
        (a.concluded.atTime < created.atTime),
      fact successionSource "Die Forderung entstand nach Entstehungsgrund, Beteiligten und Umfang in der betroffenen Rechtsposition"
        credited])
  | .notExisting .yes => .bottom
  | .notExisting .disputed => fact successionSource "Bestand der bezeichneten Forderung ist streitig" .disputed
  | .notExisting _ => question successionSource "Bestand und gegebenenfalls Entstehungszeitpunkt der bezeichneten Forderung"
  | .unknown => question successionSource "Entstehung und Bestand des tatsächlich übergehenden Rechts"
  | .disputed => fact successionSource "Entstehung der konkret abgetretenen Forderung ist streitig" .disputed

structure ContentComparison where
  target : PartRef
  candidateCreditor : String
  originalCreditor : String
  assessedAt : Tick
  wouldChangeWhatLegallyMustBePerformed : Evidence := .unknown
  deriving Repr

def ContentComparison.scope (b : ContentComparison) (f : ClaimFrame) (candidate : String) (t : Tick) : Guard := .all [
  .check "Inhaltsvergleich erfasst dieselbe Schuld, den ursprünglichen und den konkret vorgesehenen neuen Empfänger"
    (b.target == f.portion && b.candidateCreditor == candidate && b.originalCreditor == f.claim.originalCreditor &&
      b.assessedAt == t && t ≤ f.asOf),
  fact changeOfContentSource "Leistung an den neuen Empfänger verändert gegenüber der Leistung an den ursprünglichen Gläubiger den Leistungsinhalt"
    b.wouldChangeWhatLegallyMustBePerformed]

structure ExclusionAgreement where
  target : PartRef
  restriction : String
  withDebtor : String
  concluded : Occurrence
  coversThisTransferAt : Tick
  legallyOperativeExclusion : Evidence := .unknown
  deriving Repr

def ExclusionAgreement.scope (p : ExclusionAgreement) (f : ClaimFrame) (t : Tick) : Guard := .all [
  .check "Vereinbarung bezieht sich auf diese Forderung und ihren Schuldner zum maßgeblichen Abtretungszeitpunkt"
    (p.target == f.portion && !p.restriction.isEmpty && p.withDebtor == f.claim.debtor &&
      p.coversThisTransferAt == t && p.concluded.atTime ≤ t),
  p.concluded.observed f.asOf "Abtretungsausschluss mit dem konkret bezeichneten Schuldner vereinbart"
    [contractualExclusionSource],
  fact contractualExclusionSource "Die Vereinbarung schließt die Abtretung genau dieses Teils an den bezeichneten Erwerber wirksam aus"
    p.legallyOperativeExclusion]

inductive Exclusion where
  | recorded (agreement : ExclusionAgreement) (otherApplicableRestrictionsRuledOut : Evidence)
  | ruledOut (completeAtEvent : Evidence)
  | unknown | disputed
  deriving Repr

def Exclusion.operates (r : Exclusion) (f : ClaimFrame) (t : Tick) : Guard :=
  match r with
  | .recorded p complete =>
    let concrete := if p.target == f.portion && p.withDebtor == f.claim.debtor && p.coversThisTransferAt == t then p.scope f t
      else question contractualExclusionSource "Zugeordnete Vereinbarung mit dem Schuldner über die Abtretung gerade dieser Forderung"
    .any [concrete, .deny (fact contractualExclusionSource "Weitere einschlägige Abtretungsausschlüsse sind in der Akte vollständig ausgeschlossen"
      (if complete == .no then .unknown else complete))]
  | .ruledOut .yes => .bottom
  | .ruledOut .disputed | .disputed => fact contractualExclusionSource "Bindende Abtretungsbeschränkung für diese Forderung ist streitig" .disputed
  | _ => question contractualExclusionSource "Ob der Schuldner eine wirksame Beschränkung der Abtretung dieser Forderung vereinbart hat"

structure CommercialException where
  target : PartRef
  assignment : String
  assignor : String
  testedAt : Tick
  monetaryClaim : Evidence := .unknown
  originIsCommercialForOriginalCreditor : Evidence := .unknown
  originIsCommercialForDebtor : Evidence := .unknown
  debtorIsPublicLegalPerson : Evidence := .unknown
  debtorIsPublicSpecialFund : Evidence := .unknown
  arisesFromLoan : Evidence := .unknown
  assignorIsCreditInstitutionUnderKWG : Evidence := .unknown
  deriving Repr

def CommercialException.scope (m : CommercialException) (f : ClaimFrame) (a : Agreement) (t : Tick) : Guard :=
  let src := contractualExclusionSource
  if m.target != f.portion || m.assignment != a.id || m.assignor != a.left || m.testedAt != t then
    question src "Handelsrechtlicher Ausnahmetatbestand ist der konkreten Forderung und Verfügung noch nicht zugeordnet"
  else .all [
    fact src "Die Abtretung betrifft eine Geldforderung" m.monetaryClaim,
    .any [.all [
        fact src "Das Entstehungsgeschäft war für den ursprünglichen Gläubiger ein Handelsgeschäft" m.originIsCommercialForOriginalCreditor,
        fact src "Das gleiche Entstehungsgeschäft war auch für den Schuldner ein Handelsgeschäft" m.originIsCommercialForDebtor],
      fact src "Schuldner ist eine juristische Person des öffentlichen Rechts" m.debtorIsPublicLegalPerson,
      fact src "Schuldner ist ein öffentlich-rechtliches Sondervermögen" m.debtorIsPublicSpecialFund],
    .deny (.all [
      fact src "Gerade diese Forderung stammt aus einem Darlehensvertrag" m.arisesFromLoan,
      fact src "Der Gläubiger dieser Darlehensforderung ist Kreditinstitut im Sinne des Kreditwesengesetzes"
        m.assignorIsCreditInstitutionUnderKWG])]

structure DocumentEvidence where
  target : PartRef
  assignment : String
  debtorIssuer : String
  acquirer : String
  instrument : String
  issued : Occurrence
  shownInAssignment : Occurrence
  isThisDebtorsAffirmativeInstrumentOfDebt : Evidence := .unknown
  knewExclusionAtAssignment : Evidence := .unknown
  shouldHaveKnownExclusionAtAssignment : Evidence := .unknown
  deriving Repr

def DocumentEvidence.scope (d : DocumentEvidence) (f : ClaimFrame) (a : Agreement) : Guard :=
  let src := contractualExclusionSource
  .all [.check "Schuldurkunde und ihre Vorlage gehören zu dieser Forderung, diesem Schuldner und dieser Abtretung an den bezeichneten Erwerber"
      (d.target == f.portion && d.assignment == a.id && d.debtorIssuer == f.claim.debtor &&
        d.acquirer == a.right && !d.instrument.isEmpty && d.issued.atTime ≤ d.shownInAssignment.atTime &&
        d.shownInAssignment.atTime == a.concluded.atTime),
    d.issued.observed f.asOf "Schuldner hat die konkrete Urkunde ausgestellt" [src],
    d.shownInAssignment.observed f.asOf "Derselben Abtretung liegt die Vorlage genau dieser Urkunde zugrunde" [src],
    fact src "Die bezeichnete Urkunde dokumentiert tatsächlich gerade diese Schuld" d.isThisDebtorsAffirmativeInstrumentOfDebt,
    .deny (.any [fact src "Erwerber kannte den Abtretungsausschluss" d.knewExclusionAtAssignment,
      fact src "Erwerber musste den Abtretungsausschluss kennen" d.shouldHaveKnownExclusionAtAssignment])]

inductive AttachmentGround where
  | ordinaryProperty | employmentIncome | conditionalProtection | otherStatutoryProtection
  deriving BEq, Repr

def AttachmentGround.label : AttachmentGround → String
  | .ordinaryProperty => "Allgemeine Pfändbarkeit dieser Forderung"
  | .employmentIncome => "Pfändbarkeit des konkret bezeichneten Einkommensanteils"
  | .conditionalProtection => "Pfändbarkeit bei rechtlich bedingtem Pfändungsschutz"
  | .otherStatutoryProtection => "Besondere gesetzliche Pfändungsvoraussetzungen"

structure AttachmentFinding where
  target : PartRef
  involvedIn : String
  examinedAt : Tick
  basis : AttachmentGround
  mayBeAttachedInThisExtent : Evidence := .unknown
  deriving Repr

def AttachmentFinding.attachable (p : AttachmentFinding) (f : ClaimFrame) (a : Agreement) (t : Tick) : Guard :=
  let src := attachabilitySource
  if p.target != f.portion || p.involvedIn != a.id || p.examinedAt != t || t > f.asOf then
    question src "Gesonderte Prüfung des exakt bezeichneten Teils zum maßgeblichen Abtretungszeitpunkt"
  else fact src (p.basis.label ++ " ist für diesen Anspruchsumfang rechtlich festgestellt") p.mayBeAttachedInThisExtent

structure Assignment where
  claim : ClaimFrame
  agreement : Agreement
  creditor : CreditorPosition
  life : ClaimHistory
  dischargeHistory : ReleaseHistory := .unknown
  content : Option ContentComparison := none
  exclusion : Exclusion := .unknown
  commercial : Record CommercialException := {}
  document : Record DocumentEvidence := {}
  documentCanCarryAcquisitionUnderTheChosenLegalReading : Evidence := .unknown
  attachment : Option AttachmentFinding := none
  deriving Repr

def Assignment.contract (c : Assignment) : Guard := .all [
  c.agreement.scope c.claim c.creditor.party c.agreement.right transferSource,
  c.life.contractTarget]

def Assignment.structuralBarrier (c : Assignment) (t : Tick) : Guard :=
  match c.content with
  | none => question changeOfContentSource "Rechtlich erheblicher Inhaltsvergleich beim vorgeschlagenen Empfängerwechsel"
  | some content =>
    if content.target == c.claim.portion && content.candidateCreditor == c.agreement.right &&
      content.originalCreditor == c.claim.claim.originalCreditor && content.assessedAt == t && t ≤ c.claim.asOf then
      content.scope c.claim c.agreement.right t
    else question changeOfContentSource "Inhaltsvergleich zu genau dieser Forderung und zum maßgeblichen Empfängerwechsel"

def Assignment.commercialException (c : Assignment) (t : Tick) : Guard :=
  c.commercial.guard "Durchbrechung des konkret vereinbarten Abtretungsausschlusses nach § 354a HGB"
    [contractualExclusionSource] (·.scope c.claim c.agreement t)

def Assignment.documentException (c : Assignment) : Guard :=
  c.document.guard "Schuldner kann sich gegenüber dem Erwerber nach § 405 nicht auf den Ausschluss berufen"
    [contractualExclusionSource] (·.scope c.claim c.agreement)

def Assignment.prohibitionDisplaced (c : Assignment) (t : Tick) : Guard :=
  .any [c.commercialException t, .all [
    c.documentException,
    fact contractualExclusionSource "Konkreter urkundengestützter Schutz trägt nach der ausgewiesenen Rechtsprüfung auch den Erwerb dieses Rechts"
      c.documentCanCarryAcquisitionUnderTheChosenLegalReading]]

def Assignment.conventionalBarrier (c : Assignment) (t : Tick) : Guard := .all [
  c.exclusion.operates c.claim t, .deny (c.prohibitionDisplaced t)]

def Assignment.clearedConvention (c : Assignment) (t : Tick) : Guard :=
  .any [.deny (c.exclusion.operates c.claim t), c.prohibitionDisplaced t]

def Assignment.attachable (c : Assignment) (t : Tick) : Guard :=
  match c.attachment with
  | some checked => checked.attachable c.claim c.agreement t
  | none => question attachabilitySource "Pfändbarkeit gerade des zur Übertragung gestellten Forderungsteils"

def Assignment.transferGuard (c : Assignment) (t : Tick) : Guard := .all [
  c.contract, c.life.ripe c.claim c.agreement,
  .check "Ausgewerteter Zeitpunkt ist genau der zur geprüften Forderung gehörende Übergangszeitpunkt"
    (c.life.transferTick c.agreement == some t),
  c.creditor.scope c.claim c.agreement.left t successionSource,
  c.dischargeHistory.noEarlierEffect c.claim t,
  .deny (c.structuralBarrier t),c.clearedConvention t,c.attachable t]

def Assignment.effective (c : Assignment) : Guard :=
  match c.life.transferTick c.agreement with
  | some t => c.transferGuard t
  | none => .all [c.contract,c.life.ripe c.claim c.agreement,
      question successionSource "Konkreter Eintritt des Übergangs dieser Forderung"]

def Assignment.rules (c : Assignment) : List (Branch String) :=
  let subject := c.claim.subject ++ ", " ++ c.agreement.left ++ " an " ++ c.agreement.right
  let review (evaluate : Tick → Guard) := match c.life.transferTick c.agreement with
    | some t => evaluate t
    | none => question successionSource "Rechtlich maßgeblicher Zeitpunkt für die Prüfung des Erwerbs"
  let baseTime := c.life.transferTick c.agreement
  let commercial := review (fun t => .all [c.exclusion.operates c.claim t,c.commercialException t])
  let document := review (fun t => .all [c.exclusion.operates c.claim t,c.documentException])
  let withContract (g : Guard) := Guard.all [c.contract,g]
  [found "assignment-agreement-for-determined-right" [transferSource] subject
    "Der konkret bezeichnete Abtretungsvertrag zwischen bisherigem und vorgesehenem neuem Gläubiger ist festgestellt"
    c.contract (some c.agreement.concluded.atTime),
   found "assignment-causes-creditor-substitution" [transferSource,successionSource] subject
    "Für den bezeichneten Forderungsumfang tritt der Erwerber im ausgewiesenen Zeitpunkt in die Gläubigerposition ein"
    c.effective baseTime,
   found "assignment-joins-debtor-and-creditor-positions" [successionSource] subject
    "Die gewählte Übertragung vereinigt in derselben Person Schuldner- und Gläubigerposition. Die Folgen für den weiteren Bestand sind eigenständig zu beurteilen"
    (.all [c.effective,.check "Erwerber ist der Schuldner der konkret bezeichneten Forderung"
      (c.agreement.right == c.claim.claim.debtor)]) baseTime,
   found "content-change-precludes-assignment" [changeOfContentSource] subject
    "Der geprüfte Empfängerwechsel würde den Leistungsinhalt verändern. Dieses Hindernis schließt die Abtretung aus"
    (withContract (review c.structuralBarrier)) baseTime,
   found "effective-debtor-agreement-excludes-assignment" [contractualExclusionSource] subject
    "Die vereinbarte Abtretungsbeschränkung bleibt für diesen Erwerb ohne durchgreifende Ausnahme maßgeblich"
    (withContract (review c.conventionalBarrier)) baseTime,
   found "commercial-exception-despite-debtor-agreement" [contractualExclusionSource] subject
    "Für gerade diesen vertraglichen Ausschluss greift die Ausnahme für eine Geldforderung nach § 354a HGB"
    (withContract commercial) baseTime,
   found "debtor-may-not-invoke-exclusion-under-debt-instrument" [contractualExclusionSource] subject
    "Die bei der konkreten Abtretung vorgelegte Schuldurkunde trägt den Einwendungsausschluss nach § 405 gegenüber dem bezeichneten Erwerber"
    (withContract document) baseTime,
   found "nonattachable-portion-cannot-be-assigned" [attachabilitySource] subject
    "Die ausdrücklich festgestellte fehlende Pfändbarkeit verhindert die Abtretung genau dieses Anspruchsumfangs"
    (withContract (review fun t => .deny (c.attachable t))) baseTime,
   found "attachable-portion-established" [attachabilitySource] subject
    "Die Pfändbarkeit genau dieses Anspruchsumfangs ist rechtlich belegt"
    (withContract (review c.attachable)) baseTime,
   found "prior-discharge-precludes-acquisition-of-this-claim" [successionSource,releaseSource,acknowledgementSource] subject
    "Festgestellter früherer Erlass oder bindender Ausschluss betrifft gerade die nun beanspruchte Gläubigerposition"
    (withContract (review fun t => .deny (c.dischargeHistory.noEarlierEffect c.claim t))) baseTime,
   found "discharge-and-positive-claim-history-conflict" [successionSource,releaseSource,acknowledgementSource] subject
    "Beleg zum fortbestehenden Anspruch und belegter vorheriger Ausschluss derselben Gläubigerposition widersprechen einander"
    (withContract (.all [c.life.ripe c.claim c.agreement,
      review fun t => .deny (c.dischargeHistory.noEarlierEffect c.claim t)])) baseTime]


namespace Examples

set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

private def seller := "Gläubigerin Grete"
private def purchaser := "Erwerberin Anna"
private def debtor := "Schuldner Jonah"
private def assignee := "Gläubiger nach Erstabtretung Immo"
private def now : Tick := 90
private def episode (name : String) (t : Tick) : Occurrence := ⟨name,t,.yes⟩
private def known (r : α) : Record α := ⟨some r,.yes⟩
private def noEvent : Record α := ⟨none,.yes⟩
private def claim : ClaimRef := ⟨"Forderung F1","Bezeichnetes ursprüngliches Entstehungsgeschäft",debtor,seller⟩
private def part : PartRef := ⟨claim,.whole⟩
private def frame : ClaimFrame := ⟨part,now,.yes,.yes⟩
private def originalDeal := episode "Forderung rechtlich entstanden" 10
private def releaseDeal : Agreement := ⟨"Erlass E",seller,debtor,part,episode "Vertraglicher Erlass" 20,.yes,.yes⟩
private def beforeRelease : CreditorPosition := ⟨part,seller,20,.yes⟩
private def voluntary : Release := ⟨frame,releaseDeal,beforeRelease,.waiver .yes,.yes⟩
private def unilateral := { voluntary with agreement := { releaseDeal with contractualDispositionEstablished := .no } }
private def wrongDebtor := { voluntary with agreement := { releaseDeal with right := "Andere Person" } }
private def notHolder := { voluntary with creditor := { beforeRelease with rightToDisposeForThisCreditorPosition := .no } }
private def accountingPaper := { voluntary with kind := .mereStatement }
private def confirmed := { voluntary with kind := .negativeAcknowledgement .yes }
private def confirmedDisputedDebt := { confirmed with liveAtRelease := .unknown }
private def unspecifiedConfession := { confirmed with kind := .negativeAcknowledgement .unknown }
private def releaseAtTransfer := { voluntary with
  agreement := { releaseDeal with concluded := episode "Erlass und Abtretung im selben Zeitschnitt" 40 }
  creditor := { beforeRelease with atTime := 40 } }
private def laterRelease := { voluntary with
  agreement := { releaseDeal with left := purchaser, concluded := episode "Erlass durch die neue Gläubigerin" 70 }
  creditor := { beforeRelease with party := purchaser, atTime := 70 } }
private def otherFrame : ClaimFrame := ⟨⟨{ claim with id := "Fremde Forderung F2" },.whole⟩,now,.yes,.yes⟩
private def unrelatedRelease := { voluntary with
  claim := otherFrame
  agreement := { releaseDeal with target := otherFrame.portion }
  creditor := { beforeRelease with target := otherFrame.portion } }

private def assignmentDeal : Agreement := ⟨"Abtretung A",seller,purchaser,part,episode "Abtretungsvertrag" 40,.yes,.yes⟩
private def atAssignment : CreditorPosition := ⟨part,seller,40,.yes⟩
private def inContent : ContentComparison := ⟨part,purchaser,claim.originalCreditor,40,.no⟩
private def attach : AttachmentFinding := ⟨part,assignmentDeal.id,40,.ordinaryProperty,.yes⟩
private def f : Assignment := ⟨frame,assignmentDeal,atAssignment,.existing originalDeal .yes,.none .yes,
  some inContent,.ruledOut .yes,noEvent,noEvent,.unknown,some attach⟩
private def priorErlass := { f with dischargeHistory := .assessed voluntary .yes }
private def noEarlierCalled := { f with dischargeHistory := .assessed laterRelease .yes }
private def sameInstant := { f with dischargeHistory := .assessed releaseAtTransfer .yes }
private def wrongHistory := { f with dischargeHistory := .assessed unrelatedRelease .yes }
private def transferToDebtor := { f with
  agreement := { assignmentDeal with right := debtor }
  content := some { inContent with candidateCreditor := debtor } }
private def saleContractOnly := { f with agreement := { assignmentDeal with contractualDispositionEstablished := .no } }
private def wrongDisposer := { f with creditor := { atAssignment with rightToDisposeForThisCreditorPosition := .no } }
private def wrongThing := { f with agreement := { assignmentDeal with target := otherFrame.portion } }
private def foreignComparison := { f with content := some { inContent with originalCreditor := "Anderer ursprünglicher Gläubiger" } }
private def originalRoleSurvivesFirstTransfer := { f with
  agreement := { assignmentDeal with left := assignee }
  creditor := { atAssignment with party := assignee } }
private def structuralChange := { f with content := some { inContent with wouldChangeWhatLegallyMustBePerformed := .yes } }
private def openChange := { f with content := some { inContent with wouldChangeWhatLegallyMustBePerformed := .unknown } }
private def noSuchClaim := { f with life := .notExisting .yes }

private def creation := episode "Zuvor bestimmbare Forderung entsteht" 55
private def assignedFuture := { f with
  life := .future .yes (known creation) .yes
  creditor := { atAssignment with atTime := 55 }
  content := some { inContent with assessedAt := 55 }
  attachment := some { attach with examinedAt := 55 } }
private def futureNotArisen := { assignedFuture with life := .future .yes noEvent .unknown }
private def futureOpen := { assignedFuture with life := .future .yes {} .unknown }
private def futureNotIdentified := { assignedFuture with life := .future .no (known creation) .yes }
private def wrongFutureCreditor := { assignedFuture with creditor := atAssignment }

private def clause : ExclusionAgreement := ⟨part,"Abtretungsverbot K",debtor,episode "Zustimmung zum Abtretungsverbot" 15,40,.yes⟩
private def excluded := { f with exclusion := .recorded clause .yes }
private def contractualOpen := { f with exclusion := .unknown }
private def lateClause : ExclusionAgreement := { clause with concluded := episode "Erst nach der Verfügung vereinbart" 52 }
private def laterClauseComplete := { excluded with exclusion := .recorded lateClause .yes }
private def laterClauseOpen := { excluded with exclusion := .recorded lateClause .unknown }
private def foreignClause := { excluded with exclusion := .recorded { clause with withDebtor := "Anderer Schuldner" } .yes }

private def b2b : CommercialException := ⟨part,assignmentDeal.id,seller,40,.yes,.yes,.yes,.no,.no,.no,.unknown⟩
private def commerce := { excluded with commercial := known b2b }
private def publicDebtor := { b2b with originIsCommercialForOriginalCreditor := .no, originIsCommercialForDebtor := .no, debtorIsPublicLegalPerson := .yes }
private def publicFund := { publicDebtor with debtorIsPublicLegalPerson := .no, debtorIsPublicSpecialFund := .yes }
private def oneSide := { b2b with originIsCommercialForDebtor := .no }
private def bankLoan := { b2b with arisesFromLoan := .yes, assignorIsCreditInstitutionUnderKWG := .yes }
private def onlyLoan := { b2b with arisesFromLoan := .yes, assignorIsCreditInstitutionUnderKWG := .no }
private def nonMoney := { b2b with monetaryClaim := .no }
private def unsureBank := { bankLoan with assignorIsCreditInstitutionUnderKWG := .unknown }
private def changeWithCommerce := { commerce with content := structuralChange.content }
private def foreignCommerce := { excluded with commercial := known { b2b with assignment := "Andere Abtretung" } }

private def urkunde : DocumentEvidence := ⟨part,assignmentDeal.id,debtor,purchaser,"Vorgelegter Schuldschein",
  episode "Schuldner stellt Schuldschein aus" 12,episode "Original bei Abtretung vorgelegt" 40,.yes,.no,.no⟩
private def instrument := { excluded with document := known urkunde }
private def instrumentAcquisition := { instrument with documentCanCarryAcquisitionUnderTheChosenLegalReading := .yes }
private def wrongInstrument := { instrumentAcquisition with document := known { urkunde with debtorIssuer := "Anderer Aussteller" } }
private def knowsRestriction := { instrumentAcquisition with document := known { urkunde with knewExclusionAtAssignment := .yes } }
private def shouldKnowRestriction := { instrumentAcquisition with document := known { urkunde with shouldHaveKnownExclusionAtAssignment := .yes } }

private def partOf (id : String) (attaches : Evidence) : Assignment :=
  let selected : PartRef := ⟨claim,.part id⟩
  { f with
    claim := { frame with portion := selected }
    agreement := { assignmentDeal with target := selected }
    creditor := { atAssignment with target := selected }
    content := some { inContent with target := selected }
    attachment := some { attach with target := selected, basis := .employmentIncome, mayBeAttachedInThisExtent := attaches } }
private def attachableSalary := partOf "Gesetzlich bezeichneter pfändbarer Lohnteil" .yes
private def protectedSalary := partOf "Gesetzlich bezeichneter unpfändbarer Lohnteil" .no
private def openSalary := partOf "Lohnteil mit offenem Prüfmaßstab" .unknown
private def protectedButCommercial := { commerce with attachment := some { attach with mayBeAttachedInThisExtent := .no } }
private def wrongPartProof := { protectedSalary with attachment := attachableSalary.attachment }
private def wrongAttachmentTime := { f with attachment := some { attach with examinedAt := 41 } }

private def status (g : Guard) : Evidence :=
  if g.established then .yes else if g.established false then .no else if g.gaps.any (·.evidence == .disputed) then .disputed else .unknown

private def outcome (rules : List (Branch String)) (id : String) (wanted : Evidence) : Bool :=
  ((rules.find? (·.id == "claim-" ++ id)).map (fun b => status b.guard)) == some wanted

theorem release_needs_a_dispositive_contract_between_the_relevant_parties :
    ((voluntary.discharge false).established &&
      (unilateral.discharge false).established false &&
      (wrongDebtor.discharge false).established false &&
      (notHolder.discharge false).established false &&
      (accountingPaper.discharge false).established false) = true := by decide

theorem negative_acknowledgement_has_its_own_agreement_and_can_settle_an_open_debt :
    ((confirmed.discharge true).established &&
      (confirmed.discharge false).established false &&
      (confirmedDisputedDebt.binding true).established &&
      status (confirmedDisputedDebt.discharge true) == .unknown &&
      status (unspecifiedConfession.binding true) == .unknown &&
      (accountingPaper.binding true).established false) = true := by decide

theorem assignment_changes_creditors_only_for_an_identified_existent_right_and_position :
    (f.contract.established && f.effective.established &&
      (f.life.transferTick f.agreement == some 40) &&
      originalRoleSurvivesFirstTransfer.effective.established &&
      transferToDebtor.effective.established &&
      noSuchClaim.contract.established && noSuchClaim.effective.established false &&
      saleContractOnly.effective.established false &&
      wrongDisposer.effective.established false &&
      wrongThing.effective.established false) = true := by decide

theorem future_assignment_contract_is_distinct_from_the_later_actual_right :
    (assignedFuture.contract.established && assignedFuture.effective.established &&
      assignedFuture.life.transferTick assignedFuture.agreement == some 55 &&
      futureNotArisen.contract.established && futureNotArisen.effective.established false &&
      status futureOpen.effective == .unknown &&
      futureNotIdentified.contract.established false && wrongFutureCreditor.effective.established false) = true := by decide

theorem actual_prior_release_for_same_claim_blocks_later_assignment :
    (priorErlass.effective.established false &&
      outcome priorErlass.rules "discharge-and-positive-claim-history-conflict" .yes &&
      noEarlierCalled.effective.established &&
      status sameInstant.effective == .disputed &&
      status wrongHistory.effective == .unknown) = true := by decide

theorem contractual_and_intrinsic_exclusions_are_independent :
    (excluded.effective.established false &&
      (excluded.conventionalBarrier 40).established &&
      status contractualOpen.effective == .unknown &&
      laterClauseComplete.effective.established &&
      status laterClauseOpen.effective == .unknown &&
      status foreignClause.effective == .unknown &&
      structuralChange.effective.established false &&
      status openChange.effective == .unknown &&
      status foreignComparison.effective == .unknown &&
      changeWithCommerce.effective.established false) = true := by decide

theorem commercial_exception_has_two_qualifying_route_types_and_the_specific_loan_exception :
    ((commerce.commercialException 40).established && commerce.effective.established &&
      { excluded with commercial := known publicDebtor }.effective.established &&
      { excluded with commercial := known publicFund }.effective.established &&
      { excluded with commercial := known oneSide }.effective.established false &&
      { excluded with commercial := known bankLoan }.effective.established false &&
      { excluded with commercial := known onlyLoan }.effective.established &&
      { excluded with commercial := known nonMoney }.effective.established false &&
      status { excluded with commercial := known unsureBank }.effective == .unknown &&
      status foreignCommerce.effective == .unknown) = true := by decide

theorem instrument_effect_is_bound_to_its_issuer_presentation_and_the_assignees_knowledge :
    (instrument.documentException.established && status instrument.effective == .unknown &&
      instrumentAcquisition.effective.established &&
      wrongInstrument.documentException.established false &&
      knowsRestriction.documentException.established false &&
      shouldKnowRestriction.documentException.established false) = true := by decide

theorem attaching_one_portion_neither_attaches_another_nor_eliminates_contractual_prohibition :
    (attachableSalary.effective.established && protectedSalary.effective.established false &&
      status openSalary.effective == .unknown && status wrongPartProof.effective == .unknown &&
      status wrongAttachmentTime.effective == .unknown &&
      (excluded.attachable 40).established && excluded.effective.established false &&
      protectedButCommercial.effective.established false) = true := by decide

theorem transfer_needs_attachability_and_preservation_of_the_performance
    (c : Assignment) (t : Tick) :
    (c.transferGuard t).established = true →
      ((c.attachable t).established = true ∧ (c.structuralBarrier t).established false = true) := by
  intro effective
  simp [Assignment.transferGuard, Guard.all, Guard.deny, Guard.established, Bool.and_eq_true_iff] at effective
  exact ⟨effective.2.2.2.2.2.2.2, effective.2.2.2.2.2.1⟩

private def demo (id description : String) (findings : List (Branch String)) : PackageCase :=
  { id := "FORDERUNG-" ++ id, description, findings, asOf := some now,
    issues := ["Bindende Verträge, materiellrechtliche Forderungsidentität, Umfang und Pfändbarkeit sind für die bezeichnete Fallakte belegt. Andere Rechtsfolgen nach §§ 401 ff. werden gesondert beurteilt."] }

private def releaseCase (id description : String) (r : Release) : PackageCase := demo id description r.rules
private def assignCase (id description : String) (a : Assignment) : PackageCase := demo id description a.rules

def cases : List PackageCase := [
  releaseCase "ERLASSVERTRAG" "Die berechtigte Gläubigerin schließt mit dem richtigen Schuldner einen Erlassvertrag über die bestehende bezeichnete Schuld." voluntary,
  releaseCase "ERLASS-NUR-EINSEITIG" "Die Gläubigerin erklärt einseitig, dass sie verzichten wolle. Der Abschluss der bindenden Vereinbarung ist ausdrücklich verneint." unilateral,
  releaseCase "ERLASS-FALSCHER-SCHULDNER" "Der vorgelegte Vertrag wurde mit einer anderen Person geschlossen." wrongDebtor,
  releaseCase "ERLASS-FREMDE-BERECHTIGUNG" "Die vereinbarende Person ist für genau diese Schuld und im bezeichneten Zeitpunkt nicht verfügungsbefugt." notHolder,
  releaseCase "BUCHHALTUNG-NUR-MITTEILUNG" "Die Nachricht erläutert nur den aktuellen Buchungsstand und enthält kein bindendes Anerkenntnis oder Erlass." accountingPaper,
  releaseCase "NEGATIVES-ANERKENNTNIS-BESTEHEND" "Die Gläubigerin und der Schuldner erkennen vertraglich das Nichtbestehen des zuvor festgestellten Anspruchs an." confirmed,
  releaseCase "NEGATIVES-ANERKENNTNIS-BESTAND-OFFEN" "Die Beteiligten klären rechtsgeschäftlich den Bestand, der davor offen war." confirmedDisputedDebt,
  releaseCase "NEGATIVES-ANERKENNTNIS-INHALT-OFFEN" "Es ist nicht hinreichend festgestellt, ob der Vertrag gerade diese Schuld bindend ausschließen sollte." unspecifiedConfession,
  assignCase "ABTRETUNGSVERTRAG-GLAEUBIGERWECHSEL" "Bestimmte Forderung, bestehender und neuer Gläubiger, Vertragsschluss bei t40 und alle Teil-Voraussetzungen sind belegt." f,
  assignCase "ABTRETUNG-AN-SCHULDNER" "Der Erwerber ist der Schuldner der Forderung. Neben dem belegten Ablauf wird die Vereinigung der Rechtspositionen benannt." transferToDebtor,
  assignCase "ABTRETUNG-NACH-VORABTRETUNG" "Die aktuelle Inhaberin und der ursprüngliche Gläubiger sind verschiedene Personen. Der Inhaltsvergleich bezieht sich weiterhin auf den ursprünglichen Anspruch." originalRoleSurvivesFirstTransfer,
  assignCase "ABTRETUNGSVERTRAG-NICHT-GESCHLOSSEN" "Die Parteien haben nur ein schuldrechtliches Veräußerungsgeschäft belegt. Ein Abtretungsvertrag ist ausdrücklich nicht geschlossen." saleContractOnly,
  assignCase "ABTRETUNG-UNBERECHTIGTER" "Der bezeichnete Zedent ist im Zeitpunkt der beabsichtigten Übertragung nicht für diese Forderung verfügungsbefugt." wrongDisposer,
  assignCase "ABTRETUNG-FREMDER-GEGENSTAND" "Das Vertragsdokument betrifft objektiv eine andere Forderung." wrongThing,
  assignCase "ABTRETUNG-NICHT-BESTEHENDE-FORDERUNG" "Die Vereinbarung bezeichnet eine Forderung, deren Bestand im maßgeblichen Zeitpunkt ausdrücklich ausgeschlossen ist." noSuchClaim,
  assignCase "KUENFTIGE-FORDERUNG-ENTSTANDEN" "Nach dem bestimmbaren Abtretungsvertrag t40 entsteht die zugeordnete Forderung t55." assignedFuture,
  assignCase "KUENFTIGE-FORDERUNG-NOCH-NICHT-ENTSTANDEN" "Ein künftiger bestimmbarer Anspruch wurde erfasst, ist nach vollständiger Akte noch nicht entstanden." futureNotArisen,
  assignCase "KUENFTIGE-FORDERUNG-ENTSTEHUNG-OFFEN" "Rechtlich erhebliche spätere Entstehung derselben Forderung bleibt ungeklärt." futureOpen,
  assignCase "KUENFTIGE-FORDERUNG-NICHT-BESTIMMBAR" "Der Vertrag grenzt die künftig betroffene Forderung nach dem Fallbefund nicht hinreichend ab." futureNotIdentified,
  assignCase "KUENFTIGE-FORDERUNG-FREMDE-ZEIT-BERECHTIGUNG" "Die Feststellung zur Verfügungsbefugnis betrifft nur den Vertragsschluss t40, nicht den konkret später geprüften Forderungserwerb t55." wrongFutureCreditor,
  assignCase "FRUEHERER-ERLASS" "Erlass bei t20 betrifft dieselbe Forderung und denselben Umfang wie der spätere Abtretungsversuch t40." priorErlass,
  assignCase "SPAETERER-ERLASS" "Die neue Gläubigerin vereinbart erst bei t70 einen Erlass. Der frühere Erwerbszeitpunkt bleibt gesondert belegt." noEarlierCalled,
  assignCase "ERLASS-GLEICHER-ZEITSTEMPEL" "Vertraglicher Erlass und Abtretungsvertrag sind auf dieselbe Zeitmarke datiert. Ihre maßgebliche Reihenfolge bleibt ungeklärt." sameInstant,
  assignCase "ERLASS-ANDERE-FORDERUNG" "Nur ein Erlass für eine ausdrücklich andere Forderung ist vorgelegt. Die zum Fortbestand benötigte Akte bleibt offen." wrongHistory,
  assignCase "INHALTSAENDERUNG-VERHINDERT-ABTRETUNG" "Die Leistung an die neue Empfängerin würde gegenüber der ursprünglichen Gläubigerin den Leistungsinhalt rechtlich verändern." structuralChange,
  assignCase "INHALTSVERGLEICH-OFFEN" "Rechtliche Veränderung des Leistungsinhalts durch den Empfängerwechsel ist weder bewiesen noch ausgeschlossen." openChange,
  assignCase "INHALTSVERGLEICH-FREMDER-GLAEUBIGER" "Geprüft wurde die Leistung gegenüber einem anderen als dem ursprünglichen Gläubiger." foreignComparison,
  assignCase "VERTRAGLICH-ABTRETUNGSVERBOT" "Bindender Ausschluss mit dem konkret bezeichneten Schuldner, keine gesetzliche Ausnahme in der vollständig geprüften Akte. Die gesonderte Pfändbarkeit ist dennoch belegt." excluded,
  assignCase "ABTRETUNGSVERBOT-OFFEN" "Unvollständige Akte über etwaige einschlägige Abtretungsverbote." contractualOpen,
  assignCase "ABTRETUNGSVERBOT-ERST-SPAETER-AKTE-GESCHLOSSEN" "Die einzige belegte Vereinbarung wird erst nach dem Übertragungszeitpunkt geschlossen. Die vollständige Akte schließt ältere Beschränkungen aus." laterClauseComplete,
  assignCase "ABTRETUNGSVERBOT-ERST-SPAETER-AKTE-OFFEN" "Nachgewiesen ist nur der spätere Vertragsausschluss. Ob am früheren Übertragungszeitpunkt eine weitere Beschränkung bestand, bleibt offen." laterClauseOpen,
  assignCase "ABTRETUNGSVERBOT-FREMDER-SCHULDNER" "Die einschlägige Vereinbarung wird einem anderen Schuldner zugeschrieben." foreignClause,
  assignCase "HGB-GELDFORDERUNG-HANDELSGESCHAEFT" "§ 354a HGB greift bei wirklichem vertraglichem Ausschluss und für beide Seiten kaufmännischem Entstehungsgeschäft der Geldforderung." commerce,
  assignCase "HGB-OEFFENTLICHE-JURISTISCHE-PERSON" "Der besondere öffentlich-rechtliche Schuldnertyp ist belegt. Ein beiderseitiges Handelsgeschäft ist ausdrücklich ausgeschlossen." { excluded with commercial := known publicDebtor },
  assignCase "HGB-OEFFENTLICHES-SONDERVERMOEGEN" "Neben den übrigen Merkmalen ist der Schuldner als öffentlich-rechtliches Sondervermögen bestimmt." { excluded with commercial := known publicFund },
  assignCase "HGB-NUR-EINE-SEITE" "Nur bei einer Seite liegt ein Handelsgeschäft vor. Die öffentlich-rechtlichen Alternativen sind ausgeschlossen." { excluded with commercial := known oneSide },
  assignCase "HGB-KREDITINSTITUTSDARLEHEN" "Der bezeichnete Anspruch stammt aus einem Darlehensvertrag mit einer Gläubigerin, die ein Kreditinstitut ist." { excluded with commercial := known bankLoan },
  assignCase "HGB-DARLEHEN-OHNE-KREDITINSTITUT" "Darlehensforderung bei einer anderweitig qualifizierten Gläubigerin, die ausdrücklich kein Kreditinstitut ist." { excluded with commercial := known onlyLoan },
  assignCase "HGB-KEINE-GELDFORDERUNG" "Die konkret bezeichnete Forderung richtet sich nach dem Fallbefund nicht auf Geld." { excluded with commercial := known nonMoney },
  assignCase "HGB-KREDITINSTITUTSEIGENSCHAFT-OFFEN" "Im Darlehensfall ist der Kreditinstitutsstatus der Zedentin offen." { excluded with commercial := known unsureBank },
  assignCase "HGB-AUSNAHME-FUER-FREMDE-ABTRETUNG" "Die Handelsprüfung nennt eine andere Verfügung als die geprüfte Abtretung." foreignCommerce,
  assignCase "HGB-AUSNAHME-UND-INHALTSHINDERNIS" "Die enge Handelsausnahme trägt für den vertraglichen Ausschluss. Der Leistungsinhalt würde sich trotzdem ändern." changeWithCommerce,
  assignCase "URKUNDENSCHUTZ-ERGEBNIS-ZUM-EINWAND" "Die Schuldurkunde wurde vom Schuldner ausgestellt und bei Abtretung vorgelegt. Kenntnis und Kennenmüssen sind ausgeschlossen, die Erwerbswirkung braucht einen eigenen Rechtsbefund." instrument,
  assignCase "URKUNDENSCHUTZ-ERGEBNIS-AUCH-ZUM-ERWERB" "Die Urkundenvoraussetzungen liegen vor. Der besondere Erwerb ist nach dem ausgewiesenen Rechtsbefund gerade auch von diesem urkundengestützten Schutz getragen." instrumentAcquisition,
  assignCase "URKUNDE-FREMDER-AUSSTELLER" "Die vorgelegte Urkunde wurde nicht vom Schuldner der konkreten Forderung ausgestellt." wrongInstrument,
  assignCase "URKUNDE-KENNTNIS" "Die Erwerberin kennt die Abtretungsbeschränkung bei der Abtretung." knowsRestriction,
  assignCase "URKUNDE-KENNENMUESSEN" "Die Erwerberin hätte die Abtretungsbeschränkung bei der Abtretung kennen müssen." shouldKnowRestriction,
  assignCase "LOHNTEIL-PFAENDBAR" "Der rechtlich getrennt bestimmte pfändbare Teil derselben Lohnforderung wird im belegten Umfang übertragen." attachableSalary,
  assignCase "LOHNTEIL-UNPFAENDBAR" "Der rechtlich getrennt bestimmte unpfändbare Teil derselben Lohnforderung kann nicht abgetreten werden." protectedSalary,
  assignCase "LOHNTEIL-PFAENDBARKEIT-OFFEN" "Für genau diesen Anteil ist die rechtlich erhebliche Pfändbarkeit noch offen." openSalary,
  assignCase "PFAENDBARKEIT-FREMDER-TEIL" "Beantragt ist der geschützte oder noch zu klärende Teil. Der positive Vollstreckungsbefund betrifft nur einen anderen Anteil." wrongPartProof,
  assignCase "PFAENDBARKEIT-FREMDER-ZEITPUNKT" "Der vorgelegte Pfändbarkeitsbefund ist einem abweichenden Zeitpunkt zugeordnet." wrongAttachmentTime,
  assignCase "HGB-AUSNAHME-ABER-UNPFAENDBAR" "Die handelsrechtliche Ausnahme vom schuldnervertraglichen Verbot ist grundsätzlich erfüllt, das eigenständige Pfändungshindernis ist ausdrücklich festgestellt." protectedButCommercial]

end Examples

def package : Package where
  id := "claim-release-and-assignment"
  title := "Erlass, negatives Schuldanerkenntnis und Abtretung (§§ 397–400 BGB)"
  cases := Examples.cases

end GermanLegalLean.BGB.ClaimReleaseAndAssignment
