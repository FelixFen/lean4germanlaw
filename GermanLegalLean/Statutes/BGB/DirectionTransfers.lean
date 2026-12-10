import GermanLegalLean.Statutes.BGB.DirectionEvents
import GermanLegalLean.Statutes.BGB.AssignmentSpecialApplications

namespace GermanLegalLean.BGB.DirectionTransfers

open DocumentaryDirections DirectionEvents
open PerformanceBreach (Occurrence Record)
open SuretyAgreement (fact gap followedBy)
open ClaimReleaseAndAssignment (ClaimFrame Assignment)
open AssignmentSpecialApplications (ClaimRule)

abbrev transferSource := "bgb.792.1.1.contract-transfers-direction-even-before-acceptance"
abbrev writingSource := "bgb.792.1.2.transfer-declaration-must-be-in-writing"
abbrev deliverySource := "bgb.792.1.3.transfer-requires-surrender-of-direction-to-acquirer"
abbrev exclusionSource := "bgb.792.2.1.issuer-may-exclude-transfer"
abbrev visibleSource := "bgb.792.2.2.exclusion-effective-against-drawee-if-apparent-from-instruction"
abbrev communicatedSource := "bgb.792.2.2.exclusion-effective-if-communicated-before-acceptance-or-performance"
abbrev defenceSource := "bgb.792.3.1.acceptance-to-acquirer-precludes-defences-from-former-recipients-relationship"
abbrev assignmentSource := "bgb.792.3.2.other-assignment-provisions-apply-correspondingly"

structure TransferKey where
  parent : Key
  contract : String
  former : String
  acquirer : String
  deriving BEq, Repr

def TransferKey.identified (k : TransferKey) (d : Direction) : Bool :=
  k.parent == d.key && k.former == d.key.beneficiary && !k.contract.isEmpty && !k.acquirer.isEmpty &&
  k.acquirer != k.former

structure TransferHandover where
  key : TransferKey
  act : Occurrence
  legallyGivesOriginalToAcquirer : Evidence := .unknown
  followsInitialDeliveryIfAtSameTime : Evidence := .unknown
  deriving Repr

def TransferHandover.gave (h : TransferHandover) (k : TransferKey) (d : Direction) (asOf : Tick) : Guard :=
  if h.key != k then gap deliverySource "Originalaushändigung zwischen den Parteien des gleichen Übertragungsvertrags"
  else .all [
    h.act.observed asOf "Aushändigung der konkreten Originalanweisung an den bezeichneten Dritten" [deliverySource],
    followedBy d.delivered.physicallyGiven h.act h.followsInitialDeliveryIfAtSameTime deliverySource,
    fact deliverySource "Originalurkunde wurde zur Durchführung dieser Übertragung tatsächlich ausgehändigt"
      h.legallyGivesOriginalToAcquirer]

structure ExclusionNotice where
  message : DirectionEvents.Communication
  refersToExclusion : String
  reportsExactlyTheIssuersExclusion : Evidence := .unknown
  afterExclusionIfAtSameTime : Evidence := .unknown
  deriving Repr

structure Exclusion where
  key : Key
  maker : String
  declaration : Occurrence
  legallyExcludesThisTransfer : Evidence := .unknown
  actuallyApparentFromThisDocument : Evidence := .unknown
  communicated : Option ExclusionNotice := none
  beforeTransferIfAtSameTime : Evidence := .unknown
  deriving Repr

def Exclusion.issued (x : Exclusion) (d : Direction) (asOf : Tick) : Guard :=
  if x.key != d.key || x.maker != d.key.issuer then
    gap exclusionSource "Ausschluss durch den Anweisenden für genau diese Anweisung"
  else .all [
    x.declaration.observed asOf "Belegte Erklärung des Übertragungsausschlusses" [exclusionSource],
    fact exclusionSource "Der Anweisende hat die Übertragung im geprüften sachlichen Umfang ausgeschlossen"
      x.legallyExcludesThisTransfer]

def Exclusion.applicableAtTransfer (x : Exclusion) (d : Direction) (atTransfer : Tick) : Guard := .all [
  x.issued d atTransfer,
  if x.declaration.atTime == atTransfer then
    fact exclusionSource "Der Ausschluss galt bei Vollzug der Übertragung bereits innerhalb derselben Zeitmarke"
      x.beforeTransferIfAtSameTime
  else .check "Der tatsächliche Ausschluss liegt zeitlich vor Vollzug der Übertragung" (x.declaration.atTime < atTransfer)]

def Exclusion.visibleToDrawee (x : Exclusion) (d : Direction) (asOf : Tick) : Guard := .all [
  x.issued d asOf, d.deliveredWithAuthority asOf visibleSource,
  fact visibleSource "Der konkrete Übertragungsausschluss ist aus genau dieser Anweisungsurkunde zu entnehmen"
    x.actuallyApparentFromThisDocument]

def Exclusion.communicatedToDrawee (x : Exclusion) (d : Direction) (h : BindingHistory) (asOf : Tick) : Guard :=
  let src := communicatedSource
  match x.communicated with
  | none => gap src "Mitteilung des Ausschlusses durch den Anweisenden an den konkret Angewiesenen"
  | some notice =>
    let declaration := notice.message
    if declaration.key != d.key || declaration.actor != d.key.issuer || declaration.counterpart != d.key.drawee ||
       notice.refersToExclusion != x.declaration.name then
      gap src "Mitteilung derselben Ausschlusserklärung mit richtigem Absender und Empfänger"
    else
      let (arrival,date) := declaration.arrival asOf src
      .all [x.issued d asOf, arrival,
        fact src "Die konkret zugegangene Nachricht gibt den erklärten Ausschluss rechtlich zutreffend wieder"
          notice.reportsExactlyTheIssuersExclusion,
        if x.declaration.name == declaration.issued.name then
          if x.declaration.atTime != declaration.issued.atTime then
            fact src "Zwei Daten derselben Ausschlusserklärung sind widersprüchlich" .disputed
          else .top
        else followedBy x.declaration declaration.issued notice.afterExclusionIfAtSameTime src,
        match date with
        | some cutoff => .all [
          .deny (h.priorAcceptance d asOf cutoff src),
          .deny (h.priorPerformance d asOf cutoff src)]
        | none => gap src "Wirksamer Mitteilungszeitpunkt vor Annahme oder Leistung"]

structure Transfer where
  key : TransferKey
  conclusion : Occurrence
  settledConveyanceAgreement : Evidence := .unknown
  formerHasRightToTransferAtCompletion : Evidence := .unknown
  operativeDeclaration : String
  formEvidenceIsForThisDeclaration : Evidence := .unknown
  writing : Form.Facts := {}
  surrender : Option TransferHandover := none
  exclusion : Record Exclusion := {}
  revocations : Record RevocationCase := {}

def Transfer.contract (t : Transfer) (d : Direction) (asOf : Tick) : Guard := .all [
  .check "Betroffene Anweisung, Übertragender und bezeichnete Person des Erwerbers gehören zum konkreten Vertrag"
    (t.key.identified d),
  d.deliveredWithAuthority asOf transferSource,
  t.conclusion.observed asOf "Nachgewiesener Vertrag zwischen Anweisungsempfänger und Erwerber" [transferSource],
  fact transferSource "Die Beteiligten haben sich gerade über die Übertragung der bezeichneten Anweisung geeinigt"
    t.settledConveyanceAgreement]

def Transfer.written (t : Transfer) (d : Direction) (asOf : Tick) : Guard := .all [
  t.contract d asOf,
  .check "Die im Übertragungsvertrag maßgebliche Verfügungserklärung ist bezeichnet und einzeln geprüft"
    (!t.operativeDeclaration.isEmpty && !t.writing.declarations.isContract),
  fact writingSource "Formakte betrifft diese wirksame und für den Vertrag tatsächlich maßgebliche Übertragungserklärung"
    t.formEvidenceIsForThisDeclaration,
  Form.writtenForm t.writing]

def Transfer.handed (t : Transfer) (d : Direction) (asOf : Tick) : Guard :=
  match t.surrender with
  | some original => original.gave t.key d asOf
  | none => gap deliverySource "Beleg für die zur Übertragung gehörende Aushändigung der Anweisungsurkunde"

def Transfer.barred (t : Transfer) (d : Direction) (time : Tick) : Guard :=
  t.exclusion.guard "Rechtlich maßgeblicher Ausschluss der genau bezeichneten Übertragung durch den Anweisenden"
    [exclusionSource] (fun x => x.applicableAtTransfer d time)

def Transfer.effective (t : Transfer) (d : Direction) (asOf : Tick) : Guard × Option Tick :=
  let date := t.surrender.map (fun s => max t.conclusion.atTime s.act.atTime)
  let (position,available) := match date with
    | some time => (.all [notRevokedBy t.revocations d time,
        fact transferSource "Bei Vollzug war der bisherige Anweisungsempfänger zur bezeichneten Verfügung befugt"
          t.formerHasRightToTransferAtCompletion], .deny (t.barred d time))
    | none => (gap transferSource "Maßgeblicher Übergangszeitpunkt für die zu prüfende Übertragungsbefugnis",
        gap exclusionSource "Ein Ausschluss muss zum festgestellten Vollzug der Übertragung geprüft werden")
  let g := Guard.all [t.written d asOf,t.handed d asOf,position,available]
  (g, if g.established then date else none)

def Transfer.evenBeforeAcceptance (t : Transfer) (d : Direction) (h : BindingHistory) (asOf : Tick) : Guard :=
  let (completed,date) := t.effective d asOf
  .all [completed,
    match date with
    | some time => .deny (h.priorAcceptance d asOf time transferSource)
    | none => gap transferSource "Zeitlich zugeordneter Eintritt der Übertragung"]

structure AcquirerAcceptance where
  key : TransferKey
  manifestation : DirectionEvents.Communication
  inWritingOnOriginal : Evidence := .unknown
  formFacts : Form.DeclarationFacts := {}
  includedOnHandover : Evidence := .unknown
  beforeHandoverIfAtSameTime : Evidence := .unknown
  deriving Repr

def AcquirerAcceptance.effective (a : AcquirerAcceptance) (t : Transfer) (d : Direction)
    (asOf : Tick) : Guard :=
  if a.key != t.key || a.manifestation.key != d.key || a.manifestation.actor != d.key.drawee ||
     a.manifestation.counterpart != t.key.acquirer then
    gap defenceSource "Gegenüber genau dem Erwerber erklärte Annahme des konkreten Angewiesenen"
  else
    let (actual,date) := t.effective d asOf
    let (arrival,reached) := a.manifestation.arrival asOf defenceSource
    let timelyArrival := match reached,date with
      | some r,some completes => .all [arrival,.check "Zugang erfolgte nach oder bei Erwerb der Anweisung" (completes ≤ r)]
      | _,_ => .all [arrival,gap defenceSource "Zugang des Annahmevermerks zum Zeitpunkt des Erwerbs"]
    let early := match t.surrender,date with
      | some transaction,some effectiveAt =>
        .all [a.manifestation.issued.observed asOf "Vor Übergabe gesetzte Annahme gegenüber dem Erwerber" [defenceSource],
          followedBy a.manifestation.issued transaction.act a.beforeHandoverIfAtSameTime defenceSource,
          .check "Mit der Übergabe erwarb der benannte Empfänger auch die Anweisung" (transaction.act.atTime == effectiveAt),
          fact defenceSource "Der gegenüber dem Erwerber bestimmte Vermerk war Teil des übergebenen Originals"
            a.includedOnHandover,
          fact defenceSource "Der Vermerk enthält das rechtlich einschlägige Annahmeversprechen gegenüber diesem Erwerber"
            a.manifestation.legallyAssignedMessage]
      | _,_ => gap defenceSource "An den Erwerber übergebener früherer Annahmevermerk"
    .all [actual,
      fact defenceSource "Gegenüber dem Erwerber abgegebene Annahme steht auf genau dieser Anweisung"
        a.inWritingOnOriginal,
      Form.writtenPaper {declarations := .single a.formFacts}, .any [timelyArrival,early]]

structure FormerDefence where
  key : TransferKey
  debtor : String
  against : String
  legalRelationship : String
  objectionId : String
  provedAvailableFromPriorPartyRelation : Evidence := .unknown
  deriving Repr

def FormerDefence.priorRelation (o : FormerDefence) (t : Transfer) (d : Direction) : Guard :=
  if o.key != t.key then gap defenceSource "Einwendung aus dem Rechtsverhältnis der genau bezeichneten früheren Parteien"
  else .all [
    .check "Die Einwendung wird aus dem Rechtsverhältnis zwischen genau diesem Angewiesenen und dem bisherigen Empfänger hergeleitet"
      (o.debtor == d.key.drawee && o.against == t.key.former && !o.legalRelationship.isEmpty && !o.objectionId.isEmpty),
    fact defenceSource "Die Einwendung beruht rechtlich auf diesem Verhältnis"
      o.provedAvailableFromPriorPartyRelation]

def FormerDefence.excludedAfterAcceptance (o : FormerDefence) (t : Transfer) (d : Direction)
    (a : AcquirerAcceptance) (asOf : Tick) : Guard :=
  .all [o.priorRelation t d,a.effective t d asOf]

private def Transfer.comparedClaim (t : Transfer) (d : Direction) (asOf : Tick) : ClaimFrame :=
  ⟨⟨⟨d.key.document,"Anweisung gemäß § 783 BGB",d.key.drawee,t.key.former⟩,.whole⟩,
    asOf,.yes,d.versionAppliesToThisRelationship⟩

def Transfer.assignmentForComparison (t : Transfer) (d : Direction) (asOf : Tick) :
    Option AssignmentConsequences.Facts := do
  let (actual,time) := t.effective d asOf
  if !actual.established then none else
    let occurred ← time
    let frame := t.comparedClaim d asOf
    let portion := frame.portion
    let agreement : ClaimReleaseAndAssignment.Agreement :=
      ⟨t.key.contract,t.key.former,t.key.acquirer,portion,t.conclusion,t.settledConveyanceAgreement,.yes⟩
    let transfer : Assignment := {
      claim := frame, agreement := agreement
      creditor := ⟨portion,t.key.former,occurred,t.formerHasRightToTransferAtCompletion⟩
      life := .existing d.delivered.physicallyGiven .yes
    }
    return ⟨transfer,.special ⟨AssignmentConsequences.TransferRef.of transfer,
      ⟨t.key.contract ++ " · Vollzug der Anweisungsübertragung",occurred,.yes⟩,.other,.yes⟩⟩

def FormerDefence.mayBePreserved (o : FormerDefence) (t : Transfer) (d : Direction)
    (objection : AssignmentConsequences.Defence) (acquirerAcceptance : Record AcquirerAcceptance)
    (asOf : Tick) : Guard :=
  let src := assignmentSource
  match t.assignmentForComparison d asOf with
  | none => .all [(t.effective d asOf).1,gap src "Wirksame Übertragung der Anweisung für die entsprechende Abtretungsprüfung"]
  | some adapted => .all [
    o.priorRelation t d,
    .check "Historische Einwendung ist mit demselben Rechtsverhältnis und dem konkreten zugeordneten Vorgang belegt"
      (objection.id == o.objectionId),
    .deny (acquirerAcceptance.guard "Rechtswirksame Annahme gegenüber dem Erwerber selbst"
      [defenceSource] (fun a => a.effective t d asOf)),
    objection.preserved adapted]

def Transfer.noticeMatter (t : Transfer) (d : Direction) (asOf : Tick) : AssignmentNoticeAndCertificate.Matter :=
  let frame := t.comparedClaim d asOf
  ⟨frame,⟨frame.portion,t.key.contract,t.key.former,t.key.acquirer⟩⟩

def Transfer.noticeOpposable (t : Transfer) (d : Direction) (notice : AssignmentNoticeAndCertificate.Mode)
    (withdrawal : Record AssignmentNoticeAndCertificate.Withdrawal) (asOf : Tick)
    (correspondsToThisDirection : Evidence) : Guard :=
  let actual := (t.effective d asOf).1
  let transferStatus : Evidence := if actual.established then .yes else if actual.established false then .no else .unknown
  let adapted : AssignmentNoticeAndCertificate.NoticeFacts := ⟨t.noticeMatter d asOf,notice,transferStatus,withdrawal⟩
  .all [
    .check "Die Anzeige betrifft dieselbe Anweisung, den Angewiesenen und die bezeichneten Beteiligten des möglichen Erwerbs"
      (t.key.identified d),
    operativeAuthority d t.revocations asOf,
    fact assignmentSource "Für die genau bezeichnete Anzeige bleibt die entsprechende Anwendung des § 409 eröffnet"
      correspondsToThisDirection,
    adapted.opposable]

inductive CorrespondenceAspect where
  | basicTransferRequirements
  | effectOfTransferExclusion
  | priorDefenceFromFormerRecipient
  | otherAspect (rule : ClaimRule) (preciseQuestion : String)
  deriving Repr

def CorrespondenceAspect.corresponds (a : CorrespondenceAspect)
    (t : Transfer) (d : Direction) (asOf : Tick) (isRemainingApplicableQuestion : Evidence) : Guard :=
  match a with
  | .basicTransferRequirements | .effectOfTransferExclusion => .bottom
  | .priorDefenceFromFormerRecipient => gap assignmentSource "§ 404 wird für diese Frage zusammen mit § 792 Abs. 3 Satz 1 geprüft"
  | .otherAspect rule question => .all [
    (t.effective d asOf).1,
    .check "Vergleichsregel betrifft eine verbleibende Teilfrage mit eigener Regelungsweise"
      (!question.isEmpty && rule != .section398 && rule != .section399 && rule != .section404 && rule != .section409),
    fact assignmentSource "Die bezeichnete andere Abtretungsregel ist im konkreten verbleibenden Sachbereich entsprechend anwendbar"
      isRemainingApplicableQuestion]

end GermanLegalLean.BGB.DirectionTransfers
