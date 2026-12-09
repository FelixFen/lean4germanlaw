import GermanLegalLean.Statutes.BGB.AssignmentConsequences
import GermanLegalLean.Statutes.BGB.AssignmentNoticeAndCertificate

namespace GermanLegalLean.BGB.AssignmentSpecialApplications

open AssignmentConsequences (TransferRef)
open AssignmentDebtorProtection (TransferKey Transfer Action)
open ClaimReleaseAndAssignment (Assignment ClaimFrame PartRef)
open PerformanceBreach (Occurrence)

abbrev cashNoticeSource := "bgb.411.1.notify-disbursing-office-by-authenticated-instrument"
abbrev ignoranceSource := "bgb.411.2.statutory-ignorance-until-notified"
abbrev byLawSource := "bgb.412.1.corresponding-application-to-legal-succession"
abbrev rightsSource := "bgb.413.1.corresponding-application-to-other-rights"
abbrev specialLawsSource := "bgb.413.1.other-provision-of-law-governs"

private def fact (src label : String) (value : Evidence) : Guard := .fact label value [src]
private def gap (src label : String) : Guard := fact src label .unknown
private def branch (id : String) (sources : List String) (subject outcome : String) (guard : Guard)
    (time : Option Tick := none) : Branch String :=
  ⟨"assignment-special-" ++ id,sources,subject,outcome,guard,if guard.established then time else none⟩

inductive ServiceRole where
  | militaryPerson (qualifiedAsStatutoryCategory : Evidence)
  | civilServant (qualifiedAsStatutoryCategory : Evidence)
  | clergy (qualifiedAsStatutoryCategory : Evidence)
  | teacher (institution : String) (teachesThere publicEducationalInstitution : Evidence)
  | other | unknown | disputed
  deriving Repr

def ServiceRole.covered : ServiceRole → Guard
  | .militaryPerson e => fact cashNoticeSource "Militärperson im Sinne des § 411" e
  | .civilServant e => fact cashNoticeSource "Beamter im Sinne des § 411" e
  | .clergy e => fact cashNoticeSource "Geistlicher im Sinne des § 411" e
  | .teacher institution teaches publicInstitution => .all [
    .check "Die Unterrichtsanstalt ist namentlich bestimmt" !institution.isEmpty,
    fact cashNoticeSource ("Lehrtätigkeit an " ++ institution) teaches,
    fact cashNoticeSource "Die Anstalt ist eine öffentliche Unterrichtsanstalt im Sinne der Vorschrift" publicInstitution]
  | .other => .bottom
  | .unknown => gap cashNoticeSource "Berufsgruppe des bisherigen Gläubigers bei der Abtretung"
  | .disputed => fact cashNoticeSource "Berufsgruppe ist streitig" .disputed

inductive ServiceBenefit where
  | serviceIncome (legallyQualified : Evidence)
  | waitingAllowance (legallyQualified : Evidence)
  | retirementPension (legallyQualified : Evidence)
  | other | unknown | disputed
  deriving Repr

def ServiceBenefit.covered : ServiceBenefit → Guard
  | .serviceIncome e => fact cashNoticeSource "Zugeordnete Forderung auf Diensteinkommen" e
  | .waitingAllowance e => fact cashNoticeSource "Zugeordnete Forderung auf Wartegeld" e
  | .retirementPension e => fact cashNoticeSource "Zugeordnete Forderung auf Ruhegehalt" e
  | .other => .bottom
  | .unknown => gap cashNoticeSource "Art der genau bezeichneten Bezüge"
  | .disputed => fact cashNoticeSource "Art der zugeordneten Bezüge ist streitig" .disputed

structure CashOfficeRef where
  transfer : TransferRef
  office : String
  deriving BEq, Repr

structure ServiceIncomeFinding where
  cashReference : CashOfficeRef
  asRecordedAt : Tick
  serviceHolder : String
  role : ServiceRole
  benefit : ServiceBenefit
  theseAreBenefitsOfThisPersonInThisRole : Evidence := .unknown
  legallyTransferableExtentOfThatBenefit : Evidence := .unknown
  designatedDisbursingOfficeInThisPeriod : Evidence := .unknown
  deriving Repr

structure CashOfficeFacts where
  acquisition : AssignmentConsequences.Facts
  finding : ServiceIncomeFinding
  deriving Repr

def CashOfficeFacts.at (f : CashOfficeFacts) (time : Tick) : Guard :=
  f.acquisition.atAcquisition cashNoticeSource fun allotted => .all [
    .check "Bezugspunkt liegt im beobachteten Zeitraum ab konkreter Abtretung"
      (allotted ≤ time && time ≤ f.acquisition.asOf),
    .check "Berufs- und Leistungsbefund ist zum Übergang für diese Forderung, den Altgläubiger und diese Zahlstelle festgestellt"
      (f.finding.cashReference.transfer == f.acquisition.ref && f.finding.asRecordedAt == allotted &&
       f.finding.serviceHolder == f.acquisition.ref.former && !f.finding.cashReference.office.isEmpty),
    f.finding.role.covered,f.finding.benefit.covered,
    fact cashNoticeSource "Gerade der übertragene Anspruch stammt aus Bezügen dieses bisherigen Gläubigers in der bezeichneten rechtlichen Funktion"
      f.finding.theseAreBenefitsOfThisPersonInThisRole,
    fact cashNoticeSource "Die Prüfung der Pfändbarkeit und sonstiger Übertragungshindernisse sieht den konkret benannten Leistungsanteil als übertragbar an"
      f.finding.legallyTransferableExtentOfThatBenefit,
    fact cashNoticeSource "Die bezeichnete Kasse zahlt gerade diese Bezüge im betrachteten Benachrichtigungszeitraum aus"
      f.finding.designatedDisbursingOfficeInThisPeriod]

structure InstrumentKey where
  reference : CashOfficeRef
  id : String
  issuer : String
  issuedTime : Tick
  deriving BEq, Repr

inductive OfficialMode where
  | signatureOrMark | certifiedCopy
  deriving BEq, Repr

structure OfficialAuthentication where
  authority : String
  event : Occurrence
  mode : OfficialMode
  competentForThisAuthenticationAndOffice : Evidence := .unknown
  formallyAuthenticatedUnderApplicableAdministrativeLaw : Evidence := .unknown
  procedureAndInstrumentQualifyUnderSection411 : Evidence := .unknown
  deriving Repr

def OfficialAuthentication.valid (a : OfficialAuthentication) (asOf : Tick) : Guard :=
  .all [.check "Amtlich beglaubigende Stelle ist bestimmt" !a.authority.isEmpty,
    a.event.observed asOf "Amtliche Beglaubigung der bezeichneten Urkunde" [cashNoticeSource],
    fact cashNoticeSource "Zuständige Stelle im einschlägigen Verwaltungsverfahrensrecht und für die bezeichnete Vorlage"
      a.competentForThisAuthenticationAndOffice,
    fact cashNoticeSource (match a.mode with
      | .signatureOrMark => "Amtliche Beglaubigung der Unterschrift oder des Handzeichens unter der Erklärung"
      | .certifiedCopy => "Amtliche Beglaubigung der Übereinstimmung der Abschrift mit der Vorlage")
      a.formallyAuthenticatedUnderApplicableAdministrativeLaw,
    fact cashNoticeSource "Das konkret festgestellte Verfahren und die beglaubigte Urkunde genügen § 411"
      a.procedureAndInstrumentQualifyUnderSection411]

inductive Certification where
  | publicAuthentication (certifiedAt : Occurrence) (form : Form.Facts)
  | official (proof : OfficialAuthentication)
  | uncertified | unknown | disputed
  deriving Repr

structure Authentication where
  instrument : InstrumentKey
  mode : Certification
  deriving Repr

def Authentication.validAt (a : Authentication) (k : InstrumentKey) (time : Tick) : Guard := .all [
  .check "Beglaubigung ist genau dieser Urkunde und Fassung zugeordnet" (a.instrument == k),
  (match a.mode with
   | .publicAuthentication event form => .all [
     .check "Rechtlich erhebliche Ausstellung der Urkunde liegt spätestens bei der öffentlichen Beglaubigung vor"
       (k.issuedTime ≤ event.atTime),
     event.observed time "Beglaubigung oder ihr gesetzlich geregelter Ersatz" [cashNoticeSource],
     .check "Die Formprüfung erfasst die Erklärung des Ausstellers als einzelne Urkundenerklärung"
       (!form.declarations.isContract),
     Form.authenticationForm { form with authenticationChoice := .unrestricted }]
   | .official p => .all [
     .check "Amtliche Beglaubigung setzt die zu beglaubigende Urkunde spätestens an diesem Zeitpunkt voraus"
       (k.issuedTime ≤ p.event.atTime),p.valid time]
   | .uncertified => .bottom
   | .unknown => gap cashNoticeSource "Öffentliche oder amtliche Beglaubigung gerade dieser Urkundenfassung"
   | .disputed => fact cashNoticeSource "Qualifizierte Beglaubigung ist streitig" .disputed)]

structure CashInstrument where
  key : InstrumentKey
  issued : Evidence := .unknown
  authenticFromFormerConfirmsThisAssignment : Evidence := .unknown
  authentication : Option Authentication := none
  deriving Repr

structure CashHandover where
  instrument : CashInstrument
  sender : String
  receiver : String
  received : Occurrence
  legalHandoverOfThisVersion : Evidence := .unknown
  legallyOperativeAtSharedTime : Evidence := .unknown
  deriving Repr

def CashHandover.complies (n : CashHandover) (f : CashOfficeFacts) (time : Tick) : Guard :=
  let src := cashNoticeSource
  let k := n.instrument.key
  .all [f.at time,
    .check "Tatsächlich zu übergebende Urkunde gehört zur richtigen Forderung, Aussteller und auszahlenden Kasse"
      (k.reference == f.finding.cashReference && k.issuer == f.acquisition.ref.former && !k.id.isEmpty &&
       !n.sender.isEmpty && n.receiver == f.finding.cashReference.office && k.issuedTime ≤ n.received.atTime),
    (match f.acquisition.transferAt with
     | some t =>
       if t == n.received.atTime then
         fact src "Bei gemeinsamer Zeitmarke ist die Urkunde rechtlich mit oder nach Eintritt der erfolgten Abtretung ausgehändigt"
           n.legallyOperativeAtSharedTime
       else .check "Aushändigung folgt auf die konkrete Abtretung" (t < n.received.atTime)
     | none => gap src "Wirksamer Übergangszeitpunkt der in der Urkunde bezeichneten Forderung"),
    fact src "Der bezeichnete ehemalige Gläubiger hat gerade dieses Dokument ausgestellt" n.instrument.issued,
    fact src "Der Urkundeninhalt bestätigt authentisch die konkrete Abtretung und ihren Umfang"
      n.instrument.authenticFromFormerConfirmsThisAssignment,
    (match n.instrument.authentication with
     | some a => a.validAt k n.received.atTime
     | none => gap src "Zuordenbarer öffentlicher oder amtlicher Beglaubigungsnachweis"),
    n.received.observed time "Dokument bei der konkret auszahlenden Kasse erhalten" [src],
    fact src "Die Übergabe genau dieser beglaubigten Fassung erfüllt rechtlich die Aushändigung an die Kasse"
      n.legalHandoverOfThisVersion]

structure NoticeDocket where
  cashReference : CashOfficeRef
  handovers : List CashHandover := []
  closedThrough : Option Tick := none
  includesAllRelevantHandoversByItsEnd : Evidence := .unknown
  deriving Repr

def NoticeDocket.notified (d : NoticeDocket) (f : CashOfficeFacts) (time : Tick) : Guard :=
  if d.cashReference != f.finding.cashReference then
    gap cashNoticeSource "Benachrichtigungsakte gerade dieser Kasse und dieses Übergangs"
  else
    let further := match d.closedThrough with
      | some cutoff => if time ≤ cutoff && cutoff ≤ f.acquisition.asOf then
          fact cashNoticeSource "Eine weitere rechtlich erhebliche Aushändigung ist bis zum geprüften Zeitpunkt möglich"
            (absentEvidence d.includesAllRelevantHandoversByItsEnd)
        else gap cashNoticeSource "Vollständigkeit der Übergabeakte bis zum maßgeblichen Zeitpunkt"
      | none => gap cashNoticeSource "Vollständigkeit der Übergabeakte bis zum maßgeblichen Zeitpunkt"
    .all [f.at time,.any (d.handovers.map (·.complies f time) ++ [further])]

structure ActualOfficeKnowledge where
  reference : CashOfficeRef
  atTime : Tick
  actuallyKnew : Evidence := .unknown
  deriving Repr

structure ServiceNoticeReview where
  facts : CashOfficeFacts
  noticeHistory : NoticeDocket
  asOf : Tick
  actualKnowledge : Option ActualOfficeKnowledge := none
  deriving Repr

def ServiceNoticeReview.noticeRequired (r : ServiceNoticeReview) : Guard := r.facts.at r.asOf

def ServiceNoticeReview.statutoryIgnorance (r : ServiceNoticeReview) : Guard :=
  .all [r.noticeRequired,.deny (r.noticeHistory.notified r.facts r.asOf)]

def ServiceNoticeReview.observedKnowledge (r : ServiceNoticeReview) : Guard :=
  let src := ignoranceSource
  .all [r.noticeRequired, match r.actualKnowledge with
  | some report => if report.reference == r.facts.finding.cashReference && report.atTime == r.asOf then
      fact src "Tatsächliche Kenntnis der Zahlstelle, unabhängig von der Fiktion" report.actuallyKnew
    else gap src "Kenntnisbeleg der richtigen Kasse am konkreten Bezugspunkt"
  | none => gap src "Tatsächliche Kenntnis oder Unkenntnis der Kasse"]

def ServiceNoticeReview.findings (r : ServiceNoticeReview) : List (Branch String) :=
  let f := r.facts
  let subject := f.acquisition.subject ++ " · auszahlende Kasse " ++ f.finding.cashReference.office
  [branch "411-office-notice-required" [cashNoticeSource] subject
    "Die auszahlende Kasse ist durch Aushändigung einer vom bisherigen Gläubiger ausgestellten öffentlich oder amtlich beglaubigten Urkunde zu benachrichtigen."
    r.noticeRequired f.acquisition.transferAt,
   branch "411-qualifying-notification-observed" [cashNoticeSource] subject
    "Bis zum Bezugspunkt ist eine qualifizierte Aushändigung an die bezeichnete Kasse nachgewiesen."
    (r.noticeHistory.notified f r.asOf),
   branch "411-statutory-ignorance" [ignoranceSource,cashNoticeSource] subject
    "Zum bezeichneten Zeitpunkt gilt die Abtretung gegenüber der Kasse wegen fehlender qualifizierter Benachrichtigung als unbekannt."
    r.statutoryIgnorance (some r.asOf),
   branch "411-actual-knowledge-separately-proven" [ignoranceSource] subject
    "Tatsächliche Kenntnis der Kasse ist für denselben Zeitpunkt eigenständig belegt."
    r.observedKnowledge (some r.asOf)]

inductive ClaimRule where
  | section398 | section399 | section400 | section401 | section402 | section403 | section404
  | section405 | section406 | section407 | section408 | section409 | section410 | section411 | section412
  deriving BEq, DecidableEq, Repr

def ClaimRule.number : ClaimRule → Nat
  | .section398 => 398 | .section399 => 399 | .section400 => 400 | .section401 => 401
  | .section402 => 402 | .section403 => 403 | .section404 => 404 | .section405 => 405
  | .section406 => 406 | .section407 => 407 | .section408 => 408 | .section409 => 409
  | .section410 => 410 | .section411 => 411 | .section412 => 412

def ClaimRule.label (r : ClaimRule) : String := s!"§ {r.number} BGB"

def section412Rules : List ClaimRule := [
  .section399,.section400,.section401,.section402,.section403,.section404,
  .section406,.section407,.section408,.section409,.section410]

inductive SatisfactionMethod where
  | ordinaryPerformance | deposit | setoff | other (namedMode : String)
  deriving Repr

def SatisfactionMethod.description : SatisfactionMethod → String
  | .ordinaryPerformance => "Leistung"
  | .deposit => "Hinterlegung"
  | .setoff => "Aufrechnung"
  | .other mode => mode

structure Satisfaction where
  transfer : TransferKey
  debtorOfPaidClaim : String
  performed : Occurrence
  payer : String
  payee : String
  method : SatisfactionMethod
  satisfiesInTheClaimExtentUnderTheNamedStatute : Evidence := .unknown
  deriving Repr

def Satisfaction.supports (p : Satisfaction) (key : TransferKey) (when : Occurrence)
    (asOf : Tick) : Guard := .all [
  .check "Befriedigung betrifft den Erwerber als Leistenden, bisherigen Gläubiger und denselben Anspruchsumfang"
    (p.transfer == key && p.debtorOfPaidClaim == key.debtor && p.payer == key.toCreditor &&
     p.payee == key.fromCreditor && p.performed.name == when.name && p.performed.atTime == when.atTime &&
     !p.method.description.isEmpty),
  p.performed.observed asOf ("Befriedigung durch " ++ p.method.description) [byLawSource],
  fact byLawSource "Wirksame Befriedigung des Gläubigers in dem rechtlich geprüften, auf diesen Anspruch bezogenen Umfang"
    p.satisfiesInTheClaimExtentUnderTheNamedStatute]

structure NamedGround where
  citation : String
  transfer : TransferKey
  trigger : Occurrence
  lawProvidesThisExactTransferOnThisTrigger : Evidence := .unknown
  deriving Repr

inductive LegalGround where
  | executionRedemption (payment : Satisfaction) (qualifiedThirdPartyRight : Evidence)
  | jointDebtor (payment : Satisfaction) (recourseAgainstThisCodebtorInThisExtent : Evidence)
  | surety (payment : Satisfaction) (paidAsSuretyForThisPrincipal : Evidence)
  | anotherStatute (ground : NamedGround)
  | contractOnly | unknown | disputed
  deriving Repr

def LegalGround.label : LegalGround → String
  | .executionRedemption .. => "§ 268 Abs. 3 Satz 1 BGB"
  | .jointDebtor .. => "§ 426 Abs. 2 Satz 1 BGB"
  | .surety .. => "§ 774 Abs. 1 Satz 1 BGB"
  | .anotherStatute g => g.citation
  | .contractOnly => "nur rechtsgeschäftliche Abtretung"
  | .unknown => "gesetzliche Grundlage offen"
  | .disputed => "gesetzliche Grundlage streitig"

def LegalGround.applies (ground : LegalGround) (key : TransferKey) (boundary : Occurrence)
    (asOf : Tick) : Guard :=
  match ground with
  | .executionRedemption p entitlement => .all [p.supports key boundary asOf,
    .check "Ablösungsberechtigter Dritter ist vom Schuldner verschieden" (key.toCreditor != key.debtor),
    fact byLawSource "Ablösungsrecht des Dritten besteht wegen der konkret betriebenen Vollstreckung nach § 268 Absatz 1"
      entitlement]
  | .jointDebtor p recourse => .all [p.supports key boundary asOf,
    .check "Ausgleich betrifft einen anderen Gesamtschuldner als den Leistenden" (key.toCreditor != key.debtor),
    fact byLawSource "Leistender ist Gesamtschuldner und hat im geprüften Umfang einen Ausgleichsanspruch gegen genau diesen Mitschuldner"
      recourse]
  | .surety p qualifies => .all [p.supports key boundary asOf,
    .check "Bürge und Hauptschuldner sind in den getrennten Rollen bestimmt" (key.toCreditor != key.debtor),
    fact byLawSource "Befriedigung wurde gerade als Bürge für die Forderung gegen diesen Hauptschuldner bewirkt" qualifies]
  | .anotherStatute g => .all [
    .check "Spezialgesetz und dessen Übergangstatbestand betreffen genau diese Forderung zum betrachteten Ereignis"
      (!g.citation.isEmpty && g.transfer == key && g.trigger.name == boundary.name &&
       g.trigger.atTime == boundary.atTime),
    g.trigger.observed asOf "Gesetzlicher Auslöser" [byLawSource],
    fact byLawSource ("Das anwendbare Gesetz führt bei diesem Ereignis den konkret bezeichneten Übergang herbei · " ++ g.citation)
      g.lawProvidesThisExactTransferOnThisTrigger]
  | .contractOnly => .bottom
  | .unknown => gap byLawSource "Anwendbare gesetzliche Grundlage des konkreten Übergangs"
  | .disputed => fact byLawSource "Gesetzlicher Übergangsgrund ist streitig" .disputed

structure SuccessionFacts where
  claim : ClaimFrame
  key : TransferKey
  transferAt : Occurrence
  basis : LegalGround
  formerHeldRightsInThatExtentJustBefore : Evidence := .unknown
  underlyingSuccessionLimitsRespected : Evidence := .unknown
  deriving Repr

def SuccessionFacts.qualifies (s : SuccessionFacts) : Guard := .all [
  s.claim.scope byLawSource,
  .check "Gesetzlicher Übergang ist mit dieser Forderung und denselben beiden Gläubigern bezeichnet"
    (s.claim.portion == s.key.claim && !s.key.id.isEmpty && !s.key.fromCreditor.isEmpty &&
      !s.key.toCreditor.isEmpty && s.key.fromCreditor != s.key.toCreditor && !s.transferAt.name.isEmpty),
  s.transferAt.observed s.claim.asOf "Eintritt des konkret bezeichneten Übergangstatbestands" [byLawSource],
  fact byLawSource "Abgrenzbarer Anspruch stand unmittelbar vorher dem bezeichneten bisherigen Gläubiger zu"
    s.formerHeldRightsInThatExtentJustBefore,
  s.basis.applies s.key s.transferAt s.claim.asOf,
  fact byLawSource "Weitere Wirksamkeits- und Umfangsfragen gerade dieses gesetzlichen Übergangs sind insoweit geklärt"
    s.underlyingSuccessionLimitsRespected]

def SuccessionFacts.corresponding (s : SuccessionFacts) (rule : ClaimRule) : Guard := .all [
  .check (rule.label ++ " gehört zu den ausdrücklichen Verweiszielen des § 412") (section412Rules.contains rule),
  s.qualifies]

private def evidenceFromGuard (g : Guard) : Evidence :=
  if g.established then .yes else if g.established false then .no
  else if g.gaps.any (·.evidence == .disputed) then .disputed else .unknown

/-- Nur der belegte gesetzliche Übergang wird übergeben. Jedes Zielpaket prüft
    seine konkreten weiteren Voraussetzungen auf derselben Fallakte. -/
def SuccessionFacts.asTransferFor (s : SuccessionFacts) (rule : ClaimRule) : Option Transfer :=
  if section412Rules.contains rule then
    some (.byLaw {
      claim := s.claim, key := s.key, boundary := s.transferAt, statutoryBasis := s.basis.label,
      legalSuccessionAtThisTime := evidenceFromGuard s.qualifies })
  else none

def SuccessionFacts.finding (s : SuccessionFacts) (rule : ClaimRule) : Branch String :=
  branch (s!"412-corresponding-{rule.number}") [byLawSource] (s.claim.subject ++ " · " ++ s.basis.label)
    (rule.label ++ " ist auf den festgestellten gesetzlichen Übergang dieser Forderung entsprechend anzuwenden.")
    (s.corresponding rule) (some s.transferAt.atTime)

def SuccessionFacts.actionRule (s : SuccessionFacts) (a : Action) : Branch String :=
  let applied := match s.asTransferFor .section407 with
    | some transfer => a.protectedAgainstAcquirer transfer
    | none => .bottom
  branch "412-407-concrete-protection-after-legal-transition" [byLawSource]
    (s.claim.subject ++ " · " ++ a.id)
    "Der nach dem gesetzlichen Gläubigerwechsel geprüfte Vorgang ist dem Erwerber in entsprechender Anwendung des § 407 entgegenzuhalten."
    (.all [s.corresponding .section407,applied])
    (if a.kind == .courtJudgment then a.judgment.map (·.finalAt.atTime) else some a.performedOrPending.atTime)

inductive RightKind where
  | ownershipOfLand | ownershipOfChattel | transferableRightInLand | membershipRight | otherRight
  | receivable | unknown | disputed
  deriving BEq, Repr

structure RightTransferRef where
  right : String
  basisOfRight : String
  transfer : String
  formerHolder : String
  recipient : String
  deriving BEq, Repr

structure RightTransferQuestion where
  reference : RightTransferRef
  kind : RightKind
  act : Occurrence
  asOf : Tick
  rule : ClaimRule
  meaningAndKindDetermined : Evidence := .unknown
  presentRelationAndTransferQuestionDetermined : Evidence := .unknown
  suitableAnalogueForThisAspect : Evidence := .unknown
  pinnedRegimeApplies : Evidence := .unknown
  deriving Repr

def RightTransferQuestion.kindIsOther (q : RightTransferQuestion) : Guard :=
  match q.kind with
  | .receivable => .bottom
  | .unknown => gap rightsSource "Rechtliche Einordnung als anderes Recht mit eigener Übertragungsfrage"
  | .disputed => fact rightsSource "Art des bezeichneten Rechts ist streitig" .disputed
  | _ => fact rightsSource "Festgestellte Art eines genau bezeichneten anderen Rechts außerhalb der Forderungsübertragung"
      q.meaningAndKindDetermined

def RightTransferQuestion.context (q : RightTransferQuestion) : Guard :=
  let p := q.reference
  .all [q.kindIsOther,
    .check "Anderes Recht, Erwerbsereignis, Rechtsgrund und beide Seiten sind einzeln bezeichnet"
      (!p.right.isEmpty && !p.basisOfRight.isEmpty && !p.transfer.isEmpty && !p.formerHolder.isEmpty &&
       !p.recipient.isEmpty && p.formerHolder != p.recipient && !q.act.name.isEmpty),
    q.act.observed q.asOf "Zur Übertragungsfrage betrachteter Vorgang" [rightsSource],
    fact rightsSource "Rechtsbestand, Parteien und die konkrete Teilfrage zur Übertragung dieses anderen Rechts sind bestimmt"
      q.presentRelationAndTransferQuestionDetermined,
    fact rightsSource "Die geprüfte Fassung ist für den eingeordneten Sachverhalt anwendbar" q.pinnedRegimeApplies]

inductive SpecialProvision where
  | registerBasedTransfer | deliveryBasedTransfer
  | named (citation : String) (normQualifiesAsApplicableLegislation : Evidence)
  deriving Repr

def SpecialProvision.label : SpecialProvision → String
  | .registerBasedTransfer => "§ 873 Absatz 1 BGB"
  | .deliveryBasedTransfer => "§ 929 BGB"
  | .named citation _ => citation

def SpecialProvision.addresses : SpecialProvision → RightTransferQuestion → Bool
  | .registerBasedTransfer,q => q.rule == .section398 &&
    (q.kind == .ownershipOfLand || q.kind == .transferableRightInLand)
  | .deliveryBasedTransfer,q => q.rule == .section398 && q.kind == .ownershipOfChattel
  | .named citation _,_ => !citation.isEmpty

structure DifferingLaw where
  right : RightTransferRef
  rule : ClaimRule
  atTime : Tick
  provision : SpecialProvision
  appliesWithDifferentPrescriptionToThisAspect : Evidence := .unknown
  deriving Repr

def DifferingLaw.displaces (s : DifferingLaw) (q : RightTransferQuestion) : Guard := .all [
  .check "Spezialvorschrift betrifft dasselbe andere Recht, dieselbe Übertragungsfrage und denselben Vorgang"
    (s.right == q.reference && s.rule == q.rule && s.atTime == q.act.atTime && s.provision.addresses q),
  (match s.provision with
   | .named _ basis => fact specialLawsSource "Die anderweitig bezeichnete Vorschrift ist eine anwendbare gesetzliche Regelung für diese Normfrage" basis
   | _ => .top),
  fact specialLawsSource ("Für diese Teilfrage schreibt die konkret einschlägige gesetzliche Regelung etwas anderes vor · " ++
    s.provision.label) s.appliesWithDifferentPrescriptionToThisAspect]

structure OtherRightsReview where
  question : RightTransferQuestion
  specialRules : List DifferingLaw := []
  noUnrecordedDifferingLawForThisQuestion : Evidence := .unknown
  deriving Repr

def OtherRightsReview.statutoryDeparture (f : OtherRightsReview) : Guard :=
  let q := f.question
  let knownTransferChannel := q.rule == .section398 &&
    (q.kind == .ownershipOfLand || q.kind == .transferableRightInLand || q.kind == .ownershipOfChattel)
  let assessedNamedChannel := f.specialRules.any fun s =>
    s.right == q.reference && s.rule == q.rule && s.atTime == q.act.atTime &&
      match s.provision with
      | .registerBasedTransfer | .deliveryBasedTransfer => s.provision.addresses q
      | .named .. => false
  let requiredExamination := if knownTransferChannel && !assessedNamedChannel then
      gap specialLawsSource "Ausdrückliche Prüfung der naheliegenden besonderen Übertragungsweise nach § 873 oder § 929"
    else .bottom
  .any (f.specialRules.map (·.displaces q) ++ [requiredExamination,
    fact specialLawsSource "Eine weitere vorrangige abweichende gesetzliche Regel für diese Teilfrage kommt in Betracht"
      (absentEvidence f.noUnrecordedDifferingLawForThisQuestion)])

def OtherRightsReview.corresponding (f : OtherRightsReview) : Guard := .all [
  f.question.context,
  fact rightsSource "Die Bezugsvorschrift passt in ihrem Regelungsgehalt entsprechend zu diesem anderen Recht und zur konkreten Teilfrage"
    f.question.suitableAnalogueForThisAspect,
  .deny f.statutoryDeparture]

def OtherRightsReview.findings (f : OtherRightsReview) : List (Branch String) :=
  let q := f.question
  let subject := q.reference.right ++ " · " ++ q.reference.transfer ++ " · " ++ q.rule.label
  [branch "413-corresponding-application-other-right" [rightsSource,specialLawsSource] subject
    "Die bezeichnete Vorschrift über die Forderungsübertragung findet auf diese konkrete Übertragungsfrage eines anderen Rechts entsprechende Anwendung."
    f.corresponding (some q.act.atTime),
   branch "413-differing-statutory-rule-excludes-correspondence" [specialLawsSource,rightsSource] subject
    "Die für die konkrete Teilfrage geprüfte abweichende gesetzliche Regelung sperrt diesen Weg der entsprechenden Anwendung."
    (.all [q.context,f.statutoryDeparture]) (some q.act.atTime)]

/-- Die Auswahl benennt alle ausdrücklich verwiesenen Paragraphen und keine
    der übersprungenen Nummern innerhalb des Abtretungstitels. -/
theorem section412EnumeratesExactlyBothRanges (r : ClaimRule) :
    section412Rules.contains r = true ↔
    (399 ≤ r.number ∧ r.number ≤ 404) ∨ (406 ≤ r.number ∧ r.number ≤ 410) := by
  cases r <;> decide

theorem legalNotificationDisplacesIgnoranceFictionAtAssessment (r : ServiceNoticeReview)
    (qualified : (r.noticeHistory.notified r.facts r.asOf).established = true) :
    r.statutoryIgnorance.established false = true := by
  simp [ServiceNoticeReview.statutoryIgnorance, Guard.all, Guard.established, Guard.deny, qualified]

namespace Examples

private def event (name : String) (t : Tick) : Occurrence := ⟨name,t,.yes⟩

private def benefitClaim : PartRef :=
  ⟨⟨"Besoldung September","Dienstbezug B","Dienstherr Nord","Aylin"⟩,.part "festgestellter übertragbarer Anteil"⟩
private def benefitFrame : ClaimFrame := ⟨benefitClaim,82,.yes,.yes⟩
private def assignedBenefit : Assignment := {
  claim := benefitFrame
  agreement := ⟨"Disposition A","Aylin","Leonie",benefitClaim,event "Abtretungsvertrag A" 23,.yes,.yes⟩
  creditor := ⟨benefitClaim,"Aylin",23,.yes⟩
  life := .existing (event "Dienstbezug entstanden" 11) .yes
  dischargeHistory := .none .yes
  content := some ⟨benefitClaim,"Leonie","Aylin",23,.no⟩
  exclusion := .ruledOut .yes
  commercial := ⟨none,.yes⟩
  document := ⟨none,.yes⟩
  attachment := some ⟨benefitClaim,"Disposition A",23,.ordinaryProperty,.yes⟩ }

private def benefitTransfer : AssignmentConsequences.Facts := ⟨assignedBenefit,.ordinary .yes⟩
private def kasse : CashOfficeRef := ⟨benefitTransfer.ref,"Landeskasse Nord"⟩
private def cashFacts : CashOfficeFacts :=
  ⟨benefitTransfer,⟨kasse,23,"Aylin",.civilServant .yes,.serviceIncome .yes,.yes,.yes,.yes⟩⟩
private def doc : InstrumentKey := ⟨kasse,"Ausgefertigte Urkunde U","Aylin",25⟩

private def paperForm : Form.Facts := {
  declarations := .single {
    actualDocument := .yes
    handwrittenNameSignature := .yes
    certifiedPaperSignature := .yes } }
private def publicProof : Authentication := ⟨doc,.publicAuthentication (event "Öffentliche Beglaubigung" 27) paperForm⟩
private def officialProof (mode : OfficialMode) (isLegallySufficient : Evidence) : Authentication :=
  ⟨doc,.official ⟨"Bürgeramt F",event "Amtliche Beglaubigung" 27,mode,.yes,.yes,isLegallySufficient⟩⟩
private def delivery (proof : Authentication) : CashHandover :=
  ⟨⟨doc,.yes,.yes,some proof⟩,"Leonie",kasse.office,event "Urkunde U rechtlich ausgehändigt" 33,.yes,.unknown⟩
private def pubDelivery : CashHandover := delivery publicProof
private def record (handovers : List CashHandover) : NoticeDocket := ⟨kasse,handovers,some 82,.yes⟩
private def file (l : List CashHandover) (time : Tick) : ServiceNoticeReview :=
  ⟨cashFacts,record l,time,none⟩
private def factualPriorKnowledge : ServiceNoticeReview :=
  { file [pubDelivery] 30 with actualKnowledge := some ⟨kasse,30,.yes⟩ }
private def documentNeverDelivered :=
  { pubDelivery with legalHandoverOfThisVersion := .no }
private def wrongOffice := { pubDelivery with receiver := "Andere Zahlstelle" }
private def wrongIssuer : CashHandover :=
  { pubDelivery with instrument := {pubDelivery.instrument with key := {doc with issuer := "Leonie"}} }
private def officialCopyUnclear : CashHandover := delivery (officialProof .certifiedCopy .unknown)
private def noForm : CashHandover := delivery ⟨doc,.uncertified⟩
private def wrongCertification : CashHandover :=
  delivery { publicProof with instrument := {doc with id := "Fremde Ausfertigung"} }
private def unknownDocket : ServiceNoticeReview :=
  { file [wrongOffice] 47 with noticeHistory := ⟨kasse,[wrongOffice],none,.unknown⟩ }

private def contemporaneous (e : Evidence) : CashHandover :=
  let earlierDoc : InstrumentKey := {doc with issuedTime := 22}
  let authentication : Authentication := ⟨earlierDoc,.publicAuthentication (event "Öffentliche Beglaubigung" 22) paperForm⟩
  { pubDelivery with
    instrument := ⟨earlierDoc,.yes,.yes,some authentication⟩,
    received := event "Aushändigung an gemeinsamem Zeitstempel" 23, legallyOperativeAtSharedTime := e }

private def electronicForm : Form.Facts := {
  declarations := .single {
    actualElectronicDocument := .yes
    addedName := .yes
    ownQualifiedSignature := .yes
    certifiedQualifiedSignature := .yes } }
private def electronicDelivery : CashHandover := delivery
  ⟨doc,.publicAuthentication (event "Notarielle Beglaubigung der qualifizierten Signatur" 27) electronicForm⟩

private def withRole (r : ServiceRole) (b : ServiceBenefit) : ServiceNoticeReview :=
  { file [] 40 with facts := {cashFacts with finding := {cashFacts.finding with role := r, benefit := b}} }

theorem employmentAndBenefitListsAreSubstantiveLimits :
    (withRole (.militaryPerson .yes) (.serviceIncome .yes)).noticeRequired.established = true ∧
    (withRole (.civilServant .yes) (.waitingAllowance .yes)).noticeRequired.established = true ∧
    (withRole (.clergy .yes) (.retirementPension .yes)).noticeRequired.established = true ∧
    (withRole (.teacher "Gymnasium Nord" .yes .yes) (.serviceIncome .yes)).noticeRequired.established = true ∧
    (withRole (.teacher "Privatschule P" .yes .no) (.serviceIncome .yes)).noticeRequired.established false = true ∧
    (withRole (.militaryPerson .yes) .other).noticeRequired.established false = true ∧
    (withRole (.teacher "Schule mit offener Zuordnung" .yes .unknown)
      (.serviceIncome .yes)).noticeRequired.established false = false := by decide

theorem certificateAlternativesRequireActualCorrectHanding :
    ((file [pubDelivery] 33).noticeHistory.notified cashFacts 33).established = true ∧
    ((file [delivery (officialProof .signatureOrMark .yes)] 33).noticeHistory.notified cashFacts 33).established = true ∧
    (file [documentNeverDelivered] 33).statutoryIgnorance.established = true ∧
    (file [wrongOffice] 33).statutoryIgnorance.established = true ∧
    (file [wrongIssuer] 33).statutoryIgnorance.established = true ∧
    (file [noForm] 33).statutoryIgnorance.established = true ∧
    (file [wrongCertification] 33).statutoryIgnorance.established = true ∧
    (file [officialCopyUnclear] 33).statutoryIgnorance.established = false ∧
    (file [officialCopyUnclear] 33).statutoryIgnorance.established false = false := by decide

theorem timeAndActualKnowledgeRemainIndependentOfTheFiction :
    factualPriorKnowledge.observedKnowledge.established = true ∧
    factualPriorKnowledge.statutoryIgnorance.established = true ∧
    (file [pubDelivery] 33).statutoryIgnorance.established false = true ∧
    (file [pubDelivery] 33).observedKnowledge.established = false ∧
    (file [pubDelivery] 33).observedKnowledge.established false = false ∧
    unknownDocket.statutoryIgnorance.established = false ∧ unknownDocket.statutoryIgnorance.established false = false ∧
    ({unknownDocket with noticeHistory := ⟨kasse,[pubDelivery],none,.unknown⟩}
      : ServiceNoticeReview).statutoryIgnorance.established false = true := by decide

theorem notificationEventNeedsItsOwnLegalChronologyAndDelivery :
    ((file [contemporaneous .yes] 23).noticeHistory.notified cashFacts 23).established = true ∧
    (file [contemporaneous .unknown] 23).statutoryIgnorance.established = false ∧
    (file [contemporaneous .unknown] 23).statutoryIgnorance.established false = false ∧
    ((file [electronicDelivery] 40).noticeHistory.notified cashFacts 40).established = true ∧
    (file [{electronicDelivery with legalHandoverOfThisVersion := .no}] 40).statutoryIgnorance.established = true ∧
    (file [{electronicDelivery with legalHandoverOfThisVersion := .unknown}] 40).statutoryIgnorance.established false = false := by decide

private def legalPortion : PartRef := ⟨⟨"Forderung H","Hauptschuld H","Lukas","Ada"⟩,.part "Erfüllter Teil"⟩
private def legalFrame : ClaimFrame := ⟨legalPortion,72,.yes,.yes⟩
private def legalKey : TransferKey := ⟨legalPortion,"Überleitung L","Ada","Emil"⟩
private def award : Occurrence := event "Befriedigungsereignis" 21
private def pay : Satisfaction := ⟨legalKey,"Lukas",award,"Emil","Ada",.ordinaryPerformance,.yes⟩
private def legal (g : LegalGround) : SuccessionFacts := ⟨legalFrame,legalKey,award,g,.yes,.yes⟩
private def paidSurety := legal (.surety pay .yes)
private def paidJointDebtor := legal (.jointDebtor pay .yes)
private def paidEnforcement := legal (.executionRedemption {pay with method := .deposit} .yes)
private def noJointRecourse := legal (.jointDebtor pay .no)
private def unprovedSurety := legal (.surety pay .unknown)
private def wrongPortion : TransferKey := {legalKey with claim := {legalPortion with share := .part "Anderer Umfang"}}
private def wrongPayment := legal (.surety {pay with transfer := wrongPortion} .yes)
private def paidAfter := {paidSurety with basis := .surety {pay with performed := event "Befriedigungsereignis" 31} .yes}
private def namedLegalGround : NamedGround := ⟨"§ 1143 Abs. 1 Satz 1 BGB",legalKey,award,.yes⟩

private def performanceAfter : Action := {
  transfer := legalKey, id := "Lukas zahlt an Ada", debtor := "Lukas", other := "Ada", kind := .performance,
  performedOrPending := event "Zahlung an Ada" 41, legallyAssignedAct := .yes,
  knowledgeWhenActed := some ⟨legalKey,"Lukas",41,.no⟩ }

private def certificateReview (f : SuccessionFacts) : Option AssignmentNoticeAndCertificate.CertificateFacts :=
  (f.asTransferFor .section410).map fun transfer => {
    transfer, atTime := 52, writtenNotice := ⟨none,.yes⟩, performanceOtherwiseDue := .yes }

theorem statutorySuccessionIsBoundToItsCauseAndExtent :
    (paidSurety.corresponding .section401).established = true ∧
    (paidJointDebtor.corresponding .section404).established = true ∧
    (paidEnforcement.corresponding .section400).established = true ∧
    ((legal (.anotherStatute namedLegalGround)).corresponding .section409).established = true ∧
    (noJointRecourse.corresponding .section404).established false = true ∧
    (unprovedSurety.corresponding .section401).established = false ∧
    (unprovedSurety.corresponding .section401).established false = false ∧
    (wrongPayment.corresponding .section401).established false = true ∧
    (paidAfter.corresponding .section401).established false = true ∧
    ((legal .contractOnly).corresponding .section401).established false = true := by decide

theorem statutoryTransferBridgeUsesConcreteDebtorProtectionAndCertificateRequirements :
    (paidSurety.actionRule performanceAfter).supported = true ∧
    (paidSurety.actionRule {performanceAfter with transfer := wrongPortion}).guard.established false = true ∧
    (paidSurety.actionRule {performanceAfter with knowledgeWhenActed := some ⟨legalKey,"Lukas",41,.yes⟩}).guard.established false = true ∧
    (unprovedSurety.actionRule performanceAfter).guard.established false = false ∧
    ((certificateReview paidSurety).any (·.mayRequireDelivery.established)) = true ∧
    ((certificateReview unprovedSurety).any (·.mayRequireDelivery.established)) = false ∧
    ((certificateReview unprovedSurety).any (·.mayRequireDelivery.established false)) = false ∧
    (paidSurety.asTransferFor .section405).isNone = true ∧
    (paidSurety.asTransferFor .section411).isNone = true := by decide

private def object (kind : RightKind) (rule : ClaimRule) : RightTransferQuestion := {
  reference := ⟨"Anteil oder selbständiges Recht R","Rechtsgrundlage R","Übertragungsfrage R","Klara","Ben"⟩,
  kind, act := event "Vorgang B" 32, asOf := 60, rule,
  meaningAndKindDetermined := .yes, presentRelationAndTransferQuestionDetermined := .yes,
  suitableAnalogueForThisAspect := .yes, pinnedRegimeApplies := .yes }

private def certainSpecial (q : RightTransferQuestion) (p : SpecialProvision) : DifferingLaw :=
  ⟨q.reference,q.rule,q.act.atTime,p,.yes⟩
private def registerQuestion := object .ownershipOfLand .section398
private def deliveryQuestion := object .ownershipOfChattel .section398
private def otherAspect := object .ownershipOfLand .section402
private def beforeLand := certainSpecial registerQuestion .registerBasedTransfer
private def byRegister : OtherRightsReview := ⟨registerQuestion,[beforeLand],.yes⟩
private def byDelivery : OtherRightsReview :=
  ⟨deliveryQuestion,[certainSpecial deliveryQuestion .deliveryBasedTransfer],.yes⟩
private def byInformation : OtherRightsReview := ⟨otherAspect,[beforeLand],.yes⟩
private def otherRightQuestion := object .otherRight .section402
private def withoutSpecial : OtherRightsReview := ⟨otherRightQuestion,[],.yes⟩
private def landChargeDefence : RightTransferQuestion := {
  object .transferableRightInLand .section404 with
  reference := ⟨"Sicherungsgrundschuld G","Sicherungsabrede G","Übertragungsfrage G","Klara","Ben"⟩ }
private def chargeReview : OtherRightsReview := ⟨landChargeDefence,[],.yes⟩
private def specialNamed := certainSpecial landChargeDefence (.named "§ 1192 Abs. 1a BGB" .yes)

theorem otherRightMustDifferFromReceivableAndSpecialLawOnlyDisplacesItsOwnAspect :
    byRegister.statutoryDeparture.established = true ∧ byRegister.corresponding.established false = true ∧
    byDelivery.statutoryDeparture.established = true ∧ byDelivery.corresponding.established false = true ∧
    byInformation.corresponding.established = true ∧
    withoutSpecial.corresponding.established = true ∧
    ({withoutSpecial with question := object .receivable .section402} : OtherRightsReview).corresponding.established false = true ∧
    ({withoutSpecial with noUnrecordedDifferingLawForThisQuestion := .unknown} : OtherRightsReview).corresponding.established false = false ∧
    ({byRegister with specialRules := []} : OtherRightsReview).corresponding.established = false ∧
    ({byRegister with specialRules := []} : OtherRightsReview).corresponding.established false = false := by decide

theorem foreignOrLaterSpecialProvisionDoesNotCarryThisException :
    ({chargeReview with specialRules := [specialNamed]} : OtherRightsReview).corresponding.established false = true ∧
    ({chargeReview with specialRules := [{specialNamed with atTime := 47}]}
      : OtherRightsReview).corresponding.established = true ∧
    ({chargeReview with specialRules := [{specialNamed with right := {specialNamed.right with right := "Recht Z"}}]}
      : OtherRightsReview).corresponding.established = true ∧
    ({chargeReview with specialRules := [{specialNamed with appliesWithDifferentPrescriptionToThisAspect := .unknown}]}
      : OtherRightsReview).corresponding.established false = false := by decide

private def demo (id description : String) (t : Tick) (findings : List (Branch String)) : PackageCase :=
  { id := "AS-" ++ id, description, findings, asOf := some t }
private def officeCase (id description : String) (r : ServiceNoticeReview) : PackageCase :=
  demo id description r.asOf r.findings
private def lawCase (id description : String) (facts : SuccessionFacts) (chosen : List ClaimRule) : PackageCase :=
  demo id description facts.claim.asOf (chosen.map facts.finding)
private def rightCase (id description : String) (r : OtherRightsReview) : PackageCase :=
  demo id description r.question.asOf r.findings

private def extraCertificateDemo (f : SuccessionFacts) : List (Branch String) :=
  match certificateReview f with
  | none => []
  | some review => [branch "412-410-delivery-can-be-required-after-legal-transition" [byLawSource] f.claim.subject
      "Der Schuldner kann in entsprechender Anwendung des § 410 auch bei diesem gesetzlichen Übergang die Aushändigung der Urkunde verlangen."
      (.all [f.corresponding .section410,review.mayRequireDelivery]) (some review.atTime)]

def cases : List PackageCase := [
  officeCase "MILITAER-DIENSTEINKOMMEN" "Befund zur Militärperson und zum übertragbaren Diensteinkommen am Übergangstag." (withRole (.militaryPerson .yes) (.serviceIncome .yes)),
  officeCase "BEAMTER-WARTEGELD" "Wartegeld eines Beamten in einem positiv bezeichneten Fall." (withRole (.civilServant .yes) (.waitingAllowance .yes)),
  officeCase "GEISTLICHER-RUHEGEHALT" "Ruhegehalt eines Geistlichen mit belegtem erfasstem Anteil." (withRole (.clergy .yes) (.retirementPension .yes)),
  officeCase "LEHRER-OEFFENTLICHE-ANSTALT" "Lehrtätigkeit an positiv als öffentlich eingeordneter Unterrichtsanstalt." (withRole (.teacher "Städtisches Gymnasium" .yes .yes) (.serviceIncome .yes)),
  officeCase "LEHRER-PRIVATE-ANSTALT" "Lehrtätigkeit an einer als nicht öffentlich eingeordneten Anstalt." (withRole (.teacher "Privatschule P" .yes .no) (.serviceIncome .yes)),
  officeCase "LEHRER-ANSTALT-OFFEN" "Öffentlichkeit der konkret benannten Unterrichtsanstalt bleibt offen." (withRole (.teacher "Schule Nord" .yes .unknown) (.serviceIncome .yes)),
  officeCase "VERGUETUNG-ART-FREMD" "Zugeordnete Forderung betrifft eine andere Art der Vergütung." (withRole (.clergy .yes) .other),
  officeCase "UMFANG-NICHT-UEBERTRAGBAR" "Der bezeichnete Teil fällt nach der ausdrücklich negativen Anspruchsprüfung aus der Vorschrift." {
    file [] 40 with facts := {cashFacts with finding := {cashFacts.finding with legallyTransferableExtentOfThatBenefit := .no}} },
  officeCase "UMFANG-STREITIGE-BELEGE" "Übertragbarkeit des konkret benannten Anteils ist streitig." {
    file [] 40 with facts := {cashFacts with finding := {cashFacts.finding with legallyTransferableExtentOfThatBenefit := .disputed}} },
  officeCase "ABTRETUNG-OFFEN" "Die juristische Prüfung eines wirksamen Übergangs ist für diesen Vorgang noch offen." {
    file [] 40 with facts := {cashFacts with acquisition := {benefitTransfer with route := .unknown}} },
  officeCase "VOR-AUSHAENDIGUNG-KENNTNIS" "Die Kasse kennt die Abtretung tatsächlich bei t30. Die qualifizierte Aushändigung erfolgt erst t33." factualPriorKnowledge,
  officeCase "AM-TAG-DER-AUSHAENDIGUNG" "Bei t33 übergibt die Erwerberin die öffentlich beglaubigte Urkunde von Aylin an die auszahlende Kasse." (file [pubDelivery] 33),
  officeCase "AMTLICHE-BEGLAUBIGUNG" "Die amtlich beglaubigte Unterschrift deckt die bei t33 an die Kasse ausgehändigte Urkunde nach der belegten Behördenprüfung." (file [delivery (officialProof .signatureOrMark .yes)] 33),
  officeCase "ABSCHRIFT-QUALIFIKATION-OFFEN" "Die Kopie ist amtlich beglaubigt. Ihre Eignung als die nach § 411 erforderliche Urkunde ist offen." (file [officialCopyUnclear] 33),
  officeCase "BLOSSER-HINWEIS" "Nur Hinweis an die Kasse. Das qualifizierte Dokument wurde erwiesenermaßen nicht ausgehändigt." (file [documentNeverDelivered] 41),
  officeCase "FREMDE-KASSE" "Empfang derselben Urkunde ist nur für eine andere Kasse belegt." (file [wrongOffice] 41),
  officeCase "FREMDER-AUSSTELLER" "Die belegte Aushändigung betrifft eine Urkunde der Erwerberin statt der bisherigen Gläubigerin." (file [wrongIssuer] 41),
  officeCase "OHNE-BEGLAUBIGUNG" "Die ausgehändigte Urkunde ist ausdrücklich unbeglaubigt." (file [noForm] 41),
  officeCase "BEGLAUBIGUNG-ANDERE-FASSUNG" "Die an die Kasse ausgehändigte Urkundenfassung trägt keinen für sie passenden Beglaubigungsnachweis." (file [wrongCertification] 41),
  officeCase "FREMDE-KASSE-OFFENE-AKTE" "Der Befund zur fremden Kasse schließt bei offenem Aktenumfang keine andere feststellbare Aushändigung aus." unknownDocket,
  officeCase "GEMEINSAMER-ZEITPUNKT-GEKLAERT" "Bei gleicher Zeitmarke ist geklärt, dass die Aushändigung rechtlich mit oder nach dem konkreten Übergang wirkt." (file [contemporaneous .yes] 23),
  officeCase "GEMEINSAMER-ZEITPUNKT-OFFEN" "Bei gleicher Zeitmarke ist die für § 411 erhebliche Zuordnung zum eingetretenen Übergang offen." (file [contemporaneous .unknown] 23),
  officeCase "ELEKTRONISCH-BEGLAUBIGT-AUSGEHAENDIGT" "Beglaubigte qualifizierte Signatur und rechtlich einschlägige Aushändigung des konkreten Dokuments sind getrennt festgestellt." (file [electronicDelivery] 40),
  officeCase "ELEKTRONISCH-BEGLAUBIGT-NICHT-AUSGEHAENDIGT" "Das elektronisch wirksam beglaubigte Dokument wurde erwiesenermaßen nicht ausgehändigt." (file [{electronicDelivery with legalHandoverOfThisVersion := .no}] 40),
  officeCase "ZUSTELLUNG-OFFENE-AKTE-POSITIV" "Belegte qualifizierte Benachrichtigung genügt trotz offener Akte weiterer möglicher Ereignisse." {
    unknownDocket with noticeHistory := ⟨kasse,[pubDelivery],none,.unknown⟩ },
  lawCase "GESETZESUEBERGANG-VERWEISLISTE" "Zahlung des Bürgen trägt den gesetzlichen Übergang. Alle ausdrücklichen Verweise und vier ausgelassene Paragraphen werden abgefragt." paidSurety
    (section412Rules ++ [.section398,.section405,.section411,.section412]),
  lawCase "GESAMTSCHULD-AUSGLEICH" "Der leistende Gesamtschuldner hat genau im ausgewiesenen Teil einen internen Ausgleichsanspruch." paidJointDebtor [.section404],
  lawCase "GESAMTSCHULD-KEIN-AUSGLEICH" "Bei derselben Zahlung fehlt gerade der nötige interne Ausgleichsanspruch." noJointRecourse [.section404],
  lawCase "ABLOESUNG-HINTERLEGUNG" "Der zur Ablösung berechtigte Dritte befriedigt den Gläubiger durch rechtlich qualifizierte Hinterlegung." paidEnforcement [.section400],
  lawCase "SONSTIGE-EINZELNORM" "Ein Hypothekeneigentümer, der nicht persönlicher Schuldner ist, befriedigt den Gläubiger. Der gesetzliche Übergang nach § 1143 Abs. 1 Satz 1 ist als genauer Befund übernommen." (legal (.anotherStatute namedLegalGround)) [.section409],
  lawCase "REINER-VERTRAGSWEG" "Die Akte stellt nur einen vertraglichen Erwerbsgrund fest." (legal .contractOnly) [.section401],
  lawCase "BUERGENROLLE-OFFEN" "Zahlung ist belegt. Ob sie gerade die bezeichnete Bürgschaft erfüllt, ist offen." unprovedSurety [.section401],
  lawCase "ZAHLUNG-FREMDER-ANTEIL" "Die Zahlung leistet der Erwerber für einen anderen Teil der Forderung." wrongPayment [.section401],
  lawCase "ZAHLUNG-SPAETER" "Die maßgebliche Befriedigung ist für einen anderen Zeitpunkt als den behaupteten Übergang belegt." paidAfter [.section401],
  demo "GESETZESUEBERGANG-LEISTUNG-AN-ALT" "§ 407 schützt die am selben gesetzlichen Übergang geprüfte spätere Leistung an den bisherigen Gläubiger."
    legalFrame.asOf [paidSurety.actionRule performanceAfter],
  demo "GESETZESUEBERGANG-LEISTUNG-KENNTNIS" "Bei demselben Vorgang besteht positive Kenntnis des gesetzlichen Gläubigerwechsels."
    legalFrame.asOf [paidSurety.actionRule {performanceAfter with knowledgeWhenActed := some ⟨legalKey,"Lukas",41,.yes⟩}],
  demo "GESETZESUEBERGANG-AUSHAENDIGUNG-VERLANGT" "Der Schuldner kann bei positiv belegtem gesetzlichem Übergang unter den gesonderten § 410-Voraussetzungen Aushändigung verlangen."
    legalFrame.asOf (extraCertificateDemo paidSurety),
  demo "GESETZESUEBERGANG-AUSHAENDIGUNG-OFFEN" "Der Urkundenzweig bleibt bei offenem gesetzlichen Übergang ebenfalls offen."
    legalFrame.asOf (extraCertificateDemo unprovedSurety),
  rightCase "ANDERES-RECHT-AUSKUNFT" "Eine Fallwürdigung belegt entsprechende Anwendbarkeit für diese Auskunftsfrage zu einem anderen Recht." withoutSpecial,
  rightCase "ANDERES-RECHT-GRUNDSTUECK" "Für die Übertragung des Grundstückseigentums greift der für genau diese Teilfrage geprüfte Weg nach § 873." byRegister,
  rightCase "ANDERES-RECHT-FAHRNIS" "Bei derselben Prüfung für bewegliches Eigentum greift § 929." byDelivery,
  rightCase "ANDERES-RECHT-REGISTERFRAGE-FREMD" "Die vorhandene Prüfung zu § 873 betrifft den dinglichen Vollzug. Sie sperrt die eigenständig passende Auskunftsfrage nicht pauschal." byInformation,
  rightCase "ANDERES-RECHT-SONDERGESETZ" "Für die Einwendung aus der Sicherungsabrede zur konkreten Sicherungsgrundschuld ist § 1192 Abs. 1a gesondert beurteilt." {chargeReview with specialRules := [specialNamed]},
  rightCase "ANDERES-RECHT-SONDERGESETZ-SPAETER" "Der abweichende Rechtsmaßstab ist nur für einen anderen späteren Vorgang dokumentiert." {chargeReview with specialRules := [{specialNamed with atTime := 47}]},
  rightCase "ANDERES-RECHT-GELTUNG-OFFEN" "Ob eine abweichende gesetzliche Regelung zur passenden Einzelfrage besteht, wurde nicht festgestellt." {withoutSpecial with noUnrecordedDifferingLawForThisQuestion := .unknown},
  rightCase "ANDERES-RECHT-REGISTERPRUEFUNG-OFFEN" "§ 398 soll auf das Grundstück übertragen werden. Die entgegenstehende besondere Übertragungsform wurde nicht geprüft." {byRegister with specialRules := []},
  rightCase "FORDERUNG-STATT-ANDERES-RECHT" "Der bezeichnete Gegenstand ist selbst eine Forderung. § 413 eröffnet hier keinen zusätzlichen Weg." {withoutSpecial with question := object .receivable .section402} ]

end Examples

def package : Package where
  id := "assignment-special-applications"
  title := "Kassenbenachrichtigung, gesetzlicher Forderungsübergang und Übertragung anderer Rechte"
  cases := Examples.cases

end GermanLegalLean.BGB.AssignmentSpecialApplications
