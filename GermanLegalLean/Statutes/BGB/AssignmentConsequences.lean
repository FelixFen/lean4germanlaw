import GermanLegalLean.Statutes.BGB.ClaimReleaseAndAssignment
import GermanLegalLean.Statutes.BGB.Form

namespace GermanLegalLean.BGB.AssignmentConsequences

open ClaimReleaseAndAssignment (Assignment PartRef)
open PerformanceBreach (Occurrence Record)

abbrev mortgageSource := "bgb.401.1.1.mortgage-follows-claim"
abbrev shipSource := "bgb.401.1.1.ship-mortgage-follows-claim"
abbrev pledgeSource := "bgb.401.1.1.pledge-follows-claim"
abbrev suretySource := "bgb.401.1.1.rights-from-suretyship-follow-claim"
abbrev prioritySource := "bgb.401.2.1.assignee-may-assert-attached-preference"
abbrev informationSource := "bgb.402.1.information-needed-to-assert-claim"
abbrev documentsSource := "bgb.402.1.release-evidentiary-documents-in-possession"
abbrev certificateSource := "bgb.403.1.issue-publicly-authenticated-assignment-certificate"
abbrev costSource := "bgb.403.2.assignee-bears-costs"
abbrev advanceSource := "bgb.403.2.assignee-advances-costs"
abbrev priorDefenceSource := "bgb.404.1.defence-founded-at-time-of-assignment"
abbrev shamIncurrenceSource := "bgb.405.1.debt-instrument-sham-incurrence"
abbrev shamAcknowledgementSource := "bgb.405.1.debt-instrument-sham-acknowledgement"
abbrev contractualExclusionSource := "bgb.405.1.debt-instrument-contractual-exclusion"
abbrev knowledgeSource := "bgb.405.1.exception-for-actual-or-constructive-knowledge"

private def fact (src label : String) (value : Evidence) : Guard := .fact label value [src]
private def question (src label : String) : Guard := fact src label .unknown
private def found (id : String) (srcs : List String) (subject outcome : String) (guard : Guard)
    (event : Option Tick := none) : Branch String :=
  ⟨"assignment-" ++ id,srcs,subject,outcome,guard,if guard.established then event else none⟩

structure TransferRef where
  target : PartRef
  disposition : String
  former : String
  acquirer : String
  deriving BEq, Repr

def TransferRef.of (a : Assignment) : TransferRef :=
  ⟨a.claim.portion,a.agreement.id,a.agreement.left,a.agreement.right⟩

inductive SpecialRoute where
  | landMortgage | shipMortgage | other
  deriving BEq, Repr

def SpecialRoute.description : SpecialRoute → String
  | .landMortgage => "Übergang nach den besonderen hypothekenrechtlichen Voraussetzungen"
  | .shipMortgage => "Übergang nach den besonderen schiffsregisterrechtlichen Voraussetzungen"
  | .other => "Übertragung mit den für die konkrete Forderung anwendbaren Sondervoraussetzungen"

structure SpecialCompletion where
  ref : TransferRef
  completion : Occurrence
  route : SpecialRoute
  establishesThisActualTransferUnderSpecialLaw : Evidence := .unknown
  deriving Repr

def SpecialCompletion.scope (q : SpecialCompletion) (a : Assignment) (src : String) : Guard := .all [
  .check "Sonderprüfung ist für dieselbe Abtretung, Forderung und beide Gläubiger festgestellt"
    (q.ref == TransferRef.of a && a.agreement.concluded.atTime ≤ q.completion.atTime),
  q.completion.observed a.claim.asOf "Rechtlich erheblicher Abschluss der besonderen Übertragungsvoraussetzungen" [src],
  fact src q.route.description q.establishesThisActualTransferUnderSpecialLaw]

inductive TransferRoute where
  | ordinary (ordinaryProofCoversThisTransfer : Evidence)
  | special (completion : SpecialCompletion)
  | unknown | disputed
  deriving Repr

structure Facts where
  assignment : Assignment
  route : TransferRoute := .unknown
  deriving Repr

def Facts.ref (f : Facts) : TransferRef := TransferRef.of f.assignment

def Facts.asOf (f : Facts) : Tick := f.assignment.claim.asOf

def Facts.subject (f : Facts) : String := f.assignment.claim.subject ++ " an " ++ f.ref.acquirer

def Facts.transferAt (f : Facts) : Option Tick :=
  match f.route with
  | .ordinary _ => f.assignment.life.transferTick f.assignment.agreement
  | .special completion => some completion.completion.atTime
  | _ => none

def Facts.operates (f : Facts) (src : String) : Guard :=
  match f.route with
  | .ordinary e => .all [f.assignment.effective,
    fact src "Die gewöhnliche Prüfung nach §§ 398–400 umfasst alle für diese Forderung benötigten Voraussetzungen"
      e]
  | .special completion => .all [f.assignment.contract, completion.scope f.assignment src]
  | .unknown => question src "Rechtlich einschlägiger Übergang der konkret bezeichneten Forderung"
  | .disputed => fact src "Wirksamkeit oder Art der konkret bezeichneten Übertragung ist streitig" .disputed

def Facts.atAcquisition (f : Facts) (src : String) (atTime : Tick → Guard) : Guard :=
  .all [f.operates src, match f.transferAt with
    | some t => atTime t
    | none => question src "Rechtlich festgestellter Übergangszeitpunkt der konkret bezeichneten Forderung"]

def TransferRef.scope (r : TransferRef) (f : Facts) : Guard :=
  .check "Befund betrifft dieselbe Forderung und denselben Umfang der konkreten Abtretung zwischen den bezeichneten Parteien"
    (r == f.ref)

inductive AccessoryKind where
  | mortgage | shipMortgage | pledge | surety | other
  deriving BEq, Repr

def AccessoryKind.source : AccessoryKind → String
  | .mortgage => mortgageSource | .shipMortgage => shipSource | .pledge => pledgeSource | .surety => suretySource
  | .other => pledgeSource

def AccessoryKind.label : AccessoryKind → String
  | .mortgage => "Hypothek" | .shipMortgage => "Schiffshypothek" | .pledge => "Pfandrecht"
  | .surety => "Recht aus der Bürgschaft" | .other => "Andere für diesen Anspruch bezeichnete Sicherheit"

structure SecurityRight where
  ref : TransferRef
  id : String
  kind : AccessoryKind
  establishedAt : Occurrence
  legallyExistsAndSecuresThisPortionAtTransfer : Evidence := .unknown
  deriving Repr

def SecurityRight.secures (r : SecurityRight) (f : Facts) (t : Tick) : Guard :=
  let src := r.kind.source
  .all [r.ref.scope f,.check "Die bestellte Sicherheit ist selbständig identifiziert" !r.id.isEmpty,
    r.establishedAt.observed f.asOf "Bestellung des konkret bezeichneten Nebenrechts" [src],
    .check "Sicherheit wurde spätestens bei der konkreten Forderungsabtretung bestellt" (r.establishedAt.atTime ≤ t),
    fact src ("Die Sicherheit besteht beim Übergang für genau diesen Forderungsumfang. " ++ r.kind.label)
      r.legallyExistsAndSecuresThisPortionAtTransfer]

structure PledgeExclusion where
  ref : TransferRef
  security : String
  operativeAt : Tick
  agreedToExcludeWithThisTransfer : Evidence := .unknown
  deriving Repr

def PledgeExclusion.applies (p : PledgeExclusion) (r : SecurityRight) (f : Facts) (t : Tick) : Guard :=
  if p.ref == r.ref && p.security == r.id && p.operativeAt == t && t ≤ f.asOf then
    fact pledgeSource "Bei gerade dieser Übertragung wurde der Übergang genau dieses Pfandrechts nach § 1250 Absatz 2 ausgeschlossen"
      p.agreedToExcludeWithThisTransfer
  else question pledgeSource "Gesonderte Prüfung, ob gerade dieses Pfandrecht bei der konkreten Abtretung ausgeschlossen wurde"

structure AccessoryReview where
  right : SecurityRight
  pledgeExclusion : Record PledgeExclusion := {}
  deriving Repr

def AccessoryReview.excluded (r : AccessoryReview) (f : Facts) (t : Tick) : Guard :=
  r.pledgeExclusion.guard "Ausschluss des Pfandrechts beim konkret belegten Forderungsübergang" [pledgeSource]
    (fun p => p.applies r.right f t)

def AccessoryReview.kindTransfer (r : AccessoryReview) (f : Facts) (kind : AccessoryKind) : Guard :=
  f.atAcquisition kind.source fun t => .all [
    .check "Die Sicherheit gehört zu genau dem gesetzlich bezeichneten Typ" (r.right.kind == kind && kind != .other),
    r.right.secures f t,
    if kind == .pledge then .deny (r.excluded f t) else .top]

def AccessoryReview.rules (r : AccessoryReview) (f : Facts) : List (Branch String) :=
  let subject := f.subject ++ ", " ++ r.right.id
  let kinds : List (AccessoryKind × String) := [(.mortgage,"mortgage"),(.shipMortgage,"ship-mortgage"),(.pledge,"pledge"),(.surety,"surety")]
  let following := kinds.map fun (kind, id) =>
    found (id ++ "-follows-acquired-claim") [kind.source] subject
      (kind.label ++ " geht im belegten Umfang mit der konkret erworbenen Forderung auf den neuen Gläubiger über")
      (r.kindTransfer f kind) f.transferAt
  following ++ [found "pledge-extinguished-on-exclusion-at-assignment" [pledgeSource] subject
    "Bei belegtem Ausschluss seines Übergangs erlischt das konkret bezeichnete Pfandrecht nach § 1250 Absatz 2"
    (f.atAcquisition pledgeSource (fun t => .all [.check "Geprüft wird ein Pfandrecht" (r.right.kind == .pledge),
      r.right.secures f t,r.excluded f t])) f.transferAt]

inductive PriorityUse where
  | enforcement | insolvency
  deriving BEq, Repr

def PriorityUse.id : PriorityUse → String
  | .enforcement => "enforcement"
  | .insolvency => "insolvency"

def PriorityUse.label : PriorityUse → String
  | .enforcement => "Zwangsvollstreckung"
  | .insolvency => "Insolvenzverfahren"

structure Preference where
  ref : TransferRef
  designation : String
  usage : PriorityUse
  legallyLinkedPriority : Evidence := .unknown
  assessedAt : Tick
  deriving Repr

def Preference.scope (p : Preference) (f : Facts) (kind : PriorityUse) : Guard :=
  f.atAcquisition prioritySource fun t => .all [
    p.ref.scope f,.check "Bezeichnetes Vorzugsrecht und Verfahren betreffen denselben Forderungsübergang"
      (!p.designation.isEmpty && p.usage == kind),
    if p.assessedAt == t then
      fact prioritySource ("Vorzugsrecht besteht zur Forderung im bezeichneten Verfahren. " ++ kind.label)
        p.legallyLinkedPriority
    else question prioritySource "Bestand des Vorzugsrechts im konkreten Übergangszeitpunkt"]

def Preference.rules (p : Preference) (f : Facts) : List (Branch String) :=
  let kinds : List PriorityUse := [.enforcement,.insolvency]
  kinds.map fun k =>
    found ("assignee-may-assert-preference-in-" ++ k.id) [prioritySource] (f.subject ++ ", " ++ p.designation)
      ("Der neue Gläubiger kann das mit dieser Forderung verbundene Vorzugsrecht im bezeichneten Verfahrenskanal geltend machen. " ++ k.label)
      (p.scope f k) f.transferAt

structure Delivery where
  ref : TransferRef
  delivered : String
  sender : String
  recipient : String
  acceptedAt : Occurrence
  legallyProvidedToRecipient : Evidence := .unknown
  deriving Repr

def Delivery.scope (d : Delivery) (f : Facts) (expected : String) (since : Tick) (src : String) : Guard := .all [
  d.ref.scope f,
  .check "Überlassung betrifft genau den bezeichneten Beleg, Gegenstand und gegebenenfalls das betreffende Verlangen"
    (d.delivered == expected && d.sender == f.ref.former && d.recipient == f.ref.acquirer && since ≤ d.acceptedAt.atTime),
  d.acceptedAt.observed f.asOf "Tatsächliche Überlassung an den neuen Gläubiger" [src],
  fact src "Die konkret bezeichnete Leistung ist dem vorgesehenen Empfänger in der erforderlichen Weise zugekommen"
    d.legallyProvidedToRecipient]

structure NecessaryInformation where
  ref : TransferRef
  topic : String
  necessaryToAssertThisRight : Evidence := .unknown
  supplied : Record Delivery := {}
  deriving Repr

def NecessaryInformation.duty (i : NecessaryInformation) (f : Facts) : Guard := .all [
  f.operates informationSource,i.ref.scope f,
  .check "Einzelauskunft ist durch ihren Gegenstand bestimmt" !i.topic.isEmpty,
  fact informationSource "Die konkret verlangte oder fehlende Information ist zur Geltendmachung gerade dieser Forderung nötig"
    i.necessaryToAssertThisRight]

def NecessaryInformation.rules (i : NecessaryInformation) (f : Facts) : List (Branch String) :=
  let subject := f.subject ++ ", " ++ i.topic
  [found "former-creditor-owes-necessary-information" [informationSource] subject
    "Der bisherige Gläubiger schuldet dem neuen Gläubiger diese zur Geltendmachung der konkret übertragenen Forderung nötige Auskunft"
    (i.duty f),
   found "required-information-was-provided" [informationSource] subject
    "Der bisherige Gläubiger hat diese Auskunft dem neuen Gläubiger erteilt"
    (.all [i.duty f,f.atAcquisition informationSource fun t =>
      i.supplied.guard "Erteilung der bezeichneten Auskunft" [informationSource]
        (fun d => d.scope f i.topic t informationSource)])
        (i.supplied.selected.map (·.acceptedAt.atTime))]

structure EvidentiaryDocument where
  ref : TransferRef
  id : String
  evidenceForThisClaim : Evidence := .unknown
  possessionReviewedAt : Tick
  formerCreditorPossessesIt : Evidence := .unknown
  supplied : Record Delivery := {}
  deriving Repr

def EvidentiaryDocument.identity (d : EvidentiaryDocument) (f : Facts) : Guard := .all [
  d.ref.scope f,.check "Die Urkunde ist als einzelner Beweisgegenstand identifiziert" !d.id.isEmpty,
  fact documentsSource "Diese Urkunde dient zum Beweis der konkret übertragenen Forderung im bezeichneten Umfang"
    d.evidenceForThisClaim]

def EvidentiaryDocument.duty (d : EvidentiaryDocument) (f : Facts) : Guard := .all [
  f.operates documentsSource,d.identity f,
  if d.possessionReviewedAt == f.asOf then
    fact documentsSource "Die bezeichnete Urkunde befindet sich aktuell im Besitz des bisherigen Gläubigers"
      d.formerCreditorPossessesIt
  else question documentsSource "Besitz der konkreten Urkunde im bezeichneten Bewertungszeitpunkt"]

def EvidentiaryDocument.rules (d : EvidentiaryDocument) (f : Facts) : List (Branch String) :=
  let subject := f.subject ++ ", " ++ d.id
  [found "former-creditor-owes-evidentiary-document-in-possession" [documentsSource] subject
    "Der bisherige Gläubiger hat die im Besitz befindliche Urkunde, die zum Beweis der konkret übertragenen Forderung dient, dem neuen Gläubiger auszuliefern"
    (d.duty f),
   found "identified-evidentiary-document-was-delivered" [documentsSource] subject
    "Der bisherige Gläubiger hat die bezeichnete Beweisurkunde an den neuen Gläubiger ausgeliefert"
    (.all [d.identity f,f.atAcquisition documentsSource fun t =>
      d.supplied.guard "Tatsächliche Aushändigung genau dieser Beweisurkunde" [documentsSource]
        (fun delivery => delivery.scope f d.id t documentsSource)])
        (d.supplied.selected.map (·.acceptedAt.atTime))]

inductive CertificatePurpose where
  | evidenceOfCompletedAssignment | authenticateMortgageAssignmentDeclaration
  | other | unknown | disputed
  deriving Repr

def CertificatePurpose.forSection403 : CertificatePurpose → Guard
  | .evidenceOfCompletedAssignment => .top
  | .authenticateMortgageAssignmentDeclaration | .other => .bottom
  | .unknown => question certificateSource "Verlangen betrifft einen gesonderten Nachweis der Abtretung nach § 403"
  | .disputed => fact certificateSource "Art des gesetzlich einschlägigen Beglaubigungsverlangens ist streitig" .disputed

structure Request where
  ref : TransferRef
  id : String
  requester : String
  addressedTo : String
  reachedAt : Occurrence
  asksForCertificateOfThisAssignment : Evidence := .unknown
  purpose : CertificatePurpose := .unknown
  deriving Repr

def Request.scope (r : Request) (f : Facts) (t : Tick) : Guard := .all [
  r.ref.scope f,
  .check "Zugeordnetes Verlangen des neuen Gläubigers gegenüber dem bisherigen Gläubiger folgt auf belegten Erwerb"
    (!r.id.isEmpty && r.requester == f.ref.acquirer && r.addressedTo == f.ref.former && t ≤ r.reachedAt.atTime),
  r.reachedAt.observed f.asOf "Rechtlich erheblicher Zugang dieses Verlangens beim bisherigen Gläubiger" [certificateSource],
  r.purpose.forSection403,
  fact certificateSource "Verlangen betrifft die Ausstellung einer öffentlich beglaubigten Urkunde über gerade diese Abtretung"
    r.asksForCertificateOfThisAssignment]

structure IssuedCertificate where
  ref : TransferRef
  request : String
  certificate : String
  issuer : String
  issue : Occurrence
  describesThisAssignment : Evidence := .unknown
  form : Form.Facts := {}
  deriving Repr

def IssuedCertificate.scope (i : IssuedCertificate) (f : Facts) (r : Request) : Guard := .all [
  i.ref.scope f,
  .check "Beglaubigung betrifft die Antwort auf genau dieses Verlangen, abgegeben vom bisherigen Gläubiger"
      (i.request == r.id && !i.certificate.isEmpty && i.issuer == f.ref.former && r.reachedAt.atTime ≤ i.issue.atTime),
  i.issue.observed f.asOf "Urkunde über die Abtretung ausgestellt" [certificateSource],
  fact certificateSource "Diese Erklärung des bisherigen Gläubigers bezeugt genau die bezeichnete Abtretung"
    i.describesThisAssignment,
  .check "Beglaubigt werden die zugeordneten Angaben des bisherigen Gläubigers" (!i.form.declarations.isContract),
  Form.authenticationForm { i.form with authenticationChoice := .unrestricted }]

structure CertificateCosts where
  ref : TransferRef
  request : String
  item : String
  externalEstimate : Option Nat := none
  currency : String := ""
  sumsAreLegallyRequiredCostsOfCertificate : Evidence := .unknown
  deriving Repr

def CertificateCosts.scope (k : CertificateCosts) (f : Facts) (r : Request) (src : String) : Guard := .all [
  k.ref.scope f,.check "Bezeichnete Kostenposition gehört genau zu diesem Beglaubigungsverlangen"
    (k.request == r.id && !k.item.isEmpty),
  (match k.externalEstimate with
   | some amount => .check "Bezeichnete Kostenschätzung ist im konkreten Geldmaß nachvollziehbar"
       (!k.currency.isEmpty && amount > 0)
   | none => .top),
  fact src "Die Kostenposition gehört rechtlich zur verlangten öffentlich beglaubigten Urkunde dieser Abtretung"
    k.sumsAreLegallyRequiredCostsOfCertificate]

structure CertificateReview where
  demand : Record Request := {}
  issue : Record IssuedCertificate := {}
  costs : Option CertificateCosts := none
  deriving Repr

def CertificateReview.onDemand (c : CertificateReview) (f : Facts) (src : String)
    (test : Request → Guard) : Guard :=
  f.atAcquisition src fun t =>
    c.demand.guard "Wirksames Verlangen nach öffentlicher Beglaubigung" [certificateSource]
      (fun r => .all [r.scope f t,test r])

def CertificateReview.rules (c : CertificateReview) (f : Facts) : List (Branch String) :=
  let subject := f.subject
  let obligation (src : String) := c.onDemand f src fun request =>
    match c.costs with
    | some costs => costs.scope f request src
    | none => question src "Rechtlich erforderliche Kostenposition zur konkret verlangten Urkunde"
  [found "former-creditor-owes-publicly-authenticated-certificate-on-demand" [certificateSource] subject
    "Der bisherige Gläubiger hat auf das begründete Verlangen des neuen Gläubigers eine öffentlich beglaubigte Urkunde über genau diese Abtretung auszustellen"
    (c.onDemand f certificateSource (fun _ => .top)) (c.demand.selected.map (·.reachedAt.atTime)),
   found "matching-publicly-authenticated-certificate-issued" [certificateSource] subject
    "Der bisherige Gläubiger hat die für diese Abtretung verlangte Urkunde in öffentlicher Beglaubigungsform ausgestellt"
    (c.onDemand f certificateSource fun r =>
      c.issue.guard "Tatsächlich ausgestellte Urkunde zur gleichen Abtretung" [certificateSource] (·.scope f r))
    (c.issue.selected.map (·.issue.atTime)),
   found "assignee-bears-certificate-costs" [costSource] subject
    "Der neue Gläubiger hat die rechtlich erforderlichen Kosten für die bezeichnete öffentliche Beglaubigung zu tragen"
    (obligation costSource),
   found "assignee-advances-certificate-costs" [advanceSource] subject
    "Der neue Gläubiger hat die rechtlich erforderlichen Kosten für die bezeichnete öffentliche Beglaubigung vorzuschießen"
    (obligation advanceSource)]

inductive DefenceKind where
  | shamIncurrence | shamAcknowledgement | contractualExclusion | contentChange | unattachability
  | discharge | limitation | other
  deriving BEq, Repr

def DefenceKind.relianceSource : DefenceKind → Option String
  | .shamIncurrence => some shamIncurrenceSource
  | .shamAcknowledgement => some shamAcknowledgementSource
  | .contractualExclusion => some contractualExclusionSource
  | _ => none

def DefenceKind.label : DefenceKind → String
  | .shamIncurrence => "nur zum Schein eingegangene Schuld"
  | .shamAcknowledgement => "nur zum Schein anerkanntes Schuldverhältnis"
  | .contractualExclusion => "mit dem ursprünglichen Gläubiger vereinbartes Abtretungsverbot"
  | .contentChange => "gesetzliches Übertragungshindernis wegen Leistungsänderung"
  | .unattachability => "fehlende Pfändbarkeit"
  | .discharge => "Erlöschen der Forderung"
  | .limitation => "Verjährung"
  | .other => "sonstige Einwendung"

structure OriginalExclusion where
  ref : TransferRef
  clause : String
  debtor : String
  initialCreditor : String
  appliesToThisObjection : Evidence := .unknown
  deriving Repr

def OriginalExclusion.scope (g : OriginalExclusion) (f : Facts) : Guard := .all [
  g.ref.scope f,
  .check "Ausschlussvereinbarung betrifft diesen Schuldner, seinen ursprünglichen Vertragspartner und die konkret abzutretende Forderung"
    (!g.clause.isEmpty && g.debtor == f.ref.target.claim.debtor && g.initialCreditor == f.ref.target.claim.originalCreditor),
  fact contractualExclusionSource "Der Schuldner beruft sich auf den bezeichneten Ausschluss durch Vereinbarung mit seinem ursprünglichen Gläubiger"
    g.appliesToThisObjection]

structure BasisPeriod where
  refersTo : String
  against : String
  testedAt : Tick
  legalGroundExistedAtAssignment : Evidence := .unknown
  deriving Repr

structure Defence where
  ref : TransferRef
  debtor : String
  id : String
  kind : DefenceKind
  earliestLegalGround : Occurrence
  establishments : List BasisPeriod
  presentlyMayBeAssertedInThisExtent : Evidence := .unknown
  originalClause : Option OriginalExclusion := none
  deriving Repr

def Defence.identity (d : Defence) (f : Facts) : Guard := .all [
  d.ref.scope f,
  .check "Einwendung ist individuell bezeichnet und dem Schuldner dieser konkreten Forderung zugeordnet"
    (!d.id.isEmpty && d.debtor == f.ref.target.claim.debtor)]

def Defence.foundedThen (d : Defence) (f : Facts) (t : Tick) (src : String) : Guard :=
  let relevant := d.establishments.filter (fun p => p.refersTo == d.id && p.against == f.ref.former && p.testedAt == t)
  let evidence := relevant.map (·.legalGroundExistedAtAssignment)
  let positive := evidence.contains .yes
  let negative := evidence.contains .no
  let status := if evidence.contains .disputed || (positive && negative) then .disputed
    else if positive then .yes else if negative then .no else .unknown
  .all [d.identity f,
    d.earliestLegalGround.observed f.asOf ("Rechtlicher Grund der konkreten Einwendung. " ++ d.kind.label) [src],
    .check "Rechtlicher Grund lag spätestens im maßgeblichen Abtretungszeitpunkt vor"
      (d.earliestLegalGround.atTime ≤ t),
    fact src "Die Einwendung war bei diesem Übergang nach ihrem rechtlichen Grund gegenüber dem bisherigen Gläubiger begründet"
      status]

def Defence.kindOfReliance (d : Defence) (f : Facts) (expected : DefenceKind) : Guard := .all [
  .check "Es wird genau der in § 405 bezeichnete Einwendungstyp geprüft"
    (d.kind == expected && expected.relianceSource.isSome),
  match expected with
  | .contractualExclusion => match d.originalClause with
    | some clause => clause.scope f
    | none => question contractualExclusionSource "Konkret vereinbarter Ausschluss zwischen Schuldner und ursprünglichem Gläubiger"
  | _ => .top]

structure DebtInstrument where
  ref : TransferRef
  id : String
  debtorIssuer : String
  issuance : Occurrence
  creditorShown : String
  presentation : Occurrence
  isDocumentOfThisDebtorsDebt : Evidence := .unknown
  wasActuallyPresentedForThisDisposition : Evidence := .unknown
  deriving Repr

def DebtInstrument.scope (i : DebtInstrument) (f : Facts) (t : Tick) (src : String) : Guard := .all [
  i.ref.scope f,
  .check "Urkunde und Vorlage betreffen diesen Schuldner, den konkreten Erwerber und den bezeichneten Abtretungsvorgang"
    (!i.id.isEmpty && i.debtorIssuer == f.ref.target.claim.debtor && i.creditorShown == f.ref.acquirer &&
      i.issuance.atTime ≤ i.presentation.atTime && i.presentation.atTime == t),
  i.issuance.observed f.asOf "Schuldner hat genau diese Urkunde ausgestellt" [src],
  i.presentation.observed f.asOf "Gleiches Schriftstück ist bei der konkreten Abtretung vorgelegt" [src],
  fact src "Die Urkunde ist rechtlich als Urkunde des Schuldners über die konkret zugeordnete Schuld eingeordnet"
    i.isDocumentOfThisDebtorsDebt,
  fact src "Die belegte Vorlage erfolgte bei gerade dieser Abtretung"
    i.wasActuallyPresentedForThisDisposition]

structure RelianceFrame where
  ref : TransferRef
  atTime : Tick
  dispositionOtherwiseLegallyQualified : Evidence := .unknown
  deriving Repr

def RelianceFrame.scope (r : RelianceFrame) (f : Facts) (src : String) : Guard := .all [
  r.ref.scope f,f.assignment.contract,
  (match f.route with
   | .ordinary e => .all [
     .check "Zeitbezug gilt bei gewöhnlicher Abtretung für den bezeichneten rechtsgeschäftlichen Verfügungsvorgang"
       (r.atTime == f.assignment.agreement.concluded.atTime),
     fact src "Gewöhnliche Prüfung betrifft den bezeichneten Fall des urkundengestützten Übergangs" e]
   | .special completion => .all [
     completion.ref.scope f,
     completion.completion.observed f.asOf "Besondere Verfügungshandlung zur Prüfung der Urkundenvorlage" [src],
     .check "Bei einer besonderen Übertragung ist der maßgebliche Abschluss dieser Verfügung angegeben"
       (r.atTime == completion.completion.atTime && f.assignment.agreement.concluded.atTime ≤ r.atTime)]
   | .unknown => question src "Zeitpunkt und Art der rechtlich einschlägigen Abtretungshandlung"
   | .disputed => fact src "Zeitpunkt oder Art des verfügungsrechtlichen Vorgangs sind streitig" .disputed),
  .deny (f.assignment.structuralBarrier r.atTime),
  f.assignment.attachable r.atTime,
  fact src "Außer dem beurteilten Einwand sind die für diesen Verfügungsvorgang rechtlich benötigten Voraussetzungen belegt"
    r.dispositionOtherwiseLegallyQualified]

structure Knowledge where
  ref : TransferRef
  holder : String
  defence : String
  testedAt : Tick
  knewThisSituation : Evidence := .unknown
  hadToKnowThisSituation : Evidence := .unknown
  deriving Repr

def Knowledge.affirmative (k : Knowledge) (d : Defence) (f : Facts) (t : Tick) : Guard :=
  if k.ref == f.ref && k.holder == f.ref.acquirer && k.defence == d.id && k.testedAt == t then
    .any [fact knowledgeSource "Der konkrete neue Gläubiger kannte diesen Einwendungsgrund bei der Abtretung"
        k.knewThisSituation,
      fact knowledgeSource "Der konkrete neue Gläubiger musste den bezeichneten Einwendungsgrund bei der Abtretung kennen"
        k.hadToKnowThisSituation]
  else question knowledgeSource "Feststellung zu Kenntnis und Kennenmüssen genau dieses Einwendungsgrunds beim Erwerber im Zeitpunkt der Abtretung"

structure RelianceReview where
  context : Option RelianceFrame := none
  instrument : Record DebtInstrument := {}
  awareness : Option Knowledge := none
  deriving Repr

def RelianceReview.apparentGround (r : RelianceReview) (d : Defence) (f : Facts) (kind : DefenceKind)
    (test : Tick → Guard) : Guard :=
  let src := kind.relianceSource.getD knowledgeSource
  .all [d.kindOfReliance f kind,
    r.instrument.guard "Zu dieser konkreten Abtretung vorgelegte Urkunde des Schuldners" [src]
      (fun i => match r.context with
        | some c => i.scope f c.atTime src
        | none => question src "Maßgeblicher Zeitpunkt für die Vorlage der bezeichneten Schuldurkunde"),
    match r.context with
    | none => question src "Forderungsabtretung, die zur genau bezeichneten Schuldurkunde geprüft wird"
    | some c => .all [c.scope f src,d.foundedThen f c.atTime src,test c.atTime]]

def RelianceReview.knew (r : RelianceReview) (d : Defence) (f : Facts) (time : Tick) : Guard :=
  match r.awareness with
  | some notice => notice.affirmative d f time
  | none => question knowledgeSource "Kenntnis und Kennenmüssen zu gerade diesem Einwendungsgrund"

def RelianceReview.bars (r : RelianceReview) (d : Defence) (f : Facts) (kind : DefenceKind) : Guard :=
  r.apparentGround d f kind (fun t => .deny (r.knew d f t))

def RelianceReview.exception (r : RelianceReview) (d : Defence) (f : Facts) : Guard :=
  r.apparentGround d f d.kind (r.knew d f)

def Defence.preserved (d : Defence) (f : Facts) : Guard :=
  f.atAcquisition priorDefenceSource (fun t => d.foundedThen f t priorDefenceSource)

def Defence.opposable (d : Defence) (f : Facts) (r : RelianceReview) : Guard := .all [
  d.preserved f,
  fact priorDefenceSource "Die begründete Einwendung kann aktuell im bezeichneten Umfang geltend gemacht werden"
    d.presentlyMayBeAssertedInThisExtent,
  .deny (r.bars d f d.kind)]

def defenceRules (f : Facts) (d : Defence) (r : RelianceReview) : List (Branch String) :=
  let subject := f.subject ++ ", " ++ d.id
  let srcKinds : List (DefenceKind × String) :=
    [(.shamIncurrence,"sham-incurrence"),(.shamAcknowledgement,"sham-acknowledgement"),(.contractualExclusion,"contractual-exclusion")]
  let barred := srcKinds.map fun (kind, id) =>
    found ("instrument-bars-" ++ id) [kind.relianceSource.getD knowledgeSource] subject
      ("Bei der bezeichneten urkundengestützten Abtretung kann sich der Schuldner gegenüber dem neuen Gläubiger auf diesen Grund nicht berufen. " ++ kind.label)
      (r.bars d f kind) (r.context.map (·.atTime))
  [found "defence-founded-at-time-of-transfer" [priorDefenceSource] subject
    "Der bezeichnete Rechtsgrund der Einwendung war der konkreten Forderung gegenüber dem bisherigen Gläubiger zur Zeit ihrer Abtretung zugeordnet"
    (d.preserved f) f.transferAt,
   found "debtor-may-raise-preserved-defence-against-assignee" [priorDefenceSource] subject
    "Der Schuldner kann dem neuen Gläubiger die bezeichnete, bei der Abtretung im Rechtsgrund begründete Einwendung entgegensetzen"
    (d.opposable f r),
   found "instrument-protection-excluded-by-knowledge" [knowledgeSource] subject
    "Bei genau dieser Einwendung greift die Kenntnis- oder Kennenmüssenausnahme des § 405"
    (r.exception d f) (r.context.map (·.atTime))] ++ barred


namespace Examples

open ClaimReleaseAndAssignment (ClaimRef ClaimFrame Agreement CreditorPosition ContentComparison
  AttachmentFinding ExclusionAgreement)

set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

private def seller := "Bisherige Gläubigerin Lis"
private def buyer := "Neue Gläubigerin Yara"
private def debtor := "Schuldner X"
private def now : Tick := 90
private def episode (name : String) (t : Tick) : Occurrence := ⟨name,t,.yes⟩
private def known (r : α) : Record α := ⟨some r,.yes⟩
private def absent : Record α := ⟨none,.yes⟩
private def claim : ClaimRef := ⟨"Forderung A","Entstehungsgeschäft K",debtor,seller⟩
private def portion : PartRef := ⟨claim,.whole⟩
private def otherPortion : PartRef := ⟨claim,.part "Gesonderter Anteil"⟩
private def frame : ClaimFrame := ⟨portion,now,.yes,.yes⟩
private def agreement : Agreement :=
  ⟨"Abtretung Ü",seller,buyer,portion,episode "Bindende Abtretungsvereinbarung zwischen den Gläubigern" 40,.yes,.yes⟩
private def title : CreditorPosition := ⟨portion,seller,40,.yes⟩
private def content : ContentComparison := ⟨portion,buyer,seller,40,.no⟩
private def attached : AttachmentFinding := ⟨portion,agreement.id,40,.ordinaryProperty,.yes⟩
private def assignment : Assignment := ⟨frame,agreement,title,.existing (episode "Forderung entstanden" 12) .yes,
  .none .yes,some content,.ruledOut .yes,absent,absent,.unknown,some attached⟩
private def realTransfer : Facts := ⟨assignment,.ordinary .yes⟩
private def ref := realTransfer.ref
private def badTransfer : Facts := { realTransfer with
  assignment := { assignment with attachment := some { attached with mayBeAttachedInThisExtent := .no } } }
private def shamTransfer : Facts := { realTransfer with assignment := { assignment with life := .notExisting .yes } }
private def clauseTransfer : Facts := { realTransfer with assignment := { assignment with
  exclusion := .recorded (⟨portion,"Bezeichnetes vertragliches Abtretungsverbot",debtor,
    episode "Schuldner und ursprüngliche Gläubigerin vereinbaren Ausschluss" 20,40,.yes⟩ : ExclusionAgreement) .yes } }
private def landCompletion : SpecialCompletion :=
  ⟨ref,episode "Vorgeschriebene hypothekarische Förmlichkeiten beendet" 55,.landMortgage,.yes⟩
private def specialLand : Facts := { realTransfer with route := .special landCompletion }
private def shipCompletion := { landCompletion with
  route := .shipMortgage
  completion := episode "Eintragung des Übergangs im Schiffsregister" 60 }
private def specialShip : Facts := { realTransfer with route := .special shipCompletion }
private def wrongShipScope : Facts := { realTransfer with route := .special { shipCompletion with
  ref := { ref with target := otherPortion } } }

private def sec (kind : AccessoryKind) (id : String) (atTime : Tick := 18) : SecurityRight :=
  ⟨ref,id,kind,episode ("Bestellung " ++ id) atTime,.yes⟩
private def mortgage : AccessoryReview := ⟨sec .mortgage "Hypothek H" 48,absent⟩
private def ship : AccessoryReview := ⟨sec .shipMortgage "Schiffshypothek S" 50,absent⟩
private def pledge : AccessoryReview := ⟨sec .pledge "Pfandrecht P",absent⟩
private def surety : AccessoryReview := ⟨sec .surety "Recht aus Bürgschaft B",absent⟩
private def irrelevant : AccessoryReview := ⟨sec .other "Unabhängige Sicherheit D",absent⟩
private def unrelatedPledge := { pledge with right := { pledge.right with ref := { ref with target := otherPortion } } }
private def lateSurety := { surety with right := sec .surety "Erst später bestellte Bürgschaft" 48 }
private def excludedPledge := { pledge with pledgeExclusion := known ⟨ref,pledge.right.id,40,.yes⟩ }
private def foreignPledgeExclusion := { pledge with pledgeExclusion := known ⟨ref,"Anderes Pfandrecht Q",40,.yes⟩ }
private def excludedDifferentAccessory := { surety with pledgeExclusion := excludedPledge.pledgeExclusion }
private def enforcement : Preference := ⟨ref,"Belegtes Recht auf Vorzugsbefriedigung",.enforcement,.yes,40⟩
private def insolvency := { enforcement with usage := .insolvency }

private def delivery (thing : String) (t : Tick) : Delivery :=
  ⟨ref,thing,seller,buyer,episode ("Auslieferung " ++ thing) t,.yes⟩
private def information : NecessaryInformation := ⟨ref,"Nachweisbare Abrechnungsgrundlage",.yes,absent⟩
private def informationDelivered := { information with supplied := known (delivery information.topic 57) }
private def informationWrongRecipient := { information with supplied := known { delivery information.topic 57 with
  recipient := "Eine andere Person" } }
private def informationOpen := { information with necessaryToAssertThisRight := .unknown }
private def evidence : EvidentiaryDocument := ⟨ref,"Beweisurkunde U",.yes,now,.yes,absent⟩
private def noPossession := { evidence with formerCreditorPossessesIt := .no }
private def uncertainPossession := { evidence with formerCreditorPossessesIt := .unknown }
private def stalePossession := { evidence with possessionReviewedAt := 45 }
private def unrelatedDocument := { evidence with evidenceForThisClaim := .no }
private def evidenceDelivered := { noPossession with supplied := known (delivery evidence.id 61) }
private def evidenceOfOtherPortion := { evidence with ref := { ref with target := otherPortion } }

private def request : Request := ⟨ref,"Verlangen K",buyer,seller,episode "Verlangen der neuen Gläubigerin zugegangen" 52,
  .yes,.evidenceOfCompletedAssignment⟩
private def paperForm : Form.DeclarationFacts := {
  actualDocument := .yes
  handwrittenNameSignature := .yes
  certifiedPaperSignature := .yes }
private def issued : IssuedCertificate :=
  ⟨ref,request.id,"Beglaubigte Abtretungsurkunde C",seller,episode "Öffentlich beglaubigte Urkunde ausgestellt" 67,
    .yes,{ declarations := .single paperForm }⟩
private def price : CertificateCosts := ⟨ref,request.id,"Certifizierungskosten K",some 1950,"Cent",.yes⟩
private def certified : CertificateReview := ⟨known request,known issued,some price⟩
private def certifiedNoCostKnown := { certified with costs := none }
private def certificationBeforeRequest : CertificateReview := { certified with issue := known { issued with
  issue := episode "Ein früheres, anderes Beurkundungsverfahren" 41 } }
private def wrongCertificationRequest : CertificateReview := { certified with demand := known { request with
  reachedAt := episode "Deutlich vor späterer Abtretung erhalten" 38 } }
private def noDemand := { certified with demand := absent }
private def demandOpen := { certified with demand := {} }
private def wrongRequester := { certified with demand := known { request with requester := debtor } }
private def ordinaryPaper : CertificateReview := { certified with issue := known { issued with form := {
  declarations := .single {
    paperForm with
    certifiedPaperSignature := .no
    certifiedPaperMark := .no
    actualElectronicDocument := .no }
  jointNotarialRecording := .no
  judicialSettlement := .no } } }
private def qesCertificate : CertificateReview := { certified with issue := known { issued with form := {
  declarations := .single {
    actualElectronicDocument := .yes
    addedName := .yes
    ownQualifiedSignature := .yes
    certifiedQualifiedSignature := .yes } } } }
private def notarialCertificate := { certified with issue := known { issued with form := { jointNotarialRecording := .yes } } }
private def unrelatedCosts := { certified with costs := some { price with request := "Fremder Beglaubigungsantrag" } }
private def mortgageDemand : CertificateReview := { certified with demand := known { request with
  purpose := .authenticateMortgageAssignmentDeclaration
  reachedAt := episode "Verlangen zur besonderen Hypothekenabtretungserklärung" 62 } }

private def opposition (kind : DefenceKind) (name : String) (born : Tick := 22)
    (provedAt : Tick := 40) : Defence := ⟨ref,debtor,name,kind,
      episode "Rechtlicher Einwendungsgrund ermittelt" born,[⟨name,seller,provedAt,.yes⟩],.yes,none⟩
private def prior := opposition .limitation "Rechtlich begründete Verjährungseinrede"
private def priorMaturityOpen := { prior with presentlyMayBeAssertedInThisExtent := .unknown }
private def laterGround := opposition .discharge "Erlöschen nach Gläubigerwechsel" 53
private def beforeRegister := opposition .limitation "Verjährungseinrede zwischen Vereinbarung und Registervollzug" 52 55
private def staleDefence := { prior with establishments := [⟨prior.id,seller,41,.yes⟩] }
private def corroboratedDefence := { prior with establishments := [⟨prior.id,seller,40,.yes⟩,⟨prior.id,seller,40,.yes⟩] }
private def contestedDefence := { prior with establishments := [⟨prior.id,seller,40,.yes⟩,⟨prior.id,seller,40,.no⟩] }
private def wrongDefendedClaim := { prior with ref := { ref with target := otherPortion } }
private def theatre := opposition .shamIncurrence "Schein-Eingehung der behaupteten Schuld"
private def mereAcknowledgement := opposition .shamAcknowledgement "Schein-Anerkenntnis der bezeichneten Schuld"
private def exclusion : Defence := { opposition .contractualExclusion "Bindendes Abtretungsverbot für alle Verfügungsempfänger" with
  originalClause := some ⟨ref,"Vertraglich bindende Klausel",debtor,seller,.yes⟩ }
private def wrongClause : Defence := { exclusion with originalClause := some ⟨ref,"Abrede mit anderem Gläubiger",
  debtor,"Fremde frühere Kreditgeberin",.yes⟩ }
private def wrongDefenceKind := opposition .contentChange "Einrede des geänderten Leistungsinhalts"
private def structurallyBarred : Facts := { realTransfer with
  assignment := { assignment with content := some { content with wouldChangeWhatLegallyMustBePerformed := .yes } } }
private def shamButNotAttachable : Facts := { shamTransfer with
  assignment := { shamTransfer.assignment with attachment := badTransfer.assignment.attachment } }
private def shamAndContentChange : Facts := { shamTransfer with
  assignment := { shamTransfer.assignment with content := structurallyBarred.assignment.content } }
private def shamWithUnsettledContent : Facts := { shamTransfer with
  assignment := { shamTransfer.assignment with content := none } }
private def shamWithUnsettledAttachability : Facts := { shamTransfer with
  assignment := { shamTransfer.assignment with attachment := none } }
private def context : RelianceFrame := ⟨ref,40,.yes⟩
private def bondCertificate : DebtInstrument := ⟨ref,"Original der Schuldurkunde U",debtor,
  episode "Schuldner zeichnet die Schuldurkunde" 12,buyer,episode "Bezeichnete Urkunde bei der Abtretung vorgelegt" 40,.yes,.yes⟩
private def awareness (forDefence : Defence) : Knowledge := ⟨ref,buyer,forDefence.id,40,.no,.no⟩
private def relies (forDefence : Defence) : RelianceReview :=
  ⟨some context,known bondCertificate,some (awareness forDefence)⟩
private def knowing (d : Defence) : RelianceReview := { relies d with awareness := some { awareness d with knewThisSituation := .yes } }
private def shouldKnow (d : Defence) : RelianceReview :=
  { relies d with awareness := some { awareness d with hadToKnowThisSituation := .yes } }
private def knowsLater (d : Defence) : RelianceReview :=
  { relies d with awareness := some { awareness d with testedAt := 45, knewThisSituation := .yes } }
private def otherIssuer (d : Defence) : RelianceReview := { relies d with instrument := known { bondCertificate with
  debtorIssuer := "Eine andere Person" } }
private def laterPresentation (d : Defence) : RelianceReview := { relies d with instrument := known { bondCertificate with
  presentation := episode "Urkunde erst nach Abtretung vorgelegt" 43 } }
private def documentDifferentDefence : RelianceReview := { relies theatre with awareness := some (awareness exclusion) }
private def noMeaningfulDocument : RelianceReview := ⟨none,absent,none⟩

private def status (g : Guard) : Evidence :=
  if g.established then .yes else if g.established false then .no else if g.gaps.any (·.evidence == .disputed) then .disputed else .unknown

private def result (rs : List (Branch String)) (id : String) : Option (Evidence × Option Tick) :=
  (rs.find? (·.id == "assignment-" ++ id)).map (fun b => ⟨status b.guard,b.eventAt⟩)

private def yesAt (rs : List (Branch String)) (id : String) (time : Option Tick := none) : Bool :=
  result rs id == some (.yes,time)

private def outcome (rs : List (Branch String)) (id : String) (expected : Evidence) : Bool :=
  (result rs id).map Prod.fst == some expected

theorem each_statutory_security_follows_only_the_same_effective_transfer :
    (yesAt (mortgage.rules specialLand) "mortgage-follows-acquired-claim" (some 55) &&
      yesAt (ship.rules specialShip) "ship-mortgage-follows-acquired-claim" (some 60) &&
      yesAt (pledge.rules realTransfer) "pledge-follows-acquired-claim" (some 40) &&
      yesAt (surety.rules realTransfer) "surety-follows-acquired-claim" (some 40) &&
      outcome (pledge.rules badTransfer) "pledge-follows-acquired-claim" .no &&
      outcome (ship.rules wrongShipScope) "ship-mortgage-follows-acquired-claim" .no &&
      outcome (unrelatedPledge.rules realTransfer) "pledge-follows-acquired-claim" .no &&
      outcome (lateSurety.rules realTransfer) "surety-follows-acquired-claim" .no &&
      outcome (irrelevant.rules realTransfer) "pledge-follows-acquired-claim" .no) = true := by decide

theorem exclusion_extinguishes_only_the_specified_pledge :
    (outcome (excludedPledge.rules realTransfer) "pledge-follows-acquired-claim" .no &&
      yesAt (excludedPledge.rules realTransfer) "pledge-extinguished-on-exclusion-at-assignment" (some 40) &&
      outcome (foreignPledgeExclusion.rules realTransfer) "pledge-follows-acquired-claim" .unknown &&
      yesAt (excludedDifferentAccessory.rules realTransfer) "surety-follows-acquired-claim" (some 40)) = true := by decide

theorem attached_priority_has_its_own_proceeding_and_transfer_point :
    (yesAt (enforcement.rules realTransfer) "assignee-may-assert-preference-in-enforcement" (some 40) &&
      outcome (enforcement.rules realTransfer) "assignee-may-assert-preference-in-insolvency" .no &&
      yesAt (insolvency.rules realTransfer) "assignee-may-assert-preference-in-insolvency" (some 40) &&
      outcome (insolvency.rules badTransfer) "assignee-may-assert-preference-in-insolvency" .no &&
      outcome (insolvency.rules specialLand) "assignee-may-assert-preference-in-insolvency" .unknown) = true := by decide

theorem necessity_and_current_possession_are_distinct_from_actual_delivery :
    (yesAt (information.rules realTransfer) "former-creditor-owes-necessary-information" &&
      outcome (information.rules realTransfer) "required-information-was-provided" .no &&
      yesAt (informationDelivered.rules realTransfer) "required-information-was-provided" (some 57) &&
      outcome (informationWrongRecipient.rules realTransfer) "required-information-was-provided" .no &&
      outcome (informationOpen.rules realTransfer) "former-creditor-owes-necessary-information" .unknown &&
      yesAt (evidence.rules realTransfer) "former-creditor-owes-evidentiary-document-in-possession" &&
      outcome (unrelatedDocument.rules realTransfer) "former-creditor-owes-evidentiary-document-in-possession" .no &&
      outcome (noPossession.rules realTransfer) "former-creditor-owes-evidentiary-document-in-possession" .no &&
      outcome (stalePossession.rules realTransfer) "former-creditor-owes-evidentiary-document-in-possession" .unknown &&
      outcome (uncertainPossession.rules realTransfer) "former-creditor-owes-evidentiary-document-in-possession" .unknown &&
      yesAt (evidenceDelivered.rules realTransfer) "identified-evidentiary-document-was-delivered" (some 61) &&
      outcome (evidenceOfOtherPortion.rules realTransfer) "former-creditor-owes-evidentiary-document-in-possession" .no) = true := by decide

theorem request_and_public_authentication_are_separate_from_costs :
    (yesAt (certified.rules realTransfer) "former-creditor-owes-publicly-authenticated-certificate-on-demand" (some 52) &&
      yesAt (certified.rules realTransfer) "matching-publicly-authenticated-certificate-issued" (some 67) &&
      yesAt (qesCertificate.rules realTransfer) "matching-publicly-authenticated-certificate-issued" (some 67) &&
      yesAt (notarialCertificate.rules realTransfer) "matching-publicly-authenticated-certificate-issued" (some 67) &&
      outcome (ordinaryPaper.rules realTransfer) "matching-publicly-authenticated-certificate-issued" .no &&
      outcome (certificationBeforeRequest.rules realTransfer) "matching-publicly-authenticated-certificate-issued" .no &&
      outcome (wrongCertificationRequest.rules realTransfer) "former-creditor-owes-publicly-authenticated-certificate-on-demand" .no &&
      outcome (noDemand.rules realTransfer) "former-creditor-owes-publicly-authenticated-certificate-on-demand" .no &&
      outcome (demandOpen.rules realTransfer) "former-creditor-owes-publicly-authenticated-certificate-on-demand" .unknown &&
      outcome (wrongRequester.rules realTransfer) "former-creditor-owes-publicly-authenticated-certificate-on-demand" .no &&
      yesAt (certified.rules realTransfer) "assignee-bears-certificate-costs" &&
      yesAt (certified.rules realTransfer) "assignee-advances-certificate-costs" &&
      outcome (certifiedNoCostKnown.rules realTransfer) "assignee-advances-certificate-costs" .unknown &&
      outcome (unrelatedCosts.rules realTransfer) "assignee-bears-certificate-costs" .no &&
      outcome (mortgageDemand.rules specialLand) "assignee-bears-certificate-costs" .no) = true := by decide

theorem defence_ground_is_measured_at_the_actual_transfer_and_distinct_from_exercise :
    (yesAt (defenceRules realTransfer prior {}) "defence-founded-at-time-of-transfer" (some 40) &&
      yesAt (defenceRules realTransfer prior {}) "debtor-may-raise-preserved-defence-against-assignee" &&
      outcome (defenceRules realTransfer priorMaturityOpen {}) "debtor-may-raise-preserved-defence-against-assignee" .unknown &&
      outcome (defenceRules realTransfer laterGround {}) "defence-founded-at-time-of-transfer" .no &&
      yesAt (defenceRules specialLand beforeRegister {}) "defence-founded-at-time-of-transfer" (some 55) &&
      outcome (defenceRules realTransfer staleDefence {}) "defence-founded-at-time-of-transfer" .unknown &&
      yesAt (defenceRules realTransfer corroboratedDefence {}) "defence-founded-at-time-of-transfer" (some 40) &&
      outcome (defenceRules realTransfer contestedDefence {}) "defence-founded-at-time-of-transfer" .disputed &&
      outcome (defenceRules realTransfer wrongDefendedClaim {}) "defence-founded-at-time-of-transfer" .no) = true := by decide

theorem instrument_protection_compares_the_three_statutory_grounds_without_assuming_the_claim :
    (shamTransfer.assignment.effective.established false &&
      yesAt (defenceRules shamTransfer theatre (relies theatre)) "instrument-bars-sham-incurrence" (some 40) &&
      outcome (defenceRules shamTransfer theatre (relies theatre)) "instrument-bars-sham-acknowledgement" .no &&
      yesAt (defenceRules shamTransfer mereAcknowledgement (relies mereAcknowledgement)) "instrument-bars-sham-acknowledgement" (some 40) &&
      yesAt (defenceRules clauseTransfer exclusion (relies exclusion)) "instrument-bars-contractual-exclusion" (some 40) &&
      outcome (defenceRules shamButNotAttachable theatre (relies theatre)) "instrument-bars-sham-incurrence" .no &&
      outcome (defenceRules shamAndContentChange theatre (relies theatre)) "instrument-bars-sham-incurrence" .no &&
      outcome (defenceRules shamWithUnsettledContent theatre (relies theatre)) "instrument-bars-sham-incurrence" .unknown &&
      outcome (defenceRules shamWithUnsettledAttachability theatre (relies theatre)) "instrument-bars-sham-incurrence" .unknown &&
      outcome (defenceRules clauseTransfer wrongClause (relies wrongClause)) "instrument-bars-contractual-exclusion" .no &&
      outcome (defenceRules structurallyBarred wrongDefenceKind (relies wrongDefenceKind)) "instrument-bars-contractual-exclusion" .no &&
      outcome (defenceRules clauseTransfer exclusion noMeaningfulDocument) "instrument-bars-contractual-exclusion" .no) = true := by decide

theorem actual_and_constructive_knowledge_require_the_same_basis_and_time :
    (outcome (defenceRules shamTransfer theatre (knowing theatre)) "instrument-bars-sham-incurrence" .no &&
      yesAt (defenceRules shamTransfer theatre (knowing theatre)) "instrument-protection-excluded-by-knowledge" (some 40) &&
      outcome (defenceRules shamTransfer theatre (shouldKnow theatre)) "instrument-bars-sham-incurrence" .no &&
      yesAt (defenceRules shamTransfer theatre (shouldKnow theatre)) "instrument-protection-excluded-by-knowledge" (some 40) &&
      outcome (defenceRules shamTransfer theatre (knowsLater theatre)) "instrument-bars-sham-incurrence" .unknown &&
      outcome (defenceRules shamTransfer theatre documentDifferentDefence) "instrument-bars-sham-incurrence" .unknown &&
      outcome (defenceRules shamTransfer theatre (otherIssuer theatre)) "instrument-bars-sham-incurrence" .no &&
      outcome (defenceRules shamTransfer theatre (laterPresentation theatre)) "instrument-bars-sham-incurrence" .no) = true := by decide

theorem actual_possession_under_402_does_not_replace_an_authenticated_certificate_request :
    (yesAt (evidence.rules realTransfer) "former-creditor-owes-evidentiary-document-in-possession" &&
      outcome (noDemand.rules realTransfer) "former-creditor-owes-publicly-authenticated-certificate-on-demand" .no &&
      outcome (noPossession.rules realTransfer) "former-creditor-owes-evidentiary-document-in-possession" .no &&
      yesAt (certified.rules realTransfer) "former-creditor-owes-publicly-authenticated-certificate-on-demand" (some 52)) = true := by decide

theorem accessory_transition_requires_effective_acquisition
    (r : AccessoryReview) (f : Facts) (kind : AccessoryKind) :
    (r.kindTransfer f kind).established = true → (f.operates kind.source).established = true := by
  intro supported
  unfold AccessoryReview.kindTransfer Facts.atAcquisition Guard.established at supported
  exact (Bool.and_eq_true_iff.mp supported).1

private def demo (id description : String) (findings : List (Branch String)) : PackageCase :=
  { id := "ABTRETUNGSFOLGE-" ++ id,description,findings,asOf := some now,
    issues := ["Geprüft sind die genau bezeichnete Forderung, ihre Abtretung und die spezielle Rechtsfolge der §§ 401–405. Weitere Schuldner- und Vollstreckungsfragen bleiben eigenständig."] }

private def securityCase (id description : String) (r : AccessoryReview) (f : Facts := realTransfer) : PackageCase :=
  demo id description (r.rules f)

private def documentCase (id description : String) (d : EvidentiaryDocument) : PackageCase := demo id description (d.rules realTransfer)
private def certificateCase (id description : String) (c : CertificateReview) : PackageCase := demo id description (c.rules realTransfer)
private def defenceCase (id description : String) (d : Defence) (f : Facts := realTransfer)
    (r : RelianceReview := {}) : PackageCase := demo id description (defenceRules f d r)

def cases : List PackageCase := [
  securityCase "HYPOTHEK-GEHT-MIT" "Forderungsvertrag t40 und rechtlich belegter Übergang nach den besonderen hypothekenrechtlichen Erfordernissen t55. Bezeichnete Hypothek besteht beim wirksamen Übergang." mortgage specialLand,
  securityCase "SCHIFFSHYPOTHEK-GEHT-MIT" "Die Schiffshypothek sichert genau diesen Anspruch. Die für den tatsächlichen Übergang maßgebliche Registereintragung erfolgt t60." ship specialShip,
  securityCase "SCHIFFSREGISTER-FREMDE-FORDERUNG" "Die vorgelegte Registerbestätigung betrifft nur einen anderen Anteil des vermögensrechtlichen Anspruchs." ship wrongShipScope,
  securityCase "PFANDRECHT-GEHT-MIT" "Vorher bestelltes Pfandrecht P sichert die konkret bezeichnete erworbene Forderung. Der Übergang wurde ausdrücklich nicht ausgeschlossen." pledge,
  securityCase "BUERGSCHAFTSRECHT-GEHT-MIT" "Ein Recht aus einer zur Sicherung dieser Forderung bestellten Bürgschaft geht mit über." surety,
  securityCase "FREMDGENANNTE-SICHERHEIT" "Die ausdrücklich anders eingeordnete Sicherheit wird nicht unter die Liste der vier Arten eingeordnet." irrelevant,
  securityCase "BUERGSCHAFT-NACH-ERWERB" "Die einzige Bürgschaft wird erst nach dem tatsächlichen Übergang der Forderung bestellt." lateSurety,
  securityCase "FREMDER-SICHERUNGSUMFANG" "Das identifizierte Pfandrecht schützt einen anderen Anteil." unrelatedPledge,
  securityCase "PFANDRECHT-ABTRETUNG-UNWIRKSAM" "Die Forderungsübertragung ist wegen ausdrücklich fehlender Pfändbarkeit nicht wirksam." pledge badTransfer,
  securityCase "PFANDRECHTSUEBERGANG-AUSGESCHLOSSEN" "Die Forderung wird übertragen, der Übergang genau dieses Pfandrechts wird dabei rechtlich wirksam ausgeschlossen." excludedPledge,
  securityCase "PFANDRECHTSUEBERGANG-AUSSCHLUSS-FREMDE-SICHERHEIT" "Der vorgelegte Ausschluss betrifft ein anderes Pfandrecht als P." foreignPledgeExclusion,
  securityCase "PFANDAUSSCHLUSS-BUERGSCHAFT-UNBERUEHRT" "Der Pfandausschluss betrifft ein Pfandrecht, der konkrete Prüfgegenstand hier ist allein das Bürgschaftsrecht." excludedDifferentAccessory,
  demo "VORZUG-IN-VOLLSTRECKUNG" "Mit der Forderung verbundenes Vorzugsrecht ist zur Geltendmachung in der Zwangsvollstreckung belegt." (enforcement.rules realTransfer),
  demo "VORZUG-IN-INSOLVENZ" "Das gesetzlich mit der Forderung verbundene Vorzugsrecht ist für das Insolvenzverfahren zugeordnet." (insolvency.rules realTransfer),
  demo "VORZUG-ANDERER-ZEITPUNKT" "Der geprüfte Vorzugsbefund stammt vom Vertragsdatum t40. Die tatsächliche gesonderte Rechtsübertragung erfolgt t55." (insolvency.rules specialLand),
  demo "AUSKUNFT-NOETIG" "Die konkrete Information ist zur Geltendmachung nötig. Tatsächliche Erteilung ist ausdrücklich ausgeschlossen." (information.rules realTransfer),
  demo "AUSKUNFT-ERTEILT" "Die konkret nötige Auskunft wurde dem neuen Gläubiger tatsächlich erteilt." (informationDelivered.rules realTransfer),
  demo "AUSKUNFT-FALSCHER-EMPFAENGER" "Zugeordnete Auskunft wurde einer anderen Person mitgeteilt." (informationWrongRecipient.rules realTransfer),
  demo "AUSKUNFT-NOETIGKEIT-OFFEN" "Die Erforderlichkeit in Bezug auf die konkret übertragene Forderung ist offen." (informationOpen.rules realTransfer),
  documentCase "BEWEISURKUNDE-BESITZ" "Die zum Beweis der übertragenen Forderung dienende Urkunde befindet sich aktuell im Besitz der bisherigen Gläubigerin." evidence,
  documentCase "BEWEISURKUNDE-KEIN-BESITZ" "Besitz der bisherigen Gläubigerin ist nach vollständigem Befund ausgeschlossen." noPossession,
  documentCase "BEWEISURKUNDE-BESITZ-OFFEN" "Aktueller Besitz der beweiserheblichen Urkunde bleibt offen." uncertainPossession,
  documentCase "BEWEISURKUNDE-BESITZ-VERALTET" "Die vorgelegte Besitzfeststellung betrifft nur einen früheren Zeitpunkt." stalePossession,
  documentCase "BEWEISURKUNDE-ANDERER-ANSCHLUSS" "Urkunde im Besitz, aber nach Feststellung kein Beleg für diese Forderung." unrelatedDocument,
  documentCase "BEWEISURKUNDE-AUSGELIEFERT" "Die konkrete Beweisurkunde ist bereits ausgeliefert und befindet sich nun nicht mehr im Besitz der bisherigen Gläubigerin." evidenceDelivered,
  documentCase "BEWEISURKUNDE-FREMDER-ANTEIL" "Besitz und Beweisbedeutung beziehen sich auf einen ausdrücklich anderen Anteil." evidenceOfOtherPortion,
  certificateCase "BEGLAUBIGUNGSVERLANGEN-ERFUELLT" "Konkret zugegangenes Verlangen t52, zugeordnete Papierurkunde mit öffentlicher Beglaubigung t67 und konkrete Kostenposition." certified,
  certificateCase "URKUNDE-QUALIFIZIERT-ELEKTRONISCH" "Qualifizierte elektronische Signatur der bisherigen Gläubigerin ist notariell beglaubigt." qesCertificate,
  certificateCase "URKUNDE-NOTARIELL-BEURKUNDET" "Notarielle Beurkundung ist für die bezeugende Erklärung erfüllt." notarialCertificate,
  certificateCase "URKUNDE-NUR-SCHRIFTFORM" "Die Erklärung ist schriftlich eigenhändig unterzeichnet. Beglaubigung oder ihr Ersatz sind ausdrücklich ausgeschlossen." ordinaryPaper,
  certificateCase "URKUNDE-VOR-VERLANGEN" "Das konkret angebotene Beweismittel ist in einem früheren Vorgang vor diesem Verlangen ausgestellt worden." certificationBeforeRequest,
  certificateCase "VERLANGEN-VOR-ABTRETUNG" "Verlangen ging bei der bisherigen Gläubigerin vor dem tatsächlichen Forderungsübergang ein." wrongCertificationRequest,
  certificateCase "VERLANGEN-FEHLT" "Vollständiger Dossierbefund schließt ein konkretes Verlangen nach öffentlicher Beglaubigung aus." noDemand,
  certificateCase "VERLANGEN-OFFEN" "Tatsächlicher rechtlich erheblicher Zugang eines konkreten Verlangens ist offen." demandOpen,
  certificateCase "VERLANGEN-FALSCHER-ANTRAGSTELLER" "Das Verlangen stammt allein vom Schuldner, nicht von der neuen Gläubigerin." wrongRequester,
  certificateCase "BEGLAUBIGUNG-KOSTEN-OFFEN" "Das Verlangen ist wirksam und die Bescheinigung ausgestellt. Die konkreten gesetzlich erforderlichen Kosten bleiben offen." certifiedNoCostKnown,
  certificateCase "BEGLAUBIGUNG-FREMDE-KOSTEN" "Die Kostenschätzung betrifft einen anderen Antrag." unrelatedCosts,
  demo "BEGLAUBIGUNG-SPEZIELLE-HYPOTHEKENERKLAERUNG" "Das Verlangen betrifft die Beglaubigung der besonderen Abtretungserklärung nach § 1154 Absatz 1 Satz 2. Die dortige Kostentragung ist eigenständig zu prüfen." (mortgageDemand.rules specialLand),
  defenceCase "EINWENDUNG-BEGRUENDET" "Einwendung war im Rechtsgrund beim tatsächlichen Übergang begründet und ist jetzt im bezeichneten Umfang geltend zu machen." prior,
  defenceCase "EINWENDUNG-REIFE-OFFEN" "Der Rechtsgrund stand beim Übergang fest. Die aktuelle Möglichkeit ihrer Geltendmachung bleibt offen." priorMaturityOpen,
  defenceCase "EINWENDUNG-ERST-NACHHER" "Der Rechtsgrund entsteht erst nach dem tatsächlichen Übergang t40." laterGround,
  defenceCase "EINWENDUNG-VOR-REGISTER-NACH-VERTRAG" "Die Einwendung entsteht t52 und daher vor dem tatsächlichen Übergang t55 aus der gesondert belegten Spezialübertragung, obwohl der Vertrag früher geschlossen wurde." beforeRegister specialLand,
  defenceCase "EINWENDUNG-FREMDER-ZEITPUNKT" "Einziger Rechtsgrundbefund betrachtet einen anderen Zeitpunkt als den tatsächlichen Forderungsübergang." staleDefence,
  defenceCase "EINWENDUNG-UEBEREINSTIMMENDE-BELEGE" "Zwei zugeordnete Feststellungen tragen denselben Rechtsgrund beim gleichen Übergang." corroboratedDefence,
  defenceCase "EINWENDUNG-WIDERSPRECHENDE-BELEGE" "Zwei zugeordnete Feststellungen widersprechen einander zum Rechtsgrund beim gleichen Übergang." contestedDefence,
  defenceCase "EINWENDUNG-ANDERER-ANTEIL" "Einwendung betrifft nur einen anderen rechtlich bezeichneten Forderungsanteil." wrongDefendedClaim,
  defenceCase "SCHEIN-EINGEHUNG-URKUNDE" "Die Schuldurkunde des Schuldners wird bei der Abtretung vorgelegt. Der wahre Forderungsbestand wird wegen der Scheinbehauptung nicht vorausgesetzt." theatre shamTransfer (relies theatre),
  defenceCase "SCHEIN-ANERKENNTNIS-URKUNDE" "Die Schuldurkunde trägt den Einwendungsausschluss bei konkret nur zum Schein erklärtem Anerkenntnis." mereAcknowledgement shamTransfer (relies mereAcknowledgement),
  defenceCase "URKUNDE-INHALTSVERGLEICH-OFFEN" "Bei sonst belegtem Urkundenvorgang fehlt der konkrete Vergleich des Leistungsinhalts beim Gläubigerwechsel." theatre shamWithUnsettledContent (relies theatre),
  defenceCase "URKUNDE-PFAENDBARKEIT-OFFEN" "Bei sonst belegtem Urkundenvorgang fehlt die rechtliche Prüfung der Pfändbarkeit gerade des bezeichneten Anspruchsumfangs." theatre shamWithUnsettledAttachability (relies theatre),
  defenceCase "URKUNDE-BEI-UNPFAENDBARKEIT" "Die Urkunde und fehlende Kenntnis sind belegt. Ausdrücklich festgestellt ist ein eigenständiges Übertragungshindernis aus § 400." theatre shamButNotAttachable (relies theatre),
  defenceCase "URKUNDE-BEI-SELBSTAENDIGEM-INHALTSHINDERNIS" "Die belegte eigenständige Änderung des Leistungsinhalts durch den Erwerber bleibt trotz vorhandener Urkunde erheblich." theatre shamAndContentChange (relies theatre),
  defenceCase "ABTRETUNGSVERBOT-URKUNDE" "Schuldner vereinbarte mit der ursprünglichen Gläubigerin den Ausschluss. Umfang und Voraussetzungen des konkreten urkundengestützten Einwendungsausschlusses sind belegt." exclusion clauseTransfer (relies exclusion),
  defenceCase "ABTRETUNGSVERBOT-FREMDER-VERTRAGSPARTNER" "Dokumentierte Abrede betrifft einen anderen als den ursprünglich bezeichneten Gläubiger." wrongClause clauseTransfer (relies wrongClause),
  defenceCase "INHALTLICHE-UNUEBERTRAGBARKEIT-KEIN-405-TATBESTAND" "Es geht um Änderung des Leistungsinhalts beim Gläubigerwechsel. § 405 erfasst diese Abtretungshürde nicht." wrongDefenceKind structurallyBarred (relies wrongDefenceKind),
  defenceCase "URKUNDE-FEHLT-KEIN-SCHUTZ" "Ein begründetes Abtretungsverbot steht zur Prüfung. Eine qualifizierte Schuldurkunde ist nach vollständiger Akte ausgeschlossen." exclusion clauseTransfer noMeaningfulDocument,
  defenceCase "URKUNDE-KENNTNIS" "Die neue Gläubigerin kannte die Schein-Eingehung beim konkret bezeichneten Abtretungsvorgang." theatre shamTransfer (knowing theatre),
  defenceCase "URKUNDE-KENNENMUESSEN" "Die neue Gläubigerin musste den konkreten Einwendungsgrund kennen." theatre shamTransfer (shouldKnow theatre),
  defenceCase "URKUNDE-KENNTNIS-SPAETERER-ZEITPUNKT" "Kenntnis ist nur zu einem späteren Zeitpunkt festgestellt. Der Kenntnisstand bei der Abtretung bleibt offen." theatre shamTransfer (knowsLater theatre),
  defenceCase "URKUNDE-FREMDER-KENNTNISGEGENSTAND" "Kenntnisprüfung betrifft ein Abtretungsverbot statt der behaupteten Schein-Eingehung." theatre shamTransfer documentDifferentDefence,
  defenceCase "URKUNDE-FREMDER-AUSSTELLER" "Die vorgelegte Schuldurkunde wurde von einer anderen Person ausgestellt." theatre shamTransfer (otherIssuer theatre),
  defenceCase "URKUNDE-ERST-SPAETER-VORGELEGT" "Vorlage erfolgte erst nach der maßgeblichen Abtretungshandlung." theatre shamTransfer (laterPresentation theatre)]

end Examples

def package : Package where
  id := "assignment-consequences"
  title := "Nebenrechte, Auskunft, Urkunden und Einwendungen bei Abtretung (§§ 401–405 BGB)"
  cases := Examples.cases

end GermanLegalLean.BGB.AssignmentConsequences
