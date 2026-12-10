import GermanLegalLean.Statutes.BGB.PaymentAuthorization

namespace GermanLegalLean.BGB.PaymentInstrumentBlocking

open PaidBusinessManagement (fact gap chronology)
open PaymentInstrument (Instrument InstrumentReference)
open PaymentServiceAgreements (Account ExternalService ordered)
open PaymentServiceScope (Reference)
open PaymentAuthorization (MethodAgreement)
open Obligations (Datum)
open PerformanceBreach (Occurrence)

abbrev amountSource := "bgb.675k.1.1.agreed-amount-limits-on-use-of-the-payment-instrument"
abbrev blockSource := "bgb.675k.2.1.agreed-authority-to-block"
abbrev securitySource := "bgb.675k.2.1.1.security-related-objective-ground"
abbrev suspectedSource := "bgb.675k.2.1.2.suspected-unauthorized-or-fraudulent-use"
abbrev riskSource := "bgb.675k.2.1.3.substantially-increased-default-risk-with-credit"
abbrev blockingNoticeSource := "bgb.675k.2.2.notify-payer-before-if-possible-or-promptly-after-block"
abbrev reasonsSource := "bgb.675k.2.3.state-reasons-for-block"
abbrev secrecySource := "bgb.675k.2.4.withhold-reasons-if-disclosure-breaks-law"
abbrev restoreSource := "bgb.675k.2.5.unblock-or-replace-after-reasons-cease"
abbrev releaseNoticeSource := "bgb.675k.2.6.promptly-notify-user-of-unblocking"
abbrev accessSource := "bgb.675k.3.1.notify-user-reasons-for-access-refusal-using-agreed-form"
abbrev accessTimeSource := "bgb.675k.3.2.notify-before-if-possible-or-promptly-after-access-refusal"
abbrev accessSecrecySource := "bgb.675k.3.3.withhold-reasons-to-comply-with-legal-obligation"

structure SpendingLimit where
  instrument : InstrumentReference
  agreement : Occurrence
  method : MethodAgreement
  maximum : Datum Nat
  legallyAgreedAndMatchesExactlyThisUse : Evidence := .unknown
  sameMomentAsMethodValidated : Evidence := .unknown
  deriving Repr

def SpendingLimit.agreed (l : SpendingLimit) (i : Instrument) (c : PaymentServiceAgreements.Context) : Guard := .all [
  i.agreedUnder c amountSource,
  .check "Vereinbarung betrifft genau dieses für Zustimmung verwendbare Instrument im Verhältnis zum Zahler"
    (l.instrument == i.ref && l.method.scope == c.scope && (c.role == .payer || c.role == .both)),
  l.method.instrumentAdmitted i,
  l.method.agreement.observed c.contract.asOf "Verwendung als Zustimmungsinstrument ist zwischen den Parteien vereinbart" [amountSource],
  chronology amountSource [c.contract.concluded,i.agreement,l.method.agreement,l.agreement],
  ordered l.method.agreement l.agreement l.sameMomentAsMethodValidated
    "Betragsobergrenze gehört zur bereits vereinbarten Verwendung als Zustimmungsinstrument" amountSource,
  l.agreement.observed c.contract.asOf "Konkrete Betragsobergrenze wurde vereinbart" [amountSource],
  fact amountSource "Art der Zustimmung ist für den konkreten Zahler wirksam vereinbart" l.method.agreedBetweenProviderAndPayer,
  fact amountSource "Diese bestimmte Betragsobergrenze ist in diesem Nutzungsumfang wirksam vereinbart"
    l.legallyAgreedAndMatchesExactlyThisUse]

structure LimitUse where
  instrument : InstrumentReference
  order : String
  useAt : Occurrence
  reviewedAmountInSameLegalUnit : Datum Nat
  attributedToTheExactLimit : Evidence := .unknown
  limitAlreadyAppliesAtSharedMark : Evidence := .unknown
  deriving Repr

def LimitUse.exceeds (u : LimitUse) (l : SpendingLimit) (i : Instrument) (c : PaymentServiceAgreements.Context) : Guard := .all [
  l.agreed i c,
  .check "Nutzung gehört genau zum erfassten Instrument und Zahlungsvorgang"
    (u.instrument == l.instrument && !u.order.isEmpty && !u.useAt.name.isEmpty),
  u.useAt.observed c.contract.asOf "Zahlungsinstrument wird für die konkret geprüfte Zahlung genutzt" [amountSource],
  ordered l.agreement u.useAt u.limitAlreadyAppliesAtSharedMark
    "Vereinbarte Betragsobergrenze gilt zeitlich schon für die zugeordnete Nutzung" amountSource,
  fact amountSource "Geprüfter Betrag und Bezugszeitraum sind mit der konkreten Obergrenze rechtlich vergleichbar" u.attributedToTheExactLimit,
  l.maximum.checked "Vereinbarte konkrete Betragsobergrenze" [amountSource] fun limit =>
    u.reviewedAmountInSameLegalUnit.checked "Rechtlich zugeordneter Betrag in derselben Einheit" [amountSource] fun amount =>
      .check s!"Geprüfter Betrag {amount} übersteigt die vereinbarte Grenze {limit}" (limit < amount)]

inductive Ground where
  | security (objectiveReasonsRelatedToInstrumentSecurity : Evidence)
  | suspectedUnauthorized (factsSupportTheConcreteSuspicion : Evidence)
  | suspectedFraud (factsSupportTheConcreteSuspicion : Evidence)
  | creditRisk (instrumentGrantsCredit : Evidence) (materiallyIncreasedRiskOfDefault : Evidence)
  | unknown | disputed
  deriving Repr

def Ground.admitsBlocking (g : Ground) : Guard :=
  match g with
  | .security reasons =>
    fact securitySource "Sachliche Gründe im Zusammenhang mit der Sicherheit dieses Instruments rechtfertigen die Sperre" reasons
  | .suspectedUnauthorized qualifies =>
    fact suspectedSource "Begründeter Verdacht betrifft nicht autorisierte Verwendung dieses konkreten Instruments" qualifies
  | .suspectedFraud qualifies =>
    fact suspectedSource "Begründeter Verdacht betrifft betrügerische Verwendung dieses konkreten Instruments" qualifies
  | .creditRisk credit material => .all [
    fact riskSource "Das konkret genannte Zahlungsinstrument räumt einen Kredit ein" credit,
    fact riskSource "Risiko ist wesentlich erhöht, dass der Zahler die zugeordnete Zahlungspflicht nicht erfüllen kann" material]
  | .unknown => gap blockSource "Gesetzlich zulässiger Sperrgrund für genau dieses Instrument"
  | .disputed => fact blockSource "Zulässiger Sperrgrund für die tatsächlich vorgenommene Sperre ist streitig" .disputed

structure GroundReview where
  id : String
  ground : Ground
  actualClauseCoversThisGround : Evidence := .unknown
  deriving Repr

def GroundReview.permits (r : GroundReview) : Guard := .all [
  fact blockSource ("Genau dieser geltend gemachte Grund ist von der Sperrbefugnis umfasst: " ++ r.id)
    r.actualClauseCoversThisGround,
  r.ground.admitsBlocking]

structure Block where
  instrument : InstrumentReference
  id : String
  blocked : Occurrence
  agreement : Occurrence
  grounds : List GroundReview
  actualBlockConcernsThisInstrument : Evidence := .unknown
  contractAllowsBlockingOnTheRelevantGround : Evidence := .unknown
  agreementEarlierAtSharedMark : Evidence := .unknown
  noticeAlsoRegardingThisOtherwiseUnlawfulBlock : Evidence := .unknown
  instrumentAgreedAtSharedMark : Evidence := .unknown
  frameworkAlreadyInForceAtSharedMark : Evidence := .unknown
  deriving Repr

def Block.occurred (b : Block) (i : Instrument) (c : PaymentServiceAgreements.Context) : Guard := .all [
  i.agreedUnder c blockSource,
  .check "Tatsächliche Sperre ist genau diesem Instrument, Vertrag und Zahler zugeordnet"
    (b.instrument == i.ref && !b.id.isEmpty && !b.blocked.name.isEmpty && (c.role == .payer || c.role == .both)),
  b.blocked.observed c.contract.asOf "Die konkrete Sperre ist tatsächlich gesetzt" [blockSource],
  ordered c.contract.concluded b.blocked b.frameworkAlreadyInForceAtSharedMark
    "Zahlungsdienstverhältnis besteht bereits bei der konkret erfassten Sperre" blockSource,
  ordered i.agreement b.blocked b.instrumentAgreedAtSharedMark
    "Genau dieses Instrument ist bereits beim belegten Sperrvorgang vereinbart" blockSource,
  fact blockSource "Akte belegt die Sperre gerade dieses Zahlungsinstruments" b.actualBlockConcernsThisInstrument]

def Block.permitted (b : Block) (i : Instrument) (c : PaymentServiceAgreements.Context) : Guard := .all [
  b.occurred i c,
  .check "Sperrgrund und konkrete Vereinbarung sind eindeutig bezeichnet"
    (!b.agreement.name.isEmpty && (b.grounds.map (·.id)).Nodup && b.grounds.all (fun g => !g.id.isEmpty)),
  b.agreement.observed c.contract.asOf "Sperrbefugnis ist tatsächlich vereinbart" [blockSource],
  chronology blockSource [c.contract.concluded,i.agreement,b.agreement,b.blocked],
  ordered b.agreement b.blocked b.agreementEarlierAtSharedMark
    "Sperrbefugnis ist bei der tatsächlichen Sperre schon vereinbart" blockSource,
  fact blockSource "Vereinbarung erlaubt gerade die Sperre wegen des geprüften Grundes"
    b.contractAllowsBlockingOnTheRelevantGround,
  if b.grounds.isEmpty then gap blockSource "Konkreter Sperrgrund im Rahmen der bezeichneten Vereinbarung"
  else .any (b.grounds.map (·.permits))]

def Block.owesNotice (b : Block) (i : Instrument) (c : PaymentServiceAgreements.Context) : Guard := .all [
  b.occurred i c,
  .any [b.permitted i c,
    fact blockingNoticeSource "Diese sonst rechtswidrige Sperre fällt nach getrennter rechtlicher Beurteilung ebenfalls unter die Informationspflicht"
      b.noticeAlsoRegardingThisOtherwiseUnlawfulBlock]]

inductive ReasonsContent where
  | allApplicableReasonsGiven
  | restricted (exactIndicatedObligation : String) (legallyCannotGiveThisPart : Evidence)
      (allOtherReasonsDisclosed : Evidence)
  | omittedWithoutGround
  | unknown | disputed
  deriving Repr

def ReasonsContent.suffices (v : ReasonsContent) (source secrecy : String) : Guard :=
  match v with
  | .allApplicableReasonsGiven => fact source "Sämtliche einschlägigen Gründe sind dem Nutzer tatsächlich mitgeteilt" .yes
  | .restricted duty wouldBreach other => .all [
    .check "Gesetzliche Verpflichtung zur fehlenden Teilangabe ist genau bezeichnet" !duty.isEmpty,
    fact secrecy "Gerade die vorenthaltene Auskunft würde gegen die für diesen Dienstleister geltende gesetzliche Verpflichtung verstoßen"
      wouldBreach,
    fact source "Übrige mitteilbare Gründe wurden tatsächlich offengelegt" other]
  | .omittedWithoutGround => fact source "Erforderliche Gründe sind mitgeteilt oder durften weggelassen werden" .no
  | .unknown => gap source "Sämtliche mitzuteilenden Gründe und rechtlicher Grund einer teilweisen Nichtangabe"
  | .disputed => fact source "Mitgeteilte Gründe oder gesetzliches Verbot der Angabe sind streitig" .disputed

structure Notice where
  scope : Reference
  caseId : String
  sender : String
  recipient : String
  reached : Occurrence
  couldNotifyBeforeReference : Evidence := .unknown
  promptlyAfterReference : Evidence := .unknown
  beforeReferenceAtSharedMark : Evidence := .unknown
  afterReferenceAtSharedMark : Evidence := .unknown
  communicatedThisMeasure : Evidence := .unknown
  reasons : ReasonsContent
  deriving Repr

def Notice.deliveredFor (n : Notice) (c : PaymentServiceAgreements.Context) (id source : String) : Guard := .all [
  .check "Mitteilung gehört zur konkreten Maßnahme und ist vom Anbieter an den richtigen Nutzer gerichtet"
    (n.scope == c.scope && n.caseId == id && n.sender == c.scope.serviceProvider && n.recipient == c.scope.user &&
      !n.reached.name.isEmpty),
  n.reached.observed c.contract.asOf "Mitteilung ist dem konkreten Nutzer tatsächlich zugegangen" [source],
  fact source "Mitteilung hat gerade die bezeichnete Maßnahme zum Gegenstand" n.communicatedThisMeasure]

def Notice.timely (n : Notice) (reference : Occurrence) (source : String) : Guard :=
  if n.reached.atTime == reference.atTime && n.beforeReferenceAtSharedMark == .yes &&
      n.afterReferenceAtSharedMark == .yes then
    fact source "Gleiche Zeitmarke trägt entgegengesetzte Belege für die Reihenfolge von Mitteilung und Maßnahme" .disputed
  else .all [
    chronology source [reference,n.reached],
    .any [
      ordered n.reached reference n.beforeReferenceAtSharedMark "Nutzer ist über die Maßnahme vorher unterrichtet" source,
      .all [
        ordered reference n.reached n.afterReferenceAtSharedMark "Unterrichtung folgt nach der konkreten Maßnahme" source,
        .deny (fact source "Eine vorherige Unterrichtung des konkreten Nutzers war möglich" n.couldNotifyBeforeReference),
        fact source "Nachricht erreicht den Nutzer unverzüglich nach der konkreten Maßnahme" n.promptlyAfterReference]]]

def Notice.forBlock (n : Notice) (b : Block) (i : Instrument) (c : PaymentServiceAgreements.Context) : Guard := .all [
  b.owesNotice i c,
  n.deliveredFor c b.id blockingNoticeSource,
  chronology blockingNoticeSource [c.contract.concluded,i.agreement,b.agreement,b.blocked,n.reached],
  n.timely b.blocked blockingNoticeSource,
  n.reasons.suffices reasonsSource secrecySource]

structure Clearance where
  instrument : InstrumentReference
  block : String
  clearance : Occurrence
  knownAllGroundsHaveCeased : Evidence := .unknown
  afterBlockAtSharedMark : Evidence := .unknown
  deriving Repr

def Clearance.mustRestore (a : Clearance) (b : Block) (i : Instrument) (c : PaymentServiceAgreements.Context) : Guard := .all [
  b.occurred i c,
  .check "Wegfall der Gründe betrifft exakt dieselbe Sperre und ihr Instrument"
    (a.instrument == b.instrument && a.block == b.id && !a.clearance.name.isEmpty),
  a.clearance.observed c.contract.asOf "Wegfall der im Fall maßgeblichen Sperrgründe ist zugeordnet" [restoreSource],
  ordered b.blocked a.clearance a.afterBlockAtSharedMark
    "Die Sperrgründe sind nach der tatsächlich gesetzten Sperre entfallen" restoreSource,
  fact restoreSource "Sämtliche tragenden Gründe für diese Sperre sind entfallen" a.knownAllGroundsHaveCeased]

inductive RestorationKind where
  | unlocks (instrument : InstrumentReference)
  | replaces (old new : InstrumentReference)
  | unknown | disputed
  deriving Repr

structure Restoration where
  instrument : InstrumentReference
  block : String
  activity : Occurrence
  kind : RestorationKind
  actuallyRestoresUseOfExactlyThisInstrument : Evidence := .unknown
  afterClearanceAtSharedMark : Evidence := .unknown
  afterBlockAtSharedMark : Evidence := .unknown
  deriving Repr

def Restoration.actual (r : Restoration) (b : Block) (i : Instrument)
    (c : PaymentServiceAgreements.Context) : Guard := .all [
  b.occurred i c,
  .check "Entsperrung oder Ersatz bezieht sich exakt auf die tatsächlich gesetzte Sperre"
    (r.instrument == b.instrument && r.block == b.id && !r.activity.name.isEmpty),
  r.activity.observed c.contract.asOf "Dienstleister hat eine Entsperrung oder den Ersatz tatsächlich vorgenommen" [restoreSource],
  chronology restoreSource [c.contract.concluded,b.blocked,r.activity],
  ordered b.blocked r.activity r.afterBlockAtSharedMark
    "Tatsächlicher Wiederherstellungsvorgang folgt der konkreten Sperre" restoreSource,
  fact restoreSource "Durch diesen Vorgang wird die gebotene Entsperrung oder der gebotene Ersatz tatsächlich bewirkt"
    r.actuallyRestoresUseOfExactlyThisInstrument,
  match r.kind with
  | .unlocks released => .check "Dasselbe Instrument wird entsperrt" (released == r.instrument)
  | .replaces old new => .all [new.valid,
      .check "Genau das gesperrte Instrument wird durch ein anderes Instrument desselben Nutzers ersetzt"
        (old == r.instrument && old.scope == new.scope && old.tool != new.tool)]
  | .unknown => gap restoreSource "Entsperrung genau dieses Instruments oder Ersatz durch ein neues"
  | .disputed => fact restoreSource "Bewirkte Entsperrung oder Ersatz ist streitig" .disputed]

def Restoration.performed (r : Restoration) (a : Clearance) (b : Block) (i : Instrument)
    (c : PaymentServiceAgreements.Context) : Guard := .all [
  a.mustRestore b i c,r.actual b i c,
  chronology restoreSource [c.contract.concluded,b.blocked,a.clearance,r.activity],
  ordered a.clearance r.activity r.afterClearanceAtSharedMark
    "Entsperrung oder Ersatz folgt auf den belegten Wegfall der Gründe" restoreSource]

def Restoration.owesReleaseNotice (r : Restoration) (b : Block) (i : Instrument)
    (c : PaymentServiceAgreements.Context) : Guard := .all [
  r.actual b i c,
  (match r.kind with
    | .unlocks _ => fact releaseNoticeSource "Das konkrete Instrument wird tatsächlich entsperrt" .yes
    | .replaces .. => fact releaseNoticeSource "Das bisherige Instrument wurde entsperrt" .no
    | .unknown => gap releaseNoticeSource "Tatsächliche Entsperrung"
    | .disputed => fact releaseNoticeSource "Entsperrung ist streitig" .disputed)]

def Restoration.releaseNotice (r : Restoration) (b : Block) (i : Instrument)
    (c : PaymentServiceAgreements.Context) (n : Notice) : Guard := .all [
  r.owesReleaseNotice b i c,
  n.deliveredFor c b.id releaseNoticeSource,
  chronology releaseNoticeSource [c.contract.concluded,b.blocked,r.activity,n.reached],
  ordered r.activity n.reached n.afterReferenceAtSharedMark
    "Unterrichtung erreicht den Nutzer bei oder nach der konkreten Entsperrung" releaseNoticeSource,
  fact releaseNoticeSource "Unterrichtung nach Entsperrung erfolgt unverzüglich" n.promptlyAfterReference]

structure AccessRefusal where
  scope : Reference
  id : String
  account : Account
  outsideProvider : String
  kind : ExternalService
  denied : Occurrence
  actualRefusalOfThisOutsideProvider : Evidence := .unknown
  actualAccountProviderRefused : Evidence := .unknown
  objectiveReasonsOfUnauthorizedOrFraudulentUse : Evidence := .unknown
  adequatelyDocumentedUnderSection52Zag : Evidence := .unknown
  relationshipAlreadyInForceAtSharedMark : Evidence := .unknown
  deriving Repr

def AccessRefusal.owed (a : AccessRefusal) (c : PaymentServiceAgreements.Context) : Guard := .all [
  c.bound accessSource,
  a.account.belongs c.scope accessSource,
  a.kind.qualifies,
  .check "Verweigerung betrifft den zugeordneten Kontoführer, externen Dienstleister und das geprüfte Konto"
    (a.scope == c.scope && !a.id.isEmpty && !a.outsideProvider.isEmpty &&
      a.outsideProvider != c.scope.serviceProvider && !a.denied.name.isEmpty),
  a.denied.observed c.contract.asOf "Kontoführer verweigert dem konkret bezeichneten Dienstleister den Zugang" [accessSource],
  ordered c.contract.concluded a.denied a.relationshipAlreadyInForceAtSharedMark
    "Das konkrete Zahlungsverhältnis besteht bei der Zugangsverweigerung bereits" accessSource,
  fact accessSource "Verweigerung des externen Zugangs zur bezeichneten Konto-Verbindung ist tatsächlich festgestellt"
    a.actualRefusalOfThisOutsideProvider,
  fact accessSource "Gerade der bezeichnete kontoführende Zahlungsdienstleister verweigert den Zugang"
    a.actualAccountProviderRefused]

def AccessRefusal.allowedUnderSection52Zag (a : AccessRefusal) (c : PaymentServiceAgreements.Context) : Guard := .all [
  a.owed c,
  fact accessSource "Objektiver Grund betrifft unerlaubten oder betrügerischen Zugang oder Auslösung zum betroffenen Konto"
    a.objectiveReasonsOfUnauthorizedOrFraudulentUse,
  fact accessSource "Der konkrete Grund ist nach § 52 Abs. 1 ZAG gebührend nachgewiesen"
    a.adequatelyDocumentedUnderSection52Zag]

structure AccessNoticeForm where
  scope : Reference
  refusal : String
  noticeEvent : Occurrence
  formAgreedInTheFrameworkAgreement : Evidence := .unknown
  noticeWasActuallyInTheAgreedForm : Evidence := .unknown
  deriving Repr

def Notice.forAccessRefusal (n : Notice) (a : AccessRefusal) (c : PaymentServiceAgreements.Context)
    (form : AccessNoticeForm) : Guard := .all [
  a.owed c,
  n.deliveredFor c a.id accessSource,
  n.timely a.denied accessTimeSource,
  .check "Formprüfung gehört zum genau zugeordneten Rahmen, der Verweigerung und der Unterrichtung"
    (form.scope == a.scope && form.refusal == a.id && form.noticeEvent.name == n.reached.name),
  chronology accessSource [c.contract.concluded,a.denied,n.reached,form.noticeEvent],
  fact accessSource "Form für diese Unterrichtung ist im Zahlungsdiensterahmenvertrag wirksam vereinbart"
    form.formAgreedInTheFrameworkAgreement,
  fact accessSource "Tatsächliche Benachrichtigung erfolgt in der vereinbarten Form" form.noticeWasActuallyInTheAgreedForm,
  n.reasons.suffices accessSource accessSecrecySource]

end GermanLegalLean.BGB.PaymentInstrumentBlocking
