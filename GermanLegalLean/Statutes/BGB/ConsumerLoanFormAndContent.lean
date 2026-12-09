import GermanLegalLean.Statutes.BGB.ConsumerLoanContractForm

namespace GermanLegalLean.BGB.ConsumerLoanFormAndContent

open AvoidanceGrounds (Moment Observation)
open ConsumerLoanScope (Facts EarlierCredit Assessment)
open ConsumerLoanContractForm
open ConsumerLoanPrecontractInformation (observedConclusion)
open LoanObligations (LoanRef)

abbrev durableSource := "bgb.492.5.1.post-contractual-durable-medium"
abbrev selectedMediumSource := "bgb.492.5.2.paper-or-contractually-designated-medium"
abbrev curingSource := "bgb.492.6.1.later-supply-after-validity"
abbrev revisedCopySource := "bgb.492.6.2.only-revised-copy-when-terms-changed"
abbrev priorDocumentsSource := "bgb.492.6.3.provide-section-356b-document-in-time"
abbrev oneMonthNoticeSource := "bgb.492.6.4.durable-notice-of-one-month-from-receipt"
abbrev indexSource := "bgb.492.7.variable-index-objective-defined-available-verifiable"
abbrev noUnsolicitedSource := "bgb.492.8.1.no-funds-without-prior-request-and-express-consent"
abbrev noClaimSource := "bgb.492.8.2.unsolicited-funds-create-no-claim"
abbrev misdirectedSource := "bgb.492.8.3.misdirection-and-recognition-leave-statutory-claims-open"
abbrev mistakeSource := "bgb.492.8.3.mistaken-request-and-consent-leave-statutory-claims-open"
abbrev disproportionateSource := "bgb.492.9.1.disproportionate-apr-voids-credit"
abbrev ordinaryThresholdSource := "bgb.492.9.2.regular-apr-relative-or-absolute-threshold"
abbrev linkedSecuritySource := "bgb.492.9.3.security-for-void-credit-is-void"

private def fact (src label : String) (evidence : Evidence) : Guard := .fact label evidence [src]

private def branch (id : String) (sources : List String) (f : Facts) (outcome : String) (guard : Guard)
    (eventAt : Option Tick := none) : Branch String :=
  ⟨"consumer-loan-form-and-content-" ++ id, sources, f.context.subject, outcome, guard,
    if guard.established then eventAt else none⟩

private def ordered (before after : Observation) (src label : String) (strict : Bool := false)
    (sameMarkOrder : Evidence := .unknown) : Guard :=
  match before.when?, after.when? with
  | some a, some b =>
    if !(a.noLaterThan b) then .check label false
    else if !strict || !(b.noLaterThan a) then .check label true
    else fact src (label ++ " bei gleicher Zeitmarke") sameMarkOrder
  | _, _ => fact src label .unknown

inductive LaterNoticeKind where
  | rateAdjustment493Three | contractChanges493Seven | noticeOfTermination499One | refusalOfDraw499Two
  | overdraftStatement504One | overdraftIncrease504Three
  | ordinary (citation : String) | unknown | disputed
  deriving Repr

def LaterNoticeKind.special : LaterNoticeKind → Guard
  | .rateAdjustment493Three | .contractChanges493Seven | .noticeOfTermination499One | .refusalOfDraw499Two
  | .overdraftStatement504One | .overdraftIncrease504Three => fact selectedMediumSource
    "Erklärung ist einer der in § 492 Absatz 5 Satz 2 ausdrücklich genannten Arten zugeordnet" .yes
  | .ordinary _ => fact selectedMediumSource "Die Erklärung gehört zum engeren Katalog nach Satz 2" .no
  | .unknown => fact selectedMediumSource "Zuordnung der Erklärung zum engeren Katalog nach Satz 2" .unknown
  | .disputed => fact selectedMediumSource "Zuordnung der Erklärung zum engeren Katalog nach Satz 2" .disputed

def LaterNoticeKind.legacyIncluded : LaterNoticeKind → Bool
  | .rateAdjustment493Three | .noticeOfTermination499One | .refusalOfDraw499Two
  | .overdraftStatement504One | .overdraftIncrease504Three => true
  | _ => false

structure OlderIndefiniteCredit where
  prior : EarlierCredit
  wasIndefiniteGeneralCreditUnderApplicableRules : Evidence := .unknown
  namedIssueFallsUnderTransitionalException : Evidence := .unknown
  deriving Repr

inductive NoticeVersion where
  | current | oldIndefinite (record : OlderIndefiniteCredit) | unknown | disputed
  deriving Repr

structure LaterNotice where
  communication : LoanCommunication
  kind : LaterNoticeKind
  version : NoticeVersion := .current
  medium : ConsumerLoanPrecontractInformation.Medium
  mediumNamedInThisLoanContract : Evidence := .unknown
  noticeLegallyRequiredAfterClosingForThisLoan : Evidence := .unknown
  contractAlreadyConcludedAtSameMark : Evidence := .unknown
  deriving Repr

def LaterNotice.general (n : LaterNotice) (f : Facts) : Guard :=
  match n.version with
  | .oldIndefinite previous => fact durableSource "Altverhältnis ist ein unbefristetes Allgemein-Verbraucherdarlehen"
      previous.wasIndefiniteGeneralCreditUnderApplicableRules
  | _ => f.general

def LaterNotice.scope (n : LaterNotice) (f : Facts) : Guard :=
  let src := durableSource
  let applicable := match n.version with
    | .current => f.withinScope (.form .durableMedium)
    | .oldIndefinite earlier => .all [(ConsumerLoanScope.previousScopeRule f earlier.prior).guard,
        n.general f,
        .check "Rechtlich bezeichnete Erklärung gehört zum engeren Altvertragskatalog nach Art. 229 § 71 Abs. 2"
          n.kind.legacyIncluded,
        fact src "Der konkrete Informationsvorgang unterfällt der ausdrücklich geregelten Übergangsausnahme"
          earlier.namedIssueFallsUnderTransitionalException,
        match n.communication.received.when? with
        | some t => .check "Geprüfte Erklärung betrifft die Zeit ab 20. November 2026"
            (ConsumerLoanScope.reformCutoff.noLaterThan t)
        | none => fact src "Abgabe oder Zugang der konkret bezeichneten Altvertragserklärung" .unknown]
    | .unknown => fact src "Anwendbare Fassung für die bezeichnete nachvertragliche Erklärung" .unknown
    | .disputed => fact src "Anwendbare Fassung für die bezeichnete nachvertragliche Erklärung" .disputed
  .all [applicable, f.context.formed,
    n.communication.guard f.context .lenderToBorrower src,
    ordered (observedConclusion f.context) n.communication.received src "Erklärung ist nach dem Abschluss zugeordnet" true
      n.contractAlreadyConcludedAtSameMark,
    fact src "Konkrete Erklärung ist nach Vertragsschluss gegenüber dem Darlehensnehmer abzugeben"
      n.noticeLegallyRequiredAfterClosingForThisLoan]

def LaterNotice.restricted (n : LaterNotice) (f : Facts) : Guard := .all [n.general f, n.kind.special]

def LaterNotice.mediumRequirement (n : LaterNotice) (f : Facts) : Guard :=
  match n.medium with
  | .paper => n.medium.durable durableSource
  | _ => .all [n.medium.durable durableSource, .any [.deny (n.restricted f),
      fact selectedMediumSource "Benutzter anderer dauerhafter Datenträger ist in diesem Darlehensvertrag benannt"
        n.mediumNamedInThisLoanContract]]

def postContractMediumRule (f : Facts) (n : LaterNotice) : Branch String :=
  branch "durable-medium-required-after-closing" [durableSource] f
    "Die nach Abschluss abzugebende konkrete Erklärung des Darlehensgebers muss auf einem dauerhaften Datenträger erfolgen."
    (n.scope f) (n.communication.received.when?.bind Moment.tick?)

def restrictedPostContractMediumRule (f : Facts) (n : LaterNotice) : Branch String :=
  branch "named-medium-for-specific-general-loan-notices" [selectedMediumSource] f
    "Für die konkret zugeordnete nachvertragliche Erklärung beim Allgemein-Verbraucherdarlehen ist Papier oder ein im Darlehensvertrag benannter anderer dauerhafter Datenträger erforderlich."
    (.all [n.scope f, n.restricted f]) (n.communication.received.when?.bind Moment.tick?)

def postContractMediumSatisfiedRule (f : Facts) (n : LaterNotice) : Branch String :=
  branch "actual-medium-satisfies-the-required-standard" [durableSource, selectedMediumSource] f
    "Der tatsächlich verwendete Datenträger genügt dem konkret anwendbaren Standard dieser nachvertraglichen Erklärung."
    (.all [n.scope f, n.mediumRequirement f]) (n.communication.received.when?.bind Moment.tick?)

inductive ValidityBasis where
  | effectiveConclusion (observed : Observation) (lawfullyEffective : Evidence)
  | validUnder494Two (observed : Observation) (becomesValidForSpecificDraw : Evidence)
  | unknown | disputed
  deriving Repr

def ValidityBasis.when? : ValidityBasis → Option Moment
  | .effectiveConclusion d _ | .validUnder494Two d _ => d.when?
  | _ => none

structure InitialLoanValidity where
  reference : LoanRef
  documentId : String
  basis : ValidityBasis
  deriving Repr

def InitialLoanValidity.guard (v : InitialLoanValidity) (f : Facts) (content : ContentChecklist) : Guard :=
  let src := curingSource
  f.context.sameLoan v.reference src "Wirksamkeitsgrundlage" (.all [f.context.formed,
    .check "Wirksamkeitsgrundlage gehört genau zur Ausgangsurkunde mit der fehlenden Angabe" (v.documentId == content.document),
    match v.basis with
    | .effectiveConclusion t effective => .all [t.seen f.context.asOf "Wirksamer Vertragsschluss" [src],
        ordered (observedConclusion f.context) t src "Vertragsgültigkeit folgt frühestens aus dem Abschluss",
        ordered t (observedConclusion f.context) src "Darlehen war bereits bei Vertragsschluss gültig",
        fact src "Der Darlehensvertrag ist nach gesonderter Rechtsprüfung von Anfang an wirksam" effective]
    | .validUnder494Two t healed => .all [t.seen f.context.asOf "Gültigwerden nach § 494 Abs. 2 Satz 1" [src],
        ordered (observedConclusion f.context) t src "Gültigwerden erfolgt beim oder nach dem Vertragsabschluss",
        fact src "Rechtlich wirksames Gültigwerden im konkreten Umfang des Empfangs oder der Inanspruchnahme nach § 494 Abs. 2 Satz 1"
          healed]
    | .unknown => fact src "Wirksamer Abschluss oder tatsächliches Gültigwerden nach § 494 Absatz 2 Satz 1" .unknown
    | .disputed => fact src "Wirksamer Abschluss oder Gültigwerden dieses Vertrags" .disputed])

inductive SupplementInstrument where
  | revisedContractCopy (includesChangesAndAllRequiredEntries : Evidence)
  | addendum (validlyIncludesAllOmittedEntries : Evidence)
  | other | unknown | disputed
  deriving Repr

inductive EarlierDocumentKind where
  | contractInstrumentForBorrower | borrowerWrittenApplication | copyOfContract | copyOfBorrowerApplication
  deriving Repr

structure EarlierContractDocument where
  delivered : LoanCommunication
  kind : EarlierDocumentKind
  isGenuinelyThisContractInstrument : Evidence := .unknown
  deriving Repr

structure Supplement where
  missingFrom : ContentChecklist
  validity : InitialLoanValidity
  communication : LoanCommunication
  medium : ConsumerLoanPrecontractInformation.Medium
  instrument : SupplementInstrument
  missingEntriesCausedChangesUnder494 : Evidence := .unknown
  disclosedAllMissingEntries : Evidence := .unknown
  earlierDocument : Assessment EarlierContractDocument := .unknown
  followsValidityAtSameMark : Evidence := .unknown
  deriving Repr

def Supplement.base (s : Supplement) (f : Facts) : Guard :=
  let src := curingSource
  .all [f.withinScope (.form .curing), s.missingFrom.omitsRequired f,
    s.validity.guard f s.missingFrom, s.communication.guard f.context .lenderToBorrower src,
    (match s.validity.basis.when? with
      | some t => ordered (.occurred t) s.communication.received src
          "Nachgeholte Angaben wurden nach gesondert belegter Vertragsgültigkeit empfangen" true s.followsValidityAtSameMark
      | none => fact src "Nachholung nach dem rechtlich festgestellten Gültigwerden" .unknown),
    s.medium.durable src,
    fact src "Die konkret nachgeholten Angaben vervollständigen die gesetzlich relevanten fehlenden Vertragsangaben" s.disclosedAllMissingEntries]

def Supplement.changes (s : Supplement) : Guard :=
  fact revisedCopySource "Genau das Fehlen dieser Pflichtangaben hat Vertragsänderungen nach § 494 Absatz 2 Satz 2 bis Absatz 6 ausgelöst"
    s.missingEntriesCausedChangesUnder494

def Supplement.revised (s : Supplement) : Guard :=
  fact revisedCopySource "Tatsächlich erhaltene Abschrift entspricht § 494 Absatz 7 einschließlich der eingetretenen Änderungen"
    (match s.instrument with
      | .revisedContractCopy e => e | .addendum _ | .other => .no | .unknown => .unknown | .disputed => .disputed)

def Supplement.allowedInformationInstrument (s : Supplement) : Guard :=
  fact curingSource "Das konkret benutzte Dokument enthält die rechtlich einschlägigen nachgeholten Angaben"
    (match s.instrument with
      | .revisedContractCopy e | .addendum e => e | .other => .no | .unknown => .unknown | .disputed => .disputed)

def Supplement.priorInstrument (s : Supplement) (f : Facts) : Guard :=
  let src := priorDocumentsSource
  s.earlierDocument.guard src "Mindestens eine Unterlage nach § 356b Absatz 1" fun d => .all [
    d.delivered.guard f.context .lenderToBorrower src,
    fact src "Diese bezeichnete Unterlage gehört gemäß § 356b Absatz 1 zu genau dem Darlehensvorhaben"
      d.isGenuinelyThisContractInstrument,
    ordered d.delivered.received s.communication.received src "Die bezeichnete Unterlage wurde spätestens mit der Nachholung empfangen"]

def revisedCopyCuringRule (f : Facts) (s : Supplement) : Branch String :=
  branch "required-revised-copy-after-changed-terms" [revisedCopySource] f
    "Die Angaben können im Fall der ausgelösten Vertragsänderungen nur durch die erhaltene Abschrift nach § 494 Absatz 7 nachgeholt werden. Die zugehörige Abschrift ist hier belegt."
    (.all [s.base f, s.changes, s.revised]) (s.communication.received.when?.bind Moment.tick?)

def priorDocumentCuringRule (f : Facts) (s : Supplement) : Branch String :=
  branch "ordinary-correction-with-timely-prior-document" [priorDocumentsSource] f
    "Ohne durch die fehlenden Angaben ausgelöste Vertragsänderungen ist die Nachholung mit einer bis zu ihrem Zeitpunkt erhaltenen Unterlage nach § 356b Absatz 1 belegt."
    (.all [s.base f, .deny s.changes, s.allowedInformationInstrument, s.priorInstrument f])
    (s.communication.received.when?.bind Moment.tick?)

def possibleLateSupplyRule (f : Facts) (s : Supplement) : Branch String :=
  branch "late-statutory-information-validly-supplied" [curingSource] f
    "Die fehlenden Vertragsangaben sind nach wirksamem Abschluss oder Gültigwerden auf dauerhaftem Datenträger nachgeholt und der für diesen Fall einschlägige Dokumentenweg ist belegt."
    (.any [(revisedCopyCuringRule f s).guard, (priorDocumentCuringRule f s).guard])
    (s.communication.received.when?.bind Moment.tick?)

structure MonthNotice where
  delivered : LoanCommunication
  concernsCorrectionId : String
  medium : ConsumerLoanPrecontractInformation.Medium
  accompanyingThisCorrection : Evidence := .unknown
  mentionsOneMonthFromTheActualReceipt : Evidence := .unknown
  deriving Repr

def monthNoticeDutyRule (f : Facts) (s : Supplement) : Branch String :=
  branch "must-explain-one-month-from-receipt" [oneMonthNoticeSource] f
    "Bei der Nachholung ist gleichzeitig auf dauerhaftem Datenträger darauf hinzuweisen, dass die Widerrufsfrist von einem Monat mit Erhalt der nachgeholten Angaben beginnt."
    (s.base f) (s.communication.received.when?.bind Moment.tick?)

def monthNoticeProvidedRule (f : Facts) (s : Supplement) (n : MonthNotice) : Branch String :=
  let src := oneMonthNoticeSource
  branch "matching-one-month-notice-with-correction" [src] f
    "Der dauerhaft übermittelte Hinweis nennt für genau diese Nachholung einen Monat ab Empfang der nachgeholten Angaben."
    (.all [(monthNoticeDutyRule f s).guard, n.delivered.guard f.context .lenderToBorrower src,
      .check "Hinweis ist der tatsächlich nachgeholten Unterlage zugeordnet" (n.concernsCorrectionId == s.communication.id),
      n.medium.durable src,
      ordered n.delivered.received s.communication.received src "Hinweis wird mit und spätestens zur Nachholung empfangen",
      ordered s.communication.received n.delivered.received src "Hinweis gehört zum selben Empfang wie die Nachholung",
      fact src "Hinweis ist mit dieser Nachholung übermittelt" n.accompanyingThisCorrection,
      fact src "Hinweis bezeichnet den Monatslauf vom Erhalt der konkreten nachgeholten Angaben an"
        n.mentionsOneMonthFromTheActualReceipt]) (n.delivered.received.when?.bind Moment.tick?)

inductive IndexKind where
  | index | referenceRate | other | unknown | disputed
  deriving Repr

structure VariableRateAgreement where
  reference : LoanRef
  agreement : String
  agreed : Observation
  relatedSource : String
  kind : IndexKind
  bindingLinkToVariableBorrowingRate : Evidence := .unknown
  objective : Evidence := .unknown
  unequivocallyDetermined : Evidence := .unknown
  availableToLender : Evidence := .unknown
  availableToBorrower : Evidence := .unknown
  verifiableByLender : Evidence := .unknown
  verifiableByBorrower : Evidence := .unknown
  deriving Repr

def VariableRateAgreement.scope (i : VariableRateAgreement) (f : Facts) : Guard :=
  let src := indexSource
  f.context.sameLoan i.reference src "Dynamische Sollzinsvereinbarung" (.all [
    f.withinScope (.form .index),
    .check "Sollzinsvereinbarung und Bezugsgröße sind bestimmt" (!i.agreement.isEmpty && !i.relatedSource.isEmpty),
    i.agreed.seen f.context.asOf "Konkrete variable Sollzinsvereinbarung" [src],
    fact src "Der veränderliche Sollzinssatz richtet sich nach der genau bezeichneten Bezugsgröße" i.bindingLinkToVariableBorrowingRate,
    fact src "Bezugsgröße ist ein Index oder Referenzzinssatz" (match i.kind with
      | .index | .referenceRate => .yes | .other => .no | .unknown => .unknown | .disputed => .disputed)])

def VariableRateAgreement.requirements (i : VariableRateAgreement) : Guard :=
  let src := indexSource
  .all [fact src "Bezugsgröße ist objektiv" i.objective,
    fact src "Bezugsgröße ist eindeutig bestimmt" i.unequivocallyDetermined,
    fact src "Bezugsgröße ist für den Darlehensgeber verfügbar" i.availableToLender,
    fact src "Bezugsgröße ist für den Darlehensnehmer verfügbar" i.availableToBorrower,
    fact src "Bezugsgröße ist für den Darlehensgeber überprüfbar" i.verifiableByLender,
    fact src "Bezugsgröße ist für den Darlehensnehmer überprüfbar" i.verifiableByBorrower]

def indexConditionsSatisfiedRule (f : Facts) (i : VariableRateAgreement) : Branch String :=
  branch "concrete-index-meets-conditions" [indexSource] f
    "Die konkret bezeichnete variable Sollzinsvereinbarung erfüllt die Voraussetzungen des § 492 Abs. 7 an Index oder Referenzzins."
    (.all [i.scope f, i.requirements]) (i.agreed.when?.bind Moment.tick?)

def variableIndexAgreementIneffectiveRule (f : Facts) (i : VariableRateAgreement) : Branch String :=
  branch "concrete-variable-index-agreement-is-ineffective" [indexSource] f
    "Die konkrete Sollzinsvereinbarung ist nach § 492 Abs. 7 wegen eines belegten Mangels der Bezugsgröße unwirksam."
    (.all [i.scope f, .deny i.requirements]) (i.agreed.when?.bind Moment.tick?)

structure GrantAuthority where
  message : LoanCommunication
  forGrant : String
  specificallyRequestedThisGrant : Evidence := .unknown
  explicitlyAgreedToProvisionOfFunds : Evidence := .unknown
  priorAtSameMark : Evidence := .unknown
  deriving Repr

structure MoneyGrant where
  reference : LoanRef
  id : String
  provider : String
  recipient : String
  supplied : Observation
  legallyFundsToArrangeThisGeneralLoan : Evidence := .unknown
  request : PerformanceBreach.Record GrantAuthority := {}
  consent : PerformanceBreach.Record GrantAuthority := {}
  deriving Repr

def MoneyGrant.modernEvent (g : MoneyGrant) : Guard :=
  let src := noUnsolicitedSource
  match g.supplied with
  | .occurred t => .check "Tatsächliche Geldbereitstellung fällt in die Neuregelung ab 20. November 2026"
      (ConsumerLoanScope.reformCutoff.noLaterThan t)
  | .absent => fact src "Tatsächlicher Auszahlungszeitpunkt ab dem gesetzlichen Inkrafttreten" .no
  | .unknown => fact src "Tatsächlicher Auszahlungszeitpunkt und sein Verhältnis zum 20. November 2026" .unknown
  | .disputed => fact src "Tatsächlicher Auszahlungszeitpunkt und sein Verhältnis zum 20. November 2026" .disputed

def MoneyGrant.scope (g : MoneyGrant) (f : Facts) : Guard :=
  let src := noUnsolicitedSource
  f.context.sameLoan g.reference src "Geldbereitstellung" (.all [
    f.withinScope (.form .unsolicited), f.general,
    .check "Geldbereitstellung, Unternehmer und tatsächlich empfangender Verbraucher sind bezeichnet"
      (!g.id.isEmpty && g.provider == f.context.reference.lender && g.recipient == f.context.reference.borrower),
    g.supplied.seen f.context.asOf "Tatsächliche Bereitstellung der konkret bezeichneten Geldmittel" [src],
    g.modernEvent,
    fact src "Mittel werden gerade zur Vereinbarung eines Allgemein-Verbraucherdarlehens bereitgestellt"
      g.legallyFundsToArrangeThisGeneralLoan])

def GrantAuthority.before (a : GrantAuthority) (g : MoneyGrant) (f : Facts) (request : Bool) : Guard :=
  let src := noUnsolicitedSource
  .all [a.message.guard f.context .borrowerToLender src,
    .check "Anforderung oder Einwilligung betrifft genau diese Mittelbereitstellung" (a.forGrant == g.id),
    ordered a.message.received g.supplied src "Verbrauchererklärung liegt vor der tatsächlichen Mittelbereitstellung" true a.priorAtSameMark,
    if request then fact src "Verbraucher hat diese konkrete Gewährung angefordert" a.specificallyRequestedThisGrant
    else fact src "Verbraucher hat der konkret bezeichneten Erbringung ausdrücklich zugestimmt"
      a.explicitlyAgreedToProvisionOfFunds]

def MoneyGrant.authorized (g : MoneyGrant) (f : Facts) : Guard :=
  .all [g.request.guard "Vorherige Anforderung gerade dieser Geldgewährung" [noUnsolicitedSource] (·.before g f true),
    g.consent.guard "Vorherige ausdrückliche Zustimmung gerade zu dieser Erbringung" [noUnsolicitedSource] (·.before g f false)]

def MoneyGrant.unsolicited (g : MoneyGrant) (f : Facts) : Guard :=
  .all [g.scope f, .deny (g.authorized f)]

def unauthorizedGrantProhibitedRule (f : Facts) (g : MoneyGrant) : Branch String :=
  branch "money-must-not-be-provided-without-request-and-consent" [noUnsolicitedSource] f
    "Die konkrete Geldbereitstellung zur Vereinbarung eines Allgemein-Verbraucherdarlehens ist ohne die erforderliche vorherige Anforderung und ausdrückliche Zustimmung unzulässig."
    (g.unsolicited f) (g.supplied.when?.bind Moment.tick?)

structure Recognition where
  recognizedThisReason : Evidence := .unknown
  wouldRecognizeWithDueCare : Evidence := .unknown
  deriving Repr

def Recognition.guard (r : Recognition) (src : String) : Guard := .any [
  fact src "Empfänger hat gerade den maßgeblichen Irrtum oder die Fehlleitung erkannt" r.recognizedThisReason,
  fact src "Empfänger hätte diese Tatsache bei im Verkehr erforderlicher Sorgfalt erkennen können"
    r.wouldRecognizeWithDueCare]

structure UnsolicitedExceptions where
  reference : LoanRef
  grant : String
  intendedForSomeoneElse : Evidence := .unknown
  beliefInRequestAndExpressConsentWasMistaken : Evidence := .unknown
  noticedWrongRecipient : Recognition := {}
  noticedMistake : Recognition := {}
  deriving Repr

def UnsolicitedExceptions.scope (e : UnsolicitedExceptions) (g : MoneyGrant) (f : Facts) (src : String) : Guard :=
  f.context.sameLoan e.reference src "Ausnahmebelege zu unangeforderter Leistung" (
    if e.grant != g.id then fact src "Ausnahmetatbestand für die konkret bezeichnete Geldbereitstellung" .unknown else .top)

def UnsolicitedExceptions.misdirection (e : UnsolicitedExceptions) (g : MoneyGrant) (f : Facts) : Guard :=
  let src := misdirectedSource
  .all [e.scope g f src, fact src "Geldleistung war für einen anderen Empfänger bestimmt" e.intendedForSomeoneElse,
    e.noticedWrongRecipient.guard src]

def UnsolicitedExceptions.mistake (e : UnsolicitedExceptions) (g : MoneyGrant) (f : Facts) : Guard :=
  let src := mistakeSource
  .all [e.scope g f src,
    fact src "Geldleistung erfolgte in der irrigen Vorstellung vorheriger Anforderung und ausdrücklicher Zustimmung"
      e.beliefInRequestAndExpressConsentWasMistaken,
    e.noticedMistake.guard src]

def unauthorizedGrantNoClaimRule (f : Facts) (g : MoneyGrant) : Branch String :=
  branch "unrequested-provision-does-not-create-a-claim" [noClaimSource] f
    "Die konkrete unaufgeforderte Bereitstellung begründet als solche keinen Anspruch gegen den Verbraucher als Leistungsempfänger."
    (g.unsolicited f) (g.supplied.when?.bind Moment.tick?)

def unauthorizedGrantStatutoryClaimOnlyRule (f : Facts) (g : MoneyGrant) (e : UnsolicitedExceptions)
    (mistaken : Bool) : Branch String :=
  let src := if mistaken then mistakeSource else misdirectedSource
  branch (if mistaken then "recognizable-request-and-consent-mistake" else "recognizable-misdirected-funds") [src] f
    "Die unerbetene Geldbereitstellung schließt einen eigenständig begründeten gesetzlichen Anspruch im konkret bezeichneten Ausnahmefall nicht aus."
    (.all [g.unsolicited f, if mistaken then e.mistake g f else e.misdirection g f])
    (g.supplied.when?.bind Moment.tick?)

def statutoryClaimsExcludedRule (f : Facts) (g : MoneyGrant) (e : UnsolicitedExceptions) : Branch String :=
  branch "statutory-claims-excluded-by-unauthorized-grant" [noClaimSource] f
    "Der Anspruchsausschluss nach § 492 Abs. 8 erfasst mangels der beiden gesetzlichen Ausnahmen auch Ansprüche für die konkret unaufgeforderte Leistung."
    (.all [g.unsolicited f, .deny (.any [e.misdirection g f, e.mistake g f])]) (g.supplied.when?.bind Moment.tick?)

/-- Die Zahlen entsprechen Millionsteln eines Prozentpunkts. Übereinstimmung
    mit § 16 PAngV und der Vergleichsgruppe sind zugeordnete Eingaben. -/
structure EffectiveAnnualComparison where
  reference : LoanRef
  interestAgreement : String
  agreementTime : Observation
  contracted : Int
  market : Int
  calculatedForThisAgreementUnderPAngV : Evidence := .unknown
  marketRateAtSameAgreementForComparableLoans : Evidence := .unknown
  deriving Repr

def EffectiveAnnualComparison.guard (r : EffectiveAnnualComparison) (f : Facts) : Guard :=
  let src := disproportionateSource
  f.context.sameLoan r.reference src "Vertraglicher und marktüblicher Effektivzins" (.all [
    .check "Konkrete Zinsvereinbarung ist bezeichnet" (!r.interestAgreement.isEmpty),
    r.agreementTime.seen f.context.asOf "Konkrete Zinsvereinbarung" [src],
    fact src "Beide effektiven Sätze sind für genau diese rechtlich maßgebliche Zinsvereinbarung nach § 16 PAngV bestimmt"
      (if r.calculatedForThisAgreementUnderPAngV == .no then .unknown else r.calculatedForThisAgreementUnderPAngV),
    fact src "Vergleichszins betrifft vergleichbare Darlehen just im Zeitpunkt derselben Zinsvereinbarung"
      (if r.marketRateAtSameAgreementForComparableLoans == .no then .unknown else r.marketRateAtSameAgreementForComparableLoans)])

def EffectiveAnnualComparison.threshold (r : EffectiveAnnualComparison) (absolute : Bool) : Guard :=
  let src := ordinaryThresholdSource
  if absolute then
    .check s!"Vertragszins {r.contracted} liegt mindestens zwölf Prozentpunkte über dem Vergleichszins {r.market}"
      (r.market + 12000000 ≤ r.contracted)
  else if r.market > 0 then
    .check s!"Vertragszins {r.contracted} liegt mindestens 100 Prozent über dem positiven Vergleichszins {r.market}"
      (2 * r.market ≤ r.contracted)
  else fact src "Relativer Vergleich bei einem nichtpositiven Marktzins erfordert eigenständige Beurteilung" .unknown

def aprScope (f : Facts) : Guard := .all [f.withinScope (.form .apr), f.context.formed, f.general]

def ordinaryAprThresholdRule (f : Facts) (r : EffectiveAnnualComparison) (absolute : Bool) : Branch String :=
  let src := ordinaryThresholdSource
  let outcome := if absolute then "Die absolute gesetzliche Regelgrenze von zwölf Prozentpunkten ist erreicht."
    else "Die relative gesetzliche Regelgrenze von 100 Prozent über dem positiven Marktzins ist erreicht."
  let checked := r.guard f
  branch (if absolute then "ordinary-absolute-apr-threshold" else "ordinary-relative-apr-threshold") [src] f outcome
    (.all [aprScope f, if checked.established then .all [checked, r.threshold absolute] else checked])
    (r.agreementTime.when?.bind Moment.tick?)

inductive AprAssessment where
  | ordinaryCase (noAtypicalCircumstances : Evidence)
  | individual (conspicuousDisparity : Evidence)
  | unknown | disputed
  deriving Repr

def AprAssessment.guard (a : AprAssessment) (r : EffectiveAnnualComparison) (f : Facts) : Guard :=
  let src := disproportionateSource
  .all [r.guard f, match a with
    | .individual e => fact src "Auffälliges Missverhältnis ist für den konkret erhöhten Vertragseffektivzins rechtlich beurteilt"
        (if e == .yes && r.contracted ≤ r.market then .disputed else e)
    | .ordinaryCase e =>
      let threshold := Guard.any [r.threshold true, r.threshold false]
      if threshold.established then
        fact src "Der belegte Schwellenbefund trägt das auffällige Missverhältnis im konkreten Regelfall"
          (if e == .no then .unknown else e)
      else fact src "Auffälliges Missverhältnis bedarf hier einer gesonderten Einzelfallbewertung" .unknown
    | .unknown => fact src "Auffälliges Missverhältnis zwischen Vertrags- und Markteffektivzins" .unknown
    | .disputed => fact src "Auffälliges Missverhältnis ist im konkreten Darlehen widersprüchlich beurteilt" .disputed]

def disproportionateAprVoidsLoanRule (f : Facts) (r : EffectiveAnnualComparison) (a : AprAssessment) : Branch String :=
  branch "conspicuous-apr-disparity-voids-identified-loan" [disproportionateSource] f
    "Das konkret bezeichnete Allgemein-Verbraucherdarlehen ist wegen auffälligen Missverhältnisses der effektiven Jahreszinswerte nach § 492 Abs. 9 Satz 1 nichtig."
    (.all [aprScope f, a.guard r f]) f.context.timeMark

structure SecurityForLoan where
  reference : LoanRef
  legalAct : String
  concluded : Observation
  actuallyConcludedToSecureThisLoan : Evidence := .unknown
  deriving Repr

def securityForVoidLoanRule (f : Facts) (r : EffectiveAnnualComparison) (a : AprAssessment)
    (s : SecurityForLoan) : Branch String :=
  let src := linkedSecuritySource
  let result := branch "concrete-security-for-void-loan-is-void" [src] f
    "Auch das konkret für dieses nichtige Darlehen abgeschlossene Sicherungsgeschäft ist nach § 492 Abs. 9 Satz 3 nichtig."
    (.all [(disproportionateAprVoidsLoanRule f r a).guard,
      f.context.sameLoan s.reference src "Sicherungsgeschäft" (.all [
        .check "Sicherungsgeschäft ist als eigener Gegenstand bezeichnet"
          (!s.legalAct.isEmpty && s.legalAct != f.context.reference.loan),
        s.concluded.seen f.context.asOf "Abschluss des bezeichneten Sicherungsgeschäfts" [src],
        fact src "Das Sicherungsgeschäft ist zur Besicherung gerade dieses Darlehens abgeschlossen"
          s.actuallyConcludedToSecureThisLoan])]) (s.concluded.when?.bind Moment.tick?)
  { result with subject := s!"Sicherungsgeschäft {s.legalAct} zum Darlehen {f.context.reference.loan}" }

private def dated (year : Std.Time.Year.Offset) (month : Std.Time.Month.Ordinal)
    (day : Std.Time.Day.Ordinal) : Moment := ⟨Std.Time.PlainDate.ofYearMonthDayClip year month day, 0⟩

private def day := dated 2026 12
private def ref : LoanRef := ⟨"Vertrag D492", "Darlehensgeberin G", "Darlehensnehmer N"⟩
private def ctx : ConsumerLoanScope.Context := ⟨ref, day 6, day 21, .concluded, .given .yes, .given .yes, .yes, .yes, .yes⟩
private def ordinary : Facts := ⟨ctx, .yes, .absent .yes, .absent .yes, .absent .yes, .absent .yes, .absent .yes,
  .absent .yes, ⟨none, .yes⟩, .absent .yes⟩
private def mortgage : Facts := { ordinary with
  security := .recorded ⟨ref, "Grundpfandrecht auf demselben Flurstück", .groundLien, .yes⟩ }
private def proposed : Facts := { ordinary with context := { ctx with stage := .proposed, atTime := day 1 } }
private def rescheduled : Facts := { ordinary with
  repaymentAdjustments := .recorded ⟨ref, { ref with loan := "Ursprungsvertrag U492" },
    .occurred (dated 2024 7 11), .occurred (dated 2026 11 2), ["Zugeordneter neuer Zahlungsplan"], .replace, .yes, .yes, .yes, .yes⟩ }
private def old : Facts := { ordinary with context := { ctx with atTime := dated 2026 11 19 } }
private def send (id : String) (time : Moment) (lender : Bool := true) : LoanCommunication :=
  ⟨ref, id, if lender then ref.lender else ref.borrower, if lender then ref.borrower else ref.lender,
    .occurred time, .yes⟩
private def standard : StricterForm := .noneRequired .yes
private def notarial : StricterForm := .required .notarial "Vollständig bezeugte besondere notarielle Formvorschrift" .yes
private def textDeclaration : Form.DeclarationFacts := {
  readable := .yes
  declarantNamed := .yes
  declarationOnMedium := .yes
  personallyAddressed := .yes
  sufficientlyAccessibleRetention := .yes
  unchangedReproduction := .yes
  actualDocument := .no
  actualElectronicDocument := .yes
  ownQualifiedSignature := .no
  handwrittenNameSignature := .no
  certifiedPaperMark := .no
  certifiedQualifiedSignature := .no
  certifiedHandwrittenElectronicMark := .no }
private def writtenDeclaration : Form.DeclarationFacts := { textDeclaration with
  actualDocument := .yes
  handwrittenNameSignature := .yes }
private def formPair : ContractDeclarations := ⟨⟨send "Vertragliches Angebot" (day 3), textDeclaration, .no, .yes⟩,
  ⟨send "Zuordnung der Annahme" (day 6) false, textDeclaration, .no, .yes⟩, .yes, .yes, .no,
  { judicialSettlement := .no, jointNotarialRecording := .no, recordedOffer := .no,
    recordedAcceptance := .no, electronicReplacementExcluded := .yes }, .yes⟩
private def writtenPair : ContractDeclarations := { formPair with
  lender := { formPair.lender with formal := writtenDeclaration }
  borrower := { formPair.borrower with formal := writtenDeclaration }
  deliveredAsSeparateWrittenOfferAndAcceptance := .yes }
private def generatedPair : ContractDeclarations := { writtenPair with
  lender := { writtenPair.lender with
    generatedByAutomatedInstallation := .yes
    formal := { writtenDeclaration with handwrittenNameSignature := .no } } }
private def prefilled : CheckboxDeclaration := ⟨ref, ref.borrower, "Bezeichnete Checkbox-Erklärung", .occurred (day 6),
  .principal, .preselected .yes, .absent, .no, .no, .unknown⟩
private def activeBox : CheckboxDeclaration := { prefilled with
  selection := .active .yes
  informedAt := .occurred (day 4)
  informedOfContent := .yes
  informedOfEssentialMeaning := .yes }
private def together : CheckboxTarget := .associatedService "Gesonderter Servicevertrag Z" "Kontodienstleistung" .yes
private def items : List ContentItem :=
  ([.sixFirst 0, .sixFirst 1, .sixFirst 3, .sixFirst 5,
    .sixFirst 6, .sixFirst 7, .sixFirst 16] : List ContentKey).map fun key => ⟨key, .yes, .yes⟩
private def checklist : ContentChecklist := ⟨ref, "Ausgangsurkunde A", items ++ [⟨.sixFirst 4, .yes, .yes⟩], .yes, .yes⟩
private def missing : ContentChecklist := { checklist with items := items ++ [⟨.sixFirst 4, .yes, .no⟩] }
private def noOldScheduleInfo : ContentChecklist := { checklist with items := items ++ [⟨.sixFirst 10, .yes, .no⟩] }
private def repaymentBasis : RepaymentScheduleBasis :=
  ⟨ref, some (dated 2028 12 6), .yes, .yes, .assessed ref ctx.asOf .yes⟩
private def endedLoanRepaymentBasis : RepaymentScheduleBasis :=
  { repaymentBasis with continuing := .ended ref (.occurred (day 20)) .yes }
private def ordinaryPower : BorrowerPower := ⟨ref, "Vollmacht V492", ref.borrower, "Person P", .occurred (day 4),
  .ordinary, .yes, .yes, textDeclaration, { checklist with document := "Vollmacht V492" }⟩
private def durableMedium : ConsumerLoanPrecontractInformation.Medium := .other "Speicherbare Nachricht" textDeclaration
private def later : LaterNotice := ⟨send "Vorgeschriebene Zinsänderung" (day 15), .rateAdjustment493Three, .current,
  durableMedium, .no, .yes, .unknown⟩
private def legacyNotice : LaterNotice := { later with version := .oldIndefinite ⟨⟨ref, .yes⟩, .yes, .yes⟩ }
private def validity : InitialLoanValidity := ⟨ref, missing.document, .validUnder494Two (.occurred (day 8)) .yes⟩
private def earlierDoc : EarlierContractDocument := ⟨send "Antragsabschrift" (day 9), .copyOfBorrowerApplication, .yes⟩
private def revised : Supplement := ⟨missing, validity, send "Berichtigte Abschrift des Darlehens" (day 12),
  durableMedium, .revisedContractCopy .yes, .yes, .yes, .absent .yes, .unknown⟩
private def supplemented : Supplement := { revised with
  communication := send "Nachgereichte Pflichtangaben" (day 12)
  instrument := .addendum .yes
  missingEntriesCausedChangesUnder494 := .no
  earlierDocument := .recorded earlierDoc }
private def monthNotice : MonthNotice := ⟨send "Hinweis auf den Monat ab Nachholung" (day 12), revised.communication.id,
  durableMedium, .yes, .yes⟩
private def indexed : VariableRateAgreement := ⟨ref, "Variable Vereinbarung Z", .occurred (day 6), "Bezeichneter Index I", .index,
  .yes, .yes, .yes, .yes, .yes, .yes, .yes⟩
private def grant : MoneyGrant := ⟨ref, "Darlehensbezogene Mittelbereitstellung A", ref.lender, ref.borrower,
  .occurred (day 4), .yes, ⟨none, .yes⟩, ⟨none, .yes⟩⟩
private def beforeReformGrant : MoneyGrant := { grant with supplied := .occurred (dated 2026 11 19) }
private def onReformGrant : MoneyGrant := { grant with supplied := .occurred (dated 2026 11 20) }
private def priorAuthority : GrantAuthority := ⟨send "Darlehensbezogene Anforderung mit ausdrücklicher Zustimmung" (day 3) false,
  grant.id, .yes, .yes, .unknown⟩
private def authorized : MoneyGrant := { grant with request := ⟨some priorAuthority, .yes⟩, consent := ⟨some priorAuthority, .yes⟩ }
private def confused : UnsolicitedExceptions := ⟨ref, grant.id, .yes, .no, ⟨.no, .yes⟩, ⟨.no, .no⟩⟩
private def excludedExceptions : UnsolicitedExceptions := { confused with intendedForSomeoneElse := .no }
private def dueMistake : UnsolicitedExceptions := { excludedExceptions with
  beliefInRequestAndExpressConsentWasMistaken := .yes
  noticedMistake := ⟨.yes, .unknown⟩ }
private def relative : EffectiveAnnualComparison := ⟨ref, "Zinsabrede D", .occurred (day 6), 10000000, 5000000, .yes, .yes⟩
private def absolute : EffectiveAnnualComparison := { relative with contracted := 29000000, market := 17000000 }
private def relatedSecurity : SecurityForLoan := ⟨ref, "Bürgschaft für Vertrag D492", .occurred (day 7), .yes⟩
private def isOpen (b : Branch String) : Bool := !b.supported && !(b.guard.established false)

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
theorem contractFormUsesTheSpecificNormAndOnlyWaivesTheLendersSignature :
    (contractFormSatisfiedRule ordinary standard formPair).supported = true ∧
    (standardFormDutyRule mortgage standard true).supported = true ∧
    (separateWrittenDeclarationsRule mortgage standard writtenPair).supported = true ∧
    (automatedLenderDeclarationRule mortgage standard generatedPair.lender).supported = true ∧
    (contractFormSatisfiedRule mortgage standard generatedPair).supported = true ∧
    (separateWrittenDeclarationsRule mortgage standard { generatedPair with borrower := { writtenPair.borrower with
      formal := { writtenDeclaration with handwrittenNameSignature := .no } } }).guard.established false = true ∧
    (stricterFormRule mortgage notarial).supported = true ∧
    (automatedLenderDeclarationRule mortgage notarial generatedPair.lender).guard.established false = true ∧
    (contractFormSatisfiedRule mortgage notarial generatedPair).guard.established false = true ∧
    isOpen (contractFormSatisfiedRule mortgage .unknown generatedPair) = true := by decide

set_option maxHeartbeats 5900000 in
set_option maxRecDepth 8192 in
theorem activeChoiceHasDistinctPriorNoticeFromThePreselectedOption :
    (presetCheckboxInsufficientRule ordinary prefilled).supported = true ∧
    (presetCheckboxInsufficientRule ordinary { prefilled with target := together }).supported = true ∧
    (checkboxRequirementsRule ordinary activeBox).supported = true ∧
    (positiveCheckboxDeclarationRule ordinary activeBox).supported = true ∧
    (positiveCheckboxDeclarationRule ordinary { activeBox with target := together }).supported = true ∧
    (positiveCheckboxDeclarationRule ordinary { activeBox with informedAt := .occurred (day 7) }).guard.established false = true ∧
    isOpen (positiveCheckboxDeclarationRule ordinary { activeBox with informedOfEssentialMeaning := .unknown }) = true ∧
    (presetCheckboxInsufficientRule rescheduled prefilled).guard.established false = true := by decide

set_option maxHeartbeats 7000000 in
set_option maxRecDepth 8192 in
theorem actualContentCopyScheduledRepaymentAndPowerDoNotCollapse :
    (contractContentDutyRule ordinary).supported = true ∧
    (contractContentSatisfiedRule ordinary checklist).supported = true ∧
    (contractContentSatisfiedRule ordinary missing).guard.established false = true ∧
    (contractContentSatisfiedRule ordinary noOldScheduleInfo).guard.established false = true ∧
    (contractContentSatisfiedRule rescheduled noOldScheduleInfo).supported = true ∧
    isOpen (contractContentSatisfiedRule ordinary { checklist with items := [] }) = true ∧
    (copyProvidedRule ordinary ⟨send "Passende Vertragsabschrift" (day 7), .yes⟩).supported = true ∧
    (repaymentScheduleClaimRule ordinary repaymentBasis).supported = true ∧
    (repaymentScheduleClaimRule rescheduled repaymentBasis).guard.established false = true ∧
    (powerRequirementsSatisfiedRule ordinary ordinaryPower standard).supported = true ∧
    (powerExceptionRule ordinary { ordinaryPower with kind := .litigation }).supported = true ∧
    (powerExceptionRule ordinary { ordinaryPower with kind := .notarized }).supported = true ∧
    (ordinaryPowerRequirementsRule ordinary { ordinaryPower with kind := .litigation }).guard.established false = true := by decide

set_option maxHeartbeats 4900000 in
set_option maxRecDepth 8192 in
theorem repaymentScheduleNeedsContinuanceOfTheSameLoanAtTheEvaluation :
    (repaymentScheduleClaimRule ordinary repaymentBasis).supported = true ∧
    (repaymentScheduleClaimRule ordinary endedLoanRepaymentBasis).guard.established false = true ∧
    isOpen (repaymentScheduleClaimRule ordinary { repaymentBasis with continuing := .unknown }) = true ∧
    isOpen (repaymentScheduleClaimRule ordinary { repaymentBasis with continuing := .disputed }) = true ∧
    (repaymentScheduleClaimRule ordinary { repaymentBasis with continuing := .disputed }).guard.gaps.any
      (·.evidence == .disputed) = true ∧
    isOpen (repaymentScheduleClaimRule ordinary { repaymentBasis with
      continuing := .assessed { ref with loan := "Fremdes Darlehen" } ctx.asOf .yes }) = true ∧
    isOpen (repaymentScheduleClaimRule ordinary { repaymentBasis with
      continuing := .assessed ref (day 20) .yes }) = true ∧
    isOpen (repaymentScheduleClaimRule ordinary { repaymentBasis with
      continuing := .ended ref (.occurred (day 22)) .yes }) = true := by decide

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
theorem mediaRequirementsDependOnTheMessageAndTheTransitionalLink :
    (postContractMediumRule ordinary later).supported = true ∧
    (restrictedPostContractMediumRule ordinary later).supported = true ∧
    (postContractMediumSatisfiedRule ordinary later).guard.established false = true ∧
    (postContractMediumSatisfiedRule ordinary { later with mediumNamedInThisLoanContract := .yes }).supported = true ∧
    (postContractMediumSatisfiedRule ordinary { later with medium := .paper, kind := .unknown }).supported = true ∧
    (postContractMediumSatisfiedRule mortgage later).supported = true ∧
    (restrictedPostContractMediumRule mortgage later).guard.established false = true ∧
    (postContractMediumSatisfiedRule old { legacyNotice with medium := .paper }).supported = true ∧
    (postContractMediumRule old { legacyNotice with kind := .contractChanges493Seven }).guard.established false = true := by decide

set_option maxHeartbeats 8300000 in
set_option maxRecDepth 8192 in
theorem curingNeedsValidityAndTheCorrectDocumentAndTiming :
    (possibleLateSupplyRule ordinary revised).supported = true ∧
    (revisedCopyCuringRule ordinary revised).supported = true ∧
    (possibleLateSupplyRule ordinary { revised with instrument := .addendum .yes }).guard.established false = true ∧
    (priorDocumentCuringRule ordinary supplemented).supported = true ∧
    (revisedCopyCuringRule ordinary supplemented).guard.established false = true ∧
    (possibleLateSupplyRule ordinary { supplemented with earlierDocument := .recorded { earlierDoc with
      delivered := send "Antragsabschrift erst nach der Nachholung" (day 13) } }).guard.established false = true ∧
    isOpen (possibleLateSupplyRule ordinary { supplemented with earlierDocument := .unknown }) = true ∧
    (possibleLateSupplyRule ordinary { revised with validity := { validity with
      basis := .validUnder494Two (.occurred (day 13)) .yes } }).guard.established false = true ∧
    (monthNoticeProvidedRule ordinary revised monthNotice).supported = true ∧
    (monthNoticeProvidedRule ordinary revised { monthNotice with delivered := send "Hinweis folgte erst später" (day 13) }).guard.established false = true := by decide

set_option maxHeartbeats 6400000 in
set_option maxRecDepth 8192 in
theorem indexMustBeVerifiableByBothPartiesAndClaimsForMoneyRemainSeparate :
    (indexConditionsSatisfiedRule ordinary indexed).supported = true ∧
    (variableIndexAgreementIneffectiveRule ordinary { indexed with verifiableByBorrower := .no }).supported = true ∧
    (variableIndexAgreementIneffectiveRule ordinary { indexed with kind := .other }).guard.established false = true ∧
    isOpen (indexConditionsSatisfiedRule ordinary { indexed with availableToBorrower := .unknown }) = true ∧
    (unauthorizedGrantProhibitedRule proposed grant).supported = true ∧
    (unauthorizedGrantProhibitedRule proposed authorized).guard.established false = true ∧
    (unauthorizedGrantNoClaimRule proposed grant).supported = true ∧
    (unauthorizedGrantStatutoryClaimOnlyRule proposed grant confused false).supported = true ∧
    (unauthorizedGrantStatutoryClaimOnlyRule proposed grant dueMistake true).supported = true ∧
    (statutoryClaimsExcludedRule proposed grant confused).guard.established false = true ∧
    (statutoryClaimsExcludedRule proposed grant excludedExceptions).supported = true ∧
    (unauthorizedGrantProhibitedRule proposed { authorized with consent := ⟨some { priorAuthority with
      forGrant := "Fremde Bereitstellung" }, .yes⟩ }).supported = true ∧
    isOpen (unauthorizedGrantProhibitedRule proposed { authorized with consent := {} }) = true := by decide

set_option maxHeartbeats 4700000 in
set_option maxRecDepth 8192 in
theorem unsolicitedCreditUsesTheGrantDateBesidesTheLoanVersion :
    (unauthorizedGrantProhibitedRule proposed beforeReformGrant).guard.established false = true ∧
    (unauthorizedGrantNoClaimRule proposed beforeReformGrant).guard.established false = true ∧
    (unauthorizedGrantProhibitedRule proposed onReformGrant).eventAt = (dated 2026 11 20).tick? ∧
    (unauthorizedGrantNoClaimRule proposed onReformGrant).supported = true ∧
    (unauthorizedGrantProhibitedRule old grant).guard.established false = true ∧
    isOpen (unauthorizedGrantProhibitedRule proposed { grant with supplied := .unknown }) = true ∧
    isOpen (unauthorizedGrantProhibitedRule proposed { grant with supplied := .disputed }) = true ∧
    (unauthorizedGrantProhibitedRule proposed { grant with supplied := .disputed }).guard.gaps.any
      (·.evidence == .disputed) = true := by decide

set_option maxHeartbeats 5900000 in
set_option maxRecDepth 8192 in
theorem eitherExactAprThresholdSupportsARegularCaseAndSecurityNeedsItsOwnAct :
    (ordinaryAprThresholdRule ordinary relative false).supported = true ∧
    (ordinaryAprThresholdRule ordinary relative true).guard.established false = true ∧
    (ordinaryAprThresholdRule ordinary absolute true).supported = true ∧
    (ordinaryAprThresholdRule ordinary absolute false).guard.established false = true ∧
    (disproportionateAprVoidsLoanRule ordinary absolute (.ordinaryCase .yes)).supported = true ∧
    isOpen (disproportionateAprVoidsLoanRule ordinary relative (.ordinaryCase .unknown)) = true ∧
    (disproportionateAprVoidsLoanRule ordinary relative (.individual .no)).guard.established false = true ∧
    isOpen (disproportionateAprVoidsLoanRule ordinary { relative with contracted := 9999999 } (.ordinaryCase .yes)) = true ∧
    isOpen (ordinaryAprThresholdRule ordinary { relative with marketRateAtSameAgreementForComparableLoans := .no } false) = true ∧
    (securityForVoidLoanRule ordinary absolute (.ordinaryCase .yes) relatedSecurity).supported = true ∧
    (securityForVoidLoanRule ordinary absolute (.ordinaryCase .yes) { relatedSecurity with
      actuallyConcludedToSecureThisLoan := .no }).guard.established false = true ∧
    (disproportionateAprVoidsLoanRule mortgage relative (.ordinaryCase .yes)).guard.established false = true := by decide

private def demo (id description : String) (f : Facts) (findings : List (Branch String))
    (issues : List String := []) : PackageCase :=
  ⟨"VF-" ++ id, description, findings, f.context.evaluationMark, [], issues⟩

def package : Package := {
  id := "consumer-loan-form-and-content"
  title := "Form, Vertragsinhalt und Vertragsschluss bei Verbraucherdarlehen (§ 492 BGB)"
  cases := [
    demo "TEXTFORM-ANTRAG-ANNAHME" "Zwei eindeutig zugeordnete lesbare und benannte Erklärungen für das Allgemein-Verbraucherdarlehen sind auf dauerhaftem Datenträger übermittelt."
      ordinary [standardFormDutyRule ordinary standard false, contractFormSatisfiedRule ordinary standard formPair],
    demo "IMMOBILIENDARLEHEN-GETRENNT-SCHRIFTLICH" "Der getrennt schriftlich erklärte Antrag und die schriftliche Annahme sind diesem Immobiliendarlehen und derselben Vertragsfassung zugeordnet."
      mortgage [standardFormDutyRule mortgage standard true, separateWrittenDeclarationsRule mortgage standard writtenPair],
    demo "AUTOMATISCHE-ERKLAERUNG-DES-DARLEHENSGEBERS" "Nur die schriftlich dokumentierte Anbietererklärung wird von einer automatischen Einrichtung erstellt. Der Darlehensnehmer unterschreibt seine Erklärung."
      mortgage [automatedLenderDeclarationRule mortgage standard generatedPair.lender,
        separateWrittenDeclarationsRule mortgage standard generatedPair,
        contractFormSatisfiedRule mortgage standard generatedPair],
    demo "STRENGERE-FORM-GESETZLICH-BELEGT" "Für dieses Darlehen besteht nach gesonderter Rechtsprüfung eine strengere notarielle Formpflicht. Die Papieranträge stammen aus dem getrennten Schriftverfahren."
      mortgage [stricterFormRule mortgage notarial, standardFormDutyRule mortgage notarial true,
        contractFormSatisfiedRule mortgage notarial writtenPair],
    demo "STRENGERE-VORSCHRIFT-OFFEN" "Ob eine strengere gesetzliche Form gilt, bleibt ungeklärt."
      mortgage [contractFormSatisfiedRule mortgage .unknown writtenPair],
    demo "VORAUSGEWAEHLTES-KAESTCHEN-NICHT-AUSREICHEND" "Das vorbelegte Kästchen ist die einzige ausdrückliche Aktenangabe zur Zustimmung des Darlehensnehmers."
      ordinary [presetCheckboxInsufficientRule ordinary prefilled],
    demo "BEWUSST-ANGEKREUZT-NACH-HINWEIS" "Der Darlehensnehmer markiert selbst und eindeutig. Auf Inhalt und Wesensgehalt wurde er vorher hingewiesen."
      ordinary [checkboxRequirementsRule ordinary activeBox, positiveCheckboxDeclarationRule ordinary activeBox],
    demo "KAESTCHEN-FUER-VERBUNDENEN-ZUSATZVERTRAG" "Das Kästchen betrifft die mit diesem Darlehen angebotene Kontodienstleistung eines klar getrennten Zusatzvertrags."
      ordinary [presetCheckboxInsufficientRule ordinary { prefilled with target := together },
        positiveCheckboxDeclarationRule ordinary { activeBox with target := together }],
    demo "HINWEIS-ZUM-KAESTCHEN-ERST-SPAETER" "Der Hinweis folgt erst nach der belegten Darlehensnehmererklärung."
      ordinary [positiveCheckboxDeclarationRule ordinary { activeBox with informedAt := .occurred (day 7) }],
    demo "ANGABE-ZU-AUSZAHLUNGSBEDINGUNGEN-FEHLT" "Der Vertrag muss die Art.-247-Angaben enthalten. Bei sonst bezeichneten Pflichtangaben fehlt in der vorliegenden Urkunde ausdrücklich die erforderliche Auszahlungsbedingung."
      ordinary [contractContentDutyRule ordinary, contractContentSatisfiedRule ordinary missing],
    demo "PFLICHTANGABEN-BELEGT" "Ein konkret bezeichneter und als vollständig geprüfter Katalog bildet alle einschlägigen Vertragsangaben ab."
      ordinary [contractContentSatisfiedRule ordinary checklist],
    demo "UMSCHULDUNG-NUR-BEZEICHNETE-ERLEICHTERUNGEN" "Der juristisch qualifizierten Umschuldung fehlen Angaben zum Tilgungsplan, die hier vom Gesetz ausgenommen sind."
      rescheduled [contractContentSatisfiedRule rescheduled noOldScheduleInfo,
        repaymentScheduleClaimRule rescheduled repaymentBasis, presetCheckboxInsufficientRule rescheduled prefilled],
    demo "ABSCHRIFT-NACH-ABSCHLUSS" "Eine Abschrift der tatsächlich vereinbarten Darlehensbedingungen erreicht den Darlehensnehmer nach dem Vertragsschluss."
      ordinary [copyDutyRule ordinary, copyProvidedRule ordinary ⟨send "Vertragsabschrift zum Darlehen D492" (day 7), .yes⟩],
    demo "TILGUNGSPLAN-BEI-FESTER-RUECKZAHLUNGSZEIT" "Für die Rückzahlung dieses Darlehens ist ein rechtlich bestätigter Zeitpunkt bestimmt. Das Darlehensverhältnis besteht am Bewertungszeitpunkt fort."
      ordinary [repaymentScheduleClaimRule ordinary repaymentBasis],
    demo "TILGUNGSPLAN-NACH-VERTRAGSENDE" "Das konkrete Darlehensverhältnis endete nachweislich vor dem Bewertungszeitpunkt."
      ordinary [repaymentScheduleClaimRule ordinary endedLoanRepaymentBasis],
    demo "TILGUNGSPLAN-BEI-OFFENEM-VERTRAGSFORTBESTAND" "Rückzahlungsdatum und Darlehen sind bezeichnet. Ob das Vertragsverhältnis am Bewertungszeitpunkt fortbestand, ist ungeklärt."
      ordinary [repaymentScheduleClaimRule ordinary { repaymentBasis with continuing := .unknown }],
    demo "TILGUNGSPLAN-BEI-STREITIGEM-VERTRAGSFORTBESTAND" "Die Akte enthält widersprüchliche Belege zum Fortbestand des konkreten Darlehens am Bewertungszeitpunkt."
      ordinary [repaymentScheduleClaimRule ordinary { repaymentBasis with continuing := .disputed }],
    demo "GEWOEHNLICHE-DARLEHENSVOLLMACHT" "Die konkret bezeichnete Vollmacht deckt den Abschluss des Darlehens. Textform und einschlägige Pflichtangaben sind für diese Urkunde belegt."
      ordinary [ordinaryPowerRequirementsRule ordinary ordinaryPower, powerRequirementsSatisfiedRule ordinary ordinaryPower standard],
    let p := { ordinaryPower with kind := .litigation }
    demo "ZPO-PROZESSVOLLMACHT" "Die Akte qualifiziert die bezeichnete Vollmacht ausdrücklich als Prozessvollmacht."
      ordinary [powerExceptionRule ordinary p, ordinaryPowerRequirementsRule ordinary p],
    let p := { ordinaryPower with kind := .notarized }
    demo "NOTARIELL-BEURKUNDETE-VOLLMACHT" "Die tatsächlich erteilte, zugeordnete Vollmacht ist notariell beurkundet."
      ordinary [powerExceptionRule ordinary p, ordinaryPowerRequirementsRule ordinary p],
    demo "BENANNTES-MEDIUM-BEI-ZINSAENDERUNG" "Eine unter § 493 Abs. 3 fallende Erklärung kommt in einem im Vertrag benannten speicherbaren Medium an."
      ordinary [postContractMediumRule ordinary later, restrictedPostContractMediumRule ordinary later,
        postContractMediumSatisfiedRule ordinary { later with mediumNamedInThisLoanContract := .yes }],
    demo "DAUERHAFT-ABER-NICHT-VERTRAGLICH-BENANNT" "Der gewählte Datenträger ist dauerhaft. Für die Zinsanpassungsinformation ist er im konkreten allgemeinen Darlehensvertrag nicht benannt."
      ordinary [postContractMediumSatisfiedRule ordinary later],
    demo "IMMOBILIAR-DAUERHAFTES-MEDIUM" "Die nachvertragliche Zinsanpassungsinformation betrifft einen Immobiliardarlehensvertrag. Der benutzte Datenträger ist dauerhaft."
      mortgage [postContractMediumRule mortgage later, restrictedPostContractMediumRule mortgage later,
        postContractMediumSatisfiedRule mortgage later],
    demo "ALTVERTRAG-NUR-ZUGELASSENES-ANSCHLUSSEREIGNIS" "Ein nach bisherigem Recht unbefristetes Allgemein-Verbraucherdarlehen bestand bereits am 19. November 2026. Nur der gesetzlich erfasste nachvertragliche Vorgang wird nach neuem Medienstandard bewertet."
      old [postContractMediumRule old legacyNotice, postContractMediumSatisfiedRule old { legacyNotice with medium := .paper },
        postContractMediumRule old { legacyNotice with kind := .contractChanges493Seven }],
    demo "BERICHTIGTE-ABSCHRIFT-BEI-VERTRAGSUMSTELLUNG" "Das Darlehen ist durch den belegten Empfang gültig geworden. Nach der gesetzlich veranlassten Änderung der Bedingungen geht die entsprechend berichtigte Abschrift zu."
      ordinary [possibleLateSupplyRule ordinary revised, revisedCopyCuringRule ordinary revised,
        monthNoticeDutyRule ordinary revised, monthNoticeProvidedRule ordinary revised monthNotice],
    demo "NACHTRAG-REICHT-BEI-VERTRAGSAENDERUNG-NICHT" "Trotz der nach § 494 eingetretenen Vertragsänderung wurde als Nachtrag nur das fehlende Datenfeld aufgeführt. Eine Abschrift mit den Änderungen fehlt."
      ordinary [possibleLateSupplyRule ordinary { revised with instrument := .addendum .yes }],
    demo "RECHTZEITIGE-ANTRAGSABSCHRIFT-NACHHOLUNG-OHNE-AENDERUNG" "Wegen der fehlenden Angabe ändern sich die Vertragsbedingungen nicht. Die konkrete Antragsabschrift wurde vor den zusätzlichen Angaben ausgehändigt."
      ordinary [priorDocumentCuringRule ordinary supplemented, possibleLateSupplyRule ordinary supplemented],
    demo "ANTRAGSABSCHRIFT-FUER-NACHHOLUNG-OFFEN" "Ob bis zur Nachholung eine einschlägige Unterlage nach § 356b Abs. 1 empfangen wurde, ist ungeklärt."
      ordinary [priorDocumentCuringRule ordinary { supplemented with earlierDocument := .unknown }],
    demo "HINWEIS-ZUR-NACHHOLUNG-ZU-SPAET" "Die berichtigte Abschrift geht zu. Der vorgeschriebene Hinweis zum Monat ab Empfang kommt erst am Folgetag."
      ordinary [revisedCopyCuringRule ordinary revised,
        monthNoticeProvidedRule ordinary revised { monthNotice with delivered := send "Späterer Hinweis" (day 13) }],
    demo "OBJEKTIVER-INDEX-FUER-BEIDE-PRUEFBAR" "Der bezeichnete Index für den veränderlichen Sollzins ist objektiv, eindeutig bestimmt, für beide Parteien verfügbar und überprüfbar."
      ordinary [indexConditionsSatisfiedRule ordinary indexed],
    demo "DARLEHENSNEHMER-KANN-INDEX-NICHT-PRUEFEN" "Nur die Darlehensgeberseite kann den konkret verwendeten Index überprüfen."
      ordinary [variableIndexAgreementIneffectiveRule ordinary { indexed with verifiableByBorrower := .no }],
    demo "AUSZAHLUNG-OHNE-ANFORDERUNG-ODER-ZUSTIMMUNG" "Für die zur Vereinbarung des Allgemein-Verbraucherdarlehens bereitgestellten Geldmittel sind Anforderung und ausdrückliche Zustimmung nachweislich ausgeblieben. Die Ausnahmetatbestände sind widerlegt."
      proposed [unauthorizedGrantProhibitedRule proposed grant, unauthorizedGrantNoClaimRule proposed grant,
        statutoryClaimsExcludedRule proposed grant excludedExceptions],
    demo "VORHER-ANGEFORDERT-UND-AUSDRUECKLICH-ZUGESTIMMT" "Für genau diese Auszahlung liegen eine frühere Anforderung und ausdrückliche Zustimmung des Darlehensnehmers vor."
      proposed [unauthorizedGrantProhibitedRule proposed authorized],
    demo "MITTELBEREITSTELLUNG-VOR-DEM-REFORMSTICHTAG" "Die unerbetene Auszahlung geschah vor Inkrafttreten der Neuregelung. Der Darlehensentwurf datiert später."
      proposed [unauthorizedGrantProhibitedRule proposed beforeReformGrant, unauthorizedGrantNoClaimRule proposed beforeReformGrant],
    demo "MITTELBEREITSTELLUNG-AM-REFORMSTICHTAG" "Die unerbetene Auszahlung geschah am 20. November 2026. Der zugeordnete Entwurf datiert später."
      proposed [unauthorizedGrantProhibitedRule proposed onReformGrant, unauthorizedGrantNoClaimRule proposed onReformGrant],
    demo "MITTELBEREITSTELLUNGSZEIT-OFFEN" "Ob und wann die Mittel tatsächlich ausgezahlt wurden, ist ungeklärt."
      proposed [unauthorizedGrantProhibitedRule proposed { grant with supplied := .unknown }],
    demo "MITTELBEREITSTELLUNGSZEIT-STREITIG" "Die maßgebliche Auszahlung ist hinsichtlich ihres Zeitpunkts widersprüchlich belegt."
      proposed [unauthorizedGrantProhibitedRule proposed { grant with supplied := .disputed }],
    demo "FEHLGELEITETE-GELDER-ERKENNBAR" "Die Zahlung war für einen anderen Empfänger bestimmt; die fehlerhafte Zuordnung wäre bei im Verkehr erforderlicher Sorgfalt erkennbar gewesen."
      proposed [unauthorizedGrantNoClaimRule proposed grant,
        unauthorizedGrantStatutoryClaimOnlyRule proposed grant confused false, statutoryClaimsExcludedRule proposed grant confused],
    demo "IRRIGE-ANNAHME-UND-ZUSTIMMUNG-ERKANNT" "Die Darlehensgeberin ging irrtümlich von der Anforderung und ausdrücklichen Zustimmung aus. Der Verbraucher erkannte gerade diesen Irrtum."
      proposed [unauthorizedGrantStatutoryClaimOnlyRule proposed grant dueMistake true,
        unauthorizedGrantNoClaimRule proposed grant],
    demo "EFFEKTIVZINS-RELATIVE-GRENZE-EXAKT" "Der effektive Vertragszins liegt für vergleichbare Darlehen zum Vereinbarungszeitpunkt genau doppelt so hoch wie der positive Marktzins. Der Regelfall ist belegt."
      ordinary [ordinaryAprThresholdRule ordinary relative false, ordinaryAprThresholdRule ordinary relative true,
        disproportionateAprVoidsLoanRule ordinary relative (.ordinaryCase .yes)],
    demo "EFFEKTIVZINS-ZWOELF-PROZENTPUNKTE-EXAKT" "Die Differenz der effektiven Jahreszinsen beträgt genau zwölf Prozentpunkte. Für dieses aufgrund des Regelfalls nichtige Darlehen wurde gesondert ein Sicherungsgeschäft abgeschlossen."
      ordinary [ordinaryAprThresholdRule ordinary absolute true, ordinaryAprThresholdRule ordinary absolute false,
        disproportionateAprVoidsLoanRule ordinary absolute (.ordinaryCase .yes),
        securityForVoidLoanRule ordinary absolute (.ordinaryCase .yes) relatedSecurity],
    demo "AUSSERHALB-REGELSCHWELLE-AUFFAELLIGKEIT-OFFEN" "Der belegte Effektivzins unterschreitet beide Regelschwellen. Eine gesonderte Beurteilung des auffälligen Missverhältnisses fehlt."
      ordinary [ordinaryAprThresholdRule ordinary { relative with contracted := 9999999 } false,
        disproportionateAprVoidsLoanRule ordinary { relative with contracted := 9999999 } (.ordinaryCase .yes)],
    demo "SICHERUNG-FUER-EINE-ANDERE-FORDERUNG" "Das Sicherungsgeschäft ist nachweislich nicht zur Sicherung dieses Darlehens abgeschlossen worden."
      ordinary [securityForVoidLoanRule ordinary absolute (.ordinaryCase .yes) { relatedSecurity with actuallyConcludedToSecureThisLoan := .no }]]
}

end GermanLegalLean.BGB.ConsumerLoanFormAndContent
