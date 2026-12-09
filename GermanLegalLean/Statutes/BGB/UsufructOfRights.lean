import GermanLegalLean.Statutes.BGB.Objects
import GermanLegalLean.Statutes.BGB.PerformanceBreach

namespace GermanLegalLean.BGB.UsufructOfRights

open PerformanceBreach (Occurrence Record)

def rightSubjectSource := "bgb.1068.1.1.right-can-be-subject"
def objectsAnalogySource := "bgb.1068.2.1.corresponding-object-usufruct"
def transferMethodSource := "bgb.1069.1.1.constitution-follows-transfer-method"
def nontransferableSource := "bgb.1069.2.1.excludes-nontransferable-right"
def debtorAnalogySource := "bgb.1070.1.1.corresponding-debtor-rules"
def appointNoticeSource := "bgb.1070.2.1.administration-notice-to-obligor"
def liftNoticeSource := "bgb.1070.2.2.lifting-notice-to-obligor"
def releaseConsentSource := "bgb.1071.1.1.consent-clears-release-obstacle"
def consentAddressSource := "bgb.1071.1.2.consent-recipient"
def consentIrrevocableSource := "bgb.1071.1.2.consent-irrevocability"
def registryConsentSource := "bgb.1071.1.3.preserves-section-876-sentence-3"
def changeConsentSource := "bgb.1071.2.1.consent-to-impairing-change"
def endSource := "bgb.1072.1.corresponding-merger-and-renunciation"
def annuityIncomeSource := "bgb.1073.1.individual-performance-to-holder"
def collectionSource := "bgb.1074.1.ordinary-collection"
def ordinaryCancellationSource := "bgb.1074.1.cancellation-when-maturity-depends-on-it"
def properCollectionSource := "bgb.1074.2.proper-collection-duty"
def otherDispositionSource := "bgb.1074.3.no-other-disposition"
def subrogatedObjectSource := "bgb.1075.1.1.creditor-title-and-usufruct-on-performance"
def consumablePaymentSource := "bgb.1075.2.1.consumable-performance-and-section-1067"
def interestRegimeSource := "bgb.1076.1.interest-bearing-claims-regime"
def jointPaymentSource := "bgb.1077.1.1.joint-capital-payment"
def paymentDemandSource := "bgb.1077.1.2.demand-joint-payment"
def depositDemandSource := "bgb.1077.1.2.demand-deposit-for-both"
def jointNoticeSource := "bgb.1077.2.1.joint-creditor-cancellation"
def debtorNoticeSource := "bgb.1077.2.2.cancellation-to-both-parties"
def assistanceSource := "bgb.1078.1.cooperate-when-due"
def assistanceBeforeDueSource := "bgb.1078.2.demand-cancellation-cooperation-for-risk"
def investCapitalSource := "bgb.1079.1.reinvest-and-link-new-usufruct"
def choosesInvestmentSource := "bgb.1079.2.holder-chooses-investment"
def lienAnalogySource := "bgb.1080.1.corresponding-ground-and-annuity-charges"
def jointPaperSource := "bgb.1081.1.1.joint-possession-paper-renewal"
def couponSource := "bgb.1081.1.2.holder-possesses-coupons"
def deliverySubstituteSource := "bgb.1081.2.1.co-possession-replaces-handover"
def depositDocumentSource := "bgb.1082.1.deposit-with-joint-release"
def paperAssistanceSource := "bgb.1083.1.1.cooperate-on-paper"
def redemptionSource := "bgb.1083.2.1.redemption-under-section-1079"
def premiumSource := "bgb.1083.2.2.redemption-premium-part-of-capital"
def consumablePaperSource := "bgb.1084.1.consumable-paper-section-1067"

inductive RightKind where
  | claim (interestBearing : Evidence)
  | lifeAnnuity | familyProvision | similarPerformances (qualifies : Evidence)
  | groundCharge (interestBearing : Evidence) | annuityCharge (interestBearing : Evidence)
  | paper | other | unknown | disputed
  deriving Repr

structure RightEnd where
  usufruct : String
  right : String
  event : Occurrence
  legallyEffective : Evidence := .unknown
  deriving Repr

structure Scope where
  usufruct : String
  right : String
  creditor : String
  beneficiary : String
  originalGrantor : String
  obligor : String
  kind : RightKind
  asOf : Tick
  applicable : Evidence := .unknown
  subjectExistsAsRight : Evidence := .unknown
  currentRolesEstablished : Evidence := .unknown
  established : Record Occurrence := {}
  ends : Record RightEnd := {}
  deriving Repr

private def observed (event : Occurrence) (atTime : Tick) (label : String) (refs : List String) : Guard :=
  .all [.check "Der maßgebliche Vorgang ist konkret bezeichnet" !event.name.isEmpty,
    event.observed atTime label refs]

private def Scope.identity (s : Scope) (refs : List String) : Guard := .all [
  .check "Nießbrauch, betroffenes Recht, Gläubigerseite, Nießbraucher und Besteller sind konkret bezeichnet"
    (!s.usufruct.isEmpty && !s.right.isEmpty && !s.creditor.isEmpty && !s.beneficiary.isEmpty && !s.originalGrantor.isEmpty),
  .fact "Zeitlicher und sachlicher Anwendungsbereich ist festgestellt" s.applicable refs,
  .fact "Tragfähiges Recht des konkret bezeichneten Inhalts ist als Bezugsgegenstand festgestellt" s.subjectExistsAsRight refs]

private def Scope.constitutedAt (s : Scope) (atTime : Tick) (refs : List String) : Guard := .all [s.identity refs,
  .fact "Beteiligte haben die für den konkreten Zeitbezug angegebenen Rechtspositionen" s.currentRolesEstablished refs,
  s.established.guard "Rechtswirksame Begründung genau dieses Nießbrauchs" refs
    (fun e => observed e atTime "Rechtswirksame Begründung" refs)]

private def RightEnd.matches (e : RightEnd) (s : Scope) (atTime : Tick) (refs : List String) : Guard :=
  .all [.check "Beendigung betrifft diesen Nießbrauch und das bezeichnete Recht"
      (e.usufruct == s.usufruct && e.right == s.right),
    observed e.event atTime "Wirksames Ende des Nießbrauchs" refs,
    .fact "Vorgang bewirkt rechtlich die Beendigung dieses Nießbrauchs" e.legallyEffective refs]

def Scope.activeAt (s : Scope) (atTime : Tick) (refs : List String) : Guard :=
  .all [.check "Maßgeblicher Zeitpunkt liegt bis zur Fallbewertung" (atTime ≤ s.asOf),
    s.constitutedAt atTime refs, .deny (s.ends.guard "Wirksames Ende des Nießbrauchs" refs (·.matches s atTime refs))]

def Scope.activePriorTo (s : Scope) (occasion : Occurrence) (refs : List String) : Guard :=
  let earlier := s.ends.guard "Wirksames Ende vor dem geprüften Vorgang" refs fun e => .all [
    e.matches s occasion.atTime refs,
    if e.event.atTime < occasion.atTime then .top
    else if e.event.name == occasion.name then .bottom
    else .fact "Reihenfolge unabhängiger Vorgänge mit derselben Zeitmarke" .unknown refs]
  .all [.check "Maßgeblicher Zeitpunkt liegt bis zur Fallbewertung" (occasion.atTime ≤ s.asOf),
    s.constitutedAt occasion.atTime refs, .deny earlier]

private def Scope.partyGuard (s : Scope) (actor : String) : Guard :=
  .check "Handelnde Person gehört in dieser Rolle zu den Beteiligten" (actor == s.creditor || actor == s.beneficiary)

private def Scope.debtorGuard (s : Scope) (debtor : String) : Guard :=
  .check "Handelnder Verpflichteter ist für das konkret bezeichnete Recht gebunden"
    (!s.obligor.isEmpty && debtor == s.obligor && s.obligor != s.creditor && s.obligor != s.beneficiary)

private def branch (s : Scope) (id : String) (refs : List String) (outcome : String) (guards : Guard)
    (time : Option Tick := none) (subject : String := s.right) : Branch String :=
  ⟨id, refs, subject, outcome, guards, time⟩

structure ObjectAnalogy where
  subject : String
  provision : String
  correspondingSettingEstablished : Evidence := .unknown
  specialRulesProvideOtherwise : Evidence := .unknown
  deriving Repr

def generalRules (s : Scope) (a : ObjectAnalogy) : List (Branch String) :=
  let refs := [objectsAnalogySource]
  let common := Guard.all [s.activeAt s.asOf refs, .check "Zu prüfende Vorschrift und Recht sind bestimmt"
    (!a.provision.isEmpty && a.subject == s.right),
    .fact "Übertragung der Sachregel auf den bezeichneten Rechtsnießbrauch ist sachlich einschlägig"
      a.correspondingSettingEstablished refs]
  let displaces := Guard.fact "Für diese Rechtsfrage ergibt sich aus §§ 1069–1084 eine andere Regelung"
    a.specialRulesProvideOtherwise refs
  [branch s "1068-right-can-be-object" [rightSubjectSource]
      "Das bezeichnete Recht kann seiner Gegenstandsart nach einem Nießbrauch unterliegen."
      (s.identity [rightSubjectSource]),
   branch s "1068-corresponding-goods-rule" refs
      s!"Die bezeichnete Sachnießbrauchsregel {a.provision} ist in der geprüften Reichweite entsprechend anzuwenden."
      (.all [common, .deny displaces]),
   branch s "1068-specific-rule-displaces-analogy" refs
      "Die belegte Sonderregel des Rechtsnießbrauchs geht in dieser konkreten Frage vor."
      (.all [common, displaces])]

inductive TransferLimit where
  | permitted | changesClaimContent | contractedAssignmentBan | claimNotAttachable
  | otherNontransferable | unknown | disputed
  deriving Repr

def TransferLimit.allowed : TransferLimit → Evidence
  | .permitted => .yes
  | .changesClaimContent | .contractedAssignmentBan | .claimNotAttachable | .otherNontransferable => .no
  | .unknown => .unknown | .disputed => .disputed

def TransferLimit.reason : TransferLimit → String
  | .permitted => "Übertragbarkeit festgestellt"
  | .changesClaimContent => "Leistung an eine andere Person verändert den Inhalt"
  | .contractedAssignmentBan => "Wirksam vereinbartes Abtretungsverbot"
  | .claimNotAttachable => "Unpfändbarer Forderungsteil"
  | .otherNontransferable => "Anderes rechtlich belegtes Übertragungshindernis"
  | .unknown => "Übertragbarkeit ungeklärt"
  | .disputed => "Übertragbarkeit streitig"

structure Constitution where
  right : String
  beneficiary : String
  grantor : String
  deed : Occurrence
  transferLimit : TransferLimit := .unknown
  transferMethod : String := ""
  legalMethodSelected : Evidence := .unknown
  constitutiveRequirementsMet : Evidence := .unknown
  agreementCreatesUsufruct : Evidence := .unknown
  deriving Repr

def constitutionRules (s : Scope) (f : Constitution) : List (Branch String) :=
  let refs := [transferMethodSource]
  let base := Guard.all [s.identity refs,
    .check "Bestellung betrifft exakt dieses Recht, seinen Besteller und den Nießbraucher"
      (f.right == s.right && f.beneficiary == s.beneficiary && f.grantor == s.originalGrantor),
    observed f.deed s.asOf "Bestellung des Nießbrauchs am Recht" refs]
  let transferable := Guard.fact f.transferLimit.reason f.transferLimit.allowed [nontransferableSource]
  [branch s "1069-constituted-by-transfer-method" refs
      s!"{s.beneficiary} hat mit dem geprüften Übertragungsmodus {f.transferMethod} den bezeichneten Nießbrauch erlangt."
      (.all [base, transferable, .check "Übertragungsmodus ist bezeichnet" !f.transferMethod.isEmpty,
        .fact "Dieser Modus ist für die Übertragung gerade des belasteten Rechts einschlägig" f.legalMethodSelected refs,
        .fact "Rechtlich nötige Einigung, Befugnis und Form der Rechtsbestellung sind entsprechend erfüllt"
          f.constitutiveRequirementsMet refs,
        .fact "Der konkrete Konsens bestellt einen Nießbrauch am Recht" f.agreementCreatesUsufruct refs]) (some f.deed.atTime),
   branch s "1069-untransferable-bars-constitution" [nontransferableSource]
      "Für das als unübertragbar festgestellte Recht scheitert die Bestellung eines Nießbrauchs."
      (.all [base, .deny transferable]) (some f.deed.atTime)]

structure DebtorRelation where
  debtor : String
  right : String
  lawApplied : String
  performanceMayBeRequested : Evidence := .unknown
  scopeOfCorrespondingRules : Evidence := .unknown
  deriving Repr

private def DebtorRelation.guard (s : Scope) (r : DebtorRelation) (atTime : Tick) (refs : List String) : Guard := .all [
  s.activeAt atTime refs, s.debtorGuard r.debtor,
  .check "Leistungsrecht und entsprechend anzuwendende schuldnerbezogene Regel sind bezeichnet"
    (r.right == s.right && !r.lawApplied.isEmpty),
  .fact "Kraft dieses Rechts kann die betreffende Leistung gefordert werden" r.performanceMayBeRequested refs,
  .fact "Die schuldnerbezogene Regel bei Rechtsübertragung ist für diese Frage einschlägig"
    r.scopeOfCorrespondingRules refs]

def debtorAnalogy (s : Scope) (f : DebtorRelation) : Branch String :=
  let refs := [debtorAnalogySource]
  branch s "1070-debtor-protection-corresponds-to-transfer" refs
    s!"Auf die Frage zwischen {s.beneficiary} und {s.obligor} ist {f.lawApplied} entsprechend anzuwenden."
    (f.guard s s.asOf refs)

structure DebtorDefense404 where
  relation : DebtorRelation
  objection : String
  foundedAt : Occurrence
  operatesAgainstUnderlyingCreditor : Evidence := .unknown
  deriving Repr

def debtorDefenseRule (s : Scope) (d : DebtorDefense404) : Branch String :=
  let refs := [debtorAnalogySource]
  let establishedBefore := s.established.guard "Rechtlich maßgebliche Bestellung" refs fun e => .all [
    observed e s.asOf "Bestellung des Rechtsnießbrauchs" refs,
    .check "Einwendung war spätestens bei Bestellung rechtlich begründet" (d.foundedAt.atTime ≤ e.atTime)]
  branch s "1070-debtor-can-raise-existing-objection" refs
    s!"Der Verpflichtete kann die bei Bestellung begründete Einwendung {d.objection} gegenüber dem Nießbraucher geltend machen."
    (.all [d.relation.guard s s.asOf refs,
      .check "Konkrete Prüfung betrifft die Einwendungen nach § 404" (d.relation.lawApplied == "§ 404 BGB" && !d.objection.isEmpty),
      observed d.foundedAt s.asOf "Einwendung ist begründet" refs, establishedBefore,
      .fact "Die Einwendung besteht gegen den Inhaber des belasteten Rechts" d.operatesAgainstUnderlyingCreditor refs])

inductive AdministrationKind where
  | appointed | lifted
  deriving BEq, Repr

structure CourtAction where
  id : String
  right : String
  usufruct : String
  administration : String
  administrator : String
  kind : AdministrationKind
  action : Occurrence
  legallyUnder1052 : Evidence := .unknown
  deriving Repr

structure CourtActionNotice where
  orderId : String
  toObligor : String
  event : Occurrence
  qualifies : Evidence := .unknown
  deriving Repr

structure AdministrationNotice where
  court : CourtAction
  concerningRightToPerformance : Evidence := .unknown
  actualKnowledge : Record CourtActionNotice := {}
  servedNotice : Record CourtActionNotice := {}
  deriving Repr

def administrationNoticeRules (s : Scope) (n : AdministrationNotice) : List (Branch String) :=
  let source := if n.court.kind == .appointed then appointNoticeSource else liftNoticeSource
  let refs := [source]
  let lifetime := if n.court.kind == .appointed then s.activeAt n.court.action.atTime refs
    else s.constitutedAt n.court.action.atTime refs
  let base := Guard.all [lifetime, s.debtorGuard s.obligor,
    .check "Bestellung oder Aufhebung und das betroffene Recht sind genau zugeordnet"
      (n.court.usufruct == s.usufruct && n.court.right == s.right && !n.court.id.isEmpty &&
        !n.court.administration.isEmpty && !n.court.administrator.isEmpty),
    observed n.court.action s.asOf "Wirksame gerichtliche Bestellung oder Aufhebung" refs,
    .fact "Die Maßnahme ist in der nach § 1052 geprüften gerichtlichen Verwaltung ergangen"
      n.court.legallyUnder1052 refs,
    .fact "Der Nießbrauch betrifft ein Recht auf Leistung gegenüber genau diesem Verpflichteten"
      n.concerningRightToPerformance refs]
  let communication (r : Record CourtActionNotice) (label : String) := r.guard label refs fun f => .all [
    .check "Kenntnis oder Zustellung betrifft die bezeichnete Maßnahme und den Verpflichteten"
      (f.orderId == n.court.id && f.toObligor == s.obligor),
    observed f.event s.asOf label refs,
    .check "Kenntnis oder Zustellung betrifft die bereits getroffene gerichtliche Entscheidung"
      (n.court.action.atTime ≤ f.event.atTime),
    .fact "Bezeichneter Kommunikationsweg erfüllt die gesetzlichen Anforderungen" f.qualifies refs]
  let knowledge := communication n.actualKnowledge "Tatsächliche Kenntnis der gerichtlichen Maßnahme"
  let delivered := communication n.servedNotice "Zustellung der Mitteilung über die gerichtliche Maßnahme"
  let effect := if n.court.kind == .appointed then "Übertragung der Ausübung" else "Aufhebung der Verwaltung"
  [branch s "1070-administration-effective-through-knowledge" refs
      s!"Die {effect} ist dem Verpflichteten spätestens mit dieser belegten Kenntnis wirksam."
      (.all [base, knowledge]) (n.actualKnowledge.selected.map (·.event.atTime)) n.court.administration,
   branch s "1070-administration-effective-through-service" refs
      s!"Die {effect} ist dem Verpflichteten spätestens mit dieser wirksamen Zustellung wirksam."
      (.all [base, delivered]) (n.servedNotice.selected.map (·.event.atTime)) n.court.administration,
   branch s "1070-no-external-effect-before-communication" refs
      s!"Die {effect} entfaltet gegenüber dem Verpflichteten im geprüften Zeitraum noch keine Wirkung."
      (.all [base, .deny (.any [knowledge, delivered])]) (subject := n.court.administration)]

inductive UnderlyingAction where
  | release | change (impairsUsufruct : Evidence) | outside | unknown | disputed
  deriving Repr

inductive ConsentRecipient where
  | beneficiaryOfAction (person : String)
  | landRegistry (office : String) (legallyRelevantUnder876 : Evidence)
  | other | unknown | disputed
  deriving Repr

structure Consent where
  action : String
  usufruct : String
  byHolder : String
  recipient : ConsentRecipient
  effectiveDeclaration : Occurrence
  legallySufficientConsent : Evidence := .unknown
  deriving Repr

structure UnderlyingDisposition where
  id : String
  right : String
  kind : UnderlyingAction
  occurred : Occurrence
  benefitsPerson : String
  dispositionByLegalTransaction : Evidence := .unknown
  authorityAndOtherRequirements : Evidence := .unknown
  consent : Record Consent := {}
  deriving Repr

def dispositionRules (s : Scope) (d : UnderlyingDisposition) : List (Branch String) :=
  let refs := [releaseConsentSource, changeConsentSource]
  let common := Guard.all [s.activePriorTo d.occurred refs,
    .check "Rechtsgeschäft und dessen begünstigte Person sind der bezeichneten Rechtsposition zugeordnet"
      (!d.id.isEmpty && d.right == s.right && !d.benefitsPerson.isEmpty),
    observed d.occurred s.asOf "Geprüftes Rechtsgeschäft" refs,
    .fact "Aufhebung oder Änderung des belasteten Rechts durch Rechtsgeschäft" d.dispositionByLegalTransaction refs]
  let (consentSource, requires) := match d.kind with
    | .release => (releaseConsentSource, Guard.top)
    | .change impairment => (changeConsentSource, .fact "Änderung beeinträchtigt den Nießbrauch"
        impairment [changeConsentSource])
    | .outside => (changeConsentSource, Guard.bottom)
    | .unknown => (changeConsentSource, .fact "Zustimmungspflichtige Aufhebung oder Änderung" .unknown refs)
    | .disputed => (changeConsentSource, .fact "Zustimmungspflichtige Aufhebung oder Änderung" .disputed refs)
  let consentPath (input : Consent) := match input.recipient with
    | .beneficiaryOfAction person => .check "Zustimmung ist der durch die Verfügung begünstigten Person erklärt"
        (person == d.benefitsPerson)
    | .landRegistry office qualifies => .all [.check "Grundbuchamt ist bestimmt" !office.isEmpty,
        .fact "Erklärung gegenüber diesem Grundbuchamt genügt nach § 876 Satz 3 in der bezeichneten Grundbuchlage"
          qualifies [registryConsentSource]]
    | .other => Guard.bottom
    | .unknown => .fact "Gesetzlich richtiger Erklärungsempfänger ist zu klären" .unknown [consentAddressSource]
    | .disputed => .fact "Richtiger Erklärungsempfänger ist streitig" .disputed [consentAddressSource]
  let consentGuard := d.consent.guard "Zustimmung zu genau dieser Verfügung" [consentAddressSource] fun input => .all [
    .check "Erklärung der Zustimmung stammt vom Inhaber des betroffenen Nießbrauchs und betrifft dieses Rechtsgeschäft"
      (input.byHolder == s.beneficiary && input.usufruct == s.usufruct && input.action == d.id),
    observed input.effectiveDeclaration s.asOf "Wirksame Erklärung der Zustimmung" [consentAddressSource],
    consentPath input,
    .fact "Zustimmung ist rechtlich für diese Verfügung hinreichend" input.legallySufficientConsent [consentAddressSource]]
  let atConsent := d.consent.selected.map (·.effectiveDeclaration.atTime)
  let registry := match d.consent.selected with
    | some input => match input.recipient with | .landRegistry .. => consentGuard | _ => .bottom
    | none => .bottom
  let notImpairing := match d.kind with
    | .change impairment => Guard.deny (.fact "Änderung beeinträchtigt den Nießbrauch" impairment [changeConsentSource])
    | .unknown | .disputed => .fact "Einordnung der Änderung des Rechts ist offen" .unknown [changeConsentSource]
    | _ => .bottom
  [branch s "1071-consent-required" [consentSource]
      "Dieses Rechtsgeschäft setzt die Zustimmung des Nießbrauchers voraus."
      (.all [common, requires]) (some d.occurred.atTime) d.id,
   branch s "1071-consent-missing" [consentSource]
      "Das bezeichnete Rechtsgeschäft ist im geprüften Zeitraum ohne hinreichende Zustimmung unwirksam."
      (.all [common, requires, .deny consentGuard]) (subject := d.id),
   branch s "1071-consent-recipient-and-irrevocability" [consentAddressSource, consentIrrevocableSource]
      "Die zum richtigen Empfänger wirksam erklärte Zustimmung ist unwiderruflich."
      (.all [common, requires, consentGuard]) atConsent d.id,
   branch s "1071-876-registry-recipient" [registryConsentSource]
      "Die nach § 876 Satz 3 rechtlich zugeordnete Zustimmung gegenüber dem Grundbuchamt ist hier ausreichend erklärt."
      (.all [common, requires, registry]) atConsent d.id,
   branch s "1071-required-consent-and-other-elements-met" [consentSource, consentAddressSource]
      "Die geprüfte Verfügung erfüllt Zustimmungserfordernis und die weiteren rechtlich zugeordneten Voraussetzungen."
      (.all [common, requires, consentGuard,
        .fact "Die verbleibenden Voraussetzungen der Verfügung sind gesondert festgestellt"
          d.authorityAndOtherRequirements [consentSource]]) (subject := d.id),
   branch s "1071-nonimpairing-change" [changeConsentSource]
      "Für die nachgewiesene nicht beeinträchtigende Änderung verlangt § 1071 Absatz 2 keine Zustimmung."
      (.all [common, notImpairing]) (some d.occurred.atTime) d.id]

structure Consolidation where
  usufruct : String
  right : String
  joinedIn : String
  event : Occurrence
  bothPositionsLegallyJoin : Evidence := .unknown
  legallyProtectedInterestInContinuation : Evidence := .unknown
  deriving Repr

structure Renunciation where
  usufruct : String
  right : String
  declaredBy : String
  recipient : String
  declaration : Occurrence
  declarationOfWaiverLegallyEffective : Evidence := .unknown
  deriving Repr

def mergerRules (s : Scope) (m : Consolidation) : List (Branch String) :=
  let refs := [endSource]
  let base := Guard.all [s.activePriorTo m.event refs,
    .check "Vereinigung betrifft genau den bezeichneten Nießbrauch und das belastete Recht"
      (m.usufruct == s.usufruct && m.right == s.right && !m.joinedIn.isEmpty),
    observed m.event s.asOf "Vereinigung in derselben Person" refs,
    .fact "Die beiden Rechtspositionen sind rechtlich in der bezeichneten Person zusammengefallen"
      m.bothPositionsLegallyJoin refs]
  let interest := Guard.fact "Ein rechtliches Interesse am Fortbestand besteht im geprüften Umfang"
    m.legallyProtectedInterestInContinuation refs
  [branch s "1072-merger-extinguishes-right-usufruct" refs
      "Mit der belegten Vereinigung erlischt der Nießbrauch im geprüften Umfang nach dem entsprechend angewandten § 1063."
      (.all [base, .deny interest]) (some m.event.atTime),
   branch s "1072-merger-preserves-where-legal-interest" refs
      "Der Nießbrauch gilt bei der Vereinigung im Umfang des rechtlichen Fortbestandsinteresses als nicht erloschen."
      (.all [base, interest]) (some m.event.atTime)]

def waiverRule (s : Scope) (w : Renunciation) : Branch String :=
  let refs := [endSource]
  branch s "1072-waiver-ends-right-usufruct" refs
    "Die wirksame Aufgabeerklärung an den Inhaber des belasteten Rechts oder den Besteller beendet den Nießbrauch."
    (.all [s.activePriorTo w.declaration refs, observed w.declaration s.asOf "Aufgabeerklärung" refs,
      .check "Erklärung betrifft genau diesen Nießbrauch und stammt von seinem Inhaber"
        (w.usufruct == s.usufruct && w.right == s.right && w.declaredBy == s.beneficiary),
      .check "Empfänger ist Inhaber des belasteten Rechts oder Besteller"
        (w.recipient == s.creditor || w.recipient == s.originalGrantor),
      .fact "Die Erklärung der Aufgabe wurde dem zulässigen Empfänger rechtlich wirksam abgegeben"
        w.declarationOfWaiverLegallyEffective refs]) (some w.declaration.atTime)

structure AnnuityService where
  item : String
  right : String
  byObligor : String
  due : Occurrence
  dueUnderRight : Evidence := .unknown
  deriving Repr

def individualServiceRule (s : Scope) (f : AnnuityService) : Branch String :=
  let refs := [annuityIncomeSource]
  let eligible := match s.kind with
    | .lifeAnnuity | .familyProvision => .yes
    | .similarPerformances qualifies => qualifies
    | .unknown => .unknown | .disputed => .disputed | _ => .no
  branch s "1073-individual-service-belongs-to-beneficiary" refs
    s!"Die konkret fällige Einzelleistung gebührt dem Nießbraucher {s.beneficiary}."
    (.all [s.activeAt f.due.atTime refs, s.debtorGuard f.byObligor,
      .check "Einzelleistung und ihr zugrunde liegendes Recht sind bezeichnet" (!f.item.isEmpty && f.right == s.right),
      observed f.due s.asOf "Einzelleistung ist fällig" refs,
      .fact "Das Recht ist Leibrente, Auszug oder ein ähnlich erfasstes Recht" eligible refs,
      .fact "Die Einzelleistung kann gerade nach diesem Recht verlangt werden" f.dueUnderRight refs]) (some f.due.atTime) f.item

private def Scope.claimKind (s : Scope) (refs : List String) : Guard :=
  .fact "Gegenstand ist eine Forderung oder eine entsprechend erfasste Grund- oder Rentenschuld" (match s.kind with
    | .claim _ | .groundCharge _ | .annuityCharge _ => .yes
    | .unknown => .unknown | .disputed => .disputed | _ => .no) refs

private def Scope.interestBearing (s : Scope) (refs : List String) : Guard :=
  .fact "Das betroffene Stammrecht ist eine auf Zinsen ausstehende Forderung oder ein entsprechend qualifizierter Rechtsfall"
    (match s.kind with
      | .claim interest | .groundCharge interest | .annuityCharge interest => interest
      | .unknown => .unknown | .disputed => .disputed | _ => .no) refs

private def Scope.ordinaryRegime (s : Scope) (refs : List String) : Guard :=
  .all [s.claimKind refs, .deny (s.interestBearing [interestRegimeSource])]

structure CollectionQuestion where
  right : String
  actor : String
  evaluatedAt : Occurrence
  creditorMustTerminateForMaturity : Evidence := .unknown
  makesOtherDisposition : Evidence := .unknown
  deriving Repr

def collectionRules (s : Scope) (q : CollectionQuestion) : List (Branch String) :=
  let refs := [collectionSource]
  let qualify := Guard.all [observed q.evaluatedAt s.asOf "Bezeichnete Maßnahme bei der Forderung" refs,
    .check "Geprüfte Forderungshandlung betrifft den Nießbraucher und dieses Recht"
      (q.right == s.right && q.actor == s.beneficiary)]
  let possible := Guard.all [s.activeAt q.evaluatedAt.atTime refs, s.ordinaryRegime refs, qualify]
  [branch s "1074-holder-can-collect" refs
      s!"{s.beneficiary} ist im geprüften Forderungsausschnitt zur Einziehung berechtigt."
      possible (some q.evaluatedAt.atTime),
   branch s "1074-holder-can-cancel-to-accelerate-maturity" [ordinaryCancellationSource]
      s!"{s.beneficiary} darf die für Fälligkeit notwendige Kündigung erklären."
      (.all [possible, .fact "Fälligkeit hängt von der Kündigung des Gläubigers ab"
        q.creditorMustTerminateForMaturity [ordinaryCancellationSource]]) (some q.evaluatedAt.atTime),
   branch s "1074-holder-owes-proper-collection" [properCollectionSource]
      s!"{s.beneficiary} hat die ordnungsmäßige Einziehung der Forderung zu betreiben."
      possible (some q.evaluatedAt.atTime),
   branch s "1074-other-disposition-outside-holder-authority" [otherDispositionSource]
      "Der Nießbrauch verleiht keine Berechtigung zu der geprüften anderweitigen Verfügung über die Forderung."
      (.all [qualify, s.activeAt q.evaluatedAt.atTime [otherDispositionSource], s.claimKind [otherDispositionSource],
        .fact "Handlung ist als andere Verfügung über die Forderung eingeordnet"
          q.makesOtherDisposition [otherDispositionSource]]) (some q.evaluatedAt.atTime)]

structure ValueRetention where
  retainedUsufruct : String
  valuedThing : String
  frameworkLegallyDetermined : Evidence := .unknown
  reference : Occurrence
  assessedAt : Option Tick := none
  valueCent : Option Nat := none
  terminates : Record RightEnd := {}
  requester : String := ""
  valueClaimAtRisk : Evidence := .unknown
  deriving Repr

private def valueRetentionRules (s : Scope) (v : ValueRetention) (item : String)
    (base : Guard) (refs : List String) (idPrefix : String) : List (Branch String) :=
  let scope := Guard.all [base, .check "Wertbeurteilung betrifft genau den verbrauchbaren Gegenstand und den zugeordneten Nießbrauch"
      (!v.retainedUsufruct.isEmpty && v.valuedThing == item),
    .fact "Besteller, Ersatzschuldner und Bewertungszeitpunkt sind nach § 1067 entsprechend rechtlich zugeordnet"
      v.frameworkLegallyDetermined refs,
    observed v.reference s.asOf "Nach § 1067 rechtlich bestimmter Bewertungszeitpunkt" refs]
  let ended := v.terminates.guard "Ende des für den Wertersatz maßgeblichen Nießbrauchs" refs fun e => .all [
    .check "Beendigung betrifft den maßgeblichen Nießbrauch am Ersatzgegenstand"
      (e.usufruct == v.retainedUsufruct && e.right == item && v.reference.atTime ≤ e.event.atTime),
    observed e.event s.asOf "Rechtlich relevantes Ende des Nießbrauchs" refs,
    .fact "Das Ereignis hat diesen Nießbrauch tatsächlich beendet" e.legallyEffective refs]
  let amount := match v.assessedAt, v.valueCent with
    | some atTime, some _ => .check "Betrag beruht auf dem rechtlich maßgeblichen Bewertungszeitpunkt"
        (atTime == v.reference.atTime)
    | _, _ => .fact "Ein dem Bewertungszeitpunkt zugeordneter Wert ist festgestellt" .unknown refs
  let valueText := match v.valueCent with
    | some cent => s!"Der nach § 1067 entsprechende Wertersatz an den Besteller beträgt {cent} Cent."
    | none => "Der entsprechende Wertersatz an den Besteller ist auf den maßgeblichen Wert zu bestimmen."
  [branch s (idPrefix ++ "-value-reimbursement") refs valueText
      (.all [scope, ended, amount]) (v.terminates.selected.map (·.event.atTime)) item,
   branch s (idPrefix ++ "-expert-valuation") refs
      s!"{v.requester} kann den rechtlich maßgeblichen Wert auf eigene Kosten sachverständig feststellen lassen."
      (.all [scope, .check "Antragsteller ist der Besteller oder der Nießbraucher"
        (v.requester == s.originalGrantor || v.requester == s.beneficiary)]) (subject := item),
   branch s (idPrefix ++ "-security-for-value") refs
      "Der Besteller kann für den konkret gefährdeten Wertersatzanspruch Sicherheitsleistung verlangen."
      (.all [scope, .fact "Der konkret zugeordnete Anspruch auf Wertersatz ist gefährdet" v.valueClaimAtRisk refs])
      (subject := item)]

inductive Consumption where
  | assessed (qualifies : Evidence)
  | fromObjectClassification (facts : Objects.Classification)
  deriving Repr

def Consumption.guard (c : Consumption) (item : String) (refs : List String) : Guard :=
  match c with
  | .assessed qualifies => .fact "Verbrauchbarkeit nach § 92 ist für genau diesen Gegenstand rechtlich festgestellt"
      qualifies refs
  | .fromObjectClassification facts =>
    if facts.subject != item then .fact "Verbrauchbarkeitsprüfung muss genau den betroffenen Gegenstand bezeichnen" .unknown refs
    else .any (((Objects.classify facts).filter fun f => f.outcome == .consumable).map Branch.guard)

structure OrdinaryPerformance where
  right : String
  item : String
  debtor : String
  recipient : String
  delivered : Occurrence
  properPerformanceOnClaim : Evidence := .unknown
  consumableUnder92 : Consumption := .assessed .unknown
  valueRetention : Option ValueRetention := none
  deriving Repr

def ordinaryPaymentRules (s : Scope) (p : OrdinaryPerformance) : List (Branch String) :=
  let refs := [subrogatedObjectSource]
  let tagged := [consumablePaymentSource]
  let base := Guard.all [s.activePriorTo p.delivered refs, s.ordinaryRegime refs,
    s.debtorGuard p.debtor, .check "Leistungsgegenstand, bezahlte Forderung und empfangender Nießbraucher sind konkret bezeichnet"
      (!p.item.isEmpty && p.right == s.right && p.recipient == s.beneficiary),
    observed p.delivered s.asOf "Tatsächliche Leistung des Verpflichteten an den Nießbraucher" refs,
    .fact "Der Vorgang ist eine rechtlich zugeordnete Leistung auf die Forderung"
      p.properPerformanceOnClaim refs]
  let consumable := p.consumableUnder92.guard p.item tagged
  let special := Guard.all [base, consumable]
  [branch s "1075-creditor-title-and-usufruct-on-item" refs
      s!"{s.creditor} erwirbt den geleisteten Gegenstand und {s.beneficiary} daran den Nießbrauch."
      (.all [base, .deny consumable]) (some p.delivered.atTime) p.item,
   branch s "1075-holder-acquires-consumable" tagged
      s!"{s.beneficiary} erwirbt die geleistete verbrauchbare Sache. § 1067 gilt für die Folgefragen entsprechend."
      special (some p.delivered.atTime) p.item] ++
    match p.valueRetention with
    | some facts => valueRetentionRules s facts p.item special tagged "1075-1067"
    | none => []

private def Scope.interestConditions (s : Scope) (refs : List String) : Guard :=
  .all [s.claimKind refs, s.interestBearing [interestRegimeSource],
    .check "Für die gemeinschaftlichen Befugnisse sind Gläubiger und Nießbraucher als zwei Parteien bezeichnet"
      (s.creditor != s.beneficiary)]

private def Scope.interestRegime (s : Scope) (atTime : Tick) (refs : List String) : Guard :=
  .all [s.activeAt atTime refs, s.interestConditions refs]

def interestRegimeRule (s : Scope) : Branch String :=
  let refs := [interestRegimeSource]
  branch s "1076-interest-regime-applies" refs
    "Für die auf Zinsen ausstehende Forderung sind insbesondere gemeinschaftliche Kapitalzahlung, Kündigung, Mitwirkung und Wiederanlage zu prüfen."
    (s.interestRegime s.asOf refs)

def groundChargesRule (s : Scope) : Branch String :=
  let refs := [lienAnalogySource]
  branch s "1080-corresponding-rules-for-charge" refs
    "Auf den Nießbrauch an der bezeichneten Grund- oder Rentenschuld gelten die Forderungsnießbrauchsregeln entsprechend."
    (.all [s.activeAt s.asOf refs,
      .fact "Belastetes Recht ist eine bestimmte Grundschuld oder Rentenschuld" (match s.kind with
        | .groundCharge _ | .annuityCharge _ => .yes | .unknown => .unknown | .disputed => .disputed | _ => .no) refs])

inductive PaymentPart where
  | principal | interest | other | unknown | disputed
  deriving Repr

def PaymentPart.capital : PaymentPart → Evidence
  | .principal => .yes | .interest | .other => .no | .unknown => .unknown | .disputed => .disputed

inductive CapitalRoute where
  | jointPayment | jointDeposit | unknown | disputed
  deriving Repr

structure CapitalReceipt where
  fund : String
  right : String
  amountCent : Option Nat := none
  occasion : Occurrence
  deriving Repr

structure CapitalPayment where
  received : CapitalReceipt
  part : PaymentPart
  route : CapitalRoute
  paidBy : String
  forCreditors : List String
  legallyEffectiveApplication : Evidence := .unknown
  deriving Repr

private def bothParties (s : Scope) (names : List String) : Guard :=
  .check "Vorgang umfasst den Gläubiger und den Nießbraucher als zwei verschiedene beteiligte Personen"
    (s.creditor != s.beneficiary &&
      (names == [s.creditor, s.beneficiary] || names == [s.beneficiary, s.creditor]))

private def CapitalPayment.collection (s : Scope) (p : CapitalPayment) : Guard :=
  let refs := [jointPaymentSource]
  .all [s.activePriorTo p.received.occasion refs, s.interestConditions refs, s.debtorGuard p.paidBy,
    .check "Kapitalvorgang und zugrunde liegende Forderung sind genau bezeichnet"
      (!p.received.fund.isEmpty && p.received.right == s.right),
    observed p.received.occasion s.asOf "Kapitalleistung oder Hinterlegung zugunsten beider Beteiligten" refs,
    .fact "Leistung betrifft das Kapital der Forderung" p.part.capital refs,
    bothParties s p.forCreditors,
    .fact "Bezeichneter Vorgang ist eine hinreichende gemeinschaftliche Leistung oder Hinterlegung für beide"
      p.legallyEffectiveApplication refs]

def jointPaymentRules (s : Scope) (requester : String) (p : CapitalPayment) : List (Branch String) :=
  let refs := [jointPaymentSource]
  let role := Guard.all [s.interestRegime s.asOf refs, s.debtorGuard s.obligor, s.partyGuard requester]
  let payment := p.collection s
  let route (requested : CapitalRoute) := Guard.fact "Der dargestellte Leistungsweg ist konkret festgestellt" (match p.route, requested with
    | .jointPayment, .jointPayment | .jointDeposit, .jointDeposit => .yes
    | .unknown, _ => .unknown | .disputed, _ => .disputed | _, _ => .no) refs
  [branch s "1077-debtor-must-pay-principal-jointly" refs
      "Der Schuldner kann das Kapital nur gemeinschaftlich an Gläubiger und Nießbraucher zahlen."
      (.all [s.interestRegime s.asOf refs, s.debtorGuard s.obligor]),
   branch s "1077-either-may-demand-joint-payment" [paymentDemandSource]
      s!"{requester} kann gemeinschaftliche Zahlung an beide Beteiligten verlangen."
      role,
   branch s "1077-either-may-demand-joint-deposit" [depositDemandSource]
      s!"{requester} kann anstelle der Zahlung Hinterlegung für beide Beteiligten verlangen."
      role,
   branch s "1077-actual-principal-payment-to-both" refs
      "Die konkret bezeichnete Kapitalzahlung an Gläubiger und Nießbraucher gemeinschaftlich ist belegt."
      (.all [payment, route .jointPayment]) (some p.received.occasion.atTime) p.received.fund,
   branch s "1077-actual-deposit-for-both" [depositDemandSource]
      "Eine rechtlich hinreichende Hinterlegung dieses Kapitals für beide Beteiligten ist belegt."
      (.all [payment, route .jointDeposit]) (some p.received.occasion.atTime) p.received.fund]

structure JointDeclaration where
  right : String
  recipient : String
  signers : List String
  delivered : Occurrence
  jointDeclarationOtherwiseEffective : Evidence := .unknown
  deriving Repr

structure DebtorDeclaration where
  right : String
  notice : String
  byDebtor : String
  creditorRecipient : String
  beneficiaryRecipient : String
  receivedByCreditor : Occurrence
  receivedByBeneficiary : Occurrence
  relatesToSameEffectiveNotice : Evidence := .unknown
  deriving Repr

def jointCancellationRules (s : Scope) (request : JointDeclaration) (response : DebtorDeclaration) : List (Branch String) :=
  let jointRefs := [jointNoticeSource]
  let debtorRefs := [debtorNoticeSource]
  let lastReceipt := max response.receivedByBeneficiary.atTime response.receivedByCreditor.atTime
  [branch s "1077-creditor-side-cancels-jointly" jointRefs
      "Gläubiger und Nießbraucher können im Sonderregime nur gemeinschaftlich kündigen."
      (.all [s.interestRegime s.asOf jointRefs, s.debtorGuard s.obligor]),
   branch s "1077-verified-joint-creditor-cancellation" jointRefs
      "Die konkret geprüfte Kündigung wurde von beiden erforderlichen Parteien gemeinschaftlich erklärt."
      (.all [s.activePriorTo request.delivered jointRefs, s.interestConditions jointRefs,
        .check "Die gemeinschaftliche Erklärung wurde an den Verpflichteten des bezeichneten Rechts gerichtet"
          (request.right == s.right && request.recipient == s.obligor && !request.recipient.isEmpty),
        bothParties s request.signers,
        observed request.delivered s.asOf "Rechtlich gemeinschaftlich erklärte Kündigung" jointRefs,
        .fact "Gemeinschaftliche Erklärung ist im Übrigen rechtlich wirksam" request.jointDeclarationOtherwiseEffective jointRefs])
      (some request.delivered.atTime),
   branch s "1077-debtor-cancels-effectively-to-both" debtorRefs
      "Die Kündigung des Schuldners erfüllt mit der zweiten Erklärung das Empfängererfordernis für beide Parteien."
      (.all [s.interestRegime lastReceipt debtorRefs, s.debtorGuard response.byDebtor,
        .check "Erklärungen betreffen dieselbe Kündigung und dieselbe Forderung und sind an beide Richtigen gerichtet"
          (!response.notice.isEmpty && response.right == s.right && response.creditorRecipient == s.creditor &&
            response.beneficiaryRecipient == s.beneficiary),
        observed response.receivedByCreditor s.asOf "Kündigung wurde dem Gläubiger gegenüber erklärt" debtorRefs,
        observed response.receivedByBeneficiary s.asOf "Kündigung wurde dem Nießbraucher gegenüber erklärt" debtorRefs,
        .fact "Beide wirksamen Erklärungen sind rechtlich derselben Schuldnerkündigung zuzuordnen"
          response.relatesToSameEffectiveNotice debtorRefs]) (some lastReceipt)]

structure CollectionCooperation where
  right : String
  requester : String
  considered : Occurrence
  claimDue : Evidence := .unknown
  maturityDependsOnCancellation : Evidence := .unknown
  securityOfClaimAtRisk : Evidence := .unknown
  collectionPrudentBecauseOfRisk : Evidence := .unknown
  deriving Repr

def cooperationRules (s : Scope) (f : CollectionCooperation) : List (Branch String) :=
  let refs := [assistanceSource, assistanceBeforeDueSource]
  let common := Guard.all [s.interestRegime f.considered.atTime refs,
    .check "Mitwirkung betrifft die konkret bezeichnete Forderung" (f.right == s.right),
    observed f.considered s.asOf "Beurteilter Zeitpunkt der Mitwirkung" refs]
  [branch s "1078-parties-must-cooperate-when-due" [assistanceSource]
      "Gläubiger und Nießbraucher sind einander bei Fälligkeit zur Mitwirkung an der Einziehung verpflichtet."
      (.all [common, .fact "Die Forderung ist fällig" f.claimDue [assistanceSource]]) (some f.considered.atTime),
   branch s "1078-may-demand-cancellation-cooperation" [assistanceBeforeDueSource]
      s!"{f.requester} kann Mitwirkung an der für die Einziehung benötigten Kündigung verlangen."
      (.all [common, s.partyGuard f.requester,
        .deny (.fact "Die Forderung ist bereits fällig" f.claimDue [assistanceBeforeDueSource]),
        .fact "Fälligkeit hängt von der Kündigung ab" f.maturityDependsOnCancellation [assistanceBeforeDueSource],
        .fact "Sicherheit der Forderung ist konkret gefährdet" f.securityOfClaimAtRisk [assistanceBeforeDueSource],
        .fact "Einziehung ist wegen dieser Gefahr nach ordnungsmäßiger Vermögensverwaltung geboten"
          f.collectionPrudentBecauseOfRisk [assistanceBeforeDueSource]]) (some f.considered.atTime)]

structure Investment where
  capitalId : String
  capitalAmountCent : Option Nat := none
  choiceBy : String
  method : String
  newAsset : String
  qualificationUnder240aRules : Evidence := .unknown
  invested : Record Occurrence := {}
  newUsufruct : String := ""
  newUsufructAsset : String := ""
  newUsufructHolder : String := ""
  regranted : Record Occurrence := {}
  sameLegalCompletion : Evidence := .unknown
  deriving Repr

private def reinvestmentRules (s : Scope) (capital : CapitalReceipt) (plan : Investment) (origin : Guard)
    (refs : List String) : List (Branch String) :=
  let duty := Guard.all [origin,
    .check "Anlagevorgang betrifft genau das eingezogene Kapital"
      (capital.fund == plan.capitalId && capital.right == s.right && !capital.fund.isEmpty),
    .check "Die Beteiligten stehen einander in der Anlagepflicht gegenüber" (s.creditor != s.beneficiary)]
  let choice := Guard.all [duty,
    .check "Der Nießbraucher hat eine konkrete Anlegungsart bestimmt"
      (!plan.method.isEmpty && plan.choiceBy == s.beneficiary),
    .fact "Die gewählte Art entspricht der in der Lage einschlägigen Regelung nach § 240a"
      plan.qualificationUnder240aRules refs]
  let amount := match capital.amountCent, plan.capitalAmountCent with
    | some received, some used => .check "Nachweis der geprüften vollständigen Wiederanlage dieses Kapitals"
        (0 < received && received == used)
    | _, _ => .fact "Umfang des tatsächlich eingezogenen und angelegten Kapitals ist offen" .unknown refs
  let performance := Guard.all [choice, amount,
    .check "Neuer Nießbrauch ist an genau der neuen Anlage und für den bisherigen Nießbraucher bestellt"
      (!plan.newAsset.isEmpty && !plan.newUsufruct.isEmpty && plan.newUsufruct != s.usufruct &&
        plan.newAsset == plan.newUsufructAsset &&
        plan.newUsufructHolder == s.beneficiary),
    plan.invested.guard "Wirksame Wiederanlage" refs fun invested => .all [
      observed invested s.asOf "Kapital ist tatsächlich angelegt" refs,
      .check "Die Anlage betrifft vorher eingezogenes Kapital" (capital.occasion.atTime ≤ invested.atTime),
      plan.regranted.guard "Gleichzeitige Bestellung an der neuen Anlage" refs fun granted => .all [
        observed granted s.asOf "Neuer Nießbrauch ist rechtswirksam bestellt" refs,
        .check "Wirksame Anlage und Bestellung sind zeitgleich" (invested.atTime == granted.atTime),
        .fact "Beide Vorgänge wurden in der geprüften Rechtsgestaltung gemeinsam wirksam" plan.sameLegalCompletion refs]]]
  [branch s "1079-reinvestment-cooperation-duty" refs
      "Gläubiger und Nießbraucher müssen an der vorschriftsmäßigen Anlegung mit gleichzeitiger Bestellung des Nießbrauchs mitwirken."
      duty (some capital.occasion.atTime) capital.fund,
   branch s "1079-beneficiary-chooses-method" (choosesInvestmentSource :: refs)
      s!"Die Art der Anlegung dieses Kapitals bestimmt {s.beneficiary}."
      duty (some capital.occasion.atTime) capital.fund,
   branch s "1079-selected-method-qualifies" (choosesInvestmentSource :: refs)
      "Die vom Nießbraucher bestimmte Anlegungsart ist in dieser konkreten Lage rechtlich qualifiziert."
      choice (subject := capital.fund),
   branch s "1079-invested-with-concurrent-usufruct" refs
      "Die ordnungsgemäße Wiederanlage und die gleichzeitige Bestellung an derselben Anlage sind belegt."
      performance (plan.invested.selected.map (·.atTime)) capital.fund]

def interestInvestmentRules (s : Scope) (paid : CapitalPayment) (plan : Investment) : List (Branch String) :=
  let refs := [investCapitalSource]
  let paidToBoth := Guard.all [paid.collection s,
    .fact "Das Kapital ist tatsächlich eingezogen" (match paid.route with
      | .jointPayment => .yes | .jointDeposit => .no | .unknown => .unknown | .disputed => .disputed) refs]
  reinvestmentRules s paid.received plan paidToBoth refs

inductive PaperKind where
  | bearer | order (blankEndorsed : Evidence) | outside | unknown | disputed
  deriving Repr

def PaperKind.qualifies : PaperKind → Evidence
  | .bearer => .yes | .order blankEndorsed => blankEndorsed
  | .outside => .no | .unknown => .unknown | .disputed => .disputed

structure Paper where
  instrument : String
  embodiesRight : String
  owner : String
  kind : PaperKind
  ownershipRoleEstablished : Evidence := .unknown
  consumption : Consumption := .assessed .unknown
  deriving Repr

private def Paper.subjectGuard (s : Scope) (p : Paper) (refs : List String) : Guard := .all [s.identity refs,
  .check "Papier verkörpert das bezeichnete Recht; sein Eigentümer ist eindeutig zugeordnet"
    (!p.instrument.isEmpty && p.embodiesRight == s.right && p.owner == s.creditor),
  .fact "Das Papier ist Inhaberpapier oder Orderpapier mit Blankoindossament" p.kind.qualifies refs,
  .fact "Eigentum am Papier und Zuordnung der Rollen sind für die konkrete Frage belegt"
    p.ownershipRoleEstablished refs]

private def Paper.regularKind (s : Scope) (p : Paper) (refs : List String) : Guard := .all [
  p.subjectGuard s refs,
  .check "Bei gemeinsamem Papierbesitz sind Eigentümer und Berechtigter die beiden Parteien" (s.creditor != s.beneficiary),
  .deny (p.consumption.guard p.instrument [consumablePaperSource])]

private def Paper.regularAt (s : Scope) (p : Paper) (atTime : Tick) (refs : List String) : Guard :=
  .all [s.activeAt atTime refs, p.regularKind s refs]

inductive CouponKind where
  | interest | annuity | profitShare | outside | unknown | disputed
  deriving Repr

def CouponKind.qualifies : CouponKind → Evidence
  | .interest | .annuity | .profitShare => .yes
  | .outside => .no | .unknown => .unknown | .disputed => .disputed

structure PaperItem where
  id : String
  belongsTo : String
  attachedToInstrument : Evidence := .unknown
  deriving Repr

private def PaperItem.related (paper : Paper) (item : PaperItem) (refs : List String) : Guard := .all [
  .check "Bezeichneter Schein gehört zur Prüfung desselben Papiers"
    (!item.id.isEmpty && item.id != paper.instrument && item.belongsTo == paper.instrument),
  .fact "Der Schein ist rechtlich diesem Papier zugeordnet" item.attachedToInstrument refs]

structure PaperHoldings where
  renewal : Option PaperItem := none
  coupon : Option (CouponKind × PaperItem) := none
  deriving Repr

def paperPossessionRules (s : Scope) (paper : Paper) (p : PaperHoldings) : List (Branch String) :=
  let refs := [jointPaperSource]
  let standard := paper.regularAt s s.asOf refs
  let renewed := match p.renewal with
    | none => []
    | some item => [branch s "1081-joint-possession-renewal" refs
        "Der Besitz des zugehörigen Erneuerungsscheins steht Eigentümer und Nießbraucher gemeinschaftlich zu."
        (.all [standard, item.related paper refs]) (subject := item.id)]
  let benefit := match p.coupon with
    | none => []
    | some (kind, item) => [branch s "1081-beneficiary-possesses-coupon" [couponSource]
        "Der Besitz des genau zugehörigen Zins-, Renten- oder Gewinnanteilscheins steht dem Nießbraucher zu."
        (.all [standard, item.related paper [couponSource],
          .fact "Bezeichneter Schein fällt unter die ausdrücklich genannten Nutzungsrechte" kind.qualifies [couponSource]])
        (subject := item.id)]
  [branch s "1081-joint-possession-paper" refs
      "Der Besitz des Papiers gebührt dessen Eigentümer und dem Nießbraucher gemeinschaftlich."
      standard (subject := paper.instrument)] ++ renewed ++ benefit

structure CoPossession where
  instrument : String
  parties : List String
  establishment : Occurrence
  effectiveCoPossession : Evidence := .unknown
  deriving Repr

def coPossessionSuffices (s : Scope) (paper : Paper) (c : CoPossession) : Branch String :=
  let refs := [deliverySubstituteSource]
  branch s "1081-co-possession-satisfies-physical-transfer-element" refs
    "Die Einräumung des Mitbesitzes erfüllt das Übergabeelement der geprüften Nießbrauchsbestellung."
    (.all [paper.subjectGuard s refs, .deny (paper.consumption.guard paper.instrument [consumablePaperSource]),
      .check "Mitbesitz betrifft dieses Papier" (c.instrument == paper.instrument), bothParties s c.parties,
      observed c.establishment s.asOf "Einräumung des Mitbesitzes am bezeichneten Papier" refs,
      .fact "Der erforderliche Mitbesitz ist rechtlich wirksam eingeräumt" c.effectiveCoPossession refs])
    (some c.establishment.atTime) paper.instrument

structure PaperDeposit where
  instrument : String
  paperNeedsRenewalSlip : Evidence := .unknown
  requester : String
  requested : Occurrence
  renewal : Option PaperItem := none
  actualDeposit : Record Occurrence := {}
  competentDepositOffice : Evidence := .unknown
  placedDocumentsMatchRequest : Evidence := .unknown
  jointReleaseAuthorizedFor : List String := []
  jointReleaseOnly : Evidence := .unknown
  deriving Repr

def paperDepositRules (s : Scope) (paper : Paper) (d : PaperDeposit) : List (Branch String) :=
  let refs := [depositDocumentSource]
  let request := Guard.all [paper.regularAt s d.requested.atTime refs, s.partyGuard d.requester,
    .check "Hinterlegungsverlangen betrifft dieses Papier" (d.instrument == paper.instrument),
    observed d.requested s.asOf "Berechtigtes Verlangen nach Hinterlegung" refs]
  let slip := Guard.fact "Das Papier hat einen zu hinterlegenden Erneuerungsschein" d.paperNeedsRenewalSlip refs
  let documents := Guard.any [.deny slip, .all [slip, match d.renewal with
    | some item => item.related paper refs
    | none => .fact "Zugehöriger Erneuerungsschein ist konkret zu bezeichnen" .unknown refs]]
  let deposit := Guard.all [request, documents, .fact "Zuständige Hinterlegungsstelle ist festgestellt" d.competentDepositOffice refs,
    .fact "Tatsächlich hinterlegte Urkunden entsprechen der geschuldeten Hinterlegung" d.placedDocumentsMatchRequest refs,
    bothParties s d.jointReleaseAuthorizedFor,
    .fact "Herausgabe kann ausschließlich von beiden gemeinsam verlangt werden" d.jointReleaseOnly refs,
    d.actualDeposit.guard "Tatsächlich bewirkte Hinterlegung" refs fun e => .all [
      paper.regularAt s e.atTime refs,
      observed e s.asOf "Papier wurde hinterlegt" refs,
      .check "Hinterlegung ist nach dem konkreten Verlangen belegt" (d.requested.atTime ≤ e.atTime)]]
  [branch s "1082-request-triggers-paper-deposit" refs
      "Auf das Verlangen sind das Papier und der zugehörige Erneuerungsschein bei der Hinterlegungsstelle mit gemeinschaftlicher Herausgabe zu hinterlegen."
      request (some d.requested.atTime) paper.instrument,
   branch s "1082-deposit-effected-with-joint-release" refs
      "Die bezeichnete Hinterlegung mit an beide Parteien gemeinsam gebundenem Herausgaberecht ist tatsächlich belegt."
      deposit (d.actualDeposit.selected.map (·.atTime)) paper.instrument]

inductive PaperActivity where
  | collectMaturedCapital (isDue : Evidence)
  | obtainNewCoupons (kind : CouponKind) (neededForThisPaper : Evidence)
  | otherAdministration (requiredByPrudentManagement : Evidence)
  | unknown | disputed
  deriving Repr

structure PaperCooperation where
  instrument : String
  measure : String
  reviewed : Occurrence
  kind : PaperActivity
  deriving Repr

def paperCooperationRule (s : Scope) (paper : Paper) (f : PaperCooperation) : Branch String :=
  let refs := [paperAssistanceSource]
  let need := match f.kind with
    | .collectMaturedCapital due => Guard.fact "Das einziehbare Kapital ist fällig" due refs
    | .obtainNewCoupons kind needed => .all [.fact "Zins-, Renten- oder Gewinnanteilschein" kind.qualifies refs,
        .fact "Der neu zu beschaffende Schein betrifft dieses Papier" needed refs]
    | .otherAdministration necessary => .fact "Maßnahme ist zur ordnungsmäßigen Vermögensverwaltung erforderlich"
        necessary refs
    | .unknown => .fact "Einordnung der Verwaltungshandlung fehlt" .unknown refs
    | .disputed => .fact "Einordnung der Verwaltungshandlung streitig" .disputed refs
  branch s "1083-parties-must-cooperate-on-paper" refs
    s!"Nießbraucher und Eigentümer des Papiers sind einander zur bezeichneten Maßnahme {f.measure} verpflichtet."
    (.all [paper.regularAt s f.reviewed.atTime refs,
      .check "Maßnahme ist bezeichnet und betrifft dieses Papier" (!f.measure.isEmpty && f.instrument == paper.instrument),
      observed f.reviewed s.asOf "Beurteilter Zeitpunkt der Papierverwaltung" refs, need])
    (some f.reviewed.atTime) paper.instrument

inductive RedemptionPremium where
  | paid (cent : Nat) (belongsToRedemption : Evidence)
  | none | unknown | disputed
  deriving Repr

structure Redemption where
  instrument : String
  capital : CapitalReceipt
  redeemingDebtor : String
  validRedemption : Evidence := .unknown
  premium : RedemptionPremium := .unknown
  deriving Repr

def paperRedemptionRules (s : Scope) (paper : Paper) (f : Redemption) (plan : Investment) : List (Branch String) :=
  let refs := [redemptionSource]
  let premiumRefs := [premiumSource]
  let base := Guard.all [s.activePriorTo f.capital.occasion refs, paper.regularKind s refs,
    .check "Einlösung, Einlösungsbetrag und das verkörperte Recht sind genau zugeordnet"
      (f.instrument == paper.instrument && !f.capital.fund.isEmpty && f.capital.right == s.right),
    s.debtorGuard f.redeemingDebtor,
    observed f.capital.occasion s.asOf "Einlösung des Papiers und Einziehung des Kapitals" refs,
    .fact "Das Papier ist in diesem Vorgang rechtlich wirksam eingelöst worden" f.validRedemption refs]
  let premium := match f.premium with
    | .paid cent qualifies => Guard.all [.check "Gezahlte Prämie hat einen positiven Betrag" (0 < cent),
        .fact "Gezahlte Prämie gehört zur konkreten Einlösung dieses Papiers" qualifies premiumRefs]
    | .none => Guard.bottom
    | .unknown => .fact "Ob eine Prämie bei Einlösung gezahlt wurde, ist offen" .unknown premiumRefs
    | .disputed => .fact "Ob eine Prämie bei Einlösung gezahlt wurde, ist streitig" .disputed premiumRefs
  let capital := { f.capital with amountCent := match f.premium, f.capital.amountCent with
    | .paid extra .yes, some nominal => some (nominal + extra)
    | .none, nominal | .paid _ .no, nominal => nominal
    | _, _ => none }
  [branch s "1083-1079-applies-to-redemption" refs
      "Bei der Einlösung des Papiers gelten die Pflichten zur Wiederanlage mit gleichzeitiger Nießbrauchsbestellung."
      base (some capital.occasion.atTime) paper.instrument,
   branch s "1083-redemption-premium-is-capital" premiumRefs
      "Die bei Einlösung des Papiers gezahlte Prämie gilt als Teil des Kapitals."
      (.all [base, premium]) (some capital.occasion.atTime) paper.instrument] ++
    reinvestmentRules s capital plan base (investCapitalSource :: refs)

def consumablePaperRules (s : Scope) (paper : Paper) (value : Option ValueRetention) : List (Branch String) :=
  let refs := [consumablePaperSource]
  let base := Guard.all [s.constitutedAt s.asOf refs, paper.subjectGuard s refs,
    paper.consumption.guard paper.instrument refs]
  [branch s "1084-section-1067-instead-of-paper-rules" refs
      s!"Für dieses verbrauchbare Papier gilt § 1067. {s.beneficiary} wird mit der rechtswirksamen Bestellung Eigentümer des Papiers."
      base (s.established.selected.map (·.atTime)) paper.instrument] ++
    match value with
    | none => []
    | some facts => valueRetentionRules s facts paper.instrument base refs "1084-1067"

private def has (rules : List (Branch String)) (id : String) : Bool :=
  rules.any fun b => b.id == id && b.supported

private def openBy (rules : List (Branch String)) (id : String) : Bool :=
  rules.any fun b => b.id == id && !b.supported && !(b.guard.established false)

private def supportedAt (rules : List (Branch String)) (id : String) (atTime : Tick) : Bool :=
  rules.any fun b => b.id == id && b.supported && b.eventAt == some atTime

private def occurrence (id : String) (atTime : Tick) : Occurrence := ⟨id, atTime, .yes⟩
private def closed (value : α) : Record α := ⟨some value, .yes⟩
private def absent : Record α := { closed := .yes }

private def loan : Scope :=
  ⟨"N-F", "Forderung F", "Ada", "Bert", "Besteller C", "Dora", .claim .no, 100, .yes, .yes, .yes,
    closed (occurrence "Bestellung des Rechtsnießbrauchs" 10), absent⟩
private def interestLoan : Scope := { loan with kind := .claim .yes }
private def paperScope : Scope := { loan with usufruct := "N-P", right := "Wertpapierrecht P", kind := .paper }
private def adaptation : ObjectAnalogy := ⟨loan.right, "§ 1034 BGB", .yes, .no⟩
private def setup : Constitution := ⟨loan.right, loan.beneficiary, loan.originalGrantor,
  occurrence "Vollzug der Bestellung" 10, .permitted, "Vertrag entsprechend § 398 BGB", .yes, .yes, .yes⟩
private def debtorRelation : DebtorRelation := ⟨loan.obligor, loan.right, "§ 404 BGB", .yes, .yes⟩
private def alreadyDefended : DebtorDefense404 := ⟨debtorRelation, "Einwendung E", occurrence "Einwendung begründet" 5, .yes⟩

private def appointment : CourtAction := ⟨"Anordnung A", loan.right, loan.usufruct, "Verwaltung V", "Verwalter W",
  .appointed, occurrence "Gerichtliche Übertragung" 20, .yes⟩
private def told : CourtActionNotice := ⟨appointment.id, loan.obligor, occurrence "Zustellung an Verpflichtete" 35, .yes⟩
private def learned : CourtActionNotice := { told with event := occurrence "Tatsächliche Kenntnis" 30 }
private def administration : AdministrationNotice := ⟨appointment, .yes, closed learned, closed told⟩
private def liftingAction : CourtAction := { appointment with
  id := "Aufhebung B", kind := .lifted, action := occurrence "Aufhebung der Verwaltung" 55 }
private def lifted : AdministrationNotice := ⟨liftingAction, .yes, absent,
  closed ⟨liftingAction.id, loan.obligor, occurrence "Aufhebung zugestellt" 62, .yes⟩⟩
private def endedLoan : Scope := { loan with ends := closed ⟨loan.usufruct, loan.right, occurrence "Erlöschen F" 50, .yes⟩ }

private def underlyingConsent : Consent := ⟨"Erlass E", loan.usufruct, loan.beneficiary,
  .beneficiaryOfAction loan.obligor, occurrence "Zustimmung erklärt" 43, .yes⟩
private def release : UnderlyingDisposition := ⟨"Erlass E", loan.right, .release,
  occurrence "Erlass vereinbart" 40, loan.obligor, .yes, .yes, closed underlyingConsent⟩
private def merge : Consolidation := ⟨loan.usufruct, loan.right, loan.beneficiary, occurrence "Vereinigung" 45, .yes, .no⟩
private def waive : Renunciation := ⟨loan.usufruct, loan.right, loan.beneficiary, loan.originalGrantor,
  occurrence "Verzicht beim Besteller erklärt" 45, .yes⟩
private def individual : AnnuityService := ⟨"Einzelleistung L", loan.right, loan.obligor,
  occurrence "Einzelleistung fällig" 45, .yes⟩

private def collection : CollectionQuestion := ⟨loan.right, loan.beneficiary, occurrence "Einziehung geprüft" 32, .yes, .no⟩
private def otherDisposition : CollectionQuestion := { collection with
  evaluatedAt := occurrence "Andere Verfügung geprüft" 35, makesOtherDisposition := .yes }
private def machinery : OrdinaryPerformance := ⟨loan.right, "Gerät G", loan.obligor, loan.beneficiary,
  occurrence "Sachleistung empfangen" 30, .yes, .assessed .no, none⟩
private def replacement : ValueRetention := ⟨"Ersatznießbrauch", "Vorrat M", .yes, machinery.delivered,
  some 30, some 8000, closed ⟨"Ersatznießbrauch", "Vorrat M", occurrence "Ende des Ersatznießbrauchs" 90, .yes⟩,
  loan.originalGrantor, .yes⟩
private def consumablePayment : OrdinaryPerformance := { machinery with
  item := "Vorrat M", consumableUnder92 := .fromObjectClassification {
    subject := "Vorrat M", kind := .corporeal, excludedByAnotherClassificationRule := .no, movable := .yes,
    ordinaryUseConsumes := .yes }, valueRetention := some replacement }

private def paidPrincipal : CapitalPayment := ⟨⟨"Kapital K", loan.right, some 10000, occurrence "Kapital empfangen" 50⟩,
  .principal, .jointPayment, loan.obligor, [loan.creditor, loan.beneficiary], .yes⟩
private def deposited : CapitalPayment := { paidPrincipal with route := .jointDeposit }
private def givenTogether : JointDeclaration := ⟨loan.right, loan.obligor, [loan.beneficiary, loan.creditor],
  occurrence "Gemeinsame Kündigung zugegangen" 40, .yes⟩
private def debtorTermination : DebtorDeclaration := ⟨loan.right, "Schuldnerkündigung K", loan.obligor,
  loan.creditor, loan.beneficiary, occurrence "Kündigung dem Gläubiger erklärt" 30,
  occurrence "Kündigung dem Nießbraucher erklärt" 37, .yes⟩
private def cooperate : CollectionCooperation := ⟨loan.right, "Bert", occurrence "Mitwirkung beurteilt" 48, .yes, .yes, .yes, .yes⟩
private def reinvest : Investment := {
  capitalId := paidPrincipal.received.fund
  capitalAmountCent := some 10000
  choiceBy := loan.beneficiary
  method := "Für den Fall aufsichtlich zugelassene Anlage"
  newAsset := "Ersatzanlage A"
  qualificationUnder240aRules := .yes
  invested := closed (occurrence "Kapital in Anlage eingebracht" 60)
  newUsufruct := "Nießbrauch an Anlage A"
  newUsufructAsset := "Ersatzanlage A"
  newUsufructHolder := loan.beneficiary
  regranted := closed (occurrence "Gleichzeitige Bestellung an Anlage A" 60)
  sameLegalCompletion := .yes }

private def bearer : Paper := ⟨"Papier P", paperScope.right, paperScope.creditor, .bearer, .yes, .assessed .no⟩
private def renewal : PaperItem := ⟨"Erneuerungsschein E", bearer.instrument, .yes⟩
private def coupon : PaperItem := ⟨"Gewinnanteilschein G", bearer.instrument, .yes⟩
private def holdings : PaperHoldings := ⟨some renewal, some (.profitShare, coupon)⟩
private def coPossession : CoPossession := ⟨bearer.instrument, [paperScope.beneficiary, paperScope.creditor],
  occurrence "Mitbesitz eingeräumt" 10, .yes⟩
private def depositPaper : PaperDeposit := ⟨bearer.instrument, .yes, paperScope.creditor,
  occurrence "Hinterlegung verlangt" 35, some renewal, closed (occurrence "Papier und Schein hinterlegt" 45),
  .yes, .yes, [paperScope.creditor, paperScope.beneficiary], .yes⟩
private def paperAssist : PaperCooperation := ⟨bearer.instrument, "Neuen Gewinnanteilschein beschaffen",
  occurrence "Verwaltungsmaßnahme fällig" 48, .obtainNewCoupons .profitShare .yes⟩
private def redemption : Redemption := ⟨bearer.instrument, ⟨"Einlösungskapital E", paperScope.right, some 10000,
  occurrence "Kapital bei Einlösung empfangen" 55⟩, paperScope.obligor, .yes, .paid 300 .yes⟩
private def paperPlan : Investment := { reinvest with capitalId := redemption.capital.fund, capitalAmountCent := some 10300 }
private def saleStock : Objects.Classification := {
  subject := bearer.instrument, kind := .corporeal, excludedByAnotherClassificationRule := .no, movable := .yes,
  ordinaryUseConsumes := .no, ordinaryUseSells := .no, partOfStockOrSimilarCollection := .yes, stockUseIndividualSales := .yes }
private def consumedPaper : Paper := { bearer with consumption := .fromObjectClassification saleStock }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem transferabilityMethodsAndSpecialNormTested :
    has (generalRules loan adaptation) "1068-right-can-be-object" = true ∧
    has (generalRules loan adaptation) "1068-corresponding-goods-rule" = true ∧
    has (generalRules loan { adaptation with specialRulesProvideOtherwise := .yes }) "1068-corresponding-goods-rule" = false ∧
    has (constitutionRules loan setup) "1069-constituted-by-transfer-method" = true ∧
    has (constitutionRules loan { setup with transferLimit := .claimNotAttachable }) "1069-constituted-by-transfer-method" = false ∧
    has (constitutionRules loan { setup with transferLimit := .contractedAssignmentBan }) "1069-untransferable-bars-constitution" = true ∧
    openBy (constitutionRules loan { setup with transferLimit := .unknown }) "1069-constituted-by-transfer-method" = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem debtorDefenceAndNoticeOfAdministrationHaveProperTimes :
    (debtorDefenseRule loan alreadyDefended).supported = true ∧
    (debtorDefenseRule loan { alreadyDefended with foundedAt := occurrence "Einwendung später" 18 }).supported = false ∧
    has (administrationNoticeRules { loan with asOf := 25 } administration) "1070-no-external-effect-before-communication" = true ∧
    supportedAt (administrationNoticeRules { loan with asOf := 32 } administration) "1070-administration-effective-through-knowledge" 30 = true ∧
    has (administrationNoticeRules { loan with asOf := 32 } administration) "1070-administration-effective-through-service" = false ∧
    supportedAt (administrationNoticeRules endedLoan lifted) "1070-administration-effective-through-service" 62 = true ∧
    openBy (administrationNoticeRules loan { administration with actualKnowledge := {}, servedNotice := absent })
      "1070-no-external-effect-before-communication" = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem consentAndTerminationOperateOnTheirOwnSubjects :
    has (dispositionRules { loan with asOf := 42 } release) "1071-consent-missing" = true ∧
    has (dispositionRules loan release) "1071-consent-recipient-and-irrevocability" = true ∧
    has (dispositionRules loan { release with consent := closed { underlyingConsent with recipient := .other } })
      "1071-required-consent-and-other-elements-met" = false ∧
    has (dispositionRules loan { release with consent := closed { underlyingConsent with recipient := .landRegistry "G" .yes } })
      "1071-876-registry-recipient" = true ∧
    has (dispositionRules loan { release with kind := .change .no }) "1071-nonimpairing-change" = true ∧
    has (mergerRules loan merge) "1072-merger-extinguishes-right-usufruct" = true ∧
    has (mergerRules loan { merge with legallyProtectedInterestInContinuation := .yes }) "1072-merger-extinguishes-right-usufruct" = false ∧
    has (mergerRules loan { merge with legallyProtectedInterestInContinuation := .yes }) "1072-merger-preserves-where-legal-interest" = true ∧
    (waiverRule loan waive).supported = true ∧ (waiverRule loan { waive with recipient := loan.obligor }).supported = false := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem ordinaryPaymentAndConsumablePerformanceAreSeparate :
    (individualServiceRule { loan with kind := .lifeAnnuity } individual).supported = true ∧
    (individualServiceRule loan individual).supported = false ∧
    has (collectionRules loan collection) "1074-holder-can-cancel-to-accelerate-maturity" = true ∧
    has (collectionRules interestLoan collection) "1074-holder-can-collect" = false ∧
    has (collectionRules loan otherDisposition) "1074-other-disposition-outside-holder-authority" = true ∧
    has (ordinaryPaymentRules loan machinery) "1075-creditor-title-and-usufruct-on-item" = true ∧
    has (ordinaryPaymentRules loan consumablePayment) "1075-holder-acquires-consumable" = true ∧
    has (ordinaryPaymentRules loan consumablePayment) "1075-creditor-title-and-usufruct-on-item" = false ∧
    has (ordinaryPaymentRules loan consumablePayment) "1075-1067-value-reimbursement" = true ∧
    has (ordinaryPaymentRules { loan with asOf := 70 } consumablePayment) "1075-1067-value-reimbursement" = false ∧
    has (ordinaryPaymentRules interestLoan machinery) "1075-creditor-title-and-usufruct-on-item" = false := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem jointCapitalPaymentAndEachCancellationSideAreChecked :
    (interestRegimeRule interestLoan).supported = true ∧
    (groundChargesRule { loan with kind := .groundCharge .yes }).supported = true ∧
    (groundChargesRule { loan with kind := .annuityCharge .no }).supported = true ∧
    has (jointPaymentRules interestLoan loan.beneficiary paidPrincipal) "1077-actual-principal-payment-to-both" = true ∧
    has (jointPaymentRules interestLoan loan.creditor deposited) "1077-actual-deposit-for-both" = true ∧
    has (jointPaymentRules interestLoan loan.creditor { paidPrincipal with part := .interest }) "1077-actual-principal-payment-to-both" = false ∧
    has (jointPaymentRules interestLoan loan.creditor { paidPrincipal with forCreditors := [loan.beneficiary] }) "1077-actual-principal-payment-to-both" = false ∧
    has (jointCancellationRules interestLoan givenTogether debtorTermination) "1077-verified-joint-creditor-cancellation" = true ∧
    supportedAt (jointCancellationRules interestLoan givenTogether debtorTermination) "1077-debtor-cancels-effectively-to-both" 37 = true ∧
    has (jointCancellationRules interestLoan givenTogether { debtorTermination with beneficiaryRecipient := "Andere" })
      "1077-debtor-cancels-effectively-to-both" = false := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem cooperationAndActualConcurrentReinvestmentAreDistinct :
    has (cooperationRules interestLoan cooperate) "1078-parties-must-cooperate-when-due" = true ∧
    has (cooperationRules interestLoan { cooperate with claimDue := .no, securityOfClaimAtRisk := .no }) "1078-may-demand-cancellation-cooperation" = false ∧
    has (cooperationRules interestLoan { cooperate with claimDue := .no }) "1078-may-demand-cancellation-cooperation" = true ∧
    has (interestInvestmentRules interestLoan paidPrincipal reinvest) "1079-invested-with-concurrent-usufruct" = true ∧
    has (interestInvestmentRules interestLoan paidPrincipal { reinvest with regranted := closed (occurrence "Verspätet bestellt" 63) })
      "1079-invested-with-concurrent-usufruct" = false ∧
    has (interestInvestmentRules interestLoan paidPrincipal { reinvest with regranted := absent })
      "1079-reinvestment-cooperation-duty" = true ∧
    openBy (interestInvestmentRules interestLoan paidPrincipal { reinvest with qualificationUnder240aRules := .unknown })
      "1079-invested-with-concurrent-usufruct" = true ∧
    has (interestInvestmentRules interestLoan deposited reinvest) "1079-reinvestment-cooperation-duty" = false := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem paperPossessionCouponsAndConsumableExceptionAreDistinct :
    has (paperPossessionRules paperScope bearer holdings) "1081-joint-possession-paper" = true ∧
    has (paperPossessionRules paperScope bearer holdings) "1081-joint-possession-renewal" = true ∧
    has (paperPossessionRules paperScope bearer holdings) "1081-beneficiary-possesses-coupon" = true ∧
    has (paperPossessionRules paperScope { bearer with kind := .order .no } holdings) "1081-joint-possession-paper" = false ∧
    (coPossessionSuffices paperScope bearer coPossession).supported = true ∧
    (coPossessionSuffices { paperScope with beneficiary := paperScope.creditor } bearer
      { coPossession with parties := [paperScope.creditor, paperScope.creditor] }).guard.established false = true ∧
    has (paperDepositRules paperScope bearer depositPaper) "1082-deposit-effected-with-joint-release" = true ∧
    has (paperDepositRules paperScope bearer { depositPaper with jointReleaseOnly := .no })
      "1082-deposit-effected-with-joint-release" = false ∧
    has (paperPossessionRules paperScope consumedPaper holdings) "1081-joint-possession-paper" = false ∧
    has (consumablePaperRules paperScope consumedPaper none) "1084-section-1067-instead-of-paper-rules" = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem paperRedemptionPremiumCountsForReinvestment :
    (paperCooperationRule paperScope bearer paperAssist).supported = true ∧
    (paperCooperationRule paperScope bearer { paperAssist with kind := .collectMaturedCapital .no }).supported = false ∧
    has (paperRedemptionRules paperScope bearer redemption paperPlan) "1083-redemption-premium-is-capital" = true ∧
    has (paperRedemptionRules paperScope bearer redemption paperPlan) "1079-invested-with-concurrent-usufruct" = true ∧
    has (paperRedemptionRules paperScope bearer redemption { paperPlan with capitalAmountCent := some 10000 })
      "1079-invested-with-concurrent-usufruct" = false ∧
    openBy (paperRedemptionRules paperScope bearer { redemption with premium := .unknown } paperPlan)
      "1079-invested-with-concurrent-usufruct" = true := by decide

private def scopeWithEnd (s : Scope) (endEvent : Occurrence) : Scope :=
  { s with ends := closed ⟨s.usufruct, s.right, endEvent, .yes⟩ }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem terminalActsAreCheckedImmediatelyBeforeTheirEffect :
    (waiverRule (scopeWithEnd loan waive.declaration) waive).supported = true ∧
    !(waiverRule (scopeWithEnd loan (occurrence "Anderes gleichzeitiges Ende" 45)) waive).supported = true ∧
    !(waiverRule (scopeWithEnd loan (occurrence "Anderes gleichzeitiges Ende" 45)) waive).guard.established false = true ∧
    has (ordinaryPaymentRules (scopeWithEnd loan machinery.delivered) machinery) "1075-creditor-title-and-usufruct-on-item" = true ∧
    openBy (ordinaryPaymentRules (scopeWithEnd loan (occurrence "Anderes gleichzeitiges Ende" 30)) machinery)
      "1075-creditor-title-and-usufruct-on-item" = true ∧
    has (interestInvestmentRules (scopeWithEnd interestLoan paidPrincipal.received.occasion) paidPrincipal reinvest)
      "1079-invested-with-concurrent-usufruct" = true := by decide

private def demo (id description : String) (s : Scope) (findings : List (Branch String))
    (issues : List String := []) : PackageCase :=
  { id, description, findings, asOf := some s.asOf, issues }

def package : Package where
  id := "usufruct-of-rights"
  title := "Nießbrauch an Rechten nach §§ 1068–1084 BGB"
  cases := [
    demo "UR-1068-RIGHT-AND-ANALOGY" "Eine konkret zugeordnete Forderung soll Gegenstand des Nießbrauchs sein. Die genannte Sachnießbrauchsregel passt in der geprüften Reichweite." loan
      (generalRules loan adaptation),
    demo "UR-1068-SPECIAL-PROVISION" "Für die genau bezeichnete Rechtsfrage ist eine abweichende Sonderregel der §§ 1069–1084 festgestellt." loan
      (generalRules loan { adaptation with specialRulesProvideOtherwise := .yes }),
    demo "UR-1068-PRIORITY-OPEN" "Ob eine Sonderregel der §§ 1069–1084 der entsprechend zu prüfenden Sachvorschrift vorgeht, ist offen." loan
      (generalRules loan { adaptation with specialRulesProvideOtherwise := .unknown }),
    demo "UR-1069-TRANSFER-METHOD" "Eine übertragbare Forderung wird nach den entsprechend angewandten Erfordernissen der §§ 398 ff. mit einem Nießbrauch belastet." loan
      (constitutionRules loan setup),
    demo "UR-1069-CONTENT-BAR" "Die konkret betrachtete Leistung würde bei einem Wechsel der Leistungsberechtigung ihren Inhalt ändern. Die Forderung ist deshalb unübertragbar." loan
      (constitutionRules loan { setup with transferLimit := .changesClaimContent }),
    demo "UR-1069-ASSIGNMENT-BAR" "Ein wirksames Abtretungsverbot nach § 399 ist gesondert festgestellt." loan
      (constitutionRules loan { setup with transferLimit := .contractedAssignmentBan }),
    demo "UR-1069-NONATTACHABLE" "Der betrachtete Forderungsteil ist nicht der Pfändung unterworfen und rechtlich unübertragbar eingeordnet." loan
      (constitutionRules loan { setup with transferLimit := .claimNotAttachable }),
    demo "UR-1069-TRANSFERABILITY-OPEN" "Ob das bezeichnete Recht nach dem für diesen Fall einschlägigen Übertragungsregime übertragbar ist, bleibt offen." loan
      (constitutionRules loan { setup with transferLimit := .unknown }),
    demo "UR-1070-DEFENCE-BEFORE" "Die Einwendung des Schuldners gegen die Gläubigerseite ist bis zur Bestellung des Rechtsnießbrauchs begründet." loan
      [debtorAnalogy loan debtorRelation, debtorDefenseRule loan alreadyDefended],
    demo "UR-1070-DEFENCE-LATER" "Die geprüfte Einwendung wird erst nach Bestellung des Nießbrauchs begründet." loan
      [debtorAnalogy loan debtorRelation, debtorDefenseRule loan { alreadyDefended with foundedAt := occurrence "Einwendung begründet" 18 }],
    demo "UR-1070-ADMINISTRATION-NO-COMMUNICATION-YET" "Die Verwaltung ist wirksam angeordnet. Im vollständig erfassten frühen Zeitraum weiß der Schuldner noch nichts von der Anordnung und hat keine Mitteilung erhalten." { loan with asOf := 25 }
      (administrationNoticeRules { loan with asOf := 25 } administration),
    demo "UR-1070-ADMINISTRATION-KNOWLEDGE" "Der Schuldner erfährt von der Bestellung des Verwalters vor einer späteren Zustellung." { loan with asOf := 32 }
      (administrationNoticeRules { loan with asOf := 32 } administration),
    demo "UR-1070-ADMINISTRATION-SERVICE" "Eine Mitteilung über die Anordnung wird dem konkret Verpflichteten zugestellt. Tatsächliche frühere Kenntnis bleibt offen." loan
      (administrationNoticeRules loan { administration with actualKnowledge := {} }),
    demo "UR-1070-ADMINISTRATION-NOT-KNOWN" "Weder eine verlässliche Kenntnisfeststellung noch ein vollständiges Kommunikationsprotokoll liegen vor." loan
      (administrationNoticeRules loan { administration with actualKnowledge := {}, servedNotice := {} }),
    demo "UR-1070-ADMINISTRATION-LIFT" "Die Verwaltung wird aufgehoben. Dem Verpflichteten wird die gerichtliche Aufhebung nach der bereits festgestellten Beendigung des Rechtsnießbrauchs mitgeteilt." endedLoan
      (administrationNoticeRules endedLoan lifted),
    demo "UR-1071-CONSENT-NOT-YET" "Schuldner und Gläubiger vereinbaren einen Erlass. Bis zur Bewertung ist noch keine hinreichende Zustimmung des Nießbrauchers erklärt." { loan with asOf := 42 }
      (dispositionRules { loan with asOf := 42 } release),
    demo "UR-1071-CONSENT-WITHOUT-REVOCATION" "Der Nießbraucher stimmt nachträglich gegenüber der konkret begünstigten Person zu. Die übrigen Voraussetzungen der Verfügung sind gesondert festgestellt." loan
      (dispositionRules loan release),
    demo "UR-1071-WRONG-RECIPIENT" "Die Willenserklärung richtet sich an einen anderen Empfänger. Eine passende Zustimmung ist außerdem nicht belegt." loan
      (dispositionRules loan { release with consent := closed { underlyingConsent with recipient := .other } }),
    demo "UR-1071-REGISTRY-RECIPIENT" "Der Fall betrifft ein grundbuchbezogenes Recht. § 876 Satz 3 lässt die Zustimmung gegenüber dem zuständigen Grundbuchamt im geprüften Fall zu." { loan with kind := .groundCharge .no }
      (dispositionRules { loan with kind := .groundCharge .no } { release with consent := closed { underlyingConsent with recipient := .landRegistry "Grundbuchamt G" .yes } }),
    demo "UR-1071-IMPAIRING-CHANGE" "Die beabsichtigte Änderung beeinträchtigt den Nießbrauch. Die wirksame Zustimmung zu genau dieser Änderung liegt vor." loan
      (dispositionRules loan { release with kind := .change .yes }),
    demo "UR-1071-NONIMPAIRING-CHANGE" "Die Änderung lässt den konkreten Nießbrauch unbeeinträchtigt." loan
      (dispositionRules loan { release with kind := .change .no, consent := absent }),
    demo "UR-1072-MERGER" "Nießbrauch und belastetes Recht vereinigen sich rechtlich in einer Person. Fortbestandsinteresse ist im geprüften Umfang verneint." loan
      (mergerRules loan merge),
    demo "UR-1072-MERGER-PRESERVED" "Ein rechtliches Interesse am Fortbestand ist für den bezeichneten Ausschnitt belegt." loan
      (mergerRules loan { merge with legallyProtectedInterestInContinuation := .yes }),
    demo "UR-1072-MERGER-OPEN" "Die Vereinigung steht fest. Rechtlich schützenswertes Fortbestandsinteresse ist ungeklärt." loan
      (mergerRules loan { merge with legallyProtectedInterestInContinuation := .unknown }),
    demo "UR-1072-WAIVER-TO-GRANTOR" "Der Nießbraucher erklärt die Aufgabe gegenüber dem Besteller, der vom jetzigen Inhaber des belasteten Rechts verschieden ist." loan
      [waiverRule loan waive],
    demo "UR-1072-WAIVER-AS-END-EVENT" "Die rechtswirksame Aufgabeerklärung ist selbst das bezeichnete Ende des Rechtsnießbrauchs." (scopeWithEnd loan waive.declaration)
      [waiverRule (scopeWithEnd loan waive.declaration) waive],
    demo "UR-1072-OTHER-SIMULTANEOUS-END" "Ein von der Aufgabe unterschiedener Erlöschensvorgang ist für dieselbe Zeitmarke erfasst. Seine Reihenfolge zur Aufgabe bleibt offen." (scopeWithEnd loan (occurrence "Anderes gleichzeitiges Ende" 45))
      [waiverRule (scopeWithEnd loan (occurrence "Anderes gleichzeitiges Ende" 45)) waive],
    demo "UR-1072-WAIVER-TO-DEBTOR" "Der Schuldner ist weder Inhaber des belasteten Rechts noch Besteller. An ihn allein wird die Aufgabe erklärt." loan
      [waiverRule loan { waive with recipient := loan.obligor }],
    demo "UR-1073-LIFE-ANNUITY" "Die konkrete nach dem belasteten Leibrentenrecht fällige Einzelleistung wird geprüft." { loan with kind := .lifeAnnuity }
      [individualServiceRule { loan with kind := .lifeAnnuity } individual],
    demo "UR-1073-FAMILY-PROVISION" "Ein als Auszug eingeordnetes Recht verpflichtet zur bezeichneten rechtlich fälligen Einzelleistung." { loan with kind := .familyProvision }
      [individualServiceRule { loan with kind := .familyProvision } individual],
    demo "UR-1073-SIMILAR-OPEN" "Ob das Recht einem gesetzlichen Auszug oder einer Leibrente im maßgeblichen Sinne ähnlich ist, bleibt unbewertet." { loan with kind := .similarPerformances .unknown }
      [individualServiceRule { loan with kind := .similarPerformances .unknown } individual],
    demo "UR-1074-ORDINARY-COLLECTION-AND-CANCELLATION" "Die gewöhnliche Forderung darf eingezogen werden. Ihre Fälligkeit hängt von der Kündigung der Gläubigerseite ab." loan
      (collectionRules loan collection),
    demo "UR-1074-COLLECTION-WITHOUT-CANCELLATION" "Die gewöhnliche Forderung ist grundsätzlich einziehbar. Ihre Fälligkeit hängt von keiner Gläubigerkündigung ab." loan
      (collectionRules loan { collection with creditorMustTerminateForMaturity := .no }),
    demo "UR-1074-OTHER-DISPOSITION" "Der Nießbraucher will über die gesamte Forderung durch eine als anderweitig eingeordnete Verfügung verfügen." loan
      (collectionRules loan otherDisposition),
    demo "UR-1074-INTEREST-SPECIAL" "Für das Kapital der auf Zinsen ausstehenden Forderung sind §§ 1076 ff. einschlägig." interestLoan
      (collectionRules interestLoan collection ++ [interestRegimeRule interestLoan]),
    demo "UR-1075-NONCONSUMABLE" "Der Schuldner leistet auf die einfache Forderung ein rechtlich als unverbrauchbar bestimmtes Gerät an den Nießbraucher." loan
      (ordinaryPaymentRules loan machinery),
    demo "UR-1075-PERFORMANCE-ENDS-ORIGINAL" "Die wirksame Sachleistung erfüllt die ursprüngliche Forderung und beendet dabei den bisherigen Forderungsnießbrauch. Die dinglichen Folgen treffen den konkret geleisteten Gegenstand." (scopeWithEnd loan machinery.delivered)
      (ordinaryPaymentRules (scopeWithEnd loan machinery.delivered) machinery),
    demo "UR-1075-CONSUMABLE" "Eine zur bestimmungsgemäßen Verwendung zu verbrauchende bewegliche Sache wird auf die einfache Forderung geleistet. Der rechtlich am Ersatzgegenstand beurteilte Nießbrauch endet später." loan
      (ordinaryPaymentRules loan consumablePayment),
    demo "UR-1075-CONSUMABLE-BEFORE-END" "Der Verbrauchsgüterersatz ist geleistet. Sein maßgeblicher Ersatznießbrauch hat am Prüfzeitpunkt noch nicht geendet." { loan with asOf := 70 }
      (ordinaryPaymentRules { loan with asOf := 70 } consumablePayment),
    demo "UR-1075-CONSUMABILITY-OPEN" "Die Leistung ist erfolgt. Ob der Gegenstand nach § 92 verbrauchbar ist, bleibt ohne weitere Belege offen." loan
      (ordinaryPaymentRules loan { machinery with consumableUnder92 := .assessed .unknown }),
    demo "UR-1076-INTEREST-REGIME" "Die gewöhnliche Forderung ist rechtsbezogen als auf Zinsen ausstehend festgestellt." interestLoan
      [interestRegimeRule interestLoan],
    demo "UR-1077-PRINCIPAL-JOINT-PAYMENT" "Das Kapital wird beiden Parteien gemeinsam geleistet. Der Nießbraucher kann diese gemeinschaftliche Zahlung verlangen." interestLoan
      (jointPaymentRules interestLoan loan.beneficiary paidPrincipal),
    demo "UR-1077-PRINCIPAL-ONLY-ONE" "Der Schuldner zahlt das Kapital allein an den Nießbraucher. Die gemeinschaftliche Form ist nicht festgestellt." interestLoan
      (jointPaymentRules interestLoan loan.creditor { paidPrincipal with forCreditors := [loan.beneficiary] }),
    demo "UR-1077-INTEREST-PAYMENT-OUTSIDE-CAPITAL" "Der konkret gezahlte Betrag ist als Zinsleistung eingeordnet. Welche Einziehungsregel dafür gilt, ist separat zu prüfen." interestLoan
      (jointPaymentRules interestLoan loan.beneficiary { paidPrincipal with part := .interest }),
    demo "UR-1077-DEPOSIT-FOR-BOTH" "Die Gläubigerin verlangt Hinterlegung für beide Parteien anstelle der Zahlung. Der konkret zugeordnete Vorgang ist wirksam durchgeführt." interestLoan
      (jointPaymentRules interestLoan loan.creditor deposited),
    demo "UR-1077-TWO-CANCELLATION-SIDES" "Die Gläubigerseite kündigt gemeinsam. In der separaten Gegenprüfung wird die Kündigung des Schuldners beiden Personen zeitlich nacheinander erklärt." interestLoan
      (jointCancellationRules interestLoan givenTogether debtorTermination),
    demo "UR-1077-UNILATERAL-AND-WRONG-RECIPIENT" "Auf Gläubigerseite kündigt nur die Gläubigerin. In der Schuldnerprüfung fehlt die Erklärung gegenüber dem rechtlich nötigen zweiten Empfänger." interestLoan
      (jointCancellationRules interestLoan { givenTogether with signers := [loan.creditor] }
        { debtorTermination with beneficiaryRecipient := "Andere Person" }),
    demo "UR-1078-DUE" "Die Forderung ist fällig. Die gegenseitige Einziehungsmitwirkung wird geprüft." interestLoan
      (cooperationRules interestLoan cooperate),
    demo "UR-1078-ENDANGERED-CANCELLATION" "Die Forderung ist noch nicht fällig. Ihre Sicherheit ist gefährdet. Rechtlich ordnungsmäßige Einziehung verlangt eine die Fälligkeit auslösende Kündigung." interestLoan
      (cooperationRules interestLoan { cooperate with claimDue := .no }),
    demo "UR-1078-NO-DANGER" "Die Forderung ist noch nicht fällig. Eine die Kündigung tragende Gefährdung ihrer Sicherheit ist ausdrücklich verneint." interestLoan
      (cooperationRules interestLoan { cooperate with claimDue := .no, securityOfClaimAtRisk := .no }),
    demo "UR-1079-CAPITAL-INVESTED" "Das gemeinsam eingezogene Kapital wird vorschriftsmäßig angelegt. Gleichzeitig wird am Investitionsgegenstand der Nießbrauch bestellt." interestLoan
      (interestInvestmentRules interestLoan paidPrincipal reinvest),
    demo "UR-1079-PAYMENT-ENDS-ORIGINAL" "Die Einziehung beendet selbst den bisherigen Rechtsnießbrauch. Das zuvor belastete Kapital wird anschließend ordnungsmäßig mit neuem Nießbrauch angelegt." (scopeWithEnd interestLoan paidPrincipal.received.occasion)
      (interestInvestmentRules (scopeWithEnd interestLoan paidPrincipal.received.occasion) paidPrincipal reinvest),
    demo "UR-1079-NEW-USUFRUCT-LATE" "Das Kapital ist angelegt. Der neue Nießbrauch wird erst zu einer späteren Zeit bestellt." interestLoan
      (interestInvestmentRules interestLoan paidPrincipal { reinvest with regranted := closed (occurrence "Spätere Bestellung" 63) }),
    demo "UR-1079-REGULATION-OPEN" "Einziehung und vorgesehene Anlage stehen fest. Die Zulässigkeit der Anlage nach der einschlägigen Rechtsverordnung ist offen." interestLoan
      (interestInvestmentRules interestLoan paidPrincipal { reinvest with qualificationUnder240aRules := .unknown }),
    demo "UR-1079-DEPOSIT-NOT-YET-COLLECTED" "Das Kapital ist für beide hinterlegt. Eine tatsächliche Einziehung der hinterlegten Summe liegt noch nicht vor." interestLoan
      (interestInvestmentRules interestLoan deposited reinvest),
    demo "UR-1080-GROUND-CHARGE" "Das belastete Recht ist eine bestimmte Grundschuld. Die Forderungsregeln sind entsprechend einzubeziehen." { loan with kind := .groundCharge .yes }
      [groundChargesRule { loan with kind := .groundCharge .yes }],
    demo "UR-1080-ANNUITY-CHARGE" "Das belastete Recht ist eine bestimmte Rentenschuld." { loan with kind := .annuityCharge .no }
      [groundChargesRule { loan with kind := .annuityCharge .no }],
    demo "UR-1081-PAPER-AND-COUPONS" "Das unverbrauchbare Inhaberpapier hat einen zugeordneten Erneuerungsschein und einen Gewinnanteilschein." paperScope
      (paperPossessionRules paperScope bearer holdings),
    demo "UR-1081-ORDER-BLANK-ENDORSEMENT" "Für das unverbrauchbare Orderpapier ist ein Blankoindossament festgestellt." paperScope
      (paperPossessionRules paperScope { bearer with kind := .order .yes } holdings),
    demo "UR-1081-ORDER-WITHOUT-BLANK-ENDORSEMENT" "Dem Orderpapier fehlt das erforderliche Blankoindossament." paperScope
      (paperPossessionRules paperScope { bearer with kind := .order .no } holdings),
    demo "UR-1081-OTHER-COUPON" "Der bezeichnete Gutschein gehört zu einem anderen Papier." paperScope
      (paperPossessionRules paperScope bearer { holdings with coupon := some (.profitShare, { coupon with belongsTo := "Anderes Papier" }) }),
    demo "UR-1081-CO-POSSESSION" "Den beiden konkret zugeordneten Parteien ist Mitbesitz am einschlägigen Papier eingeräumt. Geprüft wird das Übergabeelement der Bestellung." paperScope
      [coPossessionSuffices paperScope bearer coPossession],
    demo "UR-1081-SAME-PARTY-NOT-CO-POSSESSION" "Die Akte bezeichnet eine einzige Person in beiden Rollen und listet sie zweimal auf. Einräumung von Mitbesitz zweier Personen ist durch diese Angaben nicht belegt." { paperScope with beneficiary := paperScope.creditor }
      [coPossessionSuffices { paperScope with beneficiary := paperScope.creditor } bearer
        { coPossession with parties := [paperScope.creditor, paperScope.creditor] }],
    demo "UR-1082-DEPOSIT-RELEASE-JOINTLY" "Die Eigentümerin verlangt die Hinterlegung. Papier und Erneuerungsschein werden hinterlegt. Herausgabe kann nur gemeinschaftlich verlangt werden." paperScope
      (paperDepositRules paperScope bearer depositPaper),
    demo "UR-1082-RELEASE-MIGHT-BE-SEPARATE" "Das Hinterlegungsverlangen ist wirksam. Die Hinterlegungsakte sieht daneben Einzelherausgabe vor." paperScope
      (paperDepositRules paperScope bearer { depositPaper with jointReleaseOnly := .no }),
    demo "UR-1083-NEW-COUPONS" "Der bezeichnete neue Gewinnanteilschein wird für genau dieses Papier benötigt." paperScope
      [paperCooperationRule paperScope bearer paperAssist],
    demo "UR-1083-DUE-CAPITAL" "Die zugeordnete Einziehung betrifft fälliges Kapital aus dem Wertpapier." paperScope
      [paperCooperationRule paperScope bearer { paperAssist with measure := "Fälliges Kapital einziehen", kind := .collectMaturedCapital .yes }],
    demo "UR-1083-NECESSARY-ADMINISTRATION" "Die weitere konkrete Maßnahme zur Verwaltung des Wertpapiers ist für ordnungsmäßige Vermögensverwaltung erforderlich." paperScope
      [paperCooperationRule paperScope bearer { paperAssist with measure := "Rechtlich notwendige Verwaltungshandlung", kind := .otherAdministration .yes }],
    demo "UR-1083-REDEMPTION-AND-PREMIUM" "Das Papier wird rechtlich wirksam eingelöst. Zum Nennbetrag von 100 Euro werden drei Euro Einlösungsprämie hinzugezahlt. Die Anlage umfasst beide Beträge." paperScope
      (paperRedemptionRules paperScope bearer redemption paperPlan),
    demo "UR-1083-PREMIUM-LEFT-OUT" "Bei wirksamer Einlösung werden drei Euro Einlösungsprämie gezahlt. Der angelegte Betrag umfasst nur den Nennbetrag." paperScope
      (paperRedemptionRules paperScope bearer redemption { paperPlan with capitalAmountCent := some 10000 }),
    demo "UR-1084-CONSUMABLE-PAPER" "Das Inhaberpapier gehört zu einem Bestand, dessen bestimmungsgemäßer Gebrauch im Verkauf seiner Einzelstücke besteht. Die Verbrauchbarkeit folgt aus den belegten Merkmalen des § 92 Absatz 2." paperScope
      (consumablePaperRules paperScope consumedPaper none ++ paperPossessionRules paperScope consumedPaper holdings),
    demo "UR-1084-CONSUMABILITY-OPEN" "Die Einordnung als verbrauchbares oder unverbrauchbares Papier ist offen. Der Ausgang der Besitz- und Eigentumsfrage hängt davon ab." paperScope
      (consumablePaperRules paperScope { bearer with consumption := .assessed .unknown } none ++
        paperPossessionRules paperScope { bearer with consumption := .assessed .unknown } holdings)]

end GermanLegalLean.BGB.UsufructOfRights
