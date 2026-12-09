import GermanLegalLean.Statutes.BGB.PledgedClaimTermination

namespace GermanLegalLean.BGB.PledgedClaimCollectionDuties

open AvoidanceGrounds (Moment Observation)
open PledgesOnRightsEstablishment (RightPledgeKey)
open PledgedClaimCollection (Case CollectionRequest AgreementStatus)
open PledgedClaimTermination (TerminationContext CreditorTerminationReview)

abbrev cooperationSource := "bgb.1285.1.1.reciprocal-cooperation-in-collection-of-due-pledged-claim"
abbrev dutyOfCareSource := "bgb.1285.2.1.pledgee-obliged-to-collect-properly-when-authorized-alone"
abbrev notifySource := "bgb.1285.2.2.prompt-notification-of-creditor-about-actual-collection"
abbrev notificationExceptionSource := "bgb.1285.2.2.notification-excepted-if-impracticable"
abbrev riskTerminationSource := "bgb.1286.1.demand-for-creditors-termination-if-security-endangered"
abbrev riskConsentSource := "bgb.1286.2.demand-for-required-pledgee-consent-if-security-endangered"

private def premise (label : String) (value : Evidence) (refs : List String) : Guard := .fact label value refs
private def gap (label : String) (refs : List String) : Guard := premise label .unknown refs
private def tick (o : Observation) : Option Tick := o.when?.bind Moment.tick?
private def same (a b : Moment) : Bool := a.noLaterThan b && b.noLaterThan a
private def ordered (x y : Observation) (accept : Moment → Moment → Bool) (label : String) (refs : List String) : Guard :=
  match x, y with
  | .occurred a, .occurred b => .check label (accept a b)
  | .disputed, _ | _, .disputed => premise label .disputed refs
  | .absent, _ | _, .absent => premise label .no refs
  | _, _ => gap label refs

private def matched (fits : Bool) (label : String) (refs : List String) : Guard :=
  if fits then .top else gap label refs

private def emit (id : String) (refs : List String) (subject result : String) (guard : Guard) (t : Option Tick) : Branch String :=
  ⟨id, refs.eraseDups, subject, result, guard, if guard.established then t else none⟩

structure DuePledgedClaim where
  pledge : RightPledgeKey
  dueSince : Observation
  atTime : Observation
  maturityOfThisPledgedClaim : Evidence := .unknown
  deriving Repr

def DuePledgedClaim.qualifies (d : DuePledgedClaim) (c : Case) : Guard :=
  let refs := [cooperationSource]
  .all [matched (d.pledge == c.pledge.key) "Fälligkeit betrifft die verpfändete Forderung selbst und genau deren verpfändeten Umfang" refs,
    ordered d.atTime c.pledge.right.time same "Fälligkeit der verpfändeten Forderung ist genau zum untersuchten Zeitpunkt geprüft" refs,
    d.dueSince.seen c.pledge.right.asOf "Festgestellter Eintritt der Fälligkeit der verpfändeten Forderung" refs,
    ordered d.dueSince d.atTime Moment.noLaterThan "Die verpfändete Forderung ist zu diesem Zeitpunkt fällig" refs,
    premise "Fälligkeit der verpfändeten Forderung ist für den geprüften Umfang rechtlich festgestellt" d.maturityOfThisPledgedClaim refs]

inductive JointPerformanceBasis where
  | section1281
  | specificallyEstablished (identifiedBasis : String) (requiresBothRecipientsInThisExtent : Evidence)
  | unknown | disputed
  deriving Repr

def cooperationRules (c : Case) (d : DuePledgedClaim) (basis : JointPerformanceBasis) : List (Branch String) :=
  let refs := [cooperationSource]
  let joint := match basis with
    | .section1281 => c.preMaturity .jointTender refs
    | .specificallyEstablished name verified => .all [.check "Rechtsgrund der gemeinschaftlichen Leistung ist bezeichnet" !name.isEmpty,
        premise "Für dieses Leistungsverhältnis besteht die konkret bezeichnete gemeinschaftliche Empfangszuständigkeit" verified refs]
    | .unknown => gap "Ob gerade diese Leistung gemeinschaftlich zu bewirken ist" refs
    | .disputed => premise "Gemeinschaftlichkeit der geschuldeten Leistung ist streitig" .disputed refs
  let requires := .all [c.scope refs, joint, d.qualifies c]
  [emit "1285-creditor-owes-cooperation-to-pledgee" refs c.pledge.key.subject
     s!"{c.relationship.creditor} schuldet gegenüber {c.pledge.holder} Mitwirkung bei der Einziehung der fälligen Forderung."
     requires (tick c.pledge.right.time),
   emit "1285-pledgee-owes-cooperation-to-creditor" refs c.pledge.key.subject
     s!"{c.pledge.holder} schuldet gegenüber {c.relationship.creditor} Mitwirkung bei der Einziehung der fälligen Forderung."
     requires (tick c.pledge.right.time)]

inductive ExclusiveCollectionBasis where
  | section1282 (request : CollectionRequest)
  | specificallyEstablished (identifiedBasis : String) (exclusiveCollectionExtentEstablished : Evidence)
  | unknown | disputed
  deriving Repr

private def ExclusiveCollectionBasis.qualifies (a : ExclusiveCollectionBasis) (c : Case) : Guard :=
  let refs := [dutyOfCareSource]
  match a with
  | .section1282 request =>
    let rows := PledgedClaimCollection.collectionRules c request
    match rows.find? (·.id == "1282-specific-collection-is-within-the-permitted-extent") with
    | some row => row.guard
    | none => gap "Beleg einer konkreten Alleineinziehung im rechtlich bestimmten Umfang" refs
  | .specificallyEstablished name verified => .all [.check "Rechtsgrund der Alleineinziehung ist bezeichnet" !name.isEmpty,
      premise "Pfandgläubiger ist im konkreten Umfang zur Einziehung ohne Mitwirkung des Gläubigers berechtigt" verified refs]
  | .unknown => gap "Feststellung zur konkret berechtigten Alleineinziehung des Pfandgläubigers" refs
  | .disputed => premise "Einziehungsbefugnis ohne Mitwirkung des Gläubigers ist streitig" .disputed refs

structure ActualCollection where
  pledge : RightPledgeKey
  id : String
  authorityReference : String
  collector : String
  when : Observation
  collectedTheIdentifiedExtent : Evidence := .unknown
  notificationIsImpracticable : Evidence := .unknown
  deriving Repr

structure Notification where
  pledge : RightPledgeKey
  collection : String
  responsiblePledgee : String
  recipient : String
  arrived : Observation
  attributableToPledgeeOnThisRecord : Evidence := .unknown
  recipientIsCreditorAtReceipt : Evidence := .unknown
  reportsPreciselyThisCollection : Evidence := .unknown
  promptAsLegallyAssessed : Evidence := .unknown
  deriving Repr

def exclusiveDuties (c : Case) (basis : ExclusiveCollectionBasis) (collected : Option ActualCollection := none)
    (informed : Option Notification := none) : List (Branch String) :=
  let power := Guard.all [c.scope [dutyOfCareSource], basis.qualifies c]
  [emit "1285-sole-collector-owes-proper-collection" [dutyOfCareSource] c.pledge.key.subject
     "Im Umfang der Befugnis zur Alleineinziehung muss der Pfandgläubiger für ordnungsmäßige Einziehung sorgen."
     power (tick c.pledge.right.time)] ++
  let refs := [notifySource, notificationExceptionSource]
  let authorityReference := match basis with
    | .section1282 q => q.id
    | .specificallyEstablished name _ => name
    | _ => ""
  let actual := match collected with
    | none => gap "Rechtlich erheblicher Vollzug gerade dieser Einziehung" refs
    | some e => .all [matched (e.pledge == c.pledge.key && e.collector == c.pledge.holder &&
        !authorityReference.isEmpty && e.authorityReference == authorityReference)
        "Einziehung betrifft diese Forderung, denselben Pfandgläubiger und genau den geprüften Einziehungsumfang" refs,
      .check "Vollzugsereignis der Einziehung ist bezeichnet" !e.id.isEmpty,
      e.when.seen c.pledge.right.asOf "Die konkret bezeichnete Einziehung ist vollzogen" refs,
      ordered e.when c.pledge.right.time same "Befugnis zur Alleineinziehung und Vollzug betreffen denselben Zeitpunkt" refs,
      premise "Gerade der rechtlich bestimmte Umfang dieser Forderung wurde eingezogen" e.collectedTheIdentifiedExtent refs]
  let impracticable := match collected with
    | none => gap "Rechtlich bestätigte Untunlichkeit der Benachrichtigung" refs
    | some e => premise "Die Benachrichtigung über genau diese Einziehung ist untunlich" e.notificationIsImpracticable refs
  let mandatory := .all [power, actual, .deny impracticable]
  let performed := match collected, informed with
    | some e, some n => .all [matched (n.pledge == c.pledge.key && n.collection == e.id && n.recipient == c.relationship.creditor &&
        n.responsiblePledgee == c.pledge.holder)
        "Die Nachricht über dieselbe Einziehung ist dem genau zugeordneten Forderungsgläubiger zugegangen" refs,
      n.arrived.seen c.pledge.right.asOf "Nachweislich erfolgte Benachrichtigung des Forderungsgläubigers" refs,
      ordered e.when n.arrived Moment.noLaterThan "Die Benachrichtigung betrifft die bereits erfolgte Einziehung" refs,
      premise "Die tatsächlich erfolgte Benachrichtigung ist dem rechtlich verpflichteten Pfandgläubiger zuzurechnen" n.attributableToPledgeeOnThisRecord refs,
      premise "Der Empfänger ist zum Empfangszeitpunkt Forderungsgläubiger" n.recipientIsCreditorAtReceipt refs,
      premise "Inhalt der Benachrichtigung erfasst genau diese Einziehung" n.reportsPreciselyThisCollection refs,
      premise "Die Benachrichtigung erfolgte nach der rechtlichen Beurteilung unverzüglich" n.promptAsLegallyAssessed refs]
    | _, _ => gap "Tatsächlich erfolgte unverzügliche Benachrichtigung über diese Einziehung" refs
  [emit "1285-sole-collector-owes-prompt-notification-of-creditor" [notifySource] c.pledge.key.subject
     "Der Pfandgläubiger ist verpflichtet, den Gläubiger von der konkret erfolgten Einziehung unverzüglich zu benachrichtigen."
     mandatory (collected.bind (fun e => tick e.when)),
   emit "1285-prompt-notification-excepted-when-impracticable" [notificationExceptionSource] c.pledge.key.subject
     "Bei der konkret erfolgten Einziehung entfällt die gesetzliche Benachrichtigungspflicht wegen belegter Untunlichkeit."
     (.all [power, actual, impracticable]) (collected.bind (fun e => tick e.when)),
   emit "1285-actual-notification-is-prompt-and-qualifying" [notifySource] c.pledge.key.subject
     "Die unverzügliche Benachrichtigung über genau diese Einziehung ist rechtlich und tatsächlich festgestellt."
     (.all [mandatory, performed]) (informed.bind (fun n => tick n.arrived))]

structure RiskAssessment where
  pledge : RightPledgeKey
  atTime : Observation
  reason : String
  maturityDependsOnTerminationOfPledgedClaim : Evidence := .unknown
  securityOfPledgedClaimIsEndangered : Evidence := .unknown
  prudentManagementCallsForCollectionDueToThisDanger : Evidence := .unknown
  pledgeeHasOwnPowerToTerminate : Evidence := .unknown
  deriving Repr

def RiskAssessment.qualified (r : RiskAssessment) (c : TerminationContext) : Guard :=
  let refs := [riskTerminationSource, riskConsentSource]
  .all [c.scope refs, matched (r.pledge == c.pledge.key) "Gefährdung betrifft genau die verpfändete Forderung" refs,
    ordered r.atTime c.pledge.right.time same "Gefährdung und Rechtsposition sind zum Kündigungszeitpunkt geprüft" refs,
    .check "Sachliche und rechtliche Grundlage der Gefährdungsprüfung sind bezeichnet" !r.reason.isEmpty,
    premise "Fälligkeit der verpfändeten Forderung hängt von der Kündigung ab" r.maturityDependsOnTerminationOfPledgedClaim refs,
    premise "Sicherheit gerade dieser Forderung ist rechtlich erheblich gefährdet" r.securityOfPledgedClaimIsEndangered refs,
    premise "Wegen dieser Gefährdung ist die Einziehung bei ordnungsmäßiger Vermögensverwaltung geboten"
      r.prudentManagementCallsForCollectionDueToThisDanger refs]

def protectiveTerminationRule (c : TerminationContext) (r : RiskAssessment) : Branch String :=
  let refs := [riskTerminationSource]
  emit "1286-pledgee-may-demand-creditors-termination-when-collection-is-necessary"
    refs c.pledge.key.subject s!"{c.pledge.holder} kann aufgrund der Gefährdung von {c.relation.creditor} die Kündigung der verpfändeten Forderung verlangen."
    (.all [r.qualified c, .deny (premise "Dem Pfandgläubiger steht bereits ein eigenes Kündigungsrecht zu" r.pledgeeHasOwnPowerToTerminate refs)])
    (tick r.atTime)

inductive RequiredConsentReview where
  | section1283 (proposedTermination : String) (review : CreditorTerminationReview) (statutoryBasis : AgreementStatus)
  | specificallyEstablished (identifiedBasis : String) (requiredForThisTermination : Evidence)
  | unknown | disputed
  deriving Repr

private def RequiredConsentReview.qualifies (s : RequiredConsentReview) (c : TerminationContext) : Guard :=
  let refs := [riskConsentSource, PledgedClaimTermination.creditorSource]
  match s with
  | .section1283 proposed review arrangement => .all [
      matched (review.key == c.pledge.key && review.termination == proposed)
        "Nutzungsbefugnis und Zustimmung betreffen die konkret beabsichtigte Kündigung" refs,
      .check "Beabsichtigte Kündigung ist bezeichnet" !proposed.isEmpty,
      ordered review.atTime c.pledge.right.time same "Gefährdung und Erfordernis der Zustimmung sind zum selben Zeitpunkt beurteilt" refs,
      premise "Fälligkeit derselben verpfändeten Forderung hängt von der beabsichtigten Kündigung ab"
        review.maturityOfPledgedClaimDependsOnTermination refs,
      premise "Pfandgläubiger ist bei dieser Frage zur Nutzungsziehung berechtigt" review.pledgeeMayTakeBenefitsAtTheExactTime refs,
      match arrangement with
      | .noDifferentAgreement e => premise "Für das konkrete Zustimmungserfordernis greift keine abweichende Abrede" e refs
      | .differentAgreement id e => .all [.check "Abweichende Abrede ist konkret bezeichnet" !id.isEmpty,
          .deny (premise "Abrede verdrängt gerade das gesetzliche Zustimmungserfordernis" e refs),
          gap "Gesetzliches Zustimmungserfordernis nach voller Prüfung der Abrede" refs]
      | .unknown => gap "Einfluss einer möglichen abweichenden Abrede auf das konkrete Zustimmungserfordernis" refs
      | .disputed => premise "Einfluss der abweichenden Abrede auf das Zustimmungserfordernis ist streitig" .disputed refs]
  | .specificallyEstablished name verified => .all [.check "Rechtsgrund des konkreten Zustimmungserfordernisses ist bezeichnet" !name.isEmpty,
      premise "Zustimmung zur beabsichtigten Kündigung der genau verpfändeten Forderung ist rechtlich erforderlich" verified refs]
  | .unknown => gap "Konkret für die beabsichtigte Kündigung erforderliche Zustimmung des Pfandgläubigers" refs
  | .disputed => premise "Erfordernis einer Zustimmung zur konkret beabsichtigten Kündigung ist streitig" .disputed refs

def protectiveConsentRule (c : TerminationContext) (r : RiskAssessment) (review : RequiredConsentReview) : Branch String :=
  let refs := [riskConsentSource]
  emit "1286-creditor-may-demand-required-consent-when-collection-is-necessary"
    refs c.pledge.key.subject s!"{c.relation.creditor} kann wegen der Gefährdung die für genau diese Kündigung erforderliche Zustimmung von {c.pledge.holder} verlangen."
    (.all [r.qualified c, review.qualifies c]) (tick r.atTime)

namespace Examples

open PledgeEnding.Examples (date atDate)
open PledgedClaimCollection.Examples (immature mature earlyTime lateTime limitedRequest)
open PledgedClaimTermination.Examples (early uses)

def due : DuePledgedClaim := ⟨immature.pledge.key, atDate 6 1, earlyTime, .yes⟩
def qualifiedPower : ExclusiveCollectionBasis := .section1282 limitedRequest
def actual : ActualCollection :=
  ⟨mature.pledge.key, "Einziehung E62", limitedRequest.id, mature.pledge.holder, lateTime, .yes, .no⟩
def communicated : Notification :=
  ⟨mature.pledge.key, actual.id, mature.pledge.holder, mature.relationship.creditor, atDate 6 14, .yes, .yes, .yes, .yes⟩
def risk : RiskAssessment :=
  ⟨early.pledge.key, earlyTime, "Rechtlich bewertete konkrete Gefährdung der Einbringlichkeit dieser verpfändeten Forderung", .yes, .yes, .yes, .no⟩
def consentRequired : RequiredConsentReview := .section1283 uses.termination uses (.noDifferentAgreement .yes)

private def status (rows : List (Branch String)) (id : String) (polarity : Bool := true) : Bool :=
  (rows.find? (·.id == id)).any (fun b => b.guard.established polarity)

private abbrev openGuard (g : Guard) : Prop := g.established = false ∧ g.established false = false

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000

theorem both_parties_owe_cooperation_only_when_joint_payment_and_the_pledged_claims_maturity_meet :
    let creditor := "1285-creditor-owes-cooperation-to-pledgee"
    let pledgee := "1285-pledgee-owes-cooperation-to-creditor"
    let beforeDue := {due with dueSince := atDate 6 7}
    let other := {due with pledge := {due.pledge with right := "Andere verpfändete Forderung"}}
    let unfamiliar := cooperationRules immature due .unknown
    status (cooperationRules immature due .section1281) creditor = true ∧
    status (cooperationRules immature due .section1281) pledgee = true ∧
    status (cooperationRules immature beforeDue .section1281) creditor false = true ∧
    status (cooperationRules immature other .section1281) creditor = false ∧
    status (cooperationRules immature other .section1281) creditor false = false ∧
    status unfamiliar creditor = false ∧ status unfamiliar creditor false = false := by decide

theorem exclusive_collection_duty_notice_duty_and_actual_notice_have_separate_evidence :
    let care := "1285-sole-collector-owes-proper-collection"
    let required := "1285-sole-collector-owes-prompt-notification-of-creditor"
    let exception := "1285-prompt-notification-excepted-when-impracticable"
    let fulfilled := "1285-actual-notification-is-prompt-and-qualifying"
    let beforeCollection := exclusiveDuties mature qualifiedPower
    let withoutNotice := exclusiveDuties mature qualifiedPower (some actual)
    let notified := exclusiveDuties mature qualifiedPower (some actual) (some communicated)
    let noPossibleNotice := exclusiveDuties mature qualifiedPower (some {actual with notificationIsImpracticable := .yes})
    let oldCreditor := exclusiveDuties mature qualifiedPower (some actual) (some {communicated with recipientIsCreditorAtReceipt := .no})
    let differentTransaction := exclusiveDuties mature qualifiedPower (some {actual with authorityReference := "Anderer Einziehungsvorgang"})
    status beforeCollection care = true ∧ status beforeCollection required = false ∧
    status withoutNotice required = true ∧ status withoutNotice fulfilled = false ∧
    status notified fulfilled = true ∧ status noPossibleNotice required false = true ∧
    status noPossibleNotice exception = true ∧ status oldCreditor fulfilled false = true ∧
    status differentTransaction required = false ∧ status differentTransaction required false = false := by decide

theorem security_risk_authorizes_different_demands_without_assuming_the_planned_termination :
    let noDanger := {risk with securityOfPledgedClaimIsEndangered := .no}
    let managementOpen := {risk with prudentManagementCallsForCollectionDueToThisDanger := .unknown}
    let independentPower := {risk with pledgeeHasOwnPowerToTerminate := .yes}
    let noNeedForConsent := RequiredConsentReview.section1283 uses.termination
      {uses with pledgeeMayTakeBenefitsAtTheExactTime := .no} (.noDifferentAgreement .yes)
    (protectiveTerminationRule early risk).supported = true ∧
    (protectiveTerminationRule early noDanger).guard.established false = true ∧
    openGuard (protectiveTerminationRule early managementOpen).guard ∧
    (protectiveTerminationRule early independentPower).guard.established false = true ∧
    (protectiveConsentRule early risk consentRequired).supported = true ∧
    (protectiveConsentRule early risk noNeedForConsent).guard.established false = true ∧
    openGuard (protectiveConsentRule early managementOpen consentRequired).guard := by decide

private def demo (id description : String) (rows : List (Branch String)) : PackageCase :=
  ⟨"CD-" ++ id, description, rows, (date 8 25).tick?, [], []⟩

def cases : List PackageCase := [
  demo "1285-MUTUAL-COOPERATION-AT-PLEDGED-CLAIM-MATURITY"
    "Die verpfändete Forderung ist fällig, während die gesicherte Forderung noch keine Pfandreife auslöst. Leistung ist an beide Rechtsinhaber gemeinschaftlich zu bewirken."
    (cooperationRules immature due .section1281),
  demo "1285-PLEDGED-CLAIM-IS-NOT-YET-DUE"
    "Die Leistung ist gemeinschaftlich zu bewirken. Die verpfändete Forderung wird nach dem festgestellten Befund erst nach dem Prüfzeitpunkt fällig."
    (cooperationRules immature {due with dueSince := atDate 6 7} .section1281),
  demo "1285-DUTY-OF-CARE-WITHOUT-EXECUTED-COLLECTION"
    "Die Berechtigung zur Alleineinziehung in einem konkret belegten Betrag steht fest. Eine tatsächlich erfolgte Einziehung ist noch offen."
    (exclusiveDuties mature qualifiedPower),
  demo "1285-ACTUAL-PROMPT-NOTICE"
    "Die Einziehung im genau berechtigten Umfang ist vollzogen. Die Forderungsgläubigerin erhält die dem Pfandgläubiger zurechenbare Mitteilung über genau diesen Vorgang. Die Unverzüglichkeit ist rechtlich festgestellt."
    (exclusiveDuties mature qualifiedPower (some actual) (some communicated)),
  demo "1285-NOTICE-DUE-BUT-NO-NOTICE-FILE"
    "Die Einziehung im berechtigten Umfang ist vollzogen. Benachrichtigung ist nachweislich tunlich. Zum tatsächlichen Zugang liegt noch kein Beleg vor."
    (exclusiveDuties mature qualifiedPower (some actual)),
  demo "1285-PROVEN-IMPRACTICABLE-NOTIFICATION"
    "Bei dieser konkreten Einziehung ist die Benachrichtigung des Forderungsgläubigers nach der rechtlichen Prüfung untunlich."
    (exclusiveDuties mature qualifiedPower (some {actual with notificationIsImpracticable := .yes})),
  demo "1286-PLEDGEE-CLAIMS-TERMINATION-TO-PROTECT-SECURITY"
    "Die kündigungsabhängige verpfändete Forderung ist nach der beigebrachten Beurteilung konkret gefährdet. Ordnungsmäßige Vermögensverwaltung verlangt ihre Einziehung. Dem Pfandgläubiger steht kein eigenes Kündigungsrecht zu."
    [protectiveTerminationRule early risk],
  demo "1286-PLEDGEE-ALREADY-HAS-OWN-TERMINATION-POWER"
    "Die Gefährdung ist belegt. Für diese Forderung steht dem Pfandgläubiger bereits ein selbständiges Kündigungsrecht zu."
    [protectiveTerminationRule early {risk with pledgeeHasOwnPowerToTerminate := .yes}],
  demo "1286-CREDITOR-CLAIMS-REQUIRED-CONSENT"
    "Die konkret verpfändete Forderung ist gefährdet. Ihre Inhaberin erwägt die rechtlich gebotene Kündigung. Die für diese geplante Kündigung erforderliche Zustimmung des Pfandgläubigers ist festgestellt."
    [protectiveConsentRule early risk consentRequired],
  demo "1286-PROPER-MANAGEMENT-ASSESSMENT-OPEN"
    "Die konkrete Gefährdung ist festgestellt. Ob ordnungsmäßige Vermögensverwaltung die Einziehung bereits gebietet, bleibt offen."
    [protectiveTerminationRule early {risk with prudentManagementCallsForCollectionDueToThisDanger := .unknown},
      protectiveConsentRule early {risk with prudentManagementCallsForCollectionDueToThisDanger := .unknown} consentRequired]]

end Examples

def package : Package := ⟨"pledged-claim-collection-duties", "Mitwirkung und Gefährdung bei verpfändeten Forderungen §§ 1285–1286 BGB", Examples.cases⟩

end GermanLegalLean.BGB.PledgedClaimCollectionDuties
