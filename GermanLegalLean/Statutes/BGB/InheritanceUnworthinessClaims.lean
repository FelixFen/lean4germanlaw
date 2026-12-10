import GermanLegalLean.Statutes.BGB.InheritanceUnworthinessChallenge
import GermanLegalLean.Statutes.BGB.CompulsoryShareTestamentaryBurden

namespace GermanLegalLean.BGB.InheritanceUnworthinessClaims

open CompulsoryShareBasics (fact gap emit)
open CompulsoryShareDeprivation (strictlyBefore)
open InheritanceUnworthinessChallenge (Scope scopeOf Standing Period ForgivenessFile sameEventAgrees)
open PerformanceBreach (Occurrence)

abbrev legacySource := "bgb.2345.1.1.particular-legacy-claim-is-voidable-for-specified-misconduct"
abbrev referencesSource := "bgb.2345.1.2.legacy-claim-challenge-uses-the-specified-deadline-defence-exception-standing-and-forgiveness-rules"
abbrev compulsorySource := "bgb.2345.2.1.the-same-applies-to-the-particular-compulsory-share-claim"
abbrev defenceSource := "bgb.2083.1.performance-defense-despite-time-bar"

structure LegacyClaim where
  benefit : TestamentaryLegacyElection.ElectiveGift
  bearer : TestamentaryLegacyAllocation.Burden.Facts
  right : String
  arises : Occurrence
  legallyAccruedToTheNamedLegatee : Evidence := .unknown
  deriving Repr

def LegacyClaim.bound (l : LegacyClaim) (m : InheritanceUnworthinessGrounds.Matter) : Guard :=
  let k := l.benefit.key.scope
  .all [m.bound legacySource,l.benefit.guard [legacySource],l.bearer.burdened,
    .check "Genau diese Vermächtniszuwendung ist derselben Person und demselben Nachlass zugeordnet"
      (k.caseId == m.estate.id && k.testator == m.estate.decedent && k.estate == m.estate.estate && k.fall == m.opening.atTime &&
        l.benefit.original == m.affectedPerson && l.bearer.legacy.scope.key == k && l.benefit.legacy.scope.asOf == m.estate.asOf &&
        l.bearer.legacy.scope.asOf == m.estate.asOf && !l.right.isEmpty && !l.arises.name.isEmpty),
    l.arises.observed m.estate.asOf "Das konkret bezeichnete Vermächtnis ist entstanden" [legacySource],
    sameEventAgrees l.arises m.opening legacySource,
    .check "Der konkret festgestellte Anspruch ist beim Erbfall oder später entstanden" (m.opening.atTime ≤ l.arises.atTime),
    fact legacySource "Der Anspruch aus der konkreten Zuwendung ist rechtlich auf die bezeichnete Person entfallen"
      l.legallyAccruedToTheNamedLegatee]

inductive Claim where
  | legacy (verified : LegacyClaim)
  | compulsory (verified : CompulsoryShareClaimSuccession.Claim)

def Claim.id : Claim → String
  | .legacy l => l.right
  | .compulsory c => c.identity.id

def Claim.source : Claim → String
  | .legacy _ => legacySource
  | .compulsory _ => compulsorySource

def Claim.creditor : Claim → String
  | .legacy l => l.benefit.original
  | .compulsory c => c.identity.originalCreditor

def Claim.debtor : Claim → String
  | .legacy l => l.bearer.holder
  | .compulsory c => c.identity.debtor

def Claim.whenArisen : Claim → Occurrence
  | .legacy l => l.arises
  | .compulsory c => c.opening

def Claim.subject : Claim → String
  | .legacy l => l.right ++ " · " ++ l.benefit.key.scope.will ++ " · " ++ l.benefit.legacy.scope.subject ++
      " · " ++ l.bearer.holder
  | .compulsory c => c.identity.id ++ " · " ++ c.identity.legalOrigin ++ " · " ++ c.identity.debtor

def Claim.scopeFor (c : Claim) (r : InheritanceUnworthinessGrounds.Review) : Scope :=
  let base := scopeOf r c.id
  {base with identifiedRight := match c with
    | .legacy l => .legacy l.benefit.key.scope
    | .compulsory q => .compulsory q.identity}

def Claim.bound (c : Claim) (m : InheritanceUnworthinessGrounds.Matter) : Guard :=
  match c with
  | .legacy l => l.bound m
  | .compulsory a => .all [m.bound compulsorySource,a.arises,
      .check "Gläubiger, konkret entstandener Pflichtteilsanspruch und sein Nachlass sind identisch"
        (a.claimant.beneficiary.id == m.affectedPerson && a.claimant.key.estate == m.key.estate && a.opening.atTime == m.opening.atTime),
      sameEventAgrees a.opening m.opening compulsorySource]

inductive DeclarationRoute where
  | toTheHolder (legalAuthorityAndEffectForThisRecipient : Evidence)
  | anotherLegallyEstablishedRoute (legalBasis : String) (recipientCompetentForThisDeclaration : Evidence)
  | unknown | disputed
  deriving Repr

structure Declaration where
  scope : Scope
  actor : String
  recipient : String
  act : Occurrence
  receipt : Occurrence
  route : DeclarationRoute
  actualChallengeOfThisExactClaim : Evidence := .unknown
  proceduralFormAndReceiptSatisfied : Evidence := .unknown
  deriving Repr

def Declaration.made (a : Declaration) (c : Claim) (s : Standing) (r : InheritanceUnworthinessGrounds.Review) : Guard := .all [
  c.bound r.matter,
  .check "Die genau bezeichnete Erklärung wird vom berechtigten Beteiligten gegen den identifizierten Anspruch gerichtet"
    (a.scope == c.scopeFor r && a.scope == s.scope && a.actor == s.person && !a.recipient.isEmpty &&
      !a.act.name.isEmpty && !a.receipt.name.isEmpty),
  a.act.observed r.matter.estate.asOf "Tatsächliche Abgabe der Anfechtung dieses Anspruchs" [c.source],
  a.receipt.observed r.matter.estate.asOf "Rechtlich wirksamer Zugang der konkret bezeichneten Erklärung" [c.source],
  sameEventAgrees a.act a.receipt c.source,
  sameEventAgrees a.act r.matter.opening c.source,
  sameEventAgrees a.receipt r.matter.opening c.source,
  sameEventAgrees a.act c.whenArisen c.source,
  sameEventAgrees a.receipt c.whenArisen c.source,
  sameEventAgrees a.act r.grounding.conduct.occurrence c.source,
  .check "Die wirksame Erklärung erreicht den maßgeblichen Empfänger frühestens bei der festgestellten Abgabe"
    (a.act.atTime ≤ a.receipt.atTime),
  strictlyBefore c.whenArisen a.receipt c.source "Der angegriffene Vermächtnis- oder Pflichtteilsanspruch ist beim rechtlich maßgeblichen Vorgang bereits entstanden",
  strictlyBefore r.grounding.conduct.occurrence a.receipt c.source "Die konkret angeführte Verfehlung ist bei der wirksamen Anfechtung bereits geschehen",
  match a.route with
  | .toTheHolder e => .all [
      .check "Die konkrete Erklärung richtet sich an den nach dieser Anspruchsakte bestimmten Anspruchsinhaber"
        (a.recipient == c.creditor),
      fact c.source "Rechtserheblicher Gegner und Rolle dieses Empfängers sind für genau diese Anspruchsanfechtung geprüft" e]
  | .anotherLegallyEstablishedRoute norm e => .all [
      .check "Die andere rechtlich einschlägige Form oder Person ist anhand der eigenen Rechtsgrundlage bezeichnet" !norm.isEmpty,
      fact c.source "Gerade diese Erklärung ist über den gesetzlich zulässigen Weg beim bezeichneten Empfänger erhoben" e]
  | .unknown => gap c.source "Rechtlich wirksamer Weg dieser Anfechtung und Person des Empfängers sind festgestellt"
  | .disputed => fact c.source "Die konkrete Form oder der rechtlich einschlägige Empfänger ist streitig" .disputed,
  fact c.source "Der Inhalt der Erklärung ficht gerade diesen Anspruch aus dem benannten Grund im geprüften Umfang an"
    a.actualChallengeOfThisExactClaim,
  fact c.source "Die konkrete Form und der tatsächliche wirksame Zugang für die angeführte Anspruchsanfechtung sind rechtlich festgestellt"
    a.proceduralFormAndReceiptSatisfied]

inductive CurrentDuty where
  | outstandingInTheClaimedScope (isEnforceableBeforeUnworthinessDefence : Evidence)
  | fulfilled (event : Occurrence) (performedExactlyThisDutyInFull : Evidence)
  | unknown | disputed
  deriving Repr

structure Refusal where
  scope : Scope
  debtor : String
  creditor : String
  performance : String
  duty : CurrentDuty
  matchesTheAvoidableClaimInThisExtent : Evidence := .unknown
  deriving Repr

def Refusal.bound (d : Refusal) (c : Claim) (r : InheritanceUnworthinessGrounds.Review) : Guard := .all [
  .check "Der gegenwärtig Beschwerte, Berechtigte und Leistungsverpflichtete werden für dieselbe Leistung und denselben Anspruch geprüft"
    (d.scope == c.scopeFor r && c.debtor == d.debtor && c.creditor == d.creditor && !d.performance.isEmpty),
  fact defenceSource "Gerade die bezeichnete Verpflichtung fällt in den Umfang dieser Anspruchsanfechtbarkeit"
    d.matchesTheAvoidableClaimInThisExtent,
  match d.duty with
  | .outstandingInTheClaimedScope e => fact defenceSource "Die konkret bezeichnete Leistung ist vor Prüfung der Einrede noch geschuldet" e
  | .fulfilled e released =>
    let fully := Guard.all [e.observed r.matter.estate.asOf "Die konkrete vollständige Erfüllung ist erfolgt" [defenceSource],
      strictlyBefore c.whenArisen e defenceSource "Erfüllung betrifft den in dieser Akte konkret entstandenen Anspruch",
      fact defenceSource "Genau die bezeichnete Pflicht ist in diesem Umfang vollständig erfüllt" released]
    if fully.established then .bottom
    else if fully.gaps.any (·.evidence == .disputed) then .deny fully
    else gap defenceSource "Der Fortbestand der rechtlich bezeichneten Leistung ist geprüft"
  | .unknown => gap defenceSource "Der Bestand einer konkreten offenen Verpflichtung für diese Leistung ist geprüft"
  | .disputed => fact defenceSource "Die genau bezeichnete Leistungsverpflichtung ist streitig" .disputed]

structure Review where
  wrong : InheritanceUnworthinessGrounds.Review
  claim : Claim
  standing : Standing
  forgiveness : ForgivenessFile
  period : Period
  declaration : Option Declaration := none
  refusal : Option Refusal := none

def Review.scope (r : Review) : Scope := r.claim.scopeFor r.wrong

def Review.avoidable (r : Review) : Guard := .all [r.claim.bound r.wrong.matter,r.wrong.qualified,
  r.standing.applies r.scope r.wrong.matter,r.forgiveness.challengeAllowed r.scope r.wrong]

def Review.onTime (r : Review) (a : Declaration) : Guard := .all [
  r.standing.applies r.scope r.wrong.matter,a.made r.claim r.standing r.wrong,
  sameEventAgrees r.period.knowledge.learned a.act referencesSource,
  sameEventAgrees r.period.knowledge.learned a.receipt referencesSource,
  r.period.timely r.wrong r.standing r.claim.whenArisen a.receipt.atTime]

def Review.exercised (r : Review) : Guard :=
  .all [r.avoidable,r.declaration.elim (gap r.claim.source "Die konkrete Anspruchsanfechtung wurde rechtlich erklärt und ist zugegangen") (r.onTime ·)]

def Review.mayRefuse (r : Review) : Guard :=
  .all [r.avoidable,r.refusal.elim (gap defenceSource "Eine genau zugeordnete und bestehende Leistungsverpflichtung ist geprüft")
    (·.bound r.claim r.wrong)]

def Review.findings (r : Review) : List (Branch String) :=
  let subject := r.wrong.matter.subject ++ " · " ++ r.claim.subject
  let source := r.claim.source
  let asOf := some r.wrong.matter.estate.asOf
  let legalReceipt := r.declaration.bind (fun a => if (a.made r.claim r.standing r.wrong).established then some a.receipt.atTime else none)
  let referred id out references g t : Branch String := ⟨id,([source,referencesSource] ++ references).eraseDups,subject,out,g,t⟩
  [emit "2345-the-identified-accrued-claim-is-open-to-challenge" subject
    "Der konkret entstandene Anspruch ist nach dem geprüften gesetzlichen Unwürdigkeitsgrund und den entsprechend anwendbaren Voraussetzungen grundsätzlich anfechtbar."
    source r.avoidable asOf,
   referred "2345-the-precisely-bound-declaration-observes-the-deadline"
    "Für die konkret zugeordnete Anspruchsanfechtung sind Entstehung des Anspruchs, rechtliche Erklärung und Wahrung der gesetzlichen Frist festgestellt."
    [InheritanceUnworthinessChallenge.relativeRule,InheritanceUnworthinessChallenge.absoluteRule]
    (r.declaration.elim (gap referencesSource "Für diesen Anspruch ist eine rechtlich wirksame und fristgebundene Erklärung bezeichnet") (r.onTime ·)) legalReceipt,
   referred "2345-the-concrete-claim-has-been-challenged" "Der bezeichnete Anspruch ist im nachgewiesenen Umfang fristgerecht angefochten."
    [] r.exercised legalReceipt,
   referred "2345-the-burdened-debtor-may-refuse-performance-despite-time-bar"
    "Für genau die noch geschuldete Leistung ist die Anfechtbarkeitseinrede möglich. Die Frist des § 2082 sperrt diese gesonderte Einrede nicht."
    [defenceSource] r.mayRefuse asOf,
   referred "2345-verified-forgiveness-excludes-the-claim-challenge"
    "Die rechtlich bestätigte Verzeihung betrifft gerade das Verhalten, auf das die Anfechtung dieses Anspruchs gestützt wird."
    [InheritanceUnworthinessChallenge.forgivenessSource] (r.forgiveness.forgiven r.scope r.wrong) asOf]

namespace Examples

open InheritanceUnworthinessGrounds.Examples (deceptionCase matter)
open InheritanceUnworthinessChallenge.Examples (period)
open GermanLegalLean.Examples.CompulsoryShareBurdenElectionFixtures (grant allocated)

private def legacy : Claim := .legacy ⟨grant,allocated,"Anspruch aus dem konkret eingeräumten Vermächtnis W37",matter.opening,.yes⟩
private def compulsory : Claim := .compulsory CompulsoryShareTestamentaryBurden.Examples.basis

private def setup (c : Claim) : Review :=
  let scope := c.scopeFor deceptionCase
  let person := c.debtor
  let standing : Standing := ⟨scope,person,.directly (.differentLegalBenefit "Die Verbindlichkeit aus dem angegriffenen Anspruch fällt für diese Person weg" .yes)⟩
  let f : ForgivenessFile := .noneThroughOpening scope matter.opening.name .yes
  let date : Period := {period with scope,knowledge.scope := scope,knowledge.learner := person}
  let a : Declaration := ⟨scope,person,c.creditor,⟨"Eindeutig zugeordnete Abgabe C15",245,.yes⟩,
    ⟨"Rechtlicher Empfang C29",251,.yes⟩,.toTheHolder .yes,.yes,.yes⟩
  let d : Refusal := ⟨scope,person,c.creditor,"Noch ausstehende konkret geschuldete Leistung L15",.outstandingInTheClaimedScope .yes,.yes⟩
  ⟨deceptionCase,c,standing,f,date,some a,some d⟩

private def legacyReview := setup legacy
private def compulsoryReview := setup compulsory
private def delayed : Review :=
  {legacyReview with declaration := legacyReview.declaration.map (fun a => {a with receipt.atTime := 310})}
private def differentCreditor : Review :=
  {legacyReview with declaration := legacyReview.declaration.map (fun a => {a with recipient := "Gänzlich anderes Geschäft"})}
private def alreadyPerformed : Review := {legacyReview with refusal := legacyReview.refusal.map (fun a =>
  {a with duty := .fulfilled ⟨"Wirksame vollständige Erfüllung M10",221,.yes⟩ .yes})}
private def forgave : Review :=
  let confirmed : InheritanceUnworthinessChallenge.Forgiveness := ⟨legacyReview.scope,matter.estate.decedent,
    matter.affectedPerson,⟨"Rechtlich erhebliche Verzeihung M46",133,.yes⟩,.yes⟩
  {legacyReview with forgiveness := .recorded confirmed}
private def notYetAccrued : Review := setup (.legacy ⟨grant,allocated,legacy.id,⟨"Späterer Anfall des konkreten Vermächtnisses F11",420,.yes⟩,.unknown⟩)
private def unresolved : Review := {legacyReview with forgiveness := .unknown}
private def claimantChange : Review := {compulsoryReview with refusal := compulsoryReview.refusal.map (fun a =>
  {a with creditor := "Inhaber einer anderen Geldforderung"})}
private def differentLegacy : Claim :=
  let old := grant.legacy.scope
  let newWill := {old.gift.will with id := "Weitere Verfügung mit gleicher Forderungskennung"}
  let newScope := {old with gift := {old.gift with will := newWill,clause := "Eigenständige Klausel X78"},extent := "Gesonderter Gegenstand X78"}
  let l : TestamentaryLegacyAllocation.Legacy := ⟨newScope,.yes⟩
  let beneficiary : TestamentaryLegacyElection.ElectiveGift := ⟨l,matter.affectedPerson,.yes⟩
  let bearer : TestamentaryLegacyAllocation.Burden.Facts := ⟨l,legacy.debtor,
    ⟨newScope.key,legacy.debtor,.heir,matter.estate.asOf,.yes⟩,
    .noOtherInstruction ⟨newScope.key,"Keine abweichende Belastungsanordnung",.yes⟩⟩
  .legacy ⟨beneficiary,bearer,legacy.id,matter.opening,.yes⟩
private def secondWillWithSameLabel : Review := {legacyReview with claim := differentLegacy}
private def aliasOfOffence : Review := {legacyReview with declaration := legacyReview.declaration.map (fun a =>
  {a with act.name := deceptionCase.grounding.conduct.occurrence.name})}
private def noAdvantage : Review := {legacyReview with standing.benefit := .directly .noLegalBenefit}
private def openGuard (g : Guard) : Bool := !g.established && !g.established false

set_option maxHeartbeats 90000000
set_option maxRecDepth 19000

theorem the_legacy_and_compulsory_claims_can_be_challenged_in_their_own_legal_relation :
    legacyReview.avoidable.established && legacyReview.exercised.established &&
    compulsoryReview.avoidable.established && compulsoryReview.exercised.established &&
    differentCreditor.exercised.established false && claimantChange.mayRefuse.established false &&
    forgave.avoidable.established false && forgave.exercised.established false && openGuard unresolved.avoidable := by decide +kernel

theorem the_separate_defence_survives_expiry_but_presupposes_an_outstanding_identified_claim :
    delayed.exercised.established false && delayed.mayRefuse.established &&
    compulsoryReview.mayRefuse.established && alreadyPerformed.mayRefuse.established false &&
    notYetAccrued.mayRefuse.established false && forgave.mayRefuse.established false := by decide +kernel

theorem precise_claim_identity_and_actual_standing_remain_required_for_all_claim_routes :
    (differentLegacy.bound matter).established && differentLegacy.id == legacy.id &&
    secondWillWithSameLabel.exercised.established false && secondWillWithSameLabel.mayRefuse.established false &&
    aliasOfOffence.exercised.gaps.any (·.evidence == .disputed) &&
    (noAdvantage.declaration.any (fun a => (noAdvantage.onTime a).established false)) := by decide +kernel

private def row (id description : String) (r : Review) : PackageCase :=
  ⟨"IUCL-" ++ id,description,r.findings,some matter.estate.asOf,[],
   ["Anspruch, einschlägige Verfehlung, wahre Fristwirkung, Erklärung und tatsächliche Leistungsverpflichtung werden auf derselben konkreten Forderung geprüft."]⟩

def cases : List PackageCase := [
  row "ACTUAL-CHALLENGE-OF-LEGACY-CLAIM" "Der konkrete Vermächtnisanspruch ist entstanden. Der durch den Wegfall begünstigte Verpflichtete ficht ihn wegen der zugeordneten Verfehlung fristgerecht auf dem konkret rechtswirksam festgestellten Weg an." legacyReview,
  row "ACTUAL-CHALLENGE-OF-COMPULSORY-CLAIM" "Bei dem benannten Erben ist für genau diesen Pflichtteilsanspruch dieselbe konkret qualifizierte Verfehlung einschlägig. Die nachgewiesene Anspruchsanfechtung richtet sich an die konkrete Pflichtteilsberechtigte." compulsoryReview,
  row "SEPARATE-DEFENCE-AFTER-YEAR-EXPIRES" "Die wirksam zugeordnete Erklärung erreicht den richtigen Gegner erst nach Ablauf der Jahresfrist. Dieselbe noch ausstehende Leistung ist weiter anhand der Anfechtbarkeitseinrede zu prüfen." delayed,
  row "NOT-THAT-CLAIM-HOLDER" "Eine Erklärung wird gegenüber einer anderen Person abgegeben. Der tatsächlich zugeordnete Inhaber ist davon verschieden." differentCreditor,
  row "ESTABLISHED-FULLY-PERFORMED-OBLIGATION" "Im Zuge der Fallakte wird die genau bezeichnete Pflicht vor dem Bewertungsstichtag nachweislich vollständig erfüllt. Eine künftig zu verweigernde Leistung aus dieser Pflicht besteht nicht." alreadyPerformed,
  row "FORGIVEN-BEFORE-THE-CLAIM" "Der Erblasser hat zu Lebzeiten im genau zugeordneten Umfang verziehen. Dieser Grund steht für die Anspruchsanfechtung nicht zur Verfügung." forgave,
  row "CLAIM-HAS-NOT-ACCRUED-AT-REFERENCE-TIME" "Das Vermächtnis ist dem Grunde nach bestimmt. Der konkret betrachtete Anspruch ist zum angegebenen Prüfzeitpunkt nicht als entstanden belegt." notYetAccrued,
  row "FORGIVENESS-UNASSESSED" "Die Akte enthält noch keinen rechtlich abschließenden Befund zur möglichen Verzeihung dieses Verhaltens." unresolved,
  row "OTHER-PERFORMANCE-CREDITOR" "Die geprüfte Verpflichtung betrifft eine andere Person als die konkret bezeichnete Pflichtteilsberechtigte." claimantChange,
  row "TWO-DISPOSITIONS-WITH-SAME-CLAIM-LABEL" "Ein zweiter selbständiger Vermächtnisanspruch aus einem anderen Testament verwendet dieselbe eingegebene Forderungskennung. Erklärung und Einrede sind nur für die zuerst bezeichnete Zuwendung gebunden." secondWillWithSameLabel,
  row "DECLARATION-AND-MISCONDUCT-USE-SAME-EVENT-ID" "Tatsächlich belegt sind die frühere Verfehlung und die später abgegebene Anspruchsanfechtung jeweils mit derselben Ereigniskennung." aliasOfOffence,
  row "CLAIM-CHALLENGER-LACKS-THE-LEGAL-BENEFIT" "Die Erklärung ginge kalendarisch rechtzeitig zu. Der Anfechtende hat nach dem geprüften Befund keinen eigenen rechtlichen Vorteil aus dem Wegfall dieses Anspruchs." noAdvantage]

end Examples

def package : Package := ⟨"inheritance-unworthiness-claims","Vermächtnis- und Pflichtteilsunwürdigkeit nach § 2345 BGB",Examples.cases⟩

end GermanLegalLean.BGB.InheritanceUnworthinessClaims
