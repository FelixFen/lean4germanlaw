import GermanLegalLean.Statutes.BGB.MandatePerformance
import GermanLegalLean.Statutes.BGB.Form
import GermanLegalLean.Statutes.BGB.Obligations
import GermanLegalLean.Statutes.BGB.PerformanceBreach

namespace GermanLegalLean.BGB.PaidBusinessManagement

open MandatePerformance (Ref NonAcceptance publicRejectionSource privateRejectionSource)
open PerformanceBreach (Occurrence)
open Obligations (Datum)

abbrev importSource := "bgb.675.1.1.apply-enumerated-mandate-provisions-to-paid-business-management"
abbrev specialSource := "bgb.675.1.1.special-rules-in-this-subtitle-prevail"
abbrev terminationSource := "bgb.675.1.1.section-671-paragraph-2-only-with-fristless-termination-right"
abbrev adviceSource := "bgb.675.2.1.advice-alone-does-not-create-a-damages-duty"
abbrev liabilitySource := "bgb.675.2.1.contract-tort-and-other-statutory-liability-remain-available"
abbrev competitionSource := "bgb.675.3.1.text-form-for-registration-for-third-party-prize-games"

def fact (source label : String) (status : Evidence) : Guard := .fact label status [source]
def gap (source label : String) : Guard := fact source label .unknown

def chronology (source : String) (events : List Occurrence) : Guard :=
  let observed := events.filter (fun event => event.established == .yes && !event.name.isEmpty)
  if observed.any (fun first => observed.any (fun second => first.name == second.name && first.atTime != second.atTime)) then
    fact source "Dieselbe Ereigniskennung erscheint mit verschiedenen festgestellten Zeiten" .disputed
  else .top

def ordered (source caption : String) (before after : Occurrence) (atSharedMark : Evidence) : Guard :=
  if before.name == after.name then fact source "Die unabhängig bezeichneten Vorgänge tragen dieselbe Ereigniskennung" .disputed
  else if before.atTime == after.atTime then fact source (caption ++ " bei gleicher Zeitmarke") atSharedMark
  else .check caption (before.atTime < after.atTime)

inductive MandateProvision where
  | rejectionNotice | instructionDeviation | information | surrender | interest
  | advance | expenses | principalDeath | agentDeath | relianceOnContinuance | terminationProtection
  deriving BEq, DecidableEq, Repr

def MandateProvision.location : MandateProvision → String
  | .rejectionNotice => "§ 663 BGB"
  | .instructionDeviation => "§ 665 BGB"
  | .information => "§ 666 BGB"
  | .surrender => "§ 667 BGB"
  | .interest => "§ 668 BGB"
  | .advance => "§ 669 BGB"
  | .expenses => "§ 670 BGB"
  | .principalDeath => "§ 672 BGB"
  | .agentDeath => "§ 673 BGB"
  | .relianceOnContinuance => "§ 674 BGB"
  | .terminationProtection => "§ 671 Abs. 2 BGB"

inductive AgreementKind where
  | service | work | other | unknown | disputed
  deriving Repr

def AgreementKind.covered : AgreementKind → Guard
  | .service => fact importSource "Der zugrunde liegende Vertrag ist ein Dienstvertrag" .yes
  | .work => fact importSource "Der zugrunde liegende Vertrag ist ein Werkvertrag" .yes
  | .other => fact importSource "Der zugrunde liegende Vertrag ist ein Dienst- oder Werkvertrag" .no
  | .unknown => gap importSource "Rechtliche Einordnung des Vertrags als Dienst- oder Werkvertrag"
  | .disputed => fact importSource "Vertragstyp ist streitig" .disputed

structure Agreement where
  ref : Ref
  kind : AgreementKind
  concluded : Occurrence
  asOf : Tick
  sourceVersionApplies : Evidence := .unknown
  businessManagementForThePrincipal : Evidence := .unknown
  operativeAsThisBusinessManagementAgreement : Evidence := .unknown
  deriving Repr

def Agreement.applies (a : Agreement) : Guard := .all [
  a.ref.identified,a.kind.covered,
  .check "Der ermittelte Vertragsschluss ist als Vorgang bezeichnet" !a.concluded.name.isEmpty,
  a.concluded.observed a.asOf "Der bezeichnete Dienst- oder Werkvertrag wurde geschlossen" [importSource],
  fact importSource "Die gepinnte Rechtsfassung gilt für die konkrete Geschäftsbesorgung" a.sourceVersionApplies,
  fact importSource "Gegenstand des Vertrags ist die Besorgung des genau zugeordneten fremden Geschäfts"
    a.businessManagementForThePrincipal,
  fact importSource "Die Wirksamkeit des konkret geprüften Geschäftsbesorgungsvertrags ist nach den einschlägigen Regeln festgestellt"
    a.operativeAsThisBusinessManagementAgreement]

inductive Subtitle where
  | businessManagement | paymentServices
  deriving BEq, Repr

inductive BusinessSection where
  | general | standardInformation | securitiesOrders
  deriving Repr

inductive RuleSection where
  | businessManagement (provision : BusinessSection)
  | payment675 (suffix : Char)
  | payment676 (suffix : Option Char)
  | elsewhere (citation : String)
  deriving Repr

def RuleSection.citation : RuleSection → String
  | .businessManagement .general => "§ 675 BGB"
  | .businessManagement .standardInformation => "§ 675a BGB"
  | .businessManagement .securitiesOrders => "§ 675b BGB"
  | .payment675 letter => s!"§ 675{letter} BGB"
  | .payment676 letter => "§ 676" ++ (letter.map String.singleton |>.getD "") ++ " BGB"
  | .elsewhere citation => citation

def RuleSection.belongs (ruleSection : RuleSection) (subtitle : Subtitle) : Bool :=
  match ruleSection,subtitle with
  | .businessManagement _, .businessManagement => true
  | .payment675 letter, .paymentServices => 'c' ≤ letter && letter ≤ 'z'
  | .payment676 none, .paymentServices => true
  | .payment676 (some letter), .paymentServices => 'a' ≤ letter && letter ≤ 'c'
  | _,_ => false

inductive SpecialProvision where
  | noneInScope (allRelevantSpecialProvisionsReviewed : Evidence)
  | identified (ruleSection : RuleSection) (pinpoint : String) (displacesThisCorrespondingRule : Evidence)
      (remainingSpecialProvisionsReviewed : Evidence := .unknown)
  | unknown | disputed
  deriving Repr

def SpecialProvision.displaces (p : SpecialProvision) (provision : MandateProvision) (subtitle : Subtitle)
    (source : String) : Guard :=
  match p with
  | .noneInScope reviewed =>
    fact source (provision.location ++ " wird durch eine andere Regel dieses Untertitels verdrängt") (absentEvidence reviewed)
  | .identified ruleSection pinpoint displacement _ => .all [
    .check "Normstelle und Zugehörigkeit der Bestimmung zum maßgeblichen Untertitel sind geprüft"
      (!pinpoint.isEmpty && ruleSection.belongs subtitle),
    fact source (ruleSection.citation ++ " (" ++ pinpoint ++ ") verdrängt im hier geprüften Umfang " ++ provision.location) displacement]
  | .unknown => gap source ("Vorrang einer abweichenden Vorschrift dieses Untertitels gegenüber " ++ provision.location)
  | .disputed => fact source ("Anwendbarkeit einer abweichenden Regel zu " ++ provision.location ++ " ist streitig") .disputed

def SpecialProvision.allowsReference (p : SpecialProvision) (provision : MandateProvision) (subtitle : Subtitle)
    (source : String) : Guard := .all [
  .deny (p.displaces provision subtitle source),
  match p with
  | .identified _ _ _ checked => fact source "Weitere mögliche Sonderbestimmungen des einschlägigen Untertitels sind beurteilt"
      (if checked == .no then .unknown else checked)
  | _ => .top]

structure ReferenceReview where
  contract : String
  provision : MandateProvision
  exception : SpecialProvision
  obligatedPartyCanTerminateWithoutNotice : Evidence := .unknown
  deriving Repr

def ReferenceReview.relevant (r : ReferenceReview) (a : Agreement) : Guard := .all [
  a.applies,
  .check "Verweisprüfung ist dem konkreten Geschäftsbesorgungsvertrag zugeordnet" (r.contract == a.ref.id),
  if r.provision == .terminationProtection then
    fact terminationSource "Gerade der Verpflichtete hat für diesen Vertrag ein Recht zur Kündigung ohne Einhaltung einer Kündigungsfrist"
      r.obligatedPartyCanTerminateWithoutNotice
  else fact importSource (r.provision.location ++ " gehört zu den ausdrücklich genannten Verweisungszielen") .yes]

def ReferenceReview.corresponds (r : ReferenceReview) (a : Agreement) : Guard :=
  .all [r.relevant a,r.exception.allowsReference r.provision .businessManagement specialSource]

def ReferenceReview.preempted (r : ReferenceReview) (a : Agreement) : Guard :=
  .all [r.relevant a,r.exception.displaces r.provision .businessManagement specialSource]

def evaluatedNonAcceptanceOffer (n : NonAcceptance) (source : String)
    (rejectedAfterOfferAtSameMark : Evidence) : Guard :=
  let offer := n.offer
  .all [offer.ref.identified,
    offer.request.bound offer.ref offer.asOf offer.ref.principal offer.ref.agent offer.ref.business source
      "Das konkrete Angebot ist dem Geschäftsbesorger tatsächlich zugegangen",
    fact source "Das bezeichnete Angebot gehört zu dieser Geschäftsbesorgung für den anderen Teil"
      offer.forPrincipal,
    fact source "Der geprüfte Antrag ist rechtswirksam zugegangen und gilt im maßgeblichen Rechtsstand" offer.requestIsBindingOffer,
    fact source "Der gepinnte Rechtsstand ist auf den vorgelagerten Vorgang anwendbar" offer.pinnedLawApplies,
    .check "Bestellung oder Erbieten betrifft dieselbe Person und das bezeichnete Geschäft"
      (n.coverage.ref == offer.ref && !n.coverage.id.isEmpty && !n.settledAt.name.isEmpty),
    fact source "Bestellung oder Erbieten umfasst das im Antrag bezeichnete Geschäft" n.coverage.offeredServiceCoversBusiness,
    n.settledAt.observed offer.asOf "Nichtannahme dieses Angebots ist tatsächlich eingetreten" [source],
    ordered source "Die Nichtannahme folgt auf das Angebot" offer.request.point.event n.settledAt rejectedAfterOfferAtSameMark,
    fact source "Der zur Geschäftsbesorgung Angesprochene hat den konkreten Antrag nicht angenommen" n.definitiveNonAcceptance]

def nonAcceptancePositionForNotice (n : NonAcceptance) : Guard := .any [
  fact publicRejectionSource "Geschäftsbesorger ist für solche Geschäfte öffentlich bestellt" n.coverage.publicAppointment,
  fact publicRejectionSource "Geschäftsbesorger hat sich zur Besorgung solcher Geschäfte öffentlich erboten" n.coverage.publicOffer,
  fact privateRejectionSource "Geschäftsbesorger hat sich gerade gegenüber diesem Antragsteller erboten" n.coverage.personallyOfferedToPrincipal]

def nonAcceptanceNoticeProvided (n : NonAcceptance) (afterNonAcceptanceAtSameMark : Evidence) : Guard :=
  let ref := n.offer.ref
  n.indication.guard "Unverzügliche Anzeige für diese Ablehnung" [publicRejectionSource,privateRejectionSource] fun indication =>
    .all [indication.bound ref n.offer.asOf ref.agent ref.principal n.settledAt.name publicRejectionSource
      "Die Nichtannahme gerade dieses Antrags wurde seinem Antragsteller angezeigt",
      ordered publicRejectionSource "Die tatsächliche Anzeige folgt auf die Nichtannahme"
        n.settledAt indication.point.event afterNonAcceptanceAtSameMark,
      fact publicRejectionSource "Anzeige ist ohne schuldhaftes Zögern erfolgt" n.immediateWithoutCulpableDelay]

structure RejectedOfferReview where
  request : NonAcceptance
  kind : AgreementKind
  offeredPaidBusinessManagementAsContract : Evidence := .unknown
  exception : SpecialProvision
  rejectedAfterOfferAtSameMark : Evidence := .unknown
  noticeAfterRejectionAtSameMark : Evidence := .unknown
  deriving Repr

def RejectedOfferReview.mustReportRejection (r : RejectedOfferReview) : Guard := .all [
  r.kind.covered,
  if r.offeredPaidBusinessManagementAsContract == .yes && r.request.offer.gratuitous == .yes then
    fact importSource "Derselbe Antrag sieht nach den Belegen zugleich entgeltliche und unentgeltliche Geschäftsbesorgung vor" .disputed
  else .top,
  fact importSource "Der abgelehnte Antrag war auf einen Dienst- oder Werkvertrag zur entgeltlichen Geschäftsbesorgung gerichtet"
    r.offeredPaidBusinessManagementAsContract,
  evaluatedNonAcceptanceOffer r.request importSource r.rejectedAfterOfferAtSameMark,
  nonAcceptancePositionForNotice r.request,
  r.exception.allowsReference .rejectionNotice .businessManagement specialSource]

def RejectedOfferReview.reportedPromptly (r : RejectedOfferReview) : Guard :=
  .all [r.mustReportRejection,nonAcceptanceNoticeProvided r.request r.noticeAfterRejectionAtSameMark]

inductive AdviceKind where
  | advice | recommendation | other | unknown | disputed
  deriving Repr

def AdviceKind.covered : AdviceKind → Guard
  | .advice => fact adviceSource "Die konkrete Äußerung erteilt einen Rat" .yes
  | .recommendation => fact adviceSource "Die konkrete Äußerung gibt eine Empfehlung" .yes
  | .other => fact adviceSource "Die konkrete Äußerung ist Rat oder Empfehlung" .no
  | .unknown => gap adviceSource "Rechtliche Einordnung der Äußerung als Rat oder Empfehlung"
  | .disputed => fact adviceSource "Rechtliche Einordnung der Äußerung ist streitig" .disputed

structure AdviceCase where
  id : String
  adviser : String
  addressee : String
  damageId : String
  kind : AdviceKind
  asOf : Tick
  given : Occurrence
  followed : Occurrence
  damage : Occurrence
  versionApplies : Evidence := .unknown
  addressedToThisPerson : Evidence := .unknown
  thisPersonFollowedThisSpecificAdvice : Evidence := .unknown
  identifiedDamageResultsFromThisFollowing : Evidence := .unknown
  followingAfterAdviceAtSameMark : Evidence := .unknown
  damageAfterFollowingAtSameMark : Evidence := .unknown
  deriving Repr

def AdviceCase.context (a : AdviceCase) : Guard := .all [
  .check "Rat, Auskunftsperson, Empfänger und betroffene Schadensposition sind bestimmt"
    (!a.id.isEmpty && !a.adviser.isEmpty && !a.addressee.isEmpty && a.addressee != a.adviser && !a.damageId.isEmpty &&
      !a.given.name.isEmpty && !a.followed.name.isEmpty && !a.damage.name.isEmpty),
  a.kind.covered,
  a.given.observed a.asOf "Der konkrete Rat wurde tatsächlich erteilt" [adviceSource],
  a.followed.observed a.asOf "Der Empfänger hat den Rat tatsächlich befolgt" [adviceSource],
  a.damage.observed a.asOf "Der konkret bezeichnete Schaden ist eingetreten" [adviceSource],
  chronology adviceSource [a.given,a.followed,a.damage],
  ordered adviceSource "Die Befolgung folgt auf den konkreten Rat" a.given a.followed a.followingAfterAdviceAtSameMark,
  if a.followed.name == a.damage.name && a.followed.atTime == a.damage.atTime then
    fact adviceSource "Befolgung und daraus folgender Schaden sind im selben Vorgang belegt" a.damageAfterFollowingAtSameMark
  else ordered adviceSource "Der behauptete Schaden folgt auf die Befolgung" a.followed a.damage a.damageAfterFollowingAtSameMark,
  fact adviceSource "Gepinnte Normfassung ist auf den Rat anwendbar" a.versionApplies,
  fact adviceSource "Die Empfehlung wurde gerade der beurteilten Person erteilt" a.addressedToThisPerson,
  fact adviceSource "Der Empfänger ist gerade dem geprüften Rat gefolgt" a.thisPersonFollowedThisSpecificAdvice,
  fact adviceSource "Genau diese Schadensposition ist durch Befolgung gerade dieses Rats entstanden"
    a.identifiedDamageResultsFromThisFollowing]

def AdviceCase.adviceAloneCreatesNoLiability (a : AdviceCase) : Guard :=
  .all [a.context,fact adviceSource "Die Erteilung des Rats für sich begründet keine Pflicht zum Ersatz dieses Schadens" .yes]

inductive OtherResponsibility where
  | contract (agreement : String) | tort (tortPosition : String) | statute (provision : String)
  deriving Repr

def OtherResponsibility.identity : OtherResponsibility → String
  | .contract agreement => agreement
  | .tort position => position
  | .statute provision => provision

structure ResponsibilityReview where
  advice : String
  respondent : String
  injured : String
  damage : String
  ground : OtherResponsibility
  liabilityForThisDamageEstablished : Evidence := .unknown
  deriving Repr

def ResponsibilityReview.remainsApplicable (r : ResponsibilityReview) (a : AdviceCase) : Guard := .all [
  a.context,
  .check "Die selbständige Haftungsgrundlage betrifft genau denselben Rat, Schaden und dieselben Beteiligten"
    (r.advice == a.id && r.respondent == a.adviser && r.injured == a.addressee && r.damage == a.damageId &&
      !r.ground.identity.isEmpty),
  fact liabilitySource "Die bezeichnete Verantwortung besteht nach einer eigenständig geprüften vertraglichen, deliktischen oder gesetzlichen Grundlage"
    r.liabilityForThisDamageEstablished]

structure GameRegistration where
  contract : String
  serviceProvider : String
  customer : String
  externalOperator : String
  game : String
  conclusion : Occurrence
  asOf : Tick
  versionApplies : Evidence := .unknown
  promisesThisCustomersRegistrationOrApplication : Evidence := .unknown
  thisPrizeGameIsConductedByTheNamedOperator : Evidence := .unknown
  deriving Repr

def GameRegistration.textFormRequired (g : GameRegistration) : Guard := .all [
  .check "Die Parteien, das Spiel und sein von beiden Parteien verschiedener Veranstalter sind bestimmt"
    (!g.contract.isEmpty && !g.serviceProvider.isEmpty && !g.customer.isEmpty && g.customer != g.serviceProvider &&
      !g.externalOperator.isEmpty && g.externalOperator != g.customer && g.externalOperator != g.serviceProvider && !g.game.isEmpty),
  .check "Die konkret beurteilte Abschlussvereinbarung ist als Vorgang identifiziert" !g.conclusion.name.isEmpty,
  g.conclusion.observed g.asOf "Die beiden Parteien haben sich über die bezeichnete Geschäftsbesorgung geeinigt" [competitionSource],
  fact competitionSource "Die gepinnte Normfassung war auf den bezeichneten Abschluss anwendbar" g.versionApplies,
  fact competitionSource "Ein Teil verpflichtet sich, die Anmeldung oder Registrierung gerade des anderen Teils für dieses Gewinnspiel zu bewirken"
    g.promisesThisCustomersRegistrationOrApplication,
  fact competitionSource "Das konkret bezeichnete Gewinnspiel wird rechtlich von diesem Dritten durchgeführt"
    g.thisPrizeGameIsConductedByTheNamedOperator]

structure RegistrationDocuments where
  contract : String
  first : String
  second : String
  formation : Occurrence
  declarationOfProvider : Form.DeclarationFacts
  declarationOfCustomer : Form.DeclarationFacts
  theseAreTheOperativeDeclarationsAtConclusion : Evidence := .unknown
  deriving Repr

def RegistrationDocuments.bound (d : RegistrationDocuments) (g : GameRegistration) : Guard := .all [
  .check "Die Formprüfung umfasst die abschließenden Erklärungen beider Beteiligten genau dieses Vertrags"
    (d.contract == g.contract && d.first == g.serviceProvider && d.second == g.customer &&
      d.formation.name == g.conclusion.name && d.formation.atTime == g.conclusion.atTime),
  fact competitionSource "Die genannten beiderseitigen Erklärungen sind rechtlich dem konkreten Vertragsschluss zugeordnet"
    d.theseAreTheOperativeDeclarationsAtConclusion]

def RegistrationDocuments.textFormComplied (d : RegistrationDocuments) (g : GameRegistration) : Guard :=
  .all [g.textFormRequired,d.bound g,Form.textForm {declarations := .bilateral d.declarationOfProvider d.declarationOfCustomer}]

def RegistrationDocuments.invalidForMissingTextForm (d : RegistrationDocuments) (g : GameRegistration)
    (statutoryExceptionForThisTransaction : Evidence) : Guard :=
  let request : Form.Request := {
    subject := g.contract
    kind := .text
    origin := .statutory
    requirementEstablished := .yes
    statutoryConsequenceVaries := statutoryExceptionForThisTransaction
    facts := {declarations := .bilateral d.declarationOfProvider d.declarationOfCustomer} }
  .all [g.textFormRequired,d.bound g,Form.nullity request]

end GermanLegalLean.BGB.PaidBusinessManagement
