import GermanLegalLean.Statutes.BGB.JointTestamentInterdependence
import GermanLegalLean.Statutes.BGB.JointTestamentCustody
import GermanLegalLean.Statutes.BGB.Receipt
import GermanLegalLean.Statutes.BGB.Form

namespace GermanLegalLean.BGB.JointTestamentWithdrawal

open JointTestamentForms (Originator)
open JointTestamentInterdependence (Interdependence Disposition Episode Result)
open JointTestamentMutualAppointment (DeathProof)
open PerformanceBreach (Occurrence)
open TestamentRevocationSequence (SubsequentRevocation)
open TestamentaryDesignations (Will)

abbrev livingSource := "bgb.2271.1.1.revocation-while-both-live-requires-the-corresponding-procedure-of-2296"
abbrev newWillSource := "bgb.2271.1.2.later-will-alone-cannot-unilaterally-revoke-while-other-lives"
abbrev extinctSource := "bgb.2271.2.1.ordinary-right-of-revocation-ends-on-death-of-other-spouse"
abbrev renunciationSource := "bgb.2271.2.1.survivor-can-cancel-after-disclaiming-specific-benefit"
abbrev misconductSource := "bgb.2271.2.2.cancellation-after-acceptance-subject-to-2294-and-2336"
abbrev descendantSource := "bgb.2271.3.1.corresponding-restrictions-for-a-benefited-mandatory-share-descendant"

private def fact (source label : String) (e : Evidence) : Guard := .fact label e [source]
private def gap (source label : String) : Guard := fact source label .unknown
private def emit (id subject outcome source : String) (g : Guard) (t : Option Tick := none) : Branch String :=
  ⟨id,[source],subject,outcome,g,if g.established then t else none⟩

private def follows (t before : Tick) (source : String) : Guard :=
  if t == before then gap source "Reihenfolge der rechtlich getrennten Ereignisse an derselben Zeitmarke ist festgestellt"
  else .check "Der bezeichnete Vorgang folgt dem rechtlich maßgeblichen früheren Ereignis" (before < t)

structure Scope where
  linked : Interdependence
  actingSpouse : Originator
  independentOperativeLink : Evidence := .unknown
  deriving Repr

def Scope.instrument (s : Scope) : Will := (s.linked.pair.joint.part s.actingSpouse).will
def Scope.other (s : Scope) : Will := (s.linked.pair.joint.part s.actingSpouse.other).will
def Scope.clause (s : Scope) : Disposition := s.linked.pair.side s.actingSpouse
def Scope.subject (s : Scope) : String := s.instrument.id ++ " · " ++ s.instrument.testator ++ " · " ++ s.clause.clause

def Scope.bound (s : Scope) (source : String) : Guard := .all [
  s.linked.pair.covered,s.linked.relation,
  fact source "Das bezeichnete Verfügungspaar ist abgesehen von dem hier geprüften Widerrufs- oder Aufhebungsgrund rechtlich relevant"
    s.independentOperativeLink]

def Scope.afterExecution (s : Scope) (t : Tick) (source : String) : Guard := .all [
  .check "Der Vorgang liegt spätestens am Bewertungsstichtag" (t ≤ s.instrument.review.asOf),
  match s.instrument.executed.time,s.other.executed.time with
  | some a,some b => follows t (max a b) source
  | _,_ => gap source "Beide gemeinsame Errichtungsbeiträge sind zum späteren Vorgang geordnet"]

structure Lifetimes where
  acting : String
  other : String
  reference : Tick
  actingAlive : Evidence := .unknown
  otherAlive : Evidence := .unknown
  deriving Repr

def Lifetimes.bothLive (l : Lifetimes) (s : Scope) (stamp : Tick) (source : String) : Guard := .all [
  .check "Lebensdaten betreffen beide konkret bezeichneten Ehegatten im maßgeblichen Zeitpunkt"
    (l.acting == s.instrument.testator && l.other == s.other.testator && l.reference == stamp),
  fact source "Der widerrufende Ehegatte lebte im konkret geprüften Zeitpunkt" l.actingAlive,
  fact source "Der andere Ehegatte lebte im konkret geprüften Zeitpunkt" l.otherAlive]

inductive NoticeDelivery where
  | useReceiptRules (evidence : Receipt.Case)
  | separatelyAssessed (declaration recipient : String) (legalReceipt : Occurrence) (effectiveAccess : Evidence)
  | unknown | disputed
  deriving Repr

def NoticeDelivery.checked (d : NoticeDelivery) (s : Scope) (declaration : String) (madeAt : Tick) : Guard × Option Tick :=
  match d with
  | .useReceiptRules r =>
    let target := Guard.check "Zugangsprüfung gehört zu derselben Erklärung, Abgabe, anderen Person und Bewertung"
      (r.declaration == declaration && r.addressee == s.other.testator && r.madeAt == madeAt &&
        r.asOf == s.instrument.review.asOf)
    match r.toStamp? declaration s.other.testator with
    | some verified => (.all [target,r.firstAccessGuard verified.time],some verified.time)
    | none => (.all [target,gap livingSource "Rechtlich maßgeblicher Zugang nach §§ 130 und 131 ist für die Erklärung bestimmt"],none)
  | .separatelyAssessed id person received effective =>
    let proof := Guard.all [
      .check "Extern geprüfter Zugang gehört zu derselben Erklärung und zum anderen Ehegatten"
        (id == declaration && person == s.other.testator && !received.name.isEmpty && id != received.name),
      received.observed s.instrument.review.asOf "Rechtlich maßgeblicher Zugang der persönlich abgegebenen Erklärung" [livingSource],
      fact livingSource "Der Zugang dieser Erklärung zum bezeichneten Zeitpunkt ist gesondert rechtlich festgestellt" effective]
    (proof,some received.atTime)
  | .unknown => (gap livingSource "Zeitpunkt des rechtlich maßgeblichen Zugangs beim anderen Ehegatten",none)
  | .disputed => (fact livingSource "Rechtlich maßgeblicher Zugang beim anderen Ehegatten ist streitig" .disputed,none)

structure LivingNotice where
  author : String
  intendedRecipient : String
  testament : String
  clause : String
  issued : Occurrence
  personallyMade : Evidence := .unknown
  legallyCapableOfMakingThisDeclarationAtIssue : Evidence := .unknown
  hasConcreteRevocationMeaning : Evidence := .unknown
  deed : Form.Facts
  receipt : NoticeDelivery := .unknown
  lifeWhenIssued : Lifetimes
  lifeAtReceipt : Lifetimes
  deriving Repr

private def LivingNotice.sameReception (n : LivingNotice) (r : Receipt.Case) : Bool :=
  r.declaration == n.issued.name && r.addressee == n.intendedRecipient && r.madeAt == n.issued.atTime

def LivingNotice.formWithReception (n : LivingNotice) : Guard :=
  match n.receipt with
  | .useReceiptRules r =>
    let conflict := match n.deed.jointNotarialRecording,r.notariallyRecorded with
      | .yes,.no | .no,.yes => true
      | _,_ => false
    if n.sameReception r && conflict then
      fact livingSource "Abgabe- und Zugangsakte widersprechen einander zur tatsächlichen Beurkundung dieser Erklärung" .disputed
    else Form.notarialForm n.deed
  | _ => Form.notarialForm n.deed

def LivingNotice.consistentReception (n : LivingNotice) (when : Option Tick) : Guard :=
  match n.receipt with
  | .useReceiptRules r =>
    if !n.sameReception r then .top else
    let person := match r.recipient with
      | .agency => fact livingSource "Die Zugangsdaten führen denselben persönlich bezeichneten Ehegatten als Behörde" .disputed
      | _ => .top
    let contradictedLife := r.changes.any fun change =>
      match change.kind with
      | .death => change.occurred == .yes &&
        ((change.time ≤ n.issued.atTime && n.lifeWhenIssued.actingAlive == .yes) ||
          when.any (fun received => change.time ≤ received && n.lifeAtReceipt.actingAlive == .yes))
      | .incapacity => false
    let timely := if contradictedLife then
      fact livingSource "Die Zugangsdaten belegen den Tod der erklärenden Person vor einer positiv festgestellten Lebenszeit derselben Person"
        .disputed
      else .top
    .all [person,timely]
  | _ => .top

def LivingNotice.effective (n : LivingNotice) (s : Scope) : Guard :=
  let (access,when) := n.receipt.checked s n.issued.name n.issued.atTime
  .all [s.bound livingSource,s.afterExecution n.issued.atTime livingSource,
    .check "Der Widerruf betrifft die genau bezeichnete eigene wechselbezügliche Verfügung und den anderen Ehegatten"
      (n.author == s.instrument.testator && n.intendedRecipient == s.other.testator && n.testament == s.instrument.id &&
        n.clause == s.clause.clause && !n.issued.name.isEmpty),
    n.issued.observed s.instrument.review.asOf "Persönliche abzugebende Widerrufserklärung" [livingSource],
    fact livingSource "Der erklärende Ehegatte hat den Widerruf persönlich abgegeben" n.personallyMade,
    fact livingSource "Die rechtliche Fähigkeit zur Abgabe gerade dieser Erklärung war im Abgabezeitpunkt gegeben"
      n.legallyCapableOfMakingThisDeclarationAtIssue,
    fact livingSource "Der konkrete Erklärungsinhalt widerruft gerade die bezeichnete Wechselverfügung" n.hasConcreteRevocationMeaning,
    .check "Die Formprüfung betrifft eine einzelne Erklärung" !n.deed.declarations.isContract,
    n.formWithReception,
    n.lifeWhenIssued.bothLive s n.issued.atTime livingSource,
    n.consistentReception when,
    access,
    match when with
     | some t => .all [.check "Zugang liegt bei oder nach Abgabe" (n.issued.atTime ≤ t),
         n.lifeAtReceipt.bothLive s t livingSource]
     | none => gap livingSource "Beide Lebensbefunde sind zum maßgeblichen Zugangszeitpunkt zugeordnet"]

def LivingNotice.finding (n : LivingNotice) (s : Scope) : Branch String :=
  emit "2271-the-personal-notarial-revocation-took-effect-while-both-were-alive" s.subject
    "Die persönlich erklärte und notariell beurkundete Widerrufserklärung ist im erfassten Lebzeitfall dem richtigen Ehegatten zugegangen."
    livingSource (n.effective s) (n.receipt.checked s n.issued.name n.issued.atTime).2

private def recordedEvidence (g : Guard) : Evidence :=
  if g.established then .yes else if g.established false then .no
  else if g.gaps.any (·.evidence == .disputed) then .disputed else .unknown

def LivingNotice.forCounterpart (n : LivingNotice) (s : Scope) : Episode :=
  let (access,when) := n.receipt.checked s n.issued.name n.issued.atTime
  match when with
  | none => .unknown
  | some t =>
    let pair := s.linked.pair
    let counterpart := pair.side s.actingSpouse.other
    .specialRevocation ⟨s.instrument,s.clause.clause,counterpart.clause,counterpart.author,pair.joint.relation,
      ⟨"Wirksamwerden von " ++ n.issued.name,t,recordedEvidence access⟩,recordedEvidence (n.effective s)⟩

def LivingNotice.coupledEffect (n : LivingNotice) (s : Scope) : Result :=
  ⟨s.linked,s.actingSpouse,n.forCounterpart s⟩

structure NewWillAttempt where
  revocation : TestamentRevocation.RevocationByWill
  life : Lifetimes
  deriving Repr

def NewWillAttempt.barred (n : NewWillAttempt) (s : Scope) : Guard :=
  let attempt := SubsequentRevocation.testamentary n.revocation
  .all [s.bound newWillSource,attempt.revokesClause s.instrument s.clause.clause newWillSource,
    s.afterExecution attempt.time newWillSource,
    n.life.bothLive s attempt.time newWillSource]

def NewWillAttempt.finding (n : NewWillAttempt) (s : Scope) : Branch String :=
  emit "2271-a-new-disposition-alone-is-barred-as-unilateral-living-revocation" s.subject
    "Das neue Testament allein reicht zu Lebzeiten des anderen Ehegatten zur einseitigen Aufhebung der bezeichneten Verfügung nicht aus."
    newWillSource (n.barred s) (some n.revocation.power.when)

structure Survivor where
  scope : Scope
  death : DeathProof
  survivingPerson : String
  aliveAtOtherSpousesDeath : Evidence := .unknown
  deriving Repr

def Survivor.ordinaryRightExpired (s : Survivor) : Guard := .all [
  s.scope.bound extinctSource,
  s.death.bound s.scope.linked.pair.joint s.scope.actingSpouse.other extinctSource,
  s.scope.afterExecution s.death.death.atTime extinctSource,
  .check "Die überlebende und die verstorbene Person entsprechen den beiden bezeichneten Ehegatten"
    (s.survivingPerson == s.scope.instrument.testator && s.survivingPerson != s.death.person),
  fact extinctSource "Der betroffene Ehegatte hat den Tod des anderen erlebt" s.aliveAtOtherSpousesDeath]

inductive BenefitResponse where
  | accepts | disclaims | unknown | disputed
  deriving BEq, Repr

structure BenefitChoice where
  testament : String
  clauseOfOtherSpouse : String
  donor : String
  beneficiary : String
  chosen : Occurrence
  response : BenefitResponse
  legallyConcernsThisSpecificBenefit : Evidence := .unknown
  choiceIsLegallyEffective : Evidence := .unknown
  deriving Repr

def BenefitChoice.bound (c : BenefitChoice) (s : Survivor) (wanted : BenefitResponse) (source : String) : Guard :=
  let pair := s.scope.linked.pair
  let other := pair.side s.scope.actingSpouse.other
  .all [s.ordinaryRightExpired,
    .check "Die Wahl des Überlebenden betrifft die konkrete Zuwendung des verstorbenen Ehegatten"
      (c.testament == s.scope.instrument.id && c.clauseOfOtherSpouse == other.clause && c.donor == s.death.person &&
        c.beneficiary == s.survivingPerson && !c.chosen.name.isEmpty && c.chosen.name != s.death.death.name),
    other.benefits s.survivingPerson source,
    c.chosen.observed s.scope.instrument.review.asOf "Tatsächliche Entscheidung über die bezeichnete Zuwendung" [source],
    (match c.response with
     | .accepts | .disclaims => .check "Die festgestellte Entscheidung ist die geprüfte Annahme oder Ausschlagung"
         (c.response == wanted)
     | .unknown => gap source "Ob die konkrete Entscheidung Annahme oder Ausschlagung war"
     | .disputed => fact source "Annahme oder Ausschlagung der konkreten Zuwendung ist streitig" .disputed),
    .check "Zeitpunkt der Wahl liegt beim oder nach dem Erbfall"
      (s.death.death.atTime ≤ c.chosen.atTime),
    fact source "Es ist gerade das vom verstorbenen Ehegatten Zugewendete, auf das sich der Vorgang bezieht"
      c.legallyConcernsThisSpecificBenefit,
    fact source "Die Wahl wurde in diesem Fall form- und fristgemäß sowie rechtlich wirksam ausgeübt"
      c.choiceIsLegallyEffective]

structure Misconduct where
  claimant : String
  beneficiaryOfSurvivorsDisposition : String
  specificGround : String
  occurred : Occurrence
  groundWouldPermitDeprivationUnder2294 : Evidence := .unknown
  recognizedSpecialGroundUnder2333Number4 : Evidence := .unknown
  committedOffenceAndIntolerabilityAtExecution : Evidence := .unknown
  claimantProvedSpecificGround : Evidence := .unknown
  deriving Repr

structure JustifiedNewWill where
  provided : TestamentRevocation.RevocationByWill
  causeRecorded : String
  includedAllLegallyRequiredReasons : Evidence := .unknown
  deriving Repr

private def revocationIdentity : SubsequentRevocation → String
  | .testamentary r => r.power.action
  | .physical r => r.power.action
  | .returned _ released => released.handedBack.name
  | .externallyAssessed r => r.act.name

def BenefitChoice.distinctLaterRevocation (c : BenefitChoice) (act : SubsequentRevocation) (source : String) : Guard :=
  if c.chosen.name != revocationIdentity act then .top
  else if c.chosen.established == .yes && (act.effective source).established then
    fact source "Entscheidung über die Zuwendung und spätere eigene Aufhebung sind belegt, aber unter derselben Ereigniskennung geführt" .disputed
  else gap source "Die verschiedenartigen Entscheidungsvorgänge werden als getrennte Ereignisse geklärt"

def BenefitChoice.permittedRevocationForm (act : SubsequentRevocation) : Guard :=
  match act with
  | .testamentary _ | .physical _ => .top
  | .returned _ _ => .fact
    "Die allgemeine Rückgaberegel für die Abholung durch eine Person genügt bei der gemeinsamen Urschrift nach § 2272 nicht"
    .no [renunciationSource,JointTestamentCustody.jointReturnSource]
  | .externallyAssessed _ => gap renunciationSource
    "Für den extern beurteilten Aufhebungsakt sind Handlungsart und die besonderen Anforderungen bei einer gemeinsamen Urschrift geprüft"

def Misconduct.permits (m : Misconduct) (s : Survivor) (acceptance : BenefitChoice) : Guard := .all [
  acceptance.bound s .accepts misconductSource,
  .check "Genau der einschlägige Bedachte und die Person, die den rechtlichen Grund geltend macht, sind bezeichnet"
    (!m.claimant.isEmpty && !m.specificGround.isEmpty && !m.occurred.name.isEmpty),
  s.scope.clause.benefits m.beneficiaryOfSurvivorsDisposition misconductSource,
  m.occurred.observed s.scope.instrument.review.asOf "Die bezeichnete Verfehlung des Bedachten ist festgestellt" [misconductSource],
  fact misconductSource "Die Verfehlung erfüllt § 2294, gegebenenfalls bezogen auf einen hypothetisch pflichtteilsberechtigten Abkömmling"
    m.groundWouldPermitDeprivationUnder2294]

def Misconduct.effective (m : Misconduct) (s : Survivor) (acceptance : BenefitChoice)
    (changed : JustifiedNewWill) : Guard :=
  let act := SubsequentRevocation.testamentary changed.provided
  .all [m.permits s acceptance,
    act.revokesClause s.scope.instrument s.scope.clause.clause misconductSource,
    follows act.time acceptance.chosen.atTime misconductSource,
    acceptance.distinctLaterRevocation act misconductSource,
    .check "Der festgestellte Grund lag bei Errichtung der späteren Verfügung vor und ist darin konkret bezeichnet"
      (m.occurred.atTime ≤ act.time && changed.causeRecorded == m.specificGround),
    fact misconductSource "Die Grundangabe in genau dieser Verfügung erfüllt die einschlägigen Anforderungen des § 2336 Absatz 2"
      changed.includedAllLegallyRequiredReasons,
    match m.recognizedSpecialGroundUnder2333Number4 with
    | .yes => fact misconductSource "Tat und Unzumutbarkeit lagen bei konkreter Errichtung vor und sind angegeben"
        m.committedOffenceAndIntolerabilityAtExecution
    | .no => .top
    | .unknown => gap misconductSource "Ob die besonderen Tat- und Unzumutbarkeitsvoraussetzungen eingreifen"
    | .disputed => fact misconductSource "Strafbezogener Entziehungsgrund ist streitig" .disputed,
    fact misconductSource "Die bezeichnete Person hat den geltend gemachten gesetzlichen Grund bewiesen" m.claimantProvedSpecificGround]

inductive LaterRoute where
  | afterDisclaiming (choice : BenefitChoice) (act : Option SubsequentRevocation)
  | afterAccepting (choice : BenefitChoice) (ground : Misconduct) (changed : Option JustifiedNewWill)
  | unknown | disputed
  deriving Repr

def Survivor.findings (s : Survivor) (route : LaterRoute) : List (Branch String) :=
  let subject := s.scope.subject
  let expired := emit "2271-ordinary-right-expires-on-other-spouses-death" subject
    "Das gewöhnliche Widerrufsrecht der überlebenden Person erlischt beim Tod der anderen Person."
    extinctSource s.ordinaryRightExpired (some s.death.death.atTime)
  expired :: match route with
  | .afterDisclaiming choice act => [
    emit "2271-exact-disclaimer-opens-a-separate-right-to-cancel" subject
      "Nach wirksamer Ausschlagung der bezeichneten Zuwendung kann die überlebende Person diese eigene Verfügung aufheben."
      renunciationSource (choice.bound s .disclaims renunciationSource) (some choice.chosen.atTime),
    emit "2271-survivor-has-exercised-cancellation-after-disclaimer" subject
      "Die eigene Verfügung wurde nach der wirksamen Ausschlagung durch den genau bezeichneten Rechtsakt aufgehoben."
      renunciationSource (match act with
        | some r => .all [choice.bound s .disclaims renunciationSource,r.revokesClause s.scope.instrument s.scope.clause.clause renunciationSource,
            follows r.time choice.chosen.atTime renunciationSource,choice.distinctLaterRevocation r renunciationSource,
            BenefitChoice.permittedRevocationForm r]
        | none => gap renunciationSource "Tatsächlicher wirksamer Aufhebungsakt nach der Ausschlagung")
      (act.map (·.time))]
  | .afterAccepting choice ground changed => [
    emit "2271-after-acceptance-a-section-2294-ground-can-authorize-cancellation" subject
      "Nach Annahme der bezeichneten Zuwendung ist ein nach § 2294 entsprechender Aufhebungsgrund für diese Verfügung festgestellt."
      misconductSource (ground.permits s choice) (some (max ground.occurred.atTime choice.chosen.atTime)),
    emit "2271-a-concrete-will-satisfies-the-2294-and-2336-cancellation-requirements" subject
      "Die Aufhebung nach Annahme ist in der konkret geprüften späteren Verfügung unter den Voraussetzungen von §§ 2294 und 2336 erfolgt."
      misconductSource (match changed with
        | some c => ground.effective s choice c
        | none => gap misconductSource "Form, gesetzlicher Grund und Beweis für die konkrete spätere Verfügung")
      (changed.map (·.provided.power.when))]
  | .unknown => [emit "2271-specific-postdeath-routes-remain-open" subject
      "Die konkreten Voraussetzungen einer Aufhebung nach dem Tod sind noch zu klären."
      renunciationSource (.all [s.ordinaryRightExpired,gap renunciationSource "Ausschlagung, Annahme und davon abhängiger weiterer Weg"])]
  | .disputed => [emit "2271-specific-postdeath-routes-remain-open" subject
      "Die Zuordnung zur Ausschlagung oder Annahme ist streitig."
      renunciationSource (.all [s.ordinaryRightExpired,fact renunciationSource "Entscheidung über die Zuwendung ist streitig" .disputed])]

inductive ProtectiveKind where
  | statutorySubsequentHeirs
  | statutorySubsequentLegatees
  | lifetimeAdministrationWithAnnualNetIncome
  | other | unknown | disputed
  deriving Repr

structure DescendantLimitation where
  beneficiary : String
  whoQualifiesAsParent : Originator
  article : String
  mandatoryShareAndDescentLegallyEstablished : Evidence := .unknown
  kind : ProtectiveKind
  statutoryFinancialGroundAndSubstantialRisk : Evidence := .unknown
  contentConformsToTheSpecificRestriction : Evidence := .unknown
  deriving Repr

def DescendantLimitation.permitted (a : DescendantLimitation) (s : Scope) : Guard := .all [
  s.bound descendantSource,s.clause.benefits a.beneficiary descendantSource,
  .check "Spätere Schutzanordnung ist für genau den Bedachten und den zugehörigen Ehegatten bezeichnet"
    (!a.article.isEmpty && !a.beneficiary.isEmpty && a.beneficiary != (s.linked.pair.joint.part a.whoQualifiesAsParent).will.testator),
  fact descendantSource "Der bezeichnete Bedachte ist pflichtteilsberechtigter Abkömmling eines oder beider beteiligter Ehegatten"
    a.mandatoryShareAndDescentLegallyEstablished,
  match a.kind with
  | .statutorySubsequentHeirs | .statutorySubsequentLegatees | .lifetimeAdministrationWithAnnualNetIncome => .top
  | .other => .bottom
  | .unknown => gap descendantSource "Einordnung gerade dieser Schutzanordnung nach § 2338"
  | .disputed => fact descendantSource "Zulässige Art der Schutzanordnung ist streitig" .disputed,
  fact descendantSource "Verschwendung oder Überschuldung gefährdet den späteren Erwerb im gesetzlich erheblichen Umfang"
    a.statutoryFinancialGroundAndSubstantialRisk,
  fact descendantSource "Genau diese spätere Anordnung hält die sonstigen Voraussetzungen von § 2338 und § 2336 ein"
    a.contentConformsToTheSpecificRestriction]

def DescendantLimitation.finding (a : DescendantLimitation) (s : Scope) : Branch String :=
  let subject := s.subject ++ " · " ++ a.beneficiary ++ " · " ++ a.article
  let kind := match a.kind with
    | .statutorySubsequentHeirs => "Einsetzung der gesetzlichen Nacherben"
    | .statutorySubsequentLegatees => "Bestimmung der gesetzlichen Nachvermächtnisnehmer"
    | .lifetimeAdministrationWithAnnualNetIncome => "Verwaltung auf Lebenszeit mit Anspruch auf den jährlichen Reinertrag"
    | .other => "anderer rechtlicher Inhalt"
    | .unknown | .disputed => "noch zu klärender rechtlicher Inhalt"
  emit "2271-allowed-mandatory-share-protection-for-the-identified-beneficiary" subject
    s!"Die Schutzanordnung {a.article} für {a.beneficiary} mit der Wirkung {kind} ist über § 2289 Absatz 2 entsprechend eröffnet."
    descendantSource (a.permitted s)

namespace Examples

open InheritanceAcceptance (Observed)
open JointTestamentForms (JointInstrument)
open JointTestamentCustody (JointReturn)
open JointTestamentInterdependence (DispositionPair)
open TestamentCustodyAndReturn (Storage ActualReturn)
open TestamentaryDesignations.Execution (Facts)

private def a : Will := ⟨⟨"Widerrufsakte der Eheleute Dürr","Persönliche und nachträgliche Vorgänge",960,.yes⟩,
  "Gemeinschaftliches Testament D5","Ruth Dürr",Observed.at 240⟩
private def b : Will := {a with testator := "Rita Dürr",executed := Observed.at 245}
private def personal (w : Will) : Facts := ⟨w,.yes,.personal w.testator .yes⟩
private def joint : JointInstrument := ⟨personal a,personal b,"Ehe Dürr D13",.spouses .yes,.yes⟩
private def own : Disposition := ⟨a.id,"Einsetzung von Sam Dürr",a.testator,.heirAppointment,.yes,some ⟨"Sam Dürr",.yes⟩⟩
private def other : Disposition := ⟨a.id,"Einsetzung der Ehegattin",b.testator,.heirAppointment,.yes,some ⟨a.testator,.yes⟩⟩
private def pair : DispositionPair := ⟨joint,own,other⟩
private def scope : Scope := ⟨⟨pair,.dependencyEstablished .yes⟩,.first,.yes⟩
private def lifeAt (time : Tick) : Lifetimes := ⟨a.testator,b.testator,time,.yes,.yes⟩
private def issued : Occurrence := ⟨"Notarielle Erklärung D19",500,.yes⟩
private def access : Receipt.Case := {
  id := a.review.caseId
  description := "Zugang der notariell beurkundeten Widerrufserklärung"
  declaration := issued.name
  addressee := b.testator
  madeAt := 500
  asOf := a.review.asOf
  applicableText := .yes
  addressedDeclaration := .yes
  declarationMade := .yes
  inAbsence := .yes
  recipient := .capable
  notariallyRecorded := .yes
  deliveries := [⟨520,.addressee,.declaration,.yes,.yes,.yes,.unknown⟩]
  deliveryHistoryClosed := .yes
  countermandHistoryClosed := .yes }

private def notice : LivingNotice :=
  ⟨a.testator,b.testator,a.id,own.clause,issued,.yes,.yes,.yes,
    {jointNotarialRecording := .yes,judicialSettlement := .no},
    .useReceiptRules access,lifeAt 500,lifeAt 520⟩
private def noRecording : LivingNotice :=
  {notice with deed.jointNotarialRecording := .no,receipt := .useReceiptRules {access with notariallyRecorded := .no}}
private def agencyReceipt : LivingNotice := {notice with receipt := .useReceiptRules {access with recipient := .agency}}
private def earlierDeath : LivingNotice :=
  {notice with receipt := .useReceiptRules {access with changes := [⟨510,.death,.yes⟩]}}
private def opposedRecording : LivingNotice :=
  {notice with receipt := .useReceiptRules {access with notariallyRecorded := .no}}
private def changeAt (tick : Tick) : TestamentRevocation.RevocationByWill :=
  let document := {a with id := "Späteres Testament W11",executed := Observed.at tick}
  ⟨⟨a,.individualDisposition own.clause .yes,a.testator,document.id,tick,.yes⟩,
    .separatelyVerified document .yes,"Aufhebung der konkreten Einsetzung",.yes,.yes⟩
private def newer : NewWillAttempt := ⟨changeAt 530,lifeAt 530⟩
private def ordinaryChange : Result := ⟨scope.linked,scope.actingSpouse,.revocation (.testamentary newer.revocation)⟩
private def beforeComplete : NewWillAttempt := ⟨changeAt 242,lifeAt 242⟩
private def atCompletion : NewWillAttempt := ⟨changeAt 245,lifeAt 245⟩
private def died : DeathProof := ⟨b.testator,⟨"Tod der anderen Ehegattin T31",650,.yes⟩,.yes⟩
private def survives : Survivor := ⟨scope,died,a.testator,.yes⟩
private def decision : BenefitChoice :=
  ⟨a.id,other.clause,b.testator,a.testator,⟨"Wirksame Ausschlagung W76",701,.yes⟩,.disclaims,.yes,.yes⟩
private def laterRevocation : SubsequentRevocation := .testamentary (changeAt 803)
private def sharedEventLabel : BenefitChoice := {decision with chosen.name := (changeAt 803).power.action}
private def storage : Storage :=
  ⟨a,"Gemeinsame amtliche Urschrift D5","Nachlassgericht Olpe",.notarial,.otherOfficialCustody,
    ⟨"Gemeinsame Verwahrung 14",315,.yes⟩,.yes,.yes,none⟩
private def alone : ActualReturn :=
  ⟨a.review.caseId,storage.original,storage.authority,.testatorPersonally a.testator .yes,
    ⟨"Einzelabholung E61",820,.yes⟩,.yes,.yes⟩
private def allegedJointReturn : JointReturn :=
  ⟨⟨joint,storage,.yes⟩,alone,{alone with recipient := .otherPerson a.testator},.onePersonalRelease⟩
private def returnAfterDisclaimer : LaterRoute := .afterDisclaiming decision (some (.returned storage alone))
private def acceptance : BenefitChoice :=
  {decision with chosen := ⟨"Wirksame Annahme W77",701,.yes⟩,response := .accepts}
private def otherGround : Misconduct :=
  ⟨"Person, die die Aufhebung geltend macht","Sam Dürr","Belegter Grund G31",⟨"Nachgewiesener Vorgang G01",740,.yes⟩,.yes,.no,.unknown,.yes⟩
private def rewritten : JustifiedNewWill := ⟨changeAt 811,otherGround.specificGround,.yes⟩
private def protectiveOrder : DescendantLimitation :=
  ⟨"Sam Dürr",.first,"Verwaltungsanordnung mit jährlichem Reinertrag",.yes,.lifetimeAdministrationWithAnnualNetIncome,.yes,.yes⟩
private def protectiveLegacy : DescendantLimitation :=
  {protectiveOrder with article := "Bestimmung M89",kind := .statutorySubsequentLegatees}
private def openGuard (g : Guard) : Bool := !g.established && !g.established false
private def disputed (g : Guard) : Bool := g.gaps.any (·.evidence == .disputed)

set_option maxRecDepth 22000
set_option maxHeartbeats 49000000

theorem the_living_route_checks_actual_capacity_and_receipt_separately_from_a_new_will :
    (notice.effective scope).established &&
    ({notice with personallyMade := .no}.effective scope).established false &&
    ({notice with legallyCapableOfMakingThisDeclarationAtIssue := .no}.effective scope).established false &&
    (noRecording.effective scope).established false &&
    ({notice with lifeAtReceipt.otherAlive := .no}.effective scope).established false &&
    openGuard ({notice with receipt := .unknown}.effective scope) &&
    disputed (agencyReceipt.effective scope) &&
    disputed (earlierDeath.effective scope) &&
    disputed (opposedRecording.effective scope) &&
    disputed ({notice with deed.jointNotarialRecording := .no}.effective scope) := by decide

theorem a_later_will_is_barred_only_after_both_constitutive_contributions :
    (newer.barred scope).established && (beforeComplete.barred scope).established false &&
    openGuard (atCompletion.barred scope) := by decide

theorem the_coupled_effect_uses_special_validity_and_the_actual_time_of_receipt :
    (newer.barred scope).established &&
    ((SubsequentRevocation.testamentary newer.revocation).revokesClause a own.clause livingSource).established &&
    openGuard ordinaryChange.otherIneffective &&
    (notice.coupledEffect scope).otherIneffective.established &&
    disputed (opposedRecording.coupledEffect scope).otherIneffective &&
    (notice.coupledEffect scope).findings.any (fun f => f.guard.established && f.eventAt == some 520) := by decide

theorem death_ends_the_ordinary_right_and_the_effective_choice_must_reach_the_specific_benefit :
    survives.ordinaryRightExpired.established &&
    (decision.bound survives .disclaims renunciationSource).established &&
    (acceptance.bound survives .disclaims renunciationSource).established false &&
    ({decision with clauseOfOtherSpouse := "Zuwendung aus anderer Klausel"}.bound survives .disclaims renunciationSource).established false &&
    openGuard ({decision with choiceIsLegallyEffective := .unknown}.bound survives .disclaims renunciationSource) &&
    (survives.findings (.afterDisclaiming decision (some laterRevocation))).any
      (fun f => f.id == "2271-survivor-has-exercised-cancellation-after-disclaimer" && f.guard.established) := by decide

theorem an_effective_disclaimer_does_not_also_identify_the_later_cancellation :
    (sharedEventLabel.bound survives .disclaims renunciationSource).established &&
    (survives.findings (.afterDisclaiming sharedEventLabel (some laterRevocation))).any
      (fun f => f.id == "2271-survivor-has-exercised-cancellation-after-disclaimer" && disputed f.guard) := by decide

theorem an_effective_disclaimer_does_not_permit_individual_return_of_the_joint_original :
    (decision.bound survives .disclaims renunciationSource).established &&
    (alone.deemedRevocation storage).established && allegedJointReturn.qualifiedRelease.established false &&
    (survives.findings returnAfterDisclaimer).any (fun f =>
      f.id == "2271-survivor-has-exercised-cancellation-after-disclaimer" && f.guard.established false) := by decide

theorem after_acceptance_fixed_details_of_the_specific_ground_have_to_be_in_the_later_disposition :
    (otherGround.effective survives acceptance rewritten).established &&
    (otherGround.effective survives acceptance {rewritten with causeRecorded := "Nur eine pauschale Angabe"}).established false &&
    (otherGround.effective survives decision rewritten).established false &&
    ({otherGround with claimantProvedSpecificGround := .no}.effective survives acceptance rewritten).established false &&
    openGuard ({otherGround with recognizedSpecialGroundUnder2333Number4 := .yes}.effective survives acceptance rewritten) &&
    ({otherGround with groundWouldPermitDeprivationUnder2294 := .no}.permits survives acceptance).established false := by decide

theorem a_descendants_protection_depends_on_descent_risk_and_the_authorized_content :
    (protectiveOrder.permitted scope).established &&
    ({protectiveOrder with mandatoryShareAndDescentLegallyEstablished := .no}.permitted scope).established false &&
    ({protectiveOrder with kind := .other}.permitted scope).established false &&
    openGuard ({protectiveOrder with statutoryFinancialGroundAndSubstantialRisk := .unknown}.permitted scope) &&
    (protectiveLegacy.finding scope).guard.established &&
    (protectiveOrder.finding scope).subject != (protectiveLegacy.finding scope).subject &&
    (protectiveOrder.finding scope).outcome != (protectiveLegacy.finding scope).outcome := by decide

private def row (id description : String) (results : List (Branch String)) : PackageCase :=
  ⟨"JTW-" ++ id,description,results,some scope.instrument.review.asOf,[],
    ["Widerrufsfrage zur genau bezeichneten wechselbezüglichen Verfügung und zur konkret beurteilten Ausnahme."]⟩

def cases : List PackageCase := [
  row "PERSONAL-NOTARIAL-RECEPTION" "Der persönliche, notariell beurkundete Widerruf ist dem richtigen Ehegatten zu Lebzeiten beider zugegangen."
    [notice.finding scope],
  row "REPRESENTED-NOTICE" "Eine andere Person hat den Widerruf anstelle der Ehegattin erklärt."
    [({notice with personallyMade := .no}).finding scope],
  row "CAPACITY-AT-ISSUE-OPEN" "Die Ehegattin hat selbst erklärt. Die Fähigkeit zur konkreten Erklärung im Abgabezeitpunkt ist ungeklärt."
    [({notice with legallyCapableOfMakingThisDeclarationAtIssue := .unknown}).finding scope],
  row "NOTARIAL-FORM-MISSING" "Die gesetzlich verlangte notarielle Form ist ausdrücklich nicht erfüllt."
    [noRecording.finding scope],
  row "RECEIPT-UNRESOLVED" "Die Erklärung wurde angefertigt. Rechtlich erheblicher Zugang beim anderen Ehegatten bleibt offen."
    [({notice with receipt := .unknown}).finding scope],
  row "OTHER-DIES-BEFORE-RECEIPT" "Die andere Ehegattin lebte im belegten Zugangszeitpunkt nicht mehr."
    [({notice with lifeAtReceipt.otherAlive := .no}).finding scope],
  row "AGENCY-RECEIPT" "Der namentlich bezeichnete Ehegatte ist in der Zugangsakte als empfangende Behörde erfasst."
    [agencyReceipt.finding scope],
  row "DECLARANT-DEATH-CONTRADICTS-LIFETIME" "Die Zugangsakte belegt den Tod der Erklärenden vor Zugang. Die Lebensdaten bestätigen, dass sie beim Zugang noch lebte."
    [earlierDeath.finding scope],
  row "RECORDING-DISPUTED" "Für dieselbe Erklärung kommen die Abgabeakte und die Zugangsakte zu gegensätzlichen Befunden über die notarielle Beurkundung."
    [opposedRecording.finding scope],
  row "ONE-NEW-WILL" "Die neue letztwillige Verfügung würde nach ihrer Form und ihrem Inhalt den Widerruf tragen. Beide Ehegattinnen leben."
    ([newer.finding scope] ++ ordinaryChange.findings),
  row "COMPUTED-COUNTERPART-EFFECT" "Der zu Lebzeiten beider Ehegattinnen wirksam zugegangene förmliche Widerruf betrifft die genau zugeordnete Gegenverfügung."
    ([notice.finding scope] ++ (notice.coupledEffect scope).findings),
  row "NEW-WILL-BEFORE-SECOND-CONTRIBUTION" "Das spätere Einzeltestament liegt nach dem eigenen Beitrag und vor dem noch fehlenden Beitrag der anderen Ehegattin."
    [beforeComplete.finding scope],
  row "NEW-WILL-AT-SECOND-CONTRIBUTION" "Die Zeitmarke des weiteren Testaments ist dieselbe wie beim Beitrag der anderen Ehegattin. Die Reihenfolge ist offen."
    [atCompletion.finding scope],
  row "AFTER-DEATH-UNRESOLVED" "Bei nachgewiesenem Tod der anderen Ehegattin sind weitere Voraussetzungen einer Ausnahme noch nicht geklärt."
    (survives.findings .unknown),
  row "EXACT-DISCLAIMER" "Die Überlebende hat gerade die konkrete Zuwendung wirksam ausgeschlagen und hebt danach die eigene Verfügung auf."
    (survives.findings (.afterDisclaiming decision (some laterRevocation))),
  row "REUSED-TRANSACTION-LABEL" "Ausschlagung und spätere eigene Aufhebung sind zu verschiedenen Zeiten belegt und unter derselben Ereigniskennung erfasst."
    (survives.findings (.afterDisclaiming sharedEventLabel (some laterRevocation))),
  row "ONE-RETURN-AFTER-DISCLAIMER" "Die überlebende Ehegattin schlägt die Zuwendung aus. Danach holt sie allein die amtlich verwahrte gemeinsame Urschrift ab."
    (survives.findings returnAfterDisclaimer ++ allegedJointReturn.findings),
  row "DIFFERENT-BENEFIT" "Die Überlebende hat nur eine ihr anderweitig zugewendete Position ausgeschlagen."
    (survives.findings (.afterDisclaiming {decision with clauseOfOtherSpouse := "Anderer Erwerb"} none)),
  row "ACCEPTED-PROVED-GROUNDS" "Die Zuwendung wurde angenommen. Aufhebungsgrund und erforderliche Angaben in der späteren Verfügung sind konkret belegt."
    (survives.findings (.afterAccepting acceptance otherGround (some rewritten))),
  row "ACCEPTED-GROUNDS-NOT-IN-WILL" "Die spätere Erklärung hebt den Gegenstand auf. Sie bezeichnet den nach § 2336 einschlägigen Grund aber nicht."
    (survives.findings (.afterAccepting acceptance otherGround (some {rewritten with causeRecorded := "Andere Angabe"}))),
  row "DESCENDANT-LIMITATION" "Der Bedachte ist ein pflichtteilsberechtigter Abkömmling. Eine gesetzlich zulässige Schutzanordnung für ihn ist geprüft."
    [protectiveOrder.finding scope],
  row "DESCENDANT-LIMITATION-OTHER-ORDER" "Für den gleichen Abkömmling wird die Bestimmung seiner gesetzlichen Nachvermächtnisnehmer als weitere konkrete Schutzanordnung geprüft."
    [protectiveLegacy.finding scope],
  row "NON-DESCENDANT" "Die konkret bedachte Person ist kein pflichtteilsberechtigter Abkömmling der Ehegattinnen."
    [({protectiveOrder with mandatoryShareAndDescentLegallyEstablished := .no}).finding scope],
  row "FINANCIAL-RISK-OPEN" "Pflichtteilsberechtigung und Art der Schutzanordnung stehen fest. Die gesetzlich relevante Gefährdung bleibt offen."
    [({protectiveOrder with statutoryFinancialGroundAndSubstantialRisk := .unknown}).finding scope]]

end Examples

def package : Package := ⟨"joint-testament-withdrawal",
  "Widerrufswege für wechselbezügliche Verfügungen nach § 2271 BGB",Examples.cases⟩

end GermanLegalLean.BGB.JointTestamentWithdrawal
