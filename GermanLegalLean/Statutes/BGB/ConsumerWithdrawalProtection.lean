import GermanLegalLean.Statutes.BGB.ConsumerConstructionWithdrawal
import GermanLegalLean.Statutes.BGB.ConsumerConstructionCases

namespace GermanLegalLean.BGB.ConsumerWithdrawalProtection

open ConsumerContractScope (Contract)
open ConsumerConstructionWithdrawal (NotarialFile NoticeFile)
open PerformanceBreach (Occurrence)
open WorkContracts (fact gap)

abbrev additionalClaimSource := "bgb.361.1.1.no-additional-claims-against-consumer-because-of-withdrawal"
abbrev adverseTermSource := "bgb.361.2.1.no-adverse-deviation-unless-otherwise-provided"
abbrev evasionSource := "bgb.361.2.2.protection-applies-despite-other-legal-arrangements"
abbrev burdenSource := "bgb.361.3.1.business-bears-burden-when-start-of-withdrawal-period-is-disputed"

inductive RightOrigin where
  | constructionUnder650l
  | other (citation : String)
  deriving BEq, Repr

def RightOrigin.citation : RightOrigin → String
  | .constructionUnder650l => "§ 650l Satz 1 BGB"
  | .other citation => citation

structure RightRef where
  contract : String
  consumer : String
  business : String
  declaration : String
  coveredRight : RightOrigin
  deriving BEq, Repr

structure Matter where
  facts : ConsumerContractScope.Facts
  declaration : String
  right : RightOrigin
  subtitleAppliesToThisRight : Evidence := .unknown
  deriving Repr

def Matter.ref (m : Matter) : RightRef :=
  ⟨m.facts.contract.id,m.facts.contract.customer,m.facts.contract.business,m.declaration,m.right⟩

def Matter.context (m : Matter) (source : String) : Guard := .all [
  m.facts.base,m.facts.roles,
  .check "Ursprüngliche Erklärung und der gesetzliche Widerrufsgrund sind bezeichnet"
    (!m.declaration.isEmpty && !m.right.citation.isEmpty),
  fact source ("Die Vorschriften des Untertitels greifen für diesen Vertrag und das Widerrufsrecht aus " ++ m.right.citation)
    m.subtitleAppliesToThisRight]

def Matter.matches (m : Matter) (ref : RightRef) (source label : String) : Guard :=
  if ref == m.ref then m.context source else gap source label

structure Exercise where
  ref : RightRef
  withdrawal : Occurrence
  legallyEffectiveExerciseOfThisRight : Evidence := .unknown
  deriving Repr

def Exercise.actual (w : Exercise) (m : Matter) : Guard := .all [
  m.matches w.ref additionalClaimSource "Wirksamer Widerruf ist der konkreten Erklärung und dem geprüften Recht zugeordnet",
  .check "Widerrufserklärung ist bezeichnet und von der ursprünglichen Vertragserklärung unterschieden"
    (!w.withdrawal.name.isEmpty && w.withdrawal.name != m.declaration),
  w.withdrawal.observed m.facts.asOf "Der konkrete Widerruf ist erklärt" [additionalClaimSource],
  fact additionalClaimSource "Dieser Widerruf ist nach den eigens geprüften Vorschriften rechtswirksam"
    w.legallyEffectiveExerciseOfThisRight]

structure AdditionalClaim where
  ref : RightRef
  withdrawal : String
  claim : String
  claimant : String
  against : String
  arisesBecauseOfThisWithdrawal : Evidence := .unknown
  beyondTheSubtitle : Evidence := .unknown
  deriving Repr

def AdditionalClaim.excluded (d : AdditionalClaim) (w : Exercise) (m : Matter) : Guard := .all [
  w.actual m,
  .check "Die konkrete Forderung geht gegen den Verbraucher und betrifft denselben Widerruf"
    (d.ref == m.ref && d.withdrawal == w.withdrawal.name && d.against == m.ref.consumer &&
      !d.claim.isEmpty && !d.claimant.isEmpty && d.claimant != d.against),
  fact additionalClaimSource "Der geprüfte Anspruch wird gerade infolge dieses Widerrufs erhoben"
    d.arisesBecauseOfThisWithdrawal,
  fact additionalClaimSource "Die konkrete Forderung geht über die Ansprüche des Untertitels hinaus"
    d.beyondTheSubtitle]

structure ProtectedProvision where
  ref : RightRef
  pinpoint : String
  provisionOfThisSubtitle : Evidence := .unknown
  lawOtherwiseProvidesForThisIssue : Evidence := .unknown
  deriving Repr

def ProtectedProvision.applies (p : ProtectedProvision) (m : Matter) (source : String) : Guard := .all [
  m.matches p.ref source "Die geprüfte Vorschrift ist dem konkreten Vertrag und Widerrufsgrund zugeordnet",
  .check "Betroffene gesetzliche Vorschrift ist bezeichnet" !p.pinpoint.isEmpty,
  fact source ("Die konkrete Frage betrifft eine Vorschrift des Untertitels: " ++ p.pinpoint) p.provisionOfThisSubtitle,
  .deny (fact source "Für diesen Regelungsbereich gilt eine einschlägige gesetzliche Sonderbestimmung"
    p.lawOtherwiseProvidesForThisIssue)]

structure Deviation where
  provision : ProtectedProvision
  term : Occurrence
  deviatesFromProtection : Evidence := .unknown
  toTheConsumersDetriment : Evidence := .unknown
  deriving Repr

def Deviation.prohibited (d : Deviation) (m : Matter) : Guard := .all [
  d.provision.applies m adverseTermSource,
  .check "Die konkret geprüfte Vereinbarung ist bezeichnet" !d.term.name.isEmpty,
  d.term.observed m.facts.asOf "Konkrete abweichende Vereinbarung" [adverseTermSource],
  fact adverseTermSource "Die Vereinbarung weicht von der bezeichneten gesetzlichen Vorschrift ab"
    d.deviatesFromProtection,
  fact adverseTermSource "Die Abweichung wirkt sich gegenüber der gesetzlichen Regelung zum Nachteil des Verbrauchers aus"
    d.toTheConsumersDetriment]

structure Circumvention where
  provision : ProtectedProvision
  design : Occurrence
  avoidsTheProtectionOfThisRule : Evidence := .unknown
  deriving Repr

def Circumvention.protectionContinues (b : Circumvention) (m : Matter) : Guard := .all [
  b.provision.applies m evasionSource,
  .check "Die geprüfte anderweitige Gestaltung ist bezeichnet" !b.design.name.isEmpty,
  b.design.observed m.facts.asOf "Anderweitige Gestaltung dieses Verbrauchervorgangs" [evasionSource],
  fact evasionSource "Die konkret bezeichnete Gestaltung umgeht die gesetzliche Vorschrift in ihrem geschützten Anwendungsbereich"
    b.avoidsTheProtectionOfThisRule]

inductive TimingQuestion where
  | beginning | duration | dispatch | longStop | other | unknown | disputed
  deriving BEq, Repr

structure EvidentiaryDispute where
  ref : RightRef
  issue : String
  question : TimingQuestion
  assessedAt : Tick
  actuallyDisputed : Evidence := .unknown
  deriving Repr

def EvidentiaryDispute.burdenOnBusiness (d : EvidentiaryDispute) (m : Matter) : Guard := .all [
  m.matches d.ref burdenSource "Die Beweisfrage betrifft den Fristbeginn für genau diesen Vertrag und dieses Widerrufsrecht",
  .check "Konkrete Beweisfrage ist dem Bewertungszeitpunkt zugeordnet"
    (!d.issue.isEmpty && d.assessedAt == m.facts.asOf),
  (match d.question with
   | .beginning => fact burdenSource "Streitgegenstand ist der Beginn der Widerrufsfrist" .yes
   | .unknown => gap burdenSource "Die streitige zeitliche Voraussetzung ist bestimmt"
   | .disputed => fact burdenSource "Zuordnung des Streits zum Fristbeginn ist widersprüchlich" .disputed
   | _ => fact burdenSource "Streitgegenstand ist der Beginn der Widerrufsfrist" .no),
  fact burdenSource "Der Fristbeginn für diesen Widerruf ist zwischen den Beteiligten streitig"
    d.actuallyDisputed]

structure ConstructionStart where
  dispute : EvidentiaryDispute
  project : ConsumerConstructionContracts.Context
  notarial : NotarialFile
  notice : Option NoticeFile := none
  deriving Repr

def ConstructionStart.right (q : ConstructionStart) (m : Matter) : Guard := .all [
  .check "Bauvertrag und Beweisfrage betreffen denselben Abschluss, dieselben Beteiligten und denselben Zeitpunkt"
    (q.project.contract.id == m.ref.contract && q.project.contract.customer == m.ref.consumer &&
      q.project.contract.business == m.ref.business && q.project.contract.atTime == m.facts.contract.atTime &&
      q.project.asOf == m.facts.asOf && m.right == .constructionUnder650l),
  if q.project.contract.concluded == .yes && m.facts.contract.concluded == .no then
    fact burdenSource "Der Abschluss desselben Verbraucherbauvertrags ist widersprüchlich belegt" .disputed
  else .top,
  ConsumerConstructionWithdrawal.rightAttaches q.project q.notarial]

def ConstructionStart.burdenOnBuilder (q : ConstructionStart) (m : Matter) : Guard :=
  .all [q.dispute.burdenOnBusiness m,q.right m]

def ConstructionStart.deliveredNoticeEvidence (q : ConstructionStart) (m : Matter) : Guard × Option Tick :=
  match q.notice with
  | none => (gap burdenSource "Eine dem Unternehmer zugerechnete Belehrung und ihr Zugang sind geprüft",none)
  | some notice =>
    let (delivered,atTime) := notice.delivered q.project
    let established := Guard.all [
      m.matches q.dispute.ref burdenSource "Belehrungsakte ist dieser Beweisfrage und diesem Bauvertrag zugeordnet",
      q.right m,delivered,
      Form.textForm {declarations := .single notice.communicationForm},notice.content.complete]
    (established,if established.established then atTime else none)

private def emit (id subject outcome : String) (sources : List String) (condition : Guard)
    (atTime : Option Tick := none) : Branch String :=
  ⟨id,sources,subject,outcome,condition,if condition.established then atTime else none⟩

def AdditionalClaim.finding (d : AdditionalClaim) (w : Exercise) (m : Matter) : Branch String :=
  emit "361-excludes-the-named-additional-claim"
    s!"{d.claim} · {d.claimant} gegen {d.against} · {d.ref.contract}"
    "Der bezeichnete zusätzliche Anspruch gegen den Verbraucher ist als Folge dieses Widerrufs ausgeschlossen."
    [additionalClaimSource] (d.excluded w m) (some m.facts.asOf)

def Deviation.finding (d : Deviation) (m : Matter) : Branch String :=
  emit "361-prohibits-the-adverse-contract-term" d.term.name
    s!"Die Vereinbarung darf für {m.ref.contract} nicht zum Nachteil von {m.ref.consumer} von {d.provision.pinpoint} abweichen."
    [adverseTermSource] (d.prohibited m) (some d.term.atTime)

def Circumvention.finding (b : Circumvention) (m : Matter) : Branch String :=
  emit "361-protection-remains-applicable-despite-the-design" b.design.name
    s!"{b.provision.pinpoint} bleibt für {m.ref.contract} trotz der bezeichneten Umgehung anwendbar."
    [evasionSource] (b.protectionContinues m) (some m.facts.asOf)

def EvidentiaryDispute.finding (d : EvidentiaryDispute) (m : Matter) : Branch String :=
  emit "361-business-bears-burden-of-proof-about-disputed-start" s!"{m.ref.contract} · {d.issue}"
    s!"{m.ref.business} trägt die Beweislast für den streitigen Beginn der Widerrufsfrist gegenüber {m.ref.consumer}."
    [burdenSource] (d.burdenOnBusiness m) (some m.facts.asOf)

def ConstructionStart.findings (q : ConstructionStart) (m : Matter) : List (Branch String) :=
  let (proof,time) := q.deliveredNoticeEvidence m
  let subject := s!"{m.ref.contract} · {q.dispute.issue}"
  [emit "361-builder-bears-burden-for-the-disputed-start" subject
      s!"{m.ref.business} trägt die Beweislast für den streitigen Fristbeginn. Beim Verbraucherbauvertrag gehört hierzu die rechtlich maßgebliche Belehrung nach § 356e Satz 1."
      [burdenSource,ConsumerConstructionWithdrawal.rightSource,ConsumerConstructionWithdrawal.noticeSource]
      (q.burdenOnBuilder m) (some m.facts.asOf),
   emit "361-construction-file-documents-the-delivered-notice" subject
      "Die zugeordnete Akte belegt Zugang, Textform und Inhalt einer Widerrufsbelehrung. Der gesetzliche Fristbeginn und die Höchstfrist sind gesondert zu beurteilen."
      [burdenSource,ConsumerConstructionWithdrawal.noticeSource] proof time]

namespace Examples

open ConsumerConstructionCases (project inText tick access)

private def matter : Matter := ⟨{contract := project.contract,asOf := project.asOf},
  "Ursprüngliches Angebot RH7", .constructionUnder650l,.yes⟩
private def exercise : Exercise :=
  ⟨matter.ref,⟨"Widerruf W37",tick 16,.yes⟩,.yes⟩
private def extra : AdditionalClaim :=
  ⟨matter.ref,exercise.withdrawal.name,"Stornopauschale P19",matter.ref.business,matter.ref.consumer,.yes,.yes⟩
private def protectedRule : ProtectedProvision :=
  ⟨matter.ref,"§ 355 Absatz 2 BGB",.yes,.no⟩
private def adverse : Deviation :=
  ⟨protectedRule,⟨"Vertraglich verkürzte Frist K14",tick 9,.yes⟩,.yes,.yes⟩
private def routing : Circumvention :=
  ⟨protectedRule,⟨"Getrennt berechneter Buchungsweg D91",tick 9,.yes⟩,.yes⟩
private def dispute : EvidentiaryDispute :=
  ⟨matter.ref,"Zeitpunkt des Belehrungszugangs",.beginning,matter.facts.asOf,.yes⟩
private def notarial : NotarialFile :=
  ⟨matter.ref.contract,matter.ref.business,matter.ref.consumer,.conclusion project.contract.atTime,.no⟩
private def notice : NoticeFile :=
  ⟨matter.ref.contract,"Belehrung B71",matter.ref.business,matter.ref.consumer,
    some (access "Belehrung B71" matter.ref.consumer 11),inText,.model ⟨.yes,.yes⟩⟩
private def construction : ConstructionStart := ⟨dispute,project,notarial,some notice⟩

private def openGuard (g : Guard) : Bool := !g.established && !g.established false

set_option maxRecDepth 22000
set_option maxHeartbeats 28000000

theorem the_claim_exclusion_depends_on_effective_withdrawal_the_parties_and_the_source_of_the_claim :
    (extra.excluded exercise matter).established ∧
    (extra.excluded {exercise with legallyEffectiveExerciseOfThisRight := .no} matter).established false ∧
    ({extra with arisesBecauseOfThisWithdrawal := .no}.excluded exercise matter).established false ∧
    ({extra with beyondTheSubtitle := .no}.excluded exercise matter).established false ∧
    ({extra with against := matter.ref.business}.excluded exercise matter).established false ∧
    openGuard ({extra with beyondTheSubtitle := .unknown}.excluded exercise matter) := by decide +kernel

theorem consumer_detriment_and_applicable_exception_are_reviewed_separately :
    (adverse.prohibited matter).established ∧
    ({adverse with toTheConsumersDetriment := .no}.prohibited matter).established false ∧
    ({adverse with provision.lawOtherwiseProvidesForThisIssue := .yes}.prohibited matter).established false ∧
    ({adverse with provision.provisionOfThisSubtitle := .no}.prohibited matter).established false ∧
    openGuard ({adverse with provision.lawOtherwiseProvidesForThisIssue := .unknown}.prohibited matter) := by decide +kernel

theorem another_contractual_design_does_not_remove_an_applicable_protective_rule :
    (routing.protectionContinues matter).established ∧
    ({routing with avoidsTheProtectionOfThisRule := .no}.protectionContinues matter).established false ∧
    ({routing with provision.lawOtherwiseProvidesForThisIssue := .yes}.protectionContinues matter).established false ∧
    openGuard ({routing with provision.ref.contract := "Anderer Bauvertrag"}.protectionContinues matter) := by decide +kernel

theorem the_business_burden_addresses_the_disputed_start_independently_of_other_deadline_questions :
    let differentRight := {matter with right := .other "§ 312g Absatz 1 BGB"}
    let differentDispute := {dispute with ref := differentRight.ref}
    (dispute.burdenOnBusiness matter).established ∧
    ({dispute with actuallyDisputed := .no}.burdenOnBusiness matter).established false ∧
    ([TimingQuestion.duration,.dispatch,.longStop].all fun issue =>
      ({dispute with question := issue}.burdenOnBusiness matter).established false) ∧
    (differentDispute.burdenOnBusiness differentRight).established ∧
    ({construction with dispute := differentDispute}.burdenOnBuilder differentRight).established false ∧
    openGuard ({dispute with actuallyDisputed := .unknown}.burdenOnBusiness matter) ∧
    openGuard ({dispute with ref.business := "Baufirma einer anderen Akte"}.burdenOnBusiness matter) := by decide +kernel

theorem proof_of_delivery_is_separate_from_the_builders_burden_and_the_ordinary_start :
    let absent := {construction with notice := none}
    let unrelated := {construction with notice := some {notice with contract := "Anderer Vertrag"}}
    let notarised := {construction with notarial.notarisation := .yes}
    (construction.burdenOnBuilder matter).established ∧
    (construction.deliveredNoticeEvidence matter).2 = some (tick 11) ∧
    project.contract.atTime < tick 11 ∧
    (absent.burdenOnBuilder matter).established ∧
    openGuard (absent.deliveredNoticeEvidence matter).1 ∧
    (unrelated.burdenOnBuilder matter).established ∧ (unrelated.deliveredNoticeEvidence matter).2.isNone ∧
    (({construction with dispute.actuallyDisputed := .no}.deliveredNoticeEvidence matter).2 = some (tick 11)) ∧
    ({construction with dispute.actuallyDisputed := .no}.burdenOnBuilder matter).established false ∧
    (notarised.burdenOnBuilder matter).established false := by decide +kernel

private def row (id description : String) (findings : List (Branch String)) : PackageCase :=
  ⟨"consumer-withdrawal-protection-" ++ id,description,findings,some matter.facts.asOf,[],[]⟩

def cases : List PackageCase := [
  row "additional-fee" "Nach einem wirksamen Widerruf verlangt der Unternehmer eine zusätzliche Stornopauschale außerhalb der gesetzlichen Ansprüche."
    [extra.finding exercise matter],
  row "independent-cause" "Die bezeichnete Forderung beruht nach der Fallprüfung auf einem vom Widerruf unabhängigen Ereignis."
    [({extra with arisesBecauseOfThisWithdrawal := .no}).finding exercise matter],
  row "statutory-value" "Die belegte Forderung ist gesetzlicher Wertersatz aus dem Untertitel. Andere Voraussetzungen des Wertersatzes sind hier eigene Fragen."
    [({extra with claim := "Wertersatz nach § 357e",beyondTheSubtitle := .no}).finding exercise matter],
  row "withdrawal-open" "Die Akte lässt die Wirksamkeit der bezeichneten Widerrufserklärung offen."
    [extra.finding {exercise with legallyEffectiveExerciseOfThisRight := .unknown} matter],
  row "adverse-shortening" "Eine Vereinbarung verkürzt zulasten des Verbrauchers die gesetzliche Frist. Eine zugelassene Ausnahme ist geprüft und ausgeschlossen."
    [adverse.finding matter],
  row "statutory-exception" "Die konkrete gesetzliche Abweichungserlaubnis ist im Fall ausdrücklich rechtlich festgestellt."
    [({adverse with provision.lawOtherwiseProvidesForThisIssue := .yes}).finding matter],
  row "exception-open" "Ob eine abweichende gesetzliche Bestimmung eingreift, ist rechtlich noch offen."
    [({adverse with provision.lawOtherwiseProvidesForThisIssue := .unknown}).finding matter],
  row "circumvention" "Die seiner Reichweite nach beurteilte ersetzende Gestaltung umgeht den gesetzlichen Schutz im konkreten Geschäft."
    [routing.finding matter],
  row "distinct-design" "Die bezeichnete andere Gestaltung umgeht im geprüften Sachverhalt keine Vorschrift des Untertitels."
    [({routing with avoidsTheProtectionOfThisRule := .no}).finding matter],
  row "ordinary-dispute" "Streitig ist der Fristbeginn. Ein Nachweis der maßgeblichen Zeit liegt in diesem Fall noch nicht vor."
    [dispute.finding matter],
  row "dispatch-dispute" "Maßgeblich ist hier allein der streitige Versandzeitpunkt der Erklärung."
    [({dispute with issue := "Absendung des Widerrufs",question := .dispatch}).finding matter],
  row "construction-late-notice" "Für den Verbraucherbauvertrag ist der Beginn streitig. Die Belehrungsakte belegt eine Übermittlung nach Vertragsschluss."
    (construction.findings matter),
  row "construction-open-notice" "Der Unternehmer muss den bestrittenen Beginn belegen. Ein zugehöriges Belehrungsdokument fehlt in der Fallakte."
    (({construction with notice := none}).findings matter),
  row "construction-foreign-file" "Als Beleg liegt eine Belehrung zu einem anderen Vertrag vor."
    (({construction with notice := some {notice with contract := "Anderer Vertrag"}}).findings matter)]

end Examples

def package : Package := ⟨"consumer-withdrawal-protection","Weitere Ansprüche, Abweichungen und Beweislast nach § 361 BGB",Examples.cases⟩

end GermanLegalLean.BGB.ConsumerWithdrawalProtection
