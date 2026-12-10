import GermanLegalLean.Statutes.BGB.TestamentaryLegacyAllocation

namespace GermanLegalLean.BGB.TestamentaryChargeExecution

open InheritanceAcceptance (Observed)
open TestamentaryLegacyAllocation (Scope ScopeKey)

abbrev chargeRef := "bgb.1940.1.charge"
abbrev delegationSource := "bgb.2193.1.1.purpose-bound-recipient-of-charge"
abbrev plaintiffTermSource := "bgb.2193.2.1.plaintiff-sets-reasonable-performance-term-after-final-judgment"
abbrev plaintiffChoiceSource := "bgb.2193.2.1.plaintiff-chooses-after-expiry-without-timely-performance"
abbrev thirdNoticeSource := "bgb.2193.3.1.third-party-declares-to-burdened-person"
abbrev inabilitySource := "bgb.2193.3.2.right-transfers-on-third-partys-inability"
abbrev probateTermSource := "bgb.2193.3.3.corresponding-probate-court-deadline"
abbrev interestedSource := "bgb.2193.3.3.burdened-and-enforcement-entitled-are-interested"
abbrev heirsSource := "bgb.2194.1.heir-and-coheir-may-demand-performance"
abbrev lossBenefitSource := "bgb.2194.1.direct-benefit-from-initial-bearer-vacancy"
abbrev publicSource := "bgb.2194.2.competent-authority-acts-in-public-interest"
private abbrev probateRef := "bgb.2151.3.2.joint-creditors-on-expiry-of-court-deadline"

private def fact (label : String) (value : Evidence) (refs : List String) : Guard := .fact label value refs
private def gap (label : String) (refs : List String) : Guard := fact label .unknown refs
private def contested (label : String) (refs : List String) : Guard := fact label .disputed refs

private def emit (id subject outcome : String) (refs : List String) (g : Guard)
    (time : Option Tick := none) : Branch String :=
  ⟨id,refs,subject,outcome,g,if g.established then time else none⟩

structure Charge where
  scope : Scope
  identifiedAsTestamentaryCharge : Evidence := .unknown
  deriving Repr

def Charge.identified (c : Charge) (refs : List String) : Guard := .all [c.scope.guard refs,
  fact "Die Anordnung verpflichtet ohne eigenes Leistungsforderungsrecht des Begünstigten zu dieser Leistung"
    c.identifiedAsTestamentaryCharge (chargeRef :: refs)]

structure Duty where
  charge : Charge
  firstBearer : String
  bearer : String
  chargeOperativeForThisBearer : Evidence := .unknown
  deriving Repr

def Duty.scope (d : Duty) : Scope := d.charge.scope

def Duty.guard (d : Duty) (refs : List String) : Guard := .all [d.charge.identified refs,
  .check "Ursprünglich beschwerte und jetzt zur Vollziehung verpflichtete Personen sind bezeichnet"
    (!d.firstBearer.isEmpty && !d.bearer.isEmpty),
  fact "Genau dieser Beschwerte ist im geprüften Zusammenhang wirksam zur Vollziehung verpflichtet"
    d.chargeOperativeForThisBearer refs]

inductive EnforcementRole where
  | heir (proved : Evidence)
  | coheir (proved : Evidence)
  | directBeneficiaryOfVacancy (firstBearer : String) (directResult : Evidence)
  | competentAuthority (competent publicInterest : Evidence)
  | performanceBeneficiary | other | unknown | disputed
  deriving Repr

structure Applicant where
  key : ScopeKey
  person : String
  time : Tick
  role : EnforcementRole := .unknown
  deriving Repr

def Applicant.bound (a : Applicant) (d : Duty) (atTime : Tick) (refs : List String) : Guard :=
  if a.key != d.scope.key || a.time != atTime then
    gap "Rechtsstellung betrifft dieselbe Auflage und den Zeitpunkt des bezeichneten Vollziehungsverlangens" refs
  else .all [d.guard refs, .check "Verlangende Person oder Behörde ist bezeichnet" !a.person.isEmpty,
    .check "Die Rechtsstellung ist im Zeitraum vom Erbfall bis zum Bewertungsstand festgestellt"
      (d.scope.key.fall ≤ atTime && atTime ≤ d.scope.asOf)]

def Applicant.heirOrCoheir (a : Applicant) (d : Duty) (atTime : Tick) : Guard :=
  let refs := [heirsSource]
  .all [a.bound d atTime refs,match a.role with
    | .heir proof => fact "Die verlangende Person ist Erbe des bezeichneten Erblassers" proof refs
    | .coheir proof => fact "Die verlangende Person ist Miterbe am bezeichneten Nachlass" proof refs
    | .unknown => gap "Erben- oder Miterbenstellung der verlangenden Person" refs
    | .disputed => contested "Erben- oder Miterbenstellung ist streitig" refs
    | _ => .bottom]

def Applicant.directBenefit (a : Applicant) (d : Duty) (atTime : Tick) : Guard :=
  let refs := [lossBenefitSource]
  .all [a.bound d atTime refs,match a.role with
    | .directBeneficiaryOfVacancy first result => .all [
        .check "Der hypothetische Wegfall betrifft den zunächst mit der Auflage Beschwerten" (first == d.firstBearer),
        fact "Der Wegfall des zunächst Beschwerten käme dieser Person unmittelbar zugute" result refs]
    | .unknown => gap "Unmittelbarer Vorteil beim Wegfall des zunächst Beschwerten" refs
    | .disputed => contested "Der unmittelbare Vorteil beim Wegfall ist streitig" refs
    | _ => .bottom]

def Applicant.publicAuthority (a : Applicant) (d : Duty) (atTime : Tick) : Guard :=
  let refs := [publicSource]
  .all [a.bound d atTime refs,match a.role with
    | .competentAuthority competent interest => .all [
        fact "Die benannte Behörde ist zur Verfolgung des öffentlichen Interesses an dieser Auflage zuständig" competent refs,
        fact "Die Vollziehung genau dieser Auflage liegt im öffentlichen Interesse" interest refs]
    | .unknown => gap "Zuständigkeit der Behörde und öffentliches Interesse an der Vollziehung" refs
    | .disputed => contested "Behördenzuständigkeit oder öffentliches Vollziehungsinteresse ist streitig" refs
    | _ => .bottom]

def Applicant.mayDemand (a : Applicant) (d : Duty) (atTime : Tick) : Guard :=
  .any [a.heirOrCoheir d atTime,a.directBenefit d atTime,a.publicAuthority d atTime]

def Applicant.findings (a : Applicant) (d : Duty) : List (Branch String) :=
  [emit "2194-heir-or-coheir-may-demand-execution" a.person
      "Die nachgewiesene Stellung als Erbe oder Miterbe berechtigt zur Forderung der Vollziehung."
      [heirsSource] (a.heirOrCoheir d a.time) (some a.time),
   emit "2194-direct-vacancy-beneficiary-may-demand-execution" a.person
      "Der unmittelbare Vorteil beim hypothetischen Wegfall des ursprünglich Beschwerten berechtigt zur Forderung der Vollziehung."
      [lossBenefitSource] (a.directBenefit d a.time) (some a.time),
   emit "2194-public-authority-may-demand-execution" a.person
      "Die zuständige Behörde kann wegen des öffentlichen Interesses Vollziehung verlangen."
      [publicSource] (a.publicAuthority d a.time) (some a.time)]

inductive Appointment where
  | bearer (assignment : Evidence)
  | third (person : String) (assignment : Evidence)
  | none | unknown | disputed
  deriving Repr

structure MandateKey where
  charge : ScopeKey
  selection : String
  deriving BEq, Repr

structure Mandate where
  duty : Duty
  selection : String
  purpose : String
  purposeDeterminedByTestator : Evidence := .unknown
  appointment : Appointment := .unknown
  deriving Repr

def Mandate.key (m : Mandate) : MandateKey := ⟨m.duty.scope.key,m.selection⟩
def Mandate.asOf (m : Mandate) : Tick := m.duty.scope.asOf
def Mandate.opening (m : Mandate) : Tick := m.duty.scope.key.fall

def Mandate.purposeIsSet (m : Mandate) : Guard := .all [m.duty.guard [delegationSource],
  .check "Bestimmungsaufgabe und der Zweck der Auflage sind bezeichnet"
    (!m.selection.isEmpty && !m.purpose.isEmpty),
  fact "Der Erblasser hat den Zweck der Auflage selbst festgelegt"
    m.purposeDeterminedByTestator [delegationSource]]

def Mandate.byBearer (m : Mandate) : Guard := .all [m.purposeIsSet,match m.appointment with
  | .bearer proof => fact "Die Auswahl der Person wurde dem Beschwerten für diesen festgelegten Zweck überlassen" proof [delegationSource]
  | .third .. | .none => .bottom
  | .unknown => gap "Die Bestimmung ist dem Beschwerten überlassen" [delegationSource]
  | .disputed => contested "Die Bestimmung durch den Beschwerten ist streitig" [delegationSource]]

def Mandate.byThird (m : Mandate) (who : String) : Guard := .all [m.purposeIsSet,match m.appointment with
  | .third person proof => .all [
      .check "Auswahlperson ist der bezeichnete Dritte und vom Beschwerten und Erblasser verschieden"
        (!person.isEmpty && person == who && person != m.duty.bearer && person != m.duty.scope.key.testator),
      fact "Der Erblasser hat dieser Person die Bestimmung des Begünstigten für den bestimmten Zweck überlassen"
        proof [delegationSource]]
  | .bearer _ | .none => .bottom
  | .unknown => gap "Die Bestimmung durch die bezeichnete dritte Person wurde angeordnet" [delegationSource]
  | .disputed => contested "Die Bestimmung durch die dritte Person ist streitig" [delegationSource]]

def Mandate.third (m : Mandate) : String :=
  match m.appointment with
  | .third person _ => person
  | _ => ""

def Mandate.findings (m : Mandate) : List (Branch String) :=
  [emit "2193-purpose-bound-bearer-may-determine-recipient" m.duty.bearer
      "Der Beschwerte darf die begünstigte Person für den vom Erblasser bestimmten Zweck auswählen."
      [delegationSource] m.byBearer m.duty.scope.gift.will.executed.time,
   emit "2193-purpose-bound-third-party-may-determine-recipient" m.third
      "Der bezeichnete Dritte darf die begünstigte Person für den vom Erblasser bestimmten Zweck auswählen."
      [delegationSource] (m.byThird m.third) m.duty.scope.gift.will.executed.time]

structure Declaration where
  key : MandateKey
  id : String
  declarant : String
  addressee : String
  selected : String
  declared : Observed := {}
  received : Observed := {}
  legallyReceived : Evidence := .unknown
  choiceFitsPurposeAndCharge : Evidence := .unknown
  deriving Repr

def Declaration.towardsBearer (n : Declaration) (m : Mandate) : Guard :=
  let refs := [thirdNoticeSource]
  .all [m.byThird n.declarant, .check "Erklärung, begünstigte Person und Adressat sind genau dieser Auflage zugeordnet"
      (n.key == m.key && !n.id.isEmpty && !n.selected.isEmpty && n.addressee == m.duty.bearer),
    n.declared.byTime "Bestimmung der begünstigten Person ist erklärt" m.asOf refs,
    n.received.byTime "Die Bestimmungserklärung ist dem Beschwerten zugegangen" m.asOf refs,
    fact "Erklärung ist gegenüber dem Beschwerten rechtlich wirksam zugegangen" n.legallyReceived refs,
    fact "Die ausgewählte Person und die bestimmte Leistung liegen im Rahmen der Auflage und ihres Zwecks"
      n.choiceFitsPurposeAndCharge refs,
    match n.declared.time,n.received.time with
    | some declared,some received => .check "Abgabe und Zugang der Bestimmung liegen in maßgeblicher Reihenfolge nach dem Erbfall"
        (m.opening ≤ declared && declared ≤ received)
    | _,_ => gap "Abgabe und Zugang sind zeitlich bestimmt" refs]

structure Inability where
  key : MandateKey
  third : String
  event : String
  occurred : Observed := {}
  cannotDetermine : Evidence := .unknown
  deriving Repr

def Inability.applies (i : Inability) (m : Mandate) : Guard :=
  let refs := [inabilitySource]
  .all [m.byThird i.third,.check "Unvermögen betrifft diese konkrete Auswahlperson und Aufgabe"
      (i.key == m.key && !i.event.isEmpty),
    i.occurred.byTime "Das maßgebliche rechtliche oder tatsächliche Unvermögen ist eingetreten" m.asOf refs,
    fact "Der Dritte kann die konkrete Bestimmung rechtlich oder tatsächlich nicht treffen" i.cannotDetermine refs,
    match i.occurred.time with
    | some t => .check "Der Befund betrifft die Auswahlaufgabe im Zeitraum ab Erbfall" (m.opening ≤ t)
    | none => gap "Zeitpunkt des Unvermögens ist festgestellt" refs]

inductive InterestedApplicant where
  | bearer (person : String) (identified : Evidence)
  | requester (person : Applicant)
  | other | unknown | disputed
  deriving Repr

def InterestedApplicant.person : InterestedApplicant → String
  | .bearer person _ => person
  | .requester r => r.person
  | _ => ""

def InterestedApplicant.mayApply (a : InterestedApplicant) (m : Mandate) (atTime : Tick) : Guard :=
  let refs := [interestedSource]
  .all [m.duty.guard refs,match a with
    | .bearer who identified => .all [.check "Die Antragstellung betrifft den Beschwerten derselben Auflage" (who == m.duty.bearer),
        fact "Der Antragsteller ist zu diesem Zeitpunkt der Beschwerte der konkreten Auflage" identified refs]
    | .requester r => r.mayDemand m.duty atTime
    | .other => .bottom
    | .unknown => gap "Beteiligtenstellung für genau diese Auflage ist belegt" refs
    | .disputed => contested "Beteiligtenstellung für das Fristverfahren ist streitig" refs]

structure ProbateTerm where
  key : MandateKey
  third : String
  applicant : InterestedApplicant
  probateCourt : String
  application : String
  order : String
  requested : Observed := {}
  issued : Observed := {}
  notified : Observed := {}
  competentOrderForThisDeclaration : Evidence := .unknown
  effectiveTermHistoryVerified : Evidence := .unknown
  firstExcluded : Tick
  deriving Repr

def ProbateTerm.interested (t : ProbateTerm) (m : Mandate) : Guard :=
  let refs := [interestedSource,probateTermSource]
  .all [.check "Antrag und Beteiligtenstellung sind der bestimmten Aufgabe zugeordnet" (t.key == m.key && !t.application.isEmpty),
    t.requested.byTime "Konkreter Antrag auf Fristsetzung liegt vor" m.asOf refs,
    match t.requested.time with
    | some atTime => .all [.check "Der Antrag gehört zum Zeitraum ab Erbfall" (m.opening ≤ atTime),
        t.applicant.mayApply m atTime]
    | none => gap "Zeit des Antrags und der dafür maßgeblichen Beteiligtenstellung ist belegt" refs]

def ProbateTerm.applies (t : ProbateTerm) (m : Mandate) : Guard :=
  let refs := [probateTermSource,probateRef]
  .all [m.byThird t.third,t.interested m,
    .check "Nachlassgericht und Entscheidung zur Abgabe der Erklärung sind bezeichnet"
      (!t.probateCourt.isEmpty && !t.order.isEmpty),
    t.issued.byTime "Das zuständige Nachlassgericht hat die Fristsetzung erlassen" m.asOf refs,
    t.notified.byTime "Frist ist dem Dritten wirksam bekannt gegeben" m.asOf refs,
    fact "Gerichtlicher Beschluss setzt dem richtigen Dritten wirksam die Frist für diese Erklärung"
      t.competentOrderForThisDeclaration refs,
    fact "Diese nach Bekanntgabe berechnete Frist ist bis zum geprüften Zeitpunkt rechtlich maßgeblich"
      t.effectiveTermHistoryVerified refs,
    match t.requested.time,t.issued.time,t.notified.time with
    | some requested,some conclusion,some notice =>
      .check "Antrag, Erlass und Bekanntgabe liegen in derselben Reihenfolge vor der ersten ausgeschlossenen Zeit"
        (requested ≤ conclusion && conclusion ≤ notice && notice < t.firstExcluded)
    | _,_,_ => gap "Antrag, Fristsetzung und Bekanntgabe sind zeitlich aufeinander bezogen" refs]

structure ThirdReview where
  mandate : Mandate
  declarations : List Declaration := []
  completeDeclarationHistory : Evidence := .unknown
  inability : Option Inability := none
  courtTerm : Option ProbateTerm := none
  noOtherTransferGround : Evidence := .unknown
  deriving Repr

def ThirdReview.noneDeclaredBefore (f : ThirdReview) (limit : Tick) (refs : List String) : Guard :=
  let m := f.mandate
  .all [fact "Alle Erklärungen dieser Auswahlperson sind bis zur maßgeblichen Grenze geprüft" f.completeDeclarationHistory refs,
    .deny (.any (f.declarations.map fun n =>
      if n.key != m.key || n.declarant != m.third then .bottom
      else match n.received.time with
      | some received => if received < limit then n.towardsBearer m else .bottom
      | none => n.towardsBearer m))]

def ThirdReview.byInabilityAt (f : ThirdReview) (atTime : Tick) : Guard :=
  let refs := [inabilitySource,thirdNoticeSource]
  match f.inability with
  | some i => .all [i.applies f.mandate,
      match i.occurred.time with
      | some inabilityAt => .all [.check "Unvermögen ist zum geprüften Zeitpunkt bereits eingetreten" (inabilityAt ≤ atTime),
          f.noneDeclaredBefore inabilityAt refs]
      | none => gap "Wirksame Bestimmungen und das Unvermögen sind zeitlich geordnet" refs]
  | none => if f.noOtherTransferGround == .yes then .bottom
      else gap "Der möglichen Übertragung durch Unvermögen ist im bisherigen Verlauf nachgegangen" refs

def ThirdReview.byDeadlineAt (f : ThirdReview) (atTime : Tick) : Guard :=
  let refs := [probateTermSource,probateRef]
  match f.courtTerm with
  | some t => .all [t.applies f.mandate,
      .check "Die nachlassgerichtliche Frist ist zu diesem Zeitpunkt abgelaufen" (t.firstExcluded ≤ atTime),
      f.noneDeclaredBefore t.firstExcluded refs]
  | none => if f.noOtherTransferGround == .yes then .bottom
      else gap "Eine gerichtliche Fristsetzung zur Abgabe dieser Bestimmung ist geprüft" refs

def ThirdReview.transferredAt (f : ThirdReview) (atTime : Tick) : Guard :=
  .any [f.byInabilityAt atTime,f.byDeadlineAt atTime]

def ThirdReview.noCompetingChoiceAt (f : ThirdReview) (n : Declaration) (received : Tick) : Guard :=
  let refs := [thirdNoticeSource]
  let competing := Guard.any (f.declarations.map fun other =>
    if other.key == n.key && other.selected != n.selected &&
        other.received.time == some received then other.towardsBearer f.mandate
    else .bottom)
  if competing.established then
    contested "Zwei verschiedene wirksame Bestimmungen sind derselben Zeitmarke zugeordnet. Ihre rechtliche Reihenfolge ist offen."
      refs
  else .deny competing

def ThirdReview.thirdChoice (f : ThirdReview) (n : Declaration) : Guard := .all [n.towardsBearer f.mandate,
  match n.received.time with
  | some received => .all [.deny (f.transferredAt received),
      f.noneDeclaredBefore received [thirdNoticeSource],f.noCompetingChoiceAt n received]
  | none => gap "Zugang der Bestimmung liegt vor einem etwaigen Übergang oder einer früheren wirksamen Auswahl" [thirdNoticeSource]]

def ThirdReview.findings (f : ThirdReview) : List (Branch String) :=
  let m := f.mandate
  (f.declarations.map fun n => emit "2193-third-party-selects-recipient-by-declaration" n.selected
    "Die ausgewählte Person ist durch Erklärung des dazu berechtigten Dritten gegenüber dem Beschwerten bestimmt."
    [thirdNoticeSource] (f.thirdChoice n) n.received.time) ++
  [emit "2193-inability-transfers-selection-to-bearer" m.duty.bearer
      "Mit dem Unvermögen des Dritten geht das noch offene Bestimmungsrecht auf den Beschwerten über."
      [inabilitySource] (f.byInabilityAt m.asOf) (f.inability.bind (·.occurred.time)),
   emit "2193-expired-probate-term-transfers-selection-to-bearer" m.duty.bearer
      "Mangels vorheriger wirksamer Bestimmung geht das Recht nach Ablauf der nachlassgerichtlichen Erklärungsfrist auf den Beschwerten über."
      [probateTermSource,probateRef] (f.byDeadlineAt m.asOf) (f.courtTerm.map (·.firstExcluded))] ++
  (f.courtTerm.toList.map fun t => emit "2193-probate-term-requester-is-interested" t.applicant.person
    "Der Beschwerte oder ein Vollziehungsberechtigter ist als Beteiligter im bezeichneten Fristverfahren antragsbefugt."
    [interestedSource] (t.interested m) t.requested.time)

structure Judgment where
  key : MandateKey
  decision : String
  plaintiff : String
  defendant : String
  final : Observed := {}
  adjudicatesExecutionOfThisCharge : Evidence := .unknown
  deriving Repr

def Judgment.applies (j : Judgment) (m : Mandate) : Guard :=
  let refs := [plaintiffTermSource]
  .all [.check "Das Urteil zu dieser Auflage benennt den Beschwerten als Beklagten und den Kläger"
      (j.key == m.key && j.defendant == m.duty.bearer && !j.decision.isEmpty &&
        !j.plaintiff.isEmpty && j.plaintiff != j.defendant),
    j.final.byTime "Urteil ist rechtskräftig" m.asOf refs,
    fact "Das rechtskräftige Urteil verurteilt den Beschwerten zur Vollziehung genau dieser Auflage"
      j.adjudicatesExecutionOfThisCharge refs,
    match j.final.time with
    | some final => .check "Die Rechtskraft gehört zum Zeitraum ab Erbfall" (m.opening ≤ final)
    | none => gap "Zeitpunkt der Rechtskraft des Vollziehungsurteils ist belegt" refs]

structure PlaintiffTerm where
  key : MandateKey
  id : String
  plaintiff : String
  bearer : String
  effectiveNotice : Observed := {}
  legallySetsReasonableExecutionTerm : Evidence := .unknown
  firstExcluded : Tick
  deriving Repr

structure PerformanceHistory where
  key : MandateKey
  checkedUntil : Tick
  performance : Observed := {}
  historyComplete : Evidence := .unknown
  timingAndPerformanceReviewed : Evidence := .unknown
  deriving Repr

def PerformanceHistory.notPerformedInTime (h : PerformanceHistory) (m : Mandate) (limit : Tick) : Guard :=
  let refs := [plaintiffChoiceSource]
  if h.key != m.key || h.checkedUntil < limit || m.asOf < h.checkedUntil then
    gap "Vollziehungsverlauf genau dieser Auflage ist bis zum Fristablauf geprüft" refs
  else .all [fact "Der Vollziehungsverlauf ist bis zum Fristablauf vollständig" h.historyComplete refs,
    fact "Das festgestellte Handeln und die rechtlich geschuldete Vollziehung wurden verglichen"
      h.timingAndPerformanceReviewed refs,
    match h.performance.occurred,h.performance.time with
    | .yes,some performanceAt => .all [
        .check "Die festgestellte Vollziehung lag im rechtlich geprüften Zeitraum"
          (m.opening ≤ performanceAt && performanceAt ≤ h.checkedUntil),
        .check "Die Vollziehung erfolgte erst nach Beginn der ausgeschlossenen Zeit" (limit ≤ performanceAt)]
    | .no,_ => .top
    | .disputed,_ => contested "Rechtzeitige Vollziehung der Auflage ist streitig" refs
    | _,_ => gap "Zeitpunkt der Vollziehung oder ihr Ausbleiben ist festgestellt" refs]

structure PlaintiffReview where
  thirdReview : ThirdReview
  judgment : Judgment
  term : PlaintiffTerm
  performance : PerformanceHistory
  deriving Repr

def PlaintiffReview.termSet (f : PlaintiffReview) : Guard :=
  let m := f.thirdReview.mandate
  let t := f.term
  let refs := [plaintiffTermSource]
  .all [f.judgment.applies m,
    .check "Der Kläger des genau bezeichneten Urteils setzt dem verurteilten Beschwerten die Vollziehungsfrist"
      (t.key == m.key && !t.id.isEmpty && t.plaintiff == f.judgment.plaintiff && t.bearer == m.duty.bearer),
    t.effectiveNotice.byTime "Die Vollziehungsfristsetzung des Klägers ist wirksam geworden" m.asOf refs,
    fact "Die mitgeteilte Frist ist zur Vollziehung der Auflage rechtlich angemessen und wirksam bestimmt"
      t.legallySetsReasonableExecutionTerm refs,
    match f.judgment.final.time,t.effectiveNotice.time with
    | some final,some starts => .all [
        .check "Die Vollziehungsfrist wird frühestens nach Rechtskraft wirksam und endet danach" (final ≤ starts && starts < t.firstExcluded),
        .any [m.byBearer,f.thirdReview.transferredAt starts]]
    | _,_ => gap "Rechtskraft, wirksame Fristsetzung und Auswahlbefugnis stehen in zeitlicher Beziehung" refs]

def PlaintiffReview.plaintiffMayChoose (f : PlaintiffReview) : Guard :=
  let m := f.thirdReview.mandate
  let limit := f.term.firstExcluded
  .all [f.termSet,.check "Die wirksame Vollziehungsfrist ist verstrichen" (limit ≤ m.asOf),
    f.performance.notPerformedInTime m limit]

def PlaintiffReview.findings (f : PlaintiffReview) : List (Branch String) :=
  [emit "2193-plaintiff-sets-execution-term-after-final-judgment" f.judgment.plaintiff
      "Der Kläger hat dem rechtskräftig zur Vollziehung verurteilten Beschwerten eine angemessene Vollziehungsfrist gesetzt."
      [plaintiffTermSource] f.termSet f.term.effectiveNotice.time,
   emit "2193-plaintiff-may-determine-after-execution-term" f.judgment.plaintiff
      "Die angemessene Vollziehungsfrist ist verstrichen. Wegen ausbleibender rechtzeitiger Vollziehung darf der Kläger die Person bestimmen."
      [plaintiffChoiceSource] f.plaintiffMayChoose (some f.term.firstExcluded)]

namespace Examples

def charge (id : String) : Charge :=
  ⟨(TestamentaryLegacyAllocation.Examples.defaultHeir id).legacy.scope,.yes⟩

def duty (id : String) : Duty := ⟨charge id,"Solveig","Solveig",.yes⟩

private def mandate (id : String) (a : Appointment := .third "Luan" .yes) : Mandate :=
  ⟨duty id,"Begünstigtenauswahl P14","Ausbildung einer Musikschülerin fördern",.yes,a⟩

private def statement (m : Mandate) (received : Tick) (recipient : String := m.duty.bearer) : Declaration :=
  ⟨m.key,"Bestimmung L14",m.third,recipient,"Nadja",Observed.at 33,Observed.at received,.yes,.yes⟩

private def abilityLost (m : Mandate) (atTime : Tick := 38) : Inability :=
  ⟨m.key,m.third,"Unvermögen nach Beschluss",Observed.at atTime,.yes⟩

private def applicant (d : Duty) (id : String) (role : EnforcementRole) (atTime : Tick := 30) : Applicant :=
  ⟨d.scope.key,id,atTime,role⟩

private def courtTerm (m : Mandate) (who : InterestedApplicant) : ProbateTerm :=
  ⟨m.key,m.third,who,"Nachlassgericht N","Fristantrag 14","Beschluss 209",Observed.at 30,Observed.at 34,Observed.at 36,.yes,.yes,50⟩

private def fromCourt (id : String) (expressed : Option Tick := none) : ThirdReview :=
  let m := mandate id
  ⟨m,(expressed.map (statement m ·)).toList,.yes,none,
    some (courtTerm m (.requester (applicant m.duty "Ebru" (.coheir .yes)))),.yes⟩

private def afterJudgment (m : Mandate) (performance : Observed := .absent)
    (other : ThirdReview := ⟨m,[],.yes,none,none,.yes⟩) : PlaintiffReview :=
  ⟨other,⟨m.key,"Vollziehungsurteil 4 A 27","Ebru",m.duty.bearer,Observed.at 46,.yes⟩,
    ⟨m.key,"Mitteilung 50","Ebru",m.duty.bearer,Observed.at 55,.yes,70⟩,
    ⟨m.key,m.asOf,performance,.yes,.yes⟩⟩

private def openGuard (g : Guard) : Bool := !g.established && !g.established false

set_option maxHeartbeats 3400000
set_option maxRecDepth 8192

theorem a_third_person_declares_to_the_bearer_within_the_testators_purpose :
    let m := mandate "purpose"
    let good := statement m 40
    let f : ThirdReview := ⟨m,[good],.yes,none,none,.yes⟩
    (m.byThird "Luan").established &&
    (m.byThird "andere Person").established false &&
    ({m with purposeDeterminedByTestator := .no}.byThird "Luan").established false &&
    (f.thirdChoice good).established &&
    (f.thirdChoice (statement m 40 "Nadja")).established false &&
    openGuard (f.thirdChoice {good with received := {}}) := by decide

theorem inability_transfers_the_still_open_choice_to_the_bearer :
    let m := mandate "inability"
    let earlier := statement m 37
    let later := statement m 39
    let f : ThirdReview := ⟨m,[later],.yes,some (abilityLost m),none,.yes⟩
    (f.transferredAt 37).established false &&
    (f.transferredAt 38).established &&
    (f.thirdChoice later).established false &&
    ({f with declarations := [earlier]}.transferredAt 38).established false &&
    openGuard ({f with completeDeclarationHistory := .unknown}.transferredAt 38) := by decide

theorem court_deadline_differs_from_the_plaintiffs_performance_term :
    let late := fromCourt "deadline" (some 50)
    let timely := fromCourt "deadline" (some 49)
    let m := late.mandate
    let unentitled := courtTerm m (.requester (applicant m.duty "Nadja" .performanceBeneficiary))
    let first := courtTerm m (.bearer m.duty.bearer .yes)
    (late.byDeadlineAt 49).established false &&
    (late.byDeadlineAt 50).established &&
    (late.thirdChoice (statement m 50)).established false &&
    (timely.thirdChoice (statement m 49)).established &&
    (timely.byDeadlineAt 50).established false &&
    (unentitled.interested m).established false &&
    (first.interested m).established &&
    (afterJudgment m .absent late).plaintiffMayChoose.established &&
    (afterJudgment m .absent timely).termSet.established false := by decide

theorem plaintiff_choice_needs_final_judgment_and_no_timely_execution :
    let m := mandate "plaintiff" (.bearer .yes)
    let f := afterJudgment m
    let timely := afterJudgment m (Observed.at 69)
    let late := afterJudgment m (Observed.at 71)
    let beforeFinal := {f with term := {f.term with effectiveNotice := Observed.at 45}}
    let wrong := {f with term := {f.term with plaintiff := "Andere Person"}}
    f.termSet.established &&
    f.plaintiffMayChoose.established &&
    timely.plaintiffMayChoose.established false &&
    late.plaintiffMayChoose.established &&
    beforeFinal.termSet.established false &&
    wrong.termSet.established false &&
    openGuard ({f with performance := {f.performance with historyComplete := .unknown}}.plaintiffMayChoose) := by decide

theorem an_effective_choice_exhausts_this_single_mandate :
    let m := mandate "single selection"
    let first := statement m 40
    let second := {statement m 42 with id := "Bestimmung L15", selected := "Farid"}
    let ineffective := {first with addressee := "Nadja"}
    let simultaneous := {second with received := Observed.at 40}
    let m2 := {m with selection := "Eigenständig bezeichnete neue Auswahl P15"}
    let firstOfNew := {second with key := m2.key}
    let one : ThirdReview := ⟨m,[first,second],.yes,none,none,.yes⟩
    let two : ThirdReview := ⟨m,[first,simultaneous],.yes,none,none,.yes⟩
    let sameRecord := {simultaneous with id := first.id}
    let conflictingCopies := {two with declarations := [first,sameRecord]}
    let distinct : ThirdReview := ⟨m2,[first,firstOfNew],.yes,none,none,.yes⟩
    (one.thirdChoice first).established &&
    (one.thirdChoice second).established false &&
    ({one with declarations := [ineffective,second]}.thirdChoice second).established &&
    openGuard (two.thirdChoice first) && openGuard (two.thirdChoice simultaneous) &&
    openGuard (conflictingCopies.thirdChoice first) && openGuard (conflictingCopies.thirdChoice sameRecord) &&
    openGuard ({one with completeDeclarationHistory := .unknown}.thirdChoice first) &&
    (distinct.thirdChoice firstOfNew).established :=
  by decide

theorem statutory_enforcement_roles_do_not_follow_from_selecting_a_beneficiary :
    let d := duty "rights"
    let atTime := d.scope.asOf
    let requested (who : String) (role : EnforcementRole) := (applicant d who role atTime).mayDemand d atTime
    (requested "Ebru" (.heir .yes)).established &&
    (requested "Anni" (.coheir .yes)).established &&
    (requested "Timo" (.directBeneficiaryOfVacancy d.firstBearer .yes)).established &&
    (requested "Noah" (.directBeneficiaryOfVacancy "Ein anderer" .yes)).established false &&
    (requested "Behörde A" (.competentAuthority .yes .yes)).established &&
    (requested "Behörde B" (.competentAuthority .no .yes)).established false &&
    (requested "Behörde C" (.competentAuthority .yes .no)).established false &&
    (requested "Nadja" .performanceBeneficiary).established false &&
    openGuard (requested "Behörde D" (.competentAuthority .unknown .yes)) := by decide

private def showCase (d : Duty) (description : String) (branches : List (Branch String)) : PackageCase :=
  ({d.scope.gift.will.review with description} : TestamentaryDesignations.Evaluation).toCase branches
    ["Die Rechtsstellung und Vollziehungsakte sind der konkret bezeichneten Auflage und der jeweils maßgeblichen Zeit zugeordnet.",
     "Die prozessuale Rechtskraft, wirksame Mitteilung und Fristgrenzen sind rechtlich geprüfte Falldaten."]

private def thirdCase (r : ThirdReview) (description : String) : PackageCase :=
  showCase r.mandate.duty description (r.mandate.findings ++ r.findings)

private def plaintiffCase (r : PlaintiffReview) (description : String) : PackageCase :=
  let m := r.thirdReview.mandate
  showCase m.duty description (m.findings ++ r.thirdReview.findings ++ r.findings)

def cases : List PackageCase := [
  (let m := mandate "A2193-dritter-bestimmt-gegenueber-beschwertem"
   thirdCase ⟨m,[statement m 40],.yes,none,none,.yes⟩
     "Der Erblasser bestimmt den Förderzweck. Der beauftragte Dritte erklärt dem Beschwerten die Auswahl der begünstigten Person."),
  (let m := mandate "A2193-bestimmungsrecht-bereits-ausgeuebt"
   let first := statement m 40
   let second := {statement m 42 with id := "Bestimmung L15",selected := "Farid"}
   thirdCase ⟨m,[first,second],.yes,none,none,.yes⟩
     "Nadja ist für den einzelnen Auftrag bereits wirksam bestimmt. Der Dritte erklärt danach für denselben Auftrag eine Auswahl von Farid."),
  (let m := mandate "A2193-auswahl-zeitlich-nicht-geordnet"
   let first := statement m 40
   let second := {statement m 40 with selected := "Farid"}
   thirdCase ⟨m,[first,second],.yes,none,none,.yes⟩
     "Für dieselbe Erklärung und dieselbe Zugangsmarke sind zwei verschiedene Personen als ausgewählt dokumentiert."),
  (let m := mandate "A2193-falscher-adressat"
   thirdCase ⟨m,[statement m 40 "Nadja"],.yes,none,none,.yes⟩
     "Der Dritte erklärt die Auswahl gegenüber der ausgewählten Person. Die erforderliche Erklärung gegenüber dem Beschwerten fehlt."),
  (let m := mandate "A2193-zweck-nicht-vorgegeben"
   thirdCase ⟨{m with purposeDeterminedByTestator := .no},[statement m 40],.yes,none,none,.yes⟩
     "Der Erblasser überlässt dem Dritten auch die Bestimmung des Auflagenzwecks."),
  (let m := mandate "A2193-unvermoegen-des-dritten"
   thirdCase ⟨m,[],.yes,some (abilityLost m),none,.yes⟩
     "Der Dritte ist dauerhaft an der Bestimmung gehindert und hatte zuvor keine wirksame Auswahl erklärt."),
  (let f := fromCourt "A2193-nachlassgerichtliche-frist-verstrichen" (some 50)
   thirdCase f "Der Miterbe hat die Erklärungsfrist beantragt. Die Mitteilung geht am ersten Zeitpunkt nach Ablauf der Frist zu."),
  (let f := fromCourt "A2193-erklaerung-vor-ablauf" (some 49)
   thirdCase f "Die Erklärung geht bei t=49 beim Beschwerten ein. Die gerichtliche Frist läuft erst bei t=50 ab."),
  (let m := mandate "A2193-antrag-eines-nur-beguenstigten"
   let t := courtTerm m (.requester (applicant m.duty "Nadja" .performanceBeneficiary))
   thirdCase ⟨m,[],.yes,none,some t,.yes⟩
     "Die Antragstellerin ist lediglich als Begünstigte benannt. Eine eigene Stellung nach § 2194 ist ausgeschlossen."),
  (let m := mandate "A2193-klaegerin-setzt-vollziehungsfrist" (.bearer .yes)
   plaintiffCase (afterJudgment m) "Nach Rechtskraft setzt die Klägerin eine angemessene Vollziehungsfrist. Die Auflage wird bis zu ihrem Ablauf nicht vollzogen."),
  (let m := mandate "A2193-vollziehung-rechtzeitig" (.bearer .yes)
   plaintiffCase (afterJudgment m (Observed.at 69)) "Der Beschwerte vollzieht die Auflage bei t=69, noch bevor die angemessene Frist bei t=70 abläuft."),
  (let m := mandate "A2193-rechtskraft-noch-offen" (.bearer .yes)
   let f := afterJudgment m
   plaintiffCase {f with judgment := {f.judgment with final := {}}}
     "Die Verurteilung ist belegt. Der Eintritt der Rechtskraft ist offen."),
  (let d := duty "A2194-erbe-miterbin-und-unmittelbarer-vorteil"
   let people := [applicant d "Ebru" (.heir .yes) d.scope.asOf,
     applicant d "Anni" (.coheir .yes) d.scope.asOf,
     applicant d "Timo" (.directBeneficiaryOfVacancy d.firstBearer .yes) d.scope.asOf]
   showCase d "Erbe und Miterbin verlangen Vollziehung. Einem weiteren Beteiligten käme der Wegfall der ursprünglich Beschwerten unmittelbar zugute."
     (people.flatMap (·.findings d))),
  (let d := duty "A2194-behoerde-und-oeffentliches-interesse"
   let people := [applicant d "Behörde A" (.competentAuthority .yes .yes) d.scope.asOf,
     applicant d "Behörde B" (.competentAuthority .no .yes) d.scope.asOf,
     applicant d "Behörde C" (.competentAuthority .yes .no) d.scope.asOf,
     applicant d "Nadja" .performanceBeneficiary d.scope.asOf]
   showCase d "Die Zuständigkeit und das öffentliche Interesse decken sich nur beim Verlangen der Behörde A."
     (people.flatMap (·.findings d)))]

end Examples

def package : Package :=
  ⟨"testamentary-charge-execution", "Bestimmung und Vollziehung einer testamentarischen Auflage (§§ 2193–2194 BGB)", Examples.cases⟩

end GermanLegalLean.BGB.TestamentaryChargeExecution
