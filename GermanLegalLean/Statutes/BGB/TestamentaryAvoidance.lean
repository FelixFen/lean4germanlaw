import GermanLegalLean.Statutes.BGB.TestamentaryDesignations
import GermanLegalLean.Statutes.BGB.EstateInventory

namespace GermanLegalLean.BGB.TestamentaryAvoidance

open InheritanceAcceptance (Observed)
open TestamentaryDesignations (Gift)
open EstateInventory (Clock)

private def meaningId := "bgb.2078.1.1.material-content-or-declaration-error"
private def motiveId := "bgb.2078.2.1.determinative-mistake-about-circumstance"
private def threatId := "bgb.2078.2.1.determinative-unlawful-threat"
private def noRelianceId := "bgb.2078.3.1.reliance-liability-under-122-excluded"
private def omissionId := "bgb.2079.1.omitted-protected-heir"
private def sameWillId := "bgb.2079.2.same-disposition-despite-knowledge-bars-avoidance"
private def immediateId := "bgb.2080.1.1.immediate-advantage-confers-standing"
private def personalErrorId := "bgb.2080.2.1.exclusive-standing-for-error-about-one-person"
private def onlyOmittedId := "bgb.2080.3.1.only-omitted-protected-heir-may-contest"
private def probateNoticeId := "bgb.2081.1.1.declaration-to-probate-court"
private def informId := "bgb.2081.2.1.probate-court-notifies-beneficiary"
private def inspectId := "bgb.2081.2.2.inspection-on-credible-legal-interest"
private def noDirectRightId := "bgb.2081.3.1.court-route-for-no-third-party-right"
private def oneYearId := "bgb.2082.1.1.one-year-period"
private def knowledgeId := "bgb.2082.2.1.knowledge-starts-period"
private def adjustmentsId := "bgb.2082.2.2.corresponding-suspension-and-minimum-periods"
private def thirtyYearsId := "bgb.2082.3.1.thirty-years-after-inheritance-opening"
private def refusalId := "bgb.2083.1.performance-defense-despite-time-bar"

private def relianceRef := "bgb.122.1.1.reliance-liability"
private def mandatoryRef := "bgb.2303.1.1.compulsory-share-status-for-omission-reference"
private def directOpponentRef := "bgb.143.4.1.direct-beneficiary"
private def forceRef := "bgb.206.1.force-majeure"
private def representativeRef := "bgb.210.1.1.capacity-minimum"
private def estateRef := "bgb.211.1.estate-minimum"

private def fact (label : String) (evidence : Evidence) (refs : List String) : Guard := .fact label evidence refs
private def gap (label : String) (e : Evidence) (refs : List String) : Guard :=
  fact label (if e == .disputed then .disputed else .unknown) refs
private def openBy (label : String) (refs : List String) : Guard := fact label .unknown refs

private def before (earlier later : Option Tick) (label : String) (refs : List String) : Guard :=
  match earlier, later with
  | some a, some b => if a == b then openBy (label ++ ". Reihenfolge bei gleicher Zeitmarke ist offen.") refs
    else .check s!"{label}, t={a} < t={b}" (a < b)
  | _, _ => openBy (label ++ ". Beide maßgeblichen Zeitpunkte sind festgestellt.") refs

private def emit (id subject outcome : String) (refs : List String) (g : Guard)
    (time : Option Tick := none) : Branch String := ⟨id, refs, subject, outcome, g, time⟩

structure Matter where
  gift : Gift
  groundId : String
  part : String
  selectedPartVerified : Evidence := .unknown
  deriving Repr

def Matter.guard (m : Matter) (refs : List String) : Guard := .all [m.gift.guard refs,
  .check "Anfechtungsgrund und betroffener Ausschnitt der Verfügung sind bezeichnet" (!m.groundId.isEmpty && !m.part.isEmpty),
  fact "Geprüfter Ausschnitt gehört zu genau dieser testamentarischen Verfügung" m.selectedPartVerified refs]

namespace Grounds

inductive ErrorKind where
  | content | unmeantDeclaration
  deriving Repr

inductive MistakeKind where
  | assumedEntry | assumedNonEntry | predictedEntry | predictedNonEntry
  deriving Repr

structure Error where
  kind : ErrorKind
  natureAndErrorEstablished : Evidence := .unknown
  atExecution : Evidence := .unknown
  wouldDeclineAtFullKnowledge : Evidence := .unknown
  deriving Repr

structure Motive where
  kind : MistakeKind
  circumstance : String
  assumptionOrExpectationWasErroneous : Evidence := .unknown
  influencedThisDispositionAtExecution : Evidence := .unknown
  deriving Repr

structure Threat where
  act : String
  actualThreatFound : Evidence := .unknown
  unlawful : Evidence := .unknown
  inducedThisDisposition : Evidence := .unknown
  deriving Repr

structure Omission where
  protectedHeir : String
  legallyPresentAtInheritanceOpening : Evidence := .unknown
  compulsoryShareEntitlementAtOpening : Evidence := .unknown
  passedOverByThisDisposition : Evidence := .unknown
  existenceKnownAtExecution : Evidence := .unknown
  birth : Observed := {}
  acquiredCompulsoryShareStatus : Observed := {}
  laterStatusAcquisitionIsQualified : Evidence := .unknown
  wouldMakeSameDispositionIfAware : Evidence := .unknown
  deriving Repr

inductive Kind where
  | error (facts : Error)
  | motive (facts : Motive)
  | threat (facts : Threat)
  | omission (facts : Omission)
  | unclear | disputed
  deriving Repr

def Kind.refs : Kind → List String
  | .error _ => [meaningId]
  | .motive _ => [motiveId]
  | .threat _ => [threatId]
  | .omission _ => [omissionId, sameWillId]
  | _ => [meaningId, motiveId, threatId, omissionId]

def Kind.isErrorUnder2078 : Kind → Bool
  | .error _ | .motive _ => true
  | _ => false

def Kind.is2078 : Kind → Bool
  | .error _ | .motive _ | .threat _ => true
  | _ => false

def Omission.alternatives (o : Omission) (m : Matter) : Guard :=
  let refs := [omissionId]
  let time := m.gift.will.executed.time
  let asOf := m.gift.will.review.asOf
  .any [.deny (fact "Der Erblasser wusste bei Errichtung vom Vorhandensein dieser Person" o.existenceKnownAtExecution refs),
    .all [o.birth.byTime "Geburt dieser Person ist festgestellt" asOf refs,
      before time o.birth.time "Die Geburt dieser Person erfolgte nach Errichtung" refs],
    .all [o.acquiredCompulsoryShareStatus.byTime "Erwerb der Pflichtteilsberechtigung ist rechtlich festgestellt" m.gift.deathAt refs,
      before time o.acquiredCompulsoryShareStatus.time "Pflichtteilsberechtigung ist nach Errichtung entstanden" refs,
      fact "Es handelt sich gerade um die für den Erbfall maßgebliche Pflichtteilsberechtigung" o.laterStatusAcquisitionIsQualified refs]]

def Omission.base (o : Omission) (m : Matter) : Guard := .all [m.guard [omissionId],
  .check "Übergangene Person ist eindeutig benannt" !o.protectedHeir.isEmpty,
  fact "Die bezeichnete Person war zur Zeit des tatsächlichen Erbfalls im rechtlich maßgeblichen Sinne vorhanden"
    o.legallyPresentAtInheritanceOpening [omissionId],
  fact "Dieselbe Person war zur Zeit des Erbfalls pflichtteilsberechtigt"
    o.compulsoryShareEntitlementAtOpening [omissionId, mandatoryRef],
  fact "Person wurde in der konkreten Verfügung im geprüften Umfang übergangen" o.passedOverByThisDisposition [omissionId],
  o.alternatives m]

def Omission.retainsIntent (o : Omission) : Guard :=
  fact "Bei richtiger Kenntnis hätte der Erblasser in diesem Umfang gleich verfügt"
    o.wouldMakeSameDispositionIfAware [sameWillId]

def Kind.material (k : Kind) (m : Matter) : Guard :=
  let refs := k.refs
  match k with
  | .error e => .all [m.guard refs,
      fact (match e.kind with
        | .content => "Beim Erklären irrte der Erblasser über den Inhalt"
        | .unmeantDeclaration => "Der Erblasser wollte eine Erklärung dieses Inhalts überhaupt nicht abgeben")
        e.natureAndErrorEstablished refs,
      fact "Der Irrtum betrifft den Moment der Errichtung der bezeichneten Verfügung" e.atExecution refs,
      fact "Bei Kenntnis der Sachlage hätte der Erblasser die Erklärung in diesem Umfang nicht abgegeben"
        e.wouldDeclineAtFullKnowledge refs]
  | .motive p => .all [m.guard refs, .check "Für die Verfügung maßgeblicher Umstand ist bezeichnet" !p.circumstance.isEmpty,
      fact (match p.kind with
        | .assumedEntry => "Irrige Annahme des Eintritts eines Umstands"
        | .assumedNonEntry => "Irrige Annahme des Nichteintritts eines Umstands"
        | .predictedEntry => "Irrige Erwartung des Eintritts eines Umstands"
        | .predictedNonEntry => "Irrige Erwartung des Nichteintritts eines Umstands")
        p.assumptionOrExpectationWasErroneous refs,
      fact "Diese irrige Annahme oder Erwartung bestimmte die bezeichnete Verfügung im geprüften Umfang"
        p.influencedThisDispositionAtExecution refs]
  | .threat t => .all [m.guard refs, .check "Geprüfte Drohung ist bestimmt" !t.act.isEmpty,
      fact "Die bezeichnete Drohung lag tatsächlich vor" t.actualThreatFound refs,
      fact "Gerade diese Drohung war widerrechtlich" t.unlawful refs,
      fact "Die Drohung hat den Erblasser zur bezeichneten Verfügung in diesem Umfang bestimmt"
        t.inducedThisDisposition refs]
  | .omission o => .all [o.base m, .deny o.retainsIntent]
  | .unclear => openBy "Konkreter materieller Anfechtungsgrund ist festgestellt" refs
  | .disputed => fact "Konkreter materieller Anfechtungsgrund ist streitig" .disputed refs

def Kind.findings (k : Kind) (m : Matter) : List (Branch String) :=
  let material := k.material m
  let id := match k with
    | .error e => match e.kind with | .content => "2078-content-error" | .unmeantDeclaration => "2078-unmeant-declaration"
    | .motive _ => "2078-determinative-motive-error"
    | .threat _ => "2078-determinative-unlawful-threat"
    | .omission _ => "2079-omission-of-protected-heir"
    | _ => "2078-2079-ground-unresolved"
  [emit id m.part "Für diese Verfügung im bezeichneten Umfang ist der ausgewählte materielle Anfechtungsgrund festgestellt."
    k.refs material] ++
  (match k with
   | .omission o => [emit "2079-counterfactual-same-disposition-prevents-avoidance" m.part
       "Die Verfügung wäre bei Kenntnis ebenso ergangen. Aus dieser Übergehung folgt insoweit keine Anfechtbarkeit."
       [omissionId, sameWillId] (.all [o.base m, o.retainsIntent])]
   | _ => [emit "2078-section-122-reliance-liability-excluded" m.part
       "§ 122 ist auf diesen erfassten testamentarischen Anfechtungsgrund nicht anzuwenden."
       [noRelianceId, relianceRef] (.all [.check "Materieller Grund fällt in § 2078" k.is2078, material])])

end Grounds

namespace Standing

inductive ErrorTarget where
  | notLimitedToOnePerson (checked : Evidence)
  | onlyOnePerson (person : String) (checked : Evidence) (actuallyEntitled : Evidence)
      (notLivingAtFall : Evidence) (wouldBeEntitledIfAlive : Evidence)
  | unclear | disputed
  deriving Repr

structure Facts where
  person : String
  will : String
  clause : String
  part : String
  ground : String
  immediatelyBenefitsFromRemovingThisPart : Evidence := .unknown
  errorTarget : ErrorTarget := .unclear
  deriving Repr

def Facts.sameScope (f : Facts) (m : Matter) : Bool := !f.person.isEmpty && f.will == m.gift.will.id &&
  f.clause == m.gift.clause && f.part == m.part && f.ground == m.groundId

def Facts.immediate (f : Facts) (m : Matter) : Guard := .all [m.guard [immediateId],
  .check "Person, Verfügung, Anfechtungsgrund und Umfang der Aufhebung sind aufeinander bezogen" (f.sameScope m),
  fact "Dieser Person käme die Aufhebung des geprüften Umfangs unmittelbar rechtlich zugute"
    f.immediatelyBenefitsFromRemovingThisPart [immediateId]]

def Facts.personalErrorBarsOther (f : Facts) (k : Grounds.Kind) : Guard :=
  let refs := [personalErrorId]
  if !k.isErrorUnder2078 then .bottom else match f.errorTarget with
    | .notLimitedToOnePerson e => if e == .yes then .bottom else
        gap "Ausschließlicher Irrtumsbezug und Berechtigung einer bestimmten Person sind geprüft" e refs
    | .onlyOnePerson p checked actual neverAlive hypothetical => .all [
        .check "Geprüfter Anfechtender ist jemand anderes als die ausschließlich betroffene Person"
          (!p.isEmpty && p != f.person),
        fact "Dieser Irrtum bezieht sich ausschließlich auf die bezeichnete Person" checked refs,
        .any [fact "Die ausschließlich betroffene Person ist selbst anfechtungsberechtigt" actual refs,
          .all [fact "Die ausschließlich betroffene Person lebte beim Erbfall nicht" neverAlive refs,
            fact "Sie wäre bei unterstelltem Leben zum tatsächlichen Erbfall anfechtungsberechtigt" hypothetical refs]]]
    | .unclear => openBy "Ausschließlicher Bezug zu einer vorrangig berechtigten Person ist geklärt" refs
    | .disputed => fact "Ausschließlicher Personenbezug des Irrtums ist streitig" .disputed refs

def Facts.omissionPerson (f : Facts) (k : Grounds.Kind) : Guard := match k with
  | .omission o => .check "Anfechtende Person ist genau der übergangene Pflichtteilsberechtigte" (o.protectedHeir == f.person)
  | _ => .top

def Facts.eligible (f : Facts) (m : Matter) (k : Grounds.Kind) : Guard :=
  .all [f.immediate m, k.material m, .deny (f.personalErrorBarsOther k), f.omissionPerson k]

def Facts.findings (f : Facts) (m : Matter) (k : Grounds.Kind) : List (Branch String) :=
  [emit "2080-person-is-entitled-to-contest" f.person
    "Die bezeichnete Person ist für den ausgewählten, materiell belegten Grund zur Anfechtung dieses Verfügungsausschnitts berechtigt."
    (match k with | .omission _ => [immediateId, onlyOmittedId] | _ => [immediateId]) (f.eligible m k),
   emit "2080-other-person-excluded-by-exclusive-error-reference" f.person
     "Der alleinige Irrtumsbezug und die nachgewiesene Vorrangposition schließen die andere Person von der Anfechtung aus."
     [personalErrorId] (.all [m.guard [personalErrorId], .check "Person und Irrtum sind demselben Fall zugeordnet" (f.sameScope m),
       k.material m, f.personalErrorBarsOther k])]

end Standing

namespace Declaration

inductive CourtDisposition where
  | appointHeir | excludeIntestateHeir | appointExecutor
  deriving Repr

inductive Shape where
  | directCourtDisposition (kind : CourtDisposition)
  | revokeCourtDisposition (kind : CourtDisposition)
  | charge | otherwiseNoRightForAnother | createsRightForAnother
  | unclear | disputed
  deriving Repr

inductive Recipient where
  | probateCourt (court : String) (legallyResponsible : Evidence)
  | directlyBenefited (person : String) (requiredOpponentsReached : Evidence)
  | wrong | unknown | disputed
  deriving Repr

structure Facts where
  id : String
  person : String
  will : String
  clause : String
  part : String
  ground : String
  shape : Shape := .unclear
  legalShapeVerified : Evidence := .unknown
  recipient : Recipient := .unknown
  received : Observed := {}
  identifiesChallengePrecisely : Evidence := .unknown
  requirementsForEffectiveDelivery : Evidence := .unknown
  deriving Repr

def Facts.sameScope (f : Facts) (m : Matter) : Bool := !f.id.isEmpty && !f.person.isEmpty &&
  f.will == m.gift.will.id && f.clause == m.gift.clause && f.part == m.part && f.ground == m.groundId

def Facts.base (f : Facts) (m : Matter) (refs : List String) : Guard := .all [m.guard refs,
  .check "Erklärende Person, Verfügung und genau betroffener Ausschnitt sind bezeichnet" (f.sameScope m),
  f.received.byTime "Anfechtungserklärung wurde vom geprüften Empfänger tatsächlich empfangen" m.gift.will.review.asOf refs,
  before (some m.gift.deathAt) f.received.time "Empfang der Erklärung liegt nach dem Erbfall" refs,
  fact "Empfangene Erklärung bezeichnet eine Anfechtung gerade dieses Verfügungsausschnitts" f.identifiesChallengePrecisely refs,
  fact "Rechtlich erheblicher Zugang und weitere Erklärungsanforderungen wurden gesondert beurteilt"
    f.requirementsForEffectiveDelivery refs]

def Facts.namedCourt (f : Facts) : Option String := match f.recipient with
  | .probateCourt court _ => some court
  | _ => none

def Facts.shapeIn (f : Facts) (route : String) (satisfies : Shape → Bool) : Guard :=
  .all [fact "Art der angefochtenen testamentarischen Verfügung ist rechtlich festgestellt" f.legalShapeVerified [route],
    match f.shape with
    | .unclear => openBy "Inhalt und für die Anfechtung maßgebliche Art der Verfügung stehen fest" [route]
    | .disputed => fact "Art der Verfügung ist streitig" .disputed [route]
    | selected => .check "Die angefochtene Verfügung liegt im Umfang dieser Empfängerregel" (satisfies selected)]

def Facts.courtPath (f : Facts) (m : Matter) (byContent : Bool) : Guard :=
  let ref := if byContent then noDirectRightId else probateNoticeId
  let refs := [ref]
  .all [f.base m refs, f.shapeIn ref (fun
      | .directCourtDisposition _ | .revokeCourtDisposition _ => !byContent
      | .charge | .otherwiseNoRightForAnother => byContent
      | _ => false),
    match f.recipient with
    | .probateCourt court legit => .all [.check "Empfangendes Nachlassgericht ist bezeichnet" !court.isEmpty,
        fact "Erklärung wurde dem tatsächlich zuständigen Nachlassgericht wirksam zugeleitet" legit refs]
    | .unknown => openBy "Zuständiges Gericht als rechtlicher Erklärungsempfänger ist geklärt" refs
    | .disputed => fact "Zuständiges Gericht als Erklärungsempfänger ist streitig" .disputed refs
    | _ => .bottom]

def Facts.directPath (f : Facts) (m : Matter) : Guard :=
  let refs := [directOpponentRef]
  .all [f.base m refs, f.shapeIn directOpponentRef (fun | .createsRightForAnother => true | _ => false),
    match f.recipient with
    | .directlyBenefited person legit => .all [.check "Unmittelbar begünstigter Anfechtungsgegner ist bestimmt" !person.isEmpty,
        fact "Erklärung hat sämtliche für diesen Umfang erforderlichen Anfechtungsgegner erreicht" legit refs]
    | .unknown => openBy "Unmittelbar Begünstigter als Anfechtungsgegner und Zugang sind geklärt" refs
    | .disputed => fact "Anfechtungsgegner oder Zugang sind streitig" .disputed refs
    | _ => .bottom]

def Facts.authorizedDelivery (f : Facts) (m : Matter) : Guard :=
  .any [f.courtPath m false, f.courtPath m true, f.directPath m]

def Facts.findings (f : Facts) (m : Matter) : List (Branch String) :=
  [emit "2081-selected-declaration-received-by-competent-probate-court" f.id
    "Die Anfechtungserklärung für die ausgewählte Verfügung aus § 2081 Abs. 1 ist dem zuständigen Nachlassgericht zugegangen."
    [probateNoticeId] (f.courtPath m false) f.received.time,
   emit "2081-no-direct-right-disposition-declared-to-probate-court" f.id
    "Eine Verfügung ohne Rechtsbegründung für einen anderen wird im geprüften Ausschnitt gegenüber dem zuständigen Nachlassgericht angefochten."
    [noDirectRightId, probateNoticeId] (f.courtPath m true) f.received.time,
   emit "143-direct-beneficiary-appropriate-opponent-for-given-avoidance" f.id
    "Für diese gesondert als unmittelbar rechtsbegründend eingeordnete Verfügung ist die Erklärung gegenüber dem rechtlich geprüften Anfechtungsgegner erfasst."
    [directOpponentRef] (f.directPath m) f.received.time]

structure BenefitNotice where
  declaration : String
  court : String
  beneficiary : String
  directBenefitFromThisDisposition : Evidence := .unknown
  notified : Observed := {}
  actualNoticeConcernsThisDeclaration : Evidence := .unknown
  deriving Repr

structure Inspection where
  declaration : String
  court : String
  applicant : String
  applied : Observed := {}
  credibleLegalInterest : Evidence := .unknown
  deriving Repr

def Facts.courtDeclaration (f : Facts) (m : Matter) : Guard := .any [f.courtPath m false, f.courtPath m true]

def BenefitNotice.required (n : BenefitNotice) (f : Facts) (m : Matter) : Guard := .all [f.courtDeclaration m,
  .check "Mitteilung betrifft denselben Erklärungsvorgang beim zuständigen Gericht und einen bestimmten Begünstigten"
    (n.declaration == f.id && some n.court == f.namedCourt && !n.beneficiary.isEmpty),
  fact "Der konkret bezeichneten Person kommt diese angefochtene Verfügung unmittelbar zugute"
    n.directBenefitFromThisDisposition [informId]]

def BenefitNotice.findings (n : BenefitNotice) (f : Facts) (m : Matter) : List (Branch String) :=
  [emit "2081-probate-court-should-notify-directly-benefited-person" n.beneficiary
    "Das Nachlassgericht soll dem unmittelbar aus der geprüften Verfügung Begünstigten die Anfechtungserklärung mitteilen."
    [informId] (n.required f m) f.received.time,
   emit "2081-beneficiary-notification-actually-given" n.beneficiary
    "Die Mitteilung dieser Anfechtungserklärung durch das Nachlassgericht ist für den ausgewiesenen Empfänger belegt."
    [informId] (.all [n.required f m,
       n.notified.byTime "Gerichtliche Mitteilung wurde tatsächlich abgegeben" m.gift.will.review.asOf [informId],
       before f.received.time n.notified.time "Gerichtliche Mitteilung folgte auf den Empfang der Erklärung" [informId],
       fact "Die Mitteilung betrifft genau diese Erklärung und diese Person" n.actualNoticeConcernsThisDeclaration [informId]])
    n.notified.time]

def Inspection.access (i : Inspection) (f : Facts) (m : Matter) : Guard := .all [f.courtDeclaration m,
  .check "Person stellte das Einsichtsverlangen zu derselben Erklärung beim zuständigen Gericht"
    (i.declaration == f.id && some i.court == f.namedCourt && !i.applicant.isEmpty),
  i.applied.byTime "Einsichtsverlangen liegt bis zur Bewertung vor" m.gift.will.review.asOf [inspectId],
  fact "Die bezeichnete Person hat ein rechtliches Interesse an Einsicht glaubhaft gemacht"
    i.credibleLegalInterest [inspectId]]

def Inspection.finding (i : Inspection) (f : Facts) (m : Matter) : Branch String :=
  emit "2081-court-must-permit-inspection-for-proved-legal-interest" i.applicant
    "Das Gericht hat der bezeichneten Person wegen ihres glaubhaft gemachten rechtlichen Interesses Einsicht in die Erklärung zu gestatten."
    [inspectId] (i.access f m) i.applied.time

end Declaration

namespace Period

structure Knowledge where
  person : String
  ground : String
  will : String
  clause : String
  learned : Observed := {}
  firstSufficientKnowledge : Evidence := .unknown
  deriving Repr

structure Adjustments where
  forceMajeure : Evidence := .unknown
  capacityMinimum : Evidence := .unknown
  estateMinimum : Evidence := .unknown
  determinationComplete : Evidence := .unknown
  reportedEnd : Clock := {}
  deriving Repr

def Adjustments.ordinary (a : Adjustments) : Guard := .all [
  .deny (fact "§ 206-Fall der einschlägigen Hemmung liegt vor" a.forceMajeure [adjustmentsId, forceRef]),
  .deny (fact "§ 210-Fall der einschlägigen Ablaufhemmung liegt vor" a.capacityMinimum [adjustmentsId, representativeRef]),
  .deny (fact "§ 211-Fall der einschlägigen Ablaufhemmung liegt vor" a.estateMinimum [adjustmentsId, estateRef])]

def Adjustments.hasEffect (a : Adjustments) : Guard := .deny a.ordinary

structure Facts where
  knowledge : Knowledge
  nominal : Clock := {}
  adjusted : Adjustments := {}
  absolute : Clock := {}
  deriving Repr

def Facts.knowledgeGuard (f : Facts) (m : Matter) (s : Standing.Facts) : Guard :=
  let refs := [knowledgeId]
  .all [m.guard refs,
    if f.knowledge.person == s.person && f.knowledge.ground == m.groundId &&
        f.knowledge.will == m.gift.will.id && f.knowledge.clause == m.gift.clause then .top
      else openBy "Kenntnisbefund muss gerade diese anfechtungsberechtigte Person und den ausgewählten Grund betreffen" refs,
    f.knowledge.learned.byTime "Die anfechtende Person erlangte hinreichende Kenntnis des konkreten Anfechtungsgrundes"
      m.gift.will.review.asOf refs,
    fact "Ausgewiesener Zeitpunkt ist die erste rechtlich hinreichende Kenntnis"
      f.knowledge.firstSufficientKnowledge refs]

def Facts.start (f : Facts) (m : Matter) (s : Standing.Facts) : Option Tick := do
  if !(f.knowledgeGuard m s).established then none else
    let known ← f.knowledge.learned.time
    some (max known m.gift.deathAt)

def Facts.relativeEnd (f : Facts) (m : Matter) (s : Standing.Facts) : Option Tick := do
  let started ← f.start m s
  let ordinary ← f.nominal.boundary started
  if f.adjusted.ordinary.established then some ordinary
  else if f.adjusted.hasEffect.established && f.adjusted.determinationComplete == .yes then
    let endpoint ← f.adjusted.reportedEnd.boundary started
    if ordinary ≤ endpoint then some endpoint else none
  else none

def Facts.absoluteEnd (f : Facts) (m : Matter) : Option Tick :=
  f.absolute.boundary m.gift.deathAt

def Facts.relativeAppraisal (f : Facts) (m : Matter) (s : Standing.Facts) : Guard :=
  let refs := [oneYearId, knowledgeId, adjustmentsId]
  match f.relativeEnd m s with
  | some stop => fact s!"Für den maßgeblichen Beginn und die gesetzlichen Anschlussfragen geprüfte erste Zeitmarke nach Fristablauf t={stop}"
      .yes refs
  | none => .all [
      gap "Kalenderbeleg für die einjährige Frist ist vollständig an den Kenntnisbeginn gebunden" f.nominal.certified refs,
      .any [f.adjusted.ordinary, .all [f.adjusted.hasEffect,
        gap "Das ermittelte Fristende erfasst die einschlägigen Wirkungen nach §§ 206, 210, 211" f.adjusted.determinationComplete refs]]]

def Facts.relativeTime (f : Facts) (m : Matter) (s : Standing.Facts) (t : Tick) : Guard :=
  .all [f.relativeAppraisal m s, match f.relativeEnd m s with
    | some stop => .check "Empfang liegt vor der ersten Zeitmarke nach Ablauf der Anfechtungsfrist" (t < stop)
    | none => openBy "Ablauf der einjährigen Frist für diese Anfechtung bleibt zu bestimmen" [oneYearId]]

def Facts.absoluteTime (f : Facts) (m : Matter) (t : Tick) : Guard :=
  .all [f.absolute.explained m.gift.deathAt "Dreißigjahresgrenze seit dem tatsächlichen Erbfall" [thirtyYearsId],
    match f.absoluteEnd m with
    | some stop => .check "Empfang liegt vor dem maßgeblichen Ausschluss seit Erbfall" (t < stop)
    | none => openBy "Absolute Grenze seit dem Erbfall ist kalendarisch bestimmt" [thirtyYearsId]]

def Facts.timely (f : Facts) (m : Matter) (s : Standing.Facts) (d : Declaration.Facts) : Guard :=
  match d.received.time with
  | some t => .all [f.relativeTime m s t, f.absoluteTime m t]
  | none => openBy "Maßgeblicher rechtlicher Empfangszeitpunkt für die Anfechtungsfrist ist geklärt" [oneYearId, thirtyYearsId]

def Facts.findings (f : Facts) (m : Matter) (s : Standing.Facts) (g : Grounds.Kind)
    (d : Option Declaration.Facts) : List (Branch String) :=
  let granted := s.eligible m g
  let time := m.gift.will.review.asOf
  let refs := [oneYearId, knowledgeId, adjustmentsId]
  [emit "2082-knowledge-start-of-year" s.person
    "Erste hinreichende Kenntnis der konkret berechtigten Person trägt den Beginn der Jahresfrist im geprüften Umfang."
    [knowledgeId] (.all [granted, f.knowledgeGuard m s]) (f.start m s),
   emit "2082-adjusted-annual-deadline-established" m.part
    "Die jährliche Anfechtungsfrist wurde mit den rechtlich geprüften Hemmungs- und Mindestfristen bestimmt."
    refs (.all [granted, f.relativeAppraisal m s]) (f.relativeEnd m s),
   emit "2082-annual-period-expired-by-assessment" m.part
    "Die Jahresfrist für die Anfechtung ist im Bewertungszeitpunkt abgelaufen."
    [oneYearId, adjustmentsId] (.all [granted, .deny (f.relativeTime m s time)]) (f.relativeEnd m s),
   emit "2082-absolute-thirty-year-exclusion-by-assessment" m.part
    "Seit dem Erbfall ist die absolute Ausschlussgrenze im Bewertungszeitpunkt abgelaufen."
    [thirtyYearsId] (.all [m.guard [thirtyYearsId], .deny (f.absoluteTime m time)]) (f.absoluteEnd m)] ++
  d.elim [] (fun d => [emit "2082-receipt-before-relative-and-absolute-boundaries" d.id
    "Die Erklärung ist im geprüften zeitlichen Ausschnitt vor der relativen und absoluten Anfechtungsgrenze angekommen."
    [oneYearId, thirtyYearsId] (.all [granted,
      .check "Fristbefund betrifft dieselbe Erklärung des Bewerteten für denselben Umfang"
        (d.person == s.person && d.sameScope m),
      d.received.byTime "Rechtlich zu prüfender Empfang der Erklärung steht fest" time refs,
      before (some m.gift.deathAt) d.received.time "Erklärung wurde nach dem tatsächlichen Erbfall empfangen" refs,
      f.timely m s d]) d.received.time])

end Period

structure Refusal where
  person : String
  will : String
  clause : String
  part : String
  performance : String
  obligedByThisClause : Evidence := .unknown
  performanceInTheAvoidableScope : Evidence := .unknown
  otherStanding : Option Standing.Facts := none
  standingInquiryComplete : Evidence := .unknown
  deriving Repr

def Refusal.dispositionAvoidable (r : Refusal) (m : Matter) (k : Grounds.Kind) (s : Standing.Facts) : Guard :=
  .all [k.material m, .any [s.eligible m k,
    match r.otherStanding with
    | some other => .all [.check "Der weitere Befund betrifft eine vom bereits geprüften Anfechtenden verschiedene Person"
        (other.person != s.person), other.eligible m k]
    | none => .bottom,
    match r.standingInquiryComplete with
    | .yes => .bottom
    | evidence => gap "Für genau diesen Grund und Verfügungsausschnitt ist die Anfechtungsberechtigung wenigstens einer Person zu klären"
        evidence [refusalId, immediateId]]]

def Refusal.access (r : Refusal) (m : Matter) (k : Grounds.Kind) (s : Standing.Facts) : Guard := .all [
  .check "Beschwerter, bezeichnete Leistung und der betroffene Verfügungsausschnitt sind einander zugeordnet"
    (!r.person.isEmpty && !r.performance.isEmpty && r.will == m.gift.will.id && r.clause == m.gift.clause && r.part == m.part),
  fact "Diese letztwillige Verfügung begründet für den geprüften Beschwerten die bezeichnete Leistungsverpflichtung"
    r.obligedByThisClause [refusalId],
  fact "Die bezeichnete Leistung gehört zum von dem Anfechtungsgrund betroffenen Ausschnitt der Verpflichtung"
    r.performanceInTheAvoidableScope [refusalId],
  r.dispositionAvoidable m k s]

def Refusal.finding (r : Refusal) (m : Matter) (k : Grounds.Kind) (s : Standing.Facts) : Branch String :=
  emit "2083-burdened-person-may-refuse-performance-on-avoidability" r.performance
    "Der Beschwerte kann die aus der anfechtbaren Verfügung geschuldete Leistung im erfassten Umfang verweigern. Die Fristsperre des § 2082 steht dieser Einrede nicht entgegen."
    ([refusalId, immediateId, oneYearId, thirtyYearsId] ++ k.refs) (r.access m k s)

structure Facts where
  matter : Matter
  ground : Grounds.Kind
  standing : Standing.Facts
  declaration : Option Declaration.Facts := none
  period : Option Period.Facts := none
  courtNotice : Option Declaration.BenefitNotice := none
  inspection : Option Declaration.Inspection := none
  refusal : Option Refusal := none
  deriving Repr

def Facts.completedChallenge (f : Facts) : Guard :=
  let refs := [probateNoticeId, oneYearId, immediateId]
  .all [f.standing.eligible f.matter f.ground,
    match f.declaration, f.period with
    | some decl, some timing => .all [
        .check "Abgegebene Anfechtungserklärung stammt von genau dieser berechtigten Person" (decl.person == f.standing.person),
        decl.authorizedDelivery f.matter, timing.timely f.matter f.standing decl]
    | _, _ => openBy "Erklärung, maßgeblicher Empfang und Fristvoraussetzungen der Anfechtung sind bestimmt" refs]

def Facts.findings (f : Facts) : List (Branch String) :=
  let m := f.matter
  f.ground.findings m ++ f.standing.findings m f.ground ++
  f.declaration.elim [] (fun d => d.findings m ++ f.courtNotice.elim [] (·.findings d m) ++
    f.inspection.elim [] (fun i => [i.finding d m])) ++
  f.period.elim [] (fun timing => timing.findings m f.standing f.ground f.declaration) ++
  [emit "2078-2082-challenge-effectively-declared-in-checked-scope" m.part
    "Materieller Grund, Anfechtungsberechtigung, rechtlich maßgebliche Erklärung und Fristen tragen die Anfechtung im geprüften Ausschnitt."
    (f.ground.refs ++ [immediateId, oneYearId, thirtyYearsId]) f.completedChallenge
    (f.declaration.bind (·.received.time))] ++
  f.refusal.elim [] (fun r => [r.finding m f.ground f.standing])

namespace Examples

private def matter (id description : String) : Matter :=
  ⟨⟨⟨⟨id, description, 235, .yes⟩, "Testament R", "Karl", .at 20⟩, "Zuwendung K", "Nachlass Karl",
    60, .yes, .yes, .unknown, .unknown⟩, "Grund G", "Ausschnitt A", .yes⟩

private def standing (who : String := "Alex") (restricted : Standing.ErrorTarget := .notLimitedToOnePerson .yes) : Standing.Facts :=
  ⟨who, "Testament R", "Zuwendung K", "Ausschnitt A", "Grund G", .yes, restricted⟩

private def challenge (id description : String) (ground : Grounds.Kind)
    (s : Standing.Facts := standing) : Facts := ⟨matter id description, ground, s, none, none, none, none, none⟩

private def error := Grounds.Kind.error ⟨.content, .yes, .yes, .yes⟩
private def declarationError := Grounds.Kind.error ⟨.unmeantDeclaration, .yes, .yes, .yes⟩
private def motive := Grounds.Kind.motive ⟨.predictedNonEntry, "Aufgabe des Betriebs", .yes, .yes⟩
private def actualThreat := Grounds.Kind.threat ⟨"Drohung D", .yes, .yes, .yes⟩
private def groundSameContentKnowing := Grounds.Kind.error ⟨.content, .yes, .yes, .no⟩
private def threatWrong := Grounds.Kind.threat ⟨"Drohung D", .yes, .no, .yes⟩

private def content := challenge "T2078-content-error-with-material-effect"
  "Karl irrte bei der Erklärung über ihren Inhalt und hätte bei Kenntnis der Sachlage im geprüften Ausschnitt nicht so verfügt." error
private def unmeant := challenge "T2078-testator-did-not-intend-to-declare-that-content"
  "Karl wollte eine Erklärung dieses Inhalts überhaupt nicht abgeben. Bei Kenntnis der Sachlage wäre sie unterblieben." declarationError
private def stillSame := challenge "T2078-error-without-different-counterfactual-disposition"
  "Der Inhaltsirrtum ist festgestellt. Karl hätte die Verfügung bei richtiger Kenntnis im geprüften Ausschnitt gleich getroffen." groundSameContentKnowing
private def motiveCase := challenge "T2078-incorrect-prediction-of-nonoccurrence-determines-gift"
  "Karls irrige Erwartung, der Betrieb werde nicht aufgegeben, bestimmte diese Verfügung." motive
private def threatCase := challenge "T2078-unlawful-threat-causes-disposition"
  "Eine konkret festgestellte widerrechtliche Drohung bestimmte Karls Testamentserklärung im geprüften Umfang." actualThreat
private def noUnlawfulness := challenge "T2078-nonunlawful-threat-does-not-suffice"
  "Das Vorliegen der Drohung ist festgestellt. Widerrechtlichkeit ist im geprüften Umfang ausdrücklich ausgeschlossen." threatWrong

private def omittedHeir : Grounds.Omission := {
  protectedHeir := "Alex", legallyPresentAtInheritanceOpening := .yes, compulsoryShareEntitlementAtOpening := .yes,
  passedOverByThisDisposition := .yes, existenceKnownAtExecution := .no, birth := .at 10,
  acquiredCompulsoryShareStatus := .at 10, laterStatusAcquisitionIsQualified := .yes, wouldMakeSameDispositionIfAware := .no }
private def omission (id description : String) (o : Grounds.Omission) (s : Standing.Facts := standing) : Facts :=
  challenge id description (.omission o) s
private def unknownChild := omission "T2079-omission-of-unknown-protected-heir"
  "Karl kannte Alex bei Errichtung nicht. Alex war beim Erbfall pflichtteilsberechtigt und wurde übergangen." omittedHeir
private def laterBirth := omission "T2079-birth-after-execution-is-separate-omission-route"
  "Karl kannte die Existenz des werdenden Kindes. Alex wurde erst nach Errichtung lebend geboren und war beim Erbfall pflichtteilsberechtigt."
  { omittedHeir with birth := .at 42, existenceKnownAtExecution := .yes }
private def laterStatus := omission "T2079-later-qualifying-compulsory-share-status-is-separate-route"
  "Karl kannte Alex bei Errichtung. Erst nach Errichtung erlangte Alex in diesem Fall das qualifizierte Pflichtteilsrecht."
  { omittedHeir with existenceKnownAtExecution := .yes, acquiredCompulsoryShareStatus := .at 47 }
private def anyway := omission "T2079-same-disposition-would-be-made-with-knowledge"
  "Karl hätte die Verfügung auch bei voller Kenntnis im geprüften Umfang unverändert getroffen."
  { omittedHeir with wouldMakeSameDispositionIfAware := .yes }
private def omissionIntentOpen := omission "T2079-counterfactual-testator-intent-remains-open"
  "Die Übergehung steht fest. Ob Karl bei Kenntnis gleich verfügt hätte, bleibt offen."
  { omittedHeir with wouldMakeSameDispositionIfAware := .unknown }
private def otherSeeker := omission "T2080-otherwise-benefited-person-is-not-omitted-protected-heir"
  "Bea würde von der Aufhebung unmittelbar profitieren. Übergangen und pflichtteilsberechtigt ist allein der hier betrachtete Alex."
  omittedHeir (standing "Bea")

private def barOther := challenge "T2080-error-about-one-other-currently-entitled-person"
  "Der Irrtum betrifft ausschließlich die anfechtungsberechtigte Alex. Bea würde durch die Aufhebung ebenfalls unmittelbar begünstigt."
  error (standing "Bea" (.onlyOnePerson "Alex" .yes .yes .no .unknown))
private def hypotheticalBar := challenge "T2080-exclusive-hypothetical-standing-if-the-person-had-lived"
  "Der Irrtum betrifft allein den vorverstorbenen Cem. Bei unterstelltem Leben im tatsächlichen Erbfall wäre Cem anfechtungsberechtigt."
  error (standing "Bea" (.onlyOnePerson "Cem" .yes .no .yes .yes))
private def noSpecialBarFromThreat := challenge "T2080-person-specific-error-restriction-does-not-apply-to-threat"
  "Geprüft wird eine widerrechtliche Drohung. Der für eine andere Irregularität erfasste alleinige Irrtumsbezug steuert diesen Grund nicht."
  actualThreat (standing "Bea" (.onlyOnePerson "Alex" .yes .yes .no .unknown))
private def noImmediate := challenge "T2080-only-indirect-benefit-does-not-confer-standing"
  "Bea hätte lediglich mittelbare Vorteile aus der Aufhebung. Der unmittelbare Vorteil ist ausdrücklich verneint."
  error { standing "Bea" with immediatelyBenefitsFromRemovingThisPart := .no }

private def recipient : Declaration.Recipient := .probateCourt "Nachlassgericht Z" .yes
private def declaration (shape : Declaration.Shape) (to : Declaration.Recipient := recipient) (t : Tick := 90) : Declaration.Facts :=
  ⟨"Erklärung N", "Alex", "Testament R", "Zuwendung K", "Ausschnitt A", "Grund G", shape, .yes, to, .at t, .yes, .yes⟩
private def calendar (learned : Tick := 70) (yearEnd : Tick := 110) (absolute : Tick := 180) : Period.Facts := {
  knowledge := ⟨"Alex", "Grund G", "Testament R", "Zuwendung K", .at learned, .yes⟩,
  nominal := ⟨some (max learned 60), some yearEnd, .yes⟩,
  adjusted := ⟨.no, .no, .no, .yes, {}⟩,
  absolute := ⟨some 60, some absolute, .yes⟩ }
private def process (id description : String) (d : Declaration.Facts)
    (p : Period.Facts := calendar) (ground : Grounds.Kind := error) : Facts := {
  challenge id description ground with declaration := some d, period := some p }

private def reportedNotice : Declaration.BenefitNotice := ⟨"Erklärung N", "Nachlassgericht Z", "Erbin Nora", .yes, .absent, .unknown⟩
private def inspection : Declaration.Inspection := ⟨"Erklärung N", "Nachlassgericht Z", "Jana", .at 100, .yes⟩
private def appointCase : Facts := { process "T2081-appointment-contested-before-both-deadlines-with-no-court-notification"
    "Die Anfechtung der Erbeinsetzung ist rechtzeitig beim Gericht zugegangen. Verfahrensmitteilung fehlt. Jana macht ein rechtliches Interesse an Einsicht glaubhaft."
    (declaration (.directCourtDisposition .appointHeir)) with
  courtNotice := some reportedNotice, inspection := some inspection }
private def excludeCase := process "T2081-disinheritance-is-directed-to-probate-court"
  "Anfechtung des Ausschlusses eines gesetzlichen Erben wurde dem zuständigen Nachlassgericht erklärt."
  (declaration (.directCourtDisposition .excludeIntestateHeir))
private def executorCase := process "T2081-challenge-executor-appointment-to-probate-court"
  "Anfechtung der Ernennung zum Testamentsvollstrecker geht dem zuständigen Nachlassgericht zu."
  (declaration (.directCourtDisposition .appointExecutor))
private def revocationCase := process "T2081-revocation-of-court-disposition-requires-court"
  "Der ausgewählte Angriff bezieht sich auf die Aufhebung der Verfügung über eine Erbeinsetzung."
  (declaration (.revokeCourtDisposition .appointHeir))
private def chargeCase := process "T2081-charge-determines-court-recipient-without-direct-right"
  "Eine Auflage begründet kein Recht eines anderen auf die verlangte Leistung. Die Erklärung geht beim zuständigen Gericht ein."
  (declaration .charge)
private def chargeWrong := process "T2081-charge-delivered-only-to-benefited-party-is-insufficient"
  "Eine Auflage wird allein gegenüber der Person angefochten, der ihre Vollziehung faktisch nutzt."
  (declaration .charge (.directlyBenefited "Nora" .yes))
private def legacyCase := process "T2081-section-143-alternative-for-qualified-right-granting-legacy"
  "Das rechtlich als unmittelbar rechtsbegründend eingeordnete Vermächtnis wird gegenüber der Begünstigten und in diesem Ausschnitt erforderlichen Gegnerin angefochten."
  (declaration .createsRightForAnother (.directlyBenefited "Nora" .yes))
private def noInterest : Facts := { appointCase with
  matter := matter "T2081-inspection-requires-credible-legal-interest"
    "Jana verlangt Einsicht, hat rechtliches Interesse im geprüften Fall aber ausdrücklich nicht glaubhaft gemacht."
  inspection := some { inspection with credibleLegalInterest := .no } }
private def actuallyInformed : Facts := { appointCase with
  matter := matter "T2081-matching-dated-court-notice-recorded"
    "Die gerichtliche Mitteilung der erhaltenen Erklärung an die unmittelbar Begünstigte wurde später tatsächlich abgegeben und ist nachgewiesen."
  courtNotice := some { reportedNotice with notified := .at 95, actualNoticeConcernsThisDeclaration := .yes } }

private def expiresAt := process "T2082-receipt-at-first-marker-after-year-is-late"
  "Empfang bei t=110 liegt am ersten Zeitpunkt nach dem rechtlich geprüften Ablauf der Jahresfrist."
  (declaration (.directCourtDisposition .appointHeir) recipient 110)
private def beforeExpiration := process "T2082-receipt-before-relative-cutoff-timely"
  "Empfang bei t=109 liegt vor der ersten rechtlich festgestellten Zeitmarke nach Jahresfrist und vor der absoluten Grenze."
  (declaration (.directCourtDisposition .appointHeir) recipient 109)
private def extended := process "T2082-force-majeure-adjustment-preserves-otherwise-late-declaration"
  "Höhere Gewalt wurde nach § 206 im maßgeblichen Abschnitt vorgeprüft. Der Lauf ist rechtlich vollständig bis t=120 bestimmt. Empfang erfolgte bei t=115."
  (declaration (.directCourtDisposition .appointHeir) recipient 115)
  { calendar with adjusted := ⟨.yes, .no, .no, .yes, ⟨some 70, some 120, .yes⟩⟩ }
private def previousKnowledge := process "T2082-knowledge-before-death-uses-actual-inheritance-opening"
  "Die zureichende Kenntnis des Drohungsgrundes lag schon vor dem Erbfall vor. Im ausgewiesenen Modell beginnt die Jahresfrist frühestens beim Tod."
  (declaration (.directCourtDisposition .appointHeir)) (calendar 56) actualThreat
private def adjustedOpen := process "T2082-unknown-analogous-capacity-minimum-keeps-endpoint-open"
  "Der Ausgangstermin ist bekannt. Ob ein einschlägiger §-210-Fall die Jahresfrist verändert, ist noch ungeklärt."
  (declaration (.directCourtDisposition .appointHeir)) { calendar with adjusted := { calendar.adjusted with capacityMinimum := .unknown } }
private def otherKnowledge := process "T2082-knowledge-of-different-ground-cannot-start-period"
  "Eine Kenntnisprüfung betrifft einen anderen Grund. Eine Kalenderakte zu diesem Datum kann die fragliche Jahresfrist nicht tragen."
  (declaration (.directCourtDisposition .appointHeir)) { calendar with knowledge := { calendar.knowledge with ground := "Fremder Grund" } }
private def absoluteControl := process "T2082-recent-knowledge-does-not-defeat-absolute-exclusion"
  "Die Kenntnis erfolgte erst bei t=177. Bei Empfang t=181 ist die seit Erbfall laufende absolute Ausschlussfrist bereits abgelaufen."
  (declaration (.directCourtDisposition .appointHeir) recipient 181) (calendar 177 215)

private def barredDefense : Facts := { absoluteControl with
  matter := matter "T2083-absolute-exclusion-of-avoidance-leaves-performance-defense"
    "Die als Verpflichtete unmittelbar betroffene Person hat eine materiell anfechtbare testamentarische Zahlungslast. Die empfangene Anfechtung ist absolut verfristet."
  refusal := some ⟨"Alex", "Testament R", "Zuwendung K", "Ausschnitt A", "Leistung X", .yes, .yes, none, .yes⟩ }
private def defenseWithoutDeclaration : Facts := { barredDefense with
  matter := matter "T2083-defence-without-an-avoidance-declaration"
    "Die materiell anfechtbare Leistung ist genau dem Pflichtigen und betroffenen Ausschnitt zugeordnet. Eine Anfechtungserklärung liegt dem Prüfer nicht vor."
  declaration := none }
private def wrongDebt : Facts := { barredDefense with
  matter := matter "T2083-avoidability-of-other-part-does-not-bar-payment"
    "Die geltend gemachte Leistung bezieht sich auf einen davon verschiedenen Ausschnitt des Testaments."
  refusal := barredDefense.refusal.map (fun r => { r with part := "Anderer Ausschnitt" }) }
private def otherEligibleDefense : Facts := { otherSeeker with
  matter := matter "T2083-burdened-person-and-eligible-omitted-heir-are-distinct"
    "Bea schuldet die bezeichnete Leistung. Der übergangene Pflichtteilsberechtigte Alex ist für denselben Verfügungsausschnitt anfechtungsberechtigt. Bea kann die Leistung verweigern."
  refusal := barredDefense.refusal.map (fun r => { r with person := "Bea", otherStanding := some (standing "Alex") }) }
private def otherEligibleOpen : Facts := { otherEligibleDefense with
  matter := matter "T2083-other-ground-does-not-settle-avoidability-of-present-obligation"
    "Die Beschwer von Bea und der Anfechtungsgrund sind festgestellt. Der vorgelegte Berechtigungsbefund von Alex betrifft einen anderen Grund. Die Angaben zum geprüften Grund sind lückenhaft."
  refusal := otherEligibleDefense.refusal.map (fun r => { r with
    otherStanding := some { standing "Alex" with ground := "Anderer Grund" }, standingInquiryComplete := .no }) }
private def noEligiblePerson : Facts := { otherEligibleDefense with
  matter := matter "T2083-complete-record-with-no-entitled-person-lacks-avoidability"
    "Die vollständige Akte belegt einen materiellen Anfechtungsgrund. Auch dem übergangenen Pflichtteilsberechtigten Alex käme die Aufhebung dieses genau begrenzten Ausschnitts ausdrücklich nicht unmittelbar zugute."
  refusal := otherEligibleDefense.refusal.map (fun r => { r with
    otherStanding := some { standing "Alex" with immediatelyBenefitsFromRemovingThisPart := .no } }) }

def cases : List PackageCase :=
  ([content, unmeant, stillSame, motiveCase, threatCase, noUnlawfulness,
    unknownChild, laterBirth, laterStatus, anyway, omissionIntentOpen, otherSeeker, barOther, hypotheticalBar,
    noSpecialBarFromThreat, noImmediate, appointCase, excludeCase, executorCase, revocationCase, chargeCase, chargeWrong,
    legacyCase, noInterest, actuallyInformed, expiresAt, beforeExpiration, extended, previousKnowledge, adjustedOpen,
    otherKnowledge, absoluteControl, barredDefense, defenseWithoutDeclaration, wrongDebt, otherEligibleDefense,
    otherEligibleOpen, noEligiblePerson] : List Facts).map (fun f =>
      f.matter.gift.will.review.toCase f.findings [
        "Materieller Grund, Anfechtungsberechtigung, rechtlich erheblicher Erklärungsempfang und Fristwahrung sind getrennt.",
        "Die datierten Fristgrenzen ergeben sich aus fallbezogenen Kalender- und Schutzbefunden. Abgeleitet wird die ausgewählte Anfechtung oder Einrede im benannten Ausschnitt.",
        "Beim Leistungsverweigerungsrecht können der Beschwerte und die anfechtungsberechtigte Person verschieden sein."])

end Examples

private def supports (bs : List (Branch String)) (id : String) : Bool := bs.any fun b => b.id == id && b.guard.established
private def refutes (bs : List (Branch String)) (id : String) : Bool := bs.any fun b => b.id == id && b.guard.established false
private def unsettled (bs : List (Branch String)) (id : String) : Bool :=
  bs.any fun b => b.id == id && !b.guard.established && !b.guard.established false

open Examples in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem materialGroundsAndCounterfactualIntentChecked :
    supports content.findings "2078-content-error" = true ∧
    supports unmeant.findings "2078-unmeant-declaration" = true ∧
    refutes stillSame.findings "2078-content-error" = true ∧
    supports motiveCase.findings "2078-determinative-motive-error" = true ∧
    supports threatCase.findings "2078-determinative-unlawful-threat" = true ∧
    refutes noUnlawfulness.findings "2078-determinative-unlawful-threat" = true ∧
    supports content.findings "2078-section-122-reliance-liability-excluded" = true ∧
    supports unknownChild.findings "2079-omission-of-protected-heir" = true ∧
    supports laterBirth.findings "2079-omission-of-protected-heir" = true ∧
    supports laterStatus.findings "2079-omission-of-protected-heir" = true ∧
    supports anyway.findings "2079-counterfactual-same-disposition-prevents-avoidance" = true ∧
    refutes anyway.findings "2079-omission-of-protected-heir" = true ∧
    unsettled omissionIntentOpen.findings "2079-omission-of-protected-heir" = true := by decide

open Examples in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2600000 in
theorem standingDependsOnImmediateBenefitAndTheParticularGround :
    supports content.findings "2080-person-is-entitled-to-contest" = true ∧
    supports unknownChild.findings "2080-person-is-entitled-to-contest" = true ∧
    refutes otherSeeker.findings "2080-person-is-entitled-to-contest" = true ∧
    refutes noImmediate.findings "2080-person-is-entitled-to-contest" = true ∧
    supports barOther.findings "2080-other-person-excluded-by-exclusive-error-reference" = true ∧
    refutes barOther.findings "2080-person-is-entitled-to-contest" = true ∧
    supports hypotheticalBar.findings "2080-other-person-excluded-by-exclusive-error-reference" = true ∧
    refutes hypotheticalBar.findings "2080-person-is-entitled-to-contest" = true ∧
    supports noSpecialBarFromThreat.findings "2080-person-is-entitled-to-contest" = true := by decide

open Examples in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem courtDeclarationAndCourtDutiesAreIndependent :
    supports appointCase.findings "2081-selected-declaration-received-by-competent-probate-court" = true ∧
    supports excludeCase.findings "2081-selected-declaration-received-by-competent-probate-court" = true ∧
    supports executorCase.findings "2081-selected-declaration-received-by-competent-probate-court" = true ∧
    supports revocationCase.findings "2081-selected-declaration-received-by-competent-probate-court" = true ∧
    supports chargeCase.findings "2081-no-direct-right-disposition-declared-to-probate-court" = true ∧
    refutes chargeWrong.findings "2081-no-direct-right-disposition-declared-to-probate-court" = true ∧
    supports legacyCase.findings "143-direct-beneficiary-appropriate-opponent-for-given-avoidance" = true ∧
    supports appointCase.findings "2081-probate-court-should-notify-directly-benefited-person" = true ∧
    refutes appointCase.findings "2081-beneficiary-notification-actually-given" = true ∧
    supports appointCase.findings "2081-court-must-permit-inspection-for-proved-legal-interest" = true ∧
    refutes noInterest.findings "2081-court-must-permit-inspection-for-proved-legal-interest" = true ∧
    supports actuallyInformed.findings "2081-beneficiary-notification-actually-given" = true ∧
    appointCase.completedChallenge.established = true := by decide

open Examples in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3800000 in
theorem annualAndAbsoluteBoundariesRunIndependently :
    beforeExpiration.completedChallenge.established = true ∧ expiresAt.completedChallenge.established false = true ∧
    extended.completedChallenge.established = true ∧
    (calendar 56).start previousKnowledge.matter previousKnowledge.standing = some 60 ∧
    unsettled adjustedOpen.findings "2078-2082-challenge-effectively-declared-in-checked-scope" = true ∧
    unsettled otherKnowledge.findings "2078-2082-challenge-effectively-declared-in-checked-scope" = true ∧
    supports absoluteControl.findings "2082-absolute-thirty-year-exclusion-by-assessment" = true ∧
    absoluteControl.completedChallenge.established false = true := by decide

open Examples in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2600000 in
theorem refusalIndependentOfExpiredPeriodAndActualDeclaration :
    barredDefense.completedChallenge.established false = true ∧
    supports barredDefense.findings "2083-burdened-person-may-refuse-performance-on-avoidability" = true ∧
    unsettled defenseWithoutDeclaration.findings "2078-2082-challenge-effectively-declared-in-checked-scope" = true ∧
    supports defenseWithoutDeclaration.findings "2083-burdened-person-may-refuse-performance-on-avoidability" = true ∧
    refutes wrongDebt.findings "2083-burdened-person-may-refuse-performance-on-avoidability" = true := by decide

open Examples in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2600000 in
theorem refusalBindsAvoidabilityToDispositionRatherThanDebtor :
    refutes otherEligibleDefense.findings "2080-person-is-entitled-to-contest" = true ∧
    refutes otherEligibleDefense.findings "2078-2082-challenge-effectively-declared-in-checked-scope" = true ∧
    supports otherEligibleDefense.findings "2083-burdened-person-may-refuse-performance-on-avoidability" = true ∧
    unsettled otherEligibleOpen.findings "2083-burdened-person-may-refuse-performance-on-avoidability" = true ∧
    refutes noEligiblePerson.findings "2083-burdened-person-may-refuse-performance-on-avoidability" = true := by decide

def package : Package :=
  ⟨"testamentary-avoidance", "BGB §§ 2078–2083 – Anfechtung letztwilliger Verfügungen und Leistungsverweigerung", Examples.cases⟩

end GermanLegalLean.BGB.TestamentaryAvoidance
