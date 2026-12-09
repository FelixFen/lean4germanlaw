import GermanLegalLean.Statutes.BGB.EstateAdministrationConclusion

namespace GermanLegalLean.BGB.EstateInventory

open InheritanceAcceptance (Observed)
open EstateInterimAdministration (Estate ProbateCourt AcceptanceState)
open EstateLiabilities (Party Claim)
open EstateAdministration (Procedure)
open EstateAdministrationConclusion.Termination (InsolvencyEnd EndKind)

private def voluntaryId := "bgb.1993.1.heir-may-file-inventory"
private def orderId := "bgb.1994.1.1.court-sets-deadline-on-request"
private def lapseId := "bgb.1994.1.2.unrestricted-liability-on-expiry"
private def credibilityId := "bgb.1994.2.1.applicant-makes-claim-credible"
private def noClaimId := "bgb.1994.2.2.nonexistent-claim-does-not-invalidate"
private def durationId := "bgb.1995.1.1.one-to-three-months"
private def serviceId := "bgb.1995.1.2.deadline-starts-on-service"
private def acceptanceId := "bgb.1995.2.1.acceptance-before-deadline-start"
private def extensionId := "bgb.1995.3.1.discretionary-extension"
private def restorationId := "bgb.1996.1.1.new-deadline-for-unavoidable-obstacle"
private def restorationWindowId := "bgb.1996.2.1.two-weeks-and-one-year"
private def hearingId := "bgb.1996.3.1.hear-original-creditor-if-feasible"
private def protectionId := "bgb.1997.1.section-210-by-analogy"
private def successorId := "bgb.1998.1.successor-renunciation-deadline-floor"
private def familyNoticeId := "bgb.1999.1.notify-family-court"
private def careNoticeId := "bgb.1999.2.notify-care-court-instead"
private def lapseOnSeparationId := "bgb.2000.1.earlier-deadline-loses-effect"
private def noNewDuringSeparationId := "bgb.2000.2.no-setting-during-separation"
private def afterInsolvencyId := "bgb.2000.3.inventory-unneeded-after-insolvency"
private def completenessId := "bgb.2001.1.1.complete-estate-at-death"
private def valuationId := "bgb.2001.2.1.description-and-valuation"
private def assistanceId := "bgb.2002.1.competent-person-involved"
private def officialApplicationId := "bgb.2003.1.1.notary-commissioned-on-application"
private def officialPreservationId := "bgb.2003.1.2.application-preserves-deadline"
private def provideInformationId := "bgb.2003.2.1.heir-must-give-information"
private def notarialFilingId := "bgb.2003.3.1.notary-files-inventory"
private def adoptionId := "bgb.2004.1.adopt-existing-inventory"
private def intentId := "bgb.2005.1.1.intentional-material-omission-or-false-debt"
private def withheldInfoId := "bgb.2005.1.2.refusal-or-intentional-substantial-delay"
private def supplementOrderId := "bgb.2005.2.1.incomplete-inventory-new-deadline"
private def oathDutyId := "bgb.2006.1.1.sworn-statement-on-demand"
private def oathSupplementId := "bgb.2006.2.1.complete-inventory-before-oath"
private def oathRefusalId := "bgb.2006.3.1.refusal-liability-toward-requesting-creditor"
private def oathAbsenceId := "bgb.2006.3.2.two-missed-appointments"
private def repeatOathId := "bgb.2006.4.1.repeat-with-reason-to-believe-new-assets-known"
private def separateSharesId := "bgb.2007.1.each-share-assessed-separately"
private def likeBurdenedId := "bgb.2007.2.accretion-only-if-differently-burdened"
private def fiscalInterfaceId := "bgb.2011.1.external-statutory-fiscus-deadline-bar"
private def curatorInterfaceId := "bgb.2012.1.1.external-curator-deadline-bar"
private def administratorInterfaceId := "bgb.2012.2.1.external-administrator-deadline-bar"

private def branch (id subject outcome : String) (sources : List String) (guard : Guard)
    (time : Option Tick := none) : Branch String := ⟨id, sources, subject, outcome, guard, time⟩

private def packageCase (c : Estate) (findings : List (Branch String))
    (issues : List String := []) : PackageCase :=
  let premises := (findings.flatMap (·.guard.premises)).eraseDups
  let issues := issues ++ if premises.any (·.evidence == .disputed) then
    ["Mindestens eine Fallprämisse ist widersprüchlich belegt."] else []
  ⟨c.id, c.description, findings, some c.asOf, premises, issues⟩

private def before (description : String) (first second : Option Tick) (refs : List String) : Guard :=
  match first, second with
  | some a, some b => if a == b then .fact (description ++ ": Reihenfolge bei gleicher Zeitmarke offen") .unknown refs
    else .check s!"{description}: t={a} liegt vor t={b}" (a < b)
  | _, _ => .fact (description ++ ": maßgebliche Zeitpunkte belegt") .unknown refs

private def unresolved (label : String) (evidence : Evidence) (refs : List String) : Guard :=
  .fact label (if evidence == .disputed then .disputed else .unknown) refs

inductive Addressee where
  | heir | fiscalStatutoryHeir | estateCurator | estateAdministrator | undetermined
  deriving BEq, Repr

structure Matter where
  context : Estate
  heir : Party
  court : ProbateCourt
  share : String
  addressee : Addressee := .undetermined
  otherOrderRequirements : Evidence := .unknown
  deriving Repr

def Matter.scope (m : Matter) (t : Tick) (refs : List String) : Guard := .all [m.context.contextAt t,
  m.heir.qualified m.context refs, m.court.qualified refs,
  .check "Erbteil und Nachlass sind für diesen Verfahrensvorgang bezeichnet" (!m.share.isEmpty)]

def Matter.addressable (m : Matter) : Guard := .all [
  (match m.addressee with
   | .heir => .top
   | .undetermined => .fact "Rolle der Person für die Festsetzung einer Inventarfrist bestimmt" .unknown [orderId]
   | .fiscalStatutoryHeir => .fact "Dem Fiskus als gesetzlichem Erben darf die Frist bestimmt werden"
       .no [fiscalInterfaceId]
   | .estateCurator => .fact "Einem in Sicherungs- oder Gläubigerpflegschaft bestellten Nachlasspfleger darf die Frist bestimmt werden"
       .no [curatorInterfaceId]
   | .estateAdministrator => .fact "Dem Nachlassverwalter darf die Frist bestimmt werden"
       .no [administratorInterfaceId]),
  .fact "Weitere Anforderungen an die Adressierung sind rechtlich geprüft, einschließlich einschlägiger Sonderfälle"
    m.otherOrderRequirements [orderId, "bgb.2008.1.1.external-community-property-scope"]]

structure Filing where
  id : String
  estate : String
  share : String
  court : String
  party : String
  object : String
  received : Observed := {}
  authorityAndForm : Evidence := .unknown
  deriving Repr

def Filing.valid (f : Filing) (m : Matter) (t : Tick) (party object : String)
    (label : String) (refs : List String) : Guard := .all [m.scope t refs,
  .check "Vorgang betrifft genau diesen Nachlass, Erbteil, bezeichneten Antragsteller und das zuständige Gericht"
    (!f.id.isEmpty && f.estate == m.context.estate && f.share == m.share && f.court == m.court.id &&
      !party.isEmpty && f.party == party && f.object == object),
  m.context.observe f.received label t refs,
  .fact "Verfahrenswirksamkeit, Form und Vertretungsbefugnis sind rechtlich geprüft" f.authorityAndForm refs]

structure Clock where
  start : Option Tick := none
  firstAfter : Option Tick := none
  certified : Evidence := .unknown
  deriving Repr

def Clock.boundary (clock : Clock) (fromTime : Tick) : Option Tick := do
  let last ← clock.firstAfter
  if clock.certified == .yes && clock.start == some fromTime && fromTime < last then some last else none

def Clock.explained (clock : Clock) (fromTime : Tick) (subject : String) (refs : List String) : Guard :=
  match clock.boundary fromTime with
  | some t => .fact s!"{subject}: erste Zeitmarke nach rechtlichem Ablauf t={t}, gebunden an den Anlass t={fromTime}"
      .yes refs
  | none => unresolved (subject ++ ": passender rechtlich bestimmter Kalenderbeleg offen") clock.certified refs

/-- Rechtsbefund zur entsprechenden Anwendung von § 210 einschließlich
    Vertretung, Prozessfähigkeit, Wegfall des Grundes und einschlägiger Mindestdauer. -/
inductive CapacityProtection where
  | noEffect (verified : Evidence)
  | applies (minimumBoundary : Option Tick) (verified : Evidence)
  | undetermined
  deriving Repr

def CapacityProtection.floor (p : CapacityProtection) (ordinary : Tick) : Option Tick := match p with
  | .noEffect .yes => some ordinary
  | .applies (some boundary) .yes => some (max ordinary boundary)
  | _ => none

theorem CapacityProtection.floor_never_earlier (p : CapacityProtection) (ordinary actual : Tick)
    (known : p.floor ordinary = some actual) : ordinary ≤ actual := by
  cases p with
  | noEffect status =>
    cases status <;> simp [floor] at known
    exact known ▸ Nat.le_refl ordinary
  | applies limit status =>
    cases limit <;> cases status <;> simp [floor] at known
    exact known ▸ Nat.le_max_left ordinary _
  | undetermined => simp [floor] at known

structure SecondaryEstate where
  deathOfHeir : Observed := {}
  succession : InheritanceAcceptance.Facts
  basisId : String
  succeedingHeirChecked : Evidence := .unknown
  deriving Repr

def SecondaryEstate.boundary (s : SecondaryEstate) (m : Matter) : Option Tick := do
  let c := m.context
  let other := s.succession.context
  let ground ← s.succession.grounds.find? (·.id == s.basisId)
  let matching := other.decedent == m.heir.heir && other.estate != c.estate && other.asOf == c.asOf &&
    s.deathOfHeir.time == some other.fallAt && c.fallAt < other.fallAt
  if matching && s.succeedingHeirChecked == .yes &&
      (c.observe s.deathOfHeir "Tod des zunächst berufenen Erben" c.asOf [successorId]).established &&
      (s.succession.called ground s.succession.replay c.asOf).established then ground.finalBoundary other
  else none

inductive SuccessionProtection where
  | noDeathThrough (time : Tick) (verified : Evidence)
  | successor (caseData : SecondaryEstate)
  | undetermined
  deriving Repr

def SuccessionProtection.floor (p : SuccessionProtection) (m : Matter) (ordinary : Tick) : Option Tick := match p with
  | .noDeathThrough t .yes => if ordinary ≤ t then some ordinary else none
  | .successor next => do
    let death ← next.deathOfHeir.time
    if death < ordinary then
      let successorEnd ← next.boundary m
      some (max ordinary successorEnd)
    else if next.deathOfHeir.occurred == .yes && m.context.fallAt < death && death ≤ m.context.asOf &&
        next.succession.context.decedent == m.heir.heir && next.succession.context.fallAt == death then some ordinary
    else none
  | _ => none

structure Protection where
  capacity : CapacityProtection := .undetermined
  succession : SuccessionProtection := .undetermined
  deriving Repr

def Protection.endFor (p : Protection) (m : Matter) (nominal : Tick) : Option Tick :=
  (p.capacity.floor nominal).bind (p.succession.floor m)

structure SeparationEvent where
  procedure : Procedure
  endEvent : Option InsolvencyEnd := none
  administrationLifted : Observed := {}
  deriving Repr

inductive Separation where
  | noneThrough (time : Tick) (verified : Evidence)
  | occurred (event : SeparationEvent)
  | unknown
  deriving Repr

def Separation.activeAt (s : Separation) (m : Matter) (t : Tick) : Guard :=
  let c := m.context
  let refs := [lapseOnSeparationId, noNewDuringSeparationId, afterInsolvencyId]
  match s with
  | .noneThrough observed .yes => if t ≤ observed then .fact "Keine Nachlassverwaltung oder -insolvenz bis zur Bezugszeit belegt"
        .no refs else .fact "Verfahrensstand zur Bezugszeit ist offen" .unknown refs
  | .noneThrough _ e => unresolved "Verfahrensstand zur Bezugszeit ist offen" e refs
  | .unknown => .fact "Verfahrensstand zur Bezugszeit ist offen" .unknown refs
  | .occurred e =>
    let proc := e.procedure
    let ended := if proc.event.kind == .administration then
        c.observe e.administrationLifted "Verwaltung ist aufgehoben" t refs
      else match e.endEvent with
      | some finished => .all [finished.qualified c proc,
        c.observe finished.ended "Nachlassinsolvenz ist beendet" t refs]
      | none => .fact "Abschluss des Verfahrens zur Bezugszeit geklärt" .unknown refs
    let active := proc.inForceAt c t
    if active.established && ended.established then
      .fact "Verfahrensfortdauer und wirksame Beendigung sind zur gleichen Bezugszeit widersprüchlich belegt" .disputed refs
    else .any [active, .all [proc.startedBy c t, .deny ended]]

def Separation.invalidates (s : Separation) (m : Matter) (setOn : Option Tick) (t : Tick) : Guard :=
  let refs := [lapseOnSeparationId]
  match s, setOn with
  | .noneThrough observed .yes, some _ => if t ≤ observed then .fact "Kein die Frist aufhebendes Verfahren bis zur Bezugszeit"
      .no refs else .fact "Etwaige spätere Anordnung oder Eröffnung ist ungeklärt" .unknown refs
  | .occurred e, some ordered => .all [e.procedure.startedBy m.context t,
    before "Fristbestimmung ging die Anordnung oder Eröffnung voraus" (some ordered) e.procedure.event.decreed.time refs]
  | .noneThrough _ e, _ => unresolved "Aufhebende Anordnung oder Eröffnung ist ungeklärt" e refs
  | _, _ => .fact "Reihenfolge und Fortbestand der Fristbestimmung geklärt" .unknown refs

def Separation.completedInsolvency (s : Separation) (m : Matter) : Guard := match s with
  | .occurred e => match e.endEvent with
    | some finished => .all [finished.qualified m.context e.procedure,
      if finished.kind == .undetermined then .fact "Rechtlich einschlägiger Beendigungsgrund geklärt" .unknown [afterInsolvencyId]
      else .check "Beendigung durch Verteilung der Masse oder Insolvenzplan"
        (finished.kind == .massDistribution || finished.kind == .insolvencyPlan)]
    | none => .fact "Wirksame Beendigung durch Verteilung oder Insolvenzplan festgestellt" .unknown [afterInsolvencyId]
  | .noneThrough t .yes => if m.context.asOf ≤ t then .bottom
    else .fact "Wirksame Beendigung durch Verteilung oder Insolvenzplan festgestellt" .unknown [afterInsolvencyId]
  | _ => .fact "Wirksame Beendigung durch Verteilung oder Insolvenzplan festgestellt" .unknown [afterInsolvencyId]

namespace Timeline

inductive Duration where
  | underOneMonth | oneToThreeMonths | overThreeMonths | undetermined
  deriving BEq, Repr

structure CreditorRequest where
  filed : Filing
  creditor : String
  allegedClaim : String
  credible : Evidence := .unknown
  materiallyExists : Evidence := .unknown
  deriving Repr

def CreditorRequest.proper (r : CreditorRequest) (m : Matter) : Guard := .all [
  r.filed.valid m m.context.asOf r.creditor r.allegedClaim "Antrag auf Inventarfrist ging beim Nachlassgericht ein" [orderId],
  .check "Glaubhaft zu machende Forderung ist bezeichnet" (!r.allegedClaim.isEmpty),
  .fact "Der Antragsteller hat die gegen den Nachlass gerichtete Forderung glaubhaft gemacht"
    r.credible [credibilityId]]

structure Decision where
  id : String
  request : String
  estate : String
  share : String
  debtor : String
  court : String
  setAt : Observed := {}
  served : Observed := {}
  serviceValid : Evidence := .unknown
  otherValidity : Evidence := .unknown
  duration : Duration := .undetermined
  clock : Clock := {}
  protection : Protection := {}
  deriving Repr

def Decision.valid (d : Decision) (m : Matter) (application : CreditorRequest) : Guard := .all [
  application.proper m, m.addressable,
  .check "Beschluss ist dem Antrag, Erben, Erbteil und zuständigen Nachlassgericht zugeordnet"
    (!d.id.isEmpty && d.request == application.filed.id && d.estate == m.context.estate && d.share == m.share &&
      d.debtor == m.heir.heir && d.court == m.court.id),
  m.context.observe d.setAt "Nachlassgericht hat die Inventarfrist bestimmt" m.context.asOf [orderId],
  before "Antrag vor der gerichtlichen Fristbestimmung" application.filed.received.time d.setAt.time [orderId],
  .fact "Die Fristbestimmung ist unabhängig vom wirklichen Bestand der Antragstellerforderung im Übrigen wirksam"
    d.otherValidity [orderId, noClaimId]]

structure Extension where
  applied : Filing
  orderFor : String
  court : String
  granted : Observed := {}
  newFirstAfter : Option Tick := none
  grantedAndBoundCertified : Evidence := .unknown
  deriving Repr

structure Facts where
  matter : Matter
  request : CreditorRequest
  decision : Decision
  acceptance : AcceptanceState
  separation : Separation := .unknown
  extension : Option Extension := none
  extensionHistoryClosed : Evidence := .unknown
  deriving Repr

def Facts.validOrder (f : Facts) : Guard := .all [f.decision.valid f.matter f.request,
  match f.decision.setAt.time with
  | some t => .deny (f.separation.activeAt f.matter t)
  | none => .fact "Verwaltungs- und Insolvenzstatus bei Fristfestsetzung geklärt" .unknown [noNewDuringSeparationId]]

def Facts.serviceGuard (f : Facts) : Guard := .all [f.validOrder,
  f.matter.context.observe f.decision.served "Beschluss wurde dem richtigen Fristadressaten förmlich zugestellt"
    f.matter.context.asOf [serviceId],
  before "Fristbestimmung ging ihrer Zustellung voraus" f.decision.setAt.time f.decision.served.time [serviceId],
  .fact "Zustellung ist rechtlich wirksam" f.decision.serviceValid [serviceId]]

def Facts.start (f : Facts) : Option Tick := do
  if f.serviceGuard.established then
    let delivery ← f.decision.served.time
    let ordered ← f.decision.setAt.time
    match f.acceptance with
    | .first t .yes => if f.matter.context.fallAt ≤ t && t ≤ f.matter.context.asOf then
        some (if ordered < t then max delivery t else delivery) else none
    | _ => none
  else none

def Facts.startGuard (f : Facts) : Guard := .all [f.serviceGuard,
  match f.start with
  | some t => .fact s!"Fristbeginn nach Zustellung und einschlägiger Annahme bei t={t} belegt"
      .yes [serviceId, acceptanceId]
  | none => .fact "Fristbeginn nach Zustellung und gegebenenfalls späterer Annahme belegt"
      .unknown [serviceId, acceptanceId]]

def Facts.nominalEnd (f : Facts) : Option Tick := f.start.bind f.decision.clock.boundary

def Facts.firstEnd (f : Facts) : Option Tick :=
  f.nominalEnd.bind (f.decision.protection.endFor f.matter)

def Facts.extensionApplication (f : Facts) (e : Extension) : Guard := .all [f.validOrder,
  e.applied.valid f.matter f.matter.context.asOf f.matter.heir.heir f.decision.id
    "Der Erbe hat die Verlängerung der konkreten Inventarfrist beantragt" [extensionId],
  match f.firstEnd, e.applied.received.time with
  | some last, some applied => .check "Der Antrag ging vor Ablauf der laufenden Inventarfrist ein" (applied < last)
  | _, _ => .fact "Zeitgerechter Antrag für die laufende Inventarfrist ist belegt" .unknown [extensionId]]

def Facts.extensionGranted (f : Facts) (e : Extension) : Guard := .all [f.extensionApplication e,
  .check "Wirksame Verlängerung bezieht sich auf dieselbe Frist und dasselbe Nachlassgericht"
    (e.orderFor == f.decision.id && e.court == f.matter.court.id),
  f.matter.context.observe e.granted "Nachlassgericht hat die Inventarfrist im Ermessensweg verlängert"
    f.matter.context.asOf [extensionId],
  before "Verlängerungsantrag vor der gerichtlichen Entscheidung" e.applied.received.time e.granted.time [extensionId],
  (match e.granted.time with
   | some t => .all [.deny (f.separation.activeAt f.matter t),
       .deny (f.separation.invalidates f.matter f.decision.setAt.time t)]
   | none => .fact "Inventarfrist bei der Verlängerungsentscheidung noch wirksam" .unknown [extensionId, lapseOnSeparationId]),
  .fact "Wirksame Ermessensentscheidung und neue Kalendergrenze rechtlich festgestellt"
    e.grantedAndBoundCertified [extensionId],
  match f.firstEnd, e.newFirstAfter with
  | some old, some fresh => .check "Verlängerte Frist endet später als die bisherige" (old < fresh)
  | _, _ => .fact "Vergleichbare rechtliche Endgrenzen bei Fristverlängerung belegt" .unknown [extensionId]]

def Facts.finalEnd (f : Facts) : Option Tick := do
  let first ← f.firstEnd
  match f.extension with
  | some e =>
    if (f.extensionGranted e).established then e.newFirstAfter.bind (f.decision.protection.endFor f.matter)
    else if f.extensionHistoryClosed == .yes && e.granted.occurred == .no then some first
    else none
  | none => if f.extensionHistoryClosed == .yes then some first else none

def Facts.expiryGuard (f : Facts) : Guard := .all [f.validOrder,
  match f.finalEnd with
  | some cut => .all [
      .check s!"Erste Zeitmarke nach rechtlichem Ablauf der Inventarfrist t={cut} ist erreicht" (cut ≤ f.matter.context.asOf),
      .deny (f.separation.invalidates f.matter f.decision.setAt.time cut)]
  | none => .fact "Rechtlich maßgeblicher Fristablauf unter Einschluss von Schutz, Verlängerung und Verfahrensstatus"
      .unknown [extensionId, protectionId, successorId, lapseOnSeparationId]]

def Facts.findings (f : Facts) : List (Branch String) :=
  let m := f.matter
  let c := m.context
  let d := f.decision
  let addressed := Guard.all [f.request.proper m, m.addressable]
  let early := match d.setAt.time with
    | some t => f.acceptance.pending c t
    | none => .fact "Festsetzung vor Annahme zeitlich möglich" .unknown [acceptanceId]
  [branch "creditor-makes-claim-credible" f.request.allegedClaim
    "Der Antragsteller muss seine gegen den Nachlass gerichtete Forderung glaubhaft machen."
    [credibilityId] (f.request.filed.valid m c.asOf f.request.creditor f.request.allegedClaim
      "Der Antrag des Gläubigers ist eingegangen" [credibilityId]) f.request.filed.received.time,
   branch "probate-court-must-set-inventory-deadline" m.share
    "Auf den formell zulässigen Antrag muss das Nachlassgericht dem Erben eine Inventarfrist bestimmen."
    [orderId, credibilityId] (.all [addressed, .deny (f.separation.activeAt m c.asOf)]),
   branch "inventory-deadline-order-effective" d.id
    "Der Beschluss zur Inventarfrist ist als wirksam belegt. Der wirkliche Bestand der glaubhaft gemachten Forderung ist für diese Wirksamkeit unerheblich."
    [orderId, noClaimId] f.validOrder d.setAt.time,
   branch "unfounded-claim-does-not-invalidate-inventory-order" d.id
    "Der fehlende Bestand der glaubhaft gemachten Forderung berührt die Wirksamkeit der Fristbestimmung nicht."
    [noClaimId] (.all [f.validOrder, .deny (.fact "Die geltend gemachte Forderung besteht materiell"
        f.request.materiallyExists [noClaimId])]) d.setAt.time,
   branch "deadline-within-ordinary-duration" d.id
    "Die bestimmte Dauer liegt im gesetzlichen Sollrahmen von einem bis zu drei Monaten."
    [durationId] (.all [f.validOrder,
      if d.duration == .undetermined then .fact "Gerichtlich bestimmte Dauer ist im Sollrahmen eingeordnet" .unknown [durationId]
      else .check "Dauer liegt zwischen einem und drei Monaten einschließlich" (d.duration == .oneToThreeMonths)]),
   branch "service-and-inventory-deadline-start" d.id
    "Bei rechtlich wirksamer Zustellung beginnt die Inventarfrist unter Berücksichtigung der Annahme."
    [serviceId, acceptanceId] f.startGuard f.start,
   branch "start-must-await-acceptance" d.id
    "Bei Fristbestimmung vor Annahme beginnt die Inventarfrist frühestens mit der Annahme."
    [acceptanceId] (.all [f.validOrder, early]) f.start,
   branch "inventory-deadline-expired" d.id "Die maßgebliche Inventarfrist ist wirksam abgelaufen."
    [lapseId] f.expiryGuard f.finalEnd,
   branch "inventory-deadline-order-invalidated" d.id
    "Die zuvor bestimmte Inventarfrist ist mit Nachlassverwaltung oder Nachlassinsolvenz unwirksam geworden."
    [lapseOnSeparationId] (.all [f.validOrder, f.separation.invalidates m d.setAt.time c.asOf])
    (match f.separation with | .occurred e => e.procedure.event.decreed.time | _ => none),
   branch "inventory-deadline-cannot-be-set-during-separation" m.share
    "Während der maßgeblichen Nachlassverwaltung oder Nachlassinsolvenz kann eine Inventarfrist nicht bestimmt werden."
    [noNewDuringSeparationId] (f.separation.activeAt m c.asOf) (some c.asOf),
   branch "inventory-unneeded-after-particular-insolvency-end" m.share
    "Nach Beendigung der Nachlassinsolvenz durch Verteilung oder Insolvenzplan ist zur Abwendung unbeschränkter Haftung kein Inventar nötig."
    [afterInsolvencyId] (f.separation.completedInsolvency m)] ++
  f.extension.elim [] (fun e => [branch "probate-court-may-extend-inventory-deadline" d.id
      "Auf rechtzeitigen Antrag des Erben kann das Nachlassgericht die Inventarfrist nach Ermessen verlängern."
      [extensionId] (f.extensionApplication e),
    branch "inventory-deadline-extension-granted" d.id
      "Die gerichtliche Verlängerung ist als wirksam belegt."
      [extensionId] (f.extensionGranted e) e.granted.time])

end Timeline
namespace Timeline

def protectionFindings (m : Matter) (subject : String) (nominal : Option Tick) (p : Protection) : List (Branch String) :=
  let protectedBoundary := nominal.bind p.capacity.floor
  let adjusted := protectedBoundary.bind (p.succession.floor m)
  let capacity := match p.capacity, nominal, protectedBoundary with
    | .applies _ .yes, some old, some final => .fact s!"Ablaufgrenze unter Berücksichtigung von § 210 bei t={final}, regulär t={old}"
        .yes [protectionId]
    | .noEffect .yes, _, _ => .bottom
    | .applies _ e, _, _ => unresolved "Konkrete Auswirkung des entsprechenden § 210 rechtlich bestimmt" e [protectionId]
    | _, _, _ => .fact "Konkrete Auswirkung des entsprechenden § 210 rechtlich bestimmt" .unknown [protectionId]
  let death := match p.succession, protectedBoundary, adjusted with
    | .successor next, some initial, some final =>
      (match next.deathOfHeir.time with
       | some died => .check s!"Erbe starb vor Ablauf bei t={initial}. Die Ausgangsfrist endet frühestens bei t={final}"
          (died < initial)
       | none => .fact "Tod des Erben vor Fristablauf zeitlich festgestellt" .unknown [successorId])
    | .noDeathThrough _ .yes, some _, some _ => .bottom
    | _, _, _ => .fact "Tod des Erben und Ausschlagungsfrist im Folgeerbfall sind für die Ablaufgrenze geklärt"
        .unknown [successorId]
  [branch "capacity-protection-of-deadline" subject
     "Für die Frist ist der entsprechende Schutz des § 210 BGB zu berücksichtigen."
     [protectionId, "bgb.210.1.1.capacity-minimum", "bgb.210.1.2.shorter-period", "bgb.210.2.1.procedural-capacity"]
     capacity protectedBoundary,
   branch "renunciation-period-of-heirs-estate-sets-floor" subject
     "Nach Tod des Erben vor Ablauf endet die Frist nicht vor Ablauf der Ausschlagungsfrist für seine Erbschaft."
     [successorId] death adjusted]

end Timeline

namespace Restoration

inductive ObstacleKind where
  | preventedFiling | preventedJustifiedExtension | preventedTwoWeekApplication
  deriving BEq, Repr

structure Ruling where
  request : String
  decision : Timeline.Decision
  effectiveForThisApplication : Evidence := .unknown
  deriving Repr

structure Hearing where
  creditor : String
  heard : Observed := {}
  practicable : Evidence := .unknown
  deriving Repr

structure Facts where
  old : Timeline.Facts
  request : Filing
  kind : ObstacleKind
  hinderedForThatReason : Evidence := .unknown
  withoutFault : Evidence := .unknown
  ordinaryExtensionJustified : Evidence := .unknown
  obstacleRemoved : Observed := {}
  twoWeeks : Clock := {}
  protection : Protection := {}
  annualCap : Clock := {}
  hearing : Hearing := ⟨"", {}, .unknown⟩
  ruling : Option Ruling := none
  deriving Repr

def Facts.shortNominal (f : Facts) : Option Tick := f.obstacleRemoved.time.bind f.twoWeeks.boundary

def Facts.shortBoundary (f : Facts) : Option Tick := f.shortNominal.bind (f.protection.endFor f.old.matter)

def Facts.annualBoundary (f : Facts) : Option Tick := f.old.firstEnd.bind f.annualCap.boundary

def Facts.hindrance (f : Facts) : Guard := .all [
  .fact "Das Hindernis betraf gerade rechtzeitige Inventarerrichtung, gerechtfertigten Verlängerungsantrag oder frühere Zwewochenfrist"
    f.hinderedForThatReason [restorationId],
  .fact "Der Erbe war ohne sein Verschulden verhindert" f.withoutFault [restorationId],
  match f.kind with
  | .preventedJustifiedExtension => .fact "Vorliegen der Umstände für die versäumte Fristverlängerung ist positiv geprüft"
      f.ordinaryExtensionJustified [restorationId, extensionId]
  | _ => .top]

def Facts.timely (f : Facts) : Guard := .all [
  f.request.valid f.old.matter f.old.matter.context.asOf f.old.matter.heir.heir f.old.decision.id
    "Der Antrag auf Bestimmung einer neuen Inventarfrist wurde gestellt" [restorationId, restorationWindowId],
  f.old.matter.context.observe f.obstacleRemoved "Hindernis wurde beseitigt" f.old.matter.context.asOf [restorationWindowId],
  before "Wegfall des Hindernisses vor Antragstellung" f.obstacleRemoved.time f.request.received.time [restorationWindowId],
  (match f.shortBoundary, f.request.received.time with
   | some t, some filed => .check s!"Antrag bei t={filed} vor Ablauf der geschützten Zwewochenfrist t={t}" (filed < t)
   | _, _ => .fact "Rechtlich bestimmte Zwewochenfrist nach Hinderniswegfall belegt" .unknown [restorationWindowId]),
  (match f.annualBoundary, f.request.received.time with
   | some t, some filed => .check s!"Antrag bei t={filed} vor der auf die erste Frist bezogenen Jahresgrenze t={t}" (filed < t)
   | _, _ => .fact "Rechtlich bestimmte Jahresgrenze nach Ende der zuerst bestimmten Frist belegt"
       .unknown [restorationWindowId])]

def Facts.requiredAt (f : Facts) (t : Tick) : Guard := .all [f.old.validOrder, f.hindrance, f.timely,
  .deny (f.old.separation.invalidates f.old.matter f.old.decision.setAt.time t),
  .deny (f.old.separation.activeAt f.old.matter t)]

def Facts.required (f : Facts) : Guard := f.requiredAt f.old.matter.context.asOf

def Facts.lawfulRuling (f : Facts) (r : Ruling) : Guard :=
  let m := f.old.matter
  .all [
    (match r.decision.setAt.time with
     | some t => f.requiredAt t
     | none => .fact "Voraussetzungen zum Zeitpunkt der neuen gerichtlichen Bestimmung geklärt" .unknown [restorationId]),
    .check "Neue gerichtliche Frist ist gerade auf diesen Antrag und diesen Erbteil bezogen"
      (r.request == f.request.id && r.decision.estate == m.context.estate && r.decision.share == m.share &&
        r.decision.debtor == m.heir.heir && r.decision.court == m.court.id && r.decision.id != f.old.decision.id &&
        !r.decision.id.isEmpty),
    m.context.observe r.decision.setAt "Nachlassgericht hat tatsächlich eine neue Inventarfrist bestimmt"
      m.context.asOf [restorationId],
    before "Antrag vor der neuen Bestimmung" f.request.received.time r.decision.setAt.time [restorationId],
    .fact "Die neue Bestimmung ist auf diesen Antrag wirksam ergangen" r.effectiveForThisApplication [restorationId]]

def Facts.newEnd (f : Facts) (r : Ruling) : Option Tick := do
  if !(f.lawfulRuling r).established then none else
    let delivery ← r.decision.served.time
    let ordered ← r.decision.setAt.time
    let c := f.old.matter.context
    if r.decision.serviceValid != .yes ||
      !(c.observe r.decision.served "Zustellung der neuen Bestimmung" c.asOf [serviceId]).established ||
      ordered ≥ delivery then none else
      match f.old.acceptance with
      | .first t .yes =>
        if c.fallAt ≤ t && t ≤ c.asOf then
          (r.decision.clock.boundary (if ordered < t then max delivery t else delivery)).bind
            (r.decision.protection.endFor f.old.matter)
        else none
      | _ => none

def Facts.findings (f : Facts) : List (Branch String) :=
  let c := f.old.matter.context
  let hearing := Guard.all [f.required,
    .fact "Antragstellender Nachlassgläubiger der ersten Frist kann vor Entscheidung gehört werden"
      f.hearing.practicable [hearingId]]
  [branch "application-for-new-inventory-deadline-timely" f.request.id
    "Antrag auf neue Inventarfrist wahrt die Zwewochenfrist und die Jahresgrenze nach dem Ende der zuerst bestimmten Frist."
    [restorationWindowId] f.timely f.request.received.time,
   branch "new-inventory-deadline-required" f.request.id
    "Das Nachlassgericht muss wegen des unverschuldeten Hindernisses auf den rechtzeitigen Antrag eine neue Inventarfrist bestimmen."
    [restorationId, restorationWindowId] f.required,
   branch "original-creditor-should-be-heard" f.old.request.creditor
    "Vor der Entscheidung soll der Antragsteller der ersten Frist gehört werden, wenn dies tunlich ist."
    [hearingId] hearing,
   branch "original-creditor-heard" f.old.request.creditor
    "Die Anhörung des ursprünglichen Antragstellers ist gesondert belegt."
    [hearingId] (.all [hearing, .check "Angehörter ist der Antragsteller der ersten Frist"
       (f.hearing.creditor == f.old.request.creditor),
      c.observe f.hearing.heard "Anhörung des ursprünglichen Gläubigers ist erfolgt" c.asOf [hearingId],
      match f.ruling with
      | some r => before "Anhörung ging der Entscheidung voraus" f.hearing.heard.time r.decision.setAt.time [hearingId]
      | none => .top]) f.hearing.heard.time] ++
  Timeline.protectionFindings f.old.matter f.request.id f.shortNominal f.protection ++
  f.ruling.elim [] (fun r => [branch "renewed-inventory-deadline-determined" r.decision.id
      "Die neue Inventarfrist wurde vom Nachlassgericht tatsächlich bestimmt."
      [restorationId] (f.lawfulRuling r) r.decision.setAt.time,
    branch "renewed-inventory-deadline-boundary" r.decision.id
      "Der rechtlich bestimmte Ablauf der neu angeordneten und zugestellten Inventarfrist ist belegt."
      [restorationId, serviceId] (.all [f.lawfulRuling r,
        match f.newEnd r with
        | some t => .fact s!"Erste Marke nach neuer Frist t={t}" .yes [restorationId]
        | none => .fact "Ablauf der neu angeordneten Frist festgestellt" .unknown [restorationId, serviceId]]) (f.newEnd r)])

end Restoration

namespace Notice

inductive CourtRole where
  | family | care
  deriving BEq, Repr

structure Report where
  role : CourtRole
  orderId : String
  court : String
  sent : Observed := {}
  correctCourt : Evidence := .unknown
  deriving Repr

structure Facts where
  timeline : Timeline.Facts
  parentalCustody : Evidence := .unknown
  underGuardianship : Evidence := .unknown
  careAssignmentCoversEstate : Evidence := .unknown
  notification : Option Report := none
  deriving Repr

def Facts.family (f : Facts) : Guard := .all [f.timeline.validOrder,
  .any [.fact "Der Erbe steht unter elterlicher Sorge" f.parentalCustody [familyNoticeId],
    .fact "Der Erbe steht unter Vormundschaft" f.underGuardianship [familyNoticeId]],
  .deny (.fact "Nachlassangelegenheit fällt in den Aufgabenkreis eines Betreuers" f.careAssignmentCoversEstate [careNoticeId])]

def Facts.care (f : Facts) : Guard := .all [f.timeline.validOrder,
  .fact "Nachlassangelegenheit fällt in den Aufgabenkreis eines Betreuers des Erben"
    f.careAssignmentCoversEstate [careNoticeId]]

def Facts.findings (f : Facts) : List (Branch String) :=
  let d := f.timeline.decision
  let c := f.timeline.matter.context
  [branch "inventory-order-notice-to-family-court" d.id
    "Das Nachlassgericht soll dem Familiengericht die Inventarfristbestimmung mitteilen."
    [familyNoticeId] f.family d.setAt.time,
   branch "inventory-order-notice-to-care-court" d.id
    "Bei einer Nachlassangelegenheit im Aufgabenkreis eines Betreuers tritt für die Mitteilung das Betreuungsgericht an die Stelle des Familiengerichts."
    [careNoticeId] f.care d.setAt.time] ++
  f.notification.elim [] (fun n =>
    let (due, refs) := if n.role == .family then (f.family, [familyNoticeId]) else (f.care, [careNoticeId])
    [branch "special-court-notification-observed" n.court
      "Die Mitteilung dieser Inventarfristbestimmung an das zuständige Gericht ist belegt."
      refs (.all [due,
        .check "Mitteilung betrifft den bezeichneten Beschluss und Empfänger"
          (!n.court.isEmpty && n.orderId == d.id),
        c.observe n.sent "Nachlassgericht hat die Mitteilung versandt" c.asOf refs,
        before "Fristbestimmung vor der Mitteilung" d.setAt.time n.sent.time refs,
        .fact "Mitteilung ging an das für diese Angelegenheit zuständige Gericht" n.correctCourt refs]) n.sent.time])

end Notice
namespace Inventory

inductive ItemKind where
  | asset | liability
  deriving BEq, Repr

structure Item where
  id : String
  kind : ItemKind
  verifiedAtFall : Evidence := .unknown
  descriptionNeeded : Evidence := .unknown
  descriptionGiven : Evidence := .unknown
  valueGiven : Evidence := .unknown
  deriving Repr

def Item.descriptionAndValue (i : Item) : Guard := match i.kind with
  | .liability => .top
  | .asset => .all [
    .any [.deny (.fact s!"Beschreibung von {i.id} ist zur Wertermittlung erforderlich"
      i.descriptionNeeded [valuationId]),
      .fact s!"Für {i.id} ist eine ausreichende Beschreibung angegeben" i.descriptionGiven [valuationId]],
    .fact s!"Wert von {i.id} ist angegeben" i.valueGiven [valuationId]]

structure Book where
  id : String
  estate : String
  share : String
  inventoriedAt : Tick
  items : List Item := []
  allAssetsListed : Evidence := .unknown
  allLiabilitiesListed : Evidence := .unknown
  deriving Repr

def Book.correctSubject (b : Book) (m : Matter) : Guard := .check
  "Inventar betrifft denselben Nachlass und Erbteil" (!b.id.isEmpty && b.estate == m.context.estate && b.share == m.share)

def Book.contents (b : Book) (m : Matter) : Guard := .all [b.correctSubject m,
  .check "Inventarstichtag ist der Eintritt des Erbfalls" (b.inventoriedAt == m.context.fallAt),
  .check "Alle aufgenommenen Gegenstände und Verbindlichkeiten sind eindeutig bezeichnet"
    (b.items.all (! ·.id.isEmpty) && (b.items.map (·.id)).eraseDups.length == b.items.length),
  .fact "Vollständigkeit der Nachlassgegenstände am Erbfall belegt" b.allAssetsListed [completenessId],
  .fact "Vollständigkeit der Nachlassverbindlichkeiten am Erbfall belegt" b.allLiabilitiesListed [completenessId],
  .all (b.items.map (fun i => .fact s!"Position {i.id} gehörte zum Nachlass bei Erbfall"
    i.verifiedAtFall [completenessId]))]

def Book.values (b : Book) : Guard := .all (b.items.map (·.descriptionAndValue))

inductive RecorderRole where
  | authority | official | notary | privatePerson | undetermined
  deriving BEq, Repr

structure Assistance where
  person : String
  book : String
  role : RecorderRole
  tookPart : Observed := {}
  competent : Evidence := .unknown
  deriving Repr

def Assistance.qualified (a : Assistance) (m : Matter) (book : String) (byTime : Tick) : Guard := .all [
  .check "Beteiligte Stelle ist für genau die Aufnahme dieses Inventars bezeichnet" (!a.person.isEmpty && a.book == book),
  (match a.role with
   | .authority | .official | .notary => .top
   | .privatePerson => .bottom
   | .undetermined => .fact "Aufnehmende Stelle gehört zu einer der gesetzlich vorgesehenen Gruppen"
      .unknown [assistanceId]),
  m.context.observe a.tookPart "Stelle war bei der Aufnahme des Inventars beteiligt" byTime [assistanceId],
  .fact "Zuständigkeit der beteiligten Stelle für diese Aufnahme ist rechtlich geprüft"
    a.competent [assistanceId]]

structure DirectFiling where
  deed : Filing
  recorder : Assistance
  deriving Repr

def DirectFiling.valid (d : DirectFiling) (m : Matter) (b : Book) : Guard := .all [b.correctSubject m,
  d.deed.valid m m.context.asOf m.heir.heir b.id "Inventar ist durch den Erben beim Nachlassgericht eingereicht"
    [voluntaryId, assistanceId],
  match d.deed.received.time with
  | some t => .all [d.recorder.qualified m b.id t,
    before "Aufnahme unter Beteiligung der zuständigen Stelle vor Einreichung" d.recorder.tookPart.time (some t)
      [voluntaryId, assistanceId]]
  | none => .fact "Reihenfolge der Aufnahme und Inventareinreichung belegt" .unknown [voluntaryId, assistanceId]]

structure OfficialRecording where
  application : Filing
  commissioned : Observed := {}
  commissionedBy : String := ""
  notary : String := ""
  courtCommissionValid : Evidence := .unknown
  recorded : Observed := {}
  actuallyRecordedThisBook : Evidence := .unknown
  informationRequested : Observed := {}
  informationNecessary : Evidence := .unknown
  fileByNotary : Option Filing := none
  deriving Repr

def OfficialRecording.request (o : OfficialRecording) (m : Matter) (book : String) : Guard :=
  o.application.valid m m.context.asOf m.heir.heir book "Erbe beantragte beim Nachlassgericht die amtliche Aufnahme"
    [officialApplicationId, officialPreservationId]

def OfficialRecording.commission (o : OfficialRecording) (m : Matter) (book : String) : Guard := .all [o.request m book,
  .check "Beauftragender ist das entsprechende Nachlassgericht und der Notar ist bezeichnet"
    (o.commissionedBy == m.court.id && !o.notary.isEmpty),
  m.context.observe o.commissioned "Nachlassgericht hat den Notar beauftragt" m.context.asOf [officialApplicationId],
  before "Antrag vor Beauftragung des Notars" o.application.received.time o.commissioned.time [officialApplicationId],
  .fact "Notarielle Aufnahme ist von dem zuständigen Gericht wirksam beauftragt"
    o.courtCommissionValid [officialApplicationId]]

def OfficialRecording.record (o : OfficialRecording) (m : Matter) (b : Book) : Guard := .all [b.correctSubject m,
  o.commission m b.id,
  m.context.observe o.recorded "Der beauftragte Notar hat das Inventar aufgenommen" m.context.asOf [officialApplicationId],
  before "Beauftragung vor amtlicher Aufnahme" o.commissioned.time o.recorded.time [officialApplicationId],
  .fact "Beauftragter Notar hat genau dieses Inventar aufgenommen"
    o.actuallyRecordedThisBook [officialApplicationId]]

def OfficialRecording.informationDuty (o : OfficialRecording) (m : Matter) (book : String) : Guard := .all [
  o.commission m book,
  .fact "Auskunft des Erben ist konkret zur amtlichen Aufnahme dieses Inventars erforderlich"
    o.informationNecessary [provideInformationId]]

def OfficialRecording.informationRequest (o : OfficialRecording) (m : Matter) (book : String) : Guard := .all [
  o.informationDuty m book,
  m.context.observe o.informationRequested "Erforderliche Auskunft vom Erben angefordert"
    m.context.asOf [provideInformationId],
  before "Notarielle Beauftragung vor dem notwendigen Auskunftsverlangen"
    o.commissioned.time o.informationRequested.time [provideInformationId]]

def OfficialRecording.submitted (o : OfficialRecording) (m : Matter) (b : Book) (f : Filing) : Guard := .all [
  o.record m b,
  f.valid m m.context.asOf o.notary b.id "Der beauftragte Notar reichte dieses Inventar beim Nachlassgericht ein"
    [notarialFilingId],
  before "Amtliche Aufnahme vor notarieller Einreichung" o.recorded.time f.received.time [notarialFilingId]]

structure AdoptExisting where
  declaration : Filing
  earlierFiled : Observed := {}
  inCorrectCourt : Evidence := .unknown
  compliesWith2002or2003 : Evidence := .unknown
  declarationAsOwn : Evidence := .unknown
  deriving Repr

def AdoptExisting.valid (a : AdoptExisting) (m : Matter) (b : Book) : Guard := .all [b.correctSubject m,
  a.declaration.valid m m.context.asOf m.heir.heir b.id
    "Die Erklärung zur Geltung des schon vorhandenen Inventars wurde dem Nachlassgericht gegenüber abgegeben"
    [adoptionId],
  m.context.observe a.earlierFiled "Das bezeichnete Inventar lag schon beim Nachlassgericht" m.context.asOf [adoptionId],
  before "Gerichtlich vorhandenes Inventar vor der Erklärung" a.earlierFiled.time a.declaration.received.time [adoptionId],
  .fact "Bezeichnetes Inventar befindet sich beim richtigen Nachlassgericht" a.inCorrectCourt [adoptionId],
  .fact "Das vorhandene Inventar entspricht den hierfür maßgeblichen Vorschriften der §§ 2002 und 2003"
    a.compliesWith2002or2003 [adoptionId, assistanceId, officialApplicationId],
  .fact "Der Erbe hat erklärt, dass dieses Inventar als von ihm eingereicht gelten soll"
    a.declarationAsOwn [adoptionId]]

structure Facts where
  timeline : Timeline.Facts
  restoration : Option Restoration.Facts := none
  restorationHistoryClosed : Evidence := .unknown
  book : Book
  direct : Option DirectFiling := none
  official : Option OfficialRecording := none
  adopt : Option AdoptExisting := none
  docketCompleteThroughDeadline : Evidence := .unknown
  deriving Repr

def Facts.sameOriginal (f : Facts) (r : Restoration.Facts) : Bool :=
  let expected := f.timeline.matter
  let source := r.old.matter
  expected.context.estate == source.context.estate && expected.context.decedent == source.context.decedent &&
    expected.context.fallAt == source.context.fallAt && expected.context.asOf == source.context.asOf &&
    expected.heir.heir == source.heir.heir && expected.share == source.share &&
    expected.court.id == source.court.id && f.timeline.decision.id == r.old.decision.id

def Facts.definitiveDeadline (f : Facts) : Option Tick := do
  match f.restoration with
  | some r =>
    if !(f.sameOriginal r) then none else
    match r.ruling with
    | some ruling =>
      if (r.lawfulRuling ruling).established then r.newEnd ruling
      else if f.restorationHistoryClosed == .yes && ruling.decision.setAt.occurred == .no then f.timeline.finalEnd
      else none
    | none => if f.restorationHistoryClosed == .yes then f.timeline.finalEnd else none
  | none => if f.restorationHistoryClosed == .yes then f.timeline.finalEnd else none

def Facts.inTime (f : Facts) (when : Option Tick) (refs : List String) : Guard :=
  match when, f.definitiveDeadline with
  | some t, some cut => .all [
    .check s!"Handlung bei t={t} ging vor der ersten Zeitmarke nach Fristablauf t={cut} ein" (t < cut),
    .deny (f.timeline.separation.invalidates f.timeline.matter f.timeline.decision.setAt.time t)]
  | some t, none =>
    match f.timeline.nominalEnd with
    | some earliest => if t < earliest then .all [
        .fact s!"Handlung bei t={t} liegt schon vor regulärem Ablauf t={earliest}, unabhängig von einer möglichen Verlängerung"
          .yes refs,
        .deny (f.timeline.separation.invalidates f.timeline.matter f.timeline.decision.setAt.time t)]
      else .fact "Zeit der Handlung und rechtlich maßgeblicher Fristablauf sind zusammen belegt" .unknown refs
    | none => .fact "Zeit der Handlung und rechtlich maßgeblicher Fristablauf sind zusammen belegt" .unknown refs
  | _, _ => .fact "Zeit der Handlung und rechtlich maßgeblicher Fristablauf sind zusammen belegt" .unknown refs

def Facts.hasTimelyRoute (f : Facts) : Guard :=
  let m := f.timeline.matter
  let possible := if f.docketCompleteThroughDeadline == .yes then Guard.bottom
    else unresolved "Weitere fristwahrende Einreichung, Beauftragung oder Erklärung nach Aktenstand offen"
      f.docketCompleteThroughDeadline [lapseId, officialPreservationId, adoptionId]
  .any [possible,
    f.direct.elim .bottom (fun d => .all [d.valid m f.book, f.inTime d.deed.received.time [voluntaryId]]),
    f.official.elim .bottom (fun o => .any [
      .all [o.request m f.book.id, f.inTime o.application.received.time [officialPreservationId]],
      o.fileByNotary.elim .bottom (fun deed => .all [o.submitted m f.book deed, f.inTime deed.received.time [notarialFilingId]])]),
    f.adopt.elim .bottom (fun a => .all [a.valid m f.book, f.inTime a.declaration.received.time [adoptionId]])]

def Facts.liabilityOnExpiry (f : Facts) : Guard := .all [f.timeline.validOrder,
  (match f.definitiveDeadline with
   | some t => .all [.check s!"Rechtlich maßgeblicher Ablauf bis Bewertungszeitpunkt {f.timeline.matter.context.asOf}"
       (t ≤ f.timeline.matter.context.asOf),
      .deny (f.timeline.separation.invalidates f.timeline.matter f.timeline.decision.setAt.time t)]
   | none =>
     let stillOpen := Guard.fact "Rechtlich maßgeblicher Fristablauf nach allen belegten Entscheidungen geklärt" .unknown [lapseId]
     match f.timeline.nominalEnd with
     | some earliest => .all [stillOpen,
       .deny (f.timeline.separation.invalidates f.timeline.matter f.timeline.decision.setAt.time
         (min earliest f.timeline.matter.context.asOf))]
     | none => stillOpen),
  .fact "Verfahrensakte über fristwahrende Vorgänge für diesen Erbteil vollständig"
    (if f.docketCompleteThroughDeadline == .no then .unknown else f.docketCompleteThroughDeadline) [lapseId],
  .deny f.hasTimelyRoute]

def Facts.findings (f : Facts) : List (Branch String) :=
  let tl := f.timeline
  let m := tl.matter
  let c := m.context
  tl.findings ++ Timeline.protectionFindings m tl.decision.id tl.nominalEnd tl.decision.protection ++
  f.restoration.elim [] (fun r => if f.sameOriginal r then r.findings else
    [branch "restoration-file-assignment-open" m.share "Die Akte zur neuen Inventarfrist muss dem richtigen Beschluss und Erbteil zugeordnet werden."
      [restorationId] (.fact "Zuordnung der weiteren Akte zum tatsächlich geprüften Erbteil" .disputed [restorationId])]) ++
  [branch "heir-may-submit-inventory" m.share
    "Der Erbe ist berechtigt, das Nachlassverzeichnis beim Nachlassgericht einzureichen."
    [voluntaryId] (m.scope c.asOf [voluntaryId]),
   branch "inventory-contains-all-estate-at-death" f.book.id
    "Erfasste Gegenstände und Verbindlichkeiten des Nachlasses am Erbfall sind vollständig angegeben."
    [completenessId] (.all [m.scope c.asOf [completenessId], f.book.contents m]),
   branch "inventory-descriptions-and-values-complete" f.book.id
    "Die erforderlichen Beschreibungen und Wertangaben für die erfassten Nachlassgegenstände sind enthalten."
    [valuationId] (.all [m.scope c.asOf [valuationId], f.book.correctSubject m, f.book.values]),
   branch "inventory-frist-preserved" m.share
    "Für die gesetzlich maßgebliche Inventarfrist ist ein fristwahrender Weg belegt."
    [lapseId, voluntaryId, officialPreservationId, adoptionId] f.hasTimelyRoute,
   branch "unrestricted-liability-for-share-by-expiry" m.share
    "Mit wirksamem Fristablauf ohne fristwahrenden Vorgang trat für diesen Erbteil die unbeschränkte Haftung für die Nachlassverbindlichkeiten ein."
    [lapseId] f.liabilityOnExpiry f.definitiveDeadline] ++
  f.direct.elim [] (fun d =>
    [branch "competent-assistance-at-inventory" f.book.id
      "Die erforderliche zuständige Behörde, der zuständige Beamte oder Notar war bei der Aufnahme beteiligt."
      [assistanceId] (.all [f.book.correctSubject m, d.recorder.qualified m f.book.id c.asOf]) d.recorder.tookPart.time,
     branch "heir-inventory-submission-observed" f.book.id
      "Die Einreichung dieses Inventars durch den Erben beim Nachlassgericht ist belegt."
      [voluntaryId, assistanceId] (d.valid m f.book) d.deed.received.time]) ++
  f.official.elim [] (fun o =>
    [branch "official-inventory-notary-commissioned" o.notary
      "Nachlassgericht hat den Notar auf Antrag des Erben mit der amtlichen Inventaraufnahme beauftragt."
      [officialApplicationId] (o.commission m f.book.id) o.commissioned.time,
     branch "official-inventory-application-preserves-time" m.share
      "Die Stellung des Antrags auf amtliche Aufnahme wahrt die Inventarfrist."
      [officialPreservationId] (.all [o.request m f.book.id, f.inTime o.application.received.time [officialPreservationId]])
      o.application.received.time,
     branch "official-inventory-information-required" m.heir.heir
      "Der Erbe muss die für die amtliche Inventaraufnahme erforderliche Auskunft erteilen."
      [provideInformationId] (o.informationDuty m f.book.id),
     branch "notary-must-submit-official-inventory" f.book.id
      "Der mit der amtlichen Aufnahme beauftragte Notar muss das aufgenommene Inventar beim Nachlassgericht einreichen."
      [notarialFilingId] (o.record m f.book)] ++
    o.fileByNotary.elim [] (fun d => [branch "notarial-inventory-submission-observed" f.book.id
      "Der beauftragte Notar hat dieses Inventar beim Nachlassgericht eingereicht."
      [notarialFilingId] (o.submitted m f.book d) d.received.time])) ++
  f.adopt.elim [] (fun a => [branch "existing-inventory-counts-as-filed" f.book.id
    "Wegen der fristgerechten Erklärung gilt das bereits beim Nachlassgericht befindliche Inventar als vom Erben eingereicht."
    [adoptionId] (.all [a.valid m f.book, f.inTime a.declaration.received.time [adoptionId]]) a.declaration.received.time])

def Facts.toPackageCase (f : Facts) : PackageCase := packageCase f.timeline.matter.context f.findings
  ["Aufnahme, Antrag, Einreichung, Übernahme eines vorhandenen Inventars und Fristwahrung sind getrennt. Relevant sind die rechtsgeprüfte Kalendergrenze und ein vollständiger Aktenstand für die Fristwahrung. Das Paket verarbeitet je Frist eine dokumentierte gewöhnliche Verlängerung und eine bestimmte neue Frist nach § 1996. Vorschriften für besondere Adressaten oder bei Gütergemeinschaft sind eigenständige Prüfungen."]

end Inventory
namespace Misconduct

structure Omission where
  asset : String
  relevantPartOmitted : Evidence := .unknown
  belongedAtFall : Evidence := .unknown
  causedByHeir : Observed := {}
  substantial : Evidence := .unknown
  intended : Evidence := .unknown
  deriving Repr

structure FalseDebt where
  position : String
  actuallyExists : Evidence := .unknown
  causedByHeir : Observed := {}
  meantToDisadvantageCreditors : Evidence := .unknown
  deriving Repr

inductive InformationMisconduct where
  | refusal | intentionallyDelayed
  deriving BEq, Repr

structure InformationEvent where
  kind : InformationMisconduct
  action : Observed := {}
  substantial : Evidence := .unknown
  intended : Evidence := .unknown
  deriving Repr

structure SupplementOrder where
  book : String
  orderId : String
  court : String
  determined : Observed := {}
  otherValidity : Evidence := .unknown
  deriving Repr

structure Facts where
  inventory : Inventory.Facts
  completedInventoryForContentReview : Evidence := .unknown
  omission : Option Omission := none
  falseDebt : Option FalseDebt := none
  informationMisconduct : Option InformationEvent := none
  misconductInvestigationComplete : Evidence := .unknown
  supplementOrder : Option SupplementOrder := none
  deriving Repr

def Facts.bookScope (f : Facts) : Guard :=
  let m := f.inventory.timeline.matter
  .all [m.scope m.context.asOf [intentId], f.inventory.book.correctSubject m,
    .fact "Zu prüfender Bestand des betreffenden Inventars und rechtlich einschlägiger Aufnahmevorgang sind belegt"
      f.completedInventoryForContentReview [intentId]]

def Facts.intentionalOmission (f : Facts) (o : Omission) : Guard := .all [f.bookScope,
  .check "Erheblich unvollständig erfasster Nachlassgegenstand ist bezeichnet" (!o.asset.isEmpty),
  .fact "Unvollständig angegebener Gegenstand gehörte beim Erbfall zum Nachlass"
    o.belongedAtFall [intentId, completenessId],
  .fact "Der maßgebliche Teil dieser Angabe fehlt im Inventar" o.relevantPartOmitted [intentId],
  f.inventory.timeline.matter.context.observe o.causedByHeir "Der Erbe führte die unvollständige Angabe herbei"
    f.inventory.timeline.matter.context.asOf [intentId],
  .fact "Unvollständigkeit der Angabe ist rechtlich erheblich" o.substantial [intentId],
  .fact "Der Erbe führte diese erhebliche Unvollständigkeit absichtlich herbei" o.intended [intentId]]

def Facts.deliberateFalseDebt (f : Facts) (d : FalseDebt) : Guard := .all [f.bookScope,
  .check "Die bezeichnete Verbindlichkeit ist im Inventar aufgenommen"
    (!d.position.isEmpty && f.inventory.book.items.any (fun i => i.id == d.position && i.kind == .liability)),
  .deny (.fact "Die aufgenommene Nachlassverbindlichkeit besteht" d.actuallyExists [intentId]),
  f.inventory.timeline.matter.context.observe d.causedByHeir "Der Erbe bewirkte die Aufnahme genau dieser Verbindlichkeit"
    f.inventory.timeline.matter.context.asOf [intentId],
  .fact "Die Aufnahme erfolgte in der Absicht, die Nachlassgläubiger zu benachteiligen"
    d.meantToDisadvantageCreditors [intentId]]

def Facts.withheldInformation (f : Facts) (e : InformationEvent) : Guard :=
  let m := f.inventory.timeline.matter
  .all [
    (match f.inventory.official with
     | some o => .all [o.informationRequest m f.inventory.book.id,
       before "Amtliches Auskunftsverlangen vor Verweigerung oder Verzögerung" o.informationRequested.time
         e.action.time [withheldInfoId]]
     | none => .fact "Amtlicher Aufnahmevorgang mit erforderlichem Auskunftsverlangen festgestellt"
        .unknown [withheldInfoId]),
    m.context.observe e.action
      (if e.kind == .refusal then "Erbe verweigerte die konkret erforderliche Auskunft" else
        "Erbe hat die konkret erforderliche Auskunft verzögert") m.context.asOf [withheldInfoId],
    match e.kind with
    | .refusal => .top
    | .intentionallyDelayed => .all [
      .fact "Auskunft wurde rechtlich erheblich verzögert" e.substantial [withheldInfoId],
      .fact "Erhebliche Verzögerung erfolgte absichtlich" e.intended [withheldInfoId]]]

def Facts.sanction (f : Facts) : Guard :=
  let unknownOther := if f.misconductInvestigationComplete == .yes then Guard.bottom
      else unresolved "Untersuchung weiterer Fälle des § 2005 Abs. 1 für dieses Inventar offen"
        f.misconductInvestigationComplete [intentId, withheldInfoId]
  .any [unknownOther, f.omission.elim .bottom f.intentionalOmission,
    f.falseDebt.elim .bottom f.deliberateFalseDebt, f.informationMisconduct.elim .bottom f.withheldInformation]

def Facts.canOrderSupplement (f : Facts) : Guard := .all [f.bookScope,
  .deny (.fact "Angabe der Nachlassgegenstände ist vollständig" f.inventory.book.allAssetsListed [supplementOrderId]),
  .deny f.sanction]

def Facts.findings (f : Facts) : List (Branch String) :=
  let m := f.inventory.timeline.matter
  let book := f.inventory.book.id
  f.omission.elim [] (fun o => [branch "unrestricted-share-liability-for-intentional-omission" m.share
    "Der Erbe haftet wegen der absichtlich herbeigeführten erheblichen Unvollständigkeit der Gegenstandsangaben unbeschränkt."
    [intentId] (f.intentionalOmission o) o.causedByHeir.time]) ++
  f.falseDebt.elim [] (fun d => [branch "unrestricted-share-liability-for-invented-debt" m.share
    "Der Erbe haftet unbeschränkt wegen Aufnahme der nicht bestehenden Nachlassverbindlichkeit in Benachteiligungsabsicht."
    [intentId] (f.deliberateFalseDebt d) d.causedByHeir.time]) ++
  f.informationMisconduct.elim [] (fun e => [branch "unrestricted-share-liability-for-withheld-inventory-information" m.share
    "Der Erbe haftet wegen der Verweigerung oder der absichtlich erheblich verzögerten Auskunft bei amtlicher Inventaraufnahme unbeschränkt."
    [withheldInfoId] (f.withheldInformation e) e.action.time]) ++
  [branch "corrective-inventory-deadline-may-be-set" book
    "Wegen unvollständiger Gegenstandsangaben ohne Fall des § 2005 Abs. 1 kann eine neue Ergänzungsfrist bestimmt werden."
    [supplementOrderId] f.canOrderSupplement] ++
  f.supplementOrder.elim [] (fun d => [branch "corrective-inventory-deadline-ordered" d.orderId
    "Eine Ergänzungsfrist für dieses Inventar ist tatsächlich wirksam bestimmt."
    [supplementOrderId] (.all [f.canOrderSupplement,
      .check "Wirksame Entscheidung betrifft dieses Inventar und das zuständige Nachlassgericht"
        (!d.orderId.isEmpty && d.book == book && d.court == m.court.id),
      m.context.observe d.determined "Nachlassgericht hat die Ergänzungsfrist bestimmt" m.context.asOf [supplementOrderId],
      .fact "Fristbestimmung ist rechtlich wirksam" d.otherValidity [supplementOrderId]]) d.determined.time])

def Facts.toPackageCase (f : Facts) : PackageCase := packageCase f.inventory.timeline.matter.context
  (f.inventory.findings ++ f.findings)
  ["Unvollständigkeit des Inventars, absichtliche erhebliche Unvollständigkeit, nicht bestehende Verbindlichkeit und Benachteiligungsabsicht werden getrennt geprüft. Auskunftsverweigerung ist ein eigenes Ereignis."]

end Misconduct

namespace Assurance

structure Statement where
  document : String
  book : String
  madeBy : String
  executed : Observed := {}
  swornInCourtRecord : Evidence := .unknown
  prescribedContent : Evidence := .unknown
  deriving Repr

def Statement.valid (s : Statement) (m : Matter) (book : String) : Guard := .all [
  .check "Erklärung bezieht sich auf das bezeichnete Inventar und stammt vom geprüften Erben"
    (!s.document.isEmpty && s.book == book && s.madeBy == m.heir.heir),
  m.context.observe s.executed "Versicherung wurde abgegeben" m.context.asOf [oathDutyId],
  .fact "Versicherung wurde an Eides statt zu Protokoll des Nachlassgerichts erklärt"
    s.swornInCourtRecord [oathDutyId],
  .fact "Erklärung betrifft die Angabe der Nachlassgegenstände nach bestem Wissen und Können"
    s.prescribedContent [oathDutyId]]

structure Repetition where
  previous : Statement
  reasons : Evidence := .unknown
  accountOfLaterKnowledge : Evidence := .unknown
  allegedNewKnowledgeAt : Option Tick := none
  deriving Repr

structure Appointment where
  id : String
  onRequestOf : String
  properlyOrdered : Evidence := .unknown
  time : Option Tick := none
  appeared : Evidence := .unknown
  sufficientExcuse : Evidence := .unknown
  deriving Repr

def Appointment.missed (a : Appointment) (m : Matter) (applicant : String) : Guard := .all [
  .check "Termin gehört zum Verfahren dieses Antragstellers" (!a.id.isEmpty && a.onRequestOf == applicant),
  .fact "Das Gericht hat den Termin verfahrenswirksam bestimmt" a.properlyOrdered [oathAbsenceId],
  (match a.time with
   | some t => .check "Termin zur Abgabe der Versicherung liegt bis zur Bewertungszeit" (m.context.fallAt ≤ t && t ≤ m.context.asOf)
   | none => .fact "Terminszeit ist belegt" .unknown [oathAbsenceId]),
  .deny (.fact "Der Erbe ist in diesem Termin erschienen" a.appeared [oathAbsenceId])]

structure Facts where
  matter : Matter
  book : String
  creditor : Claim
  requested : Filing
  repetition : Option Repetition := none
  demandKindVerified : Evidence := .unknown
  declaration : Option Statement := none
  otherDeclarationsClosed : Evidence := .unknown
  supplemented : Observed := {}
  legitimateSupplement : Evidence := .unknown
  refused : Observed := {}
  identifiedAsRefusal : Evidence := .unknown
  first : Option Appointment := none
  second : Option Appointment := none
  secondWasOnCreditorRequest : Evidence := .unknown
  deriving Repr

def Facts.demand (f : Facts) : Guard := .all [
  f.creditor.qualified f.matter.context f.matter.heir [oathDutyId],
  f.requested.valid f.matter f.matter.context.asOf f.creditor.debt.claimant f.book
    "Nachlassgläubiger hat eine eidesstattliche Versicherung zu diesem Inventar verlangt" [oathDutyId],
  .fact "Erstmaliges Verlangen oder entsprechend geprüfte Wiederholung ist richtig eingeordnet"
    f.demandKindVerified [oathDutyId, repeatOathId]]

def Facts.repeatPermitted (f : Facts) (r : Repetition) : Guard := .all [f.demand,
  r.previous.valid f.matter f.book,
  before "Vorherige Versicherung vor dem erneuten Verlangen" r.previous.executed.time f.requested.received.time [repeatOathId],
  .fact "Es besteht Grund zur Annahme der Kenntnis weiterer Nachlassgegenstände"
    r.reasons [repeatOathId],
  .fact "Die Annahme bezieht sich auf erst nach der Versicherung hinzugekommene Kenntnis"
    r.accountOfLaterKnowledge [repeatOathId],
  match r.allegedNewKnowledgeAt with
  | some t => .all [
    before "Bezeichneter möglicher Kenntniserwerb nach früherer Versicherung"
      r.previous.executed.time (some t) [repeatOathId],
    before "Bezeichneter möglicher Kenntniserwerb vor dem erneuten Verlangen"
      (some t) f.requested.received.time [repeatOathId]]
  | none => .top]

def Facts.duty (f : Facts) : Guard := f.repetition.elim f.demand f.repeatPermitted

def Facts.currentStatement (f : Facts) (d : Statement) (refs : List String) : Guard := .all [
  d.valid f.matter f.book,
  before "Die Erklärung zum selben Inventar folgt dem aktuellen Verlangen"
    f.requested.received.time d.executed.time refs]

def Facts.noPriorCurrentStatement (f : Facts) (t : Option Tick) (refs : List String) : Guard :=
  .all [(f.declaration.elim .top fun d => .deny (.all [f.currentStatement d refs,
      before "Wirksame Erklärung zum aktuellen Verlangen vor dem hier bewerteten Vorgang"
        d.executed.time t refs])),
    .fact "Bis zum bewerteten Vorgang ist das Dossier über weitere Erklärungen zum aktuellen Verlangen vollständig"
      (if f.otherDeclarationsClosed == .no then .unknown else f.otherDeclarationsClosed) refs]

def Facts.refusalSanction (f : Facts) : Guard := .all [f.duty,
  f.matter.context.observe f.refused "Erbe verweigerte die Abgabe der verlangten Versicherung"
    f.matter.context.asOf [oathRefusalId],
  before "Verlangen vor der Verweigerung" f.requested.received.time f.refused.time [oathRefusalId],
  f.noPriorCurrentStatement f.refused.time [oathRefusalId],
  .fact "Das Verhalten ist als Verweigerung gerade der geschuldeten Erklärung festgestellt"
    f.identifiedAsRefusal [oathRefusalId]]

def Facts.absenceSanction (f : Facts) : Guard := .all [f.duty,
  match f.first, f.second with
  | some a, some b => .all [a.missed f.matter f.creditor.debt.claimant,
    b.missed f.matter f.creditor.debt.claimant,
    .check "Der zweite Termin ist eine neue gerichtliche Anberaumung" (a.id != b.id),
    before "Erster Termin nach Verlangen des Gläubigers" f.requested.received.time a.time [oathAbsenceId],
    before "Erster versäumter Termin vor dem neuen Termin" a.time b.time [oathAbsenceId],
    f.noPriorCurrentStatement b.time [oathAbsenceId],
    .fact "Der zweite Termin wurde auf Antrag dieses Gläubigers bestimmt"
      f.secondWasOnCreditorRequest [oathAbsenceId],
    .deny (.fact "Nichterscheinen im neuen Termin ist genügend entschuldigt" b.sufficientExcuse [oathAbsenceId])]
  | _, _ => .fact "Erster Termin und neuer auf Gläubigerantrag bestimmter Termin sind belegt" .unknown [oathAbsenceId]]

def Facts.supplementValid (f : Facts) : Guard := .all [f.duty,
  f.matter.context.observe f.supplemented "Erbe hat das Inventar vervollständigt" f.matter.context.asOf [oathSupplementId],
  .fact "Ergänzung gehört zum bezeichneten Inventar" f.legitimateSupplement [oathSupplementId],
  f.noPriorCurrentStatement f.supplemented.time [oathSupplementId]]

def Facts.findings (f : Facts) : List (Branch String) :=
  let q := f.creditor.debt.claimant
  let subject := s!"{f.matter.share} gegenüber {q}"
  [branch "sworn-inventory-statement-required" f.book
    "Der Erbe muss auf das wirksame Verlangen des Nachlassgläubigers nach bestem Wissen und Können zu Protokoll des Nachlassgerichts an Eides statt versichern."
    [oathDutyId] f.duty f.requested.received.time,
   branch "inventory-supplement-before-assurance" f.book
    "Der Erbe hat das Inventar vor der Abgabe der eidesstattlichen Versicherung wirksam vervollständigt."
    [oathSupplementId] f.supplementValid f.supplemented.time,
   branch "liability-to-requesting-creditor-for-refusal" subject
    "Wegen Verweigerung der eidesstattlichen Versicherung haftet der Erbe diesem antragstellenden Gläubiger unbeschränkt."
    [oathRefusalId] f.refusalSanction f.refused.time,
   branch "liability-to-requesting-creditor-for-two-absences" subject
    "Wegen Nichterscheinens in beiden Terminen ohne genügende Entschuldigung im erneut anberaumten Termin haftet der Erbe dem antragstellenden Gläubiger unbeschränkt."
    [oathAbsenceId] f.absenceSanction (f.second.bind (·.time))] ++
  f.declaration.elim [] (fun d => [branch "sworn-inventory-statement-observed" d.document
    "Abgabe der vorgeschriebenen Versicherung zu Protokoll ist belegt."
    [oathDutyId] (d.valid f.matter f.book) d.executed.time]) ++
  f.repetition.elim [] (fun r => [branch "repeat-sworn-inventory-statement-permitted" q
    "Derselbe oder ein anderer Nachlassgläubiger kann Wiederholung verlangen, weil Grund zur Annahme späterer Kenntnis weiterer Gegenstände besteht."
    [repeatOathId] (f.repeatPermitted r) f.requested.received.time])

def Facts.toPackageCase (f : Facts) : PackageCase := packageCase f.matter.context f.findings
  ["Versicherung, Ergänzung, Verweigerung und beide Gerichtstermine sind getrennt. Für Verweigerung und Nichterscheinen zählt eine bereits geleistete Versicherung zum aktuellen Verlangen für dasselbe Inventar. Das Dossier muss ausweisen, ob weitere Erklärungen erfasst sind. Unbeschränkte Haftung nach § 2006 Abs. 3 betrifft den Antragsteller."]

end Assurance

namespace ShareLiability

inductive Combination where
  | independent | accretion | increase1935 | unresolved
  deriving BEq, Repr

structure Facts where
  matter : Matter
  secondShare : String
  severalSharesCalled : Evidence := .unknown
  combination : Combination := .unresolved
  differentlyBurdened : Evidence := .unknown
  deriving Repr

def Facts.qualifies (f : Facts) : Guard := .all [f.matter.scope f.matter.context.asOf [separateSharesId],
  .check "Zwei eindeutig bezeichnete verschiedene Erbteile derselben Person" (!f.secondShare.isEmpty && f.matter.share != f.secondShare),
  .fact "Derselbe Erbe ist zu beiden Erbteilen berufen" f.severalSharesCalled [separateSharesId],
  match f.combination with
  | .independent => .top
  | .accretion | .increase1935 => .fact "Die Erbteile sind rechtlich verschieden beschwert"
      f.differentlyBurdened [likeBurdenedId]
  | .unresolved => .fact "Beruht die Mehrzahl der Erbteile auf Anwachsung oder § 1935?" .unknown [likeBurdenedId]]

def Facts.findings (f : Facts) : List (Branch String) :=
  let subject := s!"{f.matter.share} und {f.secondShare}"
  [branch "separate-estate-debt-liability-by-share" subject
    "Die Nachlasshaftung richtet sich für jeden Erbteil so, als gehörten die Erbteile verschiedenen Erben."
    [separateSharesId, likeBurdenedId] f.qualifies,
   branch "differently-burdened-accretion-or-increase-treated-separately" subject
    "Bei Anwachsung oder § 1935 tragen die unterschiedlich beschwerten Erbteile die gesetzlich getrennte Haftungsprüfung."
    [likeBurdenedId, "bgb.1935.1.increase-special-share"] (.all [f.qualifies, .check "Fall der Anwachsung oder des § 1935"
      (f.combination == .accretion || f.combination == .increase1935)])]

def Facts.toPackageCase (f : Facts) : PackageCase := packageCase f.matter.context f.findings
  ["Anwachsung, Berechnung nach § 1935 und verschiedene Beschwerung sind Rechtsbefunde. Inventarfristen und unbeschränkte Haftungsfolgen werden je bezeichnetem Erbteil geprüft."]

end ShareLiability
namespace Examples

private def ctx (id description : String) : Estate := ⟨id, description, "E", "Nachlass N", 2, 100, .yes, .yes⟩
private def court : ProbateCourt := ⟨"Amtsgericht N", .yes⟩
private def matter (id description : String) : Matter := ⟨ctx id description, ⟨"H", .yes⟩, court, "Anteil 1", .heir, .yes⟩
private def file (id party object : String) (t : Tick) (share : String := "Anteil 1") : Filing :=
  ⟨id, "Nachlass N", share, court.id, party, object, .at t, .yes⟩
private def noProtection : Protection := ⟨.noEffect .yes, .noDeathThrough 100 .yes⟩
private def firstDecision : Timeline.Decision := {
  id := "Beschluss A"
  request := "Antrag A"
  estate := "Nachlass N"
  share := "Anteil 1"
  debtor := "H"
  court := court.id
  setAt := .at 11
  served := .at 13
  serviceValid := .yes
  otherValidity := .yes
  duration := .oneToThreeMonths
  clock := ⟨some 13, some 35, .yes⟩
  protection := noProtection }
private def timeline (id description : String) : Timeline.Facts := {
  matter := matter id description
  request := ⟨file "Antrag A" "G" "Forderung F" 9, "G", "Forderung F", .yes, .yes⟩
  decision := firstDecision
  acceptance := .first 7 .yes
  separation := .noneThrough 100 .yes
  extensionHistoryClosed := .yes }
private def asset := Inventory.Item.mk "Grundstück X" .asset .yes .yes .yes .yes
private def listedDebt := Inventory.Item.mk "Schuld F" .liability .yes .no .no .no
private def book : Inventory.Book := ⟨"Inventar I", "Nachlass N", "Anteil 1", 2, [asset, listedDebt], .yes, .yes⟩
private def inventory (id description : String) : Inventory.Facts := {
  timeline := timeline id description
  restorationHistoryClosed := .yes
  book
  docketCompleteThroughDeadline := .yes }
private def helper (role : Inventory.RecorderRole := .official) : Inventory.Assistance :=
  ⟨"Aufnehmende Stelle P", book.id, role, .at 19, .yes⟩
private def submission (atTime : Tick := 28) (role : Inventory.RecorderRole := .official) : Inventory.DirectFiling :=
  ⟨file "Inventareinreichung E" "H" book.id atTime, helper role⟩

private def voluntaryFile : Inventory.Facts := { (inventory "E1993-direct-inventory-filing"
    "H reicht das am Erbfall ausgerichtete Inventar bei t=28 mit Beteiligung eines zuständigen Beamten ein. Ablauf ist bei t=35.") with
  direct := some (submission 28) }
private def civilHelper : Inventory.Facts := { (inventory "E2002-competent-authority"
    "Eine zuständige Behörde nimmt an der Aufnahme teil. Die gerichtliche Einreichung erfolgt vor Fristablauf.") with
  direct := some (submission 28 .authority) }
private def privateHelper : Inventory.Facts := { (inventory "E2002-private-help-insufficient"
    "Nur eine Privatperson wirkte bei der Aufnahme mit. Die Akte über andere mögliche fristwahrende Vorgänge ist vollständig.") with
  direct := some (submission 28 .privatePerson) }
private def omittedNothingFiled : Inventory.Facts := inventory "E1994-proven-no-timely-filing"
  "Wirkungsvoll gesetzte und abgelaufene Frist. Die vollständige Gerichtsakte enthält ausdrücklich keinen fristwahrenden Vorgang für diesen Erbteil."
private def incompleteDocket : Inventory.Facts := { (inventory "E1994-filing-record-open"
    "Frist ist abgelaufen. Die unvollständige Akte klärt nicht, ob H einen fristwahrenden Vorgang veranlasst hat.") with
  docketCompleteThroughDeadline := .unknown }
private def noRealClaim : Inventory.Facts := { (inventory "E1994-credible-but-nonexistent-claim"
    "G hat eine vermeintliche Nachlassforderung glaubhaft gemacht. Ihr tatsächlicher Nichtbestand ist später belegt. Der Beschluss ist im Übrigen wirksam.") with
  timeline := { (timeline "E1994-credible-but-nonexistent-claim" "Nach ordnungsgemäßer Glaubhaftmachung stellt sich die angebliche Forderung als nicht bestehend heraus.") with
    request := ⟨file "Antrag A" "G" "Forderung F" 9, "G", "Forderung F", .yes, .no⟩ } }
private def unusualDuration : Inventory.Facts := { (inventory "E1995-duration-outside-normative-range"
    "Die gerichtlich gesetzte Dauer liegt unter dem gesetzlichen Sollrahmen. Die Fristbestimmung bleibt im Übrigen rechtlich wirksam.") with
  timeline := { (timeline "E1995-duration-outside-normative-range" "Die Frist liegt außerhalb des gesetzlichen Sollrahmens. Ihre Wirksamkeit wurde gesondert positiv festgestellt.") with
    decision := { firstDecision with duration := .underOneMonth } } }
private def acceptanceLater : Inventory.Facts := { (inventory "E1995-acceptance-after-service"
    "Bestimmung bei t=11 und Zustellung bei t=13 liegen vor Annahme bei t=20. Nur der Kalenderbeleg von t=20 trägt die Grenze.") with
  timeline := { (timeline "E1995-acceptance-after-service" "Annahme erst nach der frühen Beschlusszustellung bei t=20.") with
    acceptance := .first 20 .yes,
    decision := { firstDecision with clock := ⟨some 20, some 40, .yes⟩ } } }
private def serviceAfterAcceptance : Inventory.Facts := { acceptanceLater with
  timeline := { acceptanceLater.timeline with
    matter := matter "E1995-service-after-acceptance" "Vor Annahme erlassener Beschluss wird erst nach Annahme bei t=20 wirksam zugestellt. Zustellung ist bei t=24.",
    decision := { firstDecision with served := .at 24, clock := ⟨some 24, some 46, .yes⟩ } } }
private def openAcceptance : Inventory.Facts := { omittedNothingFiled with
  timeline := { omittedNothingFiled.timeline with
    matter := matter "E1995-acceptance-not-yet-established" "Gerichtliche Bestimmung und Zustellung liegen vor, eine Annahme ist bis zum Bewertungszeitpunkt ausdrücklich nicht erfolgt.",
    acceptance := .noneThrough 100 .yes } }
private def extensionRequest : Timeline.Extension := ⟨file "Verlängerungsantrag" "H" "Beschluss A" 25,
  "Beschluss A", court.id, .absent, none, .no⟩
private def merelyApplied : Inventory.Facts := {
  omittedNothingFiled with
  timeline := { omittedNothingFiled.timeline with
    matter := matter "E1995-request-alone-does-not-extend" "H beantragt bei t=25 Verlängerung; eine Ermessensentscheidung ist ausdrücklich nicht erfolgt.",
    extension := some extensionRequest } }
private def grantedLater : Inventory.Facts := { merelyApplied with
  timeline := { merelyApplied.timeline with
    matter := matter "E1995-extension-actually-granted" "Gericht gewährt auf den rechtzeitigen Antrag eine wirksame Verlängerung auf die Grenze t=50.",
    extension := some { extensionRequest with granted := .at 32, newFirstAfter := some 50, grantedAndBoundCertified := .yes } }
  direct := some (submission 44) }
private def protectedCapacity : Inventory.Facts := { omittedNothingFiled with
  timeline := { omittedNothingFiled.timeline with
    matter := matter "E1997-capacity-protection-inventory" "Geprüfter Vertretungs-/Kapazitätsschutz nach § 210 setzt für die Inventarfrist eine Mindestgrenze bei t=60.",
    decision := { firstDecision with protection := { noProtection with capacity := .applies (some 60) .yes } } }
  direct := some (submission 45) }

private def secondary (deathTime start endTime : Tick) : SecondaryEstate := {
  deathOfHeir := .at deathTime
  succession := {
    context := ⟨"Erbfall Zweit", "Tod von H und Erbteil des N", "H", "Nachlass H", "N", deathTime, 100, .yes, .yes⟩
    grounds := [{
      id := "Gesetzlicher Grund"
      kind := .statutory
      directlyCalled := .yes
      knewDevolution := .at start
      knewBasis := .at start
      decedentLastDomicileOnlyAbroad := .no
      heirAbroadAtStart := .no
      stayAssessedAt := some start
      deadline := {
        appliesFrom := some start
        period := some .sixWeeks
        firstAfterRegularEnd := some endTime
        regularBoundaryEstablished := .yes
        forceMajeureProtection := .no
        incapacityProtection := .no } }]
    groundsClosed := .yes
    eventsClosed := .yes
    treasuryAsRecipient := .no }
  basisId := "Gesetzlicher Grund"
  succeedingHeirChecked := .yes }
private def successorFloor : Inventory.Facts := { omittedNothingFiled with
  timeline := { omittedNothingFiled.timeline with
    matter := matter "E1998-floor-from-successor-renunciation" "H stirbt bei t=24 vor Ablauf t=35. Die aus der Zweitakte berechnete Ausschlagungsfrist endet bei t=70.",
    decision := { firstDecision with protection := { noProtection with succession := .successor (secondary 24 26 70) } } } }

private def procedure (kind : EstateLiabilities.Administration.Measure) (t : Tick) (operative : Evidence := .yes) : Procedure :=
  ⟨⟨"Maßnahme M", "Nachlass N", kind, .at t, .yes, .yes, operative⟩, operative⟩
private def overruledByAdministration : Inventory.Facts := { omittedNothingFiled with
  timeline := { omittedNothingFiled.timeline with
    matter := matter "E2000-administration-invalidates-earlier-deadline" "Nachlassverwaltung wird bei t=24 vor Inventarfristablauf t=35 wirksam angeordnet.",
    separation := .occurred ⟨procedure .administration 24, none, .absent⟩ } }
private def noSettingDuring : Inventory.Facts := { overruledByAdministration with
  timeline := { overruledByAdministration.timeline with
    matter := matter "E2000-order-during-insolvency" "Bei Fristfestsetzung t=11 bestand seit t=8 schon ein eröffnetes Nachlassinsolvenzverfahren.",
    separation := .occurred ⟨procedure .estateInsolvency 8, none, {}⟩ } }
private def extensionBlockedBySeparation : Inventory.Facts := { overruledByAdministration with
  timeline := { overruledByAdministration.timeline with
    matter := matter "E2000-extension-after-invalidation" "H stellt bei t=18 einen rechtzeitigen Antrag. Bei t=24 wird Nachlassverwaltung angeordnet. Die vermeintliche Verlängerung bei t=31 betrifft damit eine inzwischen unwirksame Fristbestimmung."
    extension := some { extensionRequest with
      applied := file "Verlängerungsantrag" "H" "Beschluss A" 18
      granted := .at 31
      newFirstAfter := some 50
      grantedAndBoundCertified := .yes } } }
private def lateInsolvency : Inventory.Facts := { omittedNothingFiled with
  timeline := { omittedNothingFiled.timeline with
    matter := matter "E2000-later-opening-and-plan" "Inventarfrist war schon bei t=35 ohne fristwahrenden Vorgang abgelaufen. Eröffnung t=50 und wirksame Beendigung durch Insolvenzplan t=80 sind spätere Ereignisse.",
    separation := .occurred ⟨procedure .estateInsolvency 50 .no,
      some ⟨"Nachlass N", "Maßnahme M", .insolvencyPlan, .at 80, .yes⟩, {}⟩ } }

private def restoreCase (id description : String) : Restoration.Facts := {
  old := timeline id description
  request := file "Antrag neue Frist" "H" "Beschluss A" 45
  kind := .preventedFiling
  hinderedForThatReason := .yes
  withoutFault := .yes
  ordinaryExtensionJustified := .unknown
  obstacleRemoved := .at 40
  twoWeeks := ⟨some 40, some 56, .yes⟩
  protection := noProtection
  annualCap := ⟨some 35, some 90, .yes⟩
  hearing := ⟨"G", .at 47, .yes⟩ }
private def restored : Restoration.Facts := { (restoreCase "E1996-new-deadline-and-actual-hearing"
    "H war unverschuldet an der Inventarerrichtung gehindert, beantragt bei t=45 nach Wegfall bei t=40 eine neue Frist, G wird bei t=47 gehört. Das Gericht setzt bei t=49 eine neue Frist, Zustellung t=50.") with
  ruling := some ⟨"Antrag neue Frist", { firstDecision with
    id := "Beschluss B", request := "Antrag neue Frist", setAt := .at 49, served := .at 50,
    clock := ⟨some 50, some 76, .yes⟩ }, .yes⟩ }
private def restoredRoute : Inventory.Facts := { (inventory "E1996-new-deadline-and-actual-hearing"
    "Gericht erneuert zulässige Inventarfrist. H reicht das Inventar innerhalb der neuen Frist ein.") with
  timeline := restored.old
  restoration := some restored
  direct := some (submission 61) }
private def shortWindowMissed : Restoration.Facts := { (restoreCase "E1996-request-at-two-week-cutoff"
    "Ohne Schutz fällt die Antragstellung auf die erste Marke nach Ablauf der Zwewochenfrist.") with
  request := file "Antrag neue Frist" "H" "Beschluss A" 56 }
private def absoluteLimitMissed : Restoration.Facts := { (restoreCase "E1996-annual-limit-still-applies"
    "Die Zwewochenfrist ist rechtlich verlängert, doch der Antrag geht erst bei t=91 nach der Jahresgrenze ein.") with
  request := file "Antrag neue Frist" "H" "Beschluss A" 91
  protection := { noProtection with capacity := .applies (some 95) .yes } }
private def laterRequestProtected : Restoration.Facts := { (restoreCase "E1997-capacity-protection-two-weeks"
    "Der Antrag ist nach dem regulären Ablauf von zwei Wochen eingegangen, aber vor der durch § 210 bestimmten Grenze sowie vor der eigenständigen Jahresgrenze.") with
  request := file "Antrag neue Frist" "H" "Beschluss A" 60
  protection := { noProtection with capacity := .applies (some 68) .yes } }
private def inheritedTwoWeeks : Restoration.Facts := { (restoreCase "E1998-successor-floor-two-weeks"
    "H stirbt bei t=48 vor Ablauf der Zwewochenfrist bei t=56. Der für seine Erbschaft maßgebliche Ausschlagungsfristablauf ist bei t=78. Der nach dem Rechteübergang bei t=70 zur Vertretung dieser Akte Ermächtigte stellt den Antrag wirksam.") with
  request := file "Antrag neue Frist" "H" "Beschluss A" 70
  protection := { noProtection with succession := .successor (secondary 48 50 78) } }
private def preventedExtension : Restoration.Facts := { (restoreCase "E1996-justified-extension-application-prevented"
    "Unverschuldet wurde gerade der nach den Umständen gerechtfertigte Verlängerungsantrag verhindert.") with
  kind := .preventedJustifiedExtension, ordinaryExtensionJustified := .yes }
private def preventedTwoWeeks : Restoration.Facts := { (restoreCase "E1996-prior-two-week-window-prevented"
    "Ein gesondert belegtes Hindernis verhinderte unverschuldet die rechtzeitige Einhaltung der früheren Zwewochenfrist. Nach seinem Wegfall wird der Antrag rechtzeitig gestellt.") with
  kind := .preventedTwoWeekApplication }
private def blamedObstacle : Restoration.Facts := { (restoreCase "E1996-culpable-missing"
    "Das Hindernis zur Inventarerrichtung beruhte auf eigenem Verschulden des Erben.") with withoutFault := .no }

private def noticeFamily : Notice.Facts := {
  timeline := timeline "E1999-court-family-notice" "Der Erbe steht unter Vormundschaft. Das zuständige Familiengericht erhält die Mitteilung.",
  parentalCustody := .no, underGuardianship := .yes, careAssignmentCoversEstate := .no,
  notification := some ⟨.family, "Beschluss A", "Familiengericht X", .at 15, .yes⟩ }
private def noticeCare : Notice.Facts := {
  timeline := timeline "E1999-court-care-notice" "Nachlassangelegenheit fällt in den bestätigten Aufgabenkreis des Betreuers. Das Betreuungsgericht erhält die Mitteilung.",
  parentalCustody := .no, underGuardianship := .no, careAssignmentCoversEstate := .yes,
  notification := some ⟨.care, "Beschluss A", "Betreuungsgericht X", .at 15, .yes⟩ }
private def noticeOutsideCare : Notice.Facts := { noticeCare with
  timeline := timeline "E1999-care-does-not-cover-estate" "Betreuungsaufgabe erfasst keine Nachlassangelegenheiten.",
  careAssignmentCoversEstate := .no }

private def official : Inventory.OfficialRecording := {
  application := file "Amtliche Aufnahme beantragt" "H" book.id 25
  commissioned := .at 36
  commissionedBy := court.id
  notary := "Notar N"
  courtCommissionValid := .yes
  recorded := .at 41
  actuallyRecordedThisBook := .yes
  informationRequested := .at 37
  informationNecessary := .yes
  fileByNotary := some (file "Amtliches Inventar" "Notar N" book.id 47) }
private def officialEarly : Inventory.Facts := { (inventory "E2003-request-before-notary-files"
    "Der amtliche Antrag ging bei t=25 ein. Gerichtliche Beauftragung, Aufnahme und notarielle Einreichung erfolgen erst nach der ursprünglichen Fristgrenze t=35.") with official := some official }
private def noCommissionYet : Inventory.Facts := { (inventory "E2003-request-alone-preserves"
    "Die amtliche Aufnahme wurde wirksam und rechtzeitig beantragt. Ein Notar ist ausdrücklich noch nicht beauftragt worden.") with
  official := some { official with commissioned := .absent, recorded := .absent, fileByNotary := none } }
private def earlyDespiteOpenEnd : Inventory.Facts := { noCommissionYet with
  timeline := { noCommissionYet.timeline with
    matter := matter "E2003-request-before-regular-end" "Der wirksame Antrag ging bei t=25 vor dem regulären Ablauf t=35 ein. Eine spätere Verlängerung oder Schutzwirkung ist noch unklar."
    extensionHistoryClosed := .unknown } }
private def adopted : Inventory.Facts := { (inventory "E2004-earlier-inventory-adopted"
    "Ein vormals von einem anderen Berechtigten aufgenommenes geeignetes Inventar liegt seit t=21 beim Gericht. H übernimmt es durch eindeutige Erklärung bei t=29.") with
  adopt := some ⟨file "Bezugnahme E" "H" book.id 29, .at 21, .yes, .yes, .yes⟩ }
private def adoptedTooSoon : Inventory.Facts := { (inventory "E2004-no-existing-inventory-at-reference"
    "H erklärt die Bezugnahme bei t=24, das bezeichnete Inventar kommt erst bei t=27 beim Nachlassgericht an.") with
  adopt := some ⟨file "Bezugnahme E" "H" book.id 24, .at 27, .yes, .yes, .yes⟩ }
private def wrongValuation : Inventory.Facts := { (inventory "E2001-description-required-and-value-missing"
    "Angegeben sind die am Erbfall vorhandenen Gegenstände und Verbindlichkeiten. Eine erforderliche Beschreibung und der Wert eines Gegenstands fehlen.") with
  book := { book with items := [{ asset with descriptionGiven := .no, valueGiven := .no }, listedDebt] } }

private def missingAssetInventory (id description : String) : Inventory.Facts := { (inventory id description) with
  book := { book with items := [listedDebt], allAssetsListed := .no }, direct := some (submission 28) }
private def omittedIntentionally : Misconduct.Facts := {
  inventory := missingAssetInventory "E2005-intentional-substantial-omission"
    "H führt absichtlich eine erhebliche fehlende Angabe zu einem beim Erbfall vorhandenen Grundstück herbei. Die rechtzeitige Einreichung bleibt belegt."
  completedInventoryForContentReview := .yes
  omission := some ⟨"Grundstück X", .yes, .yes, .at 18, .yes, .yes⟩
  misconductInvestigationComplete := .yes }
private def honestOmission : Misconduct.Facts := { omittedIntentionally with
  inventory := missingAssetInventory "E2005-honest-incomplete-inventory" "Inventar ist anhand der vollständig geprüften Akte ohne Absicht unvollständig. Behörde setzt eine Ergänzungsfrist tatsächlich fest.",
  omission := some ⟨"Grundstück X", .yes, .yes, .at 18, .yes, .no⟩,
  supplementOrder := some ⟨book.id, "Ergänzungsbeschluss", court.id, .at 51, .yes⟩ }
private def falseDebt : Misconduct.Facts := {
  inventory := inventory "E2005-false-debt-to-harm-creditors" "Bewirkte Aufnahme einer nachweislich nicht bestehenden Nachlassverbindlichkeit in Benachteiligungsabsicht."
  completedInventoryForContentReview := .yes
  falseDebt := some ⟨"Schuld F", .no, .at 19, .yes⟩
  misconductInvestigationComplete := .yes }
private def falseDebtWithoutIntent : Misconduct.Facts := { falseDebt with
  inventory := inventory "E2005-false-debt-without-intention" "Fälschlich aufgenommene Verbindlichkeit ohne festgestellte Absicht, Nachlassgläubiger zu benachteiligen.",
  falseDebt := some ⟨"Schuld F", .no, .at 19, .no⟩ }
private def refusedInformation : Misconduct.Facts := {
  inventory := { (inventory "E2005-official-information-refused" "Erforderliche Auskunft zur amtlichen Aufnahme wurde angefordert und von H ausdrücklich verweigert.") with official := some official }
  informationMisconduct := some ⟨.refusal, .at 39, .unknown, .unknown⟩
  misconductInvestigationComplete := .yes }
private def intentionallyDelayed : Misconduct.Facts := { refusedInformation with
  inventory := { (inventory "E2005-intentional-substantial-information-delay" "Erforderliche Auskunft wurde vom Erben nach angeforderter amtlicher Aufnahme absichtlich in erheblichem Umfang verzögert.") with
    official := some { official with recorded := .at 70, fileByNotary := some (file "Amtliches Inventar" "Notar N" book.id 75) } },
  informationMisconduct := some ⟨.intentionallyDelayed, .at 68, .yes, .yes⟩ }

private def claim (party : String := "G") : Claim := ⟨⟨"Forderung F", "Nachlass N", "H", party, .decedent, .yes⟩, "Anteil 1", .general, .yes⟩
private def oathCase (id description : String) : Assurance.Facts := {
  matter := matter id description
  book := book.id
  creditor := claim "G"
  requested := file "Verlangen" "G" book.id 20
  demandKindVerified := .yes
  otherDeclarationsClosed := .yes }
private def sworn : Assurance.Statement := ⟨"Versicherung V", book.id, "H", .at 40, .yes, .yes⟩
private def oathProvided : Assurance.Facts := { (oathCase "E2006-oath-and-prior-supplement"
    "Nachlassgläubiger verlangt die Versicherung. H ergänzt das Inventar bei t=30 und versichert bei t=40 zu Protokoll nach bestem Wissen und Können.") with
  declaration := some sworn, supplemented := .at 30, legitimateSupplement := .yes }
private def oathRefused : Assurance.Facts := { (oathCase "E2006-refusal-only-to-applicant"
    "H verweigert bei t=31 dem antragstellenden G gegenüber die nach Gesetz verlangte eidesstattliche Versicherung.") with
  refused := .at 31, identifiedAsRefusal := .yes }
private def twoAbsences : Assurance.Facts := { (oathCase "E2006-both-hearings-missed"
    "H fehlt in beiden Terminen. Der zweite wurde auf Antrag des G wirksam bestimmt. Für das erneute Nichterscheinen gibt es keinen genügenden Entschuldigungsgrund.") with
  first := some ⟨"Termin 1", "G", .yes, some 30, .no, .unknown⟩
  second := some ⟨"Termin 2", "G", .yes, some 45, .no, .no⟩
  secondWasOnCreditorRequest := .yes }
private def secondExcused : Assurance.Facts := { twoAbsences with
  matter := matter "E2006-second-hearing-excused" "Das erneute Nichterscheinen ist nach gesonderter Feststellung genügend entschuldigt.",
  second := some ⟨"Termin 2", "G", .yes, some 45, .no, .yes⟩ }
private def noSecondRecord : Assurance.Facts := { twoAbsences with
  matter := matter "E2006-no-second-hearing-record" "Nur das erste Nichterscheinen ist belegt. Ob ein neuer Termin beantragt und bestimmt wurde, bleibt offen.",
  second := none, secondWasOnCreditorRequest := .unknown }
private def oathRepeat : Assurance.Facts := { (oathCase "E2006-repeat-for-another-creditor"
    "Nach abgegebener Versicherung bei t=40 verlangt der andere Nachlassgläubiger K Wiederholung. Für spätere Kenntnis weiterer Nachlassgegenstände bestehen konkrete Gründe.") with
  creditor := claim "K", requested := file "Wiederholungsverlangen" "K" book.id 70,
  repetition := some ⟨sworn, .yes, .yes, some 54⟩ }
private def oathRepeatWithoutReason : Assurance.Facts := { oathRepeat with
  matter := matter "E2006-repeat-no-new-knowledge-ground" "Es gibt keinen Grund für die Annahme nachträglicher Kenntnis weiterer Gegenstände.",
  repetition := some ⟨sworn, .no, .no, none⟩ }
private def oathBeforeAbsences : Assurance.Facts := { twoAbsences with
  matter := matter "E2006-oath-discharged-before-absence" "Der Erbe hatte das Verlangen bereits durch die gerichtliche Versicherung bei t=25 erfüllt, bevor er zu beiden Terminen fernblieb."
  declaration := some { sworn with executed := .at 25 } }
private def repeatBasedOnFutureKnowledge : Assurance.Facts := { oathRepeat with
  matter := matter "E2006-repeat-earlier-than-alleged-knowledge" "Der Gläubiger beruft sich beim erneuten Verlangen bei t=70 einzig auf einen etwaigen späteren Kenntniserwerb bei t=78."
  repetition := some ⟨sworn, .yes, .yes, some 78⟩ }
private def repeatedAndRefused : Assurance.Facts := { oathRepeat with
  matter := matter "E2006-earlier-oath-does-not-discharge-repeat" "Die erste Versicherung bei t=40 beseitigt das bei t=70 rechtmäßig begründete Wiederholungsverlangen nicht. Die erneute Versicherung fehlt und wurde bei t=80 verweigert."
  declaration := some sworn
  refused := .at 80
  identifiedAsRefusal := .yes }
private def absenceWithOpenDocket : Assurance.Facts := { twoAbsences with
  matter := matter "E2006-absence-current-declaration-open" "Beide Termine wurden versäumt. Die Akte zum Stand der Versicherung vor dem zweiten Termin ist unvollständig."
  otherDeclarationsClosed := .no }

private def separateShares : ShareLiability.Facts := ⟨matter "E2007-two-shares"
  "H ist aus zwei selbständigen Berufungsgründen zu mehreren Erbteilen berufen.", "Anteil 2", .yes, .independent, .unknown⟩
private def equallyBurdenedAccretion : ShareLiability.Facts := ⟨matter "E2007-accretion-equally-burdened"
  "Die Erbteile sind durch Anwachsung verbunden und gleich beschwert.", "Anteil 2", .yes, .accretion, .no⟩
private def differentlyBurdened : ShareLiability.Facts := ⟨matter "E2007-section-1935-different-burdens"
  "Bei Anteilserhöhung nach § 1935 tragen die bezeichneten Erbteile nachgewiesenermaßen unterschiedliche Beschwerungen.",
  "Anteil 2", .yes, .increase1935, .yes⟩
private def secondShareNotPreserved : Inventory.Facts := { voluntaryFile with
  timeline := { voluntaryFile.timeline with
    matter := { (matter "E2007-filing-does-not-carry-over" "Die einzige rechtzeitige Einreichung galt dem ersten Erbteil. Für den unabhängig geprüften zweiten Erbteil liegt kein fristwahrender Vorgang vor.") with share := "Anteil 2" },
    request := ⟨file "Antrag A" "G" "Forderung F" 9 "Anteil 2", "G", "Forderung F", .yes, .yes⟩,
    decision := { firstDecision with share := "Anteil 2" } } }

private def secondShareCase : PackageCase :=
  let localInventory := secondShareNotPreserved.toPackageCase
  let m := secondShareNotPreserved.timeline.matter
  let shares : ShareLiability.Facts := ⟨m, "Anteil 1", .yes, .independent, .unknown⟩
  packageCase m.context (shares.findings ++ localInventory.findings) localInventory.issues

def cases : List PackageCase :=
  [voluntaryFile, civilHelper, privateHelper, omittedNothingFiled, incompleteDocket, noRealClaim, unusualDuration,
    acceptanceLater, serviceAfterAcceptance, openAcceptance, merelyApplied, grantedLater, protectedCapacity, successorFloor,
    overruledByAdministration, noSettingDuring, extensionBlockedBySeparation, lateInsolvency, restoredRoute, officialEarly,
    noCommissionYet, earlyDespiteOpenEnd, adopted,
    adoptedTooSoon, wrongValuation].map Inventory.Facts.toPackageCase ++
  [shortWindowMissed, absoluteLimitMissed, laterRequestProtected, inheritedTwoWeeks, preventedExtension, preventedTwoWeeks,
    blamedObstacle].map (fun r => packageCase r.old.matter.context r.findings) ++
  [noticeFamily, noticeCare, noticeOutsideCare].map (fun n => packageCase n.timeline.matter.context n.findings) ++
  [omittedIntentionally, honestOmission, falseDebt, falseDebtWithoutIntent, refusedInformation,
    intentionallyDelayed].map Misconduct.Facts.toPackageCase ++
  [oathProvided, oathRefused, twoAbsences, secondExcused, noSecondRecord, oathRepeat, oathRepeatWithoutReason,
    oathBeforeAbsences, repeatBasedOnFutureKnowledge, repeatedAndRefused, absenceWithOpenDocket].map Assurance.Facts.toPackageCase ++
  [separateShares, equallyBurdenedAccretion, differentlyBurdened].map ShareLiability.Facts.toPackageCase ++
  [secondShareCase]

end Examples
private def supported (findings : List (Branch String)) (id : String) : Bool :=
  findings.any (fun b => b.id == id && b.guard.established)

private def refuted (findings : List (Branch String)) (id : String) : Bool :=
  findings.any (fun b => b.id == id && b.guard.established false)

private def openBy (findings : List (Branch String)) (id : String) : Bool :=
  findings.any (fun b => b.id == id && !b.guard.established && !b.guard.established false)

private def supportedAt (findings : List (Branch String)) (id : String) (t : Tick) : Bool :=
  findings.any (fun b => b.id == id && b.supported && b.eventAt == some t)

open Examples in
set_option maxRecDepth 8192 in
theorem settingAndLapseChecked :
    supported voluntaryFile.findings "heir-may-submit-inventory" = true ∧
    supportedAt voluntaryFile.findings "heir-inventory-submission-observed" 28 = true ∧
    supported voluntaryFile.findings "creditor-makes-claim-credible" = true ∧
    supported voluntaryFile.findings "probate-court-must-set-inventory-deadline" = true ∧
    refuted voluntaryFile.findings "unrestricted-liability-for-share-by-expiry" = true ∧
    supportedAt omittedNothingFiled.findings "unrestricted-liability-for-share-by-expiry" 35 = true ∧
    openBy incompleteDocket.findings "unrestricted-liability-for-share-by-expiry" = true ∧
    supported noRealClaim.findings "unfounded-claim-does-not-invalidate-inventory-order" = true ∧
    supported unusualDuration.findings "inventory-deadline-order-effective" = true ∧
    refuted unusualDuration.findings "deadline-within-ordinary-duration" = true := by decide

open Examples in
set_option maxRecDepth 8192 in
theorem commencementAndProtectionChecked :
    voluntaryFile.timeline.start = some 13 ∧
    acceptanceLater.timeline.start = some 20 ∧
    serviceAfterAcceptance.timeline.start = some 24 ∧
    openAcceptance.timeline.start = none ∧
    supported openAcceptance.findings "start-must-await-acceptance" = true ∧
    supported merelyApplied.findings "probate-court-may-extend-inventory-deadline" = true ∧
    refuted merelyApplied.findings "inventory-deadline-extension-granted" = true ∧
    merelyApplied.definitiveDeadline = some 35 ∧ grantedLater.definitiveDeadline = some 50 ∧
    supportedAt grantedLater.findings "inventory-deadline-extension-granted" 32 = true ∧
    supportedAt protectedCapacity.findings "capacity-protection-of-deadline" 60 = true ∧
    successorFloor.definitiveDeadline = some 70 ∧
    supportedAt successorFloor.findings "renunciation-period-of-heirs-estate-sets-floor" 70 = true := by decide

open Examples in
set_option maxRecDepth 8192 in
theorem restorationChecked :
    supported restored.findings "new-inventory-deadline-required" = true ∧
    supportedAt restored.findings "original-creditor-heard" 47 = true ∧
    supportedAt restored.findings "renewed-inventory-deadline-determined" 49 = true ∧
    restoredRoute.definitiveDeadline = some 76 ∧
    supported restoredRoute.findings "inventory-frist-preserved" = true ∧
    refuted shortWindowMissed.findings "application-for-new-inventory-deadline-timely" = true ∧
    refuted absoluteLimitMissed.findings "application-for-new-inventory-deadline-timely" = true ∧
    supported laterRequestProtected.findings "application-for-new-inventory-deadline-timely" = true ∧
    laterRequestProtected.shortBoundary = some 68 ∧ inheritedTwoWeeks.shortBoundary = some 78 ∧
    supported inheritedTwoWeeks.findings "application-for-new-inventory-deadline-timely" = true ∧
    supported preventedExtension.findings "new-inventory-deadline-required" = true ∧
    supported preventedTwoWeeks.findings "new-inventory-deadline-required" = true ∧
    refuted blamedObstacle.findings "new-inventory-deadline-required" = true := by decide

open Examples in
set_option maxRecDepth 8192 in
theorem notificationsAndSeparationChecked :
    supported noticeFamily.findings "inventory-order-notice-to-family-court" = true ∧
    supportedAt noticeFamily.findings "special-court-notification-observed" 15 = true ∧
    supported noticeCare.findings "inventory-order-notice-to-care-court" = true ∧
    refuted noticeCare.findings "inventory-order-notice-to-family-court" = true ∧
    refuted noticeOutsideCare.findings "inventory-order-notice-to-care-court" = true ∧
    supportedAt overruledByAdministration.findings "inventory-deadline-order-invalidated" 24 = true ∧
    refuted overruledByAdministration.findings "unrestricted-liability-for-share-by-expiry" = true ∧
    supported noSettingDuring.findings "inventory-deadline-cannot-be-set-during-separation" = true ∧
    refuted noSettingDuring.findings "inventory-deadline-order-effective" = true ∧
    refuted extensionBlockedBySeparation.findings "inventory-deadline-extension-granted" = true ∧
    refuted extensionBlockedBySeparation.findings "unrestricted-liability-for-share-by-expiry" = true ∧
    supportedAt lateInsolvency.findings "unrestricted-liability-for-share-by-expiry" 35 = true ∧
    supported lateInsolvency.findings "inventory-unneeded-after-particular-insolvency-end" = true := by decide

open Examples in
set_option maxRecDepth 8192 in
theorem inventoryPathsChecked :
    supported voluntaryFile.findings "inventory-contains-all-estate-at-death" = true ∧
    supported voluntaryFile.findings "inventory-descriptions-and-values-complete" = true ∧
    refuted wrongValuation.findings "inventory-descriptions-and-values-complete" = true ∧
    supported civilHelper.findings "competent-assistance-at-inventory" = true ∧
    refuted privateHelper.findings "competent-assistance-at-inventory" = true ∧
    supportedAt officialEarly.findings "official-inventory-notary-commissioned" 36 = true ∧
    supportedAt officialEarly.findings "official-inventory-application-preserves-time" 25 = true ∧
    supported officialEarly.findings "official-inventory-information-required" = true ∧
    supported officialEarly.findings "notary-must-submit-official-inventory" = true ∧
    supportedAt officialEarly.findings "notarial-inventory-submission-observed" 47 = true ∧
    supported noCommissionYet.findings "official-inventory-application-preserves-time" = true ∧
    earlyDespiteOpenEnd.definitiveDeadline = none ∧
    supported earlyDespiteOpenEnd.findings "official-inventory-application-preserves-time" = true ∧
    supported adopted.findings "existing-inventory-counts-as-filed" = true ∧
    refuted adoptedTooSoon.findings "existing-inventory-counts-as-filed" = true := by decide

open Examples in
set_option maxRecDepth 8192 in
theorem inventoryMisconductChecked :
    supported omittedIntentionally.findings "unrestricted-share-liability-for-intentional-omission" = true ∧
    refuted omittedIntentionally.inventory.findings "unrestricted-liability-for-share-by-expiry" = true ∧
    refuted honestOmission.findings "unrestricted-share-liability-for-intentional-omission" = true ∧
    supported honestOmission.findings "corrective-inventory-deadline-may-be-set" = true ∧
    supportedAt honestOmission.findings "corrective-inventory-deadline-ordered" 51 = true ∧
    supported falseDebt.findings "unrestricted-share-liability-for-invented-debt" = true ∧
    refuted falseDebtWithoutIntent.findings "unrestricted-share-liability-for-invented-debt" = true ∧
    supported refusedInformation.findings "unrestricted-share-liability-for-withheld-inventory-information" = true ∧
    supported intentionallyDelayed.findings "unrestricted-share-liability-for-withheld-inventory-information" = true := by decide

open Examples in
theorem assuranceChecked :
    supported oathProvided.findings "sworn-inventory-statement-required" = true ∧
    supportedAt oathProvided.findings "inventory-supplement-before-assurance" 30 = true ∧
    supportedAt oathProvided.findings "sworn-inventory-statement-observed" 40 = true ∧
    supportedAt oathRefused.findings "liability-to-requesting-creditor-for-refusal" 31 = true ∧
    supportedAt twoAbsences.findings "liability-to-requesting-creditor-for-two-absences" 45 = true ∧
    refuted secondExcused.findings "liability-to-requesting-creditor-for-two-absences" = true ∧
    openBy noSecondRecord.findings "liability-to-requesting-creditor-for-two-absences" = true ∧
    supported oathRepeat.findings "repeat-sworn-inventory-statement-permitted" = true ∧
    refuted oathRepeatWithoutReason.findings "repeat-sworn-inventory-statement-permitted" = true ∧
    refuted oathBeforeAbsences.findings "liability-to-requesting-creditor-for-two-absences" = true ∧
    refuted repeatBasedOnFutureKnowledge.findings "repeat-sworn-inventory-statement-permitted" = true ∧
    supportedAt repeatedAndRefused.findings "liability-to-requesting-creditor-for-refusal" 80 = true ∧
    openBy absenceWithOpenDocket.findings "liability-to-requesting-creditor-for-two-absences" = true := by decide

open Examples in
set_option maxRecDepth 8192 in
theorem liabilityScopeChecked :
    supported separateShares.findings "separate-estate-debt-liability-by-share" = true ∧
    refuted equallyBurdenedAccretion.findings "separate-estate-debt-liability-by-share" = true ∧
    supported differentlyBurdened.findings "differently-burdened-accretion-or-increase-treated-separately" = true ∧
    supported secondShareCase.findings "separate-estate-debt-liability-by-share" = true ∧
    supported voluntaryFile.findings "inventory-frist-preserved" = true ∧
    refuted secondShareNotPreserved.findings "inventory-frist-preserved" = true ∧
    supported secondShareNotPreserved.findings "unrestricted-liability-for-share-by-expiry" = true := by decide

def package : Package :=
  ⟨"estate-inventory", "BGB §§ 1993–2007 – Nachlassinventar und Inventarfrist", Examples.cases⟩

end GermanLegalLean.BGB.EstateInventory
