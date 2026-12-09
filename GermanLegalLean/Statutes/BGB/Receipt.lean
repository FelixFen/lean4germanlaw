import GermanLegalLean.Statutes.BGB.Package
import GermanLegalLean.Statutes.BGB.Capacity

namespace GermanLegalLean.BGB.Receipt

private def sAbsence := "bgb.130.1.1.absence-and-receipt"
private def sCountermand := "bgb.130.1.2.countermand"
private def sCopy := "bgb.130.2.1.certified-copy"
private def sChange := "bgb.130.3.1.subsequent-incapacity"
private def sAgency := "bgb.130.4.1.agency"
private def sIncapable := "bgb.131.1.1.recipient-incapacity"
private def sLimited := "bgb.131.2.1.recipient-limited"
private def sException := "bgb.131.2.2.recipient-exception"

inductive Recipient where
  | capable | incapable | limited | agency | unknown | disputed
  deriving BEq, DecidableEq, Repr

inductive Target where
  | addressee | representative
  deriving BEq, DecidableEq, Repr

inductive Medium where
  | declaration | certifiedCopy
  deriving BEq, DecidableEq, Repr

/-- Zeitpunkt eines Zugangswegs für die konkrete Erklärung. Kenntnis und gewöhnliche
    Kenntnismöglichkeit sind Feststellungen für diesen Weg und diesen Zeitpunkt. -/
structure Delivery where
  time : Tick
  target : Target := .addressee
  medium : Medium := .declaration
  knownContents : Evidence := .unknown
  reachedControl : Evidence := .unknown
  ordinaryKnowledgePossible : Evidence := .unknown
  certifiedOriginalCopy : Evidence := .unknown
  deriving Repr

/-- Der für die konkrete Erklärung rechtlich hinreichende Widerrufszugang ist eine
    gesonderte Feststellung. Ein Widerruf ist eine eigene Erklärung. -/
structure Countermand where
  time : Tick
  legallyReached : Evidence := .unknown
  deriving Repr

def Countermand.timely (notice : Countermand) (t : Tick) : Guard := .all [
  .check s!"Widerrufszugang t={notice.time} vor oder bei Zugang t={t}" (notice.time ≤ t),
  .fact s!"Für diese Erklärung hinreichender Widerrufszugang bei t={notice.time}"
    notice.legallyReached [sCountermand]]

inductive ChangeKind where
  | death | incapacity
  deriving BEq, DecidableEq, Repr

structure DeclarantChange where
  time : Tick
  kind : ChangeKind
  occurred : Evidence := .unknown
  deriving Repr

/-- Eine Empfangssituation mit feststehender Empfangsrolle für die betrachtete
    Chronologie. Identische Zeitwerte bezeichnen gleichzeitige Ereignisse. -/
structure Case where
  id : String
  description : String
  declaration : String
  addressee : String
  madeAt : Tick
  asOf : Tick
  applicableText : Evidence := .unknown
  addressedDeclaration : Evidence := .unknown
  declarationMade : Evidence := .unknown
  inAbsence : Evidence := .unknown
  recipient : Recipient := .unknown
  representativeAuthorized : Evidence := .unknown
  solelyLegalAdvantage : Evidence := .unknown
  representativeConsent : Evidence := .unknown
  consentAt : Option Tick := none
  notariallyRecorded : Evidence := .unknown
  publiclyAuthenticated : Evidence := .unknown
  deliveries : List Delivery := []
  deliveryHistoryClosed : Evidence := .unknown
  countermands : List Countermand := []
  countermandHistoryClosed : Evidence := .unknown
  changes : List DeclarantChange := []
  deriving Repr

inductive AccessRoute where
  | ordinary | publicAgency | incapableRepresentative | limitedRepresentative
  | limitedAdvantage | limitedConsent
  deriving BEq, DecidableEq, Repr

def AccessRoute.all : List AccessRoute := [
  .ordinary, .publicAgency, .incapableRepresentative, .limitedRepresentative,
  .limitedAdvantage, .limitedConsent]

def AccessRoute.key : AccessRoute → String
  | .ordinary => "ordinary"
  | .publicAgency => "agency"
  | .incapableRepresentative => "incapable-representative"
  | .limitedRepresentative => "limited-representative"
  | .limitedAdvantage => "limited-advantage"
  | .limitedConsent => "limited-consent"

def AccessRoute.label : AccessRoute → String
  | .ordinary => "beim voll geschäftsfähigen Erklärungsempfänger"
  | .publicAgency => "bei der empfangszuständigen Behörde"
  | .incapableRepresentative => "beim gesetzlichen Vertreter des Geschäftsunfähigen"
  | .limitedRepresentative => "beim gesetzlichen Vertreter des beschränkt Geschäftsfähigen"
  | .limitedAdvantage => "beim beschränkt Geschäftsfähigen aufgrund lediglich rechtlichen Vorteils"
  | .limitedConsent => "beim beschränkt Geschäftsfähigen aufgrund früherer Einwilligung"

def AccessRoute.sources : AccessRoute → List String
  | .ordinary => [sAbsence]
  | .publicAgency => [sAbsence, sAgency]
  | .incapableRepresentative => [sAbsence, sIncapable]
  | .limitedRepresentative => [sAbsence, sIncapable, sLimited]
  | .limitedAdvantage | .limitedConsent => [sAbsence, sLimited, sException]

inductive Outcome where
  | eligibleAccess (route : AccessRoute) (medium : Medium)
  | accessPrevented (route : AccessRoute)
  | personalAccessInsufficient
  | agencyCovered
  | declarantChangeImmaterial (kind : ChangeKind)
  | effectiveBy | effectiveFirstAt | noEffectBy
  deriving Repr

def Outcome.render : Outcome → String
  | .eligibleAccess route medium =>
    let channel := match medium with
      | .declaration => "Erklärung"
      | .certifiedCopy => "Öffentlich beglaubigte Urschriftabschrift"
    s!"{channel}: wirksamkeitsbegründender Zugangsweg {route.label}"
  | .accessPrevented route =>
    s!"Früherer oder gleichzeitiger Widerruf verhindert das Wirksamwerden über den Empfangsweg {route.label}"
  | .personalAccessInsufficient => "Der persönliche Empfang genügt für diesen Zugangsweg nicht"
  | .agencyCovered => "Die Zugangsvorschriften erfassen die Erklärung gegenüber der Behörde"
  | .declarantChangeImmaterial .death => "Tod nach Abgabe ist für das Wirksamwerden ohne Einfluss"
  | .declarantChangeImmaterial .incapacity => "Geschäftsunfähigkeit nach Abgabe ist für das Wirksamwerden ohne Einfluss"
  | .effectiveBy => "Aus Zugangssicht wirksam spätestens zu diesem Zeitpunkt"
  | .effectiveFirstAt => "Wirksamkeitsbeginn aus Zugangssicht zu diesem Zeitpunkt belegt"
  | .noEffectBy => "Bis zum Bezugspunkt kein Wirksamwerden über die geprüften Zugangswege"

namespace Case

def base (c : Case) : Guard := .all [
  .fact "Zeitliche Anwendbarkeit der ausgewerteten §§ 130–131 BGB" c.applicableText,
  .check "Erklärung und Adressat eindeutig bezeichnet" (!c.declaration.isEmpty && !c.addressee.isEmpty),
  .fact s!"Erklärung {c.declaration} ist gegenüber {c.addressee} abzugeben" c.addressedDeclaration [sAbsence],
  .fact s!"Erklärung {c.declaration} abgegeben bei t={c.madeAt}" c.declarationMade [sAbsence],
  .check "Abgabe bis zum Bezugspunkt" (c.madeAt ≤ c.asOf),
  .check "Erfasste Zustellbeobachtungen liegen ab Abgabe der Erklärung"
    (c.deliveries.all fun d => c.madeAt ≤ d.time)]

def recipientIs (c : Case) (expected : Recipient) (refs : List String) : Guard :=
  let label := s!"Empfangsrolle von {c.addressee} im untersuchten Zeitverlauf: {reprStr expected}"
  .fact label (match c.recipient with
    | .unknown => .unknown
    | .disputed => .disputed
    | actual => if actual == expected then .yes else .no) refs

def absence (c : Case) : Guard :=
  .fact "Abgabe unter Abwesenden" c.inAbsence [sAbsence, sCountermand]

def omittedCountermand (c : Case) : Guard := .all [
  .deny (.fact "Widerrufsverlauf bis zum Bezugspunkt vollständig erfasst"
    c.countermandHistoryClosed [sCountermand]),
  .fact "Weiterer zugangsrechtlich hinreichender Widerruf" .unknown [sCountermand]]

def timelyCountermand (c : Case) (t : Tick) : Guard := .all [c.absence,
  .any (c.omittedCountermand :: c.countermands.map (·.timely t))]

def advantageousReceipt (c : Case) : Guard :=
  .fact "Die Erklärung bringt dem beschränkt geschäftsfähigen Adressaten lediglich einen rechtlichen Vorteil"
    c.solelyLegalAdvantage [sException]

def consentBeforeReceipt (c : Case) (t : Tick) : Guard := .all [
  .fact "Wirksame Einwilligung des gesetzlichen Vertreters in den Empfang dieser Erklärung"
    c.representativeConsent [sException],
  match c.consentAt with
  | some time => .check s!"Einwilligung bei t={time} vor Zugang bei t={t}" (time < t)
  | none => .fact s!"Zeitpunkt der Einwilligung vor Zugang bei t={t} festgestellt" .unknown [sException]]

def route (c : Case) (d : Delivery) (path : AccessRoute) : Guard :=
  let direct := Guard.check "Empfang bei der adressierten Person oder Behörde" (d.target == .addressee)
  let representative := Guard.all [
    .check "Empfang bei einer als gesetzlicher Vertreter erfassten Person" (d.target == .representative),
    .fact "Empfänger ist für diese Erklärung gesetzlich empfangsvertretungsbefugt"
      c.representativeAuthorized [sIncapable, sLimited]]
  let ordinaryChannel := match d.medium with
    | .declaration => c.absence
    | .certifiedCopy => Guard.top
  match path with
  | .ordinary => .all [direct, c.recipientIs .capable [sAbsence], ordinaryChannel]
  | .publicAgency => .all [direct, c.recipientIs .agency [sAgency], ordinaryChannel]
  | .incapableRepresentative => .all [representative, c.recipientIs .incapable [sIncapable]]
  | .limitedRepresentative => .all [representative, c.recipientIs .limited [sLimited]]
  | .limitedAdvantage => .all [direct, c.recipientIs .limited [sLimited], c.advantageousReceipt]
  | .limitedConsent => .all [direct, c.recipientIs .limited [sLimited], c.consentBeforeReceipt d.time]

def certifiedCopy (c : Case) (d : Delivery) : Guard := .all [
  .any [c.absence, .fact "Reichweite des § 130 Abs. 2 bei Abgabe unter Anwesenden geklärt"
    .unknown [sCopy]],
  .any [.fact "Urschrift notariell beurkundet" c.notariallyRecorded [sCopy],
    .fact "Urschrift öffentlich beglaubigt" c.publiclyAuthenticated [sCopy]],
  .fact s!"Empfangsgegenstand bei t={d.time} ist eine öffentlich beglaubigte Abschrift der Urschrift"
    d.certifiedOriginalCopy [sCopy]]

def receiptObservation (c : Case) (d : Delivery) : Guard := .all [
  .check s!"Zugangsbeobachtung t={d.time} ab Abgabe und bis zum Bezugspunkt" (c.madeAt ≤ d.time ∧ d.time ≤ c.asOf),
  .any [.fact s!"Tatsächliche Kenntnisnahme auf diesem Empfangsweg bei t={d.time}" d.knownContents [sAbsence],
    .all [.fact s!"Im Machtbereich des Empfängers bei t={d.time}" d.reachedControl [sAbsence],
      .fact s!"Kenntnisnahme nach gewöhnlichem Verlauf bei t={d.time} möglich"
        d.ordinaryKnowledgePossible [sAbsence]]],
  match d.medium with
  | .declaration => .top
  | .certifiedCopy => c.certifiedCopy d]

def branch (c : Case) (id : String) (sources : List String) (outcome : Outcome) (guard : Guard)
    (time : Option Tick := none) : Branch Outcome :=
  ⟨id, sources, c.declaration, outcome, guard, time⟩

def accessBranch (c : Case) (index : Nat) (d : Delivery) (path : AccessRoute)
    (prevented : Bool) : Branch Outcome :=
  let base := Guard.all [c.base, c.receiptObservation d, c.route d path]
  let sources := path.sources ++ (if d.medium == .certifiedCopy then [sCopy] else []) ++ [sCountermand]
  let countermand := c.timelyCountermand d.time
  let (idPrefix, outcome, condition) := if prevented then
    ("prevented-", Outcome.accessPrevented path, countermand)
  else
    ("receipt-", Outcome.eligibleAccess path d.medium, Guard.deny countermand)
  c.branch (idPrefix ++ path.key ++ s!"-{index}") sources outcome (.all [base, condition]) (some d.time)

def effectCandidates (c : Case) : List (Branch Outcome) :=
  c.deliveries.zipIdx.flatMap fun (d, i) => AccessRoute.all.map (c.accessBranch i d · false)

def confirmedTimes (c : Case) : List Tick :=
  c.effectCandidates.filterMap fun branch => if branch.supported then branch.eventAt else none

/-- Früheste positiv belegte Obergrenze für den Wirksamkeitsbeginn aus Zugangssicht. -/
def effectiveBy? (c : Case) : Option Tick := c.confirmedTimes.min?

def startsAt (branches : List (Branch Outcome)) (t : Tick) : List (Branch Outcome) :=
  branches.filter (fun b => b.eventAt == some t)

def startsBefore (branches : List (Branch Outcome)) (t : Tick) : List (Branch Outcome) :=
  branches.filter (fun b => b.eventAt.any (· < t))

def completePathScope (c : Case) : Guard := .any [c.absence,
  c.recipientIs .incapable [sIncapable], c.recipientIs .limited [sLimited]]

def closedDeliveries (c : Case) : Guard :=
  .fact "Alle bis zum Bezugspunkt möglichen Zugangswege und Zeitpunkte sind erfasst"
    c.deliveryHistoryClosed

def firstAccessGuard (c : Case) (t : Tick) : Guard := .all [
  c.closedDeliveries, c.completePathScope,
  .any ((startsAt c.effectCandidates t).map (·.guard)),
  .all ((startsBefore c.effectCandidates t).map (fun b => Guard.deny b.guard))]

def exactInitialAccess? (c : Case) : Option Tick :=
  c.effectiveBy?.filter (c.firstAccessGuard · |>.established)

/-- Der Zeitstempel dient der Zugangsprämisse der in `Case` bezeichneten Erklärung. -/
def verifiedStamp? (c : Case) : Option Stamp :=
  c.exactInitialAccess?.map fun t => ⟨c.madeAt, t, .yes, .yes⟩

/-- Übergabe an Geschäftsfähigkeitsfälle mit Prüfung von Erklärungs- und Adressatidentität. -/
def toStamp? (c : Case) (declaration addressee : String) : Option Stamp :=
  if c.declaration == declaration && c.addressee == addressee then c.verifiedStamp? else none

def personalAccessInsufficient (c : Case) (index : Nat) (d : Delivery) : Branch Outcome :=
  c.branch s!"personal-insufficient-{index}" [sIncapable, sLimited, sException]
    .personalAccessInsufficient (.all [c.base, c.receiptObservation d,
      .check "Beobachtung beim persönlich Adressierten" (d.target == .addressee),
      .any [c.recipientIs .incapable [sIncapable], .all [c.recipientIs .limited [sLimited],
        .deny c.advantageousReceipt, .deny (c.consentBeforeReceipt d.time)]]]) (some d.time)

def declarantChange (c : Case) (index : Nat) (change : DeclarantChange) : Branch Outcome :=
  c.branch s!"later-declarant-change-{index}" [sChange] (.declarantChangeImmaterial change.kind)
    (.all [c.base,
      .check s!"Zustandswechsel bei t={change.time} nach Abgabe und bis zum Bezugspunkt"
        (c.madeAt < change.time ∧ change.time ≤ c.asOf),
      .fact s!"Zustandswechsel des Erklärenden bei t={change.time}: {reprStr change.kind}"
        change.occurred [sChange]]) (some change.time)

def agencyApplication (c : Case) : Branch Outcome :=
  c.branch "agency-application" [sAgency] .agencyCovered
    (.all [c.base, c.recipientIs .agency [sAgency]])

def summarySources : List String := [sAbsence, sCountermand, sCopy, sAgency, sIncapable, sLimited, sException]

def findings (c : Case) : List (Branch Outcome) :=
  let paths := c.effectCandidates
  let byTime := match c.effectiveBy? with
    | some t => [
      c.branch "receipt-effective-by" summarySources .effectiveBy
        (.any ((startsAt paths t).map (·.guard))) (some t),
      c.branch "receipt-first-effect" summarySources .effectiveFirstAt (c.firstAccessGuard t) (some t)]
    | none => []
  let noEffect := c.branch "receipt-no-effect-by" summarySources .noEffectBy
    (.all [c.base, c.closedDeliveries, c.completePathScope,
      .all (paths.map (fun b => .deny b.guard))]) (some c.asOf)
  paths ++ c.deliveries.zipIdx.flatMap (fun (d, i) =>
    c.personalAccessInsufficient i d :: AccessRoute.all.map (c.accessBranch i d · true)) ++
    c.changes.zipIdx.map (fun (change, i) => c.declarantChange i change) ++
    [c.agencyApplication, noEffect] ++ byTime

def toPackageCase (c : Case) : PackageCase :=
  let findings := c.findings
  let premises := (findings.flatMap (fun b => b.guard.premises)).eraseDups
  let issues :=
    (if c.recipient == .capable || c.recipient == .agency then
      if c.inAbsence == .no then ["Sonstiger persönlicher Zugang unter Anwesenden liegt außerhalb dieses Pakets."]
      else [] else []) ++
    (if c.deliveries.any (fun d => d.time < c.madeAt) then
      ["Eingabeproblem: Ein Zugangsweg liegt vor Abgabe derselben Erklärung."] else []) ++
    (if premises.any (fun p => p.evidence == .disputed) then
      ["Eingabeproblem: Mindestens ein Merkmal des Zugangsverlaufs ist widersprüchlich belegt."] else []) ++
    (if c.inAbsence != .yes && c.deliveries.any (fun d => d.medium == .certifiedCopy) then
      ["Die Reichweite von § 130 Abs. 2 bei Abgabe unter Anwesenden bleibt offen."] else []) ++
    (if c.effectiveBy?.isSome && c.exactInitialAccess?.isNone then
      ["Ein wirksamkeitsbegründender Zugang ist belegt. Der genaue Beginn bleibt offen."] else [])
  ⟨c.id, c.description, findings.map (Branch.map Outcome.render), some c.asOf, premises, issues⟩

end Case

/-- Positive Zugangsableitung im betrachteten endlichen Bestand. -/
def Case.SupportedAt (c : Case) (t : Tick) : Prop :=
  ∃ branch ∈ c.effectCandidates, branch.guard.Holds true ∧ branch.eventAt = some t

theorem Case.mem_confirmedTimes_iff (c : Case) (t : Tick) :
    t ∈ c.confirmedTimes ↔ c.SupportedAt t := by
  rw [confirmedTimes, List.mem_filterMap, SupportedAt]
  apply exists_congr
  intro branch
  apply and_congr_right
  intro _
  by_cases h : branch.supported = true
  · simp [h, (Branch.supported_iff _).1 h]
  · simp [h, ← Branch.supported_iff]

theorem Case.effectiveBy_iff (c : Case) (t : Tick) :
    c.effectiveBy? = some t ↔ c.SupportedAt t ∧ ∀ u, c.SupportedAt u → t ≤ u := by
  rw [effectiveBy?, List.min?_eq_some_iff']
  simp only [mem_confirmedTimes_iff]

private theorem all_holds (guards : List Guard) :
    (Guard.all guards).Holds true ↔ ∀ g ∈ guards, g.Holds true := by
  induction guards with
  | nil => simp [Guard.all, Guard.top, Guard.Holds]
  | cons g tail ih =>
    cases tail with
    | nil => simp [Guard.all]
    | cons h tail =>
      change (g.Holds true ∧ (Guard.all (h :: tail)).Holds true) ↔ _
      rw [ih]
      simp

/-- Der genaue Beginn braucht einen gestützten Zugangsweg, einen vollständigen
    Verlauf im getragenen Umfang und negative Belege für jeden früheren Weg. -/
theorem Case.exactInitialAccess_sound (c : Case) (t : Tick)
    (h : c.exactInitialAccess? = some t) :
    c.SupportedAt t ∧ c.deliveryHistoryClosed = .yes ∧ c.completePathScope.Holds true ∧
      ∀ b ∈ c.effectCandidates, ∀ u, b.eventAt = some u → u < t → b.guard.Holds false := by
  have ⟨minimum, first⟩ := Option.filter_eq_some.mp h
  have first := (Guard.established_iff _ true).mp first
  have entered : c.effectiveBy? = some t := by simpa using minimum
  change c.closedDeliveries.Holds true ∧ c.completePathScope.Holds true ∧
    (Guard.any _).Holds true ∧
      (Guard.all ((startsBefore c.effectCandidates t).map (fun b => Guard.deny b.guard))).Holds true at first
  refine ⟨((effectiveBy_iff c t).mp entered).1, first.1, first.2.1, ?_⟩
  intro b hb u hu earlier
  have before : b ∈ startsBefore c.effectCandidates t := by
    simp [startsBefore, hb, hu, earlier]
  exact (all_holds _).mp first.2.2.2 _ (List.mem_map.mpr ⟨b, before, rfl⟩)

theorem Case.toStamp_sound (c : Case) (declaration addressee : String) (stamp : Stamp)
    (h : c.toStamp? declaration addressee = some stamp) :
    c.declaration = declaration ∧ c.addressee = addressee ∧ stamp.madeAt = c.madeAt ∧
      stamp.occurred = .yes ∧ stamp.access = .yes ∧ c.exactInitialAccess? = some stamp.time := by
  unfold toStamp? at h
  split at h
  · rename_i matched
    simp only [Bool.and_eq_true, beq_iff_eq] at matched
    cases timing : c.exactInitialAccess? with
    | none => simp [verifiedStamp?, timing] at h
    | some t =>
      simp only [verifiedStamp?, timing, Option.map_some, Option.some.injEq] at h
      cases h
      exact ⟨matched.1, matched.2, rfl, rfl, rfl, rfl⟩
  · contradiction

theorem laterCountermandNotTimely (notice : Countermand) (t : Tick) (h : t < notice.time) :
    (notice.timely t).Holds false := by
  simp [Countermand.timely, Guard.all, Guard.check, Guard.Holds, Nat.not_le_of_lt h]

namespace Examples

private def readBy (time : Tick) (target : Target := .addressee) : Delivery :=
  { time, target, knownContents := .yes }

def normal : Case := {
  id := "Z-normal"
  description := "Empfangsbedürftige Erklärung unter Abwesenden, bei Abgabe noch ohne Zugang."
  declaration := "Z-Erklärung"
  addressee := "Z-Adressat"
  madeAt := 1
  asOf := 6
  applicableText := .yes
  addressedDeclaration := .yes
  declarationMade := .yes
  inAbsence := .yes
  recipient := .capable
  deliveries := [readBy 3]
  deliveryHistoryClosed := .yes
  countermandHistoryClosed := .yes
}

def countermandBefore : Case := { normal with
  id := "Z-countermand-before"
  description := "Rechtlich hinreichender Widerrufszugang t=2, Erklärung erreicht den Empfänger t=3."
  countermands := [⟨2, .yes⟩] }

def countermandSame : Case := { normal with
  id := "Z-countermand-same"
  description := "Rechtlich hinreichender Widerruf und Erklärung gehen genau gleichzeitig zu."
  countermands := [⟨3, .yes⟩] }

def countermandLater : Case := { normal with
  id := "Z-countermand-later"
  description := "Wirksamkeitsbegründender Zugang t=3, rechtlich hinreichender Widerrufszugang erst t=4."
  countermands := [⟨4, .yes⟩] }

def countermandBetweenDeliveries : Case := { countermandLater with
  id := "Z-countermand-between"
  description := "Die Erklärung geht bei t=3 zu. Nach Empfang des Widerrufs bei t=4 erreicht sie den Adressaten bei t=5 erneut."
  deliveries := [readBy 3, readBy 5] }

def countermandUnknown : Case := { normal with
  id := "Z-countermand-unknown"
  description := "Möglicher Widerruf bei t=2, sein rechtlich hinreichender Zugang bleibt unaufgeklärt."
  countermands := [⟨2, .unknown⟩] }

def incompleteCountermand : Case := { normal with
  id := "Z-countermand-history-open"
  description := "Die Zustellung ist erfasst. Zur Vollständigkeit des Widerrufsverlaufs gibt es keinen Beleg."
  countermandHistoryClosed := .unknown }

def opportunity : Case := { normal with
  id := "Z-access-window"
  description := "Die Erklärung liegt ab t=2 im Machtbereich des Empfängers. Gewöhnliche Kenntnisnahme ist erst bei t=4 möglich."
  deliveries := [{ time := 2, knownContents := .no, reachedControl := .yes, ordinaryKnowledgePossible := .no },
    { time := 4, knownContents := .no, reachedControl := .yes, ordinaryKnowledgePossible := .yes }] }

def adoptedCopy : Case := { normal with
  id := "Z-copy-notarial"
  description := "Notariell beurkundete Urschrift und öffentliche Beglaubigung ihrer bei t=3 zugegangenen Abschrift sind belegt."
  notariallyRecorded := .yes
  deliveries := [{ (readBy 3) with medium := .certifiedCopy, certifiedOriginalCopy := .yes }] }

def publiclyAuthenticatedCopy : Case := { adoptedCopy with
  id := "Z-copy-public"
  description := "Bei t=3 geht die öffentlich beglaubigte Abschrift einer öffentlich beglaubigten Urschrift zu."
  notariallyRecorded := .no
  publiclyAuthenticated := .yes }

def simpleCopy : Case := { adoptedCopy with
  id := "Z-copy-uncertified"
  description := "In der betrachteten formgebundenen Empfangslage ist lediglich eine einfache Kopie zugegangen."
  deliveries := [{ (readBy 3) with medium := .certifiedCopy, certifiedOriginalCopy := .no }] }

def copyOfUnauthenticatedOriginal : Case := { adoptedCopy with
  id := "Z-copy-no-original-form"
  description := "Die öffentlich beglaubigte Abschrift stammt hier von einer ausdrücklich weder notariell beurkundeten noch öffentlich beglaubigten Urschrift."
  notariallyRecorded := .no
  publiclyAuthenticated := .no }

def copyCountermand : Case := { adoptedCopy with
  id := "Z-copy-countermand"
  description := "Die beglaubigte Urschriftabschrift und der hinreichende Widerruf gehen unter Abwesenden zeitgleich zu."
  countermands := [⟨3, .yes⟩] }

def copyCountermandBefore : Case := { adoptedCopy with
  id := "Z-copy-countermand-before"
  description := "Der rechtlich hinreichende Widerruf geht der beglaubigten Urschriftabschrift unter Abwesenden voraus."
  countermands := [⟨2, .yes⟩] }

def copyPresent : Case := { adoptedCopy with
  id := "Z-copy-presence-open"
  description := "Eine beglaubigte Urschriftabschrift wird in Anwesenheit des beschränkt geschäftsfähigen Adressaten bei Abgabe entgegengenommen."
  inAbsence := .no
  recipient := .limited
  solelyLegalAdvantage := .yes
  representativeConsent := .no
  deliveries := [{ (readBy 1) with medium := .certifiedCopy, certifiedOriginalCopy := .yes }] }

def copyPresentCountermand : Case := { copyPresent with
  id := "Z-copy-presence-countermand-open"
  description := "In der Präsenzlage zur beglaubigten Kopie ist außerdem der rechtlich hinreichende Empfang eines Widerrufs zeitgleich erfasst."
  countermands := [⟨1, .yes⟩] }

def deathAfter : Case := { normal with
  id := "Z-death"
  description := "Erklärender stirbt nach Abgabe bei t=2. Die abgegebene Erklärung geht bei t=3 zu."
  changes := [⟨2, .death, .yes⟩] }

def incapacityAfter : Case := { normal with
  id := "Z-incapacity-after"
  description := "Erklärender wird nach Abgabe bei t=2 geschäftsunfähig. Die abgegebene Erklärung geht bei t=3 zu."
  changes := [⟨2, .incapacity, .yes⟩] }

def incapacityAtIssue : Case := { normal with
  id := "Z-incapacity-at-issue"
  description := "Zustandswechsel bei Abgabe. § 130 Abs. 3 trägt für ihn keine Aussage der Unerheblichkeit."
  changes := [⟨1, .incapacity, .yes⟩] }

def publicAgency : Case := { normal with
  id := "Z-agency"
  description := "Empfangsbedürftige Erklärung gegenüber der festgestellten zuständigen Behörde."
  recipient := .agency }

def incapableOwn : Case := { normal with
  id := "Z-incapable-own"
  description := "Geschäftsunfähiger Adressat nimmt die lediglich rechtlich vorteilhafte Erklärung selbst zur Kenntnis."
  recipient := .incapable
  solelyLegalAdvantage := .yes }

def incapableRepresentative : Case := { incapableOwn with
  id := "Z-incapable-rep"
  description := "Persönlicher Empfang bei t=3, hinreichender Zugang beim gesetzlichen Vertreter bei t=5."
  representativeAuthorized := .yes
  deliveries := [readBy 3, readBy 5 .representative] }

def limitedRepresentative : Case := { normal with
  id := "Z-limited-rep"
  description := "Beschränkt geschäftsfähiger Adressat empfängt bei t=3 ohne rechtlichen Vorteil und ohne Einwilligung. Zugang beim gesetzlichen Vertreter bei t=5."
  recipient := .limited
  representativeAuthorized := .yes
  solelyLegalAdvantage := .no
  representativeConsent := .no
  deliveries := [readBy 3, readBy 5 .representative] }

def limitedAdvantage : Case := { limitedRepresentative with
  id := "Z-limited-advantage"
  description := "Eigener Zugang bei t=3 mit lediglich rechtlichem Vorteil, ohne Einwilligung."
  solelyLegalAdvantage := .yes }

def limitedConsent : Case := { limitedRepresentative with
  id := "Z-limited-consent"
  description := "Eigener Zugang bei t=3 ohne lediglich rechtlichen Vorteil. Der gesetzliche Vertreter hat bei t=2 wirksam eingewilligt."
  representativeConsent := .yes
  consentAt := some 2 }

def limitedLaterConsent : Case := { limitedConsent with
  id := "Z-limited-late-consent"
  description := "Bei eigenem Empfang t=3 liegt die Einwilligung des gesetzlichen Vertreters noch nicht vor. Er empfängt die Erklärung selbst bei t=5."
  consentAt := some 4 }

def limitedUnknownEarlier : Case := { limitedRepresentative with
  id := "Z-limited-unknown-earlier"
  description := "Eigener Empfang bei t=3 mit offenem rechtlichem Vorteil und ohne Einwilligung. Gesetzlicher Vertreter empfängt bei t=5."
  solelyLegalAdvantage := .unknown }

def limitedPresent : Case := { limitedAdvantage with
  id := "Z-limited-present"
  description := "Unmittelbare Kenntnisnahme einer lediglich rechtlich vorteilhaften Erklärung bei Abgabe gegenüber einem beschränkt Geschäftsfähigen."
  inAbsence := .no
  deliveries := [readBy 1] }

def openHistory : Case := { normal with
  id := "Z-delivery-history-open"
  description := "Ein Zugangsweg bei t=3 ist positiv belegt. Weitere frühere Zugangswege sind unbekannt."
  deliveryHistoryClosed := .unknown }

def disputedEarlier : Case := { opportunity with
  id := "Z-disputed-earlier"
  description := "Widersprüchliche Belege zur tatsächlichen Kenntnisnahme bei t=2. Gewöhnliche Kenntnismöglichkeit ist bei t=4 positiv belegt."
  deliveries := [{ time := 2, knownContents := .disputed, reachedControl := .yes, ordinaryKnowledgePossible := .no },
    { time := 4, knownContents := .no, reachedControl := .yes, ordinaryKnowledgePossible := .yes }] }

def beforeEvaluation : Case := { normal with
  id := "Z-before-effective"
  description := "Bewertung nach Abgabe bei t=1 und vor dem ersten Zugang bei t=3."
  asOf := 2 }

def incapableWithoutRepresentativeIdentity : Case := { incapableRepresentative with
  id := "Z-representative-open"
  description := "Ein Dritter nimmt bei t=5 entgegen. Seine gesetzliche Empfangsvertretungsbefugnis ist offen."
  representativeAuthorized := .unknown }

def ordinaryPresent : Case := { normal with
  id := "Z-outside-presence"
  description := "Ordentlicher persönlicher Zugang beim voll Geschäftsfähigen unter Anwesenden liegt außerhalb der Zugangstatbestände dieses Pakets."
  inAbsence := .no
  deliveries := [readBy 1] }

def impossibleChronology : Case := { normal with
  id := "Z-chronology"
  description := "Eine Zustellbeobachtung derselben Erklärung ist auf einen Zeitpunkt vor ihrer Abgabe datiert."
  deliveries := [readBy 0, readBy 3] }

def all : List Case := [normal, countermandBefore, countermandSame, countermandLater,
  countermandBetweenDeliveries,
  countermandUnknown, incompleteCountermand, opportunity, adoptedCopy, publiclyAuthenticatedCopy,
  simpleCopy, copyOfUnauthenticatedOriginal, copyCountermand, copyCountermandBefore, copyPresent,
  copyPresentCountermand, deathAfter, incapacityAfter,
  incapacityAtIssue, publicAgency, incapableOwn, incapableRepresentative, limitedRepresentative,
  limitedAdvantage, limitedConsent, limitedLaterConsent, limitedUnknownEarlier, limitedPresent,
  openHistory, disputedEarlier, beforeEvaluation, incapableWithoutRepresentativeIdentity,
  ordinaryPresent, impossibleChronology]

end Examples

private def Case.supportsFinding (c : Case) (id : String) : Bool :=
  c.findings.any fun b => b.id == id && b.supported

open Examples in
theorem ordinaryAccessChecked :
    normal.exactInitialAccess? = some 3 ∧ opportunity.exactInitialAccess? = some 4 ∧
    beforeEvaluation.supportsFinding "receipt-no-effect-by" = true := by decide

open Examples in
theorem countermandChecked :
    countermandBefore.supportsFinding "prevented-ordinary-0" = true ∧
    countermandSame.supportsFinding "prevented-ordinary-0" = true ∧
    countermandSame.effectiveBy? = none ∧ countermandLater.exactInitialAccess? = some 3 ∧
    countermandBetweenDeliveries.exactInitialAccess? = some 3 ∧
    countermandUnknown.effectiveBy? = none ∧
    countermandUnknown.supportsFinding "receipt-no-effect-by" = false ∧
    incompleteCountermand.effectiveBy? = none := by decide

open Examples in
theorem copyChecked :
    adoptedCopy.exactInitialAccess? = some 3 ∧ publiclyAuthenticatedCopy.exactInitialAccess? = some 3 ∧
    simpleCopy.effectiveBy? = none ∧ copyOfUnauthenticatedOriginal.effectiveBy? = none ∧
    copyCountermand.supportsFinding "prevented-ordinary-0" = true ∧
    copyCountermand.effectiveBy? = none ∧
    copyCountermandBefore.supportsFinding "prevented-ordinary-0" = true ∧
    copyCountermandBefore.effectiveBy? = none := by decide

open Examples in
theorem copyPresentOpenChecked :
    copyPresent.effectiveBy? = none ∧ copyPresent.supportsFinding "receipt-no-effect-by" = false ∧
    copyPresentCountermand.effectiveBy? = none ∧
    copyPresentCountermand.supportsFinding "receipt-no-effect-by" = false := by decide

open Examples in
theorem declarantChangeChecked :
    deathAfter.supportsFinding "later-declarant-change-0" = true ∧ deathAfter.exactInitialAccess? = some 3 ∧
    incapacityAfter.supportsFinding "later-declarant-change-0" = true ∧
    incapacityAfter.exactInitialAccess? = some 3 ∧
    incapacityAtIssue.supportsFinding "later-declarant-change-0" = false := by decide

open Examples in
theorem agencyChecked :
    publicAgency.supportsFinding "agency-application" = true ∧
    publicAgency.supportsFinding "receipt-agency-0" = true ∧ publicAgency.exactInitialAccess? = some 3 := by decide

open Examples in
theorem incapableReceiptChecked :
    incapableOwn.supportsFinding "personal-insufficient-0" = true ∧ incapableOwn.effectiveBy? = none ∧
    incapableRepresentative.exactInitialAccess? = some 5 ∧
    incapableWithoutRepresentativeIdentity.effectiveBy? = none ∧
    incapableWithoutRepresentativeIdentity.supportsFinding "receipt-no-effect-by" = false := by decide

open Examples in
theorem limitedReceiptChecked :
    limitedRepresentative.supportsFinding "personal-insufficient-0" = true ∧
    limitedRepresentative.exactInitialAccess? = some 5 ∧
    limitedAdvantage.supportsFinding "receipt-limited-advantage-0" = true ∧
    limitedAdvantage.exactInitialAccess? = some 3 ∧
    limitedConsent.supportsFinding "receipt-limited-consent-0" = true ∧
    limitedConsent.exactInitialAccess? = some 3 ∧ limitedLaterConsent.exactInitialAccess? = some 5 ∧
    limitedPresent.exactInitialAccess? = some 1 := by decide

open Examples in
theorem openOnsetChecked :
    limitedUnknownEarlier.effectiveBy? = some 5 ∧ limitedUnknownEarlier.verifiedStamp?.isNone = true ∧
    openHistory.effectiveBy? = some 3 ∧ openHistory.verifiedStamp?.isNone = true ∧
    disputedEarlier.effectiveBy? = some 4 ∧ disputedEarlier.verifiedStamp?.isNone = true := by decide

open Examples in
theorem bridgeChecked :
    (normal.toStamp? "Z-Erklärung" "Z-Adressat").map (fun s => (s.madeAt, s.time, s.occurred, s.access)) =
      some (1, 3, .yes, .yes) ∧
    (normal.toStamp? "andere Erklärung" "Z-Adressat").isNone = true ∧
    (normal.toStamp? "Z-Erklärung" "anderer Adressat").isNone = true ∧
    ordinaryPresent.verifiedStamp?.isNone = true ∧ impossibleChronology.verifiedStamp?.isNone = true := by decide

def package : Package := ⟨"receipt", "Zugang und Zugangshindernisse (§§ 130–131 BGB)",
  Examples.all.map Case.toPackageCase⟩

end GermanLegalLean.BGB.Receipt
