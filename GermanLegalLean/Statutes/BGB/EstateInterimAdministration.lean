import GermanLegalLean.Statutes.BGB.InheritanceAvoidance

namespace GermanLegalLean.BGB.EstateInterimAdministration

open InheritanceAcceptance (Observed)

private def pendingBarId := "bgb.1958.1.pending-heir-litigation-bar"
private def managementId := "bgb.1959.1.1.interim-management"
private def dispositionId := "bgb.1959.2.1.urgent-disposition-preserved"
private def transactionId := "bgb.1959.3.1.transaction-to-preliminary-heir"
private def preAcceptanceId := "bgb.1960.1.1.pre-acceptance-security"
private def uncertainPhaseId := "bgb.1960.1.2.unknown-heir-or-acceptance"
private def measuresId := "bgb.1960.2.1.security-measures-and-curator"
private def curatorExceptionId := "bgb.1960.3.1.curator-litigation-exception"
private def appointmentId := "bgb.1961.1.curator-on-creditor-request"
private def competenceId := "bgb.1962.1.probate-competence"
private def maintenanceId := "bgb.1963.1.expectant-mother-maintenance"
private def oneChildId := "bgb.1963.2.single-child-measure"
private def findingId := "bgb.1964.1.1.determination-duty"
private def presumptionId := "bgb.1964.2.1.presumption"
private def publicCallId := "bgb.1965.1.1.public-call"
private def omissionId := "bgb.1965.1.2.disproportionate-cost-exception"
private def proofId := "bgb.1965.2.1.proof-within-three-months"
private def courtRequestId := "bgb.1965.2.2.court-request-start"
private def fiscusBarId := "bgb.1966.1.fiscus-enforcement-after-finding"
private def acceptanceId := "bgb.1943.1.renunciation-bar"
private def nextHeirId := "bgb.1953.2.1.heir-as-if-renouncer-predeceased"

structure Estate where
  id : String
  description : String
  decedent : String
  estate : String
  fallAt : Tick
  asOf : Tick
  applicableText : Evidence := .unknown
  deathEstablished : Evidence := .unknown
  deriving Repr

def Estate.ofElection (c : InheritanceAcceptance.Context) : Estate :=
  ⟨c.id, c.description, c.decedent, c.estate, c.fallAt, c.asOf, c.applicableText, c.deathEstablished⟩

def Estate.contextAt (c : Estate) (t : Tick) : Guard := .all [
  .check "Erblasser und Nachlass sind bezeichnet" (!c.decedent.isEmpty && !c.estate.isEmpty),
  .fact "Zeitliche Anwendbarkeit der ausgewerteten BGB-Fassung" c.applicableText,
  .fact s!"Erbfall durch Tod von {c.decedent} bei t={c.fallAt} belegt" c.deathEstablished,
  .check s!"Bezugszeit t={t} liegt zwischen Erbfall und Bewertungszeitpunkt {c.asOf}"
    (c.fallAt ≤ t && t ≤ c.asOf)]

def Estate.observe (c : Estate) (e : Observed) (label : String) (cutoff : Tick) (refs : List String) : Guard :=
  .all [e.byTime label cutoff refs, .check s!"{label}: Ereignis nicht vor dem Erbfall" (e.time.all (c.fallAt ≤ ·))]

private def branch (id subject outcome : String) (sources : List String) (guard : Guard)
    (time : Option Tick := none) : Branch String := ⟨id, sources, subject, outcome, guard, time⟩

private def packageCase (c : Estate) (findings : List (Branch String))
    (issues : List String := []) : PackageCase :=
  let premises := (findings.flatMap (·.guard.premises)).eraseDups
  let issues := issues ++ if premises.any (·.evidence == .disputed) then
    ["Mindestens eine Fallprämisse ist widersprüchlich belegt."] else []
  ⟨c.id, c.description, findings, some c.asOf, premises, issues⟩

structure ProbateCourt where
  id : String := ""
  competentForEstate : Evidence := .unknown
  deriving Repr

def ProbateCourt.qualified (court : ProbateCourt) (refs : List String) : Guard := .all [
  (if court.id.isEmpty then .fact "Das konkrete Nachlassgericht ist bezeichnet" .unknown refs
    else .check s!"{court.id} ist als das handelnde Gericht bezeichnet" true),
  .fact "Sachliche und örtliche Zuständigkeit für den Nachlass ist gesondert geprüft"
    court.competentForEstate refs]

/-- Die tatsächlich erste rechtswirksame Annahme oder ein ausdrücklich
    belegter Zeitraum ohne solche Annahme. Eine bloße Meldelücke genügt nicht. -/
inductive AcceptanceState where
  | first (time : Tick) (established : Evidence)
  | noneThrough (time : Tick) (established : Evidence)
  | unknown
  | disputed
  deriving Repr

def AcceptanceState.pending (state : AcceptanceState) (c : Estate) (t : Tick) : Guard :=
  let sources := [pendingBarId, preAcceptanceId, acceptanceId]
  let openDate := fun (label : String) (evidence : Evidence) =>
    Guard.fact label (if evidence == .disputed then .disputed else .unknown) sources
  .all [c.contextAt t, match state with
  | .first firstTime known =>
    if known != .yes then openDate "Nachweis der ersten wirksamen Annahme einschließlich Annahmefiktion" known
    else if firstTime < c.fallAt then
      .fact "Beleg einer ersten wirksamen Annahme widerspricht dem belegten Erbfallzeitpunkt" .disputed sources
    else .all [
      .fact "Zeitpunkt der ersten wirksamen Annahme einschließlich geprüfter Annahmefiktion festgestellt" .yes sources,
      .check s!"Geltendmachung oder Sicherungsfrage bei t={t} liegt vor erster Annahme bei t={firstTime}" (t < firstTime)]
  | .noneThrough endTime known =>
    if known != .yes then openDate "Nachweis fehlender wirksamer Annahme im geprüften Zeitraum" known
    else if endTime < t then openDate s!"Annahmestand bei t={t} nach dem Ende des Belegs bei t={endTime}" .unknown
    else .fact s!"Bis t={endTime} wurde die Erbschaft weder tatsächlich noch kraft Fiktion angenommen" .yes sources
  | .unknown => .fact "Zeitliche Lage vor der ersten rechtlich wirksamen Annahme" .unknown sources
  | .disputed => .fact "Zeitliche Lage vor der ersten rechtlich wirksamen Annahme" .disputed sources]

structure CuratorCredential where
  person : String
  estate : String
  court : ProbateCourt
  appointed : Observed := {}
  authorizedForClaim : Evidence := .unknown
  deriving Repr

def CuratorCredential.qualified (curator : CuratorCredential) (c : Estate) (person : String) (t : Tick) : Guard :=
  let refs := [curatorExceptionId, measuresId, appointmentId]
  .all [
    .check "Bestellungsnachweis betrifft dieselbe Person und denselben Nachlass"
      (!person.isEmpty && curator.person == person && curator.estate == c.estate),
    curator.court.qualified refs,
    c.observe curator.appointed "Nachlasspfleger vom Nachlassgericht bestellt" t refs,
    .fact "Bestellung besteht und umfasst genau diesen Anspruch bei gerichtlicher Geltendmachung"
      curator.authorizedForClaim refs]

namespace Claim

inductive Defendant where
  | heir | curator | another
  deriving BEq, Repr

structure Facts where
  context : Estate
  claim : String
  defendant : String
  role : Defendant
  assertedAt : Tick
  estateClaim : Evidence := .unknown
  judicial : Evidence := .unknown
  defendantIsHeir : Evidence := .unknown
  acceptance : AcceptanceState := .unknown
  credentials : Option CuratorCredential := none
  deriving Repr

def Facts.issue (f : Facts) : Guard := .all [f.context.contextAt f.assertedAt,
  .check "Anspruch und Prozessgegner sind identifiziert" (!f.claim.isEmpty && !f.defendant.isEmpty),
  .fact "Anspruch richtet sich gegen den Nachlass" f.estateClaim [pendingBarId],
  .fact "Geltendmachung vor Gericht ist die geprüfte Handlung" f.judicial [pendingBarId]]

def Facts.findings (f : Facts) : List (Branch String) :=
  let subject := s!"{f.claim} gegen {f.defendant}"
  let t := f.assertedAt
  let heir := Guard.all [f.issue,
    .check "Geprüfter Prozessgegner wird als Erbe in Anspruch genommen" (f.role == .heir),
    .fact "Geprüfter Prozessgegner ist Erbe dieses Nachlasses" f.defendantIsHeir [pendingBarId]]
  let curator := Guard.all [f.issue,
    .check "Geprüfter Prozessgegner wird als Nachlasspfleger in Anspruch genommen" (f.role == .curator),
    match f.credentials with
    | some credential => credential.qualified f.context f.defendant t
    | none => .fact "Bestellung dieses Nachlasspflegers für diesen Nachlass und Anspruch" .unknown [curatorExceptionId]]
  [branch "pending-heir-bar" subject
    "Der Nachlassanspruch kann vor der Annahme nicht gerichtlich gegen den Erben geltend gemacht werden."
    [pendingBarId] (.all [heir, f.acceptance.pending f.context t]) (some t),
   branch "curator-exception" subject
    "Die Sperre des § 1958 greift gegenüber dem zuständigen Nachlasspfleger für diesen Anspruch nicht."
    [curatorExceptionId, pendingBarId] curator (some t)]

def Facts.toPackageCase (f : Facts) : PackageCase := packageCase f.context f.findings
  ["Geprüft wird die Prozesssperre. Bestand des Anspruchs und materielle Nachlasshaftung nach §§ 1967 ff. sind gesonderte Rechtsfragen."]

end Claim

namespace InterimAct

inductive Kind where
  | management | disposition | transactionToHeir
  deriving BEq, Repr

structure Facts where
  link : InheritanceAvoidance.Link
  disclaimerId : String
  kind : Kind
  act : String
  actorOrRecipient : String
  occurred : Observed := {}
  concernsEstate : Evidence := .unknown
  successor : InheritanceAvoidance.Successor := ⟨"", .unknown⟩
  cannotDelayWithoutHarm : Evidence := .unknown
  dispositionOtherwiseEffective : Evidence := .unknown
  requiredToBeMadeToHeir : Evidence := .unknown
  actuallyEffectiveToHeir : Evidence := .unknown
  deriving Repr

def Facts.beforeDisclaimer (f : Facts) : Guard :=
  let c := f.link.context
  let refs := [managementId, dispositionId, transactionId]
  .all [f.link.decision f.disclaimerId .disclaim,
    .check "Vorgang und vorläufiger Erbe als Handelnder oder Empfänger bezeichnet"
      (!f.act.isEmpty && f.actorOrRecipient == c.heir),
    (Estate.ofElection c).observe f.occurred "Der genaue Vorgang fand statt" c.asOf refs,
    .fact "Der Vorgang betrifft den ausgewählten Nachlass" f.concernsEstate refs,
    match f.occurred.time, f.link.event f.disclaimerId with
    | some t, some disclaimer => .check s!"Vorgang bei t={t} liegt vor der Ausschlagung bei t={disclaimer.time}"
        (t < disclaimer.time)
    | _, _ => .fact "Reihenfolge Vorgang und Ausschlagung ist festgestellt" .unknown refs]

def Facts.findings (f : Facts) : List (Branch String) :=
  let checked := f.beforeDisclaimer
  [branch "interim-estate-management" s!"{f.act} gegenüber {f.successor.id}"
    "Der Ausschlagende ist dem nachrückenden Erben wegen dieses Geschäfts wie ein Geschäftsführer ohne Auftrag berechtigt und verpflichtet."
    [managementId, nextHeirId] (.all [checked, .check "Besorgung eines erbschaftlichen Geschäfts" (f.kind == .management),
      f.successor.qualified f.link.context]) f.occurred.time,
   branch "urgent-disposition-preserved" f.act
    "Die spätere Ausschlagung berührt die Wirksamkeit dieser unaufschiebbaren Verfügung über einen Nachlassgegenstand nicht."
    [dispositionId] (.all [checked, .check "Verfügung über einen Gegenstand des Nachlasses" (f.kind == .disposition),
      .fact "Die Verfügung konnte nicht ohne Nachteil für den Nachlass verschoben werden"
        f.cannotDelayWithoutHarm [dispositionId],
      .fact "Die Verfügung war im Übrigen wirksam" f.dispositionOtherwiseEffective [dispositionId]]) f.occurred.time,
   branch "transaction-to-heir-preserved" f.act
    "Das zuvor gegenüber dem Ausschlagenden als Erben wirksam vorgenommene Rechtsgeschäft bleibt nach der Ausschlagung wirksam."
    [transactionId] (.all [checked, .check "Rechtsgeschäft wurde gegenüber dem vorläufigen Erben vorgenommen"
        (f.kind == .transactionToHeir),
      .fact "Dieses Rechtsgeschäft musste gegenüber dem Erben als solchem vorgenommen werden"
        f.requiredToBeMadeToHeir [transactionId],
      .fact "Vornahme gegenüber dem vorläufigen Erben war im Übrigen wirksam einschließlich etwa erforderlichen Zugangs"
        f.actuallyEffectiveToHeir [transactionId]]) f.occurred.time]

def Facts.toPackageCase (f : Facts) : PackageCase := packageCase (.ofElection f.link.context) f.findings
  ["Tatsächliche Ausschlagung und vorangegangener Vorgang werden getrennt geprüft. Herausgabe-, Aufwendungsersatz- und Haftungsfolgen der §§ 677 ff. bleiben gesondert."]

end InterimAct

namespace Security

structure Phase where
  acceptance : AcceptanceState := .unknown
  heirUnidentified : Evidence := .unknown
  acceptanceLegallyUncertain : Evidence := .unknown
  deriving Repr

def Phase.uncertain (p : Phase) : Guard := .any [
  .fact "Erbe ist nach dokumentiertem Ermittlungsstand unbekannt" p.heirUnidentified [uncertainPhaseId],
  .fact "Ob der Erbe angenommen hat, ist nach festgestellter Sachlage ungewiss"
    p.acceptanceLegallyUncertain [uncertainPhaseId]]

def Phase.casesOf1960 (p : Phase) (c : Estate) (t : Tick) : Guard := .all [c.contextAt t,
  .any [p.acceptance.pending c t, p.uncertain]]

inductive Measure where
  | seal | depositMoney | depositSecurities | depositValuables | inventory | appointCurator
  deriving BEq, Repr

def Measure.label : Measure → String
  | .seal => "Siegel anlegen"
  | .depositMoney => "Geld hinterlegen"
  | .depositSecurities => "Wertpapiere hinterlegen"
  | .depositValuables => "Kostbarkeiten hinterlegen"
  | .inventory => "Nachlassverzeichnis aufnehmen"
  | .appointCurator => "Nachlasspfleger für den zukünftigen Erben bestellen"

structure Application where
  applicant : String
  claim : String
  applied : Observed := {}
  claimantEntitled : Evidence := .unknown
  againstEstate : Evidence := .unknown
  purposeJudicialEnforcement : Evidence := .unknown
  needForJudicialProtection : Evidence := .unknown
  deriving Repr

structure Facts where
  context : Estate
  court : ProbateCourt
  phase : Phase
  needForSecurity : Evidence := .unknown
  chosenMeasure : Measure
  proportionateChoice : Evidence := .unknown
  order : Observed := {}
  application : Option Application := none
  issueInCuratorship : Evidence := .unknown
  deriving Repr

def Facts.protection (f : Facts) : Guard := .fact "Ein konkretes Sicherungsbedürfnis für den Nachlass besteht"
  f.needForSecurity [preAcceptanceId, uncertainPhaseId]

def Facts.measureGuard (f : Facts) (t : Tick) : Guard := .all [
  f.court.qualified [measuresId], f.phase.casesOf1960 f.context t, f.protection,
  .fact "Die ausgewählte Sicherungsmaßnahme ist für das konkrete Bedürfnis rechtlich geeignet und verhältnismäßig"
    f.proportionateChoice [measuresId]]

def Facts.requestGuard (f : Facts) (req : Application) : Guard := .all [
  f.court.qualified [appointmentId], f.phase.casesOf1960 f.context f.context.asOf,
  .check "Antragsteller und Nachlassanspruch sind genau bezeichnet" (!req.applicant.isEmpty && !req.claim.isEmpty),
  f.context.observe req.applied "Antrag auf Bestellung dieses Nachlasspflegers beim zuständigen Gericht gestellt"
    f.context.asOf [appointmentId],
  .fact "Antragsteller ist zur Geltendmachung dieses Anspruchs berechtigt" req.claimantEntitled [appointmentId],
  .fact "Anspruch richtet sich gegen diesen Nachlass" req.againstEstate [appointmentId],
  .fact "Bestellung wird zur gerichtlichen Geltendmachung dieses Anspruchs beantragt"
    req.purposeJudicialEnforcement [appointmentId],
  .fact "Rechtsschutzbedürfnis für die gerichtliche Geltendmachung geprüft" req.needForJudicialProtection [appointmentId],
  .assumed "Im Gläubigerantrag trägt das geprüfte Rechtsschutzbedürfnis die Bestellung; ein zusätzliches Sicherungsbedürfnis des Nachlasses wird hier nicht verlangt."
    true [appointmentId, preAcceptanceId]]

def Facts.findings (f : Facts) : List (Branch String) :=
  let c := f.context
  let basic := Guard.all [c.contextAt c.asOf, f.court.qualified [preAcceptanceId, uncertainPhaseId], f.protection]
  let chosen := f.chosenMeasure.label
  [branch "security-before-acceptance" c.estate
    "Soweit ein Bedürfnis besteht, muss das Nachlassgericht den Nachlass bis zur Annahme sichern."
    [preAcceptanceId] (.all [basic, f.phase.acceptance.pending c c.asOf]),
   branch "security-uncertain-heir-or-acceptance" c.estate
    "Bei unbekanntem Erben oder nachgewiesener Ungewissheit über die Annahme muss das Nachlassgericht den Nachlass bei Bedarf sichern."
    [uncertainPhaseId] (.all [basic, f.phase.uncertain]),
   branch "security-measure-permitted" c.estate s!"Nachlassgericht kann die ausgewählte Maßnahme anordnen: {chosen}."
    [measuresId] (f.measureGuard c.asOf),
   branch "security-order-observed" c.estate s!"Die Anordnung der ausgewählten Maßnahme ist belegt: {chosen}."
    [measuresId] (.all [c.observe f.order "Anordnung durch dieses Nachlassgericht belegt" c.asOf [measuresId],
      match f.order.time with
      | some t => f.measureGuard t
      | none => .fact "Sicherungsbefugnis bei Anordnung geprüft" .unknown [measuresId]]) f.order.time,
   branch "probate-court-substitutes" f.court.id
    "Für die ausgewählte Frage der Nachlasspflegschaft tritt das Nachlassgericht an die Stelle des Familien- oder Betreuungsgerichts."
    [competenceId] (.all [c.contextAt c.asOf, f.court.qualified [competenceId],
      .fact "Zu prüfende Zuständigkeitsfrage gehört zu dieser Nachlasspflegschaft" f.issueInCuratorship [competenceId]])] ++
  f.application.elim [] (fun req => [branch "curator-required-on-request" req.claim
    "Das Nachlassgericht muss auf diesen Antrag zur gerichtlichen Geltendmachung einen Nachlasspfleger bestellen."
    [appointmentId, preAcceptanceId, uncertainPhaseId] (f.requestGuard req)])

def Facts.toPackageCase (f : Facts) : PackageCase := packageCase f.context f.findings
  ["Anordnung, Ausführung und Wirkung der Maßnahmen sind eigenständig. Zuständigkeit nach Verfahrensrecht sowie Fortbestand und Wirkungskreis einer Bestellung sind gesonderte Befunde."]

end Security

namespace MotherSupport

structure Facts where
  context : Estate
  mother : String
  child : String
  birthOfHeirExpectedAtFall : Evidence := .unknown
  motherOfExpectedHeir : Evidence := .unknown
  cannotSupportHerself : Evidence := .unknown
  notYetDeliveredAtAssessment : Evidence := .unknown
  otherHeirsCalled : Evidence := .unknown
  deriving Repr

def Facts.eligible (f : Facts) : Guard := .all [f.context.contextAt f.context.asOf,
  .check "Mutter und erwartetes Kind sind bezeichnet und verschieden"
    (!f.mother.isEmpty && !f.child.isEmpty && f.mother != f.child),
  .fact "Bei Erbfall war die Geburt gerade eines erwarteten Erben feststellbar"
    f.birthOfHeirExpectedAtFall [maintenanceId],
  .fact "Anspruchstellerin ist die Mutter dieses erwarteten Erben" f.motherOfExpectedHeir [maintenanceId],
  .fact "Mutter ist außerstande, sich selbst zu unterhalten" f.cannotSupportHerself [maintenanceId],
  .fact "Die Entbindung ist zum Bezugszeitpunkt noch nicht erfolgt" f.notYetDeliveredAtAssessment [maintenanceId]]

def Facts.findings (f : Facts) : List (Branch String) :=
  let others := Guard.fact "Andere Personen sind ebenfalls als Erben berufen" f.otherHeirsCalled [maintenanceId, oneChildId]
  [branch "expectant-mother-maintenance" f.mother
    "Die Mutter kann bis zur Entbindung angemessenen Unterhalt verlangen."
    [maintenanceId] f.eligible (some f.context.asOf),
   branch "mothers-support-from-estate" f.context.estate
    "Der Unterhalt wird aus dem Nachlass verlangt, weil keine weiteren Erben berufen sind."
    [maintenanceId] (.all [f.eligible, .deny others]) (some f.context.asOf),
   branch "mothers-support-from-child-share" f.child
    "Der Unterhalt ist wegen weiterer berufener Erben aus dem Erbteil des Kindes zu verlangen."
    [maintenanceId] (.all [f.eligible, others]) (some f.context.asOf),
   branch "measure-child-share-as-one" f.child
    "Bei der Bemessung des für diesen Unterhalt maßgeblichen Erbteils ist die Geburt eines Kindes anzunehmen."
    [oneChildId, maintenanceId] (.all [f.eligible, others]) (some f.context.asOf)]

def Facts.toPackageCase (f : Facts) : PackageCase := packageCase f.context f.findings
  ["Die Ein-Kind-Annahme berechnet den Maßstab des Unterhalts. Die wirkliche Zusammensetzung der Erbengemeinschaft und die angemessene Höhe des Unterhalts sind eigene Fragen."]

end MotherSupport
namespace Fiscus

structure PublicCall where
  published : Observed := {}
  correctKindOfPublication : Evidence := .unknown
  registrationEnds : Option Tick := none
  registrationDeadlineCertified : Evidence := .unknown
  deriving Repr

def PublicCall.issued (call : PublicCall) (c : Estate) (court : ProbateCourt) (t : Tick) : Guard :=
  .all [court.qualified [publicCallId],
    c.observe call.published "Öffentliche Aufforderung zur Anmeldung von Erbrechten mit Frist bekannt gemacht" t [publicCallId],
    .fact "Art der Bekanntmachung entspricht den Vorschriften zum Aufgebotsverfahren"
      call.correctKindOfPublication [publicCallId],
    .fact "Dauer und Ablauf der Anmeldungsfrist sind nach dem Aufgebotsverfahren rechtsgeprüft"
      call.registrationDeadlineCertified [publicCallId],
    match call.published.time, call.registrationEnds with
    | some published, some expiry => .check s!"Bekanntmachung bei t={published} liegt vor Anmeldungsschluss bei t={expiry}"
        (published < expiry)
    | _, _ => .fact "Reihenfolge von Bekanntmachung und Anmeldungsschluss ist festgestellt" .unknown [publicCallId]]

inductive NoticeRoute where
  | published (call : PublicCall)
  | omitted (noPublicCall : Evidence)
  | unknown
  deriving Repr

structure CourtProofRequest where
  served : Observed := {}
  right : String := ""
  claimant : String := ""
  demandsProofOfRightOrSuit : Evidence := .unknown
  deriving Repr

def CourtProofRequest.made (req : CourtProofRequest) (c : Estate) (court : ProbateCourt)
    (right claimant : String) (t : Tick) : Guard := .all [court.qualified [courtRequestId],
  .check "Gerichtliche Nachweisaufforderung betrifft dieses Erbrecht und diese Person"
    (!right.isEmpty && !claimant.isEmpty && req.right == right && req.claimant == claimant),
  c.observe req.served "Gerichtliche Aufforderung zum Nachweis wirksam bekannt gegeben" t [courtRequestId],
  .fact "Aufforderung verlangt den Nachweis des Erbrechts oder der Erhebung der Klage"
    req.demandsProofOfRightOrSuit [courtRequestId]]

/-- Rechtsgeprüfte Kalendergrenze. `firstAfter` ist die erste Zeitmarke
    nach Fristablauf. `start` bindet den Nachweis an den richtigen Fristanlass. -/
structure ProofClock where
  start : Option Tick := none
  firstAfter : Option Tick := none
  certifiedThreeMonths : Evidence := .unknown
  deriving Repr

def ProofClock.boundary (clock : ProofClock) (anchor : Tick) : Option Tick :=
  match clock.firstAfter with
  | none => none
  | some day => if clock.certifiedThreeMonths == .yes && clock.start == some anchor && anchor < day then
      some day else none

theorem ProofClock.boundary_after_start (clock : ProofClock) (anchor limit : Tick)
    (h : clock.boundary anchor = some limit) : anchor < limit := by
  cases first : clock.firstAfter with
  | none => simp [boundary, first] at h
  | some day =>
    simp only [boundary, first] at h
    split at h
    · rename_i valid
      have chronological : anchor < day := by simpa using (Bool.and_eq_true_iff.mp valid).2
      have same : day = limit := Option.some.inj h
      exact same ▸ chronological
    · simp at h

def ProofClock.explain (clock : ProofClock) (anchor : Tick) : Guard :=
  .fact s!"Rechtlich ermittelter Ablauf von drei Monaten, bezogen auf den Anlass bei t={anchor}. Erste Marke danach: {reprStr clock.firstAfter}"
    (if (clock.boundary anchor).isSome then .yes
     else if clock.certifiedThreeMonths == .disputed then .disputed else .unknown) [proofId, courtRequestId]

inductive ProofMaterial where
  | establishesRight (verified : Evidence)
  | establishesSuit (defendantIsFiscus : Evidence) (sameRight : Evidence) (filing : Observed)
  deriving Repr

structure ProofSubmission where
  right : String
  claimant : String
  submitted : Observed := {}
  toProbateCourt : Evidence := .unknown
  material : ProofMaterial
  deriving Repr

def ProofSubmission.timely (item : ProofSubmission) (c : Estate) (right claimant : String)
    (anchor limit : Tick) : Guard :=
  let t := item.submitted.time
  let proved := match item.material with
    | .establishesRight verified => .fact "Vorgelegter Nachweis belegt dieses Erbrecht" verified [proofId]
    | .establishesSuit defendant sameRight filing => .all [
      .fact "Klage richtet sich gegen den Fiskus" defendant [proofId],
      .fact "Klage macht genau dieses Erbrecht geltend" sameRight [proofId],
      match t with
      | some issued => c.observe filing "Klage war bei Vorlage des Nachweises erhoben" issued [proofId]
      | none => .fact "Reihenfolge zwischen Klage und Nachweis beim Nachlassgericht" .unknown [proofId]]
  .all [
    .check "Nachweis ist derselben Person und demselben Erbrecht zugeordnet"
      (item.right == right && item.claimant == claimant),
    c.observe item.submitted "Nachweis wurde vorgelegt" c.asOf [proofId],
    .fact "Nachweis wurde gerade beim Nachlassgericht vorgelegt" item.toProbateCourt [proofId],
    proved,
    match t with
    | some issued => .all [
      .check s!"Nachweis bei t={issued} liegt vor der ersten Zeitmarke nach Fristende t={limit}" (issued < limit),
      if issued < anchor then .assumed "Ein bereits in demselben Verfahren wirksam vorgelegter Nachweis wahrt die Frist."
        true [proofId] else .top]
    | none => .fact "Zeit der Vorlage zum Vergleich mit dem Fristende bekannt" .unknown [proofId]]

structure HeirSearch where
  appropriateEndReached : Observed := {}
  durationAppropriate : Evidence := .unknown
  heirNotIdentifiedWithin : Evidence := .unknown
  deriving Repr

def HeirSearch.completed (search : HeirSearch) (c : Estate) (t : Tick) : Guard := .all [
  c.observe search.appropriateEndReached "Die für die Erbenermittlung maßgebliche Frist ist abgelaufen" t [findingId],
  .fact "Diese Ermittlungsfrist ist den konkreten Umständen angemessen" search.durationAppropriate [findingId],
  .fact "Innerhalb dieser Frist wurde nach dokumentierten Ermittlungen kein anderer Erbe ermittelt"
    search.heirNotIdentifiedWithin [findingId]]

structure Determination where
  issued : Observed := {}
  saysNoOtherHeir : Evidence := .unknown
  recordMayBeClosed : Evidence := .unknown
  effective : Evidence := .unknown
  /-- Vollständiger Verlauf dieser Feststellung bis zur Bewertungszeit.
      Bei belegtem späteren Erstereignis liefert er den Negativbeleg für davor. -/
  historyComplete : Evidence := .unknown
  deriving Repr

inductive EnforcementDirection where
  | byFiscus | againstFiscus | another
  deriving BEq, Repr

structure Enforcement where
  right : String
  fiscus : String
  direction : EnforcementDirection
  assertedAt : Tick
  invokesStatutorySuccession : Evidence := .unknown
  deriving Repr

structure Facts where
  context : Estate
  court : ProbateCourt
  search : HeirSearch
  notice : NoticeRoute := .unknown
  costsDisproportionate : Evidence := .unknown
  right : String := ""
  claimant : String := ""
  request : CourtProofRequest := {}
  clock : ProofClock := {}
  submissions : List ProofSubmission := []
  submissionsCompleteThroughDeadline : Evidence := .unknown
  finding : Determination := {}
  enforcement : Option Enforcement := none
  deriving Repr

def Facts.costs (f : Facts) : Guard := .fact "Kosten der öffentlichen Aufforderung sind gegenüber dem Nachlassbestand unverhältnismäßig groß"
  f.costsDisproportionate [omissionId]

def Facts.noticeBefore (f : Facts) (t : Tick) : Guard := match f.notice with
  | .published call => .all [call.issued f.context f.court t,
    (match call.published.time with
     | some time => .check "Öffentliche Aufforderung ging der Feststellung voraus" (time < t)
     | none => .fact "Reihenfolge von Bekanntmachung und Feststellung bekannt" .unknown [publicCallId]),
    (match call.registrationEnds with
     | some time => .check s!"Die Anmeldungsfrist ist bei t={time} bis zur Feststellung abgelaufen" (time ≤ t)
     | none => .fact "Anmeldungsfrist vor der Feststellung abgelaufen" .unknown [publicCallId])]
  | .omitted absent => .all [.fact "Öffentliche Aufforderung ist tatsächlich unterblieben" absent [omissionId], f.costs]
  | .unknown => .fact "Festgestellt, ob öffentliche Aufforderung erging oder wirksam unterblieb" .unknown [publicCallId, omissionId]

def Facts.proofAnchor (f : Facts) : Guard × Option Tick :=
  let c := f.context
  match f.notice with
  | .published call => (call.issued c f.court c.asOf, call.registrationEnds)
  | .omitted absent =>
    (.all [.fact "Keine öffentliche Aufforderung ergangen" absent [courtRequestId],
      f.request.made c f.court f.right f.claimant c.asOf], f.request.served.time)
  | .unknown => (.fact "Maßgeblicher Weg für den Beginn der Nachweisfrist ist belegt"
      .unknown [proofId, courtRequestId], none)

def Facts.proofBoundary (f : Facts) : Option Tick := do
  let (route, time) := f.proofAnchor
  if route.established then
    let start ← time
    f.clock.boundary start
  else none

def Facts.proofComparison (f : Facts) : Guard :=
  match f.proofAnchor.2, f.proofBoundary with
  | some anchor, some deadline =>
    let remaining := if deadline ≤ f.context.asOf && f.submissionsCompleteThroughDeadline == .yes then
        Guard.bottom
      else .fact "Weiterer rechtzeitiger Nachweis bei offenem oder unvollständig belegtem Aktenstand möglich"
        (if f.submissionsCompleteThroughDeadline == .disputed then .disputed else .unknown) [proofId]
    .all [f.clock.explain anchor, .any (remaining ::
      f.submissions.map (fun item => item.timely f.context f.right f.claimant anchor deadline))]
  | some anchor, none => .all [f.clock.explain anchor,
    .fact "Rechtlich vertrauenswürdige Ablaufgrenze für den Nachweis ermittelt" .unknown [proofId]]
  | none, _ => .fact "Anwendbare zeitliche Grenze für den Nachweis ermittelt" .unknown [proofId, courtRequestId]

def Facts.exclusion (f : Facts) : Guard := .all [
  f.context.contextAt f.context.asOf,
  .check "Erbrecht und betroffene Person für die Verfahrensfrage bezeichnet" (!f.right.isEmpty && !f.claimant.isEmpty),
  f.proofAnchor.1,
  (match f.proofBoundary with
   | some limit => .check s!"Erste Marke nach Ablauf der Nachweisfrist t={limit} ist erreicht" (limit ≤ f.context.asOf)
   | none => .fact "Ablauf der rechtlich bestimmten Nachweisfrist bekannt" .unknown [proofId]),
  .fact "Aktennachweise zu diesem Erbrecht bis Fristablauf vollständig einschließlich möglicher Klageeinreichung"
    f.submissionsCompleteThroughDeadline [proofId],
  .deny f.proofComparison]

theorem Facts.exclusion_requires_elapsed_boundary (f : Facts) (support : f.exclusion.Holds true) :
    ∃ limit, f.proofBoundary = some limit ∧ limit ≤ f.context.asOf := by
  simp only [exclusion, Guard.all, Guard.Holds, if_true] at support
  have expired := support.2.2.2.1
  cases boundary : f.proofBoundary with
  | none => simp [boundary, Guard.fact, Guard.Holds] at expired
  | some limit =>
    refine ⟨limit, rfl, ?_⟩
    simpa [boundary, Guard.check, Guard.Holds] using expired

def Facts.readyToDetermine (f : Facts) (t : Tick) : Guard := .all [
  f.context.contextAt t, f.court.qualified [findingId], f.search.completed f.context t, f.noticeBefore t,
  .fact "Feststellungsverfahren ist im Übrigen entscheidungsreif einschließlich der Behandlung anhängiger Anmeldungen"
    f.finding.recordMayBeClosed [findingId, publicCallId, proofId]]

def Facts.legalFinding (f : Facts) (byTime : Tick) : Guard := .all [
  f.context.contextAt byTime, f.court.qualified [findingId],
  f.context.observe f.finding.issued "Nachlassgericht hat die Feststellung erlassen" byTime [findingId, fiscusBarId],
  .fact "Feststellung besagt, dass ein anderer Erbe als der Fiskus nicht vorhanden ist"
    f.finding.saysNoOtherHeir [findingId],
  .fact "Der konkrete Feststellungsbeschluss ist wirksam" f.finding.effective [presumptionId, fiscusBarId],
  match f.finding.issued.time with
  | some t => f.readyToDetermine t
  | none => .fact "Ermittlungsfrist und Bekanntmachungsanforderung vor der Feststellung geprüft" .unknown [findingId]]

def Facts.gate (f : Facts) (e : Enforcement) : List (Branch String) :=
  let c := f.context
  let t := e.assertedAt
  let relevant := Guard.all [c.contextAt t,
    .check "Recht und Fiskus sind bezeichnet und die Geltendmachung erfolgt von oder gegen den Fiskus"
      (!e.right.isEmpty && !e.fiscus.isEmpty && e.direction != .another),
    .fact "Der Fiskus tritt hierbei als behaupteter gesetzlicher Erbe dieses Nachlasses auf"
      e.invokesStatutorySuccession [fiscusBarId]]
  let actualFinding := f.finding.issued
  let noFindingYet := match actualFinding.occurred, actualFinding.time with
    | .no, none => .fact "Zuständige gerichtliche Feststellung bis zur Geltendmachung ausdrücklich nicht erfolgt"
        .yes [fiscusBarId]
    | .yes, some eventTime => .all [
      .fact "Verlauf der gerichtlichen Feststellung ist vollständig belegt" f.finding.historyComplete [fiscusBarId],
      if eventTime == t then .fact "Reihenfolge der Feststellung und der Geltendmachung bei gleicher Zeitmarke"
        .unknown [fiscusBarId]
      else .check s!"Erste gerichtliche Feststellung folgt bei t={eventTime} nach der Geltendmachung t={t}" (t < eventTime)]
    | .disputed, _ => .fact "Ob gerichtliche Feststellung vor Geltendmachung erging" .disputed [fiscusBarId]
    | _, _ => .fact "Ob gerichtliche Feststellung vor Geltendmachung erging" .unknown [fiscusBarId]
  let first := match actualFinding.time with
    | some eventTime => if eventTime == t then .fact "Reihenfolge bei gleicher Zeitmarke" .unknown [fiscusBarId]
      else .check "Gerichtliche Feststellung liegt vor der geprüften Geltendmachung" (eventTime < t)
    | none => .fact "Zeit der gerichtlichen Feststellung für diese Geltendmachung bekannt" .unknown [fiscusBarId]
  [branch "fiscus-enforcement-bar" e.right
    "Bis zur gerichtlichen Feststellung sperrt § 1966 die Geltendmachung von oder gegen den Fiskus als gesetzlichen Erben."
    [fiscusBarId] (.all [relevant, noFindingYet]) (some t),
   branch "fiscus-enforcement-gate-passed" e.right
    "Die gerichtliche Feststellung ist der Geltendmachung vorausgegangen. Die besondere Sperre des § 1966 greift insoweit nicht."
    [fiscusBarId, findingId] (.all [relevant, f.legalFinding t, first]) (some t)]

def Facts.findings (f : Facts) : List (Branch String) :=
  let c := f.context
  let pending := Guard.all [c.contextAt c.asOf, f.court.qualified [findingId], f.search.completed c c.asOf]
  let valid := f.legalFinding c.asOf
  let qualifiedRight := Guard.all [c.contextAt c.asOf,
    .check "Ein bestimmtes angemeldetes oder geltend gemachtes Erbrecht wird geprüft" (!f.right.isEmpty && !f.claimant.isEmpty)]
  let (trigger, anchor) := f.proofAnchor
  [branch "determination-procedure-required" c.estate
    "Nach fruchtlosem Ablauf der angemessenen Ermittlungsfrist muss das Nachlassgericht die Feststellung nach § 1964 herbeiführen."
    [findingId] pending,
   branch "determine-no-other-heir" c.estate
    "Im entscheidungsreifen Verfahren muss das Nachlassgericht feststellen, dass ein anderer Erbe als der Fiskus nicht vorhanden ist."
    [findingId] (f.readyToDetermine c.asOf),
   branch "public-call-required" c.estate
    "Vor der Feststellung ist eine öffentliche Aufforderung zur Anmeldung der Erbrechte nach den Aufgebotsvorschriften erforderlich."
    [publicCallId] (.all [pending, .deny f.costs]),
   branch "public-call-may-be-omitted" c.estate
    "Wegen unverhältnismäßiger Kosten gegenüber dem Nachlassbestand darf die öffentliche Aufforderung unterbleiben."
    [omissionId] (.all [pending, f.costs]),
   branch "individual-proof-period-starts" f.right
    "Ohne öffentliche Aufforderung beginnt die Nachweisfrist für dieses Erbrecht mit der wirksamen gerichtlichen Aufforderung."
    [courtRequestId] (.all [qualifiedRight,
      match f.notice with
      | .omitted _ => trigger
      | .published _ => .bottom
      | .unknown => .fact "Öffentliche Aufforderung tatsächlich unterblieben" .unknown [courtRequestId]]) anchor,
   branch "inheritance-right-proven-in-time" f.right
    "Dieses Erbrecht oder seine Geltendmachung durch Klage gegen den Fiskus wurde dem Nachlassgericht fristgerecht nachgewiesen."
    [proofId] (.all [qualifiedRight, trigger, f.proofComparison]),
   branch "inheritance-right-disregarded-in-procedure" f.right
    "Dieses Erbrecht bleibt im Feststellungsverfahren wegen fehlenden fristgerechten Nachweises unberücksichtigt."
    [proofId] f.exclusion f.proofBoundary,
   branch "no-other-heir-determination-observed" c.estate
    "Das Nachlassgericht hat rechtlich wirksam festgestellt, dass ein anderer Erbe als der Fiskus nicht vorhanden ist."
    [findingId, publicCallId, omissionId] valid f.finding.issued.time,
   branch "fiscus-statutory-heir-presumed" c.estate
    "Die gerichtliche Feststellung begründet die widerlegbare Vermutung, dass der Fiskus gesetzlicher Erbe ist."
    [presumptionId, findingId] valid f.finding.issued.time] ++ f.enforcement.elim [] f.gate

def Facts.toPackageCase (f : Facts) : PackageCase := packageCase f.context f.findings
  ["Anmeldungs-, Nachweis- und Ermittlungsfristen sind unterschiedliche rechtsgeprüfte Eingaben. Ein offener oder falsch zugeordneter Kalenderbeleg lässt die Fristfrage offen.",
   "Aufgebotsverfahren, fortbestehende Beschlusswirkung, Zuständigkeit nach FamFG und sonstige Zulässigkeit bleiben gesonderte Befunde.",
   "Die Feststellung begründet eine widerlegbare Vermutung. Die materielle Erbfolge nach § 1936 und der Bestand des geltend gemachten Rechts werden gesondert beurteilt."]

end Fiscus
namespace Examples

private def ctx (id description : String) : Estate :=
  ⟨id, description, "E", "Nachlass N", 2, 60, .yes, .yes⟩

private def court : ProbateCourt := ⟨"Amtsgericht N als Nachlassgericht", .yes⟩

private def pendingHeir : Claim.Facts := {
  context := ctx "E1958-before-acceptance" "Ein Gläubiger will bei t=8 einen Nachlassanspruch gerichtlich gegen H verfolgen. Die erste Annahme ist bei t=12 belegt."
  claim := "Nachlassforderung A"
  defendant := "H"
  role := .heir
  assertedAt := 8
  estateClaim := .yes
  judicial := .yes
  defendantIsHeir := .yes
  acceptance := .first 12 .yes }

private def afterAcceptance : Claim.Facts := { pendingHeir with
  context := ctx "E1958-after-acceptance" "Der Gläubiger will denselben Nachlassanspruch nach der ersten wirksamen Annahme gerichtlich verfolgen."
  assertedAt := 13 }

private def extrajudicial : Claim.Facts := { pendingHeir with
  context := ctx "E1958-extrajudicial" "Der Gläubiger mahnt H vor der Annahme ausschließlich außergerichtlich."
  judicial := .no }

private def personalClaim : Claim.Facts := { pendingHeir with
  context := ctx "E1958-personal-claim" "Die eingeklagte Forderung betrifft eine eigene Verbindlichkeit des H."
  estateClaim := .no }

private def acceptanceUnknown : Claim.Facts := { pendingHeir with
  context := ctx "E1958-acceptance-open" "Der Annahmestand bei Geltendmachung ist ungeklärt."
  acceptance := .unknown }

private def unverifiedAcceptanceDate : Claim.Facts := { pendingHeir with
  context := ctx "E1958-date-disproven" "Eine behauptete erste Annahme bei t=4 wurde widerlegt. Der wirkliche Annahmestand bei Klageerhebung bleibt offen."
  acceptance := .first 4 .no }

private def disputedAcceptance : Claim.Facts := { pendingHeir with
  context := ctx "E1958-acceptance-disputed" "Die Belege zum Annahmestand bei Geltendmachung widersprechen einander."
  acceptance := .disputed }

private def claimAgainstCurator : Claim.Facts := { pendingHeir with
  context := ctx "E1960-curator-exception" "Der Gläubiger geht vor Annahme gegen P vor. P wurde bei t=6 für denselben Nachlass und diese Forderung bestellt."
  defendant := "P"
  role := .curator
  credentials := some ⟨"P", "Nachlass N", court, .at 6, .yes⟩ }

private def wrongCurator : Claim.Facts := { claimAgainstCurator with
  context := ctx "E1960-curator-other-estate" "Der vorgelegte Bestellungsnachweis des P betrifft den Nachlass eines anderen Erblassers."
  credentials := some ⟨"P", "Nachlass F", court, .at 6, .yes⟩ }

private def election (c : Estate) : InheritanceAvoidance.Link :=
  let originalContext : InheritanceAcceptance.Context :=
    ⟨c.id, c.description, c.decedent, c.estate, "H", c.fallAt, c.asOf, c.applicableText, c.deathEstablished⟩
  let ground : InheritanceAcceptance.Ground := {
    id := "S"
    kind := .statutory
    directlyCalled := .yes
    knewDevolution := .at 3
    knewBasis := .at 3
    decedentLastDomicileOnlyAbroad := .no
    heirAbroadAtStart := .no
    stayAssessedAt := some 3
    deadline := {
      appliesFrom := some 3
      period := some .sixWeeks
      firstAfterRegularEnd := some 20
      regularBoundaryEstablished := .yes
      forceMajeureProtection := .no
      incapacityProtection := .no } }
  let event : InheritanceAcceptance.ActionEvent := {
    id := "R"
    estate := c.estate
    heir := "H"
    kind := .disclaim
    declaredAt := 9
    time := 9
    scope := .specified ["S"]
    happened := .yes
    actor := .heir
    actorAuthorized := .yes
    conditioned := .no
    fixedToTime := .no
    mistakeAsToGround := .no
    toProbateCourt := .yes
    form := .probateRecord
    courtRecordUnderBeurkG := .yes }
  { context := originalContext
    original := {
      context := originalContext
      grounds := [ground]
      events := [event]
      groundsClosed := .yes
      eventsClosed := .yes
      treasuryAsRecipient := .no }
    basisId := "S"
    scopeOtherwiseValid := .yes }

private def management : InterimAct.Facts := {
  link := election (ctx "E1959-management" "H ließ ein undichtes Nachlassdach bei t=5 sichern, schlug bei t=9 aus und K rückt nach.")
  disclaimerId := "R"
  kind := .management
  act := "Notmaßnahme Dach"
  actorOrRecipient := "H"
  occurred := .at 5
  concernsEstate := .yes
  successor := ⟨"K", .yes⟩ }

private def openSuccessor : InterimAct.Facts := { management with
  link := election (ctx "E1959-successor-open" "Die Nachlassmaßnahme und die Ausschlagung stehen fest. Der bezeichnete mögliche Nachrücker K ist noch ungeklärt.")
  successor := ⟨"K", .unknown⟩ }

private def disposition : InterimAct.Facts := { management with
  link := election (ctx "E1959-urgent-disposition" "Verderbliche Nachlassware wird bei t=5 wirksam übertragen und konnte ohne Schaden nicht länger aufbewahrt werden. Ausschlagung folgt bei t=9.")
  kind := .disposition
  act := "Übereignung der Nachlassware"
  cannotDelayWithoutHarm := .yes
  dispositionOtherwiseEffective := .yes
  successor := ⟨"K", .unknown⟩ }

private def delayPossible : InterimAct.Facts := { disposition with
  link := election (ctx "E1959-delay-possible" "Die geprüfte Verfügung hätte ohne Nachteil bis nach der Ausschlagung verschoben werden können.")
  cannotDelayWithoutHarm := .no }

private def lateDisposition : InterimAct.Facts := { disposition with
  link := election (ctx "E1959-after-renunciation" "Die Verfügung findet erst bei t=10 nach wirksamer Ausschlagung bei t=9 statt.")
  occurred := .at 10 }

private def transaction : InterimAct.Facts := { management with
  link := election (ctx "E1959-to-heir" "Eine empfangsbedürftige Erklärung musste H als Erben gegenüber vorgenommen werden, geschah wirksam bei t=5 und H schlug später aus.")
  kind := .transactionToHeir
  act := "Erklärung MA-1 gegenüber H als Erben"
  requiredToBeMadeToHeir := .yes
  actuallyEffectiveToHeir := .yes }

private def ordinaryRecipient : InterimAct.Facts := { transaction with
  link := election (ctx "E1959-recipient-in-another-role" "Das an H gerichtete Rechtsgeschäft musste nicht gegenüber dem Erben als solchem vorgenommen werden.")
  requiredToBeMadeToHeir := .no }

private def protect : Security.Facts := {
  context := ctx "E1960-secure-before-acceptance" "Keine Annahme bis t=60. Wegen drohendem Verlust von Bargeld ist eine Hinterlegung rechtlich begründet und bei t=6 angeordnet."
  court
  phase := ⟨.noneThrough 60 .yes, .no, .no⟩
  needForSecurity := .yes
  chosenMeasure := .depositMoney
  proportionateChoice := .yes
  order := .at 6
  issueInCuratorship := .yes }

private def unknownHeir : Security.Facts := { protect with
  context := ctx "E1960-unknown-heir" "Ermittlung ergab weiterhin einen unbekannten Erben. Ein Inventar ist zur Sicherung erforderlich und rechtlich geeignet."
  phase := ⟨.unknown, .yes, .unknown⟩
  chosenMeasure := .inventory
  order := .absent }

private def uncertainAcceptance : Security.Facts := { protect with
  context := ctx "E1960-acceptance-uncertain" "H ist identifiziert. Ob H angenommen hat, bleibt nach geprüfter Aktenlage tatsächlich ungewiss; die Sicherung ist erforderlich."
  phase := ⟨.unknown, .no, .yes⟩
  chosenMeasure := .seal }

private def noSecurityNeed : Security.Facts := { protect with
  context := ctx "E1960-need-refuted" "Der Nachlass ist unabhängig von gerichtlicher Sicherung hinreichend geschützt."
  needForSecurity := .no }

private def creditorRequest : Security.Facts := { noSecurityNeed with
  context := ctx "E1961-creditor-request" "Ein berechtigter Gläubiger beantragt bei unbekanntem Erben die Pflegerbestellung für seinen konkret beabsichtigten Prozess gegen den Nachlass."
  phase := ⟨.unknown, .yes, .no⟩
  chosenMeasure := .appointCurator
  order := .absent
  application := some ⟨"Gläubiger G", "Nachlassforderung A", .at 5, .yes, .yes, .yes, .yes⟩ }

private def generalInquiry : Security.Facts := { creditorRequest with
  context := ctx "E1961-no-litigation-purpose" "G bittet nur um allgemeine Auskunft und verfolgt mit dem Antrag keine gerichtliche Geltendmachung."
  application := some ⟨"Gläubiger G", "Nachlassforderung A", .at 5, .yes, .yes, .no, .yes⟩ }

private def uncertainNeed : Security.Facts := { creditorRequest with
  context := ctx "E1961-standing-open" "Rechtsschutzbedarf und Zweck sind belegt. Die Berechtigung gerade dieses Antragstellers muss noch geprüft werden."
  application := some ⟨"Gläubiger G", "Nachlassforderung A", .at 5, .unknown, .yes, .yes, .yes⟩ }

private def unrelatedCompetence : Security.Facts := { protect with
  context := ctx "E1962-other-proceeding" "Die Zuständigkeit wird für ein anderes gerichtliches Verfahren abgefragt, das keine Nachlasspflegschaft betrifft."
  issueInCuratorship := .no }

private def maintenance : MotherSupport.Facts := {
  context := ctx "E1963-child-share" "Bei Erbfall werden Zwillinge als mögliche Erben erwartet. Die vor der Entbindung mittellose Mutter und das bezeichnete erwartete Kind sind belegt. Ein weiterer Erbe ist berufen."
  mother := "M"
  child := "Kind K"
  birthOfHeirExpectedAtFall := .yes
  motherOfExpectedHeir := .yes
  cannotSupportHerself := .yes
  notYetDeliveredAtAssessment := .yes
  otherHeirsCalled := .yes }

private def onlyChild : MotherSupport.Facts := { maintenance with
  context := ctx "E1963-estate-source" "Der erwartete Erbe ist nach dokumentierter Prüfung der einzige berufene Erbe. Die Mutter kann sich vor Entbindung nicht selbst unterhalten."
  otherHeirsCalled := .no }

private def otherHeirsOpen : MotherSupport.Facts := { maintenance with
  context := ctx "E1963-other-heirs-open" "Der grundsätzliche Unterhaltsbedarf ist belegt; ob weitere Erben berufen sind, ist offen."
  otherHeirsCalled := .unknown }

private def delivered : MotherSupport.Facts := { maintenance with
  context := ctx "E1963-delivered" "Die Mutter hat inzwischen entbunden. Sie verlangt Unterhalt für den späteren Bewertungszeitpunkt."
  notYetDeliveredAtAssessment := .no }

private def ableToSupport : MotherSupport.Facts := { maintenance with
  context := ctx "E1963-no-need" "Die werdende Mutter kann sich nach gesonderter Feststellung selbst unterhalten."
  cannotSupportHerself := .no }

private def published : Fiscus.PublicCall := ⟨.at 8, .yes, some 20, .yes⟩
private def right := "Erbrecht R"
private def claimant := "A"

private def proofOfRight (t : Tick) : Fiscus.ProofSubmission :=
  ⟨right, claimant, .at t, .yes, .establishesRight .yes⟩

private def proofOfSuit (t : Tick) (receivedByCourt : Evidence := .yes) : Fiscus.ProofSubmission :=
  ⟨right, claimant, .at t, receivedByCourt, .establishesSuit .yes .yes (.at 33)⟩

private def treasuryAssertion (t : Tick) (direction : Fiscus.EnforcementDirection := .againstFiscus) : Fiscus.Enforcement :=
  ⟨"Nachlassforderung Y", "zuständiger Fiskus", direction, t, .yes⟩

private def fiscalBase : Fiscus.Facts := {
  context := ctx "E1964-before-finding" "Die angemessene Ermittlungsfrist ist bei t=12 erfolglos verstrichen. Trotz vollständiger Ausschlussakte und öffentlicher Anmeldung liegt noch keine Feststellung vor."
  court
  search := ⟨.at 12, .yes, .yes⟩
  notice := .published published
  costsDisproportionate := .no
  right
  claimant
  clock := ⟨some 20, some 40, .yes⟩
  submissionsCompleteThroughDeadline := .yes
  finding := { issued := .absent, recordMayBeClosed := .yes, historyComplete := .yes }
  enforcement := some (treasuryAssertion 45) }

private def fiscalFound : Fiscus.Facts := { fiscalBase with
  context := ctx "E1964-finding" "Nach ordentlicher Bekanntmachung und ergebnislosem Ablauf erfolgt die wirksame gerichtliche Feststellung bei t=45. Bei t=46 soll ein Recht gegen den Fiskus geltend gemacht werden."
  finding := ⟨.at 45, .yes, .yes, .yes, .yes⟩
  enforcement := some (treasuryAssertion 46) }

private def enforcementByFiscus : Fiscus.Facts := { fiscalFound with
  context := ctx "E1966-fiscus-already-asserts" "Der Fiskus macht bei t=44 ein Recht als gesetzlicher Erbe geltend. Die vollständige Akte belegt die erste Feststellung erst bei t=45."
  enforcement := some (treasuryAssertion 44 .byFiscus) }

private def enforcementSameMark : Fiscus.Facts := { fiscalFound with
  context := ctx "E1966-same-time" "Feststellung und Geltendmachung haben dieselbe Zeitmarke. Ihre Reihenfolge ist offen."
  enforcement := some (treasuryAssertion 45) }

private def noKnownFinding : Fiscus.Facts := { fiscalBase with
  context := ctx "E1964-finding-open" "Eine wirksame Feststellung ist weder belegt noch ausdrücklich ausgeschlossen. Der Gläubiger möchte gegen den Fiskus vorgehen."
  finding := { recordMayBeClosed := .yes } }

private def heirFound : Fiscus.Facts := { fiscalBase with
  context := ctx "E1964-other-heir-identified" "Ein anderer Erbe wurde bereits innerhalb der Ermittlungsfrist identifiziert."
  search := ⟨.at 12, .yes, .no⟩ }

private def prematureFinding : Fiscus.Facts := { fiscalFound with
  context := ctx "E1965-call-too-late" "Der vermeintliche Feststellungsbeschluss bei t=15 liegt vor der öffentlichen Aufforderung bei t=16."
  notice := .published ⟨.at 16, .yes, some 20, .yes⟩
  finding := ⟨.at 15, .yes, .yes, .yes, .yes⟩ }

private def beforeRegistrationEnd : Fiscus.Facts := { fiscalFound with
  context := ctx "E1965-registration-still-open" "Die öffentliche Aufforderung erging bei t=8. Das Nachlassgericht entscheidet vermeintlich schon bei t=17 vor dem bekanntgegebenen Ende der Anmeldungsfrist bei t=20."
  finding := ⟨.at 17, .yes, .yes, .yes, .yes⟩ }

private def omitted : Fiscus.Facts := { fiscalBase with
  context := ctx "E1965-individual-start" "Öffentliche Aufforderung unterbleibt wegen unverhältnismäßiger Kosten. Gericht fordert A bei t=23 zum Nachweis des Erbrechts oder der Klage auf. Rechtsgeprüfter Ablauf liegt unmittelbar vor t=44."
  notice := .omitted .yes
  costsDisproportionate := .yes
  request := ⟨.at 23, right, claimant, .yes⟩
  clock := ⟨some 23, some 44, .yes⟩ }

private def noRequest : Fiscus.Facts := { omitted with
  context := ctx "E1965-individual-request-open" "Es ist keine öffentliche Aufforderung ergangen. Ob das Gericht den für R erforderlichen Nachweis angefordert hat, bleibt offen."
  request := { right, claimant }
  clock := {} }

private def wrongClock : Fiscus.Facts := { omitted with
  context := ctx "E1965-incorrect-deadline-anchor" "Der einzige Kalenderbeleg nennt t=20 als Fristbeginn und passt nicht zur gerichtlichen Aufforderung bei t=23."
  clock := ⟨some 20, some 40, .yes⟩ }

private def directProof : Fiscus.Facts := { fiscalBase with
  context := ctx "E1965-proof-of-right" "A weist sein Recht dem Nachlassgericht bei t=39 nach. t=40 ist die erste Zeitmarke nach Ablauf der Nachweisfrist."
  submissions := [proofOfRight 39] }

private def lateProof : Fiscus.Facts := { fiscalBase with
  context := ctx "E1965-late-proof" "Dem Nachlassgericht wird das Erbrecht erst bei der ersten Zeitmarke nach Ablauf der Nachweisfrist t=40 nachgewiesen. Die Akte zum vorherigen Nachweis ist vollständig."
  submissions := [proofOfRight 40] }

private def lawsuitProof : Fiscus.Facts := { fiscalBase with
  context := ctx "E1965-proof-of-suit" "Klage gegen den Fiskus wegen desselben Rechts bei t=33. A weist die Erhebung gegenüber dem Nachlassgericht bei t=38 nach."
  submissions := [proofOfSuit 38] }

private def lawsuitAlone : Fiscus.Facts := { fiscalBase with
  context := ctx "E1965-suit-without-court-proof" "Die Klage wurde bei t=33 erhoben, aber der Nachweis der Klage ging nur an eine andere Stelle. Die Akte beim Nachlassgericht ist vollständig."
  submissions := [proofOfSuit 38 .no] }

private def proofLedgerOpen : Fiscus.Facts := { fiscalBase with
  context := ctx "E1965-proof-ledger-open" "Die Anmelde- und Nachweisfrist sind bekannt und abgelaufen. Die Akte über zeitgerecht beim Nachlassgericht eingegangene Nachweise ist unvollständig."
  submissionsCompleteThroughDeadline := .unknown }

private def enforcementAfterOmission : Fiscus.Facts := { omitted with
  context := ctx "E1966-after-lawful-omission" "Die Anmeldeaufforderung durfte entfallen. Nach entschiedenen Nachweisfragen wird bei t=46 wirksam festgestellt; der Fiskus handelt bei t=48 als gesetzlicher Erbe."
  finding := ⟨.at 46, .yes, .yes, .yes, .yes⟩
  enforcement := some (treasuryAssertion 48 .byFiscus) }

private def noSpecialRole : Fiscus.Facts := { fiscalBase with
  context := ctx "E1966-fiscus-in-other-role" "Eine Forderung wird gegen den Fiskus aus seiner eigenständigen Rolle geltend gemacht, ohne Bezug zur gesetzlichen Erbfolge."
  enforcement := some { (treasuryAssertion 45) with invokesStatutorySuccession := .no } }

def cases : List PackageCase :=
  List.map Claim.Facts.toPackageCase
    [pendingHeir, afterAcceptance, extrajudicial, personalClaim, acceptanceUnknown, unverifiedAcceptanceDate,
      disputedAcceptance, claimAgainstCurator, wrongCurator] ++
  List.map InterimAct.Facts.toPackageCase
    [management, openSuccessor, disposition, delayPossible, lateDisposition, transaction, ordinaryRecipient] ++
  List.map Security.Facts.toPackageCase
    [protect, unknownHeir, uncertainAcceptance, noSecurityNeed, creditorRequest, generalInquiry, uncertainNeed, unrelatedCompetence] ++
  [maintenance, onlyChild, otherHeirsOpen, delivered, ableToSupport].map MotherSupport.Facts.toPackageCase ++
  [fiscalBase, fiscalFound, enforcementByFiscus, enforcementSameMark, noKnownFinding, heirFound, prematureFinding,
    beforeRegistrationEnd, omitted, noRequest, wrongClock, directProof, lateProof, lawsuitProof, lawsuitAlone, proofLedgerOpen,
    enforcementAfterOmission, noSpecialRole].map Fiscus.Facts.toPackageCase

end Examples

private def supported (findings : List (Branch String)) (id : String) : Bool :=
  findings.any (fun b => b.id == id && b.guard.established)

private def refuted (findings : List (Branch String)) (id : String) : Bool :=
  findings.any (fun b => b.id == id && b.guard.established false)

private def unresolved (findings : List (Branch String)) (id : String) : Bool :=
  findings.any (fun b => b.id == id && !b.guard.established && !b.guard.established false)

open Examples in
theorem claimChecked :
    supported pendingHeir.findings "pending-heir-bar" = true ∧
    refuted afterAcceptance.findings "pending-heir-bar" = true ∧
    refuted extrajudicial.findings "pending-heir-bar" = true ∧
    refuted personalClaim.findings "pending-heir-bar" = true ∧
    unresolved acceptanceUnknown.findings "pending-heir-bar" = true ∧
    unresolved unverifiedAcceptanceDate.findings "pending-heir-bar" = true ∧
    unresolved disputedAcceptance.findings "pending-heir-bar" = true ∧
    supported claimAgainstCurator.findings "curator-exception" = true ∧
    refuted claimAgainstCurator.findings "pending-heir-bar" = true ∧
    refuted wrongCurator.findings "curator-exception" = true := by decide

open Examples in
theorem interimActsChecked :
    supported management.findings "interim-estate-management" = true ∧
    unresolved openSuccessor.findings "interim-estate-management" = true ∧
    supported disposition.findings "urgent-disposition-preserved" = true ∧
    refuted delayPossible.findings "urgent-disposition-preserved" = true ∧
    refuted lateDisposition.findings "urgent-disposition-preserved" = true ∧
    supported transaction.findings "transaction-to-heir-preserved" = true ∧
    refuted ordinaryRecipient.findings "transaction-to-heir-preserved" = true := by decide

open Examples in
theorem securityChecked :
    supported protect.findings "security-before-acceptance" = true ∧
    supported protect.findings "security-order-observed" = true ∧
    supported unknownHeir.findings "security-uncertain-heir-or-acceptance" = true ∧
    supported unknownHeir.findings "security-measure-permitted" = true ∧
    refuted unknownHeir.findings "security-order-observed" = true ∧
    supported uncertainAcceptance.findings "security-uncertain-heir-or-acceptance" = true ∧
    refuted noSecurityNeed.findings "security-measure-permitted" = true ∧
    supported creditorRequest.findings "curator-required-on-request" = true ∧
    refuted creditorRequest.findings "security-measure-permitted" = true ∧
    refuted generalInquiry.findings "curator-required-on-request" = true ∧
    unresolved uncertainNeed.findings "curator-required-on-request" = true ∧
    supported protect.findings "probate-court-substitutes" = true ∧
    refuted unrelatedCompetence.findings "probate-court-substitutes" = true := by decide

open Examples in
theorem maintenanceChecked :
    supported maintenance.findings "mothers-support-from-child-share" = true ∧
    supported maintenance.findings "measure-child-share-as-one" = true ∧
    supported onlyChild.findings "mothers-support-from-estate" = true ∧
    refuted onlyChild.findings "measure-child-share-as-one" = true ∧
    supported otherHeirsOpen.findings "expectant-mother-maintenance" = true ∧
    unresolved otherHeirsOpen.findings "mothers-support-from-child-share" = true ∧
    unresolved otherHeirsOpen.findings "mothers-support-from-estate" = true ∧
    refuted delivered.findings "expectant-mother-maintenance" = true ∧
    refuted ableToSupport.findings "expectant-mother-maintenance" = true := by decide

open Examples in
theorem proofProcedureChecked :
    fiscalBase.proofBoundary = some 40 ∧
    supported omitted.findings "public-call-may-be-omitted" = true ∧
    supported omitted.findings "individual-proof-period-starts" = true ∧ omitted.proofBoundary = some 44 ∧
    noRequest.proofBoundary = none ∧ wrongClock.proofBoundary = none ∧
    unresolved noRequest.findings "inheritance-right-disregarded-in-procedure" = true ∧
    supported directProof.findings "inheritance-right-proven-in-time" = true ∧
    refuted directProof.findings "inheritance-right-disregarded-in-procedure" = true ∧
    supported lateProof.findings "inheritance-right-disregarded-in-procedure" = true ∧
    supported lawsuitProof.findings "inheritance-right-proven-in-time" = true ∧
    supported lawsuitAlone.findings "inheritance-right-disregarded-in-procedure" = true ∧
    unresolved proofLedgerOpen.findings "inheritance-right-proven-in-time" = true ∧
    unresolved proofLedgerOpen.findings "inheritance-right-disregarded-in-procedure" = true := by decide

open Examples in
theorem determinationChecked :
    supported fiscalBase.findings "public-call-required" = true ∧
    supported fiscalBase.findings "determine-no-other-heir" = true ∧
    refuted fiscalBase.findings "fiscus-statutory-heir-presumed" = true ∧
    supported fiscalFound.findings "fiscus-statutory-heir-presumed" = true ∧
    refuted heirFound.findings "determine-no-other-heir" = true ∧
    refuted prematureFinding.findings "fiscus-statutory-heir-presumed" = true ∧
    refuted beforeRegistrationEnd.findings "fiscus-statutory-heir-presumed" = true ∧
    unresolved noKnownFinding.findings "fiscus-statutory-heir-presumed" = true := by decide

open Examples in
theorem fiscusGateChecked :
    supported fiscalBase.findings "fiscus-enforcement-bar" = true ∧
    supported fiscalFound.findings "fiscus-enforcement-gate-passed" = true ∧
    refuted fiscalFound.findings "fiscus-enforcement-bar" = true ∧
    supported enforcementByFiscus.findings "fiscus-enforcement-bar" = true ∧
    refuted enforcementByFiscus.findings "fiscus-enforcement-gate-passed" = true ∧
    supported enforcementAfterOmission.findings "fiscus-enforcement-gate-passed" = true ∧
    unresolved enforcementSameMark.findings "fiscus-enforcement-bar" = true ∧
    unresolved enforcementSameMark.findings "fiscus-enforcement-gate-passed" = true ∧
    unresolved noKnownFinding.findings "fiscus-enforcement-bar" = true ∧
    refuted noSpecialRole.findings "fiscus-enforcement-bar" = true := by decide

def package : Package :=
  ⟨"estate-interim-administration", "BGB §§ 1958–1966 – Nachlasssicherung und Fiskuserbschaft", Examples.cases⟩

end GermanLegalLean.BGB.EstateInterimAdministration
