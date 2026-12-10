import GermanLegalLean.Statutes.BGB.TestamentaryExecutorDuties

namespace GermanLegalLean.BGB.TestamentaryExecutorLitigation

open EstatePartition (Scope)
open InheritanceAcceptance (Observed)
open TestamentaryExecutorAppointment (OfficeKey)
open TestamentaryExecutorAssumption (AppointmentRef)
open TestamentaryExecutorDuties (Administration EstateAsset OfficeState)

abbrev exclusiveSource := "bgb.2212.1.judicial-assertion-of-a-managed-estate-right"
abbrev defendantsSource := "bgb.2213.1.1.heir-or-executor-as-defendant"
abbrev noManagementSource := "bgb.2213.1.2.only-heir-if-executor-lacks-administration"
abbrev portionSource := "bgb.2213.1.3.compulsory-portion-claim-against-heir-only"
abbrev noAcceptanceBarSource := "bgb.2213.2.1.section-1958-does-not-apply-to-executor"
abbrev toleranceSource := "bgb.2213.3.1.demand-tolerance-of-enforcement-against-managed-estate-assets"
abbrev personalCreditorSource := "bgb.2214.1.personal-creditor-of-heir-cannot-reach-managed-estate-assets"

private def fact (label : String) (e : Evidence) (refs : List String) : Guard := .fact label e refs
private def gap (label : String) (refs : List String) : Guard := fact label .unknown refs

private def emit (id subject outcome : String) (refs : List String) (g : Guard) (atTime : Tick) :
    Branch String :=
  ⟨id, refs, subject, outcome, g, if g.established then some atTime else none⟩

/-- Die laufende Verwaltung wird am Zeitpunkt der konkreten Prozessfrage festgestellt. -/
inductive ManagementAt where
  | entrusted (administration : Administration) (currentlyApplies : Evidence)
  | noAuthority (scopeAndTimeVerified : Evidence)
  | unknown | disputed
  deriving Repr

private def ManagementAt.unlinked (m : ManagementAt) (o : OfficeState) : Bool :=
  match m with
  | .entrusted a _ => a.office != o.ref || a.scope.subject.isEmpty
  | _ => false

def ManagementAt.applies (m : ManagementAt) (o : OfficeState) (source : String) : Guard :=
  let refs := [source]
  if m.unlinked o then gap "Verwaltungsbefund ist der Amtsstellung und einem bestimmten Umfang zugeordnet" refs
  else match m with
  | .entrusted a active => .all [a.duty o,
      fact "Genau dieser Verwaltungsauftrag besteht im geprüften Zeitpunkt fort" active refs]
  | .noAuthority .yes => .all [o.operative refs,
      fact "Verwaltungsbefugnis besteht im konkreten Umfang und Zeitpunkt" .no refs]
  | .noAuthority .disputed => fact "Das Fehlen der Verwaltungsbefugnis ist streitig" .disputed refs
  | .noAuthority _ => gap "Das Fehlen einer Verwaltungsbefugnis ist für Umfang und Zeitpunkt geprüft" refs
  | .unknown => gap "Der Verwaltungsauftrag am maßgeblichen Zeitpunkt ist geklärt" refs
  | .disputed => fact "Der Verwaltungsauftrag am maßgeblichen Zeitpunkt ist streitig" .disputed refs

def ManagementAt.covers (m : ManagementAt) (a : EstateAsset) (o : OfficeState) (source : String) :
    Guard :=
  .all [.check "Gegenstand und Amtsstellung sind im selben Nachlass bezeichnet"
      (a.office == o.ref && !a.id.isEmpty),
    match m with
    | .entrusted assigned _ => .all [m.applies o source, a.within assigned o source]
    | _ => m.applies o source]

structure Lawsuit where
  estate : OfficeKey
  caseId : String
  court : String
  asAt : Tick
  concernsThesePartiesAndThisDemand : Evidence := .unknown
  deriving Repr

def Lawsuit.bound (s : Lawsuit) (o : OfficeState) (refs : List String) : Guard := .all [
  o.context.bound refs,
  .check "Prozessfrage, Nachlass, Gericht und Prüfzeitpunkt sind aufeinander bezogen"
    (s.estate == o.context.key && !s.caseId.isEmpty && !s.court.isEmpty &&
      s.asAt == o.atTime && o.context.fall ≤ s.asAt && s.asAt ≤ o.context.asOf),
  fact "Die gerichtliche Geltendmachung ist diesen Beteiligten und diesem Begehren rechtlich zugeordnet"
    s.concernsThesePartiesAndThisDemand refs]

inductive OutgoingClaimant where
  | executor (person : String)
  | heir (person : String)
  | other (person : String)
  | unknown | disputed
  deriving Repr

structure RightReview where
  suit : Lawsuit
  right : EstateAsset
  claimant : OutgoingClaimant
  management : ManagementAt
  suitConcernsThisEstateRight : Evidence := .unknown
  deriving Repr

def RightReview.exclusive (r : RightReview) (o : OfficeState) : Guard :=
  let refs := [exclusiveSource]
  .all [r.suit.bound o refs, r.management.covers r.right o exclusiveSource,
    fact "Der Gegenstand ist das im bezeichneten Prozess geltend gemachte Recht des Nachlasses"
      r.suitConcernsThisEstateRight refs]

def RightReview.assertableByClaimant (r : RightReview) (o : OfficeState) : Guard :=
  let refs := [exclusiveSource]
  .all [r.exclusive o,
    match r.claimant with
    | .executor person => .check "Partei ist der konkrete Amtsinhaber" (person == o.accepted.person)
    | .heir _ | .other _ => .bottom
    | .unknown => gap "Die Rolle der prozessführenden Partei ist geklärt" refs
    | .disputed => fact "Die Rolle der prozessführenden Partei ist streitig" .disputed refs]

def RightReview.findings (r : RightReview) (o : OfficeState) : List (Branch String) := [
  emit "2212-executor-alone-has-statutory-standing-for-managed-right" r.right.id
    "Für das konkret verwaltete Recht ist die gesetzliche Prozessführung dem Testamentsvollstrecker vorbehalten."
    [exclusiveSource] (r.exclusive o) o.atTime,
  emit "2212-current-claimant-is-the-executor-authorized-to-assert-this-right" r.suit.caseId
    "Gerade die bezeichnete Partei darf das Recht in ihrer Stellung als Testamentsvollstrecker gerichtlich geltend machen."
    [exclusiveSource] (r.assertableByClaimant o) o.atTime]

inductive HeirAcceptance where
  | firstEffectiveAcceptance (atTime : Tick) (identifiedFirstLegallyEffectiveAcceptance : Evidence)
  | unacceptedThrough (checkedThrough : Tick) (complete : Evidence)
  | unknown | disputed
  deriving Repr

def HeirAcceptance.byFiling (a : HeirAcceptance) (o : OfficeState) (source : String) : Guard :=
  let refs := [source]
  match a with
  | .firstEffectiveAcceptance t .yes =>
    if o.context.fall ≤ t && t ≤ o.context.asOf && t != o.atTime then
      .check "Die erste wirksame Annahme war bei gerichtlicher Geltendmachung bereits erfolgt" (t < o.atTime)
    else gap "Wirksame Annahme und gerichtliche Geltendmachung sind im erfassten Verlauf zeitlich eindeutig zugeordnet" refs
  | .firstEffectiveAcceptance _ .disputed =>
    fact "Der Zeitpunkt der ersten wirksamen Annahme ist streitig" .disputed refs
  | .firstEffectiveAcceptance _ _ => gap "Die erste rechtlich wirksame Annahme ist bestätigt" refs
  | .unacceptedThrough t e =>
    if o.atTime ≤ t && t ≤ o.context.asOf then
      match e with
      | .yes => fact "Wirksame Annahme liegt am maßgeblichen Zeitpunkt vor" .no refs
      | .disputed => fact "Die Prüfung der Annahmeerklärungen und Annahmetatbestände ist streitig" .disputed refs
      | _ => gap "Eine Annahme bis zur Geltendmachung ist ergebnisoffen geprüft" refs
    else gap "Der Nachweis fehlender Annahme deckt den Zeitpunkt der Geltendmachung ab" refs
  | .unknown => gap "Annahme bis zur gerichtlichen Geltendmachung ist geprüft" refs
  | .disputed => fact "Annahme bis zur gerichtlichen Geltendmachung ist streitig" .disputed refs

structure HeirParty where
  estate : OfficeKey
  person : String
  heirOfEstateAtThisTime : Evidence := .unknown
  acceptance : HeirAcceptance := .unknown
  deriving Repr

def HeirParty.bound (h : HeirParty) (o : OfficeState) (source : String) : Guard :=
  let refs := [source]
  .all [.check "Der benannte Erbe gehört zu diesem Nachlass und ist vom verstorbenen Erblasser verschieden"
      (h.estate == o.context.key && !h.person.isEmpty && h.person != o.context.will.testator),
    fact "Die bezeichnete Person ist für diese Prozessfrage Erbe dieses Nachlasses" h.heirOfEstateAtThisTime refs]

inductive Liability where
  | estateDebt | compulsoryPortion | personalDebtOfHeir | unknown | disputed
  deriving BEq, Repr

def Liability.matches (kind : Liability) (eligible : List Liability) (refs : List String) : Guard :=
  match kind with
  | .unknown => gap "Die Forderung ist als Nachlassforderung, Pflichtteil oder persönliche Forderung eingeordnet" refs
  | .disputed => fact "Die Zuordnung der Forderung ist streitig" .disputed refs
  | known => .check "Die zugeordnete Forderungsart fällt unter die geprüfte Vorschrift" (eligible.contains known)

structure ClaimReview where
  suit : Lawsuit
  claim : String
  creditor : String
  heir : HeirParty
  liability : Liability
  liabilityForThisDemandEstablished : Evidence := .unknown
  management : ManagementAt := .unknown
  managementConcernsThisClaim : Evidence := .unknown
  deriving Repr

def ClaimReview.bound (p : ClaimReview) (o : OfficeState) (refs : List String) : Guard := .all [
  p.suit.bound o refs,
  .check "Forderung und Gläubiger sind bezeichnet und der Gläubiger ist vom Erblasser verschieden"
    (!p.claim.isEmpty && !p.creditor.isEmpty && p.creditor != o.context.will.testator),
  fact "Die eingegebene Einordnung betrifft genau diese Forderung und diese Gläubigerstellung"
    p.liabilityForThisDemandEstablished refs]

def ClaimReview.againstHeir (p : ClaimReview) (o : OfficeState) : Guard :=
  let refs := [defendantsSource]
  .all [p.bound o refs,p.liability.matches [.estateDebt,.compulsoryPortion] refs,
    p.heir.bound o defendantsSource,p.heir.acceptance.byFiling o defendantsSource]

private def ClaimReview.conflictInManagementForClaim (p : ClaimReview) : Bool :=
  match p.management, p.managementConcernsThisClaim with
  | .noAuthority .yes, .yes | .noAuthority .yes, .disputed => true
  | _, _ => false

def ClaimReview.managementForClaim (p : ClaimReview) (o : OfficeState) (source : String) : Guard :=
  let refs := [source]
  if p.management.unlinked o then p.management.applies o source
  else if p.conflictInManagementForClaim then
    fact "Die Befunde zu fehlender Verwaltung und Verwaltungsbefugnis für genau diese Forderung widersprechen einander"
      .disputed refs
  else .all [p.management.applies o source,
    fact "Die übertragene Verwaltung erfasst die bezeichnete Nachlassforderung im Sinn des § 2213"
      p.managementConcernsThisClaim refs]

def ClaimReview.establishedAbsenceOfManagement (p : ClaimReview) (o : OfficeState) : Guard :=
  let refs := [noManagementSource]
  match p.management with
  | .noAuthority .yes =>
    if p.conflictInManagementForClaim then p.managementForClaim o noManagementSource
    else fact "Die Verwaltungsbefugnis für diese Forderung fehlt im maßgeblichen Zeitpunkt nach geprüftem Befund"
      .yes refs
  | .entrusted _ _ =>
    let current := p.management.applies o noManagementSource
    if current.established then .all [current,
      .deny (fact "Der sicher festgestellte Verwaltungsumfang erfasst diese Forderung im Sinn des § 2213"
        p.managementConcernsThisClaim refs)]
    else if current.established false then
      gap "Aus dem nicht bestätigten Verwaltungsbefund folgt kein Ausschluss der Verwaltung für diesen Anspruch" refs
    else current
  | .noAuthority .disputed | .disputed => fact "Verwaltungsbefugnis für diese Forderung ist streitig" .disputed refs
  | .noAuthority _ | .unknown => gap "Fehlende Verwaltungsbefugnis für diese Forderung ist positiv festgestellt" refs

def ClaimReview.againstExecutor (p : ClaimReview) (o : OfficeState) : Guard :=
  let refs := [defendantsSource,noAcceptanceBarSource]
  .all [p.bound o refs,p.liability.matches [.estateDebt] refs,
    p.managementForClaim o defendantsSource]

def ClaimReview.noExecutorAdministration (p : ClaimReview) (o : OfficeState) : Guard :=
  let refs := [noManagementSource]
  .all [p.bound o refs,p.liability.matches [.estateDebt] refs,p.heir.bound o noManagementSource,
    o.operative refs,p.establishedAbsenceOfManagement o]

def ClaimReview.portionOnlyHeir (p : ClaimReview) (o : OfficeState) : Guard :=
  let refs := [portionSource]
  .all [p.bound o refs,p.liability.matches [.compulsoryPortion] refs,p.heir.bound o portionSource]

def ClaimReview.findings (p : ClaimReview) (o : OfficeState) : List (Branch String) := [
  emit "2213-estate-creditor-can-sue-the-heir-after-acceptance" p.claim
    s!"Für die bezeichnete Nachlassforderung ist die gerichtliche Geltendmachung gegen {p.heir.person} als Erben eröffnet. Die Erbschaft ist bereits angenommen."
    [defendantsSource] (p.againstHeir o) o.atTime,
  emit "2213-estate-creditor-can-sue-the-executor-in-his-administrative-capacity" p.claim
    s!"Für die bezeichnete Nachlassforderung eröffnet die Verwaltung den Weg gegen {o.accepted.person} als Testamentsvollstrecker."
    [defendantsSource] (p.againstExecutor o) o.atTime,
  emit "2213-only-heir-is-the-designated-defendant-without-executor-administration" p.claim
    "Für die bezeichnete Nachlassforderung bleibt der Erbe der allein nach dieser Vorschrift benannte Gegner. § 1958 ist gesondert zu prüfen."
    [noManagementSource] (p.noExecutorAdministration o) o.atTime,
  emit "2213-only-heir-is-defendant-of-compulsory-portion-claim" p.claim
    "Der Pflichtteilsanspruch selbst kann allein gegen den Erben geltend gemacht werden. § 1958 ist gesondert zu prüfen."
    [portionSource] (p.portionOnlyHeir o) o.atTime,
  emit "2213-section-1958-does-not-bar-estate-claim-against-executor" p.claim
    "Die fehlende Erbschaftsannahme bildet auf dem eröffneten Weg gegen den Testamentsvollstrecker keine Schranke nach § 1958."
    [noAcceptanceBarSource] (p.againstExecutor o) o.atTime]

structure ToleranceReview where
  office : AppointmentRef
  demand : String
  underlyingCase : String
  claim : String
  creditor : String
  defendantExecutor : String
  asset : EstateAsset
  management : ManagementAt
  actualCourtAssertionAgainstHeir : Observed
  assertionConcernsThisExactClaimAgainstHeir : Evidence := .unknown
  stillAssertedAgainstHeir : Evidence := .unknown
  deriving Repr

def ToleranceReview.mayDemand (t : ToleranceReview) (p : ClaimReview) (o : OfficeState) : Guard :=
  let refs := [toleranceSource]
  .all [p.againstHeir {o with atTime := p.suit.asAt},
    .check "Duldungsbegehren, Forderung gegen den Erben und Vollstreckungsgegner sind exakt aufeinander bezogen"
      (t.office == o.ref && !t.demand.isEmpty && t.underlyingCase == p.suit.caseId &&
        t.claim == p.claim && t.creditor == p.creditor && t.defendantExecutor == o.accepted.person),
    t.actualCourtAssertionAgainstHeir.byTime "Diese Forderung wird gegen den Erben gerichtlich geltend gemacht"
      o.atTime refs,
    .check "Der tatsächliche Eingang gehört zur zeitlich bestimmten Prozessfrage"
      (t.actualCourtAssertionAgainstHeir.time == some p.suit.asAt),
    fact "Das Vorbringen ist für diese Nachlassforderung gerade gegen diesen Erben erfolgt"
      t.assertionConcernsThisExactClaimAgainstHeir refs,
    fact "Der Anspruch wird auch zur Zeit des Duldungsbegehrens gerichtlich gegen den Erben geltend gemacht"
      t.stillAssertedAgainstHeir refs,
    t.management.covers t.asset o toleranceSource]

def ToleranceReview.finding (t : ToleranceReview) (p : ClaimReview) (o : OfficeState) : Branch String :=
  emit "2213-demand-executor-tolerate-enforcement-against-specific-administered-asset" t.demand
    s!"Der Nachlassgläubiger kann im bezeichneten Umfang vom Testamentsvollstrecker die Duldung der Vollstreckung in {t.asset.id} begehren."
    [toleranceSource] (t.mayDemand p o) o.atTime

structure CreditorAttachment where
  asset : EstateAsset
  claim : String
  personalDebtor : String
  creditor : String
  management : ManagementAt
  assetIsTargetOfExactEnforcementRequest : Evidence := .unknown
  deriving Repr

def CreditorAttachment.barred (a : CreditorAttachment) (p : ClaimReview) (o : OfficeState) : Guard :=
  let refs := [personalCreditorSource]
  .all [p.bound o refs,p.heir.bound o personalCreditorSource,p.liability.matches [.personalDebtOfHeir] refs,
    .check "Zugriff betrifft diese persönliche Forderung gegen diesen Erben"
      (a.claim == p.claim && a.creditor == p.creditor && a.personalDebtor == p.heir.person),
    fact "Gerade dieser Gegenstand soll für diese konkrete persönliche Forderung in Anspruch genommen werden"
      a.assetIsTargetOfExactEnforcementRequest refs,
    a.management.covers a.asset o personalCreditorSource]

def CreditorAttachment.finding (a : CreditorAttachment) (p : ClaimReview) (o : OfficeState) :
    Branch String :=
  emit "2214-personal-creditor-cannot-enforce-against-this-managed-estate-asset" a.asset.id
    "Der persönliche Gläubiger des Erben kann den bezeichneten verwalteten Nachlassgegenstand für diese Forderung nicht in Anspruch nehmen."
    [personalCreditorSource] (a.barred p o) o.atTime

namespace Examples

/-- Gemeinsamer synthetischer Nachlass für die Prozess- und Verwaltungsbeispiele. -/
def office (atTime : Tick := 920) : OfficeState :=
  let c : TestamentaryExecutorAppointment.Context :=
    ⟨⟨⟨"Vollstreckung H52", "", 1400, .yes⟩, "Testament V19", "Lara Wolke", Observed.at 90⟩,
      "Nachlass Wolke", "Anordnung der Verwaltung durch Nora Reede", 360, Observed.at 360,
      .yes, "Nachlassgericht Bogenried", .yes⟩
  ⟨c, ⟨c.key, "Nora Reede", "Ernennung R81", Observed.at 460, .yes⟩, atTime, .yes⟩

private def right : EstateAsset := ⟨office.ref, "Kaufpreisforderung F58", .yes, .no⟩
private def painting : EstateAsset := ⟨office.ref, "Gemälde G77", .yes, .yes⟩
private def assetScope (asset : EstateAsset) : ManagementAt :=
  .entrusted ⟨office.ref, .asset asset.id, .yes⟩ .yes
private def heir (status : HeirAcceptance) : HeirParty :=
  ⟨office.context.key, "Melina Wolke", .yes, status⟩
private def suit (atTime : Tick := office.atTime) : Lawsuit :=
  ⟨office.context.key, "Klage L16", "Gericht Uferland", atTime, .yes⟩
private def rights (who : OutgoingClaimant) : RightReview :=
  ⟨suit 920, right, who, assetScope right, .yes⟩
private def estateDebt : ClaimReview :=
  ⟨suit 920, "Werklohn W33", "Werkstatt Lind", heir (.firstEffectiveAcceptance 700 .yes),
    .estateDebt, .yes, assetScope painting, .yes⟩
private def notAccepted : ClaimReview :=
  {estateDebt with heir := heir (.unacceptedThrough 1010 .yes)}
private def portion : ClaimReview :=
  {estateDebt with liability := .compulsoryPortion, claim := "Pflichtteil U62", creditor := "Selma Wolke"}
private def personalDebt : ClaimReview :=
  {estateDebt with liability := .personalDebtOfHeir, claim := "Privates Darlehen D13"}
private def tolerance (p : ClaimReview) : ToleranceReview :=
  ⟨office.ref, "Duldung G12", p.suit.caseId, p.claim, p.creditor, office.accepted.person, painting,
    assetScope painting, Observed.at p.suit.asAt, .yes, .yes⟩
private def attachment (p : ClaimReview) : CreditorAttachment :=
  ⟨painting, p.claim, p.heir.person, p.creditor, assetScope painting, .yes⟩

private def unsettled (g : Guard) : Bool := !g.established && !g.established false

set_option maxRecDepth 16000
set_option maxHeartbeats 32000000

theorem the_statutory_claimant_depends_on_the_office_and_exact_managed_right :
    let r := rights (.executor office.accepted.person)
    (r.exclusive office).established && (r.assertableByClaimant office).established &&
    ({r with claimant := .heir "Melina Wolke"}.assertableByClaimant office).established false &&
    ({r with claimant := .executor "Anderer Amtsinhaber"}.assertableByClaimant office).established false &&
    ({r with management := assetScope painting}.exclusive office).established false &&
    unsettled ({r with management := .unknown}.exclusive office) := by decide

theorem the_heir_and_executor_routes_are_separate_and_only_the_heir_is_subject_to_section_1958 :
    (estateDebt.againstHeir office).established &&
    (estateDebt.againstExecutor office).established &&
    (notAccepted.againstHeir office).established false &&
    (notAccepted.againstExecutor office).established &&
    (notAccepted.findings office).any (fun row => row.supported &&
      row.id == "2213-section-1958-does-not-bar-estate-claim-against-executor") &&
    unsettled ({estateDebt with heir := heir .unknown}.againstHeir office) &&
    (estateDebt.againstHeir {office with stillHoldsThisOfficeAtTime := .no}).established := by decide

theorem lack_of_administration_and_the_compulsory_portion_both_exclude_the_executor_payment_route :
    let withoutManagement := {estateDebt with management := .noAuthority .yes, managementConcernsThisClaim := .no}
    (withoutManagement.noExecutorAdministration office).established &&
    (withoutManagement.againstExecutor office).established false &&
    (withoutManagement.againstHeir office).established &&
    unsettled ({estateDebt with management := .noAuthority .unknown}.noExecutorAdministration office) &&
    (portion.portionOnlyHeir office).established &&
    (portion.againstExecutor office).established false &&
    (portion.againstHeir office).established := by decide

theorem the_heirs_exclusivity_requires_scoped_positive_evidence_of_missing_management :
    let current : Administration := ⟨office.ref, .asset painting.id, .yes⟩
    let historical := {current with office.id := "Früheres fremdes Amt"}
    let outside := {estateDebt with managementConcernsThisClaim := .no}
    let stale := {outside with management := .entrusted historical .no}
    let unnamed := {outside with management := .entrusted {current with scope := .asset ""} .yes}
    let conflicting := {estateDebt with management := .noAuthority .yes}
    (outside.noExecutorAdministration office).established &&
    unsettled (stale.noExecutorAdministration office) && unsettled (stale.againstExecutor office) &&
    unsettled (unnamed.noExecutorAdministration office) && unsettled (unnamed.againstExecutor office) &&
    unsettled (conflicting.noExecutorAdministration office) &&
    unsettled (conflicting.againstExecutor office) := by decide

theorem tolerance_is_available_for_a_precisely_linked_pending_estate_claim_and_managed_asset :
    let later := office 1030
    let d := tolerance estateDebt
    (d.mayDemand estateDebt later).established &&
    ((tolerance portion).mayDemand portion later).established &&
    ((tolerance personalDebt).mayDemand personalDebt later).established false &&
    ({d with claim := "Fremde Forderung"}.mayDemand estateDebt later).established false &&
    ({d with asset := right}.mayDemand estateDebt later).established false &&
    ({d with actualCourtAssertionAgainstHeir := Observed.at 930}.mayDemand estateDebt later).established false &&
    ({d with stillAssertedAgainstHeir := .no}.mayDemand estateDebt later).established false &&
    unsettled ({d with stillAssertedAgainstHeir := .unknown}.mayDemand estateDebt later) := by decide

theorem personal_and_estate_creditors_have_distinct_routes_for_the_same_asset :
    let p := attachment personalDebt
    (p.barred personalDebt office).established &&
    ((attachment estateDebt).barred estateDebt office).established false &&
    ({p with management := assetScope right}.barred personalDebt office).established false &&
    unsettled ({p with management := .unknown}.barred personalDebt office) &&
    ({p with personalDebtor := office.context.will.testator}.barred personalDebt office).established false := by decide

private def demo (id description : String) (rows : List (Branch String)) (t : Tick := 920) :
    PackageCase :=
  ⟨"TEL-" ++ id, description, rows, some t, [],
    ["Nur Rechtsfolgen aus dem geprüften BGB-Ausschnitt. Forderungsbestand, weitere Prozessvoraussetzungen und Vollstreckungstitel werden gesondert beurteilt."]⟩

def cases : List PackageCase := [
  demo "RIGHT" "Die gerichtlich verfolgte Kaufpreisforderung ist dem verwaltenden Testamentsvollstrecker zugeordnet."
    ((rights (.executor office.accepted.person)).findings office),
  demo "HEIR" "Der Erbe verfolgt im eigenen Namen dasselbe verwaltete Recht."
    ((rights (.heir estateDebt.heir.person)).findings office),
  demo "RIGHT-SCOPE-OPEN" "Für das konkrete Recht ist der aktuelle Verwaltungsumfang offen."
    ({rights (.executor office.accepted.person) with management := .unknown}.findings office),
  demo "BOTH" "Nach Annahme der Erbschaft sind beim verwalteten Werklohnanspruch beide Wege eröffnet."
    (estateDebt.findings office),
  demo "BEFORE-ACCEPTANCE" "Der Werklohn betrifft den verwalteten Nachlass. Die Erbschaft ist noch nicht angenommen."
    (notAccepted.findings office),
  demo "NO-MANAGEMENT" "Der Testamentsvollstrecker hat im geprüften Umfang nachweislich keine Verwaltungsbefugnis."
    ({estateDebt with management := .noAuthority .yes, managementConcernsThisClaim := .no}.findings office),
  demo "CONFLICTING-MANAGEMENT" "Zwei Befunde widersprechen sich zur Verwaltungsbefugnis für den Werklohn."
    ({estateDebt with management := .noAuthority .yes}.findings office),
  demo "PORTION" "Der Pflichtteilsanspruch selbst ist gegen den Erben zu richten."
    (portion.findings office),
  demo "TOLERANCE" "Nach gerichtlicher Geltendmachung gegen den Erben kann Duldung hinsichtlich des verwalteten Gemäldes verlangt werden."
    [(tolerance estateDebt).finding estateDebt (office 1030)] 1030,
  demo "TOLERANCE-WRONG-ASSET" "Das Duldungsbegehren bezeichnet einen anderen Gegenstand."
    [{tolerance estateDebt with asset := right}.finding estateDebt (office 1030)] 1030,
  demo "PERSONAL-CREDITOR" "Eine persönliche Forderung des Gläubigers führt für das verwaltete Gemälde zur Zugriffssperre."
    [(attachment personalDebt).finding personalDebt office],
  demo "ESTATE-CREDITOR" "Der Werklohn ist eine Nachlassforderung. § 2214 liefert auf dieser Grundlage keine Zugriffssperre für das verwaltete Gemälde."
    [(attachment estateDebt).finding estateDebt office]]

end Examples

def package : Package :=
  ⟨"testamentary-executor-litigation", "Testamentsvollstreckung im Prozess (§§ 2212–2214 BGB)", Examples.cases⟩

end GermanLegalLean.BGB.TestamentaryExecutorLitigation
