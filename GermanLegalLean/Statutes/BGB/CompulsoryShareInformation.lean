import GermanLegalLean.Statutes.BGB.CompulsoryShareBasics
import GermanLegalLean.Statutes.BGB.AccountingAndSwornStatements

namespace GermanLegalLean.BGB.CompulsoryShareInformation

open CompulsoryShareBasics (ClaimKey EligibleClaimant LiableHeir fact gap emit)
open AccountingAndSwornStatements (DutyKey DocumentEvent Inventory)
open PerformanceBreach (Occurrence Record)

abbrev informationSource := "bgb.2314.1.1.heir-must-inform-the-nonheir-on-demand-about-the-estate"
abbrev participationSource := "bgb.2314.1.2.claimant-may-demand-participation-when-the-inventory-is-prepared"
abbrev valuationSource := "bgb.2314.1.2.claimant-may-demand-valuation-of-estate-assets"
abbrev publicSource := "bgb.2314.1.3.claimant-may-demand-official-or-notarial-inventory"
abbrev costsSource := "bgb.2314.2.1.costs-of-the-qualified-measures-are-borne-by-the-estate"

structure Matter where
  claimant : EligibleClaimant
  heir : LiableHeir
  procedure : String
  scope : String
  establishedUnderlyingCompulsoryShare : Evidence := .unknown
  claimantIsAnHeir : Evidence := .unknown
  scopeIsRelevantCollectionFor260 : Evidence := .unknown
  deriving Repr

def Matter.subject (m : Matter) : String := m.claimant.subject ++ " · " ++ m.scope ++ " · " ++ m.heir.person
def Matter.dutyKey (m : Matter) : DutyKey := ⟨m.procedure,m.heir.person,m.claimant.beneficiary.id,m.scope⟩

def Matter.standing (m : Matter) : Guard := .all [
  m.claimant.eligible,m.heir.isOtherHeir m.claimant informationSource,m.dutyKey.identified,
  fact informationSource "Die konkret bezeichnete Person besitzt dem Grunde nach einen Pflichtteilsanspruch"
    m.establishedUnderlyingCompulsoryShare,
  .deny (fact informationSource "Diese konkret bezeichnete pflichtteilsberechtigte Person ist zugleich Erbe"
    m.claimantIsAnHeir)]

inductive Maker where
  | authority | publicOfficial | notary
  deriving BEq, Repr

inductive RequestKind where
  | information | attendance | valuation | officialInventory (kind : Maker)
  deriving BEq, Repr

abbrev RequestKind.source : RequestKind → String
  | .information => informationSource
  | .attendance => participationSource
  | .valuation => valuationSource
  | .officialInventory _ => publicSource

structure Request where
  claim : ClaimKey
  duty : DutyKey
  requested : RequestKind
  declared : Occurrence
  received : Occurrence
  containsDemandForExactlyThisMatter : Evidence := .unknown
  legalDemandReceivedByThisHeir : Evidence := .unknown
  deriving Repr

def Request.demanded (r : Request) (m : Matter) : Guard :=
  let source := r.requested.source
  let chronology := if r.declared.name == r.received.name && r.declared.atTime != r.received.atTime &&
        r.declared.established == .yes && r.received.established == .yes then
      fact source "Abgabe und Zugang desselben Verlangens teilen eine Kennung mit unterschiedlichen Zeiten" .disputed
    else .check "Der konkrete Zugang folgt der Abgabe und der Erbfall ist bereits eingetreten"
      (m.claimant.estate.fallAt ≤ r.declared.atTime && r.declared.atTime ≤ r.received.atTime)
  .all [m.standing,
    .check "Verlangen betrifft dieselbe Erbfallakte, denselben Pflichtteilsberechtigten und Erben und den bezeichneten Informationsumfang"
      (r.claim == m.claimant.key && r.duty == m.dutyKey && !r.declared.name.isEmpty && !r.received.name.isEmpty),
    r.declared.observed m.claimant.estate.asOf "Abgabe des konkret bezeichneten Verlangens" [source],
    r.received.observed m.claimant.estate.asOf "Belegter Zugang des konkret bezeichneten Verlangens" [source],chronology,
    fact source "Das Verlangen bezeichnet genau die geprüfte Information, Zuziehung, Wertermittlung oder Verzeichnisart"
      r.containsDemandForExactlyThisMatter,
    fact source "Das Verlangen ist rechtlich gegenüber genau dem geprüften Erben wirksam geworden" r.legalDemandReceivedByThisHeir]

def Request.measuresScope (r : Request) (m : Matter) : Guard :=
  match r.requested with
  | .attendance | .officialInventory _ =>
    fact r.requested.source "Die konkret bezeichnete Aufnahme betrifft das nach § 260 erforderliche Verzeichnis"
      m.scopeIsRelevantCollectionFor260
  | _ => .top

def Request.eventIdentityConflicts (r : Request) (operation : Occurrence) : Bool :=
  operation.established == .yes && [r.declared,r.received].any (fun demand =>
    demand.established == .yes && demand.name == operation.name && demand.atTime != operation.atTime)

private def toEvidence (g : Guard) : Evidence :=
  if g.established then .yes else if g.established false then .no
  else if g.gaps.any (·.evidence == .disputed) then .disputed else .unknown

def Matter.inventoryUnder260 (m : Matter) (r : Request) (records : Record DocumentEvent := {}) : Inventory :=
  ⟨m.dutyKey,m.claimant.estate.asOf,m.claimant.estate.applicableText,m.scopeIsRelevantCollectionFor260,.no,
    toEvidence (.all [r.demanded m,.check "Verlangt ist die Bestandsauskunft" (r.requested == .information)]),records⟩

def Matter.submittedInventory (m : Matter) (r : Request) (name : String)
    (list : Record DocumentEvent := {}) : Guard :=
  let review := m.inventoryUnder260 r list
  .all [review.scope informationSource,review.submitted name,
    list.guard "Die konkret zugeordnete Vorlage deckt den erforderlichen Informationsumfang" [informationSource] (fun e => .all [
      fact informationSource "Das zugegangene Verzeichnis deckt den konkret verlangten Bestand in der rechtlich nötigen Weise ab"
        e.orderedOrCompleteInRequiredScope,
      if r.eventIdentityConflicts e.communicated ||
          (e.communicated.name == r.received.name && e.communicated.established == .yes && r.received.established == .yes) then
        fact informationSource "Die gesonderte Vorlage und das belegte Verlangen tragen dieselbe Ereigniskennung" .disputed
      else .check "Die geprüfte Vorlage folgt nach dem rechtlich wirksamen Verlangen"
        (r.received.atTime ≤ e.communicated.atTime)])]

structure OfficialInventory where
  claim : ClaimKey
  duty : DutyKey
  makerId : String
  maker : Maker
  document : String
  drawnUp : Occurrence
  competentForThisInventory : Evidence := .unknown
  preparedInventoryInTheRequestedOfficialCapacity : Evidence := .unknown
  deriving Repr

def OfficialInventory.supplies (a : OfficialInventory) (m : Matter) (r : Request) : Guard := .all [
  r.demanded m,r.measuresScope m,
  .check "Amtliche oder notarielle Aufnahme erfüllt die konkret verlangte Art und ist derselben Akte zugeordnet"
    (r.requested == .officialInventory a.maker && a.claim == m.claimant.key && a.duty == m.dutyKey &&
      !a.makerId.isEmpty && !a.document.isEmpty && !a.drawnUp.name.isEmpty),
  a.drawnUp.observed m.claimant.estate.asOf "Das Verzeichnis wurde vom bezeichneten Amtsträger oder Notar aufgenommen" [publicSource],
  if r.eventIdentityConflicts a.drawnUp then
    fact publicSource "Amtliche Aufnahme und das sie betreffende Verlangen verwenden dieselbe Ereigniskennung zu ausdrücklich verschiedenen Zeiten" .disputed
  else .check "Die konkret zugeordnete Aufnahme erfolgt nach dem wirksamen Verlangen" (r.received.atTime ≤ a.drawnUp.atTime),
  fact publicSource "Die bezeichnete Stelle ist gerade für die amtliche oder notarielle Bestandsaufnahme zuständig"
    a.competentForThisInventory,
  fact publicSource "Das konkret nachgewiesene Verzeichnis wurde in der bezeichneten amtlichen oder notariellen Rolle aufgenommen"
    a.preparedInventoryInTheRequestedOfficialCapacity]

structure Expense where
  claim : ClaimKey
  duty : DutyKey
  request : String
  what : RequestKind
  incurred : Occurrence
  paidOrOwedInMinorUnits : Nat
  currency : String
  actualCostOfThisExactStatutoryMeasure : Evidence := .unknown
  deriving Repr

def Expense.borneByEstate (e : Expense) (m : Matter) (r : Request) : Guard := .all [
  r.demanded m,
  .check "Aufwand gehört zur konkreten rechtmäßig verlangten Maßnahme und demselben Nachlass"
    (e.claim == m.claimant.key && e.duty == m.dutyKey && e.request == r.declared.name &&
      e.what == r.requested && !e.currency.isEmpty && !e.incurred.name.isEmpty && 0 < e.paidOrOwedInMinorUnits),
  e.incurred.observed m.claimant.estate.asOf "Konkret zugeordnete Kosten sind entstanden" [costsSource],
  if r.eventIdentityConflicts e.incurred then
    fact costsSource "Belegter Kostenanfall und das zugeordnete Verlangen teilen eine Ereigniskennung mit verschiedenen Zeiten" .disputed
  else .check "Der zeitlich zugeordnete Kostenanfall folgt bei oder nach dem rechtlich belegten Verlangen"
    (r.received.atTime ≤ e.incurred.atTime),
  if e.actualCostOfThisExactStatutoryMeasure == .yes && (r.measuresScope m).established false then
    fact costsSource "Der Kostenbeleg setzt eine geschuldete Maßnahme voraus, deren konkrete Voraussetzung in derselben Akte verneint ist" .disputed
  else .all [r.measuresScope m,
    fact costsSource "Diese Kosten sind rechtlich der nach § 2314 geschuldeten konkreten Maßnahme zugeordnet"
      e.actualCostOfThisExactStatutoryMeasure]]

def Matter.findings (m : Matter) (r : Request) (document : String := "")
    (list : Record DocumentEvent := {}) (official : Option OfficialInventory := none)
    (cost : Option Expense := none) : List (Branch String) :=
  let subject := m.subject
  let time := some r.received.atTime
  let whenDemanded := fun kind => Guard.all [r.demanded m,
    .check "Diese Ausgabezeile betrifft den konkret verlangten Gegenstand" (r.requested == kind)]
  [emit "2314-nonheir-requesting-information-has-a-corresponding-duty-from-the-heir" subject
    "Der bezeichnete Erbe schuldet dem pflichtteilsberechtigten Nichterben die konkret verlangte Auskunft über den Nachlassbestand."
    informationSource (whenDemanded .information) time,
   emit "2314-ordinary-inventory-under-260-was-actually-submitted" subject
    "Das für genau dieses Verlangen erforderliche Bestandsverzeichnis ist nachweislich vorgelegt."
    informationSource (m.submittedInventory r document list) (list.selected.map (·.communicated.atTime)),
   emit "2314-claimant-is-entitled-to-be-present-preparing-the-inventory" subject
    "Der Pflichtteilsberechtigte hat die Zuziehung bei der Aufnahme des nach § 260 vorzulegenden Verzeichnisses wirksam verlangt."
    participationSource (.all [whenDemanded .attendance,r.measuresScope m]) time,
   emit "2314-claimant-is-entitled-to-ascertain-the-value-of-estate-assets" subject
    "Die Wertermittlung für die konkret bezeichneten Nachlassgegenstände ist wirksam verlangt."
    valuationSource (whenDemanded .valuation) time,
   emit "2314-nonheir-may-demand-the-particular-official-inventory" subject
    "Der Pflichtteilsberechtigte hat die Aufnahme des Verzeichnisses durch die bezeichnete zuständige amtliche oder notarielle Stelle wirksam verlangt."
    publicSource (match r.requested with | .officialInventory _ => .all [r.demanded m,r.measuresScope m] | _ => .bottom) time,
   emit "2314-official-maker-actually-prepared-the-specifically-requested-inventory" subject
    "Das verlangte Bestandsverzeichnis ist durch die zuständige Stelle in der rechtlich verlangten Funktion aufgenommen worden."
    publicSource (official.elim (gap publicSource "Konkrete amtliche oder notarielle Aufnahme ist nachgewiesen")
      (·.supplies m r)) (official.map (·.drawnUp.atTime)),
   emit "2314-proved-cost-of-the-concrete-measure-is-borne-by-the-estate" subject
    (cost.elim "Die nachgewiesenen Kosten der geschuldeten Maßnahme fallen dem Nachlass zur Last."
      (fun e => s!"Die zugeordneten Kosten von {e.paidOrOwedInMinorUnits} kleineren Währungseinheiten ({e.currency}) trägt der Nachlass."))
    costsSource (cost.elim (gap costsSource "Kostenanfall und Zuordnung zu dieser rechtmäßig verlangten Maßnahme sind belegt")
      (·.borneByEstate m r)) (cost.map (·.incurred.atTime))]

namespace Examples

open CompulsoryShareBasics.Examples (anna probate heir)

private def matter : Matter := ⟨anna,heir,"Auskunftsakte N8","Genau bezeichnetes Nachlassverzeichnis",.yes,.no,.yes⟩
private def demand (k : RequestKind) : Request := ⟨anna.key,matter.dutyKey,k,⟨"Abgabe Verlangen B4",210,.yes⟩,
  ⟨"Zugang bei Erbin B5",220,.yes⟩,.yes,.yes⟩
private def supplied : DocumentEvent := ⟨matter.dutyKey,"Vollständige Liste L9",heir.person,anna.beneficiary.id,
  ⟨"Bestandsverzeichnis tatsächlich vorgelegt V1",285,.yes⟩,.yes,.yes,.yes,.unknown⟩
private def list : Record DocumentEvent := ⟨some supplied,.yes⟩
private def official : OfficialInventory := ⟨anna.key,matter.dutyKey,"Notar Klein",.notary,"Notarielles Verzeichnis N41",
  ⟨"Aufnahme mittels zuständigem Notar E62",300,.yes⟩,.yes,.yes⟩
private def expense : Expense := ⟨anna.key,matter.dutyKey,"Abgabe Verlangen B4",.officialInventory .notary,
  ⟨"Konkret berechnete Notargebühr E70",310,.yes⟩,123400,"EUR",.yes⟩
private def openGuard (g : Guard) : Bool := !g.established && !g.established false
private def disputed (g : Guard) : Bool := g.gaps.any (·.evidence == .disputed)

set_option maxHeartbeats 29000000

theorem actual_demands_preserve_the_nonheir_requirement_and_link_submitted_inventory_to_the_exact_duty :
    ((demand .information).demanded matter).established &&
    ((demand .attendance).demanded matter).established && ((demand .valuation).demanded matter).established &&
    (matter.submittedInventory (demand .information) supplied.document list).established &&
    (matter.submittedInventory (demand .information) "Andere Liste" list).established false &&
    disputed (matter.submittedInventory (demand .information) supplied.document
      ⟨some {supplied with communicated.name := (demand .information).declared.name},.yes⟩) &&
    ((demand .information).demanded {matter with claimantIsAnHeir := .yes}).established false &&
    openGuard ((demand .information).demanded {matter with claimantIsAnHeir := .unknown}) := by decide

theorem official_inventory_and_incurred_cost_need_the_exact_qualified_measure_and_competent_maker :
    (official.supplies matter (demand (.officialInventory .notary))).established &&
    (official.supplies matter (demand (.officialInventory .authority))).established false &&
    ({official with competentForThisInventory := .no}.supplies matter (demand (.officialInventory .notary))).established false &&
    disputed ({official with drawnUp.name := (demand (.officialInventory .notary)).received.name}.supplies
      matter (demand (.officialInventory .notary))) &&
    (expense.borneByEstate matter (demand (.officialInventory .notary))).established &&
    disputed ({expense with incurred.name := (demand (.officialInventory .notary)).declared.name}.borneByEstate
      matter (demand (.officialInventory .notary))) &&
    disputed ({expense with what := .attendance}.borneByEstate {matter with scopeIsRelevantCollectionFor260 := .no}
      (demand .attendance)) &&
    ({expense with request := "Anderes Auskunftsbegehren"}.borneByEstate matter (demand (.officialInventory .notary))).established false := by decide

private def row (id description : String) (results : List (Branch String)) : PackageCase :=
  ⟨"CPI-" ++ id,description,results,some probate.asOf,[],
    ["Erbenstellung, Pflichtteilsgrund, einzelne Verlangen und gegebenenfalls tatsächliche Leistungen oder Kosten sind getrennt."]⟩

def cases : List PackageCase := [
  row "INFORMATION-AND-ORDINARY-INVENTORY" "Die pflichtteilsberechtigte Nichterbin verlangt Auskunft und erhält das vollständig geprüfte Verzeichnis."
    (matter.findings (demand .information) supplied.document list),
  row "CLAIMANT-ALSO-HEIR" "Die konkret bezeichnete pflichtteilsberechtigte Person ist zugleich selbst Erbe."
    (({matter with claimantIsAnHeir := .yes}).findings (demand .information)),
  row "UNKNOWN-HEIR-STATUS" "Ob die konkret verlangende Person zugleich Erbe ist, bleibt offen."
    (({matter with claimantIsAnHeir := .unknown}).findings (demand .information)),
  row "DEMANDS-TO-ATTEND-INVENTORY" "Die Nichterbin verlangt wirksam ihre Zuziehung zur Aufnahme des gesetzlich vorgesehenen Verzeichnisses."
    (matter.findings (demand .attendance)),
  row "DEMANDS-VALUATION" "Die Nichterbin verlangt wirksam Wertermittlung für die konkret bezeichneten Gegenstände des Nachlasses."
    (matter.findings (demand .valuation)),
  row "NOTARIAL-INVENTORY-AND-CHARGES" "Der bezeichnete zuständige Notar nimmt das verlangte Verzeichnis tatsächlich auf. Kosten sind für diese Aufnahme entstanden."
    (matter.findings (demand (.officialInventory .notary)) "" {} (some official) (some expense)),
  row "OFFICIAL-INVENTORY-WRONG-AUTHORITY" "Die Verzeichniserstellung ist erfolgt, aber die für diese Aufnahme erforderliche Zuständigkeit ist ausdrücklich verneint."
    (matter.findings (demand (.officialInventory .notary)) "" {} (some {official with competentForThisInventory := .no}) none),
  row "COST-OF-ANOTHER-MEASURE" "Die geltend gemachte Gebühr ist mit einem anderen Verlangen verbunden."
    (matter.findings (demand (.officialInventory .notary)) "" {} none (some {expense with request := "Anderes Auskunftsbegehren"}))]

end Examples

def package : Package := ⟨"compulsory-share-information",
  "Auskunft, Verzeichnisaufnahme und Kosten nach § 2314 BGB",Examples.cases⟩

end GermanLegalLean.BGB.CompulsoryShareInformation
