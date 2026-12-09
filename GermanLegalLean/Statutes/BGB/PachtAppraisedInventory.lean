import GermanLegalLean.Statutes.BGB.PachtInventory

namespace GermanLegalLean.BGB.PachtAppraisedInventory

open AvoidanceGrounds (Moment Observation)
open PachtContracts (Review PachtEnding branch fact gap relate sameMoment)
open PachtInventory (Inventory InventoryRef ItemRef ItemReview)

abbrev riskSource := "bgb.582a.1.1.tenant-bears-accidental-loss-or-deterioration"
abbrev disposalSource := "bgb.582a.1.2.inventory-disposition-within-proper-management"
abbrev maintenanceSource := "bgb.582a.2.1.keep-and-replace-appraised-inventory"
abbrev incorporationSource := "bgb.582a.2.2.tenant-acquisitions-enter-landlords-ownership-on-incorporation"
abbrev returnSource := "bgb.582a.3.1.return-existing-inventory-at-end"
abbrev refusalSource := "bgb.582a.3.2.reject-superfluous-or-overvaluable-acquisitions"
abbrev reversionSource := "bgb.582a.3.2.ownership-of-validly-rejected-items-reverts"
abbrev balanceSource := "bgb.582a.3.3.settle-difference-in-appraised-aggregate-values-in-money"
abbrev pricingSource := "bgb.582a.3.4.end-of-lease-prices-for-both-values"

def Inventory.takeover (i : Inventory) : Observation :=
  match i.treatment with | .appraised a => a.accepted | _ => .unknown

inductive CasualtyKind where
  | destruction | deterioration | other | unresolved | disputed
  deriving Repr

structure Casualty where
  item : ItemRef
  event : Observation
  kind : CasualtyKind
  accidental : Evidence := .unknown
  deriving Repr

def Casualty.tenantRisk (c : Casualty) (item : ItemReview) (i : Inventory) (r : Review) : Guard :=
  if c.item != item.ref then gap riskSource "Untergang oder Verschlechterung betrifft genau dieses Schätzwertinventarstück"
  else .all [
    i.appraised r riskSource,item.applies i r riskSource,
    c.event.seen r.asOf "Konkreter Untergang oder Verschlechterung ist eingetreten" [riskSource],
    relate (Inventory.takeover i) c.event Moment.noLaterThan riskSource "Der Schaden liegt seit der Übernahme zum Schätzwert",
    match c.event.when? with
    | some t => r.interval.includes t riskSource
    | none => gap riskSource "Pachtzeitpunkt des tatsächlichen Untergangs oder der Verschlechterung",
    match c.kind with
    | .destruction | .deterioration => .top
    | .other => .bottom
    | .unresolved => gap riskSource "Untergang oder Verschlechterung des Inventars"
    | .disputed => fact riskSource "Einordnung des Inventarschadens ist streitig" .disputed,
    fact riskSource "Der konkret bezeichnete Untergang oder die Verschlechterung ist zufällig" c.accidental]

structure Disposition where
  item : ItemRef
  testedAt : Moment
  legalDisposalIdentified : Evidence := .unknown
  withinProperManagement : Evidence := .unknown
  deriving Repr

def Disposition.permitted (d : Disposition) (item : ItemReview) (i : Inventory) (r : Review) : Guard :=
  r.atSameTime d.item.inventory.pacht d.testedAt disposalSource (
    if d.item != item.ref then gap disposalSource "Konkrete Verfügung über genau dieses Inventarstück"
    else .all [
      i.appraised r disposalSource,r.during disposalSource,item.applies i r disposalSource,
      fact disposalSource "Die konkret bezeichnete Verfügung des Pächters ist rechtlich bestimmt" d.legalDisposalIdentified,
      fact disposalSource "Gerade diese einzelne Verfügung bleibt innerhalb ordnungsmäßiger Wirtschaft" d.withinProperManagement])

structure MaintenanceScope where
  reference : InventoryRef
  testedAt : Moment
  specifiedAction : String
  appropriateMaintenanceOrReplacement : Evidence := .unknown
  deriving Repr

def MaintenanceScope.owed (m : MaintenanceScope) (i : Inventory) (r : Review) : Guard :=
  r.atSameTime m.reference.pacht m.testedAt maintenanceSource (
    if m.reference != i.ref then gap maintenanceSource "Erhaltungsumfang betrifft genau das übernommene Schätzwertinventar"
    else .all [i.appraised r maintenanceSource,r.during maintenanceSource,
      .check "Beschriebener Zustand oder Ersatzumfang ist konkret bezeichnet" !m.specifiedAction.isEmpty,
      fact maintenanceSource "Erhaltung oder laufender Ersatz in genau diesem Umfang entspricht ordnungsmäßiger Wirtschaft"
        m.appropriateMaintenanceOrReplacement])

structure NewItem where
  ref : ItemRef
  acquired : Observation
  incorporated : Observation
  acquiredByTenant : Evidence := .unknown
  incorporatedIntoTheInventoryInThisScope : Evidence := .unknown
  deriving Repr

def NewItem.incorporatedInto (n : NewItem) (i : Inventory) (r : Review) (source : String) : Guard :=
  if n.ref.inventory != i.ref then gap source "Angeschafftes Stück ist genau diesem Inventar zugeordnet"
  else .all [
    i.appraised r source,
    .check "Angeschafftes Stück ist konkret bezeichnet" !n.ref.item.isEmpty,
    n.acquired.seen r.asOf "Anschaffung des Stücks durch den Pächter ist tatsächlich erfolgt" [source],
    n.incorporated.seen r.asOf "Tatsächliche Einverleibung genau dieses Stücks in das Inventar" [source],
    relate n.acquired n.incorporated Moment.noLaterThan source "Einverleibung erfolgte seit Anschaffung",
    relate (Inventory.takeover i) n.incorporated Moment.noLaterThan source "Einverleibung erfolgte seit Schätzwertübernahme",
    match n.incorporated.when? with
    | some t => r.interval.includes t source
    | none => gap source "Einverleibung innerhalb des Pachtzeitraums",
    fact source "Der Pächter hat genau dieses Stück angeschafft" n.acquiredByTenant,
    fact source "Die geprüfte Handlung ist rechtlich eine Einverleibung in das mitverpachtete Inventar"
      n.incorporatedIntoTheInventoryInThisScope]

structure EndInventoryItem where
  ref : ItemRef
  forEnding : Observation
  wasOnHandAtPachtEnd : Evidence := .unknown
  deriving Repr

def EndInventoryItem.onHand (item : EndInventoryItem) (i : Inventory)
    (e : PachtEnding) (r : Review) (source : String) : Guard :=
  if item.ref.inventory != i.ref then gap source "Inventarbeleg der bezeichneten Pacht bei deren Ende"
  else .all [
    i.appraised r source,e.proven r source,
    relate (Inventory.takeover i) e.ended Moment.noLaterThan source "Das Pachtende liegt seit der maßgeblichen Schätzwertübernahme",
    match item.forEnding, e.ended with
    | .occurred whenAssessed,.occurred whenEnded =>
      if sameMoment whenAssessed whenEnded then .top else gap source "Inventarbestand ist zum rechtlichen Pachtende festgestellt"
    | .disputed, _ | _, .disputed => fact source "Maßgeblicher Zeitpunkt des Inventarbestands ist streitig" .disputed
    | _, _ => gap source "Vorhandenes Inventar beim konkreten Pachtende ist festgestellt",
    .check "Inventarstück ist identifiziert" (!item.ref.item.isEmpty),
    fact source "Dieses Inventarstück ist beim Pachtende tatsächlich vorhanden" item.wasOnHandAtPachtEnd]

structure RejectionReason where
  item : ItemRef
  testedAt : Moment
  superfluousForProperBusiness : Evidence := .unknown
  tooValuableForProperBusiness : Evidence := .unknown
  deriving Repr

def RejectionReason.permitted (q : RejectionReason) (n : NewItem) (s : EndInventoryItem)
    (i : Inventory) (e : PachtEnding) (r : Review) : Guard :=
  r.atSameTime q.item.inventory.pacht q.testedAt refusalSource (
    if q.item != n.ref || q.item != s.ref then gap refusalSource "Überflüssigkeit oder überhöhter Wert genau des angeschafften Stücks"
    else .all [s.onHand i e r refusalSource,n.incorporatedInto i r refusalSource,
      .any [
        fact refusalSource "Das bezeichnete Stück ist für dieses Grundstück bei ordnungsmäßiger Wirtschaft überflüssig" q.superfluousForProperBusiness,
        fact refusalSource "Das bezeichnete Stück ist für dieses Grundstück bei ordnungsmäßiger Wirtschaft zu wertvoll" q.tooValuableForProperBusiness]])

structure Rejection where
  item : ItemRef
  byLandlord : String
  declared : Observation
  effectiveRejectionOfThisIntake : Evidence := .unknown
  deriving Repr

def Rejection.effective (a : Rejection) (q : RejectionReason) (n : NewItem) (s : EndInventoryItem)
    (i : Inventory) (e : PachtEnding) (r : Review) : Guard :=
  if a.item != q.item then gap reversionSource "Ablehnung der Übernahme genau dieses Inventarstücks"
  else .all [
    q.permitted n s i e r,
    .check "Ablehnung ist dem konkret bezeichneten Verpächter zugeordnet" (a.byLandlord == r.ref.landlord),
    a.declared.seen r.asOf "Ablehnung der Übernahme dieses Stücks ist rechtlich wirksam geworden" [reversionSource],
    relate e.ended a.declared Moment.noLaterThan reversionSource "Wirksame Ablehnung liegt beim oder nach dem maßgeblichen Pachtende",
    fact reversionSource "Die rechtlich wirksame Ablehnung betrifft dieses einzelne Stück" a.effectiveRejectionOfThisIntake]

inductive ReturnReview where
  | noRejection (examinedAndExcluded : Evidence)
  | rejected (newItem : NewItem) (reason : RejectionReason) (declaration : Rejection)
  | unknown | disputed
  deriving Repr

def ReturnReview.rejectedInScope (review : ReturnReview) (s : EndInventoryItem) (i : Inventory)
    (e : PachtEnding) (r : Review) : Guard :=
  match review with
  | .noRejection checked =>
    fact returnSource "Eine rechtlich einschlägige Ablehnung der Übernahme dieses Stücks liegt vor"
      (match checked with | .yes => .no | .disputed => .disputed | _ => .unknown)
  | .rejected n q a => a.effective q n s i e r
  | .unknown => gap returnSource "Wirksame Ablehnung der konkreten Übernahme ist für den Rückgabeumfang zu prüfen"
  | .disputed => fact returnSource "Wirksame Ablehnung gerade dieser Übernahme ist streitig" .disputed

def EndInventoryItem.returnedToLandlord (s : EndInventoryItem) (decision : ReturnReview)
    (i : Inventory) (e : PachtEnding) (r : Review) : Guard := .all [
  s.onHand i e r returnSource,.deny (decision.rejectedInScope s i e r)]

structure AppraisedTotals where
  reference : InventoryRef
  pricesAt : Observation
  initialAtEndPricesCents : Nat
  returnableAtEndPricesCents : Nat
  bothInventoriesAndEndPricesLegallyEstablished : Evidence := .unknown
  deriving Repr

def AppraisedTotals.comparable (a : AppraisedTotals) (i : Inventory) (e : PachtEnding) (r : Review) : Guard :=
  if a.reference != i.ref then gap pricingSource "Beide Gesamtschätzwerte gehören zum selben übernommenen und rückgabepflichtigen Inventar"
  else .all [i.appraised r pricingSource,e.proven r pricingSource,
    match (Inventory.takeover i).when?,e.ended.when? with
    | some accepted,some ended =>
      if sameMoment accepted ended then gap pricingSource "Reihenfolge der Schätzwertübernahme und des rechtlichen Pachtendes bei gleicher Zeitmarke"
      else .check "Das verglichene Inventar wurde vor dem rechtlichen Pachtende zum Schätzwert übernommen" (accepted.noLaterThan ended)
    | _,_ => relate (Inventory.takeover i) e.ended Moment.noLaterThan pricingSource "Schätzwertübernahme und rechtliches Pachtende sind zeitlich belegt",
    match a.pricesAt,e.ended with
    | .occurred valuation,.occurred ended =>
      if sameMoment valuation ended then .top else gap pricingSource "Schätzwerte auf der Preisgrundlage zum rechtlichen Pachtende"
    | .disputed,_ | _,.disputed => fact pricingSource "Preisgrundlage zum Pachtende ist streitig" .disputed
    | _,_ => gap pricingSource "Preisgrundlage zum Pachtende ist belegt",
    fact pricingSource "Gesamtschätzwerte des übernommenen und rechtlich zurückzugewährenden Bestands sind beide zu Endpreisen bestimmt"
      a.bothInventoriesAndEndPricesLegallyEstablished]

inductive BalancingParty where
  | tenant | landlord
  deriving Repr

def AppraisedTotals.difference (a : AppraisedTotals) (party : BalancingParty) : Nat :=
  match party with
  | .tenant => a.initialAtEndPricesCents - a.returnableAtEndPricesCents
  | .landlord => a.returnableAtEndPricesCents - a.initialAtEndPricesCents

theorem atMostOnePartyOwesPositiveDifference (a : AppraisedTotals) :
    a.difference .tenant = 0 ∨ a.difference .landlord = 0 := by
  change a.initialAtEndPricesCents - a.returnableAtEndPricesCents = 0 ∨
    a.returnableAtEndPricesCents - a.initialAtEndPricesCents = 0
  omega

def AppraisedTotals.owed (a : AppraisedTotals) (party : BalancingParty)
    (i : Inventory) (e : PachtEnding) (r : Review) : Guard :=
  let certified := a.comparable i e r
  if certified.established then .all [certified,
    .check s!"Schätzwertdifferenz in der geprüften Richtung beträgt {a.difference party} Cent" (0 < a.difference party)]
  else certified

def riskRule (c : Casualty) (item : ItemReview) (i : Inventory) (r : Review) : Branch String :=
  branch "pacht-appraisal" "casualty-risk" "Der Pächter trägt die Gefahr des festgestellten zufälligen Inventarschadens."
    r [riskSource] (c.tenantRisk item i r) (c.event.when?.bind (·.tick?))

def disposalRule (d : Disposition) (item : ItemReview) (i : Inventory) (r : Review) : Branch String :=
  branch "pacht-appraisal" "proper-disposal" "Der Pächter darf in dem konkret geprüften Rahmen ordnungsmäßiger Wirtschaft über das Inventarstück verfügen."
    r [disposalSource] (d.permitted item i r)

def maintenanceRule (m : MaintenanceScope) (i : Inventory) (r : Review) : Branch String :=
  branch "pacht-appraisal" "keep-and-replace" "Der Pächter hat den konkret beurteilten Erhaltungszustand und Umfang laufenden Ersatzes am Inventar zu wahren."
    r [maintenanceSource] (m.owed i r)

def entryRule (n : NewItem) (i : Inventory) (r : Review) : Branch String :=
  branch "pacht-appraisal" "landlord-ownership-on-incorporation" s!"{n.ref.item} wird mit Einverleibung Eigentum des Verpächters."
    r [incorporationSource] (n.incorporatedInto i r incorporationSource) (n.incorporated.when?.bind (·.tick?))

def returnRule (s : EndInventoryItem) (decision : ReturnReview) (i : Inventory)
    (e : PachtEnding) (r : Review) : Branch String :=
  branch "pacht-appraisal" "return-existing-item" "Der Pächter hat das beim Ende vorhandene Stück im geprüften Rückgabeumfang zurückzugewähren."
    r [returnSource] (s.returnedToLandlord decision i e r) (e.ended.when?.bind (·.tick?))

def mayRejectRule (q : RejectionReason) (n : NewItem) (s : EndInventoryItem) (i : Inventory)
    (e : PachtEnding) (r : Review) : Branch String :=
  branch "pacht-appraisal" "landlord-may-reject" "Der Verpächter darf das bestimmt bezeichnete überflüssige oder zu wertvolle Stück bei Pachtende ablehnen."
    r [refusalSource] (q.permitted n s i e r)

def reversionRule (d : Rejection) (q : RejectionReason) (n : NewItem) (s : EndInventoryItem) (i : Inventory)
    (e : PachtEnding) (r : Review) : Branch String :=
  branch "pacht-appraisal" "tenant-ownership-on-rejection" "Das Eigentum am bezeichneten Stück geht mit der wirksamen Ablehnung auf den Pächter über."
    r [reversionSource] (d.effective q n s i e r) (d.declared.when?.bind (·.tick?))

def pricingRule (a : AppraisedTotals) (i : Inventory) (e : PachtEnding) (r : Review) : Branch String :=
  branch "pacht-appraisal" "common-valuation-basis" "Für beide Gesamtschätzwerte ist die zugeordnete Preisgrundlage bei Pachtende maßgeblich."
    r [pricingSource] (a.comparable i e r) (e.ended.when?.bind (·.tick?))

def balanceRule (a : AppraisedTotals) (party : BalancingParty) (i : Inventory) (e : PachtEnding) (r : Review) : Branch String :=
  let name := match party with | .tenant => "Pächter" | .landlord => "Verpächter"
  let applicable := a.owed party i e r
  let text := if applicable.established then
    s!"Der {name} hat die Gesamtschätzwertdifferenz von {a.difference party} Cent in Geld auszugleichen."
    else s!"Eine in Geld auszugleichende Gesamtschätzwertdifferenz zu Lasten des {name}s ist belegt."
  branch "pacht-appraisal" ("balance-" ++ name) text r [balanceSource,pricingSource] applicable (e.ended.when?.bind (·.tick?))

namespace Examples

open PachtContracts.Examples (day parcel review)
open PachtInventory.Examples (invRef appraisedInventory ordinary pump)

private def loss : Casualty := ⟨pump.ref,.occurred (day 13),.deterioration,.yes⟩
private def disposition : Disposition := ⟨pump.ref,day 19,.yes,.yes⟩
private def upkeep : MaintenanceScope := ⟨invRef,day 19,"Ersatz für Pumpenprüfung im nachgewiesenen Inventarumfang",.yes⟩
private def newPump : NewItem := ⟨⟨invRef,"Zusatzpumpe P5"⟩,.occurred (day 8),.occurred (day 11),.yes,.yes⟩
private def ending : PachtEnding := ⟨parcel,.occurred (day 21),"Wirksamer Aufhebungsvertrag",.yes⟩
private def finalReview : Review := {review with asOf := day 24,interval := {review.interval with ended := some (day 21)}}
private def finalInventory : Inventory := {appraisedInventory with testedAt := day 24}
private def lateInventory : Inventory := {finalInventory with
  treatment := .appraised ⟨finalInventory.ref,.occurred (day 22),.yes,.yes⟩}
private def finalPump : EndInventoryItem := ⟨newPump.ref,ending.ended,.yes⟩
private def excess : RejectionReason := ⟨newPump.ref,day 24,.no,.yes⟩
private def rejection : Rejection := ⟨newPump.ref,parcel.landlord,.occurred (day 22),.yes⟩
private def totals : AppraisedTotals := ⟨invRef,ending.ended,95000,82000,.yes⟩
private def openBy (g : Guard) : Bool := !g.established && !g.established false

set_option maxHeartbeats 8500000
set_option maxRecDepth 8192

theorem takeoverAtAppraisalSeparatesAccidentalRiskPowerAndMaintenance :
    (riskRule loss pump appraisedInventory review).supported = true ∧
    (riskRule {loss with accidental := .no} pump appraisedInventory review).guard.established false = true ∧
    (riskRule loss pump ordinary review).guard.established false = true ∧
    (disposalRule disposition pump appraisedInventory review).supported = true ∧
    openBy (disposalRule {disposition with withinProperManagement := .unknown} pump appraisedInventory review).guard = true ∧
    (maintenanceRule upkeep appraisedInventory review).supported = true := by decide

theorem incorporationAndLaterRejectionHaveDifferentOwnershipTimes :
    (entryRule newPump appraisedInventory review).eventAt = (day 11).tick? ∧
    (entryRule {newPump with incorporated := .absent} appraisedInventory review).guard.established false = true ∧
    (returnRule finalPump (.noRejection .yes) finalInventory ending finalReview).supported = true ∧
    (mayRejectRule excess newPump finalPump finalInventory ending finalReview).supported = true ∧
    (reversionRule rejection excess newPump finalPump finalInventory ending finalReview).eventAt = (day 22).tick? ∧
    (returnRule finalPump (.rejected newPump excess rejection) finalInventory ending finalReview).guard.established false = true ∧
    openBy (reversionRule {rejection with declared := .unknown} excess newPump finalPump finalInventory ending finalReview).guard = true := by decide

theorem monetaryBalanceChangesDirectionAndRequiresTheSameEndPrices :
    (balanceRule totals .tenant finalInventory ending finalReview).supported = true ∧
    totals.difference .tenant = 13000 ∧
    (balanceRule totals .landlord finalInventory ending finalReview).guard.established false = true ∧
    (balanceRule {totals with returnableAtEndPricesCents := 96000} .landlord finalInventory ending finalReview).supported = true ∧
    (balanceRule {totals with returnableAtEndPricesCents := 95000} .tenant finalInventory ending finalReview).guard.established false = true ∧
    openBy (balanceRule {totals with pricesAt := .occurred (day 20)} .tenant finalInventory ending finalReview).guard = true ∧
    (balanceRule totals .tenant lateInventory ending finalReview).guard.established false = true := by decide

private def demo (id description : String) (r : Review) (findings : List (Branch String)) : PackageCase :=
  ⟨"PS-" ++ id,description,findings,r.asOf.tick?,[],
    ["Ordnungsmäßige Wirtschaft und Schätzwerte sind konkret zugeordnete Bewertungsbefunde. Eigentumswechsel und Risiken betreffen das einzelne Stück."]⟩

def cases : List PackageCase := [
  demo "ZUFAELLIGER-SCHADEN" "Die Pumpe hat sich nach der Inventarübernahme zum Schätzwert zufällig verschlechtert." review
    [riskRule loss pump appraisedInventory review],
  demo "SCHADEN-NICHT-ZUFAELLIG" "Zufall als Ursache des konkreten Schadens ist ausdrücklich ausgeschlossen." review
    [riskRule {loss with accidental := .no} pump appraisedInventory review],
  demo "ORDNUNGSMAESSIGE-VERFUEGUNG" "Die konkret bezeichnete Verfügung über das Inventar ist in ordnungsmäßiger Wirtschaft zulässig." review
    [disposalRule disposition pump appraisedInventory review],
  demo "ERHALTUNG-UND-ERSATZ" "Der laufende Ersatz des beurteilten Inventarstücks ist nach den Regeln ordnungsmäßiger Wirtschaft erforderlich." review
    [maintenanceRule upkeep appraisedInventory review],
  demo "EINVERLEIBUNG-UND-EIGENTUM" "Die Pächterin hat die Zusatzpumpe angeschafft und am angegebenen Zeitpunkt in das Inventar einverleibt." review
    [entryRule newPump appraisedInventory review],
  demo "VOR-EINVERLEIBUNG" "Anschaffung ist belegt. Einverleibung des Stücks ist tatsächlich noch nicht erfolgt." review
    [entryRule {newPump with incorporated := .absent} appraisedInventory review],
  demo "RUECKGEWAEHR-BEI-PACHTENDE" "Das konkret vorhandene Stück ist bei Pachtende ohne Übernahmeablehnung zurückzugewähren." finalReview
    [returnRule finalPump (.noRejection .yes) finalInventory ending finalReview],
  demo "ABLEHNUNG-EINES-ZU-WERTVOLLEN-STUECKS" "Die vom Pächter erworbene Zusatzpumpe ist für das Grundstück zu wertvoll. Die wirksame Übernahmeablehnung ist belegt." finalReview
    [mayRejectRule excess newPump finalPump finalInventory ending finalReview,
     reversionRule rejection excess newPump finalPump finalInventory ending finalReview,
     returnRule finalPump (.rejected newPump excess rejection) finalInventory ending finalReview],
  demo "ABLEHNUNG-NOCH-OFFEN" "Die Ablehnungsbefugnis ist belegt. Es fehlt ein Nachweis ihrer tatsächlichen Ausübung." finalReview
    [mayRejectRule excess newPump finalPump finalInventory ending finalReview,
     reversionRule {rejection with declared := .unknown} excess newPump finalPump finalInventory ending finalReview],
  demo "SCHAETZWERTDIFFERENZ-ZU-LASTEN-PAECHTER" "Bei Endpreisen überwiegt der Gesamtschätzwert des übernommenen Inventars den Wert des zurückzugewährenden." finalReview
    [pricingRule totals finalInventory ending finalReview,balanceRule totals .tenant finalInventory ending finalReview],
  demo "SCHAETZWERTDIFFERENZ-ZU-LASTEN-VERPAECHTER" "Bei gleicher Preisbasis überwiegt der Schätzwert des zurückzugewährenden Inventars." finalReview
    [balanceRule {totals with returnableAtEndPricesCents := 96000} .landlord finalInventory ending finalReview],
  demo "FREMDER-PREISZEITPUNKT" "Der Betrag stammt aus einer Wertermittlung mit Preisen vor Pachtende. Eine rechtlich richtige Endpreisermittlung ist offen." finalReview
    [pricingRule {totals with pricesAt := .occurred (day 20)} finalInventory ending finalReview,
     balanceRule {totals with pricesAt := .occurred (day 20)} .tenant finalInventory ending finalReview],
  demo "UEBERNAHME-NACH-PACHTENDE" "Die eingetragene Schätzwertübernahme liegt am Tag nach rechtlichem Pachtende." finalReview
    [pricingRule totals lateInventory ending finalReview,balanceRule totals .tenant lateInventory ending finalReview]
]

end Examples

def package : Package := ⟨"pacht-appraised-inventory","Schätzwertinventar nach § 582a BGB",Examples.cases⟩

end GermanLegalLean.BGB.PachtAppraisedInventory
