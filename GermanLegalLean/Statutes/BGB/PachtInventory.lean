import GermanLegalLean.Statutes.BGB.PachtContracts

namespace GermanLegalLean.BGB.PachtInventory

open AvoidanceGrounds (Moment Observation)
open PachtContracts (PachtRef Review branch fact gap relate sameMoment)

abbrev careSource := "bgb.582.1.1.tenant-maintains-leased-inventory"
abbrev ownerReplacementSource := "bgb.582.2.1.landlord-replaces-loss-not-chargeable-to-tenant"
abbrev animalsSource := "bgb.582.2.2.tenant-replaces-ordinary-livestock-loss-within-proper-management"
abbrev pledgeSource := "bgb.583.1.1.tenants-lien-for-inventory-claims-on-items-in-possession"
abbrev preventEnforcementSource := "bgb.583.2.1.security-can-avert-enforcement-of-tenants-lien"
abbrev individualReleaseSource := "bgb.583.2.2.security-to-value-frees-individual-item"
abbrev restrictionsSource := "bgb.583a.1.operation-inventory-restriction-requires-purchase-at-appraised-value"

structure InventoryRef where
  pacht : PachtRef
  listId : String
  deriving BEq, Repr

structure AppraisalAgreement where
  reference : InventoryRef
  accepted : Observation
  actuallyTakenAtAppraisedValue : Evidence := .unknown
  obligatedToReturnAtAppraisedValue : Evidence := .unknown
  deriving Repr

inductive Treatment where
  | ordinary (appraisalAgreementExcludedOnFullReview : Evidence)
  | appraised (agreement : AppraisalAgreement)
  | unknown | disputed
  deriving Repr

structure Inventory where
  ref : InventoryRef
  testedAt : Moment
  includedInThisPacht : Evidence := .unknown
  treatment : Treatment := .unknown
  deriving Repr

def Inventory.applies (i : Inventory) (r : Review) (source : String) : Guard :=
  r.atSameTime i.ref.pacht i.testedAt source (.all [
    r.formed source,r.parcel source,
    .check "Das mitverpachtete Inventar ist durch eine bestimmte Übersicht zugeordnet" !i.ref.listId.isEmpty,
    fact source "Das bezeichnete Inventar wird mit genau diesem Grundstück verpachtet" i.includedInThisPacht])

def AppraisalAgreement.conditions (a : AppraisalAgreement) (i : Inventory) (r : Review) (source : String) : Guard :=
  if a.reference != i.ref then gap source "Übernahme und Rückgewähr des genau bezeichneten mitverpachteten Inventars zum Schätzwert"
  else .all [
    a.accepted.seen r.asOf "Rechtlich erhebliche tatsächliche Inventarübernahme" [source],
    relate r.conclusion a.accepted Moment.noLaterThan source "Die Schätzwertübernahme liegt seit Abschluss dieses Vertrags",
    fact source "Der Pächter hat gerade dieses Inventar zum Schätzwert übernommen" a.actuallyTakenAtAppraisedValue,
    fact source "Der Pächter ist zur Rückgewähr dieses Inventars bei Pachtende ebenfalls zum Schätzwert verpflichtet"
      a.obligatedToReturnAtAppraisedValue]

def Inventory.appraised (i : Inventory) (r : Review) (source : String) : Guard := .all [
  i.applies r source,
  match i.treatment with
  | .appraised a => a.conditions i r source
  | .ordinary checked =>
    fact source "Maßgebliche Schätzwertübernahme ist rechtlich festgestellt"
      (match checked with | .yes => .no | .disputed => .disputed | _ => .unknown)
  | .unknown => gap source "Rechtlich wirksame Schätzwertübernahme ist für das konkret verpachtete Inventar geprüft"
  | .disputed => fact source "Rechtlich wirksame Schätzwertübernahme ist streitig" .disputed]

def Inventory.ordinary (i : Inventory) (r : Review) (source : String) : Guard := .all [
  i.applies r source, .deny (i.appraised r source)]

inductive ItemKind where
  | livestock | otherItem | unknown | disputed
  deriving Repr

structure ItemRef where
  inventory : InventoryRef
  item : String
  deriving BEq, Repr

structure ItemReview where
  ref : ItemRef
  examinedAt : Moment
  kind : ItemKind
  itemWithinInventoriedScope : Evidence := .unknown
  deriving Repr

def ItemReview.applies (item : ItemReview) (i : Inventory) (r : Review) (source : String) : Guard :=
  if item.ref.inventory != i.ref || !sameMoment item.examinedAt r.asOf then
    gap source "Inventarstück ist der konkret geprüften Inventarübersicht und dem Bewertungszeitpunkt zugeordnet"
  else .all [i.applies r source,
    .check "Das einzelne Inventarstück ist bestimmt" !item.ref.item.isEmpty,
    fact source "Genau dieses Stück gehört nach rechtlicher Prüfung zum maßgeblichen mitverpachteten Inventar"
      item.itemWithinInventoriedScope]

def ItemReview.livestock (item : ItemReview) : Guard :=
  match item.kind with
  | .livestock => fact animalsSource "Inventarstück ist als zum Inventar gehörendes Tier festgestellt" .yes
  | .otherItem => fact animalsSource "Inventarstück ist als zum Inventar gehörendes Tier festgestellt" .no
  | .unknown => gap animalsSource "Gehört das konkret geprüfte Stück zum Tierbestand der Pacht"
  | .disputed => fact animalsSource "Die Zuordnung zum Tierbestand ist streitig" .disputed

def ItemReview.maintenanceDuty (item : ItemReview) (i : Inventory) (r : Review) : Guard := .all [
  r.during careSource,i.ordinary r careSource,item.applies i r careSource]

structure Loss where
  reference : ItemRef
  removed : Observation
  assignableToTenant : Evidence := .unknown
  ordinaryLivestockLoss : Evidence := .unknown
  replacingThisLossIsProperManagement : Evidence := .unknown
  deriving Repr

def Loss.applies (loss : Loss) (item : ItemReview) (i : Inventory) (r : Review) (source : String) : Guard :=
  if loss.reference != item.ref then gap source "Abgang muss genau dieses Inventarstück und seinen geprüften Umfang betreffen"
  else .all [item.applies i r source,r.during source,i.ordinary r source,
    loss.removed.seen r.asOf "Tatsächlicher Abgang des Inventarstücks ist belegt" [source],
    relate r.interval.begins loss.removed Moment.noLaterThan source "Das Stück kam während des maßgeblichen laufenden Pachtzeitraums in Abgang"]

def Loss.tenantReplaces (loss : Loss) (item : ItemReview) (i : Inventory) (r : Review) : Guard := .all [
  loss.applies item i r animalsSource,item.livestock,
  fact animalsSource "Abgang des konkret bezeichneten Tiers ist im beurteilten Umfang gewöhnlich" loss.ordinaryLivestockLoss,
  fact animalsSource "Ersatz genau dieses Umfangs entspricht ordnungsmäßiger Wirtschaft" loss.replacingThisLossIsProperManagement]

def Loss.landlordReplaces (loss : Loss) (item : ItemReview) (i : Inventory) (r : Review) : Guard := .all [
  loss.applies item i r ownerReplacementSource,
  .deny (fact ownerReplacementSource "Der Pächter hat die Ursache genau dieses Abgangs zu vertreten" loss.assignableToTenant),
  .deny (loss.tenantReplaces item i r)]

structure InventoryClaim where
  reference : InventoryRef
  claimId : String
  owner : String
  debtor : String
  examinedAt : Moment
  legallyOwedAndRelatedToThisInventory : Evidence := .unknown
  deriving Repr

def InventoryClaim.secures (claim : InventoryClaim) (i : Inventory) (r : Review) : Guard :=
  r.atSameTime claim.reference.pacht claim.examinedAt pledgeSource (
    if claim.reference != i.ref then gap pledgeSource "Forderung gegen den Verpächter betrifft dasselbe mitgepachtete Inventar"
    else .all [
      .check "Forderung des Pächters gegen genau diesen Verpächter ist konkret bezeichnet"
        (!claim.claimId.isEmpty && claim.owner == r.ref.tenant && claim.debtor == r.ref.landlord),
      fact pledgeSource "Die Forderung besteht im geprüften Umfang aufgrund eines Bezugs zum mitgepachteten Inventar"
        claim.legallyOwedAndRelatedToThisInventory])

structure TenantPossession where
  reference : ItemRef
  entered : Observation
  possessedAt : Moment
  belongsToTenantsPossession : Evidence := .unknown
  deriving Repr

def TenantPossession.proven (p : TenantPossession) (item : ItemReview) (r : Review) : Guard :=
  r.atSameTime p.reference.inventory.pacht p.possessedAt pledgeSource (
    if p.reference != item.ref then gap pledgeSource "Besitzbefund zu genau diesem mitgepachteten Inventarstück"
    else .all [p.entered.seen r.asOf "Das Inventarstück ist in den Besitz des Pächters gelangt" [pledgeSource],
      fact pledgeSource "Rechtlich maßgeblicher Besitz ist für genau dieses Inventarstück belegt" p.belongsToTenantsPossession])

structure TenantLien where
  inventory : Inventory
  item : ItemReview
  claim : InventoryClaim
  possession : TenantPossession
  deriving Repr

def TenantLien.arises (l : TenantLien) (r : Review) : Guard := .all [
  l.item.applies l.inventory r pledgeSource,l.claim.secures l.inventory r,l.possession.proven l.item r]

structure SecurityReview where
  reference : ItemRef
  claimId : String
  supplied : Observation
  providedBy : String
  depositedValueCents : Nat
  legallyQualifyingAndValuedSecurity : Evidence := .unknown
  securingEnforcementInThisScope : Evidence := .unknown
  deriving Repr

def SecurityReview.proven (s : SecurityReview) (l : TenantLien) (r : Review) (source : String) : Guard :=
  if s.reference != l.item.ref || s.claimId != l.claim.claimId then gap source "Sicherheit betrifft genau das bezeichnete Pfandrecht"
  else .all [
    l.arises r,
    .check "Die tatsächlich bezeichnete Sicherheit ist dem Verpächter als Leistendem zugeordnet" (s.providedBy == r.ref.landlord),
    s.supplied.seen r.asOf "Die Sicherheit ist tatsächlich geleistet" [source],
    fact source "Sicherheitsleistung und geleisteter Wert sind rechtlich festgestellt" s.legallyQualifyingAndValuedSecurity]

def SecurityReview.preventsEnforcement (s : SecurityReview) (l : TenantLien) (r : Review) : Guard := .all [
  s.proven l r preventEnforcementSource,
  fact preventEnforcementSource "Die Leistung deckt gerade die rechtlichen Anforderungen der Sicherheitsleistung gegen die Geltendmachung"
    s.securingEnforcementInThisScope]

structure ItemValue where
  reference : ItemRef
  testedAt : Moment
  valueCents : Nat
  legallyMaterialValueEstablished : Evidence := .unknown
  deriving Repr

def ItemValue.releases (v : ItemValue) (s : SecurityReview) (l : TenantLien) (r : Review) : Guard :=
  r.atSameTime v.reference.inventory.pacht v.testedAt individualReleaseSource (
    if v.reference != l.item.ref then gap individualReleaseSource "Wert genau dieses einzelnen Pfandgegenstands"
    else
      let certified := Guard.all [s.proven l r individualReleaseSource,
        fact individualReleaseSource "Der rechtlich maßgebliche Wert des einzelnen Inventarstücks ist belegt"
          v.legallyMaterialValueEstablished]
      if certified.established then .all [certified,
        .check s!"Sicherheitsleistung erreicht den Wert des einzelnen Stücks von {v.valueCents} Cent" (v.valueCents ≤ s.depositedValueCents)]
      else certified)

inductive InventoryRestriction where
  | prohibition | priorConsent | requiredSaleToLandlord | other | unresolved | disputed
  deriving Repr

structure RestrictionClause where
  ref : PachtRef
  checkedAt : Moment
  term : String
  describedInventory : String
  asPachtOfAnOperation : Evidence := .unknown
  restriction : InventoryRestriction
  landlordAcquisitionUponEndAtAppraisal : Evidence := .unknown
  deriving Repr

def RestrictionClause.scope (f : RestrictionClause) (r : Review) : Guard :=
  r.atSameTime f.ref f.checkedAt restrictionsSource (.all [r.formed restrictionsSource,
    .check "Bezeichnete Vertragsbestimmung und betroffenes Inventar sind bestimmt" (!f.term.isEmpty && !f.describedInventory.isEmpty),
    fact restrictionsSource "Vertraglicher Verfügungsumfang betrifft den Pächter eines Betriebs" f.asPachtOfAnOperation,
    match f.restriction with
    | .prohibition | .priorConsent | .requiredSaleToLandlord => .top
    | .other => .bottom
    | .unresolved => gap restrictionsSource "Art der konkret bezeichneten Inventarbeschränkung ist zu beurteilen"
    | .disputed => fact restrictionsSource "Art der Inventarbeschränkung ist streitig" .disputed])

def RestrictionClause.permitted (f : RestrictionClause) (r : Review) : Guard := .all [
  f.scope r,fact restrictionsSource "Der Verpächter hat sich für das Pachtende zum Erwerb des konkret erfassten Inventars zum Schätzwert verpflichtet"
    f.landlordAcquisitionUponEndAtAppraisal]

def careRule (item : ItemReview) (i : Inventory) (r : Review) : Branch String :=
  branch "pacht-inventory" "care" s!"Der Pächter hat das einzelne Inventarstück {item.ref.item} zu erhalten."
    r [careSource] (item.maintenanceDuty i r)

def ownerReplacementRule (loss : Loss) (item : ItemReview) (i : Inventory) (r : Review) : Branch String :=
  branch "pacht-inventory" "landlord-replacement" s!"Der Verpächter hat das in Abgang gekommene Inventarstück {item.ref.item} zu ersetzen."
    r [ownerReplacementSource] (loss.landlordReplaces item i r)

def livestockRule (loss : Loss) (item : ItemReview) (i : Inventory) (r : Review) : Branch String :=
  branch "pacht-inventory" "ordinary-livestock" s!"Der Pächter hat den gewöhnlichen Abgang von {item.ref.item} im geprüften ordnungsmäßigen Umfang zu ersetzen."
    r [animalsSource] (loss.tenantReplaces item i r)

def lienRule (l : TenantLien) (r : Review) : Branch String :=
  branch "pacht-inventory" "tenant-lien" s!"Der Pächter hat für {l.claim.claimId} das gesetzliche Pfandrecht am mitgepachteten Inventarstück {l.item.ref.item}."
    r [pledgeSource] (l.arises r)

def enforcementRule (l : TenantLien) (s : SecurityReview) (r : Review) : Branch String :=
  branch "pacht-inventory" "enforcement-prevented" "Die hinreichende Sicherheitsleistung des Verpächters wendet die Geltendmachung des konkret geprüften Pfandrechts ab."
    r [preventEnforcementSource] (s.preventsEnforcement l r)

def releaseRule (l : TenantLien) (s : SecurityReview) (v : ItemValue) (r : Review) : Branch String :=
  branch "pacht-inventory" "release-item" s!"Die Sicherheit in Höhe des rechtlich maßgeblichen Werts befreit {l.item.ref.item} von diesem Pfandrecht."
    r [individualReleaseSource] (v.releases s l r)

def restrictionRule (r : Review) (c : RestrictionClause) : Branch String :=
  branch "pacht-inventory" "clause-passes-583a" "Die bezeichnete Verfügungsbeschränkung erfüllt die hierfür notwendige Wirksamkeitsvoraussetzung des § 583a."
    r [restrictionsSource] (c.permitted r)

namespace Examples

open PachtContracts.Examples (day parcel review)

def invRef : InventoryRef := ⟨parcel,"Inventar H26"⟩
def ordinary : Inventory := ⟨invRef,day 19,.yes,.ordinary .yes⟩
def appraisedInventory : Inventory := {ordinary with treatment := .appraised ⟨invRef,.occurred (day 3),.yes,.yes⟩}
def pump : ItemReview := ⟨⟨invRef,"Pumpe P4"⟩,day 19,.otherItem,.yes⟩
private def calf : ItemReview := ⟨⟨invRef,"Kalb K4"⟩,day 19,.livestock,.yes⟩
private def lostPump : Loss := ⟨pump.ref,.occurred (day 10),.no,.no,.unknown⟩
private def ordinaryLoss : Loss := ⟨calf.ref,.occurred (day 10),.no,.yes,.yes⟩
private def owed : InventoryClaim := ⟨invRef,"Ausgleich P4",parcel.tenant,parcel.landlord,day 19,.yes⟩
private def actualPossession : TenantPossession := ⟨pump.ref,.occurred (day 3),day 19,.yes⟩
private def lien : TenantLien := ⟨ordinary,pump,owed,actualPossession⟩
private def security : SecurityReview := ⟨pump.ref,owed.claimId,.occurred (day 18),parcel.landlord,95000,.yes,.yes⟩
private def value : ItemValue := ⟨pump.ref,day 19,95000,.yes⟩
private def restriction : RestrictionClause :=
  ⟨parcel,day 19,"Anlage Regel R4","Verkaufsbeschränkung E-Geräte",.yes,.priorConsent,.yes⟩
private def openBy (g : Guard) : Bool := !g.established && !g.established false

set_option maxHeartbeats 8500000
set_option maxRecDepth 8192

theorem animalLossDisplacesOrdinaryLandlordReplacementOnlyWhenEstablished :
    (careRule pump ordinary review).supported = true ∧
    (careRule pump appraisedInventory review).guard.established false = true ∧
    (ownerReplacementRule lostPump pump ordinary review).supported = true ∧
    (livestockRule ordinaryLoss calf ordinary review).supported = true ∧
    (ownerReplacementRule ordinaryLoss calf ordinary review).guard.established false = true ∧
    openBy (ownerReplacementRule {ordinaryLoss with ordinaryLivestockLoss := .unknown} calf ordinary review).guard = true ∧
    (ownerReplacementRule {lostPump with assignableToTenant := .yes} pump ordinary review).guard.established false = true := by decide

theorem lienUsesSpecificClaimAndPossessionAndTwoSeparateSecurityEffects :
    (lienRule lien review).supported = true ∧
    openBy (lienRule {lien with possession := {actualPossession with entered := .unknown}} review).guard = true ∧
    (lienRule {lien with claim := {owed with legallyOwedAndRelatedToThisInventory := .no}} review).guard.established false = true ∧
    (enforcementRule lien security review).supported = true ∧
    (releaseRule lien security value review).supported = true ∧
    (releaseRule lien {security with depositedValueCents := 94999} value review).guard.established false = true ∧
    openBy (releaseRule lien {security with legallyQualifyingAndValuedSecurity := .unknown} value review).guard = true ∧
    openBy (releaseRule lien security {value with reference := calf.ref} review).guard = true := by decide

theorem eachRestrictionNeedsTheLandlordsAppraisedPurchaseCommitment :
    (restrictionRule review restriction).supported = true ∧
    (restrictionRule review {restriction with restriction := .prohibition}).supported = true ∧
    (restrictionRule review {restriction with restriction := .requiredSaleToLandlord}).supported = true ∧
    (restrictionRule review {restriction with landlordAcquisitionUponEndAtAppraisal := .no}).guard.established false = true ∧
    openBy (restrictionRule review {restriction with landlordAcquisitionUponEndAtAppraisal := .unknown}).guard = true := by decide

private def demo (id description : String) (findings : List (Branch String)) : PackageCase :=
  ⟨"PI-" ++ id,description,findings,review.asOf.tick?,[],
  ["Inventarzuordnung, schuldrechtlicher Ersatzmaßstab und rechtlich wirksame Sicherheitsleistung sind konkret benannte Beurteilungen."]⟩

def cases : List PackageCase := [
  demo "GEWOEHNLICHES-INVENTAR" "Die Pumpe gehört zum mitverpachteten Bestand. Eine Schätzwertübernahme ist ausgeschlossen."
    [careRule pump ordinary review],
  demo "SCHAETZWERT-INVENTAR" "Das Inventar wurde zum Schätzwert zur späteren Rückgabe zum Schätzwert übernommen."
    [careRule pump appraisedInventory review],
  demo "ABGANG-OHNE-VERTRETENMUESSEN" "Die Pumpe kam ohne einen vom Pächter zu vertretenden Umstand in Abgang."
    [ownerReplacementRule lostPump pump ordinary review],
  demo "GEWOEHNLICHER-TIERABGANG" "Der gewöhnliche Tierabgang ist nach ordnungsmäßiger Wirtschaft genau in diesem Umfang zu ersetzen."
    [ownerReplacementRule ordinaryLoss calf ordinary review,livestockRule ordinaryLoss calf ordinary review],
  demo "TIERABGANG-OFFEN" "Der konkrete Abgang eines Tiers ist belegt. Seine Einordnung als gewöhnlicher Abgang ist offen."
    [ownerReplacementRule {ordinaryLoss with ordinaryLivestockLoss := .unknown} calf ordinary review,
     livestockRule {ordinaryLoss with ordinaryLivestockLoss := .unknown} calf ordinary review],
  demo "INVENTARFORDERUNG-UND-BESITZ" "Der Pächter hat eine Forderung gegen den Verpächter zu genau diesem mitverpachteten Inventar. Das Stück gelangte in seinen Besitz."
    [lienRule lien review],
  demo "MITGEPACHTETER-BESITZ-OFFEN" "Die Inventarliste ist bestätigt. Ein Besitznachweis genau zur Pumpe bleibt offen."
    [lienRule {lien with possession := {actualPossession with entered := .unknown}} review],
  demo "SICHERHEIT-FUER-SACHWERT" "Die tatsächlich geleistete und für die Geltendmachung rechtlich ausreichende Sicherheit erreicht den Wert des einzelnen Stücks."
    [enforcementRule lien security review,releaseRule lien security value review],
  demo "SICHERHEIT-EIN-CENT-WENIGER" "Die Sicherheit für die Freigabe des einzelnen Stücks liegt einen Cent unter dessen Wert."
    [releaseRule lien {security with depositedValueCents := 94999} value review],
  demo "SICHERHEIT-FUER-FREMDES-STUECK" "Die Geldleistung ist für die Pumpe gebunden. Der vorgelegte Wertbeleg stammt aus der Tierbewertung."
    [releaseRule lien security {value with reference := calf.ref} review],
  demo "VERFUEGUNGSBESCHRAENKUNG-MIT-ANKAUF" "Pacht eines Betriebs mit Zustimmungsklausel. Bindender Erwerb des betroffenen Inventars zum Schätzwert bei Pachtende ist belegt."
    [restrictionRule review restriction],
  demo "VERFUEGUNGSBESCHRAENKUNG-OHNE-ANKAUF" "Eine Verpflichtung des Verpächters zum Schätzwertankauf bei Pachtende ist ausdrücklich ausgeschlossen."
    [restrictionRule review {restriction with landlordAcquisitionUponEndAtAppraisal := .no}],
  demo "VERFUEGUNGSBESCHRAENKUNG-ANKAUF-OFFEN" "Es ist offen, ob die bisherige Vereinbarung einen bindenden Ankauf zum Schätzwert bei Pachtende enthält."
    [restrictionRule review {restriction with landlordAcquisitionUponEndAtAppraisal := .unknown}]
]

end Examples

def package : Package := ⟨"pacht-inventory","Inventarerhaltung, Pächterpfandrecht und Verfügungsbeschränkungen nach §§ 582, 583 und 583a BGB",Examples.cases⟩

end GermanLegalLean.BGB.PachtInventory
