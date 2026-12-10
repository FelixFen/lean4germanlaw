import GermanLegalLean.Statutes.BGB.UsufructEstablishmentAndDuties

namespace GermanLegalLean.Verification.IndependentLandAccessoryThirdRights

open GermanLegalLean.BGB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

open PerformanceBreach (Occurrence)
open ConveyanceByAgreement
open UsufructEstablishmentAndDuties
open AvoidanceGrounds (Moment Observation)
open MovablesTitle (Act Fact Position Question)

def event (name : String) (t : Tick) : Occurrence := ⟨name,t,.yes⟩
def atTime (s : Fin 86400) : Moment := ⟨Std.Time.PlainDate.ofYearMonthDayClip 1970 1 1,s⟩
def atMark (s : Fin 86400) : Observation := .occurred (atTime s)

def owner := "Finn Noll · Verkäufer"
def buyer := "Ruth Iven · Käuferin"
def lienHolder := "Werkbank Albtal"
def lien := "Pfandrecht W9 an der Hebeanlage"
def basis : LandRegisterTransactions.Matter :=
  ⟨"Liegenschaftsakte H-24","Hallenparzelle 61",owner,buyer,"Grundbuchamt Obersteg",.yes,150⟩
def registration := event "Ruth wird auf Parzelle 61 eingetragen" 54
def entry : LandRegisterTransactions.RegisterRecord :=
  ⟨registration,basis.id,basis.registry,.entry,.yes⟩
def setup : Conveyance :=
  ⟨basis,event "Notarielle Auflassung der Hallenparzelle" 28,.yes,
    .appearance ⟨.notary "Notarin Sorin" .yes,.personal owner,.personal buyer,.yes⟩,
    .unconditional,.yes⟩
def sale : TitleTransfer :=
  ⟨setup,"Eigentum an Hallenparzelle 61",.yes,.no,.yes,⟨some ⟨entry,basis.parcel,buyer⟩,.yes⟩,[],.yes⟩

def hoist : MovablesTitle.Object := ⟨⟨"Seilzuganlage HZ-14",.movable⟩,none⟩
def included : AccessoryScope := ⟨hoist.thing.id,basis.parcel,basis.id,.included⟩
def physicalTransfer (s : Fin 86400) : Act := ⟨hoist.key,owner,buyer,atMark s,.yes⟩
def observed (s : Fin 86400) (pos : Position) (question : MovablesTitle.Question) (answer : Evidence) : Fact :=
  ⟨hoist.key,atTime s,pos,question,answer⟩
def fair (s : Fin 86400) : List Fact := [
  observed s .before (.ownership owner) .no,observed s .before .lossFromOwner .no,
  observed s .before .ownerWasOnlyIndirectPossessor .no,
  observed s .atTime (.titleDefectKnown buyer owner) .no,
  observed s .atTime (.titleDefectGrossNegligence buyer owner) .no]

def foreignAcquisition (s : Fin 86400) (facts : List Fact) : AccessoryAcquisition :=
  let context : MovablesTitle.Context := ⟨basis.id,hoist,owner,buyer,atTime 150,.yes,facts⟩
  let receipt : AccessoryReceipt := ⟨included,event "Tatsächliche Besitzerlangung durch Ruth" s.val,
    .yes,.yes,context,atMark s,.foreignOwnership,⟨.ordinary,.none⟩⟩
  ⟨receipt,physicalTransfer 40,.yes,.delivery (physicalTransfer s),physicalTransfer s,.yes,.unknown⟩

def usual : AccessoryAcquisition :=
  foreignAcquisition 72 (observed 40 .atTime (.titleDefectKnown buyer owner) .yes :: fair 72)
def badAtReceipt : AccessoryAcquisition :=
  foreignAcquisition 72 (fair 72 ++ [observed 72 .atTime (.titleDefectKnown buyer owner) .yes])
def stolen : AccessoryAcquisition :=
  foreignAcquisition 72 (observed 72 .before .lossFromOwner .yes ::
    (fair 72).filter (fun p => p.question != .lossFromOwner))
def faultEarlier : AccessoryAcquisition := {usual with receipt.possessionBasedOnThisSale := .no}
def anotherParcel : AccessoryAcquisition := {usual with receipt.scope.parcel := "Nicht erfasste Parzelle 19"}
def ownBefore : AccessoryAcquisition :=
  {foreignAcquisition 44 (fair 44) with relevantCircumstancesStillApplyAtLaterLandCompletion := .yes}
def sameId : AccessoryAcquisition := {usual with receipt.obtainsPossession.name := registration.name}

def secured (known : Evidence) : AccessoryAcquisition :=
  let facts := [observed 72 .before (.ownership owner) .yes,observed 72 .before (.rightBurden lien lienHolder) .yes,
    observed 72 .atTime (.rightKnown buyer lien) known,observed 72 .atTime (.rightGrossNegligence buyer lien) .no]
  {usual with receipt.defect := .thirdPartyRight lien lienHolder,receipt.movable.facts := facts}

def recordedUsufruct : LandFoundation :=
  let right := "Nießbrauch N3 an der Hallenparzelle"
  let disposition : LandRegisterTransactions.Operation := .burdenLand right
  let acts : LandRegisterTransactions.AgreementFacts := {
    matter := basis
    operation := disposition
    agreement := ⟨some ⟨event "Dingliche Einigung über Nießbrauch N3" 28,basis.id,disposition,owner,buyer,.yes,.yes⟩,.yes⟩
    registration := ⟨some entry,.yes⟩
    statuteOtherwiseProvides := .no
    agreementContinuingAtCompletion := .yes }
  ⟨acts,right,.yes⟩

def usufructFor (f : AccessoryAcquisition) (decision : Evidence := .yes) : UsufructAccessoryAcquisition :=
  ⟨⟨recordedUsufruct,included,⟨registration,.yes,.yes,.no⟩⟩,f,decision⟩

def has (rules : List (Branch String)) (id : String) (t : Tick) : Bool :=
  rules.any (fun b => b.id == id && b.supported && b.eventAt == some t)

def positive (rules : List (Branch String)) : Bool := rules.any Branch.supported

def unresolved (rules : List (Branch String)) (id : String) : Bool :=
  rules.any (fun b => b.id == id && !b.supported && !b.guard.established false)

abbrev acquired := "conveyance-accessory-932-delivery-good-faith"
abbrev usufructGranted := "usufruct-land-accessory-usufruct-932-delivery-good-faith"
abbrev rankAppeared := "usufruct-land-accessory-priority-precedence-929-delivery-owner-at-title-extinct"
abbrev rankProtected := "usufruct-land-accessory-priority-known-right-929-delivery-owner-at-title-known-right"

theorem independent_case_binds_the_actual_accessory_possession_and_its_legal_context :
    has (accessoryAcquisitionRules sale usual) acquired 72 = true ∧
    positive (accessoryAcquisitionRules sale faultEarlier) = false ∧
    positive (accessoryAcquisitionRules sale anotherParcel) = false ∧
    positive (accessoryAcquisitionRules sale badAtReceipt) = false ∧
    positive (accessoryAcquisitionRules sale stolen) = false ∧
    has (accessoryAcquisitionRules sale ownBefore) acquired 54 = true ∧
    unresolved (accessoryAcquisitionRules sale {ownBefore with
      relevantCircumstancesStillApplyAtLaterLandCompletion := .unknown}) acquired = true := by
  decide +kernel

theorem independent_case_separates_title_and_lien_knowledge_and_relatively_limits_the_usufruct :
    has (accessoryUsufructAcquisitionRules (usufructFor usual)) usufructGranted 72 = true ∧
    has (accessoryRightRules sale (secured .no) lien lienHolder .yes)
      "conveyance-accessory-929-delivery-owner-at-title-extinct" 72 = true ∧
    has (accessoryUsufructPriorityRules (usufructFor (secured .no)) lien lienHolder .yes) rankAppeared 72 = true ∧
    has (accessoryUsufructPriorityRules (usufructFor (secured .yes)) lien lienHolder .yes) rankProtected 72 = true ∧
    positive (accessoryUsufructPriorityRules (usufructFor (secured .no)) "Fremder Sicherungszweck" lienHolder .yes) = false ∧
    unresolved (accessoryUsufructPriorityRules (usufructFor (secured .no) .unknown) lien lienHolder .yes) rankAppeared = true := by
  decide +kernel

def isDisputed (rules : List (Branch String)) (id : String) : Bool :=
  rules.any (fun b => b.id == id && !b.supported && b.guard.gaps.any (·.evidence == .disputed))

theorem the_ground_register_act_and_later_physical_receipt_have_distinct_recorded_identity :
    isDisputed (accessoryAcquisitionRules sale sameId) acquired = true ∧
    isDisputed (accessoryUsufructAcquisitionRules (usufructFor sameId)) usufructGranted = true ∧
    (acquiredTitleRule sale).supported = true := by
  decide +kernel

def preservedLossRecord : AccessoryAcquisition :=
  let atReceipt := stolen.receipt.movable.facts
  let later := [observed 96 .before (.ownership owner) .no,observed 96 .before (.directPossession buyer) .yes,
    observed 96 .before (.possessionFrom buyer owner) .yes,
    observed 96 .before .lossFromOwner .no,observed 96 .before .ownerWasOnlyIndirectPossessor .no]
  { stolen with
    path := .existingPossession
    agreement := physicalTransfer 96
    receipt.movable.facts := atReceipt ++ later }

theorem loss_in_the_same_possession_chain_requires_reconciliation_or_an_exception :
    (accessoryNoLossBlockRule setup preservedLossRecord.receipt).guard.established false = true ∧
    isDisputed (accessoryAcquisitionRules sale preservedLossRecord)
      "conveyance-accessory-932-existing-good-faith" = true ∧
    has (accessoryAcquisitionRules sale
      {preservedLossRecord with receipt.exceptionsToLoss.auction := .public})
      "conveyance-accessory-932-existing-good-faith" 96 = true := by
  decide +kernel

def possessorySecurity : AccessoryAcquisition :=
  let current := secured .no
  let assignment := physicalTransfer 65
  let delivered : Act := ⟨hoist.key,lienHolder,buyer,atMark 72,.yes⟩
  let atAssignment := [observed 65 .before (.ownership owner) .yes,
    observed 65 .before (.indirectPossession owner) .no,
    observed 65 .before (.directPossession lienHolder) .yes,
    observed 65 .before (.rightBurden lien lienHolder) .yes]
  {current with
    path := .assignment ⟨assignment,lienHolder,some delivered⟩
    possession := delivered
    receipt.movable.facts := atAssignment ++ current.receipt.movable.facts}

theorem the_lien_of_the_third_possessor_survives_in_either_land_route :
    has (accessoryRightRules sale possessorySecurity lien lienHolder .yes)
      "conveyance-accessory-931-assignment-owner-third-possessor-retains" 72 = true ∧
    has (accessoryUsufructPriorityRules (usufructFor possessorySecurity) lien lienHolder .yes)
      "usufruct-land-accessory-priority-third-possession-931-assignment-owner-third-possessor-retains" 72 = true ∧
    has (accessoryUsufructPriorityRules (usufructFor possessorySecurity) lien lienHolder .yes)
      "usufruct-land-accessory-priority-precedence-931-assignment-owner-after-possession-extinct" 72 = false := by
  decide +kernel

#print axioms independent_case_binds_the_actual_accessory_possession_and_its_legal_context
#print axioms independent_case_separates_title_and_lien_knowledge_and_relatively_limits_the_usufruct
#print axioms the_ground_register_act_and_later_physical_receipt_have_distinct_recorded_identity
#print axioms loss_in_the_same_possession_chain_requires_reconciliation_or_an_exception
#print axioms the_lien_of_the_third_possessor_survives_in_either_land_route

end GermanLegalLean.Verification.IndependentLandAccessoryThirdRights
