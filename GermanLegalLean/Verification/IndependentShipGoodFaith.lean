import GermanLegalLean.Statutes.BGB.ShipGoodFaithAcquisition

namespace GermanLegalLean.BGB.IndependentShipGoodFaith

open AvoidanceGrounds (Moment Observation)
open MovablesTitle

def date (second : Fin 86400) : Moment := ⟨⟨2028,5,11,by decide⟩,second⟩
def h := date 300
def a := date 200
def evaluated := date 500
def vessel : Object := ⟨⟨"Seeschiff Vela",.movable⟩,none⟩
def portion : Object := ⟨vessel.thing,some "Anteil 3/8"⟩
def buyer := "Moira"
def seller := "Reederei Weide"
def shipRegistration : ShipFacts := ⟨.yes,.yes,.yes⟩
def record (o : Object) (time : Moment) (position : Position) (q : MovablesTitle.Question) (value : Evidence) : Fact :=
  ⟨o.key,time,position,q,value⟩

def conveyance (o : Object) (knowledge gross loss indirect possessorLoss : Evidence) : Basic :=
  let facts := [
    record o a .before (.ownership seller) .no,
    record o h .before (.ownership seller) .no,
    record o a .atTime (.titleDefectKnown buyer seller) .no,
    record o a .atTime (.titleDefectGrossNegligence buyer seller) .no,
    record o h .atTime (.titleDefectKnown buyer seller) knowledge,
    record o h .atTime (.titleDefectGrossNegligence buyer seller) gross,
    record o h .before .lossFromOwner loss,
    record o h .before .ownerWasOnlyIndirectPossessor indirect,
    record o h .before .lossFromImmediatePossessor possessorLoss]
  ⟨⟨"Fall Schiffsübereignung",o,seller,buyer,evaluated,.yes,facts⟩,
    ⟨o.key,seller,buyer,.occurred a,.yes⟩,.yes,⟨.ordinary,.none⟩⟩

def handover (o : Object) (kind : ShipDeliveryKind) : ShipDelivery :=
  ⟨⟨o.key,seller,buyer,.occurred h,.yes⟩,kind,.yes⟩

def full := conveyance vessel .no .no .no .no .unknown
def fullDelivery := handover vessel .wholeShip
def split := conveyance portion .no .no .no .no .unknown
def splitDelivery := handover portion .coPossessionForShare
def outcome (b : Basic) (delivery : ShipDelivery) : Branch Acquisition :=
  byShipGoodFaith b shipRegistration delivery
def openQuestion (g : Guard) : Bool := !g.established && !g.established false

theorem the_same_seller_and_qualifying_delivery_after_agreement_are_necessary :
    (outcome full fullDelivery).supported = true ∧ (outcome full fullDelivery).eventAt = h.tick? ∧
      (byShip full shipRegistration).guard.established false = true ∧
      (outcome full {fullDelivery with act.first := "Andere Reederei"}).guard.established false = true ∧
      (outcome full {fullDelivery with act.event := .absent}).guard.established false = true ∧
      (outcome full {fullDelivery with act.event := .occurred (date 150)}).guard.established false = true ∧
      (outcome full {fullDelivery with fulfillsIdentifiedDisposition := .no}).guard.established false = true ∧
      (outcome {full with agreementContinues := .no} fullDelivery).guard.established false = true ∧
      (byShipGoodFaith full {shipRegistration with notRegistered := .no} fullDelivery).guard.established false = true := by decide

theorem joint_possession_is_for_this_share_and_value_is_measured_upon_its_delivery :
    (outcome split splitDelivery).supported = true ∧ (outcome split splitDelivery).eventAt = h.tick? ∧
      (outcome split {splitDelivery with kind := .wholeShip}).guard.established false = true ∧
      (outcome split {splitDelivery with act.object := vessel.key}).guard.established false = true ∧
      (outcome full {fullDelivery with kind := .coPossessionForShare}).guard.established false = true ∧
      (outcome (conveyance vessel .yes .no .no .no .unknown) fullDelivery).guard.established false = true ∧
      (outcome (conveyance vessel .no .yes .no .no .unknown) fullDelivery).guard.established false = true ∧
      openQuestion (outcome (conveyance vessel .no .unknown .no .no .unknown) fullDelivery).guard = true := by decide

def stolen := conveyance vessel .no .no .yes .no .no
def stolenFromCustodian := conveyance vessel .no .no .no .yes .yes

theorem loss_from_the_owner_or_the_immediate_custodian_bars_title_except_for_qualified_auction :
    (outcome stolen fullDelivery).guard.established false = true ∧
      (outcome stolenFromCustodian fullDelivery).guard.established false = true ∧
      (outcome {stolen with exceptions935.auction := .public} fullDelivery).supported = true ∧
      (outcome {stolen with exceptions935.auction := .statutory979} fullDelivery).supported = true := by decide

theorem contradictory_ship_and_instrument_facts_do_not_create_an_exception_for_loss :
    (outcome {stolen with exceptions935.instrument := .money} fullDelivery).guard.established false = true ∧
      (outcome {stolen with exceptions935.instrument := .bearerPaper} fullDelivery).guard.established false = true ∧
      openQuestion (outcome {full with exceptions935.instrument := .money} fullDelivery).guard = true ∧
      openQuestion (outcome {stolen with exceptions935 := ⟨.bearerPaper,.public⟩} fullDelivery).guard = true := by decide

def lienId := "Altes Pfand R8"
def lienholder := "Werft Ahl"
def laterEvent := date 420
def right : ThirdPartyRight := ⟨lienId,lienholder,vessel.key,.yes,
  some {fullDelivery.act with event := .occurred laterEvent}⟩
def burdened (rightKnownAtHandover : Evidence) : Basic := {full with context.facts :=
  full.context.facts ++ [
    record vessel h .before (.rightBurden lienId lienholder) .yes,
    record vessel h .atTime (.rightKnown buyer lienId) rightKnownAtHandover,
    record vessel h .atTime (.rightGrossNegligence buyer lienId) .no,
    record vessel laterEvent .atTime (.rightKnown buyer lienId) .yes,
    record vessel laterEvent .atTime (.titleDefectKnown buyer seller) .yes]}

def extinguished (b : Basic) : Bool :=
  (thirdPartyEffects b.context right (outcome b fullDelivery)).any fun e =>
    e.supported && e.outcome.status == .extinct && e.eventAt == h.tick?

def encumbranceRemains (b : Basic) : Bool :=
  (thirdPartyEffects b.context right (outcome b fullDelivery)).any fun e =>
    e.supported && e.outcome.status == .protectedByKnowledge && e.eventAt == h.tick?

theorem encumbrance_is_independent_and_uses_only_the_title_completing_delivery :
    extinguished (burdened .no) = true ∧ encumbranceRemains (burdened .no) = false ∧
      (outcome (burdened .yes) fullDelivery).supported = true ∧
      extinguished (burdened .yes) = false ∧ encumbranceRemains (burdened .yes) = true ∧
      extinguished (burdened .unknown) = false ∧ encumbranceRemains (burdened .unknown) = false := by decide

#print axioms the_same_seller_and_qualifying_delivery_after_agreement_are_necessary
#print axioms joint_possession_is_for_this_share_and_value_is_measured_upon_its_delivery
#print axioms loss_from_the_owner_or_the_immediate_custodian_bars_title_except_for_qualified_auction
#print axioms contradictory_ship_and_instrument_facts_do_not_create_an_exception_for_loss
#print axioms encumbrance_is_independent_and_uses_only_the_title_completing_delivery

end GermanLegalLean.BGB.IndependentShipGoodFaith
