import GermanLegalLean.Statutes.BGB.InheritanceSaleDelivery
import GermanLegalLean.Verification.IndependentInheritanceSale

namespace GermanLegalLean.Verification.IndependentInheritanceSaleDelivery

open GermanLegalLean GermanLegalLean.BGB
open InheritanceSaleDelivery
open GermanLegalLean.Verification.IndependentInheritanceSale (agreement assessed estate event)

set_option maxRecDepth 4096
set_option maxHeartbeats 1300000

def boat : AssetKey := ⟨agreement.key,"Nachlassboot U","das ganze Boot im verkauften Nachlass"⟩
def insurance : AssetKey := ⟨agreement.key,"Versicherungsforderung VF","bereits entstanden und genau dieses Boot betreffend"⟩

def ordinaryDelivery : Delivery := ⟨boat,.tangible,.existingEstateItem .yes,300,.yes,.yes⟩
def lostBoat (time : Tick) (id : String) : Delivery :=
  let origin := DeliveryOrigin.substituteForLoss boat.asset .destruction (event id time)
    (event "Rechtswirksamer Erwerb der konkreten Versicherungsforderung" 250) .yes
  ⟨insurance,.claim,origin,300,.yes,.yes⟩

def outside : Delivery := {ordinaryDelivery with includedInTheContractAfterAnyRelevant2373Construction := .no}

def foreign : Delivery := {ordinaryDelivery with parcel := {boat with sale := {boat.sale with deed := "Fremde Urkunde"}}}

theorem the_existing_property_and_proven_replacement_follow_their_precise_sale_scope :
    (ordinaryDelivery.constructedScope assessed).established = true ∧
    ((lostBoat 221 "Zerstörung des Nachlassboots").constructedScope assessed).established = true ∧
    (outside.constructedScope assessed).established false = true ∧
    (foreign.constructedScope assessed).established false = true := by decide +kernel

def obtainedUnderInheritedRight : Delivery :=
  let origin := DeliveryOrigin.exerciseOfAnEstateRight "Nachlassforderung aus zuvor eingetretenem Verlust"
    (event "Tatsächlich bewirkte Erfüllung des zuvor geerbten Anspruchs" 250) .yes
  {ordinaryDelivery with origin := origin,parcel := {insurance with asset := "Zufluss aus der vorher geerbten Forderung"}}

theorem loss_and_purchase_identifiers_are_separate_and_early_loss_requires_its_own_route :
    agreement.agreedAt.atTime = 300 ∧
    ((lostBoat 221 agreement.agreedAt.name).constructedScope assessed).gaps.any (·.evidence == .disputed) = true ∧
    ((lostBoat 90 "Vor dem bekannten Erbfall erlittene Zerstörung").constructedScope assessed).established false = true ∧
    (obtainedUnderInheritedRight.constructedScope assessed).established = true :=
  by decide +kernel

def depletion (when : Tick) (kind : DepletionKind) : Depletion :=
  ⟨boat,event "Genau zugeordnete Veränderung des Boots" when,kind,.yes,.yes,.yes⟩

def charge : Depletion := depletion 225 .gratuitouslyEncumbered

def valuationDiff (units : Nat) (currency : String := "EUR") : Valuation :=
  ⟨charge.key,300,.yes,⟨200000,"EUR"⟩,some ⟨units,currency⟩,.yes⟩

def damageWith (learned : Evidence := .no) (amount : Nat := 130000) : Replacement :=
  ⟨charge,⟨charge.key,agreement.buyer,300,learned⟩,some (valuationDiff amount)⟩

def knowsOnlyLater : Replacement := {damageWith with awareness.atPurchase := 470}
def wrongCurrency : Replacement := {damageWith with valuation := some (valuationDiff 130000 "USD")}

theorem monetary_value_knowledge_and_their_binding_have_independent_controls :
    ((damageWith .no).amount assessed).map (·.units) = some 70000 ∧
    ((damageWith .yes).obligation assessed).established false = true ∧
    (knowsOnlyLater.obligation assessed).established = false ∧
    (knowsOnlyLater.obligation assessed).established false = false ∧
    (wrongCurrency.amount assessed).isNone = true := by decide +kernel

def lossAfterSale : Depletion := depletion 480 .otherwiseDeteriorated

def lossBeforeDeath : Depletion := depletion 91 .otherwiseDestroyed

def lossReport (d : Depletion) : Option (Branch String) :=
  let replacement : Replacement := ⟨d,⟨d.key,agreement.buyer,300,.no⟩,none⟩
  (replacement.findings assessed).find? (·.id == "2375-no-replacement-under-this-rule-for-the-specified-residual-loss")

theorem residual_loss_rule_only_applies_to_a_legally_relevant_loss_before_purchase :
    (lossAfterSale.other assessed).established = false ∧
    (lossAfterSale.other assessed).established false = false ∧
    (lossBeforeDeath.other assessed).established false = true ∧
    ((lossAfterSale.happened.atTime) = 480) ∧
    (lossReport lossAfterSale).bind (·.eventAt) = none ∧
    (lossReport (depletion 220 .otherwiseDestroyed)).bind (·.eventAt) = some 300 := by decide +kernel

theorem known_zero_diminution_cannot_support_an_affirmative_compensation :
    ((damageWith .no 200000).ground assessed).established = true ∧
    ((damageWith .no 200000).obligation assessed).established false = true ∧
    ((damageWith .no 200000).amount assessed).isNone = true := by decide +kernel

#print axioms the_existing_property_and_proven_replacement_follow_their_precise_sale_scope
#print axioms loss_and_purchase_identifiers_are_separate_and_early_loss_requires_its_own_route
#print axioms monetary_value_knowledge_and_their_binding_have_independent_controls
#print axioms residual_loss_rule_only_applies_to_a_legally_relevant_loss_before_purchase
#print axioms known_zero_diminution_cannot_support_an_affirmative_compensation

end GermanLegalLean.Verification.IndependentInheritanceSaleDelivery
