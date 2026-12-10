import GermanLegalLean.Statutes.BGB.MovablesTitle

namespace GermanLegalLean.BGB.ShipGoodFaithAcquisition

open AvoidanceGrounds (Moment Observation)
open MovablesTitle

private def stamp (second : Fin 86400) : Moment := ⟨⟨2026, 9, 28, by decide⟩, second⟩
private def agreementAt := stamp 100
private def handedAt := stamp 200
private def evaluatedAt := stamp 300
private def ship : Object := ⟨⟨"Seeschiff Norderoog", .movable⟩, none⟩
private def share : Object := {ship with share := some "ein Viertel"}
private def seller := "Reederei Ringel"
private def buyer := "Kapitänin Jansen"
private def shipFacts : ShipFacts := ⟨.yes,.yes,.yes⟩

private def fact (object : Object) (time : Moment) (position : Position) (question : MovablesTitle.Question)
    (value : Evidence) : Fact :=
  ⟨object.key,time,position,question,value⟩

private def disposition (id : String) (object : Object) (ownerAtAgreement knowsAtHandover gross loss : Evidence)
    (moreFacts : List Fact := []) : Basic :=
  let owner := MovablesTitle.Question.ownership seller
  let knows := MovablesTitle.Question.titleDefectKnown buyer seller
  let negligence := MovablesTitle.Question.titleDefectGrossNegligence buyer seller
  let records := [fact object agreementAt .before owner ownerAtAgreement,
    fact object handedAt .before owner .no,
    fact object agreementAt .atTime knows .no,fact object agreementAt .atTime negligence .no,
    fact object handedAt .atTime knows knowsAtHandover,fact object handedAt .atTime negligence gross,
    fact object handedAt .before .lossFromOwner loss,
    fact object handedAt .before .ownerWasOnlyIndirectPossessor .no] ++ moreFacts
  ⟨⟨"ship-good-faith-" ++ id,object,seller,buyer,evaluatedAt,.yes,records⟩,
    ⟨object.key,seller,buyer,.occurred agreementAt,.yes⟩,.yes,⟨.ordinary,.none⟩⟩

private def handover (object : Object) (kind : ShipDeliveryKind) : ShipDelivery :=
  ⟨⟨object.key,seller,buyer,.occurred handedAt,.yes⟩,kind,.yes⟩

private def whole := handover ship .wholeShip
private def joint := handover share .coPossessionForShare
private def valid := disposition "full-ship-delivery" ship .no .no .no .no
private def validShare := disposition "share-with-co-possession" share .no .no .no .no

set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

theorem title_arises_at_delivery_only_if_this_ship_was_delivered_by_the_seller :
    let candidate := byShipGoodFaith valid shipFacts whole
    candidate.supported = true ∧ candidate.eventAt = handedAt.tick? ∧
    (byShip valid shipFacts).guard.established false = true ∧
    (byShipGoodFaith valid shipFacts {whole with act := {whole.act with event := .absent}}).guard.established false = true ∧
    (byShipGoodFaith valid shipFacts {whole with act := {whole.act with first := "Unbeteiligter Mäurer"}}).guard.established false = true ∧
    (byShipGoodFaith {valid with context := {valid.context with asOf := stamp 150}} shipFacts whole).guard.established false = true ∧
    (byShipGoodFaith valid {shipFacts with notRegistered := .no} whole).guard.established false = true := by decide

private def ownerAtAgreement := disposition "owner-at-agreement" ship .yes .no .no .no

theorem only_co_possession_matches_the_purported_transfer_of_this_share :
    (byShipGoodFaith validShare shipFacts joint).supported = true ∧
    (byShipGoodFaith validShare shipFacts {joint with kind := .wholeShip}).guard.established false = true ∧
    (byShipGoodFaith validShare shipFacts {joint with act := {joint.act with object := ship.key}}).guard.established false = true ∧
    (byShipGoodFaith ownerAtAgreement shipFacts whole).guard.established false = true := by decide

private def known := disposition "buyer-knows-at-handover" ship .no .yes .no .no
private def unclear := disposition "gross-negligence-open" ship .no .no .unknown .no
private def lost := disposition "stolen-ship" ship .no .no .no .yes

theorem knowledge_and_gross_negligence_at_delivery_and_loss_are_independent_barriers :
    let gross := disposition "gross-negligence-at-handover" ship .no .no .yes .no
    let undecided := byShipGoodFaith unclear shipFacts whole
    (byShipGoodFaith known shipFacts whole).guard.established false = true ∧
    (byShipGoodFaith gross shipFacts whole).guard.established false = true ∧
    undecided.supported = false ∧ undecided.guard.established false = false ∧
    (byShipGoodFaith lost shipFacts whole).guard.established false = true := by decide

theorem cash_or_bearer_paper_cannot_bypass_the_loss_bar_for_this_ship :
    let money := {lost with exceptions935.instrument := .money}
    let paper := {lost with exceptions935.instrument := .bearerPaper}
    let auctioned := {lost with exceptions935.auction := .public}
    let contradictory := byShipGoodFaith {valid with exceptions935.instrument := .money} shipFacts whole
    (byShipGoodFaith money shipFacts whole).guard.established false = true ∧
    (byShipGoodFaith paper shipFacts whole).guard.established false = true ∧
    (byShipGoodFaith auctioned shipFacts whole).supported = true ∧
    contradictory.supported = false ∧ contradictory.guard.established false = false := by decide

private def third := "Werft Witte"
private def rightId := "Pfandrecht P10"
private def burden : ThirdPartyRight := ⟨rightId,third,ship.key,.yes,
  some {whole.act with event := .occurred (stamp 240)}⟩
private def withRight := disposition "extinction-uses-title-completing-possession" ship .no .no .no .no [
  fact ship handedAt .before (.rightBurden rightId third) .yes,
  fact ship handedAt .atTime (.rightKnown buyer rightId) .no,
  fact ship handedAt .atTime (.rightGrossNegligence buyer rightId) .no,
  fact ship (stamp 240) .atTime (.rightKnown buyer rightId) .yes]

theorem third_party_right_is_tested_at_the_delivery_that_completed_title :
    let title := byShipGoodFaith withRight shipFacts whole
    (thirdPartyEffects withRight.context burden title).any (fun branch =>
      branch.supported && branch.outcome.status == .extinct && branch.eventAt == handedAt.tick?) = true ∧
    (thirdPartyEffects withRight.context burden title).any (fun branch =>
      branch.supported && branch.outcome.status == .protectedByKnowledge) = false := by decide

private def evaluate (description : String) (b : Basic) (delivery : ShipDelivery)
    (rights : List ThirdPartyRight := []) : PackageCase :=
  demoCase description b (.shipWithPossession shipFacts delivery) rights

def package : Package :=
  ⟨"ship-good-faith","Gutgläubiger Erwerb eines nicht eingetragenen Seeschiffs oder eines Anteils (§ 932a BGB)",[
    evaluate "Bei der dinglichen Einigung fehlt das Eigentum der Veräußerin. Die spätere Übergabe des bezeichneten Schiffs trägt den gutgläubigen Erwerb."
      valid whole,
    evaluate "Der Veräußerer überlässt das bezeichnete Schiff bisher nicht. Allein die Einigung trägt diesen Erwerbsweg nicht."
      {valid with context := {valid.context with id := "ship-good-faith-no-delivery"}} {whole with act := {whole.act with event := .absent}},
    evaluate "Die Erwerberin erfährt erst bei der Übergabe, dass die Veräußerin nicht Eigentümerin ist." known whole,
    evaluate "Der Befund zur groben Fahrlässigkeit bei Übergabe steht aus." unclear whole,
    evaluate "Das Schiff wurde dem Eigentümer gestohlen. Die Fallakte belegt keine einschlägige Ausnahme." lost whole,
    evaluate "Die Akte bezeichnet das gestohlene Schiff widersprüchlich auch als Inhaberpapier. Das trägt keine Ausnahme für diesen Erwerbsweg."
      {lost with context.id := "ship-good-faith-instrument-conflict",exceptions935.instrument := .bearerPaper} whole,
    evaluate "Eine rechtlich qualifizierte öffentliche Versteigerung eröffnet den geprüften Erwerb trotz belegten Abhandenkommens."
      {lost with context.id := "ship-good-faith-public-auction",exceptions935.auction := .public} whole,
    evaluate "Für den bezeichneten Viertelanteil wird der Erwerberin Mitbesitz am Schiff eingeräumt." validShare joint,
    evaluate "Vorgang und Anteil beziehen sich auf dieselben Personen. Eine Übergabe ohne den für diesen Anteil erforderlichen Mitbesitz genügt nicht."
      {validShare with context := {validShare.context with id := "ship-good-faith-wrong-possession-kind"}} {joint with kind := .wholeShip},
    evaluate "Für das Pfandrecht sind Besitz und Kenntnis beim Rechtsübergang maßgeblich. Eine spätere Kenntnis zum anderen Besitzakt ändert diesen Befund nicht."
      withRight whole [burden]
  ]⟩

end GermanLegalLean.BGB.ShipGoodFaithAcquisition
