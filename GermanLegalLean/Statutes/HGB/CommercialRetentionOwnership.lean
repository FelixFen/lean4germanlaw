import GermanLegalLean.Statutes.HGB.CommercialRetention

namespace GermanLegalLean.HGB.CommercialRetentionOwnership

open BGB.AvoidanceGrounds (Observation)

abbrev deemedOwnerSource := "hgb.372.1.1.debtor-deemed-continuing-owner-for-satisfaction"
abbrev bindingJudgmentSource := "hgb.372.2.1.final-satisfaction-judgment-binds-later-acquirer"

structure Acquisition where
  thirdParty : String
  fromParty : String
  item : String
  acquired : Observation
  acquiredOwnership : Evidence
  deriving Repr

structure Judgment where
  identity : String
  claimant : String
  defendant : String
  claim : String
  item : String
  lisPendens : Observation
  rendered : Observation
  becameFinal : Observation
  concernsPermissionToSatisfy : Evidence
  deriving Repr

structure Review where
  retention : CommercialRetention.Review
  debtorWasOwnerAtPossession : Evidence
  creditorKnowsDebtorNoLongerOwnerAtSatisfaction : Evidence
  deriving Repr

def Review.debtorDeemedOwnerForSatisfaction (r : Review) : Guard := .all [
  r.retention.scope deemedOwnerSource,
  r.retention.mayExercise,
  .fact "Der Schuldner war beim Besitzerwerb des Gläubigers Eigentümer des bezeichneten Gegenstands"
    r.debtorWasOwnerAtPossession [deemedOwnerSource],
  .deny (.fact "Der Gläubiger weiß bei der Befriedigung, dass der Schuldner nicht mehr Eigentümer ist"
    r.creditorKnowsDebtorNoLongerOwnerAtSatisfaction [deemedOwnerSource])]

private def ordered (earlier later : Observation) (strict : Bool) (label : String) : Guard :=
  match earlier, later with
  | .occurred first, .occurred second =>
    .check label (first.noLaterThan second && (!strict || !second.noLaterThan first))
  | .absent, _ | _, .absent => .bottom
  | .disputed, _ | _, .disputed => .fact label .disputed [bindingJudgmentSource]
  | _, _ => .fact label .unknown [bindingJudgmentSource]

def Acquisition.afterCreditorsPossession (a : Acquisition) (r : CommercialRetention.Review) : Guard := .all [
  .check "Der Dritte erwirbt genau diesen Gegenstand vom Schuldner"
    (a.item == r.item && a.fromParty == r.debtor.id &&
      !a.thirdParty.isEmpty && a.thirdParty != r.debtor.id && a.thirdParty != r.creditor.id),
  a.acquired.seen r.receivableDeal.assessment.asOf "Erwerb des Dritten" [bindingJudgmentSource],
  .fact "Der Dritte hat das Eigentum an diesem Gegenstand erworben" a.acquiredOwnership [bindingJudgmentSource],
  ordered r.possessionObtained a.acquired true "Eigentumserwerb des Dritten erfolgte nach dem Besitzerwerb des Gläubigers"]

def Judgment.finalFor (j : Judgment) (r : CommercialRetention.Review) : Guard :=
  let asOf := r.receivableDeal.assessment.asOf
  .all [
    .check "Urteil, Gläubiger, Schuldner, Forderung und Gegenstand stimmen mit dem geprüften Fall überein"
      (!j.identity.isEmpty && j.claimant == r.creditor.id && j.defendant == r.debtor.id &&
        j.claim == r.claim && j.item == r.item),
    .fact "Das Urteil erging im Rechtsstreit über die Gestattung der Befriedigung"
      j.concernsPermissionToSatisfy [bindingJudgmentSource],
    j.lisPendens.seen asOf "Eintritt der Rechtshängigkeit" [bindingJudgmentSource],
    j.rendered.seen asOf "Ergehen des Urteils" [bindingJudgmentSource],
    j.becameFinal.seen asOf "Eintritt der Rechtskraft" [bindingJudgmentSource],
    ordered j.lisPendens j.rendered false "Das Urteil erging nach Eintritt der Rechtshängigkeit",
    ordered j.rendered j.becameFinal false "Das Urteil wurde erst nach seiner Entscheidung rechtskräftig"]

def bindingJudgment (r : CommercialRetention.Review) (a : Acquisition) (j : Judgment)
    (creditorKnewAtLisPendens : Evidence) : Guard := .all [
  r.scope bindingJudgmentSource,
  r.possessionObtained.seen r.receivableDeal.assessment.asOf
    "Besitzerwerb des Gläubigers an diesem Gegenstand" [bindingJudgmentSource],
  a.afterCreditorsPossession r,
  j.finalFor r,
  .deny (.fact "Der Gläubiger wusste beim Eintritt der Rechtshängigkeit, dass der Schuldner kein Eigentümer mehr war"
    creditorKnewAtLisPendens [bindingJudgmentSource])]

end GermanLegalLean.HGB.CommercialRetentionOwnership
