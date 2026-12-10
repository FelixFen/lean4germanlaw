import GermanLegalLean.Statutes.HGB.CommercialOrderInstrument

namespace GermanLegalLean.HGB.OrderInstrumentEffects

open CommercialOrderInstrument (Instrument)

abbrev rightsSource := "hgb.364.1.rights-pass-by-endorsement"
abbrev objectionsSource := "hgb.364.2.objections-against-legitimated-holder"
abbrev deliverySource := "hgb.364.3.surrender-of-receipted-instrument"

inductive Objection where
  | documentDeclarationInvalid | documentContents | againstHolderDirectly
  | personalAgainstPriorHolder | other | unresolved
  deriving Repr

structure Review where
  instrument : Instrument
  effectiveEndorsement : Evidence
  endorsee : String
  legitimatedHolder : Evidence
  dueAndPresentDemand : Evidence
  surrendered : Evidence
  receipted : Evidence
  deriving Repr

def Review.rightsPass (r : Review) : Guard := .all [
  r.instrument.transferable,
  .check "Der Indossatar ist identifiziert" (!r.endorsee.isEmpty),
  .fact "Für genau diese Urkunde liegt ein wirksames Übertragungsindossament vor" r.effectiveEndorsement [rightsSource]]

def Review.objectionRestrictionApplies (r : Review) : Guard := .all [
  r.instrument.transferable,
  .fact "Der Anspruchsteller ist legitimierter Besitzer der Urkunde" r.legitimatedHolder [objectionsSource]]

def Review.objectionAllowedAgainstLegitimatedHolder (r : Review) (objection : Objection) : Guard := .all [
  r.objectionRestrictionApplies,
  match objection with
  | .documentDeclarationInvalid | .documentContents | .againstHolderDirectly => .top
  | .personalAgainstPriorHolder | .other => .bottom
  | .unresolved => .fact "Die Einwendung gehört zu einer der drei gesetzlichen Gruppen" .unknown [objectionsSource]]

def Review.performanceDemandable (r : Review) : Guard := .all [
  r.instrument.transferable,
  .fact "Der Berechtigte verlangt die nach der Urkunde geschuldete Leistung" r.dueAndPresentDemand [deliverySource],
  .fact "Die Urkunde wird dem Schuldner gegen die Leistung ausgehändigt" r.surrendered [deliverySource],
  .fact "Die auszuhändigende Urkunde ist quittiert" r.receipted [deliverySource]]

end GermanLegalLean.HGB.OrderInstrumentEffects
