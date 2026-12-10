import GermanLegalLean.Statutes.HGB.OrderInstrumentEffects
import GermanLegalLean.Statutes.HGB.CommercialOrderInstrumentCases

namespace GermanLegalLean.HGB.OrderInstrumentEffects
namespace Examples

def review : Review := ⟨CommercialOrderInstrument.Examples.shippingDocument,.yes,"Lena",.yes,.yes,.yes,.yes⟩
def notEndorsed := { review with effectiveEndorsement := .no }
def notReceipted := { review with receipted := .no }
def retention := { review with surrendered := .no }
def noLegitimation := { review with legitimatedHolder := .no }

theorem rights_pass_only_under_an_effective_endorsement :
    review.rightsPass.established ∧ notEndorsed.rightsPass.established false ∧
    !( ({ review with effectiveEndorsement := .unknown }.rightsPass).established ||
       ({ review with effectiveEndorsement := .unknown }.rightsPass).established false) := by decide

theorem only_statutory_objections_apply_to_the_legitimated_holder :
    (review.objectionAllowedAgainstLegitimatedHolder .documentDeclarationInvalid).established ∧
    (review.objectionAllowedAgainstLegitimatedHolder .documentContents).established ∧
    (review.objectionAllowedAgainstLegitimatedHolder .againstHolderDirectly).established ∧
    (review.objectionAllowedAgainstLegitimatedHolder .personalAgainstPriorHolder).established false ∧
    (noLegitimation.objectionAllowedAgainstLegitimatedHolder .documentContents).established false := by decide

theorem performance_requires_delivery_of_the_receipted_document :
    review.performanceDemandable.established ∧ notReceipted.performanceDemandable.established false ∧
    retention.performanceDemandable.established false := by decide

private def row (id text : String) (r : Review) (objection : Objection := .documentContents) : BGB.PackageCase :=
  let check := r.instrument.assessment
  ⟨"hgb-order-instrument-effects-" ++ id,text,[
    check.finding rightsSource [rightsSource] "Alle Rechte aus dem Papier gehen auf den Indossatar über" r.rightsPass,
    check.finding "objection-restriction-in-scope" [objectionsSource]
      "Die Einwendungsschranke gegenüber dem legitimierten Besitzer findet Anwendung" r.objectionRestrictionApplies,
    check.finding objectionsSource [objectionsSource] "Die benannte Einwendung ist gegenüber dem legitimierten Besitzer zulässig"
      (r.objectionAllowedAgainstLegitimatedHolder objection),
    check.finding deliverySource [deliverySource] "Der Schuldner ist gegen Aushändigung zur Leistung verpflichtet"
      r.performanceDemandable],check.asOf.tick?,[],[]⟩

def cases : List BGB.PackageCase := [
  row "ordinary" "Wirksames Indossament, Einwendung aus der Urkunde und Aushändigung gegen Leistung." review,
  row "no-endorsement" "Die Urkunde wurde nicht wirksam indossiert." notEndorsed,
  row "endorsement-open" "Die Wirksamkeit des Indossaments ist ungeklärt." { review with effectiveEndorsement := .unknown },
  row "invalid-declaration" "Die Einwendung betrifft die Gültigkeit der Erklärung des Schuldners." review .documentDeclarationInvalid,
  row "direct-objection" "Die Einwendung steht dem Schuldner gegen den Besitzer unmittelbar zu." review .againstHolderDirectly,
  row "prior-holder" "Die persönliche Einwendung richtet sich allein gegen den Vorbesitzer." review .personalAgainstPriorHolder,
  row "holder-open" "Der Besitzer hat seine formelle Legitimation noch nicht nachgewiesen." { review with legitimatedHolder := .unknown },
  row "holder-not-legitimated" "Der Besitzer ist nicht legitimiert. Die Schranke des § 364 Abs. 2 greift nicht."
    noLegitimation,
  row "delivery-missing" "Der Berechtigte behält die Urkunde zurück." retention,
  row "receipt-missing" "Der Berechtigte händigt die Urkunde ohne Quittierung aus." notReceipted,
  row "receipt-open" "Die Quittierung ist ungeklärt." { review with receipted := .unknown },
  row "no-performance-yet" "Die Leistung ist nach dem Papier noch nicht fällig." { review with dueAndPresentDemand := .no }
]
end Examples

def package : BGB.Package :=
  ⟨"order-instrument-effects","Wirkungen des Indossaments nach § 364 HGB",Examples.cases⟩

end GermanLegalLean.HGB.OrderInstrumentEffects
