import GermanLegalLean.Statutes.BGB.DigitalProductLeases

namespace GermanLegalLean.BGB.DigitalGiftsAndLeaseCorrespondence

open DigitalProductScope (LinkKind)
open DigitalProductLeases (Review consumerTransition inForce)
open ResidentialTerminationForm (fact gap)

abbrev giftProductSource := "bgb.516a.1.1.1.digital-products-given-with-data"
abbrev giftCarrierSource := "bgb.516a.1.1.2.exclusive-physical-carriers-given-with-data"
abbrev giftDefectsSource := "bgb.516a.1.1.donor-liability-for-defects-excluded"
abbrev giftReplacementSource := "bgb.516a.1.2.digital-product-title-replaces-excluded-liability"
abbrev giftPartSource := "bgb.516a.2.1.only-digital-parts-of-linked-gifts"
abbrev rentalSource := "bgb.548a.1.corresponding-property-rental-rules-for-digital-products"

inductive GiftObject where
  | digitalProduct
  | exclusiveCarrier (physicalObject : String)
  | linkedThing (physicalObject : String) (kind : LinkKind) (sameGiftCoversProduct : Evidence)
  | other | unknown | disputed
  deriving Repr

inductive GiftPart where
  | wholeGift
  | digitalPart (product : String)
  | otherPart (object : String)
  deriving Repr

structure Gift where
  context : DigitalProductScope.Context
  deliveredObject : GiftObject
  giftUnderThisContract : Evidence := .unknown
  legalApplicabilityOfSection516a : Evidence := .unknown
  deriving Repr

def Gift.checked (g : Gift) (source : String) : Guard :=
  let c := g.context.contract
  let facts : ConsumerContractScope.Facts := {contract := c,asOf := g.context.asOf}
  .all [facts.base,facts.roles,facts.closed,
    fact source "Der konkret bezeichnete Schenkungsvertrag ist im Übrigen wirksam" c.otherwiseEffective,
    fact source "Unternehmer schenkt dem Verbraucher den bezeichneten Gegenstand aus genau diesem Vertrag" g.giftUnderThisContract,
    fact source "§ 516a ist nach dem einschlägigen zeitlichen Anwendungsrecht maßgeblich" g.legalApplicabilityOfSection516a,
    consumerTransition g.context source,
    .check "Digitales Produkt oder Bestandteil der Schenkung ist bezeichnet" !g.context.product.id.isEmpty,
    g.context.personalDataBasis]

def Gift.digital (g : Gift) : Guard := .all [g.checked giftProductSource,g.context.product.kind.digital,
  match g.deliveredObject with
  | .digitalProduct => .top
  | .unknown => gap giftProductSource "Gegenstand der Schenkung und gegebenenfalls Sachbezug sind bestimmt"
  | .disputed => fact giftProductSource "Gegenstand der Schenkung ist streitig" .disputed
  | _ => .bottom]

def Gift.carrier (g : Gift) : Guard := .all [g.checked giftCarrierSource,g.context.carrier,
  match g.deliveredObject with
  | .exclusiveCarrier device => .check "Exklusiver körperlicher Datenträger ist konkret zugeordnet"
    (!device.isEmpty && device != g.context.product.id)
  | .unknown => gap giftCarrierSource "Körperlicher Träger des konkret geschenkten Inhalts ist bestimmt"
  | .disputed => fact giftCarrierSource "Körperlicher Datenträger des Geschenks ist streitig" .disputed
  | _ => .bottom]

def Gift.linkedPart (g : Gift) (part : GiftPart) : Guard := .all [g.checked giftPartSource,g.context.product.kind.digital,
  match g.deliveredObject,part with
  | .linkedThing thing link related,.digitalPart product => .all [
      .check "Der betroffene digitale Bestandteil und die mit ihm zusammenhängende geschenkte Sache sind bestimmt"
        (product == g.context.product.id && !thing.isEmpty && thing != product),
      fact giftPartSource (match link with
        | .contained => "Die geschenkte Sache enthält den vertraglich erfassten Digitalbestandteil"
        | .connected => "Die geschenkte Sache ist mit dem vertraglich erfassten Digitalbestandteil verbunden") related]
  | .unknown,.digitalPart _ => gap giftPartSource "Beziehung der geschenkten Sache zum Digitalbestandteil"
  | .disputed,.digitalPart _ => fact giftPartSource "Zusammensetzung des Geschenks ist streitig" .disputed
  | _,_ => .bottom]

def Gift.defectsExcluded (g : Gift) (part : GiftPart) : Guard := .any [g.linkedPart part,
  .all [.any [g.digital,g.carrier],match part with
    | .wholeGift => .top
    | .digitalPart id => .check "Geprüfter Teil ist genau das bezeichnete digitale Produkt" (id == g.context.product.id)
    | .otherPart _ => .bottom]]

def Gift.digitalRulesInstead (g : Gift) (part : GiftPart) : Guard := g.defectsExcluded part

/-- § 548a has its own scope. The consumer and trader requirements of § 578b are evaluated separately. -/
def rentalCorresponds (r : Review) (legalVersionApplies : Evidence) : Guard :=
  let c := r.context.contract
  let facts : ConsumerContractScope.Facts := {contract := c,asOf := r.context.asOf}
  .all [facts.base,facts.closed,
    fact rentalSource "Das bezeichnete Mietverhältnis ist im Übrigen wirksam" c.otherwiseEffective,
    fact rentalSource "Mietverhältnis und zeitlicher Anwendungsbereich des § 548a sind geprüft" legalVersionApplies,
    .check "Bewertung nach Inkrafttreten des § 548a am 1. Januar 2022" (inForce ≤ r.context.asOf),
    .any [r.temporal rentalSource,
      .all [.check "Für diesen Altvertrag kommt eine gesondert belegte Geltung außerhalb von Art. 229 § 57 EGBGB in Betracht"
          (c.atTime < inForce),.deny facts.roles]],
    fact rentalSource "Vermieter schuldet aus dem konkreten Mietvertrag gerade das bezeichnete Digitalprodukt"
      r.context.product.objectOfPromisedSupplyByTrader,
    fact rentalSource "Der Vertrag ist rechtlich als Miete eingeordnet" r.qualifiesAsLease,
    .check "Der konkret vermietete digitale Gegenstand ist bezeichnet" !r.context.product.id.isEmpty,
    r.context.product.kind.digital,
    match r.rental with
    | .directDigital => .top
    | .unknown => gap rentalSource "Das digitale Produkt ist als selbständiger Gegenstand dieses Mietvertrags eingeordnet"
    | .disputed => fact rentalSource "Selbständige Miete des Digitalprodukts ist streitig" .disputed
    | _ => .bottom]

def defectRulesRemainUnderCorrespondence (r : Review) (version : Evidence) : Guard := .all [
  rentalCorresponds r version,.deny (r.defectRulesExcluded .wholeLease)]

end GermanLegalLean.BGB.DigitalGiftsAndLeaseCorrespondence
