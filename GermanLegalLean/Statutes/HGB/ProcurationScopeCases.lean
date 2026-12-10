import GermanLegalLean.Statutes.HGB.ProcurationScope
import GermanLegalLean.Statutes.HGB.ProcurationGrantCases

namespace GermanLegalLean.HGB.ProcurationScope

namespace Examples

def owner := ProcurationGrant.Examples.owner
def commercial : Review :=
  ⟨ProcurationGrant.Examples.direct,owner,["Eva Brandt"],⟨date("2026-03-20"),0⟩,
    .extrajudicial,.yes,.yes,.regardlessOfOwner,none⟩

def forAct (act : Transaction) : Review := { commercial with transaction := act }
def judicial := forAct .judicial
def ordinaryPurchase := forAct .landPurchase
def foundational := forAct .foundational
def personal := forAct .personal
def unresolved := forAct .unresolved
def foreignBusiness : Review := { commercial with actingFor := "Andere Person" }
def beforeGrant : Review := { commercial with atTime := ⟨date("2026-03-02"),0⟩ }
def afterRevocation : Review := { commercial with grantStillInForce := .no }
def noTradeConnection : Review := { commercial with commercialConnection := .no }
def withBoth : Review :=
  { commercial with grant := ProcurationGrant.Examples.collective, signers := ["Eva Brandt","Franz Linden"] }
def loneCollectiveSigner : Review := { withBoth with signers := ["Eva Brandt"] }

def sale := forAct (.landDisposition .transfer "GB Leipzig 2" .yes)
def mortgage := forAct (.landDisposition .encumbrance "GB Leipzig 2" .yes)
def thirdPartyLand := forAct (.landDisposition .encumbrance "GB Leipzig 2" .no)
def unidentifiedPlot := forAct (.landDisposition .encumbrance "" .yes)
def thirdPartyAlternative : Review := { thirdPartyLand with interpretation := .principalPlotsOnly }
def thirdPartyDisputed : Review := { thirdPartyLand with interpretation := .unresolved }

def special : SpecialGrant :=
  ⟨owner,["Eva Brandt"],[.transfer],some ["GB Leipzig 2"],.occurred ⟨date("2026-03-11"),0⟩,.yes⟩

def authorisedSale : Review := { sale with specialGrant := some special }
def wrongAct : Review := { mortgage with specialGrant := some special }
def wrongPlot : Review := { authorisedSale with transaction := .landDisposition .transfer "GB Leipzig 3" .yes }
def otherPrincipal : Review :=
  { authorisedSale with specialGrant := some { special with principal := "Andere Person" } }
def authorityLater : Review :=
  { authorisedSale with specialGrant := some { special with effective := .occurred ⟨date("2026-03-30"),0⟩ } }
def possibleAuthority : Review :=
  { authorisedSale with specialGrant := some { special with attributableToPrincipal := .unknown } }
def generalLandGrant : Review :=
  { mortgage with specialGrant := some { special with coveredPlots := none, coveredActs := [.transfer,.encumbrance] } }
def generalThirdPartyLandGrant : Review := { generalLandGrant with transaction := thirdPartyLand.transaction }

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

theorem general_scope_covers_both_legal_contexts_while_procuration_is_effective :
    commercial.authorised.established ∧ judicial.authorised.established ∧ ordinaryPurchase.authorised.established ∧
    withBoth.authorised.established ∧ loneCollectiveSigner.authorised.established false ∧
    foundational.authorised.established false ∧ personal.authorised.established false ∧ foreignBusiness.authorised.established false ∧
    beforeGrant.authorised.established false ∧ afterRevocation.authorised.established false ∧ noTradeConnection.authorised.established false := by decide

theorem transfer_and_encumbrance_require_specific_effective_authority_covering_the_act_and_land :
    sale.propertyRestriction.established ∧ mortgage.propertyRestriction.established ∧
    sale.authorised.established false ∧ mortgage.authorised.established false ∧
    unidentifiedPlot.authorised.established false ∧ authorisedSale.authorised.established ∧
    generalLandGrant.authorised.established ∧ wrongAct.authorised.established false ∧ wrongPlot.authorised.established false ∧
    otherPrincipal.authorised.established false ∧ authorityLater.authorised.established false ∧
    !(possibleAuthority.authorised.established || possibleAuthority.authorised.established false) := by decide

theorem third_party_land_requires_explicit_choice_of_interpretation_if_no_special_grant_exists :
    thirdPartyLand.authorised.established false ∧ thirdPartyAlternative.authorised.established ∧
    !(thirdPartyDisputed.authorised.established || thirdPartyDisputed.authorised.established false) ∧
    generalThirdPartyLandGrant.authorised.established := by decide

private def row (id details : String) (r : Review) : BGB.PackageCase :=
  let operation := r.grant.operation
  let a : CompanyRegister.Assessment := ⟨operation.business.operator,r.atTime,operation.pinnedVersionApplies⟩
  ⟨"hgb-procuration-scope-" ++ id,details,[
    a.finding businessSource [businessSource]
      "Die wirksame Prokura erfasst die geschäftliche Handlung dem Grunde nach" r.baseScope,
    a.finding (businessSource ++ ".authorised") [businessSource,propertySource]
      "Die Prokura deckt das konkrete Geschäft" r.authorised,
    a.finding propertySource [propertySource] "Eine besondere Grundstücksbefugnis ist erforderlich" r.propertyRestriction,
    a.finding (propertySource ++ ".grant") [propertySource]
      "Die wirksame besondere Grundstücksbefugnis deckt das konkrete Geschäft" r.specialGrantCovers],
    a.asOf.tick?,[],[]⟩

def cases : List BGB.PackageCase := [
  row "extrajudicial" "Der Prokurist schließt für den Kaufmann einen betrieblichen Liefervertrag." commercial,
  row "judicial" "Die Prokuristin ergreift für den Kaufmann eine gerichtliche Maßnahme in einer Geschäftsangelegenheit." judicial,
  row "land-purchase" "Der Prokurist erwirbt ein Grundstück ohne gleichzeitige Veräußerung oder Belastung." ordinaryPurchase,
  row "corporate-foundation" "Das konkrete Geschäft ist ein Grundlagengeschäft des vertretenen Unternehmensträgers." foundational,
  row "personal" "Der Prokurist soll ein privates Geschäft des Inhabers vornehmen." personal,
  row "classification-open" "Die rechtliche Klassifikation des Geschäfts ist offen." unresolved,
  row "other-principal" "Der Prokurist handelt im Namen eines anderen Unternehmens." foreignBusiness,
  row "before-grant" "Das Geschäft erfolgt noch vor Zugang der Prokuraerteilung." beforeGrant,
  row "revoked" "Die Prokura war beim Rechtsgeschäft erloschen." afterRevocation,
  row "not-commercial" "Das Geschäft gehört zu keinem betrieblichen Vorgang eines Handelsgewerbes." noTradeConnection,
  row "both-procurists" "Beide zur Gesamtvertretung benötigten Prokuristen handeln." withBoth,
  row "one-procurist-only" "Nur eine von zwei gemeinschaftlich bestellten Personen handelt." loneCollectiveSigner,
  row "sale-no-special-grant" "Die Prokuristin soll ein Grundstück des Kaufmanns ohne besondere Befugnis veräußern." sale,
  row "mortgage-no-special-grant" "Ein Grundstück des Kaufmanns soll ohne besondere Befugnis belastet werden." mortgage,
  row "plot-unidentified" "Bei einer Grundstücksbelastung ist das einzelne Grundstück noch unbestimmt." unidentifiedPlot,
  row "third-party-land-kg-view" "Der Prinzipal handelt für einen Dritten, das Grundstück gehört dem Dritten. Die Auslegung des KG wird angewandt." thirdPartyLand,
  row "third-party-land-alternative" "Bei demselben Drittgrundstück wird die Gegenauffassung zum Eigentum des Prinzipals geprüft." thirdPartyAlternative,
  row "third-party-land-view-open" "Die Auslegung des Grundstücksvorbehalts bei Drittgrundstücken ist noch ungeklärt." thirdPartyDisputed,
  row "specific-sale-grant" "Die besondere Befugnis deckt den Verkauf genau dieses Grundstücks." authorisedSale,
  row "incorrect-act" "Eine Befugnis zur Veräußerung wird zur Belastung eingesetzt." wrongAct,
  row "incorrect-plot" "Die Ermächtigung bezeichnet ein anderes Grundstück." wrongPlot,
  row "special-grant-other-principal" "Die Grundstücksbefugnis stammt von einem anderen Prinzipal." otherPrincipal,
  row "special-grant-too-late" "Die Grundstücksbefugnis wird erst nach dem Grundstücksgeschäft wirksam." authorityLater,
  row "special-grant-attribution-open" "Die Zuordnung der behaupteten besonderen Ermächtigung zum Prinzipal ist ungeklärt." possibleAuthority,
  row "general-disposition-grant" "Die erteilte besondere Befugnis erfasst Grundstücksveräußerungen und -belastungen ohne Beschränkung auf einzelne Grundstücke." generalLandGrant,
  row "third-party-land-special-grant" "Die besondere Grundstücksbefugnis erstreckt sich auf das Geschäft mit dem Drittgrundstück." generalThirdPartyLandGrant
]

end Examples

def package : BGB.Package :=
  ⟨"procuration-scope","Umfang der Prokura und besondere Grundstücksbefugnis nach § 49 HGB",Examples.cases⟩

end GermanLegalLean.HGB.ProcurationScope
