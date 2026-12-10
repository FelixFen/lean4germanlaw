import GermanLegalLean.Statutes.HGB.BrokerStatus

namespace GermanLegalLean.HGB.BrokerStatus
namespace Examples

def goods : Review :=
  ⟨⟨"Maklerhaus Nord",⟨date("2026-06-15"),0⟩,.yes⟩,"Kaufmann Berg",.goods,.yes,.yes,.no,.yes,.no⟩
def small : Review := { goods with commercialOrganisationRequired := .no }
def sizeOpen : Review := { goods with commercialOrganisationRequired := .unknown }
def permanent : Review := { goods with standingContractWithClient := .yes }
def mandateOpen : Review := { goods with standingContractWithClient := .unknown }
def ownAccount : Review := { goods with client := goods.assessment.subject }
def onlyIntroduces : Review := { goods with undertookIntermediation := .no }
def isolated : Review := { goods with conductsBusiness := .no }
def land : Review := { goods with object := .immovable }
def otherTrade : Review := { goods with object := .otherCommercial .yes }
def tradeOpen : Review := { goods with object := .otherCommercial .unknown }

theorem professional_intermediation_for_others_requires_a_nonstanding_mandate :
    goods.hasBrokerStatus.established ∧ permanent.hasBrokerStatus.established false ∧
    ownAccount.hasBrokerStatus.established false ∧ onlyIntroduces.hasBrokerStatus.established false ∧
    isolated.hasBrokerStatus.established false ∧
    !(mandateOpen.hasBrokerStatus.established || mandateOpen.hasBrokerStatus.established false) := by decide

theorem excluded_object_controls_even_for_an_established_broker :
    land.excludedByObject.established ∧ land.hasBrokerStatus.established false ∧
    otherTrade.hasBrokerStatus.established ∧ goods.excludedByObject.established false ∧
    !(tradeOpen.excludedByObject.established || tradeOpen.excludedByObject.established false) := by decide

theorem commercial_organisation_is_no_condition_of_the_brokerage_regime :
    goods.hasBrokerStatus.established ∧ small.hasBrokerStatus.established ∧ sizeOpen.hasBrokerStatus.established ∧
    small.appliesWithoutCommercialOrganisation.established ∧ goods.appliesWithoutCommercialOrganisation.established false := by decide

private def row (id details : String) (r : Review) : BGB.PackageCase :=
  let a := r.assessment
  ⟨"hgb-broker-status-" ++ id,details,[
    a.finding statusSource [statusSource] "Die Person hat für dieses Geschäft die Rechte und Pflichten eines Handelsmaklers"
      r.hasBrokerStatus,
    a.finding exclusionSource [exclusionSource] "Der Gegenstand der Vermittlung schließt die Vorschriften dieses Abschnitts aus"
      r.excludedByObject,
    a.finding smallBusinessSource [smallBusinessSource] "Die Maklervorschriften gelten für dieses kleingewerbliche Unternehmen"
      r.appliesWithoutCommercialOrganisation],a.asOf.tick?,[],[]⟩

def cases : List BGB.PackageCase := [
  row "goods" "Das Maklerhaus übernimmt im Einzelauftrag die Vermittlung eines Warenkaufs." goods,
  row "securities" "Ein Einzelauftrag betrifft den Verkauf von Wertpapieren." { goods with object := .securities },
  row "insurance" "Der Auftrag umfasst die Vermittlung eines Versicherungsvertrags." { goods with object := .insurance },
  row "goods-carriage" "Das Maklerhaus vermittelt einen Güterbeförderungsvertrag." { goods with object := .goodsCarriage },
  row "ship-hire" "Die Kundin beauftragt das Maklerhaus mit der Vermittlung einer Schiffsmiete." { goods with object := .shipHire },
  row "other-trade" "Der sonstige Vertragsgegenstand gehört feststellbar zum Handelsverkehr." otherTrade,
  row "open-object" "Die Einordnung des sonstigen Vertragsgegenstands ist ungeklärt." tradeOpen,
  row "land" "Das für Warenkäufe tätige Maklerhaus vermittelt diesmal einen Grundstücksverkauf." land,
  row "other-excluded" "Das vermittelte Geschäft gehört keiner der genannten Gruppen und keinem sonstigen Handelsgegenstand an." { goods with object := .noncommercial },
  row "standing-mandate" "Das Vertragsverhältnis verpflichtet zur ständigen Vermittlung für diesen Auftraggeber." permanent,
  row "disputed-mandate" "Eine ständige Betrauung durch den Auftraggeber ist nicht geklärt." mandateOpen,
  row "own-account" "Die Person kauft für eigene Rechnung." ownAccount,
  row "introduction-only" "Der Auftrag beschränkt sich auf den bloßen Nachweis einer Gelegenheit." onlyIntroduces,
  row "private-favour" "Ein Bekannter vermittelt einmalig aus privater Gefälligkeit." isolated,
  row "small-undertaking" "Die Tätigkeit ist gewerbsmäßig und erfordert keine kaufmännische Einrichtung." small,
  row "uncertain-size" "Die Erforderlichkeit einer kaufmännischen Einrichtung ist nicht geklärt." sizeOpen
]
end Examples

def package : BGB.Package :=
  ⟨"broker-status","Begriff und sachlicher Anwendungsbereich des Handelsmaklers nach § 93 HGB",Examples.cases⟩

end GermanLegalLean.HGB.BrokerStatus
