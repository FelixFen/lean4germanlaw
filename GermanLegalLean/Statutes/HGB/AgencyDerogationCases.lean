import GermanLegalLean.Statutes.HGB.AgencyDerogation

namespace GermanLegalLean.HGB.AgencyDerogation
namespace Examples

def assessment : CompanyRegister.Assessment := ⟨"Vertrag über Handelsvertretung",⟨date("2026-03-15"),0⟩,.yes⟩
def mandate : Mandate := ⟨"Absatzgebiet A",.yes,[.outside],.yes,.other⟩
def clause : Clause := ⟨mandate.id,"89b",.yes,.occurred ⟨date("2026-01-02"),0⟩⟩
def outside : Review := ⟨assessment,mandate,"89b",clause⟩
def memberState : Review := { outside with mandate := { mandate with territories := [.europeanCommunity] } }
def eea : Review := { outside with mandate := { mandate with territories := [.otherEea] } }
def mixed : Review := { outside with mandate := { mandate with territories := [.outside,.otherEea] } }
def unresolved : Review := { outside with mandate := { mandate with territories := [.outside,.unresolved] } }
def noDeparture : Review := { outside with clause := { clause with agreedAt := .absent } }
def late : Review := { outside with clause := { clause with agreedAt := .occurred ⟨date("2027-01-02"),0⟩ } }
def unrelated : Review := { outside with paragraph := "48", clause := { clause with targetParagraph := "48" } }
def repealed : Review := { outside with paragraph := "88", clause := { clause with targetParagraph := "88" } }
def ship (activity : Business) : Review := { memberState with mandate := { memberState.mandate with business := activity } }
def noMandate : Review := { memberState with mandate := { memberState.mandate with business := .equippingShip, entrustedToMediateOrConclude := .no } }
def uncertainShipping : Review := ship .unresolved

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

theorem only_exclusively_external_contractual_duties_open_the_territorial_route :
    outside.contractualTerritoryOutside.established ∧ memberState.contractualTerritoryOutside.established false ∧
    eea.contractualTerritoryOutside.established false ∧ mixed.contractualTerritoryOutside.established false ∧
    !(unresolved.contractualTerritoryOutside.established || unresolved.contractualTerritoryOutside.established false) := by decide

theorem permission_and_an_actual_matching_agreement_are_separate :
    outside.agreedDeparture.established ∧ noDeparture.mayDepart.established ∧ noDeparture.agreedDeparture.established false ∧
    late.agreedDeparture.established false ∧ unrelated.mayDepart.established false ∧ repealed.mayDepart.established false := by decide

theorem four_shipping_activities_are_covered_in_the_community :
    (ship .chartering).agreedDeparture.established ∧ (ship .shipClearance).shippingMandate.established ∧
    (ship .equippingShip).shippingMandate.established ∧ (ship .bookingShipPassages).shippingMandate.established ∧
    noMandate.shippingMandate.established false ∧ !(uncertainShipping.shippingMandate.established || uncertainShipping.shippingMandate.established false) := by decide

private def row (id details : String) (r : Review) : BGB.PackageCase :=
  ⟨"hgb-agency-derogation-" ++ id,details,[
    r.assessment.finding territorySource [territorySource] "Die vertragliche Tätigkeit für diesen Unternehmer ist vollständig außerhalb von Gemeinschaft und EWR geschuldet." r.contractualTerritoryOutside,
    r.assessment.finding departureSource [departureSource] "Eine abweichende Vereinbarung für die geprüfte Abschnittsvorschrift ist nach § 92c belegt." r.agreedDeparture,
    r.assessment.finding shippingSource [shippingSource] "Das Mandat eröffnet für die bezeichneten Schifffahrtsgeschäfte die Abweichungsmöglichkeit." r.shippingMandate],
    r.assessment.asOf.tick?,[],[]⟩

def cases : List BGB.PackageCase := [
  row "third-country-only" "Für dieses Mandat ist ausschließlich eine Tätigkeit außerhalb von Gemeinschaft und EWR geschuldet. Die Parteien haben den Ausgleich abweichend geregelt." outside,
  row "community" "Das Vertragsgebiet liegt in der Europäischen Gemeinschaft. Der Vertreter vermittelt gewöhnliche Waren." memberState,
  row "other-eea-state" "Vertraglich ist Tätigkeit in einem anderen EWR-Vertragsstaat geschuldet." eea,
  row "mixed-whole-mandate" "Das einheitlich geprüfte Gesamtmandat umfasst ein Drittland und einen EWR-Vertragsstaat." mixed,
  row "territory-unclear" "Ein Teil des vertraglich geschuldeten Tätigkeitsgebiets ist ungeklärt." unresolved,
  row "without-agreement" "Das Vertragsgebiet liegt außerhalb des EWR. Die Parteien haben keine abweichende Abrede getroffen." noDeparture,
  row "later-agreement" "Eine erst nach dem Stichtag zustande gekommene Abrede ist dokumentiert." late,
  row "other-section" "Die Abrede betrifft den im Prokuraabschnitt stehenden § 48 HGB." unrelated,
  row "repealed-provision" "Als Ziel wird der weggefallene § 88 angegeben." repealed,
  row "chartering" "Die Vertreterin vermittelt die Befrachtung eines Schiffs im Gemeinschaftsgebiet." (ship .chartering),
  row "ship-clearance" "Der Vertreter ist mit dem Abschluss von Geschäften über die Abfertigung von Schiffen betraut." (ship .shipClearance),
  row "equipping" "Das Vertretungsmandat betrifft die Ausrüstung von Schiffen." (ship .equippingShip),
  row "booking-passages" "Die Vertreterin vermittelt Buchungen von Schiffspassagen." (ship .bookingShipPassages),
  row "support-only" "Der Mitarbeiter unterstützt den Ausrüster, hat jedoch kein Vermittlungs- oder Abschlussmandat für die Ausrüstungsgeschäfte." noMandate,
  row "shipping-object-open" "Das konkrete Geschäft ist im Gemeinschaftsgebiet belegen, sein Gegenstand bleibt unklar." uncertainShipping
]

end Examples

def package : BGB.Package :=
  ⟨"agency-derogation","Abweichende Vereinbarungen nach § 92c HGB",Examples.cases⟩

end GermanLegalLean.HGB.AgencyDerogation
