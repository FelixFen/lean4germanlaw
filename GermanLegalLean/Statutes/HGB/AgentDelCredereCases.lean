import GermanLegalLean.Statutes.HGB.AgentDelCredere
import GermanLegalLean.Statutes.HGB.CommercialAgentStatusCases

namespace GermanLegalLean.HGB.AgentDelCredere
namespace Examples

def agent := CommercialAgentStatus.Examples.regular
def closing : BGB.AvoidanceGrounds.Observation := .occurred ⟨date("2026-03-01"),0⟩

def base : Review := ⟨agent,"K5","Kunde A",.single "K5",.mediated,.yes,.yes,.establishment .no,.establishment .no,.no,.no,closing,.none,.no⟩
def selectedCustomer : Review := { base with coverage := .thirdParties ["Kunde A","Kunde B"] }
def selectedClosed : Review := { selectedCustomer with role := .concluded }
def noUndertaking : Review := { base with assumesPerformanceLiability := .no }
def oral : Review := { base with written := .no }
def formOpen : Review := { base with written := .unknown }
def advance : Review := { base with exclusion := .inAdvance }
def after : Review := { base with exclusion := .afterAccrual }
def allCustomers : Review := { base with coverage := .blanket }
def otherDeal : Review := { base with coverage := .single "K4" }
def onlyIntroduced : Review := { selectedCustomer with role := .other }
def beforeClosing : Review := { base with closed := .occurred ⟨date("2027-01-01"),0⟩ }
def closingUnknown : Review := { base with closed := .unknown }
def foreignPrincipal : Review := { base with principalLocation := .establishment .yes }
def foreignWithContract : Review := { foreignPrincipal with independentDelCredereFee := .yes }
def exceptedWaiver : Review := { foreignPrincipal with exclusion := .inAdvance }
def foreignThird : Review := { base with customerLocation := .establishment .yes }
def residenceOnly : Review := { base with customerLocation := .noEstablishment .yes }
def domesticBranch : Review := { base with customerLocation := .establishment .no }
def locationOpen : Review := { base with customerLocation := .unknown }
def fullPower : Review := { base with unlimitedClosing := .yes, unlimitedPerformance := .yes }
def closeOnly : Review := { base with unlimitedClosing := .yes }
def executeOnly : Review := { base with unlimitedPerformance := .yes }
def scopeOpen : Review := { closeOnly with unlimitedPerformance := .unknown }

set_option maxHeartbeats 600000
set_option maxRecDepth 8192

theorem special_commission_for_del_credere_cases :
    (base.protectedUndertaking).established ∧
    (selectedCustomer.protectedUndertaking).established ∧
    (noUndertaking.protectedUndertaking).established false ∧
    (oral.protectedUndertaking).established false ∧
    (foreignPrincipal.protectedUndertaking).established false := by decide

theorem advance_exclusion_ineffective_cases :
    (advance.advanceExclusionBarred).established ∧
    (base.advanceExclusionBarred).established false ∧
    (after.advanceExclusionBarred).established false ∧
    (exceptedWaiver.advanceExclusionBarred).established false := by decide

theorem specific_deal_or_designated_third_party_cases :
    (base.permittedScope).established ∧
    (selectedCustomer.permittedScope).established ∧
    (selectedClosed.permittedScope).established ∧
    (allCustomers.permittedScope).established false ∧
    (otherDeal.permittedScope).established false ∧
    (onlyIntroduced.permittedScope).established false := by decide

theorem written_form_for_undertaking_cases :
    (base.formSatisfied).established ∧
    (oral.formSatisfied).established false ∧
    !((formOpen.formSatisfied).established || (formOpen.formSatisfied).established false) := by decide

theorem claim_arises_at_closing_cases :
    (base.claimArisen).established ∧
    (beforeClosing.claimArisen).established false ∧
    !((closingUnknown.claimArisen).established || (closingUnknown.claimArisen).established false) ∧
    (foreignWithContract.claimArisen).established ∧
    (foreignPrincipal.claimArisen).established false := by decide

theorem foreign_establishment_or_subsidiary_domicile_cases :
    (foreignPrincipal.foreignException).established ∧
    (foreignThird.foreignException).established ∧
    (residenceOnly.foreignException).established ∧
    (domesticBranch.foreignException).established false ∧
    (base.foreignException).established false ∧
    !((locationOpen.foreignException).established || (locationOpen.foreignException).established false) := by decide

theorem unlimited_authority_to_conclude_and_perform_cases :
    (fullPower.authorityException).established ∧
    (closeOnly.authorityException).established false ∧
    (executeOnly.authorityException).established false ∧
    !((scopeOpen.authorityException).established || (scopeOpen.authorityException).established false) := by decide

private def row (id details : String) (r : Review) : BGB.PackageCase :=
  let a : CompanyRegister.Assessment := r.relationship.assessment
  ⟨"hgb-agent-del-credere-" ++ id,details,[
    a.finding commissionSource [commissionSource] "Die Delkredereübernahme unterfällt der gesetzlichen Vergütungsregel" (r.protectedUndertaking),
    a.finding waiverSource [waiverSource] "Der Anspruch kann durch den vorherigen Ausschluss nicht beseitigt werden" (r.advanceExclusionBarred),
    a.finding scopeSource [scopeSource] "Die Übernahme bezeichnet ein zulässiges Geschäft oder geschäftsbezogen einen bestimmten Dritten" (r.permittedScope),
    a.finding writingSource [writingSource] "Die gesetzlich geforderte Schriftform der Übernahme ist gewahrt" (r.formSatisfied),
    a.finding creationSource [creationSource] "Der konkret begründete Delkredereanspruch ist zum Prüfzeitpunkt mit dem Geschäftsschluss entstanden" (r.claimArisen),
    a.finding abroadSource [abroadSource] "Absatz 1 ist wegen des Auslandsbezugs von Unternehmer oder Drittem ausgenommen" (r.foreignException),
    a.finding powerSource [powerSource] "Absatz 1 ist wegen unbeschränkter Abschluss- und Ausführungsvollmacht ausgenommen" (r.authorityException)],a.asOf.tick?,[],[]⟩

def cases : List BGB.PackageCase := [
  row "base" "Der Vertreter haftet schriftlich für das bestimmte Inlandsgeschäft K5. Das Geschäft ist abgeschlossen." base,
  row "selected-customer" "Ein bestimmter Kunde ist benannt und sein Geschäft wurde vermittelt." selectedCustomer,
  row "selected-closed" "Der Vertreter schließt das Geschäft mit einem benannten Dritten ab." selectedClosed,
  row "no-undertaking" "Der Vertreter hat nur das Geschäft vermittelt und keine Delkrederehaftung übernommen." noUndertaking,
  row "oral" "Die Übernahme erfüllt die Schriftform nicht." oral,
  row "form-open" "Ob die Erklärung die vorgeschriebene Form wahrt, ist streitig." formOpen,
  row "advance" "Eine frühere Vorausabrede soll die besondere Vergütung entfallen lassen." advance,
  row "after" "Der Verzicht betrifft eine bereits entstandene Forderung." after,
  row "all-customers" "Eine pauschale Übernahme erfasst alle künftigen Geschäfte." allCustomers,
  row "other-deal" "Die Erklärung bezeichnet ein anderes einzelnes Geschäft." otherDeal,
  row "only-introduced" "Ein bestimmter Kunde ist genannt, das Geschäft aber weder vermittelt noch abgeschlossen." onlyIntroduced,
  row "before-closing" "Der Geschäftsschluss liegt nach dem Prüfzeitpunkt." beforeClosing,
  row "closing-unknown" "Der Abschluss ist nicht geklärt." closingUnknown,
  row "foreign-principal" "Der Unternehmer hat seine Niederlassung im Ausland. Eine gesonderte Vergütungsgrundlage fehlt." foreignPrincipal,
  row "foreign-with-contract" "Trotz Auslandsniederlassung besteht eine eigenständig vereinbarte Delkredereprovision." foreignWithContract,
  row "excepted-waiver" "Die Vorausabrede betrifft eine vom Absatz 1 ausgenommene Konstellation." exceptedWaiver,
  row "foreign-third" "Der Dritte hat eine ausländische Niederlassung." foreignThird,
  row "residence-only" "Der Dritte hat keine Niederlassung und wohnt im Ausland." residenceOnly,
  row "domestic-branch" "Die inländische Niederlassung des Dritten ist vorrangig, sein Wohnsitz bleibt außer Betracht." domesticBranch,
  row "location-open" "Für den Dritten ist die maßgebliche Niederlassung oder der Wohnsitz ungeklärt." locationOpen,
  row "full-power" "Der Vertreter ist für Abschluss und Ausführung unbeschränkt bevollmächtigt." fullPower,
  row "close-only" "Die unbeschränkte Vollmacht erstreckt sich allein auf den Abschluss." closeOnly,
  row "execute-only" "Nur die Ausführung ist unbeschränkt gestattet." executeOnly,
  row "scope-open" "Ob die Vollmacht auch die Ausführung unbeschränkt umfasst, ist offen." scopeOpen
]

end Examples

def package : BGB.Package :=
  ⟨"agent-del-credere","Delkredereübernahme und Delkredereprovision nach § 86b HGB",Examples.cases⟩

end GermanLegalLean.HGB.AgentDelCredere
