import GermanLegalLean.Statutes.HGB.BrokerLiability
import GermanLegalLean.Statutes.HGB.BrokerStatusCases

namespace GermanLegalLean.HGB.BrokerLiability
namespace Examples

def status := BrokerStatus.Examples.goods
def seller := "Hanseatische Saatgut AG"
def breach : Breach := ⟨"Falschauskunft",status.assessment.subject,"Auftrag A",
  .occurred ⟨date("2026-06-05"),0⟩,.yes,.no,.yes,.yes⟩
def loss : Injury := ⟨status.client,breach.id,.occurred ⟨date("2026-06-10"),0⟩,.yes,.yes⟩
def first : Review := ⟨status,breach.brokerageId,status.client,seller,status.client,breach,loss⟩
def second : Review := { first with claimant := seller, injury := { loss with injuredParty := seller } }
def stranger : Review := { first with claimant := "Lieferdienst", injury := { loss with injuredParty := "Lieferdienst" } }
def wrongVictim : Review := { first with claimant := seller }
def deliberate : Review := { first with breach := { breach with deliberateBreach := .yes, failedRequiredCare := .no } }
def withoutFault : Review := { first with breach := { breach with failedRequiredCare := .no } }
def noBreach : Review := { first with breach := { breach with violatesBrokerDutyToClaimant := .no } }
def noLoss : Review := { first with injury := { loss with compensableLoss := .no } }
def unrelated : Review := { first with injury := { loss with causedByBreach := .no } }
def earlier : Review := { first with injury := { loss with occurred := .occurred ⟨date("2026-06-04"),0⟩ } }
def otherMandate : Review := { first with breach := { breach with brokerageId := "Auftrag B" } }
def causeOpen : Review := { first with injury := { loss with causedByBreach := .unknown } }

theorem liability_can_attach_separately_to_either_brokerage_counterparty :
    first.liable.established ∧ second.liable.established ∧ stranger.liable.established false ∧
    wrongVictim.liable.established false ∧ otherMandate.liable.established false := by decide

theorem intent_or_negligence_does_not_replace_breach_causation_or_damage :
    deliberate.liable.established ∧ withoutFault.liable.established false ∧ noBreach.liable.established false ∧
    noLoss.liable.established false ∧ unrelated.liable.established false ∧ earlier.liable.established false ∧
    !(causeOpen.liable.established || causeOpen.liable.established false) := by decide

private def row (id details : String) (r : Review) : BGB.PackageCase :=
  let a := r.status.assessment
  ⟨"hgb-broker-liability-" ++ id,details,[
    a.finding "protected-party" [liabilitySource] "Der Anspruchsteller ist eine geschützte Vertragspartei" r.protectedParty,
    a.finding "culpable-breach" [liabilitySource] "Dem Makler fällt eine schuldhafte Pflichtverletzung gegenüber dem Anspruchsteller zur Last" r.culpableBreach,
    a.finding liabilitySource [liabilitySource] "Der Handelsmakler haftet für den konkret verursachten Schaden dieser Partei" r.liable],
    a.asOf.tick?,[],[]⟩

def cases : List BGB.PackageCase := [
  row "first-party" "Die schuldhafte Falschauskunft führt zu einem Schaden der Käuferin." first,
  row "other-party" "Die Verkäuferin ist durch eine ihr gegenüber bestehende Pflichtverletzung selbst geschädigt." second,
  row "third-party" "Eine außenstehende Person beruft sich auf die Maklerhaftung." stranger,
  row "different-victim" "Die Verkäuferin verlangt Ersatz für den ausschließlich bei der Käuferin eingetretenen Schaden." wrongVictim,
  row "intent" "Der Makler täuscht vorsätzlich über ein wesentliches Merkmal des Geschäfts." deliberate,
  row "no-fault" "Der Makler handelte ohne Vorsatz und mit der im Verkehr erforderlichen Sorgfalt." withoutFault,
  row "no-duty-breached" "Das Verhalten verletzte keine Maklerpflicht gegenüber dieser Partei." noBreach,
  row "no-damage" "Ein ersatzfähiger Schaden ist ausgeblieben." noLoss,
  row "independent-loss" "Eine unabhängige Ursache löste den Schaden aus." unrelated,
  row "preexisting-loss" "Der behauptete Schaden trat bereits vor der beanstandeten Handlung ein." earlier,
  row "other-mandate" "Die nachgewiesene Pflichtverletzung betrifft ein anderes Maklergeschäft." otherMandate,
  row "causation-open" "Die Ursächlichkeit der Falschauskunft für den konkreten Schaden bleibt ungeklärt." causeOpen
]

end Examples

def package : BGB.Package := ⟨"broker-liability","Haftung des Handelsmaklers nach § 98 HGB",Examples.cases⟩

end GermanLegalLean.HGB.BrokerLiability
