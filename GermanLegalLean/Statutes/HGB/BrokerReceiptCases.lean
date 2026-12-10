import GermanLegalLean.Statutes.HGB.BrokerReceipt
import GermanLegalLean.Statutes.HGB.BrokerStatusCases

namespace GermanLegalLean.HGB.BrokerReceipt
namespace Examples

def status := BrokerStatus.Examples.goods
def deal : Deal := ⟨status,"K-17",status.client,"Metallhandel Süd",["Preis","Kupfer"],
  .occurred ⟨date("2026-06-03"),0⟩,.yes⟩
def payment : Review := ⟨deal,deal.secondParty,.yes,status.assessment.subject,"Preis",.payment,
  .occurred ⟨date("2026-06-12"),0⟩,none⟩
def delivery : Review := { payment with creditor := deal.firstParty, performance := "Kupfer", kind := .delivery }
def notice : Review := { payment with kind := .declaration }
def gift : Review := { payment with performance := "Geschenk" }
def creditorReceives : Review := { payment with recipient := payment.creditor }
def granted : Authority := ⟨payment.creditor,payment.recipient,deal.id,payment.performance,.yes,
  .occurred ⟨date("2026-06-10"),0⟩⟩
def authorised : Review := { payment with authority := some granted }
def wrongContract : Review := { authorised with authority := some { granted with contract := "K-18" } }
def late : Review := { authorised with authority := some { granted with granted := .occurred ⟨date("2026-06-13"),0⟩ } }
def validityOpen : Review := { authorised with authority := some { granted with validAtReceipt := .unknown } }
def beneficiary : Review := { authorised with
  creditor := "Begünstigte Person"
  authority := some { granted with creditor := "Begünstigte Person" } }
def personWithoutRight : Review := { beneficiary with creditorEntitled := .no }
def beneficiaryOpen : Review := { beneficiary with creditorEntitled := .unknown }

theorem role_does_not_confer_collection_authority_for_agreed_performance :
    payment.noAuthorityFromRole.established ∧ delivery.noAuthorityFromRole.established ∧
    gift.noAuthorityFromRole.established false ∧ notice.noAuthorityFromRole.established false ∧
    creditorReceives.noAuthorityFromRole.established false := by decide

theorem separate_collection_authority_is_bound_to_the_act_and_receipt_time :
    payment.separateAuthorityAtReceipt.established false ∧ authorised.noAuthorityFromRole.established ∧
    authorised.separateAuthorityAtReceipt.established ∧ wrongContract.separateAuthorityAtReceipt.established false ∧
    late.separateAuthorityAtReceipt.established false ∧
    !(validityOpen.separateAuthorityAtReceipt.established || validityOpen.separateAuthorityAtReceipt.established false) := by decide

theorem entitled_third_party_can_authorise_receipt :
    beneficiary.noAuthorityFromRole.established ∧ beneficiary.separateAuthorityAtReceipt.established ∧
    personWithoutRight.separateAuthorityAtReceipt.established false ∧
    !(beneficiaryOpen.separateAuthorityAtReceipt.established ||
      beneficiaryOpen.separateAuthorityAtReceipt.established false) := by decide

private def row (id details : String) (r : Review) : BGB.PackageCase :=
  let a := r.deal.status.assessment
  ⟨"hgb-broker-receipt-" ++ id,details,[
    a.finding receiptSource [receiptSource] "Die Maklerstellung allein begründet für diese Leistung keine Empfangsermächtigung" r.noAuthorityFromRole,
    a.finding "separate-authority" [receiptSource] "Eine gesonderte Empfangsermächtigung des Gläubigers lag bei Leistung vor" r.separateAuthorityAtReceipt],
    a.asOf.tick?,[],[]⟩

def cases : List BGB.PackageCase := [
  row "price" "Der Käufer gibt dem Makler den vereinbarten Kaufpreis ohne Empfangsermächtigung." payment,
  row "goods" "Der Verkäufer gibt dem Makler die geschuldete Ware zur Weiterleitung." delivery,
  row "declaration" "Der Makler empfängt nur eine Erklärung." notice,
  row "gift" "Die Zuwendung gehört nicht zu den im Vertrag bedungenen Leistungen." gift,
  row "creditor" "Die Leistung geht an den Gläubiger selbst." creditorReceives,
  row "authority" "Der Gläubiger hatte den Makler zum Empfang genau dieses Kaufpreises ermächtigt." authorised,
  row "wrong-contract" "Die Einziehungsermächtigung nennt nur einen anderen Vertrag." wrongContract,
  row "late" "Die besondere Ermächtigung wurde erst nach dem Empfang erteilt." late,
  row "open" "Der Fortbestand der Ermächtigung bei Zahlung ist ungeklärt." validityOpen,
  row "beneficiary" "Die anspruchsberechtigte Drittbegünstigte ermächtigt den Makler zum Empfang." beneficiary,
  row "beneficiary-without-right" "Die Drittbegünstigte hat keinen eigenen Anspruch auf diese Leistung." personWithoutRight,
  row "beneficiary-open" "Ein eigener Leistungsanspruch der Drittbegünstigten bleibt offen." beneficiaryOpen
]

end Examples

def package : BGB.Package := ⟨"broker-receipt","Empfang von Leistungen durch Handelsmakler nach § 97 HGB",Examples.cases⟩

end GermanLegalLean.HGB.BrokerReceipt
