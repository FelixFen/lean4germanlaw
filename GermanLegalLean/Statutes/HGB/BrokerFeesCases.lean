import GermanLegalLean.Statutes.HGB.BrokerFees
import GermanLegalLean.Statutes.HGB.BrokerReceiptCases

namespace GermanLegalLean.HGB.BrokerFees
namespace Examples

def deal := BrokerReceipt.Examples.deal
def equal : Review := ⟨deal,.yes,10001,.absent,.absent⟩
def equalCustom : Review := { equal with localUsage := .known ⟨3,3⟩ }
def localRule : Review := { equal with localUsage := .known ⟨3,1⟩ }
def partiesAgreed : Review := { localRule with agreement := .known ⟨0,1⟩ }
def agreedHalf : Review := { localRule with agreement := .known ⟨1,1⟩ }
def noFee : Review := { equal with feeOwed := .no }
def unknownCustom : Review := { equal with localUsage := .unresolved }
def unknownAgreement : Review := { localRule with agreement := .unresolved }
def noDeal : Review := { equal with deal := { deal with concluded := .absent } }

theorem statutory_half_shares_require_absence_of_agreement_and_divergent_usage :
    equal.halfByStatute.established ∧ equalCustom.halfByStatute.established ∧
    localRule.halfByStatute.established false ∧ agreedHalf.halfByStatute.established false ∧
    noFee.halfByStatute.established false ∧ noDeal.halfByStatute.established false ∧
    !(unknownCustom.halfByStatute.established || unknownCustom.halfByStatute.established false) := by decide

theorem allocation_is_exact_for_each_party_and_agreement_takes_priority :
    (equal.shareEquals deal.firstParty 10001 2).established ∧ (equal.shareEquals deal.secondParty 10001 2).established ∧
    (equal.shareEquals deal.firstParty 5000 1).established false ∧
    (localRule.shareEquals deal.firstParty 30003 4).established ∧
    (partiesAgreed.shareEquals deal.firstParty 0 1).established ∧
    (partiesAgreed.shareEquals deal.secondParty 10001 1).established ∧
    (equal.shareEquals "Fremder" 10001 2).established false := by decide

private def row (id details : String) (r : Review) : BGB.PackageCase :=
  let a := r.deal.status.assessment
  ⟨"hgb-broker-fees-" ++ id,details,[
    a.finding feeSource [feeSource] "Jede Partei hat kraft Gesetzes die Hälfte des Lohnes zu tragen" r.halfByStatute,
    a.finding "parties-agreed" [feeSource] "Die Parteien haben die Verteilung eigenständig vereinbart" r.agreementGoverns,
    a.finding "local-rule" [feeSource] "Der abweichende Ortsgebrauch bestimmt die Verteilung" r.usageGoverns,
    a.finding "first-actual-half" [feeSource] "Die erste Partei trägt tatsächlich exakt die Hälfte" (r.shareEquals r.deal.firstParty r.feeCents 2),
    a.finding "second-actual-half" [feeSource] "Die zweite Partei trägt tatsächlich exakt die Hälfte" (r.shareEquals r.deal.secondParty r.feeCents 2)],
    a.asOf.tick?,[],[]⟩

def cases : List BGB.PackageCase := [
  row "half" "Der Lohn von 100,01 Euro ist mangels Vereinbarung und abweichenden Ortsgebrauchs hälftig zu tragen." equal,
  row "consistent-custom" "Der Ortsgebrauch entspricht der hälftigen Verteilung." equalCustom,
  row "divergent-local-usage" "Am Ort trägt die erste Partei drei Viertel des Maklerlohns." localRule,
  row "agreement-before-usage" "Die Parteien vereinbaren abweichend vom Ortsgebrauch die volle Tragung durch die zweite Partei." partiesAgreed,
  row "agreed-half" "Die Parteien vereinbaren Halbteilung bei abweichendem Ortsgebrauch." agreedHalf,
  row "no-fee" "Ein Anspruch auf Maklerlohn besteht nicht." noFee,
  row "open-local-usage" "Der behauptete abweichende Ortsgebrauch ist ungeklärt." unknownCustom,
  row "open-agreement" "Ob eine Verteilungsabrede getroffen wurde, ist ungeklärt." unknownAgreement,
  row "no-deal" "Der geltend gemachte Lohn betrifft ein nicht zustande gekommenes Vermittlungsgeschäft." noDeal
]

end Examples

def package : BGB.Package := ⟨"broker-fees","Verteilung des Handelsmaklerlohns nach § 99 HGB",Examples.cases⟩

end GermanLegalLean.HGB.BrokerFees
