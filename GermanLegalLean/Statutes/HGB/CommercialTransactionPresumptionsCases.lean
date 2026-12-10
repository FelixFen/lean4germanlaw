import GermanLegalLean.Statutes.HGB.CommercialTransactionPresumptions
import GermanLegalLean.Statutes.HGB.CommercialTransactionCases

namespace GermanLegalLean.HGB.CommercialTransactionPresumptions
namespace Examples

def base := CommercialTransaction.Examples.deal
def merchant := CommercialTransaction.Examples.unclearRelationship
def doubted : Review := ⟨base,merchant,.commercialClassification,.yes,none⟩
def consumer : Review := { doubted with context := .consumerClassification }
def privateProved : Review := { doubted with party := CommercialTransaction.Examples.privateMerchant }
def businessProved : Review := { doubted with party := CommercialTransaction.Examples.merchant }
def nonMerchant : Review := { doubted with party := CommercialTransaction.Examples.customer }
def anotherAct : Review := { doubted with deal := CommercialTransaction.Examples.relatedAct }
def doubtOpen : Review := { doubted with commercialConnectionInDoubt := .unknown }
def debt : DebtInstrument := ⟨base.id,merchant.id,.yes,.no,.no⟩
def withDebt : Review := { doubted with debtInstrument := some debt, commercialConnectionInDoubt := .no }
def shownPrivate : DebtInstrument := { debt with documentShowsNonBusiness := .yes }
def privateDebt : Review := { withDebt with debtInstrument := some shownPrivate }
def noAppearance : DebtInstrument := { debt with undisputedKnownNonBusiness := .yes }
def knownPrivateDebt : Review := { withDebt with debtInstrument := some noAppearance }
def otherSigner : DebtInstrument := { debt with signedBy := "Franz Linden" }
def differentSignature : Review := { withDebt with debtInstrument := some otherSigner }
def otherTransaction : DebtInstrument := { debt with dealId := "Vorgang B" }
def differentDeal : Review := { withDebt with debtInstrument := some otherTransaction }
def documentOpen : DebtInstrument := { debt with documentShowsNonBusiness := .unknown }
def unresolvedDebt : Review := { withDebt with debtInstrument := some documentOpen }
def notEvidence : DebtInstrument := { debt with evidencesDebt := .no }
def noDebtInstrument : Review := { withDebt with debtInstrument := some notEvidence }

set_option maxHeartbeats 600000

theorem general_presumption_requires_commercial_context_and_uncertain_connection :
    doubted.presumptionForLegalTransaction.established ∧ doubted.classifiedCommercial.established ∧
    consumer.presumptionForLegalTransaction.established false ∧ privateProved.presumptionForLegalTransaction.established false ∧
    nonMerchant.presumptionForLegalTransaction.established false ∧ anotherAct.presumptionForLegalTransaction.established false ∧
    !(doubtOpen.presumptionForLegalTransaction.established || doubtOpen.presumptionForLegalTransaction.established false) := by decide

theorem debt_instrument_presumption_checks_signer_document_and_contrary_facts :
    withDebt.presumptionForDebtInstrument.established ∧ privateDebt.presumptionForDebtInstrument.established false ∧
    knownPrivateDebt.presumptionForDebtInstrument.established false ∧ differentSignature.presumptionForDebtInstrument.established false ∧
    differentDeal.presumptionForDebtInstrument.established false ∧ noDebtInstrument.presumptionForDebtInstrument.established false ∧
    !(unresolvedDebt.presumptionForDebtInstrument.established || unresolvedDebt.presumptionForDebtInstrument.established false) := by decide

private def row (id details : String) (r : Review) : BGB.PackageCase :=
  let check := r.deal.assessment
  ⟨"hgb-commercial-transaction-presumptions-" ++ id,details,[
    check.finding generalSource [generalSource] "Die Betriebszugehörigkeit des Rechtsgeschäfts wird vermutet"
      r.presumptionForLegalTransaction,
    check.finding debtSource [debtSource] "Die betriebliche Zeichnung des Schuldscheins wird vermutet"
      r.presumptionForDebtInstrument,
    check.finding "commercial-classification" [generalSource,debtSource,CommercialTransaction.definitionSource]
      "Die Betriebszugehörigkeit ist für die handelsrechtliche Prüfung festgestellt"
      r.classifiedCommercial],check.asOf.tick?,[],[]⟩

def cases : List BGB.PackageCase := [
  row "ordinary-doubt" "Ein Rechtsgeschäft des Kaufmanns kann keinem Bereich eindeutig zugeordnet werden." doubted,
  row "consumer-question" "Der Einzelkaufmann kauft ein Fahrzeug. Geprüft wird seine Einordnung als Verbraucher nach dem BGB." consumer,
  row "private-deal-proved" "Das konkrete Rechtsgeschäft gehört erwiesenermaßen zur privaten Sphäre." privateProved,
  row "business-deal-proved" "Der Betriebsbezug ist unabhängig von der Vermutung festgestellt." businessProved,
  row "not-a-merchant" "Der Handelnde ist kein Kaufmann." nonMerchant,
  row "other-business-act" "Der Vorgang ist eine geschäftsähnliche Handlung." anotherAct,
  row "in-doubt-status-open" "Ob nach Beweiserhebung relevante Zweifel verbleiben, ist ungeklärt." doubtOpen,
  row "signed-debt-instrument" "Die vom Kaufmann unterzeichnete Urkunde dient dem Nachweis seiner Schuld." withDebt,
  row "contrary-on-face" "Die unterschriebene Urkunde weist die private Veranlassung aus." privateDebt,
  row "known-private" "Die private Zeichnung ist unstreitig und dem Gläubiger bekannt." knownPrivateDebt,
  row "other-signer" "Eine andere Person hat die Schuldurkunde gezeichnet." differentSignature,
  row "another-instrument" "Die Urkunde betrifft einen anderen Vorgang." differentDeal,
  row "face-open" "Ob die Urkunde den außerbetrieblichen Charakter ausweist, bleibt ungeklärt." unresolvedDebt,
  row "not-debt-evidence" "Das unterzeichnete Schriftstück dient dem Nachweis einer anderen Tatsache." noDebtInstrument
]

end Examples

def package : BGB.Package :=
  ⟨"commercial-transaction-presumptions","Vermutung des Betriebsbezugs bei Rechtsgeschäften und Schuldscheinen nach § 344 HGB",Examples.cases⟩

end GermanLegalLean.HGB.CommercialTransactionPresumptions
