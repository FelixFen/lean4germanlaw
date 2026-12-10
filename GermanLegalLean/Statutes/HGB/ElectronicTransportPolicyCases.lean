import GermanLegalLean.Statutes.HGB.ElectronicTransportPolicy
import GermanLegalLean.Statutes.HGB.CommercialOrderInstrumentCases

namespace GermanLegalLean.HGB.ElectronicTransportPolicy
namespace Examples

def record : Record := ⟨CommercialOrderInstrument.Examples.assess,.yes,.yes,.yes,.yes,.yes,.yes,.yes,.yes⟩
def regulation : Regulation := ⟨record.assessment,.yes,.yes,.transfer⟩
def paper := { record with electronic := .no }
def disputedAuthenticity := { record with authenticityAssured := .unknown }
def damagedIntegrity := { record with integrityAssured := .no }
def noOrder := { record with toOrder := .no }
def preEnactment := { record with assessment := { record.assessment with asOf := ⟨date("2023-02-28"),0⟩ } }
def noAgreement := { regulation with agreementInteriorMinistry := .no }
def noCompetence := { regulation with issuedByJusticeMinistry := .no }
def otherSubject := { regulation with kind := .other }

theorem equivalence_requires_function_authenticity_and_integrity :
    record.equivalent.established ∧ record.transferable.established ∧
    paper.equivalent.established false ∧ damagedIntegrity.equivalent.established false ∧
    preEnactment.equivalent.established false ∧
    noOrder.equivalent.established ∧ noOrder.transferable.established false := by decide

theorem delegated_regulation_requires_agreement_and_a_listed_subject :
    regulation.withoutBundesratConsent.established ∧ noAgreement.authorized.established false ∧
    noCompetence.authorized.established false ∧ otherSubject.authorized.established false := by decide

private def row (id text : String) (r : Record) (g : Regulation := regulation) : BGB.PackageCase :=
  let check := r.assessment
  ⟨"hgb-electronic-transport-policy-" ++ id,text,[
    check.finding equivalenceSource [equivalenceSource] "Die elektronische Police ist der Transportversicherungspolice gleichgestellt"
      r.equivalent,
    check.finding "transfer-by-endorsement" [equivalenceSource,CommercialOrderInstrument.documentSource]
      "Die elektronische Police kann durch Indossament übertragen werden" r.transferable,
    g.assessment.finding regulationSource [regulationSource] "Die Rechtsverordnung kann ohne Zustimmung des Bundesrates erlassen werden"
      g.withoutBundesratConsent],check.asOf.tick?,[],[]⟩

def cases : List BGB.PackageCase := [
  row "equivalent" "Funktion, Authentizität und Integrität der elektronischen Orderpolice sind gewährleistet." record,
  row "paper" "Die Aufzeichnung ist ausschließlich papiergebunden." paper,
  row "different-function" "Der Datensatz erfüllt die maßgeblichen Funktionen der Police nicht." { record with otherFunctionsEquivalent := .no },
  row "missing-legitimation" "Die Aufzeichnung ermöglicht keinen formellen Nachweis der Legitimation."
    { record with legitimationFunction := .no },
  row "before-enactment" "Geprüft wird eine Aufzeichnung für einen Fall vor dem Inkrafttreten des § 365a HGB."
    preEnactment { regulation with assessment := preEnactment.assessment },
  row "integrity-impaired" "Die Integrität der Aufzeichnung ist nicht gesichert." damagedIntegrity,
  row "authenticity-open" "Die Authentizität der Aufzeichnung ist ungeklärt." disputedAuthenticity,
  row "no-order" "Die gleichgestellte elektronische Police lautet nicht an Order." noOrder,
  row "wrong-instrument" "Die elektronische Aufzeichnung betrifft einen Lagerschein."
    { record with transportPolicy := .no },
  row "issue-regulation" "Die Ministerien regeln die Ausstellung im gesetzlich vorgesehenen Einvernehmen." record
    { regulation with kind := .issuing },
  row "present-regulation" "Die zuständigen Ministerien regeln die Vorlage." record { regulation with kind := .presentation },
  row "return-regulation" "Die zuständigen Ministerien regeln die Rückgabe." record { regulation with kind := .returnOfPolicy },
  row "entry-regulation" "Die zuständigen Ministerien regeln nachträgliche Eintragungen." record { regulation with kind := .subsequentEntry },
  row "agreement-missing" "Das Einvernehmen des zuständigen Bundesinnenministeriums fehlt." record noAgreement,
  row "agreement-open" "Das Einvernehmen des zuständigen Bundesinnenministeriums ist ungeklärt." record
    { regulation with agreementInteriorMinistry := .unknown },
  row "wrong-ministry" "Die Verordnung soll von einem anderen Ressort erlassen werden." record noCompetence,
  row "other-subject" "Die Verordnung regelt eine nicht erfasste Frage." record otherSubject
]
end Examples

def package : BGB.Package :=
  ⟨"electronic-transport-policy","Elektronische Transportversicherungspolice nach § 365a HGB",Examples.cases⟩

end GermanLegalLean.HGB.ElectronicTransportPolicy
