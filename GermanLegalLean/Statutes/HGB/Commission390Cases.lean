import GermanLegalLean.Statutes.HGB.Commission390
import GermanLegalLean.Statutes.HGB.Commission383Cases

namespace GermanLegalLean.HGB.Commission390
namespace Examples

def commission := Commission383.Examples.contract
def lost : CustodyDamage := ⟨commission,commission.subjectId,.occurred ⟨date("2026-07-07"),0⟩,.loss,.yes,.no⟩
def damaged : CustodyDamage := { lost with harm := .damage }
def unavoidable : CustodyDamage := { damaged with unavoidableWithOrdinaryCare := .yes }
def custodyOpen : CustodyDamage := { lost with inAgentCustodyAtIncident := .disputed }
def afterRelease : CustodyDamage := { damaged with inAgentCustodyAtIncident := .no }
def moneyShortfall : CustodyDamage := { lost with harm := .other }
def wrongGoods : CustodyDamage := { lost with goods := "Warenlos 2" }
def laterLoss : CustodyDamage := { lost with incident := .occurred ⟨date("2026-12-11"),0⟩ }
def causeUnclear : CustodyDamage := { damaged with unavoidableWithOrdinaryCare := .unknown }
def omitted : InsuranceOmission := ⟨commission,commission.subjectId,.yes,.yes⟩
def noInstruction : InsuranceOmission := { omitted with insuranceInstructedByPrincipal := .no }
def insured : InsuranceOmission := { omitted with omittedRequiredInsurance := .no }
def instructionDisputed : InsuranceOmission := { omitted with insuranceInstructedByPrincipal := .disputed }

theorem custody_at_loss_matters_and_ordinary_care_can_excuse :
    lost.liability.established ∧ damaged.liability.established ∧ unavoidable.liability.established false ∧
    afterRelease.liability.established false ∧ moneyShortfall.liability.established false ∧
    wrongGoods.liability.established false ∧ laterLoss.liability.established false ∧
    !(custodyOpen.liability.established || custodyOpen.liability.established false) ∧
    !(causeUnclear.liability.established || causeUnclear.liability.established false) := by decide

theorem insurance_liability_requires_instruction_and_omission :
    omitted.liabilityGround.established ∧ noInstruction.liabilityGround.established false ∧
    insured.liabilityGround.established false ∧
    !(instructionDisputed.liabilityGround.established || instructionDisputed.liabilityGround.established false) := by decide

private def row (id description : String) (loss : CustodyDamage) (insurance : InsuranceOmission := noInstruction)
    : BGB.PackageCase :=
  let a := loss.commission.assessment
  ⟨"hgb-commission-390-" ++ id,description,[
    a.finding custodySource [custodySource] "Der Kommissionär ist für Verlust oder Beschädigung des verwahrten Gutes verantwortlich"
      loss.liability,
    a.finding insuranceSource [insuranceSource] "Der Kommissionär ist wegen Unterlassung einer angewiesenen Versicherung verantwortlich"
      insurance.liabilityGround],a.asOf.tick?,[],[]⟩

def cases : List BGB.PackageCase := [
  row "avoidable-loss" "Ein bestimmtes Warenlos geht beim Kommissionär unter vermeidbaren Umständen verloren." lost,
  row "avoidable-damage" "Ein Warenlos wird während Verwahrung unter vermeidbaren Umständen beschädigt." damaged,
  row "unavoidable-damage" "Auch bei ordentlicher kaufmännischer Sorgfalt wäre der Verwahrungsschaden eingetreten." unavoidable,
  row "custody-disputed" "Ob sich das Gut beim Verlust noch in Verwahrung befand, ist streitig." custodyOpen,
  row "damage-after-release" "Die Beschädigung tritt nach der Herausgabe ein." afterRelease,
  row "unspecified-shortfall" "Ein buchhalterischer Fehlbetrag benennt keinen Verlust und keine Beschädigung eines konkreten Gutes." moneyShortfall,
  row "another-lot" "Der Verlust betrifft ein nicht von diesem Geschäft erfasstes Warenlos." wrongGoods,
  row "loss-after-assessment" "Der behauptete Verlust liegt nach dem Bewertungsstichtag." laterLoss,
  row "cause-unresolved" "Für eine noch offene Prüfung fehlen Feststellungen zum Entlastungsnachweis." causeUnclear,
  row "ordered-insurance-omitted" "Eine für das Gut ausdrücklich angewiesene Versicherung wurde unterlassen." lost (insurance := omitted),
  row "ordered-insurance-taken" "Die angewiesene Versicherung wurde wirksam abgeschlossen." lost (insurance := insured),
  row "insurance-order-disputed" "Eine Weisung zum Versicherungsschutz ist zwischen den Parteien streitig." lost (insurance := instructionDisputed)
]

end Examples

def package : BGB.Package :=
  ⟨"commission-390","Verwahrungsschaden und unterlassene Versicherung nach § 390 HGB",Examples.cases⟩

end GermanLegalLean.HGB.Commission390
