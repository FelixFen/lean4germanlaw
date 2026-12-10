import GermanLegalLean.Statutes.HGB.CommercialTraineeCovenant

namespace GermanLegalLean.HGB.CommercialTraineeCovenant
namespace Examples

def unpaid : Training :=
  ⟨⟨"Lea Vogt",⟨date("2026-12-10"),0⟩,.yes⟩,.yes,.yes,.no,.no,.no,.yes,.no,.no⟩
def withinBBiG : Training := { unpaid with withinBBiGScope := .yes }
def apprenticeship : Training := { unpaid with apprenticeship := .yes }
def paid : Training := { unpaid with remunerationAgreed := .yes }
def otherPay : Training := { unpaid with otherPayEntitlement := .yes }
def openPay : Training := { unpaid with otherPayEntitlement := .unknown }
def bbigOpen : Training := { unpaid with withinBBiGScope := .unknown }
def manual : Training := { unpaid with commercialServices := .no }
def ordinaryWork : Training := { unpaid with engagedForTraining := .no }

def writing : Provision := ⟨.yes,.no⟩
def earningsBenchmark : Provision := ⟨.yes,.yes⟩
def unrelated : Provision := ⟨.no,.no⟩
def disputed : Provision := ⟨.yes,.unknown⟩

theorem volunteer_requires_training_commercial_services_and_absence_of_entitlement :
    unpaid.volunteer.established ∧ apprenticeship.volunteer.established false ∧
    paid.volunteer.established false ∧ otherPay.volunteer.established false ∧
    withinBBiG.payUnderBBiG26.established ∧ withinBBiG.volunteer.established false ∧
    ordinaryWork.volunteer.established false ∧ manual.volunteer.established false := by decide

theorem referral_depends_on_concrete_competition_rule_and_reference_to_pay :
    (unpaid.ruleApplies writing).established ∧ (unpaid.ruleApplies earningsBenchmark).established false ∧
    (unpaid.ruleApplies unrelated).established false ∧ (withinBBiG.ruleApplies writing).established false ∧
    !((unpaid.ruleApplies disputed).established || (unpaid.ruleApplies disputed).established false) := by decide

private def row (id details : String) (t : Training) (p : Provision) : BGB.PackageCase :=
  let a := t.assessment
  ⟨"hgb-commercial-trainee-covenant-" ++ id,details,[
    a.finding volunteerSource [volunteerSource] "Die Person erfüllt die Volontärmerkmale des § 82a" t.volunteer,
    a.finding referenceSource [referenceSource,volunteerSource] "Die konkrete Wettbewerbsregel ist über § 82a anwendbar" (t.ruleApplies p),
    a.finding "bbig26-pay" [volunteerSource] "Die Vergütungspflicht folgt aus § 26 in Verbindung mit § 17 Abs. 1 BBiG"
      t.payUnderBBiG26
  ],a.asOf.tick?,[],[]⟩

def cases : List BGB.PackageCase := [
  row "writing" "Bei rechtlich unentgeltlicher kaufmännischer Ausbildung außerhalb des BBiG wird das Schriftformerfordernis geprüft." unpaid writing,
  row "earnings-benchmark" "Die Mindestzusage des § 74 Abs. 2 knüpft an zuletzt bezogene vertragsmäßige Leistungen an." unpaid earningsBenchmark,
  row "unrelated" "Eine Vorschrift über das Zeugnis regelt kein Wettbewerbsverbot." unpaid unrelated,
  row "provision-open" "Der Entgeltbezug des abgegrenzten Regelungsteils ist ungeklärt." unpaid disputed,
  row "legal-pay" "Eine andere Berufsbildung nach § 26 BBiG begründet trotz ausgebliebener Zahlung den Vergütungsanspruch." withinBBiG writing,
  row "bbig-open" "Der sachliche Geltungsbereich des BBiG für das konkrete Ausbildungsverhältnis ist offen." bbigOpen writing,
  row "apprentice" "Die Person wurde als Lehrling angenommen." apprenticeship writing,
  row "pay-agreed" "Vergütung wurde wirksam vereinbart und steht noch aus." paid writing,
  row "other-pay" "Ein weiterer Rechtsgrund begründet einen Entgeltanspruch." otherPay writing,
  row "pay-open" "Ob ein anderer Entgeltanspruch besteht, ist ungeklärt." openPay writing,
  row "manual" "Die Ausbildung umfasst ausschließlich nichtkaufmännische Dienste." manual writing,
  row "work-without-training" "Die Beschäftigung dient der Erledigung laufender Aufgaben ohne Ausbildungszweck." ordinaryWork writing
]

end Examples

def package : BGB.Package :=
  ⟨"commercial-trainee-covenant","Wettbewerbsverbote bei kaufmännischer Ausbildung nach § 82a HGB",Examples.cases⟩

end GermanLegalLean.HGB.CommercialTraineeCovenant
