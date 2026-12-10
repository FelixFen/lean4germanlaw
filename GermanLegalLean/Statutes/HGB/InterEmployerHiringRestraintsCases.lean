import GermanLegalLean.Statutes.HGB.InterEmployerHiringRestraints

namespace GermanLegalLean.HGB.InterEmployerHiringRestraints

namespace Examples

open BGB.AvoidanceGrounds (Moment Observation)

def ban : Review := {
  assessment := ⟨"Einstellungsabrede",⟨date("2026-03-16"),0⟩,.yes⟩
  promisingEmployer := "A GmbH", otherEmployer := "B KG", worker := "Melanie Graf", employedBy := "B KG"
  employedNowOrPreviously := .yes, agreedBetweenEmployers := .yes, restriction := .noHire
  ancillary := .no, specialTrust := .no, particularNeedForProtection := .no
  undertakingAgainstUnfairSolicitation := .no, partyInvoking := "A GmbH", reliance := .action
  inJointDistribution := .no, cooperationEnded := .absent, exceptionalExtendedProtection := .no }
def conditional := { ban with restriction := .conditionalHire "Zustimmung der B KG", partyInvoking := "B KG", reliance := .defence }
def noPoach := { ban with restriction := .noSolicitation, reliance := .penaltyAction }
def ancillaryProtection := { noPoach with
  ancillary := .yes, specialTrust := .yes, inJointDistribution := .yes
  cooperationEnded := .occurred ⟨date("2024-03-15"),0⟩ }
def anniversary := { ancillaryProtection with assessment := { ban.assessment with asOf := ⟨date("2026-03-15"),86399⟩ } }
def unfair := { noPoach with undertakingAgainstUnfairSolicitation := .yes }
def otherBasis := { ban with reliance := .independentLegalClaim }
def foreignWorker := { ban with employedBy := "C AG" }
def thirdParty := { ban with partyInvoking := "C AG" }
def disputedTrust := { ancillaryProtection with specialTrust := .unknown }
def disputedExtension := { ancillaryProtection with exceptionalExtendedProtection := .unknown }

set_option maxHeartbeats 850000
set_option maxRecDepth 8192

theorem withdrawal_for_either_employer_only :
    ban.mayWithdraw.established ∧ conditional.mayWithdraw.established ∧ foreignWorker.mayWithdraw.established false ∧ thirdParty.mayWithdraw.established false := by decide

theorem actions_defences_and_ancillary_restraints :
    ban.proceduralBar.established ∧ conditional.proceduralBar.established ∧ noPoach.proceduralBar.established ∧
    otherBasis.proceduralBar.established false ∧ unfair.proceduralBar.established false ∧
    ancillaryProtection.proceduralBar.established false ∧ ancillaryProtection.ordinaryAncillaryTermExceeded.established ∧
    anniversary.ordinaryAncillaryTermExceeded.established false ∧
    !(disputedTrust.proceduralBar.established || disputedTrust.proceduralBar.established false) := by decide

private def row (id details : String) (r : Review) : BGB.PackageCase :=
  let a := r.assessment
  ⟨"hgb-inter-employer-hiring-restraints-" ++ id,details,[
    a.finding withdrawalSource [withdrawalSource] "Die bezeichnete Vertragspartei kann von der Sperrabrede zurücktreten" (r.mayWithdraw),
    a.finding processSource [processSource] "Die Vertragspartei kann ihre Klage oder Einrede nicht auf die Sperrabrede stützen" (r.proceduralBar)],a.asOf.tick?,[],[]⟩

def cases : List BGB.PackageCase := [
  row "hiring" "A verspricht der B KG, eine Arbeitnehmerin der B KG nicht einzustellen." ban,
  row "conditional" "B beruft sich auf eine vereinbarte Zustimmungspflicht." conditional,
  row "penalty" "Das gegenseitige Abwerbeverbot wird durch eine Vertragsstrafe gesichert." noPoach,
  row "trust" "Das Abwerbeverbot ist Nebenbestimmung einer besonders vertrauensabhängigen Vertriebskooperation." ancillaryProtection,
  row "last-day" "Die Abwerbung fällt noch auf den letzten Tag des zweijährigen Nachschutzes." anniversary,
  row "unfair" "Die Unterlassungserklärung betrifft einen unlauteren Abwerbevorgang." unfair,
  row "independent" "Eine Partei beruft sich auf eine unabhängige Anspruchsgrundlage." otherBasis,
  row "different-employer" "Die Gehilfin war bei einem unbeteiligten Dritten angestellt." foreignWorker,
  row "third-party" "Ein Dritter möchte von der Abrede zurücktreten." thirdParty,
  row "trust-open" "Das besondere Vertrauensverhältnis ist ungeklärt." disputedTrust,
  row "extended-open" "Ein atypischer Nachschutz ist ungeklärt." disputedExtension
]

end Examples

def package : BGB.Package :=
  ⟨"inter-employer-hiring-restraints","Sperrabreden zwischen Arbeitgebern nach § 75f HGB",Examples.cases⟩

end GermanLegalLean.HGB.InterEmployerHiringRestraints
