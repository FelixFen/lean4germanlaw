import GermanLegalLean.Statutes.BGB.DeathDeclarationReliance
import GermanLegalLean.Verification.IndependentInheritanceCertificateReliance

namespace GermanLegalLean.Verification.IndependentDeathDeclarationReliance

open GermanLegalLean GermanLegalLean.BGB
open DeathDeclarationReliance
open InheritanceCertificateReliance (TrafficAct)
open InheritanceCertificates (Certificate)
open GermanLegalLean.Verification.IndependentInheritanceCertificateReliance (estate event transaction certificate)

set_option maxRecDepth 4096
set_option maxHeartbeats 1300000

def declaration : FormalDecision := ⟨estate,"Verschollenheitsgericht Süd","Beschluss V1",.declarationOfDeath,250,
  event "VerschG-Beschluss erlassen" 350,event "VerschG-Beschluss wirksam" 370,.yes⟩

def survives (d : FormalDecision := declaration) : Reality := ⟨d.key,"Nora",some (event "Nora lebt bei der Befragung" 650),none,.unknown⟩

def recordedDeath (t : Tick) (d : FormalDecision := declaration) : Reality :=
  ⟨d.key,"Nora",none,some (event "Amtlich verifizierter Tod Noras" t),.unknown⟩

def act : TrafficAct := {transaction with objectBasis := .onAssumedDeath declaration.assumedFall .yes}

def makeReliance (d : FormalDecision) (r : Reality) (a : TrafficAct) : Reliance :=
  ⟨d,r,⟨d.key,"Anton","Einsetzung als Alleinerbe am angenommenen Todestag",.sole,.yes,none⟩,a,
    ⟨d.key,a.key,.no,.noKnowledgeAfterReview .yes⟩⟩

def normal : Reliance := makeReliance declaration (survives declaration) act

def earlier : Reliance := makeReliance declaration (recordedDeath 230 declaration) act

def earlyAct : TrafficAct := {act with transaction := event "Verfügung schon vor wirksamem Beschluss" 360}

def exposesKnowledge : Reliance := {normal with knowledge := {normal.knowledge with knewAboutInaccuracyAtTransaction := .yes}}

def reversal (t : Tick) : Reversal := ⟨declaration.key,"V1-Aufhebung",event "V1 aufgehoben" t,.yes⟩

def withKnowledgeOfReversal (t : Tick) : Reliance := {normal with knowledge := {normal.knowledge with
  reversal := .assessedSpecificReversal (reversal t) .yes}}

theorem actual_previous_death_and_later_survival_are_distinct_positive_inputs :
    normal.protected.established = true ∧ earlier.protected.established = true ∧
    exposesKnowledge.protected.established false = true ∧
    (withKnowledgeOfReversal 401).protected.established false = true ∧
    (withKnowledgeOfReversal 450).protected.gaps.any (·.evidence == .disputed) = true ∧
    (makeReliance declaration (survives declaration) earlyAct).protected.established false = true := by decide +kernel

def lateProvenDeath : Reality := recordedDeath 650

def confirmedAtPresumedDate : Reality := recordedDeath 250

theorem a_verified_actual_death_determines_aberration_even_without_separate_living_proof :
    (lateProvenDeath.actualDeath.map (·.atTime)) = some 650 ∧ declaration.declaredDateOfDeath = 250 ∧
    (lateProvenDeath.wrongTime declaration).established = true ∧
    (lateProvenDeath.wrongTime declaration).established false = false ∧
    (confirmedAtPresumedDate.wrongTime declaration).established false = true := by decide +kernel

def revisedDate : FormalDecision := {
  declaration with
  declaredDateOfDeath := 180
  ordered := event "Beschluss V1 mit neuem Stichtag neu erlassen" 355
  becameOperative := event "V1 in geänderter Fassung wirksam" 371 }

def correctlyRevisedAct : TrafficAct := {act with objectBasis := .onAssumedDeath revisedDate.assumedFall .yes}

theorem estate_asset_requires_a_fresh_scope_after_the_assumed_death_is_changed :
    (declaration.key == revisedDate.key) = false ∧ declaration.decisionId = revisedDate.decisionId ∧
    normal.protected.established = true ∧
    (makeReliance revisedDate (survives revisedDate) act).protected.established = false ∧
    (makeReliance revisedDate (survives revisedDate) correctlyRevisedAct).protected.established = true := by decide +kernel

def overlappedAct : TrafficAct := {act with transaction := event declaration.ordered.name 420}

theorem court_order_and_later_act_cannot_share_one_observed_event :
    declaration.ordered.name = overlappedAct.transaction.name ∧ declaration.ordered.atTime = 350 ∧
    overlappedAct.transaction.atTime = 420 ∧
    (makeReliance declaration (survives declaration) overlappedAct).protected.gaps.any (·.evidence == .disputed) = true := by decide +kernel

def issuedOnFalseDeath : Certificate := {
  certificate with
  version := "Erbschein E-V1"
  issued := event "Erbschein nach angenommener Todeserklärung ausgefertigt" 482 }

def aliveAfterIssued : LivingRemedies := ⟨issuedOnFalseDeath,"Nora",.underFormalDecision declaration,
  event "Nora meldet sich am Bewertungszeitpunkt" 900,.yes,.yes,
  some ⟨issuedOnFalseDeath.key,"Behzad",900,.yes⟩⟩

def informal : LivingRemedies :=
  let omission := MistakenAssumption.withoutFormalDecision "Irrige Todesannahme M" (event "Annahme ohne Beschluss" 370) .yes
  {aliveAfterIssued with assumption := omission}

def noHolder : LivingRemedies := {aliveAfterIssued with holder := none}

def formalAlias : LivingRemedies := {aliveAfterIssued with proofAtAssessment := event declaration.ordered.name 900}

def informalAlias : LivingRemedies := {informal with proofAtAssessment := event "Annahme ohne Beschluss" 900}

theorem formal_and_informal_living_person_routes_keep_different_creditors_and_obligors :
    aliveAfterIssued.returnClaim.established = true ∧ aliveAfterIssued.informationClaim.established = true ∧
    informal.returnClaim.established = true ∧ informal.informationClaim.established = true ∧
    noHolder.returnClaim.established = false ∧ noHolder.informationClaim.established = true ∧
    ({aliveAfterIssued with personActuallyAliveAtThisAssessment := .no}).informationClaim.established false = true :=
  by decide +kernel

theorem earlier_assumption_and_later_life_proof_treat_a_shared_identifier_as_disputed :
    formalAlias.informationClaim.gaps.any (·.evidence == .disputed) = true ∧ formalAlias.returnClaim.established = false ∧
    informalAlias.informationClaim.gaps.any (·.evidence == .disputed) = true ∧ informalAlias.returnClaim.established = false := by decide +kernel

#print axioms actual_previous_death_and_later_survival_are_distinct_positive_inputs
#print axioms a_verified_actual_death_determines_aberration_even_without_separate_living_proof
#print axioms estate_asset_requires_a_fresh_scope_after_the_assumed_death_is_changed
#print axioms court_order_and_later_act_cannot_share_one_observed_event
#print axioms formal_and_informal_living_person_routes_keep_different_creditors_and_obligors
#print axioms earlier_assumption_and_later_life_proof_treat_a_shared_identifier_as_disputed

end GermanLegalLean.Verification.IndependentDeathDeclarationReliance
