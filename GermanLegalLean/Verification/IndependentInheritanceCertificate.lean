import GermanLegalLean.Statutes.BGB.InheritanceCertificates

namespace GermanLegalLean.Verification.IndependentInheritanceCertificate

open GermanLegalLean GermanLegalLean.BGB
open InheritanceCertificates
open PerformanceBreach (Occurrence)
open Std.Internal (mkRat)

set_option maxRecDepth 4096
set_option maxHeartbeats 1300000

def event (id : String) (t : Tick) : Occurrence := ⟨id,t,.yes⟩

def estate : Estate := ⟨"Nachlassakte N-2353","Nachlass N","Nora","Nachlassgericht Nord",900,.yes,.yes⟩

def actualContext : IntestateSuccession.Context := ⟨estate.caseId,"Nora ist verstorben",estate.decedent,
  estate.estate,100,estate.asOf,.yes,.yes,.yes⟩

def half := mkRat 1 2

def mara : TrueHeir := ⟨actualContext,"Mara",half,.testamentary "Testament N" "hälftiges Erbe Mara" .yes⟩

def application : Application := ⟨estate,"Mara","Mara","§2353-Antrag M",event "Antrag M eingegangen" 120,
  .fractional half,.yes,.yes,.estate,.unknown⟩

def courtOrder : IssuanceDecision := ⟨estate.estate,estate.probateCourt,application.materialRequest,
  event "Beschluss dem M-Antrag stattzugeben" 141,.yes,.yes,.common .yes⟩

def review : ApplicationReview := ⟨application,mara,some courtOrder⟩

def certificate : Certificate := ⟨estate,"M-Fassung",event "M-Fassung an Mara erteilt" 156,"Mara",
  .inheritance [⟨"Mara",.fractional half⟩],.estate,[],.yes,.yes⟩

def issue : IssuedForApplication := ⟨certificate,application.materialRequest,courtOrder.ruling.name,.yes⟩

def opposed : ApplicationReview := {review with courtOrder := some {courtOrder with
  status := .inOpposition (event "Rechtskraft des §352e-Beschlusses" 170) .yes}}

def postFinal : IssuedForApplication := {issue with certificate := {certificate with
  issued := event "M-Fassung nach Rechtskraft tatsächlich erteilt" 181}}

theorem authority_and_execution_are_distinct :
    review.rightToCertificate.established = true ∧ review.fractionRecorded.established = true ∧
    review.readyToIssue.established = true ∧ (issue.fits review).established = true ∧
    opposed.readyToIssue.established = true ∧ (issue.fits opposed).established = false ∧
    (postFinal.fits opposed).established = true := by decide +kernel

def beforeDeath : ApplicationReview := ⟨{application with received := event "Früher Antrag" 60},mara,
  some {courtOrder with ruling := event "Früher Beschluss" 70}⟩

def beforeDeathIssue : IssuedForApplication := ⟨{certificate with issued := event "Frühere Erteilung" 80},
  application.materialRequest,"Früher Beschluss",.yes⟩

theorem confirmed_death_later_than_the_application_prevents_proper_issuance :
    mara.estate.fallAt = 100 ∧ beforeDeath.application.received.atTime = 60 ∧
    beforeDeathIssue.certificate.issued.atTime = 80 ∧
    beforeDeath.rightToCertificate.established false = true ∧ beforeDeath.readyToIssue.established false = true ∧
    (beforeDeathIssue.fits beforeDeath).established false = true := by decide +kernel

def family : IntestateSuccession.Facts := {
  context := actualContext
  family := {
    people := [⟨"Mara",{atFall := .living}⟩,⟨"Toni",{atFall := .living}⟩]
    legalRelationshipsReviewed := .yes
    descendants := ⟨[.line "Mara" .yes .yes [],.line "Toni" .yes .yes []],.yes⟩ }
  spouseHistoryClosed := .yes }

def theActualIntestateHeir : TrueHeir := {mara with basis := .ascertainedIntestacy family}

def requestedLine (omitShares : Bool) (person : String) : HeirLine :=
  ⟨person,if omitShares then .jointWithoutStatedShares else .fractional half⟩

def correctJoint (omitShares : Bool) : Application :=
  {application with requested := .joint [requestedLine omitShares "Mara",requestedLine omitShares "Toni"] omitShares .yes}

def wrongJoint (omitShares : Bool) : Application :=
  {application with requested := .joint [requestedLine omitShares "Mara",requestedLine omitShares "Alva"] omitShares .yes}

theorem known_wrong_coheir_is_disputed_for_a_joint_application :
    (family.shares.map (fun ss => ss.map (·.person))).map List.eraseDups = some ["Mara","Toni"] ∧
    ((correctJoint false).eligible theActualIntestateHeir).established = true ∧
    ((correctJoint true).eligible theActualIntestateHeir).established = true ∧
    ((wrongJoint false).eligible theActualIntestateHeir).gaps.any (·.evidence == .disputed) = true ∧
    ((wrongJoint true).eligible theActualIntestateHeir).gaps.any (·.evidence == .disputed) = true := by decide +kernel

def inaccurate : Certificate := {certificate with
  version := "Falsche Alleinerbschaft",contents := .inheritance [⟨"Mara",.sole⟩]}

def erroneous : ErrorReview := ⟨inaccurate.key,700,.incorrectShare mara⟩

def boundPossession (person : String) : Possession := ⟨inaccurate.key,person,estate.asOf,.yes⟩

def heldByAThird : HolderReview := ⟨inaccurate,erroneous,some (boundPossession "Behzad")⟩

def heldByMara : HolderReview := {heldByAThird with asOfPossession := some (boundPossession "Mara")}

def otherRecipient : Certificate := {inaccurate with issuedTo := "Anton"}

def noHolder : HolderReview := ⟨otherRecipient,erroneous,none⟩

theorem return_to_court_and_information_have_different_parties :
    (heldByAThird.trueHeirReturn mara).established = true ∧
    (noHolder.trueHeirInformation mara).established = true ∧
    (noHolder.trueHeirReturn mara).established = false ∧
    (heldByMara.trueHeirReturn mara).established false = true ∧
    (heldByAThird.trueHeirInformation mara).established false = true := by decide +kernel

def recalled : Collection := ⟨inaccurate.key,estate.probateCourt,event "Falsche Fassung eingezogen" 204,.yes⟩

def similarButForeign : Collection := {recalled with document := {inaccurate.key with version := "Andere Fassung"}}

def announced : PowerlessDeclaration := ⟨inaccurate.key,estate.probateCourt,event "§353-Beschluss" 210,
  event "§353-Bekanntmachung im Bundesanzeiger" 220,event "Ablauf des bestimmten Monats" 250,.yes,.yes,.yes,.yes⟩

def aliasPublication : PowerlessDeclaration := {announced with publication := event announced.decision.name 220}

def current (when : Tick) (life : LifeOfCertificate) : Guard := life.available inaccurate when powerlessSource

theorem same_certificate_separate_loss_dates :
    (current 173 (.collected recalled)).established = true ∧
    (current 204 (.collected recalled)).established false = true ∧
    (current 204 (.collected similarButForeign)).established = false ∧
    (current 204 (.collected similarButForeign)).established false = false ∧
    (current 221 (.publiclyDeclaredPowerless announced)).established = true ∧
    (current 249 (.publiclyDeclaredPowerless announced)).established = true ∧
    (current 250 (.publiclyDeclaredPowerless announced)).established false = true ∧
    (current 249 (.publiclyDeclaredPowerless aliasPublication)).gaps.any (·.evidence == .disputed) = true := by decide +kernel

def otherSuccessor : SubsequentHeir := ⟨estate.estate,estate.decedent,"Toni","Testament N","Nacherbeinsetzung T",.yes⟩
def unrelatedSuccessor : SubsequentHeir := {otherSuccessor with estate := "Nachlass eines Dritten"}
def successorPossessesIt : HolderReview := {heldByAThird with asOfPossession := some (boundPossession "Toni")}

theorem subsequent_heir_can_require_return_from_a_different_possessor :
    (heldByAThird.furtherReturn (.subsequentHeir otherSuccessor)).established = true ∧
    (heldByAThird.furtherReturn (.subsequentHeir unrelatedSuccessor)).established false = true ∧
    (successorPossessesIt.furtherReturn (.subsequentHeir otherSuccessor)).established false = true := by decide +kernel

#print axioms subsequent_heir_can_require_return_from_a_different_possessor
#print axioms authority_and_execution_are_distinct
#print axioms confirmed_death_later_than_the_application_prevents_proper_issuance
#print axioms known_wrong_coheir_is_disputed_for_a_joint_application
#print axioms return_to_court_and_information_have_different_parties
#print axioms same_certificate_separate_loss_dates

end GermanLegalLean.Verification.IndependentInheritanceCertificate
