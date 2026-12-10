import GermanLegalLean.Statutes.BGB.EstateCommunity
import GermanLegalLean.Verification.IndependentInheritanceCertificateReliance

namespace GermanLegalLean.Verification.IndependentInheritanceCertificateCoheirs

open GermanLegalLean GermanLegalLean.BGB
open GermanLegalLean.Verification.IndependentInheritanceCertificateReliance (estate watch saleOfEntireThing onlyHalf reliance together)
open EstateCommunity

set_option maxRecDepth 4096
set_option maxHeartbeats 1400000

def actualContext : EstateInterimAdministration.Estate :=
  ⟨estate.caseId,"Zwei bekannte Miterben im ungeteilten Nachlass",estate.decedent,estate.estate,100,estate.asOf,.yes,.yes⟩

def member (person : String) : Member := ⟨person,.yes,100,900,.yes,.no,some ⟨1,2⟩,.yes⟩

def actual : Community := ⟨actualContext,[member "Anton",member "Berta"],.yes,.yes,.undividedThrough 900 .yes⟩

def sameEnsemble (authors : List String) : CollectiveActs.Facts := ⟨actual,
  ⟨watch.id,estate.estate,.yes⟩,⟨"Fremde Nebenforderung F",estate.estate,"Leila",.yes,.yes⟩,
  none,none,some ⟨watch.id,.at saleOfEntireThing.transaction.atTime,authors,.yes,.yes⟩,none⟩

def operated (facts : CollectiveActs.Facts) (value : Bool) : Bool := facts.findings.any fun r =>
  r.id == "joint-disposition-over-estate-item-observed" && r.guard.established value

theorem whole_article_sale_is_invalid_under_actual_ordinary_coheir_semantics :
    (actual.memberAt "Berta" 420 []).established = true ∧
    operated (sameEnsemble ["Anton","Berta"]) true = true ∧
    operated (sameEnsemble ["Anton"]) false = true ∧
    (reliance saleOfEntireThing onlyHalf).acquisition.established = false ∧ together.acquisition.established = true := by decide +kernel

#print axioms whole_article_sale_is_invalid_under_actual_ordinary_coheir_semantics

end GermanLegalLean.Verification.IndependentInheritanceCertificateCoheirs
