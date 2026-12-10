import GermanLegalLean.Statutes.BGB.ContinuedCommunityEntry

namespace GermanLegalLean.BGB.ContinuedCommunityEntryCases

open FamilySupport MarriageContracts MarriageContractCare MarriageContractEffects
open CommunityAssetHoldings CommunityAssetAdministration CommunityLiquidation
open ContinuedCommunityEntry
open Std.Internal (mkRat)
open MarriageImpediments (Key)

private def spouses : Key := ⟨"Ehe Z74","Hanna Fuchs","Kai Bender"⟩
private def couple : Couple := ⟨spouses,150,730,.yes,.yes,.no⟩
private def contract : MarriageContracts.Contract :=
  ⟨spouses,"Ehevertrag T9",.known 150,730,.existing couple,.yes,.yes⟩
private def terms : Terms := ⟨contract.id,"Gütergemeinschaft H9",.yes,[.chooseCommunity],.yes⟩
private def record : JointRecording := ⟨contract.id,"Termin X7","Notarin D2","Urkunde H49",
  ⟨spouses.first,spouses.first,"Termin X7",.known 150,.yes⟩,⟨spouses.second,spouses.second,"Termin X7",.known 150,.yes⟩,.yes⟩
private def participates (person : String) : SpouseParticipation :=
  ⟨person,person,.personally,⟨some 44,.no,.no,.no,.no,.no⟩,.noneApplicable .yes⟩
private def agreement : OperativeAgreement := ⟨contract,terms,.jointNotarial record,participates spouses.first,participates spouses.second,
  .noRestrictiveReferrals .yes,.known 190,.yes,.yes,.yes⟩
private def former : Community := ⟨agreement,350,.yes⟩
private def death : DeathOfSpouse := ⟨former,640,spouses.first,spouses.second,"Nachlass A17",.known 410,.yes,.yes,.unknown⟩
private def common : Descendant := ⟨"Gemeinsames Kind C7",.yes,.yes,.unknown⟩
private def outside : Descendant := ⟨"Kind aus anderer Beziehung T7",.yes,.no,.unknown⟩
private def grandchild : Descendant := ⟨"Gemeinsames Enkelkind E3",.yes,.yes,.unknown⟩
private def commonOther : Descendant := ⟨"Zweites gemeinsames Kind C8",.yes,.yes,.yes⟩
private def alive (person : String) : IntestateSuccession.Person := ⟨person,{atFall := .living}⟩
private def stem (person : String) (children : List IntestateSuccession.Tree := []) : IntestateSuccession.Tree :=
  .line person .yes .yes children
private def family : IntestateSuccession.Family := {
  people := [alive common.person,alive outside.person,alive grandchild.person,alive death.survivor]
  legalRelationshipsReviewed := .yes
  descendants := ⟨[stem common.person [stem grandchild.person],stem outside.person],.yes⟩
  parents := {noEligibleSecondOrder := .yes}
  grandparents := {noEligibleThirdOrder := .yes} }
private def legalSpouse : IntestateSuccession.Spouse := {
  id := death.survivor,existingMarriageAtFall := .yes,divorceRequirements := .no,
  decedentEntitledToAnnulment := .no,separationOfProperty := .no,adjustmentUnder1371 := .noneEstablished}
private def ordinaryCalculation : IntestateSuccession.Facts := {
  context := ⟨"Ohne Fortsetzung","Eheliche Erbfolge ohne Fortsetzung der Gütergemeinschaft",death.whoDied,death.estateId,
    410,640,.yes,.yes,.yes⟩
  family
  spouse := some legalSpouse }
private def roster : DescendantRoster := ⟨[common,outside,grandchild],.computed ordinaryCalculation .yes,.yes⟩
private def continuationTerms : Terms := {terms with changes := [.chooseCommunity,.other "Fortsetzung nach dem ersten Todesfall"]}
private def continuationAgreement : OperativeAgreement := {agreement with terms := continuationTerms}
def fixture : ContinuationReview := ⟨death,.agreed continuationAgreement .yes .yes,roster⟩
private def withoutAgreement : ContinuationReview := {fixture with agreement := .none .yes}
private def scopeUnknown : ContinuationReview := {fixture with agreement := .agreed continuationAgreement .unknown .yes}
private def noCommon : ContinuationReview := {fixture with roster.candidates := [outside]}
private def duplicate : ContinuationReview := {fixture with roster.candidates := [common,common,outside]}
private def conflicting : ContinuationReview := {fixture with
  roster.candidates := [common,{common with legallyDescendsFromSurvivor := .no},outside]}
private def contraryLegalCall : ContinuationReview := {fixture with
  roster.candidates := [{common with separatelyEstablishedWouldBeCalledOnIntestacy := .no},outside]}
private def oneKnownDespiteConflict : ContinuationReview := {conflicting with
  roster.candidates := conflicting.roster.candidates ++ [commonOther]
  roster.file := .individuallyChecked}
private def noRefusal : Guard := fact eligibilitySource "Keine rechtlich wirksame Ablehnung dieser Fortsetzung ist belegt und die Akte ist vollständig geprüft" .no
private def unknownRefusal : Guard := gap eligibilitySource "Wirksamkeit einer Ablehnung dieser Fortsetzung ist im festgestellten Umfang geprüft"
private def openGuard (g : Guard) : Bool := !g.established && !g.established false

set_option maxRecDepth 47000
set_option maxHeartbeats 130000000

theorem ordinary_estate_includes_only_this_share_when_continuation_is_excluded :
    (withoutAgreement.ordinary unknownRefusal).established ∧
    (withoutAgreement.continued noRefusal).established false ∧
    (fixture.ordinary noRefusal).established false ∧
    (fixture.continued noRefusal).established ∧
    openGuard (fixture.ordinary unknownRefusal) ∧ openGuard (fixture.continued unknownRefusal) ∧
    ((({fixture with death.survivor := "Fremde Person"}).ordinary noRefusal).established false) := by
  decide

theorem computed_statutory_call_entitles_the_common_child_but_not_a_more_remote_grandchild :
    (fixture.individual common noRefusal).established ∧
    (fixture.individual grandchild noRefusal).established false ∧
    (fixture.individual outside noRefusal).established false ∧
    (noCommon.ordinary noRefusal).established ∧ openGuard scopeUnknown.initiallyProvided := by
  decide

theorem non_common_descendant_keeps_counterfactual_statutory_share_without_terminating_real_continuation :
    (fixture.ordinaryOutside outside noRefusal).established ∧
    (fixture.ordinaryOutside common noRefusal).established false ∧
    fixture.outsideIntestateShare outside noRefusal = some (mkRat 3 8) ∧
    fixture.outsideIntestateShare common noRefusal = none ∧
    (fixture.continued noRefusal).established := by
  decide

theorem repeated_records_are_merged_and_dispute_does_not_manufacture_the_ordinary_estate :
    (duplicate.continued noRefusal).established ∧
    openGuard (conflicting.continued noRefusal) ∧ openGuard (conflicting.ordinary noRefusal) ∧
    openGuard (contraryLegalCall.ordinary noRefusal) ∧
    ((contraryLegalCall.ordinary noRefusal).gaps.any (·.evidence == .disputed)) = true ∧
    (oneKnownDespiteConflict.continued noRefusal).established ∧
    (oneKnownDespiteConflict.individual commonOther noRefusal).established := by
  decide

private def demo (id story : String) (branches : List (Branch String)) : PackageCase :=
  ⟨"FGE-" ++ id,story,branches,some death.assessedAt,[],[]⟩

def cases : List PackageCase := [
  ⟨"FGE-PROSPEKTIVE-FORTSETZUNGSABREDE", "Beide Personen leben in einer Gütergemeinschaft und möchten die Fortsetzung für einen möglichen späteren Todesfall regeln.",
    [mayAgreeOnFutureContinuation former],some former.reviewedAt,[],[]⟩,
  demo "ANTEIL-OHNE-ABREDE-IM-NACHLASS" "Hanna stirbt in noch bestehender Ehe und Gütergemeinschaft. Für die Ehe ist keine Fortsetzungsabrede getroffen."
    (withoutAgreement.estateRules unknownRefusal),
  demo "FORTSETZUNG-MIT-GEMEINSAMEM-KIND" "Der Ehevertrag sieht Fortsetzung vor. Das gemeinsame Kind wäre beim Tod von Hanna gesetzlich berufen. Ein anderes Kind Hannas ist kein Kind von Kai."
    (fixture.estateRules noRefusal ++ fixture.participationRules common noRefusal),
  demo "ANDERES-KIND-BEHAELT-GESETZLICHEN-ANTEIL" "Der Stammbaum ergibt ohne Fortsetzung für Hannas Kind aus anderer Beziehung drei Achtel. Die Fortsetzung mit Kai und dem gemeinsamen Kind bleibt davon unberührt."
    (fixture.estateRules noRefusal ++ fixture.participationRules outside noRefusal),
  demo "NAEHERER-ABKOEMMLING-SCHLIESST-ENKELKIND-AUS" "Der gemeinsame nähere Abkömmling lebt. Das bezeichnete Enkelkind wäre aufgrund dieses Stamms nicht gesetzlich berufen."
    (fixture.participationRules grandchild noRefusal),
  demo "SACHUMFANG-DER-FORTSETZUNGSABREDE-OFFEN" "Der Ehevertrag ist eingesehen. Ob die Fortsetzungsklausel gerade die vorliegende Gütergemeinschaft betrifft, ist offen."
    (scopeUnknown.estateRules noRefusal),
  demo "ABREDE-OHNE-GEMEINSAM-BERUFENEN-ABKOEMMLING" "Der einzige in diesem Fall erschlossene Abkömmling der Verstorbenen stammt aus einer anderen Beziehung. Die Fortsetzungsklausel bleibt ohne berechtigten gemeinsamen Nachkommen."
    (noCommon.estateRules noRefusal),
  demo "DOPPELTES-IDENTISCHES-KIND" "Dasselbe gemeinsame Kind ist in zwei gleichlautenden Aktenzeilen erfasst."
    (duplicate.estateRules noRefusal ++ duplicate.participationRules common noRefusal),
  demo "WIDERSPRUCH-ABSTAMMUNG" "Zwei Aktenzeilen widersprechen sich zur Abstammung desselben Kindes vom überlebenden Ehegatten."
    (conflicting.estateRules noRefusal ++ conflicting.participationRules common noRefusal),
  demo "WIDERSPRUCH-BERUFUNGSBEFUND" "Das Rechenergebnis und eine gesonderte Feststellung widersprechen sich zur gesetzlichen Berufung des gemeinsamen Kindes."
    (contraryLegalCall.estateRules noRefusal),
  demo "ABLEHNUNGSSTAND-OFFEN" "Vertrag und gemeinsame gesetzliche Berufung sind belegt. Die Rechtswirkung einer etwaigen Ablehnung ist noch offen."
    (fixture.estateRules unknownRefusal)]

def package : Package :=
  ⟨"continued-community-entry","Nachlasszuordnung und Eintritt der fortgesetzten Gütergemeinschaft (§§ 1482–1483 BGB)",cases⟩

end GermanLegalLean.BGB.ContinuedCommunityEntryCases
