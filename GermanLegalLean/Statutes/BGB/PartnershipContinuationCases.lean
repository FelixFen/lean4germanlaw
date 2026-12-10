import GermanLegalLean.Statutes.BGB.PartnershipContinuation
import GermanLegalLean.Statutes.BGB.PartnershipDissolutionRegisterCases

namespace GermanLegalLean.BGB.PartnershipContinuationCases

open PartnershipDissolutionRegister (Dissolution FilingRecord)
open PartnershipDissolutionRegisterCases (company event entry termDissolution opened registerFiling)
open PartnershipManagement (Ballot BallotChoice)
open PartnershipQualifiedResolutions (Motion Regime MajorityReview Weight continuanceVoteSource)
open PartnershipDissolutionGrounds (GroundEvidence)
open PartnershipContinuation
open Obligations (Datum)

private def ballot (name : String) (choice : BallotChoice) : Ballot :=
  ⟨name,.yes,choice,.found (event s!"Abgegebene Stimme zur Fortsetzung {name}" 425),.yes,.unknown⟩

private def memberNames := ["Hafen GmbH","Boot GmbH","Ada","Clara"]

private def decision : Motion :=
  let ref := company.formation.ref
  ⟨⟨ref,"Fortsetzungsantrag F3",event "Tatsächlich gefasster Beschluss zu F3" 430,⟨ref,430,memberNames,.yes⟩,
    [ballot "Hafen GmbH" .yes,ballot "Boot GmbH" .yes,ballot "Ada" .yes,ballot "Clara" .no],.yes⟩,.continuation,.yes⟩

private def weights : List Weight := memberNames.map (fun name => ⟨name,s!"Abgegebene Stimme zur Fortsetzung {name}",1,.yes⟩)

private def majority : MajorityReview := ⟨⟨company.formation.ref,decision.vote.motion,company.formation.founded,"Mehrheitsklausel § 13 G9",.yes,.unknown,.unknown⟩,weights,.yes,.yes,[]⟩

private def dated : Review := ⟨termDissolution,decision,.majority majority,[],
  [.byContinuationVote termDissolution.key decision.vote.motion .yes],.yes,.yes,.unknown⟩

private def liquidationDissolution : Review := {dated with dissolution := opened,grounds := [
  .independent opened.key (event "Einstellung desselben Verfahrens 5 IN 49" 360) (.insolvencyEnded "Insolvenzgericht Hafen" "5 IN 49") .yes .unknown .unknown]}

private def additionalPurpose : GroundEvidence := .purposeImpossible ⟨⟨company.formation.ref,event "Einziger alter Zweck rechtlich unmöglich" 250,.unknown⟩,
  "Betrieb genau dieses Bootshauses",.yes,.no,.yes⟩

private def twoGrounds : Review := {dated with relevantFurtherGrounds := [⟨.externalFacts additionalPurpose,.yes⟩]}

private def removedBoth : Review := {twoGrounds with grounds := twoGrounds.grounds ++ [
  .independent additionalPurpose.key (event "Wirksame Vereinbarung des neuen Zwecks" 413)
    (.newBusinessPurpose "Lagerbetrieb im unbeschädigten Hafenhaus") .yes .unknown .unknown]}

private def jointPurposeDecision : Review := {twoGrounds with grounds := twoGrounds.grounds ++ [
  Removal.withNewPurposeInContinuation additionalPurpose.key decision.vote.motion decision.vote.adopted.name
    "Wartung eines anderen rechtlich zugeordneten Bootshauses" .yes]}

private def prior : PriorRegistration := .recorded (entry 110) .yes .unknown

private def registeredLater : PriorRegistration := .recorded (entry 300) .no .unknown

private def recordedApplication (r : Review) : FilingRecord :=
  registerFiling "A F3" 460 r.filingScope memberNames

private def conflictingApplication : FilingRecord :=
  let a := recordedApplication dated
  match a.participations with
  | [] => a
  | first :: _ => {a with participations := {first with legallyActsForPartyHere := .no} :: a.participations}

private def tooFew : Review := {dated with continuation.vote.ballots := decision.vote.ballots.map fun b =>
  if b.member == "Ada" then {b with choice := .no} else b}

private def reviewCase (name description : String) (r : Review) (p : PriorRegistration)
    (application : Datum FilingRecord := .unknown) : PackageCase :=
  let scope := r.dissolution.company.formation.ref.company ++ " · " ++ r.dissolution.key.event ++ " · " ++ r.continuation.vote.motion
  let tally := match r.vote with
    | .majority v => v.meetsStatutoryMinimum r.continuation r.dissolution.company .continuation
    | _ => Guard.bottom
  let real := application.checked "Tatsächliche Fortsetzungsanmeldung der überprüften Gesellschaft" [filingSource] (r.filed p)
  let duty := r.filingOwed p
  ⟨"V734-" ++ name,description,[
    ⟨"734-originally-operative-grounds-are-removed",[continuationSource],scope,
      "Alle für die konkret geprüfte Fortsetzung relevanten Auflösungsgründe sind zugeordnet beseitigt oder können durch diesen Beschluss beseitigt werden.",r.cleared,none⟩,
    ⟨"734-actual-continuation-resolution-restores-the-company",[continuationSource],scope,
      "Der auf Fortsetzung gerichtete rechtswirksame Beschluss setzt die noch nicht vollbeendete Gesellschaft zum festgestellten Zeitpunkt fort.",r.continued,r.continuedAt⟩,
    ⟨"734-majority-is-at-least-75-percent-of-effective-votes-cast",[continuanceVoteSource],scope,
      "Unter der konkret festgestellten gesellschaftsvertraglichen Mehrheitsregel erreicht die Fortsetzungsentscheidung mindestens drei Viertel der abgegebenen Stimmen.",
      tally,if tally.established then some r.continuation.vote.adopted.atTime else none⟩,
    ⟨"734-all-partners-must-file-if-registered-prior-to-dissolution",[filingSource],scope,
      "Sämtliche Gesellschafter haben diese Fortsetzung zur Eintragung in das Gesellschaftsregister anzumelden.",duty,if duty.established then r.continuedAt else none⟩,
    ⟨"734-continuation-was-filed-by-the-required-partners",[filingSource],scope,
      "Die konkrete Fortsetzungsanmeldung ist beim betroffenen Register mit der nötigen Mitwirkung tatsächlich eingegangen.",real,
      if real.established then application.value?.map (·.act.atTime) else none⟩
  ],some r.dissolution.company.formation.asOf,[],[
    "Zeit des wirksamen ursprünglichen Vorgangs, Art der konkreten Fortsetzungsentscheidung, rechtliche Beseitigung der Gründe und historischer Registerstatus haben eigene Belege."]⟩

set_option maxRecDepth 19000
set_option maxHeartbeats 1700000

theorem continuation_binds_the_vote_to_the_original_reason_and_retained_company :
    dated.continuedAt = some 430 ∧
    ({dated with stillExistsInLiquidationAtTheDecision := .no}.continued).established false = true ∧
    ({dated with grounds := []}.continued).established false = false ∧
    ({dated with grounds := [.byContinuationVote opened.key decision.vote.motion .yes]}.continued).established = false := by decide +kernel

theorem independently_removed_insolvency_is_bound_to_its_original_exact_proceeding :
    liquidationDissolution.continuedAt = some 430 ∧
    ({liquidationDissolution with grounds := [
      .independent opened.key (event "Wirksame Einstellung anderer Insolvenz" 360) (.insolvencyEnded "Insolvenzgericht Hafen" "Fremde 100") .yes .unknown .unknown]}.continued).established false = true ∧
    ({liquidationDissolution with grounds := [
      .independent opened.key (event "Zu spät eingestelltes Verfahren" 460) (.insolvencyEnded "Insolvenzgericht Hafen" "5 IN 49") .yes .unknown .unknown]}.continued).established false = true := by decide +kernel

theorem each_applicable_original_reason_requires_a_removal_with_its_own_key :
    twoGrounds.continued.established = false ∧ twoGrounds.continued.established false = false ∧
    removedBoth.continuedAt = some 430 := by decide +kernel

theorem lawful_combined_decision_can_change_the_purpose_and_continue_under_one_event :
    jointPurposeDecision.continuedAt = some 430 ∧
    ({jointPurposeDecision with grounds := twoGrounds.grounds ++ [
      Removal.withNewPurposeInContinuation additionalPurpose.key decision.vote.motion "Fremdes Beschlussereignis" "Neuer Zweck" .yes]}.continued).established false = true ∧
    ({jointPurposeDecision with grounds := twoGrounds.grounds ++ [
      Removal.withNewPurposeInContinuation additionalPurpose.key decision.vote.motion decision.vote.adopted.name "Neuer Zweck" .unknown]}.continued).established false = false := by decide +kernel

theorem valid_continuation_requires_three_quarters_under_the_applicable_contract_rule :
    (majority.meetsStatutoryMinimum dated.continuation company .continuation).established = true ∧
    (majority.meetsStatutoryMinimum tooFew.continuation company .continuation).established false = true ∧
    tooFew.continued.established false = true := by decide +kernel

theorem earlier_registration_and_actual_filing_remain_separate_from_continuation :
    dated.continuedAt = some 430 ∧
    (dated.filingOwed prior).established = true ∧
    (dated.filed prior (recordedApplication dated)).established = true ∧
    (dated.filingOwed registeredLater).established false = true ∧
    (dated.filingOwed .unknown).established false = false ∧
    (dated.filed prior (recordedApplication liquidationDissolution)).established false = true := by decide +kernel

theorem dispute_about_an_identical_registration_act_leaves_valid_continuation_intact :
    dated.continuedAt = some 430 ∧
    (dated.filed prior conflictingApplication).established = false ∧
    (dated.filed prior conflictingApplication).established false = false ∧
    (dated.filed prior conflictingApplication).premises.any (fun p => p.evidence == Evidence.disputed) = true := by decide +kernel

def package : Package := ⟨"partnership-continuation","Fortsetzung der aufgelösten GbR",[
  reviewCase "durch-beschluss-nach-zeitablauf" "Der wirksame Gesellschaftsbeschluss beseitigt den vertraglichen Fristablauf und setzt dieselbe Gesellschaft fort." dated prior (.found (recordedApplication dated)),
  reviewCase "schon-vollbeendet" "Die geprüfte Gesellschaft war vor dem Beschluss bereits vollbeendet." {dated with stillExistsInLiquidationAtTheDecision := .no} prior,
  reviewCase "fremde-aufloesung-anvisiert" "Die Beseitigung soll einen anderen Auflösungsgrund desselben Unternehmens betreffen. Der wirkliche Vertragsfristablauf bleibt offen." {dated with grounds := [.byContinuationVote opened.key decision.vote.motion .yes]} prior,
  reviewCase "insolvenzverfahren-eingestellt" "Die im konkreten Verfahren wirksame Einstellung tritt vor der rechtlich geprüften Fortsetzungsentscheidung ein." liquidationDissolution prior,
  reviewCase "anderes-insolvenzverfahren-eingestellt" "Die Einstellung betrifft trotz behaupteter Zuordnung ein anderes gerichtliches Verfahren." {liquidationDissolution with grounds := [
    .independent opened.key (event "Einstellung eines anderen Verfahrens" 360) (.insolvencyEnded "Insolvenzgericht Hafen" "Fremde 100") .yes .unknown .unknown]} prior,
  reviewCase "insolvenz-erst-spaeter-beseitigt" "Die genau zugeordnete Einstellungsentscheidung wirkt erst nach dem Fortsetzungsbeschluss." {liquidationDissolution with grounds := [
    .independent opened.key (event "Zu späte Einstellung" 460) (.insolvencyEnded "Insolvenzgericht Hafen" "5 IN 49") .yes .unknown .unknown]} prior,
  reviewCase "zweiter-grund-noch-offen" "Der Fortsetzungsbeschluss könnte den Fristablauf beseitigen. Ein weiterer im Fall wirksamer Auflösungsgrund bleibt ungeklärt." twoGrounds prior,
  reviewCase "beide-gruende-beseitigt" "Der Zeitablauf wird durch den Beschluss beseitigt. Gegenüber dem zweiten Grund gilt schon ein rechtlich wirksam festgelegter neuer Zweck." removedBoth prior,
  reviewCase "neuer-zweck-und-fortsetzung-in-derselben-entscheidung" "Die Beschlussakte weist die wirksame Neufestlegung des Zwecks und die Fortsetzung in genau derselben Entscheidung aus." jointPurposeDecision prior,
  reviewCase "dieselbe-mitwirkung-streitig" "Dieselbe Mitwirkung an der Anmeldung ist gegensätzlich beurteilt. Die materielle Fortsetzung bleibt nachgewiesen." dated prior (.found conflictingApplication),
  reviewCase "quote-nicht-erreicht" "Die vier gültig abgegebenen Stimmen enthalten nur zwei Ja-Stimmen." tooFew prior,
  reviewCase "register-nach-aufloesung" "Der erste Registereintrag erfolgt erst nach der früheren Auflösung. Die materielle Fortsetzung kann dagegen geprüft werden." dated registeredLater,
  reviewCase "historischer-registerstand-offen" "Die Wirksamkeit der Fortsetzung ist belegt. Der tatsächliche Registerbestand unmittelbar vor der Auflösung ist offen." dated .unknown,
  reviewCase "vorgelegte-anmeldung-andere-aufloesung" "Die vorgelegte Fortsetzungsanmeldung bezieht sich auf einen anderen Wirksamkeitsgrund. Die eigentliche konkrete Anmeldepflicht bleibt bestehen." dated prior (.found (recordedApplication liquidationDissolution))
]⟩

end GermanLegalLean.BGB.PartnershipContinuationCases
