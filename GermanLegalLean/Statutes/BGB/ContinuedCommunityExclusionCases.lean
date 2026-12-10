import GermanLegalLean.Statutes.BGB.ContinuedCommunityExclusion
import GermanLegalLean.Statutes.BGB.ContinuedCommunityEntryCases
import GermanLegalLean.Statutes.BGB.ContinuedCommunityRefusal

namespace GermanLegalLean.BGB.ContinuedCommunityExclusionCases

open FamilySupport ContinuedCommunityExclusion
open ContinuedCommunityEntryCases (fixture)
open PerformanceBreach (Occurrence)
open Std.Time (PlainDate)

private def d := fixture.death
private def spouses := d.former.marriage
private def fileId := "Nachlassakte für Hanna N9"
private def willId := "Testament T2"
private def clause := "Anordnung Q8 gegen Fortsetzung"
private def execution : Occurrence := ⟨"Urkundenerrichtung U4",340,.yes⟩
def will : FamilyWill := ⟨spouses,d.former.agreement.contract.id,d.estateId,fileId,d.whoDied,willId,clause,execution,
  .anotherTestamentaryForm "Geprüftes notarielles Testament" willId d.whoDied execution.name execution.atTime .yes,.yes,.unknown⟩
private def assertion (ground : String) : Assertion := ⟨willId,clause,ground,"Nutznießer der konkreten Ausschließung A9",
  ⟨"Erhobene Einwendung E7",510,.yes⟩,.yes,.yes,.unknown⟩
private def stated (basis : ExclusionBasis) (ground : String) : SpecifiedGround :=
  ⟨basis,willId,clause,ground,.yes,.yes,.yes,some (assertion ground),.unknown⟩
private def doc (grounds : List SpecifiedGround) : ExclusionDocument := ⟨will,grounds,.yes,.yes,.yes⟩
private def consider (grounds : List SpecifiedGround) : ExclusionReview := ⟨fixture,.document (doc grounds)⟩
private def noRefusal := fact ContinuedCommunityRefusal.powerSource
  "Die Ablehnung der Fortsetzung ist in der geprüften Akte ausdrücklich ausgeschlossen" .no

open CompulsoryShareBasics (EligibleClaimant)
open CompulsoryShareDeprivation (Matter Conduct Maintenance Disposition GroundsStatement)

private def probate : IntestateSuccession.Context := ⟨fileId,"Konkreter ursprünglicher Erbfall",d.whoDied,d.estateId,410,640,.yes,.yes,.yes⟩
private def spouseFacts : IntestateSuccession.Facts := {
  context := probate
  family := {people := [⟨d.survivor,{atFall := .living}⟩]}
  spouse := some ⟨d.survivor,.yes,.no,.no,.no,.no,.no,.no,.noneEstablished,.unknown⟩
  spouseHistoryClosed := .yes}
private def spouse : EligibleClaimant := ⟨probate,⟨d.survivor,{atFall := .living}⟩,.survivingSpouse spouseFacts,.unknown,.no,.no⟩
private def matter : Matter := ⟨spouse,⟨"Tod der Eheperson D11",410,.yes⟩⟩
private def conduct : Conduct := ⟨spouse.key,⟨"Böswillige Verletzung der Unterhaltspflicht F91",295,.yes⟩,d.survivor,.yes⟩
private def maintenance : Maintenance := ⟨spouse.key,conduct.event.name,"Gesetzliche Unterhaltspflicht L5",d.whoDied,.yes,.yes,.yes⟩
private def declaration : CompulsoryShareDeprivation.Disposition :=
  ⟨spouse.key,d.whoDied,willId,clause,"Gesamte Fortsetzung",execution,will.form,.no⟩
private def groundsStatement : GroundsStatement := ⟨spouse.key,willId,clause,declaration.extent,execution.name,
  conduct.event.name,.yes,.unknown,.unknown⟩
private def supportiveDeprivation : DeprivationBasis := ⟨⟨⟨matter,declaration,.support conduct maintenance,groundsStatement,none⟩,
  .noForgiveness ⟨spouse.key,conduct.event.name,matter.opening.name,.yes⟩,.unknown⟩⟩
private def forfeiture : SpecifiedGround := stated (.spouseDeprivation supportiveDeprivation) conduct.event.name
private def certifiedForgiveness : CompulsoryShareForgiveness.Forgiveness :=
  ⟨spouse.key,conduct.event.name,d.whoDied,d.survivor,⟨"Festgestellte Verzeihung K2",370,.yes⟩,.yes⟩
private def forgiven : DeprivationBasis := {supportiveDeprivation with record.file := .forgiveness certifiedForgiveness}
private def forbiddenAfterForgiveness : SpecifiedGround := {forfeiture with basis := .spouseDeprivation forgiven}
private def unprovedAssertion : SpecifiedGround := {forfeiture with proof := some {(assertion conduct.event.name) with
  provedAsLegallyRequired := .unknown}}
private def erroneouslyNotNamed : SpecifiedGround := {forfeiture with adequatelyIdentifiedByTheClause := .no}
private def establishedWithoutInvocation : SpecifiedGround := {forfeiture with
  proof := none
  independentlyEstablishedForThisGroundAndClause := .yes}

open CommunityJointManagement (JointManagement)
open CommunityTerminationPowers (MaintenanceThreat)

private def joint : JointManagement := ⟨{d.former with reviewedAt := execution.atTime},.joint "Gemeinsame Verwaltung V6" .yes⟩
private def dangerId := "Gefährdeter Familienunterhalt B8"
private def danger : MaintenanceThreat := ⟨dangerId,d.survivor,"Familienunterhalt U9",.known 330,.yes,.yes,.yes⟩
private def jointRequest : CommunityJointTermination.PetitionReview := {
  management := joint
  application := dangerId
  applicant := d.whoDied
  other := d.survivor
  familySupport := some danger}
private def dueToDanger : SpecifiedGround := stated (.jointManagement jointRequest) dangerId
private def wrongHistory : CommunityJointTermination.PetitionReview := {jointRequest with
  management.community.reviewedAt := 355}
private def noRightAtExecution := stated (.jointManagement wrongHistory) dangerId

open AvoidanceGrounds (Moment)
open MarriageAnnulmentExclusions (GroundReview)
open MarriageAnnulmentProcedure (Petition)

private def marriageRight : GroundReview := ⟨⟨spouses,145,640,.yes,.yes⟩,"Rechtlicher Aufhebungsgrund W9",
  .personalForm,"",.yes,.yes⟩
private def petition : Petition := ⟨spouses,marriageRight.id,"Antrag A3","Hanna Fuchs","Zuständiges Familiengericht",
  ⟨PlainDate.ofYearMonthDayClip 1970 1 1,300⟩,.yes,.spouse .yes .no⟩
private def annulment : MarriagePetition := ⟨marriageRight,petition,.yes,.yes,.yes,.unknown,.unknown,.unknown⟩
private def dueToAnnulment (r : MarriagePetition) := stated (.marriageAnnulment r) marriageRight.id
private def announcement : MarriagePetition := {annulment with petition.specificallyFiledInThisAnnulmentProceeding := .no}
private def late : MarriagePetition := {annulment with petition.filed.second := 420}
private def unfamiliar : MarriagePetition := {annulment with petition.applicant := d.survivor}
private def afterWill : MarriagePetition := {annulment with petition.filed.second := 380}
private def beforeTodSameMark : MarriagePetition := {annulment with petition.filed.second := 410}
private def survivesReview : MarriagePetition := {afterWill with afterExecutionSatisfiesCorrespondingPrerequisites := .yes}

private def absent : ExclusionReview := ⟨fixture,.noneProvedAfterCompleteReview .yes⟩
private def ambiguous : ExclusionReview := ⟨fixture,.unknown⟩
private def madeByOther : ExclusionDocument := {doc [forfeiture] with will.maker := d.survivor}
private def poorForm : ExclusionDocument := {doc [dueToDanger] with will.form := .unknown}
private def openGuard (g : Guard) : Bool := !g.established && !g.established false

set_option maxRecDepth 49000
set_option maxHeartbeats 255000000

theorem already_existing_deprivation_power_does_not_require_an_actual_compulsory_share_deprivation :
    declaration.directDeprivationIsOrderedInThisClause = .no ∧ (consider [forfeiture]).effective.established ∧
    (consider [forbiddenAfterForgiveness]).effective.established false ∧
    (consider [erroneouslyNotNamed]).effective.established false ∧ openGuard (consider [unprovedAssertion]).effective :=
  by decide

theorem proof_burden_does_not_require_actual_proceedings_and_same_ground_contradiction_stays_open :
    openGuard (establishedWithoutInvocation.proofBurden will d) ∧ (consider [establishedWithoutInvocation]).effective.established ∧
    (consider [forfeiture,forfeiture]).effective.established ∧
    ((consider [forfeiture,erroneouslyNotNamed]).effective.gaps.any (·.evidence == .disputed)) ∧
    (consider [forfeiture,erroneouslyNotNamed,dueToDanger]).effective.established :=
  by decide

theorem community_dissolution_ground_can_support_exclusion_without_an_application_filed :
    jointRequest.maintenanceGround.established ∧ (consider [dueToDanger]).effective.established ∧
    openGuard (consider [noRightAtExecution]).effective ∧
    (consider [forbiddenAfterForgiveness,dueToDanger]).effective.established ∧ openGuard (poorForm.effective d) :=
  by decide

theorem marriage_annulment_needs_real_filing_by_or_for_the_testator_in_addition_to_entitlement :
    (consider [dueToAnnulment annulment]).effective.established ∧
    (consider [dueToAnnulment announcement]).effective.established false ∧
    (consider [dueToAnnulment unfamiliar]).effective.established false ∧
    (consider [dueToAnnulment late]).effective.established false ∧ openGuard (consider [dueToAnnulment beforeTodSameMark]).effective ∧
    openGuard (consider [dueToAnnulment afterWill]).effective ∧ (consider [dueToAnnulment survivesReview]).effective.established :=
  by decide

theorem only_an_effective_exclusion_switches_the_promised_continuation_to_the_section_1482_route :
    fixture.initiallyProvided.established ∧ (absent.continues noRefusal).established ∧
    absent.estateUnder1510.established false ∧ openGuard (ambiguous.continues noRefusal) ∧
    (consider [forfeiture]).entry.initiallyProvided.established ∧
    ((consider [forfeiture]).continues noRefusal).established false ∧
    (consider [forfeiture]).estateUnder1510.established ∧ (madeByOther.effective d).established false :=
  by decide

private def demo (id story : String) (rules : List (Branch String)) : PackageCase :=
  ⟨"FGTA-" ++ id,story,rules,some d.assessedAt,[],[]⟩

def cases : List PackageCase := [
  demo "PFLICHTTEILSENTZIEHUNGSRECHT-OHNE-TATSAECHLICHE-ENTZIEHUNG" "Der konkret belegte Pflichtteilsentziehungsgrund wird in dieser Klausel zur späteren Ausschließung der Gütergemeinschaft verwendet. Der Pflichtteil selbst wurde darin nicht entzogen."
    ((consider [forfeiture]).rules noRefusal),
  demo "VERZEIHUNG-UND-WEITERER-SELBSTAENDIGER-GRUND" "Der zuerst verstorbene Ehegatte hat das konkrete Verhalten verziehen. Dieselbe Klausel kann bei einem unabhängig und vollständig belegten Antragstatbestand gegen die Gütergemeinschaft trotzdem tragen."
    ((consider [forbiddenAfterForgiveness]).rules noRefusal ++ (consider [forbiddenAfterForgiveness,dueToDanger]).rules noRefusal),
  demo "BERECHTIGUNG-ZUR-AUFHEBUNG-DER-GUETERGEMEINSCHAFT" "Die Prüfung der Gefährdung des Familienunterhalts begründet das Recht zum Antrag auf Aufhebung. Eine tatsächliche Einreichung ist für diesen Zweig nicht erforderlich. Eine erst später passende Beurteilung genügt ohne weiteren Nachweis nicht."
    ((consider [dueToDanger]).rules noRefusal ++ (consider [noRightAtExecution]).rules noRefusal),
  demo "EHEAUFHEBUNG-MIT-UND-OHNE-EINGEGANGENEN-ANTRAG" "Im ersten Fall war die Eheperson berechtigt und hat den Antrag gestellt. Im zweiten Fall kam es trotz dieser Berechtigung zu keinem Zugang. Eingänge eines anderen Ehegatten oder nach dem Tod erfüllen die Voraussetzung ebenfalls nicht."
    ([annulment,announcement,unfamiliar,late].flatMap fun r => (consider [dueToAnnulment r]).rules noRefusal),
  demo "ANTRAG-NACH-ERRICHTUNG-ODER-MIT-GLEICHER-MARKE" "Ein späterer Antrag vor dem Ende erfüllt Satz 2 nur unter der geklärten entsprechenden Behandlung des Errichtungszeitpunkts. Bei gleicher Zeitmarke des Todes ist die rechtlich maßgebliche Reihenfolge offen."
    ([afterWill,survivesReview,beforeTodSameMark].flatMap fun r => (consider [dueToAnnulment r]).rules noRefusal),
  demo "ANGABE-FORM-ODER-BEWEIS-NICHT-GEKLAERT" "Die Grundangabe fehlt in einem Fall. In den beiden anderen Fällen ist die Form oder der dem beweisbelasteten Beteiligten zugeordnete Nachweis noch offen."
    ((consider [erroneouslyNotNamed]).rules noRefusal ++ (consider [unprovedAssertion]).rules noRefusal ++
      (⟨fixture,.document poorForm⟩ : ExclusionReview).rules noRefusal),
  demo "MATERIELLER-NACHWEIS-AUCH-OHNE-STREITIGE-GELTENDMACHUNG" "Die Tatsachen können bereits unabhängig von einer Geltendmachung festgestellt sein. Bei tatsächlich gegenläufigen Feststellungen zum selben Grund bleibt dieser streitig. Ein davon unabhängiger gesetzlicher Grund kann die Verfügung weiterhin tragen."
    ((consider [establishedWithoutInvocation]).rules noRefusal ++
      (consider [forfeiture,erroneouslyNotNamed]).rules noRefusal ++
      (consider [forfeiture,erroneouslyNotNamed,dueToDanger]).rules noRefusal),
  demo "GEWOEHNLICHER-NACHLASS-NUR-FUER-DEN-ANTEIL-DES-VERSTORBENEN" "Ohne die nachgewiesene Ausschließung würde genau diese Gemeinschaft fortgesetzt. Die wirksame Verfügung lässt allein den Anteil des zuerst Verstorbenen gemäß der gesetzlichen Verweisung in seinen Nachlass fallen."
    (absent.rules noRefusal ++ (consider [forfeiture]).rules noRefusal ++ ambiguous.rules noRefusal),
  demo "TESTAMENT-DES-UEBERLEBENDEN-TRIFFT-DIESEN-ERBFALL-NICHT" "Die vorhandene Verfügung stammt vom Ehegatten, der diesen Erbfall überlebt hat. Ihre Ausschließungswirkung für den eigenen Tod wird hier nicht geprüft."
    ((⟨fixture,.document madeByOther⟩ : ExclusionReview).rules noRefusal)]

def package : Package := ⟨"continued-community-exclusion","Letztwillige Ausschließung einer Fortsetzung nach §§ 1509 und 1510 BGB",cases⟩

end GermanLegalLean.BGB.ContinuedCommunityExclusionCases
