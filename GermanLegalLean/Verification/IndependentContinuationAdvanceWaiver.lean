import GermanLegalLean.Statutes.BGB.ContinuedCommunityAdvanceWaiver
import GermanLegalLean.Statutes.BGB.ContinuedCommunityAssets

namespace GermanLegalLean.Verification.IndependentContinuationAdvanceWaiver

open GermanLegalLean.BGB

open FamilySupport MarriageContracts MarriageContractCare MarriageContractEffects
open CommunityAssetHoldings CommunityJointManagement CommunityAssetAdministration CommunityLiquidation
open MarriageImpediments (Key)

set_option maxRecDepth 32000
set_option maxHeartbeats 55000000

private def spouses : Key := ⟨"Ehe X58", "Viola Stenzel", "Sven Krause"⟩
private def contract : MarriageContracts.Contract :=
  ⟨spouses,"Ehevertrag CH72",.known 80,880,.existing ⟨spouses,80,880,.yes,.yes,.no⟩,.yes,.yes⟩
private def party (who : String) : SpouseParticipation :=
  ⟨who,who,.personally,⟨some 50,.no,.no,.no,.no,.no⟩,.noneApplicable .yes⟩
private def appearance (who : String) : Appearance := ⟨who,who,"Gemeinsamer Termin K91",.known 80,.yes⟩
private def agreement : OperativeAgreement :=
  ⟨contract,⟨contract.id,"Vereinbarung einer Gütergemeinschaft",.yes,[.chooseCommunity],.yes⟩,
    .jointNotarial ⟨contract.id,"Gemeinsamer Termin K91","Notarin M57","Urkunde F24",appearance spouses.first,appearance spouses.second,.yes⟩,
    party spouses.first,party spouses.second,.noRestrictiveReferrals .yes,.known 120,.yes,.yes,.yes⟩
private def joint (atTime : Tick) : JointManagement :=
  ⟨⟨agreement,atTime,.yes⟩,.joint "Verwaltungsklausel K4" .yes⟩
private def priorCommunity : Community := (joint 335).community
open ContinuedCommunityEntry

private def lost : DeathOfSpouse := ⟨priorCommunity,426,spouses.first,spouses.second,"Nachlass N80",.known 369,.yes,.yes,.unknown⟩
private def continuation : ContinuationInstrument := .agreed agreement .yes .yes
private def common : Descendant := ⟨"Karim Stenzel",.yes,.yes,.yes⟩
private def onlyDecedent : Descendant := ⟨"Ben Stenzel",.yes,.no,.yes⟩
private def remote : Descendant := ⟨"Anja Stenzel",.yes,.yes,.unknown⟩
private def visuallyDuplicate : Descendant := {common with legallyDescendsFromSurvivor := .no}
private def otherCommon : Descendant := ⟨"Ein eigenständig belegtes gemeinsames Kind",.yes,.yes,.yes⟩
private def localRoster : DescendantRoster := ⟨[common,onlyDecedent],.individuallyChecked,.yes⟩
private def localReview : ContinuationReview := ⟨lost,continuation,localRoster⟩
private def namedLiving (id : String) : IntestateSuccession.Person := ⟨id,{atFall := .living}⟩
private def hypothetically : IntestateSuccession.Facts := {
  context := ⟨"Hypothetische Quote für dieselbe Gütergemeinschaft","Nachlass ohne die Fortsetzung",
    spouses.first,lost.estateId,369,426,.yes,.yes,.yes⟩
  family := {
    people := [namedLiving spouses.second,namedLiving common.person,namedLiving onlyDecedent.person,namedLiving remote.person]
    legalRelationshipsReviewed := .yes
    descendants := ⟨[.line common.person .yes .yes [.line remote.person .yes .yes []],
      .line onlyDecedent.person .yes .yes []],.yes⟩
  }
  spouse := some ⟨spouses.second,.yes,.no,.no,.no,.no,.no,.no,.noneEstablished,.unknown⟩
  spouseHistoryClosed := .yes
}
private def computedRoster : DescendantRoster := ⟨[common,onlyDecedent,remote],.computed hypothetically .yes,.yes⟩
private def reviewedWithLaw : ContinuationReview := ⟨lost,continuation,computedRoster⟩
private def openIssue (g : Guard) : Bool := !g.established && !g.established false
private def hasDispute (g : Guard) : Bool := g.gaps.any (·.evidence == .disputed)

open ContinuedCommunityRefusal ContinuedCommunityAssets
open InheritanceAcceptance (NominalPeriod)

private def timeFrame : CalendarLimit := ⟨381,413,.sixWeeks,.yes,.no,none,.unknown⟩
private def timeEvidence : RefusalClock :=
  ⟨contract.id,spouses.second,.known 373,.known 381,.no,.no,some 381,none,.yes,timeFrame⟩
private def refusal : RefusalReview := ⟨reviewedWithLaw,timeEvidence,.none .yes,.none .yes⟩
private def inForce : ActiveContinuation := ⟨refusal,.none .yes,"Fortgesetzte Masse V18",.yes⟩

open ContinuedCommunityAdvanceWaiver
open ContinuedCommunityTestamentaryConsent (ConsentInstrument DeclaringPerson)
open InheritanceWaiverFormation (TransactionKind)
open PerformanceBreach (Occurrence)

private def fullCapacity (person : String) (atTime : Tick) : InheritanceContractFormation.CapacityAt :=
  ⟨person,atTime,⟨some 52,.no,.no,.no,.no,.no⟩,.yes⟩

private def freshAgreement (label : String) (kind : InheritanceWaiverFormation.TransactionKind) (when : Tick)
    (opening : Option Occurrence) : InheritanceWaiverFormation.Review :=
  let caseFile : InheritanceWaiverFormation.Case :=
    ⟨"Unabhängige Prüfung zugunsten gemeinsamer Abkömmlinge",lost.estateId,spouses.first,lost.assessedAt,.yes,opening⟩
  let finalAct : Occurrence := ⟨label ++ " Abschluss",when,.yes⟩
  let firstAct : Occurrence := ⟨label ++ " Erklärung der Eheperson",when,.yes⟩
  let secondAct : Occurrence := ⟨label ++ " Erklärung des Abkömmlings",when,.yes⟩
  let key : InheritanceWaiverFormation.Key :=
    ⟨caseFile.id,caseFile.estate,caseFile.testator,common.person,label,.statutoryInheritance,kind,finalAct.name,when⟩
  let first : InheritanceWaiverFormation.Declaration :=
    ⟨key,spouses.first,.personal spouses.first .yes,firstAct,fullCapacity spouses.first when,.yes,none⟩
  let second : InheritanceWaiverFormation.Declaration :=
    ⟨key,common.person,.personal common.person .yes,secondAct,fullCapacity common.person when,.yes,none⟩
  let agreement : InheritanceWaiverFormation.Agreement :=
    ⟨caseFile,common.person,label,.statutoryInheritance,kind,finalAct,⟨first,first.capacity⟩,second,.yes,.yes⟩
  ⟨agreement,.notarial ⟨key,"Notar LK2",label ++ " Niederschrift",firstAct.name,secondAct.name,.yes,.yes,.yes,.yes,.yes,.yes⟩,
    some ⟨key,.descendant 1 .yes⟩⟩

private def drafting (label : String) (kind : InheritanceWaiverFormation.TransactionKind) (when : Tick)
    (prior : Option String) (opening : Option Occurrence) :=
  Waiver.mk (.existing (joint when).community) spouses.second
    (freshAgreement label kind when opening) "Anteil AS24 an der fortgesetzten Masse" prior .yes .yes .unknown .unknown

private def consentFor (w : Waiver) (declared : Tick) (speaker : DeclaringPerson) (permitted : Evidence) : WaiverConsent :=
  let label := "Separate notarielle Zustimmung zu " ++ w.key.contract
  let statement : Occurrence := ⟨label ++ " Erklärung",declared,.yes⟩
  let instrument : ConsentInstrument :=
    ⟨.waiverContract w.key,spouses.second,label,speaker,statement,
      .notarized ⟨label,spouses.second,statement.name,declared,"Notarin L33",label ++ " Niederschrift",.yes⟩,
      .known (declared + 2),.yes,.unknown,.yes⟩
  ⟨instrument,permitted,.unknown,.unknown⟩

private def originalBase : Waiver := drafting "Verzicht R82" .conclude 315 none none
private def originalConsent := consentFor originalBase 304 (.spousePersonally spouses.second) .unknown
private def original := {originalBase with consent := .found originalConsent}
private def forRepresentative (approved : Evidence) :=
  {originalBase with consent := .found (consentFor originalBase 304 (.representative "Bestellte Person M71") approved)}
private def confirmingChangeBase : Waiver := drafting "Aufhebung LW4" .cancel 350 (some original.key.contract) none
private def confirmingChange := {confirmingChangeBase with consent := .found (consentFor confirmingChangeBase 345 (.spousePersonally spouses.second) .unknown)}
private def legallyRescinded : Rescission := ⟨original,confirmingChange,.entireOriginalAgreement⟩
private def fromEarlierReview : Rescission :=
  {legallyRescinded with original.contract.contract.review.asOf := 325}
private def noOtherConsent := {legallyRescinded with change.consent := .found originalConsent}

private def choiceBeforeDeath : AtOpening :=
  ⟨original,inForce,.noneProvedAfterCompleteReview .yes,.express .yes,.noneAfterReview .yes,.unknown,.yes⟩
private def sameTick (knownOpening : Option Occurrence) : AtOpening :=
  let w := drafting "Verzicht R94 kurz vor dokumentiertem Tod" .conclude 369 none knownOpening
  {choiceBeforeDeath with
    waiver := {w with consent := .found (consentFor w 360 (.spousePersonally spouses.second) .unknown)}
    concludedBeforeOpeningWithinSameTick := .yes}
private def sameDeath : Occurrence := ⟨"Todesvorgang DF2 getrennt von Vertragsabschluss",369,.yes⟩

theorem specific_consent_does_not_use_section1516s_exclusion_of_representatives :
    original.effective.established ∧ original.consentIrrevocable.established ∧
    (forRepresentative .yes).effective.established ∧
    (forRepresentative .no).effective.established false ∧
    openIssue (forRepresentative .unknown).effective ∧
    ({original with consent := .noAfterReview .yes}.effective).established false ∧
    ({original with consent := .found {originalConsent with actual.form := .notNotarialAfterReview}}.effective).established false ∧
    ({original with contract.form := .documentaryWithoutNotarialAct}.effective).established false :=
  by decide

theorem opening_and_the_independently_notarized_rescission_follow_distinct_rules :
    choiceBeforeDeath.excludesShare.established ∧
    openIssue ({choiceBeforeDeath with purpose := .unknown}.excludesShare) ∧
    ({choiceBeforeDeath with purpose := .benefitsNamedPersonInDoubt spouses.second .yes .no}.excludesShare).established false ∧
    ({choiceBeforeDeath with purpose := .benefitsNamedPersonInDoubt spouses.second .yes .yes}.excludesShare).established ∧
    legallyRescinded.effective.established ∧ openIssue noOtherConsent.effective ∧
    ({choiceBeforeDeath with rescission := .found legallyRescinded .yes}.excludesShare).established false :=
  by decide

theorem consistent_death_records_maintain_expressly_established_order_within_the_tick :
    (sameTick none).excludesShare.established ∧
    (sameTick (some sameDeath)).excludesShare.established ∧
    openIssue ({sameTick (some sameDeath) with concludedBeforeOpeningWithinSameTick := .unknown}.excludesShare) ∧
    hasDispute ({sameTick (some sameDeath) with waiver.concludedBeforeConfirmedDeathWithinSameTick := .no}.excludesShare) ∧
    openIssue ({sameTick none with concludedBeforeOpeningWithinSameTick := .unknown}.excludesShare) :=
  by decide

theorem independent_review_times_preserve_the_earlier_waiver_and_the_later_rescission :
    legallyRescinded.effective.established ∧ fromEarlierReview.original.effective.established ∧
    (fromEarlierReview.change.matter rescissionSource).established ∧
    fromEarlierReview.effective.established ∧
    ({choiceBeforeDeath with rescission := .found fromEarlierReview .yes}.excludesShare).established false := by decide

#print axioms independent_review_times_preserve_the_earlier_waiver_and_the_later_rescission

#print axioms specific_consent_does_not_use_section1516s_exclusion_of_representatives
#print axioms opening_and_the_independently_notarized_rescission_follow_distinct_rules
#print axioms consistent_death_records_maintain_expressly_established_order_within_the_tick

end GermanLegalLean.Verification.IndependentContinuationAdvanceWaiver
