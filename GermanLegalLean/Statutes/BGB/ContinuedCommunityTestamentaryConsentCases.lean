import GermanLegalLean.Statutes.BGB.ContinuedCommunityTestamentaryConsent
import GermanLegalLean.Statutes.BGB.ContinuedCommunityExclusionCases

namespace GermanLegalLean.BGB.ContinuedCommunityTestamentaryConsentCases

open FamilySupport ContinuedCommunityTestamentaryConsent
open ContinuedCommunityEntryCases (fixture)
open ContinuedCommunityExclusionCases (will)
open KinshipAndParentage (Event)

private def death := fixture.death
private def afterOpening := ConsentContext.fromOpening death
private def living : ConsentContext := {afterOpening with reviewedAt := 380}
private def advance : ConsentContext := {afterOpening with
  reviewedAt := 326
  prospectiveClauseLegallyIdentifiedForAdvanceConsent := .yes}
private def tooEarlyWithoutIdentification : ConsentContext := {advance with
  prospectiveClauseLegallyIdentifiedForAdvanceConsent := .unknown}
def clause (kind : WillKind) (subject : String) : IndividualClause := ⟨will,kind,subject,.yes⟩
def concerned := clause .reduceShare "Anteil des gemeinsamen Kindes C7"
def instrument (c : IndividualClause) : ConsentInstrument := {
  target := .willClause c.key
  purportedSpouse := death.survivor
  id := "Zustimmung L10"
  madeBy := .spousePersonally death.survivor
  statement := ⟨"Erklärungsakt Z51",320,.yes⟩
  form := .notarized ⟨"Zustimmung L10",death.survivor,"Erklärungsakt Z51",320,"Notarin B7","Notarielle Niederschrift R2",.yes⟩
  receivedOrOtherwiseEffective := .known 325
  legalReceptionForThisDeclarationAndRecipient := .yes
  consentSpouseHadRequiredCapacityAndRole := .yes}
def given (c : IndividualClause) : IndividualConsent := ⟨instrument c,.unknown,.unknown⟩
def individual (c : IndividualClause) : TestamentaryRoute := .individual (.documented (given c))
private def valid := given concerned
private def oral : IndividualConsent := {valid with instrument.form := .notNotarialAfterReview}
private def throughAgent : IndividualConsent := {valid with instrument.madeBy := .representative "Vertreter A4"}
private def transmitted : IndividualConsent := {valid with instrument.madeBy := .messenger "Notarbüro B1" .yes}
private def countsAsOwnNotClear : IndividualConsent := {valid with instrument.madeBy := .messenger "Notarbüro B1" .unknown}
private def foreign : IndividualConsent := given (clause .excludeDescendant "Anteil des gemeinsamen Kindes C7")
private def laterDeliveryOpen : IndividualConsent := {valid with instrument.receivedOrOtherwiseEffective := .known 420}
private def confirmedLate : IndividualConsent := {laterDeliveryOpen with approvalAfterDeathAppliesToThisClause := .yes}
private def impossibleDelivery : IndividualConsent := {valid with instrument.receivedOrOtherwiseEffective := .known 310}
private def lateWithdrawal : AttemptedWithdrawal :=
  ⟨valid.instrument.id,valid.instrument.target,death.survivor,⟨"Versuch des Widerrufs F4",360,.yes⟩,.yes,.unknown⟩
private def earlyWithdrawal : AttemptedWithdrawal := {lateWithdrawal with attempted.atTime := 322}
private def sameMarkWithdrawal : AttemptedWithdrawal := {lateWithdrawal with attempted.atTime := 325}

open TestamentaryDesignations (Will)
open TestamentaryDesignations.Execution (Facts)
open JointTestamentForms (JointInstrument JointHandwritten Countersignature)
open InheritanceAcceptance (Observed)

private def first : Will := ⟨⟨will.probateCase,"Die konkret genannte Klausel im gemeinsamen Testament",640,.yes⟩,
  will.document,death.whoDied,Observed.at 340⟩
private def second : Will := {first with testator := death.survivor,executed := Observed.at 355}
private def personal (w : Will) : Facts := ⟨w,.yes,.personal w.testator .yes⟩
private def capacity (w : Will) : TestamentaryCapacity.Assessment := ⟨w.id,w.testator,w.executed.time.getD 0,some 45,
  ⟨.noCoveredCauseAfterReview,.no,.no,.no,.no⟩⟩
private def instrumentByBoth : JointInstrument :=
  ⟨personal first,personal second,death.former.marriage.marriage,.spouses .yes,.yes⟩
private def autograph : HandwrittenTestament.Review := ⟨personal first,capacity first,.yes,.givenAndFamilyName .yes,.yes,
  ⟨.omitted,.no,.unknown,.unknown⟩,⟨.omitted,.no,.unknown,.unknown⟩⟩
private def countersignature (w : Will) : Countersignature := ⟨personal w,capacity w,.yes,.yes,.givenAndFamilyName .yes,.yes,
  ⟨.omitted,.no,.unknown,.unknown⟩,⟨.omitted,.no,.unknown,.unknown⟩⟩
private def handwritten : JointHandwritten := ⟨instrumentByBoth,.first,autograph,countersignature second⟩
private def properJoint : JointDisposition := ⟨.handwritten handwritten,concerned.key,.yes,.unknown⟩
private def secondAfterDeath : Will := {second with executed := Observed.at 425}
private def signedTooLate : JointHandwritten := {handwritten with
  joint.second := personal secondAfterDeath
  counter := countersignature secondAfterDeath}
private def lateJoint : JointDisposition := {properJoint with form := .handwritten signedTooLate}
private def unauthenticated : JointDisposition := {properJoint with jointlyDeclaredThisClause := .unknown}
private def openGuard (g : Guard) : Bool := !g.established && !g.established false

set_option maxRecDepth 58500
set_option maxHeartbeats 250000000

theorem consent_must_belong_to_the_correct_clause_notarial_document_and_other_spouse :
    (valid.sufficient concerned death).established ∧ (oral.sufficient concerned death).established false ∧
    (throughAgent.sufficient concerned death).established false ∧ (transmitted.sufficient concerned death).established ∧
    openGuard (countsAsOwnNotClear.sufficient concerned death) ∧ openGuard (foreign.sufficient concerned death) ∧
    openGuard (laterDeliveryOpen.sufficient concerned death) ∧ (confirmedLate.sufficient concerned death).established ∧
    ((impossibleDelivery.sufficient concerned death).gaps.any (·.evidence == .disputed)) :=
  by decide

theorem every_specified_disposition_needs_its_own_corresponding_participation :
    ([.excludeDescendant,.reduceShare,.depriveShare,.restrictShare,.transferDeprivedAmount,
       .takeoverByDescendant,.takeoverLandBySurvivor] : List WillKind).all (fun kind =>
      let c := clause kind "Konkret bezeichneter Anteil"
      ((individual c).formAndConsent c death).established &&
        ((TestamentaryRoute.individual (.noneAfterExaminingThisClause .yes)).formAndConsent c death).established false) :=
  by decide

theorem operative_consent_is_irrevocable_for_the_bound_later_event :
    (valid.irrevocable concerned living).established ∧ (valid.laterWithdrawalIneffective concerned living lateWithdrawal).established ∧
    (valid.laterWithdrawalIneffective concerned living earlyWithdrawal).established false ∧
    openGuard (valid.laterWithdrawalIneffective concerned living sameMarkWithdrawal) ∧
    (valid.laterWithdrawalIneffective concerned living {sameMarkWithdrawal with afterConsentWithinSameTick := .yes}).established :=
  by decide

theorem prospective_clause_can_be_examined_before_death_and_before_execution :
    (concerned.coveredAt living requiredSource).established ∧ (valid.operativeAt concerned advance).established ∧
    openGuard (valid.operativeAt concerned tooEarlyWithoutIdentification) ∧
    (valid.sufficient concerned {death with died := ⟨.no,none⟩}).established false ∧
    (properJoint.formedAt concerned living).established ∧ (properJoint.formedAt concerned {living with reviewedAt := 345}).established false :=
  by decide

theorem completed_handwritten_joint_will_is_an_independent_path_and_requires_its_own_fit :
    handwritten.sufficient.established ∧ properJoint.completion = some 355 ∧
    ((TestamentaryRoute.joint properJoint).formAndConsent concerned death).established ∧
    (lateJoint.sufficient concerned death).established false ∧ openGuard (unauthenticated.sufficient concerned death) ∧
    openGuard (properJoint.sufficient (clause .transferDeprivedAmount "Andere Zuwendung") death) :=
  by decide

private def demo (id story : String) (findings : List (Branch String)) : PackageCase :=
  ⟨"FGZT-" ++ id,story,findings,some death.assessedAt,[],[]⟩
private def rules (r : IndividualConsent) (withdrawal : Option AttemptedWithdrawal := none) :=
  (TestamentaryRoute.individual (.documented r)).rules concerned death withdrawal

def cases : List PackageCase := [
  demo "PERSOENLICHE-NOTARIELLE-ZUSTIMMUNG" "Der überlebende Ehegatte hat der konkret bezeichneten Einzelverfügung persönlich in notarieller Form zugestimmt."
    (rules valid),
  demo "VERTRETER-BOTE-UND-FORMMANGEL" "Die persönlich abgegebene Zustimmung kann übermittelt werden. Notarielle Beurkundung einer bloßen Vertretererklärung erfüllt die Voraussetzung ebenso wenig wie eine mündliche Erklärung."
    ([oral,throughAgent,transmitted,countsAsOwnNotClear].flatMap fun r => rules r),
  demo "FREMDE-KLAUSEL-SPAETER-ZUGANG-ODER-WIDERSPRUCH" "Zustimmung zu einer anderen Klausel und ein rechtlich noch ungeklärter später Zugang bleiben offen. Eine vor der Abgabe positiv datierte Entgegennahme erzeugt streitige Belege."
    ([foreign,laterDeliveryOpen,confirmedLate,impossibleDelivery].flatMap fun r => rules r),
  demo "WIDERRUF-NACH-WIRKSAMER-ZUSTIMMUNG" "Der nach wirksamer notarieller Erklärung belegte Widerrufsversuch bleibt erfolglos. Ein früherer Versuch oder ein nur auf dieselbe Marke datierter Vorgang wird gesondert beurteilt."
    (rules valid (some lateWithdrawal) ++ rules valid (some earlyWithdrawal) ++ rules valid (some sameMarkWithdrawal)),
  demo "LEBZEITIGE-ZUSTIMMUNG-UND-VORAB-FESTGELEGTE-KLAUSEL" "Die Wirksamkeit der Zustimmung und die Folgen eines Widerrufsversuchs werden bereits vor dem Erbfall geprüft. Bei vorgezogener Zustimmung gehört der rechtlich bestimmte Inhalt der erst später zu errichtenden Klausel zur Akte."
    (valid.lifeRules concerned living lateWithdrawal ++ valid.lifeRules concerned advance lateWithdrawal ++
      valid.lifeRules concerned tooEarlyWithoutIdentification lateWithdrawal),
  demo "GEMEINSCHAFTLICHES-TESTAMENT-MIT-EIGENHAENDIGER-MITUNTERZEICHNUNG" "Beide Ehegatten haben die Klausel im ordnungsgemäßen gemeinschaftlichen eigenhändigen Testament getragen. Eine erstmals nach dem Erbfall aufgebrachte Mitunterzeichnung scheidet aus."
    ([properJoint,lateJoint,unauthenticated].flatMap fun j => (TestamentaryRoute.joint j).rules concerned death),
  demo "EINZELKLAUSEL-OHNE-ERFORDERLICHE-ZUSTIMMUNG" "Die nach § 1516 notwendige Zustimmung ist ausdrücklich ausgeschlossen."
    ((TestamentaryRoute.individual (.noneAfterExaminingThisClause .yes)).rules concerned death)]

def package : Package := ⟨"continued-community-testamentary-consent","Persönliche Zustimmung und gemeinschaftliches Testament nach § 1516 BGB",cases⟩

end GermanLegalLean.BGB.ContinuedCommunityTestamentaryConsentCases
