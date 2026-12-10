import GermanLegalLean.Statutes.BGB.ContinuedCommunityAdvanceWaiver
import GermanLegalLean.Statutes.BGB.ContinuedCommunityDescendantExclusionCases

namespace GermanLegalLean.BGB.ContinuedCommunityAdvanceWaiverCases

open FamilySupport ContinuedCommunityAdvanceWaiver
open ContinuedCommunityDescendantExclusionCases (active excludedName benefitedName)
open ContinuedCommunityTestamentaryConsent (AttemptedWithdrawal ConsentInstrument DeclaringPerson)
open InheritanceWaiverFormation (Case Agreement Interest TransactionKind Key)
open InheritanceWaiverFormation.Examples (ownDeclaration makeReview)
open ContinuedCommunityAssets (ActiveContinuation)

private def d := active.review.death
private def futureEstate : Case := ⟨"Fortsetzungsakte V70",d.estateId,d.whoDied,640,.yes,
  some ⟨"Ursprünglicher Erbfall A17",410,.yes⟩⟩
private def signed (id : String) (whenMade : Tick) (kind : InheritanceWaiverFormation.TransactionKind) (estate : Case := futureEstate) : Agreement :=
  let key : Key := ⟨estate.id,estate.estate,estate.testator,excludedName,id,.statutoryInheritance,kind,id ++ " / Abschluss",whenMade⟩
  let first := ownDeclaration key estate.testator (id ++ " / Erklärung des Ehegatten") (whenMade - 12) 54
  let party := ownDeclaration key excludedName (id ++ " / Erklärung des gemeinsamen Kinds") (whenMade - 7) 25
  ⟨estate,excludedName,id,.statutoryInheritance,kind,⟨key.act,whenMade,.yes⟩,⟨first,first.capacity⟩,party,.yes,.yes⟩
private def desiredShare := "Gesamter möglicher Fortsetzungsanteil C7"
private def draft (id : String) (tick : Tick) (kind : InheritanceWaiverFormation.TransactionKind) (cancel : Option String := none) : Waiver := {
  community := .existing {d.former with reviewedAt := tick}
  otherSpouse := d.survivor
  contract := makeReview (signed id tick kind)
  share := desiredShare
  cancels := cancel
  concerningShareOfContinuationOccurringAtThisSpousesDeath := .yes
  legallyAlsoDescendsFromOtherSpouse := .yes
  consent := .unknown}
private def originalDraft := draft "Verzicht V2" 320 .conclude
private def cancellationDraft := draft "Aufhebung B7" 365 .cancel (some originalDraft.key.contract)
private def approves (r : Waiver) (tick : Tick) : ConsentInstrument := {
  target := .waiverContract r.key
  purportedSpouse := r.otherSpouse
  id := r.key.contract ++ " / Zustimmung \"1\""
  madeBy := .spousePersonally r.otherSpouse
  statement := ⟨r.key.contract ++ " / Abgabe Z",tick,.yes⟩
  form := .notarized ⟨r.key.contract ++ " / Zustimmung \"1\"",r.otherSpouse,r.key.contract ++ " / Abgabe Z",tick,
    "Notarin P8","Spezifische notarielle Zustimmungsurkunde des anderen Ehegatten",.yes⟩
  receivedOrOtherwiseEffective := .known (tick + 5)
  legalReceptionForThisDeclarationAndRecipient := .yes
  consentSpouseHadRequiredCapacityAndRole := .yes}
private def approved := approves originalDraft 328
private def removed := approves cancellationDraft 373
private def ordinary : Waiver := {originalDraft with consent := .found ⟨approved,.unknown,.unknown,.unknown⟩}
private def jointlyRelatedUnclear : Waiver := {ordinary with legallyAlsoDescendsFromOtherSpouse := .unknown}
private def authorityReview : ConsentInstrument := {approved with madeBy := .representative "Gesetzlich vollständig geprüfte Vertreterin"}
private def delegated : Waiver := {ordinary with consent := .found ⟨authorityReview,.yes,.unknown,.unknown⟩}
private def authorityUnknown : Waiver := {ordinary with consent := .found ⟨authorityReview,.unknown,.unknown,.unknown⟩}
private def orally : ConsentInstrument := {approved with form := .notNotarialAfterReview}
private def ineffectiveForm : Waiver := {ordinary with consent := .found ⟨orally,.unknown,.unknown,.unknown⟩}
private def cancelled : Waiver := {cancellationDraft with consent := .found ⟨removed,.unknown,.unknown,.unknown⟩}
private def wrongCancellation : Waiver := {cancellationDraft with consent := ordinary.consent}
private def rescinded : Rescission := ⟨ordinary,cancelled,.entireOriginalAgreement⟩
private def earlierIndependentlyVerified : Waiver := {ordinary with
  contract.contract.review.asOf := 339
  contract.contract.review.knownOpening := none}
private def historicalOriginalRescission : Rescission := {rescinded with original := earlierIndependentlyVerified}
private def wrongConsentAtRescission : Rescission := ⟨ordinary,wrongCancellation,.entireOriginalAgreement⟩
private def part : Rescission := {rescinded with proportionalExtent := .distinctPart "Rechtlich trennbarer Teil X5" .yes}

private def actual : AtOpening := ⟨ordinary,active,.noneProvedAfterCompleteReview .yes,.express .yes,.noneAfterReview .yes,.unknown,.yes⟩
private def undone := {actual with rescission := .found rescinded .yes}
private def partiallyUndone := {actual with rescission := .found part .yes}
private def benefitGiven := {actual with purpose := .benefitsNamedPersonInDoubt benefitedName .yes .yes}
private def benefitMissed := {actual with purpose := .benefitsNamedPersonInDoubt benefitedName .yes .no}
private def interpretationNotFinished := {actual with purpose := .benefitsNamedPersonInDoubt benefitedName .unknown .yes}
private def spouseBenefits := {actual with purpose := .benefitsOtherDescendantOrSpouseInDoubt d.survivor .yes .yes}
private def substituted := "Gemeinsam abstammende Nachfolgerin Y8"
private def extensionMatter : ActiveContinuation := {active with
  proceeding.continuation.roster.candidates := active.review.roster.candidates ++ [⟨substituted,.yes,.yes,.unknown⟩]}
private def withLaterCandidate : AtOpening := {actual with continued := extensionMatter}
private def extension : ExtendedDescendant := ⟨ordinary.key,substituted,desiredShare,.yes,.noContraryAgreementAfterReview⟩
private def excludedExtension : ExtendedDescendant := {extension with terms := .expresslyExcludes}
private def currentConsentLater : ConsentInstrument := {approved with receivedOrOtherwiseEffective := .known 430}
private def afterOpeningConsent : Waiver := {ordinary with consent := .found ⟨currentConsentLater,.unknown,.unknown,.unknown⟩}
private def sameMarkOriginal := draft "Verzicht am Todestag Q9" 410 .conclude
private def sameMark : Waiver := {sameMarkOriginal with consent := .found ⟨approves sameMarkOriginal 328,.unknown,.unknown,.unknown⟩}
private def determinedSameMark : AtOpening := {actual with
  waiver := sameMark
  concludedBeforeOpeningWithinSameTick := .yes}
private def uncertainSameMark : AtOpening := {determinedSameMark with concludedBeforeOpeningWithinSameTick := .unknown}
private def contradictorySameMark : AtOpening := {determinedSameMark with waiver.concludedBeforeConfirmedDeathWithinSameTick := .no}
private def withdrawn : AttemptedWithdrawal := ⟨approved.id,approved.target,d.survivor,
  ⟨"Späterer Widerrufsversuch D20",345,.yes⟩,.yes,.unknown⟩
private def openGuard (g : Guard) : Bool := !g.established && !g.established false

set_option maxRecDepth 72000
set_option maxHeartbeats 350000000

theorem prior_waiver_requires_actual_consent_with_its_own_form_and_lawful_representation_basis :
    ordinary.effective.established ∧ delegated.effective.established ∧
    openGuard authorityUnknown.effective ∧ ineffectiveForm.effective.established false ∧
    openGuard jointlyRelatedUnclear.effective ∧ (ordinary.laterWithdrawalIneffective withdrawn).established ∧
    (delegated.laterWithdrawalIneffective withdrawn).established :=
  by decide

theorem only_separately_consented_rescission_removes_concrete_waiver_at_opening :
    actual.excludesShare.established ∧ rescinded.effective.established ∧ openGuard wrongConsentAtRescission.effective ∧
    historicalOriginalRescission.effective.established ∧ earlierIndependentlyVerified.effective.established ∧
    undone.excludesShare.established false ∧ openGuard partiallyUndone.excludesShare ∧
    openGuard ({actual with waiver := afterOpeningConsent}.excludesShare) :=
  by decide

theorem known_opening_and_distinct_contract_can_share_a_tick_without_losing_proved_order :
    determinedSameMark.excludesShare.established ∧ openGuard uncertainSameMark.excludesShare ∧
    ({determinedSameMark with concludedBeforeOpeningWithinSameTick := .no}.excludesShare).established false ∧
    contradictorySameMark.excludesShare.gaps.any (·.evidence == .disputed) :=
  by decide

theorem attested_limited_benefit_and_defined_extension_do_not_create_an_unconditional_result :
    benefitGiven.excludesShare.established ∧ benefitMissed.excludesShare.established false ∧
    openGuard interpretationNotFinished.excludesShare ∧ spouseBenefits.excludesShare.established ∧
    (extension.excludes withLaterCandidate).established ∧ (excludedExtension.excludes withLaterCandidate).established false :=
  by decide

private def demo (id story : String) (findings : List (Branch String)) : PackageCase :=
  ⟨"FGVV-" ++ id,story,findings,some d.assessedAt,[],[]⟩

def cases : List PackageCase := [
  demo "VORWEGGENOMMENER-ANTEILSVERZICHT-MIT-NOTARIELLER-ZUSTIMMUNG" "Das gemeinsame Kind vereinbart zu Lebzeiten mit dem später zuerst verstorbenen Ehegatten den Verzicht auf den konkret bezeichneten Fortsetzungsanteil. Der andere Ehegatte stimmt wirksam zu. Der spätere Widerrufsversuch bleibt erfolglos."
    (ordinary.rules (some withdrawn) ++ actual.rules),
  demo "EIGENE-RECHTLICHE-VERTRETUNGSPRUEFUNG-UND-FORM" "Eine in dieser besonderen Konstellation rechtlich geprüfte Vertretererklärung kann die eigene Zustimmungsvoraussetzung erfüllen. Offen bleibt eine ungeklärte Vertretungsmacht. Eine nicht notariell beurkundete Zustimmung ist unwirksam."
    (delegated.rules ++ authorityUnknown.rules ++ ineffectiveForm.rules ++ jointlyRelatedUnclear.rules),
  demo "AUFHEBUNG-VERLANGT-EIGENE-ZUSTIMMUNG" "Der Aufhebungsvertrag verlangt eine neue zugeordnete Zustimmung. Die zu einer anderen Urkunde erklärte frühere Zustimmung genügt dafür nicht. Bei Teilaufhebung bleibt der beurteilte verbleibende Umfang gesondert zu klären."
    ([rescinded.rule,historicalOriginalRescission.rule,wrongConsentAtRescission.rule,part.rule] ++ undone.rules ++ partiallyUndone.rules ++
      {actual with waiver := afterOpeningConsent}.rules),
  demo "VERTRAGSSCHLUSS-UND-TOD-IN-GLEICHER-ZEITMARKE" "Der Vertragsschluss und der später eingetretene Tod können in derselben Zeitmarke dokumentiert sein. Erst die belegte Reihenfolge trägt die Fortsetzungsprüfung. Gegenläufige Angaben bleiben streitig."
    (determinedSameMark.rules ++ uncertainSameMark.rules ++ contradictorySameMark.rules),
  demo "ZWEIFEL-BEGUENSTIGTE-UND-ERSTRECKUNG" "Die nach ausreichender Auslegung einschlägige Begünstigungsregel wird nach dem tatsächlichen Eintritt der festgestellten Voraussetzungen geprüft. Die rechtlich geprüfte geänderte Abrede kann einen weiteren Abkömmling von der Erstreckung ausnehmen."
    (benefitGiven.rules ++ benefitMissed.rules ++ interpretationNotFinished.rules ++ spouseBenefits.rules ++
      withLaterCandidate.rules (some extension) ++ withLaterCandidate.rules (some excludedExtension))]

def package : Package := ⟨"continued-community-advance-waiver","Vorweggenommener Verzicht und seine Aufhebung nach § 1517 BGB",cases⟩

end GermanLegalLean.BGB.ContinuedCommunityAdvanceWaiverCases
