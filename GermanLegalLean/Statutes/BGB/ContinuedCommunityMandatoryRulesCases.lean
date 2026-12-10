import GermanLegalLean.Statutes.BGB.ContinuedCommunityMandatoryRules
import GermanLegalLean.Statutes.BGB.ContinuedCommunityShareOrdersCases
import GermanLegalLean.Statutes.BGB.ContinuedCommunityEntryCases

namespace GermanLegalLean.BGB.ContinuedCommunityMandatoryRulesCases

open FamilySupport ContinuedCommunityMandatoryRules ContinuedCommunityShareOrders MarriageContracts MarriageContractEffects
open ContinuedCommunityShareOrdersCases (target)
open ContinuedCommunityEntryCases (fixture)
open ContinuedCommunityEntry (ContinuationReview)
open ContinuedCommunityDescendantExclusionCases (active)
open ContinuedCommunityTestamentaryConsent (IndividualConsentRecord)
open ContinuedCommunityTestamentaryConsentCases (clause)
open ContinuedCommunityDescendantExclusionCases (matter)
open ContinuedCommunityTestamentaryTakeover (Order takeoverSubject)
open Std.Internal (mkRat)

private def death := fixture.death
private def affected : ShareTarget := target .reduceShare
private def reduction : Reduction := ⟨affected,.unknown,.fraction (mkRat 1 4)⟩
private def q : LegalQuestion := ⟨death.former.marriage,death.former.agreement.contract.id,active.continuedPool,
  affected.interest.share,"Mindestanteil bei letztwilliger Herabsetzung",560,"bgb-gii-xml-20261202-215508","Gepinnte gesetzliche Halbgrenze"⟩
private def grounds : Arrangement := ⟨death,q,.testamentary affected.matter.clause.will,.yes,.afterOpening⟩
private def reference (r : Arrangement) : ComparedRule := ⟨r.question,r.instrument.identifier,r.instrument.provision,.yes⟩
private def againstHalving : Review := ⟨grounds,reference grounds,.retainedBelowHalf reduction⟩
private def contrastValid : Review := {againstHalving with disagreement := .retainedBelowHalf {reduction with retained := .fraction (mkRat 1 2)}}
private def valuationPending : Review := {againstHalving with disagreement := .retainedBelowHalf {reduction with retained := .fixedCents 3800}}
private def irrelevantClock : Review := {againstHalving with rule.exactQuestion.operationAt := 565}
private def unrelatedOldStand : Review := {againstHalving with rule.exactQuestion.normSet := "Historische Fassung"}
private def withoutConsent : Review := ⟨grounds,reference grounds,
  .individualClauseLacksRequiredConsent affected.matter.clause (.noneAfterExaminingThisClause .yes)⟩
private def consentUnconfirmed : Review := {withoutConsent with disagreement := .individualClauseLacksRequiredConsent affected.matter.clause .unknown}
private def contract : OtherContract := ⟨death.former.marriage,"Vertrag über Fortsetzungsbedingungen F92","Anordnung T30",
  ⟨"Abschluss F92",370,.yes⟩,.yes,.yes⟩
private def otherQuestion : LegalQuestion := {q with object := "Ausgehandelter Anspruch K84",issue := "Identisch bezogener Schutz aus gesetzlicher Verfügung"}
private def throughOtherContract : Arrangement := ⟨death,otherQuestion,.otherContract contract,.yes,.afterOpening⟩
private def otherRule : OtherMandatoryRule := ⟨1483,ContinuedCommunityEntry.eligibilitySource,
  "Beteiligung der konkret erfassten gemeinschaftlichen Abkömmlinge",.yes,.yes,.yes⟩
private def unsupportedPast : OtherMandatoryRule := {otherRule with paragraph := 1508}
private def fakePin : OtherMandatoryRule := {otherRule with sourceId := "bgb.1483.99.1.erfundene-regel"}
private def permittedInThisScope : OtherMandatoryRule := {otherRule with noPermittedDepartureInThisConcreteScope := .no}
private def subjectUnclear : OtherMandatoryRule := {otherRule with consequencesLegallyIncompatible := .unknown}
private def distinctEffect (r : OtherMandatoryRule) : Review := ⟨throughOtherContract,reference throughOtherContract,.other r⟩
private def beforeDeath : Arrangement := {throughOtherContract with
  former.assessedAt := 380
  former.died := ⟨.no,none⟩
  question.operationAt := 380
  applicationTime := .assessedWhileBothLive {death.former with reviewedAt := 380} .yes .unknown}
private def stillLiving : Review := ⟨beforeDeath,reference beforeDeath,.other otherRule⟩
private def unresolvedProspect : ApplicationTime :=
  .assessedWhileBothLive {death.former with reviewedAt := 380} .unknown .unknown
private def withoutFutureQuestion : Review := {stillLiving with arrangement.applicationTime := unresolvedProspect}

private def farmName := "Landgut J8"
private def farmClause := clause .takeoverByDescendant (takeoverSubject farmName affected.interest.person)
private def farmOrder : Order := {
  matter := matter farmClause
  distribution := affected.settlement
  designated := .descendant affected.interest
  object := .item farmName .property .yes
  term := .farm ⟨farmClause.key,farmName,.expresslyAtSetPrice 90000,
    ⟨active.continuedPool,farmName,560,some 9500,.yes,some 95000,.yes⟩,.yes,.yes,.yes⟩
  personNamedInThisTakeoverClause := affected.interest.person
  rightRefersToThisSpecificObjectInThisPartition := .yes}
private def farmQuestion : LegalQuestion := {q with object := farmName,issue := "Ertragswertgrenze der konkreten Übernahme"}
private def underpricedFarm : Arrangement := ⟨death,farmQuestion,.testamentary farmClause.will,.yes,.afterOpening⟩
private def farmConflict : Review := ⟨underpricedFarm,reference underpricedFarm,.farmPriceBelowEarnings farmOrder⟩

private def oldForm := death.former.agreement
private def amendments (signed effect : Tick) : OperativeAgreement :=
  let contract := oldForm.contract
  let people := contract.marriage
  let timing := MarriageTiming.existing ⟨people,signed,contract.asOf,.yes,.yes,.no⟩
  let formActor := fun person => (⟨person,person,"Termin neuer Ehevertrag B43",.known signed,.yes⟩ : Appearance)
  let contractId := "Aufhebender Ehevertrag A56"
  let notarized : JointRecording := ⟨contractId,"Termin neuer Ehevertrag B43","Notarin G3","Urkunde Z8",
    formActor people.first,formActor people.second,.yes⟩
  {oldForm with
  contract := {contract with id := contractId,signed := .known signed,timing := timing}
  terms := ⟨contractId,"Aufhebung der bestimmten Fortsetzungsabrede",.yes,[.other "Nur Aufhebung der Fortsetzungsabrede"],.yes⟩
  begins := .known effect
  form := .jointNotarial notarized}
private def timely : RevokingAgreement := ⟨death.former,fixture.agreement,amendments 345 346,oldForm.contract.id,
  "Änderung der Fortsetzungszusage R5",390,.yes,.yes,.unknown,.unknown⟩
private def oral : RevokingAgreement := {timely with amendment.form := .unknown}
private def differentOriginal : RevokingAgreement := {timely with originalInstrumentId := "Anderer Fortsetzungsvertrag"}
private def afterDeathMark : RevokingAgreement := {timely with amendment := amendments 399 420,examinedAt := 450}
private def sameDeathMark : RevokingAgreement := {timely with amendment := amendments 399 410,examinedAt := 410}
private def deadBeforeActualAgreement : RevokingAgreement := {timely with thePartiesStillMarriedAtTheChange := .no}
private def revocationQuestion : LegalQuestion := {q with object := timely.originalInstrumentId,operationAt := 346,issue := "Rechtzeitige Beseitigung der Fortsetzungsabrede"}
private def revoked : Arrangement := ⟨death,revocationQuestion,.maritalContract timely.amendment timely.relevantClause,.yes,.afterOpening⟩
private def allegation : Review := ⟨revoked,reference revoked,.other otherRule⟩
private def openGuard (g : Guard) : Bool := !g.established && !g.established false

set_option maxRecDepth 66000
set_option maxHeartbeats 350000000

theorem concrete_half_floor_and_consent_conflict_are_scope_sensitive :
    againstHalving.forbidden.established ∧ contrastValid.forbidden.established false ∧
    openGuard valuationPending.forbidden ∧ openGuard irrelevantClock.forbidden ∧
    openGuard unrelatedOldStand.forbidden ∧ withoutConsent.forbidden.established ∧ openGuard consentUnconfirmed.forbidden ∧
    farmConflict.forbidden.established :=
  by decide

theorem a_contractual_clause_is_a_real_conflict_only_for_an_applicable_incompatible_rule :
    (distinctEffect otherRule).forbidden.established ∧ (distinctEffect unsupportedPast).forbidden.established false ∧
    (distinctEffect permittedInThisScope).forbidden.established false ∧ openGuard (distinctEffect subjectUnclear).forbidden ∧
    (distinctEffect fakePin).forbidden.established false ∧ stillLiving.forbidden.established ∧ openGuard withoutFutureQuestion.forbidden :=
  by decide

theorem valid_change_of_the_exact_continuation_agreement_remains_possible :
    timely.effective.established ∧ (timely.forOpening fixture).established ∧
    allegation.forbidden.established ∧ (allegation.forbiddenAfterReservation timely).established false ∧
    openGuard oral.effective ∧ openGuard differentOriginal.effective ∧
    deadBeforeActualAgreement.effective.established false ∧ (afterDeathMark.forOpening fixture).established false ∧
    openGuard (sameDeathMark.forOpening fixture) ∧
    ({sameDeathMark with effectiveBeforeFirstDeathWithinSameTick := .yes}.forOpening fixture).established :=
  by decide

private def demo (id story : String) (findings : List (Branch String)) : PackageCase :=
  ⟨"FGZR-" ++ id,story,findings,some death.assessedAt,[],[]⟩

def cases : List PackageCase := [
  demo "MINDESTHAELFTE-ZUSTIMMUNG-UND-IDENTISCHER-WIRKUNGSUMFANG" "Das verbleibende Viertel widerspricht der tatsächlich einschlägigen Halbgrenze. Ein erhaltener Halbanteil ist zulässig. Fehlende Zustimmung, anderer Zeitpunkt, abweichender Normenstand und unbezifferte Vorgaben werden jeweils separat geprüft."
    (([againstHalving,contrastValid,valuationPending,irrelevantClock,unrelatedOldStand,withoutConsent,consentUnconfirmed,farmConflict]).map Review.ruleFor),
  demo "VERTRAGLICHE-ANORDNUNG-UND-ABWEICHUNGSBEFUGNIS" "Ein Vertrag regelt insoweit widersprüchlich, als eine für denselben Umfang verbürgte gesetzliche Rechtsfolge entgegensteht. Eine zulässige Abweichung, der weggefallene § 1508 und eine ungeklärte Unvereinbarkeit führen jeweils zu eigenen Antworten."
    ([otherRule,unsupportedPast,permittedInThisScope,subjectUnclear,fakePin].map (fun row => (distinctEffect row).ruleFor) ++
      [stillLiving.ruleFor,withoutFutureQuestion.ruleFor]),
  demo "WIRKSAME-EHEVERTRAGLICHE-AUFHEBUNG-DER-FORTSETZUNGSABREDE" "Die Ehegatten heben ihre eindeutig zugeordnete Fortsetzungsabrede in einem formwirksamen Ehevertrag auf. Das Recht hierzu bleibt auch nach der Widerspruchsprüfung erhalten."
    (timely.rules (some fixture) ++ [allegation.ruleFor,allegation.combinedRule timely]),
  demo "ZWEIFEL-AN-FORM-ZUORDNUNG-ODER-RECHTZEITIGKEIT" "Die Prüfung der Aufhebung erfasst die Form, den aufgehobenen Vertrag und den Zeitpunkt. Bei gleicher Todesmarke entscheidet die eigens festgestellte zeitliche Zuordnung."
    ([oral,differentOriginal,afterDeathMark,sameDeathMark,{sameDeathMark with effectiveBeforeFirstDeathWithinSameTick := .yes}].flatMap
      (fun r => r.rules (some fixture)))]

def package : Package := ⟨"continued-community-mandatory-rules","Zwingende gesetzliche Grenzen und Aufhebung der Fortsetzungsabrede nach § 1518 BGB",cases⟩

end GermanLegalLean.BGB.ContinuedCommunityMandatoryRulesCases
