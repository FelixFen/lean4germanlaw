import GermanLegalLean.Statutes.BGB.ElectiveAccruedGains
import GermanLegalLean.Statutes.BGB.ContinuedCommunityEntryCases

namespace GermanLegalLean.BGB.ElectiveAccruedGainsCases

open FamilySupport ElectiveAccruedGains
open ContinuedCommunityEntryCases (fixture)
open MaritalPropertyAdministration (InvalidDispositionClaim)

private def old := fixture.death.former.agreement
private def parties := old.contract.marriage
private def chosen : MarriageContractEffects.OperativeAgreement := {old with
  terms.changes := [.other "Ausdrücklich gewählte deutsch-französische Wahl-Zugewinngemeinschaft"]}
private def actual : Election := ⟨chosen,"Wahlklausel F08",.germanFrenchElectiveAccruedGains,.yes,.yes,.activeFromThrough 190 590 .yes⟩
private def different : Election := {actual with regime := .differentMatrimonialRegime}
private def uncertain : Election := {actual with treatyConditionsForThisElectionLegallyReviewed := .unknown}
private def act : ActRequiringConsent := ⟨parties,chosen.contract.id,"Verfügung P09","Gegenstand X82",parties.first,parties.second,
  "Dritte L41",.disposition,.known 540,595,.yes,.yes,.yes,.yes⟩
private def request : InvalidDispositionClaim := ⟨parties,act.disposition,parties.second,act.third,"Recht aus unwirksamer Verfügung R63",.yes,.yes⟩
private def alienAct : ActRequiringConsent := {act with contract := "Andere Wahlurkunde"}
private def otherAction : ActRequiringConsent := {act with kind := .undertake}
private def assessed : ThirdEffectQuestion := {
  marriage := parties
  agreement := chosen.contract.id
  matter := .transaction "Geschäft D22" (.known 488) .yes
  assessedAt := 595
  actuallyConcernsThisChosenMatrimonialRegime := .yes}
private def judgment : ThirdEffectQuestion :=
  {assessed with
  matter := .judgment "Urteil Z51" "Akte E22" (.known 485) (.known 520) (.known 560) .yes
  legallyGoverningTimeInTheSpecificLitigation := some 520
  theGoverningTimeInThisLitigationIsLegallyAssigned := .yes}
private def prematureFinality : ThirdEffectQuestion := {
  judgment with matter := .judgment "Urteil Z51" "Akte E22" (.known 485) (.known 520) (.known 511) .yes}
private def finalitySameMark : ThirdEffectQuestion := {
  judgment with matter := .judgment "Urteil Z51" "Akte E22" (.known 485) (.known 520) (.known 520) .yes}
private def finalityOrderSpecified : ThirdEffectQuestion := {finalitySameMark with finalityFollowedRulingWithinSameTick := .yes}
private def unclearGoverningTime : ThirdEffectQuestion := {judgment with legallyGoverningTimeInTheSpecificLitigation := none}
private def tooEarly : ThirdEffectQuestion := {assessed with matter := .transaction "Geschäft vor Wahl T78" (.known 180) .yes}
private def openGuard (g : Guard) : Bool := !g.established && !g.established false

set_option maxRecDepth 40000
set_option maxHeartbeats 120000000

theorem specific_choice_requires_the_concrete_effective_agreement_and_matching_review_time :
    (actual.elected 540).established ∧ (actual.elected 180).established false ∧
    (different.elected 540).established false ∧ openGuard (uncertain.elected 540) ∧ openGuard (actual.elected 595) ∧
    ({actual with validity := .knownInactiveAt 598 .yes}.elected 598).established false :=
  by decide

theorem corresponding_judicial_claim_requires_actual_invalid_disposition_and_the_correct_third_person :
    (act.otherSpouseMayAssert actual request).established ∧
    (otherAction.otherSpouseMayAssert actual request).established false ∧
    (act.otherSpouseMayAssert actual {request with defendant := "Fremde Person"}).established false ∧
    (act.otherSpouseMayAssert actual {request with requiredConsentStillAbsentWhenJudiciallyAsserted := .no}).established false ∧
    openGuard (alienAct.otherSpouseMayAssert actual request) ∧
    openGuard ({act with consentLegallyRequiredForThisActUnderTreaty := .unknown}.otherSpouseMayAssert actual request) :=
  by decide

theorem domestic_third_effect_rule_is_excluded_only_for_the_bound_treaty_regime :
    (assessed.excludesSection1412 actual).established ∧ (judgment.excludesSection1412 actual).established ∧
    (tooEarly.excludesSection1412 actual).established false ∧ (assessed.excludesSection1412 different).established false ∧
    openGuard (assessed.excludesSection1412 uncertain) :=
  by decide

theorem judgment_and_legal_finality_require_proved_order_and_a_separately_governing_regime_time :
    (prematureFinality.excludesSection1412 actual).gaps.any (·.evidence == .disputed) ∧
    openGuard (finalitySameMark.excludesSection1412 actual) ∧
    (finalityOrderSpecified.excludesSection1412 actual).established ∧
    openGuard (unclearGoverningTime.excludesSection1412 actual) :=
  by decide

private def demo (id story : String) (findings : List (Branch String)) : PackageCase :=
  ⟨"WGZG-" ++ id,story,findings,some 595,[],[]⟩

def cases : List PackageCase := [
  demo "BEURTEILTE-WAHL-SPEZIFISCH-DES-ABKOMMENSGUETERSTANDS" "Die tatsächlich wirksame Wahl des bezeichneten Güterstands ist als Fallprämisse rechtlich geprüft. Ein anderer Güterstand und die noch ungeklärten Abkommensvoraussetzungen führen zu anderen Befunden."
    [actual.rule 540,different.rule 540,uncertain.rule 540,actual.rule 180],
  demo "RECHT-AUS-DER-KONKRET-UNWIRKSAMEN-VERFUEGUNG" "Die ausdrücklich bestätigte erforderliche Zustimmung fehlt. Der andere Ehegatte kann das bezeichnete Recht gegen den konkret beteiligten Dritten geltend machen. Ein bloßes Verpflichtungsgeschäft und eine nicht geklärte Zustimmungsfrage werden eigenständig ausgewertet."
    [act.rule actual request,otherAction.rule actual request,alienAct.rule actual request,
      {act with consentLegallyRequiredForThisActUnderTreaty := .unknown}.rule actual request],
  demo "PARAGRAPH-1412-FUER-KONKRETEN-DRITTVORGANG-AUSGESCHLOSSEN" "Die Klausel ist im konkret beurteilten Geschäft oder Rechtsstreit des gewählten Güterstands einzeln zugeordnet. Bei einem früheren Geschäft vor der Wahl oder ungeklärter Wirksamkeit trägt dieser Weg nicht."
    [assessed.rule actual,judgment.rule actual,tooEarly.rule actual,assessed.rule uncertain],
  demo "RECHTSKRAFT-UND-MASSGEBLICHE-ZEIT-DES-GUETERSTANDS" "Rechtshängigkeit, Urteil und Rechtskraft des konkret bezeichneten Verfahrens sind getrennt. Widersprüchlich zu frühe Rechtskraft und ein ungeklärter rechtlicher Stichtag werden als eigene Eingabelücken ausgewiesen."
    [prematureFinality.rule actual,finalitySameMark.rule actual,finalityOrderSpecified.rule actual,unclearGoverningTime.rule actual]]

def package : Package := ⟨"elective-accrued-gains","Deutsch-französischer Wahlgüterstand nach § 1519 BGB",cases⟩

end GermanLegalLean.BGB.ElectiveAccruedGainsCases
