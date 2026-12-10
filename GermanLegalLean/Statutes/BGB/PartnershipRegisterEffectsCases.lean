import GermanLegalLean.Statutes.BGB.PartnershipRegisterEffects
import GermanLegalLean.Statutes.BGB.PartnershipRegistrationCases

namespace GermanLegalLean.BGB.PartnershipRegisterEffectsCases

open PartnershipFormationAndSeat PartnershipRegistration PartnershipRegisterEffects
open PartnershipFormationAndSeatCases (subject formation active time entered foundingMembers isOpen)
open PartnershipRegistrationCases (initial initialSeat disclosure currentRegister)

def ordinaryContents : EntryContents := ⟨entered,initial,disclosure,.yes,.unknown⟩
def missingAssurance := {ordinaryContents with copiedToRegister := {disclosure with assuranceNoPriorCommercialOrPartnershipRegistration := .no}}
def memberProposal : MemberEntry := ⟨⟨"Andere GbR","Anderer Gesellschaftsvertrag"⟩,subject,time "Die GbR soll als Gesellschafterin eingetragen werden" 28,.yes,.yes⟩
def named : NameUse := ⟨subject,30,.found "Werkzeug eGbR",.yes⟩
def longName := {named with nameUsed := .found "Werkzeug eingetragene Gesellschaft bürgerlichen Rechts"}
def shortWrong := {named with nameUsed := .found "Werkzeug GbR"}
def noNatural : LiabilityNameReview := ⟨named,foundingMembers 30,
  [⟨"Alma",.no,.yes⟩,⟨"Béa",.no,.yes⟩,⟨"Caro",.no,.yes⟩],.yes⟩
def someNatural : LiabilityNameReview := {noNatural with liabilities := [⟨"Alma",.yes,.yes⟩,⟨"Béa",.no,.yes⟩,⟨"Caro",.no,.yes⟩]}
def unknownNatural : LiabilityNameReview := {noNatural with liabilities := [⟨"Alma",.unknown,.yes⟩,⟨"Béa",.no,.yes⟩,⟨"Caro",.no,.yes⟩]}

def markedEntry : FactPhase := ⟨time "Vertretungsänderung wird eingetragen" 28,.yes,.unknown⟩
def published : FactPhase := ⟨time "Die konkrete Vertretungsänderung wird bekannt gemacht" 31,.yes,.unknown⟩
def regular : PublicityFacts := {
  ref := subject
  factId := "R-F1"
  thirdParty := "Dritte Lieferantin"
  issue := .representation
  action := time "Drittgeschäft der Lieferantin" 38
  entry := .found (some markedEntry)
  publication := .found (some published)
  requiredToEnterForThisSociety := .yes
  appliesToThisThirdPartyTransaction := .yes
  correctBranchCourtWhereRequired := .yes
  entryMatchesReality := .yes
  thirdKnewActualFact := .no
  thirdKnewOrShouldHaveKnownActualFact := .no
  withinFifteenDaysLegallyCalculatedForPublicationAndAction := .no
  thirdProvesIgnoranceAndNoReasonToKnow := .yes}
def absentPublication := {regular with publication := .found none}
def withinGrace := {regular with withinFifteenDaysLegallyCalculatedForPublicationAndAction := .yes}
def knowledgeClash := {withinGrace with thirdKnewActualFact := .yes}
def falseEntry := {regular with entryMatchesReality := .no,thirdKnewInaccuracy := .no}
def noMerchant := {regular with issue := .lackOfMerchantStatus}
def specificInsolvency := {regular with issue := .insolvency .yes}
def implausibleRelease := {regular with entry := .found none}
def afterRegistryUsual := {regular with entry := .found (some {markedEntry with event := time entered.entered.name 28})}
def beforeRegistration := {regular with entry := .found (some {markedEntry with event := time "Vermeintliche Eintragung vor Eintragung der Gesellschaft" 22})}

def commercial : CommercialDuty := ⟨subject,40,.yes⟩
def deleteWhenLawAllows : DeletionReview := ⟨subject,time "Löschungsgrund wird zugeordnet geprüft" 40,.unknown,
  .underGeneralProvisions "§ 395 Abs. 1 FamFG wegen konkret festgestellten Mangels einer wesentlichen Eintragungsvoraussetzung" .yes⟩
def reverseChoiceOnly := {deleteWhenLawAllows with ground := .unilateralOptOutOnly}

def refReview (nr : HgbTarget) : HgbReferenceReview := ⟨subject,nr,nr,36,"Konkret zugeordnete Prüfung für diese eingetragene Gesellschaft"⟩
def branchEntry : BranchRegistration := ⟨refReview .section13,"Reparaturfiliale West",.yes,.firstEntry⟩
private def branchChanged := time "Konkrete Änderung der eingetragenen Filiale" 36
private def validBranchChange : BranchProcedure :=
  .laterChange (time "Diese Zweigniederlassung war freiwillig eingetragen" 28) branchChanged .yes .yes .unknown
private def implausibleBranchChange : BranchProcedure :=
  .laterChange (time "Angeblich vor Gründung schon eingetragene Filiale" 8) branchChanged .yes .yes .unknown
def laterBranch : BranchRegistration := {branchEntry with procedure := validBranchChange}
def preFoundingBranch : BranchRegistration := {branchEntry with procedure := implausibleBranchChange}

set_option maxRecDepth 26000
set_option maxHeartbeats 100000000

theorem entry_contents_and_naming_obligations_follow_the_designated_register :
    (ordinaryContents.containsRequiredDetails active initialSeat).established ∧
    (missingAssurance.containsRequiredDetails active initialSeat).established ∧
    (memberProposal.ownRegistrationCondition active currentRegister).established ∧
    (memberProposal.ownRegistrationCondition active (.notEntered subject .society 28 .yes)).established false ∧
    (named.usesCorrectSuffix active currentRegister).established ∧ (longName.usesCorrectSuffix active currentRegister).established ∧
    (shortWrong.usesCorrectSuffix active currentRegister).established false ∧
    (noNatural.mustMark active currentRegister).established ∧ (noNatural.marksLiability active currentRegister).established ∧
    (someNatural.mustMark active currentRegister).established false ∧
    isOpen (unknownNatural.mustMark active currentRegister) := by decide +kernel

theorem publication_and_knowledge_produce_distinct_third_party_outcomes :
    (regular.mustAcceptPublishedFact active currentRegister).established ∧
    (absentPublication.mayNotInvokeUnpublishedFact active currentRegister).established ∧
    ({absentPublication with thirdKnewActualFact := .yes}.mayNotInvokeUnpublishedFact active currentRegister).established false ∧
    (withinGrace.protectedWithinGrace active currentRegister).established ∧
    (withinGrace.mustAcceptPublishedFact active currentRegister).established false ∧
    (falseEntry.thirdMayRelyOnInaccuracy active currentRegister).established ∧
    ({falseEntry with thirdKnewInaccuracy := .yes}.thirdMayRelyOnInaccuracy active currentRegister).established false ∧
    (noMerchant.excludesMerchantAbsence active currentRegister).established ∧
    (noMerchant.mustAcceptPublishedFact active currentRegister).established false ∧
    (specificInsolvency.mustAcceptPublishedFact active currentRegister).established false ∧
    isOpen (knowledgeClash.mustAcceptPublishedFact active currentRegister) ∧
    isOpen (implausibleRelease.mayNotInvokeUnpublishedFact active currentRegister) ∧
    isOpen (afterRegistryUsual.mustAcceptPublishedFact active currentRegister) ∧
    isOpen (beforeRegistration.mustAcceptPublishedFact active currentRegister) := by decide +kernel

theorem commercial_duties_and_deletion_remain_separate_from_civil_registration :
    (commercial.maintained active currentRegister).established ∧
    isOpen ({commercial with specificDutyUnderHgb106 := .unknown}.maintained active currentRegister) ∧
    (deleteWhenLawAllows.allowedGround active entered).established ∧
    (reverseChoiceOnly.allowedGround active entered).established false := by decide +kernel

theorem branch_followups_remain_distinct_from_the_optional_first_entry :
    ((refReview .section18).isReferenced active currentRegister).established ∧
    ((refReview .section12).isReferenced active currentRegister).established ∧
    ((refReview .section13d).isReferenced active currentRegister).established ∧
    (branchEntry.noDutyToApply active currentRegister).established ∧
    (laterBranch.noDutyToApply active currentRegister).established false ∧
    (laterBranch.laterChangeMustBeFiled active currentRegister).established ∧
    isOpen (preFoundingBranch.laterChangeMustBeFiled active currentRegister) := by decide +kernel

private def result (id label : String) (sources : List String) (g : Guard) : Branch String :=
  ⟨id,sources,subject.company,label,g,none⟩
private def demo (id desc : String) (atTime : Tick) (items : List (Branch String)) : PackageCase :=
  ⟨id,desc,items,some atTime,[],[]⟩

def cases : List PackageCase := [
  demo "707A-EINTRAGUNG-UND-NAME" "Die konkret eingetragene Gesellschaft führt den Namenszusatz. Eine Fallvariante prüft die bezeichneten Mitglieder auf das Fehlen einer haftenden natürlichen Person." 30 [
    result "inhalt" "Eintrag enthält Name, Sitz, Anschrift, Gesellschafter und Vertretungsbefugnis der eindeutig zugeordneten Anmeldung"
      [contentsSource] (ordinaryContents.containsRequiredDetails active initialSeat),
    result "vor-eintragung-als-mitglied" "Ihre eigene Eintragung trägt die Prüfung, ob die GbR als Gesellschafterin der anderen GbR eingetragen werden kann"
      [memberEntrySource] (memberProposal.ownRegistrationCondition active currentRegister),
    result "zusatz" "Die Anmeldung, die konkrete Eintragung und der tatsächlich geführte gesetzliche Namenszusatz sind individuell festgestellt"
      [suffixSource] (named.usesCorrectSuffix active currentRegister),
    result "ohne-zusatz" "Der einfache Zusatz GbR genügt trotz wirksamer Registrierung auch für den tatsächlich gebrauchten Namen"
      [suffixSource] (shortWrong.usesCorrectSuffix active currentRegister),
    result "haftungskennzeichnung" "Fehlt eine natürliche Person, die als Gesellschafter haftet, muss der konkrete Name die Haftungsbeschränkung kennzeichnen"
      [limitedSource] (noNatural.mustMark active currentRegister)],
  demo "707A-PUBLIZITÄT-UND-KENNTNIS" "Dieselbe wirksam eingetragene Gesellschaft betrifft eine konkrete Vertretungsänderung gegenüber einer bestimmten Dritten. Tatsächliche Eintragung, Publikation, Kenntnis, Rechtsakt und gesetzliche Ausnahmen sind einzeln eingeordnet." 38 [
    result "veröffentlichte-tatsache" "Die Dritte muss die eingetragene und bekanntgemachte, richtige Tatsache bei diesem Geschäft gegen sich gelten lassen"
      [publicitySource] (regular.mustAcceptPublishedFact active currentRegister),
    result "noch-keine-bekanntmachung" "Ohne Bekanntmachung und bei nachgewiesener Unkenntnis kann die Gesellschaft der Dritten die registerpflichtige Änderung nicht entgegenhalten"
      [publicitySource] (absentPublication.mayNotInvokeUnpublishedFact active currentRegister),
    result "schutz-in-fünfzehn-tagen" "In der festgestellten gesetzlichen Frist greift der Schutz der nachweislich ohne Kenntnis handelnden Dritten"
      [publicitySource] (withinGrace.protectedWithinGrace active currentRegister),
    result "unrichtiger-eintrag" "Bei unrichtiger bekannt gemachter Eintragung und unbekannter Unrichtigkeit darf sich die Dritte darauf berufen"
      [publicitySource] (falseEntry.thirdMayRelyOnInaccuracy active currentRegister),
    result "keine-kaufmannseigenschaft" "Gerade das Fehlen der Kaufmannseigenschaft ist vom Registerpublizitätsschutz ausgenommen"
      [noMerchantSource] (noMerchant.excludesMerchantAbsence active currentRegister),
    result "eintrag-und-veröffentlichung-widersprüchlich" "Bei belegt fehlendem Eintrag und positiv behaupteter Bekanntmachung genau desselben Eintrags kann der Publizitätsbefund entschieden werden"
      [publicitySource] (implausibleRelease.mayNotInvokeUnpublishedFact active currentRegister)],
  demo "707A-HANDELSREGISTER-UND-LÖSCHUNG" "Die GbR steht im Gesellschaftsregister, die sachlichen Voraussetzungen einer Handelsregisterpflicht oder einer Löschung sind getrennt in der Akte rechtlich beurteilt." 40 [
    result "handelsregister" "Eine eigenständig festgestellte Handelsregisterpflicht besteht auch nach dieser Eintragung im Gesellschaftsregister"
      [commercialSource] (commercial.maintained active currentRegister),
    result "gesetzliche-löschung" "Die konkret festgestellte allgemeine Löschungsregel trägt den Löschungsgrund" [deletionSource]
      (deleteWhenLawAllows.allowedGround active entered),
    result "freie-rücknahme" "Allein ein nachträglicher Wunsch zur freien Rücknahme genügt als Löschungsgrund" [deletionSource]
      (reverseChoiceOnly.allowedGround active entered)],
  demo "707B-HGB-VERWEISE-UND-ZWEIGNIEDERLASSUNG" "Die tatsächlich registrierte GbR prüft ihren Namen, elektronische Anmeldung und eine Zweigniederlassung. Eine alternativ freiwillig registrierte Filiale hat später eine konkret eintragungspflichtige Änderung." 36 [
    result "namensschutz" "§ 18 HGB ist im konkret geprüften Namensbereich entsprechend anzuwenden"
      [namesReferenceSource] ((refReview .section18).isReferenced active currentRegister),
    result "registerverfahren" "§ 12 HGB ist auf der Ebene der elektronischen Registeranmeldung entsprechend anzuwenden"
      [registryReferenceSource] ((refReview .section12).isReferenced active currentRegister),
    result "niederlassung" "Die Zweigniederlassung eröffnet den in § 13 HGB bezeichneten entsprechenden Weg"
      [branchReferenceSource] ((refReview .section13).isReferenced active currentRegister),
    result "freiwillige-erstregistrierung" "Die konkrete Zweigniederlassung muss nicht erstmals angemeldet werden"
      [branchExemptionSource] (branchEntry.noDutyToApply active currentRegister),
    result "änderung-nach-eintragung" "Die spätere Änderung der zuvor freiwillig eingetragenen konkreten Filiale unterliegt der ausdrücklichen Folgepflicht"
      [branchReferenceSource] (laterBranch.laterChangeMustBeFiled active currentRegister)]]

def package : Package := ⟨"partnership-register-effects","Wirkung der Eintragung und Verweisungen nach §§ 707a und 707b BGB",cases⟩

end GermanLegalLean.BGB.PartnershipRegisterEffectsCases
