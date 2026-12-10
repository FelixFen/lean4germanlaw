import GermanLegalLean.Statutes.BGB.PartnershipExternalRepresentation
import GermanLegalLean.Statutes.BGB.PartnershipFormationAndSeatCases
import GermanLegalLean.Statutes.BGB.PartnershipManagementCases

namespace GermanLegalLean.BGB.PartnershipExternalRepresentationCases

open PartnershipFormationAndSeat PartnershipExternalRepresentation
open PartnershipManagementExit (Deprivation)
open PartnershipFormationAndSeatCases (subject formation active noKnownMode rebutted acted entered time foundingMembers isOpen)
open PartnershipManagementCases (removal)

def history : OutwardHistory := ⟨subject,.found (some acted),.entered entered,.yes,.found 50,.found 50⟩
def onlyRegistry := {history with participation := .found none}
def noRegistry := {onlyRegistry with registration := .notEntered subject .society 26 .yes}
def participationOnly := {history with registration := .notEntered subject .society 34 .yes}
def historicRegistry := {onlyRegistry with registration := .entered {entered with remainsEnteredThrough := .unknown}}
def missingHistoricalRecord := {noRegistry with registrationHistoryCheckedThrough := .unknown}
def foreignRegistry := {onlyRegistry with registration := .entered {entered with ref := {subject with agreement := "Andere Gründungsakte"}}}
def openEarlier := {history with participation := .unknown}
def noOpRecord : OutwardHistory := {history with
  participation := .found (some {acted with everyMemberConsentedToThisParticipation := .no})
  registration := .notEntered subject .society 21 .yes
  participationHistoryCheckedThrough := .unknown}
def exactMoment (expected actual : Tick) : Guard := .check "Tatsächlicher erster maßgeblicher Zeitpunkt entspricht der geprüften Marke" (expected == actual)
def postpone : LaterFormationClause := ⟨subject,time "Späterer Außenbeginn vereinbart" 17,time "Drittgeschäft vor dem vereinbarten späteren Beginn" 34,
  "Lieferantin Ines",.found 41,.yes,.unknown⟩

def standardRepresentatives (atTime : Tick) : RepresentationAt := ⟨foundingMembers atTime,atTime,.statutoryJoint ⟨subject,atTime,.yes⟩,.yes⟩
def authorizedSingle : RepresentationAgreement := ⟨subject,formation.founded,[["Alma"],["Béa","Caro"]],.yes,.unknown,.unknown,.unknown⟩
def singleMode : RepresentationAt := {standardRepresentatives 34 with sourceOfAuthority := .agreed authorizedSingle}
private def aliasedAuthority := {authorizedSingle with determined := time entered.entered.name 23}
private def singleAliasMode := {singleMode with sourceOfAuthority := .agreed aliasedAuthority}
def sharedTransaction : RepresentationTransaction := ⟨subject,"A-51",.found "Materialeinkauf","Lieferantin Ines",
  time "Alle Mitglieder treten beim konkreten Materialeinkauf im Namen der Gesellschaft auf" 34,["Alma","Béa","Caro"],.yes,.yes,.yes⟩
def loneTransaction := {sharedTransaction with performers := ["Alma"],taken := time "Alma tritt bei Materialgeschäft allein im Namen der Gesellschaft auf" 34}
def aliasTransaction := {sharedTransaction with taken := time entered.entered.name 34}
def favorableGrant : SpecialAuthorization := ⟨subject,"Alma",time "Sämtliche Gesamtvertretenden erteilen das bezeichnete Mandat" 30,
  ["Alma","Béa","Caro"],standardRepresentatives 30,.businessType "Materialeinkauf",.yes,.unknown⟩
def differentDeal := {loneTransaction with group := .found "Versicherung"}
def limit : ScopeLimit := ⟨subject,sharedTransaction.action,time "Organschaftliche Vertretungsbefugnis über Ortsklausel beschränkt" 29,
  .place,.yes,.unknown⟩
def separateRemoval : Deprivation := {removal with role := .externalRepresentation,ground := {removal.ground with addressedRole := .externalRepresentation}}
def delivered : AddressedDeclaration := ⟨subject,"M-4-konkret","Alma",time "Ines gibt an Alma für die Gesellschaft eine Erklärung ab" 34,.yes,.yes⟩
def ambiguousReceipt := {delivered with given := time entered.entered.name 34}

set_option maxRecDepth 27000
set_option maxHeartbeats 100000000

theorem outward_formation_distinguishes_first_participation_latest_registration_and_an_open_history :
    (history.participatedBy active 21).established ∧ (history.withFirstExternalMoment active 26 (exactMoment 20)).established ∧
    (onlyRegistry.registeredBy active 26).established ∧ (onlyRegistry.withFirstExternalMoment active 26 (exactMoment 25)).established ∧
    (openEarlier.existsBy active 26).established ∧ isOpen (openEarlier.withFirstExternalMoment active 26 (exactMoment 25)) ∧
    isOpen (noOpRecord.existsBy active 21) ∧ (postpone.ineffectiveAgainstThird active history).established := by decide +kernel

theorem actual_unanimous_outward_participation_can_supply_the_will_and_flags_a_contrary_record :
    (participationOnly.participatedBy noKnownMode 34).established ∧
    (participationOnly.withFirstExternalMoment noKnownMode 34 (exactMoment 20)).established ∧
    (sharedTransaction.organAuthority noKnownMode participationOnly (standardRepresentatives 34)).established ∧
    isOpen (participationOnly.existsBy rebutted 34) ∧
    ((participationOnly.existsBy rebutted 34).gaps.any (fun premise => premise.evidence == .disputed)) := by decide +kernel

theorem effective_registration_is_a_distinct_ground_without_separately_proven_intent_to_participate :
    (onlyRegistry.withFirstExternalMoment noKnownMode 26 (exactMoment 25)).established ∧
    (onlyRegistry.existsBy noKnownMode 24).established false ∧
    (noRegistry.existsBy noKnownMode 26).established false ∧
    (historicRegistry.existsBy noKnownMode 26).established ∧
    (historicRegistry.withFirstExternalMoment noKnownMode 26 (exactMoment 25)).established ∧
    isOpen (missingHistoricalRecord.existsBy noKnownMode 26) ∧
    isOpen (foreignRegistry.existsBy noKnownMode 26) ∧
    (sharedTransaction.organAuthority noKnownMode onlyRegistry (standardRepresentatives 34)).established ∧
    (delivered.suffices noKnownMode onlyRegistry (standardRepresentatives 34)).established := by decide +kernel

theorem joint_organic_authority_agreed_alternatives_and_a_special_grant_are_separate :
    (sharedTransaction.organAuthority active history (standardRepresentatives 34)).established ∧
    (loneTransaction.organAuthority active history (standardRepresentatives 34)).established false ∧
    (loneTransaction.organAuthority active history singleMode).established ∧
    (favorableGrant.allows loneTransaction active history (foundingMembers 34)).established ∧
    (favorableGrant.allows differentDeal active history (foundingMembers 34)).established false ∧
    isOpen (aliasTransaction.organAuthority active history (standardRepresentatives 34)) ∧
    isOpen (loneTransaction.organAuthority active history singleAliasMode) ∧
    (limit.namedExampleInvalid sharedTransaction active history (standardRepresentatives 34)).established ∧
    (limit.cannotInvokeAgainstThird loneTransaction active history (standardRepresentatives 34)).established false ∧
    (representationWithdrawn separateRemoval active).established ∧ (representationWithdrawn removal active).established false := by decide +kernel

theorem passive_receipt_at_any_authorized_member_does_not_require_active_joint_action :
    (delivered.suffices active history (standardRepresentatives 34)).established ∧
    (delivered.effectiveGivenOtherRequirements active history (standardRepresentatives 34)).established ∧
    isOpen ({delivered with otherwiseValidAndEffectiveReceipt := .unknown}.effectiveGivenOtherRequirements active history (standardRepresentatives 34)) ∧
    ({delivered with addressedTo := "Fremde Person"}.suffices active history (standardRepresentatives 34)).established false ∧
    isOpen (ambiguousReceipt.suffices active history (standardRepresentatives 34)) ∧
    isOpen (delivered.suffices active history singleAliasMode) := by decide +kernel

private def result (id label : String) (sources : List String) (g : Guard) : Branch String :=
  ⟨id,sources,subject.company,label,g,none⟩
private def demo (id desc : String) (atTime : Tick) (findings : List (Branch String)) : PackageCase :=
  ⟨id,desc,findings,some atTime,[],[]⟩

def cases : List PackageCase := [
  demo "719-TEILNAHME-EINTRAGUNG-UND-ABREDE" "Die tatsächliche Teilnahme um Marke 20 mit Zustimmung aller kann der Eintragung bei Marke 25 vorausgehen. Der erste Zeitpunkt bleibt in einer Variante offen, obwohl die Gesellschaft spätestens durch den Registereintrag nach außen entstanden ist." 34 [
    result "erste-teilnahme" "Die gesellschaftsbezogene tatsächliche Teilnahme mit Zustimmung sämtlicher Gesellschafter trägt die Außenentstehung bei Marke 20"
      [participationSource] (history.withFirstExternalMoment active 26 (exactMoment 20)),
    result "teilnahme-ohne-separaten-willensbeleg" "Die bestätigte einstimmige Teilnahme trägt denselben Außenbeginn ohne separat dokumentierten gemeinsamen Willen"
      [participationSource] (participationOnly.withFirstExternalMoment noKnownMode 34 (exactMoment 20)),
    result "streitiger-teilnahmewille" "Ein tatsächlicher einstimmiger Außenauftritt und ein ausdrücklich gegenteiliger gemeinsamer Wille klären die Außenentstehung eindeutig"
      [participationSource] (participationOnly.existsBy rebutted 34),
    result "eintragung" "Bei vollständig ausgeschlossener früherer Teilnahme entsteht die Gesellschaft aufgrund des wirklichen Eintrags bei Marke 25"
      [latestEntrySource] (onlyRegistry.withFirstExternalMoment active 26 (exactMoment 25)),
    result "eintragung-ohne-gesonderten-willensbeleg" "Die wirksame Eintragung trägt bei gleicher Chronologie die Außenentstehung auch ohne gesonderten Beleg des gemeinsamen Teilnahmewillens"
      [latestEntrySource] (onlyRegistry.withFirstExternalMoment noKnownMode 26 (exactMoment 25)),
    result "historische-wirkung" "Der nachgewiesene historische Außenbeginn folgt bei Marke 25 auch ohne Feststellung des heutigen Registerstands"
      [latestEntrySource] (historicRegistry.withFirstExternalMoment noKnownMode 26 (exactMoment 25)),
    result "zeit-vor-eintragung" "Ohne jede tatsächliche Teilnahme ist die Gesellschaft bereits vor der ersten wirksamen Eintragung nach außen entstanden"
      [latestEntrySource] (onlyRegistry.existsBy noKnownMode 24),
    result "frühere-teilnahme-offen" "Der Eintragungstag ist auch bei unklarer früherer Teilnahme rechtlich sicher der erste Entstehungszeitpunkt"
      [latestEntrySource,participationSource] (openEarlier.withFirstExternalMoment active 26 (exactMoment 25)),
    result "späterer-vertraglicher-beginn" "Ein vertraglich anders angesetzter späterer Beginn wirkt gegenüber der im Zwischenzeitpunkt handelnden Dritten nicht"
      [postponementSource] (postpone.ineffectiveAgainstThird active history)],
  demo "720-ORGANVERTRETUNG-UND-ERMÄCHTIGUNG" "Alle geschäftlich handelnden Gesellschafter sind der Vertretungsordnung und dem Drittgeschäft genau zugeordnet. Gesonderte Varianten enthalten eine ausdrückliche vertragliche Einzelvertretung oder eine nur für bestimmte Einkäufe erteilte Ermächtigung." 34 [
    result "gemeinsam" "Die nach der gesetzlichen Ausgangsregel gemeinsam handelnden Gesellschafter führen die Vertretung beim tatsächlich bezeichneten Geschäft"
      [jointSource,allScopeSource] (sharedTransaction.organAuthority active history (standardRepresentatives 34)),
    result "abweichend" "Die wirksame vertragliche Einzelvertretung trägt Almas gleiches Geschäft trotz nur eigenen Handelns"
      [alternativeSource] (loneTransaction.organAuthority active history singleMode),
    result "besondere-ermächtigung" "Die wirksame besondere Ermächtigung deckt die tatsächlich ausgeübte Alleinvertretung für den bestimmten Materialeinkauf"
      [specificSource] (favorableGrant.allows loneTransaction active history (foundingMembers 34)),
    result "anderer-geschäftstyp" "Die Ermächtigung für Materialeinkäufe deckt auch das konkret festgestellte Versicherungsgeschäft"
      [specificSource] (favorableGrant.allows differentDeal active history (foundingMembers 34)),
    result "interne-umfangsbegrenzung" "Die behauptete räumliche Beschränkung der tatsächlich anderweitig belegten Organvertretungsmacht kann der Dritten nicht entgegengehalten werden"
      [noLimitSource,examplesLimitSource] (limit.namedExampleInvalid sharedTransaction active history (standardRepresentatives 34)),
    result "entzogene-aussenvertretung" "Die konkrete Vertretungsbefugnis endet im Umfang des rechtlich passenden und wirksamen Entzugs"
      [deprivationSource] (representationWithdrawn separateRemoval active)],
  demo "720-ABGABE-BEI-EINEM-VERTRETENDEN" "Die aktive Vertretung erfolgt normalerweise gemeinsam. Eine dritte Person gibt eine konkret bezeichnete Erklärung tatsächlich nur der vertretungsbefugten Alma gegenüber ab." 34 [
    result "passiver-empfänger" "Die Abgabe gegenüber der einzigen tatsächlich angesprochenen Vertreterin genügt für den bezeichneten Empfängerweg"
      [receiptSource] (delivered.suffices active history (standardRepresentatives 34)),
    result "fremde-person" "Die Abgabe derselben Erklärung an eine fremde nicht vertretungsbefugte Person genügt im gleichen Regelweg"
      [receiptSource] ({delivered with addressedTo := "Fremde Person"}.suffices active history (standardRepresentatives 34)),
    result "unvereinbare-registerkennung" "Eine identische Vorgangskennung mit anderem Zeitpunkt in Register und Erklärung kann die tatsächliche Abgabe eindeutig tragen"
      [receiptSource] (ambiguousReceipt.suffices active history (standardRepresentatives 34))]]

def package : Package := ⟨"partnership-external-representation","Außenentstehung und Vertretungsbefugnis nach §§ 719 und 720 BGB",cases⟩

end GermanLegalLean.BGB.PartnershipExternalRepresentationCases
