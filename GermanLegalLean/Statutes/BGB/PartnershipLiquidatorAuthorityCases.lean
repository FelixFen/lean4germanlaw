import GermanLegalLean.Statutes.BGB.PartnershipLiquidatorAuthority
import GermanLegalLean.Statutes.BGB.PartnershipLiquidatorsCourtCases

namespace GermanLegalLean.BGB.PartnershipLiquidatorAuthorityCases

open PartnershipFormationAndSeatCases (active subject formation entered time foundingMembers isOpen)
open PartnershipLiquidationBasis (MemberAt)
open PartnershipLiquidationBasisCases (ordinary defaultRule knownMember)
open PartnershipLiquidatorsCourtCases (petition removalRequest judicialAppointment judicialRemoval)
open PartnershipLiquidatorAuthority
open PartnershipRegistration (Filing FilingParticipation)

def formerManager : FormerAuthority := ⟨ordinary.phase.key,{knownMember with assessedAt := 20},.management,"Betrieblicher Abschluss vor Auflösung",
  formation.founded,.yes,.unknown,.unknown⟩
def formerRepresentative := {formerManager with kind := .representation}
def majorityActRoster : ActingRoster := ⟨ordinary.phase.key,40,[⟨"Sitz 1","Luise","Luise",.yes⟩,
  ⟨"Sitz 2","Caro","Caro",.yes⟩],.yes,.unknown⟩
def legitimateJointAct : JointAct := ⟨ordinary.phase.key,.management,"Erledigung eines laufenden Auftrags",
  time "Luise und Caro handeln gemeinsam in der Abwicklung" 40,["Caro","Luise"],.yes,.unknown⟩
def legitimateRepresentation := {legitimateJointAct with kind := .representation}
def soleActor := {legitimateJointAct with acting := ["Luise"]}

def ownKnowledge : KnowledgeRecord := ⟨ordinary.phase.key,"Alma",.found none,.found 40,.no,.unknown,.unknown⟩
def actualAfter : KnowledgeRecord := {ownKnowledge with actualFirstKnowledge := .found (some (time "Alma lernt den Beschluss später tatsächlich kennen" 44))}
def actualEarlier : KnowledgeRecord := {ownKnowledge with actualFirstKnowledge := .found (some (time "Alma wusste bereits von der wirksamen Auflösung" 24))}
def reliance : PersonalReliance := ⟨ordinary.phase.key,"Alma","Persönlicher Schutz wegen dieser konkreten Geschäftsbesorgung",formerManager.scope,
  time "Alma handelt in der bezeichneten Angelegenheit im Vertrauen auf ihre bisherige Befugnis" 40,
  .notEntered subject .society 40 .yes,ownKnowledge,.yes,.unknown⟩
def registeredReliance := {reliance with registration := .entered entered}

def ordinaryRegistration : MemberRegistration := ⟨ordinary.phase.key,.entered entered,40,
  time "Erste tatsächlich festgestellte Besetzung der Liquidatoren und Vertretung" 32,.initial .yes,.unknown,.yes⟩
def actualChange : MemberRegistration := {ordinaryRegistration with
  trigger := time "Luise wird wirksam abberufen" 33
  change := .officeHolder (some "Luise") none .yes}
def powersChanged : MemberRegistration := {ordinaryRegistration with
  trigger := time "Vertretung der Liquidatorin wird wirksam geändert" 33
  change := .representationAuthority "Luise" "Gemeinsame Vertretung" "Einzelvertretung" .yes}
def submitted : Filing := ⟨subject,"R-52",entered.court,40,.found (some (time "Konkrete Anmeldung ist beim Registergericht eingegangen" 40))⟩
def wrongCourt := {submitted with court := "Amtsgericht am früheren Verwaltungssitz"}
def signer (who : String) : FilingParticipation := ⟨subject,submitted.identity,who,time ("Wirksame Anmeldungshandlung für " ++ who) 37,.yes,.unknown⟩
def application : MembersFiling := ⟨ordinary.phase.key,submitted,foundingMembers 40,[signer "Alma",signer "Béa",signer "Caro"],.yes,.yes,.unknown⟩
def opposingAct := {signer "Alma" with legallyActsForPartyHere := .no}
def disputedApplication := {application with participation := opposingAct :: application.participation}
def heirsException : RegistrationWithMissingHeirs := ⟨ordinary.phase.key,submitted.identity,{knownMember with assessedAt := 31},
  time "Todesfall der Gesellschafterin Alma ist bestätigt" 31,["Merit","Mona"],entered.court,.yes,.yes,.yes,.unknown⟩
def courtEntry : ExOfficioRegistration := ⟨ordinary.phase.key,petition,judicialAppointment,.entered entered,44⟩
def courtDismissal : ExOfficioRegistration := ⟨ordinary.phase.key,removalRequest,judicialRemoval,.entered entered,46⟩

set_option maxRecDepth 28500
set_option maxHeartbeats 105000000

theorem dissolution_ends_previous_contractual_authority_and_installs_joint_liquidator_authority :
    (formerManager.ceases active ordinary.phase).established ∧ (formerRepresentative.ceases active ordinary.phase).established ∧
    ({formerManager with contractAppointmentInForceImmediatelyBeforeDissolution := .no}.ceases active ordinary.phase).established false ∧
    (legitimateJointAct.authorized active ordinary majorityActRoster (defaultRule .authority)).established ∧
    (legitimateRepresentation.authorized active ordinary majorityActRoster (defaultRule .authority)).established ∧
    (soleActor.authorized active ordinary majorityActRoster (defaultRule .authority)).established false ∧
    isOpen (legitimateJointAct.authorized active ordinary {majorityActRoster with allEffectiveLiquidatorPositionsIncluded := .unknown}
      (defaultRule .authority)) := by decide +kernel

theorem the_personal_fiction_depends_on_knowledge_and_the_kind_of_power :
    (registeredReliance.protectsFormerPower formerManager ordinary.phase active).established ∧
    (reliance.protectsFormerPower formerRepresentative ordinary.phase active).established ∧
    (registeredReliance.protectsFormerPower formerRepresentative ordinary.phase active).established false ∧
    ({reliance with knowledge := actualEarlier}.protectsFormerPower formerManager ordinary.phase active).established false ∧
    ({reliance with knowledge := actualAfter}.protectsFormerPower formerManager ordinary.phase active).established ∧
    ({reliance with knowledge := {ownKnowledge with mustKnowAtEvaluation := .yes}}.protectsFormerPower formerManager ordinary.phase active).established false ∧
    isOpen ({reliance with knowledge := {ownKnowledge with mustKnowAtEvaluation := .unknown}}.protectsFormerPower formerManager ordinary.phase active) := by decide +kernel

theorem registration_duties_distinguish_original_changes_heirs_and_court_orders :
    (ordinaryRegistration.allMembersMustReport ordinary active).established ∧
    (actualChange.allMembersMustReport ordinary active).established ∧
    (powersChanged.allMembersMustReport ordinary active).established ∧
    ({actualChange with change := .officeHolder (some "Luise") (some "Luise") .yes}.allMembersMustReport ordinary active).established false ∧
    (application.reportedByAll ordinaryRegistration ordinary active).established ∧
    ({application with submitted := wrongCourt}.reportedByAll ordinaryRegistration ordinary active).established false ∧
    isOpen (disputedApplication.reportedByAll ordinaryRegistration ordinary active) ∧
    ({application with participation := [signer "Alma",signer "Luise",signer "Caro"]}.reportedByAll ordinaryRegistration ordinary active).established false ∧
    (heirsException.eligible active ordinary ordinaryRegistration submitted).established ∧
    ({heirsException with court := wrongCourt.court}.eligible active ordinary ordinaryRegistration wrongCourt).established false ∧
    ({heirsException with genuinelySpecialObstacles := .no}.eligible active ordinary ordinaryRegistration submitted).established false ∧
    isOpen ({heirsException with filingPresumedAccurateForThisChange := .unknown}.eligible active ordinary ordinaryRegistration submitted) ∧
    (courtEntry.mustEnter active).established ∧ (courtDismissal.mustEnter active).established ∧
    ({courtEntry with atTime := 41}.mustEnter active).established false := by decide +kernel

private def result (id label : String) (sources : List String) (g : Guard) : Branch String :=
  ⟨id,sources,subject.company,label,g,none⟩
private def demo (id desc : String) (atTime : Tick) (findings : List (Branch String)) : PackageCase :=
  ⟨id,desc,findings,some atTime,[],[]⟩

def cases : List PackageCase := [
  demo "736B-WECHSEL-DER-BEFUGNIS" "Alma hatte vor Auflösung vertragliche Geschäftsführungs- und Vertretungsbefugnisse. Die aus dem konkret festgestellten Liquidationsbestand berufenen Luise und Caro handeln später gemeinsam." 40 [
    result "geschäftsführung-erlischt" "Die vertragliche Geschäftsführungsbefugnis endet mit der wirksamen Auflösung"
      [expiresManagementSource] (formerManager.ceases active ordinary.phase),
    result "vertretung-erlischt" "Die vertragliche Vertretungsbefugnis endet mit der wirksamen Auflösung"
      [expiresRepresentationSource] (formerRepresentative.ceases active ordinary.phase),
    result "liquidieren-gemeinsam" "Die tatsächlich gemeinsam handelnden Liquidatoren sind für diese Abwicklungsaufgabe zur Geschäftsführung befugt"
      [collectiveManagementSource] (legitimateJointAct.authorized active ordinary majorityActRoster (defaultRule .authority)),
    result "vertreten-gemeinsam" "Die tatsächlich gemeinsam handelnden Liquidatoren sind zur Vertretung in diesem Abwicklungsgeschäft befugt"
      [collectiveRepresentationSource] (legitimateRepresentation.authorized active ordinary majorityActRoster (defaultRule .authority)),
    result "alleinhandeln" "Beim konkret vorliegenden gesetzlichen Gesamtwirkungsregime genügt die Handlung nur einer von zwei Beteiligten"
      [collectiveManagementSource] (soleActor.authorized active ordinary majorityActRoster (defaultRule .authority))],
  demo "736B-PERSÖNLICHE-FIKTION-UND-KENNTNIS" "Alma kennt die Auflösung zunächst nicht und muss sie noch nicht kennen. Fallvarianten unterscheiden persönliche Entlastung bei Geschäftsführung, zusätzliche Registervoraussetzung bei Vertretung und nachgewiesenes Wissen." 40 [
    result "weitergeltung-geschäftsführung" "Der frühere Geschäftsführungsstatus gilt bis zur Kenntnisschwelle zu Almas Gunsten als fortbestehend"
      [relianceManagementSource] (registeredReliance.protectsFormerPower formerManager ordinary.phase active),
    result "weitergeltung-vertretung" "Die frühere Vertretung gilt bei fehlendem Gesellschaftsregistereintrag im bezeichneten Umfang zu Almas Gunsten als fortbestehend"
      [relianceRepresentationSource] (reliance.protectsFormerPower formerRepresentative ordinary.phase active),
    result "vertretung-trotz-register" "Dieselbe Vertretungsfiktion schützt Alma auch bei vorhandenem Registereintrag"
      [relianceRepresentationSource] (registeredReliance.protectsFormerPower formerRepresentative ordinary.phase active),
    result "kenntnismüssen-offen" "Wenn das Kennenmüssen offen ist, trägt die nachgewiesene fehlende tatsächliche Kenntnis bereits die persönliche Fortbestandsfiktion"
      [relianceManagementSource] ({reliance with knowledge := {ownKnowledge with mustKnowAtEvaluation := .unknown}}.protectsFormerPower formerManager ordinary.phase active)],
  demo "736C-ANMELDUNG-ERBEN-UND-AMTSWEG" "Die GbR ist eingetragen. Tatsächlich anmeldepflichtige Ausgangsbesetzung oder Änderungen sind in der gewöhnlichen Route von Änderungen durch gerichtliche Entscheidung getrennt. Es gibt einen besonders geprüften Erbenfall." 46 [
    result "ausgangsbesetzung" "Alle betroffenen Gesellschafter haben die Ausgangsbesetzung und Vertretung zur Eintragung anzumelden"
      [initialFilingSource] (ordinaryRegistration.allMembersMustReport ordinary active),
    result "ämterwechsel" "Die belegte Abberufung ohne Ersatz ist im gewöhnlichen Weg auch ohne neu eingetretenen Amtsinhaber anzumelden"
      [changeFilingSource] (actualChange.allMembersMustReport ordinary active),
    result "vollmachtwechsel" "Die konkrete wirksame Änderung der Vertretungsbefugnis ist anzumelden"
      [changeFilingSource] (powersChanged.allMembersMustReport ordinary active),
    result "vollzug-von-allen" "Die vorliegenden Anmeldehandlungen sind allen in dieser Akte konkret bezeichneten anmeldepflichtigen Mitgliedern zugeordnet"
      [initialFilingSource] (application.reportedByAll ordinaryRegistration ordinary active),
    result "anmeldung-beim-fremden-gericht" "Der bei einem anderen Gericht eingereichte Vorgang erfüllt die Anmeldung für dieses Gesellschaftsregister"
      [initialFilingSource] ({application with submitted := wrongCourt}.reportedByAll ordinaryRegistration ordinary active),
    result "streitige-mitwirkung" "Die bei derselben Handlung zugleich bestätigte und verneinte Mitwirkung der Gesellschafterin ist rechtlich belegt"
      [initialFilingSource] (disputedApplication.reportedByAll ordinaryRegistration ordinary active),
    result "erbenhindernis" "Nach rechtlich zugeordneter Prüfung kann das Registergericht ohne Mitwirkung genau dieser besonders verhinderten Erben eintragen"
      [heirsFilingSource] (heirsException.eligible active ordinary ordinaryRegistration submitted),
    result "gerichtliche-berufung-von-amts-wegen" "Die tatsächlich wirksame gerichtliche Berufung ist von Amts wegen einzutragen"
      [courtEntryAppointmentSource] (courtEntry.mustEnter active),
    result "gerichtliche-abberufung-von-amts-wegen" "Die tatsächlich wirksame gerichtliche Abberufung ist von Amts wegen einzutragen"
      [courtEntryRemovalSource] (courtDismissal.mustEnter active)]]

def package : Package := ⟨"partnership-liquidator-authority","Befugnisse, Kenntnisschutz und Registeranmeldung nach §§ 736b–736c BGB",cases⟩

end GermanLegalLean.BGB.PartnershipLiquidatorAuthorityCases
