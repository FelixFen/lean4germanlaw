import GermanLegalLean.Statutes.BGB.TortSpecialGrounds

namespace GermanLegalLean.BGB.TortFoundationsCases

open TortFoundations TortSpecialGrounds
open PerformanceBreach (Occurrence)

def event (id : String) (time : Tick) : Occurrence := ⟨id,time,.yes⟩
def asOf : Tick := 140
def key : IncidentKey := ⟨"Vorgang J4","Handlung J4","Vera","Willi","Reparaturkosten J4"⟩
def harm : Harm := ⟨key,event key.conductId 100,event "Konkreter Folgeschaden J4" 108,.yes,.yes,.yes⟩
def injury : RightInjury := ⟨key,.property,event "Beschädigung von Willis Sache" 103,.yes,.yes,.yes,.yes,.yes⟩
def negligence : Fault := ⟨key,.right .property,100,.no,.yes⟩
private def noScope (guard : Guard) : Bool := !guard.established && !guard.established false

private def safetyRule := "Synthetisches Schutzgesetz S4"
private def breach : ProtectiveLawBreach := ⟨key,safetyRule,event "Verstoß gegen S4 festgestellt" 103,.yes,.yes,.yes,.yes,.no⟩
private def safetyFault := {negligence with target := .protectiveNorm safetyRule}
private def bodyKey := {key with loss := "Behandlungskosten aus Körperverletzung J4"}
private def bodyHarm := {harm with key := bodyKey,damage := event "Behandlungskosten J4 angefallen" 108}
private def embedded : ProtectiveLawBreach := {breach with
  incident := bodyKey
  provision := "§ 229 StGB"
  violated := event "Fahrlässige Körperverletzung J4 festgestellt" 103
  normCanBeViolatedWithoutFault := .no
  positiveFindingOfBreachAlreadyProvesRequiredFault := .yes}
private def embeddedFault := {safetyFault with
  incident := bodyKey
  target := .protectiveNorm embedded.provision
  wasNegligent := .unknown}

theorem protected_rights_and_protective_laws_require_causal_loss_and_the_correct_fault :
    (rightInfringement harm injury negligence asOf).established ∧
    (rightInfringement harm {injury with infringementWasCausedByThisConduct := .no} negligence asOf).established false ∧
    (breach.compensation harm safetyFault asOf).established ∧
    (breach.compensation harm {safetyFault with wasNegligent := .no} asOf).established false ∧
    (embedded.compensation bodyHarm embeddedFault asOf).established ∧
    (embedded.compensation bodyHarm {embeddedFault with wasNegligent := .no} asOf).gaps.any
      (·.evidence == .disputed) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

private def statement := "Behauptete offene Schuld des Betroffenen bei der Kreditentscheidung"
private def audience := "Kreditinstitut K1"
private def speech : CreditCommunication := ⟨key,statement,audience,.yes,.yes,.yes,.no,.yes⟩
private def credit : CreditClaim := ⟨harm,speech,⟨key,statement,audience,100,.no,.yes⟩,
  ⟨key,statement,audience,.yes,.no,.no⟩⟩
private def protectedCredit := {credit with interests.recipientHasLegitimateInterestInThisCommunication := .yes}

theorem the_communication_exception_can_override_should_know_but_not_actual_knowledge :
    (credit.compensation asOf).established ∧
    (protectedCredit.oughtToKnow asOf).established ∧
    (protectedCredit.privileged asOf).established ∧
    (protectedCredit.compensation asOf).established false ∧
    ({protectedCredit with knowledge.actuallyKnewFalsity := .yes}.compensation asOf).established ∧
    noScope ({protectedCredit with knowledge.actuallyKnewFalsity := .unknown}.compensation asOf) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

private def interference : SexualAutonomyClaim := ⟨harm,key,event "Rechtlich eingeordnete Handlung" 102,.tolerated,
  .yes,.no,.no,.yes,.yes⟩
private def immoral : ImmoralDamageClaim := ⟨harm,key,.yes,⟨key,.damage,100,.yes,.no⟩⟩

theorem a_qualified_inducement_and_actual_intention_to_cause_damage_have_distinct_requirements :
    (interference.qualified .abuseOfDependency asOf).established ∧
    ({interference with mode := .performed,threatCausedThisAct := .yes}.qualified .threat asOf).established ∧
    ({interference with damageFollowsFromThatAct := .no}.compensation asOf).established false ∧
    (immoral.compensation asOf).established ∧
    ({immoral with intent.target := .right .property}.compensation asOf).gaps.any (·.evidence == Evidence.unknown) ∧
    ({immoral with intent.actedIntentionally := .no,intent.wasNegligent := .yes}.compensation asOf).established false := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

private def finding (id source label : String) (guard : Guard) : Branch String :=
  ⟨id,[source],key.loss,label,guard,some harm.damage.atTime⟩

private def report (id desc : String) (findings : List (Branch String)) : PackageCase :=
  ⟨"tort-grounds-" ++ id,desc,findings,some asOf,[],[]⟩

private def rootFinding (r : RightInjury := injury) : Branch String :=
  finding "right" rightsSource "Der Schaden stützt einen Ersatzanspruch aus der konkreten schuldhaften und widerrechtlichen Rechtsgutsverletzung."
    (rightInfringement harm r negligence asOf)

private def statuteFindings (test : ProtectiveLawBreach) (actor : Fault) (loss : Harm := harm) : List (Branch String) := [
  finding "protective-law" protectiveLawSource "Der zurechenbare Schutzgesetzverstoß stützt den Schadensersatz."
    (test.compensation loss actor asOf),
  finding "fault-required" independentFaultSource "Der auch ohne Verschulden mögliche Verstoß erfordert ein gesondert geprüftes Verschulden."
    (test.separateFaultRequired loss asOf),
  finding "fault-satisfied" independentFaultSource "Das für den konkret geprüften Schutzgesetzverstoß erforderliche eigene Verschulden liegt vor."
    (.all [test.separateFaultRequired loss asOf,actor.applies loss (.protectiveNorm test.provision) .intentOrNegligence independentFaultSource])]

private def creditFindings (claim : CreditClaim) : List (Branch String) := [
  finding "credit-knowledge" falseCreditSource "Die erwiesenermaßen unwahre und kreditgefährdende Mitteilung trägt einen Haftungsgrund."
    (claim.communication.base claim.harm asOf),
  finding "credit-should-know" constructiveKnowledgeSource "Die Mitteilung war dem Mitteilenden als unwahr erkennbar."
    (claim.oughtToKnow asOf),
  finding "credit-privilege" legitimateInterestSource "Das berechtigte Interesse bei fehlender Kenntnis der Unwahrheit schließt die Ersatzpflicht aus."
    (claim.privileged asOf),
  ⟨"credit-compensation",[],key.loss,"Der Ersatzanspruch besteht nach Prüfung der Voraussetzungen und der Ausnahme.",claim.compensation asOf,none⟩]

private def inducementFinding (claim : SexualAutonomyClaim) : Branch String :=
  finding "qualified-inducement" sexualAutonomySource "Der erfasste Einfluss auf die sexuelle Selbstbestimmung trägt einen Schadensersatzanspruch."
    (claim.compensation asOf)

private def immoralFinding (claim : ImmoralDamageClaim) : Branch String :=
  finding "immoral-intentional-damage" immoralDamageSource "Die vorsätzliche sittenwidrige Schadenszufügung trägt einen Ersatzanspruch."
    (claim.compensation asOf)

def package : Package := ⟨"tort-foundations","Deliktische Anspruchsgrundlagen nach §§ 823–826 BGB",[
  report "right-damaged" "Die Sache des Betroffenen wird fahrlässig durch eine konkret zugeordnete Handlung beschädigt." [rootFinding],
  report "wrong-injury-cause" "Die Eigentumsverletzung geht auf eine andere Handlung zurück als den hierfür angeführten Vorgang."
    [rootFinding {injury with infringementWasCausedByThisConduct := .no}],
  report "lawful-interference" "Die konkrete Rechtsgutsverletzung war nach rechtlicher Beurteilung erlaubt."
    [rootFinding {injury with unlawfullyInfringedInThisScope := .no}],
  report "norm-can-be-breached-without-fault" "Die synthetische Schutzvorschrift kann auch ohne Verschulden verletzt werden. Für diesen Verstoß ist Fahrlässigkeit belegt."
    (statuteFindings breach safetyFault),
  report "fault-absent" "Gleicher konkreter Verstoß gegen die synthetische Schutzvorschrift. Beide Verschuldensformen sind widerlegt."
    (statuteFindings breach {safetyFault with wasNegligent := .no}),
  report "actual-protective-law" "Die konkrete rechtliche Prüfung des Straftatbestands der fahrlässigen Körperverletzung belegt zugleich das Verschulden."
    ((statuteFindings embedded embeddedFault bodyHarm).map (fun result => {result with subject := bodyKey.loss})),
  report "fault-disputed" "Ein zweiter rechtlicher Befund widerspricht dem im Straftatbestand belegten Verschulden."
    ((statuteFindings embedded {embeddedFault with wasNegligent := .no} bodyHarm).map (fun result => {result with subject := bodyKey.loss})),
  report "credit-negligence" "Eine unzutreffende Angabe zu einer Kreditschuld führt zu einem konkreten Schaden. Der Mitteilende musste die Unwahrheit kennen."
    (creditFindings credit),
  report "credit-truthful" "Die beurteilte Tatsachenbehauptung ist nach ausdrücklicher Feststellung wahr."
    (creditFindings {credit with communication.thisStatementIsFalse := .no}),
  report "credit-privilege" "Die Bank hat ein rechtlich festgestelltes berechtigtes Interesse. Der Mitteilende kennt die Unwahrheit tatsächlich nicht."
    (creditFindings protectedCredit),
  report "credit-knows" "Trotz berechtigten Interesses der Bank kennt der Mitteilende die Unwahrheit." (creditFindings
    {protectedCredit with knowledge.actuallyKnewFalsity := .yes}),
  report "abuse-linked" "Die ausdrücklich eingeordnete Duldung und der konkrete Schaden folgen dem Missbrauch des Abhängigkeitsverhältnisses."
    [inducementFinding interference],
  report "threat-linked" "Die tatsächlich vorgenommene Handlung beruht nach den Feststellungen auf einer rechtlich eingeordneten Drohung."
    [inducementFinding {interference with mode := .performed,threatCausedThisAct := .yes,abuseOfDependencyCausedThisAct := .no}],
  report "deceit-linked" "Die rechtlich eingeordnete Handlung wurde durch festgestellte Hinterlist herbeigeführt."
    [inducementFinding {interference with mode := .performed,deceitCausedThisAct := .yes,abuseOfDependencyCausedThisAct := .no}],
  report "damage-unrelated" "Der bezeichnete Schaden folgt aus einem davon unabhängigen Vorgang."
    [inducementFinding {interference with damageFollowsFromThatAct := .no}],
  report "intentional-immoral" "Die schädigende Person verursacht den konkreten Schaden vorsätzlich und in als sittenwidrig beurteilter Weise."
    [immoralFinding immoral],
  report "only-negligent" "Der Schaden wurde in der erfassten Weise fahrlässig verursacht. Vorsatz hinsichtlich des Schadens ist widerlegt."
    [immoralFinding {immoral with intent.actedIntentionally := .no,intent.wasNegligent := .yes}]
]⟩

end GermanLegalLean.BGB.TortFoundationsCases
