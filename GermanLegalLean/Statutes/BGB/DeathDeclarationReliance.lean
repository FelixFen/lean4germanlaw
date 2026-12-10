import GermanLegalLean.Statutes.BGB.InheritanceCertificateReliance

namespace GermanLegalLean.BGB.DeathDeclarationReliance

open CompulsoryShareBasics (fact gap emit)
open CompulsoryShareDeprivation (strictlyBefore)
open PerformanceBreach (Occurrence)
open InheritanceCertificates (Estate Certificate Possession Share)
open InheritanceCertificateReliance (TrafficAct TrafficKey AssumedDeathRef)

abbrev actSource := "bgb.2370.1.1.apparent-heir-of-mistaken-death-determination-is-protected-for-specified-acts"
abbrev errorKnowledgeSource := "bgb.2370.1.1.third-party-knows-the-death-determination-is-wrong"
abbrev reversalKnowledgeSource := "bgb.2370.1.1.third-party-knows-the-death-determination-has-been-reversed"
abbrev formalReturnSource := "bgb.2370.2.1.living-person-with-formal-death-determination-has-rights-under-section2362"
abbrev otherwiseReturnSource := "bgb.2370.2.2.living-person-whose-death-was-wrongly-assumed-without-formal-determination-has-the-same-rights"

inductive DecisionKind where
  | declarationOfDeath | judicialFindingOfTimeOfDeath
  deriving BEq, Repr

def DecisionKind.label : DecisionKind → String
  | .declarationOfDeath => "Todeserklärung"
  | .judicialFindingOfTimeOfDeath => "Feststellung der Todeszeit"

structure FormalKey where
  caseId : String
  estate : String
  person : String
  decisionId : String
  court : String
  orderEvent : String
  orderedAt : Tick
  presumedDeath : Tick
  legalEffectId : String
  legalEffectAt : Tick
  kind : DecisionKind
  deriving BEq, Repr

structure FormalDecision where
  estate : Estate
  court : String
  decisionId : String
  kind : DecisionKind
  declaredDateOfDeath : Tick
  ordered : Occurrence
  becameOperative : Occurrence
  legalDecisionUnderVerschGAboutThisNamedPersonAndTime : Evidence := .unknown
  deriving Repr

def FormalDecision.key (d : FormalDecision) : FormalKey :=
  ⟨d.estate.caseId,d.estate.estate,d.estate.decedent,d.decisionId,d.court,d.ordered.name,d.ordered.atTime,d.declaredDateOfDeath,
    d.becameOperative.name,d.becameOperative.atTime,d.kind⟩

def FormalDecision.assumedFall (d : FormalDecision) : AssumedDeathRef :=
  ⟨d.estate.caseId,d.estate.estate,d.estate.decedent,d.decisionId,d.court,d.ordered.name,d.ordered.atTime,
    d.becameOperative.name,d.becameOperative.atTime,d.declaredDateOfDeath,d.kind.label⟩

def FormalDecision.effectiveBy (d : FormalDecision) (when : Tick) (source : String) : Guard := .all [
  d.estate.identified source,
  .check "Es gibt einen individualisierten Beschluss des bezeichneten Gerichts zur beurteilten Person"
    (!d.court.isEmpty && !d.decisionId.isEmpty && !d.ordered.name.isEmpty && !d.becameOperative.name.isEmpty &&
      when ≤ d.estate.asOf && d.declaredDateOfDeath ≤ d.ordered.atTime),
  d.ordered.observed when "Gerichtliche Entscheidung über Todeserklärung oder Todeszeitfeststellung" [source],
  d.becameOperative.observed when "Rechtlich bestätigtes Wirksamwerden der konkret bezeichneten VerschG-Entscheidung" [source],
  (if d.ordered.established == .yes && d.becameOperative.established == .yes && d.ordered.name == d.becameOperative.name &&
      d.ordered.atTime != d.becameOperative.atTime then
      fact source "Erlass und Wirksamkeit desselben Beschlusses tragen dieselbe Ereigniskennung mit verschiedenen Zeiten" .disputed
   else .check "Der Beschluss wurde frühestens mit seinem Erlass wirksam" (d.ordered.atTime ≤ d.becameOperative.atTime)),
  fact source "Art, Person, konkrete festgestellte Todeszeit und Wirksamkeit nach dem Verschollenheitsgesetz gelten für diesen Beschluss"
    d.legalDecisionUnderVerschGAboutThisNamedPersonAndTime]

structure Reality where
  forDecision : FormalKey
  person : String
  livingEvidence : Option Occurrence := none
  actualDeath : Option Occurrence := none
  exhaustiveReviewRulesOutAnyMismatch : Evidence := .unknown
  deriving Repr

def Reality.wrongTime (r : Reality) (d : FormalDecision) : Guard :=
  let s := actSource
  if r.forDecision != d.key || r.person != d.estate.decedent then
    gap s "Die tatsächlichen Lebens- und Todesnachweise betreffen die in dieser VerschG-Akte genannte Person"
  else
    let survived := r.livingEvidence.elim (gap s "Die Person war nach dem gesetzlich angenommenen Todeszeitpunkt nachweislich noch am Leben") (fun event =>
      .all [.check "Der konkret beobachtete Lebensnachweis ist bezeichnet" !event.name.isEmpty,
        event.observed d.estate.asOf "Die konkret bezeichnete Person lebte zum belegten Zeitpunkt" [s],
        .check "Der tatsächliche Lebensnachweis liegt nach dem bescheinigten Todeszeitpunkt" (d.declaredDateOfDeath < event.atTime)])
    let verifiedDeath := fun (event : Occurrence) =>
      .all [.check "Der konkret beobachtete frühere Tod ist eindeutig bezeichnet" !event.name.isEmpty,
        event.observed d.estate.asOf "Tatsächlicher Tod dieser Person" [s]]
    let different := r.actualDeath.elim (gap s "Die tatsächliche Todeszeit gerade dieser Person ist belegt") (fun event =>
      .all [verifiedDeath event,.check "Der nachgewiesene Tod liegt zu einer anderen Zeit als die rechtlich angenommene Todeszeit"
        (event.atTime != d.declaredDateOfDeath)])
    let exactDate := r.actualDeath.any (fun event => (verifiedDeath event).established && event.atTime == d.declaredDateOfDeath)
    let conflictingEvents := match r.livingEvidence,r.actualDeath with
      | some alive,some dead =>
        alive.established == .yes && dead.established == .yes &&
          alive.atTime ≤ d.estate.asOf && dead.atTime ≤ d.estate.asOf &&
          (dead.atTime < alive.atTime || alive.name == dead.name)
      | _,_ => false
    if conflictingEvents || (r.exhaustiveReviewRulesOutAnyMismatch == .yes &&
        (survived.established || different.established)) then
      fact s "Zugeordnete Lebens- und Todesnachweise oder die Beurteilung der Zeitabweichung widersprechen einander" .disputed
    else if r.exhaustiveReviewRulesOutAnyMismatch == .yes || exactDate then .bottom
    else if r.exhaustiveReviewRulesOutAnyMismatch == .disputed then
      fact s "Abweichung der angenommenen von der tatsächlichen Todeszeit ist streitig" .disputed
    else .any [survived,different,gap s "Ob der bestimmte Todeszeitpunkt von der tatsächlichen Zeit abweicht, ist noch nicht vollständig ausgewertet"]

structure WouldInherit where
  decision : FormalKey
  person : String
  successionReason : String
  hypotheticalShare : Share
  actuallyWouldBeHeirIfThisSpecificDateAndDeathWereCorrect : Evidence := .unknown
  authorityForThisActAsCoheir : Option (TrafficKey × String × Evidence) := none
  deriving Repr

def WouldInherit.establishedFor (h : WouldInherit) (d : FormalDecision) (a : TrafficAct) : Guard := .all [
  .check "Hypothetische Erbenstellung betrifft denselben Fall, genau dieselbe festgestellte Todeszeit und die wirklich handelnde Person"
    (h.decision == d.key && h.person == a.apparent && d.estate.caseId == a.estate.caseId &&
      d.estate.estate == a.estate.estate && d.estate.decedent == a.estate.decedent &&
      d.estate.asOf == a.estate.asOf && !h.successionReason.isEmpty && h.hypotheticalShare.legallyAdmissible),
  fact actSource "Diese konkrete Person wäre im genau geprüften Umfang unter der im Beschluss bezeichneten Zeit Erbe"
    h.actuallyWouldBeHeirIfThisSpecificDateAndDeathWereCorrect,
  match h.hypotheticalShare with
  | .sole => .top
  | _ => h.authorityForThisActAsCoheir.elim
    (gap actSource "Aus der hypothetischen Miterbenstellung allein folgt keine Befugnis am konkreten Gegenstand")
    (fun (act, basis, support) => .all [
      .check "Die hinsichtlich der hypothetischen Miterbenrolle geprüfte Befugnis gehört zu genau diesem Vorgang"
        (act == a.key && !basis.isEmpty),
      fact actSource "Die für den konkret geprüften Vorgang nötige Befugnis oder Mitwirkung der hypothetischen Miterben ist festgestellt" support])]

structure Reversal where
  decision : FormalKey
  reversalId : String
  effective : Occurrence
  legalReversalOfThisSpecificDecision : Evidence := .unknown
  deriving Repr

def Reversal.beforeTransaction (r : Reversal) (d : FormalDecision) (a : TrafficAct) : Guard := .all [
  .check "Die gerichtlich bestätigte Aufhebung betrifft genau die maßgebliche Todeserklärung oder Todeszeitfeststellung"
    (r.decision == d.key && !r.reversalId.isEmpty && !r.effective.name.isEmpty),
  r.effective.observed a.transaction.atTime "Wirksamwerden der genau zugeordneten Aufhebung" [reversalKnowledgeSource],
  strictlyBefore d.becameOperative r.effective reversalKnowledgeSource "Gerichtliche Aufhebung folgt der zuvor wirksam gewordenen Entscheidung",
  strictlyBefore r.effective a.transaction reversalKnowledgeSource "Die nachweislich aufgehobene Entscheidung war vor dem konkreten Rechtsgeschäft aufgehoben",
  fact reversalKnowledgeSource "Aufhebung ist bei Abgabe dieses Rechtsgeschäfts rechtlich wirksam" r.legalReversalOfThisSpecificDecision]

def Reversal.contradictsKnowledgeOfAnEarlierReversal (r : Reversal) (d : FormalDecision) (a : TrafficAct) : Bool :=
  r.decision == d.key && !r.reversalId.isEmpty && !r.effective.name.isEmpty && r.effective.established == .yes &&
    r.legalReversalOfThisSpecificDecision == .yes && a.transaction.atTime < r.effective.atTime && r.effective.atTime ≤ a.estate.asOf

inductive ReversalKnowledge where
  | noKnowledgeAfterReview (actualKnowledgeOfReversalExcluded : Evidence)
  | assessedSpecificReversal (reversal : Reversal) (knownAtTransaction : Evidence)
  | unknown | disputed
  deriving Repr

structure Knowledge where
  decision : FormalKey
  transaction : TrafficKey
  knewAboutInaccuracyAtTransaction : Evidence := .unknown
  reversal : ReversalKnowledge := .unknown
  deriving Repr

def Knowledge.bound (k : Knowledge) (d : FormalDecision) (a : TrafficAct) : Bool :=
  k.decision == d.key && k.transaction == a.key

def Knowledge.admits (k : Knowledge) (d : FormalDecision) (a : TrafficAct) : Guard :=
  if !k.bound d a then gap actSource "Kenntnis wurde für exakt den Vorgang, dieselbe Entscheidung und die konkrete beteiligte Person beurteilt"
  else .all [.deny (fact errorKnowledgeSource "Der Dritte kannte die maßgebliche Unrichtigkeit der Todeserklärung oder Todeszeitfeststellung beim Vorgang"
      k.knewAboutInaccuracyAtTransaction),
    match k.reversal with
    | .noKnowledgeAfterReview e => fact reversalKnowledgeSource
        "Kenntnis des Dritten von der Aufhebung bei der konkret beurteilten Handlung ist ausgeschlossen" e
    | .assessedSpecificReversal r e =>
      let verified := r.beforeTransaction d a
      if verified.established then .deny (fact reversalKnowledgeSource
        "Der Dritte kannte die Aufhebung der konkret bezeichneten Entscheidung beim Vorgang" e)
      else if (e == .yes && r.contradictsKnowledgeOfAnEarlierReversal d a) || verified.gaps.any (·.evidence == .disputed) then
        fact reversalKnowledgeSource "Zuordnung oder Eintritt der als bekannt angegebenen Aufhebung ist streitig" .disputed
      else gap reversalKnowledgeSource "Ob eine beim Vorgang rechtlich erhebliche gerichtliche Aufhebung bekannt war, ist für genau diesen Fall ermittelt"
    | .unknown => gap reversalKnowledgeSource "Kenntnis des Dritten von der Aufhebung ist für den konkret beurteilten Vorgang geklärt"
    | .disputed => fact reversalKnowledgeSource "Die Kenntnis von der relevanten Aufhebung ist zum Vorgangszeitpunkt streitig" .disputed]

structure Reliance where
  formal : FormalDecision
  real : Reality
  wouldInherit : WouldInherit
  act : TrafficAct
  knowledge : Knowledge
  deriving Repr

def Reliance.condition (r : Reliance) : Guard := .all [
  r.formal.effectiveBy r.act.transaction.atTime actSource,
  strictlyBefore r.formal.ordered r.act.transaction actSource "Die gerichtliche Todesentscheidung ist ein vom Verkehrsgeschäft verschiedener vorausgehender Vorgang",
  strictlyBefore r.formal.becameOperative r.act.transaction actSource "Die VerschG-Entscheidung gilt bereits vor dem konkret beurteilten Vorgang",
  r.real.wrongTime r.formal,r.wouldInherit.establishedFor r.formal r.act,
  r.act.covered (some r.formal.assumedFall)]

def Reliance.protected (r : Reliance) : Guard := .all [r.condition,r.knowledge.admits r.formal r.act]

def Reliance.findings (r : Reliance) : List (Branch String) :=
  let d := r.formal
  let a := r.act
  let subject := d.kind.label ++ " · " ++ d.decisionId ++ " · " ++ a.other ++ " · " ++ a.apparent ++ " · " ++ a.target.id ++ " · " ++ a.direction.description
  let time := some a.transaction.atTime
  [emit "2370-third-party-reliance-on-mistaken-death-determination-without-needing-certificate" subject
    "Die unter der rechtlich festgelegten Todeszeit als Erbe berufene Person gilt für diesen konkret geprüften Vorgang zugunsten des Dritten als Erbe."
    actSource r.protected time,
   emit "2370-knowledge-of-the-relevant-mistake-excludes-protection" subject
    "Die beim konkret bezeichneten Vorgang vorhandene Kenntnis von der Unrichtigkeit schließt den Schutz des Dritten nach § 2370 aus."
    errorKnowledgeSource (.all [r.condition,.check "Kenntnis ist genau diesem Vorgang zugeordnet" (r.knowledge.bound d a),
      fact errorKnowledgeSource "Kenntnis vom einschlägigen Fehler ist vorhanden" r.knowledge.knewAboutInaccuracyAtTransaction]) time,
   emit "2370-knowledge-of-reversal-excludes-protection" subject
    "Die bei dem konkret bezeichneten Vorgang vorhandene Kenntnis von der wirksamen Aufhebung dieser Entscheidung schließt den Schutz des Dritten aus."
    reversalKnowledgeSource (.all [r.condition,.check "Kenntnis ist genau diesem Vorgang zugeordnet" (r.knowledge.bound d a),
      match r.knowledge.reversal with
      | .assessedSpecificReversal x e => .all [x.beforeTransaction d a,fact reversalKnowledgeSource "Kenntnis von der einschlägigen Aufhebung ist vorhanden" e]
      | .noKnowledgeAfterReview e => .deny (fact reversalKnowledgeSource "Kenntnis von der einschlägigen Aufhebung ist ausgeschlossen" e)
      | .unknown => gap reversalKnowledgeSource "Kenntnis von der einschlägigen Aufhebung des konkreten Beschlusses ist ermittelt"
      | .disputed => fact reversalKnowledgeSource "Kenntnis von der einschlägigen Aufhebung ist streitig" .disputed]) time]

inductive MistakenAssumption where
  | underFormalDecision (f : FormalDecision)
  | withoutFormalDecision (errorId : String) (mistakenDeathAssumedAt : Occurrence)
      (noRelevantFormalDecisionAndErrorUnderThisRecordEstablished : Evidence)
  | unknown | disputed
  deriving Repr

def MistakenAssumption.source : MistakenAssumption → String
  | .withoutFormalDecision .. => otherwiseReturnSource
  | _ => formalReturnSource

structure LivingRemedies where
  certificate : Certificate
  person : String
  assumption : MistakenAssumption
  proofAtAssessment : Occurrence
  personActuallyAliveAtThisAssessment : Evidence := .unknown
  concreteCertificateWasIssuedOnThisAssumedDeath : Evidence := .unknown
  holder : Option Possession := none
  deriving Repr

def LivingRemedies.basis (l : LivingRemedies) : Guard :=
  let c := l.certificate
  let time := c.estate.asOf
  let s := l.assumption.source
  .all [c.existedBy time s,
    .check "Die tatsächlich erteilte Urkunde ist ein Erbschein über den angeblichen Nachlass der konkret lebenden Person"
      (c.contents.kind == .heirship && l.person == c.estate.decedent && !l.proofAtAssessment.name.isEmpty &&
        l.proofAtAssessment.atTime == time),
    (if c.issued.established == .yes && l.proofAtAssessment.established == .yes && c.issued.name == l.proofAtAssessment.name then
      fact s "Erteilung und tatsächlicher Lebensnachweis sind als getrennte Vorgänge mit derselben Kennung belegt" .disputed
    else .top),
    l.proofAtAssessment.observed time "Diese Person lebt bei der Prüfung ihrer Rechte tatsächlich noch" [s],
    fact s "Der Lebensnachweis betrifft die als verstorben behandelte Person am konkreten Stichtag" l.personActuallyAliveAtThisAssessment,
    fact s "Der tatsächlich ausgegebene Erbschein beruht auf genau dieser unrichtigen Annahme vom Tod der bezeichneten Person"
      l.concreteCertificateWasIssuedOnThisAssumedDeath,
    match l.assumption with
    | .underFormalDecision d => .all [d.effectiveBy c.issued.atTime s,
      .check "Der unrichtige Erbschein beruht genau auf dieser VerschG-Entscheidung für denselben angeblichen Erbfall"
        (d.estate.caseId == c.estate.caseId && d.estate.estate == c.estate.estate && d.estate.decedent == l.person &&
          d.estate.asOf == c.estate.asOf),
      strictlyBefore d.ordered l.proofAtAssessment s "Erlass der formellen Todesentscheidung und späterer Lebensnachweis sind getrennte Vorgänge",
      strictlyBefore d.becameOperative l.proofAtAssessment s "Wirksamwerden der formellen Todesentscheidung und anschließender Lebensnachweis sind getrennt zugeordnet",
      strictlyBefore d.becameOperative c.issued s "Der Erbschein baut auf der vor seiner Erteilung wirksam gewordenen Todesfeststellung auf"]
    | .withoutFormalDecision reason assumption assessed => .all [
      .check "Der tatsächliche Vorgang der fehlerhaften Annahme ohne VerschG-Beschluss ist genau bezeichnet"
        (!reason.isEmpty && !assumption.name.isEmpty),
      assumption.observed c.issued.atTime "Konkrete fehlerhafte Annahme vom Tod der betreffenden Person" [s],
      strictlyBefore assumption l.proofAtAssessment s "Frühere Todesannahme und späterer Lebensnachweis sind verschiedene Vorgänge",
      strictlyBefore assumption c.issued s "Die fehlerhafte Annahme lag der danach erfolgten Erteilung zugrunde",
      fact s "Ein rechtlich maßgeblicher VerschG-Beschluss fehlt nach vollständiger Prüfung. Diese Todesannahme ohne Beschluss ist nachweislich unrichtig"
        assessed]
    | .unknown => gap s "Fehlerhafter förmlicher Beschluss oder konkret anderweitige fehlerhafte Todesannahme ist festgestellt"
    | .disputed => fact s "Ursache der für den bezeichneten Erbschein falschen Todesannahme ist streitig" .disputed]

def LivingRemedies.returnClaim (l : LivingRemedies) : Guard := .all [l.basis,
  l.holder.elim (gap l.assumption.source "Person, die den konkret erteilten unrichtigen Erbschein besitzt, ist festgestellt")
    (fun p => .all [p.returnSubject l.certificate l.certificate.estate.asOf l.assumption.source,
      .check "Der Besitzer ist von der berechtigten lebenden Person verschieden" (p.currentHolder != l.person)])]

def LivingRemedies.informationClaim (l : LivingRemedies) : Guard := .all [l.basis,
  .check "Ursprünglicher Erteilungsempfänger und berechtigte lebende Person sind eindeutig verschieden"
    (l.certificate.issuedTo != l.person)]

def LivingRemedies.findings (l : LivingRemedies) : List (Branch String) :=
  let c := l.certificate
  let subject := c.version ++ " · " ++ l.person
  let time := some c.estate.asOf
  [emit "2370-living-person-can-request-the-incorrect-certificate-be-returned-to-court"
    (subject ++ " · " ++ l.holder.elim "Besitzer noch zu bestimmen" (·.currentHolder) ++ " · " ++ c.estate.probateCourt)
    "Die zu Unrecht als verstorben behandelte lebende Person kann vom tatsächlichen Besitzer die Herausgabe der konkret erteilten Urkunde an das Nachlassgericht verlangen."
    l.assumption.source l.returnClaim time,
   emit "2370-original-certificate-recipient-owes-information-to-the-living-person" (subject ++ " · " ++ c.issuedTo)
    "Der konkret bezeichnete ursprüngliche Erteilungsempfänger muss der lebenden Person Auskunft über Bestand und Verbleib der Gegenstände geben."
    l.assumption.source l.informationClaim time]

namespace Examples

open InheritanceCertificates.Examples (estate certificate courtEvent)

def declaration : FormalDecision := ⟨estate,"Verschollenheitsgericht Maarn","VerschG-Beschluss VT55",
  .declarationOfDeath,64,courtEvent "Gerichtliche Entscheidung VT55" 175,courtEvent "Wirksamwerden VT55" 297,.yes⟩
private def datedDeath : FormalDecision := {declaration with kind := .judicialFindingOfTimeOfDeath,decisionId := "Todeszeitfeststellung ZT77"}

def transfer (d : FormalDecision) : TrafficAct :=
  let old := InheritanceCertificateReliance.Examples.act
  {old with transaction := courtEvent "Übereignung aus angenommenem Nachlass" 490,objectBasis := .onAssumedDeath d.assumedFall .yes}

def applied (d : FormalDecision) (a : TrafficAct) (reality : Reality) : Reliance :=
  let title : WouldInherit := ⟨d.key,a.apparent,"Unter dieser Todeszeit geprüfte Alleinerbeneinsetzung",.sole,.yes,none⟩
  ⟨d,reality,title,a,⟨d.key,a.key,.no,.noKnowledgeAfterReview .yes⟩⟩

private def stillAlive (d : FormalDecision) : Reality := ⟨d.key,estate.decedent,
  some (courtEvent "Tatsächlicher Lebensnachweis" 710),none,.unknown⟩
private def errorWithSurvival : Reliance := applied declaration (transfer declaration) (stillAlive declaration)
private def actualEarlierDeath : Reality := ⟨datedDeath.key,estate.decedent,none,
  some (courtEvent "Tatsächlicher Tod schon vor der festgesetzten Zeit" 47),.unknown⟩
private def errorWithEarlierDeath : Reliance := applied datedDeath (transfer datedDeath) actualEarlierDeath
private def errorWithLaterDeath : Reliance := {errorWithEarlierDeath with real.actualDeath := some (courtEvent "Amtlich festgestellter späterer Tod" 721)}
private def noError : Reliance := {errorWithSurvival with real := ⟨declaration.key,estate.decedent,none,
  some (courtEvent "Tatsächlich richtige Todeszeit" declaration.declaredDateOfDeath),.unknown⟩}
private def unknownSurvival : Reliance := {errorWithSurvival with real.livingEvidence := none}
private def conflictingEvidence : Reliance := {errorWithSurvival with real.actualDeath := some (courtEvent "Widersprüchlicher Todesbericht" 47)}
private def knowsError : Reliance := {errorWithSurvival with knowledge.knewAboutInaccuracyAtTransaction := .yes}
private def reversal : Reversal := ⟨declaration.key,"Aufhebung des konkreten Beschlusses AU8",
  courtEvent "Bekannte gerichtliche Aufhebung" 429,.yes⟩
private def knowsReversal : Reliance := {errorWithSurvival with knowledge.reversal := .assessedSpecificReversal reversal .yes}
private def neverKnewReversal : Reliance := {errorWithSurvival with knowledge.reversal := .assessedSpecificReversal reversal .no}
private def laterReversal : Reliance := {errorWithSurvival with knowledge.reversal := .assessedSpecificReversal {reversal with effective.atTime := 612} .yes}
private def otherNominee : Reliance := {errorWithSurvival with wouldInherit.person := "Nicht auftretende andere Person"}
private def noMiterbenAuthority : Reliance := {errorWithSurvival with wouldInherit.hypotheticalShare := .jointWithoutStatedShares}
private def claim : InheritanceCertificateReliance.Target := InheritanceCertificateReliance.Examples.estateRight
private def paysOnClaim : Reliance :=
  let issued := transfer declaration
  let a := {issued with target := claim,direction := .paying .yes (.money 25000 "EUR" "Bezeichnete offene Rate TL5")}
  applied declaration a (stillAlive declaration)
private def otherActOnClaim : Reliance :=
  let issued := transfer declaration
  let a := {issued with target := claim,direction := .otherwiseDisposing "Zugeordnete Änderung der Sicherung der Nachlassforderung" .yes .yes}
  applied declaration a (stillAlive declaration)

private def live : LivingRemedies := ⟨certificate,estate.decedent,.underFormalDecision declaration,
  courtEvent "Amtlich bestätigter persönlicher Lebensnachweis" estate.asOf,.yes,.yes,
  some ⟨certificate.key,"Späterer Besitzer Samir",estate.asOf,.yes⟩⟩
private def noHolder : LivingRemedies := {live with holder := none}
private def withoutCourt : LivingRemedies :=
  let assumptions := MistakenAssumption.withoutFormalDecision "Dokumentierte irrtümliche Todesannahme D63"
    (courtEvent "Fehlerhafte Todesannahme D63" 300) .yes
  {live with assumption := assumptions}
private def otherRelationship : LivingRemedies := {live with assumption := .underFormalDecision {declaration with estate.decedent := "Ganz andere Person"}}
private def notAlive : LivingRemedies := {live with personActuallyAliveAtThisAssessment := .no}

set_option maxHeartbeats 70000000
set_option maxRecDepth 18000

theorem mistaken_death_time_protects_an_identified_third_without_a_certificate :
    errorWithSurvival.protected.established && errorWithEarlierDeath.protected.established && errorWithLaterDeath.protected.established &&
    paysOnClaim.protected.established && otherActOnClaim.protected.established &&
    noError.protected.established false && !unknownSurvival.protected.established && !noMiterbenAuthority.protected.established &&
    otherNominee.protected.established false := by decide +kernel

theorem knowledge_of_the_error_or_a_linked_effective_reversal_is_independent_of_actual_error :
    knowsError.protected.established false && knowsReversal.protected.established false &&
    neverKnewReversal.protected.established && laterReversal.protected.gaps.any (·.evidence == .disputed) &&
    conflictingEvidence.protected.gaps.any (·.evidence == .disputed) := by decide +kernel

theorem both_living_person_routes_keep_the_two_section2362_roles_separate :
    live.returnClaim.established && live.informationClaim.established &&
    withoutCourt.returnClaim.established && withoutCourt.informationClaim.established &&
    !noHolder.returnClaim.established && noHolder.informationClaim.established &&
    otherRelationship.returnClaim.established false && notAlive.informationClaim.established false := by decide +kernel

private def row (id description : String) (findings : List (Branch String)) : PackageCase :=
  ⟨"ICDE-" ++ id,description,findings,some estate.asOf,[],
   ["Die rechtlich festgelegte und die tatsächliche Todeszeit sind getrennte Daten. Gerichtliche Entscheidung, konkrete Erbscheinversion und Rechtsgeschäft haben eigene Identitäten."]⟩

def cases : List PackageCase := [
  row "SURVIVED-DECLARED-DEATH-WITHOUT-CERTIFICATE" "Gerichtliche Todeserklärung, tatsächliches Überleben und genau die Person, die unter der Todeserklärung Erbe wäre, sind bestätigt. Im Verkehrsvorgang wird kein Erbschein benötigt." errorWithSurvival.findings,
  row "DIED-BEFORE-JUDICIALLY-PRESUMED-DATE" "Die tatsächlich gestorbene Person war bei der festgestellten Todeszeit schon seit einem früheren Zeitpunkt tot." errorWithEarlierDeath.findings,
  row "PROVED-DEATH-TOOK-PLACE-LATER" "Der tatsächliche Todeszeitpunkt liegt nach der früher festgestellten Zeit. Der bestätigte Todesnachweis legt selbst die Abweichung offen." errorWithLaterDeath.findings,
  row "RENDERED-PERFORMANCE-IN-RELIANCE-ON-DEATH-DECLARATION" "Der Schuldner bewirkt die genau bestimmte Zahlung auf die der Todeserklärung nach zur Erbschaft gehörende Forderung." paysOnClaim.findings,
  row "OTHER-DISPOSITION-FOR-DEATH-TIME-ESTATE" "Der Dritte nimmt ein genau bezeichnetes Geschäft über das Nachlassrecht in einer nach § 2367 einschlägigen Form vor." otherActOnClaim.findings,
  row "DATED-DEATH-WAS-ACCURATE" "Die vollständige Prüfung ergibt keinen Unterschied zwischen rechtlich festgelegter und tatsächlicher Todeszeit." noError.findings,
  row "ACTUAL-SURVIVAL-OPEN" "Ein wirksamer Beschluss liegt vor, der tatsächliche frühere Tod oder ein späteres Fortleben bleibt offen." unknownSurvival.findings,
  row "TWO-CONFIRMED-INCOMPATIBLE-LIFE-EVENTS" "Ein endgültiger Todesnachweis und ein ausdrücklich späterer Lebensnachweis sind positiv auf dieselbe Person bezogen." conflictingEvidence.findings,
  row "ACQUIRER-KNOWS-CONCRETE-ERROR" "Der Dritte kennt beim Rechtsgeschäft nachweislich die Unrichtigkeit der bezeichneten Todeserklärung." knowsError.findings,
  row "ACQUIRER-KNOWS-PRIOR-REVERSAL" "Der Dritte kannte vor der beurteilten Verfügung die wirksame Aufhebung des konkret bezeichneten Beschlusses." knowsReversal.findings,
  row "PRIOR-REVERSAL-NOT-KNOWN-BY-ACQUIRER" "Der konkret bezeichnete Beschluss war aufgehoben. Der Dritte wusste beim Geschäft nachweislich nichts von der Aufhebung oder Unrichtigkeit." neverKnewReversal.findings,
  row "CONFIRMED-REVERSAL-ONLY-AFTER-CLAIMED-KNOWLEDGE" "Die Akte bestätigt erst nach dem Geschäft die wirksame Aufhebung, trägt aber auf dasselbe Ereignis bezogene vorherige Kenntnis ein." laterReversal.findings,
  row "OTHER-HYPOTHETICAL-HEIR" "Unter der festgestellten Todeszeit wäre eine andere Person Erbe als die konkret tatsächlich handelnde." otherNominee.findings,
  row "STILL-ALIVE-AFTER-CERTIFICATE-ON-FORMAL-DEATH-DECLARATION" "Die Person lebt nachweislich. Auf Basis des VerschG-Beschlusses wurde tatsächlich ein Erbschein ausgegeben. Besitzer und Ausgabeempfänger sind verschieden." live.findings,
  row "CERTIFICATE-RECIPIENT-KNOWN-CURRENT-POSSESSION-OPEN" "Der ursprünglich bekannte Erteilungsempfänger kann Auskunft schulden. Der Besitzer ist ungeklärt." noHolder.findings,
  row "IRRONEOUS-ASSUMPTION-WITHOUT-FORMAL-DECLARATION" "Die eindeutig lebende Person wurde bei Erteilung des Erbscheins ohne einschlägigen gerichtlichen Beschluss zu Unrecht für tot gehalten." withoutCourt.findings]

end Examples

def package : Package := ⟨"death-declaration-reliance","Öffentlicher Glaube bei unrichtiger Todeserklärung und Rechte der tatsächlich lebenden Person",Examples.cases⟩

end GermanLegalLean.BGB.DeathDeclarationReliance
