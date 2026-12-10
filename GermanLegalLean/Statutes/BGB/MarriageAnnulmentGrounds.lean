import GermanLegalLean.Statutes.BGB.MarriageAnnulmentExclusions
import GermanLegalLean.Statutes.BGB.MarriageCelebration

namespace GermanLegalLean.BGB.MarriageAnnulmentGrounds

open MarriageImpediments (Case Key PersonAt PriorUnion DescentReview)
open MarriageCelebration (Declarations)
open MarriageAnnulmentExclusions (Ground GroundReview)
open KinshipAndParentage (Event)

abbrev courtSource := "bgb.1313.1.annulment-by-judicial-decision-on-application"
abbrev finalitySource := "bgb.1313.2.marriage-dissolved-when-annulment-decision-final"
abbrev requirementsSource := "bgb.1313.3.statutory-grounds-and-requirements-of-annulment"
abbrev minoritySource := "bgb.1314.1.1.1.annulment-for-marrying-a-minor-aged-at-least-sixteen"
abbrev prohibitionSource := "bgb.1314.1.1.2.annulment-for-capacity-union-kinship-or-declaration-violation"
abbrev unconsciousSource := "bgb.1314.2.1.1.unconsciousness-or-temporary-mental-disturbance"
abbrev ignoranceSource := "bgb.1314.2.1.2.spouse-did-not-realize-it-was-a-marriage"
abbrev fraudSource := "bgb.1314.2.1.3.intentional-deceit-causing-marriage"
abbrev assetFraudSource := "bgb.1314.2.1.3.no-annulment-for-financial-deceit"
abbrev outsiderFraudSource := "bgb.1314.2.1.3.no-annulment-for-third-party-deceit-without-spouses-knowledge"
abbrev threatSource := "bgb.1314.2.1.4.unlawful-threat-causing-marriage"
abbrev shamSource := "bgb.1314.2.1.5.shared-intention-to-exclude-marital-obligations"

private def fact (refs : List String) (label : String) (value : Evidence) : Guard := .fact label value refs

private def emit (id subject outcome : String) (refs : List String) (guard : Guard) (time : Option Tick := none) :
    Branch String :=
  ⟨id, refs, subject, outcome, guard, if guard.established then time else none⟩

private def establishedEvidence (p : Guard) : Evidence :=
  if p.established then .yes
  else if p.established false then .no
  else if p.gaps.any (·.evidence == .disputed) then .disputed
  else .unknown

private def confirmedTime (e : Event) : Option Tick :=
  if e.occurred == .yes then e.time else none

private def occurredBy (e : Event) (source text : String) (time : Tick) : Guard :=
  ({e with time := confirmedTime e} : Event).byCutoff source text time

structure SpouseAtWedding where
  marriage : Key
  person : String
  examinedAt : Tick
  legallyAttributedToThisPersonAndWedding : Evidence := .unknown
  deriving Repr

def SpouseAtWedding.bound (s : SpouseAtWedding) (c : Case) (refs : List String) : Guard :=
  if s.marriage != c.key || !c.key.contains s.person || s.examinedAt != c.atTime then
    fact refs "Befund betrifft den bezeichneten Ehegatten und den Zeitpunkt genau dieser Eheschließung" .unknown
  else .all [c.scope refs,
    fact refs "Persönlicher Befund ist rechtlich genau dieser Eheschließung zugeordnet"
      (if s.legallyAttributedToThisPersonAndWedding == .no then .unknown
        else s.legallyAttributedToThisPersonAndWedding)]

structure Ignorance where
  spouse : SpouseAtWedding
  knewThisWasAMarriageCeremony : Evidence := .unknown
  deriving Repr

def Ignorance.ground (p : Ignorance) (c : Case) : Guard :=
  let refs := [ignoranceSource]
  let base := p.spouse.bound c refs
  if base.established then .all [base,
    .deny (fact refs "Der betroffene Ehegatte wusste bei der Eheschließung, dass es sich um eine Eheschließung handelt"
      p.knewThisWasAMarriageCeremony)]
  else base

inductive Deceiver where
  | otherSpouse
  | third (person : String) (otherSpouseKnewAtTheLegallyRelevantTime : Evidence)
  | unknown | disputed
  deriving Repr

def Deceiver.identified (d : Deceiver) (c : Case) : Guard :=
  let refs := [fraudSource]
  match d with
  | .otherSpouse => .top
  | .third person _ => .check "Täuschender Dritter ist bezeichnet und von beiden Ehegatten verschieden"
      (!person.isEmpty && !c.key.contains person)
  | .unknown => fact refs "Identität oder Stellung der täuschenden Person ist ermittelt" .unknown
  | .disputed => fact refs "Identität oder Stellung der täuschenden Person ist streitig" .disputed

def Deceiver.thirdWithoutKnowledge (d : Deceiver) (c : Case) : Guard :=
  let refs := [outsiderFraudSource]
  match d with
  | .otherSpouse => .bottom
  | .third _ knows => .all [d.identified c,
      .deny (fact refs "Der andere Ehegatte wusste im für diese Ausnahme rechtlich maßgeblichen Zeitpunkt von der Täuschung" knows)]
  | .unknown => fact refs "Täuschung durch einen Dritten und Kenntnis des anderen Ehegatten sind geprüft" .unknown
  | .disputed => fact refs "Rolle des Dritten oder Kenntnis des anderen Ehegatten ist streitig" .disputed

structure InducedByFraud where
  spouse : SpouseAtWedding
  occurrence : String
  deceiver : Deceiver
  practiced : Event := {}
  fraudulentDeceitEstablished : Evidence := .unknown
  deceitActuallyInducedThisWedding : Evidence := .unknown
  wouldDeclineUponCorrectAssessmentAndTrueFacts : Evidence := .unknown
  deceitConcernsFinancialCircumstancesUnderException : Evidence := .unknown
  deriving Repr

def InducedByFraud.base (f : InducedByFraud) (c : Case) : Guard :=
  let refs := [fraudSource]
  .all [f.spouse.bound c refs,
    .check "Der konkrete Täuschungsvorgang ist bezeichnet" !f.occurrence.isEmpty,
    f.deceiver.identified c,
    occurredBy f.practiced fraudSource "Täuschung ist spätestens bei der Eheschließung erfolgt" c.atTime,
    fact refs "Die bezeichnete Täuschung war arglistig" f.fraudulentDeceitEstablished,
    fact refs "Gerade die Täuschung hat den Ehegatten zur Eheschließung bestimmt" f.deceitActuallyInducedThisWedding,
    fact refs "Kenntnis der tatsächlichen Umstände bei richtiger Würdigung der Ehe hätte diesen Ehegatten abgehalten"
      f.wouldDeclineUponCorrectAssessmentAndTrueFacts]

def InducedByFraud.financialException (f : InducedByFraud) : Guard :=
  fact [assetFraudSource] "Die konkret ursächliche Täuschung betrifft Vermögensverhältnisse im Sinne der Ausnahme"
    f.deceitConcernsFinancialCircumstancesUnderException

def InducedByFraud.ground (f : InducedByFraud) (c : Case) : Guard :=
  .all [f.base c, .deny (.any [f.financialException, f.deceiver.thirdWithoutKnowledge c])]

structure InducedByThreat where
  spouse : SpouseAtWedding
  threat : String
  actor : String
  threatened : Event := {}
  constitutedUnlawfulThreat : Evidence := .unknown
  threatActuallyInducedThisWedding : Evidence := .unknown
  deriving Repr

def InducedByThreat.ground (h : InducedByThreat) (c : Case) : Guard :=
  let refs := [threatSource]
  .all [h.spouse.bound c refs,
    .check "Drohung und drohende Person sind bezeichnet und vom bedrohten Ehegatten zu unterscheiden"
      (!h.threat.isEmpty && !h.actor.isEmpty && h.actor != h.spouse.person),
    occurredBy h.threatened threatSource "Die Drohung ist spätestens bei der Eheschließung ausgesprochen worden" c.atTime,
    fact refs "Die bezeichnete Drohung war nach genauer rechtlicher Prüfung widerrechtlich" h.constitutedUnlawfulThreat,
    fact refs "Gerade diese Drohung hat den Ehegatten zur Eheschließung bestimmt" h.threatActuallyInducedThisWedding]

structure ExclusionAgreement where
  marriage : Key
  consideredAt : Tick
  agreedByBothSpouses : Evidence := .unknown
  intendedNoObligationsUnderSection1353Paragraph1 : Evidence := .unknown
  deriving Repr

def ExclusionAgreement.ground (a : ExclusionAgreement) (c : Case) : Guard :=
  let refs := [shamSource]
  if a.marriage != c.key || a.consideredAt != c.atTime then
    fact refs "Übereinstimmung beider Beteiligter ist bei deren konkreter Eheschließung geprüft" .unknown
  else .all [c.scope refs,
    fact refs "Bei der Eheschließung waren sich beide Beteiligte darüber einig" a.agreedByBothSpouses,
    fact refs "Gemeinsam wollten sie gerade keine Pflichten nach § 1353 Absatz 1 begründen"
      a.intendedNoObligationsUnderSection1353Paragraph1]

inductive AnnulmentFacts where
  | minority (person : PersonAt)
  | incapacity (person : PersonAt)
  | earlierUnion (union : PriorUnion)
  | kinship (review : DescentReview)
  | personalForm (declarations : Declarations)
  | temporaryCondition (person : PersonAt)
  | ignorance (facts : Ignorance)
  | fraud (facts : InducedByFraud)
  | threat (facts : InducedByThreat)
  | agreement (facts : ExclusionAgreement)
  | unknown | disputed
  deriving Repr

def AnnulmentFacts.kind : AnnulmentFacts → Ground
  | .minority _ => .minorFromSixteen
  | .incapacity _ => .incapacity
  | .earlierUnion _ => .priorUnion
  | .kinship _ => .prohibitedKinship
  | .personalForm _ => .personalForm
  | .temporaryCondition _ => .unconsciousOrTransientDisturbance
  | .ignorance _ => .unawareOfWedding
  | .fraud _ => .fraud
  | .threat _ => .threat
  | .agreement _ => .noMaritalObligations
  | .unknown => .unknown
  | .disputed => .disputed

def AnnulmentFacts.affected : AnnulmentFacts → String
  | .minority p | .incapacity p | .temporaryCondition p => p.person
  | .earlierUnion u => u.member
  | .ignorance p => p.spouse.person
  | .fraud f => f.spouse.person
  | .threat h => h.spouse.person
  | _ => ""

def AnnulmentFacts.source : AnnulmentFacts → String
  | .minority _ => minoritySource
  | .incapacity _ | .earlierUnion _ | .kinship _ | .personalForm _ => prohibitionSource
  | .temporaryCondition _ => unconsciousSource
  | .ignorance _ => ignoranceSource
  | .fraud _ => fraudSource
  | .threat _ => threatSource
  | .agreement _ => shamSource
  | .unknown | .disputed => requirementsSource

def AnnulmentFacts.ground (a : AnnulmentFacts) (c : Case) : Guard :=
  let refs := [a.source]
  match a with
  | .minority p =>
    p.useIfInScope c refs (.all [
      p.ageAndCapacityAtThisTime.ageTest c.atTime "sechzehntes Lebensjahr vollendet" (16 ≤ ·),
      .deny (p.ageAndCapacityAtThisTime.adult c.atTime)])
  | .incapacity p => (MarriageImpediments.incapacityRule c p).guard
  | .earlierUnion u => u.qualifies c
  | .kinship d => d.prohibits c
  | .personalForm d => .all [d.exchanged c refs,
      .deny (.all [d.personalAndSimultaneous c,d.unconditional c])]
  | .temporaryCondition p =>
    p.useIfInScope c refs (.any [p.ageAndCapacityAtThisTime.unconsciousAt c.atTime,
      p.ageAndCapacityAtThisTime.temporary c.atTime])
  | .ignorance a => a.ground c
  | .fraud f => f.ground c
  | .threat h => h.ground c
  | .agreement a => a.ground c
  | .unknown => fact refs "Der konkrete gesetzliche Aufhebungsgrund ist geprüft" .unknown
  | .disputed => fact refs "Der gesetzliche Aufhebungsgrund ist streitig" .disputed

structure GroundAssessment where
  marriage : Case
  groundId : String
  facts : AnnulmentFacts
  marriageLegallyConcluded : Evidence := .unknown
  deriving Repr

def GroundAssessment.scope (a : GroundAssessment) (refs : List String) : Guard := .all [
  a.marriage.scope refs,
  .check "Die Prüfung der Aufhebbarkeit betrifft den bezeichneten Grund dieser Ehe" !a.groundId.isEmpty,
  fact refs "Die zu prüfende Ehe ist rechtlich geschlossen worden" a.marriageLegallyConcluded]

def GroundAssessment.met (a : GroundAssessment) : Guard := .all [a.scope [a.facts.source], a.facts.ground a.marriage]

def GroundAssessment.asGroundReview (a : GroundAssessment) : GroundReview :=
  ⟨a.marriage, a.groundId, a.facts.kind, a.facts.affected,
    establishedEvidence (a.scope [a.facts.source]), establishedEvidence a.met⟩

def GroundAssessment.findings (a : GroundAssessment) : List (Branch String) :=
  let subject := a.marriage.key.marriage
  let (id, description) := match a.facts with
    | .minority _ => ("marriage-with-minor-aged-sixteen-or-seventeen", "Die Eheschließung mit der sechzehn- oder siebzehnjährigen Person begründet den Aufhebungsgrund wegen Minderjährigkeit.")
    | .incapacity _ => ("marriage-in-violation-of-capacity-prohibition", "Die Eheschließung entgegen dem Verbot der Geschäftsunfähigkeit begründet einen Aufhebungsgrund.")
    | .earlierUnion _ => ("marriage-in-violation-of-prior-union", "Die Ehe oder Lebenspartnerschaft mit einer dritten Person begründet für diese Eheschließung einen Aufhebungsgrund.")
    | .kinship _ => ("marriage-in-violation-of-kinship-prohibition", "Die Eheschließung entgegen dem Verbot der maßgeblichen Abstammungsverwandtschaft begründet einen Aufhebungsgrund.")
    | .personalForm _ => ("marriage-in-violation-of-personal-declaration-form", "Der festgestellte Verstoß gegen § 1311 begründet einen Aufhebungsgrund.")
    | .temporaryCondition _ => ("spouse-unconscious-or-temporarily-disturbed-at-marriage", "Bewusstlosigkeit oder vorübergehende Störung zur Eheschließung begründet einen Aufhebungsgrund.")
    | .ignorance _ => ("spouse-unaware-of-marriage-ceremony", "Die Unkenntnis des Ehegatten, dass es sich um eine Eheschließung handelte, begründet einen Aufhebungsgrund.")
    | .fraud _ => ("intentional-fraud-inducing-the-marriage", "Die entscheidungserhebliche arglistige Täuschung begründet einen Aufhebungsgrund.")
    | .threat _ => ("unlawful-threat-inducing-the-marriage", "Die zur Eheschließung bestimmende widerrechtliche Drohung begründet einen Aufhebungsgrund.")
    | .agreement _ => ("shared-intention-to-exclude-marital-obligations", "Die gemeinsame Absicht, bei Eheschließung keine Verpflichtung nach § 1353 Absatz 1 zu begründen, trägt den Aufhebungsgrund.")
    | _ => ("ground-of-annulment-under-review", "Der bezeichnete gesetzliche Aufhebungsgrund ist festgestellt.")
  let base := emit ("1314-" ++ id) subject description [a.facts.source] a.met (some a.marriage.atTime)
  match a.facts with
  | .fraud f =>
    let fraud := .all [a.scope [fraudSource], f.base a.marriage]
    [base,
      emit "1314-financial-circumstances-exclude-fraud-ground" subject
        "Die Täuschung über Vermögensverhältnisse fällt unter den gesetzlichen Ausschluss des Täuschungsgrunds."
        [assetFraudSource] (.all [fraud,f.financialException]) (some a.marriage.atTime),
      emit "1314-third-party-fraud-without-knowledge-excludes-fraud-ground" subject
        "Die Täuschung des Dritten ohne Kenntnis des anderen Ehegatten fällt unter den gesetzlichen Ausschluss."
        [outsiderFraudSource] (.all [fraud,f.deceiver.thirdWithoutKnowledge a.marriage]) (some a.marriage.atTime)]
  | _ => [base]

structure JudicialApplication where
  marriage : Key
  docket : String
  court : String
  id : String
  applicant : String
  received : Event := {}
  requestForAnnulmentOfThisMarriage : Evidence := .unknown
  deriving Repr

def JudicialApplication.submitted (p : JudicialApplication) (c : Case) (refs : List String) : Guard :=
  .all [c.scope refs,
    .check "Die Ehe, der Antrag, das Gericht und der Antragsteller sind bezeichnet"
      (p.marriage == c.key && !p.id.isEmpty && !p.court.isEmpty && !p.docket.isEmpty && !p.applicant.isEmpty),
    occurredBy p.received courtSource "Der konkrete Aufhebungsantrag ist dem Gericht zugegangen" c.asOf,
    match confirmedTime p.received with
    | some t => .check "Der Antrag wurde seit der Eheschließung gestellt" (c.atTime ≤ t)
    | none => fact refs "Zeitpunkt des gerichtlichen Antragseingangs ist festgestellt" .unknown,
    fact refs "Der Antrag verlangt in diesem Verfahren gerade die Aufhebung dieser Ehe"
      p.requestForAnnulmentOfThisMarriage]

inductive DecisionKind where
  | annulsMarriage | rejectsAnnulment | divorce | other | unknown | disputed
  deriving Repr

structure AnnulmentOrder where
  marriage : Key
  docket : String
  court : String
  petition : String
  order : String
  direction : DecisionKind
  pronounced : Event := {}
  final : Event := {}
  actuallyJudicialOrderForThisProceeding : Evidence := .unknown
  finalityOfThisExactOrder : Evidence := .unknown
  deriving Repr

def AnnulmentOrder.issuedOnApplication (o : AnnulmentOrder) (c : Case) (p : JudicialApplication) : Guard :=
  let refs := [courtSource]
  .all [p.submitted c refs,
    .check "Entscheidung und Antrag gehören zum selben gerichtlichen Verfahren und derselben Ehe"
      (o.marriage == c.key && o.docket == p.docket && o.court == p.court && o.petition == p.id && !o.order.isEmpty),
    occurredBy o.pronounced courtSource "Richterliche Entscheidung ist erfolgt" c.asOf,
    match confirmedTime p.received,confirmedTime o.pronounced with
    | some received,some issued => .check "Der Antrag lag beim richterlichen Ausspruch vor" (received ≤ issued)
    | _,_ => fact refs "Antrag und Entscheidung sind zeitlich einander zugeordnet" .unknown,
    fact refs "Die konkret zugeordnete richterliche Entscheidung ist in diesem Verfahren ergangen"
      o.actuallyJudicialOrderForThisProceeding,
    match o.direction with
    | .annulsMarriage => .top
    | .rejectsAnnulment | .divorce | .other => .bottom
    | .unknown => fact refs "Die Entscheidung ist als Aufhebung dieser Ehe festgestellt" .unknown
    | .disputed => fact refs "Inhalt der gerichtlichen Entscheidung ist streitig" .disputed]

def AnnulmentOrder.dissolves (o : AnnulmentOrder) (c : Case) (p : JudicialApplication) : Guard :=
  let refs := [finalitySource]
  .all [o.issuedOnApplication c p,
    occurredBy o.final finalitySource "Die Aufhebungsentscheidung ist rechtskräftig geworden" c.asOf,
    match confirmedTime o.pronounced,confirmedTime o.final with
    | some issued,some finalAt => .check "Rechtskraft ist bei oder nach der Entscheidung eingetreten" (issued ≤ finalAt)
    | _,_ => fact refs "Erlass und Rechtskraft sind derselben Entscheidung zeitlich zugeordnet" .unknown,
    fact refs "Die Rechtskraft betrifft genau die richterliche Aufhebung dieser Ehe" o.finalityOfThisExactOrder]

structure MeritsReview where
  application : JudicialApplication
  ground : GroundAssessment
  standingDeadlineAndRemainingStatutoryRequirementsMet : Evidence := .unknown
  exclusionUnderSection1315OrOtherSpecialRule : Evidence := .unknown
  deriving Repr

def MeritsReview.maySeekAnnulment (m : MeritsReview) : Guard :=
  let refs := [requirementsSource]
  .all [m.application.submitted m.ground.marriage refs, m.ground.met,
    fact refs "Antragsberechtigung, gesetzliche Frist und weitere besondere Voraussetzungen sind rechtlich geprüft"
      m.standingDeadlineAndRemainingStatutoryRequirementsMet,
    .deny (fact refs "Die Aufhebung ist für diesen Grund nach § 1315 oder einer anderen Sonderregel ausgeschlossen"
      m.exclusionUnderSection1315OrOtherSpecialRule)]

def decisionRules (m : MeritsReview) (o : AnnulmentOrder) : List (Branch String) :=
  let c := m.ground.marriage
  [
    emit "1313-appointed-court-decides-annulment-on-the-application" c.key.marriage
      "Das Gericht hat auf den bezeichneten Antrag die Aufhebung der Ehe ausgesprochen."
      [courtSource] (o.issuedOnApplication c m.application) o.pronounced.time,
    emit "1313-marriage-dissolves-on-finality-of-annulment-order" c.key.marriage
      "Die Ehe ist seit Rechtskraft der richterlichen Aufhebungsentscheidung aufgelöst."
      [finalitySource] (o.dissolves c m.application) o.final.time,
    emit "1313-annulment-application-meets-substantive-and-procedural-requirements" c.key.marriage
      "Der Aufhebungsantrag erfüllt im geprüften Umfang die gesetzlichen Voraussetzungen."
      [requirementsSource] m.maySeekAnnulment m.application.received.time]

namespace Examples

private def key : Key := ⟨"Ehe E82", "Cora", "Jan"⟩
private def c : Case := ⟨key, 31, 130, .yes, .yes⟩
private def spouse : SpouseAtWedding := ⟨key, key.first, c.atTime, .yes⟩
private def assessment (f : AnnulmentFacts) : GroundAssessment := ⟨c, "Aufhebungsgrund R7", f, .yes⟩
private def age (n : Nat) : PersonAt :=
  ⟨key,key.first,c.atTime,{completedAge := some n},.yes⟩
private def chronic : PersonAt :=
  {age 29 with ageAndCapacityAtThisTime := {
    completedAge := some 29
    pathologicalDisorder := .yes
    freeChoiceExcluded := .yes
    transientByNature := .no }}
private def temporary : PersonAt :=
  {age 29 with ageAndCapacityAtThisTime.temporaryDisturbance := .yes}
private def unconscious : PersonAt :=
  {age 29 with ageAndCapacityAtThisTime.unconscious := .yes}
private def union : PriorUnion := ⟨key,"Lebenspartnerschaft L7",key.second,"Eli",c.atTime,.lifePartnership,.yes⟩
private def descent : DescentReview :=
  ⟨key,c.atTime,.siblings {
    first := key.first
    second := key.second
    sideFirstPath := ⟨key.first,[⟨"Gemeinsamer Elternteil",.yes⟩]⟩
    sideSecondPath := ⟨key.second,[⟨"Gemeinsamer Elternteil",.yes⟩]⟩
    noStraightLine := .yes },
    .yes,.subsists .yes⟩
private def declaration (person : String) (unlessBothArePresent : Evidence) : MarriageCelebration.Consent :=
  ⟨key,person,"Trauung C2","Standesamt P6",c.atTime,.yes,.yes,.yes,unlessBothArePresent,.no,.no⟩
private def lackedPresence : Declarations :=
  ⟨key,"Trauung C2",declaration key.first .yes,declaration key.second .no⟩
private def deception : InducedByFraud :=
  ⟨spouse,"Täuschung H3",.otherSpouse,Event.known 22,.yes,.yes,.yes,.no⟩
private def compulsion : InducedByThreat :=
  ⟨spouse,"Drohung D6","Eli",Event.known 23,.yes,.yes⟩
private def agreement : ExclusionAgreement := ⟨key,c.atTime,.yes,.yes⟩
private def request : JudicialApplication :=
  ⟨key,"Verfahren K6","Familiengericht AG West","Aufhebungsantrag A6","Cora",Event.known 42,.yes⟩
private def merits : MeritsReview := ⟨request,assessment (.fraud deception),.yes,.no⟩
private def order : AnnulmentOrder :=
  ⟨key,request.docket,request.court,request.id,"Beschluss B8",.annulsMarriage,Event.known 82,Event.known 106,.yes,.yes⟩

private def supported (a : AnnulmentFacts) : Bool := (assessment a).met.established
private def refuted (a : AnnulmentFacts) : Bool := (assessment a).met.established false
private def undecided (g : Guard) : Bool := !g.established && !g.established false
private def atFor (rows : List (Branch String)) (id : String) : Option Tick :=
  (rows.find? (·.id == id)).bind (·.eventAt)

set_option maxHeartbeats 10000000
set_option maxRecDepth 18000

theorem minority_requires_the_age_of_sixteen_or_seventeen_at_the_wedding :
    refuted (.minority (age 15)) &&
    supported (.minority (age 16)) &&
    supported (.minority (age 17)) &&
    refuted (.minority (age 18)) &&
    undecided (assessment (.minority {age 18 with examinedAt := c.asOf})).met &&
    ((assessment (.minority (age 17))).asGroundReview.initiallyMet [.minorFromSixteen] [minoritySource]).established := by
  decide

theorem the_four_referenced_legal_prohibitions_have_separate_conditions :
    supported (.incapacity chronic) &&
    supported (.earlierUnion union) &&
    refuted (.earlierUnion {union with legallyExistsBetweenThesePeopleAtTheTime := .no}) &&
    supported (.kinship descent) &&
    supported (.personalForm lackedPresence) &&
    supported (.personalForm {lackedPresence with
      second := {declaration key.second .yes with containsCondition := .yes}}) &&
    refuted (.personalForm {lackedPresence with second := declaration key.second .yes}) := by decide

theorem unconsciousness_temporary_disturbance_and_lack_of_awareness_are_independent :
    supported (.temporaryCondition unconscious) &&
    supported (.temporaryCondition temporary) &&
    supported (.ignorance ⟨spouse,.no⟩) &&
    refuted (.ignorance ⟨spouse,.yes⟩) &&
    undecided (assessment (.ignorance ⟨{spouse with examinedAt := c.asOf},.yes⟩)).met := by decide

theorem deceit_requires_causation_and_the_two_exceptions_are_independent :
    supported (.fraud deception) &&
    refuted (.fraud {deception with deceitActuallyInducedThisWedding := .no}) &&
    refuted (.fraud {deception with wouldDeclineUponCorrectAssessmentAndTrueFacts := .no}) &&
    refuted (.fraud {deception with deceitConcernsFinancialCircumstancesUnderException := .yes}) &&
    refuted (.fraud {deception with deceiver := .third "Eli" .no}) &&
    supported (.fraud {deception with deceiver := .third "Eli" .yes}) &&
    undecided (assessment (.fraud {deception with deceiver := .third "Eli" .unknown})).met := by decide

theorem threat_requires_wrongfulness_and_sham_requires_agreement_at_the_wedding :
    supported (.threat compulsion) &&
    refuted (.threat {compulsion with constitutedUnlawfulThreat := .no}) &&
    refuted (.threat {compulsion with threatActuallyInducedThisWedding := .no}) &&
    supported (.agreement agreement) &&
    refuted (.agreement {agreement with agreedByBothSpouses := .no}) &&
    undecided (assessment (.agreement {agreement with consideredAt := c.asOf})).met := by decide

theorem judicial_annulment_on_application_dissolves_the_marriage_only_at_finality :
    let pending := {order with final := ⟨.no,none⟩}
    let noRequest := {request with received := ⟨.no,none⟩}
    let beforeDecision := {order with final := Event.known 61}
    let laterAndUnverified := {order with final := ⟨.unknown,some (c.asOf + 1)⟩}
    (order.issuedOnApplication c request).established &&
    (pending.issuedOnApplication c request).established &&
    (pending.dissolves c request).established false &&
    (order.dissolves c request).established &&
    atFor (decisionRules merits order) "1313-marriage-dissolves-on-finality-of-annulment-order" == some 106 &&
    (order.dissolves c noRequest).established false &&
    (beforeDecision.dissolves c request).established false &&
    undecided (laterAndUnverified.dissolves c request) &&
    ({order with direction := .divorce}.dissolves c request).established false := by decide

theorem substantive_eligibility_is_separate_from_the_legal_effect_of_an_actual_final_order :
    let excluded := {merits with exclusionUnderSection1315OrOtherSpecialRule := .yes}
    let noGround := {merits with ground := assessment (.minority (age 18))}
    let pendingOrder := {order with final := ⟨.no,none⟩}
    merits.maySeekAnnulment.established &&
    excluded.maySeekAnnulment.established false &&
    noGround.maySeekAnnulment.established false &&
    ({merits with standingDeadlineAndRemainingStatutoryRequirementsMet := .no}.maySeekAnnulment).established false &&
    (pendingOrder.dissolves c request).established false &&
    (order.dissolves excluded.ground.marriage excluded.application).established := by decide

private def demo (id description : String) (rows : List (Branch String)) : PackageCase :=
  ⟨"MAG-" ++ id,description,rows,some c.asOf,[],[]⟩

def cases : List PackageCase := [
  demo "PENDING-FINALITY" "Das Gericht hat auf Antrag die Ehe aufgehoben. Die Entscheidung ist noch nicht rechtskräftig."
    (decisionRules merits {order with final := ⟨.no,none⟩}),
  demo "EFFECT-AT-FINALITY" "Der genau dem Antrag zugeordnete Aufhebungsbeschluss ist rechtskräftig."
    (decisionRules merits order),
  demo "REQUIREMENTS-FOR-APPLICATION" "Gesetzliche Aufhebungsgrundlage und Voraussetzungen des konkreten Antrags sind nachgewiesen."
    (decisionRules merits {order with final := ⟨.no,none⟩}),
  demo "MINOR-AGED-SIXTEEN" "Ein Beteiligter war bei Eheschließung noch minderjährig und hatte das sechzehnte Lebensjahr vollendet."
    (assessment (.minority (age 16))).findings,
  demo "AGE-BELOW-SIXTEEN" "Die Person hatte das sechzehnte Lebensjahr nicht vollendet. Der besondere Aufhebungsgrund für Minderjährige ab sechzehn kommt aus diesem Umstand nicht in Betracht."
    (assessment (.minority (age 15))).findings,
  demo "INCAPACITY" "Bei der Eheschließung lag eine nicht nur vorübergehende Geschäftsunfähigkeit vor."
    (assessment (.incapacity chronic)).findings,
  demo "EXISTING-LIFE-PARTNERSHIP" "Eine Lebenspartnerschaft mit einer dritten Person bestand noch bei der Eheschließung."
    (assessment (.earlierUnion union)).findings,
  demo "PROHIBITED-KINSHIP" "Die Eheschließenden haben einen belegten gemeinsamen Elternteil und sind Geschwister."
    (assessment (.kinship descent)).findings,
  demo "PERSONAL-DECLARATION-DEFECT" "Die Beteiligten waren bei Abgabe einer Erklärung nicht gleichzeitig anwesend."
    (assessment (.personalForm lackedPresence)).findings,
  demo "UNCONSCIOUSNESS" "Der konkret geprüfte Ehegatte war bei Eheschließung bewusstlos."
    (assessment (.temporaryCondition unconscious)).findings,
  demo "UNRECOGNIZED-WEDDING" "Ein Ehegatte hat bei Eheschließung den Charakter der Handlung als Eheschließung nicht erkannt."
    (assessment (.ignorance ⟨spouse,.no⟩)).findings,
  demo "FRAUD" "Der andere Ehegatte hat über entscheidungserhebliche nichtvermögensbezogene Umstände arglistig getäuscht."
    (assessment (.fraud deception)).findings,
  demo "FINANCIAL-EXCEPTION" "Die entscheidungserhebliche Täuschung betrifft Vermögensverhältnisse."
    (assessment (.fraud {deception with deceitConcernsFinancialCircumstancesUnderException := .yes})).findings,
  demo "THIRD-PARTY-EXCEPTION" "Ein Dritter täuschte den Ehegatten. Der andere Ehegatte wusste im maßgeblichen Zeitpunkt nichts davon."
    (assessment (.fraud {deception with deceiver := .third "Eli" .no})).findings,
  demo "UNLAWFUL-THREAT" "Eine widerrechtliche Drohung bestimmte den bedrohten Ehegatten zur Eheschließung."
    (assessment (.threat compulsion)).findings,
  demo "SHAM-AGREEMENT" "Beide Eheschließenden waren sich bei Eheschließung darüber einig, die Pflichten nach § 1353 Absatz 1 auszuschließen."
    (assessment (.agreement agreement)).findings]

end Examples

def package : Package :=
  ⟨"marriage-annulment-grounds", "Richterliche Eheaufhebung und Aufhebungsgründe (§§ 1313–1314 BGB)", Examples.cases⟩

end GermanLegalLean.BGB.MarriageAnnulmentGrounds
