import GermanLegalLean.Statutes.BGB.Package
import GermanLegalLean.Statutes.BGB.Capacity

namespace GermanLegalLean.BGB.InvalidityEffects

abbrev wholeSource := "bgb.139.1.whole-invalidity"
abbrev remainderSource := "bgb.139.1.remainder-exception"
abbrev conversionSource := "bgb.140.1.conversion"
abbrev renewalSource := "bgb.141.1.1.renewed-act"
abbrev mutualSource := "bgb.141.2.1.mutual-performance"
abbrev initialNullitySource := "bgb.142.1.1.null-from-start"
abbrev knowledgeSource := "bgb.142.2.1.knowledge-fiction"
abbrev declarationSource := "bgb.143.1.1.declaration-and-opponent"
abbrev counterpartSource := "bgb.143.2.1.counterpart"
abbrev directAcquirerSource := "bgb.143.2.1.direct-acquirer"
abbrev unilateralPersonSource := "bgb.143.3.1.unilateral-person"
abbrev optionalAgencySource := "bgb.143.3.2.unilateral-optional-agency"
abbrev beneficiarySource := "bgb.143.4.1.direct-beneficiary"
abbrev agencySource := "bgb.143.4.2.agency-route"
abbrev informationSource := "bgb.143.4.2.agency-notification"
abbrev confirmationSource := "bgb.144.1.1.confirmation-bars-challenge"
abbrev formSource := "bgb.144.2.1.confirmation-no-original-form"

structure Context where
  asOf : Tick
  normApplicable : Evidence := .unknown
  ordinaryRegime : Evidence := .unknown
  deriving Repr

structure Act where
  id : String
  performedAt : Tick
  performed : Evidence := .unknown
  deriving Repr

def Context.guard (context : Context) (act : Act) : Guard := .all [
  .fact "Zeitliche Anwendbarkeit des gepinnten Normenstands" context.normApplicable,
  .fact "Anwendung des geprüften Normenregimes im konkreten Sachbereich" context.ordinaryRegime,
  .check "Rechtsgeschäft eindeutig bezeichnet" (!act.id.isEmpty),
  observedTime s!"Vornahme von {act.id} bei t={act.performedAt}" act.performedAt context.asOf,
  .fact s!"{act.id} wurde vorgenommen" act.performed]

def separate (left right : String) (label : String) : Guard :=
  .check label (!left.isEmpty && !right.isEmpty && left != right)

inductive AvoidedScope where
  | originalAct | relativeTo (person : String)
  deriving BEq, Repr

inductive Effect where
  | wholeVoid | remainderRetained | converted | renewed | mutualEntitlement
  | addressedToOpponent | statutoryOpponent | agencyRouteAvailable | agencyShouldNotify
  | avoidedFrom (start : Tick) (scope : AvoidedScope) | deemedActualKnowledge (time : Tick)
  | deemedNegligentUnawareness (time : Tick) | avoidanceBarred | confirmationFormIndependent
  deriving BEq, Repr

def Effect.render : Effect → String
  | .wholeVoid => "Gesamtnichtigkeit des einheitlichen Rechtsgeschäfts nach § 139"
  | .remainderRetained => "Der bezeichnete Rest bleibt aus Sicht von § 139 bestehen"
  | .converted => "Das bezeichnete Ersatzgeschäft gilt durch Umdeutung nach § 140"
  | .renewed => "Die Bestätigung ist als erneute Vornahme zu beurteilen (§ 141 Abs. 1)"
  | .mutualEntitlement => "Im Zweifel wechselseitige schuldrechtliche Gewährung des Stands bei anfänglicher Gültigkeit (§ 141 Abs. 2)"
  | .addressedToOpponent => "Anfechtungserklärung dem gesetzlich vorgesehenen Gegnerkreis oder der zuständigen Behörde zugegangen (§ 143)"
  | .statutoryOpponent => "Anfechtungsgegner im bezeichneten Fall (§ 143)"
  | .agencyRouteAvailable => "Anfechtungserklärung gegenüber der bezeichneten Behörde zulässig (§ 143 Abs. 4)"
  | .agencyShouldNotify => "Die Behörde soll der unmittelbar betroffenen Person die Anfechtung mitteilen (§ 143 Abs. 4)"
  | .avoidedFrom start .originalAct =>
    s!"Erfolgreich angefochten, daher als nichtig seit Vornahme bei t={start} anzusehen (§ 142 Abs. 1)"
  | .avoidedFrom start (.relativeTo person) =>
    s!"Gegenüber {person} erfolgreich angefochten und insoweit seit Vornahme bei t={start} als nichtig anzusehen (§ 142 Abs. 1)"
  | .deemedActualKnowledge time => s!"Kenntnis der Anfechtbarkeit wird beim maßgeblichen Zeitpunkt t={time} wie Kenntnis der Nichtigkeit behandelt (§ 142 Abs. 2)"
  | .deemedNegligentUnawareness time => s!"Kennenmüssen der Anfechtbarkeit wird beim maßgeblichen Zeitpunkt t={time} wie Kennenmüssen der Nichtigkeit behandelt (§ 142 Abs. 2)"
  | .avoidanceBarred => "Anfechtung durch wirksame Bestätigung des Anfechtungsberechtigten ausgeschlossen (§ 144 Abs. 1)"
  | .confirmationFormIndependent => "Für diese Bestätigung gilt die für das Rechtsgeschäft bestimmte Form nicht (§ 144 Abs. 2)"

structure PartialInvalidity where
  context : Context
  act : Act
  voidPart : String
  remainder : String
  legallyUnitary : Evidence := .unknown
  partVoid : Evidence := .unknown
  separable : Evidence := .unknown
  wouldMakeRemainder : Evidence := .unknown
  deriving Repr

def PartialInvalidity.base (input : PartialInvalidity) : Guard := .all [
  input.context.guard input.act,
  separate input.act.id input.voidPart "Teil und gesamtes Geschäft eindeutig unterschieden",
  separate input.act.id input.remainder "Rest und gesamtes Geschäft eindeutig unterschieden",
  separate input.voidPart input.remainder "Teil und Rest eindeutig unterschieden",
  .fact "Teile gehören zu einem rechtlich einheitlichen Geschäft" input.legallyUnitary [wholeSource],
  .fact s!"{input.voidPart} ist nichtig" input.partVoid [wholeSource]]

def PartialInvalidity.exception (input : PartialInvalidity) : Guard := .all [
  .fact "Der Rest ist als selbständiges Rechtsgeschäft objektiv abtrennbar" input.separable [remainderSource],
  .fact "Nach ermitteltem mutmaßlichem Willen wäre der Rest ohne den nichtigen Teil vorgenommen worden"
    input.wouldMakeRemainder [remainderSource]]

def wholeInvalidity (input : PartialInvalidity) : Branch Effect :=
  ⟨"whole-invalidity", [wholeSource, remainderSource], input.act.id, .wholeVoid,
    .all [input.base, .deny input.exception], some input.act.performedAt⟩

def remainderException (input : PartialInvalidity) : Branch Effect :=
  ⟨"remainder-exception", [remainderSource], input.remainder, .remainderRetained,
    .all [input.base, input.exception], some input.act.performedAt⟩

structure Conversion where
  context : Context
  original : Act
  substitute : String
  originalVoid : Evidence := .unknown
  meetsSubstituteRequirements : Evidence := .unknown
  wouldWantSubstituteKnowingInvalidity : Evidence := .unknown
  deriving Repr

def substituteAct (input : Conversion) : Branch Effect :=
  ⟨"conversion-to-substitute", [conversionSource], input.substitute, .converted,
    .all [input.context.guard input.original,
      separate input.original.id input.substitute "Ursprüngliches Geschäft und Ersatzgeschäft eindeutig unterschieden",
      .fact s!"{input.original.id} ist nichtig" input.originalVoid [conversionSource],
      .fact s!"Vornahme erfüllt die Voraussetzungen des Ersatzgeschäfts {input.substitute}"
        input.meetsSubstituteRequirements [conversionSource],
      .fact "Beteiligte hätten bei Kenntnis der Nichtigkeit die Geltung des Ersatzgeschäfts gewollt"
        input.wouldWantSubstituteKnowingInvalidity [conversionSource]], some input.original.performedAt⟩

structure NullConfirmation where
  context : Context
  original : Act
  renewal : String
  confirmedAt : Tick
  originalVoid : Evidence := .unknown
  confirmationConduct : Evidence := .unknown
  byOriginalMakers : Evidence := .unknown
  contract : Evidence := .unknown
  allContractPartiesConfirm : Evidence := .unknown
  conditionsForRenewedContract : Evidence := .unknown
  dispositivePartyArrangement : Evidence := .unknown
  deriving Repr

def NullConfirmation.base (input : NullConfirmation) : Guard := .all [
  input.context.guard input.original,
  separate input.original.id input.renewal "Ursprüngliches Geschäft und erneute Vornahme eindeutig unterschieden",
  .check s!"Bestätigung t={input.confirmedAt} nach Vornahme und bis zum Bezugspunkt"
    (input.original.performedAt < input.confirmedAt && input.confirmedAt ≤ input.context.asOf),
  .fact s!"{input.original.id} ist zum Zeitpunkt der Bestätigung nichtig" input.originalVoid [renewalSource],
  .fact "Verhalten ist als Bestätigung des nichtigen Geschäfts rechtlich eingeordnet"
    input.confirmationConduct [renewalSource],
  .fact "Bestätigung durch die Personen, die das ursprüngliche Geschäft vorgenommen haben"
    input.byOriginalMakers [renewalSource]]

def renewedAct (input : NullConfirmation) : Branch Effect :=
  ⟨"evaluate-as-renewed-act", [renewalSource], input.renewal, .renewed, input.base, some input.confirmedAt⟩

def mutualObligation (input : NullConfirmation) : Branch Effect :=
  ⟨"mutual-performance-default", [mutualSource, renewalSource], input.renewal, .mutualEntitlement,
    .all [input.base,
      .fact "Das bestätigte nichtige Rechtsgeschäft war ein Vertrag" input.contract [mutualSource],
      .fact "Alle Parteien haben den nichtigen Vertrag bestätigt" input.allContractPartiesConfirm [mutualSource],
      .fact "Die erneute Vornahme erfüllt die weiteren Wirksamkeits- und Formvoraussetzungen des Vertrags"
        input.conditionsForRenewedContract [renewalSource, mutualSource],
      .deny (.fact "Parteien haben die wirtschaftliche Wirkung eindeutig eigenständig geregelt"
        input.dispositivePartyArrangement [mutualSource])], some input.confirmedAt⟩

inductive Recipient where
  | person (id : String) | agency (id : String)
  deriving BEq, Repr

def Recipient.id : Recipient → String
  | .person id | .agency id => id

def Recipient.label : Recipient → String
  | .person id => s!"Person {id}"
  | .agency id => s!"Behörde {id}"

structure RelatedPerson where
  person : String
  direct : Evidence := .unknown
  deriving Repr

structure AgencyDesignation where
  name : String
  originallyRequired : Evidence := .unknown
  deriving Repr

structure OtherUnilateral where
  beneficiaries : List RelatedPerson := []
  beneficiariesClosed : Evidence := .unknown
  authority : Option AgencyDesignation := none
  authorityRecordClosed : Evidence := .unknown
  affectedPeople : List RelatedPerson := []
  deriving Repr

inductive OpponentContext where
  | contract (counterpart : String)
  | unilateralToPerson (person : String)
  | unilateralToPersonOrAgency (person agency : String) (originalRecipient : Recipient)
  | otherUnilateral (details : OtherUnilateral)
  | unknown | disputed
  deriving Repr

inductive Ground where
  | contentError | expressionError | qualityError | transmissionError | deceit | threat
  | thirdPartyDeceitDirectRight (acquirer : String) (immediateAcquisition : Evidence)
  | unknown | disputed
  deriving Repr

def Ground.label : Ground → String
  | .contentError => "Inhaltsirrtum (§ 119 Abs. 1)"
  | .expressionError => "Erklärungsirrtum (§ 119 Abs. 1)"
  | .qualityError => "Eigenschaftsirrtum (§ 119 Abs. 2)"
  | .transmissionError => "Übermittlungsfehler (§ 120)"
  | .deceit => "arglistige Täuschung (§ 123)"
  | .threat => "widerrechtliche Drohung (§ 123)"
  | .thirdPartyDeceitDirectRight acquirer _ =>
    s!"Dritttäuschung und unmittelbar erworbenes Recht von {acquirer} (§ 123 Abs. 2 Satz 2)"
  | .unknown | .disputed => "offener Anfechtungsgrund (§§ 119–124)"

def Ground.known : Ground → Evidence
  | .unknown => .unknown
  | .disputed => .disputed
  | _ => .yes

def Ground.directAcquisition : Ground → Evidence
  | .thirdPartyDeceitDirectRight .. => .yes
  | .unknown => .unknown
  | .disputed => .disputed
  | _ => .no

/-- Anlass, Person und Reichweite der Anfechtbarkeit sind rechtliche Belege
    aus der gesonderten Prüfung der §§ 119–124 und weiterer Ausschlussgründe. -/
structure RightAssessment where
  act : String
  holder : String
  ground : Ground := .unknown
  validGround : Evidence := .unknown
  noOtherBar : Evidence := .unknown
  deriving Repr

def RightAssessment.guard (right : RightAssessment) (act : Act) : Guard := .all [
  .check "Anfechtungsberechtigung auf das untersuchte Geschäft und eine bestimmte Person bezogen"
    (right.act == act.id && !right.holder.isEmpty),
  .fact ("Bezeichneter Anfechtungsgrund: " ++ right.ground.label) right.ground.known,
  .fact "Materielle Anfechtbarkeit für die bezeichnete Person und die einschlägige Relation belegt"
    right.validGround,
  .fact "Weitere Ausschlussgründe außerhalb von Frist und § 144 belegt ausgeräumt" right.noOtherBar]

structure Access where
  recipient : Recipient
  time : Tick
  legallyReached : Evidence := .unknown
  deriving Repr

/-- Eine bezeichnete Erklärung mit ggf. mehreren für dieselbe Ausübung
    maßgeblichen Zugängen. Fristwahrung ist für diese Erklärung festgestellt. -/
structure Exercise where
  id : String
  declarant : String
  targetAct : String
  declaredAt : Tick
  declared : Evidence := .unknown
  declaredAsAvoidance : Evidence := .unknown
  timely : Evidence := .unknown
  deliveries : List Access := []
  deliveriesClosed : Evidence := .unknown
  deriving Repr

/-- Ein Akt der Bestätigung erhält seine rechtlich maßgebliche Zeitmarke
    aus der gesonderten Feststellung seiner Erklärung und ggf. seines Zugangs. -/
structure AvoidableConfirmation where
  id : String
  declarant : String
  targetAct : String
  effectiveAt : Tick
  legallyRelevant : Evidence := .unknown
  toMaintainDespiteChallenge : Evidence := .unknown
  deriving Repr

inductive Knowledge where
  | actuallyKnew | oughtToKnow | neither | unknown | disputed
  deriving BEq, Repr

structure KnowledgeAt where
  person : String
  relevantAt : Tick
  knowledge : Knowledge
  deriving Repr

def Knowledge.matches (knowledge expected : Knowledge) : Evidence :=
  match knowledge with
  | .unknown => .unknown
  | .disputed => .disputed
  | _ => if knowledge == expected then .yes else .no

structure Contest where
  context : Context
  act : Act
  route : OpponentContext := .unknown
  right : RightAssessment
  exercise : Option Exercise := none
  exercisesClosed : Evidence := .unknown
  confirmation : Option AvoidableConfirmation := none
  confirmationsClosed : Evidence := .unknown
  knowledge : List KnowledgeAt := []
  deriving Repr

inductive Boundary where
  | through (time : Tick) | strictlyBefore (time : Tick) | beforeCompetingEvent (time : Tick)

def Boundary.accepts (boundary : Boundary) (time : Tick) : Guard :=
  match boundary with
  | .through last => .check s!"Zugang t={time} spätestens bei t={last}" (time ≤ last)
  | .strictlyBefore last => .check s!"Zugang t={time} streng vor t={last}" (time < last)
  | .beforeCompetingEvent last =>
    if time == last then .fact s!"Reihenfolge der Wirkungen bei derselben Zeitmarke t={time}" .unknown
      [initialNullitySource, confirmationSource]
    else .check s!"Zugang t={time} vor der Bestätigung t={last}" (time < last)

def Exercise.deliveryMatching (exercise : Exercise) (asOf : Tick) (boundary : Boundary)
    (filter : Recipient → Bool) : Guard :=
  let other := Guard.fact "Weiterer maßgeblicher Zugang der Anfechtungserklärung"
    (absentEvidence exercise.deliveriesClosed) [declarationSource]
  .any ((exercise.deliveries.map fun delivery => .all [
    .check "Zugang beim betrachteten Empfänger" (filter delivery.recipient),
    .check s!"Zugang bei {delivery.recipient.label} t={delivery.time} nach oder bei Abgabe und bis zum Bezugspunkt"
      (exercise.declaredAt ≤ delivery.time && delivery.time ≤ asOf),
    boundary.accepts delivery.time,
    .fact s!"Rechtlich wirksamer Zugang bei {delivery.recipient.label} t={delivery.time}"
      delivery.legallyReached [declarationSource, "bgb.130.1.1.absence-and-receipt",
        "bgb.130.4.1.agency", "bgb.131.1.1.recipient-incapacity", "bgb.131.2.1.recipient-limited",
        "bgb.131.2.2.recipient-exception"]]) ++ [other])

def Exercise.receivedBy (exercise : Exercise) (asOf : Tick) (boundary : Boundary)
    (recipient : Recipient) : Guard :=
  exercise.deliveryMatching asOf boundary (· == recipient)

structure Opponent where
  recipient : Recipient
  source : String
  eligible : Guard

def personalOpponent (person source : String) (qualification : Guard := .top) : Opponent :=
  ⟨.person person, source, .all [.check "Anfechtungsgegner eindeutig bezeichnet" (!person.isEmpty), qualification]⟩

def RelatedPerson.beneficiaryGuard (benefit : RelatedPerson) : Guard :=
  .fact s!"{benefit.person} erlangte aufgrund des Rechtsgeschäfts unmittelbar einen rechtlichen Vorteil"
    benefit.direct [beneficiarySource]

def Contest.opponents (contest : Contest) : List Opponent :=
  match contest.route with
  | .contract person =>
    let direct := Guard.fact "§ 123 Abs. 2 Satz 2 ist die geltend gemachte Anfechtungsrelation"
      contest.right.ground.directAcquisition [directAcquirerSource]
    let ordinary := personalOpponent person counterpartSource (.deny direct)
    let special := match contest.right.ground with
      | .thirdPartyDeceitDirectRight acquirer acquisition =>
        personalOpponent acquirer directAcquirerSource (.all [direct,
          separate person acquirer "Vertragspartner und unmittelbarer Rechtserwerber unterschieden",
          separate contest.right.holder acquirer "Anfechtungsberechtigter und unmittelbarer Rechtserwerber unterschieden",
          .fact s!"{acquirer} hat aus dem Vertrag unmittelbar ein Recht erworben" acquisition
            [directAcquirerSource]])
      | _ => personalOpponent "Unmittelbarer Rechtserwerber" directAcquirerSource direct
    [ordinary, special]
  | .unilateralToPerson person => [personalOpponent person unilateralPersonSource]
  | .unilateralToPersonOrAgency person agency original =>
    [personalOpponent person optionalAgencySource (.all [
      .check "Beteiligte Behörde eindeutig bezeichnet" (!agency.isEmpty),
      .check s!"Rechtsgeschäft ursprünglich vorgenommen gegenüber {original.label}"
        (original == .person person || original == .agency agency)])]
  | .otherUnilateral details => details.beneficiaries.map fun benefit =>
    personalOpponent benefit.person beneficiarySource benefit.beneficiaryGuard
  | .unknown | .disputed => []

def OtherUnilateral.agencyQualification (details : OtherUnilateral) : Guard :=
  match details.authority with
  | none => .fact "Ursprünglich gesetzlich vorgesehene Empfangsbehörde"
      (absentEvidence details.authorityRecordClosed) [agencySource]
  | some authority => .all [
    .check "Empfangsbehörde eindeutig bezeichnet" (!authority.name.isEmpty),
    .fact s!"Ursprüngliche Erklärung war gegenüber {authority.name} abzugeben"
      authority.originallyRequired [agencySource]]

def Contest.opponentRules (contest : Contest) : List (Branch Effect) :=
  let base := contest.context.guard contest.act
  let parties := contest.opponents.map fun opponent =>
    Branch.mk ("statutory-opponent-" ++ opponent.source ++ "-" ++ opponent.recipient.id)
      [opponent.source] opponent.recipient.label .statutoryOpponent (.all [base, opponent.eligible]) none
  match contest.route with
  | .otherUnilateral details =>
    let recipient := details.authority.map (·.name) |>.getD "Empfangsbehörde"
    parties ++ [⟨"alternative-agency-recipient", [agencySource], recipient, .agencyRouteAvailable,
      .all [base, details.agencyQualification], none⟩]
  | _ => parties

def Contest.agencyDelivery (contest : Contest) (details : OtherUnilateral) (exercise : Exercise)
    (boundary : Boundary) : Guard :=
  .all [details.agencyQualification,
    match details.authority with
    | none => exercise.deliveryMatching contest.context.asOf boundary
        (fun recipient => match recipient with | .agency _ => true | .person _ => false)
    | some authority => exercise.receivedBy contest.context.asOf boundary (.agency authority.name)]

def closureEvidence : Evidence → Evidence
  | .yes => .yes
  | .disputed => .disputed
  | _ => .unknown

def Contest.deliveryRoute (contest : Contest) (exercise : Exercise) (boundary : Boundary) : Guard :=
  let received := exercise.receivedBy contest.context.asOf boundary
  match contest.route with
  | .otherUnilateral details =>
    let another := Guard.fact "Weiterer unmittelbarer rechtlicher Vorteil"
      (absentEvidence details.beneficiariesClosed) [beneficiarySource]
    let knownBeneficiary := Guard.any (details.beneficiaries.map RelatedPerson.beneficiaryGuard ++ [another])
    let each := Guard.all (details.beneficiaries.map fun benefit =>
      .any [.deny benefit.beneficiaryGuard, received (.person benefit.person)])
    let personReceipt := exercise.deliveryMatching contest.context.asOf boundary
      (fun recipient => match recipient with | .person _ => true | .agency _ => false)
    let beneficiaries := Guard.all [
      .fact "Kreis unmittelbarer rechtlicher Vorteile vollständig erfasst" (closureEvidence details.beneficiariesClosed)
        [beneficiarySource],
      .check "Bezeichnete Begünstigte eindeutig unterscheidbar"
        ((details.beneficiaries.map (·.person)).all (!·.isEmpty) &&
          (details.beneficiaries.map (·.person)).eraseDups.length == details.beneficiaries.length),
      personReceipt, knownBeneficiary, each]
    .any [beneficiaries, contest.agencyDelivery details exercise boundary]
  | .unknown | .disputed =>
    .all [.fact "Geschäftstyp für den gesetzlichen Anfechtungsgegner"
      (match contest.route with | .disputed => .disputed | _ => .unknown) [declarationSource],
      exercise.deliveryMatching contest.context.asOf boundary (fun _ => true)]
  | _ => .any (contest.opponents.map fun opponent =>
      .all [opponent.eligible, received opponent.recipient])

def Contest.declaration (contest : Contest) (exercise : Exercise) : Guard := .all [
  contest.context.guard contest.act,
  .check "Anfechtungserklärung, Inhaber und betroffenes Geschäft eindeutig zugeordnet"
    (!exercise.id.isEmpty && exercise.declarant == contest.right.holder && !exercise.declarant.isEmpty &&
      exercise.targetAct == contest.act.id),
  .check s!"Abgabe der Anfechtungserklärung t={exercise.declaredAt} nach Vornahme und bis zum Bezugspunkt"
    (contest.act.performedAt ≤ exercise.declaredAt && exercise.declaredAt ≤ contest.context.asOf),
  .fact "Anfechtungserklärung abgegeben" exercise.declared [declarationSource],
  .fact "Erklärung ist als Anfechtung gerade dieses Geschäfts rechtlich eingeordnet"
    exercise.declaredAsAvoidance [declarationSource]]

def Contest.properDeclaration (contest : Contest) (exercise : Exercise) : Branch Effect :=
  let routeSources := (contest.opponents.map (·.source)).eraseDups
  let sources := match contest.route with
    | .otherUnilateral _ => [declarationSource, beneficiarySource, agencySource]
    | _ => declarationSource :: routeSources
  ⟨"avoidance-proper-declaration", sources, exercise.id, .addressedToOpponent,
    .all [contest.declaration exercise, contest.deliveryRoute exercise (.through contest.context.asOf)], none⟩

def Contest.tentativeExercise (contest : Contest) (boundary : Boundary) : Guard :=
  let other := Guard.fact "Weiteres maßgebliches Anfechtungsereignis"
    (absentEvidence contest.exercisesClosed) [initialNullitySource, confirmationSource]
  match contest.exercise with
  | none => other
  | some exercise => .any [.all [
    contest.right.guard contest.act, contest.declaration exercise,
    .fact "Fristgerechte Ausübung für diese Erklärung nach der einschlägigen Regel (§§ 121, 124)"
      exercise.timely,
    contest.deliveryRoute exercise boundary], other]

def Contest.confirmationCandidate (contest : Contest) (event : AvoidableConfirmation) : Guard :=
  .all [contest.context.guard contest.act, contest.right.guard contest.act,
    .check "Bestätigung durch den Anfechtungsberechtigten gerade für das anfechtbare Geschäft"
      (!event.id.isEmpty && event.declarant == contest.right.holder && event.targetAct == contest.act.id),
    .check s!"Bestätigung t={event.effectiveAt} nach der Vornahme und bis zum Bezugspunkt"
      (contest.act.performedAt < event.effectiveAt && event.effectiveAt ≤ contest.context.asOf),
    .fact "Vornahme und gegebenenfalls wirksamer Zugang der Bestätigung rechtlich belegt"
      event.legallyRelevant [confirmationSource],
    .fact "Erklärung rechtlich als Bestätigung in Ansehung der Anfechtbarkeit eingeordnet"
      event.toMaintainDespiteChallenge [confirmationSource]]

def Contest.unbarredByConfirmation (contest : Contest) : Guard := .all [
  .fact "Akte für weitere einschlägige Bestätigungen abgeschlossen"
    (closureEvidence contest.confirmationsClosed) [confirmationSource],
  match contest.confirmation with
  | none => .top
  | some event => .any [.deny (contest.confirmationCandidate event),
      contest.tentativeExercise (.beforeCompetingEvent event.effectiveAt)]]

def Contest.successfulExercise (contest : Contest) : Guard :=
  .all [contest.tentativeExercise (.through contest.context.asOf), contest.unbarredByConfirmation]

/-- Zeitpunkt nur bei belegtem vollständigen Zugang und belegtem Ausbleiben
    einer entsprechend früheren vollständigen Zustellung in dieser Akte. -/
def Contest.exerciseTime (contest : Contest) : Option Tick := do
  let exercise ← contest.exercise
  (exercise.deliveries.map (·.time)).find? fun time =>
    (contest.tentativeExercise (.through time)).established &&
    (contest.tentativeExercise (.strictlyBefore time)).established false

def Contest.avoidedScope (contest : Contest) : AvoidedScope :=
  match contest.right.ground with
  | .thirdPartyDeceitDirectRight acquirer _ => .relativeTo acquirer
  | _ => .originalAct

def Contest.initialNullity (contest : Contest) : Branch Effect :=
  ⟨"avoidance-nullity-from-start", [initialNullitySource, declarationSource, confirmationSource],
    contest.act.id, .avoidedFrom contest.act.performedAt contest.avoidedScope,
    contest.successfulExercise,
    if contest.successfulExercise.established then contest.exerciseTime else none⟩

def Contest.knowledgeRules (contest : Contest) (knowledge : KnowledgeAt) : List (Branch Effect) :=
  let base := Guard.all [contest.successfulExercise,
    .check s!"Rechtlich maßgeblicher Erkenntniszeitpunkt t={knowledge.relevantAt} zur Person {knowledge.person}"
      (!knowledge.person.isEmpty && contest.act.performedAt ≤ knowledge.relevantAt &&
        knowledge.relevantAt ≤ contest.context.asOf)]
  let relation := match contest.avoidedScope with
    | .originalAct => ""
    | .relativeTo acquirer => s!" im Verhältnis zu {acquirer}"
  let target := s!"{knowledge.person} hinsichtlich {contest.act.id}{relation}"
  [⟨"avoidance-deemed-actual-knowledge-" ++ knowledge.person, [knowledgeSource], target,
      .deemedActualKnowledge knowledge.relevantAt,
      .all [base, .fact "Kenntnis der Anfechtbarkeit beim maßgeblichen Erkenntniszeitpunkt"
        (knowledge.knowledge.matches .actuallyKnew) [knowledgeSource]], contest.exerciseTime⟩,
   ⟨"avoidance-deemed-negligent-unawareness-" ++ knowledge.person, [knowledgeSource], target,
      .deemedNegligentUnawareness knowledge.relevantAt,
      .all [base, .fact "Fahrlässige Unkenntnis der Anfechtbarkeit beim maßgeblichen Erkenntniszeitpunkt"
        (knowledge.knowledge.matches .oughtToKnow) [knowledgeSource]], contest.exerciseTime⟩]

def Contest.confirmationApplies (contest : Contest) (event : AvoidableConfirmation) : Guard :=
  .all [contest.confirmationCandidate event,
    .deny (contest.tentativeExercise (.beforeCompetingEvent event.effectiveAt))]

def Contest.confirmationRules (contest : Contest) (event : AvoidableConfirmation) : List (Branch Effect) :=
  let confirmed := contest.confirmationApplies event
  [⟨"confirmed-avoidable-act", [confirmationSource], contest.act.id, .avoidanceBarred,
    confirmed, some event.effectiveAt⟩,
   ⟨"confirmation-independent-of-original-form", [formSource], event.id, .confirmationFormIndependent,
    confirmed, some event.effectiveAt⟩]

def Contest.notificationRules (contest : Contest) (exercise : Exercise) : List (Branch Effect) :=
  match contest.route with
  | .otherUnilateral details =>
    let authority := details.authority.map (·.name) |>.getD "Empfangsbehörde"
    details.affectedPeople.map fun person =>
      ⟨"agency-should-notify-" ++ person.person, [agencySource, informationSource],
        s!"{authority} gegenüber {person.person}", .agencyShouldNotify,
        .all [contest.successfulExercise,
          contest.agencyDelivery details exercise (.through contest.context.asOf),
          .check "Von der Behörde zu unterrichtende Person eindeutig bezeichnet" (!person.person.isEmpty),
          .fact s!"{person.person} ist durch {contest.act.id} unmittelbar betroffen" person.direct
            [informationSource]], none⟩
  | _ => []

def Contest.rules (contest : Contest) : List (Branch Effect) :=
  contest.opponentRules ++
    (contest.exercise.toList.flatMap fun exercise =>
      contest.properDeclaration exercise :: contest.notificationRules exercise) ++
    [contest.initialNullity] ++ contest.knowledge.flatMap contest.knowledgeRules ++
    contest.confirmation.toList.flatMap contest.confirmationRules

def Contest.hasEffect (contest : Contest) (effect : Effect) : Bool :=
  contest.rules.any fun rule => rule.outcome == effect && rule.supported

def openBranch (branch : Branch Effect) : Bool :=
  !branch.supported && !branch.guard.established false

private theorem guardExclusive (guard : Guard) (positive : Bool) :
    guard.Holds positive → ¬ guard.Holds (!positive) := by
  induction guard generalizing positive with
  | atom premise =>
    cases positive <;> cases evidence : premise.evidence <;> simp [Guard.Holds, evidence]
  | constant value => cases value <;> cases positive <;> simp [Guard.Holds]
  | neg child ih => exact ih (!positive)
  | conj left right ihL ihR =>
    cases positive
    · intro support opposed
      rcases support with evidence | evidence
      · exact ihL false evidence opposed.1
      · exact ihR false evidence opposed.2
    · intro support opposed
      rcases opposed with evidence | evidence
      · exact ihL true support.1 evidence
      · exact ihR true support.2 evidence
  | disj left right ihL ihR =>
    cases positive
    · intro support opposed
      rcases opposed with evidence | evidence
      · exact ihL false support.1 evidence
      · exact ihR false support.2 evidence
    · intro support opposed
      rcases support with evidence | evidence
      · exact ihL true evidence opposed.1
      · exact ihR true evidence opposed.2

/-- Eine positiv belegte Ausnahme verdrängt die Gesamtnichtigkeit nach § 139. -/
theorem remainder_excludes_whole_invalidity (input : PartialInvalidity) :
    (remainderException input).guard.Holds true → ¬ (wholeInvalidity input).guard.Holds true := by
  intro remainder whole
  exact guardExclusive input.exception true remainder.2 whole.2

/-- Eine bestätigungsbedingt ausgeschlossene Ausübung trägt im selben
    dynamischen Modell keine wirksame Anfechtung nach § 142. -/
theorem effective_confirmation_excludes_avoidance (contest : Contest) (event : AvoidableConfirmation)
    (selected : contest.confirmation = some event) :
    (contest.confirmationApplies event).Holds true → ¬ contest.successfulExercise.Holds true := by
  intro confirmed exercise
  simp only [Contest.confirmationApplies, Guard.all, Guard.deny, Guard.Holds, if_true,
    Bool.not_true] at confirmed
  simp only [Contest.successfulExercise, Contest.unbarredByConfirmation, selected, Guard.all,
    Guard.any, Guard.deny, Guard.Holds, if_true, Bool.not_true] at exercise
  rcases exercise.2.2 with rejected | earlier
  · exact guardExclusive (contest.confirmationCandidate event) true confirmed.1 rejected
  · exact guardExclusive (contest.tentativeExercise (.beforeCompetingEvent event.effectiveAt))
      true earlier confirmed.2

namespace Examples

def context : Context := ⟨40, .yes, .yes⟩
def original : Act := ⟨"Geschäft K", 10, .yes⟩

def partialCase : PartialInvalidity := {
  context
  act := original
  voidPart := "Teil T"
  remainder := "Rest R"
  legallyUnitary := .yes
  partVoid := .yes
  separable := .yes
  wouldMakeRemainder := .no }

def retainedRemainder : PartialInvalidity := { partialCase with wouldMakeRemainder := .yes }
def indivisible : PartialInvalidity := { retainedRemainder with separable := .no }
def partialOpen : PartialInvalidity := { partialCase with wouldMakeRemainder := .unknown }
def specialRule : PartialInvalidity := {
  partialCase with context := { context with ordinaryRegime := .no } }

def conversion : Conversion := {
  context
  original
  substitute := "Ersatzgeschäft E"
  originalVoid := .yes
  meetsSubstituteRequirements := .yes
  wouldWantSubstituteKnowingInvalidity := .yes }

def conversionUnsuitable : Conversion := { conversion with meetsSubstituteRequirements := .no }
def conversionOpen : Conversion := { conversion with wouldWantSubstituteKnowingInvalidity := .unknown }

def renewal : NullConfirmation := {
  context
  original
  renewal := "Neue Vornahme K2"
  confirmedAt := 23
  originalVoid := .yes
  confirmationConduct := .yes
  byOriginalMakers := .yes
  contract := .yes
  allContractPartiesConfirm := .yes
  conditionsForRenewedContract := .yes
  dispositivePartyArrangement := .no }

def unilateralRenewal : NullConfirmation := {
  renewal with
  contract := .no
  allContractPartiesConfirm := .unknown
  conditionsForRenewedContract := .unknown
  dispositivePartyArrangement := .unknown }
def renewalWithoutForm : NullConfirmation := { renewal with conditionsForRenewedContract := .no }
def renewalPartyOpen : NullConfirmation := { renewal with
  byOriginalMakers := .unknown, allContractPartiesConfirm := .unknown }
def partiesArrangedEffect : NullConfirmation := { renewal with dispositivePartyArrangement := .yes }

def personAccess (id : String) (time : Tick) : Access := ⟨.person id, time, .yes⟩
def agencyAccess (id : String) (time : Tick) : Access := ⟨.agency id, time, .yes⟩

def declaration (deliveries : List Access) : Exercise := {
  id := "Anfechtungserklärung W"
  declarant := "A"
  targetAct := original.id
  declaredAt := 20
  declared := .yes
  declaredAsAvoidance := .yes
  timely := .yes
  deliveries
  deliveriesClosed := .yes }

def baseContest : Contest := {
  context
  act := original
  route := .contract "B"
  right := ⟨original.id, "A", .contentError, .yes, .yes⟩
  exercise := some (declaration [personAccess "B" 22])
  exercisesClosed := .yes
  confirmationsClosed := .yes }

def knowledgeCases : Contest := {
  baseContest with knowledge := [⟨"X", 15, .actuallyKnew⟩, ⟨"Y", 16, .oughtToKnow⟩,
    ⟨"Z", 16, .neither⟩, ⟨"Q", 18, .unknown⟩] }

def noGround : Contest := { baseContest with right := { baseContest.right with validGround := .no } }
def unknownDeadline : Contest := { baseContest with exercise := some {
  declaration [personAccess "B" 22] with timely := .unknown } }
def lateAvoidance : Contest := { baseContest with exercise := some {
  declaration [personAccess "B" 22] with timely := .no } }
def beforeAccess : Contest := { knowledgeCases with context := { context with asOf := 21 } }

def wrongContractOpponent : Contest := {
  baseContest with exercise := some (declaration [personAccess "G" 22]) }

def directAcquirer : Contest := {
  baseContest with
  right := { baseContest.right with ground := .thirdPartyDeceitDirectRight "G" .yes }
  exercise := some (declaration [personAccess "G" 22]) }

def directWrongOpponent : Contest := {
  directAcquirer with exercise := some (declaration [personAccess "B" 22]) }
def directAcquisitionOpen : Contest := { directAcquirer with
  right := { directAcquirer.right with
    ground := .thirdPartyDeceitDirectRight "G" .unknown, validGround := .unknown } }

def unilateral : Contest := { baseContest with route := .unilateralToPerson "B" }

def optionalAgency : Contest := {
  baseContest with route := .unilateralToPersonOrAgency "B" "Amt M" (.agency "Amt M") }

def optionalWrongAgency : Contest := {
  optionalAgency with exercise := some (declaration [agencyAccess "Amt M" 22]) }

def privateRoute : OtherUnilateral := {
  beneficiaries := [⟨"B", .yes⟩, ⟨"G", .yes⟩]
  beneficiariesClosed := .yes
  authorityRecordClosed := .yes }

def beneficiaries : Contest := {
  baseContest with
  route := .otherUnilateral privateRoute
  exercise := some (declaration [personAccess "G" 24, personAccess "B" 22]) }

def missingBeneficiary : Contest := {
  beneficiaries with exercise := some (declaration [personAccess "B" 22]) }

def openBeneficiaries : Contest := { missingBeneficiary with route := .otherUnilateral {
  privateRoute with beneficiaries := [⟨"B", .yes⟩], beneficiariesClosed := .no } }

def authorityRoute : OtherUnilateral := {
  privateRoute with
  authority := some ⟨"Amt M", .yes⟩
  affectedPeople := [⟨"C", .yes⟩, ⟨"D", .no⟩, ⟨"E", .unknown⟩] }

def authorityExercise : Contest := {
  beneficiaries with
  route := .otherUnilateral authorityRoute
  exercise := some (declaration [agencyAccess "Amt M" 22]) }

def authorityUnavailable : Contest := { authorityExercise with route := .otherUnilateral {
  authorityRoute with authority := some ⟨"Amt M", .no⟩ } }

def confirmation (time : Tick) : AvoidableConfirmation := {
  id := "Bestätigung F"
  declarant := "A"
  targetAct := original.id
  effectiveAt := time
  legallyRelevant := .yes
  toMaintainDespiteChallenge := .yes }

def beforeChallenge : Contest := { baseContest with confirmation := some (confirmation 18) }
def afterChallenge : Contest := { baseContest with confirmation := some (confirmation 25) }
def concurrent : Contest := { baseContest with confirmation := some (confirmation 22) }
def confirmationOpen : Contest := { baseContest with confirmation := some {
  confirmation 18 with toMaintainDespiteChallenge := .unknown } }
def confirmationByOther : Contest := { baseContest with confirmation := some {
  confirmation 18 with declarant := "B" } }
def standaloneConfirmation : Contest := { beforeChallenge with exercise := none }
def openExerciseHistory : Contest := { standaloneConfirmation with exercisesClosed := .unknown }

end Examples

open Examples in
theorem partial_invalidity_cases :
    (wholeInvalidity partialCase).supported = true ∧
    (wholeInvalidity indivisible).supported = true ∧
    (remainderException retainedRemainder).supported = true ∧
    (wholeInvalidity retainedRemainder).supported = false ∧
    openBranch (wholeInvalidity partialOpen) = true ∧
    openBranch (remainderException partialOpen) = true ∧
    (wholeInvalidity specialRule).supported = false := by decide

open Examples in
theorem conversion_cases :
    (substituteAct conversion).supported = true ∧
    (substituteAct conversion).subject = conversion.substitute ∧
    (substituteAct conversion).subject ≠ conversion.original.id ∧
    (substituteAct conversionUnsuitable).supported = false ∧
    openBranch (substituteAct conversionOpen) = true := by decide

open Examples in
theorem renewal_cases :
    (renewedAct renewal).supported = true ∧ (renewedAct unilateralRenewal).supported = true ∧
    (renewedAct renewal).eventAt = some 23 ∧ (renewedAct renewal).subject ≠ original.id ∧
    (renewedAct renewalWithoutForm).supported = true ∧
    (mutualObligation unilateralRenewal).supported = false ∧
    (mutualObligation renewal).supported = true ∧ (mutualObligation renewalWithoutForm).supported = false ∧
    (mutualObligation partiesArrangedEffect).supported = false ∧
    openBranch (mutualObligation renewalPartyOpen) = true := by decide

open Examples in
theorem avoidance_changes_legal_time_without_rewriting_events :
    knowledgeCases.hasEffect (.avoidedFrom 10 .originalAct) = true ∧
    knowledgeCases.initialNullity.eventAt = some 22 ∧
    beforeAccess.hasEffect (.avoidedFrom 10 .originalAct) = false ∧
    knowledgeCases.hasEffect (.deemedActualKnowledge 15) = true ∧
    knowledgeCases.hasEffect (.deemedNegligentUnawareness 16) = true ∧
    beforeAccess.hasEffect (.deemedActualKnowledge 15) = false ∧
    knowledgeCases.hasEffect (.deemedActualKnowledge 16) = false ∧
    knowledgeCases.hasEffect (.deemedNegligentUnawareness 18) = false := by decide

open Examples in
theorem competent_and_timely_exercise_cases :
    baseContest.hasEffect .addressedToOpponent = true ∧
    noGround.hasEffect .addressedToOpponent = true ∧
    noGround.hasEffect (.avoidedFrom 10 .originalAct) = false ∧
    lateAvoidance.hasEffect (.avoidedFrom 10 .originalAct) = false ∧
    openBranch unknownDeadline.initialNullity = true ∧
    wrongContractOpponent.hasEffect .addressedToOpponent = false := by decide

open Examples in
theorem direct_acquirer_scope_cases :
    directAcquirer.hasEffect (.avoidedFrom 10 (.relativeTo "G")) = true ∧
    directAcquirer.hasEffect (.avoidedFrom 10 .originalAct) = false ∧
    directWrongOpponent.hasEffect .addressedToOpponent = false ∧
    openBranch directAcquisitionOpen.initialNullity = true := by decide

open Examples in
theorem unilateral_person_routes :
    unilateral.hasEffect (.avoidedFrom 10 .originalAct) = true ∧
    optionalAgency.hasEffect (.avoidedFrom 10 .originalAct) = true ∧
    optionalWrongAgency.hasEffect .addressedToOpponent = false ∧
    optionalWrongAgency.hasEffect .agencyRouteAvailable = false := by decide

open Examples in
theorem all_beneficiaries_must_be_accounted_for :
    beneficiaries.hasEffect .addressedToOpponent = true ∧ beneficiaries.exerciseTime = some 24 ∧
    missingBeneficiary.hasEffect .addressedToOpponent = false ∧
    openBranch openBeneficiaries.initialNullity = true := by decide

open Examples in
theorem agency_route_and_separate_notification :
    authorityExercise.hasEffect .agencyRouteAvailable = true ∧
    authorityExercise.hasEffect (.avoidedFrom 10 .originalAct) = true ∧
    authorityExercise.hasEffect .agencyShouldNotify = true ∧
    authorityExercise.rules.any (fun rule => rule.id == "agency-should-notify-D" && rule.supported) = false ∧
    authorityUnavailable.hasEffect .agencyShouldNotify = false ∧
    authorityUnavailable.hasEffect (.avoidedFrom 10 .originalAct) = false := by decide

open Examples in
theorem confirmation_order_cases :
    beforeChallenge.hasEffect .avoidanceBarred = true ∧
    beforeChallenge.hasEffect .confirmationFormIndependent = true ∧
    beforeChallenge.hasEffect (.avoidedFrom 10 .originalAct) = false ∧
    afterChallenge.hasEffect (.avoidedFrom 10 .originalAct) = true ∧
    afterChallenge.hasEffect .avoidanceBarred = false ∧
    openBranch concurrent.initialNullity = true ∧
    ((concurrent.confirmationRules (confirmation 22)).any openBranch) = true := by decide

open Examples in
theorem qualification_and_confirmation_record_cases :
    standaloneConfirmation.hasEffect .avoidanceBarred = true ∧
    confirmationByOther.hasEffect .avoidanceBarred = false ∧
    confirmationByOther.hasEffect (.avoidedFrom 10 .originalAct) = true ∧
    openBranch confirmationOpen.initialNullity = true ∧
    ((openExerciseHistory.confirmationRules (confirmation 18)).any openBranch) = true := by decide

private def mkCase (id description : String) (context : Context) (rules : List (Branch Effect))
    (issues : List String := []) (premises : List Premise := []) : PackageCase :=
  { id, description, findings := rules.map (Branch.map Effect.render), asOf := some context.asOf, issues, premises }

private def partialExample (id description : String) (facts : PartialInvalidity)
    (issues : List String := []) : PackageCase :=
  mkCase id description facts.context [wholeInvalidity facts, remainderException facts] issues

private def conversionExample (id description : String) (facts : Conversion) : PackageCase :=
  mkCase id description facts.context [substituteAct facts]

private def renewalExample (id description : String) (facts : NullConfirmation) : PackageCase :=
  mkCase id description facts.context [renewedAct facts, mutualObligation facts]

private def contestExample (id description : String) (contest : Contest)
    (issues : List String := []) (premises : List Premise := []) : PackageCase :=
  mkCase id description contest.context contest.rules issues premises

open Examples in
def package : Package := {
  id := "invalidity-effects"
  title := "Teilnichtigkeit, Umdeutung, Bestätigung und Anfechtungsfolgen (§§ 139–144 BGB)"
  cases := [
    partialExample "N-partial-void" "In einem einheitlichen, objektiv teilbaren Geschäft ist T nichtig. Ohne T wäre das Geschäft nach festgestelltem hypothetischem Willen unterblieben." partialCase,
    partialExample "N-remainder" "Der Rest R ist abtrennbar und wäre auch ohne T vorgenommen worden." retainedRemainder,
    partialExample "N-indivisible" "Der Gedanke einer Fortsetzung ist belegt. Ein rechtlich selbständiger Rest lässt sich im konkreten Geschäft nicht abtrennen." indivisible,
    partialExample "N-partial-will-open" "T ist nichtig und objektiv abtrennbar. Der mutmaßliche Wille der Beteiligten bleibt offen." partialOpen,
    partialExample "N-special-regime" "Die Rechtsfolge der Unwirksamkeit einer AGB-Bestimmung richtet sich im Fall nach § 306." specialRule
      ["Voraussetzungen und Rechtsfolgen des § 306 BGB gehören in eine eigene Fallprüfung."],
    conversionExample "N-conversion" "K ist nichtig, erfüllt aber die Voraussetzungen des anderen Geschäfts E. Bei Kenntnis der Nichtigkeit wäre dessen Geltung gewollt." conversion,
    conversionExample "N-conversion-defect" "K ist nichtig. E scheitert an seinen eigenen Formvoraussetzungen." conversionUnsuitable,
    conversionExample "N-conversion-will-open" "Die Voraussetzungen von E sind belegt. Der Wille zur Geltung von E bei Kenntnis der Nichtigkeit bleibt offen." conversionOpen,
    renewalExample "N-renew-unilateral" "Derjenige, der K als nichtiges einseitiges Rechtsgeschäft vorgenommen hat, bestätigt es bei t=23." unilateralRenewal,
    renewalExample "N-renew-contract" "Die Parteien bestätigen K bei t=23 in der erforderlichen Form und regeln die wirtschaftliche Wirkung nicht eigenständig." renewal,
    renewalExample "N-renew-form-missing" "Die Bestätigung als erneute Vornahme bei t=23 ist belegt. Voraussetzungen für einen wirksamen neuen Vertrag fehlen." renewalWithoutForm,
    renewalExample "N-renew-parties-open" "Ob alle ursprünglichen Vertragsparteien an der Bestätigung beteiligt waren, bleibt offen." renewalPartyOpen,
    renewalExample "N-renew-arrangement" "Bei wirksamer Bestätigung legen die Parteien die daraus folgende wirtschaftliche Stellung eindeutig selbst fest." partiesArrangedEffect,
    contestExample "N-avoidance-contract" "K wurde bei t=10 geschlossen. B erhält die fristgerechte Anfechtungserklärung bei t=22. X kannte die Anfechtbarkeit, Y hätte sie kennen müssen. Z hatte weder Kenntnis noch Kennenmüssen, bei Q bleibt dies offen." knowledgeCases,
    contestExample "N-no-ground" "Die Erklärung erreicht den Vertragspartner B. Ein materieller Anfechtungsgrund ist ausdrücklich ausgeschlossen." noGround,
    contestExample "N-timeliness-open" "Die Erklärung geht B zu. Die rechtzeitige Ausübung ist ungeklärt." unknownDeadline,
    contestExample "N-avoidance-late" "Die ansonsten einschlägige Erklärung erreicht B. Die maßgebliche Anfechtungsfrist ist ausdrücklich versäumt." lateAvoidance,
    contestExample "N-before-receipt" "Die Chronik enthält den Zugang bei B bei t=22. Bewertet wird der Zustand bei t=21." beforeAccess,
    contestExample "N-wrong-contract-opponent" "Eine Dritte erhält die Erklärung. Dem Vertragspartner B geht sie nicht zu." wrongContractOpponent,
    contestExample "N-direct-acquirer" "G hat im Fall der Dritttäuschung nach § 123 Abs. 2 Satz 2 unmittelbar ein Recht aus dem Vertrag erworben und erhält die Erklärung bei t=22." directAcquirer,
    contestExample "N-direct-wrong-addressee" "Im Fall der Anfechtung gegenüber der Rechtserwerberin G erreicht die Erklärung nur Vertragspartner B." directWrongOpponent,
    contestExample "N-direct-acquisition-open" "Ob G unmittelbar ein Recht aus dem Vertrag erworben hat, ist offen." directAcquisitionOpen,
    contestExample "N-unilateral-person" "K war als einseitiges Rechtsgeschäft gegenüber B vorzunehmen. B erhält die Anfechtungserklärung." unilateral,
    contestExample "N-optional-original-agency" "K konnte gegenüber B oder Amt M vorgenommen werden und wurde gegenüber dem Amt vorgenommen. Die Anfechtungserklärung erreicht B." optionalAgency,
    contestExample "N-optional-wrong-agency" "K konnte gegenüber B oder Amt M vorgenommen werden. Die Anfechtungserklärung erreicht nur Amt M." optionalWrongAgency,
    contestExample "N-beneficiaries-all" "Aus K ziehen B und G unmittelbar einen rechtlichen Vorteil. Die vollständige Akte belegt Zugang bei B bei t=22 und bei G bei t=24." beneficiaries,
    contestExample "N-beneficiary-missing" "B und G ziehen unmittelbar einen rechtlichen Vorteil. Die vollständige Akte belegt Zugang nur bei B." missingBeneficiary,
    contestExample "N-beneficiary-record-open" "B ist unmittelbar begünstigt und erhält die Anfechtungserklärung. Der Kreis der Begünstigten ist unvollständig erfasst." openBeneficiaries,
    contestExample "N-required-agency" "K war gegenüber Amt M zu erklären. Amt M erhält die fristgerechte Anfechtungserklärung bei t=22. C ist unmittelbar betroffen, D ausdrücklich nicht, bei E ist die Betroffenheit offen." authorityExercise,
    contestExample "N-agency-not-required" "K war nicht gegenüber Amt M zu erklären. Die Anfechtungserklärung wird nur Amt M zugestellt." authorityUnavailable,
    contestExample "N-confirmed-before" "A bestätigt das anfechtbare Geschäft bei t=18. Die zunächst vorgesehene Form wird für die Bestätigung nicht verwendet. Bs Zugang der Anfechtung folgt bei t=22." beforeChallenge []
      [⟨"Bestätigung wahrt die für das ursprüngliche Geschäft bestimmte Form", .no, .casePremise, [formSource]⟩],
    contestExample "N-confirmed-after" "Bs Zugang der wirksamen Anfechtung erfolgt bei t=22. A äußert sich erst bei t=25 erneut zustimmend." afterChallenge
      ["Ob das Verhalten bei t=25 als Bestätigung des nichtigen Geschäfts nach § 141 einzuordnen ist, erfordert dessen eigene Voraussetzungen."],
    contestExample "N-same-time" "Zugang der Anfechtungserklärung und rechtlich maßgebliche Zeitmarke der Bestätigung fallen auf t=22. Ihre Reihenfolge ist offen." concurrent,
    contestExample "N-confirmation-open" "Ob A sich bei t=18 in Ansehung der Anfechtbarkeit für die Aufrechterhaltung entschieden hat, bleibt offen." confirmationOpen,
    contestExample "N-confirmation-wrong-person" "Nur B äußert sich bestätigend. Anfechtungsberechtigt ist A." confirmationByOther,
    contestExample "N-confirmation-no-attempt" "A bestätigt K bei t=18. Die Akte schließt eine zuvor wirksame Anfechtung aus." standaloneConfirmation,
    contestExample "N-confirmation-history-open" "A hat sich bei t=18 bestätigend geäußert. Ob zuvor wirksam angefochten wurde, bleibt offen." openExerciseHistory ] }

end GermanLegalLean.BGB.InvalidityEffects
