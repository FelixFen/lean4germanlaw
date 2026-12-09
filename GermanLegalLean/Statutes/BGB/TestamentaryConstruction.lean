import GermanLegalLean.Statutes.BGB.TestamentaryConditionsAndStatus

namespace GermanLegalLean.BGB.TestamentaryConstruction

open InheritanceAcceptance (Observed)
open TestamentaryDesignations (Gift)
open TestamentaryConditionsAndStatus

private def preferenceId := "bgb.2084.1.preference-for-successful-interpretation"
private def severabilityId := "bgb.2085.1.separability-of-testamentary-dispositions"
private def reservationId := "bgb.2086.1.effect-of-unused-supplement-reservation"
private def intentRef := "bgb.133.1.actual-intention"

private def fact (label : String) (evidence : Evidence) (refs : List String) : Guard := .fact label evidence refs
private def missing (label : String) (e : Evidence) (refs : List String) : Guard :=
  fact label (if e == .disputed then .disputed else .unknown) refs
private def openBy (label : String) (refs : List String) : Guard := fact label .unknown refs

private def earlier (a b : Option Tick) (label : String) (refs : List String) : Guard :=
  match a, b with
  | some a, some b => if a == b then openBy (label ++ ". Reihenfolge bei gleicher Zeitmarke ist offen.") refs
    else .check s!"{label}, t={a} < t={b}" (a < b)
  | _, _ => openBy (label ++ ". Beide rechtlich maßgeblichen Zeitpunkte sind festgestellt.") refs

private def emit (id subject outcome : String) (refs : List String) (g : Guard)
    (time : Option Tick := none) : Branch String := ⟨id, refs, subject, outcome, g, time⟩

namespace Interpretation

structure Reading where
  id : String
  will : String
  clause : String
  scope : String
  description : String
  plausibleAfterReviewOfActualIntent : Evidence := .unknown
  canProduceTestamentaryEffectInThisScope : Evidence := .unknown
  deriving BEq, Repr

structure Facts where
  gift : Gift
  scope : String
  readings : List Reading := []
  candidatesExhaustiveInThisReview : Evidence := .unknown
  deriving Repr

def Facts.guard (f : Facts) : Guard :=
  let refs := [preferenceId]
  let names := f.readings.map (·.id)
  .all [f.gift.guard refs, f.gift.inDoubt refs,
    .check "Auslegung betrifft einen bezeichneten Wirkungsumfang und Lesarten mit eindeutigen Kennungen"
      (!f.scope.isEmpty && names.all (!·.isEmpty) && names.eraseDups.length == names.length)]

def Facts.belongs (f : Facts) (r : Reading) : Guard :=
  .check "Lesart betrifft dieselbe Verfügung und denselben Wirkungsumfang"
    (!r.description.isEmpty && r.will == f.gift.will.id && r.clause == f.gift.clause && r.scope == f.scope)

def Facts.plausible (f : Facts) (r : Reading) : Guard := .all [f.belongs r,
  fact "Deutung kommt nach Prüfung von Wortlaut und tatsächlichem Willen als Auslegungsalternative in Betracht"
    r.plausibleAfterReviewOfActualIntent [preferenceId, intentRef]]

def Facts.canSucceed (f : Facts) (r : Reading) : Guard := .all [f.plausible r,
  fact "Diese Deutung kann im bezeichneten rechtlichen Ausschnitt Erfolg haben"
    r.canProduceTestamentaryEffectInThisScope [preferenceId]]

def Facts.cannotSucceed (f : Facts) (r : Reading) : Guard := .all [f.plausible r,
  .deny (fact "Diese Deutung kann im bezeichneten rechtlichen Ausschnitt Erfolg haben"
    r.canProduceTestamentaryEffectInThisScope [preferenceId])]

def Facts.prefers (f : Facts) (favored rival : Reading) : Guard := .all [f.guard,
  .check "Verglichen werden zwei verschiedene im Prüfbestand erfasste Deutungen"
    (favored.id != rival.id && f.readings.contains favored && f.readings.contains rival),
  f.canSucceed favored, f.cannotSucceed rival]

def Facts.clearComparison (f : Facts) (r : Reading) : Guard := .any [
  .all [f.belongs r, .deny (fact "Lesart kommt nach der Prüfung rechtlich in Betracht"
    r.plausibleAfterReviewOfActualIntent [preferenceId, intentRef])],
  f.canSucceed r, f.cannotSucceed r]

def Facts.completeForChoice (f : Facts) : Guard := .all ([f.guard,
    if f.candidatesExhaustiveInThisReview == .yes then .top else
      missing "Für die eindeutige Auswahl ist die Liste aller verbleibenden Deutungen vollständig geprüft"
        f.candidatesExhaustiveInThisReview [preferenceId]] ++ f.readings.map f.clearComparison)

def Facts.successfulReadings (f : Facts) : List Reading := f.readings.filter (fun r => (f.canSucceed r).established)

def Facts.uniqueChoice (f : Facts) : Option String :=
  if f.completeForChoice.established && f.readings.any (fun r => (f.cannotSucceed r).established) then
    match f.successfulReadings with | [r] => some r.id | _ => none
  else none

def Facts.choiceGuard (f : Facts) : Guard := .all [f.completeForChoice,
  .any (f.readings.map f.cannotSucceed),
  if f.completeForChoice.established then
    .check "Genau eine der in Frage kommenden Auslegungen kann rechtlich Erfolg haben" (f.successfulReadings.length == 1)
  else .top]

def Facts.findings (f : Facts) : List (Branch String) :=
  let refs := [preferenceId]
  let preference := f.readings.flatMap fun a => (f.readings.filter (·.id != a.id)).map fun b =>
    emit s!"2084-prefer-{a.id}-over-{b.id}" f.gift.clause
      s!"Im Zweifel ist die erfolgsoffene Deutung {a.description} der Deutung {b.description} in diesem Umfang vorzuziehen."
      refs (f.prefers a b)
  preference ++ [emit "2084-complete-comparison-selects-one-successful-reading" f.gift.clause
      (match f.uniqueChoice with
       | some id => s!"In der überprüften vollständigen Menge ist die Deutung {id} nach § 2084 vorzuziehen."
       | none => "Eine eindeutige Lesart aus § 2084 hängt von der vollständigen und geklärten Vergleichslage ab.")
      refs f.choiceGuard,
    emit "2084-several-readings-can-produce-an-effect" f.gift.clause
      "Mehr als eine geprüfte Deutung kann Erfolg haben. Der Gesichtspunkt des § 2084 allein entscheidet zwischen ihnen nicht."
      refs (.all [f.guard,
        if 2 ≤ f.successfulReadings.length then .top
        else if f.completeForChoice.established then .bottom
        else openBy "Weitere rechtlich erfolgsoffene Deutungen sind zu prüfen" refs])]

end Interpretation

namespace Separability

structure OtherDisposition where
  will : String
  clause : String
  scope : String
  separatelyContainedInSameWill : Evidence := .unknown
  deriving Repr

inductive Invalidity where
  | independentlyEstablished (provedForThisPart : Evidence)
  | byPartnerRelationship (facts : Relationship.Facts) (cause : Relationship.Cause)
  | unclear | disputed
  deriving Repr

inductive SourceExtent where
  | wholeDisposition | specifiedPart (id : String)
  deriving BEq, Repr

structure Facts where
  gift : Gift
  sourceExtent : SourceExtent
  other : OtherDisposition
  invalidity : Invalidity := .unclear
  wouldNotHaveMadeOtherWithoutInvalidPart : Evidence := .unknown
  deriving Repr

def Facts.pair (f : Facts) : Guard := .all [f.gift.guard [severabilityId],
  .check "Es werden zwei getrennt bezeichnete Verfügungen in demselben Testament beurteilt"
    (f.other.will == f.gift.will.id && !f.other.clause.isEmpty &&
      f.other.clause != f.gift.clause && !f.other.scope.isEmpty),
  match f.sourceExtent with
  | .wholeDisposition => .top
  | .specifiedPart id => .check "Ausgangsunwirksamkeit betrifft einen bezeichneten Teil der Verfügung" !id.isEmpty,
  fact "Die untersuchte andere Verfügung ist als eigener Ausschnitt dieses Testaments festgestellt"
    f.other.separatelyContainedInSameWill [severabilityId]]

def Facts.establishedInvalidity (f : Facts) : Guard :=
  let refs := [severabilityId]
  match f.invalidity with
  | .independentlyEstablished e => fact "Unwirksamkeit der ersten Verfügung im bezeichneten Umfang ist unabhängig festgestellt" e refs
  | .byPartnerRelationship r cause => .all [
      .check "Beziehungsbefund betrifft dieselbe unwirksame Zuwendung, denselben Nachlass und denselben Erbfall"
        (r.gift.will.id == f.gift.will.id && r.gift.will.testator == f.gift.will.testator && r.gift.clause == f.gift.clause &&
          r.gift.estate == f.gift.estate && r.gift.deathAt == f.gift.deathAt && r.gift.will.review.asOf == f.gift.will.review.asOf),
      .check "Die aus § 2077 ausgewertete Unwirksamkeit betrifft die gesamte ausgewählte Verfügung"
        (f.sourceExtent == .wholeDisposition),
      r.invalidFor cause]
  | .unclear => openBy "Tatsächliche Unwirksamkeit im bezeichneten Umfang ist geklärt" refs
  | .disputed => fact "Unwirksamkeit im bezeichneten Umfang ist streitig" .disputed refs

def Facts.dependence (f : Facts) : Guard :=
  fact "Der Erblasser hätte die andere Verfügung im erfassten Umfang ohne die unwirksame Verfügung nicht getroffen"
    f.wouldNotHaveMadeOtherWithoutInvalidPart [severabilityId]

def Facts.findings (f : Facts) : List (Branch String) :=
  let refs := [severabilityId]
  let base := Guard.all [f.pair, f.establishedInvalidity]
  [emit "2085-other-disposition-fails-because-of-proved-dependence" f.other.scope
    "Die festgestellte Unwirksamkeit erfasst auch die andere Verfügung, da diese von der ersten nach dem Willen des Erblassers abhing."
    refs (.all [base, f.dependence]) (some f.gift.deathAt),
   emit "2085-other-disposition-survives-separate-invalidity-in-reviewed-scope" f.other.scope
    "Die andere Verfügung bleibt von der geprüften Teilunwirksamkeit unberührt."
    refs (.all [base, .deny f.dependence]) (some f.gift.deathAt)]

end Separability

namespace Supplement

structure Reservation where
  will : String
  clause : String
  textId : String
  introduced : Observed := {}
  qualifiesAsSupplementReservation : Evidence := .unknown
  deriving Repr

inductive Supplementation where
  | noneBeforeLegalCutoff (recordReviewed : Evidence)
  | effected (will : String) (clause : String) (finishingInstrument : String)
      (time : Observed) (validForThisReservation : Evidence)
  | unclear | disputed
  deriving Repr

structure Facts where
  gift : Gift
  reservation : Reservation
  supplement : Supplementation := .unclear
  forceWasDependentOnSupplement : Evidence := .unknown
  deriving Repr

def Facts.reservationAttached (f : Facts) : Guard :=
  let refs := [reservationId]
  .all [f.gift.guard refs,
    .check "Vorbehalt ist eindeutig der ausgewählten Klausel desselben Testaments beigefügt"
      (!f.reservation.textId.isEmpty && f.reservation.will == f.gift.will.id && f.reservation.clause == f.gift.clause),
    f.reservation.introduced.byTime "Testamentarischer Vorbehalt ist tatsächlich beigefügt worden" f.gift.will.review.asOf refs,
    earlier f.reservation.introduced.time (some f.gift.deathAt) "Vorbehalt war vor dem Tod Bestandteil der Verfügung" refs,
    fact "Der beigefügte Vorbehalt betrifft gerade eine spätere Ergänzung dieser Verfügung"
      f.reservation.qualifiesAsSupplementReservation refs]

def Facts.noSupplement (f : Facts) : Guard :=
  let refs := [reservationId]
  match f.supplement with
  | .noneBeforeLegalCutoff evidence =>
      fact "Die rechtlich vollständig geprüfte Errichtungsgeschichte enthält die vorbehaltene Ergänzung bis zur maßgeblichen Grenze nicht"
        evidence refs
  | .effected will clause supplement e valid =>
    let completed := Guard.all [.check "Ergänzung gehört zur identischen Verfügung und ist konkret bezeichnet"
        (will == f.gift.will.id && clause == f.gift.clause && !supplement.isEmpty),
      e.byTime "Die rechtlich zugeordnete Ergänzung ist tatsächlich erfolgt" f.gift.will.review.asOf refs,
      earlier e.time (some f.gift.deathAt) "Ergänzung erfolgte vor dem Erbfall" refs,
      fact "Ergänzung ist für den ausgewiesenen Vorbehalt rechtlich wirksam geworden" valid refs]
    if completed.established then .bottom else
      missing "Ergänzungsgeschichte bleibt nach Prüfung der vorgelegten Erklärung offen" valid refs
  | .unclear => openBy "Ob die vorbehaltene Ergänzung tatsächlich unterblieben ist, bleibt zu klären" refs
  | .disputed => fact "Die vorbehaltene Ergänzung ist streitig" .disputed refs

def Facts.dependence (f : Facts) : Guard :=
  fact "Die Wirksamkeit der bezeichneten Verfügung sollte nach dem geprüften Willen von der Ergänzung abhängen"
    f.forceWasDependentOnSupplement [reservationId]

def Facts.findings (f : Facts) : List (Branch String) :=
  let refs := [reservationId]
  let base := Guard.all [f.reservationAttached, f.noSupplement]
  [emit "2086-disposition-retains-effect-despite-unmade-supplement" f.gift.clause
    "Die Verfügung bleibt trotz unterbliebener Ergänzung in dem nach § 2086 geprüften Umfang wirksam."
    refs (.all [base, .deny f.dependence]) (some f.gift.deathAt),
   emit "2086-dependent-disposition-lacks-effect-without-supplement" f.gift.clause
    "Die Verfügung sollte erst mit der Ergänzung wirksam sein. Die Unterlassung der Ergänzung hindert hier ihre Wirkung."
    refs (.all [base, f.dependence]) (some f.gift.deathAt)]

end Supplement

namespace Examples

private def gift (id description : String) : Gift :=
  ⟨⟨⟨id, description, 125, .yes⟩, "Testament R", "Karl", .at 20⟩, "Zuwendung K", "Nachlass Karl",
    60, .yes, .yes, .unknown, .yes⟩

private def validReading : Interpretation.Reading := ⟨"A", "Testament R", "Zuwendung K", "Leistungsumfang L",
  "Vermächtnis der einzelnen Sache", .yes, .yes⟩
private def unsuccessful : Interpretation.Reading := ⟨"B", "Testament R", "Zuwendung K", "Leistungsumfang L",
  "rechtlich unmögliche Zuwendung dieser Sache", .yes, .no⟩
private def otherSuccessful : Interpretation.Reading := ⟨"C", "Testament R", "Zuwendung K", "Leistungsumfang L",
  "zweckbestimmte Zuwendung der Sache", .yes, .yes⟩

private def oneSucceeds : Interpretation.Facts := ⟨gift "T2084-one-of-two-plausible-readings-can-take-effect"
  "Bei echter Mehrdeutigkeit der Klausel kann A rechtlich Erfolg haben. Der konkurrierende und vollständig geprüfte Vorschlag B kann in demselben Ausschnitt keinen Erfolg haben.",
  "Leistungsumfang L", [validReading, unsuccessful], .yes⟩
private def multipleSuccess : Interpretation.Facts := { oneSucceeds with
  gift := gift "T2084-two-successful-readings-are-not-ordered-by-the-default"
    "A und C können jeweils Erfolg haben, B kann im selben Ausschnitt keinen Erfolg haben."
  readings := [validReading, unsuccessful, otherSuccessful] }
private def unclearOutcome : Interpretation.Facts := { oneSucceeds with
  gift := gift "T2084-open-success-of-competing-interpretation-is-not-refutation"
    "A kann rechtlich Erfolg haben. Ob die gleichermaßen plausible Lesart B Erfolg haben kann, ist ungeklärt."
  readings := [validReading, { unsuccessful with canProduceTestamentaryEffectInThisScope := .unknown }] }
private def inventoryOpen : Interpretation.Facts := { oneSucceeds with
  gift := gift "T2084-partial-candidate-catalog-supports-pairwise-only"
    "Der Vergleich von A und B steht fest. Ob weitere Deutungen in Betracht kommen, ist noch ungeklärt."
  candidatesExhaustiveInThisReview := .unknown }
private def intentKnown : Interpretation.Facts := { oneSucceeds with
  gift := { gift "T2084-actual-intention-established-removes-interpretive-doubt"
    "Der wirkliche Wille konnte festgestellt werden. Die Zweifelsregel soll die eindeutige Deutung nicht ersetzen." with
      interpretiveDoubt := .no } }
private def wrongReadingScope : Interpretation.Facts := { oneSucceeds with
  gift := gift "T2084-readings-of-different-scope-cannot-be-compared"
    "Der negative Rechtsbefund zu B betrifft einen anderen Wirkungsumfang als der Erfolg von A."
  readings := [validReading, { unsuccessful with scope := "Fremder Wirkungsumfang" }] }
private def suppliedImpostor := { unsuccessful with description := "Andere Akte mit gleicher Kennung" }

private def other : Separability.OtherDisposition := ⟨"Testament R", "Weitere Verfügung W", "Anderer Verfügungsausschnitt J", .yes⟩
private def separable : Separability.Facts := ⟨gift "T2085-independent-disposition-survives-another-invalid-one"
  "Eine Verfügung des Testaments ist erwiesen unwirksam. Karl hätte die andere Verfügung auch unabhängig davon getroffen.",
  .specifiedPart "Geprüfter Teil, Unwirksamkeit nachgewiesen", other, .independentlyEstablished .yes, .no⟩
private def dependent : Separability.Facts := { separable with
  gift := gift "T2085-dependent-disposition-also-loses-effect"
    "Für zwei Verfügungen in demselben Testament ist rechtlich festgestellt, dass Karl die zweite ohne die unwirksame erste nicht getroffen hätte."
  wouldNotHaveMadeOtherWithoutInvalidPart := .yes }
private def dependenceOpen : Separability.Facts := { separable with
  gift := gift "T2085-counterfactual-dependence-unresolved"
    "Die erste Verfügung ist unwirksam. Karls hypothetischer Wille zur zweiten Verfügung ist offen."
  wouldNotHaveMadeOtherWithoutInvalidPart := .unknown }
private def invalidityOpen : Separability.Facts := { dependent with
  gift := gift "T2085-mere-possible-invalidity-does-not-trigger-combined-invalidity"
    "Die zweite Verfügung wäre von der ersten abhängig. Ob die erste tatsächlich unwirksam ist, bleibt ungeklärt."
  invalidity := .unclear }
private def unrelatedWill : Separability.Facts := { dependent with
  gift := gift "T2085-other-disposition-from-different-testament-is-out-of-scope"
    "Die zweite Verfügung stammt aus einem anderen Testament. § 2085 verknüpft die hier bezeichneten Verfügungen nicht."
  other := { other with will := "Testament N" } }
private def priorRelationship : Separability.Facts := Id.run do
  let g := gift "T2085-2077-invalidity-feeds-separability-check"
    "Die Zuwendung an Lena scheitert an rechtswirksamer Auflösung der Ehe vor Karls Tod. Ein weiterer Verfügungsausschnitt hängt erwiesen davon ab."
  let relation : Relationship.Facts := {
    gift := g, relationId := "Ehe E", partner := "Lena", relationship := .spouse,
    designatedInApplicablePartnerRelationship := .yes,
    dissolution := some ⟨"Ehe E", "Karl", "Lena", .at 51, .yes⟩,
    retainedIntent := [⟨"Zuwendung K", "Testament R", "Ehe E", "Lena", .dissolvedMarriage, .no⟩] }
  pure ⟨g, .wholeDisposition, other, .byPartnerRelationship relation .dissolvedMarriage, .yes⟩
private def priorRelationshipWrongExtent : Separability.Facts := { priorRelationship with
  gift := gift "T2085-2077-whole-clause-befund-is-not-individual-construction-scope"
    "Das Paket erkennt die Unwirksamkeit der ganzen Ausgangsklausel. Die Teilunwirksamkeitsanalyse beschränkt sich in dieser Variante auf einen anders abgegrenzten Ausschnitt."
  sourceExtent := .specifiedPart "Bewerteter Teil P" }

private def reservation : Supplement.Reservation := ⟨"Testament R", "Zuwendung K", "Vorbehaltswortlaut P", .at 20, .yes⟩
private def noCompletion : Supplement.Facts := ⟨(gift "T2086-reservation-alone-without-completion-preserves-effect"
  "Karl behält sich eine spätere Ergänzung derselben Verfügung vor. Die vollständig geprüfte Errichtungsgeschichte enthält keine Ergänzung. Abhängigkeit ist ausdrücklich ausgeschlossen."),
  reservation, .noneBeforeLegalCutoff .yes, .no⟩
private def intendedSuspension : Supplement.Facts := { noCompletion with
  gift := gift "T2086-explicit-dependence-on-unmade-supplement-blocks-effect"
    "Die vorgeprüfte Auslegung ergibt, dass Karl die Verfügung erst bei Ergänzung wirksam werden lassen wollte. Die Ergänzung unterblieb erwiesenermaßen."
  forceWasDependentOnSupplement := .yes }
private def supplementHistoryOpen : Supplement.Facts := { noCompletion with
  gift := gift "T2086-open-filing-history-does-not-prove-no-supplement"
    "Der Vorbehalt ist festgestellt. Die Akte zum Verbleib der Ergänzung ist noch offen."
  supplement := .unclear }
private def supplemented : Supplement.Facts := { noCompletion with
  gift := gift "T2086-qualified-completion-removes-failure-to-supplement-route"
    "Karl fügte vor dem Erbfall tatsächlich die rechtlich wirksame Ergänzung der ausgewählten Klausel bei."
  supplement := .effected "Testament R" "Zuwendung K" "Ergänzung Z" (.at 53) .yes }
private def purportedCompletionOtherClause : Supplement.Facts := { noCompletion with
  gift := gift "T2086-unrelated-supplement-leaves-relevant-history-open"
    "Die gefundene Ergänzung betrifft eine andere Klausel. Aus ihr ergibt sich die Errichtungsgeschichte der geprüften Klausel noch nicht."
  supplement := .effected "Testament R" "Andere Klausel" "Ergänzung Z" (.at 53) .yes }
private def purposeOpen : Supplement.Facts := { noCompletion with
  gift := gift "T2086-intent-without-supplement-remains-open"
    "Der Vorbehalt wurde nicht ausgeübt. Ob die Wirksamkeit von der Ergänzung abhängen sollte, bleibt ungeklärt."
  forceWasDependentOnSupplement := .unknown }

def cases : List PackageCase :=
  [oneSucceeds, multipleSuccess, unclearOutcome, inventoryOpen, intentKnown, wrongReadingScope].map (fun f =>
    f.gift.will.review.toCase f.findings ["Die Kandidaten werden im selben Wirkungsumfang verglichen. Jeder Erfolgsaussicht liegt ein eigener rechtlicher Befund zugrunde."]) ++
  [separable, dependent, dependenceOpen, invalidityOpen, unrelatedWill, priorRelationship, priorRelationshipWrongExtent].map (fun f =>
    f.gift.will.review.toCase f.findings ["Die Prüfung betrifft die Beziehung zwischen genau den beiden ausgewählten Verfügungen desselben Testaments."]) ++
  [noCompletion, intendedSuspension, supplementHistoryOpen, supplemented, purportedCompletionOtherClause, purposeOpen].map (fun f =>
    f.gift.will.review.toCase f.findings ["Die Feststellung zur Wirksamkeit bezieht sich auf den unterbliebenen Ergänzungsvorbehalt. Weitere Wirksamkeitsfragen sind eigenständig."])

end Examples

private def supports (bs : List (Branch String)) (id : String) : Bool := bs.any fun b => b.id == id && b.guard.established
private def refutes (bs : List (Branch String)) (id : String) : Bool := bs.any fun b => b.id == id && b.guard.established false
private def unsettled (bs : List (Branch String)) (id : String) : Bool :=
  bs.any fun b => b.id == id && !b.guard.established && !b.guard.established false

open Examples in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2150000 in
theorem successPreferenceDoesNotDiscardOtherPlausibleReadings :
    oneSucceeds.uniqueChoice = some "A" ∧ supports oneSucceeds.findings "2084-prefer-A-over-B" = true ∧
    (oneSucceeds.prefers validReading suppliedImpostor).established false = true ∧
    supports multipleSuccess.findings "2084-several-readings-can-produce-an-effect" = true ∧
    supports multipleSuccess.findings "2084-prefer-A-over-B" = true ∧
    supports multipleSuccess.findings "2084-prefer-C-over-B" = true ∧ multipleSuccess.uniqueChoice = none ∧
    refutes multipleSuccess.findings "2084-prefer-A-over-C" = true ∧
    unsettled unclearOutcome.findings "2084-prefer-A-over-B" = true ∧
    supports inventoryOpen.findings "2084-prefer-A-over-B" = true ∧ inventoryOpen.uniqueChoice = none ∧
    refutes intentKnown.findings "2084-prefer-A-over-B" = true ∧
    refutes wrongReadingScope.findings "2084-prefer-A-over-B" = true := by decide

open Examples in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2200000 in
theorem severabilityNeedsActualInvalidityAndParticularDependence :
    supports separable.findings "2085-other-disposition-survives-separate-invalidity-in-reviewed-scope" = true ∧
    supports dependent.findings "2085-other-disposition-fails-because-of-proved-dependence" = true ∧
    unsettled dependenceOpen.findings "2085-other-disposition-fails-because-of-proved-dependence" = true ∧
    unsettled invalidityOpen.findings "2085-other-disposition-fails-because-of-proved-dependence" = true ∧
    refutes unrelatedWill.findings "2085-other-disposition-fails-because-of-proved-dependence" = true ∧
    supports priorRelationship.findings "2085-other-disposition-fails-because-of-proved-dependence" = true ∧
    refutes priorRelationshipWrongExtent.findings "2085-other-disposition-fails-because-of-proved-dependence" = true := by decide

open Examples in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1700000 in
theorem effectWithoutSupplementRequiresItsAbsenceAndEstablishedIntent :
    supports noCompletion.findings "2086-disposition-retains-effect-despite-unmade-supplement" = true ∧
    supports intendedSuspension.findings "2086-dependent-disposition-lacks-effect-without-supplement" = true ∧
    unsettled supplementHistoryOpen.findings "2086-disposition-retains-effect-despite-unmade-supplement" = true ∧
    refutes supplemented.findings "2086-disposition-retains-effect-despite-unmade-supplement" = true ∧
    unsettled purportedCompletionOtherClause.findings "2086-disposition-retains-effect-despite-unmade-supplement" = true ∧
    unsettled purposeOpen.findings "2086-disposition-retains-effect-despite-unmade-supplement" = true := by decide

def package : Package :=
  ⟨"testamentary-construction", "BGB §§ 2084–2086 – Auslegungszweifel, Teilunwirksamkeit und Ergänzungsvorbehalt", Examples.cases⟩

end GermanLegalLean.BGB.TestamentaryConstruction
