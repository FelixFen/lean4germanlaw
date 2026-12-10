import GermanLegalLean.Statutes.BGB.TestamentCustodyAndReturn
import GermanLegalLean.Statutes.BGB.TestamentRevocation

namespace GermanLegalLean.BGB.TestamentRevocationSequence

open InheritanceAcceptance (Observed)
open PerformanceBreach (Occurrence)
open TestamentaryDesignations (Will)
open TestamentRevocation (TargetScope RevocationByWill PhysicalRevocation)
open TestamentCustodyAndReturn (Storage ActualReturn)

abbrev revokeRevocationSource := "bgb.2257.1.presumed-survival-of-disposition-after-revocation-of-testamentary-revocation"
abbrev laterContradictionSource := "bgb.2258.1.1.later-will-overrides-earlier-will-to-extent-of-contradiction"
abbrev renewedEffectSource := "bgb.2258.2.1.presumed-survival-of-earlier-disposition-after-contradicting-will-is-revoked"

private def fact (source label : String) (e : Evidence) : Guard := .fact label e [source]
private def gap (source label : String) : Guard := fact source label .unknown
private def emit (id subject outcome source : String) (g : Guard) (time : Option Tick) : Branch String :=
  ⟨id,[source],subject,outcome,g,if g.established then time else none⟩

private def sameInstrument (a b : Will) (source : String) : Guard := .all [
  a.guard [source],b.guard [source],
  .check "Fall, Identität des Testaments und testierende Person sind identisch"
    (a.review.caseId == b.review.caseId && a.id == b.id && a.testator == b.testator),
  match a.executed.time,b.executed.time with
  | some first,some second =>
    if first != second then fact source "Für die festgestellte Errichtung desselben Testaments liegen unterschiedliche Zeiten vor" .disputed
    else .top
  | _,_ => gap source "Der Errichtungszeitpunkt des verknüpften Testaments ist in beiden Akten erfasst"]

private def laterThanExecution (w : Will) (time : Tick) (source : String) : Guard :=
  match w.executed.time with
  | some first =>
    if first == time then gap source "Zwei rechtlich verschiedene Vorgänge an derselben Zeitmarke sind geordnet"
    else .check "Zeitfolge der Errichtung und Aufhebung ist strikt geordnet" (first < time && time ≤ w.review.asOf)
  | none => gap source "Zeitfolge der Errichtung und Aufhebung ist festgestellt"

inductive IntentionFinding where
  | legalDoubtAfterReview (caseHasBeenFullyInterpreted : Evidence)
  | contraryIntention (established : Evidence)
  | clearIntentionPreserves (established : Evidence)
  | unknown | disputed
  deriving Repr

def IntentionFinding.defaultApplies (finding : IntentionFinding) (source : String) : Guard :=
  match finding with
  | .legalDoubtAfterReview inspected =>
    fact source "Die Auslegung der bezeichneten Erklärungen führt nach vollständiger Prüfung zu der gesetzlichen Zweifelslage"
      (if inspected == .no then .unknown else inspected)
  | .contraryIntention proved => .deny (fact source
      "Der Erblasser hat die Wirkung auch nach dem erneuten Widerruf erkennbar nicht gewollt"
      (if proved == .no then .unknown else proved))
  | .clearIntentionPreserves proved => .deny (fact source
      "Die nun streitige Folge ist nach festgestelltem konkretem Willen ausdrücklich bestimmt"
      (if proved == .no then .unknown else proved))
  | .unknown => gap source "Ergebnis der Auslegung zur vom Erblasser gewollten Fortgeltung"
  | .disputed => fact source "Ergebnis der Auslegung zur Fortgeltung ist streitig" .disputed

structure SeparateRevocation where
  instrument : Will
  scope : TargetScope
  actor : String
  act : Occurrence
  actsAsRevocationOfThisObject : Evidence := .unknown
  deriving Repr

def SeparateRevocation.effective (r : SeparateRevocation) (source : String) : Guard := .all [
  r.instrument.guard [source],r.scope.identified source,
  .check "Der tatsächliche Widerrufsvorgang ist dem Testator und Testament zugeordnet"
    (r.actor == r.instrument.testator && !r.act.name.isEmpty && r.act.name != r.instrument.id),
  r.act.observed r.instrument.review.asOf "Der zugeordnete Widerruf ist im bezeichneten Vorgang erfolgt" [source],
  laterThanExecution r.instrument r.act.atTime source,
  fact source "Die bezeichnete Handlung widerruft rechtlich wirksam genau dieses Testament oder diese bezeichnete Klausel"
    r.actsAsRevocationOfThisObject]

inductive SubsequentRevocation where
  | testamentary (r : RevocationByWill)
  | physical (r : PhysicalRevocation)
  | returned (stored : Storage) (released : ActualReturn)
  | externallyAssessed (r : SeparateRevocation)
  deriving Repr

def SubsequentRevocation.instrument : SubsequentRevocation → Will
  | .testamentary r => r.power.earlier
  | .physical r => r.power.earlier
  | .returned stored _ => stored.will
  | .externallyAssessed r => r.instrument

def SubsequentRevocation.scope : SubsequentRevocation → TargetScope
  | .testamentary r => r.power.scope
  | .physical r => r.power.scope
  | .returned .. => .entireTestament
  | .externallyAssessed r => r.scope

def SubsequentRevocation.time : SubsequentRevocation → Tick
  | .testamentary r => r.power.when
  | .physical r => r.power.when
  | .returned _ released => released.handedBack.atTime
  | .externallyAssessed r => r.act.atTime

def SubsequentRevocation.effective (a : SubsequentRevocation) (source : String) : Guard :=
  match a with
  | .testamentary r => r.revokes
  | .physical r => r.revokes
  | .returned stored released => released.deemedRevocation stored
  | .externallyAssessed r => r.effective source

def SubsequentRevocation.revokesClause (a : SubsequentRevocation) (w : Will) (clause source : String) : Guard := .all [
  sameInstrument a.instrument w source,
  a.effective source,
  laterThanExecution w a.time source,
  .check "Die für die Wirkung untersuchte Klausel ist bezeichnet" !clause.isEmpty,
  a.scope.identified source,
  match a.scope with
  | .entireTestament => .top
  | .individualDisposition part _ => .check "Der Widerruf erfasst genau die hier untersuchte Klausel" (part == clause)
  | .unknown | .disputed => .top]

structure RevokedRevocation where
  first : RevocationByWill
  undo : SubsequentRevocation
  interpretation : IntentionFinding := .unknown
  deriving Repr

def RevokedRevocation.defaultEffect (r : RevokedRevocation) : Guard := .all [
  r.first.revokes,
  r.undo.revokesClause r.first.later.instrument r.first.revokingClause revokeRevocationSource,
  r.interpretation.defaultApplies revokeRevocationSource]

def RevokedRevocation.finding (r : RevokedRevocation) : Branch String :=
  emit "2257-revocation-of-the-identified-prior-testamentary-revocation-leaves-the-original-disposition-effective"
    (r.first.power.earlier.id ++ " · " ++ r.first.power.scope.described)
    "In der konkret festgestellten Zweifelslage wirkt die ursprüngliche Verfügung so, als wäre gerade der erste testamentarische Widerruf unterblieben."
    revokeRevocationSource r.defaultEffect (some r.undo.time)

structure ExclusiveAppointment where
  successor : String
  position : String
  isExclusiveForTheReviewedExtent : Evidence := .unknown
  deriving Repr

inductive DispositionContent where
  | exclusiveAppointment (appointment : ExclusiveAppointment)
  | other | unknown | disputed
  deriving Repr

structure ScopedDisposition where
  testament : Will
  clause : String
  estate : String
  affectedExtent : String
  operativeApartFromThisRelationship : Evidence := .unknown
  content : DispositionContent
  deriving Repr

def ScopedDisposition.foundation (a : ScopedDisposition) (source : String) : Guard := .all [
  a.testament.guard [source],
  .check "Die vorgegebene Verfügung ist nach Klausel, Nachlass und konkret geprüftem Wirkungsumfang bezeichnet"
    (!a.clause.isEmpty && !a.estate.isEmpty && !a.affectedExtent.isEmpty),
  fact source "Form, Testierfähigkeit und andere notwendige Wirksamkeitsvoraussetzungen dieser Verfügung sind abgesehen von der geprüften Regelbeziehung erfüllt"
    a.operativeApartFromThisRelationship]

inductive ContradictionFinding where
  | fromExclusiveAppointments
  | assessedConflict (extendsToThesePreciselyScopedEffects : Evidence)
  | unknown | disputed
  deriving Repr

structure LaterDisposition where
  earlier : ScopedDisposition
  later : ScopedDisposition
  contradiction : ContradictionFinding := .unknown
  deriving Repr

def LaterDisposition.chronology (a : LaterDisposition) : Guard :=
  let before := a.earlier.testament
  let after := a.later.testament
  let source := laterContradictionSource
  .all [a.earlier.foundation source,a.later.foundation source,
    .check "Es sind zwei unterschiedliche Testamente derselben Person in derselben Fallakte"
      (before.review.caseId == after.review.caseId && before.testator == after.testator && before.id != after.id),
    match after.executed.time with
    | some when => laterThanExecution before when source
    | none => gap source "Die Errichtungszeit des als später bezeichneten Testaments ist festgestellt"]

def LaterDisposition.conflict (a : LaterDisposition) : Guard :=
  let source := laterContradictionSource
  .all [
    .check "Die zu vergleichenden Wirkungen treffen dieselbe Erbschaft" (a.earlier.estate == a.later.estate),
    match a.contradiction with
    | .fromExclusiveAppointments =>
      match a.earlier.content,a.later.content with
      | .exclusiveAppointment first,.exclusiveAppointment second =>
        if first.position == second.position && a.earlier.affectedExtent == a.later.affectedExtent then .all [
          .check "Die konkrete alleinige Erbposition und beide Kandidaten sind identifiziert"
            (!first.position.isEmpty && !first.successor.isEmpty && !second.successor.isEmpty),
          fact source "Das frühere Testament besetzt die bestimmte Position im geprüften Umfang ausschließlich"
            first.isExclusiveForTheReviewedExtent,
          fact source "Das spätere Testament besetzt dieselbe Position im selben Umfang ausschließlich"
            second.isExclusiveForTheReviewedExtent,
          .check "Die beiden jeweils ausschließlich eingesetzten Personen sind verschieden" (first.successor != second.successor)]
        else gap source "Die zusätzliche Prüfung des rechtlichen Überschneidungsbereichs verschieden ausgewiesener Positionen oder Umfänge ist offen"
      | .disputed,_ | _,.disputed => fact source "Inhalt einer der beiden verglichenen Erbeinsetzungen ist streitig" .disputed
      | _,_ => gap source "Die Wirkungen dieser Verfügungsarten bedürfen einer gesonderten Konfliktprüfung"
    | .assessedConflict compared => fact source "Ein rechtlicher Widerspruch gerade für die beiden bezeichneten Wirkungen und ihren Umfang ist gesondert geprüft" compared
    | .unknown => gap source "Der konkrete Widerspruch der beiden Verfügungen im geprüften Umfang"
    | .disputed => fact source "Der rechtliche Widerspruch der beiden Verfügungen im geprüften Umfang ist streitig" .disputed]

def LaterDisposition.overrides (a : LaterDisposition) : Guard := .all [a.chronology,a.conflict]

def LaterDisposition.finding (a : LaterDisposition) : Branch String :=
  emit "2258-later-exclusive-or-assessed-contrary-disposition-overrides-the-earlier-one"
    (a.earlier.testament.id ++ " · " ++ a.earlier.clause ++ " · " ++ a.earlier.affectedExtent)
    "Das spätere Testament hebt die frühere Verfügung im genau bezeichneten Widerspruchsbereich auf."
    laterContradictionSource a.overrides a.later.testament.executed.time

structure RevokedLaterWill where
  conflict : LaterDisposition
  undo : SubsequentRevocation
  interpretation : IntentionFinding := .unknown
  deriving Repr

def RevokedLaterWill.defaultEffect (r : RevokedLaterWill) : Guard := .all [
  r.conflict.overrides,
  r.undo.revokesClause r.conflict.later.testament r.conflict.later.clause renewedEffectSource,
  r.interpretation.defaultApplies renewedEffectSource]

def RevokedLaterWill.finding (r : RevokedLaterWill) : Branch String :=
  emit "2258-revocation-of-the-conflicting-later-disposition-leaves-the-earlier-one-effective"
    (r.conflict.earlier.testament.id ++ " · " ++ r.conflict.earlier.clause ++ " · " ++ r.conflict.earlier.affectedExtent)
    "Das frühere Testament wirkt insoweit im geprüften Zweifelsfall wie ohne die Aufhebung durch das später widerrufene Testament."
    renewedEffectSource r.defaultEffect (some r.undo.time)

namespace Examples

private def first : Will := ⟨⟨"Erbakte Ä61","Späteres und widerrufenes Testament",980,.yes⟩,
  "Testament F10","Nele Ort",Observed.at 415⟩
private def second : Will := {first with id := "Testament S19",executed := Observed.at 560}
private def secondForm : OrdinaryTestamentForms.Review :=
  let capacity : TestamentaryCapacity.Assessment := ⟨second.id,second.testator,560,some 51,
    ⟨.noCoveredCauseAfterReview,.no,.no,.no,.no⟩⟩
  let declared : TestamentaryDesignations.Execution.Facts := ⟨second,.yes,.personal second.testator .yes⟩
  let autograph : HandwrittenTestament.Review := ⟨declared,capacity,.yes,.givenAndFamilyName .yes,.yes,
    ⟨.omitted,.no,.unknown,.unknown⟩,⟨.complete "Lindau",.unknown,.unknown,.unknown⟩⟩
  ⟨declared,capacity,none,some autograph⟩
private def initialRevocation : RevocationByWill :=
  ⟨⟨first,.individualDisposition "Alleinerbeinsetzung W2" .yes,first.testator,second.id,560,.yes⟩,
    .ordinary secondForm,"Widerrufsklausel C7",.yes,.yes⟩
private def undoAct (scope : TargetScope) : SeparateRevocation :=
  ⟨second,scope,second.testator,⟨"Widerrufsvorgang U40",752,.yes⟩,.yes⟩
private def undone : RevokedRevocation :=
  ⟨initialRevocation,.externallyAssessed (undoAct (.individualDisposition initialRevocation.revokingClause .yes)),.legalDoubtAfterReview .yes⟩
private def destroysSecond : PhysicalRevocation :=
  let act : Occurrence := ⟨"Vernichtung der späteren Urschrift",752,.yes⟩
  ⟨⟨second,.entireTestament,second.testator,act.name,act.atTime,.yes⟩,
    ⟨second.review.caseId,second.id,"Original späteres Testament",second.testator,act,.yes,.yes,
      .destroyed .yes,.entireOriginal .yes⟩,.establishedIntent .yes⟩
private def undoneByDestruction : RevokedRevocation := {undone with undo := .physical destroysSecond}
private def grant (w : Will) (clause holder : String) : ScopedDisposition :=
  ⟨w,clause,"Nachlass Ort","Gesamter Nachlass",.yes,.exclusiveAppointment ⟨holder,"Alleinerbin",.yes⟩⟩
private def earlierGrant := grant first "Alleinerbeinsetzung W2" "Maris Noll"
private def laterGrant := grant second "Alleinerbeinsetzung R3" "Enno Salz"
private def opposed : LaterDisposition := ⟨earlierGrant,laterGrant,.fromExclusiveAppointments⟩
private def sameBeneficiary : LaterDisposition := {opposed with later := grant second laterGrant.clause "Maris Noll"}
private def openScope : LaterDisposition := {opposed with later.affectedExtent := "Unaufgeteiltes Grundstück R"}
private def reversed : LaterDisposition := {opposed with later.testament.executed := Observed.at 330}
private def released : RevokedLaterWill :=
  ⟨opposed,.externallyAssessed (undoAct .entireTestament),.legalDoubtAfterReview .yes⟩
private def openGuard (g : Guard) : Bool := !g.established && !g.established false

set_option maxRecDepth 21000
set_option maxHeartbeats 40000000

theorem the_second_revocation_must_reach_the_first_testamentary_revocation_clause :
    undone.defaultEffect.established &&
    undoneByDestruction.defaultEffect.established &&
    ({undoneByDestruction with undo := .physical {destroysSecond with intention := .establishedIntent .no}}.defaultEffect).established false &&
    ({undone with undo := .externallyAssessed (undoAct (.individualDisposition "Andere Klausel" .yes))}.defaultEffect).established false &&
    ({undone with first.clauseActuallyRevokesTheSpecifiedTarget := .no}.defaultEffect).established false &&
    openGuard ({undone with interpretation := .unknown}.defaultEffect) &&
    ({undone with interpretation := .contraryIntention .yes}.defaultEffect).established false := by decide

theorem chronology_does_not_override_a_disposition_without_an_actual_conflict :
    opposed.overrides.established &&
    sameBeneficiary.overrides.established false &&
    reversed.overrides.established false &&
    openGuard openScope.overrides &&
    ({opposed with contradiction := .assessedConflict .no}.overrides).established false := by decide

theorem the_later_will_must_be_effectively_revoked_and_the_presumption_is_bounded_by_conflict :
    released.defaultEffect.established &&
    ({released with conflict := sameBeneficiary}.defaultEffect).established false &&
    ({released with undo := .externallyAssessed (undoAct (.individualDisposition "Unbeteiligtes Vermächtnis" .yes))}.defaultEffect).established false &&
    ({released with undo := .externallyAssessed {undoAct .entireTestament with actsAsRevocationOfThisObject := .no}}.defaultEffect).established false &&
    openGuard ({released with interpretation := .disputed}.defaultEffect) := by decide

private def row (id description : String) (branches : List (Branch String)) : PackageCase :=
  ⟨"TRS-" ++ id,description,branches,some first.review.asOf,[],
    ["Geprüft ist die Wirkung der bezeichneten Regelbeziehung auf die konkret ausgewiesene Verfügung. Weitere Testamente und Widerrufsgründe sind eigenständig zu prüfen."]⟩

def cases : List PackageCase := [
  row "REVOCATION-OF-REVOCATION" "Ein späterer wirksamer Widerruf beseitigt genau die Klausel des ersten testamentarischen Widerrufs. Die Auslegung hat zur gesetzlichen Zweifelslage geführt."
    [undone.finding],
  row "SUCCESSIVE-FORM-AND-DESTRUCTION" "Das erste Widerrufstestament wurde eigenhändig errichtet. Die Erblasserin vernichtet später dessen eigene Urschrift in Aufhebungsabsicht. Die geprüfte Zweifelslage bezieht sich auf die ursprüngliche Verfügung."
    [undoneByDestruction.finding],
  row "WRONG-CLAUSE" "Der zweite Widerruf gilt nur einer anderen Klausel des späteren Testaments."
    [({undone with undo := .externallyAssessed (undoAct (.individualDisposition "Andere Klausel" .yes))}).finding],
  row "CONTRARY-INTENTION" "Die geprüfte Auslegung belegt, dass die frühere Verfügung auch nach Widerruf der Widerrufsklausel nicht gelten soll."
    [{undone with interpretation := .contraryIntention .yes}.finding],
  row "INTERPRETATION-OPEN" "Die Auslegung ist noch nicht abgeschlossen und ergibt daher noch keine für die Zweifelsregel nötige Feststellung."
    [{undone with interpretation := .unknown}.finding],
  row "EXCLUSIVE-APPOINTMENTS" "Zwei aufeinanderfolgende Verfügungen setzen verschiedene Personen ausschließlich für genau dieselbe Erbenposition ein."
    [opposed.finding],
  row "SAME-BENEFICIARY" "In beiden Erklärungen wird dieselbe Person ausschließlich für dieselbe Erbposition eingesetzt."
    [sameBeneficiary.finding],
  row "SCOPE-OPEN" "Die bezeichnete Reichweite beider Erbeinsetzungen ist verschieden. Ob sich die Wirkungen insoweit überschneiden, bleibt offen."
    [openScope.finding],
  row "REVERSED-CHRONOLOGY" "Die Erklärung mit dem abweichenden Inhalt liegt zeitlich früher."
    [reversed.finding],
  row "REVOCATION-OF-LATER-WILL" "Beseitigt ist das ganze spätere Testament, dessen Erbeinsetzung der frühen Anordnung widersprach."
    [opposed.finding,released.finding],
  row "LATER-WILL-STILL-OPERATIVE" "Eine andere, für die frühere Erbeinsetzung nicht erhebliche Klausel wurde widerrufen."
    [{released with undo := .externallyAssessed (undoAct (.individualDisposition "Unbeteiligtes Vermächtnis" .yes))}.finding],
  row "DEFAULT-DOUBTFUL" "Der spätere Widerspruch ist aufgehoben, aber die Deutung zur Fortgeltung ist streitig."
    [{released with interpretation := .disputed}.finding]]

end Examples

def package : Package := ⟨"testament-revocation-sequence",
  "Widerruf des Widerrufs und Gegenwirkung späterer Testamente nach §§ 2257–2258 BGB",Examples.cases⟩

end GermanLegalLean.BGB.TestamentRevocationSequence
