import GermanLegalLean.Statutes.BGB.OrdinaryTestamentForms
import GermanLegalLean.Statutes.BGB.PerformanceBreach

namespace GermanLegalLean.BGB.TestamentRevocation

open InheritanceAcceptance (Observed)
open PerformanceBreach (Occurrence)
open TestamentaryDesignations (Will)

abbrev powerSource := "bgb.2253.1.testator-can-revoke-entire-testament-or-individual-disposition"
abbrev byWillSource := "bgb.2254.1.revocation-by-testament"
abbrev physicalSource := "bgb.2255.1.revocation-by-destruction-or-customary-alteration-with-intent"
abbrev presumptionSource := "bgb.2255.2.presumed-revocation-intent-after-destruction-or-alteration"

private def fact (source label : String) (e : Evidence) : Guard := .fact label e [source]
private def gap (source label : String) : Guard := fact source label .unknown
private def emit (id subject outcome : String) (refs : List String) (g : Guard) (t : Tick) : Branch String :=
  ⟨id,refs,subject,outcome,g,if g.established then some t else none⟩

inductive TargetScope where
  | entireTestament
  | individualDisposition (clause : String) (belongsToThisTestament : Evidence)
  | unknown | disputed
  deriving Repr

def TargetScope.described : TargetScope → String
  | .entireTestament => "Gesamtes Testament"
  | .individualDisposition id _ => id
  | .unknown | .disputed => "Gegenstand des Widerrufs"

def TargetScope.identified (s : TargetScope) (source : String) : Guard :=
  match s with
  | .entireTestament => .top
  | .individualDisposition clause bound => .all [
      .check "Die einzelne letztwillige Verfügung ist bestimmt" !clause.isEmpty,
      fact source "Die konkrete Verfügung gehört zum bezeichneten älteren Testament" bound]
  | .unknown => gap source "Umfang des Widerrufs ist der bezeichneten Erklärung oder Einzelverfügung zugeordnet"
  | .disputed => fact source "Der Umfang der widerrufenen Verfügung ist streitig" .disputed

structure RevocationPower where
  earlier : Will
  scope : TargetScope
  actor : String
  action : String
  when : Tick
  legallyCapableOfRevokingAtThisTime : Evidence := .unknown
  deriving Repr

def RevocationPower.mayRevoke (p : RevocationPower) : Guard :=
  let w := p.earlier
  .all [w.guard [powerSource],p.scope.identified powerSource,
    .check "Widerrufsfrage, frühere Verfügung und dieselbe testierende Person sind bestimmt"
      (p.actor == w.testator && !p.action.isEmpty && p.action != w.id && p.when ≤ w.review.asOf),
    (match w.executed.time with
     | some made =>
       if made == p.when then gap powerSource "Errichtung und Widerruf an derselben Zeitmarke sind geordnet"
       else .check "Das widerrufene Testament ist vor dem konkreten Widerruf errichtet worden" (made < p.when)
     | none => gap powerSource "Frühere Errichtung und geprüfter Widerrufszeitpunkt sind zueinander festgestellt"),
    fact powerSource "Der Erblasser kann im betrachteten Zeitpunkt für diese Verfügung selbst wirksam widerrufen"
      p.legallyCapableOfRevokingAtThisTime]

inductive RevokingWill where
  | ordinary (facts : OrdinaryTestamentForms.Review)
  | separatelyVerified (will : Will) (legallyOperativeWillInThisRespect : Evidence)
  deriving Repr

def RevokingWill.instrument : RevokingWill → Will
  | .ordinary r => r.declaration.will
  | .separatelyVerified w _ => w

def RevokingWill.sufficient : RevokingWill → Guard
  | .ordinary r => r.capacityAndOrdinaryForm
  | .separatelyVerified w proved => .all [w.guard [byWillSource],
      fact byWillSource "Die spätere Erklärung ist hinsichtlich dieser Widerrufsklausel rechtlich wirksam als Testament errichtet" proved]

def RevokingWill.positiveCapacityBar : RevokingWill → Guard
  | .ordinary r =>
    let w := r.declaration.will
    .any [r.capacity.mentalExclusion w,r.capacity.ageBars w]
  | .separatelyVerified _ _ => .bottom

structure RevocationByWill where
  power : RevocationPower
  later : RevokingWill
  revokingClause : String
  clauseActuallyRevokesTheSpecifiedTarget : Evidence := .unknown
  otherSubstantiveRequirementsForThisClauseMet : Evidence := .unknown
  deriving Repr

def RevocationByWill.instrumentLink (r : RevocationByWill) : Guard :=
  let w := r.later.instrument
  let old := r.power.earlier
  .all [
    .check "Widerrufstestament, Widerrufsklausel, frühere Errichtung und handelnde Person sind genau zugeordnet"
      (w.testator == old.testator && w.review.caseId == old.review.caseId && w.id == r.power.action &&
        w.id != old.id && !r.revokingClause.isEmpty && w.review.asOf ≤ old.review.asOf),
    match w.executed.time with
    | some t => .check "Späteres Testament ist im bezeichneten Widerrufszeitpunkt errichtet worden" (t == r.power.when)
    | none => gap byWillSource "Der Widerrufszeitpunkt ist derselben späteren Errichtung zugeordnet"]

def RevocationByWill.capacityAndForm (r : RevocationByWill) : Guard :=
  if r.instrumentLink.established && r.power.mayRevoke.established && r.later.positiveCapacityBar.established then
    let form := match r.later with
      | .ordinary assessed => Guard.any [assessed.publicForm,assessed.privateForm]
      | .separatelyVerified _ _ => Guard.top
    .all [form,fact byWillSource
      "Positive Widerrufsfähigkeit und rechtlich festgestellter Ausschluss der Testierfähigkeit betreffen dieselbe Person und genau dieselbe spätere Errichtung"
      .disputed]
  else r.later.sufficient

def RevocationByWill.revokes (r : RevocationByWill) : Guard := .all [
    r.power.mayRevoke,r.instrumentLink,r.capacityAndForm,
    fact byWillSource "Die konkrete Erklärung widerruft inhaltlich gerade dieses Testament oder die bezeichnete Einzelverfügung"
      r.clauseActuallyRevokesTheSpecifiedTarget,
    fact byWillSource "Andere für diese Widerrufsklausel einschlägige rechtliche Voraussetzungen sind geprüft"
      r.otherSubstantiveRequirementsForThisClauseMet]

def RevocationByWill.findings (r : RevocationByWill) : List (Branch String) :=
  let p := r.power
  let subject := p.earlier.id ++ " · " ++ p.scope.described
  [emit "2253-testator-may-revoke-the-specific-testamentary-disposition" subject
      "Der Erblasser kann das bezeichnete Testament oder die einzeln bezeichnete Verfügung widerrufen."
      [powerSource] p.mayRevoke p.when,
   emit "2254-the-later-will-revokes-the-specific-earlier-disposition" subject
      "Die geprüfte Widerrufsklausel des von derselben Person errichteten späteren Testaments widerruft die bezeichnete frühere Verfügung."
      [byWillSource] r.revokes p.when]

inductive PhysicalConduct where
  | destroyed (actuallyDestroyed : Evidence)
  | altered (habituallyExpressesCancellationOfWrittenDeclaration : Evidence)
  | other | unknown | disputed
  deriving Repr

inductive AffectedScope where
  | entireOriginal (supported : Evidence)
  | identifiedDispositions (affected : List String) (completeAndSupported : Evidence)
  | unknown | disputed
  deriving Repr

def AffectedScope.includes (scope : AffectedScope) (target : TargetScope) : Guard :=
  match scope with
  | .entireOriginal proved =>
    fact physicalSource "Die physische Handlung betrifft die Testamentsurkunde in ihrer Gesamtheit" proved
  | .identifiedDispositions affected proved =>
    let shape := Guard.check "Der belegte Umfang der Veränderung enthält bestimmte verschiedene Einzelverfügungen"
      (!affected.isEmpty && affected.all (!·.isEmpty) && affected.eraseDups.length == affected.length)
    let confirmed := fact physicalSource "Erfasst ist der vollständig festgestellte gegenständliche Umfang der physischen Veränderung"
      (if proved == .no then .unknown else proved)
    .all [shape,confirmed,if !confirmed.established then .top else
      match target with
      | .entireTestament => .bottom
      | .individualDisposition clause _ =>
        .check "Die geprüfte Einzelverfügung gehört zu den tatsächlich veränderten Stellen" (affected.contains clause)
      | .unknown | .disputed => .top]
  | .unknown => gap physicalSource "Umfang des tatsächlichen Eingriffs in die Urschrift ist dem geprüften Widerruf zugeordnet"
  | .disputed => fact physicalSource "Welche Teile der Urschrift physisch betroffen sind, ist streitig" .disputed

structure DestructionOrAlteration where
  caseId : String
  testament : String
  original : String
  actor : String
  act : Occurrence
  isTheOperativeOriginalForThisScope : Evidence := .unknown
  doneByTheTestatorHimself : Evidence := .unknown
  conduct : PhysicalConduct := .unknown
  affectedScope : AffectedScope := .unknown
  deriving Repr

def DestructionOrAlteration.qualified (d : DestructionOrAlteration) (p : RevocationPower) : Guard :=
  let w := p.earlier
  .all [w.guard [physicalSource],p.scope.identified physicalSource,
    .check "Urkunde, Ausführungshandlung und bezeichnete Person betreffen das geprüfte Testament"
      (d.caseId == w.review.caseId && d.testament == w.id && !d.original.isEmpty && d.actor == p.actor &&
        p.actor == w.testator && d.act.name == p.action && d.act.atTime == p.when &&
        !d.act.name.isEmpty && d.act.name != w.id && d.act.atTime ≤ w.review.asOf),
    d.act.observed w.review.asOf "Die bezeichnete physische Handlung ist tatsächlich ausgeführt worden" [physicalSource],
    (match w.executed.time with
     | some t =>
       if t == d.act.atTime then gap physicalSource "Reihenfolge von Errichtung und Handlung an derselben Zeitmarke ist bestimmt"
       else .check "Die ausgeführte Handlung erfolgte nach Errichtung dieses Testaments" (t < d.act.atTime)
     | none => gap physicalSource "Errichtung und körperliche Handlung sind zeitlich zugeordnet"),
    fact physicalSource "Die Handlung betrifft die für den geprüften Widerruf maßgebliche Testamentsurkunde"
      d.isTheOperativeOriginalForThisScope,
    fact physicalSource "Der Erblasser hat die Veränderung oder Vernichtung selbst ausgeführt" d.doneByTheTestatorHimself,
    d.affectedScope.includes p.scope,
    (match d.conduct with
     | .destroyed proved => fact physicalSource "Die bezeichnete Testamentsurkunde ist vernichtet worden" proved
     | .altered cancellation => fact physicalSource "Durch diese Änderung wird üblicherweise die Aufhebung einer schriftlichen Willenserklärung ausgedrückt" cancellation
     | .other => .bottom
     | .unknown => gap physicalSource "Vernichtung oder rechtlich einschlägige Änderung der Testamentsurkunde ist geprüft"
     | .disputed => fact physicalSource "Vernichtung oder rechtlich einschlägige Änderung ist streitig" .disputed)]

inductive IntentRecord where
  | establishedIntent (intendedToCancelTheSpecifiedDisposition : Evidence)
  | noRebuttalAfterReview (presumptionCanBeUsedForThisEvidenceFile : Evidence)
  | unresolved | disputed
  deriving Repr

structure PhysicalRevocation where
  power : RevocationPower
  conduct : DestructionOrAlteration
  intention : IntentRecord := .unresolved
  deriving Repr

def PhysicalRevocation.presumptionTriggered (r : PhysicalRevocation) : Guard := r.conduct.qualified r.power

def PhysicalRevocation.revocationByEstablishedIntent (r : PhysicalRevocation) : Guard := .all [
  r.power.mayRevoke,r.conduct.qualified r.power,
  match r.intention with
  | .establishedIntent e => fact physicalSource "Der Erblasser handelte mit Absicht, die genau bezeichnete Verfügung aufzuheben" e
  | .noRebuttalAfterReview _ | .unresolved => gap physicalSource "Aufhebungsabsicht ist für die konkrete Handlung selbst festgestellt"
  | .disputed => fact physicalSource "Absicht zur Aufhebung durch diese körperliche Handlung ist streitig" .disputed]

def PhysicalRevocation.revocationByPresumedIntent (r : PhysicalRevocation) : Guard := .all [
  r.power.mayRevoke,r.presumptionTriggered,
  match r.intention with
  | .establishedIntent .no => fact presumptionSource "Der gesetzlichen Vermutung steht ein bestätigter Gegenbefund zur Absicht entgegen" .no
  | .establishedIntent .yes => .bottom
  | .establishedIntent .disputed | .disputed => fact presumptionSource "Gegenteilige Befunde zur Aufhebungsabsicht sind streitig" .disputed
  | .noRebuttalAfterReview complete =>
    fact presumptionSource "Der geprüfte Beweisstand enthält keinen durchgreifenden Gegenbefund gegen die gesetzliche Vermutung" complete
  | .establishedIntent .unknown | .unresolved =>
    gap presumptionSource "Ein möglicher Gegenbefund zur gesetzlichen Vermutung der Aufhebungsabsicht ist geprüft"]

def PhysicalRevocation.revokes (r : PhysicalRevocation) : Guard :=
  .any [r.revocationByEstablishedIntent,r.revocationByPresumedIntent]

def PhysicalRevocation.findings (r : PhysicalRevocation) : List (Branch String) :=
  let p := r.power
  let subject := p.earlier.id ++ " · " ++ p.scope.described
  [emit "2253-testator-may-revoke-the-specific-testamentary-disposition" subject
      "Der Erblasser kann das bezeichnete Testament oder die einzeln bezeichnete Verfügung widerrufen."
      [powerSource] p.mayRevoke p.when,
   emit "2255-destruction-or-customary-alteration-with-proved-intent-revokes" subject
      "Der Erblasser hat die konkret bezeichnete Verfügung durch seine ausgeführte Handlung in nachweislicher Aufhebungsabsicht widerrufen."
      [physicalSource] r.revocationByEstablishedIntent p.when,
   emit "2255-qualified-destruction-or-alteration-triggers-the-statutory-presumption" subject
      "Die tatsächlich nachgewiesene Handlung löst die gesetzliche Vermutung der Aufhebungsabsicht aus."
      [presumptionSource] r.presumptionTriggered p.when,
   emit "2255-unrebutted-presumption-supports-revocation-in-the-specific-evidence-file" subject
      "Bei dem geprüften Beweisstand trägt die gesetzliche Vermutung den Widerruf der bezeichneten Verfügung."
      [presumptionSource] r.revocationByPresumedIntent p.when]

namespace Examples

private def old : Will := ⟨⟨"Testamentsakte F96","Widerruf einer früheren letztwilligen Verfügung",950,.yes⟩,
  "Testament T7","Edith Matern",Observed.at 310⟩
private def newWill : Will := {old with id := "Widerrufstestament W6",executed := Observed.at 615}
private def capacity : TestamentaryCapacity.Assessment := ⟨newWill.id,newWill.testator,615,some 49,
  ⟨.noCoveredCauseAfterReview,.no,.no,.no,.no⟩⟩
private def statement : TestamentaryDesignations.Execution.Facts := ⟨newWill,.yes,.personal newWill.testator .yes⟩
private def signedRevokingWill : HandwrittenTestament.Review := ⟨statement,capacity,.yes,.givenAndFamilyName .yes,.yes,
  ⟨.omitted,.no,.unknown,.unknown⟩,⟨.complete "Neumühl",.unknown,.unknown,.unknown⟩⟩
private def ownRevocation : OrdinaryTestamentForms.Review := ⟨statement,capacity,none,some signedRevokingWill⟩
private def power : RevocationPower := ⟨old,.individualDisposition "Vermächtnis K9" .yes,old.testator,newWill.id,615,.yes⟩
private def later : RevocationByWill := ⟨power,.ordinary ownRevocation,"Widerrufsklausel N8",.yes,.yes⟩
private def physicalPower := {power with scope := .entireTestament,action := "Vernichtung H58",when := 620}
private def physical : DestructionOrAlteration := ⟨old.review.caseId,old.id,"Maßgebliche Urschrift 52",old.testator,
  ⟨physicalPower.action,620,.yes⟩,.yes,.yes,.destroyed .yes,.entireOriginal .yes⟩
private def destroyed : PhysicalRevocation := ⟨physicalPower,physical,.establishedIntent .yes⟩
private def altered : PhysicalRevocation :=
  let p := {physicalPower with scope := .individualDisposition "Einzelverfügung K13" .yes,action := "Streichung L62",when := 640}
  let changed := {
    physical with
    act := ⟨p.action,640,.yes⟩
    conduct := .altered .yes
    affectedScope := .identifiedDispositions ["Einzelverfügung K13"] .yes }
  ⟨p,changed,.noRebuttalAfterReview .yes⟩
private def openGuard (r : Guard) : Bool := !r.established && !r.established false
private def showsDispute (g : Guard) : Bool := g.gaps.any (·.evidence == .disputed)
private def unable : TestamentaryCapacity.Assessment := {capacity with
  cognition := ⟨.impairedConsciousness .yes,.no,.no,.yes,.yes⟩}
private def challenged : RevocationByWill :=
  let assessed := {ownRevocation with capacity := unable,holographic := some {signedRevokingWill with capacity := unable}}
  {later with later := .ordinary assessed}

set_option maxRecDepth 18500
set_option maxHeartbeats 46000000

theorem the_identified_disposition_can_be_revoked_only_by_its_testator_and_after_execution :
    power.mayRevoke.established && physicalPower.mayRevoke.established &&
    ({power with actor := "Andere Person"}.mayRevoke).established false &&
    ({power with when := 309}.mayRevoke).established false &&
    openGuard ({power with when := 310}.mayRevoke) &&
    ({power with scope := .individualDisposition "Andere Klausel" .no}.mayRevoke).established false := by decide

theorem later_testamentary_form_and_specific_revocation_content_are_both_required :
    later.revokes.established &&
    ({later with clauseActuallyRevokesTheSpecifiedTarget := .no}.revokes).established false &&
    ({later with later := .separatelyVerified newWill .no}.revokes).established false &&
    openGuard challenged.revokes && showsDispute challenged.revokes &&
    openGuard ({later with later := .ordinary {ownRevocation with holographic := some {signedRevokingWill with signature := .absent}}}.revokes) := by decide

theorem the_statutory_presumption_does_not_make_a_contrary_proven_intention_disappear :
    destroyed.presumptionTriggered.established && destroyed.revokes.established &&
    altered.presumptionTriggered.established && altered.revocationByPresumedIntent.established &&
    ({altered with intention := .establishedIntent .no}.revokes).established false &&
    openGuard ({altered with intention := .unresolved}.revokes) &&
    ({altered with conduct.doneByTheTestatorHimself := .no}.presumptionTriggered).established false &&
    ({altered with conduct.conduct := .altered .no}.revokes).established false := by decide

theorem the_physical_presumption_is_bound_to_the_original_and_the_parts_actually_affected :
    altered.revocationByPresumedIntent.established &&
    ({altered with power.scope := .entireTestament}.presumptionTriggered).established false &&
    ({altered with power.scope := .individualDisposition "Einzelverfügung K28" .yes}.revokes).established false &&
    openGuard ({altered with conduct.affectedScope := .unknown}.revokes) := by decide

private def row (id description : String) (results : List (Branch String)) : PackageCase :=
  ⟨"TVR-" ++ id,description,results,some old.review.asOf,[],
    ["Beurteilt ist die bezeichnete frühere Verfügung in der konkret geprüften Widerrufsweise und Beweislage."]⟩

def cases : List PackageCase := [
  row "LATER-WILL" "Die Erblasserin widerruft eine bezeichnete Einzelverfügung durch eine formgerecht errichtete spätere Erklärung."
    later.findings,
  row "OTHER-CLAUSE" "Die spätere wirksame Anordnung ist ausdrücklich nicht auf den Widerruf der geprüften Einzelverfügung gerichtet."
    {later with clauseActuallyRevokesTheSpecifiedTarget := .no}.findings,
  row "UNVERIFIED-REVOCATION-WILL" "Die spätere Erklärung enthält einen Widerruf, ist aber ausdrücklich nicht wirksam als Testament errichtet."
    {later with later := .separatelyVerified newWill .no}.findings,
  row "THIRD-PARTY" "Eine andere Person versucht den Widerruf der früheren Verfügung."
    {later with power.actor := "Fremde Erklärende"}.findings,
  row "CONTRARY-CAPACITY-AT-SAME-ACT" "Die Widerrufsfähigkeit der Erblasserin wird für den Errichtungsvorgang widersprüchlich beurteilt."
    challenged.findings,
  row "DESTROYED" "Die Erblasserin hat die maßgebliche Urschrift in belegter Aufhebungsabsicht vernichtet."
    destroyed.findings,
  row "ALTERED" "Die Erblasserin hat die ausdrücklich bezeichnete Einzelverfügung in üblicher Aufhebungsweise gestrichen. Die Vermutung ist nach vollständiger Prüfung unwiderlegt."
    altered.findings,
  row "ALTERNATE-PART-UNTOUCHED" "Die Urschrift weist eine nachgewiesene Streichung auf. Das gerade geprüfte andere Vermächtnis ist von der Streichung nicht erfasst."
    {altered with power.scope := .individualDisposition "Einzelverfügung K28" .yes}.findings,
  row "EXTENT-OPEN" "Eine Streichung ist am Original belegt. Welche Verfügung tatsächlich gestrichen wurde, bleibt offen."
    {altered with conduct.affectedScope := .unknown}.findings,
  row "CONTRARY-INTENTION" "Die für die Vermutung erhebliche Veränderung ist ausgeführt. Eine Aufhebungsabsicht ist ausdrücklich widerlegt."
    {altered with intention := .establishedIntent .no}.findings,
  row "UNKNOWN-INTENTION" "Die für die Vermutung erhebliche Veränderung ist ausgeführt. Der Beweisstand zu einem Widerspruch ist nicht vollständig."
    {altered with intention := .unresolved}.findings,
  row "NO-CANCELLATION-MARK" "Die Eintragung ist tatsächlich erfolgt. Die Veränderung drückt die Aufhebung in der gesetzlich bezeichneten Weise nicht aus."
    {altered with conduct.conduct := .altered .no}.findings]

end Examples

def package : Package :=
  ⟨"testament-revocation","Widerruf des Testaments nach §§ 2253–2255 BGB",Examples.cases⟩

end GermanLegalLean.BGB.TestamentRevocation
