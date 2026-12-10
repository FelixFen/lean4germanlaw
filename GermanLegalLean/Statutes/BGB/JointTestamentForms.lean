import GermanLegalLean.Statutes.BGB.EmergencyWitnessTestament
import GermanLegalLean.Statutes.BGB.HandwrittenTestament

namespace GermanLegalLean.BGB.JointTestamentForms

open TestamentaryDesignations (Will)
open TestamentaryDesignations.Execution (Facts)
open EmergencyWitnessTestament (EmergencyOrigin)

abbrev spousesSource := "bgb.2265.1.joint-testament-only-for-spouses-under-the-bgb"
abbrev emergencySource := "bgb.2266.1.fear-or-emergency-may-concern-one-spouse-in-statutory-emergency-forms"
abbrev handwrittenSource := "bgb.2267.1.handwritten-execution-by-one-and-personal-countersignature-by-other"
abbrev noteSource := "bgb.2267.2.countersigning-spouse-should-state-time-and-place-of-signature"

private def fact (source label : String) (e : Evidence) : Guard := .fact label e [source]
private def gap (source label : String) : Guard := fact source label .unknown
private def emit (id subject outcome : String) (sources : List String) (g : Guard) (t : Option Tick := none) : Branch String :=
  ⟨id,sources,subject,outcome,g,if g.established then t else none⟩

inductive CoupleAtExecution where
  | spouses (marriedToEachOtherAtBothDeclarations : Evidence)
  | registeredPartners (qualifyUnderSection10FourLPartGAtBothDeclarations : Evidence)
  | other | unknown | disputed
  deriving Repr

structure JointInstrument where
  first : Facts
  second : Facts
  relation : String
  couple : CoupleAtExecution
  declarationsConstituteThisSingleJointInstrument : Evidence := .unknown
  deriving Repr

def JointInstrument.subject (j : JointInstrument) : String := j.first.will.id
def JointInstrument.asOf (j : JointInstrument) : Tick := j.first.will.review.asOf

def JointInstrument.participants (j : JointInstrument) : Guard :=
  let a := j.first.will
  let b := j.second.will
  .all [a.review.guard,b.review.guard,
    .check "Zwei verschiedene testierende Personen sind mit einem bezeichneten gemeinsamen Testament und der zugeordneten Beziehung erfasst"
      (!a.id.isEmpty && a.id == b.id && a.review.caseId == b.review.caseId && a.review.asOf == b.review.asOf &&
        !a.testator.isEmpty && !b.testator.isEmpty && a.testator != b.testator && !j.relation.isEmpty)]

def JointInstrument.identifies (j : JointInstrument) (source : String) : Guard :=
  .all [j.participants,j.first.personal,j.second.personal,
    fact source "Die beiden Erklärungen sind als gemeinsam errichtete Verfügung genau dieser Personen zugeordnet"
      j.declarationsConstituteThisSingleJointInstrument]

def JointInstrument.married (j : JointInstrument) : Guard :=
  match j.couple with
  | .spouses atBoth => fact spousesSource "Gerade beide Testierenden waren bei der Errichtung rechtlich miteinander verheiratet" atBoth
  | .registeredPartners _ | .other => .bottom
  | .unknown => gap spousesSource "Ehe der beiden Testierenden beim zeitlich zugeordneten Errichtungsvorgang"
  | .disputed => fact spousesSource "Wirksamkeit oder Zuordnung der Ehe ist streitig" .disputed

def JointInstrument.partnership (j : JointInstrument) : Guard :=
  match j.couple with
  | .registeredPartners atBoth =>
    fact spousesSource "Für beide Testierenden ist die eingetragene Lebenspartnerschaft und Anwendbarkeit des § 10 Abs. 4 LPartG bei der Errichtung positiv festgestellt"
      atBoth
  | .spouses _ | .other => .bottom
  | .unknown => gap spousesSource "Registrierte Lebenspartnerschaft und Anwendbarkeit von § 10 Absatz 4 LPartG"
  | .disputed => fact spousesSource "Rechtlich einschlägige Lebenspartnerschaft ist streitig" .disputed

def JointInstrument.qualified (j : JointInstrument) (source : String) : Guard :=
  .all [j.identifies source,.any [j.married,j.partnership]]

def JointInstrument.findings (j : JointInstrument) : List (Branch String) := [
  emit "2265-two-spouses-can-execute-the-designated-joint-will" j.subject
    "Die bezeichneten Erklärenden dürfen als miteinander verheiratetes Paar ein gemeinschaftliches Testament nach § 2265 BGB errichten."
    [spousesSource] (.all [j.participants,j.married]),
  emit "lpartg-registered-partners-can-execute-the-designated-joint-will" j.subject
    "Die bezeichneten Lebenspartner sind über den gesetzlich geprüften Anschluss des § 10 Absatz 4 LPartG zur gemeinschaftlichen Errichtung berechtigt."
    [] (.all [j.participants,j.partnership])]

def JointInstrument.sameSubmission (j : JointInstrument) (review : Will) (whose : Facts) (source : String) : Guard :=
  let declared := whose.will
  .all [review.guard [source],
    .check "Geprüfter Errichtungsweg und zugehörige eigene Erklärung stimmen nach Person und Akte überein"
      (review.id == j.subject && review.testator == declared.testator && review.review.caseId == declared.review.caseId &&
        review.review.asOf == j.asOf),
    match review.executed.time,declared.executed.time with
    | some first,some second =>
      if first == second then .top else
        fact source "Zum selben Errichtungsbeitrag derselben Person sind zwei verschiedene Zeitmarken positiv angegeben" .disputed
    | _,_ => gap source "Der persönliche Beitrag ist zeitlich der gemeinschaftlichen Errichtung zugeordnet"]

inductive Originator where
  | first | second
  deriving Repr

def JointInstrument.part (j : JointInstrument) : Originator → Facts
  | .first => j.first
  | .second => j.second

def Originator.other : Originator → Originator
  | .first => .second
  | .second => .first

structure EmergencyCompanion where
  declaration : Facts
  capacity : TestamentaryCapacity.Assessment
  minutes : String
  personallyUsedAndSatisfiedThisNotarialSubstituteForm : Evidence := .unknown
  notIndependentlyInTheSameQualifyingEmergency : Evidence := .unknown
  deriving Repr

structure JointEmergency where
  joint : JointInstrument
  mainDeclarant : Originator
  mainEmergency : EmergencyOrigin
  additional : EmergencyCompanion
  deriving Repr

private def checkedEmergency (o : EmergencyOrigin) : Guard × String :=
  match o with
  | .mayor m | .isolatedMayor _ m => (o.validAtExecution,m.record.record)
  | .isolatedWitness _ u | .dangerWitness _ u => (o.validAtExecution,u.record.record)
  | .maritime .. => (.bottom,"")

def JointEmergency.sufficient (f : JointEmergency) : Guard :=
  let j := f.joint
  let other := j.part f.mainDeclarant.other
  let v := f.additional
  let (primary,minutes) := checkedEmergency f.mainEmergency
  .all [j.qualified emergencySource,primary,
    j.sameSubmission f.mainEmergency.will (j.part f.mainDeclarant) emergencySource,
    j.sameSubmission v.declaration.will other emergencySource,
    v.declaration.personal,v.capacity.mayMakeWill v.declaration.will,
    .check "Die Erklärungen wurden in derselben einschlägigen Notverhandlung aufgenommen"
      (!minutes.isEmpty && v.minutes == minutes),
    fact emergencySource "Auch der andere Ehegatte hat zu seinem festgestellten Zeitpunkt in derselben fortdauernden Verhandlung persönlich erklärt und die eigenen einschlägigen Formanforderungen erfüllt"
      v.personallyUsedAndSatisfiedThisNotarialSubstituteForm]

def JointEmergency.onePersonSuffices (f : JointEmergency) : Guard := .all [f.sufficient,
  fact emergencySource "Die Notsituation des anderen Ehegatten erfüllt den untersuchten Ausnahmegrund gerade nicht"
    f.additional.notIndependentlyInTheSameQualifyingEmergency]

def JointEmergency.eventTime (f : JointEmergency) : Option Tick := do
  let main ← f.mainEmergency.will.executed.time
  let other ← f.additional.declaration.will.executed.time
  return max main other

def JointEmergency.findings (f : JointEmergency) : List (Branch String) :=
  let whose := (f.joint.part f.mainDeclarant).will.testator
  f.joint.findings ++ [
    emit "2266-joint-emergency-will-executed-in-the-identified-statutory-form" f.joint.subject
      "Das gemeinschaftliche Testament erfüllt die geprüfte Form nach § 2249 oder § 2250."
      [emergencySource] f.sufficient f.eventTime,
    emit "2266-statutory-emergency-condition-only-for-one-declarant-is-sufficient" f.joint.subject
      s!"Die Notsituation im Sinne des geprüften Formwegs ist nur bei {whose} belegt. Beide Beteiligten haben in der einschlägigen Form erklärt."
      [emergencySource] f.onePersonSuffices f.eventTime]

structure Countersignature where
  declaration : Facts
  capacity : TestamentaryCapacity.Assessment
  sameStatementAdopted : Evidence := .unknown
  signedByOwnHand : Evidence := .unknown
  signature : HandwrittenTestament.Signature := .unknown
  otherRequirementsApplicableToThisCountersignature : Evidence := .unknown
  date : HandwrittenTestament.Detail Deadlines.Date
  place : HandwrittenTestament.Detail String
  deriving Repr

structure JointHandwritten where
  joint : JointInstrument
  writer : Originator
  origin : HandwrittenTestament.Review
  counter : Countersignature
  deriving Repr

def JointHandwritten.writing (c : JointHandwritten) : Guard := .all [
  c.joint.sameSubmission c.origin.will (c.joint.part c.writer) handwrittenSource,
  c.origin.formSatisfied,c.origin.capacity.mayMakeWill c.origin.will]

def JointHandwritten.personalSignatureObserved (c : JointHandwritten) : Guard :=
  let s := c.counter
  .all [c.joint.sameSubmission s.declaration.will (c.joint.part c.writer.other) noteSource,
    fact noteSource "Die bezeichnete tatsächliche Mitunterzeichnung stammt eigenhändig von der erfassten Person" s.signedByOwnHand]

def JointHandwritten.countersigning (c : JointHandwritten) : Guard :=
  let s := c.counter
  .all [c.personalSignatureObserved,
    s.declaration.personal,s.capacity.mayMakeWill s.declaration.will,
    fact handwrittenSource "Der mitunterzeichnende Ehegatte übernimmt gerade die gemeinsame Erklärung der anderen testierenden Person"
      s.sameStatementAdopted,
    s.signature.suffices,
    fact handwrittenSource "Die sonstigen für diese mitunterzeichnende Person einschlägigen Voraussetzungen sind geprüft"
      s.otherRequirementsApplicableToThisCountersignature,
    match s.declaration.will.executed.time,c.origin.will.executed.time with
    | some signed,some written => .check "Mitunterzeichnung erfolgte frühestens bei der Errichtung des unterschriebenen Testaments durch den anderen"
        (written ≤ signed)
    | _,_ => gap handwrittenSource "Chronologie von Niederschrift und Mitunterzeichnung ist festgestellt"]

def JointHandwritten.sufficient (c : JointHandwritten) : Guard :=
  .all [c.joint.qualified handwrittenSource,c.writing,c.countersigning]

def JointHandwritten.findings (c : JointHandwritten) : List (Branch String) :=
  let s := c.counter
  let t := s.declaration.will.executed.time
  c.joint.findings ++ [
    emit "2267-joint-holographic-will-executed-with-written-testament-and-personal-countersignature" c.joint.subject
      "Ein Ehegatte hat die Erklärung in der Form des § 2247 errichtet. Die andere Person hat dieselbe Erklärung eigenhändig mitunterzeichnet."
      [handwrittenSource] c.sufficient t,
    emit "2267-countersignature-date-and-place-are-recorded" (c.joint.subject ++ " · " ++ s.declaration.will.testator)
      "Der mitunterzeichnende Ehegatte hat den vollständigen Zeitpunkt und Ort seiner Unterschrift angegeben."
      [noteSource] (.all [c.joint.participants,.any [c.joint.married,c.joint.partnership],c.personalSignatureObserved,
        s.date.recorded "Datum der Mitunterzeichnung" (fun _ => true),
        s.place.recorded "Ort der Mitunterzeichnung" (!·.isEmpty)]) t]

namespace Examples

open InheritanceAcceptance (Observed)
open EmergencyMayoralTestament (MayorAuthority MayoralAttempt Witness WitnessGroup)
open EmergencyWitnessTestament (WitnessAttempt DangerOfDeath SeaVoyage)

private def a : Will := ⟨⟨"Gemeinschaftliche Testamentsakte E81","Errichtung durch das konkret bezeichnete Paar",920,.yes⟩,
  "Gemeinschaftliches Testament G18","Meta Rode",Observed.at 340⟩
private def b : Will := {a with testator := "Isa Rode",executed := Observed.at 360}
private def personal (w : Will) : Facts := ⟨w,.yes,.personal w.testator .yes⟩
private def capacity (w : Will) : TestamentaryCapacity.Assessment := ⟨w.id,w.testator,w.executed.time.getD 0,some 45,
  ⟨.noCoveredCauseAfterReview,.no,.no,.no,.no⟩⟩
private def joint : JointInstrument := ⟨personal a,personal b,"Familienstand R18",.spouses .yes,.yes⟩
private def timely := Std.Time.PlainDate.ofYearMonthDayClip 2026 3 3
private def autograph : HandwrittenTestament.Review :=
  ⟨personal a,capacity a,.yes,.givenAndFamilyName .yes,.yes,
    ⟨.complete timely,.unknown,.unknown,.unknown⟩,⟨.complete "Erfurt",.unknown,.unknown,.unknown⟩⟩
private def countersign : Countersignature :=
  ⟨personal b,capacity b,.yes,.yes,.givenAndFamilyName .yes,.yes,
    ⟨.complete timely,.unknown,.unknown,.unknown⟩,⟨.complete "Erfurt",.unknown,.unknown,.unknown⟩⟩
private def handmade : JointHandwritten := ⟨joint,.first,autograph,countersign⟩
private def lessNotes : JointHandwritten :=
  {handmade with counter.date := ⟨.omitted,.no,.unknown,.unknown⟩}
private def witness (name : String) : Witness := ⟨a.id,name,340,.yes,.no,.no,.yes,.yes,.yes,[],.yes⟩
private def minutes : EmergencyMayoralTestament.Record :=
  ⟨a.id,"Bürgermeisterliches Protokoll B31",340,.yes,.yes,.signed .yes,.noCureAfterReview,.german⟩
private def mayor : MayorAuthority := ⟨"Bürgermeister Hanns Dreg","Höhenacker",.yes,.incumbent .yes⟩
private def mayoral : MayoralAttempt :=
  ⟨personal a,capacity a,mayor,⟨[witness "Werner",witness "Petra"],.yes⟩,minutes,
    .declarationToMayor .yes,.no,.no,.yes,.yes,.yes,.yes,.yes,.yes⟩
private def presentB : Will := {b with executed := Observed.at 340}
private def atMayor : JointEmergency := ⟨{joint with second := personal presentB},.first,.mayor mayoral,
  ⟨personal presentB,capacity presentB,minutes.record,.yes,.yes⟩⟩
private def witnessAttempt : WitnessAttempt := ⟨personal a,capacity a,
  ⟨[witness "Werner",witness "Petra",witness "Amin"],.yes⟩,minutes,.yes,.yes,.unknown,.unknown,
  "Erbeinsetzung bei gemeinsamer Notform",.yes,.yes⟩
private def danger : DangerOfDeath := ⟨a.id,a.testator,340,.yes,.excludedAfterReview⟩
private def voyage : SeaVoyage := ⟨a.id,a.testator,"MS Demo","Seereise M2",340,.yes,.yes,.yes⟩
private def beforeWitnesses : JointEmergency := {atMayor with mainEmergency := .dangerWitness danger witnessAttempt}
private def atSea : JointEmergency := {atMayor with mainEmergency := .maritime voyage witnessAttempt}
private def nextContribution : Will := {presentB with executed := Observed.at 348}
private def sameHearingNext : JointEmergency := {
  atMayor with
  joint.second := personal nextContribution
  additional.declaration := personal nextContribution
  additional.capacity := capacity nextContribution }
private def reversedRoles : JointEmergency :=
  ⟨{sameHearingNext.joint with first := sameHearingNext.joint.second,second := sameHearingNext.joint.first},
    .second,sameHearingNext.mainEmergency,sameHearingNext.additional⟩
private def incapableSignature : JointHandwritten := {handmade with
  counter.capacity.cognition := ⟨.impairedConsciousness .yes,.no,.no,.yes,.yes⟩}
private def openGuard (g : Guard) : Bool := !g.established && !g.established false

set_option maxRecDepth 21500
set_option maxHeartbeats 42000000

theorem marital_eligibility_requires_the_actual_couple_and_partners_have_their_own_route :
    joint.married.established && (joint.qualified spousesSource).established &&
    ({joint with couple := .other}.qualified spousesSource).established false &&
    ({joint with couple := .registeredPartners .yes}.married).established false &&
    ({joint with couple := .registeredPartners .yes}.qualified spousesSource).established &&
    openGuard ({joint with couple := .unknown}.qualified spousesSource) := by decide

theorem emergency_for_one_spouse_does_not_supply_the_others_testamentary_declaration :
    atMayor.sufficient.established && atMayor.onePersonSuffices.established &&
    beforeWitnesses.onePersonSuffices.established && atSea.mainEmergency.validAtExecution.established &&
    atSea.sufficient.established false &&
    sameHearingNext.sufficient.established && sameHearingNext.eventTime == some 348 &&
    reversedRoles.onePersonSuffices.established &&
    reversedRoles.findings.any (fun row =>
      row.id == "2266-statutory-emergency-condition-only-for-one-declarant-is-sufficient" &&
        row.outcome == "Die Notsituation im Sinne des geprüften Formwegs ist nur bei Meta Rode belegt. Beide Beteiligten haben in der einschlägigen Form erklärt." &&
        row.guard.established) &&
    ({atMayor with additional.personallyUsedAndSatisfiedThisNotarialSubstituteForm := .no}.sufficient).established false &&
    ({atMayor with additional.minutes := "Anderes Protokoll"}.sufficient).established false &&
    ({atMayor with additional.notIndependentlyInTheSameQualifyingEmergency := .unknown}.sufficient).established := by decide

theorem handwriting_of_one_person_and_personal_signature_by_the_other_are_distinct_requirements :
    handmade.sufficient.established &&
    ({handmade with origin.wholeDeclarationWrittenByTestatorByHand := .no}.sufficient).established false &&
    ({handmade with counter.signedByOwnHand := .no}.sufficient).established false &&
    ({handmade with counter.sameStatementAdopted := .no}.sufficient).established false &&
    lessNotes.sufficient.established &&
    (lessNotes.findings.any fun f => f.id == "2267-countersignature-date-and-place-are-recorded" && f.guard.established false) &&
    incapableSignature.sufficient.established false &&
    (incapableSignature.findings.any fun f => f.id == "2267-countersignature-date-and-place-are-recorded" && f.guard.established) := by decide

private def row (id description : String) (results : List (Branch String)) : PackageCase :=
  ⟨"JTF-" ++ id,description,results,some joint.asOf,[],
    ["Geprüft sind gemeinsame Errichtungsberechtigung, Zuordnung persönlicher Erklärungen und der einschlägige Formweg."]⟩

def cases : List PackageCase := [
  row "TWO-SPOUSES" "Zwei konkrete miteinander verheiratete Testierende wollen gemeinschaftlich errichten." joint.findings,
  row "OTHER-COUPLE" "Die beiden Testierenden sind weder miteinander verheiratet noch Lebenspartner im gesetzlichen Sinne."
    ({joint with couple := .other}.findings),
  row "REGISTERED-PARTNERS" "Zwei registrierte Lebenspartner erfüllen den gesonderten gesetzlichen Anschluss des § 10 Absatz 4 LPartG."
    ({joint with couple := .registeredPartners .yes}.findings),
  row "MARITAL-STATUS-OPEN" "Ob die beiden Testierenden im Errichtungszeitpunkt Ehegatten oder Lebenspartner waren, ist offen."
    ({joint with couple := .unknown}.findings),
  row "EMERGENCY-ONE" "Die Besorgnis des Todes vor möglicher Errichtung vor einem Notar ist bei nur einer Ehegattin festgestellt. Beide erklären persönlich im selben Verfahren."
    atMayor.findings,
  row "EMERGENCY-WITNESSES-ONE" "Nur bei einer Ehegattin ist die nahe Todesgefahr für die Erklärung vor drei Zeugen belegt. Beide erklären persönlich."
    beforeWitnesses.findings,
  row "EMERGENCY-CONTRIBUTIONS-AT-DIFFERENT-TIMES" "Die später bezeichnete Testierende erfüllt den Notgrund. Beide persönlichen Erklärungen sind zu ihren jeweiligen Zeiten in derselben Verhandlung belegt."
    reversedRoles.findings,
  row "EMERGENCY-MARITIME-OUTSIDE" "Der Notgrund der Seereise betrifft eine Ehegattin. § 2266 eröffnet für diese besondere Form keine entsprechende Ausnahme."
    atSea.findings,
  row "EMERGENCY-OTHER-DID-NOT-DECLARE" "Die andere Ehegattin hat im selben notariellen Ersatzverfahren nicht rechtlich ausreichend erklärt."
    ({atMayor with additional.personallyUsedAndSatisfiedThisNotarialSubstituteForm := .no}.findings),
  row "EMERGENCY-OTHER-PROTOCOL" "Nachweis über eine zweite Erklärung bezieht sich auf ein anderes Protokoll."
    ({atMayor with additional.minutes := "Anderes Protokoll"}.findings),
  row "HANDWRITTEN-AND-COUNTERSIGNED" "Eine Ehegattin schreibt und unterzeichnet den Text eigenhändig. Die andere übernimmt die gemeinsame Erklärung und unterzeichnet ihrerseits eigenhändig."
    handmade.findings,
  row "COUNTERSIGNED-WITHOUT-ADOPTION" "Die andere Ehegattin hat nicht die bezeichnete Erklärung als gemeinsame Verfügung übernommen."
    ({handmade with counter.sameStatementAdopted := .no}.findings),
  row "COUNTERSIGNATURE-DATE-MISSING" "Die andere Ehegattin hat eigenhändig mitunterzeichnet. Ihre eigene Datumsangabe fehlt."
    lessNotes.findings,
  row "COUNTERSIGNATURE-DATE-WITH-CAPACITY-BAR" "Datum und Ort der eigenen Mitunterzeichnung sind angegeben. Die gesetzliche Testierfähigkeit dieser Ehegattin fehlt."
    incapableSignature.findings]

end Examples

def package : Package := ⟨"joint-testament-forms",
  "Berechtigung und Formen des gemeinschaftlichen Testaments nach §§ 2265–2267 BGB",Examples.cases⟩

end GermanLegalLean.BGB.JointTestamentForms
