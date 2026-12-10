import GermanLegalLean.Statutes.BGB.MandateEnding
import GermanLegalLean.Statutes.BGB.TestamentaryExecutorLitigation

namespace GermanLegalLean.BGB.TestamentaryExecutorOfficeEnding

open PerformanceBreach (Occurrence)
open TestamentaryExecutorAssumption (AppointmentRef Suitability)
open TestamentaryExecutorDuties (OfficeState)
open TestamentaryExecutorLitigation (HeirParty)

abbrev deathSource := "bgb.2225.1.office-ends-upon-the-executors-death"
abbrev impedimentSource := "bgb.2225.1.office-ends-upon-a-later-section-2201-impediment"
abbrev powerSource := "bgb.2226.1.executor-may-terminate-the-office-at-any-time"
abbrev noticeSource := "bgb.2226.2.termination-by-declaration-to-probate-court"
abbrev mannerSource := "bgb.2226.3.corresponding-time-and-exception-under-section-671"
abbrev damageSource := "bgb.2226.3.corresponding-damage-from-untimely-termination"
abbrev waiverSource := "bgb.2226.3.corresponding-important-ground-despite-waiver"

private def fact (source label : String) (e : Evidence) : Guard := .fact label e [source]
private def gap (source label : String) : Guard := fact source label .unknown
private def emit (id subject outcome : String) (refs : List String) (g : Guard) (t : Tick) : Branch String :=
  ⟨id,refs,subject,outcome,g,if g.established then some t else none⟩

def activeImmediatelyBefore (o : OfficeState) (t : Tick) (held : Evidence) (source : String) : Guard :=
  .all [({o with atTime := t,stillHoldsThisOfficeAtTime := held}).operative [source],
    .check "Der mögliche Beendigungsvorgang liegt vor dem von der Akte erfassten Bewertungsstichtag"
      (t ≤ o.atTime && o.atTime ≤ o.context.asOf),
    match o.accepted.accepted.time with
    | some accepted =>
      if accepted == t then gap source "Die Reihenfolge der Amtsannahme und des Beendigungsereignisses an derselben Zeitmarke ist geklärt"
      else .check "Die Amtsannahme liegt vor dem Ereignis, das das Amt beenden kann" (accepted < t)
    | none => gap source "Wirksame Amtsannahme liegt vor dem möglichen Erlöschen"]

def consistentEnd (o : OfficeState) (proof : Guard) (source : String) : Guard :=
  if proof.established && (o.stillHoldsThisOfficeAtTime == .yes || o.stillHoldsThisOfficeAtTime == .disputed) then
    .all [proof,fact source "Ein belegtes Erlöschen und der fortdauernde Bestand genau dieser Ernennung sind in der Akte streitig" .disputed]
  else proof

inductive EndCause where
  | death (isTheDeathOfThisExecutor : Evidence)
  | section2201 (capacity : PersonFacts) (financialCareUnder1814 : Evidence)
      (newlyOccurredInThisOffice : Evidence)
  | other | unknown | disputed
  deriving Repr

structure AutomaticEnd where
  office : AppointmentRef
  subject : String
  event : Occurrence
  inOfficeBefore : Evidence := .unknown
  cause : EndCause := .unknown
  deriving Repr

def AutomaticEnd.identified (e : AutomaticEnd) (o : OfficeState) (source : String) : Guard := .all [
  .check "Das Beendigungsereignis betrifft gerade diesen Amtsinhaber und diese Ernennung"
    (e.office == o.ref && e.subject == o.accepted.person && !e.event.name.isEmpty),
  activeImmediatelyBefore o e.event.atTime e.inOfficeBefore source,
  e.event.observed o.atTime "Das konkrete Ereignis ist tatsächlich eingetreten" [source]]

def AutomaticEnd.uponDeath (e : AutomaticEnd) (o : OfficeState) : Guard :=
  let src := deathSource
  consistentEnd o (.all [e.identified o src,
    match e.cause with
    | .death verified => fact src "Das belegte Ereignis ist der Tod dieses Testamentsvollstreckers" verified
    | .unknown => gap src "Tod dieses Testamentsvollstreckers ist belegt"
    | .disputed => fact src "Tod dieses Testamentsvollstreckers als Beendigungsereignis ist streitig" .disputed
    | _ => .bottom]) src

def AutomaticEnd.uponImpediment (e : AutomaticEnd) (o : OfficeState) : Guard :=
  let src := impedimentSource
  consistentEnd o (.all [e.identified o src,
    match e.cause with
    | .section2201 capacity care newly =>
      let t := e.event.atTime
      let checkAtEvent : Suitability := ⟨e.office,t,t,.yes,capacity,care⟩
      .all [fact src "Das §-2201-Hindernis ist erst nach Beginn des konkreten Amts eingetreten" newly,
        checkAtEvent.impediment]
    | .unknown => gap src "Ein gesetzliches Eignungshindernis aus § 2201 ist im Zeitpunkt dieses Ereignisses geprüft"
    | .disputed => fact src "Ein nachträgliches Eignungshindernis aus § 2201 ist streitig" .disputed
    | _ => .bottom]) src

def AutomaticEnd.findings (e : AutomaticEnd) (o : OfficeState) : List (Branch String) := [
  emit "2225-the-specific-executors-office-ended-upon-death" e.subject
    "Das Amt dieses Testamentsvollstreckers erlosch mit seinem belegten Tod."
    [deathSource] (e.uponDeath o) e.event.atTime,
  emit "2225-the-specific-executors-office-ended-upon-a-subsequent-legal-impediment" e.subject
    "Das bisherige Amt erlosch beim nachgewiesenen späteren Eintritt eines gesetzlich erfassten Eignungshindernisses."
    [impedimentSource] (e.uponImpediment o) e.event.atTime]

structure TerminationPower where
  office : AppointmentRef
  holder : String
  assessedAt : Tick
  holdsOfficeImmediatelyBefore : Evidence := .unknown
  legallyWaivedOrdinaryTermination : Evidence := .unknown
  importantGroundOverridesWaiver : Evidence := .unknown
  deriving Repr

def TerminationPower.base (p : TerminationPower) (o : OfficeState) (source : String) : Guard := .all [
  .check "Möglichkeit zur Kündigung betrifft den Amtsinhaber und seine konkrete Ernennung" (p.office == o.ref && p.holder == o.ref.person),
  activeImmediatelyBefore o p.assessedAt p.holdsOfficeImmediatelyBefore source]

def TerminationPower.despiteWaiver (p : TerminationPower) (o : OfficeState) : Guard := .all [
  p.base o waiverSource,
  fact waiverSource "Das Recht zur gewöhnlichen Kündigung wurde wirksam für dieses Amt aufgegeben"
    p.legallyWaivedOrdinaryTermination,
  fact waiverSource "Ein wichtiger Grund trägt diese Kündigung trotz des Verzichts" p.importantGroundOverridesWaiver]

def TerminationPower.mayTerminate (p : TerminationPower) (o : OfficeState) : Guard :=
  .all [p.base o powerSource,
    .any [.deny (fact waiverSource "Ein wirksamer Verzicht auf das ordentliche Kündigungsrecht liegt vor"
      p.legallyWaivedOrdinaryTermination),
      fact waiverSource "Ein wichtiger Grund berechtigt zu dieser Kündigung" p.importantGroundOverridesWaiver]]

structure Resignation where
  power : TerminationPower
  declaration : String
  sender : String
  court : String
  submitted : Stamp
  contentAndActorMeetTheDeclarationRequirements : Evidence := .unknown
  deriving Repr

def Resignation.toProbateCourt (r : Resignation) (o : OfficeState) : Guard := .all [
  .check "Die Kündigung ist der betreffenden Ernennung, dem Amtsinhaber und dem Zeitpunkt des Zugangs zugeordnet"
    (!r.declaration.isEmpty && r.power.office == o.ref && r.sender == o.ref.person &&
      r.power.assessedAt == r.submitted.time && r.submitted.time ≤ o.atTime),
  o.context.courtIdentified r.court [noticeSource],
  r.submitted.guard "Kündigungserklärung gegenüber dem zuständigen Nachlassgericht" o.atTime,
  o.accepted.accepted.byTime "Die wirksame Amtsannahme ist bereits bei Abgabe der Kündigung belegt"
    r.submitted.madeAt [noticeSource],
  if o.accepted.accepted.time == some r.submitted.madeAt then
    gap noticeSource "Reihenfolge der Amtsannahme und Abgabe der Kündigung an derselben Zeitmarke ist geklärt"
  else .top,
  fact noticeSource "Inhalt, Person und übrige Anforderungen der konkreten Kündigung sind rechtlich festgestellt"
    r.contentAndActorMeetTheDeclarationRequirements]

def Resignation.validDeclaration (r : Resignation) (o : OfficeState) : Guard :=
  .all [r.power.mayTerminate o,r.toProbateCourt o]

def Resignation.ends (r : Resignation) (o : OfficeState) : Guard :=
  consistentEnd o (r.validDeclaration o) noticeSource

structure ResignationManner where
  office : AppointmentRef
  declaration : String
  atTime : Tick
  otherCareIsPossibleWithThisManner : Evidence := .unknown
  importantGroundJustifiesThisTiming : Evidence := .unknown
  deriving Repr

def ResignationManner.bound (m : ResignationManner) (r : Resignation) (o : OfficeState) (source : String) : Guard :=
  .all [r.ends o,
    .check "Fürsorge und Zeitpunkt sind genau dieser Kündigung und Amtsstellung zugeordnet"
      (m.office == o.ref && m.declaration == r.declaration && m.atTime == r.submitted.time)]

def ResignationManner.alternativeCare (m : ResignationManner) : Guard :=
  fact mannerSource "Die Art der Kündigung lässt anderweitige Fürsorge in der Nachlassangelegenheit zu"
    m.otherCareIsPossibleWithThisManner

def ResignationManner.sufficientReason (m : ResignationManner) : Guard :=
  fact mannerSource "Ein wichtiger Grund trägt die gerade zu diesem Zeitpunkt erklärte Kündigung"
    m.importantGroundJustifiesThisTiming

def ResignationManner.permissible (m : ResignationManner) (r : Resignation) (o : OfficeState) : Guard :=
  .all [m.bound r o mannerSource,.any [m.alternativeCare,m.sufficientReason]]

def ResignationManner.unjustified (m : ResignationManner) (r : Resignation) (o : OfficeState) : Guard :=
  .all [m.bound r o mannerSource,.deny m.alternativeCare,.deny m.sufficientReason]

structure UntimelyDamage where
  office : AppointmentRef
  declaration : String
  injuredHeir : HeirParty
  loss : Occurrence
  lossWasActuallySuffered : Evidence := .unknown
  harmFromUntimelinessOfThisResignation : Evidence := .unknown
  deriving Repr

def UntimelyDamage.owed (d : UntimelyDamage) (r : Resignation) (m : ResignationManner)
    (o : OfficeState) : Guard := .all [m.unjustified r o,d.injuredHeir.bound o damageSource,
  .check "Betroffener Erbe, konkreter Schaden und Amtskündigung sind genau zugeordnet"
    (d.office == o.ref && d.declaration == r.declaration && d.injuredHeir.person != o.ref.person &&
      !d.loss.name.isEmpty && d.loss.name != r.declaration && r.submitted.time ≤ d.loss.atTime),
  d.loss.observed o.atTime "Der bezeichnete konkrete Schaden ist eingetreten" [damageSource],
  fact damageSource "Der bezeichnete Erbe hat gerade diesen Schaden erlitten" d.lossWasActuallySuffered,
  fact damageSource "Der Schaden ist Folge der zeitlich unzulässigen konkreten Amtskündigung"
    d.harmFromUntimelinessOfThisResignation]

def Resignation.findings (r : Resignation) (m : ResignationManner) (o : OfficeState)
    (damage : Option UntimelyDamage := none) : List (Branch String) :=
  let atTime := r.submitted.time
  [emit "2226-executor-may-terminate-the-specific-office" r.power.holder
      "Für das bezeichnete Amt besteht zum geprüften Zeitpunkt die Kündigungsbefugnis."
      [powerSource,waiverSource] (r.power.mayTerminate o) atTime,
   emit "2226-probate-court-received-an-effective-resignation-that-ended-the-office" r.declaration
      "Die Kündigungserklärung gegenüber dem zuständigen Nachlassgericht hat das Amt wirksam beendet."
      [noticeSource] (r.ends o) atTime,
   emit "2226-termination-is-permitted-at-the-specific-time-or-for-an-important-reason" r.declaration
      "Die Art der Kündigung ermöglicht anderweitige Fürsorge oder ist zur Unzeit durch einen wichtigen Grund gerechtfertigt."
      [mannerSource] (m.permissible r o) atTime,
   emit "2226-resignation-remains-available-despite-a-waiver-when-an-important-ground-exists" r.declaration
      "Ein wichtiger Grund eröffnet hier die Kündigungsbefugnis trotz eines wirksamen Verzichts."
      [waiverSource] (r.power.despiteWaiver o) atTime] ++
  damage.toList.map fun loss =>
   emit "2226-untimely-unjustified-resignation-caused-a-covered-loss" loss.loss.name
      "Der bezeichnete Testamentsvollstrecker hat dem Erben den konkret durch die unzeitige und ungerechtfertigte Kündigung verursachten Schaden zu ersetzen."
      [damageSource] (loss.owed r m o) loss.loss.atTime

namespace Examples

open TestamentaryExecutorLitigation.Examples (office)

private def ended := {office with stillHoldsThisOfficeAtTime := .no}
private def death : AutomaticEnd :=
  ⟨office.ref,office.ref.person,⟨"Todesnachweis T11",755,.yes⟩,.yes,.death .yes⟩
private def capacityLoss : AutomaticEnd :=
  ⟨office.ref,office.ref.person,⟨"Eintritt dauernder Geschäftsunfähigkeit",755,.yes⟩,.yes,
    .section2201 ⟨some 67,.yes,.yes,.no,.no,.no⟩ .no .yes⟩
private def care : AutomaticEnd := {capacityLoss with cause := .section2201 ⟨some 67,.no,.no,.no,.no,.no⟩ .yes .yes}
private def temporary : AutomaticEnd := {capacityLoss with cause := .section2201 ⟨some 67,.yes,.yes,.yes,.no,.yes⟩ .no .yes}

private def permission : TerminationPower := ⟨office.ref,office.ref.person,740,.yes,.no,.no⟩
private def resignation : Resignation := ⟨permission,"Amtskündigung K23",office.ref.person,office.context.probateCourt,
  ⟨725,740,.yes,.yes⟩,.yes⟩
private def suitableManner : ResignationManner := ⟨office.ref,resignation.declaration,740,.yes,.no⟩
private def untimely := {suitableManner with otherCareIsPossibleWithThisManner := .no}
private def justified := {untimely with importantGroundJustifiesThisTiming := .yes}
private def waived := {resignation with power.legallyWaivedOrdinaryTermination := .yes}
private def causeOverrides := {waived with power.importantGroundOverridesWaiver := .yes}
private def actualLoss : UntimelyDamage := ⟨office.ref,resignation.declaration,⟨office.context.key,"Mira Wolke",.yes,.unknown⟩,
  ⟨"Belegte Mehrkosten M22",785,.yes⟩,.yes,.yes⟩

private def openGuard (g : Guard) : Bool := !g.established && !g.established false

set_option maxRecDepth 18000
set_option maxHeartbeats 48000000

theorem only_the_actual_death_of_the_active_executor_ends_that_office_by_death :
    (death.uponDeath ended).established &&
    ({death with subject := "Andere Person"}.uponDeath ended).established false &&
    ({death with event.atTime := 410}.uponDeath ended).established false &&
    (death.uponDeath office).gaps.any (·.evidence == .disputed) &&
    openGuard ({death with event.established := .unknown}.uponDeath ended) := by decide

theorem a_new_statutory_impediment_differs_from_a_diagnosis_and_from_original_ineligibility :
    (capacityLoss.uponImpediment ended).established && (care.uponImpediment ended).established &&
    (temporary.uponImpediment ended).established false &&
    ({capacityLoss with cause := .section2201 ⟨some 67,.yes,.no,.no,.no,.no⟩ .no .yes}.uponImpediment ended).established false &&
    ({capacityLoss with cause := .section2201 ⟨some 67,.yes,.yes,.no,.no,.no⟩ .no .no}.uponImpediment ended).established false := by decide

theorem the_active_executors_power_is_distinct_from_actual_legal_receipt_by_the_probate_court :
    (permission.mayTerminate ended).established && (resignation.ends ended).established &&
    ({resignation with court := "Anderes Gericht"}.ends ended).established false &&
    openGuard ({resignation with submitted.access := .unknown}.ends ended) &&
    ({resignation with submitted.access := .no}.ends ended).established false &&
    ({resignation with submitted.madeAt := 450}.ends ended).established false &&
    ({resignation with submitted.madeAt := 350}.ends ended).established false &&
    openGuard ({resignation with submitted.madeAt := 460}.ends ended) &&
    (resignation.ends office).gaps.any (·.evidence == .disputed) := by decide

theorem untimely_resignation_can_end_the_office_and_give_rise_to_a_separate_damage_claim :
    (resignation.ends ended).established &&
    (suitableManner.permissible resignation ended).established &&
    (untimely.permissible resignation ended).established false && (untimely.unjustified resignation ended).established &&
    (actualLoss.owed resignation untimely ended).established &&
    (justified.permissible resignation ended).established && (actualLoss.owed resignation justified ended).established false &&
    openGuard ({actualLoss with harmFromUntimelinessOfThisResignation := .unknown}.owed resignation untimely ended) := by decide

theorem an_important_ground_can_preserve_the_power_despite_waiver :
    (waived.ends ended).established false && (causeOverrides.ends ended).established &&
    (causeOverrides.power.despiteWaiver ended).established &&
    openGuard ({waived with power.importantGroundOverridesWaiver := .unknown}.ends ended) := by decide

private def row (id description : String) (findings : List (Branch String)) : PackageCase :=
  ⟨"TEE-" ++ id,description,findings,some office.atTime,[],
    ["Die Wirksamkeit der Amtsbeendigung und mögliche Ansprüche aus ihrem Anlass sind gesondert geprüft."]⟩

def cases : List PackageCase := [
  row "DEATH" "Der konkret bezeichnete amtierende Testamentsvollstrecker ist verstorben."
    (death.findings ended),
  row "DEATH-DISPUTED" "Der belegte Tod wird für genau dieselbe Ernennung zugleich mit fortdauernder Amtsführung geführt."
    (death.findings office),
  row "CAPACITY" "Der nach Beginn des Amts eingetretene Verlust der Geschäftsfähigkeit erfüllt die gesetzlichen Merkmale."
    (capacityLoss.findings ended),
  row "CARE" "Für die Vermögensangelegenheiten des bisherigen Testamentsvollstreckers ist seit dem angegebenen Ereignis tatsächlich ein Betreuer nach § 1814 bestellt."
    (care.findings ended),
  row "TRANSIENT" "Die festgestellte Störung ist ihrer Natur nach vorübergehend. Ein weiterer Grund nach § 2201 fehlt ausdrücklich."
    (temporary.findings ended),
  row "TERMINATION" "Eine rechtmäßig ausgeübte Kündigung geht dem zuständigen Nachlassgericht wirksam zu."
    (resignation.findings suitableManner ended),
  row "NO-ACCESS" "Die Kündigung wurde erklärt. Ihr rechtlich maßgeblicher Zugang ist unbekannt."
    ({resignation with submitted.access := .unknown}.findings suitableManner ended),
  row "EARLY-SUBMISSION" "Die Erklärung wurde tatsächlich bereits vor der wirksamen Amtsannahme abgegeben, obwohl sie dem Gericht erst später zuging."
    ({resignation with submitted.madeAt := 450}.findings suitableManner ended),
  row "SUBMISSION-SAME-TICK" "Amtsannahme und tatsächliche Abgabe sind mit derselben Zeitmarke belegt. Ihre genaue Reihenfolge ist offen."
    ({resignation with submitted.madeAt := 460}.findings suitableManner ended),
  row "UNJUSTIFIED" "Der frühere Testamentsvollstrecker hat ohne wichtigen Grund so gekündigt, dass anderweitige Fürsorge nicht möglich war. Ein konkreter Schaden ist belegt."
    (resignation.findings untimely ended (some actualLoss)),
  row "JUSTIFIED" "Der wichtige Grund rechtfertigt die Kündigung zu diesem Zeitpunkt trotz fehlender anderweitiger Fürsorge."
    (resignation.findings justified ended (some actualLoss)),
  row "WAIVER" "Der bisherige Amtsinhaber hat auf die gewöhnliche Kündigung verzichtet. Ein wichtiger Grund fehlt ausdrücklich."
    (waived.findings suitableManner ended),
  row "IMPORTANT-GROUND" "Ein wichtiger Grund ist trotz vorherigen wirksamen Verzichts auf gewöhnliche Kündigung belegt."
    (causeOverrides.findings justified ended)]

end Examples

def package : Package :=
  ⟨"testamentary-executor-office-ending","Amtsende und Kündigung nach §§ 2225–2226 BGB",Examples.cases⟩

end GermanLegalLean.BGB.TestamentaryExecutorOfficeEnding
