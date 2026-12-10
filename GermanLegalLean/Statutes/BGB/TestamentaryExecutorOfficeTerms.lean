import GermanLegalLean.Statutes.BGB.Obligations
import GermanLegalLean.Statutes.BGB.PerformanceBreach
import GermanLegalLean.Statutes.BGB.TestamentaryExecutorLitigation

namespace GermanLegalLean.BGB.TestamentaryExecutorOfficeTerms

open Obligations (Datum)
open PerformanceBreach (Occurrence)
open TestamentaryDesignations (Will)
open TestamentaryExecutorAssumption (AppointmentRef)
open TestamentaryExecutorDuties (OfficeState)

abbrev exemptionSource := "bgb.2220.1.testator-may-not-release-four-statutory-duties"
abbrev remunerationSource := "bgb.2221.1.reasonable-remuneration-for-conduct-of-office"
abbrev alternativeSource := "bgb.2221.1.testators-different-compensation-provision"

private def fact (source label : String) (e : Evidence) : Guard := .fact label e [source]
private def gap (source label : String) : Guard := fact source label .unknown

private def emit (id subject outcome source : String) (g : Guard) (time : Tick) : Branch String :=
  ⟨id,[source],subject,outcome,g,if g.established then some time else none⟩

/-- Eine für die Amtsstellung einschlägige Anordnung kann aus einem anderen Testament stammen. -/
structure TestamentaryTerm where
  office : AppointmentRef
  instrument : Will
  clause : String
  legallyAppliesToThisOffice : Evidence := .unknown
  executedBeforeDeathAtSharedTick : Evidence := .unknown
  deriving Repr

def TestamentaryTerm.linked (t : TestamentaryTerm) (o : OfficeState) (source : String) : Guard := .all [
  o.context.bound [source],t.instrument.guard [source],
  .check "Anordnung stammt vom Erblasser in diesem Erbfall und betrifft gerade die bezeichnete Amtsstellung"
    (t.office == o.ref && !o.ref.id.isEmpty && !o.ref.person.isEmpty && o.ref.person != o.context.will.testator &&
      t.instrument.review.caseId == o.context.will.review.caseId && t.instrument.testator == o.context.will.testator &&
      !t.clause.isEmpty && o.atTime ≤ o.context.asOf),
  (match t.instrument.executed.time with
   | some issued =>
     if issued == o.context.fall then
       fact source "Die Errichtung lag bei gemeinsamer Zeitmarke nachweislich vor dem Erbfall"
         t.executedBeforeDeathAtSharedTick
     else .check "Die konkrete letztwillige Anordnung wurde vor dem Erbfall errichtet" (issued < o.context.fall)
   | none => gap source "Errichtungszeitpunkt der konkreten Anordnung ist festgestellt")]

def TestamentaryTerm.applicable (t : TestamentaryTerm) (o : OfficeState) (source : String) : Guard :=
  .all [t.linked o source,fact source "Die Anordnung ist bis auf die hier geprüfte Schranke für dieses Amt wirksam"
    t.legallyAppliesToThisOffice]

inductive DutyClass where
  | inventoryUnder2215
  | administrationUnder2216
  | obligationsToHeirsUnder2218
  | compensationUnder2219
  | otherDuty (legalGround : String)
  | unknown | disputed
  deriving Repr

def DutyClass.protected : DutyClass → Guard
  | .inventoryUnder2215 | .administrationUnder2216 | .obligationsToHeirsUnder2218 | .compensationUnder2219 => .top
  | .otherDuty legalGround =>
    if legalGround.isEmpty then gap exemptionSource "Rechtsgrund der anderen Verpflichtung ist zugeordnet" else .bottom
  | .unknown => gap exemptionSource "Die betroffene Amtspflicht ist einer der bezeichneten Regelungen zuzuordnen"
  | .disputed => fact exemptionSource "Zuordnung der betroffenen Amtspflicht ist streitig" .disputed

structure ExemptionReview where
  term : TestamentaryTerm
  obligation : String
  category : DutyClass
  intendsReleaseOfThisDuty : Evidence := .unknown
  dutyOtherwiseBindsInThisExtent : Evidence := .unknown
  deriving Repr

def ExemptionReview.barred (e : ExemptionReview) (o : OfficeState) : Guard := .all [
  e.term.applicable o exemptionSource,
  .check "Die von der Anordnung betroffene Einzelpflicht ist bezeichnet" !e.obligation.isEmpty,
  fact exemptionSource "Gerade von dieser Verpflichtung soll der Testamentsvollstrecker befreit werden"
    e.intendsReleaseOfThisDuty,
  e.category.protected]

def ExemptionReview.dutyRemains (e : ExemptionReview) (o : OfficeState) : Guard := .all [
  e.barred o,fact exemptionSource "Die Einzelpflicht ist nach der einschlägigen Vorschrift im geprüften Umfang geschuldet"
    e.dutyOtherwiseBindsInThisExtent]

def ExemptionReview.findings (e : ExemptionReview) (o : OfficeState) : List (Branch String) := [
  emit "2220-testator-cannot-release-the-executor-from-the-protected-statutory-duty" e.obligation
    "§ 2220 schließt die testamentarische Befreiung von dieser geschützten Amtspflicht aus."
    exemptionSource (e.barred o) o.atTime,
  emit "2220-the-independently-established-duty-still-binds-the-executor" e.obligation
    "Die gesondert belegte Pflicht bleibt in diesem Umfang trotz der testamentarischen Befreiung verbindlich."
    exemptionSource (e.dutyRemains o) o.atTime]

structure OfficeService where
  office : AppointmentRef
  claim : String
  task : String
  activity : Occurrence
  heldOfficeThen : Evidence := .unknown
  actualConductOfAssignedOffice : Evidence := .unknown
  deriving Repr

def OfficeService.conducted (s : OfficeService) (o : OfficeState) (source : String) : Guard :=
  let historical := {o with atTime := s.activity.atTime, stillHoldsThisOfficeAtTime := s.heldOfficeThen}
  .all [
    .check "Anspruch und konkrete Tätigkeit gehören zum bezeichneten Amt und Prüfzeitpunkt"
      (s.office == o.ref && !s.claim.isEmpty && !s.task.isEmpty && !s.activity.name.isEmpty &&
        o.atTime ≤ o.context.asOf),
    s.activity.observed o.atTime "Die konkrete Amtsführung ist bis zum Stichtag tatsächlich erfolgt" [source],
    if s.activity.atTime == o.atTime &&
        ((s.heldOfficeThen == .yes && o.stillHoldsThisOfficeAtTime == .no) ||
         (s.heldOfficeThen == .no && o.stillHoldsThisOfficeAtTime == .yes) ||
         o.stillHoldsThisOfficeAtTime == .disputed) then
      fact source "Die Amtsbefunde am selben Tätigkeitszeitpunkt sind streitig" .disputed
    else historical.operative [source],
    fact source "Die Tätigkeit ist belegte Führung genau dieses Amts" s.actualConductOfAssignedOffice]

structure TermSearch where
  office : AppointmentRef
  claim : String
  reviewedThrough : Tick
  completeReviewOfTestatorsRelevantOrders : Evidence := .unknown
  noDifferentPaymentOrderForThisService : Evidence := .unknown
  deriving Repr

def TermSearch.noAlternative (f : TermSearch) (s : OfficeService) (o : OfficeState) : Guard :=
  let source := remunerationSource
  .all [
    .check "Testamentsprüfung ist für den konkreten Anspruch und bis zum Bewertungsstichtag durchgeführt"
      (f.office == o.ref && f.claim == s.claim && o.atTime ≤ f.reviewedThrough && f.reviewedThrough ≤ o.context.asOf),
    fact source "Die für diese Amtsvergütung maßgeblichen Anordnungen wurden vollständig geprüft"
      f.completeReviewOfTestatorsRelevantOrders,
    fact source "Eine andere Vergütungsbestimmung des Erblassers gilt für diese Tätigkeit nicht"
      f.noDifferentPaymentOrderForThisService]

inductive AlternativeRate where
  | noRemuneration
  | fixed (cents : Nat)
  | differentBasis (basis : String)
  | unknown | disputed
  deriving Repr

structure PayOrder where
  term : TestamentaryTerm
  claim : String
  task : String
  rate : AlternativeRate
  displacesStatutoryRemunerationForThisTask : Evidence := .unknown
  deriving Repr

def PayOrder.linked (p : PayOrder) (s : OfficeService) (o : OfficeState) : Guard := .all [
  p.term.linked o alternativeSource,
  .check "Vergütungsanordnung betrifft genau den bezeichneten Anspruch und die konkrete Amtsführung"
    (p.claim == s.claim && p.task == s.task)]

def PayOrder.applies (p : PayOrder) (s : OfficeService) (o : OfficeState) : Guard := .all [
  p.linked s o,
  fact alternativeSource "Die anderweitige Bestimmung des Erblassers ist für diese Vergütungsfrage rechtswirksam"
    p.term.legallyAppliesToThisOffice,
  fact alternativeSource "Die Bestimmung weist für diese Amtsführung eine vom gesetzlichen Maßstab abweichende Regelung zu"
    p.displacesStatutoryRemunerationForThisTask]

inductive PayTerms where
  | noDifferentOrder (review : TermSearch)
  | differentOrder (order : PayOrder)
  | unknown | disputed
  deriving Repr

structure ReasonableAssessment where
  office : AppointmentRef
  claim : String
  task : String
  assessed : Datum Nat
  appropriateForThisSpecificService : Evidence := .unknown
  deriving Repr

def ReasonableAssessment.bound (a : ReasonableAssessment) (s : OfficeService) (o : OfficeState) : Guard := .all [
  .check "Angemessenheitsprüfung betrifft den konkreten Anspruch aus dieser Tätigkeit"
    (a.office == o.ref && a.claim == s.claim && a.task == s.task),
  a.assessed.checked "Bezeichneter Betrag der angemessenen Vergütung in Cent" [remunerationSource] fun n =>
    .check "Ein positiver Betrag für genau diese Vergütung ist bestimmt" (0 < n),
  fact remunerationSource "Dieser Betrag ist für die bezeichnete Amtsführung als rechtlich angemessen beurteilt"
    a.appropriateForThisSpecificService]

structure CompensationReview where
  service : OfficeService
  terms : PayTerms := .unknown
  amount : Option ReasonableAssessment := none
  deriving Repr

def CompensationReview.statutory (r : CompensationReview) (o : OfficeState) : Guard :=
  let source := remunerationSource
  .all [r.service.conducted o source,
    match r.terms with
    | .noDifferentOrder f => f.noAlternative r.service o
    | .differentOrder p =>
      let linkage := p.linked r.service o
      let other := p.applies r.service o
      if linkage.gaps.any (·.evidence == .disputed) then
        fact source "Zeitliche oder sachliche Zuordnung des Vergütungsbefunds ist streitig" .disputed
      else if !linkage.established then gap source "Vergütungsbefund zur letztwilligen Verfügung ist diesem Amt und Anspruch zugeordnet"
      else if other.established then .deny other
      else if other.gaps.any (·.evidence == .disputed) then fact source "Wirksamkeit oder Reichweite der abweichenden Anordnung ist streitig" .disputed
      else gap source "Nach der geprüften Anordnung ist abschließend zu beurteilen, ob der Erblasser ein anderes bestimmt hat"
    | .unknown => gap source "Eine anderweitige Bestimmung des Erblassers ist geprüft"
    | .disputed => fact source "Anderweitige Bestimmung des Erblassers zur Vergütung ist streitig" .disputed]

def CompensationReview.alternative (r : CompensationReview) (o : OfficeState) : Guard :=
  let source := alternativeSource
  .all [r.service.conducted o source,
    match r.terms with
    | .differentOrder p => p.applies r.service o
    | .noDifferentOrder f =>
      let noneApplies := f.noAlternative r.service o
      if noneApplies.established then .deny noneApplies
      else gap source "Eine abweichende Anordnung ist für genau diese Vergütungsfrage geprüft"
    | .unknown => gap source "Eine abweichende Anordnung ist für genau diese Vergütungsfrage geprüft"
    | .disputed => fact source "Die abweichende Anordnung über die Amtsvergütung ist streitig" .disputed]

def CompensationReview.excludedByTestator (r : CompensationReview) (o : OfficeState) : Guard :=
  .all [r.alternative o,
    match r.terms with
    | .differentOrder p => match p.rate with
      | .noRemuneration => .top
      | .fixed n => .check "Der Erblasser bestimmte als Vergütung einen Betrag von null Cent" (n == 0)
      | .differentBasis basis => gap alternativeSource s!"Bezeichnete andere Vergütungsregel ist für den Ausschluss auszulegen ({basis})"
      | .unknown => gap alternativeSource "Ein vollständiger Ausschluss der Vergütung ist nach der wirksamen Bestimmung geprüft"
      | .disputed => fact alternativeSource "Ob die Bestimmung jede Vergütung ausschließt, ist streitig" .disputed
    | _ => .top]

def CompensationReview.assessedAmount (r : CompensationReview) (o : OfficeState) : Guard :=
  .all [r.statutory o,
    match r.amount with
    | some a => a.bound r.service o
    | none => gap remunerationSource "Angemessenheit und Höhe des konkret verlangten Betrags wurden geprüft"]

def CompensationReview.fixedAmount (r : CompensationReview) (o : OfficeState) : Guard :=
  .all [r.alternative o,
    match r.terms with
    | .differentOrder p => match p.rate with
      | .fixed n => .check "Die abweichende Bestimmung setzt einen positiven Betrag fest" (n > 0)
      | .noRemuneration => .bottom
      | .differentBasis basis => gap alternativeSource s!"Die abweichende Bemessung ist noch auszuführen ({basis})"
      | .unknown => gap alternativeSource "Höhe der nach der anderen Anordnung geschuldeten Vergütung ist bestimmt"
      | .disputed => fact alternativeSource "Die Höhe nach der anderen Anordnung ist streitig" .disputed
    | _ => .top]

def CompensationReview.determinedCents (r : CompensationReview) (o : OfficeState) : Option Nat :=
  match r.terms with
  | .differentOrder p => match p.rate with
    | .fixed n => if (r.fixedAmount o).established || (r.excludedByTestator o).established then some n else none
    | .noRemuneration => if (r.excludedByTestator o).established then some 0 else none
    | _ => none
  | .noDifferentOrder _ => match r.amount with
    | some a => if (r.assessedAmount o).established then a.assessed.value? else none
    | none => none
  | _ => none

def CompensationReview.findings (r : CompensationReview) (o : OfficeState) : List (Branch String) :=
  let id := r.service.claim
  let time := r.service.activity.atTime
  let figure := match r.determinedCents o with
    | some n => s!"Ermittelter Vergütungsbetrag für diese Amtsführung {n} Cent."
    | none => "Der konkrete Vergütungsbetrag bleibt offen."
  [emit "2221-executor-may-demand-reasonable-remuneration-for-the-established-office-service" id
      "Für die nachgewiesene Amtsführung kann der Testamentsvollstrecker dem Grunde nach eine angemessene Vergütung verlangen."
      remunerationSource (r.statutory o) time,
   emit "2221-the-statutory-reasonable-remuneration-has-been-assessed" id figure
      remunerationSource (r.assessedAmount o) time,
   emit "2221-the-testators-different-remuneration-order-governs-the-specific-service" id
      "Die andere wirksame Bestimmung des Erblassers regelt die Vergütung dieser Amtsführung."
      alternativeSource (r.alternative o) time,
   emit "2221-the-testator-has-excluded-compensation-for-the-specific-service" id
      "Nach der wirksamen Bestimmung des Erblassers entfällt die Vergütung für genau diese Amtsführung."
      alternativeSource (r.excludedByTestator o) time,
   emit "2221-the-testator-has-fixed-a-positive-amount-for-the-specific-service" id figure
      alternativeSource (r.fixedAmount o) time]

namespace Examples

open TestamentaryExecutorLitigation.Examples (office)

private def term : TestamentaryTerm :=
  ⟨office.ref,{office.context.will with id := "Zusatztestament V20"},"Klausel zur konkreten Amtsführung",.yes,.unknown⟩

private def exempt : ExemptionReview := ⟨term,"Vorlage des Nachlassverzeichnisses",.inventoryUnder2215,.yes,.yes⟩
private def service : OfficeService := ⟨office.ref,"Vergütung Q81","Sicherung und Inventarisierung der Werkstatt",
  ⟨"Amtlich zugewiesene Werkstatttätigkeit T11",780,.yes⟩,.yes,.yes⟩
private def search : TermSearch := ⟨office.ref,service.claim,office.atTime,.yes,.yes⟩
private def reasonable : ReasonableAssessment := ⟨office.ref,service.claim,service.task,.found 180000,.yes⟩
private def regular : CompensationReview := ⟨service,.noDifferentOrder search,none⟩
private def ordered (rate : AlternativeRate) : PayOrder := ⟨term,service.claim,service.task,rate,.yes⟩
private def alternative (rate : AlternativeRate) : CompensationReview := ⟨service,.differentOrder (ordered rate),some reasonable⟩
private def former := {office with stillHoldsThisOfficeAtTime := .no}
private def openGuard (g : Guard) : Bool := !g.established && !g.established false

private def sharedTick := {term with instrument.executed := InheritanceAcceptance.Observed.at office.context.fall}

private def orderedWithTerm (t : TestamentaryTerm) : CompensationReview :=
  let p := {ordered (.fixed 60000) with term := t}
  {regular with terms := .differentOrder p}

set_option maxRecDepth 18000
set_option maxHeartbeats 42000000

theorem the_four_specified_duties_stay_binding_despite_the_testators_exemption :
    (exempt.dutyRemains office).established &&
    ({exempt with category := .administrationUnder2216, obligation := "Ordnungsmäßige Verwaltung"}.dutyRemains office).established &&
    ({exempt with category := .obligationsToHeirsUnder2218, obligation := "Auskunft an den Erben"}.dutyRemains office).established &&
    ({exempt with category := .compensationUnder2219, obligation := "Schadensersatz"}.dutyRemains office).established &&
    ({exempt with category := .otherDuty "§ 2203 BGB"}.barred office).established false &&
    ({exempt with intendsReleaseOfThisDuty := .no}.barred office).established false &&
    openGuard ({exempt with category := .unknown}.barred office) &&
    openGuard ({exempt with dutyOtherwiseBindsInThisExtent := .unknown}.dutyRemains office) := by decide

theorem the_default_remuneration_requires_actual_service_and_a_closed_relevant_record :
    (regular.statutory office).established && (regular.statutory former).established &&
    ({regular with service.actualConductOfAssignedOffice := .no}.statutory office).established false &&
    ({regular with service.heldOfficeThen := .no}.statutory office).established false &&
    openGuard ({regular with terms := .unknown}.statutory office) &&
    regular.determinedCents office == none &&
    ({regular with amount := some reasonable}.determinedCents office) == some 180000 := by decide

theorem a_legally_applicable_different_order_displaces_the_default_rule_for_the_exact_service :
    let unpaid := alternative .noRemuneration
    let fixed := alternative (.fixed 60000)
    let uncertain := alternative .unknown
    let wrongTask := {fixed with terms := .differentOrder {ordered (.fixed 60000) with task := "Anderes Verwaltungsstück"}}
    (unpaid.excludedByTestator office).established && unpaid.determinedCents office == some 0 &&
    (fixed.statutory office).established false && (fixed.fixedAmount office).established &&
    fixed.determinedCents office == some 60000 &&
    (uncertain.alternative office).established && openGuard (uncertain.fixedAmount office) &&
    openGuard (wrongTask.statutory office) && wrongTask.determinedCents office == none &&
    (exempt.dutyRemains office).established := by decide

theorem a_shared_death_and_execution_tick_requires_a_separate_chronological_finding :
    let verified := {sharedTick with executedBeforeDeathAtSharedTick := .yes}
    let later := {term with instrument.executed := InheritanceAcceptance.Observed.at (office.context.fall + 1)}
    openGuard ({exempt with term := sharedTick}.barred office) &&
    openGuard ((orderedWithTerm sharedTick).fixedAmount office) &&
    ((orderedWithTerm sharedTick).determinedCents office).isNone &&
    ({exempt with term := verified}.barred office).established &&
    (orderedWithTerm verified).determinedCents office == some 60000 &&
    ({exempt with term := later}.barred office).established false &&
    ((orderedWithTerm later).fixedAmount office).established false := by decide

private def exemptionCase (id description : String) (e : ExemptionReview) : PackageCase :=
  ⟨"TEO-" ++ id,description,e.findings office,some office.atTime,[],
    ["Bei anderen Pflichten wird die Zulässigkeit einer Freistellung gesondert beurteilt."]⟩

private def payCase (id description : String) (r : CompensationReview) (o : OfficeState := office) : PackageCase :=
  ⟨"TEO-" ++ id,description,r.findings o,some o.atTime,[],
    ["Der Betrag gilt für die bezeichnete Amtsführung. Noch offene Forderungen, Anrechnung, auslagenbezogene Ansprüche und weitere Rechtswirkungen sind getrennte Fragen."]⟩

def cases : List PackageCase := [
  exemptionCase "INVENTORY" "Letztwillige Befreiung von der Pflicht zum Nachlassverzeichnis." exempt,
  exemptionCase "ADMINISTRATION" "Letztwillige Befreiung von der Verpflichtung zur ordnungsmäßigen Verwaltung."
    {exempt with category := .administrationUnder2216,obligation := "Ordnungsmäßige Verwaltung"},
  exemptionCase "HEIR-DUTY" "Letztwillige Befreiung von einer Auskunftspflicht gegenüber dem Erben."
    {exempt with category := .obligationsToHeirsUnder2218,obligation := "Auskunft an den Erben"},
  exemptionCase "LIABILITY" "Letztwillige Befreiung von der Haftung aus § 2219."
    {exempt with category := .compensationUnder2219,obligation := "Schadensersatz"},
  exemptionCase "OTHER-DUTY" "Eine andere Amtspflicht ist als Gegenstand der beabsichtigten Freistellung ausgewiesen."
    {exempt with category := .otherDuty "§ 2203 BGB",obligation := "Vollziehung anderer letztwilliger Verfügung"},
  exemptionCase "SAME-TICK-EXEMPTION" "Errichtung der Freistellung und Erbfall sind mit derselben Zeitmarke belegt. Ihre Reihenfolge ist ungeklärt."
    {exempt with term := sharedTick},
  payCase "DEFAULT-OPEN-AMOUNT" "Amtsführung und vollständige Testamentsprüfung sind belegt. Die Höhe ist offen." regular former,
  payCase "DEFAULT-ASSESSMENT" "Für die belegte Amtsführung ist ein angemessener Betrag konkret festgestellt."
    {regular with amount := some reasonable},
  payCase "NO-SERVICE" "Die bezeichnete Person hat das Amt angenommen. Die bezeichnete Tätigkeit hat sie ohne Amtsbezug ausgeübt."
    {regular with service.actualConductOfAssignedOffice := .no},
  payCase "UNKNOWN-TERMS" "Ob der Erblasser eine vom gesetzlichen Maßstab abweichende Bestimmung getroffen hat, ist offen."
    {regular with terms := .unknown},
  payCase "NO-REMUNERATION" "Der Erblasser hat die Vergütung für die geprüfte Amtsführung wirksam ausgeschlossen."
    (alternative .noRemuneration),
  payCase "FIXED" "Eine andere, wirksame testamentarische Regelung setzt einen festen Betrag für genau diese Tätigkeit fest."
    (alternative (.fixed 60000)),
  payCase "SAME-TICK-ORDER" "Für dieselbe Zeitmarke sind sowohl die Errichtung der Zusatzbestimmung als auch der Erbfall belegt."
    (orderedWithTerm sharedTick),
  payCase "ORDERED-SAME-TICK" "Ein zusätzlicher Reihenfolgenachweis zeigt, dass die Zusatzbestimmung vor dem Erbfall errichtet wurde."
    (orderedWithTerm {sharedTick with executedBeforeDeathAtSharedTick := .yes}),
  payCase "OTHER-RATE-OPEN" "Eine wirksame andere Vergütungsregel ist belegt. Die konkrete Bemessung nach ihr ist offen."
    (alternative (.differentBasis "Gesondert auszulegende Tätigkeitsstufen"))]

end Examples

def package : Package :=
  ⟨"testamentary-executor-office-terms","Zwingende Amtspflichten und Vergütung nach §§ 2220–2221 BGB",Examples.cases⟩

end GermanLegalLean.BGB.TestamentaryExecutorOfficeTerms
