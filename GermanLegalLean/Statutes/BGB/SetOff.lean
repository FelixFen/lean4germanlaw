import GermanLegalLean.Statutes.BGB.PerformancePlaceAndTime
import GermanLegalLean.Statutes.BGB.LimitationEffects

namespace GermanLegalLean.BGB.SetOff

open Obligations (Datum)
open PerformanceBreach (Occurrence)

abbrev mutualSource := "bgb.387.1.reciprocal-performance-of-same-kind"
abbrev demandSource := "bgb.387.1.active-claim-can-be-demanded-and-passive-claim-can-be-discharged"
abbrev declarationSource := "bgb.388.1.declaration-to-other-party"
abbrev clauseSource := "bgb.388.2.conditional-or-timed-declaration-ineffective"
abbrev extinctionSource := "bgb.389.1.retroactive-extinction-to-overlap"
abbrev defenseSource := "bgb.390.1.defense-to-active-claim-prevents-set-off"
abbrev limitationSource := LimitationEffects.setOffSource

structure Claims where
  active : CreditorDefault.Performance
  passive : CreditorDefault.Performance
  deriving Repr, BEq

def Claims.reciprocal (claims : Claims) : Guard := .all [
  claims.active.scope, claims.passive.scope,
  .check "Es gibt zwei verschiedene Forderungen mit vertauschten Gläubiger- und Schuldnerrollen"
    (claims.active.obligation != claims.passive.obligation &&
      claims.active.creditor == claims.passive.debtor && claims.active.debtor == claims.passive.creditor)]

def Claims.subject (claims : Claims) : String := claims.active.obligation ++ " gegen " ++ claims.passive.obligation

/-- Jeder Befund betrifft dieses Forderungspaar zum ausgewiesenen Zeitpunkt.
    Die Erfüllbarkeit der Passivforderung setzt deren Fälligkeit nicht voraus. -/
structure Position where
  claims : Claims
  atTime : Tick
  activeExists : Evidence := .unknown
  passiveExists : Evidence := .unknown
  sameKind : Evidence := .unknown
  mayDemandActiveApartFromDefenses : Evidence := .unknown
  mayDischargePassive : Evidence := .unknown
  otherDefenseOnActive : Evidence := .unknown
  activeTimeBarred : Evidence := .unknown
  externalRestrictionsCleared : Evidence := .unknown
  deriving Repr

def Position.mutual (p : Position) : Guard := .all [
  p.claims.reciprocal,
  .fact "Gegenforderung besteht im geprüften Umfang zum bezeichneten Zeitpunkt" p.activeExists [mutualSource],
  .fact "Hauptforderung besteht im geprüften Umfang zum bezeichneten Zeitpunkt" p.passiveExists [mutualSource],
  .fact "Die geschuldeten Leistungen sind ihrem Gegenstand nach rechtlich gleichartig" p.sameKind [mutualSource]]

def Position.basic (p : Position) : Guard := .all [
  p.mutual,
  .fact "Aufrechnender kann die Gegenleistung abgesehen von Einreden rechtlich fordern"
    p.mayDemandActiveApartFromDefenses [demandSource],
  .fact "Aufrechnender kann die ihm obliegende Hauptleistung rechtlich bewirken" p.mayDischargePassive [demandSource]]

def Position.otherDefense (p : Position) : Guard :=
  .fact "Eine der konkreten Gegenforderung entgegenstehende Einrede außerhalb der Verjährung ist festgestellt"
    p.otherDefenseOnActive [defenseSource]

def Position.limitation (p : Position) : Guard :=
  .fact "Die konkrete Gegenforderung ist zum bezeichneten Zeitpunkt verjährt"
    p.activeTimeBarred [LimitationEffects.refusalSource, limitationSource]

def Position.outside (p : Position) : Guard :=
  .fact "Weitere Verbote, Vereinbarungen und Querverweise sind für dieses Paar und diesen Zeitpunkt geprüft und greifen nicht"
    p.externalRestrictionsCleared [demandSource]

inductive Clause where
  | unconditionalWithoutTime (verified : Evidence)
  | condition (verified : Evidence)
  | timeDetermination (verified : Evidence)
  | unknown | disputed
  deriving Repr

private def clauseEvidence (value : Evidence) : Evidence :=
  if value == .no then .unknown else value

def Clause.defective : Clause → Guard
  | .condition known => .fact "Erklärung steht unter einer rechtlich festgestellten Bedingung"
      (clauseEvidence known) [clauseSource]
  | .timeDetermination known => .fact "Erklärung steht unter einer rechtlich festgestellten Zeitbestimmung"
      (clauseEvidence known) [clauseSource]
  | .unconditionalWithoutTime known => .deny (.fact "Erklärung ist ohne Bedingung und ohne Zeitbestimmung abgegeben"
      (clauseEvidence known) [clauseSource])
  | .unknown => .fact "Bedingung oder Zeitbestimmung der Erklärung sind geprüft" .unknown [clauseSource]
  | .disputed => .fact "Bedingung oder Zeitbestimmung der Erklärung sind streitig" .disputed [clauseSource]

def Clause.permitted (clause : Clause) : Guard := .deny clause.defective

structure Notice where
  claims : Claims
  id : String
  sender : String
  receiver : String
  declared : Occurrence
  operativeAt : Occurrence
  legalCommunication : Evidence := .unknown
  exercisesPreciselyTheseClaims : Evidence := .unknown
  clause : Clause := .unknown
  deriving Repr

def Notice.forPair (n : Notice) (p : Position) (asOf : Tick) : Guard := .all [
  .check "Erklärung bezeichnet diese Aufrechnung mit dem richtigen Erklärenden und dem anderen Teil"
    (n.claims == p.claims && !n.id.isEmpty && n.sender == p.claims.active.creditor &&
      n.receiver == p.claims.active.debtor),
  n.declared.observed asOf "Abgabe der zugeordneten Erklärung" [declarationSource],
  n.operativeAt.observed asOf "Für die Aufrechnungserklärung maßgebliches Kommunikationsereignis" [declarationSource],
  .check "Empfang und hier geprüfte Aufrechnungslage betreffen denselben Zeitpunkt nach der Abgabe"
    (n.declared.atTime ≤ n.operativeAt.atTime && n.operativeAt.atTime == p.atTime),
  .fact "Die rechtlich zugeordnete Übermittlung einschließlich anwendbarer Zugangsvoraussetzungen ist geprüft"
    n.legalCommunication [declarationSource],
  .fact "Diese Erklärung übt ihrem rechtlich bestimmten Inhalt nach die Aufrechnung für genau dieses Forderungspaar aus"
    n.exercisesPreciselyTheseClaims [declarationSource]]

structure FirstPosition where
  position : Position
  firstDateChecked : Evidence := .unknown
  deriving Repr

def FirstPosition.samePair (first : FirstPosition) (current : Position) : Guard :=
  if first.position.claims != current.claims then
    .fact "Die frühere Aufrechnungslage für genau diese beiden Forderungen ist offen" .unknown [extinctionSource]
  else .all [
    .check "Das festgestellte erste Gegenübertreten liegt spätestens am gegenwärtigen Prüfzeitpunkt"
      (first.position.atTime ≤ current.atTime),
    .fact "Der zeitliche Verlauf belegt das erstmalige Gegenübertreten im geprüften Anspruchsumfang"
      (if first.firstDateChecked == .no then .unknown else first.firstDateChecked) [extinctionSource],
    first.position.basic, first.position.outside, .deny first.position.otherDefense, .deny first.position.limitation]

structure Amounts where
  claims : Claims
  atTime : Tick
  unit : String
  active : Datum Nat
  passive : Datum Nat
  exactLimits : Evidence := .unknown
  /-- Diese Teilbeträge standen in dem der Rückwirkung zugrunde liegenden
      Umfang beim ersten Gegenübertreten zur Aufrechnung bereit. -/
  firstCoversOverlap : Evidence := .unknown
  deriving Repr

def Amounts.overlap (a : Amounts) : Option Nat := do
  let active ← a.active.value?
  let passive ← a.passive.value?
  pure (min active passive)

def Amounts.atPosition (a : Amounts) (p : Position) : Guard := .all [
  .check "Verglichene Mengen gehören zu beiden konkreten Ansprüchen, derselben Einheit und dem Zugangszeitpunkt"
    (a.claims == p.claims && a.atTime == p.atTime && !a.unit.isEmpty),
  a.active.checked "Festgestellte Vergleichsmenge der Gegenforderung fehlt" [extinctionSource]
    (fun units => .check "Vergleichsmenge der Gegenforderung ist positiv" (units > 0)),
  a.passive.checked "Festgestellte Vergleichsmenge der Hauptforderung fehlt" [extinctionSource]
    (fun units => .check "Vergleichsmenge der Hauptforderung ist positiv" (units > 0)),
  .fact "Die Mengen sind im rechtlichen Umfang gerade dieser Aufrechnung eindeutig, teilbar und vergleichbar"
    a.exactLimits [extinctionSource]]

structure Facts where
  id : String
  description : String
  current : Position
  asOf : Tick
  pinnedApplies : Evidence := .unknown
  notice : Option Notice := none
  first : Option FirstPosition := none
  amounts : Option Amounts := none
  deriving Repr

def Facts.context (f : Facts) : Guard := .all [
  .check "Prüfzeitpunkt liegt spätestens an der Bewertung" (f.current.atTime ≤ f.asOf),
  .fact "Gepinnter Wortlaut ist in diesem Sachverhalt anwendbar" f.pinnedApplies [mutualSource]]

def Facts.firstPosition (f : Facts) : Guard :=
  match f.first with
  | some d => d.samePair f.current
  | none => .fact "Erstmaliges Gegenübertreten und die Voraussetzungen zu diesem Zeitpunkt sind offen" .unknown [extinctionSource]

private def contradictory (older current : Evidence) : Bool :=
  (older == .yes && current == .no) || (older == .no && current == .yes)

def Facts.consistentPosition (f : Facts) : Guard :=
  match f.first with
  | some d =>
    let earlier := d.position
    let current := f.current
    if earlier.atTime == current.atTime && earlier.claims == current.claims &&
      [ (earlier.activeExists, current.activeExists), (earlier.passiveExists, current.passiveExists),
        (earlier.sameKind, current.sameKind),
        (earlier.mayDemandActiveApartFromDefenses, current.mayDemandActiveApartFromDefenses),
        (earlier.mayDischargePassive, current.mayDischargePassive),
        (earlier.otherDefenseOnActive, current.otherDefenseOnActive),
        (earlier.activeTimeBarred, current.activeTimeBarred),
        (earlier.externalRestrictionsCleared, current.externalRestrictionsCleared) ].any
        (fun (previousValue, currentValue) => contradictory previousValue currentValue) then
      .fact "Zwei Aktenbefunde zur identischen Aufrechnungslage am selben Zeitpunkt widersprechen einander"
        .disputed [mutualSource,limitationSource]
    else .top
  | none => .top

def Facts.firstPositionBeforeNotice (f : Facts) : Guard := .all [
  f.firstPosition,
  match f.first with
  | some first =>
    if first.position.claims == f.current.claims then
      .check "Die belegte unverjährte Lage liegt vor der gegenwärtigen Aufrechnungslage"
        (first.position.atTime < f.current.atTime)
    else .fact "Die erste unverjährte Lage derselben Forderungen ist zeitlich offen" .unknown [limitationSource]
  | none => .fact "Eine festgestellte frühere Lage liegt vor dem Zeitbezug der Erklärung" .unknown [limitationSource]]

def Facts.limitationException (f : Facts) : Guard := .all [
  f.context, f.consistentPosition,
  f.firstPositionBeforeNotice,
  (LimitationEffects.earlierDefenseRule
    ⟨f.current.claims.active.obligation, f.current.activeTimeBarred⟩ .setOff .yes .yes).guard]

def Facts.limitationResolved (f : Facts) : Guard :=
  .any [.deny f.current.limitation, f.firstPositionBeforeNotice]

def Facts.ability (f : Facts) : Guard := .all [
  f.context, f.consistentPosition, f.current.basic, f.current.outside, .deny f.current.otherDefense, f.limitationResolved]

def Facts.defeatedByDefense (f : Facts) : Guard := .all [
  f.context, f.current.mutual, f.consistentPosition,
  .any [f.current.otherDefense,
    .all [f.current.limitation, .deny f.firstPositionBeforeNotice]]]

def Facts.communicated (f : Facts) : Guard :=
  match f.notice with
  | some n => .all [f.context, n.forPair f.current f.asOf]
  | none => .fact "Zugeordnete Aufrechnungserklärung und Empfang sind offen" .unknown [declarationSource]

def Facts.form (f : Facts) : Guard := .all [f.communicated,
  match f.notice with
  | some n => n.clause.permitted
  | none => .fact "Bedingungs- und Zeitbestimmungsfreiheit der Erklärung sind offen" .unknown [clauseSource]]

def Facts.badForm (f : Facts) : Guard := .all [f.communicated,
  match f.notice with
  | some n => n.clause.defective
  | none => .fact "Bedingung oder Zeitbestimmung der Erklärung sind offen" .unknown [clauseSource]]

def Facts.overlap (f : Facts) : Guard :=
  match f.amounts with
  | some a => .all [a.atPosition f.current,
      .fact "Das erstmalige Gegenübertreten deckt genau die hier bezifferten Teilbeträge" a.firstCoversOverlap [extinctionSource]]
  | none => .fact "Deckungsumfang und gemeinsame Einheit sind offen" .unknown [extinctionSource]

def Facts.extinction (f : Facts) : Guard :=
  .all [f.ability, f.form, f.firstPosition, f.overlap]

structure Discharge where
  claims : Claims
  uponNotice : Tick
  deemedAt : Tick
  units : Nat
  unit : String
  activeRemainderAtNotice : Nat
  passiveRemainderAtNotice : Nat
  deriving Repr

def Facts.discharge? (f : Facts) : Option Discharge := do
  if !f.extinction.established then none else
    let first ← f.first
    let amounts ← f.amounts
    let active ← amounts.active.value?
    let passive ← amounts.passive.value?
    let overlap := min active passive
    pure ⟨f.current.claims, f.current.atTime, first.position.atTime, overlap,
      amounts.unit, active - overlap, passive - overlap⟩

private def finding (id text : String) (f : Facts) (refs : List String) (g : Guard) (t : Option Tick) :
    Branch String :=
  ⟨id, refs, f.current.claims.subject, text, g, if g.established then t else none⟩

def Facts.findings (f : Facts) : List (Branch String) :=
  let now := some f.current.atTime
  let extinctionDescription := match f.discharge? with
    | some d => s!"Beide Forderungen gelten im Umfang von {d.units} {d.unit} rückwirkend bei t={d.deemedAt} als erloschen. Unverrechnete Beträge bei Erklärung t={d.uponNotice}: Gegenforderung {d.activeRemainderAtNotice}, Hauptforderung {d.passiveRemainderAtNotice} {d.unit}."
    | none => "Das wechselseitige Erlöschen im Deckungsumfang und sein rückbezogener Zeitpunkt sind zu prüfen."
  [finding "387-mutual-claims-same-kind" "Die beiden Forderungen sind gegenseitig und ihre Leistungen gleichartig."
      f [mutualSource] (.all [f.context, f.current.mutual]) now,
   finding "387-demand-and-discharge-qualifications"
      "Der Aufrechnende kann die Gegenleistung abgesehen von Einreden fordern und seine Hauptleistung bewirken."
      f [mutualSource,demandSource] (.all [f.context,f.consistentPosition,f.current.basic]) now,
   finding "387-legal-set-off-position" "Für diese beiden Forderungen kann der berechtigte Teil aufrechnen."
      f [mutualSource,demandSource,defenseSource,limitationSource] f.ability now,
   finding "388-exercise-communicated-to-other-party" "Die Aufrechnungserklärung ist dem anderen Teil im geprüften Umfang wirksam vermittelt und bedingungs- und zeitbestimmungsfrei."
      f [declarationSource,clauseSource] f.form now,
   finding "388-declaration-invalid-under-condition-or-time" "Die konkrete Erklärung ist wegen der belegten Bedingung oder Zeitbestimmung unwirksam."
      f [clauseSource] f.badForm now,
   finding "389-paired-claims-extinguished-in-overlap" extinctionDescription f
      [extinctionSource, mutualSource, demandSource, declarationSource, clauseSource, defenseSource, limitationSource]
      f.extinction (f.first.map (·.position.atTime)),
   finding "390-active-claim-barred-by-defense" "Eine der Gegenforderung entgegenstehende Einrede hindert die bezeichnete Aufrechnung."
      f [defenseSource,limitationSource] f.defeatedByDefense now,
   finding "215-earlier-unbarred-set-off-position-preserves-eligibility" "Die bei der Erklärung festgestellte Verjährung sperrt diese konkret bestimmte frühere Aufrechnungslage nach § 215 nicht."
      f [limitationSource,defenseSource] f.limitationException now]

def Facts.toPackageCase (f : Facts) : PackageCase :=
  { id := f.id
    description := f.description
    findings := f.findings
    asOf := some f.asOf
    issues := if f.consistentPosition.established then [] else
      ["Die Sachakten weisen widersprüchliche Belege für dieselben Forderungen am selben Zeitpunkt auf."] }

theorem dischargeRequiresSupportedExtinction (f : Facts) (d : Discharge)
    (computed : f.discharge? = some d) : f.extinction.Holds true := by
  apply (Guard.established_iff _ true).mp
  by_cases supported : f.extinction.established = true
  · exact supported
  · simp [Facts.discharge?, supported] at computed

theorem overlapPreservesEachAccount (a : Amounts) (x y : Nat)
    (active : a.active = .found x) (passive : a.passive = .found y) :
    a.overlap = some (min x y) ∧ min x y + (x - min x y) = x ∧ min x y + (y - min x y) = y := by
  refine ⟨by simp [Amounts.overlap, active, passive, Datum.value?], ?_, ?_⟩
  · have := Nat.min_le_left x y
    omega
  · have := Nat.min_le_right x y
    omega

namespace Examples

private def dues : Claims := ⟨
  ⟨"Erstattungsforderung A", "Erstattung", "zivilrechtliche Geldschuld", "Bert", "Ada"⟩,
  ⟨"Vergütungsforderung B", "Vergütung", "zivilrechtliche Geldschuld", "Ada", "Bert"⟩⟩

private def position (claims : Claims := dues) (t : Tick := 36) : Position := {
  claims, atTime := t
  activeExists := .yes
  passiveExists := .yes
  sameKind := .yes
  mayDemandActiveApartFromDefenses := .yes
  mayDischargePassive := .yes
  otherDefenseOnActive := .no
  activeTimeBarred := .no
  externalRestrictionsCleared := .yes }

private def statement (clauses : Clause := .unconditionalWithoutTime .yes) : Notice :=
  ⟨dues,"Erklärung vom 13. für Forderungen A und B","Ada","Bert",⟨"Abgabe an Bert",34,.yes⟩,
    ⟨"Zugang bei Bert",36,.yes⟩,.yes,.yes,clauses⟩

private def assessed (id description : String) : Facts := {
  id, description, current := position, asOf := 50, pinnedApplies := .yes
  notice := some statement
  first := some ⟨position dues 20,.yes⟩
  amounts := some ⟨dues,36,"EUR",.found 70,.found 100,.yes,.yes⟩ }

private def valid := assessed "T387-discharge-before-due-by-reciprocal-claims"
  "Ada kann 70 EUR gegen Bert bereits fordern und darf selbst ihre noch nicht fällige Schuld von 100 EUR an Bert erfüllen. Beide Geldforderungen standen sich erstmals bei t20 aufrechenbar gegenüber. Die Erklärung an Bert kommt bei t36 an."

private def noEarlier := { (assessed "T389-first-position-date-missing"
  "Beide Forderungen bestehen beim Zugang der Erklärung, die vollständige Dokumentation des erstmaligen Gegenüberstehens fehlt.") with first := none }

private def wrongPair : Facts := {
  (assessed "T387-claims-in-same-direction-do-not-offset"
    "Beide bezifferten Forderungen richten sich von Ada gegen Bert. Die rechtlich notwendige Gegenseitigkeit fehlt.") with
  current := position { dues with passive := { dues.passive with debtor := "Bert", creditor := "Ada" } } }

private def sameKindOpen : Facts := {
  (assessed "T387-unresolved-legal-kind"
    "Die Personen sind einander verpflichtet. Die rechtliche Gleichartigkeit der konkreten Leistungsgegenstände steht aus.") with
  current := {position with sameKind := .unknown} }

private def barredPassiveFulfillment : Facts := {
  (assessed "T387-obligation-cannot-yet-be-discharged"
    "Die Gegenforderung ist durchsetzbar. Ada kann die Hauptleistung derzeit rechtlich nicht bewirken.") with
  current := {position with mayDischargePassive := .no} }

private def activeNotYetDemandable : Facts := {
  (assessed "T387-active-claim-cannot-yet-be-demanded"
    "Ada darf bereits auf die eigene Schuld leisten. Ihre Gegenforderung ist im maßgeblichen Zeitpunkt noch nicht forderbar.") with
  current := {position with mayDemandActiveApartFromDefenses := .no} }

private def differentRecipient : Facts := {
  (assessed "T388-notice-to-unrelated-third-party"
    "Ada hat nur der unbeteiligten Cora die beabsichtigte Aufrechnung mitgeteilt. Bert erhielt diese Erklärung nach der Fallakte nicht.") with
  notice := some { statement with receiver := "Cora" } }

private def qualified (id description : String) (clause : Clause) : Facts :=
  { (assessed id description) with notice := some (statement clause) }

private def conditional := qualified "T388-declaration-under-condition"
  "Die Sachakte qualifiziert die Erklärung beim Zugang ausdrücklich als Aufrechnung unter einer Bedingung." (.condition .yes)
private def timed := qualified "T388-declaration-under-time-determination"
  "Die Erklärung steht nach rechtlicher Fallwürdigung unter einer Zeitbestimmung." (.timeDetermination .yes)
private def clauseOpen := qualified "T388-disputed-condition-or-time"
  "Ob die Erklärung bedingungs- und zeitbestimmungsfrei ist, bleibt nach widersprechenden Sachverhaltsangaben streitig." .disputed
private def classifiedIncorrectly := qualified "T388-refuted-condition-alone-leaves-time-determination-open"
  "Eine Bedingung ist geprüft und verneint worden. Ob die Erklärung unter einer Zeitbestimmung stand, ist noch ungeklärt." (.condition .no)

private def laterNotice : Facts := {
  (assessed "T388-receipt-after-evaluation"
    "Die Akte enthält späteren Zugang bei t36. Bewertungszeitpunkt ist t35.") with asOf := 35 }

private def uncertainEarlier (id description : String) (first : FirstPosition) : Facts :=
  { (assessed id description) with first := some first }

private def formerButStillProtected : Facts := {
  (assessed "T215-counterclaim-time-barred-since-first-position"
    "Die nun verjährte Gegenforderung war beim erstmals vollständig belegten Gegenübertreten beider Forderungen unverjährt.") with
  current := {position with activeTimeBarred := .yes} }

private def alwaysBarred : Facts := {
  (assessed "T390-time-barred-at-first-position"
    "Die Gegenforderung war bereits beim erstmals behaupteten Gegenübertreten verjährt. Eine frühere unverjährte Aufrechnungslage ist nach vollständiger Prüfung widerlegt.") with
  current := {position with activeTimeBarred := .yes}
  first := some ⟨{(position dues 20) with activeTimeBarred := .yes},.yes⟩ }

private def firstOpen : Facts := {
  (assessed "T390-time-barred-with-missing-first-position"
    "Die Gegenforderung ist mittlerweile verjährt, über Eignung und Verjährung bei der möglicherweise früheren Aufrechnungslage fehlen entscheidende Angaben.") with
  current := {position with activeTimeBarred := .yes}, first := none }

private def preservedDespiteOpenLimitation : Facts := {
  (assessed "T215-earlier-unbarred-position-independently-enough-for-eligibility"
    "Beide Forderungen standen sich bei t20 bei unverjährter Gegenforderung erstmals aufrechenbar gegenüber. Ob danach Verjährung eingetreten ist, ist unbekannt.") with
  current := {position with activeTimeBarred := .unknown} }

private def contradictorySameTime : Facts := {
  (assessed "T215-conflicting-limitation-evidence-at-one-time"
    "Zum Zugang t36 werden für genau die Gegenforderung und denselben Zeitpunkt widersprüchliche Verjährungsbefunde vorgelegt.") with
  first := some ⟨position,.yes⟩
  current := {position with activeTimeBarred := .yes} }

private def foreignEarlierOnly : Facts := {
  (assessed "T215-unrelated-old-pair-does-not-refute-an-exception"
    "Die aktive Forderung ist jetzt verjährt. Der einzige Altbeleg gilt einer anderen Hauptforderung. Eine ältere unverjährte Lage gerade des geprüften Paars ist weiterhin offen.") with
  first := some ⟨position {dues with passive := {dues.passive with obligation := "Andere Rechnung"}} 20,.yes⟩
  current := {position with activeTimeBarred := .yes} }

private def otherDefense : Facts := {
  (assessed "T390-active-other-defense"
    "Eine einschlägige Einrede steht der unverjährten Gegenforderung zum erklärten Zeitpunkt ausdrücklich entgegen.") with
  current := {position with otherDefenseOnActive := .yes} }

private def outsideRestriction : Facts := {
  (assessed "T387-other-set-off-bar-must-be-checked"
    "Die Parteien und Schulden stimmen überein. Andere Aufrechnungsverbote wurden für den konkret geprüften Forderungsumfang noch nicht abschließend eingeordnet.") with
  current := {position with externalRestrictionsCleared := .unknown} }

private def changedEarlierScope : Facts := {
  (assessed "T389-earlier-position-does-not-cover-later-amount"
    "Die frühere Aufrechnungslage ist dem Forderungspaar zugeordnet. Sie deckt aber ausdrücklich nicht den gesamten bei Erklärung bezifferten Teilumfang.") with
  amounts := some ⟨dues,36,"EUR",.found 70,.found 100,.yes,.no⟩ }

private def amountOpen : Facts := {
  (assessed "T389-open-overlap"
    "Die Aufrechnungslage und der Zugang sind belegt. Zur Höhe der Gegenforderung gibt es widersprüchliche Unterlagen.") with
  amounts := some ⟨dues,36,"EUR",.disputed,.found 100,.yes,.unknown⟩ }

private def wrongEarlier := uncertainEarlier "T389-earlier-date-for-another-pair"
  "Der aufgefundene Altbeleg betrifft eine andere Hauptforderung."
  ⟨position {dues with passive := {dues.passive with obligation := "Andere Rechnung"}} 20,.yes⟩

private def laterEarlier := uncertainEarlier "T389-first-position-stated-after-notice"
  "Der geprüfte zeitliche Befund setzt das erste Gegenüberstehen erst nach Zugang der Erklärung an."
  ⟨position dues 37,.yes⟩

theorem scopeSeparatesAbilityToPerformFromAnExistingDefenseAndMissingDemand :
    valid.ability.established = true ∧ wrongPair.ability.established = false ∧
    sameKindOpen.ability.established = false ∧ sameKindOpen.ability.established false = false ∧
    barredPassiveFulfillment.ability.established false = true ∧ activeNotYetDemandable.ability.established false = true ∧
    outsideRestriction.ability.established false = false := by decide

theorem declarationToOtherPartyCannotBeMadeConditionalOrLimitedByATimeTerm :
    valid.form.established = true ∧ differentRecipient.form.established = false ∧
    conditional.badForm.established = true ∧ conditional.form.established false = true ∧
    timed.badForm.established = true ∧ clauseOpen.form.established false = false ∧
    classifiedIncorrectly.form.established = false ∧ laterNotice.form.established false = true := by decide

theorem retroactiveExtinctionOnlyToPreciselyPairedAndProvedOverlap :
    (valid.discharge?.map (·.units)) = some 70 ∧
    (valid.discharge?.map (·.activeRemainderAtNotice)) = some 0 ∧
    (valid.discharge?.map (·.passiveRemainderAtNotice)) = some 30 ∧
    (valid.discharge?.map (·.deemedAt)) = some 20 ∧
    (valid.discharge?.map (·.uponNotice)) = some 36 ∧
    noEarlier.extinction.established false = false ∧ wrongEarlier.extinction.established false = false ∧
    laterEarlier.extinction.established false = true ∧ amountOpen.extinction.established = false ∧
    changedEarlierScope.extinction.established false = true := by decide

theorem earlierUnbarredPositionPreservesAbilityDespiteLaterLimitationOnly :
    formerButStillProtected.extinction.established = true ∧
    formerButStillProtected.defeatedByDefense.established false = true ∧
    alwaysBarred.defeatedByDefense.established = true ∧ firstOpen.extinction.established = false ∧
    firstOpen.defeatedByDefense.established = false ∧ otherDefense.defeatedByDefense.established = true ∧
    otherDefense.extinction.established false = true ∧ preservedDespiteOpenLimitation.ability.established = true ∧
    preservedDespiteOpenLimitation.limitationException.established = false ∧
    contradictorySameTime.ability.established = false ∧ contradictorySameTime.defeatedByDefense.established = false ∧
    !contradictorySameTime.toPackageCase.issues.isEmpty = true ∧
    foreignEarlierOnly.defeatedByDefense.established = false := by decide

def cases : List Facts :=
  [valid, wrongPair, sameKindOpen, barredPassiveFulfillment, activeNotYetDemandable, differentRecipient,
    conditional, timed, clauseOpen, classifiedIncorrectly, laterNotice, noEarlier, formerButStillProtected,
    alwaysBarred, firstOpen, preservedDespiteOpenLimitation, contradictorySameTime, foreignEarlierOnly,
    otherDefense, outsideRestriction, changedEarlierScope, amountOpen, wrongEarlier, laterEarlier]

end Examples

def package : Package := ⟨"set-off", "Gegenseitige Aufrechnung, Erklärung, Einreden und Erlöschen", Examples.cases.map Facts.toPackageCase⟩

end GermanLegalLean.BGB.SetOff
