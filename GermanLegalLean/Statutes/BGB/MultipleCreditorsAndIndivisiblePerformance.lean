import GermanLegalLean.Statutes.BGB.MultipleObligors
import GermanLegalLean.Statutes.BGB.AssignmentConsequences
import GermanLegalLean.Statutes.BGB.AssignmentDebtorProtection

namespace GermanLegalLean.BGB.MultipleCreditorsAndIndivisiblePerformance

open MultipleObligors (JointDebt)
open PerformanceBreach (Occurrence)
open Std.Internal (mkRat)

abbrev choiceSource := "bgb.428.1.debtor-chooses-joint-creditor"
abbrev suitSource := "bgb.428.2.choice-remains-despite-action"
abbrev delaySource := "bgb.429.1.1.effect-of-joint-creditor-default-on-others"
abbrev mergerSource := "bgb.429.2.1.merger-in-one-joint-creditor-extinguishes-others-rights"
abbrev performanceSource := "bgb.429.3.1.corresponding-satisfaction-effects-section-422"
abbrev setoffScopeSource := "bgb.429.3.1.corresponding-individual-setoff-limits-section-422"
abbrev remissionSource := "bgb.429.3.1.corresponding-remission-effect-section-423"
abbrev personalSource := "bgb.429.3.1.corresponding-individual-effects-section-425"
abbrev transferSource := "bgb.429.3.2.transfer-leaves-other-creditors-rights-unaffected"
abbrev equalSource := "bgb.430.1.equal-entitlement-among-joint-creditors"
abbrev allocationExceptionSource := "bgb.430.1.exception-for-other-allocation"
abbrev groupDebtorSource := "bgb.431.1.joint-debtors-for-indivisible-performance"
abbrev jointReceiptSource := "bgb.432.1.1.debtor-can-perform-only-to-creditors-jointly"
abbrev demandCommonSource := "bgb.432.1.1.each-creditor-can-demand-performance-for-all"
abbrev depositSource := "bgb.432.1.2.each-creditor-can-request-deposit-for-all"
abbrev custodySource := "bgb.432.1.2.request-delivery-to-court-appointed-custodian"
abbrev personalCommonSource := "bgb.432.2.1.other-personal-facts-have-no-effect-on-other-creditors"

private def fact (src label : String) (value : Evidence) : Guard := .fact label value [src]
private def gap (src label : String) : Guard := fact src label .unknown
private def emit (id : String) (sources : List String) (subject outcome : String) (g : Guard)
    (time : Option Tick := none) : Branch String :=
  ⟨"multi-creditor-" ++ id,sources,subject,outcome,g,if g.established then time else none⟩

structure DemandRef where
  debt : String
  debtor : String
  promised : String
  deriving BEq, Repr

structure CreditorGroup where
  key : DemandRef
  creditors : List String
  origin : Occurrence
  asOf : Tick
  pinnedRegimeApplies : Evidence := .unknown
  sameUnderlyingObligation : Evidence := .unknown
  rosterComplete : Evidence := .unknown
  deriving Repr

def CreditorGroup.member (f : CreditorGroup) (person src : String) : Guard :=
  if person.isEmpty then .check "Zu prüfender Gläubiger ist bezeichnet" false
  else if f.creditors.contains person then .check "Die bezeichnete Person ist ausdrücklich in dieser Gläubigerposition erfasst" true
  else fact src "Zugehörigkeit zu der konkret bezeichneten Gläubigergruppe ist festgestellt"
    (absentEvidence f.rosterComplete)

def CreditorGroup.scope (f : CreditorGroup) (atTime : Tick) (src : String) : Guard := .all [
  .check "Konkrete Schuld, Schuldner und Leistungsinhalt sind bezeichnet und die Rollen sind verschieden"
    (!f.key.debt.isEmpty && !f.key.debtor.isEmpty && !f.key.promised.isEmpty && !f.creditors.contains f.key.debtor &&
      f.creditors.all (fun c => !c.isEmpty)),
  (if f.creditors.eraseDups.length == f.creditors.length then .top else
    fact src "Ein Gläubiger ist mehrfach im Teilnehmerverzeichnis aufgeführt" .disputed),
  .any [.check "Mindestens zwei bezeichnete Personen gehören zur Gläubigerseite" (2 ≤ f.creditors.eraseDups.length),
    fact src "Mindestens zwei Gläubiger gehören zur Gruppe, auch wenn ihre Identität nicht vollständig erfasst ist"
      (absentEvidence f.rosterComplete)],
  (if atTime ≤ f.asOf then .top else gap src "Gläubigerakte reicht bis zum geprüften Zeitpunkt"),
  f.origin.observed atTime "Rechtlich erheblicher Beginn der bezeichneten Gläubigerbeziehung" [src],
  fact src "Geprüfte Rechtsfassung gilt für genau diese Frage" f.pinnedRegimeApplies,
  fact src "Bezeichnete Gläubiger fordern dieselbe zugeordnete Leistung in dieser Konstellation" f.sameUnderlyingObligation]

def CreditorGroup.closed (f : CreditorGroup) (src : String) : Guard :=
  fact src "Vollständiges Verzeichnis aller Gläubiger dieser Leistung"
    (if f.rosterComplete == .no then .unknown else f.rosterComplete)

def CreditorGroup.pair (f : CreditorGroup) (a b : String) (t : Tick) (src : String) : Guard := .all [
  f.scope t src,f.member a src,f.member b src,
  .check "Zwei verschiedene konkret bezeichnete Gläubiger" (a != b && !a.isEmpty && !b.isEmpty)]

structure JointCreditors where
  group : CreditorGroup
  eachHasFullDemand : Evidence := .unknown
  debtorMustPerformOnlyOnce : Evidence := .unknown
  deriving Repr

def JointCreditors.scope (f : JointCreditors) (t : Tick) (src : String) : Guard := .all [
  f.group.scope t src,
  fact choiceSource "Jeder erfasste Gesamtgläubiger kann die ganze Leistung verlangen" f.eachHasFullDemand,
  fact choiceSource "Der Schuldner schuldet diese Leistung nur einmal" f.debtorMustPerformOnlyOnce]

def JointCreditors.canChoose (f : JointCreditors) (candidate : String) (atTime : Tick) : Guard := .all [
  f.scope atTime choiceSource,f.group.member candidate choiceSource]

structure CreditorAction where
  key : DemandRef
  claimant : String
  id : String
  brought : Occurrence
  validLitigationForPerformanceAgainstThisDebtor : Evidence := .unknown
  precedesChoiceAtSharedTime : Evidence := .unknown
  deriving Repr

def CreditorAction.despite (a : CreditorAction) (f : JointCreditors) (recipient : String)
    (atTime : Tick) : Guard := .all [
  f.canChoose recipient atTime,f.group.member a.claimant suitSource,
  .check "Ein anderer Gläubiger verklagt den bezeichneten Schuldner über die konkret geschuldete Leistung"
    (!a.id.isEmpty && a.key == f.group.key && recipient != a.claimant),
  a.brought.observed atTime "Klage auf Leistung im rechtlichen Sinn erhoben" [suitSource],
  AssignmentDebtorProtection.precedes a.brought.atTime atTime a.precedesChoiceAtSharedTime
    "Die Klage wurde schon vor dem geprüften Wahlvorgang erhoben" suitSource,
  fact suitSource "Anwendbare prozessuale Anforderungen an Klageerhebung und deren Gegenstand sind festgestellt"
    a.validLitigationForPerformanceAgainstThisDebtor]

def choiceRules (f : JointCreditors) (candidate : String) (atTime : Tick)
    (a : Option CreditorAction := none) : List (Branch String) :=
  let subject := f.group.key.debt ++ " · " ++ candidate
  [emit "428-debtor-may-choose-a-joint-creditor" [choiceSource] subject
    "Der Schuldner darf zur konkreten Leistung den genannten Gesamtgläubiger auswählen."
    (f.canChoose candidate atTime) (some atTime)] ++
  match a with
  | none => []
  | some caseFile => [emit "428-choice-remains-despite-prior-action" [suitSource,choiceSource] subject
      "Die bereits erhobene Leistungsklage des anderen Gesamtgläubigers hindert die Wahl des bezeichneten Gläubigers nicht."
      (caseFile.despite f candidate atTime) (some atTime)]

structure CreditorDelay where
  key : DemandRef
  inactiveCreditor : String
  begins : Occurrence
  legallyEffectiveDefaultForPerformance : Evidence := .unknown
  deriving Repr

def CreditorDelay.affects (d : CreditorDelay) (f : JointCreditors) (other : String) (time : Tick) : Guard := .all [
  f.scope d.begins.atTime delaySource, f.group.pair d.inactiveCreditor other d.begins.atTime delaySource,
  .check "Bezeichneter Verzug betrifft genau die gemeinsame Forderung"
    (d.key == f.group.key && time ≤ f.group.asOf),
  d.begins.observed time "Tatsächlicher Eintritt des Gläubigerverzugs" [delaySource],
  fact delaySource "Die rechtlich einschlägigen Voraussetzungen des Gläubigerverzugs sind für das an diesen Gläubiger gerichtete Leistungsangebot bestimmt"
    d.legallyEffectiveDefaultForPerformance]

def creditorDelayRule (d : CreditorDelay) (f : JointCreditors) (other : String) (time : Tick) : Branch String :=
  emit "429-creditor-default-also-affects-other-creditor" [delaySource] (f.group.key.debt ++ " · " ++ other)
    "Der Eintritt des Verzugs des genannten Gesamtgläubigers wirkt auch gegen diesen anderen Gesamtgläubiger."
    (d.affects f other time) (some d.begins.atTime)

structure Unification where
  key : DemandRef
  creditor : String
  formed : Occurrence
  holdsPersonalDebtorPositionForThisClaim : Evidence := .unknown
  actualMergerWithThisClaimInScope : Evidence := .unknown
  deriving Repr

def Unification.affects (m : Unification) (f : JointCreditors) (other : String) (time : Tick) : Guard := .all [
  f.scope m.formed.atTime mergerSource, f.group.pair m.creditor other m.formed.atTime mergerSource,
  .check "Die Vereinigung betrifft genau die dieser Gruppe geschuldete Leistung"
    (m.key == f.group.key && time ≤ f.group.asOf),
  m.formed.observed time "Konkreter Eintritt der Vereinigung von Forderung und Schuld" [mergerSource],
  fact mergerSource "Dieser Gesamtgläubiger ist beim Ereignis auch rechtlich derselbe Träger der zugeordneten Schuld"
    m.holdsPersonalDebtorPositionForThisClaim,
  fact mergerSource "Forderung und Schuld haben sich in dieser Person im rechtlich bestimmten Umfang tatsächlich vereinigt"
    m.actualMergerWithThisClaimInScope]

def mergerRule (m : Unification) (f : JointCreditors) (other : String) (time : Tick) : Branch String :=
  emit "429-merger-extinguishes-right-of-other-creditor" [mergerSource] (f.group.key.debt ++ " · " ++ other)
    "Die Vereinigung in der Person des Gesamtgläubigers lässt auch das Recht des anderen Gläubigers gegen den Schuldner im geprüften Umfang erlöschen."
    (m.affects f other time) (some m.formed.atTime)

inductive SettlementKind where
  | performance | inLieu | deposit | setoff
  deriving BEq, Repr

def SettlementKind.description : SettlementKind → String
  | .performance => "Erfüllung"
  | .inLieu => "Leistung an Erfüllungs statt"
  | .deposit => "Hinterlegung"
  | .setoff => "Aufrechnung"

structure SettlementForCreditor where
  key : DemandRef
  entitled : String
  occurred : Occurrence
  operativeAt : Obligations.Datum Tick
  kind : SettlementKind
  extent : MultipleObligors.Extent
  satisfiesThisClaimAsSpecified : Evidence := .unknown
  deriving Repr

def SettlementForCreditor.affects (s : SettlementForCreditor) (f : JointCreditors) (other : String)
    (time : Tick) : Guard := .all [
  f.scope s.occurred.atTime performanceSource,
  f.group.pair s.entitled other s.occurred.atTime performanceSource,
  .check "Quoten- oder Vollwirkung ist derselben Forderung zugeordnet" (s.key == f.group.key && time ≤ f.group.asOf),
  s.occurred.observed time "Tatsächlich bewirkter Vorgang gegenüber dem bezeichneten Gesamtgläubiger" [performanceSource],
  s.operativeAt.checked "Rechtlicher Wirkungsbeginn der Tilgung" [performanceSource] fun t =>
    .check "Wirkungsbeginn liegt während der Verbindlichkeit und spätestens beim festgestellten Vollzug"
      (f.group.origin.atTime ≤ t && t ≤ s.occurred.atTime),
  s.extent.checked performanceSource,
  fact performanceSource ("Gerade die bezeichnete Operation hat rechtlich die festgestellte Tilgungswirkung · " ++ s.kind.description)
    s.satisfiesThisClaimAsSpecified]

def satisfactionRule (s : SettlementForCreditor) (f : JointCreditors) (other : String) (time : Tick) : Branch String :=
  emit "429-satisfaction-also-affects-other-creditor" [performanceSource] (f.group.key.debt ++ " · " ++ other)
    (s.kind.description ++ " gegenüber dem bezeichneten Gesamtgläubiger wirkt im nachgewiesenen Umfang auch für und gegen den anderen Gläubiger.")
    (s.affects f other time) s.operativeAt.value?

structure ForeignSetoff where
  target : DemandRef
  counterclaim : String
  againstCreditor : String
  opposingCreditor : String
  proponent : String
  atTime : Tick
  exclusivelyAgainstThatOtherCreditor : Evidence := .unknown
  deriving Repr

def ForeignSetoff.excluded (s : ForeignSetoff) (f : JointCreditors) : Guard := .all [
  f.scope s.atTime setoffScopeSource, f.group.pair s.againstCreditor s.opposingCreditor s.atTime setoffScopeSource,
  .check "Schuldner will die genau bezeichnete fremde Gegenforderung gegen den anderen Gesamtgläubiger einsetzen"
    (s.target == f.group.key && s.proponent == f.group.key.debtor && !s.counterclaim.isEmpty),
  fact setoffScopeSource "Die zur Aufrechnung gestellte Gegenforderung des Schuldners richtet sich nur gegen diesen anderen Gesamtgläubiger"
    s.exclusivelyAgainstThatOtherCreditor]

def foreignSetoffRule (s : ForeignSetoff) (f : JointCreditors) : Branch String :=
  emit "429-counterclaim-against-other-creditor-is-not-available-for-offset" [setoffScopeSource] s.counterclaim
    "Der Schuldner kann dem bezeichneten Gläubiger hier keine Gegenforderung entgegenhalten, die nur gegen einen anderen Gesamtgläubiger besteht."
    (s.excluded f) (some s.atTime)

structure SingleRemission where
  key : DemandRef
  declaringCreditor : String
  debtor : String
  event : Occurrence
  legallyValidReleaseForThisCreditor : Evidence := .unknown
  intentToExtinguishWholeRelation : Evidence := .unknown
  deriving Repr

def SingleRemission.affects (r : SingleRemission) (f : JointCreditors) (other : String) (time : Tick) : Guard := .all [
  f.scope r.event.atTime remissionSource,f.group.pair r.declaringCreditor other r.event.atTime remissionSource,
  .check "Erlassvertrag wurde vom Schuldner und dem bezeichneten Gesamtgläubiger über die gemeinsame Forderung geschlossen"
    (r.key == f.group.key && r.debtor == f.group.key.debtor && time ≤ f.group.asOf),
  r.event.observed time "Einschlägiger vereinbarter Erlass mit einem Gesamtgläubiger" [remissionSource],
  fact remissionSource "Zustandekommen und Wirksamkeit des Erlassvertrags für diesen Gesamtgläubiger sind gesondert geprüft"
    r.legallyValidReleaseForThisCreditor,
  fact remissionSource "Erlassvertragsparteien wollten das ganze Schuldverhältnis aufheben" r.intentToExtinguishWholeRelation]

def remissionRule (r : SingleRemission) (f : JointCreditors) (other : String) (time : Tick) : Branch String :=
  emit "429-general-remission-intent-also-applies-to-other-creditors" [remissionSource] (f.group.key.debt ++ " · " ++ other)
    "Der rechtlich nachgewiesene Erlass mit Aufhebungswillen für das ganze Verhältnis erfasst auch die Rechte dieses anderen Gesamtgläubigers."
    (r.affects f other time) (some r.event.atTime)

inductive PersonalKind where
  | cancellation | individualDefault | fault | impossibility | limitation | newLimitationStart
  | suspension | expirySuspension | finalJudgment | other (namedEffect : String)
  | creditorDefault | unification | satisfaction | remission | assignment
  deriving BEq, Repr

def PersonalKind.label : PersonalKind → String
  | .cancellation => "Kündigung" | .individualDefault => "einzelbezogener Verzug"
  | .fault => "Verschulden" | .impossibility => "Unmöglichkeit"
  | .limitation => "Verjährung" | .newLimitationStart => "Neubeginn der Verjährung"
  | .suspension => "Hemmung" | .expirySuspension => "Ablaufhemmung"
  | .finalJudgment => "rechtskräftiges Urteil" | .other label => label
  | .creditorDefault => "Gläubigerverzug" | .unification => "Vereinigung von Schuld und Forderung"
  | .satisfaction => "Befriedigung" | .remission => "Erlass" | .assignment => "Übertragung der Gläubigerforderung"

def PersonalKind.fallsUnderJointCreditorResidual : PersonalKind → Bool
  | .creditorDefault | .unification | .satisfaction | .remission | .assignment => false
  | .other label => !label.isEmpty
  | _ => true

structure PersonalFact where
  key : DemandRef
  creditor : String
  other : String
  event : Occurrence
  kind : PersonalKind
  solePersonalOccurrenceOfThisKind : Evidence := .unknown
  deriving Repr

def PersonalFact.scope (r : PersonalFact) (group : CreditorGroup) (time : Tick) (src : String) : Guard := .all [
  group.pair r.creditor r.other r.event.atTime src,
  .check "Persönlicher Vorgang betrifft die konkret bezeichnete gemeinschaftliche Schuld"
    (r.key == group.key && time ≤ group.asOf && !r.kind.label.isEmpty),
  r.event.observed time ("Konkreter Vorgang · " ++ r.kind.label) [src],
  fact src "Diese Tatsache ist in der Person genau des bezeichneten Gläubigers rechtlich eingetreten"
    r.solePersonalOccurrenceOfThisKind]

def PersonalFact.staysIndividual (r : PersonalFact) (f : JointCreditors) (time : Tick)
    (noMateriallyDifferentRelationship : Evidence) : Guard := .all [
  f.scope r.event.atTime personalSource, r.scope f.group time personalSource,
  .check "Kein besonders geregelter Gesamtgläubigertatbestand" r.kind.fallsUnderJointCreditorResidual,
  fact personalSource "Das rechtlich einzuordnende Schuldverhältnis bestimmt insoweit keine gruppenübergreifende Wirkung"
    noMateriallyDifferentRelationship]

def individualFactRule (r : PersonalFact) (f : JointCreditors) (time : Tick) (noOther : Evidence) : Branch String :=
  emit "429-personal-fact-limited-in-corresponding-application-of-425" [personalSource] (f.group.key.debt ++ " · " ++ r.creditor)
    (r.kind.label ++ " wirkt in der geprüften Konstellation nur für und gegen den hiervon persönlich betroffenen Gesamtgläubiger.")
    (r.staysIndividual f time noOther) (some r.event.atTime)

structure TransferOfOneCreditorsClaim where
  key : DemandRef
  transfer : AssignmentConsequences.Facts
  thatIndividualClaimForThisCommonPerformance : Evidence := .unknown
  deriving Repr

def TransferOfOneCreditorsClaim.otherRightUnaffected (r : TransferOfOneCreditorsClaim) (f : JointCreditors)
    (other : String) (time : Tick) : Guard :=
  r.transfer.atAcquisition transferSource fun transition => .all [
    f.scope transition transferSource, f.group.pair r.transfer.ref.former other transition transferSource,
    .check "Die Verfügung des bezeichneten Gesamtgläubigers betrifft genau dessen Forderung gegen diesen Schuldner"
      (r.key == f.group.key && r.transfer.ref.target.claim.debtor == f.group.key.debtor &&
       transition ≤ time && time ≤ f.group.asOf && time ≤ r.transfer.asOf),
    fact transferSource "Gerade der erworbene Forderungsumfang entspricht der individuellen Position dieses Gesamtgläubigers zur gemeinsamen Leistung"
      r.thatIndividualClaimForThisCommonPerformance]

def individualTransferRule (r : TransferOfOneCreditorsClaim) (f : JointCreditors) (other : String)
    (time : Tick) : Branch String :=
  emit "429-one-transfer-leaves-specific-other-creditor-right-untouched" [transferSource] (f.group.key.debt ++ " · " ++ other)
    "Der konkret wirksame Übergang der Forderung des übertragenden Gesamtgläubigers lässt das Recht des anderen Gesamtgläubigers unberührt."
    (r.otherRightUnaffected f other time) r.transfer.transferAt

inductive InteriorEntitlement where
  | noDifferentDetermination (legallyCleared : Evidence)
  | separatelyDetermined (reference : String) (atTime : Tick) (concerns : DemandRef)
      (established : Evidence) (noOtherMaterialDetermination : Evidence := .unknown)
  | unknown | disputed
  deriving Repr

structure EntitlementReview where
  creditors : JointCreditors
  first : String
  other : String
  assessedAt : Tick
  interior : InteriorEntitlement := .unknown
  deriving Repr

def EntitlementReview.otherwise (r : EntitlementReview) : Guard :=
  let src := allocationExceptionSource
  match r.interior with
  | .noDifferentDetermination e => .deny (fact src "Eine für dieses Innenverhältnis abweichende Bestimmung ist rechtlich ausgeschlossen" e)
  | .separatelyDetermined reference time concerns e complete => .any [
    .all [.check "Abweichende Bestimmung ist dieser Forderung und dem geprüften Zeitpunkt zugeordnet"
        (time == r.assessedAt && concerns == r.creditors.group.key && !reference.isEmpty),
      fact src ("Eine konkret bestimmte abweichende Regel ist für dieses Innenverhältnis einschlägig · " ++ reference) e],
    fact src "Weitere für dieses Innenverhältnis abweichende Bestimmungen kommen in Betracht" (absentEvidence complete)]
  | .unknown => gap src "Abweichende Entgeltzuteilung im Innenverhältnis"
  | .disputed => fact src "Innenberechtigung nach einer besonderen Bestimmung ist streitig" .disputed

def EntitlementReview.scoped (r : EntitlementReview) : Guard := .all [
  r.creditors.scope r.assessedAt equalSource,
  r.creditors.group.pair r.first r.other r.assessedAt equalSource]

def EntitlementReview.equal (r : EntitlementReview) : Guard := .all [r.scoped,.deny r.otherwise]

def EntitlementReview.quota (r : EntitlementReview) : Guard := .all [r.equal,r.creditors.group.closed equalSource]

def EntitlementReview.findings (r : EntitlementReview) : List (Branch String) :=
  let subject := r.creditors.group.key.debt ++ " · " ++ r.first ++ " / " ++ r.other
  let n := r.creditors.group.creditors.length
  let ratio := if n ≥ 2 then toString (mkRat 1 n) else "offen"
  [emit "430-equal-rights-among-joint-creditors" [equalSource] subject
     "Die bezeichneten Gesamtgläubiger sind im Innenverhältnis zu gleichen Anteilen berechtigt."
     r.equal (some r.assessedAt),
   emit "430-internal-entitlement-exactly-quantified" [equalSource] subject
     ("Der gleiche Anteil beträgt in der vollständig bezeichneten Gläubigergruppe " ++ ratio ++ ".")
     r.quota (some r.assessedAt),
   emit "430-different-determination-of-internal-entitlement" [allocationExceptionSource] subject
     "Die konkret geltende abweichende Bestimmung verdrängt die gesetzliche Gleichverteilung."
     (.all [r.scoped,r.otherwise]) (some r.assessedAt)]

structure IndivisibleDebtorRelation where
  id : String
  creditor : String
  debtors : List String
  content : String
  established : Occurrence
  asOf : Tick
  personsOweThisSamePerformance : Evidence := .unknown
  performanceIndivisible : Evidence := .unknown
  pinnedApplies : Evidence := .unknown
  rosterComplete : Evidence := .unknown
  deriving Repr

def IndivisibleDebtorRelation.jointLiability (r : IndivisibleDebtorRelation) : Guard := .all [
  .check "Mindestens zwei konkret bezeichnete Schuldner schulden dieselbe bezeichnete Leistung"
    (!r.id.isEmpty && !r.creditor.isEmpty && !r.content.isEmpty && r.debtors.eraseDups.length == r.debtors.length &&
     r.debtors.all (fun p => !p.isEmpty && p != r.creditor)),
  .any [.check "Mindestens zwei bezeichnete Personen gehören zur Schuldnerseite" (2 ≤ r.debtors.length),
    fact groupDebtorSource "Weitere Schuldner sind noch zu ermitteln" (absentEvidence r.rosterComplete)],
  r.established.observed r.asOf "Festgestellte Entstehung der mehreren gesetzlichen oder rechtsgeschäftlichen Forderungen" [groupDebtorSource],
  fact groupDebtorSource "Alle konkret bezeichneten Personen schulden gerade diese Leistung" r.personsOweThisSamePerformance,
  fact groupDebtorSource "Die Leistung ist im konkreten Schuldverhältnis rechtlich unteilbar" r.performanceIndivisible,
  fact groupDebtorSource "Geprüfte Rechtsfassung auf den Vorgang anwendbar" r.pinnedApplies]

def IndivisibleDebtorRelation.toJointDebt (r : IndivisibleDebtorRelation) : Option JointDebt :=
  if r.jointLiability.established then
    some {
      id := r.id, creditor := r.creditor, debtors := r.debtors, performance := r.content,
      began := r.established, asOf := r.asOf, pinnedApplies := r.pinnedApplies, rosterComplete := r.rosterComplete,
      eachLiableForWhole := .yes, creditorMayReceiveOnlyOnce := .yes }
  else none

def IndivisibleDebtorRelation.finding (r : IndivisibleDebtorRelation) : Branch String :=
  emit "431-multiple-debtors-are-jointly-liable-for-indivisible-performance" [groupDebtorSource] r.id
    "Die bezeichneten Schuldner der unteilbaren Leistung haften als Gesamtschuldner."
    r.jointLiability (some r.established.atTime)

structure CommonNonJointCreditors where
  group : CreditorGroup
  entitledToThisIndivisiblePerformance : Evidence := .unknown
  areNotJointCreditors : Evidence := .unknown
  deriving Repr

def CommonNonJointCreditors.scope (r : CommonNonJointCreditors) (time : Tick) (src : String) : Guard := .all [
  r.group.scope time src,
  fact src "Mehrere Gläubiger sind rechtlich an der konkret bezeichneten unteilbaren Leistung berechtigt"
    r.entitledToThisIndivisiblePerformance,
  fact src "Diese mehreren Gläubiger sind im konkreten Verhältnis keine Gesamtgläubiger"
    r.areNotJointCreditors]

structure CollectiveReceipt where
  key : DemandRef
  fromDebtor : String
  recipients : List String
  assessedAt : Tick
  legallyCollective : Evidence := .unknown
  deriving Repr

def CollectiveReceipt.permitted (p : CollectiveReceipt) (r : CommonNonJointCreditors) : Guard := .all [
  r.scope p.assessedAt jointReceiptSource,r.group.closed jointReceiptSource,
  .check "Die Leistung betrifft denselben Schuldner und richtet sich ohne Auslassung an alle bereits belegten Gläubiger"
    (p.key == r.group.key && p.fromDebtor == r.group.key.debtor && p.recipients.eraseDups.length == p.recipients.length &&
      r.group.creditors.all p.recipients.contains),
  .all (p.recipients.map (r.group.member · jointReceiptSource)),
  fact jointReceiptSource "Die bezeichnete Art der Leistung würde rechtlich an alle gemeinschaftlich erfolgen"
    p.legallyCollective]

def receiptRule (p : CollectiveReceipt) (r : CommonNonJointCreditors) : Branch String :=
  emit "432-debtor-may-perform-to-all-creditors-together" [jointReceiptSource] (r.group.key.debt ++ " · " ++ p.fromDebtor)
    "Die untersuchte Leistung ist gegenüber der vollständig belegten Gruppe aller Gläubiger gemeinschaftlich möglich."
    (p.permitted r) (some p.assessedAt)

structure CommonDemand where
  key : DemandRef
  byCreditor : String
  atTime : Tick
  seeksPerformanceForAllCreditors : Evidence := .unknown
  deriving Repr

def CommonDemand.power (d : CommonDemand) (f : CommonNonJointCreditors) : Guard := .all [
  f.scope d.atTime demandCommonSource,f.group.member d.byCreditor demandCommonSource,
  .check "Begehren betrifft die genau bezeichnete Leistung" (d.key == f.group.key),
  fact demandCommonSource "Dieser Gläubiger verlangt die Leistung ihrem Wirkungsumfang nach für alle gemeinsam"
    d.seeksPerformanceForAllCreditors]

def commonDemandRule (d : CommonDemand) (f : CommonNonJointCreditors) : Branch String :=
  emit "432-each-creditor-can-demand-performance-for-all" [demandCommonSource] (f.group.key.debt ++ " · " ++ d.byCreditor)
    "Der bezeichnete Gläubiger darf die unteilbare Leistung an alle Gläubiger gemeinsam verlangen."
    (d.power f) (some d.atTime)

structure CustodyQuestion where
  key : DemandRef
  byCreditor : String
  atTime : Tick
  thing : String
  thisIsTheSpecificOwedThing : Evidence := .unknown
  seeksSafekeepingForAllCreditors : Evidence := .unknown
  suitableForDeposit : Evidence := .unknown
  deriving Repr

def CustodyQuestion.request (q : CustodyQuestion) (f : CommonNonJointCreditors) (src : String) : Guard := .all [
  f.scope q.atTime src,f.group.member q.byCreditor src,
  .check "Hinterlegung oder Verwahrung betrifft die individualisierte geschuldete Sache"
    (q.key == f.group.key && !q.thing.isEmpty),
  fact src "Die maßgebliche Leistungspflicht betrifft diese geschuldete Sache" q.thisIsTheSpecificOwedThing,
  fact src "Die Hinterlegung oder Verwahrung wird für alle vorgenannten Gläubiger verlangt" q.seeksSafekeepingForAllCreditors]

def CustodyQuestion.canDemandDeposit (q : CustodyQuestion) (f : CommonNonJointCreditors) : Guard := .all [
  q.request f depositSource,fact depositSource "Sache eignet sich für Hinterlegung" q.suitableForDeposit]

def CustodyQuestion.canDemandCourtCustodian (q : CustodyQuestion) (f : CommonNonJointCreditors) : Guard := .all [
  q.request f custodySource,.deny (fact custodySource "Sache eignet sich für Hinterlegung" q.suitableForDeposit)]

def CustodyQuestion.findings (q : CustodyQuestion) (f : CommonNonJointCreditors) : List (Branch String) :=
  let subject := q.thing ++ " · " ++ q.byCreditor
  [emit "432-may-demand-deposit-for-all" [depositSource] subject
    "Der bezeichnete Gläubiger kann die Hinterlegung der geschuldeten Sache für alle Gläubiger verlangen."
    (q.canDemandDeposit f) (some q.atTime),
   emit "432-may-demand-delivery-to-court-appointed-custodian" [custodySource] subject
    "Der bezeichnete Gläubiger kann Ablieferung an einen gerichtlich zu bestellenden Verwahrer verlangen."
    (q.canDemandCourtCustodian f) (some q.atTime)]

def PersonalFact.noCrossEffect (r : PersonalFact) (f : CommonNonJointCreditors) (time : Tick)
    (fallsWithinResidualClause : Evidence) : Guard := .all [
  f.scope r.event.atTime personalCommonSource, r.scope f.group time personalCommonSource,
  fact personalCommonSource "Die einzelne persönliche Tatsache gehört zur hier geprüften Restregel des § 432 Absatz 2"
    fallsWithinResidualClause]

theorem suitabilityCannotLicenseBothCustodyRoutes (q : CustodyQuestion) (f : CommonNonJointCreditors) :
    ((q.canDemandDeposit f).established && (q.canDemandCourtCustodian f).established) = false := by
  cases h : q.suitableForDeposit <;>
    simp [CustodyQuestion.canDemandDeposit, CustodyQuestion.canDemandCourtCustodian, Guard.all,
      Guard.established, Guard.deny, Guard.fact, fact, h]

def commonPersonalRule (r : PersonalFact) (f : CommonNonJointCreditors) (time : Tick) (applies : Evidence) : Branch String :=
  emit "432-personal-fact-does-not-affect-other-creditors" [personalCommonSource] (f.group.key.debt ++ " · " ++ r.other)
    ("Die persönliche Tatsache " ++ r.kind.label ++ " wirkt weder für noch gegen den anderen Gläubiger.")
    (r.noCrossEffect f time applies) (some r.event.atTime)

namespace Examples

private def event (name : String) (t : Tick) : Occurrence := ⟨name,t,.yes⟩
private def debt : DemandRef := ⟨"Forderung H","Leif","Herausgabe des bezeichneten Instruments"⟩
private def group : CreditorGroup := ⟨debt,["Iris","Marie","Keno"],event "Forderung begründet" 12,94,.yes,.yes,.yes⟩
private def joint : JointCreditors := ⟨group,.yes,.yes⟩
private def common : CommonNonJointCreditors := ⟨group,.yes,.yes⟩
private def suit : CreditorAction := ⟨debt,"Marie","Verfahren K",event "Klage zugestellt" 39,.yes,.unknown⟩

private def otherDebt := {debt with debt := "Fremde weitere Forderung"}
private def delayed : CreditorDelay := ⟨debt,"Marie",event "Belegter Annahmeverzug" 42,.yes⟩
private def merged : Unification := ⟨debt,"Marie",event "Schuldübernahme und Vereinigung" 45,.yes,.yes⟩
private def paidBy (kind : SettlementKind) : SettlementForCreditor :=
  ⟨debt,"Marie",event "Konkrete Befriedigung" 51,.found 51,kind,.whole,.yes⟩
private def offset : ForeignSetoff := ⟨debt,"Erstattungsforderung nur gegen Iris","Iris","Marie","Leif",54,.yes⟩
private def waived : SingleRemission := ⟨debt,"Iris","Leif",event "Erlassvertrag" 58,.yes,.yes⟩
private def personal : PersonalFact := ⟨debt,"Marie","Iris",event "Rechtskraft des Einzelurteils" 63,.finalJudgment,.yes⟩

private def sourceClaim : ClaimReleaseAndAssignment.PartRef :=
  ⟨⟨"Forderung H · Maries Forderungsposition","Schuldgrund H","Leif","Marie"⟩,.whole⟩
private def version : ClaimReleaseAndAssignment.ClaimFrame := ⟨sourceClaim,94,.yes,.yes⟩
private def disposition : ClaimReleaseAndAssignment.Agreement :=
  ⟨"Abtretung A","Marie","Mio",sourceClaim,event "Abtretung" 52,.yes,.yes⟩
private def ordinaryAssignment : ClaimReleaseAndAssignment.Assignment := {
  claim := version
  agreement := disposition
  creditor := ⟨sourceClaim,"Marie",52,.yes⟩
  life := .existing (event "Maries Forderung begründet" 12) .yes
  dischargeHistory := .none .yes
  content := some ⟨sourceClaim,"Mio","Marie",52,.no⟩
  exclusion := .ruledOut .yes
  commercial := ⟨none,.yes⟩
  document := ⟨none,.yes⟩
  attachment := some ⟨sourceClaim,"Abtretung A",52,.ordinaryProperty,.yes⟩ }
private def actualTransfer : TransferOfOneCreditorsClaim := ⟨debt,⟨ordinaryAssignment,.ordinary .yes⟩,.yes⟩
private def normalEntitlement : EntitlementReview := ⟨joint,"Iris","Marie",57,.noDifferentDetermination .yes⟩
private def incompleteEntitlement := {normalEntitlement with creditors := {joint with group := {group with rosterComplete := .unknown}}}
private def allocated : EntitlementReview := {normalEntitlement with
  interior := .separatelyDetermined "Wirksame besondere Verteilungsabrede I" 57 debt .yes }
private def lateAllocation : EntitlementReview := {normalEntitlement with
  interior := .separatelyDetermined "Beleg nur für spätere Verteilung" 61 debt .yes }

private def indivisibleDebt : IndivisibleDebtorRelation := ⟨"Verbindlichkeit W","Zoe",["Eva","Ansgar"],
  "Herausgabe genau dieses Gemäldes",event "Aus einem Gesetz gemeinsam geschuldet" 23,94,.yes,.yes,.yes,.yes⟩
private def receivedByAll : CollectiveReceipt := ⟨debt,"Leif",["Keno","Marie","Iris"],70,.yes⟩
private def onlyOne : CollectiveReceipt := {receivedByAll with recipients := ["Marie"]}
private def wantedForAll : CommonDemand := ⟨debt,"Marie",72,.yes⟩
private def depositable : CustodyQuestion := ⟨debt,"Marie",76,"Instrument H",.yes,.yes,.yes⟩
private def notDepositable := {depositable with suitableForDeposit := .no}

private def isOpen (g : Guard) : Bool := !g.established && !g.established false

theorem choiceRetainedWhenAnotherCreditorSuesForSamePerformance :
    (joint.canChoose "Iris" 50).established = true ∧ (suit.despite joint "Iris" 50).established = true ∧
    (suit.despite joint "Iris" 37).established false = true ∧
    (suit.despite joint "Iris" 39).established = false ∧
    isOpen (suit.despite joint "Iris" 39) = true ∧
    (({suit with key := otherDebt} : CreditorAction).despite joint "Iris" 50).established false = true ∧
    (({suit with validLitigationForPerformanceAgainstThisDebtor := .unknown} : CreditorAction).despite joint "Iris" 50).established = false ∧
    (joint.canChoose "Unbeteiligte Person" 50).established false = true ∧
    (({joint with eachHasFullDemand := .no} : JointCreditors).canChoose "Iris" 50).established false = true := by decide

theorem individualCreditorDefaultAndMergerRequireDifferentActualEvents :
    (delayed.affects joint "Iris" 65).established = true ∧
    (delayed.affects joint "Marie" 65).established false = true ∧
    (delayed.affects joint "Iris" 40).established false = true ∧
    isOpen (({delayed with legallyEffectiveDefaultForPerformance := .unknown} : CreditorDelay).affects joint "Iris" 65) = true ∧
    (merged.affects joint "Iris" 50).established = true ∧
    (merged.affects joint "Iris" 40).established false = true ∧
    (({merged with key := otherDebt} : Unification).affects joint "Iris" 50).established false = true ∧
    (({merged with holdsPersonalDebtorPositionForThisClaim := .no} : Unification).affects joint "Iris" 50).established false = true := by decide

theorem analogueOfSection422PreservesActualDischargeAndIndividualSetoffLimit :
    ((paidBy .performance).affects joint "Iris" 60).established = true ∧
    ((paidBy .inLieu).affects joint "Iris" 60).established = true ∧
    ((paidBy .deposit).affects joint "Iris" 60).established = true ∧
    ((paidBy .setoff).affects joint "Iris" 60).established = true ∧
    ((paidBy .setoff).affects joint "Iris" 49).established false = true ∧
    isOpen ((({paidBy .deposit with extent := .unknown} : SettlementForCreditor).affects joint "Iris" 60)) = true ∧
    (offset.excluded joint).established = true ∧
    (({offset with opposingCreditor := "Iris"} : ForeignSetoff).excluded joint).established false = true := by decide

theorem remissionNeedsCommonIntentAndSection425LeavesSpecialEffectsOutside :
    (waived.affects joint "Marie" 69).established = true ∧
    (({waived with intentToExtinguishWholeRelation := .no} : SingleRemission).affects joint "Marie" 69).established false = true ∧
    isOpen (({waived with intentToExtinguishWholeRelation := .unknown} : SingleRemission).affects joint "Marie" 69) = true ∧
    (personal.staysIndividual joint 69 .yes).established = true ∧
    (personal.staysIndividual joint 69 .no).established false = true ∧
    (({personal with kind := .creditorDefault} : PersonalFact).staysIndividual joint 69 .yes).established false = true ∧
    (({personal with kind := .unification} : PersonalFact).staysIndividual joint 69 .yes).established false = true := by decide

theorem actualAssignmentLeavesTheOtherCreditorOnlyInTheCorrectRelationship :
    (actualTransfer.otherRightUnaffected joint "Iris" 70).established = true ∧
    (actualTransfer.otherRightUnaffected joint "Marie" 70).established false = true ∧
    (actualTransfer.otherRightUnaffected joint "Iris" 49).established false = true ∧
    (({actualTransfer with key := otherDebt} : TransferOfOneCreditorsClaim).otherRightUnaffected joint "Iris" 70).established false = true ∧
    isOpen (({actualTransfer with thatIndividualClaimForThisCommonPerformance := .unknown}
      : TransferOfOneCreditorsClaim).otherRightUnaffected joint "Iris" 70) = true := by decide

theorem equalEntitlementDoesNotInventCompleteListOrOverlookDifferentAllocation :
    normalEntitlement.equal.established = true ∧ normalEntitlement.quota.established = true ∧
    incompleteEntitlement.equal.established = true ∧ isOpen incompleteEntitlement.quota = true ∧
    allocated.otherwise.established = true ∧ allocated.equal.established false = true ∧
    isOpen lateAllocation.equal = true ∧
    isOpen (({normalEntitlement with interior := .unknown} : EntitlementReview).equal) = true := by decide

theorem indivisiblePerformanceEstablishesJointDebtorsForTheSameObligation :
    indivisibleDebt.jointLiability.established = true ∧
    (indivisibleDebt.toJointDebt.any (fun j => (j.scope 32 groupDebtorSource).established)) = true ∧
    ({indivisibleDebt with performanceIndivisible := .no} : IndivisibleDebtorRelation).jointLiability.established false = true ∧
    isOpen (({indivisibleDebt with performanceIndivisible := .unknown} : IndivisibleDebtorRelation).jointLiability) = true ∧
    ({indivisibleDebt with personsOweThisSamePerformance := .no} : IndivisibleDebtorRelation).jointLiability.established false = true := by decide

theorem nonJointCreditorsRequireCommonReceiptButPermitIndividualDemandForAll :
    (receivedByAll.permitted common).established = true ∧
    (onlyOne.permitted common).established false = true ∧
    isOpen (receivedByAll.permitted {common with group := {group with rosterComplete := .unknown}}) = true ∧
    (wantedForAll.power common).established = true ∧
    (({wantedForAll with seeksPerformanceForAllCreditors := .no} : CommonDemand).power common).established false = true ∧
    (wantedForAll.power {common with areNotJointCreditors := .no}).established false = true ∧
    (personal.noCrossEffect common 79 .yes).established = true := by decide

theorem judicialCustodyAndDepositSeparateSuitabilityAndNeverPresumeIt :
    (depositable.canDemandDeposit common).established = true ∧ (depositable.canDemandCourtCustodian common).established false = true ∧
    (notDepositable.canDemandDeposit common).established false = true ∧ (notDepositable.canDemandCourtCustodian common).established = true ∧
    isOpen (({depositable with suitableForDeposit := .unknown} : CustodyQuestion).canDemandDeposit common) = true ∧
    isOpen (({depositable with suitableForDeposit := .unknown} : CustodyQuestion).canDemandCourtCustodian common) = true ∧
    (({depositable with seeksSafekeepingForAllCreditors := .no} : CustodyQuestion).canDemandDeposit common).established false = true := by decide

private def demo (id description : String) (findings : List (Branch String)) : PackageCase :=
  ⟨"MC-" ++ id,description,findings,some group.asOf,[],[]⟩

private def choiceCase (id description : String) (recipient : String) (time : Tick)
    (a : Option CreditorAction := none) (f : JointCreditors := joint) : PackageCase :=
  demo id description (choiceRules f recipient time a)
private def settlementCase (id description : String) (s : SettlementForCreditor) (time : Tick := 60) : PackageCase :=
  demo id description [satisfactionRule s joint "Iris" time]
private def interiorCase (id description : String) (r : EntitlementReview) : PackageCase := demo id description r.findings
private def debtorCase (id description : String) (r : IndivisibleDebtorRelation) : PackageCase := demo id description [r.finding]

def cases : List PackageCase := [
  choiceCase "WAHL-GESAMTGLAEUBIGER" "Leif kann die Leistung an die ausgewählte belegte Gesamtgläubigerin bewirken." "Iris" 50,
  choiceCase "WAHL-TROTZ-KLAGE" "Marie hat die konkrete Leistungsklage bei t39 rechtlich erhoben. Leif kann danach Iris auswählen." "Iris" 50 (some suit),
  choiceCase "WAHL-VOR-KLAGE" "Die Leistungsklage ist erst für t39, die untersuchte Wahl schon für t37 festgestellt." "Iris" 37 (some suit),
  choiceCase "WAHL-FREMDE-KLAGE" "Die festgestellte Klage betrifft eine andere Forderung." "Iris" 50 (some {suit with key := otherDebt}),
  choiceCase "WAHL-EINGEREICHT-NOCH-NICHT-ERHOBEN" "Gerichtlicher Eingang liegt vor. Die rechtlich maßgebliche Klageerhebung fehlt als Beleg." "Iris" 50
    (some {suit with validLitigationForPerformanceAgainstThisDebtor := .unknown}),
  choiceCase "WAHL-GESAMTGLAEUBIGERSCHAFT-FEHLT" "Die bezeichnete Person kann nach der Außenrechtsprüfung nur einen eigenen Teil verlangen." "Iris" 50 none {joint with eachHasFullDemand := .no},
  demo "VERZUG-WIRKT-GEGEN-ANDERE" "Marie gerät im geprüften Schuldverhältnis in Annahmeverzug. Der Eintritt wirkt auch gegen Iris." [creditorDelayRule delayed joint "Iris" 65],
  demo "VERZUG-NACH-BEWERTUNG" "Verzugseintritt t42 liegt nach dem konkreten historischen Prüfpunkt t40." [creditorDelayRule delayed joint "Iris" 40],
  demo "VERZUG-GEGENSTAND-OFFEN" "Ein Angebot liegt vor. Ob es den Annahmeverzug im gemeinsamen Verhältnis auslöst, bleibt offen." [creditorDelayRule {delayed with legallyEffectiveDefaultForPerformance := .unknown} joint "Iris" 65],
  demo "VEREINIGUNG-IM-GEPRUEFTEN-UMFANG" "Bei t45 gelangt dieselbe Schuld in die Person von Marie und vereinigt sich im geprüften Umfang mit ihrer Forderung." [mergerRule merged joint "Iris" 50],
  demo "VEREINIGUNG-ANDERE-SCHULD" "Maries neue Schuld betrifft einen anderen Anspruch." [mergerRule {merged with key := otherDebt} joint "Iris" 50],
  demo "VEREINIGUNG-NUR-HAFTUNG-OFFEN" "Ob Marie auch persönlich dieselbe Schuld übernommen hat, ist unbekannt." [mergerRule {merged with holdsPersonalDebtorPositionForThisClaim := .unknown} joint "Iris" 50],
  settlementCase "BEFRIEDIGUNG-ERFUELLUNG" "Leif bewirkt die geschuldete Leistung wirksam an Marie." (paidBy .performance),
  settlementCase "BEFRIEDIGUNG-AN-ERFUELLUNGS-STATT" "Marie nimmt die bezeichnete andere Leistung an Erfüllungs statt an." (paidBy .inLieu),
  settlementCase "BEFRIEDIGUNG-HINTERLEGUNG" "Die rechtlich wirksame Hinterlegung ist im geprüften Umfang nachgewiesen." (paidBy .deposit),
  settlementCase "BEFRIEDIGUNG-AUFRECHNUNG" "Die wirksame Aufrechnung gegenüber Marie und ihr rechtlicher Wirkungsbeginn sind nachgewiesen." {paidBy .setoff with operativeAt := .found 43},
  settlementCase "BEFRIEDIGUNG-UMFANG-OFFEN" "Zur bezeichneten Hinterlegung fehlen Nachweise über den rechtlich wirksamen Umfang." {paidBy .deposit with extent := .unknown},
  demo "AUFRECHNUNG-NUR-GEGEN-ANDERE" "Leifs Gegenforderung richtet sich nur gegen Iris. Er will sie gegenüber Marie zur Aufrechnung verwenden." [foreignSetoffRule offset joint],
  demo "AUFRECHNUNG-MIT-RICHTIGER-PERSON" "Für denselben Gläubiger auf beiden Seiten sperrt der hier untersuchte Fremdgegenforderungszweig nicht." [foreignSetoffRule {offset with opposingCreditor := "Iris"} joint],
  demo "ERLASS-GANZES-SCHULDVERHAELTNIS" "Erlassvertrag zwischen Leif und Iris soll nach belegtem Willen das ganze Schuldverhältnis aufheben." [remissionRule waived joint "Marie" 69],
  demo "ERLASS-NUR-IM-EINZELVERHAELTNIS" "Der konkrete Erlass soll nach den Vertragsparteien nur für Iris gelten." [remissionRule {waived with intentToExtinguishWholeRelation := .no} joint "Marie" 69],
  demo "ERLASS-UMFANG-OFFEN" "Der Wille zum Erlass des ganzen Schuldverhältnisses bleibt offen." [remissionRule {waived with intentToExtinguishWholeRelation := .unknown} joint "Marie" 69],
  demo "URTEIL-WIRKT-INDIVIDUELL" "Das rechtskräftige Urteil betrifft nur die Beziehung Maries zum Schuldner." [individualFactRule personal joint 69 .yes],
  demo "PERSONALREGEL-DECKT-VERZUG-NICHT" "Eine konkret erfasste Annahmeverzugsfrage wird nicht im allgemeinen Einzelwirkungspfad geprüft." [individualFactRule {personal with kind := .creditorDefault} joint 69 .yes],
  demo "INDIVIDUALWIRKUNG-ABWEICHENDE-REGEL" "Das Schuldverhältnis enthält im untersuchten Ausschnitt eine weiterreichende Bestimmung für den belegten persönlichen Vorgang." [individualFactRule personal joint 69 .no],
  demo "ABTRETUNG-RECHT-DER-ANDEREN" "Die konkret wirksame Abtretung Maries auf Mio ändert Iris' eigenes Recht nicht." [individualTransferRule actualTransfer joint "Iris" 70],
  demo "ABTRETUNG-VORHER-BEWERTET" "Bei t49 ist die tatsächliche Abtretung t52 noch nicht eingetreten." [individualTransferRule actualTransfer joint "Iris" 49],
  demo "ABTRETUNG-OBJEKT-FREMD" "Die vorgelegte Abtretungsakte gehört in ein anderes Forderungsverhältnis." [individualTransferRule {actualTransfer with key := otherDebt} joint "Iris" 70],
  demo "ABTRETUNG-ZUORDNUNG-OFFEN" "Die Übereinstimmung der erworbenen Einzelposition mit der Gesamtleistung ist offen." [individualTransferRule {actualTransfer with thatIndividualClaimForThisCommonPerformance := .unknown} joint "Iris" 70],
  interiorCase "INTERNE-GLEICHBERECHTIGUNG" "In der vollständigen Gläubigergruppe ohne besondere Regel gilt die Gleichverteilung." normalEntitlement,
  interiorCase "INTERNE-GLEICHHEIT-LISTE-OFFEN" "Weitere Mitglieder sind ungewiss. Die Gleichheit der beiden belegten Gesamtgläubiger bleibt nachweisbar." incompleteEntitlement,
  interiorCase "INTERNE-SONDERBESTIMMUNG" "Eine abweichende Bestimmung zum Innenverhältnis ist konkret geprüft." allocated,
  interiorCase "INTERNE-SPAETERE-SONDERBESTIMMUNG" "Der Befund zu einer späteren Bestimmung beantwortet die geprüfte frühere Frage nicht." lateAllocation,
  debtorCase "SCHULDNER-UNTEILBAR" "Zwei belegte Schuldner schulden dieselbe unteilbare Sache kraft Gesetzes." indivisibleDebt,
  debtorCase "SCHULDNER-TEILBAR" "Die geschuldete Leistung ist nach Prüfakte rechtlich teilbar." {indivisibleDebt with performanceIndivisible := .no},
  debtorCase "SCHULDNER-TEILBARKEIT-OFFEN" "Rechtlich einschlägige Teilbarkeit der konkret geschuldeten Leistung ist offen." {indivisibleDebt with performanceIndivisible := .unknown},
  demo "LEISTUNG-AN-ALLE" "Leif kann die geschuldete, unteilbare Leistung an sämtliche genau bestimmten Mitberechtigten gemeinschaftlich bewirken." [receiptRule receivedByAll common],
  demo "LEISTUNG-AN-EINEN" "Eine einzelne Gläubigerin soll die Leistung für sich erhalten, obwohl daneben weitere gemeinsam Berechtigte feststehen." [receiptRule onlyOne common],
  demo "LEISTUNG-EMPFANGSGRUPPE-OFFEN" "Nur ein Teil der rechtlichen Gläubigergruppe ist sicher bestimmt. Die konkrete Empfängerliste bleibt offen."
    [receiptRule receivedByAll {common with group := {group with rosterComplete := .unknown}}],
  demo "KLAGE-ALLER-LEISTUNG" "Marie allein darf Leistung zugunsten aller gemeinsam verlangen." [commonDemandRule wantedForAll common],
  demo "KLAGE-EIGENER-EMPFANG" "Die bezeichnete Gläubigerin verlangt die gemeinsame Leistung nur für ihren eigenen Empfang." [commonDemandRule {wantedForAll with seeksPerformanceForAllCreditors := .no} common],
  demo "KLAGE-TATSAECHLICH-GESAMTGLAEUBIGER" "Bei belegter Gesamtgläubigerschaft greift das Modell der ausschließlich gemeinschaftlichen Leistung nicht." [commonDemandRule wantedForAll {common with areNotJointCreditors := .no}],
  demo "SACHE-HINTERLEGUNGSFAEHIG" "Marie verlangt Hinterlegung einer konkret hinterlegungsfähigen Sache für alle Gläubiger." (depositable.findings common),
  demo "SACHE-NUR-VERWAHRER" "Das geschuldete Instrument ist nach Prüfung ungeeignet für Hinterlegung. Gerichtlich zu bestellender Verwahrer ist der einschlägige Weg." (notDepositable.findings common),
  demo "SACHE-EIGNUNG-OFFEN" "Ob Hinterlegung der bezeichneten Sache möglich ist, ist ungeklärt." (({depositable with suitableForDeposit := .unknown} : CustodyQuestion).findings common),
  demo "PERSOENLICHE-TATSACHE-WIRKT-KEINEM-ANDEREN" "Persönlicher Urteilseintritt für Marie im sonstigen Ausschnitt des § 432 Abs. 2." [commonPersonalRule personal common 79 .yes],
  demo "PERSOENLICHE-TATSACHE-RESTREGEL-OFFEN" "Die rechtliche Erfassung als sonstige persönliche Tatsache ist hier offen." [commonPersonalRule personal common 79 .unknown] ]

end Examples

def package : Package where
  id := "multiple-creditors-and-indivisible-performance"
  title := "Gesamtgläubigerschaft und unteilbare Leistung bei mehreren Beteiligten"
  cases := Examples.cases

end GermanLegalLean.BGB.MultipleCreditorsAndIndivisiblePerformance
