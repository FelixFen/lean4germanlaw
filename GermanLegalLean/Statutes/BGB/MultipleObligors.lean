import GermanLegalLean.Statutes.BGB.SetOff
import GermanLegalLean.Statutes.BGB.ClaimReleaseAndAssignment
import GermanLegalLean.Statutes.BGB.CreditorDefault

namespace GermanLegalLean.BGB.MultipleObligors

open Obligations (Datum)
open PerformanceBreach (Occurrence)
open Std.Internal (Rat mkRat)

abbrev sharesDebtorSource := "bgb.420.1.equal-debtor-shares-of-divisible-performance-in-doubt"
abbrev sharesCreditorSource := "bgb.420.1.equal-creditor-shares-of-divisible-performance-in-doubt"
abbrev definitionSource := "bgb.421.1.whole-performance-from-each-obligor-once"
abbrev electionSource := "bgb.421.1.creditor-may-choose-full-or-partial-demand"
abbrev persistenceSource := "bgb.421.2.all-debtors-remain-obliged-until-whole-performance"
abbrev performanceSource := "bgb.422.1.1.satisfaction-by-one-debtor-affects-all"
abbrev substitutionSource := "bgb.422.1.2.effect-of-performance-in-lieu"
abbrev depositSource := "bgb.422.1.2.effect-of-deposit"
abbrev setOffSource := "bgb.422.1.2.effect-of-set-off"
abbrev foreignClaimSource := "bgb.422.2.1.other-debtor-may-not-use-counterclaim"
abbrev releaseSource := "bgb.423.1.joint-effect-requires-contractual-intent-to-release-entire-obligation"
abbrev delaySource := "bgb.424.1.creditor-default-affects-all-joint-debtors"
abbrev personalSource := "bgb.425.1.1.other-events-affect-only-debtor-involved"
abbrev agreementSource := "bgb.425.1.1.different-effect-established-by-the-obligation"
abbrev circumstancesSource := "bgb.425.2.1.specified-personal-events"

private def gap (message : String) (source : String) : Guard := .fact message .unknown [source]

private def rosterIdentity (people : List String) (source : String) : Guard :=
  if people.eraseDups.length != people.length then
    .fact "Dieselbe Person ist im Teilnehmerverzeichnis mehrfach aufgeführt" .disputed [source]
  else .check "Die erfassten Personen sind jeweils bezeichnet" (people.all (fun p => !p.isEmpty))

private def atLeastTwo (people : List String) (closed : Evidence) (source : String) : Guard :=
  if people.eraseDups.length ≥ 2 then .check "Mindestens zwei bezeichnete Personen gehören zur geprüften Seite" true
  else .fact "Mindestens zwei rechtlich einschlägige Personen sind geprüft"
    (match closed with | .yes => .no | .disputed => .disputed | _ => .unknown) [source]

structure JointDebt where
  id : String
  creditor : String
  debtors : List String
  performance : String
  began : Occurrence
  asOf : Tick
  pinnedApplies : Evidence := .unknown
  rosterComplete : Evidence := .unknown
  eachLiableForWhole : Evidence := .unknown
  creditorMayReceiveOnlyOnce : Evidence := .unknown
  deriving Repr

def JointDebt.closedRoster (f : JointDebt) (src : String) : Guard :=
  .fact "Alle Gesamtschuldner der bezeichneten Verbindlichkeit sind erfasst"
    (if f.rosterComplete == .no then .unknown else f.rosterComplete) [src]

def JointDebt.member (f : JointDebt) (person src : String) : Guard := .all [
  rosterIdentity f.debtors src,
  if f.debtors.contains person then .check "Die bezeichnete Person ist ausdrücklich als Schuldner in dieser Position erfasst" true
  else if f.rosterComplete == .yes then .bottom
  else .fact "Zugehörigkeit der Person zu den Gesamtschuldnern ist offen"
    (if f.rosterComplete == .disputed then .disputed else .unknown) [src]]

def JointDebt.scope (f : JointDebt) (atTime : Tick) (src : String) : Guard := .all [
  rosterIdentity f.debtors src, atLeastTwo f.debtors f.rosterComplete src,
  .check "Verbindlichkeit, bestimmte Leistung und ein Gläubiger sind zugeordnet"
    (!f.id.isEmpty && !f.creditor.isEmpty && !f.performance.isEmpty && !f.debtors.contains f.creditor),
  if atTime ≤ f.asOf then .top else gap "Die zeitlich zugeordnete Schuldnerakte muss bis zum Prüfzeitpunkt reichen" src,
  f.began.observed atTime "Entstehung der konkreten Verbindlichkeit" [src],
  .fact "Diese gesetzliche Fassung ist auf die gemeinsame Verbindlichkeit anwendbar" f.pinnedApplies [src],
  .fact "Jeder der bezeichneten Schuldner schuldet die ganze Leistung" f.eachLiableForWhole [definitionSource],
  .fact "Der Gläubiger ist berechtigt, die bezeichnete Leistung insgesamt nur einmal zu erhalten"
    f.creditorMayReceiveOnlyOnce [definitionSource]]

inductive Side where
  | debtors | creditors
  deriving BEq, Repr

def Side.source : Side → String
  | .debtors => sharesDebtorSource
  | .creditors => sharesCreditorSource

structure SeveralShares where
  obligation : String
  side : Side
  participants : List String
  asOf : Tick
  divisiblePerformance : Evidence := .unknown
  exactlyTheseParticipants : Evidence := .unknown
  presumptionOfEqualSharesApplicable : Evidence := .unknown
  pinnedApplies : Evidence := .unknown
  deriving Repr

def SeveralShares.scope (f : SeveralShares) : Guard :=
  let src := f.side.source
  .all [rosterIdentity f.participants src, atLeastTwo f.participants f.exactlyTheseParticipants src,
    .check "Die gemeinsame teilbare Leistung ist als eigene Verbindlichkeit bezeichnet" !f.obligation.isEmpty,
    .fact "Gemeinsam geschuldete oder zu fordernde Leistung ist rechtlich teilbar" f.divisiblePerformance [src],
    .fact "Die für die Teilung maßgebliche Liste ist vollständig festgestellt"
      (if f.exactlyTheseParticipants == .no then .unknown else f.exactlyTheseParticipants) [src],
    .fact "Für diese Verbindlichkeit ist im Zweifel eine Teilung ohne abweichende Anteilszuordnung anzuwenden"
      f.presumptionOfEqualSharesApplicable [src],
    .fact "Der gepinnte § 420 ist für diese Frage anwendbar" f.pinnedApplies [src]]

def SeveralShares.share (f : SeveralShares) (actor : String) : Option Rat :=
  if f.scope.established && f.participants.contains actor then
    some (mkRat 1 f.participants.length)
  else none

private def emit (id text subject : String) (refs : List String) (gate : Guard)
    (time : Option Tick := none) : Branch String :=
  ⟨id,refs,subject,text,gate,if gate.established then time else none⟩

def SeveralShares.finding (f : SeveralShares) (actor : String) : Branch String :=
  let src := f.side.source
  let text := match f.share actor with
    | some share => s!"Der ausdrücklich geprüfte Anteil dieser Person an der teilbaren Leistung beträgt {share}."
    | none => "Die Gleichverteilung der teilbaren Leistung bleibt für diese Person zu prüfen."
  let participant := if f.participants.contains actor then .top
    else if f.exactlyTheseParticipants == .yes then .bottom
    else gap "Die konkrete Person ist dieser Seite und Leistung noch zuzuordnen" src
  emit "420-equal-share-under-the-qualifying-presumption" text (f.obligation ++ " · " ++ actor) [src]
    (.all [f.scope,participant]) (some f.asOf)

inductive Extent where
  | whole
  | part (quantity : Nat) (unit : String)
  | unknown | disputed
  deriving BEq, Repr

def Extent.checked (e : Extent) (src : String) : Guard :=
  match e with
  | .whole => .top
  | .part n unit => .check "Ein positiver Teilumfang der Verbindlichkeit ist mit Einheit ausgewiesen" (n > 0 && !unit.isEmpty)
  | .unknown => gap "Der tatsächlich erlöschende Umfang dieser Verbindlichkeit ist offen" src
  | .disputed => .fact "Der tatsächlich erlöschende Umfang dieser Verbindlichkeit ist streitig" .disputed [src]

inductive SatisfactionKind where
  | performance | inLieu | deposit | setOff
  deriving BEq, Repr

def SatisfactionKind.source : SatisfactionKind → String
  | .performance => performanceSource | .inLieu => substitutionSource | .deposit => depositSource | .setOff => setOffSource

structure Satisfaction where
  debt : String
  id : String
  creditor : String
  payingDebtor : String
  event : Occurrence
  legalEffectAt : Datum Tick
  kind : SatisfactionKind
  scopeOfDischarge : Extent
  legallyEffectsDischargeInThisExtent : Evidence := .unknown
  deriving Repr

def Satisfaction.qualified (s : Satisfaction) (f : JointDebt) (t : Tick) : Guard :=
  let src := s.kind.source
  .all [f.scope t src,
    .check "Der Tilgungsvorgang ist dem richtigen Gläubiger und genau dieser Gesamtschuld zugeordnet"
      (s.debt == f.id && s.creditor == f.creditor && !s.id.isEmpty),
    f.member s.payingDebtor src,
    s.event.observed t "Die beurteilte Leistung, Ersatzleistung, Hinterlegung oder Aufrechnung ist tatsächlich bewirkt" [src],
    s.legalEffectAt.checked "Rechtlich maßgeblicher Wirkungsbeginn des tatsächlichen Vorgangs" [src] (fun effect =>
      .check "Wirkungsbeginn liegt während der Verbindlichkeit und spätestens beim festgestellten Vollzug"
        (f.began.atTime ≤ effect && effect ≤ s.event.atTime)),
    s.scopeOfDischarge.checked src,
    .fact "Dieser tatsächlich nachgewiesene Vorgang bewirkt im bezifferten oder gesamten Umfang das Erlöschen"
      s.legallyEffectsDischargeInThisExtent [src]]

def Satisfaction.forOther (s : Satisfaction) (f : JointDebt) (member : String) (t : Tick) : Branch String :=
  let src := s.kind.source
  let described := match s.scopeOfDischarge with
    | .whole => "Der festgestellte Tilgungsvorgang befreit auch diesen Gesamtschuldner im ganzen Umfang."
    | .part n unit => s!"Der festgestellte Tilgungsvorgang befreit auch diesen Gesamtschuldner in Höhe von {n} {unit}."
    | _ => "Eine Befreiungswirkung für diesen Gesamtschuldner ist im konkreten Umfang zu prüfen."
  emit "422-satisfaction-effective-for-other-joint-debtor" described (f.id ++ " · " ++ member) [src]
    (.all [s.qualified f t,f.member member src,.check "Die geprüfte Person ist ein anderer Gesamtschuldner" (member != s.payingDebtor)])
    s.legalEffectAt.value?

def Satisfaction.ofSetOff (f : JointDebt) (offset : SetOff.Facts) : Option Satisfaction := do
  let result ← offset.discharge?
  let legalAct ← offset.notice
  if offset.asOf ≤ f.asOf && result.claims.passive.obligation == f.id &&
      result.claims.passive.item == f.performance && result.claims.passive.creditor == f.creditor &&
      (f.member result.claims.passive.debtor setOffSource).established then
    some ⟨f.id,legalAct.id,f.creditor,result.claims.passive.debtor,legalAct.operativeAt,
      .found result.deemedAt,.setOff,.part result.units result.unit,.yes⟩
  else none

structure OutstandingAssessment where
  debt : String
  performance : String
  atTime : Tick
  performanceRemainsOwed : Evidence := .unknown
  deriving Repr

structure Dossier where
  debt : JointDebt
  reviewedAt : Tick
  ledger : List Satisfaction
  complete : Evidence := .unknown
  totalAmount : Datum Nat := .unknown
  unit : String := ""
  creditedPartsAreDisjoint : Evidence := .unknown
  assessment : Option OutstandingAssessment := none
  deriving Repr

def Dossier.extinguishedByWholeEvent (d : Dossier) : Guard := .any
  (d.ledger.map (fun entry => .all [
    .check "Dieser Vorgang erfasst die ganze Verbindlichkeit" (entry.scopeOfDischarge == .whole),
    entry.qualified d.debt d.reviewedAt]))

private def Dossier.coverage (d : Dossier) : Guard :=
  let ids := d.ledger.map (·.id)
  .all ([.fact "Alle für die verbleibende Leistung maßgeblichen Vorgänge bis zur Bewertung sind erfasst"
      (if d.complete == .no then .unknown else d.complete) [persistenceSource],
    if ids.eraseDups.length != ids.length then
      .fact "Ein identischer Tilgungsvorgang ist mehrfach im Tilgungsverzeichnis erfasst" .disputed [persistenceSource]
    else .top,
    .fact "Bezeichnete, bereits eingerechnete Teilwirkungen betreffen getrennte Leistungsanteile"
      d.creditedPartsAreDisjoint [persistenceSource]] ++
    d.ledger.map (fun entry => .all [entry.qualified d.debt d.reviewedAt,
      match entry.scopeOfDischarge with
      | .part _ unit => .check "Die erloschenen Teilbeträge sind in derselben rechtlich vergleichbaren Einheit bezeichnet"
          (!d.unit.isEmpty && unit == d.unit)
      | .whole => .bottom
      | .unknown => gap "Bezifferung des konkreten erloschenen Anteils" persistenceSource
      | .disputed => .fact "Bezifferung des konkreten erloschenen Anteils ist streitig" .disputed [persistenceSource]]))

private def Dossier.quantifiedBalance (d : Dossier) : Datum Nat :=
  let coverage := d.coverage
  if coverage.established then
    match d.totalAmount with
    | .found total =>
      let parts := d.ledger.filterMap (fun entry => match entry.scopeOfDischarge with
        | .part quantity _ => some quantity
        | _ => none)
      let satisfied := parts.sum
      if total == 0 || satisfied > total then .disputed else .found (total - satisfied)
    | _ => .unknown
  else if coverage.gaps.any (·.evidence == .disputed) then .disputed else .unknown

def Dossier.remainingAmount? (d : Dossier) : Option Nat := d.quantifiedBalance.value?

def Dossier.outstanding (d : Dossier) : Guard :=
  let calculated : Evidence := match d.quantifiedBalance with
    | .disputed => .disputed
    | .found remainder => if remainder > 0 then .yes else .no
    | .unknown => if d.extinguishedByWholeEvent.established then .no else .unknown
  let assessed : Evidence := match d.assessment with
    | some a =>
      if a.debt == d.debt.id && a.performance == d.debt.performance && a.atTime == d.reviewedAt then
        a.performanceRemainsOwed
      else .unknown
    | none => .unknown
  let src := persistenceSource
  .all [d.debt.scope d.reviewedAt src,
    match calculated,assessed with
    | .disputed,_ => .fact "Bezifferte Gesamtschuld und Belege zur Tilgung ergeben eine widersprüchliche Restakte" .disputed [src]
    | .yes,.no | .no,.yes =>
      .fact "Tilgungsakte und gesonderter Rechtsbefund zur Restleistung widersprechen sich" .disputed [src]
    | _,.disputed => .fact "Gesonderter Rechtsbefund über die verbleibende Leistung ist streitig" .disputed [src]
    | _,.yes => .fact "Für genau diese Leistung ist zum Bewertungszeitpunkt ein offener Umfang rechtlich festgestellt" .yes [src]
    | _,.no => .fact "Für genau diese Leistung ist zum Bewertungszeitpunkt kein offener Umfang rechtlich festgestellt" .no [src]
    | .yes,.unknown => .check "Von der konkret bezifferten Leistung bleibt ein Teil ausstehend" true
    | .no,.unknown => .check "Die bezeichnete Leistung ist vollständig bewirkt" false
    | _,_ => gap "Ob und in welchem Umfang die Leistung zu diesem Zeitpunkt noch aussteht, ist zu ermitteln" src]

structure Demand where
  selectedDebtor : String
  amount : Extent
  properExtentForThisDemand : Evidence := .unknown
  deriving Repr

def Dossier.demand (d : Dossier) (selected : Demand) : Guard :=
  let src := electionSource
  .all [d.outstanding,d.debt.member selected.selectedDebtor src, selected.amount.checked src,
    .fact "Die vom ausgewählten Schuldner verlangte ganze oder teilweise Leistung betrifft nur die ausgewiesene Restschuld"
      selected.properExtentForThisDemand [src],
    match selected.amount,d.remainingAmount? with
    | .part n unit,some r => .check "Teilweises Verlangen betrifft dieselbe Einheit und überschreitet den festgestellten Rest nicht"
        (unit == d.unit && n ≤ r)
    | _,_ => .top]

def Dossier.findings (d : Dossier) (selected : Demand) : List (Branch String) :=
  [emit "421-joint-debt-whole-performance-owed-once"
      "Die Voraussetzungen einer Gesamtschuld sind für die bezeichnete einmal zu empfangende Leistung belegt."
      d.debt.id [definitionSource] (d.debt.scope d.reviewedAt definitionSource) (some d.debt.began.atTime),
   emit "421-creditor-may-demand-full-or-partial-performance-from-selected-debtor"
      "Der Gläubiger kann von dem ausgewählten Schuldner die bezeichnete verbleibende Leistung ganz oder zu einem Teil verlangen."
      (d.debt.id ++ " · " ++ selected.selectedDebtor) [electionSource,persistenceSource] (d.demand selected) (some d.reviewedAt),
   emit "421-debtors-remain-bound-while-a-portion-is-outstanding"
      "Solange die ganze Leistung noch aussteht, bleiben alle Gesamtschuldner für die bezeichnete Restleistung verpflichtet."
      d.debt.id [persistenceSource] d.outstanding (some d.reviewedAt)]

structure Counterclaim where
  debt : String
  claim : String
  debtor : String
  holder : String
  invokingDebtor : String
  assertedAt : Tick
  heldByDesignatedPartyExclusively : Evidence := .unknown
  deriving Repr

def Counterclaim.forbidden (c : Counterclaim) (d : JointDebt) : Guard := .all [
  d.scope c.assertedAt foreignClaimSource,
  .check "Gegenforderung gehört in ihrem konkreten Umfang dem anderen Gesamtschuldner und richtet sich gegen den gemeinsamen Gläubiger"
    (c.debt == d.id && !c.claim.isEmpty && c.debtor == d.creditor && c.holder != c.invokingDebtor),
  d.member c.holder foreignClaimSource, d.member c.invokingDebtor foreignClaimSource,
  .fact "Die bezeichnete Gegenforderung steht dem Mitschuldner allein zu" c.heldByDesignatedPartyExclusively [foreignClaimSource]]

def Counterclaim.finding (c : Counterclaim) (d : JointDebt) : Branch String :=
  emit "422-counterclaim-of-another-debtor-cannot-be-used"
    "Diese Gegenforderung eines anderen Gesamtschuldners kann der bezeichnete Mitschuldner nicht aufrechnen."
    (d.id ++ " · " ++ c.invokingDebtor) [foreignClaimSource] (c.forbidden d) (some c.assertedAt)

structure JointRelease where
  release : ClaimReleaseAndAssignment.Release
  partiesIntendedToReleaseWholeObligation : Evidence := .unknown
  deriving Repr

def JointRelease.allDebtorsDischarged (r : JointRelease) (f : JointDebt) (t : Tick) : Guard :=
  let event := r.release.agreement.concluded
  .all [f.scope t releaseSource, f.member r.release.claim.claim.debtor releaseSource,
    .check "Die Erlassvereinbarung betrifft dieselbe Schuld und den Gläubiger dieser Gesamtschuld"
      (r.release.claim.claim.id == f.id && r.release.agreement.left == f.creditor && event.atTime ≤ t &&
        r.release.claim.portion.share == .whole),
    r.release.discharge false,
    .fact "Beide Vertragsparteien wollten auf dieser Grundlage die gesamte gemeinsame Schuld aufheben"
      r.partiesIntendedToReleaseWholeObligation [releaseSource]]

def JointRelease.finding (r : JointRelease) (f : JointDebt) (t : Tick) : Branch String :=
  emit "423-release-operates-for-all-on-mutual-intent"
    "Der konkret abgeschlossene Erlass hebt die gesamte gemeinsame Schuld auch für die übrigen Gesamtschuldner auf."
    f.id [releaseSource] (r.allDebtorsDischarged f t) (some r.release.agreement.concluded.atTime)

inductive DelayProof where
  | legallyAssessed (inCreditorDefault : Evidence)
  | fromCreditorDefault (case : CreditorDefault.Facts)
  | unknown | disputed
  deriving Repr

structure JointCreditorDefault where
  forDebt : String
  debtor : String
  creditor : String
  atTime : Tick
  proof : DelayProof := .unknown
  deriving Repr

def JointCreditorDefault.applies (r : JointCreditorDefault) (f : JointDebt) (other : String) : Guard :=
  let src := delaySource
  .all [f.scope r.atTime src, f.member r.debtor src, f.member other src,
    .check "Annahmeverzug betrifft denselben Gläubiger, dieselbe Leistung und einen von dem bei der Wirkung geprüften Schuldner verschiedenen Mitschuldner"
      (r.forDebt == f.id && r.creditor == f.creditor && r.debtor != other),
    match r.proof with
    | .legallyAssessed e => .fact "Der Gläubiger ist bei dieser Leistung gegenüber dem bezeichneten Gesamtschuldner im Annahmeverzug" e [src]
    | .fromCreditorDefault case =>
      if case.key.obligation == f.id && case.key.item == f.performance && case.key.creditor == f.creditor &&
          case.key.debtor == r.debtor && r.atTime ≤ case.asOf && case.asOf ≤ f.asOf then case.activeGuard r.atTime
      else gap "Die Herkunftsakte des Annahmeverzugs passt zum Gegenstand und Zeitbezug dieser Gesamtschuld" src
    | .unknown => gap "Annahmeverzug des Gläubigers gegenüber dem ersten Gesamtschuldner" src
    | .disputed => .fact "Annahmeverzug gegenüber dem ersten Gesamtschuldner ist streitig" .disputed [src]]

def JointCreditorDefault.finding (r : JointCreditorDefault) (f : JointDebt) (other : String) : Branch String :=
  emit "424-creditor-default-toward-one-debtor-affects-others"
    "Der belegte Annahmeverzug des gemeinsamen Gläubigers wirkt auch gegenüber diesem weiteren Gesamtschuldner."
    (f.id ++ " · " ++ other) [delaySource] (r.applies f other) (some r.atTime)

inductive PersonalEventKind where
  | termination | debtorDefault | fault | impossibilityInPerson
  | limitation | restartingLimitation | suspendingLimitation | postponedExpiry
  | merger | finalJudgment
  | other (description : String) (outsideSections422To424 : Evidence)
  deriving Repr

def PersonalEventKind.description : PersonalEventKind → String
  | .termination => "Kündigung"
  | .debtorDefault => "Schuldnerverzug"
  | .fault => "Verschulden"
  | .impossibilityInPerson => "Unmöglichkeit in der Person des Gesamtschuldners"
  | .limitation => "Verjährung"
  | .restartingLimitation => "Neubeginn der Verjährung"
  | .suspendingLimitation => "Hemmung der Verjährung"
  | .postponedExpiry => "Ablaufhemmung der Verjährung"
  | .merger => "Vereinigung der Forderung mit der Schuld"
  | .finalJudgment => "Rechtskräftiges Urteil"
  | .other description _ => description

inductive IndividualEffect where
  | ordinaryRule (otherCollectiveEffectRuledOut : Evidence)
  | differentUnderThisObligation (source : String) (scopeEstablished : Evidence)
  | unclear | disputed
  deriving Repr

structure PersonalEvent where
  debt : String
  id : String
  person : String
  time : Occurrence
  kind : PersonalEventKind
  realAndLegallyQualified : Evidence := .unknown
  reach : IndividualEffect := .unclear
  deriving Repr

def PersonalEvent.scope (e : PersonalEvent) (f : JointDebt) : Guard := .all [
  f.scope e.time.atTime personalSource, f.member e.person personalSource,
  .check "Die festgestellte Tatsache ist genau der Verbindlichkeit und diesem Schuldner zugeordnet"
    (e.debt == f.id && !e.id.isEmpty),
  e.time.observed f.asOf ("Tatsächlich eingetretenes Ereignis. " ++ e.kind.description) [personalSource],
  .fact "Die bezeichnete Tatsache ist im konkreten Umfang rechtlich eingeordnet" e.realAndLegallyQualified [personalSource],
  match e.kind with
  | .other description outside => .all [
    .check "Die sonstige Tatsache ist bezeichnet" !description.isEmpty,
    .fact "Für diese Tatsache greifen die besonderen Wirkungsregeln der §§ 422 bis 424 nicht" outside [personalSource]]
  | _ => .top]

def PersonalEvent.onlyPerson (e : PersonalEvent) (f : JointDebt) : Guard := .all [
  e.scope f,
  match e.reach with
  | .ordinaryRule e => .fact "Aus der konkreten Verbindlichkeit ergibt sich kein abweichender Wirkungsumfang"
      (if e == .no then .unknown else e) [personalSource]
  | .differentUnderThisObligation source .yes =>
    .deny (.fact ("Abweichender Wirkungsumfang aus der bezeichneten Verbindlichkeit · " ++ source)
      (if source.isEmpty then .unknown else .yes) [agreementSource])
  | .differentUnderThisObligation _ .disputed | .disputed =>
    .fact "Abweichung der Regel über Einzelwirkung ist streitig" .disputed [agreementSource]
  | _ => gap "Eine mögliche Abweichung für diese Tatsache und diese Verbindlichkeit ist noch zu prüfen" agreementSource]

def PersonalEvent.findings (e : PersonalEvent) (f : JointDebt) : List (Branch String) :=
  let chosen := match e.reach with
    | .differentUnderThisObligation source evidence => .all [
      .check "Die Rechtsgrundlage der abweichenden Wirkung ist bezeichnet" !source.isEmpty,
      .fact ("Abweichender Wirkungsumfang dieses Ereignisses ist für diese Schuld bestimmt · " ++ source)
        evidence [agreementSource]]
    | .ordinaryRule .yes => .bottom
    | .disputed => .fact "Eine Abweichung im konkreten Schuldverhältnis ist streitig" .disputed [agreementSource]
    | _ => gap "Abweichende Regel des konkreten Schuldverhältnisses" agreementSource
  let srcs := match e.kind with | .other .. => [personalSource] | _ => [personalSource,circumstancesSource]
  [emit "425-event-affects-only-the-person-in-whose-sphere-it-occurred"
    (e.kind.description ++ " wirkt für und gegen die konkret bezeichnete Person innerhalb der Gesamtschuld.")
    (f.id ++ " · " ++ e.person) srcs (e.onlyPerson f) (some e.time.atTime),
   emit "425-different-scope-requires-concrete-legal-basis"
     "Ein abweichender Wirkungsumfang ist für genau diese Tatsache aus dem Schuldverhältnis festgestellt."
     f.id [agreementSource] (.all [e.scope f,chosen]) (some e.time.atTime)]

namespace Examples

private def event (name : String) (t : Tick) : Occurrence := ⟨name,t,.yes⟩
private def debts : SeveralShares :=
  ⟨"Teilbare Umlage U",.debtors,["Ira","Kim","Lea"],80,.yes,.yes,.yes,.yes⟩
private def shared : SeveralShares := {debts with side := .creditors}

private def debt : JointDebt := ⟨"Gesamtschuld G","Gläubiger Milo",["Ira","Kim","Lea"],"Geldzahlung",
  event "Gesamtschuld begründet" 10,100,.yes,.yes,.yes,.yes⟩
private def paidBy (who : String) (id : String) (t : Tick) (extent : Extent)
    (mode : SatisfactionKind := .performance) : Satisfaction :=
  ⟨debt.id,id,debt.creditor,who,event id t,.found t,mode,extent,.yes⟩
private def first := paidBy "Ira" "Erste Zahlung" 33 (.part 38 "EUR")
private def last := paidBy "Lea" "Restzahlung" 62 (.part 62 "EUR")
private def entirely := paidBy "Ira" "Einmalige Volllieferung" 41 .whole
private def lieu := paidBy "Ira" "Hingabe an Erfüllungs statt" 41 .whole .inLieu
private def deposited := paidBy "Ira" "Öffentliche Hinterlegung mit Tilgungswirkung" 41 .whole .deposit

private def balance (ledger : List Satisfaction) (complete : Evidence := .yes) : Dossier :=
  ⟨debt,82,ledger,complete,.found 100,"EUR",.yes,none⟩
private def due := balance [first]
private def discharged := balance [first,last]
private def creditorChoice : Demand := ⟨"Kim",.part 47 "EUR",.yes⟩
private def beyondRemaining : Demand := ⟨"Kim",.part 63 "EUR",.yes⟩
private def noPresence : Demand := ⟨"Fremde Person",.part 47 "EUR",.yes⟩

private def pair : SetOff.Claims :=
  ⟨⟨"Erstattungsanspruch K","Andere Leistung","Erstattung",debt.creditor,"Ira"⟩,
    ⟨debt.id,debt.performance,"Gesamtschuld G","Ira",debt.creditor⟩⟩
private def position (t : Tick) : SetOff.Position := ⟨pair,t,.yes,.yes,.yes,.yes,.yes,.no,.no,.yes⟩
private def offset : SetOff.Facts :=
  ⟨"Aufrechnung mit Gesamtschuld","Genau bezeichnete Verrechnung",position 51,89,.yes,
    some ⟨pair,"Erklärung bei t51","Ira",debt.creditor,event "Abgabe t49" 49,event "Zugang t51" 51,
      .yes,.yes,.unconditionalWithoutTime .yes⟩,
    some ⟨position 17,.yes⟩,some ⟨pair,51,"EUR",.found 26,.found 100,.yes,.yes⟩⟩
private def actOffset := Satisfaction.ofSetOff debt offset
private def foreignCounterclaim : Counterclaim := ⟨debt.id,"Erstattungsanspruch K",debt.creditor,"Ira","Kim",61,.yes⟩

private def releaseClaim : ClaimReleaseAndAssignment.ClaimRef :=
  ⟨debt.id,"Vereinbarte Schuldursache", "Ira",debt.creditor⟩
private def releasePart : ClaimReleaseAndAssignment.PartRef := ⟨releaseClaim,.whole⟩
private def actualRelease : ClaimReleaseAndAssignment.Release := ⟨⟨releasePart,debt.asOf,.yes,.yes⟩,
  ⟨"Erlass E",debt.creditor,"Ira",releasePart,event "Bindender Erlass" 43,.yes,.yes⟩,
  ⟨releasePart,debt.creditor,43,.yes⟩,.waiver .yes,.yes⟩
private def broadlyReleased : JointRelease := ⟨actualRelease,.yes⟩

private def delayed : JointCreditorDefault :=
  ⟨debt.id,"Ira",debt.creditor,52,.legallyAssessed .yes⟩
private def personal (kind : PersonalEventKind) : PersonalEvent :=
  ⟨debt.id,"Vorgang A","Kim",event "Persönlicher Vorgang" 57,kind,.yes,.ordinaryRule .yes⟩
private def merger := personal .merger
private def limitation := personal .limitation
private def clauseExtends : PersonalEvent := {limitation with
  reach := .differentUnderThisObligation "Im Fall belegte gemeinsame Wirkung der Klausel G" .yes }
private def otherUnclassified := personal (.other "Sondervorgang X" .unknown)

private def sculpture : JointDebt := {debt with id := "Gesamtschuld S",performance := "Lieferung der bestimmten Skulptur"}
private def nonQuantified : Dossier where
  debt := sculpture
  reviewedAt := 82
  ledger := []
  assessment := some ⟨sculpture.id,sculpture.performance,82,.yes⟩
private def sculptureDemand : Demand := ⟨"Kim",.whole,.yes⟩
private def opposedByPayment : Dossier := {nonQuantified with
  ledger := [{entirely with debt := sculpture.id}]}
private def overbooked : Dossier := {balance [first,paidBy "Kim" "Zweite Zahlung" 68 (.part 80 "EUR")] with
  assessment := some ⟨debt.id,debt.performance,82,.yes⟩}

theorem uncertaintyRuleGivesEqualSharesOnlyForDivisiblePerformanceAndTheIdentifiedRoster :
    debts.share "Kim" = some (mkRat 1 3) ∧ shared.share "Ira" = some (mkRat 1 3) ∧
    debts.share "Andere Person" = none ∧
    ({debts with divisiblePerformance := .no}).share "Kim" = none ∧
    ({debts with exactlyTheseParticipants := .unknown}).scope.established false = false ∧
    ({debts with presumptionOfEqualSharesApplicable := .no}).share "Kim" = none := by decide

theorem aSingleCommonDebtRemainsOnlyInTheProvedOutstandingExtent :
    (due.debt.scope 82 definitionSource).established = true ∧ due.remainingAmount? = some 62 ∧
    (due.demand creditorChoice).established = true ∧ (due.demand beyondRemaining).established false = true ∧
    (due.demand noPresence).established false = true ∧ discharged.remainingAmount? = some 0 ∧
    discharged.outstanding.established false = true ∧
    (balance [first] .unknown).outstanding.established false = false := by decide

theorem anUnquantifiedOutstandingPerformanceCanBeProvedWithoutInventingAnAmount :
    nonQuantified.remainingAmount? = none ∧ (nonQuantified.demand sculptureDemand).established = true ∧
    (({nonQuantified with reviewedAt := 83} : Dossier).demand sculptureDemand).established = false ∧
    opposedByPayment.outstanding.established = false ∧
    opposedByPayment.outstanding.established false = false ∧
    overbooked.outstanding.established = false ∧
    overbooked.outstanding.established false = false ∧
    (overbooked.outstanding.gaps.any (·.evidence == .disputed)) = true ∧
    (overbooked.demand creditorChoice).established = false := by decide

theorem eachKindOfSatisfactionCanAffectOtherDebtorsWithinItsOwnExtent :
    (first.forOther debt "Kim" 82).supported = true ∧
    (entirely.forOther debt "Lea" 82).supported = true ∧
    (lieu.forOther debt "Kim" 82).supported = true ∧
    (deposited.forOther debt "Lea" 82).supported = true ∧
    (balance [entirely] .unknown).outstanding.established false = true ∧
    (actOffset.bind (fun a => (a.forOther debt "Kim" 82).eventAt)) = some 17 ∧
    (actOffset.map (·.scopeOfDischarge) == some (.part 26 "EUR")) = true ∧
    (first.forOther debt "Andere Person" 82).supported = false ∧
    (foreignCounterclaim.forbidden debt).established = true ∧
    (({foreignCounterclaim with invokingDebtor := "Ira"} : Counterclaim).forbidden debt).established false = true := by decide

theorem releaseAndCreditorDefaultSpreadOnlyOnTheSourcedLegalBasis :
    (broadlyReleased.allDebtorsDischarged debt 82).established = true ∧
    (({broadlyReleased with partiesIntendedToReleaseWholeObligation := .unknown} : JointRelease).allDebtorsDischarged debt 82).established false = false ∧
    (({broadlyReleased with partiesIntendedToReleaseWholeObligation := .no} : JointRelease).allDebtorsDischarged debt 82).established false = true ∧
    (delayed.applies debt "Kim").established = true ∧
    (({delayed with forDebt := "Andere Verbindlichkeit"} : JointCreditorDefault).applies debt "Kim").established false = true := by decide

theorem theIndividualDefaultAndTheSpecificLegalDepartureRemainSeparate :
    (limitation.onlyPerson debt).established = true ∧ (merger.onlyPerson debt).established = true ∧
    ((personal .finalJudgment).onlyPerson debt).established = true ∧
    (clauseExtends.onlyPerson debt).established false = true ∧
    (otherUnclassified.onlyPerson debt).established false = false ∧
    (({limitation with person := "Anderer Schuldner"} : PersonalEvent).onlyPerson debt).established false = true := by decide

private def demo (id description : String) (findings : List (Branch String)) : PackageCase :=
  { id := "mehrere-schuldner-" ++ id,description,findings,asOf := some 82 }

def cases : List PackageCase := [
  demo "gleiche-schuldneranteile" "Ira, Kim und Lea schulden nach rechtlich geprüfter Zweifelsregel eine teilbare Leistung zu gleichen Anteilen." [debts.finding "Kim"],
  demo "gleiche-glaeubigeranteile" "Drei gemeinsam berechtigte Gläubiger haben im Zweifel je ein Drittel einer teilbaren Leistung zu fordern." [shared.finding "Ira"],
  demo "teilbarkeit-widerlegt" "Die konkret geschuldete Leistung ist rechtlich unteilbar." [({debts with divisiblePerformance := .no} : SeveralShares).finding "Kim"],
  demo "roster-offen" "Es sind drei Personen bekannt. Die vollständige Beteiligtenzahl bleibt ungeklärt." [({debts with exactlyTheseParticipants := .unknown} : SeveralShares).finding "Kim"],
  demo "teilzahlung-rest-und-schuldnerwahl" "Ira hat 38 EUR einer Gesamtschuld von 100 EUR bezahlt. Milo verlangt von Kim 47 EUR." (due.findings creditorChoice ++ [first.forOther debt "Kim" 82]),
  demo "verlangen-uebersteigt-rest" "Von 100 EUR sind 62 EUR offen. Milo fordert 63 EUR vom bezeichneten Gesamtschuldner." (due.findings beyondRemaining),
  demo "ausstehender-rest-mangels-vollstaendigkeit-offen" "Eine Teilzahlung ist belegt. Weitere rechtlich wirksame Tilgungsvorgänge sind unvollständig ermittelt." ((balance [first] .unknown).findings creditorChoice),
  demo "zwei-teilzahlungen-decken-ganze-leistung" "Ira und Lea haben den geschuldeten Gesamtbetrag in zwei rechtlich getrennten Teilzahlungen bewirkt." (discharged.findings creditorChoice),
  demo "nicht-bezifferbare-leistung-steht-aus" "Die drei Schuldner schulden dieselbe Skulptur. Ein gesonderter Rechtsbefund belegt, dass die Lieferung noch aussteht."
    (nonQuantified.findings sculptureDemand),
  demo "vorgaben-zur-gesamttilgung-widersprechen-sich" "Die Akte belegt sowohl die vollständige Lieferung der Skulptur als auch, dass dieselbe Lieferung noch bewirkt werden muss."
    (opposedByPayment.findings sculptureDemand),
  demo "bezifferte-tilgung-uebersteigt-gesamtschuld" "Zwei getrennte Zahlungen werden trotz einer Gesamtschuld von 100 EUR mit 118 EUR als Tilgung angerechnet. Zugleich wird eine Restleistung behauptet."
    (overbooked.findings creditorChoice),
  demo "vollstaendige-leistung-durch-einen" "Ein Gesamtschuldner bewirkt die ganze geschuldete Leistung." ((balance [entirely] .unknown).findings creditorChoice ++ [entirely.forOther debt "Lea" 82]),
  demo "hingabe-an-erfuellungs-statt" "Eine rechtswirksame Hingabe an Erfüllungs statt ist von Ira im ganzen Umfang bewirkt." [lieu.forOther debt "Kim" 82],
  demo "hinterlegung-befreit-mitschuldner" "Die konkret zugeordnete Hinterlegung hat für Ira rechtlich dieselbe Tilgungswirkung wie die ganze Leistung." [deposited.forOther debt "Lea" 82],
  demo "aufrechnung-zugeordneter-rueckbezogener-teilumfang" "Iras wirksame Aufrechnung erfasst 26 EUR der bezeichneten Gesamtschuld und wirkt auf t17 zurück."
    ((actOffset.toList.map (fun payment => payment.forOther debt "Kim" 82)) ++ (balance actOffset.toList).findings creditorChoice),
  demo "gegenforderung-gehoert-allein-mitschuldner" "Kim möchte eine gegen Milo bestehende, allein Ira zustehende Gegenforderung aufrechnen." [foreignCounterclaim.finding debt],
  demo "erlass-mit-gesamtaufhebungswillen" "Milo und Ira vereinbaren einen Erlass. Der gemeinsame Wille zur vollständigen Aufhebung der Gesamtschuld ist belegt."
    [broadlyReleased.finding debt 82],
  demo "erlass-ohne-beleg-gesamtaufhebungswille" "Der Erlass zwischen Milo und Ira ist belegt. Ob beide auch Kim und Lea befreien wollten, bleibt offen."
    [({broadlyReleased with partiesIntendedToReleaseWholeObligation := .unknown} : JointRelease).finding debt 82],
  demo "annahmeverzug-gegenueber-einem-schuldner" "Milo ist bei der bestimmten Gesamtschuld Ira gegenüber in Annahmeverzug. Die Wirkung für Kim ist zu prüfen." [delayed.finding debt "Kim"],
  demo "annahmeverzug-anderer-anspruch" "Der festgestellte Annahmeverzug stammt aus einer von dieser Gesamtschuld verschiedenen Verbindlichkeit."
    [({delayed with forDebt := "Fremdes Schuldverhältnis"} : JointCreditorDefault).finding debt "Kim"],
  demo "persoenliche-umstaende-bei-gesamtschuld" "Ausschließlich Kim betreffende Ereignisse sind jeweils im dafür maßgeblichen Umfang rechtlich festgestellt."
    ([.termination,.debtorDefault,.fault,.impossibilityInPerson,.limitation,.restartingLimitation,.suspendingLimitation,
      .postponedExpiry,.merger,.finalJudgment].flatMap (fun kind => (personal kind).findings debt)),
  demo "abweichung-aus-konkreter-verbindlichkeit" "Eine gesonderte Rechtsregel der Verbindlichkeit erfasst über Kim hinaus den betreffenden Wirkungsumfang." (clauseExtends.findings debt),
  demo "sonstige-tatsache-mit-offener-reichweite" "Der Sachverhalt lässt offen, ob eine besondere Wirkungsregel der §§ 422 bis 424 die bezeichnete Tatsache betrifft." (otherUnclassified.findings debt)]

end Examples

def package : Package := ⟨"multiple-obligors","Teilbare Leistungen und Gesamtschuld",Examples.cases⟩

end GermanLegalLean.BGB.MultipleObligors
