import GermanLegalLean.Statutes.BGB.ClaimReleaseAndAssignment
import GermanLegalLean.Statutes.BGB.SetOff

namespace GermanLegalLean.BGB.AssignmentDebtorProtection

open ClaimReleaseAndAssignment (Assignment ClaimFrame PartRef)
open PerformanceBreach (Occurrence)
open Obligations (Datum)

abbrev setOffSource := "bgb.406.1.set-off-against-new-creditor"
abbrev knowledgeAtPurchaseSource := "bgb.406.1.knowledge-when-counterclaim-acquired"
abbrev laterMaturitySource := "bgb.406.1.counterclaim-due-after-learning-and-after-assigned-claim"
abbrev performanceSource := "bgb.407.1.1.effect-of-performing-to-former-creditor"
abbrev transactionSource := "bgb.407.1.1.effect-of-a-transaction-with-former-creditor"
abbrev knownActionSource := "bgb.407.1.1.knowledge-at-performance-or-transaction"
abbrev judgmentSource := "bgb.407.2.1.final-judgment-against-former-creditor"
abbrev knownSuitSource := "bgb.407.2.1.knowledge-when-litigation-pending"
abbrev repeatedSource := "bgb.408.1.1.protection-on-subsequent-assignment"
abbrev courtSource := "bgb.408.2.1.protection-on-subsequent-court-transfer"
abbrev legalAcknowledgmentSource := "bgb.408.2.1.protection-on-subsequent-acknowledgment-of-legal-transfer"

private def gap (message : String) (source : String) : Guard := .fact message .unknown [source]

structure TransferKey where
  claim : PartRef
  id : String
  fromCreditor : String
  toCreditor : String
  deriving BEq, Repr

def TransferKey.debtor (k : TransferKey) : String := k.claim.claim.debtor

structure LegalTransition where
  claim : ClaimFrame
  key : TransferKey
  boundary : Occurrence
  statutoryBasis : String
  legalSuccessionAtThisTime : Evidence := .unknown
  deriving Repr

structure CorrespondingAttribution where
  claim : ClaimFrame
  key : TransferKey
  boundary : Occurrence
  statutoryReference : String
  legallyComparableCreditorPositions : Evidence := .unknown
  deriving Repr

/-- Vertraglicher Erwerb und ein für die entsprechende Anwendung
    eigenständig belegter gesetzlicher Forderungsübergang sowie die gesetzlich angeordnete
    entsprechende Anwendung auf die Zuordnung zu einer Vermögensmasse. -/
inductive Transfer where
  | contract (assignment : Assignment) (boundary : Occurrence)
  | byLaw (record : LegalTransition)
  | byAttribution (record : CorrespondingAttribution)
  deriving Repr

def Transfer.key : Transfer → TransferKey
  | .contract a _ => ⟨a.claim.portion,a.agreement.id,a.agreement.left,a.agreement.right⟩
  | .byLaw r => r.key
  | .byAttribution r => r.key

def Transfer.frame : Transfer → ClaimFrame
  | .contract a _ => a.claim
  | .byLaw r => r.claim
  | .byAttribution r => r.claim

def Transfer.boundary : Transfer → Occurrence
  | .contract _ t => t
  | .byLaw r => r.boundary
  | .byAttribution r => r.boundary

def Transfer.wording (f : Transfer) (ordinary attribution : String) : String :=
  match f with | .byAttribution _ => attribution | _ => ordinary

def Transfer.scope (f : Transfer) (source : String) : Guard :=
  .all [f.boundary.observed f.frame.asOf (f.wording "Wirksamer Gläubigerwechsel" "Rechtliche Zuordnung zur Vermögensmasse") [source],
    match f with
    | .contract a t => .all [a.effective,
      .check "Der Übergang betrifft genau die wirksam abgetretene Forderung mit belegtem Übergangszeitpunkt"
        (a.life.transferTick a.agreement == some t.atTime)]
    | .byLaw r => .all [
      r.claim.scope source,
      .check "Gesetzlicher Übergang benennt Rechtsgrund, dieselbe Forderung und die beteiligten Gläubiger"
        (r.claim.portion == r.key.claim && !r.statutoryBasis.isEmpty && !r.key.id.isEmpty &&
          !r.key.fromCreditor.isEmpty && !r.key.toCreditor.isEmpty && r.key.fromCreditor != r.key.toCreditor),
      .fact ("Genau dieser gesetzliche Forderungsübergang ist samt der einschlägigen Anwendungsfrage festgestellt · " ++
        r.statutoryBasis) r.legalSuccessionAtThisTime [source]]
    | .byAttribution r => .all [
      r.claim.scope source,
      .check "Entsprechende Anwendung benennt Verweis, Forderung und die vergleichbaren Beteiligten"
        (r.claim.portion == r.key.claim && !r.statutoryReference.isEmpty && !r.key.id.isEmpty &&
          !r.key.fromCreditor.isEmpty && !r.key.toCreditor.isEmpty && r.key.fromCreditor != r.key.toCreditor),
      .fact ("Die gesetzliche Verweisung trägt die entsprechende Einordnung der bezeichneten Beteiligten für diese Forderung · " ++
        r.statutoryReference) r.legallyComparableCreditorPositions [source]]]

structure KnowledgeAt where
  transfer : TransferKey
  observer : String
  atTime : Tick
  knewAssignment : Evidence := .unknown
  deriving Repr

def KnowledgeAt.establishedFor (k : Option KnowledgeAt) (a : Transfer) (t : Tick)
    (source : String) : Guard :=
  match k with
  | some proof =>
    if proof.transfer == a.key && proof.observer == a.key.debtor && proof.atTime == t then
      .fact (a.wording "Der Schuldner hatte zu diesem Zeitpunkt Kenntnis gerade von der ersten Abtretung"
        "Der Schuldner hatte zu diesem Zeitpunkt Kenntnis gerade von der Zuordnung dieser Forderung zur Vermögensmasse")
        proof.knewAssignment [source]
    else gap (a.wording "Die Kenntnisakte muss dieselbe Abtretung, denselben Schuldner und denselben Zeitpunkt betreffen"
      "Die Kenntnisakte betrifft genau diese Zuordnung, diesen Schuldner und diesen Zeitpunkt") source
  | none => gap "Kenntnis oder festgestellte Unkenntnis des Schuldners zu diesem Zeitpunkt" source

/-- Gleiche Zeitmarken benötigen einen zusätzlich belegten Ablauf. -/
def precedes (earlier later : Tick) (orderedAtCommonTime : Evidence)
    (message source : String) : Guard :=
  if earlier == later then .fact (message ++ " · Reihenfolge an gemeinsamer Zeitmarke") orderedAtCommonTime [source]
  else .check message (earlier < later)

inductive FirstKnowledge where
  | acquired (proof : KnowledgeAt) (earliest : Evidence)
  | unacquiredThrough (endTime : Tick) (dossierComplete : Evidence)
  | uncertain | disputed
  deriving Repr

def FirstKnowledge.beforeMaturity (k : FirstKnowledge) (a : Transfer) (due : Tick)
    (orderAtSharedTime : Evidence) : Guard :=
  let src := laterMaturitySource
  match k with
  | .acquired proof early =>
    let knowledge := KnowledgeAt.establishedFor (some proof) a proof.atTime src
    let observed := proof.atTime ≤ a.frame.asOf
    let prior := precedes proof.atTime due orderAtSharedTime
      "Der Schuldner erlangt Kenntnis vor Fälligkeit seiner Gegenforderung" src
    if knowledge.established && observed && prior.established then
      .all [knowledge, .check "Festgestellte Kenntnis ist bis zur Bewertung beobachtet" observed, prior]
    else if knowledge.established && observed && early == .yes then
      .all [knowledge, .check "Festgestellte Kenntnis ist bis zur Bewertung beobachtet" observed,
        .fact (a.wording "Der bezeichnete Zeitpunkt war nach der Prüfung die erste Kenntnis von der Abtretung"
          "Der bezeichnete Zeitpunkt war nach der Prüfung die erste Kenntnis von der Zuordnung der Forderung") early [src], prior]
    else if early == .disputed || knowledge.gaps.any (·.evidence == .disputed) then
      .fact (a.wording "Erste Kenntnis der konkret bezeichneten Abtretung ist streitig"
        "Erste Kenntnis der konkret bezeichneten Zuordnung ist streitig") .disputed [src]
    else gap "Nachweis einer früheren Kenntnis oder einer rechtlich ermittelten ersten Kenntnis" src
  | .unacquiredThrough endTime .yes =>
    if due ≤ endTime && endTime ≤ a.frame.asOf then
      .fact "Die vollständige Akte belegt fehlende Kenntnis bis zur Fälligkeit der Gegenforderung" .no [src]
    else gap "Kenntnisakte schließt die erste Kenntnis bis zur Fälligkeit ein" src
  | .disputed | .unacquiredThrough _ .disputed =>
    .fact (a.wording "Erste Kenntnis der Abtretung ist streitig" "Erste Kenntnis der Zuordnung zur Vermögensmasse ist streitig") .disputed [src]
  | .uncertain | .unacquiredThrough _ _ =>
    gap "Erster Kenntniszeitpunkt oder vollständiger Nachweis der Unkenntnis" src

structure SetOffFacts where
  assignment : Transfer
  current : SetOff.Position
  counterclaimAcquired : Occurrence
  counterclaimAcquisitionCorrectlyBound : Evidence := .unknown
  knowledgeAtAcquisition : Option KnowledgeAt := none
  firstKnowledge : FirstKnowledge := .uncertain
  counterclaimMaturity : Datum Tick := .unknown
  assignedClaimMaturity : Datum Tick := .unknown
  knowledgeBeforeMaturityAtSharedTime : Evidence := .unknown
  maturitiesOrderedAtSharedTime : Evidence := .unknown
  heldCounterclaimAgainstFormer : Evidence := .unknown
  otherSetOffRequirements : Evidence := .unknown
  deriving Repr

def SetOffFacts.scope (f : SetOffFacts) : Guard :=
  let a := f.assignment
  let src := setOffSource
  let p := f.current
  .all [a.scope src,
    .check (a.wording "Aufrechnungslage verbindet die Gegenforderung gegen den Altgläubiger und die tatsächlich übertragene Hauptforderung"
      "Die Aufrechnungslage verbindet die Gegenforderung gegen den bisherigen Ansprechpartner und die der Masse zugeordnete Hauptforderung")
      (p.claims.passive.obligation == a.key.claim.claim.id &&
        p.claims.passive.creditor == a.key.fromCreditor && p.claims.passive.debtor == a.key.debtor &&
        p.claims.active.creditor == a.key.debtor && p.claims.active.debtor == a.key.fromCreditor &&
        a.key.fromCreditor != a.key.toCreditor &&
        a.boundary.atTime ≤ p.atTime && p.atTime ≤ a.frame.asOf),
    .fact (a.wording "Der Beleg zum Übergang bei Teilabtretung und zur konkreten Hauptforderung trifft gerade den geprüften Aufrechnungsumfang"
      "Der belegte Forderungsausschnitt und die massenzugehörige Hauptforderung treffen den konkret geprüften Aufrechnungsumfang")
      f.heldCounterclaimAgainstFormer [src],
    f.counterclaimAcquired.observed p.atTime "Erwerb genau dieser Gegenforderung durch den Schuldner" [src],
    .fact "Dieser Erwerbszeitpunkt gehört genau zur Gegenforderung gegen den bisherigen Gläubiger"
      f.counterclaimAcquisitionCorrectlyBound [src], p.basic]

def SetOffFacts.knownAtAcquisition (f : SetOffFacts) : Guard :=
  KnowledgeAt.establishedFor f.knowledgeAtAcquisition f.assignment f.counterclaimAcquired.atTime knowledgeAtPurchaseSource

def SetOffFacts.laterMaturity (f : SetOffFacts) : Guard :=
  let src := laterMaturitySource
  f.counterclaimMaturity.checked "Fälligkeit der Gegenforderung ist offen" [src] fun due => .all [
    .check "Die Fälligkeit der Gegenforderung liegt im beobachteten Zeitraum" (due ≤ f.current.atTime),
    f.firstKnowledge.beforeMaturity f.assignment due f.knowledgeBeforeMaturityAtSharedTime,
    f.assignedClaimMaturity.checked "Fälligkeit der abgetretenen Hauptforderung ist offen" [src] fun assigned =>
      precedes assigned due f.maturitiesOrderedAtSharedTime
        (f.assignment.wording "Die Gegenforderung wird später fällig als die abgetretene Forderung"
          "Die Gegenforderung wird später fällig als die der Masse zugeordnete Forderung") src]

def SetOffFacts.protectedRight (f : SetOffFacts) : Guard := .all [
  f.scope, .deny (.any [f.knownAtAcquisition,f.laterMaturity]),
  .fact "Weitere materiell einschlägige Anforderungen einschließlich §§ 390–396 sind für diese Aufrechnung geprüft"
    f.otherSetOffRequirements [setOffSource]]

private def emit (id text : String) (key : TransferKey) (refs : List String) (g : Guard)
    (time : Option Tick := none) : Branch String :=
  ⟨id,refs,key.claim.claim.id ++ ", " ++ key.fromCreditor ++ " an " ++ key.toCreditor,text,g,
    if g.established then time else none⟩

def SetOffFacts.findings (f : SetOffFacts) : List (Branch String) :=
  let a := f.assignment.key
  [emit "406-debtor-may-offset-counterclaim-against-former-creditor-in-relation-to-acquirer"
     "Der Schuldner kann die gegen den bisherigen Gläubiger bestehende Gegenforderung gegenüber dem neuen Gläubiger zur Aufrechnung verwenden."
     a [setOffSource,knowledgeAtPurchaseSource,laterMaturitySource] f.protectedRight (some f.current.atTime),
   emit "406-knowledge-when-counterclaim-acquired-excludes-protection"
     "Die belegte Kenntnis beim Erwerb der Gegenforderung sperrt die Aufrechnung gegenüber dem neuen Gläubiger nach § 406."
     a [knowledgeAtPurchaseSource] (.all [f.scope,f.knownAtAcquisition]) (some f.counterclaimAcquired.atTime),
   emit "406-maturity-after-knowledge-and-after-assigned-claim-excludes-protection"
     "Die Gegenforderung wurde nach Erlangung der Kenntnis und später als die abgetretene Forderung fällig. Die Aufrechnung ist nach § 406 ausgeschlossen."
     a [laterMaturitySource] (.all [f.scope,f.laterMaturity]) f.counterclaimMaturity.value?]

inductive ActKind where
  | performance | transaction | courtJudgment
  deriving BEq, Repr

def ActKind.source : ActKind → String
  | .performance => performanceSource
  | .transaction => transactionSource
  | .courtJudgment => judgmentSource

structure FinalJudgment where
  transfer : TransferKey
  proceeding : String
  holding : String
  finalAt : Occurrence
  exactClaimAndParties : Evidence := .unknown
  relatingToThePendingProceeding : Evidence := .unknown
  deriving Repr

structure Filing where
  transfer : TransferKey
  proceeding : String
  filedAt : Occurrence
  entersThisCourtProceeding : Evidence := .unknown
  deriving Repr

structure Action where
  transfer : TransferKey
  id : String
  debtor : String
  other : String
  kind : ActKind
  performedOrPending : Occurrence
  legallyAssignedAct : Evidence := .unknown
  occurredAfterTransferAtSharedTime : Evidence := .unknown
  knowledgeWhenActed : Option KnowledgeAt := none
  judgment : Option FinalJudgment := none
  filing : Option Filing := none
  deriving Repr

def Action.filedAfter (r : Action) (f : Transfer) (after : Occurrence) : Guard :=
  let src := judgmentSource
  match r.filing with
  | some file => .all [
    .check "Anhängigkeit und spätere Rechtshängigkeit beziehen sich auf dieselbe Verfahrensakte"
      (file.transfer == f.key && file.proceeding == r.id && file.filedAt.atTime ≤ r.performedOrPending.atTime),
    file.filedAt.observed f.frame.asOf "Tatsächlicher Eintritt der Anhängigkeit" [src],
    precedes after.atTime file.filedAt.atTime r.occurredAfterTransferAtSharedTime
      (f.wording "Die Anhängigkeit des Rechtsstreits trat nach dem maßgeblichen Abtretungsvorgang ein"
        "Der Rechtsstreit wurde nach der maßgeblichen Zuordnung der Forderung anhängig") src,
    .fact "Anhängigkeit und Rechtshängigkeit sind in der konkret zugeordneten Zivilprozessakte gesondert beurteilt"
      file.entersThisCourtProceeding [src]]
  | none => gap "Eintritt der Anhängigkeit des konkreten Rechtsstreits ist getrennt von der Rechtshängigkeit zu bestimmen" src

def Action.scope (r : Action) (f : Transfer) (target : String) (after : Occurrence) : Guard :=
  let src := r.kind.source
  .all [f.scope src,
    .check (f.wording "Der Vorgang betrifft die konkret abgetretene Forderung, ihren Schuldner und genau den betroffenen Beteiligten"
      "Der Vorgang betrifft die konkret zugeordnete Forderung, ihren Schuldner und genau den betroffenen Beteiligten")
      (r.transfer == f.key && !r.id.isEmpty && r.debtor == f.key.debtor && r.other == target && r.other != r.debtor),
    r.performedOrPending.observed f.frame.asOf
      "Tatsächliche Leistung, Vornahme des Rechtsgeschäfts oder Eintritt der Rechtshängigkeit" [src],
    (if r.kind == .courtJudgment then r.filedAfter f after
     else precedes after.atTime r.performedOrPending.atTime r.occurredAfterTransferAtSharedTime
       (f.wording "Der Vorgang folgt auf den maßgeblichen Abtretungsvorgang"
         "Der Vorgang folgt auf den für die entsprechende Anwendung maßgeblichen Erwerb") src),
    .fact "Legale Zuordnung zum konkreten Schuldverhältnis und zur bezeichneten Art des Vorgangs ist geprüft"
      r.legallyAssignedAct [src]]

def Action.result (r : Action) (f : Transfer) : Guard :=
  match r.kind with
  | .performance | .transaction => .top
  | .courtJudgment =>
    let src := judgmentSource
    match r.judgment with
    | some j => .all [
      .check "Urteil trifft genau diese Forderung in dem bezeichneten Verfahren"
        (j.transfer == f.key && j.proceeding == r.id && !j.holding.isEmpty &&
          r.performedOrPending.atTime ≤ j.finalAt.atTime),
      j.finalAt.observed f.frame.asOf "Das Urteil ist nach der erhobenen Zeitfeststellung rechtskräftig" [src],
      .fact "Parteien und konkreter Anspruchsumfang des Urteils sind rechtlich festgestellt" j.exactClaimAndParties [src],
      .fact "Dies ist das rechtskräftig gewordene Urteil gerade dieses Rechtsstreits" j.relatingToThePendingProceeding [src]]
    | none => gap "Zuordnung und Rechtskraft des Urteils" src

def Action.excludedByKnowledge (r : Action) (f : Transfer) : Guard :=
  KnowledgeAt.establishedFor r.knowledgeWhenActed f r.performedOrPending.atTime
    (if r.kind == .courtJudgment then knownSuitSource else knownActionSource)

def Action.protectedAgainstAcquirer (r : Action) (f : Transfer) : Guard :=
  .all [r.scope f f.key.fromCreditor f.boundary,r.result f,.deny (r.excludedByKnowledge f)]

def Action.findings (r : Action) (f : Transfer) : List (Branch String) :=
  let src := r.kind.source
  let knowledge := if r.kind == .courtJudgment then knownSuitSource else knownActionSource
  let (id, description) := match r.kind with
    | .performance => ("performance","Die dem bisherigen Gläubiger bewirkte Leistung ist dem neuen Gläubiger gegenüber zu berücksichtigen.")
    | .transaction => ("transaction","Der neue Gläubiger muss das konkret auf die Forderung bezogene Rechtsgeschäft gelten lassen.")
    | .courtJudgment => ("judgment","Das rechtskräftige Urteil über die Forderung ist dem neuen Gläubiger gegenüber wirksam geltend zu machen.")
  let resultAt := if r.kind == .courtJudgment then r.judgment.map (·.finalAt.atTime) else some r.performedOrPending.atTime
  [emit ("407-" ++ id ++ "-opposable-to-acquirer") description f.key
      [src,knowledge] (r.protectedAgainstAcquirer f) resultAt,
   emit ("407-known-assignment-excludes-protection-for-" ++ id)
     "Die Kenntnis der Abtretung beim rechtlich maßgeblichen Vorgang schließt den untersuchten Schutzpfad nach § 407 aus."
     f.key [knowledge] (.all [r.scope f f.key.fromCreditor f.boundary,r.excludedByKnowledge f])
     (some r.performedOrPending.atTime)]

inductive LaterBasis where
  | secondAssignmentByFormer | judicialTransfer | acknowledgementOfLegalTransfer
  deriving BEq, Repr

def LaterBasis.source : LaterBasis → String
  | .secondAssignmentByFormer => repeatedSource
  | .judicialTransfer => courtSource
  | .acknowledgementOfLegalTransfer => legalAcknowledgmentSource

structure LaterAct where
  firstTransfer : TransferKey
  id : String
  third : String
  author : String
  basis : LaterBasis
  happened : Occurrence
  qualifiesAsThisKind : Evidence := .unknown
  afterFirstAtSharedTime : Evidence := .unknown
  deriving Repr

def LaterAct.scope (r : LaterAct) (f : Transfer) : Guard :=
  let src := r.basis.source
  .all [f.scope src,
    .check (f.wording "Der spätere Vorgang betrifft genau die bereits übertragene Forderung und einen anderen Erwerber"
      "Der spätere Vorgang betrifft genau die bereits zugeordnete Forderung und einen anderen Erwerber")
      (r.firstTransfer == f.key && !r.id.isEmpty && r.id != f.key.id && !r.third.isEmpty && !r.author.isEmpty &&
        r.third != f.key.toCreditor && r.third != f.key.fromCreditor && r.third != f.key.debtor),
    (match r.basis with
     | .secondAssignmentByFormer | .acknowledgementOfLegalTransfer =>
       .check "Die weitere Verfügung oder das Anerkenntnis stammt vom bisherigen Gläubiger"
         (r.author == f.key.fromCreditor)
     | .judicialTransfer => .top),
    r.happened.observed f.frame.asOf "Konkret bezeichneter späterer Verfügungsvorgang" [src],
    precedes f.boundary.atTime r.happened.atTime r.afterFirstAtSharedTime (f.wording "Die erste Abtretung liegt vor diesem Vorgang"
      "Die Zugehörigkeit der Forderung zur Vermögensmasse entstand vor diesem Vorgang") src,
    .fact "Der Vorgang gehört zum genau bezeichneten Wiedergabe- oder Überweisungstatbestand des § 408" r.qualifiesAsThisKind [src]]

def LaterAct.protectedAgainstEarlierAcquirer (r : LaterAct) (a : Action) (f : Transfer) : Guard := .all [
  r.scope f, a.scope f r.third r.happened, a.result f, .deny (a.excludedByKnowledge f)]

def LaterAct.finding (r : LaterAct) (a : Action) (f : Transfer) : Branch String :=
  let resultAt := if a.kind == .courtJudgment then a.judgment.map (·.finalAt.atTime) else some a.performedOrPending.atTime
  emit "408-407-protection-opposable-to-earlier-acquirer"
    "Der in entsprechender Anwendung des § 407 geschützte Vorgang gegenüber dem Dritten ist dem früheren Erwerber gegenüber zu berücksichtigen."
    f.key [r.basis.source,a.kind.source,if a.kind == .courtJudgment then knownSuitSource else knownActionSource]
    (r.protectedAgainstEarlierAcquirer a f) resultAt

namespace Examples

private def debtor := "Dana"
private def former := "Altgläubiger Bernd"
private def acquirer := "Erwerberin Lea"
private def second := "Weiterer Erwerber Ken"
private def event (name : String) (t : Tick) : Occurrence := ⟨name,t,.yes⟩
private def portion : PartRef := ⟨⟨"Honorar H","Vergütungsabrede G",debtor,former⟩,.whole⟩
private def frame : ClaimFrame := ⟨portion,120,.yes,.yes⟩
private def cess : ClaimReleaseAndAssignment.Agreement :=
  ⟨"Abtretung A",former,acquirer,portion,event "Abtretungsvertrag" 24,.yes,.yes⟩
private def assignment : Assignment := ⟨frame,cess,⟨portion,former,24,.yes⟩,
  .existing (event "Forderung entsteht" 3) .yes,.none .yes,
  some ⟨portion,acquirer,former,24,.no⟩,.ruledOut .yes,⟨none,.yes⟩,⟨none,.yes⟩,
  .unknown,some ⟨portion,cess.id,24,.ordinaryProperty,.yes⟩⟩
private def transfer : Transfer := .contract assignment (event "Gläubigerwechsel" 24)
private def knew (t : Tick) (e : Evidence) : KnowledgeAt := ⟨transfer.key,debtor,t,e⟩
private def current : SetOff.Position := {
  claims := ⟨⟨"Erstattungsanspruch K","Rückzahlung","gewöhnliche Geldschuld",former,debtor⟩,
    ⟨portion.claim.id,"Zahlung","gewöhnliche Geldschuld",debtor,former⟩⟩
  atTime := 105
  activeExists := .yes
  passiveExists := .yes
  sameKind := .yes
  mayDemandActiveApartFromDefenses := .yes
  mayDischargePassive := .yes }

private def allowed : SetOffFacts := {
  assignment := transfer, current, counterclaimAcquired := event "Gegenforderung erworben" 20
  counterclaimAcquisitionCorrectlyBound := .yes
  knowledgeAtAcquisition := some (knew 20 .no)
  firstKnowledge := .acquired (knew 55 .yes) .yes
  counterclaimMaturity := .found 72
  assignedClaimMaturity := .found 90
  heldCounterclaimAgainstFormer := .yes
  otherSetOffRequirements := .yes }
private def doubleLate := { allowed with assignedClaimMaturity := .found 46 }
private def learnedWhenAcquiring : SetOffFacts := {
  allowed with
  counterclaimAcquired := event "Gegenforderung erworben" 70
  knowledgeAtAcquisition := some (knew 70 .yes) }
private def lateButUninformed := { doubleLate with firstKnowledge := .unacquiredThrough 90 .yes }
private def actualLateKnowledgeWithUncertainStart := { doubleLate with
  firstKnowledge := .acquired (knew 90 .yes) .unknown }

private def pay : Action := {
  transfer := transfer.key, id := "Leistung Z", debtor, other := former, kind := .performance
  performedOrPending := event "Tatsächlich bewirkte Leistung" 53
  legallyAssignedAct := .yes
  knowledgeWhenActed := some (knew 53 .no) }
private def release : Action := { pay with id := "Nachlassvereinbarung V", kind := .transaction }
private def suit : Action := {
  pay with
  id := "Prozessakte P"
  kind := .courtJudgment
  filing := some ⟨transfer.key,"Prozessakte P",event "Anhängigkeit" 49,.yes⟩
  judgment := some ⟨transfer.key,"Prozessakte P","Urteil U",event "Rechtskraft" 83,.yes,.yes⟩ }
private def lateKnowledgeProof := { suit with knowledgeWhenActed := some (knew 83 .yes) }
private def filedBeforeTransfer := { suit with
  filing := some ⟨transfer.key,"Prozessakte P",event "Anhängigkeit vor der Erstabtretung" 20,.yes⟩ }

private def later (kind : LaterBasis) : LaterAct :=
  ⟨transfer.key,"Weiterer Vorgang W",second,if kind == .judicialTransfer then "Gericht F" else former,
    kind,event "Verfügung W" 42,.yes,.unknown⟩
private def paysSecond : Action := { pay with other := second }
private def suesSecond : Action := { suit with other := second }

theorem setOffRequiresAbsenceOfBothKnowledgeExceptions :
    allowed.protectedRight.established = true ∧
    doubleLate.laterMaturity.established = true ∧ doubleLate.protectedRight.established false = true ∧
    learnedWhenAcquiring.knownAtAcquisition.established = true ∧
    learnedWhenAcquiring.protectedRight.established false = true ∧
    lateButUninformed.protectedRight.established = true ∧
    actualLateKnowledgeWithUncertainStart.protectedRight.established = false ∧
    actualLateKnowledgeWithUncertainStart.protectedRight.established false = false ∧
    ({allowed with knowledgeAtAcquisition := none} : SetOffFacts).protectedRight.established false = false := by decide

theorem actionApplicantsAndKnowledgeAreBoundAtTheActualLegalEvent :
    (pay.protectedAgainstAcquirer transfer).established = true ∧
    (release.protectedAgainstAcquirer transfer).established = true ∧
    (({pay with other := acquirer} : Action).protectedAgainstAcquirer transfer).established false = true ∧
    (({pay with knowledgeWhenActed := some (knew 53 .yes)} : Action).protectedAgainstAcquirer transfer).established false = true ∧
    (({pay with knowledgeWhenActed := none} : Action).protectedAgainstAcquirer transfer).established false = false ∧
    (({pay with
      performedOrPending := event "Leistung am Tag der Abtretung" 24
      knowledgeWhenActed := some (knew 24 .no)} : Action).protectedAgainstAcquirer transfer).established = false := by decide

theorem judgmentRequiresFinalityButUsesKnowledgeWhenProceedingBecamePending :
    (suit.protectedAgainstAcquirer transfer).established = true ∧
    (({suit with judgment := none} : Action).protectedAgainstAcquirer transfer).established = false ∧
    (lateKnowledgeProof.protectedAgainstAcquirer transfer).established = false ∧
    (lateKnowledgeProof.protectedAgainstAcquirer transfer).established false = false ∧
    (filedBeforeTransfer.protectedAgainstAcquirer transfer).established false = true ∧
    (({suit with filing := none} : Action).protectedAgainstAcquirer transfer).established false = false ∧
    (({suit with knowledgeWhenActed := some (knew 53 .yes)} : Action).protectedAgainstAcquirer transfer).established false = true := by decide

theorem subsequentAssignmentsAndEquivalentActsProtectOnlyAgainstTheEarlierAcquirerInScope :
    ((later .secondAssignmentByFormer).protectedAgainstEarlierAcquirer paysSecond transfer).established = true ∧
    ((later .judicialTransfer).protectedAgainstEarlierAcquirer paysSecond transfer).established = true ∧
    ((later .acknowledgementOfLegalTransfer).protectedAgainstEarlierAcquirer suesSecond transfer).established = true ∧
    ((later .secondAssignmentByFormer).protectedAgainstEarlierAcquirer pay transfer).established false = true ∧
    ((later .secondAssignmentByFormer).protectedAgainstEarlierAcquirer
      {paysSecond with knowledgeWhenActed := some (knew 53 .yes)} transfer).established false = true ∧
    (({(later .secondAssignmentByFormer) with author := "Andere Person"} : LaterAct).protectedAgainstEarlierAcquirer
      paysSecond transfer).established false = true := by decide

private def demo (id description : String) (branches : List (Branch String)) : PackageCase :=
  { id, description, findings := branches, asOf := some frame.asOf }

private def offsetCase (id description : String) (f : SetOffFacts) :=
  demo ("abtretungsschutz-" ++ id) description f.findings

private def actionCase (id description : String) (a : Action) :=
  demo ("abtretungsschutz-" ++ id) description (a.findings transfer)

private def laterCase (id description : String) (a : LaterAct) (action : Action) :=
  demo ("abtretungsschutz-" ++ id) description [a.finding action transfer]

def cases : List PackageCase := [
  offsetCase "gegenforderung-frueher-faellig" "Die Gegenforderung wird erst nach Kenntnis der Abtretung, aber noch vor der abgetretenen Forderung fällig." allowed,
  offsetCase "gegenforderung-doppelt-spaeter" "Die Gegenforderung wird erst nach Kenntnis und nach der abgetretenen Hauptforderung fällig." doubleLate,
  offsetCase "kenntnis-beim-erwerb" "Die erste Abtretung war Dana bereits beim Erwerb der Gegenforderung bekannt." learnedWhenAcquiring,
  offsetCase "unkenntnis-bis-faelligkeit" "Die Gegenforderung wird später fällig als die abgetretene Hauptforderung. Zum Fälligkeitstag bestand nach der abgeschlossenen Akte weiterhin Unkenntnis." lateButUninformed,
  offsetCase "spaetere-kenntnis-ohne-nachweis-fruehester-kenntnis"
    "Die Akte belegt Kenntnis bei t90. Wann diese Kenntnis erstmals erlangt wurde, bleibt für die vorher fällige Gegenforderung offen." actualLateKnowledgeWithUncertainStart,
  offsetCase "kenntnisstand-offen" "Es fehlen trotz geklärter Fälligkeit Belege über Kenntnis beim Erwerb der Gegenforderung." {allowed with knowledgeAtAcquisition := none},
  actionCase "leistung-an-altglaeubiger" "Dana leistet nach der belegten Abtretung ohne Kenntnis an Bernd." pay,
  actionCase "leistung-an-altglaeubiger-bekannt" "Dana kennt die Abtretung bereits bei der an Bernd bewirkten Leistung." {pay with knowledgeWhenActed := some (knew 53 .yes)},
  actionCase "leistung-an-falsche-person" "Dana leistet an eine andere Person als den früheren Gläubiger." {pay with other := second},
  actionCase "rechtsgeschaeft-mit-altglaeubiger" "Nach dem Gläubigerwechsel schließen Dana und Bernd ein rechtlich erfasstes Geschäft über die Forderung. Dana kennt die Abtretung noch nicht." release,
  actionCase "rechtskraft-nach-unkenntnis-bei-rechtshaengigkeit" "Der Rechtsstreit wird ohne Kenntnis der Abtretung rechtshängig. Das Urteil über die Forderung wird danach rechtskräftig." suit,
  actionCase "rechtskraft-offen" "Die Rechtshängigkeit ist belegt. Rechtskraft und Urteilsausspruch stehen in der Akte aus." {suit with judgment := none},
  actionCase "anhaengig-vor-gläubigerwechsel" "Die Klage war schon bei t20 anhängig. Rechtshängigkeit tritt erst nach der Abtretung bei t53 ein." filedBeforeTransfer,
  actionCase "anhaengigkeit-offen" "Über den Zeitpunkt der Anhängigkeit fehlen die gesonderten Angaben. Die Rechtshängigkeit bei t53 ist belegt." {suit with filing := none},
  actionCase "kenntnis-erst-zum-urteilstag" "Die Kenntnis beim Urteilseintritt ist sicher. Belege zur Kenntnis bei Rechtshängigkeit fehlen." lateKnowledgeProof,
  actionCase "kenntnis-bei-rechtshaengigkeit" "Bei Eintritt der Rechtshängigkeit kannte Dana die Abtretung." {suit with knowledgeWhenActed := some (knew 53 .yes)},
  laterCase "zweite-abtretung-mit-leistung" "Bernd verfügt über die bereits abgetretene Forderung gegenüber Ken nochmals. Dana leistet ohne Kenntnis der ersten Abtretung an Ken." (later .secondAssignmentByFormer) paysSecond,
  laterCase "gerichtliche-ueberweisung-mit-leistung" "Eine gerichtliche Überweisung erfasst dieselbe bereits abgetretene Forderung. Die anschließende Leistung an Ken und Unkenntnis sind belegt." (later .judicialTransfer) paysSecond,
  laterCase "anerkenntnis-gesetzesuebergang-mit-prozess" "Bernd erkennt einen Übergang derselben Forderung kraft Gesetzes an Ken an. Der danach zwischen Dana und Ken rechtshängige Prozess endet rechtskräftig." (later .acknowledgementOfLegalTransfer) suesSecond,
  laterCase "zweite-abtretung-kenntnis" "Dana kennt beim geschützten Vorgang gegenüber Ken die erste Abtretung." (later .secondAssignmentByFormer) {paysSecond with knowledgeWhenActed := some (knew 53 .yes)},
  laterCase "beteiligter-vorgang-fremd" "Die tatsächlich bewirkte Leistung ging an Bernd, nicht an den weiteren Erwerber Ken." (later .secondAssignmentByFormer) pay]

end Examples

def package : Package := ⟨"assignment-debtor-protection", "Aufrechnung, Rechtshandlungen und mehrfache Abtretung", Examples.cases⟩

end GermanLegalLean.BGB.AssignmentDebtorProtection
