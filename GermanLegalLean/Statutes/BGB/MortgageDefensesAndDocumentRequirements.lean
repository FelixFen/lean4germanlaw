import GermanLegalLean.Statutes.BGB.MortgageTransferAndLetterReliance

namespace GermanLegalLean.BGB.MortgageDefensesAndDocumentRequirements

open AvoidanceGrounds (Moment Observation)
open MortgageEstablishmentAndScope (MortgageRef)
open MortgageTransferAndLetterReliance (CertificateChain LetterForm)
open MortgageDefensesAndRegister (CorrectionUse)
open MortgageOwnerSatisfaction (MortgageNotice)

abbrev survivalSource := "bgb.1157.1.owner-pact-defense-follows-mortgage"
abbrev defenseTrustSource := "bgb.1157.2.public-faith-with-respect-to-owner-defense"
abbrev defenseCorrectionSource := "bgb.1157.2.correction-and-objection-with-respect-to-owner-defense"
abbrev defensePaperSource := "bgb.1157.2.letter-disclosure-with-respect-to-owner-defense"
abbrev earlyAccessorySource := "bgb.1158.1.debtor-protection-for-near-term-accessories"
abbrev earlyAccessoryFaithSource := "bgb.1158.1.no-public-faith-against-protected-objections"
abbrev arrearsSource := "bgb.1159.1.1.arrears-follow-general-assignment"
abbrev costsSource := "bgb.1159.1.2.recourse-costs-follow-general-assignment"
abbrev arrearsFaithSource := "bgb.1159.2.1.no-public-faith-for-arrears-or-costs"
abbrev presentLetterSource := "bgb.1160.1.1.objection-if-letter-not-presented"
abbrev presentChainSource := "bgb.1160.1.1.unregistered-creditor-must-produce-chain"
abbrev ineffectiveNoticeSource := "bgb.1160.2.1.termination-fails-if-rejected-for-missing-documents"
abbrev ineffectiveReminderSource := "bgb.1160.2.1.reminder-fails-if-rejected-for-missing-documents"
abbrev documentExceptionSource := "bgb.1160.3.1.document-requirements-not-for-1159-claims"
abbrev preexistingDefenseSource := "bgb.404.1.preexisting-objection-against-assignee"
abbrev setoffSource := "bgb.406.1.setoff-against-assignee"
abbrev performanceSource := "bgb.407.1.1.performance-and-transaction-with-assignor"
abbrev judgmentSource := "bgb.407.2.1.final-judgment-with-assignor"
abbrev repeatedSource := "bgb.408.1.1.repeated-assignment"
abbrev equivalentSource := "bgb.408.2.1.court-transfer-or-acknowledgment"
abbrev assignmentSource := "bgb.398.1.general-assignment-agreement"
abbrev successionSource := "bgb.398.2.assignee-replaces-assignor"

private def premise (label : String) (value : Evidence) (refs : List String) : Guard := .fact label value refs
private def gap (label : String) (refs : List String) : Guard := premise label .unknown refs
private def asTick (o : Observation) : Option Tick := o.when?.bind Moment.tick?
private def sameMoment (a b : Moment) : Bool := a.noLaterThan b && b.noLaterThan a
private def branch (id : String) (refs : List String) (subject outcome : String) (guard : Guard)
    (event : Observation := .unknown) : Branch String := ⟨id, refs, subject, outcome, guard, asTick event⟩

private def order (earlier later : Observation) (refs : List String) (strict : Bool := false) : Guard :=
  let label := if strict then "Bezeichneter Vorgang liegt vor dem zweiten" else "Bezeichneter Vorgang liegt spätestens beim zweiten vor"
  match earlier, later with
  | .occurred a, .occurred b =>
    if strict && sameMoment a b then gap (label ++ ". Reihenfolge an gleicher Zeitmarke ist offen") refs
    else .check label (a.noLaterThan b)
  | .disputed, _ | _, .disputed => premise label .disputed refs
  | .absent, _ | _, .absent => premise label .no refs
  | _, _ => gap label refs

private def assignedTime (time : Observation) (refs : List String)
    (question : String) (check : Moment → Guard) : Guard :=
  match time with
  | .occurred t => check t
  | .absent => .bottom
  | .unknown => gap question refs
  | .disputed => premise question .disputed refs

inductive SliceKind where
  | principal
  | interest
  | otherAccessory
  | costs (coveredUnder1118 : Evidence)
  | other | unknown | disputed
  deriving Repr

structure ArrearsStatus where
  atTime : Moment
  inArrears : Evidence := .unknown
  deriving Repr

structure ClaimSlice where
  id : String
  mortgage : String
  land : String
  originatingClaim : String
  kind : SliceKind := .unknown
  due : Observation := .unknown
  dueLegallyFixed : Evidence := .unknown
  legallyWithinThisSecurity : Evidence := .unknown
  deriving Repr

def ClaimSlice.scope (p : ClaimSlice) (m : MortgageRef) (refs : List String) : Guard :=
  .all [m.guard, .check "Bezeichneter Forderungsausschnitt und Hypothek, Grundstück und Ursprungsforderung sind identisch"
      (!p.id.isEmpty && p.mortgage == m.id && p.land == m.land.id && p.originatingClaim == m.securedClaim),
    premise "Die Zurechnung des genau bezeichneten Anspruchsausschnitts zum Hypothekenverhältnis ist belegt"
      p.legallyWithinThisSecurity refs]

private def ClaimSlice.isInterestOrAccessory (p : ClaimSlice) : Evidence :=
  match p.kind with
  | .interest | .otherAccessory => .yes
  | .unknown => .unknown | .disputed => .disputed
  | _ => .no

private def ClaimSlice.arrearsAt (p : ClaimSlice) (a : ArrearsStatus) (t : Moment) (refs : List String) : Guard :=
  if !sameMoment a.atTime t then gap "Rechtlich erheblicher Rückstand an der aktuell zu prüfenden Zeitmarke" refs
  else
    let consistent := match p.due, p.dueLegallyFixed, a.inArrears with
      | .occurred due, .yes, .yes => if due.noLaterThan t then Evidence.yes else .disputed
      | _, _, _ => .yes
    .all [premise "Zeitlich geprüfte Rückstandsbeurteilung widerspricht dem belegten Fälligkeitsdatum nicht" consistent refs,
      premise "Genau dieser Zins- oder Nebenleistungsanspruch war im bezeichneten Zeitpunkt rechtlich rückständig"
        a.inArrears refs]

private def ClaimSlice.arrearsGuard (p : ClaimSlice) (arrears : ArrearsStatus) (t : Moment) : Guard :=
  .all [premise "Der genau betrachtete Anspruchsausschnitt besteht aus Zinsen oder einer anderen Nebenleistung"
      p.isInterestOrAccessory [arrearsSource], p.arrearsAt arrears t [arrearsSource]]

private def ClaimSlice.costsGuard (p : ClaimSlice) : Guard :=
  match p.kind with
  | .costs covered => premise "Es handelt sich um Erstattung der Kosten, für die das Grundstück nach § 1118 haftet"
      covered [costsSource]
  | .unknown => gap "Qualifikation als Kostenposition im Sinne des § 1118" [costsSource]
  | .disputed => premise "Qualifikation als Kostenposition im Sinne des § 1118 ist streitig" .disputed [costsSource]
  | _ => .bottom

def ClaimSlice.section1159 (p : ClaimSlice) (arrears : ArrearsStatus) (t : Moment) : Guard :=
  .any [p.arrearsGuard arrears t, p.costsGuard]

def arrearsAndCostsRules (m : MortgageRef) (p : ClaimSlice) (arrears : ArrearsStatus) (t : Moment) : List (Branch String) :=
  let refs := [arrearsSource, costsSource, arrearsFaithSource]
  let base := Guard.all [p.scope m refs,
    .check "Zeitmarke für die Einordnung liegt innerhalb der Bewertung" (t.noLaterThan m.asOf)]
  [branch "1159-arrears-follow-general-assignment-law" [arrearsSource] p.id
      "Übertragung dieser rückständigen Leistung und Rechtsverhältnis zum neuen Gläubiger folgen den allgemeinen Regeln der Forderungsübertragung."
      (.all [base, p.arrearsGuard arrears t]) (.occurred t),
   branch "1159-cost-reimbursement-follows-general-assignment-law" [costsSource] p.id
      "Übertragung dieses nach § 1118 haftenden Kostenanspruchs sowie das Rechtsverhältnis zum neuen Gläubiger folgen den allgemeinen Regeln der Forderungsübertragung."
      (.all [base, p.costsGuard]) (.occurred t),
   branch "1159-section-892-excluded-for-this-claim" [arrearsFaithSource] p.id
      "Für den bezeichneten Anspruchsausschnitt findet § 892 keine Anwendung."
      (.all [base, p.section1159 arrears t]) (.occurred t)]

structure GeneralAssignment where
  id : String
  slice : String
  mortgage : String
  assignor : String
  assignee : String
  agreement : Observation := .unknown
  agreedWithLegalEffect : Evidence := .unknown
  entitlementAndAssignabilityEstablished : Evidence := .unknown
  deriving Repr

def generalArrearsAssignmentRule (m : MortgageRef) (p : ClaimSlice) (arrears : ArrearsStatus) (f : GeneralAssignment) : Branch String :=
  let refs := [arrearsSource, costsSource, assignmentSource, successionSource]
  branch "1159-398-assignee-acquires-exact-arrears-or-cost-claim" refs p.id
    s!"Die genau bezeichnete Forderung auf Rückstände oder Kosten geht durch die nach allgemeinen Regeln geprüfte Abtretung auf {f.assignee} über."
    (.all [p.scope m refs,
      .check "Abtretungsvertrag betrifft die identische Schuld und zwei bestimmte verschiedene Gläubiger"
        (!f.id.isEmpty && f.slice == p.id && f.mortgage == p.mortgage && !f.assignor.isEmpty &&
          !f.assignee.isEmpty && f.assignor != f.assignee),
      f.agreement.seen m.asOf "Abtretungsvertrag über die bestimmte Einzelforderung ist zustande gekommen" refs,
      premise "Einigung hat die im konkreten Fall erforderliche rechtliche Qualität" f.agreedWithLegalEffect refs,
      premise "Bisherige Gläubigerstellung und Übertragbarkeit sind einschließlich etwaiger Ausschlussgründe geprüft"
        f.entitlementAndAssignabilityEstablished refs,
      assignedTime f.agreement refs "Zeitpunkt der rechtlich maßgeblichen Abtretung" (p.section1159 arrears)]) f.agreement

inductive ActualKnowledge where
  | firstLearned (atTime : Observation) (positiveKnowledgeOfExactTransfer : Evidence)
  | noKnowledgeThrough (horizon : Moment) (reliablyNoKnowledge : Evidence)
  | unknown | disputed
  deriving Repr

structure Change where
  mortgage : MortgageRef
  id : String
  slice : String
  previous : String
  successor : String
  registry : String
  transfer : Observation := .unknown
  effectiveTransferOfThisSlice : Evidence := .unknown
  representsOwnerInMortgageRelation : Evidence := .unknown
  knowledge : ActualKnowledge := .unknown
  deriving Repr

def Change.guard (c : Change) (p : ClaimSlice) (refs : List String) : Guard :=
  .all [p.scope c.mortgage refs,
    .check "Vorgang und Gläubigerwechsel sind konkret derselben Einzelforderung und Hypothek zugeordnet"
      (!c.id.isEmpty && c.slice == p.id && !c.previous.isEmpty && !c.successor.isEmpty &&
        c.previous != c.successor && !c.registry.isEmpty),
    c.transfer.seen c.mortgage.asOf "Der konkret bezeichnete Gläubigerwechsel liegt vor" refs,
    premise "Übergang erfasst die gerade bezeichnete einzelne Forderungs- oder Haftungsposition"
      c.effectiveTransferOfThisSlice refs,
    premise "Prüfung betrifft den konkreten Eigentümer in seinem dinglichen Verhältnis zum neuen Gläubiger"
      c.representsOwnerInMortgageRelation refs]

private def Change.confirmedKnowledge (c : Change) (event : Observation) (actual : Evidence) (refs : List String) : Guard :=
  let chronological := match event, c.transfer with
    | .occurred learned, .occurred changed =>
      if learned.noLaterThan changed && !sameMoment learned changed then
        premise "Die behauptete tatsächliche Kenntnis liegt vor der belegten Übertragung" .disputed refs
      else .top
    | _, _ => order c.transfer event refs
  .all [chronological, event.seen c.mortgage.asOf "Erste tatsächliche Kenntnis des Eigentümers von genau dieser Übertragung" refs,
    premise "Kenntnis dieser tatsächlich bewirkten Übertragung ist rechtlich aufgeklärt"
      (match actual with | .no => .unknown | other => other) refs]

private def Change.knowledgeAt (c : Change) (atTime : Moment) (refs : List String) : Guard :=
  let label := "Der Eigentümer kannte beim einzeln bezeichneten Vorgang genau die geprüfte Abtretung"
  match c.knowledge with
  | .firstLearned event actual => match event.when? with
    | some learned =>
      let chronology := c.confirmedKnowledge event actual refs
      if chronology.established then
        if sameMoment learned atTime then gap (label ++ ". Reihenfolge an gleicher Zeitmarke ist offen") refs
        else .check label (learned.noLaterThan atTime)
      else if chronology.premises.any (·.evidence == .disputed) then premise label .disputed refs
      else gap label refs
    | none => match event with
      | .disputed => premise label .disputed refs
      | _ => gap label refs
  | .noKnowledgeThrough horizon reliable =>
    if atTime.noLaterThan horizon && horizon.noLaterThan c.mortgage.asOf && reliable == .yes then premise label .no refs
    else if reliable == .disputed then premise label .disputed refs
    else gap label refs
  | .unknown => gap label refs
  | .disputed => premise label .disputed refs

def Change.inEarlyAccessoryWindow (c : Change) (p : ClaimSlice) (arrears : ArrearsStatus) : Guard :=
  let refs := [earlyAccessorySource]
  let dueWithin := assignedTime p.due refs "Rechtlich festgestellter Fälligkeitszeitpunkt der Nebenleistung" fun due =>
    match c.knowledge with
    | .firstLearned known actual =>
      let verified := c.confirmedKnowledge known actual refs
      if verified.established then .all [verified,
          assignedTime known refs "Für das Kenntnisquartal maßgeblicher Tag" fun day =>
            .check "Fälligkeit liegt spätestens am letzten Kalendertag des auf das Kenntnisquartal folgenden Vierteljahrs"
              (!MortgageOwnerSatisfaction.afterFollowingQuarter day.day due.day)]
      else if verified.premises.any (·.evidence == .disputed) then
        premise "Vor der Quartalsberechnung ist der behauptete Kenntniszeitpunkt zu klären" .disputed refs
      else gap "Rechtlich erheblicher Kenntniszeitpunkt für die Quartalsgrenze ist zu belegen" refs
    | .noKnowledgeThrough horizon verified => .all [
        premise "Fehlende positive Kenntnis bis zum bezeichneten Tag ist ausdrücklich festgestellt"
          (match verified with | .no => .unknown | other => other) refs,
        .check "Negativer Kenntnisbefund liegt innerhalb des Bewertungszeitraums" (horizon.noLaterThan c.mortgage.asOf),
        if MortgageOwnerSatisfaction.afterFollowingQuarter horizon.day due.day then
          gap "Fälligkeit liegt nach dem Folgequartal der belegten Untergrenze der Kenntnis. Ein späterer Kenntniserwerb kann die Grenze verschieben." refs
        else
          .assumed "Der Schutz erfasst die Fälligkeit bis zum Folgequartal des frühestmöglichen Kenntniserwerbs auch bei noch nicht belegtem späteren Erwerb"
            true refs]
    | .unknown => gap "Erster Kenntniszeitpunkt des konkret betroffenen Eigentümers ist offen" refs
    | .disputed => premise "Erster Kenntniszeitpunkt des Eigentümers ist streitig" .disputed refs
  .all [c.guard p refs,
    premise "Forderungsausschnitt ist Zins oder andere Nebenleistung" p.isInterestOrAccessory refs,
    premise "Fälligkeit der bezeichneten zukünftigen Leistung ist rechtlich bestimmt" p.dueLegallyFixed refs,
    order c.transfer p.due refs,
    assignedTime c.transfer refs "Rückstandsausschluss bei der konkreten Übertragung" fun t => .deny (p.arrearsAt arrears t refs),
    dueWithin]

def earlyAccessoryRule (c : Change) (p : ClaimSlice) (arrears : ArrearsStatus) : Branch String :=
  branch "1158-apply-sections-406-408-to-this-near-term-accessory" [earlyAccessorySource] p.id
    "Für das Rechtsverhältnis des Eigentümers zum neuen Gläubiger gelten hinsichtlich dieser Einzelleistung die §§ 406 bis 408."
    (c.inEarlyAccessoryWindow p arrears) c.transfer

structure ExistingObjection where
  id : String
  slice : String
  owner : String
  againstPrior : String
  legallyGrounded : Observation := .unknown
  fromFormerClaimRelationship : Evidence := .unknown
  nowAvailableInThisScope : Evidence := .unknown
  deriving Repr

def ExistingObjection.protected (c : Change) (p : ClaimSlice) (o : ExistingObjection) : Guard :=
  let refs := [preexistingDefenseSource]
  .all [c.guard p refs,
    .check "Einwendung gehört zur identischen Einzelforderung und zu diesem Verhältnis vor der Abtretung"
      (!o.id.isEmpty && o.slice == p.id && o.owner == c.mortgage.owner && o.againstPrior == c.previous),
    o.legallyGrounded.seen c.mortgage.asOf "Rechtsgrund der Einwendung ist zeitlich festgestellt" refs,
    order o.legallyGrounded c.transfer refs,
    premise "Einwendung war im einschlägigen Rechtsverhältnis gegen den bisherigen Gläubiger begründet"
      o.fromFormerClaimRelationship refs,
    premise "Einwendung steht dem Eigentümer gegenüber der bezeichneten Forderung nach den übrigen Regeln zu"
      o.nowAvailableInThisScope refs]

structure SetoffDefense where
  id : String
  slice : String
  owner : String
  againstPrior : String
  counterclaim : String
  acquired : Observation := .unknown
  due : Observation := .unknown
  requirementsApartFromChange : Evidence := .unknown
  deriving Repr

private def SetoffDefense.specialMaturityBar (c : Change) (p : ClaimSlice) (r : SetoffDefense) : Guard :=
  let refs := [setoffSource]
  let strictlyLaterThanClaim := .all [
    premise "Fälligkeitsdatum der abgetretenen Einzelforderung ist rechtlich bestimmt" p.dueLegallyFixed refs,
    assignedTime p.due refs "Fälligkeitszeitpunkt der abgetretenen Einzelforderung" fun assignedDue =>
      assignedTime r.due refs "Eingetretene Fälligkeit der Gegenforderung" fun counterDue =>
        .check "Gegenforderung wird später als die abgetretene Forderung fällig" (!counterDue.noLaterThan assignedDue)]
  let strictlyAfterKnowledge := assignedTime r.due refs "Fälligkeit der Gegenforderung im Vergleich zur Kenntnis" fun counterDue =>
    match c.knowledge with
    | .firstLearned known actual =>
      let verified := c.confirmedKnowledge known actual refs
      if verified.established then .all [verified,
          assignedTime known refs "Für die Gegenforderung maßgeblicher Kenntniszeitpunkt" fun knownAt =>
            .check "Gegenforderung wird erst nach Erlangung der Kenntnis fällig" (!counterDue.noLaterThan knownAt)]
      else if verified.premises.any (·.evidence == .disputed) then
        premise "Kenntniszeitpunkt für die Fälligkeitsprüfung ist streitig" .disputed refs
      else gap "Rechtlich erheblicher Kenntniszeitpunkt für die Fälligkeitsprüfung ist zu belegen" refs
    | _ => c.knowledgeAt counterDue refs
  .all [strictlyLaterThanClaim, strictlyAfterKnowledge]

def SetoffDefense.protected (c : Change) (p : ClaimSlice) (r : SetoffDefense) : Guard :=
  let refs := [setoffSource]
  .all [c.guard p refs,
    .check "Gegenforderung ist genau dem Eigentümer gegen den bisherigen Gläubiger zugeordnet"
      (!r.id.isEmpty && r.slice == p.id && r.owner == c.mortgage.owner && r.againstPrior == c.previous &&
        !r.counterclaim.isEmpty && r.counterclaim != p.id),
    r.acquired.seen c.mortgage.asOf "Eigentümer erwirbt die Gegenforderung" refs,
    r.due.seen c.mortgage.asOf "Gegenforderung ist rechtlich fällig geworden" refs,
    premise "Die übrigen Voraussetzungen der Aufrechnung sind geprüft" r.requirementsApartFromChange refs,
    assignedTime r.acquired refs "Kenntnis bei Erwerb der Gegenforderung" (fun t => .deny (c.knowledgeAt t refs)),
    .deny (r.specialMaturityBar c p)]

inductive RepeatedSuccessionCase where
  | anotherAssignment | courtTransfer | priorAcknowledgesByLaw
  deriving Repr

structure FurtherSuccession where
  act : String
  originalChange : String
  slice : String
  previous : String
  third : String
  event : Observation := .unknown
  kind : RepeatedSuccessionCase
  actsAsRecorded : Evidence := .unknown
  acknowledgedStatutoryTransfer : Observation := .unknown
  deriving Repr

private def FurtherSuccession.source (f : FurtherSuccession) : String :=
  match f.kind with | .anotherAssignment => repeatedSource | _ => equivalentSource

inductive SubsequentActKind where
  | performance
  | transaction
  | litigation (finalJudgment : Observation) (aboutThisClaimAndBinding : Evidence)
  deriving Repr

structure SubsequentAct where
  id : String
  change : String
  slice : String
  owner : String
  addressee : String
  act : Observation := .unknown
  kind : SubsequentActKind
  legallyRelatedToThisClaim : Evidence := .unknown
  via : Option FurtherSuccession := none
  deriving Repr

private def SubsequentAct.sources (o : SubsequentAct) : List String :=
  (match o.kind with | .litigation .. => [judgmentSource] | _ => [performanceSource]) ++
    (o.via.map (fun v => [v.source])).getD []

def SubsequentAct.protected (c : Change) (p : ClaimSlice) (o : SubsequentAct) : Guard :=
  let refs := o.sources
  let recipient := match o.via with
    | none => .check "Leistung, Rechtsgeschäft oder Rechtsstreit betrifft den bisherigen Gläubiger"
        (o.addressee == c.previous)
    | some next => .all [
        .check "Weitere Zuordnung betrifft dieselbe Forderung und denselben bisherigen Gläubiger"
          (!next.act.isEmpty && next.originalChange == c.id && next.slice == p.id && next.previous == c.previous &&
            !next.third.isEmpty && next.third != c.previous && next.third != c.successor && next.third == o.addressee),
        next.event.seen c.mortgage.asOf "Weitere Abtretung, Überweisung oder Anerkennung wurde vorgenommen" refs,
        order c.transfer next.event refs true, order next.event o.act refs true,
        match next.kind with
        | .priorAcknowledgesByLaw => order next.acknowledgedStatutoryTransfer next.event refs
        | _ => .top,
        premise "Die konkret bezeichnete Handlung entspricht ihrer rechtlich geprüften Alternative des § 408"
          next.actsAsRecorded refs]
  let result := match o.kind with
    | .litigation judgment effective => Guard.all [
        judgment.seen c.mortgage.asOf "Rechtskräftiges Urteil über die Forderung erging im bezeichneten Rechtsstreit" refs,
        order o.act judgment refs true,
        premise "Rechtskraft und Bezug zur gleichen Forderung und zur konkreten Rechtshängigkeit sind belegt" effective refs]
    | .performance | .transaction => .top
  .all [c.guard p refs,
    .check "Vorgang betrifft die gleiche Forderung und Rechtsstellung des Eigentümers"
      (!o.id.isEmpty && o.change == c.id && o.slice == p.id && o.owner == c.mortgage.owner),
    o.act.seen c.mortgage.asOf "Teilzahlung, Rechtsgeschäft oder Eintritt der Rechtshängigkeit ist belegt" refs,
    order c.transfer o.act refs true, recipient,
    premise "Der Vorgang ist der Forderung im rechtlich maßgeblichen Umfang zugeordnet" o.legallyRelatedToThisClaim refs,
    assignedTime o.act refs "Kenntnis des Eigentümers bei Leistung, Vertragsschluss oder Eintritt der Rechtshängigkeit"
      (fun t => .deny (c.knowledgeAt t refs)), result]

structure PactDefense where
  id : String
  change : String
  slice : String
  mortgage : String
  basis : String
  originalPartyOnOwnerSide : String
  assessingOwner : String
  originalCreditor : String
  grounded : Observation := .unknown
  legalTieBetweenOwnerAndFormerCreditor : Evidence := .unknown
  thisOwnerCanInvokeAgainstThisMortgage : Evidence := .unknown
  deriving Repr

def PactDefense.survivesTransfer (c : Change) (p : ClaimSlice) (d : PactDefense) : Guard :=
  let refs := [survivalSource]
  .all [c.guard p refs,
    .check "Einrede, ursprüngliches Rechtsverhältnis, beide Gläubiger und betroffener Eigentümer sind konkret zugeordnet"
      (!d.id.isEmpty && !d.basis.isEmpty && d.change == c.id && d.slice == p.id && d.mortgage == p.mortgage &&
        !d.originalPartyOnOwnerSide.isEmpty && d.assessingOwner == c.mortgage.owner &&
        d.originalCreditor == c.previous),
    order d.grounded c.transfer refs,
    premise "Rechtsverhältnis zwischen der Eigentümerseite und dem bisherigen Gläubiger ist ausdrücklich als Grundlage belegt"
      d.legalTieBetweenOwnerAndFormerCreditor refs,
    premise "Die konkret bezeichnete materiell-rechtliche Einrede steht dem geprüften Eigentümer heute gegen diese Hypothek zu"
      d.thisOwnerCanInvokeAgainstThisMortgage refs]

def pactSurvivalRule (c : Change) (p : ClaimSlice) (d : PactDefense) : Branch String :=
  branch "1157-owner-pact-defense-follows-the-mortgage-in-principle" [survivalSource] d.id
    "Diese Einrede aus dem Verhältnis mit dem bisherigen Gläubiger kann grundsätzlich auch dem neuen Gläubiger entgegengesetzt werden."
    (d.survivesTransfer c p) c.transfer

inductive ProtectedObjection where
  | preexisting (defense : ExistingObjection)
  | setoff (defense : SetoffDefense)
  | act (transaction : SubsequentAct)
  | pact (defense : PactDefense)
  | other | unknown | disputed
  deriving Repr

def ProtectedObjection.guard (o : ProtectedObjection) (c : Change) (p : ClaimSlice) : Guard :=
  match o with
  | .preexisting d => d.protected c p
  | .setoff d => d.protected c p
  | .act d => d.protected c p
  | .pact d => d.survivesTransfer c p
  | .other => .bottom
  | .unknown => gap "Nach §§ 404, 406 bis 408 oder 1157 konkret zustehende Einwendung" [earlyAccessoryFaithSource]
  | .disputed => premise "Einordnung dieser Eigentümereinwendung ist streitig" .disputed [earlyAccessoryFaithSource]

def earlyAccessoryFaithRule (c : Change) (p : ClaimSlice) (arrears : ArrearsStatus)
    (defense : ProtectedObjection) : Branch String :=
  let refs := [earlyAccessoryFaithSource]
  branch "1158-section-892-unavailable-against-this-protected-objection" refs p.id
    "Der Gläubiger kann sich gegenüber dieser konkret geschützten Einwendung des Eigentümers nicht auf § 892 berufen."
    (.all [c.inEarlyAccessoryWindow p arrears, defense.guard c p]) c.transfer

def protectedClaimRules (c : Change) (p : ClaimSlice) (arrears : ArrearsStatus)
    (defense : ProtectedObjection) : List (Branch String) :=
  let refs := [earlyAccessorySource, arrearsSource, costsSource]
  let scope := Guard.any [c.inEarlyAccessoryWindow p arrears,
    assignedTime c.transfer refs "Einordnung bei der konkreten Übertragung" (p.section1159 arrears)]
  let supported := Guard.all [scope, defense.guard c p]
  match defense with
  | .preexisting d => [branch "404-owner-can-assert-existing-objection-on-this-slice" [preexistingDefenseSource] d.id
      "Der Eigentümer kann dem neuen Gläubiger die bezeichnete bereits begründete Einwendung zur Einzelforderung entgegensetzen." supported c.transfer]
  | .setoff d => [branch "406-owner-can-set-off-against-assignee-on-this-slice" [setoffSource] d.id
      "Die Voraussetzungen des besonderen Aufrechnungsschutzes sind hinsichtlich dieser Gegenforderung erfüllt. Eine wirksame Ausübung wird gesondert beurteilt." supported d.due]
  | .act d => [branch (match d.kind with
      | .performance => "407-assignee-must-respect-performance"
      | .transaction => "407-assignee-must-respect-transaction"
      | .litigation .. => "407-assignee-must-respect-final-judgment")
      d.sources d.id
      (match d.kind with
        | .performance => "Der Gläubiger muss die bezeichnete bewirkte Leistung im rechtlich nachgewiesenen Umfang gegen sich gelten lassen."
        | .transaction => "Der Gläubiger muss das bezeichnete Rechtsgeschäft im rechtlich nachgewiesenen Umfang gegen sich gelten lassen."
        | .litigation .. => "Der Gläubiger muss das rechtskräftige Urteil über die bezeichnete Forderung gegen sich gelten lassen.")
      supported (match d.kind with | .litigation judgment _ => judgment | _ => d.act)]
  | .pact d => [pactSurvivalRule c p d]
  | _ => []

structure DefenseTitleAcquisition where
  defense : String
  change : String
  acquisition : LandRegisterPresumptions.Acquisition
  concernedPreciselyThisPactDefense : Evidence := .unknown
  letter : LetterForm := .unknown
  expectedLetter : String
  inaccuracyVisibleOnLetter : Evidence := .unknown
  objectionVisibleOnLetter : Evidence := .unknown
  deriving Repr

private def DefenseTitleAcquisition.corresponds (r : DefenseTitleAcquisition) (c : Change) (d : PactDefense) : Bool :=
  let u := r.acquisition.reliance
  let target := LandRegisterPresumptions.Subject.landRight c.mortgage.land.id c.mortgage.id
  r.defense == d.id && r.change == c.id && r.acquisition.acquired == target &&
    u.book.subject == target && u.book.registry == c.registry && u.person == c.successor &&
    some u.completion.atTime == asTick c.transfer && some u.asOf == c.mortgage.asOf.tick?

private def DefenseTitleAcquisition.noPaperDisclosure (r : DefenseTitleAcquisition) (c : Change) : Guard :=
  let refs := [defensePaperSource]
  match r.letter with
  | .book excluded => premise "Für den geprüften Vorgang war die Erteilung des Hypothekenbriefs ausgeschlossen"
      (match excluded with | .no => .unknown | other => other) refs
  | .letter paper issued legitimate =>
    let attribution := Guard.all [.check "Die Angaben stammen von dem für diesen Vorgang maßgeblichen Brief"
        (!paper.isEmpty && paper == r.expectedLetter),
      order issued c.transfer refs,
      premise "Authentischer Brief betrifft diese Hypothek" legitimate refs]
    if attribution.established then .all [attribution,
        .deny (premise "Die konkrete Unrichtigkeit geht aus diesem Brief oder einem Vermerk hervor"
          r.inaccuracyVisibleOnLetter refs),
        .deny (premise "Ein gleichgestellter Widerspruch geht aus diesem Brief oder einem Vermerk hervor"
          r.objectionVisibleOnLetter refs)]
    else if attribution.premises.any (·.evidence == .disputed) then
      premise "Zeitlich einschlägiger Brief für diese konkrete Gutglaubensprüfung ist streitig" .disputed refs
    else gap "Zeitlich einschlägiger Brief für diese konkrete Gutglaubensprüfung ist noch zuzuordnen" refs
  | .unknown => gap "Einschlägiger Brief oder Ausschluss der Briefform für Erwerb mit der Einrede" refs
  | .disputed => premise "Einschlägiger Brief und daraus ersichtlicher Zustand sind streitig" .disputed refs

inductive DefenseTrustReview where
  | acquisition (r : DefenseTitleAcquisition)
  | noApplicableProtection (researchedAndExcluded : Evidence)
  | unknown | disputed
  deriving Repr

private def DefenseTrustReview.hasPublicFaith (v : DefenseTrustReview) (c : Change) (p : ClaimSlice)
    (arrears : ArrearsStatus) (d : PactDefense) : Guard :=
  let refs := [defenseTrustSource, defensePaperSource]
  let cannotInvokePublicFaith := Guard.any [c.inEarlyAccessoryWindow p arrears,
    assignedTime c.transfer refs "Rückstand oder Kosten zum maßgeblichen Forderungsübergang" (p.section1159 arrears)]
  let qualifies := match v with
    | .acquisition r =>
      if r.corresponds c d then Guard.all [
          premise "Gutglaubensprüfung erfasst rechtlich gerade diese im Eigentümerverhältnis begründete Einrede"
            (match r.concernedPreciselyThisPactDefense with | .no => .unknown | other => other) refs,
          (LandRegisterPresumptions.acquisitionGoodFaithRule r.acquisition).guard, r.noPaperDisclosure c]
      else gap "Die Grundbuchprüfung betrifft nicht nachweislich genau diese Einrede, Hypothek und Erwerbszeit" refs
    | .noApplicableProtection checked =>
      .deny (premise "Nach ausdrücklicher rechtlicher Beurteilung greift für diesen Erwerb hinsichtlich der Einrede kein Gutglaubensschutz nach § 892 ein"
        (match checked with | .no => .unknown | other => other) refs)
    | .unknown => gap "Konkreter Gutglaubensschutz hinsichtlich der Einrede ist festzustellen" refs
    | .disputed => premise "Gutglaubensschutz hinsichtlich der konkreten Einrede ist streitig" .disputed refs
  .all [.deny cannotInvokePublicFaith, qualifies]

def pactTrustRules (c : Change) (p : ClaimSlice) (arrears : ArrearsStatus) (d : PactDefense)
    (v : DefenseTrustReview) : List (Branch String) :=
  let initial := d.survivesTransfer c p
  let reliance := v.hasPublicFaith c p arrears d
  [pactSurvivalRule c p d,
   branch "1157-public-faith-displaces-this-owner-pact-defense"
      [defenseTrustSource, defensePaperSource] d.id
      "Der nachgewiesene Gutglaubensschutz dieses Erwerbs steht der betreffenden Einrede gegenüber dem neuen Gläubiger entgegen."
      (.all [initial, reliance]) c.transfer,
   branch "1157-owner-pact-defense-effective-against-new-creditor"
      [survivalSource, defenseTrustSource, defensePaperSource] d.id
      "Der Eigentümer kann dem bezeichneten neuen Gläubiger die konkret geprüfte Einrede im ermittelten Umfang entgegensetzen."
      (.all [initial, .deny reliance]) c.transfer]

structure DefenseCorrection where
  defense : String
  evidenceIsAboutThisPactDefense : Evidence := .unknown
  use : CorrectionUse
  deriving Repr

def pactCorrectionRules (c : Change) (p : ClaimSlice) (d : PactDefense) (f : DefenseCorrection) : List (Branch String) :=
  let m := c.mortgage
  let source := defenseCorrectionSource
  let root := Guard.all [d.survivesTransfer c p,
    .check "Berichtigung betrifft die konkret bezeichnete Einrede" (f.defense == d.id),
    premise "Die Grundbuchkorrektur betrifft rechtlich genau die bezeichnete Eigentümereinrede"
      f.evidenceIsAboutThisPactDefense [source]]
  let exactlySubject (subject : LandRegisterPresumptions.Subject) (registry : String) : Guard :=
    .check "Hypothek, Grundstück und Eintragungsstelle sind identisch"
      (subject == .landRight m.land.id m.id && registry == c.registry)
  let time (ref : Tick) : Guard := match m.asOf.tick? with
    | some t => .check "Die Berichtigung ist auf denselben Bewertungszeitpunkt bezogen" (ref == t)
    | none => gap "Zeitbezug zwischen Grundbuchkorrektur und Eigentümereinrede" [source]
  let correction (r : LandRegisterPresumptions.CorrectionCase) :=
    Guard.all [exactlySubject r.book.subject r.book.registry, time r.asOf]
  let plan (r : LandRegisterCorrection.CorrectionPlan) := exactlySubject r.subject r.registry
  let wrap (specific : Guard) (b : Branch String) : Branch String := {
    b with
    sources := source :: b.sources
    guard := .all [root, specific, b.guard] }
  match f.use with
  | .consent r => [wrap (correction r) (LandRegisterPresumptions.correctionClaimRule r)]
  | .priorEntry r => [wrap (correction r.correction) (LandRegisterCorrection.preEntryDutyRule r)]
  | .certificate r => [wrap (.all [plan r.plan, time r.asOf]) (LandRegisterCorrection.presentationClaimRule r)]
  | .costs r => [wrap (plan r.plan) (LandRegisterCorrection.defaultCostRule r),
      wrap (plan r.plan) (LandRegisterCorrection.alternateCostRule r)]
  | .limitation route =>
    let scope := match route with
      | .consent r => correction r
      | .priorEntry r => correction r.correction
      | .presentation r => .all [plan r.plan, time r.asOf]
    [wrap scope (LandRegisterCorrection.correctionUnprescribableRule route)]
  | .objection r =>
    let scope := Guard.all [correction r.correction, time r.asOf]
    [LandRegisterCorrection.objectionOptionRule r, LandRegisterCorrection.objectionOrderRule r,
     LandRegisterCorrection.objectionAuthorizationRule r, LandRegisterCorrection.objectionDangerExemptionRule r,
     LandRegisterCorrection.registeredObjectionRule r].map (wrap scope)

inductive AssertionKind where
  | pursuit | termination | reminder | other | unknown | disputed
  deriving BEq, Repr

structure HypothecAssertion where
  id : String
  mortgage : String
  land : String
  slice : String
  creditor : String
  toOwner : String
  kind : AssertionKind := .unknown
  received : Observation := .unknown
  creditorAtThisAct : Evidence := .unknown
  ownerAtThisAct : Evidence := .unknown
  legallyConcernsEnforcementOfThisMortgage : Evidence := .unknown
  deriving Repr

def HypothecAssertion.guard (s : HypothecAssertion) (m : MortgageRef) (p : ClaimSlice) : Guard :=
  let refs := [presentLetterSource, presentChainSource]
  .all [p.scope m refs,
    .check "Handlung betrifft genau den zugeordneten Anspruch, das Grundstück und die konkrete Hypothek"
      (!s.id.isEmpty && s.mortgage == m.id && s.land == m.land.id && s.slice == p.id &&
        !s.creditor.isEmpty && !s.toOwner.isEmpty && s.creditor != s.toOwner),
    s.received.seen m.asOf "Dingliche Geltendmachung oder bezeichnete Erklärung ist beim Eigentümer erfolgt" refs,
    premise "Die handelnde Person war im maßgeblichen Vorgang Gläubiger der geprüften Hypothekenposition"
      s.creditorAtThisAct refs,
    premise "Die empfangende Person war im maßgeblichen Vorgang Eigentümer dieses Grundstücks" s.ownerAtThisAct refs,
    premise "Handlung betrifft gerade die Geltendmachung oder Vorbereitung der Verwertung dieser Hypothek"
      s.legallyConcernsEnforcementOfThisMortgage refs]

private def HypothecAssertion.isKind (s : HypothecAssertion) (k : AssertionKind) (refs : List String) : Guard :=
  match s.kind with
  | .unknown => gap "Der konkrete Vorgang ist als Geltendmachung, Kündigung oder Mahnung einzuordnen" refs
  | .disputed => premise "Art der konkret zugeordneten Handlung ist streitig" .disputed refs
  | selected => .check "Vorgang gehört zur bezeichneten rechtlichen Handlungskategorie" (selected == k)

structure CreditorRegistration where
  mortgage : String
  land : String
  claimant : String
  atTime : Moment
  enteredForThisHypothec : Evidence := .unknown
  deriving Repr

private def CreditorRegistration.guard (r : CreditorRegistration) (s : HypothecAssertion) (t : Moment) : Guard :=
  let refs := [presentChainSource]
  let label := "Gläubiger war bei genau dieser Geltendmachung für die Hypothek im Grundbuch eingetragen"
  if r.mortgage == s.mortgage && r.land == s.land && r.claimant == s.creditor && sameMoment r.atTime t then
    premise label r.enteredForThisHypothec refs
  else gap "Grundbuchbefund ist dem handelnden Gläubiger und der Hypothek bei diesem Vorgang zuzuordnen" refs

structure PresentedLetter where
  paper : String
  mortgage : String
  eventForAssertion : String
  fromCreditor : String
  toOwner : String
  presented : Observation := .unknown
  countsAsProperPresentationHere : Evidence := .unknown
  deriving Repr

structure PresentedChain where
  documentaryProof : CertificateChain
  eventForAssertion : String
  byCreditor : String
  toOwner : String
  presented : Observation := .unknown
  allRelevantDocumentsActuallyPresented : Evidence := .unknown
  deriving Repr

structure PresentationHistory where
  inspectedAction : String
  letters : List PresentedLetter := []
  chains : List PresentedChain := []
  recordedThrough : Observation := .unknown
  letterProductionsCompletelyInspected : Evidence := .unknown
  chainProductionsCompletelyInspected : Evidence := .unknown
  deriving Repr

private def PresentationHistory.otherProduction (h : PresentationHistory) (m : MortgageRef) (s : HypothecAssertion)
    (complete : Evidence) (refs : List String) : Guard :=
  let label := "Weitere einschlägige Urkundenvorlage bis zu dieser Handlung"
  match h.recordedThrough, s.received with
  | .occurred horizon, .occurred needed =>
    if h.inspectedAction == s.id && needed.noLaterThan horizon && horizon.noLaterThan m.asOf then
      premise label (match complete with | .yes => .no | .disputed => .disputed | _ => .unknown) refs
    else gap (label ++ " ist bisher nicht vollständig aufgeklärt") refs
  | .disputed, _ | _, .disputed => premise label .disputed refs
  | _, _ => gap label refs

private def PresentedLetter.qualifies (l : PresentedLetter) (s : HypothecAssertion) (paper : String) (t : Moment) : Guard :=
  let refs := [presentLetterSource]
  .all [.check "Vorlage stammt vom betreffenden Gläubiger und betrifft genau diesen Vorgang"
      (l.mortgage == s.mortgage && l.eventForAssertion == s.id && l.fromCreditor == s.creditor && l.toOwner == s.toOwner),
    l.presented.seen t "Der Brief wurde rechtzeitig tatsächlich vorgelegt" refs,
    if paper.isEmpty || l.paper.isEmpty then gap "Der vorgelegte Brief muss noch zugeordnet werden" refs
    else .check "Gerade der richtige Brief wurde vorgelegt" (l.paper == paper),
    premise "Die beobachtete Vorlage hat die erforderliche rechtliche Qualität für diese Handlung"
      l.countsAsProperPresentationHere refs]

private def PresentedChain.qualifies (l : PresentedChain) (s : HypothecAssertion) (paper : String) (t : Moment) : Guard :=
  let refs := [presentChainSource]
  let certificate := l.documentaryProof
  .all [.check "Urkundenreihe betrifft den handelnden Gläubiger, die richtige Hypothek und denselben Brief zur richtigen Zeit"
      (l.eventForAssertion == s.id && l.byCreditor == s.creditor && l.toOwner == s.toOwner &&
       certificate.holder == s.creditor && certificate.mortgage.id == s.mortgage &&
       certificate.mortgage.land.id == s.land && sameMoment certificate.reviewAt t),
    if paper.isEmpty then gap "Vorgelegte Urkundenreihe muss dem einschlägigen Originalbrief zugeordnet werden" refs
    else .check "Vorgelegte Urkundenreihe betrifft genau den erforderlichen Brief" (certificate.paper == paper),
    certificate.establishesAppearance,
    l.presented.seen t "Urkunden aus der zugehörigen Legitimationskette sind rechtzeitig tatsächlich vorgelegt" refs,
    premise "Der Gläubiger legte im geprüften Vorgang alle nach § 1155 zugeordneten benötigten Urkunden tatsächlich vor"
      l.allRelevantDocumentsActuallyPresented refs]

structure DocumentReview where
  letter : LetterForm := .unknown
  registry : CreditorRegistration
  production : PresentationHistory
  arrears : ArrearsStatus
  deriving Repr

private def isBriefRegime : LetterForm → Evidence
  | .letter .. => .yes
  | .book .yes => .no
  | .book .no | .book .unknown | .unknown => .unknown
  | .book .disputed | .disputed => .disputed

private def paperId : LetterForm → String
  | .letter id _ _ => id
  | _ => ""

private def DocumentReview.scope (r : DocumentReview) (m : MortgageRef) (p : ClaimSlice) (s : HypothecAssertion) : Guard :=
  let refs := [presentLetterSource, documentExceptionSource]
  .all [s.guard m p, premise "Die Erteilung des Hypothekenbriefs ist in der konkreten Rechtslage nicht ausgeschlossen"
      (isBriefRegime r.letter) refs,
    assignedTime s.received refs "Einordnung dieser Einzelforderung beim maßgeblichen Vorgang"
      (fun t => .deny (p.section1159 r.arrears t))]

def DocumentReview.missingLetter (r : DocumentReview) (m : MortgageRef) (s : HypothecAssertion) : Guard :=
  let refs := [presentLetterSource]
  let h := r.production
  assignedTime s.received refs "Vorlage des Briefs beim rechtlich bezeichneten Vorgang" fun t =>
    .deny (.any (h.otherProduction m s h.letterProductionsCompletelyInspected refs ::
      h.letters.map (fun entry => entry.qualifies s (paperId r.letter) t)))

def DocumentReview.missingRequiredChain (r : DocumentReview) (m : MortgageRef) (s : HypothecAssertion) : Guard :=
  let refs := [presentChainSource]
  let h := r.production
  assignedTime s.received refs "Zusätzliche Urkundenvorlage bei genau dieser Handlung" fun t =>
    .all [.deny (r.registry.guard s t),
      .deny (.any (h.otherProduction m s h.chainProductionsCompletelyInspected refs ::
        h.chains.map (fun entry => entry.qualifies s (paperId r.letter) t)))]

private def exemptClaimRule (r : DocumentReview) (m : MortgageRef) (p : ClaimSlice) (s : HypothecAssertion) : Branch String :=
  branch "1160-document-obstacles-excluded-for-section-1159-claim" [documentExceptionSource] p.id
    "Für den bezeichneten Anspruch nach § 1159 gelten § 1160 Absätze 1 und 2 nicht."
    (.all [s.guard m p, assignedTime s.received [documentExceptionSource]
      "Der Anspruch ist bei der konkret bezeichneten Handlung als Rückstand oder Kosten einzuordnen" (p.section1159 r.arrears)])
    s.received

def pursuitDocumentRules (r : DocumentReview) (m : MortgageRef) (p : ClaimSlice) (s : HypothecAssertion) : List (Branch String) :=
  let scope := Guard.all [r.scope m p s, s.isKind .pursuit [presentLetterSource, presentChainSource]]
  let missingLetter := r.missingLetter m s
  let missingChain := r.missingRequiredChain m s
  [branch "1160-owner-may-object-to-pursuit-without-eligible-letter" [presentLetterSource] s.id
      "Der Eigentümer kann der Geltendmachung dieser Hypothek wegen fehlender Vorlage des Hypothekenbriefs widersprechen."
      (.all [scope, missingLetter]) s.received,
   branch "1160-owner-may-object-to-unregistered-creditor-without-eligible-chain" [presentChainSource] s.id
      "Der Eigentümer kann der Geltendmachung durch den konkret nicht eingetragenen Gläubiger wegen fehlender Vorlage der Urkunden nach § 1155 widersprechen."
      (.all [scope, missingChain]) s.received,
   exemptClaimRule r m p s]

inductive RejectionReason where
  | letterNotProduced
  | chainNotProduced
  | missingBoth
  | unrelated | unknown | disputed
  deriving Repr

structure DocumentRejection where
  assertion : String
  owner : String
  toCreditor : String
  event : Observation := .unknown
  reason : RejectionReason := .unknown
  legallyEffectiveRefusal : Evidence := .unknown
  unexcusedDelayExcluded : Evidence := .unknown
  deriving Repr

private def DocumentRejection.guard (d : DocumentRejection) (r : DocumentReview) (m : MortgageRef) (s : HypothecAssertion) : Guard :=
  let refs := [ineffectiveNoticeSource, ineffectiveReminderSource]
  let reason := match d.reason with
    | .letterNotProduced => r.missingLetter m s
    | .chainNotProduced => r.missingRequiredChain m s
    | .missingBoth => .any [r.missingLetter m s, r.missingRequiredChain m s]
    | .unrelated => .bottom
    | .unknown => gap "Zurückweisung erfolgte ausdrücklich wegen des konkret fehlenden Nachweises" refs
    | .disputed => premise "Grund der Zurückweisung ist streitig" .disputed refs
  .all [.check "Zurückweisung stammt vom betroffenen Eigentümer und betrifft die konkrete Handlung desselben Gläubigers"
      (d.assertion == s.id && d.owner == s.toOwner && d.toCreditor == s.creditor),
    d.event.seen m.asOf "Zurückweisung durch den Eigentümer ist tatsächlich erfolgt" refs,
    order s.received d.event refs,
    premise "Zurückweisung ist für genau diese Handlung, Person und Reichweite rechtlich wirksam"
      d.legallyEffectiveRefusal refs,
    premise "Die Zurückweisung erfolgte unter den festgestellten Umständen ohne schuldhaftes Zögern"
      d.unexcusedDelayExcluded refs, reason]

def DocumentReview.barFor (r : DocumentReview) (m : MortgageRef) (p : ClaimSlice) (s : HypothecAssertion)
    (d : DocumentRejection) (kind : AssertionKind) : Guard :=
  .all [r.scope m p s, d.guard r m s, s.isKind kind [ineffectiveNoticeSource, ineffectiveReminderSource]]

def noticeDocumentRules (r : DocumentReview) (m : MortgageRef) (p : ClaimSlice) (s : HypothecAssertion)
    (d : DocumentRejection) : List (Branch String) :=
  [branch "1160-owners-prompt-document-rejection-invalidates-termination" [ineffectiveNoticeSource] s.id
      "Die beanstandete Gläubigerkündigung ist wegen fehlender erforderlicher Urkunden und unverzüglicher Zurückweisung aus diesem Grund unwirksam."
      (r.barFor m p s d .termination) s.received,
   branch "1160-owners-prompt-document-rejection-invalidates-reminder" [ineffectiveReminderSource] s.id
      "Die beanstandete Gläubigermahnung ist wegen fehlender erforderlicher Urkunden und unverzüglicher Zurückweisung aus diesem Grund unwirksam."
      (r.barFor m p s d .reminder) s.received,
   exemptClaimRule r m p s]

def documentClearanceForNotice (r : DocumentReview) (m : MortgageRef) (p : ClaimSlice) (s : HypothecAssertion)
    (d : DocumentRejection) (n : MortgageNotice) : Evidence :=
  let bound := n.id == s.id && n.mortgage == s.mortgage && n.land == s.land && n.claim == p.originatingClaim &&
    n.sender == s.creditor && n.recipient == s.toOwner && s.kind == .termination &&
    d.assertion == s.id && d.owner == s.toOwner && d.toCreditor == s.creditor &&
    match n.received, s.received with
    | .occurred a, .occurred b => sameMoment a b
    | _, _ => false
  if bound && (s.guard m p).established then
    let obstacle := r.barFor m p s d .termination
    if obstacle.established then .no
    else if obstacle.established false then .yes
    else if obstacle.gaps.any (·.evidence == .disputed) then .disputed
    else .unknown
  else .unknown

theorem lateRejectionCannotMakeTerminationOrReminderIneffective (r : DocumentReview) (m : MortgageRef)
    (p : ClaimSlice) (s : HypothecAssertion) (d : DocumentRejection) (kind : AssertionKind)
    (delayed : d.unexcusedDelayExcluded = .no) : (r.barFor m p s d kind).established = false := by
  simp [DocumentReview.barFor, DocumentRejection.guard, Guard.all, Guard.established, premise, Guard.fact, delayed]

private def has (rules : List (Branch String)) (id : String) : Bool :=
  rules.any fun b => b.id == id && b.supported
private def refuted (rules : List (Branch String)) (id : String) : Bool :=
  rules.any fun b => b.id == id && b.guard.established false
private def openBy (rules : List (Branch String)) (id : String) : Bool :=
  rules.any fun b => b.id == id && !b.supported && !(b.guard.established false)

private def day (month : Std.Time.Month.Ordinal) (date : Std.Time.Day.Ordinal) : Moment :=
  ⟨Std.Time.PlainDate.ofYearMonthDayClip 2026 month date, 0⟩
private def happened (month : Std.Time.Month.Ordinal) (date : Std.Time.Day.Ordinal) : Observation := .occurred (day month date)
private def occurrence (label : String) (m : Moment) : PerformanceBreach.Occurrence := ⟨label, m.tick?.getD 0, .yes⟩

private def m : MortgageRef := ⟨"Hypothek M", ⟨"Grundstück P", .land⟩, "Olga", "Gläubigerin Nora", "Forderung F", .yes, day 11 15⟩
private def principal : ClaimSlice := ⟨m.securedClaim, m.id, m.land.id, m.securedClaim, .principal, happened 5 1, .yes, .yes⟩
private def interestOnLimit : ClaimSlice := { principal with
  id := "Zinsteil Z"
  kind := .interest
  due := happened 9 30 }
private def interestAfterLimit : ClaimSlice := { interestOnLimit with due := happened 10 1 }
private def arrears : ClaimSlice := { interestOnLimit with due := happened 2 10 }
private def securedCosts : ClaimSlice := { principal with id := "Kosten K", kind := .costs .yes }
private def noArrearsAtTransfer : ArrearsStatus := ⟨day 3 4, .no⟩
private def inArrearsAtTransfer : ArrearsStatus := ⟨day 3 4, .yes⟩
private def forInterest : Change := ⟨m, "Abtretung A", interestOnLimit.id, "Gabriel", m.creditor, "Grundbuchamt G",
  happened 3 4, .yes, .yes, .firstLearned (happened 4 10) .yes⟩
private def forPrincipal : Change := { forInterest with slice := principal.id }
private def towardPact : PactDefense := ⟨"Eigentümereinrede E", forPrincipal.id, principal.id, m.id, "Sicherungsabrede",
  m.owner, m.owner, forPrincipal.previous, happened 2 1, .yes, .yes⟩
private def pactForInterest : PactDefense := { towardPact with slice := interestOnLimit.id }

private def gSubject : LandRegisterPresumptions.Subject := .landRight m.land.id m.id
private def snapshot (time : Moment) : LandRegisterPresumptions.BookSnapshot :=
  ⟨gSubject, forPrincipal.registry, occurrence "Belegter Buchstand" time, time.tick?.getD 0,
    .entered forPrincipal.previous "Hypothek M laut Buch", .yes⟩
private def initialBook : LandRegisterPresumptions.BookSnapshot := snapshot (day 3 4)
private def registeredBorrower : LandRegisterPresumptions.Reliance := ⟨"Erwerb A", forPrincipal.successor, initialBook,
  occurrence "Vollendung der Abtretung" (day 3 4), .yes, ⟨none, .yes⟩,
  [⟨gSubject, forPrincipal.successor, .inaccuracy, initialBook.stateAt, .no⟩], m.asOf.tick?.getD 0⟩
private def protectionAcquisition : LandRegisterPresumptions.Acquisition := ⟨registeredBorrower, gSubject,
  .legalTransaction, .withoutRegistration, .yes, .yes, .yes⟩
private def title : DefenseTitleAcquisition := ⟨towardPact.id, forPrincipal.id, protectionAcquisition, .yes,
  .letter "Brief B" (happened 1 4) .yes, "Brief B", .no, .no⟩
private def correctionSnapshot : LandRegisterPresumptions.BookSnapshot := {
  snapshot m.asOf with state := .entered forPrincipal.successor "Hypothek ohne den relevanten Einredeninhalt" }
private def correctionCase : LandRegisterPresumptions.CorrectionCase :=
  ⟨correctionSnapshot, ⟨gSubject, correctionSnapshot.stateAt,
    .belongs forPrincipal.successor "Hypothek mit dem relevanten Einredeninhalt", .yes⟩,
    forPrincipal.successor, m.owner, .incorrectlyEnteredRight, .yes, .yes, .no, .yes, correctionSnapshot.stateAt⟩

private def preexisting : ExistingObjection := ⟨"Einwendung P", interestOnLimit.id, m.owner, forInterest.previous,
  happened 2 4, .yes, .yes⟩
private def counter : SetoffDefense := ⟨"Aufrechnungsprüfung G", interestOnLimit.id, m.owner, forInterest.previous, "Gegenforderung H",
  happened 3 15, happened 4 20, .yes⟩
private def futureLaterThanBoth : SetoffDefense := { counter with due := happened 6 1 }
private def act : SubsequentAct := ⟨"Leistung L", forInterest.id, interestOnLimit.id, m.owner, forInterest.previous,
  happened 3 20, .performance, .yes, none⟩
private def finalCaseAct : SubsequentAct := { act with id := "Gerichtsverfahren GV", kind := .litigation (happened 5 5) .yes }
private def purportedNext : FurtherSuccession := ⟨"Weitere Zuordnung W", forInterest.id, interestOnLimit.id, forInterest.previous,
  "Dritte Dora", happened 3 17, .anotherAssignment, .yes, .unknown⟩
private def actToThird : SubsequentAct := { act with addressee := purportedNext.third, via := some purportedNext }
private def formerAcknowledgment : FurtherSuccession := { purportedNext with
  kind := .priorAcknowledgesByLaw
  acknowledgedStatutoryTransfer := happened 3 15 }
private def generalTransfer : GeneralAssignment := ⟨"Abtretung Rückstand", arrears.id, m.id, forInterest.previous,
  m.creditor, forInterest.transfer, .yes, .yes⟩

private def presentedRight : HypothecAssertion := ⟨"Geltendmachung GA", m.id, m.land.id, principal.id, m.creditor, m.owner,
  .pursuit, happened 7 5, .yes, .yes, .yes⟩
private def noticeAct : HypothecAssertion := { presentedRight with kind := .termination }
private def registeredCreditor : CreditorRegistration := ⟨m.id, m.land.id, m.creditor, day 7 5, .yes⟩
private def presentationLedger : PresentationHistory := ⟨presentedRight.id, [], [], happened 8 1, .yes, .yes⟩
private def review : DocumentReview := ⟨.letter "Brief B" (happened 1 4) .yes, registeredCreditor,
  presentationLedger, ⟨day 7 5, .no⟩⟩
private def unregisteredReview : DocumentReview := { review with
  registry := { registeredCreditor with enteredForThisHypothec := .no } }
private def producedLetter : PresentedLetter := ⟨"Brief B", m.id, presentedRight.id, m.creditor, m.owner, happened 7 5, .yes⟩
private def letterOnly : DocumentReview := { unregisteredReview with
  production := { presentationLedger with letters := [producedLetter] } }
private def link : MortgageTransferAndLetterReliance.TransferLink := ⟨"Beglaubigte Erklärung A-B", m.id, m.land.id,
  m.securedClaim, "Brief B", forPrincipal.previous, m.creditor, happened 3 4, happened 3 3, .certifiedAssignment .yes⟩
private def presentationChain : CertificateChain := ⟨m, forPrincipal.registry, "Brief B", snapshot (day 7 5),
  forPrincipal.previous, m.creditor, day 7 5, .principal, .yes, .yes, .yes, [link]⟩
private def producedChain : PresentedChain := ⟨presentationChain, presentedRight.id, m.creditor, m.owner, happened 7 5, .yes⟩
private def fullyProduced : DocumentReview := { unregisteredReview with
  production := { presentationLedger with letters := [producedLetter], chains := [producedChain] } }
private def suppliedLate : DocumentReview := { unregisteredReview with
  production := { presentationLedger with
    letters := [producedLetter]
    chains := [{ producedChain with presented := happened 7 10 }] } }
private def rejected : DocumentRejection := ⟨presentedRight.id, m.owner, m.creditor, happened 7 6, .letterNotProduced, .yes, .yes⟩
private def rejectedForChain : DocumentRejection := { rejected with reason := .chainNotProduced }
private def noticeForPrincipal : MortgageNotice := ⟨noticeAct.id, m.id, m.securedClaim, m.land.id, m.creditor, m.owner, noticeAct.received,
  .creditorToActualOwner .yes, .yes, .yes, .yes, .unknown⟩
private def previousOwnerCase : MortgageOwnerSatisfaction.OwnerCase := ⟨m, "Persönliche Schuldnerin Mia", .ordinary, .yes⟩
private def laterArrearsReview : DocumentReview := { review with arrears := ⟨day 7 5, .yes⟩ }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2600000 in
theorem priorOwnerPactAndRelianceOpposeEachOtherOnlyForTheSameDefense :
    (pactSurvivalRule forPrincipal principal towardPact).supported = true ∧
    has (pactTrustRules forPrincipal principal noArrearsAtTransfer towardPact (.acquisition title))
      "1157-public-faith-displaces-this-owner-pact-defense" = true ∧
    refuted (pactTrustRules forPrincipal principal noArrearsAtTransfer towardPact (.acquisition title))
      "1157-owner-pact-defense-effective-against-new-creditor" = true ∧
    has (pactTrustRules forPrincipal principal noArrearsAtTransfer towardPact
      (.acquisition { title with inaccuracyVisibleOnLetter := .yes })) "1157-owner-pact-defense-effective-against-new-creditor" = true ∧
    openBy (pactTrustRules forPrincipal principal noArrearsAtTransfer towardPact
      (.acquisition { title with expectedLetter := "Anderer Brief C" })) "1157-owner-pact-defense-effective-against-new-creditor" = true ∧
    has (pactTrustRules forInterest interestOnLimit noArrearsAtTransfer pactForInterest (.acquisition title))
      "1157-owner-pact-defense-effective-against-new-creditor" = true ∧
    has (pactCorrectionRules forPrincipal principal towardPact ⟨towardPact.id, .yes, .consent correctionCase⟩)
      "land-correction-consent" = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
theorem nearTermBoundaryIsInclusiveAndDependsOnActualKnowledge :
    (earlyAccessoryRule forInterest interestOnLimit noArrearsAtTransfer).supported = true ∧
    (earlyAccessoryRule forInterest interestAfterLimit noArrearsAtTransfer).guard.established false = true ∧
    (earlyAccessoryRule { forInterest with knowledge := .noKnowledgeThrough (day 4 10) .yes }
      interestOnLimit noArrearsAtTransfer).supported = true ∧
    openBy [earlyAccessoryRule { forInterest with knowledge := .unknown } interestOnLimit noArrearsAtTransfer]
      "1158-apply-sections-406-408-to-this-near-term-accessory" = true ∧
    openBy [earlyAccessoryRule { forInterest with knowledge := .firstLearned (happened 2 20) .yes }
      interestOnLimit noArrearsAtTransfer] "1158-apply-sections-406-408-to-this-near-term-accessory" = true ∧
    (earlyAccessoryFaithRule forInterest interestOnLimit noArrearsAtTransfer (.preexisting preexisting)).supported = true ∧
    (earlyAccessoryFaithRule forInterest interestOnLimit noArrearsAtTransfer
      (.preexisting { preexisting with legallyGrounded := happened 4 8 })).guard.established false = true ∧
    (earlyAccessoryFaithRule forInterest interestOnLimit noArrearsAtTransfer .other).guard.established false = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2600000 in
theorem qualifiedObjectionsAndActionsUseTheirOwnKnowledgeTimes :
    has (protectedClaimRules forInterest interestOnLimit noArrearsAtTransfer (.setoff counter))
      "406-owner-can-set-off-against-assignee-on-this-slice" = true ∧
    refuted (protectedClaimRules forInterest { interestOnLimit with due := happened 5 1 } noArrearsAtTransfer
      (.setoff futureLaterThanBoth)) "406-owner-can-set-off-against-assignee-on-this-slice" = true ∧
    refuted (protectedClaimRules forInterest interestOnLimit noArrearsAtTransfer
      (.setoff { counter with acquired := happened 4 15 })) "406-owner-can-set-off-against-assignee-on-this-slice" = true ∧
    has (protectedClaimRules forInterest interestOnLimit noArrearsAtTransfer (.act act)) "407-assignee-must-respect-performance" = true ∧
    has (protectedClaimRules forInterest interestOnLimit noArrearsAtTransfer (.act finalCaseAct))
      "407-assignee-must-respect-final-judgment" = true ∧
    refuted (protectedClaimRules forInterest interestOnLimit noArrearsAtTransfer (.act { finalCaseAct with act := happened 4 18 }))
      "407-assignee-must-respect-final-judgment" = true ∧
    has (protectedClaimRules forInterest interestOnLimit noArrearsAtTransfer (.act actToThird))
      "407-assignee-must-respect-performance" = true ∧
    has (protectedClaimRules forInterest interestOnLimit noArrearsAtTransfer
      (.act { actToThird with via := some formerAcknowledgment })) "407-assignee-must-respect-performance" = true ∧
    refuted (protectedClaimRules forInterest interestOnLimit noArrearsAtTransfer
      (.act { actToThird with via := some { formerAcknowledgment with acknowledgedStatutoryTransfer := happened 3 18 } }))
      "407-assignee-must-respect-performance" = true ∧
    refuted (protectedClaimRules forInterest interestOnLimit noArrearsAtTransfer
      (.act { actToThird with via := some { purportedNext with event := happened 3 21 } }))
      "407-assignee-must-respect-performance" = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2300000 in
theorem arrearsAndCoveredCostsUseGeneralTransferWithinSeparateScope :
    has (arrearsAndCostsRules m arrears inArrearsAtTransfer (day 3 4)) "1159-arrears-follow-general-assignment-law" = true ∧
    has (arrearsAndCostsRules m arrears inArrearsAtTransfer (day 3 4)) "1159-section-892-excluded-for-this-claim" = true ∧
    has (arrearsAndCostsRules m securedCosts noArrearsAtTransfer (day 3 4)) "1159-cost-reimbursement-follows-general-assignment-law" = true ∧
    openBy (arrearsAndCostsRules m arrears inArrearsAtTransfer (day 8 1)) "1159-arrears-follow-general-assignment-law" = true ∧
    (generalArrearsAssignmentRule m arrears inArrearsAtTransfer generalTransfer).supported = true ∧
    (generalArrearsAssignmentRule m arrears inArrearsAtTransfer
      { generalTransfer with entitlementAndAssignabilityEstablished := .no }).supported = false := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
theorem documentsRequirementAndActualPresentationRetainTheirOwnChronology :
    has (pursuitDocumentRules review m principal presentedRight) "1160-owner-may-object-to-pursuit-without-eligible-letter" = true ∧
    refuted (pursuitDocumentRules review m principal presentedRight)
      "1160-owner-may-object-to-unregistered-creditor-without-eligible-chain" = true ∧
    has (pursuitDocumentRules letterOnly m principal presentedRight) "1160-owner-may-object-to-unregistered-creditor-without-eligible-chain" = true ∧
    refuted (pursuitDocumentRules fullyProduced m principal presentedRight)
      "1160-owner-may-object-to-unregistered-creditor-without-eligible-chain" = true ∧
    has (pursuitDocumentRules suppliedLate m principal presentedRight)
      "1160-owner-may-object-to-unregistered-creditor-without-eligible-chain" = true ∧
    openBy (pursuitDocumentRules { review with production := { presentationLedger with inspectedAction := "Andere Handlung" } }
      m principal presentedRight) "1160-owner-may-object-to-pursuit-without-eligible-letter" = true ∧
    has (pursuitDocumentRules laterArrearsReview m arrears { presentedRight with slice := arrears.id })
      "1160-document-obstacles-excluded-for-section-1159-claim" = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem promptRelevantRejectionChangesNoticeAndReminderButDoesNotRewriteHistory :
    has (noticeDocumentRules review m principal noticeAct rejected)
      "1160-owners-prompt-document-rejection-invalidates-termination" = true ∧
    has (noticeDocumentRules letterOnly m principal { noticeAct with kind := .reminder } rejectedForChain)
      "1160-owners-prompt-document-rejection-invalidates-reminder" = true ∧
    refuted (noticeDocumentRules letterOnly m principal noticeAct rejected)
      "1160-owners-prompt-document-rejection-invalidates-termination" = true ∧
    openBy (noticeDocumentRules review m principal noticeAct { rejected with event := .unknown })
      "1160-owners-prompt-document-rejection-invalidates-termination" = true ∧
    documentClearanceForNotice review m principal noticeAct rejected noticeForPrincipal = .no ∧
    documentClearanceForNotice review m principal noticeAct { rejected with unexcusedDelayExcluded := .no } noticeForPrincipal = .yes ∧
    documentClearanceForNotice review m principal noticeAct rejected { noticeForPrincipal with id := "Andere Kündigung" } = .unknown := by decide

private def demo (id description : String) (findings : List (Branch String)) : PackageCase :=
  { id := "HH-" ++ id, description, findings, asOf := m.asOf.tick? }

def package : Package where
  id := "mortgage-defenses-and-document-requirements"
  title := "Einreden, Nebenleistungen und Urkundenvorlage nach Gläubigerwechsel (§§ 1157–1160 BGB)"
  cases := [
    demo "1157-PREVIOUS-CREDITOR-PACT" "Die fortbestehende Einrede Olgas beruht auf einer Sicherungsabrede mit dem früheren Hypothekengläubiger. Die Urkunde ordnet die Rechtswirkung genau dieser Hypothek zu."
      (pactTrustRules forPrincipal principal noArrearsAtTransfer towardPact (.noApplicableProtection .yes)),
    demo "1157-DEFENSE-ONLY-FROM-ANOTHER-RELATION" "Die geprüfte Sicherungsabrede betraf ein Rechtsverhältnis mit einer anderen Person als dem bisherigen Gläubiger der konkreten Hypothek."
      [pactSurvivalRule forPrincipal principal { towardPact with originalCreditor := "Anderer Gläubiger" }],
    demo "1157-892-EXACT-DEFENSE-DISPLACED" "Nora erwirbt die Hypothek rechtsgeschäftlich. Die geprüfte Einrede wird von dem belegten Vertrauenstatbestand erfasst. Einschlägige Kenntnis und Widerspruch sind bei Vollendung verneint."
      (pactTrustRules forPrincipal principal noArrearsAtTransfer towardPact (.acquisition title)),
    demo "1157-892-PROTECTION-IS-OPEN" "Die materiell entstandene Einrede ist belegt. Der Erwerb des neuen Gläubigers und seine Gutglaubensvoraussetzungen für genau diese Einrede sind noch in Prüfung."
      (pactTrustRules forPrincipal principal noArrearsAtTransfer towardPact .unknown),
    demo "1157-1140-LETTER-DISCLOSES-THE-EXACT-DEFENSE" "Die konkrete Unrichtigkeit geht bei Vollendung aus dem für diese Hypothek maßgeblichen Originalbrief hervor."
      (pactTrustRules forPrincipal principal noArrearsAtTransfer towardPact (.acquisition { title with inaccuracyVisibleOnLetter := .yes })),
    demo "1157-1140-EQUIVALENT-OBJECTION-IN-LETTER" "Der zugeordnete Hypothekenbrief enthält bei Vollendung einen gleichgestellten Widerspruch gegen dieselbe Grundbuchposition."
      (pactTrustRules forPrincipal principal noArrearsAtTransfer towardPact (.acquisition { title with objectionVisibleOnLetter := .yes })),
    demo "1157-WRONG-LETTER-LEAVES-TRUST-OPEN" "Der geprüfte Brief gehört nach ausdrücklicher Zuordnung zu einem anderen Dossier. Der für diesen Erwerb maßgebliche Brief ist noch zuzuordnen."
      (pactTrustRules forPrincipal principal noArrearsAtTransfer towardPact (.acquisition { title with expectedLetter := "Anderer Brief C" })),
    demo "1157-894-CORRECTION-FOR-EXACT-DEFENSE" "Die tatsächliche und die gebuchte Rechtslage weichen hinsichtlich der konkret zugeordneten Eigentümereinrede voneinander ab. Die Zustimmung zur Berichtigung wird aufgrund des einzeln belegten Grundbuchbefunds geprüft."
      (pactCorrectionRules forPrincipal principal towardPact ⟨towardPact.id, .yes, .consent correctionCase⟩),
    demo "1157-894-CORRECTION-FOR-UNRELATED-DEFENSE" "Der Antrag auf Berichtigung benennt eine andere Einrede. Hypothek und Grundstück sind identisch."
      (pactCorrectionRules forPrincipal principal towardPact ⟨"Andere Einrede", .yes, .consent correctionCase⟩),
    demo "1158-LAST-DAY-OF-FOLLOWING-QUARTER" "Olga kennt die Übertragung seit dem 10. April. Der einzeln bezeichnete Zinsanspruch wird am 30. September fällig."
      [earlyAccessoryRule forInterest interestOnLimit noArrearsAtTransfer],
    demo "1158-FIRST-DAY-AFTER-FOLLOWING-QUARTER" "Olga kennt die Übertragung seit dem 10. April. Der einzeln bezeichnete Zinsanspruch wird erst am 1. Oktober fällig."
      [earlyAccessoryRule forInterest interestAfterLimit noArrearsAtTransfer],
    demo "1158-MATURITY-ON-LEGAL-KNOWLEDGE-LOWER-BOUND" "Fehlende Kenntnis ist bis 10. April ausdrücklich belegt und der Zins wird am 30. September fällig. Der genaue spätere Kenntniserwerb ist noch offen."
      [earlyAccessoryRule { forInterest with knowledge := .noKnowledgeThrough (day 4 10) .yes }
        interestOnLimit noArrearsAtTransfer],
    demo "1158-NO-NEGATIVE-EXTRAPOLATION-FROM-LOWER-BOUND" "Fehlende Kenntnis ist bis 10. April ausdrücklich belegt. Bei Fälligkeit am 1. Oktober ist der spätere Kenntniserwerb für die Reichweite entscheidend."
      [earlyAccessoryRule { forInterest with knowledge := .noKnowledgeThrough (day 4 10) .yes }
        interestAfterLimit noArrearsAtTransfer],
    demo "1158-NO-KNOWLEDGE-DATE-AVAILABLE" "Weder ein erster Kenntniszeitpunkt noch ausdrücklich fortdauernde Unkenntnis sind festgestellt."
      [earlyAccessoryRule { forInterest with knowledge := .unknown } interestOnLimit noArrearsAtTransfer],
    demo "1158-ALLEGED-KNOWLEDGE-BEFORE-TRANSFER" "Die Fallakte setzt erste tatsächliche Kenntnis der bereits vollzogenen Übertragung fälschlich vor den Zeitpunkt ihres Abschlusses."
      [earlyAccessoryRule { forInterest with knowledge := .firstLearned (happened 2 20) .yes }
        interestOnLimit noArrearsAtTransfer],
    demo "1158-404-PROTECTED-EXISTING-OBJECTION" "Beim rechtlich geschützten Zinsanteil ist die Einwendung der Eigentümerin bereits vor der Abtretung im Verhältnis zum bisherigen Gläubiger begründet."
      (protectedClaimRules forInterest interestOnLimit noArrearsAtTransfer (.preexisting preexisting) ++
        [earlyAccessoryFaithRule forInterest interestOnLimit noArrearsAtTransfer (.preexisting preexisting)]),
    demo "1158-404-OBJECTION-AROSE-AFTER-CHANGE" "Der Rechtsgrund der ausdrücklich nach § 404 geprüften Einwendung ist erst nach der Abtretung entstanden."
      (protectedClaimRules forInterest interestOnLimit noArrearsAtTransfer
        (.preexisting { preexisting with legallyGrounded := happened 4 8 }) ++
        [earlyAccessoryFaithRule forInterest interestOnLimit noArrearsAtTransfer
          (.preexisting { preexisting with legallyGrounded := happened 4 8 })]),
    demo "1158-1157-PROTECTED-PACT-BARS-RELIANCE" "Die früh fällige Nebenleistung gehört gerade zu der Hypothek, gegen die Olgas Sicherungsabrede mit dem früheren Gläubiger eine Einrede begründet."
      (pactTrustRules forInterest interestOnLimit noArrearsAtTransfer pactForInterest (.acquisition title) ++
         [earlyAccessoryFaithRule forInterest interestOnLimit noArrearsAtTransfer (.pact pactForInterest)]),
    demo "1158-OTHER-OBJECTION-IS-NOT-IN-ENUMERATION" "Die im Prüfauftrag bezeichnete Einwendung fällt nach Fallprämisse in keine der von § 1158 benannten Vorschriften."
      [earlyAccessoryFaithRule forInterest interestOnLimit noArrearsAtTransfer .other],
    demo "406-SET-OFF-COUNTERCLAIM-DUE-BEFORE-ASSIGNED-SLICE" "Olga erwirbt die Gegenforderung ohne Kenntnis. Sie wird zwar erst nach Kenntniserwerb fällig, aber noch vor der abgetretenen Einzelforderung."
      (protectedClaimRules forInterest interestOnLimit noArrearsAtTransfer (.setoff counter) ++
        [earlyAccessoryFaithRule forInterest interestOnLimit noArrearsAtTransfer (.setoff counter)]),
    demo "406-SET-OFF-DUE-AFTER-BOTH" "Olga erwirbt die Gegenforderung ohne Kenntnis. Sie wird erst nach Erlangung der Kenntnis und später als die abgetretene Einzelforderung fällig."
      (protectedClaimRules forInterest { interestOnLimit with due := happened 5 1 } noArrearsAtTransfer (.setoff futureLaterThanBoth)),
    demo "406-KNOWLEDGE-AT-COUNTERCLAIM-ACQUISITION" "Der Eigentümer erwirbt die Gegenforderung nachweislich in positiver Kenntnis der bereits bestehenden Abtretung."
      (protectedClaimRules forInterest interestOnLimit noArrearsAtTransfer (.setoff { counter with acquired := happened 4 15 })),
    demo "407-PAYMENT-TO-ORIGINAL-CREDITOR" "Olga leistet wirksam auf die Einzelforderung an den bisherigen Gläubiger, nachdem abgetreten wurde und bevor sie von der Abtretung erfährt."
      (protectedClaimRules forInterest interestOnLimit noArrearsAtTransfer (.act act)),
    demo "407-TRANSACTION-WITH-ORIGINAL-CREDITOR" "Olga geht nach der Abtretung und vor tatsächlicher Kenntnis ein konkret zugeordnetes Rechtsgeschäft mit dem bisherigen Gläubiger ein."
      (protectedClaimRules forInterest interestOnLimit noArrearsAtTransfer (.act { act with kind := .transaction })),
    demo "407-FINAL-JUDGMENT-AFTER-LEARNING" "Die Rechtshängigkeit über die Einzelforderung tritt vor Kenntnis ein. Das Urteil zwischen Olga und dem bisherigen Gläubiger wird erst danach rechtskräftig."
      (protectedClaimRules forInterest interestOnLimit noArrearsAtTransfer (.act finalCaseAct)),
    demo "407-KNOWLEDGE-AT-PENDENCY" "Olga kennt die Abtretung bereits beim Eintritt der Rechtshängigkeit über genau diese Einzelforderung. Das Urteil wird später rechtskräftig."
      (protectedClaimRules forInterest interestOnLimit noArrearsAtTransfer (.act { finalCaseAct with act := happened 4 18 })),
    demo "408-REPEATED-ASSIGNMENT-POSITIVE" "Nach der ersten Abtretung tritt der frühere Gläubiger dieselbe Forderung ein zweites Mal an Dora ab. Olga zahlt ohne seine erste Abtretung zu kennen an Dora."
      (protectedClaimRules forInterest interestOnLimit noArrearsAtTransfer (.act actToThird)),
    demo "408-REPEATED-ASSIGNMENT-AFTER-PAYMENT" "Olga zahlt an Dora bevor der in der Akte belegte weitere Zuordnungsakt an Dora vorgenommen wird."
      (protectedClaimRules forInterest interestOnLimit noArrearsAtTransfer
        (.act { actToThird with via := some { purportedNext with event := happened 3 21 } })),
    demo "408-COURT-TRANSFER-EQUIVALENT" "Die bereits abgetretene Forderung wird Dora gerichtlich überwiesen. Olga erbringt anschließend ohne tatsächliche Kenntnis die zugeordnete Leistung an Dora."
      (protectedClaimRules forInterest interestOnLimit noArrearsAtTransfer
        (.act { actToThird with via := some { purportedNext with kind := .courtTransfer } })),
    demo "408-ACKNOWLEDGED-STATUTORY-TRANSFER" "Der Altgläubiger erkennt Dora gegenüber einen angeblichen gesetzlichen Übergang derselben bereits abgetretenen Forderung an. Olga leistet danach ohne tatsächliche Kenntnis an Dora."
      (protectedClaimRules forInterest interestOnLimit noArrearsAtTransfer
        (.act { actToThird with via := some formerAcknowledgment })),
    demo "408-PROJECTED-STATUTORY-TRANSFER-IS-NOT-ACKNOWLEDGED-PAST-EVENT" "Der Altgläubiger erklärt am 17. März allein einen erwarteten gesetzlichen Übergang am 18. März. Die Akte bezeichnet kein Anerkenntnis eines bereits erfolgten Übergangs."
      (protectedClaimRules forInterest interestOnLimit noArrearsAtTransfer
        (.act { actToThird with via := some { formerAcknowledgment with acknowledgedStatutoryTransfer := happened 3 18 } })),
    demo "1159-ARREARS-AND-NO-PUBLIC-FAITH" "Die Einzelforderung betrifft bei der Abtretung bereits fällige und als rückständig belegte Zinsen."
      (arrearsAndCostsRules m arrears inArrearsAtTransfer (day 3 4)),
    demo "1159-COSTS-IN-SCOPE-OF-1118" "Das Grundstück haftet für die konkret bezeichneten Kosten der Rechtsverfolgung nach § 1118."
      (arrearsAndCostsRules m securedCosts noArrearsAtTransfer (day 3 4)),
    demo "1159-COSTS-OUTSIDE-SCOPE-OF-1118" "Die genaue Kostenposition ist festgestellt. Sie fällt nach ausdrücklicher Beurteilung außerhalb der Grundstückshaftung nach § 1118."
      (arrearsAndCostsRules m { securedCosts with kind := .costs .no } noArrearsAtTransfer (day 3 4)),
    demo "1159-OLD-ARREARS-ASSESSMENT-IS-NOT-CURRENT-ASSESSMENT" "Ausschließlich zur Übertragung im März ist Rückstand dokumentiert. Die Lage bei dem jetzt betrachteten späteren Vorgang im August bleibt offen."
      (arrearsAndCostsRules m arrears inArrearsAtTransfer (day 8 1)),
    demo "1159-398-INDEPENDENT-ARREARS-ASSIGNMENT" "Die Parteien übertragen einen bezeichneten bereits rückständigen Zinsanspruch durch rechtswirksamen Abtretungsvertrag. Berechtigung und Abtretbarkeit sind festgestellt."
      [generalArrearsAssignmentRule m arrears inArrearsAtTransfer generalTransfer],
    demo "1159-398-GENERAL-FORMATION-FAILS" "Rückstand ist belegt. Die verfügungsrechtliche Berechtigung oder Übertragbarkeit der genau bezeichneten Forderung ist ausdrücklich verneint."
      [generalArrearsAssignmentRule m arrears inArrearsAtTransfer
        { generalTransfer with entitlementAndAssignabilityEstablished := .no }],
    demo "1160-REGISTERED-CREDITOR-FAILS-TO-PRODUCE-LETTER" "Der eingetragene Hypothekengläubiger verfolgt die konkrete Briefhypothek und legt den Brief bis zum maßgeblichen Vorgang nachweislich nicht vor."
      (pursuitDocumentRules review m principal presentedRight),
    demo "1160-UNREGISTERED-CREDITOR-LETTER-ALONE-IS-INSUFFICIENT" "Die nicht eingetragene Gläubigerin legt den richtigen Brief vor. Die erforderliche Reihe der Legitimation nach § 1155 wird nachweislich nicht vorgelegt."
      (pursuitDocumentRules letterOnly m principal presentedRight),
    demo "1160-UNREGISTERED-CREDITOR-PRODUCES-BOTH" "Die nicht eingetragene Gläubigerin legt beim bezeichneten Vorgang sowohl den zugehörigen Brief als auch die tatsächlich geschlossene und einschlägige Urkundenreihe vor."
      (pursuitDocumentRules fullyProduced m principal presentedRight),
    demo "1160-LOOSE-CERTIFICATES-ARE-NOT-THE-NEEDED-CHAIN" "Die Gläubigerin legt außer dem Brief eine Urkunde vor. Deren Zuordnung führt von einem anderen als dem eingetragenen Gläubiger aus."
      (pursuitDocumentRules { fullyProduced with production := { fullyProduced.production with
        chains := [{ producedChain with documentaryProof := { presentationChain with items := [{ link with fromCreditor := "Fremder Gläubiger" }] } }] } }
        m principal presentedRight),
    demo "1160-PRESENTATION-OF-CHAIN-AFTER-PURSUIT" "Die Gläubigerin legt den Brief im maßgeblichen Vorgang vor. Die passende Urkundenreihe wird erst fünf Tage später vorgelegt."
      (pursuitDocumentRules suppliedLate m principal presentedRight),
    demo "1160-REGISTRY-STATUS-OF-OTHER-TIME" "Der Eintrag der Gläubigerin wird an einem späteren Tag erhoben. Ob sie bei der konkret beanstandeten Handlung bereits eingetragen war, bleibt offen."
      (pursuitDocumentRules { letterOnly with registry := { registeredCreditor with atTime := day 8 1 } } m principal presentedRight),
    demo "1160-INCOMPLETE-PRESENTATION-LEDGER" "Die Akte enthält keinen aktuellen Briefvorlagebeleg für diesen Vorgang. Ob sämtliche relevanten Handlungen in der Akte erfasst worden sind, ist offen."
      (pursuitDocumentRules { review with production := { presentationLedger with letterProductionsCompletelyInspected := .no } }
        m principal presentedRight),
    demo "1160-BOOK-MORTGAGE" "Die Erteilung des Hypothekenbriefs ist in der konkreten Rechtslage wirksam ausgeschlossen."
      (pursuitDocumentRules { review with letter := .book .yes } m principal presentedRight),
    demo "1160-PROMPT-REJECTION-OF-TERMINATION" "Die Gläubigerin kündigt ohne den erforderlichen Brief. Die Eigentümerin weist genau diese Kündigung rechtlich wirksam, unverzüglich und aus diesem Grund zurück."
      (noticeDocumentRules review m principal noticeAct rejected),
    demo "1160-PROMPT-REJECTION-OF-REMINDER-FOR-NO-CHAIN" "Die nicht eingetragene Gläubigerin mahnt mit dem Brief, aber ohne Vorlage der erforderlichen Urkundenreihe. Die Eigentümerin weist gerade deswegen unverzüglich zurück."
      (noticeDocumentRules letterOnly m principal { noticeAct with kind := .reminder } rejectedForChain),
    demo "1160-MISSING-CHAIN-REJECTION-BASED-ON-LETTER-ALREADY-PRESENT" "Es fehlen bei der Kündigung nur die zusätzlichen Urkunden. Die Eigentümerin beanstandet allein das Fehlen des tatsächlich vorgelegten Briefes."
      (noticeDocumentRules letterOnly m principal noticeAct rejected),
    demo "1160-DELAYED-REFUSAL" "Die formal notwendige Urkunde fehlt. Für die spätere Zurückweisung ist ein schuldhaftes Zögern rechtlich festgestellt."
      (noticeDocumentRules review m principal noticeAct { rejected with unexcusedDelayExcluded := .no }),
    demo "1160-REFUSAL-UNEQUIVOCALLY-ABSENT" "Bei der Kündigung fehlen die erforderlichen Urkunden. Die Eigentümerin hat die Kündigung innerhalb des bezeichneten Zeitraums ausdrücklich nicht zurückgewiesen."
      (noticeDocumentRules review m principal noticeAct { rejected with event := .absent }),
    demo "1160-REFUSAL-STATUS-OPEN" "Bei der Kündigung fehlen die erforderlichen Urkunden. Ob die Eigentümerin gerade deshalb eine Zurückweisung abgegeben hat, bleibt offen."
      (noticeDocumentRules review m principal noticeAct { rejected with event := .unknown }),
    demo "1160-1159-ARREARS-OUTSIDE-DOCUMENT-REQUIREMENTS" "Die bezeichnete Leistung ist bei der Rechtsverfolgung rückständig. Die Urkundenregel wird nur für diesen Zinsausschnitt beurteilt."
      (pursuitDocumentRules laterArrearsReview m arrears { presentedRight with slice := arrears.id }),
    demo "1160-1159-1118-COSTS-OUTSIDE-DOCUMENT-REQUIREMENTS" "Die Gläubigermahnung betrifft nur nach § 1118 haftende Kosten der Rechtsverfolgung."
      (noticeDocumentRules review m securedCosts { noticeAct with slice := securedCosts.id, kind := .reminder } rejected),
    demo "1160-1141-RESULT-CARRIES-TO-THE-CONCRETE-NOTICE" "Einzelfallprüfung zu Urkundenvorlage und Zurückweisung wird als Beleg zum identischen Kündigungsvorgang nach § 1141 verwendet."
      (noticeDocumentRules review m principal noticeAct rejected ++ MortgageOwnerSatisfaction.noticeRules previousOwnerCase
         { noticeForPrincipal with noBarUnder1160 := documentClearanceForNotice review m principal noticeAct rejected noticeForPrincipal })
  ]

end GermanLegalLean.BGB.MortgageDefensesAndDocumentRequirements
