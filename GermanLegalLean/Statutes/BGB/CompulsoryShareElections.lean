import GermanLegalLean.Statutes.BGB.CompulsoryShareBasics
import GermanLegalLean.Statutes.BGB.TestamentaryLegacyElection

namespace GermanLegalLean.BGB.CompulsoryShareElections

open Std.Internal (Rat mkRat)
open CompulsoryShareBasics (ClaimKey EligibleClaimant LiableHeir QuotaBasis Valuation ExclusionByDisposition
  RetainedInheritanceShare fact gap emit positiveDifference)
open PerformanceBreach (Occurrence)
open InheritanceAcceptance (Ground Observed)
open TestamentaryLegacyElection (ElectionKey ElectiveGift)
open TestamentaryLegacyAllocation (ScopeKey)

abbrev burdenSource := "bgb.2306.1.1.disclaimer-of-a-heirship-affected-by-an-enumerated-burden-permits-compulsory-share"
abbrev knowledgeSource := "bgb.2306.1.1.knowledge-of-the-specific-restriction-or-charge-delays-the-disclaimer-period"
abbrev subsequentSource := "bgb.2306.2.1.appointment-as-subsequent-heir-is-equivalent-to-a-restriction"
abbrev legacyRefusalSource := "bgb.2307.1.1.disclaimer-of-the-exact-legacy-permits-compulsory-share"
abbrev offsetSource := "bgb.2307.1.2.retained-legacy-precludes-compulsory-share-up-to-its-value"
abbrev unburdenedSource := "bgb.2307.1.2.burdens-of-section-2306-do-not-reduce-the-legacy-value-for-offset"
abbrev invitationSource := "bgb.2307.2.1.burdened-heir-may-require-election-with-reasonable-deadline"
abbrev lapseSource := "bgb.2307.2.2.legacy-is-deemed-disclaimed-after-deadline-without-prior-acceptance"

inductive BurdenKind where
  | appointsSubsequentHeir | namesExecutor | directsPartition | legacyCharge | imposesOtherCharge
  | isAppointedAsSubsequentHeir | other | unknown | disputed
  deriving BEq, Repr

def BurdenKind.covered : BurdenKind → Guard
  | .appointsSubsequentHeir | .namesExecutor | .directsPartition | .legacyCharge | .imposesOtherCharge
  | .isAppointedAsSubsequentHeir => .top
  | .other => .bottom
  | .unknown => gap burdenSource "Konkrete rechtliche Art der Beschränkung oder Beschwerung ist geprüft"
  | .disputed => fact burdenSource "Art der Beschränkung oder Beschwerung ist streitig" .disputed

structure BurdenedAppointment where
  claim : ClaimKey
  instrument : String
  heirClause : String
  callingGround : String
  affectedExtent : String
  burdenClause : String
  kind : BurdenKind
  effectiveInThisExtent : Evidence := .unknown
  deriving Repr

def BurdenedAppointment.covered (b : BurdenedAppointment) (a : EligibleClaimant) : Guard := .all [
  .check "Beschränkung oder Beschwerung ist der konkreten Erbenstellung, Urkunde und dem bezeichneten Ausschnitt zugeordnet"
    (b.claim == a.key && !b.instrument.isEmpty && !b.heirClause.isEmpty && !b.callingGround.isEmpty &&
      !b.affectedExtent.isEmpty && !b.burdenClause.isEmpty),
  b.kind.covered,
  fact burdenSource "Die rechtlich einschlägige Beschränkung oder Beschwerung betrifft genau diesen Erbteil"
    b.effectiveInThisExtent]

def BurdenedAppointment.subsequentEquivalent (b : BurdenedAppointment) (a : EligibleClaimant) : Guard :=
  .all [a.eligible,b.covered a,.check "Die pflichtteilsberechtigte Person ist selbst als Nacherbe eingesetzt"
    (b.kind == .isAppointedAsSubsequentHeir)]

structure BurdenKnowledge where
  claim : ClaimKey
  callingGround : String
  instrument : String
  burdenClause : String
  affectedExtent : String
  learned : Occurrence
  legallyRelevantKnowledgeOfThisBurden : Evidence := .unknown
  deriving Repr

def BurdenKnowledge.bound (k : BurdenKnowledge) (b : BurdenedAppointment) (a : EligibleClaimant) : Guard := .all [
  .check "Kenntnis betrifft genau dieselbe Beschwerung der bezeichneten Erbenstellung und ihren rechtlichen Umfang"
    (k.claim == b.claim && k.callingGround == b.callingGround && k.instrument == b.instrument &&
      k.burdenClause == b.burdenClause && k.affectedExtent == b.affectedExtent && !k.learned.name.isEmpty),
  k.learned.observed a.estate.asOf "Zeitlich belegte Kenntnis der konkreten Beschränkung oder Beschwerung" [knowledgeSource],
  fact knowledgeSource "Die bezeichnete Person kennt diese einschlägige Beschränkung oder Beschwerung rechtlich ausreichend"
    k.legallyRelevantKnowledgeOfThisBurden]

structure HeirElection where
  claimant : EligibleClaimant
  appointment : BurdenedAppointment
  hearing : InheritanceAcceptance.Facts
  knowledge : BurdenKnowledge
  disclaimerEvent : String
  deriving Repr

def HeirElection.bound (e : HeirElection) : Guard :=
  let c := e.hearing.context
  let a := e.claimant
  .all [a.eligible,e.appointment.covered a,e.hearing.common,
    .check "Ausschlagungsakte gehört dem Pflichtteilsberechtigten und genau demselben Erbfall"
      (c.id == a.estate.id && c.decedent == a.estate.decedent && c.estate == a.estate.estate &&
        c.fallAt == a.estate.fallAt && c.asOf == a.estate.asOf && c.heir == a.beneficiary.id)]

def HeirElection.ground (e : HeirElection) : Option Ground :=
  e.hearing.grounds.find? (·.id == e.appointment.callingGround)

def HeirElection.regularStart (e : HeirElection) : Option Tick :=
  e.ground.bind (·.start e.hearing.context)

def HeirElection.adaptedStart (e : HeirElection) : Option Tick :=
  if (e.bound).established && (e.knowledge.bound e.appointment e.claimant).established then
    e.regularStart.map (max e.knowledge.learned.atTime)
  else none

def HeirElection.clock (e : HeirElection) : Guard := .all [
  e.bound,e.knowledge.bound e.appointment e.claimant,
  match e.ground,e.adaptedStart with
  | some g,some date => .all [e.hearing.directCall g,
      fact knowledgeSource s!"Die gewöhnlichen Startvoraussetzungen und die einschlägige Kenntnis führen zum Fristbeginn t={date}" .yes]
  | _,_ => gap knowledgeSource "Ordentlicher Fristbeginn und Kenntnis der rechtlich zugeordneten Belastung sind zeitlich geprüft"]

def HeirElection.adaptedFile (e : HeirElection) : Option InheritanceAcceptance.Facts := do
  let basis ← e.ground
  let ordinary ← basis.knewBasis.time
  if !(e.clock).established then none else
    let delayed := Observed.at (max ordinary e.knowledge.learned.atTime)
    pure {e.hearing with grounds := e.hearing.grounds.map (fun g =>
      if g.id == basis.id then {g with knewBasis := delayed} else g)}

def HeirElection.withinEarliestRegularBoundary (e : HeirElection) : Guard :=
  match e.ground,e.hearing.events.find? (·.id == e.disclaimerEvent) with
  | some g,some act =>
    match g.duration e.hearing.context,g.regularBoundary e.hearing.context with
    | some duration,some endTime => .all [e.bound,
        .check "Der reguläre Mindestzeitraum verkürzt sich bei einem späteren Beginn auch bei geändertem Aufenthalt nicht"
          (duration == .sixWeeks || g.decedentLastDomicileOnlyAbroad == .yes),
        .check "Die konkrete Ausschlagung ging vor der belegten frühestmöglichen regulären Fristgrenze ein"
          (act.time < endTime)]
    | _,_ => gap knowledgeSource "Ein rechtlich bestimmter frühestmöglicher regulärer Fristablauf ist belegt"
  | _,_ => gap burdenSource "Die Ausgangsakte bezeichnet Berufungsgrund und konkrete Ausschlagung"

def HeirElection.disclaimerIn (e : HeirElection) (file : InheritanceAcceptance.Facts) : Guard :=
  match file.replay.filter (fun result => result.ground == e.appointment.callingGround && result.event.id == e.disclaimerEvent) with
  | [result] =>
    if e.knowledge.learned.name == result.event.id && e.knowledge.learned.established == .yes &&
        result.event.happened == .yes && e.knowledge.learned.atTime != result.event.time then
      fact knowledgeSource "Belastungskenntnis und Ausschlagung werden widersprüchlich unter derselben Ereigniskennung zu verschiedenen Zeiten geführt" .disputed
    else .all [e.bound,.check "Das bezeichnete Ereignis ist die Ausschlagung dieses Erbteils"
      (result.event.kind == .disclaim),result.enabled]
  | _ => gap burdenSource "Die Ausübung der Ausschlagung für diesen Berufungsgrund ist eindeutig belegt"

def HeirElection.useEarliest (e : HeirElection) (adapted : Option InheritanceAcceptance.Facts) : Bool :=
  e.withinEarliestRegularBoundary.established &&
  (match adapted with
   | none => true
   | some f =>
     let checked := e.disclaimerIn f
     !checked.established && !checked.established false &&
       !(checked.gaps.any (·.evidence == .disputed)) && (e.disclaimerIn e.hearing).established)

def HeirElection.fileForDisclaimer (e : HeirElection) : Option InheritanceAcceptance.Facts :=
  let adapted := e.adaptedFile
  if e.useEarliest adapted then some e.hearing else adapted

def HeirElection.disclaimed (e : HeirElection) : Guard :=
  let adapted := e.adaptedFile
  if e.useEarliest adapted then .all [e.withinEarliestRegularBoundary,e.disclaimerIn e.hearing]
  else match adapted with
  | some f => e.disclaimerIn f
  | none => .all [e.bound,gap knowledgeSource "Die an den wirklichen Fristbeginn gebundene Ausschlagungsprüfung ist möglich"]

def HeirElection.claim (e : HeirElection) (h : LiableHeir) : Guard :=
  .all [e.disclaimed,h.isOtherHeir e.claimant burdenSource]

def HeirElection.findings (e : HeirElection) (h : LiableHeir) : List (Branch String) :=
  let a := e.claimant
  let scope := a.subject ++ " · " ++ e.appointment.heirClause ++ " · " ++ e.appointment.affectedExtent
  let happened := (e.hearing.events.find? (·.id == e.disclaimerEvent)).map (·.time)
  [emit "2306-effective-disclaimer-of-the-specifically-burdened-heirship-permits-the-compulsory-share" (scope ++ " · " ++ h.person)
    "Die wirksame Ausschlagung des konkret beschränkten oder beschwerten Erbteils eröffnet den Pflichtteilsanspruch gegen den bezeichneten Erben."
    burdenSource (e.claim h) happened,
   emit "2306-deadline-awaits-the-specific-knowledge-of-the-burden" scope
    (e.adaptedStart.elim "Der zum konkreten Erbteil gehörende Fristbeginn ist untersucht."
      (fun date => s!"Die Ausschlagungsfrist beginnt unter Berücksichtigung der Kenntnis der konkreten Belastung bei t={date}."))
    knowledgeSource e.clock e.adaptedStart,
   emit "2306-this-appointment-as-subsequent-heir-is-legally-equivalent-to-a-restriction" scope
    "Die Einsetzung dieser pflichtteilsberechtigten Person als Nacherbe zählt als Beschränkung der Erbeinsetzung."
    subsequentSource (e.appointment.subsequentEquivalent a) (some a.estate.fallAt)]

inductive LegacyEntitlement where
  | ordinary (exclusion : ExclusionByDisposition)
  | asSupplement (retained : RetainedInheritanceShare)
  | fromAnotherProvision (claim : ClaimKey) (debtor norm : String) (baseAmount : Rat) (currency : String)
      (otherwiseBorneByThisRuleAndThisHeir : Evidence)
  | unknown | disputed
  deriving Repr

structure Legatee where
  claimant : EligibleClaimant
  grant : ElectiveGift
  entitlement : LegacyEntitlement := .unknown
  deriving Repr

def Legatee.subject (m : Legatee) : String := m.claimant.subject ++ " · " ++ m.grant.legacy.scope.subject

def Legatee.bound (m : Legatee) : Guard :=
  let g := m.grant.key.scope
  let p := m.claimant.estate
  .all [m.claimant.eligible,m.grant.guard [legacyRefusalSource],
    .check "Das konkret bezeichnete Vermächtnis ist genau dieser pflichtteilsberechtigten Person und diesem Erbfall zugeordnet"
      (g.caseId == p.id && g.estate == p.estate && g.testator == p.decedent && g.fall == p.fallAt &&
        m.grant.legacy.scope.asOf == p.asOf && m.grant.original == m.claimant.beneficiary.id)]

def Legatee.sameDecision (m : Legatee) (d : TestamentaryLegacyElection.Facts) : Guard :=
  .all [m.bound,.check "Die Wahl betrifft dieselbe Zuwendung, denselben Bedachten und dieselbe Fallzeit"
    (d.grant.key == m.grant.key && d.grant.legacy.scope.asOf == m.claimant.estate.asOf)]

def Legatee.compulsoryClaimBeforeLegacy (m : Legatee) (h : LiableHeir) (q : QuotaBasis) : Guard :=
  .all [m.bound,
    match m.entitlement with
    | .ordinary exclusion => m.claimant.claimAgainst exclusion h
    | .asSupplement left => left.claimAgainst m.claimant h q
    | .fromAnotherProvision claim debtor norm amount currency proved => .all [
        .check "Die andere Pflichtteilsnorm ist für genau diesen Anspruchsteller, Erbfall, Schuldner und Wertmaßstab angegeben"
          (claim == m.claimant.key && debtor == h.person && !norm.isEmpty && 0 ≤ amount && !currency.isEmpty),
        h.isOtherHeir m.claimant legacyRefusalSource,
        fact legacyRefusalSource "Bei diesem Erben wurde die außerhalb des Vermächtnisses bestehende Pflichtteilsgrundlage konkret geprüft" proved]
    | .unknown => gap legacyRefusalSource "Die Pflichtteilsgrundlage ohne das konkret bezeichnete Vermächtnis ist geprüft"
    | .disputed => fact legacyRefusalSource "Die Pflichtteilsgrundlage ohne das Vermächtnis ist streitig" .disputed]

def Legatee.valueBeforeLegacy (m : Legatee) (q : QuotaBasis) (v : Valuation) : Option Rat :=
  match m.entitlement with
  | .ordinary _ => m.claimant.halfValue q v
  | .asSupplement left => left.difference m.claimant q v
  | .fromAnotherProvision claim _ norm amount currency proved =>
    if claim == m.claimant.key && !norm.isEmpty && v.currency == currency && 0 ≤ amount && proved == .yes then some amount else none
  | _ => none

structure LegacyRequest where
  gift : ElectionKey
  actor : TestamentaryLegacyAllocation.Burden.Facts
  receiver : String
  issued : Occurrence
  received : Occurrence
  requestsAcceptanceOfThisGift : Evidence := .unknown
  legallyReceivedExactRequest : Evidence := .unknown
  adequateDeadline : Evidence := .unknown
  deriving Repr

def LegacyRequest.permitted (r : LegacyRequest) (m : Legatee) : Guard :=
  let p := m.claimant.estate
  .all [m.bound,
    .check "Aufforderung betrifft dieses Vermächtnis und die bezeichnete pflichtteilsberechtigte Person"
      (r.gift == m.grant.key && r.receiver == m.grant.original && r.actor.legacy.scope.key == m.grant.key.scope &&
        r.actor.legacy.scope.asOf == r.issued.atTime && r.actor.holder != r.receiver &&
        !r.issued.name.isEmpty && p.fallAt ≤ r.issued.atTime),
    r.issued.observed p.asOf "Abgabe der konkret bezeichneten Aufforderung" [invitationSource],
    r.actor.role .heir [invitationSource],r.actor.burdened,
    fact invitationSource "Diese Aufforderung verlangt die Annahmeerklärung zum genau bezeichneten Vermächtnis"
      r.requestsAcceptanceOfThisGift,
    fact invitationSource "Der beschwerte Erbe hat dem Bedachten eine für diese Zuwendung angemessene Frist bestimmt"
      r.adequateDeadline]

def LegacyRequest.reaches (r : LegacyRequest) (m : Legatee) : Guard :=
  .all [r.permitted m,r.received.observed m.claimant.estate.asOf "Zugang derselben Aufforderung zur Annahmeerklärung" [invitationSource],
    if r.issued.name == r.received.name && r.issued.atTime != r.received.atTime &&
        r.issued.established == .yes && r.received.established == .yes then
      fact invitationSource "Abgabe und Zugang sind unter derselben Kennung mit widersprüchlichen Zeiten geführt" .disputed
    else .check "Der konkret ermittelte Zugang liegt bei oder nach Abgabe"
      (!r.received.name.isEmpty && r.issued.atTime ≤ r.received.atTime),
    fact invitationSource "Der Zugang dieser Aufforderung ist rechtlich dem konkret pflichtteilsberechtigten Bedachten zugeordnet"
      r.legallyReceivedExactRequest]

structure LegacyDeadline where
  gift : ElectionKey
  request : String
  receipt : String
  receiptAt : Tick
  firstAfterEnd : Tick
  legallyCorrectBoundaryForThisInvitation : Evidence := .unknown
  deriving Repr

def LegacyDeadline.elapsed (d : LegacyDeadline) (r : LegacyRequest) (m : Legatee) : Guard := .all [
  r.reaches m,
  .check "Das rechtlich bestimmte Fristende gehört zu dieser Aufforderung und ihrem konkreten Zugang"
    (d.gift == r.gift && d.request == r.issued.name && d.receipt == r.received.name && d.receiptAt == r.received.atTime &&
      d.receiptAt < d.firstAfterEnd),
  fact lapseSource "Rechtlich berechneter Ablauf der durch diesen Zugang ausgelösten angemessenen Frist ist belegt"
    d.legallyCorrectBoundaryForThisInvitation,
  .check "Die maßgebliche erste Zeitmarke nach Fristablauf ist erreicht" (d.firstAfterEnd ≤ m.claimant.estate.asOf)]

structure AcceptanceWindow where
  gift : ElectionKey
  request : String
  firstAfterEnd : Tick
  noAcceptanceBeforeTheBoundary : Evidence := .unknown
  deriving Repr

structure RequestFile where
  request : LegacyRequest
  deadline : LegacyDeadline
  window : AcceptanceWindow
  deriving Repr

def RequestFile.noTimelyAcceptance (f : RequestFile) (m : Legatee) : Guard :=
  if f.window.gift == m.grant.key && f.window.request == f.request.issued.name &&
      f.window.firstAfterEnd == f.deadline.firstAfterEnd then
    fact lapseSource "Für dieses Vermächtnis ist eine vorher erklärte wirksame Annahme in der vollständigen Antwortakte ausgeschlossen"
      f.window.noAcceptanceBeforeTheBoundary
  else gap lapseSource "Der Nachweis fehlender vorheriger Annahme gehört zum konkreten Vermächtnis und genau dieser Frist"

structure RetainedLegacy where
  gift : ElectionKey
  asOf : Tick
  noEffectiveDisclaimerAndLegacyRemains : Evidence := .unknown
  deriving Repr

def RetainedLegacy.inScope (r : RetainedLegacy) (m : Legatee) : Guard :=
  if r.gift == m.grant.key && r.asOf == m.claimant.estate.asOf then
    fact offsetSource "Das Vermächtnis ist zum gewählten Zeitpunkt weiterhin rechtlich zugeordnet und eine wirksame Ausschlagung ist ausgeschlossen"
      r.noEffectiveDisclaimerAndLegacyRemains
  else gap offsetSource "Der Befund zum Behalten gehört zum exakt bezeichneten Vermächtnis und Bewertungszeitpunkt"

structure ElectionFile where
  actualRenunciation : Option TestamentaryLegacyElection.Facts := none
  actualAcceptance : Option TestamentaryLegacyElection.Facts := none
  request : Option RequestFile := none
  retainedProof : Option RetainedLegacy := none

def electionCoversWholeBenefit (d : TestamentaryLegacyElection.Declaration) (source : String) : Guard :=
  match d.extent with
  | .whole => .top
  | .part _ => gap source "Die Wahl betrifft nur einen Teil. Für den hier bewerteten Gesamtumfang muss das übrige Vermächtnis gesondert geprüft werden."
  | .unknown => gap source "Erklärt wurde die Wahl für den vollständigen hier bewerteten Vermächtnisumfang"
  | .disputed => fact source "Der von der Wahl erfasste Vermächtnisumfang ist streitig" .disputed

def ElectionFile.accepted (e : ElectionFile) (m : Legatee) : Guard :=
  e.actualAcceptance.elim (gap offsetSource "Wirksame konkrete Annahme des Vermächtnisses ist nachgewiesen") (fun a =>
    .all [m.sameDecision a,a.accepted,electionCoversWholeBenefit a.declaration offsetSource])

def ElectionFile.actualDisclaimer (e : ElectionFile) (m : Legatee) : Guard :=
  e.actualRenunciation.elim (gap legacyRefusalSource "Tatsächliche wirksame Ausschlagung dieses Vermächtnisses ist geprüft") (fun d =>
    .all [m.sameDecision d,d.renounced,electionCoversWholeBenefit d.declaration legacyRefusalSource])

def ElectionFile.retainedByOtherProof (e : ElectionFile) (m : Legatee) : Guard :=
  e.retainedProof.elim (gap offsetSource "Ein anderer rechtlich erhobener Befund zum Behalten ist diesem Vermächtnis zugeordnet")
    (·.inScope m)

def ElectionFile.fictiveDisclaimer (e : ElectionFile) (m : Legatee) : Guard :=
  match e.request with
  | none => gap lapseSource "Eine zugegangene wirksame Aufforderung sowie ihre Frist- und Antwortakte sind festgestellt"
  | some f =>
    let noAcceptance := f.noTimelyAcceptance m
    let earlyAcceptance := (e.accepted m).established && e.actualAcceptance.any (fun a =>
      a.declaration.received.time.any (· < f.deadline.firstAfterEnd))
    .all [f.deadline.elapsed f.request m,
      if earlyAcceptance && noAcceptance.established then
        fact lapseSource "Eine tatsächlich vorher erklärte wirksame Annahme widerspricht der vollständigen negativen Antwortakte" .disputed
      else if earlyAcceptance then
        fact lapseSource "Eine wirksame Annahme wurde bereits vor Ablauf der konkreten Frist erklärt" .no
      else noAcceptance]

def ElectionFile.disclaimed (e : ElectionFile) (m : Legatee) : Guard :=
  let actual := e.actualDisclaimer m
  let other := e.fictiveDisclaimer m
  if (actual.established && (e.accepted m).established) ||
      ((actual.established || other.established) && (e.retainedByOtherProof m).established) then
    fact legacyRefusalSource "Zum selben Vermächtnisumfang sind eine wirksame Ausschlagung und Behalten zugleich bestätigt" .disputed
  else .any [actual,other]

def ElectionFile.retained (e : ElectionFile) (m : Legatee) : Guard :=
  let accepted := e.accepted m
  let actual := e.actualDisclaimer m
  let fiction := e.fictiveDisclaimer m
  let otherRetention := e.retainedByOtherProof m
  if (actual.established && accepted.established) ||
      ((actual.established || fiction.established) && otherRetention.established) then
    fact offsetSource "Derselbe Vermächtnisumfang enthält widersprechende Befunde zu Ausschlagung und Behalten" .disputed
  else if fiction.established then .bottom
  else if fiction.gaps.any (·.evidence == .disputed) then
    fact offsetSource "Die widersprüchliche Antwortakte zur Frist verhindert die Feststellung des Behaltens" .disputed
  else .any [accepted,otherRetention]

structure LegacyValue where
  gift : ElectionKey
  fellAt : Tick
  currency : String
  grossFor2307OfTheExactBenefit : Rat
  qualifiedValuationOfBenefitWith2306ChargesDisregarded : Evidence := .unknown
  deriving Repr

def LegacyValue.bound (v : LegacyValue) (m : Legatee) : Guard := .all [
  .check "Wertansatz bezeichnet exakt das Vermächtnis, die Währung und den für diesen Sachverhalt maßgeblichen Erbfall"
    (v.gift == m.grant.key && v.fellAt == m.claimant.estate.fallAt && !v.currency.isEmpty &&
      0 ≤ v.grossFor2307OfTheExactBenefit),
  fact unburdenedSource "Beschränkungen und Beschwerungen der in § 2306 bezeichneten Art wurden beim Wertansatz des Vermächtnisses nicht abgezogen"
    v.qualifiedValuationOfBenefitWith2306ChargesDisregarded]

def LegacyValue.remaining (v : LegacyValue) (m : Legatee) (q : QuotaBasis) (p : Valuation) : Option Rat := do
  if !(v.bound m).established || v.currency != p.currency then none else
    let complete ← m.valueBeforeLegacy q p
    pure (positiveDifference complete v.grossFor2307OfTheExactBenefit)

def LegacyValue.offsets (v : LegacyValue) (m : Legatee) (e : ElectionFile) (h : LiableHeir)
    (q : QuotaBasis) (p : Valuation) : Guard :=
  .all [m.compulsoryClaimBeforeLegacy h q,e.retained m,v.bound m,
    match m.valueBeforeLegacy q p with
    | some _ => .top
    | none => gap offsetSource "Der Wert des ausgewerteten Pflichtteilsanspruchs ist vor Anrechnung rechtlich bestimmt",
    .check "Pflichtteilswert und Vermächtniswert haben dieselbe Währung" (p.currency == v.currency)]

def Legatee.findings (m : Legatee) (e : ElectionFile) (h : LiableHeir) (v : LegacyValue)
    (q : QuotaBasis) (p : Valuation) : List (Branch String) :=
  let subject := m.subject
  let t := some m.claimant.estate.fallAt
  let valuation := v.remaining m q p
  [emit "2307-effective-disclaimer-of-this-legacy-permits-claiming-the-compulsory-share" (subject ++ " · " ++ h.person)
    "Die wirksame Ausschlagung des genau bezeichneten Vermächtnisses eröffnet in diesem Erbfall den Pflichtteilsanspruch gegen den bezeichneten Erben."
    legacyRefusalSource (.all [m.compulsoryClaimBeforeLegacy h q,e.disclaimed m]),
   emit "2307-retained-legacy-offsets-the-compulsory-share-up-to-its-value" subject
    (valuation.elim "Der beibehaltene Vermächtniswert wird bis zur Höhe des Pflichtteils angerechnet."
      (fun n => s!"Nach Anrechnung des Vermächtnisses verbleiben {n} kleinere Währungseinheiten ({v.currency}) aus dem Pflichtteil."))
    offsetSource (v.offsets m e h q p) t,
   emit "2307-assessed-legacy-value-for-offset-disregards-the-2306-burdens" subject
    "Die Wertprüfung zieht die konkret erfassten Beschränkungen oder Beschwerungen der in § 2306 bezeichneten Art nicht ab."
    unburdenedSource (.all [m.bound,v.bound m]) t,
   emit "2307-burdened-heir-may-require-a-decision-on-acceptance-with-an-adequate-deadline" subject
    "Der beschwerte Erbe kann die Annahmeerklärung zum konkret bezeichneten Vermächtnis mit angemessener Frist verlangen."
    invitationSource (e.request.elim (gap invitationSource "Aufforderung des beschwerten Erben und ihre angemessene Frist sind im Fall zugeordnet")
      (·.request.permitted m)) (e.request.map (·.request.issued.atTime)),
   emit "2307-elapsed-adequate-deadline-without-prior-acceptance-deems-the-legacy-disclaimed" subject
    "Nach der belegten Aufforderung und dem rechtlich festgestellten Ablauf gilt das bezeichnete Vermächtnis als ausgeschlagen. Eine vorherige Annahme ist ausgeschlossen."
    lapseSource (e.fictiveDisclaimer m) (e.request.map (·.deadline.firstAfterEnd))]

namespace Examples

open CompulsoryShareBasics.Examples (anna heir probate q valuation)
open TestamentaryLegacyAllocation (Legacy)
open TestamentaryLegacyElection (Declaration Choice)

private def burden : BurdenedAppointment := ⟨anna.key,"Testament A8","Klausel Erbeinsetzung H1","Erbeinsetzung H",
  "Der Erbteil der Tochter Anna","Klausel Testamentsvollstreckung V3",.namesExecutor,.yes⟩
private def knowledge : BurdenKnowledge := ⟨anna.key,burden.callingGround,burden.instrument,burden.burdenClause,
  burden.affectedExtent,⟨"Kenntnis der Beschwerung E4",210,.yes⟩,.yes⟩
private def probateContext : InheritanceAcceptance.Context := ⟨probate.id,"Belasteter Erbteil der Tochter",probate.decedent,
  probate.estate,anna.beneficiary.id,probate.fallAt,probate.asOf,.yes,.yes⟩
private def originalGround : Ground := {
  id := burden.callingGround
  kind := .testament
  directlyCalled := .yes
  knewDevolution := .at 170
  knewBasis := .at 175
  courtNotificationOfThisDisposition := .at 180
  decedentLastDomicileOnlyAbroad := .no
  heirAbroadAtStart := .no
  -- The duration and calendar boundary are tied to the adapted start.
  stayAssessedAt := some 210
  deadline := {
    appliesFrom := some 210
    period := some .sixWeeks
    firstAfterRegularEnd := some 300
    regularBoundaryEstablished := .yes
    forceMajeureProtection := .no
    incapacityProtection := .no } }

private def disclaimer : InheritanceAcceptance.ActionEvent := {
  id := "Ausschlagung S6"
  estate := probate.estate
  heir := anna.beneficiary.id
  kind := .disclaim
  declaredAt := 260
  time := 270
  scope := .specified [originalGround.id]
  happened := .yes
  actor := .heir
  actorAuthorized := .yes
  conditioned := .no
  fixedToTime := .no
  toProbateCourt := .yes
  form := .probateRecord
  courtRecordUnderBeurkG := .yes }
private def heirHistory : InheritanceAcceptance.Facts :=
  ⟨probateContext,[originalGround],.yes,.no,[disclaimer],.yes⟩
private def heirElection : HeirElection := ⟨anna,burden,heirHistory,knowledge,disclaimer.id⟩
private def subsequent : HeirElection := {heirElection with appointment.kind := .isAppointedAsSubsequentHeir}
private def wronglyLinked : HeirElection := {heirElection with knowledge.affectedExtent := "Andere Belastung"}
private def laterDisclaimer : InheritanceAcceptance.ActionEvent := {disclaimer with declaredAt := 320,time := 325}
private def untimely : HeirElection := {heirElection with hearing.events := [laterDisclaimer]}
private def oldClock : Ground := {originalGround with deadline.appliesFrom := some 180}
private def wrongDeadline : HeirElection := {heirElection with hearing.grounds := [oldClock]}
private def earliestClock : Ground := {oldClock with stayAssessedAt := some 180}
private def earlyClaim : HeirElection := {
  heirElection with
  hearing.grounds := [earliestClock]
  knowledge.legallyRelevantKnowledgeOfThisBurden := .unknown }
private def ordinaryLongAbroad : Ground := {
  earliestClock with
  heirAbroadAtStart := .yes
  deadline.period := some .sixMonths }
private def uncertainEarliest : HeirElection := {earlyClaim with hearing.grounds := [ordinaryLongAbroad]}
private def earlyWithKnowledge : HeirElection := {earlyClaim with knowledge := knowledge}

private def will : TestamentaryDesignations.Will :=
  ⟨⟨probate.id,"Vermächtnis im Pflichtteilsfall",probate.asOf,.yes⟩,"Testament V9",probate.decedent,Observed.at 100⟩
private def gift : TestamentaryDesignations.Gift :=
  ⟨will,"Vermächtnisklausel W2",probate.estate,probate.fallAt,.yes,.yes,.unknown,.unknown⟩
private def legacy : Legacy := ⟨⟨gift,"Vermächtnis einer bezeichneten Sammlung","Gesamtes Vermächtnis",.yes⟩,.yes⟩
private def grant : ElectiveGift := ⟨legacy,anna.beneficiary.id,.yes⟩
private def m : Legatee := ⟨anna,grant,.ordinary ⟨anna.key,will.id,"Ausschluss durch dieselbe Urkunde",.yes⟩⟩
private def heirRelevant (t : Tick) : TestamentaryLegacyAllocation.Burden.Facts :=
  let timed := {legacy with scope.gift.will.review.asOf := t}
  ⟨timed,heir.person,⟨legacy.scope.key,heir.person,.heir,t,.yes⟩,
    .noOtherInstruction ⟨legacy.scope.key,"Andere Beschwer durch das Testament ausgeschlossen",.yes⟩⟩
private def notice (choice : Choice) (name : String) (issue receipt : Tick) : Declaration := {
  key := grant.key
  id := name
  actor := grant.original
  to := heir.person
  choice := choice
  extent := .whole
  authority := .original .yes
  uttered := .at issue
  received := .at receipt
  legalReceiptOfThisDeclaration := .yes
  condition := .no
  term := .no
  otherLegallyRelevantRequirements := .yes
  bearerAtReceipt := some (heirRelevant receipt) }
private def refused : TestamentaryLegacyElection.Facts :=
  ⟨grant,notice .renunciation "Tatsächliche Ausschlagung G5" 220 225,
    some ⟨grant.key,"Tatsächliche Ausschlagung G5",225,[],.yes⟩,none,none⟩
private def heirOfLegatee := "Miterbe des ausgeschlagenen Wahlrechts"
private def partialRefusal : TestamentaryLegacyElection.Facts := {
  refused with
  declaration.actor := heirOfLegatee
  declaration.extent := .part ⟨1,2⟩
  declaration.authority := .successor ⟨grant.key,heirOfLegatee,Observed.at 211,.yes,.yes,.coheir ⟨1,2⟩ .yes⟩ }
private def otherGroundClaim : Legatee := {
  m with entitlement := .fromAnotherProvision anna.key heir.person "§ 1371 Absatz 3 BGB" 1000000 "EUR" .yes }
private def accepted : TestamentaryLegacyElection.Facts :=
  ⟨grant,notice .acceptance "Tatsächliche Annahme A9" 228 230,none,none,none⟩
private def acceptedLate : TestamentaryLegacyElection.Facts :=
  ⟨grant,notice .acceptance "Späte Annahmeerklärung A11" 289 290,none,none,none⟩
private def request : LegacyRequest := ⟨grant.key,heirRelevant 200,grant.original,
  ⟨"Aufforderung R3",200,.yes⟩,⟨"Zugang R5",210,.yes⟩,.yes,.yes,.yes⟩
private def deadline : LegacyDeadline := ⟨grant.key,request.issued.name,request.received.name,210,275,.yes⟩
private def window : AcceptanceWindow := ⟨grant.key,request.issued.name,275,.yes⟩
private def responseFile : RequestFile := ⟨request,deadline,window⟩
private def silence : ElectionFile := {request := some responseFile}
private def retaining : ElectionFile := {actualAcceptance := some accepted}
private def willingness : LegacyValue := ⟨grant.key,probate.fallAt,"EUR",1000000,.yes⟩
private def bothActual : ElectionFile := {actualAcceptance := some accepted,actualRenunciation := some refused}
private def openGuard (g : Guard) : Bool := !g.established && !g.established false
private def disputed (g : Guard) : Bool := g.gaps.any (·.evidence == .disputed)

set_option maxHeartbeats 52000000
set_option maxRecDepth 20000

theorem the_completed_disclaimer_uses_the_concrete_burdens_starts_and_qualified_replay :
    heirElection.regularStart = some 180 && heirElection.adaptedStart = some 210 &&
    (heirElection.claim heir).established && (subsequent.claim heir).established &&
    (subsequent.appointment.subsequentEquivalent anna).established &&
    (heirElection.appointment.subsequentEquivalent anna).established false &&
    (untimely.claim heir).established false &&
    openGuard (wrongDeadline.disclaimed) && openGuard (wronglyLinked.disclaimed) &&
    (earlyClaim.claim heir).established && openGuard earlyClaim.clock &&
    (earlyWithKnowledge.claim heir).established && earlyWithKnowledge.adaptedStart = some 210 &&
    openGuard (uncertainEarliest.claim heir) &&
    ({heirElection with appointment.kind := .other}.claim heir).established false := by decide

theorem exact_actual_legacy_renunciation_and_an_accepted_legacy_have_different_compulsory_outcomes :
    (({actualRenunciation := some refused} : ElectionFile).actualDisclaimer m).established &&
    (willingness.offsets m retaining heir q valuation).established &&
    willingness.remaining m q valuation = some 2000000 &&
    {willingness with grossFor2307OfTheExactBenefit := 4000000}.remaining m q valuation = some 0 &&
    openGuard ({willingness with qualifiedValuationOfBenefitWith2306ChargesDisregarded := .unknown}.offsets
      m retaining heir q valuation) &&
    disputed (bothActual.disclaimed m) && disputed (bothActual.retained m) &&
    (({retainedProof := some ⟨grant.key,probate.asOf,.yes⟩} : ElectionFile).retained m).established &&
    disputed ({silence with retainedProof := some ⟨grant.key,probate.asOf,.yes⟩}.retained m) &&
    partialRefusal.heirsShareRenunciation.established &&
    openGuard (({actualRenunciation := some partialRefusal} : ElectionFile).disclaimed m) &&
    (otherGroundClaim.compulsoryClaimBeforeLegacy heir q).established &&
    (otherGroundClaim.compulsoryClaimBeforeLegacy {heir with person := "Anderer Miterbe"} q).established false &&
    openGuard ({m with entitlement := .unknown}.compulsoryClaimBeforeLegacy heir q) := by decide

theorem the_burdened_heir_deadline_requires_the_exact_receipt_and_no_prior_acceptance :
    (request.permitted m).established &&
    ({request with actor.roleAtIssue.role := .legatee}.permitted m).established false &&
    (silence.fictiveDisclaimer m).established &&
    ({silence with actualAcceptance := some acceptedLate}.fictiveDisclaimer m).established &&
    ({silence with actualAcceptance := some acceptedLate}.retained m).established false &&
    disputed ({silence with actualAcceptance := some accepted}.fictiveDisclaimer m) &&
    openGuard (({request := some {responseFile with window.noAcceptanceBeforeTheBoundary := .unknown}} : ElectionFile).fictiveDisclaimer m) &&
    (({request := some {responseFile with deadline.receipt := "Anderer Zugang"}} : ElectionFile).fictiveDisclaimer m).established false := by decide

private def row (id description : String) (results : List (Branch String)) : PackageCase :=
  ⟨"CPE-" ++ id,description,results,some probate.asOf,[],
    ["Rechtlich ermittelte Fristgrenzen sind konkrete Fallprämissen. Belastung, Ausschlagung, Annahme und rechnerische Folgen betreffen denselben Erbfall."]⟩

def cases : List PackageCase := [
  row "HEIR-DISCLAIMS-AFTER-KNOWLEDGE" "Die pflichtteilsberechtigte Erbin lernt die angeordnete Testamentsvollstreckung nach Erbfall und Bekanntgabe kennen. Ihre nach §§ 1944–45 geprüfte Ausschlagung ist fristgemäß."
    (heirElection.findings heir),
  row "HEIR-DISCLAIMS-LATE" "Die eingegebene, rechtlich ermittelte Frist zur Ausschlagung des beschwerten Erbteils ist bei der Erklärung bereits abgelaufen."
    (untimely.findings heir),
  row "DISPOSITION-AS-SUBSEQUENT-HEIR" "Die pflichtteilsberechtigte Person ist gerade selbst als Nacherbe eingesetzt und erklärt zum genau bezeichneten Erbteil die wirksame Ausschlagung."
    (subsequent.findings heir),
  row "KNOWLEDGE-OF-A-DIFFERENT-BURDEN" "Die bekannte Beschwerung betrifft einen anderen rechtlich bezeichneten Ausschnitt der Urkunde."
    (wronglyLinked.findings heir),
  row "DEADLINE-EVIDENCE-BEFORE-KNOWLEDGE" "Der Fristbeleg entstand für den gewöhnlichen Fristbeginn, zeitlich vor Kenntnis der konkret belegten Beschwerung."
    (wrongDeadline.findings heir),
  row "EARLY-DISCLAIMER-OPEN-BURDEN-KNOWLEDGE" "Die Ausschlagung ging vor der rechtlich belegten Mindestgrenze ein. Der Zeitpunkt der Kenntnis der Beschwerung bleibt offen."
    (earlyClaim.findings heir),
  row "EARLY-DISCLAIMER-WITH-LATER-KNOWN-START" "Die rechtlich belegte Mindestgrenze wahrt die Ausschlagung bereits. Der für die konkrete Frist wegen bekannter Beschwerung spätere Beginn ist zusätzlich belegt."
    (earlyWithKnowledge.findings heir),
  row "LEGACY-ACTUALLY-DISCLAIMED" "Die Pflichtteilsberechtigte schlägt das zugeordnete Vermächtnis wirksam gegenüber dem Beschwerten aus."
    (m.findings {actualRenunciation := some refused} heir willingness q valuation),
  row "LEGACY-PARTIAL-INHERITED-ELECTION" "Der Miterbe des nach dem Erbfall verstorbenen Bedachten schlägt das ererbte Wahlrecht rechtmäßig nur zur Hälfte aus."
    (m.findings {actualRenunciation := some partialRefusal} heir willingness q valuation),
  row "LEGACY-RETAINED-WITH-DEFICIT" "Die Pflichtteilsberechtigte behält ein Vermächtnis im bewerteten Umfang von 10.000 Euro. Der Pflichtteil vor Anrechnung beträgt 30.000 Euro."
    (m.findings retaining heir willingness q valuation),
  row "LEGACY-RETAINED-WITHOUT-DEFICIT" "Das wirksam angenommene Vermächtnis erreicht mit dem rechtlich angesetzten Wert den vollen Pflichtteil."
    (m.findings retaining heir {willingness with grossFor2307OfTheExactBenefit := 3000000} q valuation),
  row "LEGACY-BURDENS-OPEN" "Die Annahme ist belegt. Es ist offen, ob die Bewertung die in § 2306 bezeichneten Belastungen zutreffend außer Ansatz ließ."
    (m.findings retaining heir {willingness with qualifiedValuationOfBenefitWith2306ChargesDisregarded := .unknown} q valuation),
  row "LEGACY-DEEMED-DISCLAIMED" "Der beschwerte Erbe fordert zur Annahmeerklärung auf. Die konkret zugeordnete angemessene Frist läuft ohne vorherige wirksame Annahmeerklärung ab."
    (m.findings silence heir willingness q valuation),
  row "ACCEPTANCE-AFTER-LEGACY-DEADLINE" "Erst nach dem rechtlich belegten Fristende wird eine Annahme erklärt. Die vorherige fristgerechte Annahme ist ausgeschlossen."
    (m.findings {silence with actualAcceptance := some acceptedLate} heir willingness q valuation),
  row "CONTRADICTORY-TIMELY-ACCEPTANCE" "Die für diese Zuwendung vollständige negative Antwortakte widerspricht der tatsächlich vor Ablauf belegten wirksamen Annahme."
    (m.findings {silence with actualAcceptance := some accepted} heir willingness q valuation),
  row "LEGACY-RESPONSE-RECORD-OPEN" "Die Frist ist abgelaufen. Ob für das Vermächtnis rechtzeitig die Annahme erklärt wurde, ist noch offen."
    (m.findings {request := some {responseFile with window.noAcceptanceBeforeTheBoundary := .unknown}} heir willingness q valuation),
  row "REQUEST-FROM-NONHEIR" "Der bezeichnete Auffordernde hat zwar die Stellung eines Vermächtnisnehmers, ist jedoch kein Erbe."
    (m.findings {request := some {responseFile with request.actor.roleAtIssue.role := .legatee}} heir willingness q valuation)]

end Examples

def package : Package := ⟨"compulsory-share-elections",
  "Ausschlagung beim beschwerten Erbteil oder bei einem Vermächtnis nach §§ 2306–2307 BGB",Examples.cases⟩

end GermanLegalLean.BGB.CompulsoryShareElections
