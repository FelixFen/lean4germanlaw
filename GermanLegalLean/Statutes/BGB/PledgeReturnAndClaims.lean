import GermanLegalLean.Statutes.BGB.PledgeProtectionAndSubstitution
import GermanLegalLean.Statutes.BGB.OwnershipProtectionAndCoownership
import GermanLegalLean.Statutes.BGB.OwnershipClaims
import GermanLegalLean.Statutes.BGB.JointDebtorContribution
import GermanLegalLean.Statutes.BGB.MortgageOwnerSatisfaction
import GermanLegalLean.Statutes.BGB.PerformanceDeposit

namespace GermanLegalLean.BGB.PledgeReturnAndClaims

open AvoidanceGrounds (Moment Observation)
open PledgeIncidentsAndCare (PledgeAt PledgeKey)
open MortgageEstablishmentAndScope (Money)
open MovablePledges (SecuredClaimActivation)

abbrev commonSecuritySource := "bgb.1222.1.each-pledged-thing-liable-for-whole-claim"
abbrev returnAfterEndSource := "bgb.1223.1.1.return-after-pledge-extinguishes"
abbrev returnAgainstSatisfactionSource := "bgb.1223.2.1.return-against-satisfaction-on-debtors-performance-power"
abbrev depositSource := "bgb.1224.1.satisfaction-through-effective-deposit"
abbrev setOffSource := "bgb.1224.1.satisfaction-through-effective-setoff"
abbrev transferSource := "bgb.1225.1.performing-third-party-pledgor-acquires-satisfied-part"
abbrev prioritySource := "bgb.1225.2.corresponding-creditor-protection-under-774"
abbrev objectionsSource := "bgb.1225.2.corresponding-preservation-of-internal-objections-under-774"
abbrev contributionSource := "bgb.1225.2.corresponding-co-security-contribution-under-774-and-426"
abbrev limitationPledgorSource := "bgb.1226.1.six-month-limitation-for-change-or-deterioration-claims"
abbrev limitationExpensesSource := "bgb.1226.1.six-month-limitation-for-pledgees-expense-claims"
abbrev limitationRemovalSource := "bgb.1226.1.six-month-limitation-for-consent-to-removal"
abbrev recoveryStartSource := "bgb.1226.2.corresponding-548-start-at-actual-recovery"
abbrev returnClaimExpirySource := "bgb.1226.2.corresponding-548-simultaneous-limitation-with-return-claim"
abbrev terminationStartSource := "bgb.1226.2.corresponding-548-start-at-relationship-end"
abbrev recoveryAnalogySource := "bgb.1227.1.corresponding-vindication-for-interference-with-pledge"
abbrev interferenceAnalogySource := "bgb.1227.1.corresponding-removal-or-injunction-for-interference-with-pledge"
abbrev relatedAnalogySource := "bgb.1227.1.corresponding-ownership-related-claims-for-interference-with-pledge"

private def premise (label : String) (e : Evidence) (refs : List String) : Guard := .fact label e refs
private def gap (label : String) (refs : List String) : Guard := premise label .unknown refs
private def tick (o : Observation) : Option Tick := o.when?.bind Moment.tick?
private def before (a b : Moment) : Bool := a.noLaterThan b && !b.noLaterThan a
private def same (a b : Moment) : Bool := a.noLaterThan b && b.noLaterThan a

private def compareTime (a b : Observation) (rel : Moment → Moment → Bool) (label : String) (refs : List String) : Guard :=
  match a, b with
  | .occurred left, .occurred right => .check label (rel left right)
  | .disputed, _ | _, .disputed => premise label .disputed refs
  | .absent, _ | _, .absent => premise label .no refs
  | _, _ => gap label refs

private def branch (id : String) (refs : List String) (subject outcome : String) (guard : Guard)
    (eventAt : Option Tick := none) : Branch String :=
  ⟨id, refs.eraseDups, subject, outcome, guard, if guard.established then eventAt else none⟩

structure PledgePosition where
  security : PledgeAt
  pledgor : String
  personalDebtor : String
  pledgorRoleAtReference : Evidence := .unknown
  personalDebtorOfSameClaimAtReference : Evidence := .unknown
  deriving Repr

def PledgePosition.asOf (p : PledgePosition) : Moment := p.security.pledge.context.asOf

def PledgePosition.claim (p : PledgePosition) : String := p.security.pledge.claim.id

private def PledgePosition.roles (p : PledgePosition) (refs : List String) : Guard :=
  .all [p.security.guard refs,
    .check "Verpfänder für genau diese Pfandsache ist bezeichnet" !p.pledgor.isEmpty,
    premise "Verpfänderstellung ist zu der bezeichneten Pfandbeziehung und Prüfzeitmarke festgestellt"
      p.pledgorRoleAtReference refs]

private def PledgePosition.personalRole (p : PledgePosition) (refs : List String) : Guard :=
  .all [.check "Persönlicher Schuldner der bestimmten Schuld zum Bezugszeitpunkt ist bezeichnet" !p.personalDebtor.isEmpty,
    premise "Die bezeichnete Person ist zur relevanten Zeit persönlicher Schuldner genau dieser Forderung"
      p.personalDebtorOfSameClaimAtReference refs]

structure MultiplePledge where
  id : String
  claim : String
  creditor : String
  comparedAt : Observation
  onePledgeRelationshipWithThisCommonClaim : Evidence := .unknown
  completeMemberReview : Evidence := .unknown
  deriving Repr

structure PledgedMember where
  commonPledge : String
  security : PledgeAt
  activation : SecuredClaimActivation
  belongsToSameMultiplePledge : Evidence := .unknown
  deriving Repr

private def MultiplePledge.memberScope (c : MultiplePledge) (p : PledgedMember) : Guard :=
  let refs := [commonSecuritySource]
  .all [p.security.secures p.activation refs,
    .check "Sache deckt dieselbe Forderung zum Nutzen desselben Pfandgläubigers in der gemeinsamen Pfandbeziehung"
      (!c.id.isEmpty && p.commonPledge == c.id && p.security.pledge.claim.id == c.claim && p.security.holder == c.creditor),
    compareTime c.comparedAt p.security.atTime same "Alle geprüften Pfandbeziehungen sind für dieselbe Zeitmarke nachgewiesen" refs,
    premise "Betrachtete Sachen haften im rechtlich beurteilten Umfang im gemeinsamen Pfandzusammenhang für diese Forderung"
      c.onePledgeRelationshipWithThisCommonClaim refs]

private def PledgedMember.sameMembershipQuestion (p q : PledgedMember) : Bool :=
  p.commonPledge == q.commonPledge && p.security.key == q.security.key &&
    p.security.pledge.claim.id == q.security.pledge.claim.id && p.security.holder == q.security.holder &&
    match p.security.atTime, q.security.atTime with
    | .occurred a, .occurred b => same a b
    | _, _ => false

private def mergeMembershipEvidence : Evidence → Evidence → Evidence
  | .unknown, e | e, .unknown => e
  | .yes, .yes => .yes
  | .no, .no => .no
  | _, _ => .disputed

private def MultiplePledge.contains (c : MultiplePledge) (members : List PledgedMember) (p : PledgedMember) : Guard :=
  let refs := [commonSecuritySource]
  let related := members.filter (p.sameMembershipQuestion ·)
  let records := if related.isEmpty then [p] else related
  let combined := records.foldl (fun evidence record =>
    mergeMembershipEvidence evidence record.belongsToSameMultiplePledge) .unknown
  let scopes := records.map (c.memberScope ·)
  let scope :=
    if scopes.any (·.established) && scopes.any (·.established false) then
      premise "Belege zu Pfandbestand und zugehöriger Forderung sind für dieselbe Sache und Zeit widersprüchlich" .disputed refs
    else .any scopes
  .all [scope, premise "Zugehörigkeit genau dieser Sache zur gemeinsamen Pfandsicherung am geprüften Zeitpunkt" combined refs]

def multiplePledgeRules (c : MultiplePledge) (members : List PledgedMember) : List (Branch String) :=
  let refs := [commonSecuritySource]
  members.map fun p =>
    let alternatives := members.filter (·.security.key.object != p.security.key.object)
    let another := Guard.any ((alternatives.map (c.contains members ·)) ++
      [.all [.deny (premise "Die für die Mehrsachenprüfung relevante Sachliste ist vollständig erfasst" c.completeMemberReview refs),
        gap "Eine weitere rechtlich gemeinsam haftende Sache" refs]])
    branch "1222-each-identified-pledged-thing-covers-the-whole-debt" refs p.security.key.object.thing
      s!"Diese Sache haftet im gemeinsam belegten Pfand für die ganze Forderung {c.claim}."
      (.all [c.contains members p, another]) (tick c.comparedAt)

structure PledgeExtinction where
  pledge : PledgeKey
  previousHolder : String
  affectedPledgor : String
  reason : String
  occurrence : Observation
  extinguishesThisPledgeInFull : Evidence := .unknown
  deriving Repr

structure ActualReturn where
  pledge : PledgeKey
  transferringFormerHolder : String
  receivingPledgor : String
  occurrence : Observation
  legallyRestoresPossessionToThisPledgor : Evidence := .unknown
  deriving Repr

private def PledgeExtinction.guard (e : PledgeExtinction) (c : PledgePosition) : Guard :=
  let refs := [returnAfterEndSource]
  .all [c.roles refs,
    .check "Erlöschensbeleg betrifft diese Pfandsache und die zugeordneten Personen"
      (e.pledge == c.security.key && e.previousHolder == c.security.holder && e.affectedPledgor == c.pledgor && !e.reason.isEmpty),
    e.occurrence.seen c.asOf "Rechtliches Erlöschen gerade des Pfandrechts" refs,
    compareTime c.security.atTime e.occurrence Moment.noLaterThan "Erlöschen betrifft das zuvor geprüfte aktive Pfandrecht" refs,
    premise "Der angegebene Grund hat dieses Pfandrecht vollständig erlöschen lassen" e.extinguishesThisPledgeInFull refs]

def returnAfterExtinctionRules (c : PledgePosition) (e : PledgeExtinction)
    (returned : Option ActualReturn := none) : List (Branch String) :=
  let refs := [returnAfterEndSource]
  let former := e.guard c
  let received := match returned with
    | none => gap "Tatsächliche Rückgabe der Pfandsache an den Verpfänder" refs
    | some r =>
      if r.pledge != e.pledge || r.transferringFormerHolder != e.previousHolder || r.receivingPledgor != e.affectedPledgor then
        gap "Die Rückgabeakte belegt die Herausgabe genau dieser Sache durch und an diese Personen" refs
      else .all [r.occurrence.seen c.asOf "Durchgeführte Rückgabe der konkreten Pfandsache" refs,
        compareTime e.occurrence r.occurrence Moment.noLaterThan "Rückgabe wird beim oder nach dem Erlöschen nachgewiesen" refs,
        premise "Der Verpfänder hat diese Sache bei dem Vorgang in rechtlich geschuldeter Weise zurückerhalten"
          r.legallyRestoresPossessionToThisPledgor refs]
  [branch "1223-duty-to-return-the-pledged-thing-after-extinction" refs e.pledge.id
    "Das Erlöschen des Pfandrechts löst die Pflicht aus, die Pfandsache dem Verpfänder zurückzugeben."
    former (tick e.occurrence),
   branch "1223-actual-return-after-extinction-is-separately-established" refs e.pledge.id
    "Die nach dem Erlöschen geschuldete Rückgabe an den Verpfänder ist durch einen eigenen Erfüllungsbeleg festgestellt."
    (.all [former, received]) (returned.bind (fun r => tick r.occurrence))]

structure PerformancePower where
  pledge : PledgeKey
  claim : String
  debtor : String
  atTime : Observation
  mayPerformThisClaimAtThatTime : Evidence := .unknown
  deriving Repr

private def PerformancePower.guard (p : PerformancePower) (c : PledgePosition) (activation : SecuredClaimActivation) : Guard :=
  let refs := [returnAgainstSatisfactionSource]
  .all [c.roles refs, c.security.secures activation refs, c.personalRole refs,
    .check "Leistungsbefugnis gehört zum persönlichen Schuldner und zur identischen gesicherten Forderung"
      (p.claim == c.claim && p.pledge == c.security.key && p.debtor == c.personalDebtor),
    compareTime p.atTime c.security.atTime same "Leistungsbefugnis ist am maßgeblichen Bezugszeitpunkt geprüft" refs,
    premise "Der Schuldner darf die mit dem Pfand gesicherte Leistung in diesem Umfang bewirken" p.mayPerformThisClaimAtThatTime refs]

def returnAgainstSatisfactionRule (c : PledgePosition) (a : SecuredClaimActivation) (p : PerformancePower) : Branch String :=
  let refs := [returnAgainstSatisfactionSource]
  branch "1223-pledgor-can-demand-return-against-creditor-satisfaction" refs c.security.key.id
    "Sobald der persönliche Schuldner leisten darf, kann der Verpfänder Rückgabe gegen Befriedigung des Pfandgläubigers verlangen."
    (p.guard c a) (tick p.atTime)

structure PledgorSetOff where
  counterclaim : String
  counterCreditor : String
  counterDebtor : String
  legallyPermissiblePairUnderPledgeRule : Evidence := .unknown
  effectiveDeclarationInThisMatter : Evidence := .unknown
  beginsLegalEffect : Observation := .unknown
  deriving Repr

inductive SatisfactionMode where
  | payment (actualEffectOnThisClaim : Evidence)
  | deposit (office : String) (groundsAndCompetenceEstablished : Evidence) (actuallyDepositedForThisClaim : Evidence)
      (withdrawalExcludedOrOtherEffectClear : Evidence)
  | setOff (evidence : PledgorSetOff)
  | ordinarySetOff (proof : SetOff.Facts)
  | unknown | disputed
  deriving Repr

structure Satisfaction where
  pledge : PledgeKey
  claim : String
  id : String
  paidBy : String
  creditor : String
  event : Observation
  credited : Money
  balanceBefore : Money
  dischargesInExactlyThisExtent : Evidence := .unknown
  manner : SatisfactionMode := .unknown
  deriving Repr

private def Satisfaction.scope (s : Satisfaction) (c : PledgePosition) (a : SecuredClaimActivation)
    (refs : List String) : Guard :=
  .all [c.roles refs, c.security.secures a refs, c.personalRole refs,
    .check "Befriedigung ist auf Verpfänder, Pfandgläubiger und gesicherte Forderung bezogen"
      (!s.id.isEmpty && s.pledge == c.security.key && s.claim == c.claim && s.paidBy == c.pledgor && s.creditor == c.security.holder),
    compareTime s.event c.security.atTime same "Vorgang und hierfür einschlägige Pfand- und Schuldnerstellung sind zur selben Zeitmarke belegt" refs,
    .check "Befriedigter Teil ist positiv, reicht maximal zur offenen Forderung und hat dieselbe Einheit"
      (s.credited.positive && s.balanceBefore.positive && s.credited.currencyUnit == s.balanceBefore.currencyUnit &&
        s.credited.units ≤ s.balanceBefore.units),
    premise "Für die bestimmte Forderung und diesen Betrag ist der rechtliche Befriedigungsumfang eigenständig bestätigt"
      s.dischargesInExactlyThisExtent refs]

private def Satisfaction.modeGuard (s : Satisfaction) (c : PledgePosition) : Guard :=
  match s.manner with
  | .payment effective => premise "Tatsächlich bewirkte Leistung befriedigt den Pfandgläubiger wegen der konkret gesicherten Forderung"
      effective [returnAgainstSatisfactionSource]
  | .deposit office grounds completed release =>
    let refs := [depositSource, PerformanceDeposit.discharge]
    .all [.check "Öffentliche Hinterlegungsstelle ist bezeichnet" !office.isEmpty,
      premise "Rechtlich einschlägiger Hinterlegungsgrund sowie Gegenstand und zuständige Stelle sind festgestellt" grounds refs,
      premise "Dieser Verpfänder hat für genau diesen Gläubiger und diese Forderung tatsächlich hinterlegt" completed refs,
      premise "Rücknahme und andere Voraussetzungen sind so geklärt, dass die Hinterlegung tatsächlich befriedigend wirkt"
        release refs]
  | .setOff counter =>
    let refs := [setOffSource, SetOff.extinctionSource]
    .all [.check "Gegenforderung steht dem Verpfänder gegen diesen Pfandgläubiger zu und ist einzeln bezeichnet"
        (!counter.counterclaim.isEmpty && counter.counterclaim != s.claim && counter.counterCreditor == s.paidBy && counter.counterDebtor == s.creditor),
      premise "Eine für gerade diese persönliche Forderung rechtlich mögliche Aufrechnung durch den Verpfänder ist gesondert festgestellt"
        counter.legallyPermissiblePairUnderPledgeRule refs,
      premise "Die Aufrechnung gegen diese Forderung ist wirksam erklärt" counter.effectiveDeclarationInThisMatter refs,
      compareTime counter.beginsLegalEffect s.event Moment.noLaterThan "Anrechnungswirkung setzt beim oder vor dem Erklärungszeitpunkt ein" refs]
  | .ordinarySetOff f =>
    let refs := [setOffSource, SetOff.extinctionSource]
    let pair := f.current.claims
    if pair.passive.obligation != s.claim || pair.passive.creditor != s.creditor || pair.active.creditor != s.paidBy ||
        pair.passive.debtor != c.personalDebtor || s.paidBy != c.personalDebtor then
      gap "Die allgemeine Aufrechnungslage passt zur persönlichen Schuld und zu genau diesen Beteiligten" refs
    else
      .all [f.extinction, match f.discharge?, tick s.event with
        | some result, some t => .check "Aufrechnungslage rechnet genau den hier bezifferten Betrag und Wirksamkeitsvorgang an"
            (result.uponNotice == t && result.units == s.credited.units && result.unit == s.credited.currencyUnit)
        | _, _ => gap "Belegter Deckungsumfang und zugeordneter Erklärungszeitpunkt der Aufrechnung" refs]
  | .unknown => gap "Befriedigungsart im konkreten Fall" [returnAgainstSatisfactionSource, depositSource, setOffSource]
  | .disputed => premise "Befriedigungsart im konkreten Fall ist streitig" .disputed [depositSource, setOffSource]

private def Satisfaction.guard (s : Satisfaction) (c : PledgePosition) (a : SecuredClaimActivation)
    (refs : List String) : Guard := .all [s.scope c a refs, s.modeGuard c]

private def Satisfaction.effectiveAt (s : Satisfaction) : Option Tick :=
  match s.manner with
  | .setOff m => tick m.beginsLegalEffect
  | .ordinarySetOff f => f.discharge?.map (·.deemedAt)
  | _ => tick s.event

def satisfactionRules (c : PledgePosition) (a : SecuredClaimActivation) (p : PerformancePower)
    (s : Satisfaction) : List (Branch String) :=
  let description := s!"Der Pfandgläubiger ist wegen dieser Forderung im Umfang von {s.credited.units} {s.credited.currencyUnit} befriedigt."
  let (id, src) := match s.manner with
    | .payment _ => ("1223-satisfaction-through-payment-by-pledgor", returnAgainstSatisfactionSource)
    | .deposit .. => ("1224-satisfaction-through-effective-deposit", depositSource)
    | .setOff _ | .ordinarySetOff _ => ("1224-satisfaction-through-effective-setoff", setOffSource)
    | _ => ("1224-legal-satisfaction-mode-open", returnAgainstSatisfactionSource)
  let performed := s.guard c a [src]
  let completed := .all [performed, p.guard c a, .check "Die gesicherte Forderung ist durch diesen Vorgang vollständig befriedigt"
    (s.credited.units == s.balanceBefore.units)]
  let notice := branch id [src] s.id description performed (tick s.event)
  [notice, branch "1223-full-satisfaction-attested-for-concrete-return-demand" [returnAgainstSatisfactionSource] s.id
    "Für dieses nach Maßgabe der Leistungsbefugnis zulässige Rückgabeverlangen ist die konkrete gesicherte Forderung vollständig befriedigt."
    completed (tick s.event)] ++ match s.manner with
  | .setOff _ | .ordinarySetOff _ => [branch "1224-setoff-effect-kept-separate-from-actual-declaration" [setOffSource, SetOff.extinctionSource] s.id
      "Die Aufrechnung wirkt im belegten Umfang zum rechtlich bestimmten Zeitpunkt ihres Gegenüberstehens. Die Erklärungszeit wird gesondert ausgewiesen."
      performed s.effectiveAt]
  | _ => []

structure CoPledgorReview where
  pledge : PledgeKey
  claim : String
  payingPledgor : String
  otherPledgor : String
  analogyUnder774And426AppliesHere : Evidence := .unknown
  contributionLegallyQuantified : Evidence := .unknown
  payableAmount : Money
  deriving Repr

def subrogationRules (c : PledgePosition) (a : SecuredClaimActivation)
    (s : Satisfaction) (contribution : Option CoPledgorReview := none) : List (Branch String) :=
  let refs := [transferSource]
  let transfer := Guard.all [s.guard c a refs, .check "Leistender Verpfänder und damaliger persönlicher Schuldner sind verschiedene Personen"
    (c.pledgor != c.personalDebtor)]
  let within := match contribution with
    | none => gap "Rechtlich entsprechendes Mitverpfänderverhältnis und Innenausgleich nach §§ 774, 426" [contributionSource]
    | some r => .all [.check "Ausgleich betrifft dieselbe Forderung und den leistenden sowie einen anderen Verpfänder"
        (r.pledge == c.security.key && r.claim == s.claim && r.payingPledgor == c.pledgor && !r.otherPledgor.isEmpty &&
          r.otherPledgor != c.pledgor && r.payableAmount.currencyUnit == s.credited.currencyUnit &&
          r.payableAmount.positive && r.payableAmount.units ≤ s.credited.units),
      premise "Für genau diese Sicherungsgeber gilt die rechtlich beurteilte entsprechende Anwendung von § 774 Absatz 2 und § 426"
        r.analogyUnder774And426AppliesHere [contributionSource, JointDebtorContribution.equalShareSource],
      premise "Der geltend gemachte Innenausgleich ist im konkret geprüften Umfang geschuldet"
        r.contributionLegallyQuantified [contributionSource, JointDebtorContribution.differentShareSource]]
  [branch "1225-claim-passes-to-paying-third-party-pledgor-in-satisfied-extent" refs s.claim
    s!"Die Forderung geht in Höhe von {s.credited.units} {s.credited.currencyUnit} auf den leistenden Verpfänder {c.pledgor} über."
    transfer (tick s.event),
   branch "1225-transfer-must-not-prejudice-the-original-creditor" [prioritySource, MortgageOwnerSatisfaction.suretyPrioritySource] s.claim
    "Der Verpfänder kann den Forderungsübergang nur geltend machen, soweit der ursprüngliche Gläubiger dadurch keinen Nachteil erleidet."
    transfer (tick s.event),
   branch "1225-original-creditor-is-protected-on-the-remaining-claim" [prioritySource] s.claim
    s!"Für die offene Restforderung des ursprünglichen Gläubigers sind {s.balanceBefore.units - s.credited.units} {s.credited.currencyUnit} festgestellt. Der Teilübergang kann ihm gegenüber nicht zum Nachteil dieser Position geltend gemacht werden."
    (.all [transfer, .check "Eine konkrete Restforderung des ursprünglichen Gläubigers bleibt offen" (s.credited.units < s.balanceBefore.units)]) (tick s.event),
   branch "1225-internal-objections-remain-available-in-principle" [objectionsSource, MortgageOwnerSatisfaction.suretyInternalSource] s.claim
    "Einwendungen des persönlichen Schuldners aus seinem Rechtsverhältnis zum Verpfänder bleiben gegenüber dem Übernehmer der Forderung erhalten."
    transfer (tick s.event),
   branch "1225-co-pledgor-contribution-requires-the-appropriate-relationship" [contributionSource] s.claim
    "Der geltend gemachte Innenausgleich ist in diesem besonders geprüften Mitverpfänderverhältnis in entsprechender Anwendung von §§ 774, 426 BGB belegt."
    (.all [transfer, within]) (tick s.event)]

inductive LimitationClaimKind where
  | pledgorsDamageFromChangeOrDeterioration
  | pledgeesExpenses
  | pledgeesPermissionToRemoveInstallation
  | outside | unknown | disputed
  deriving BEq, Repr

private def LimitationClaimKind.source : LimitationClaimKind → String
  | .pledgeesExpenses => limitationExpensesSource
  | .pledgeesPermissionToRemoveInstallation => limitationRemovalSource
  | _ => limitationPledgorSource

structure LimitationClaim where
  pledge : PledgeKey
  id : String
  claimant : String
  against : String
  kind : LimitationClaimKind
  belongsToTheIdentifiedStatutoryClass : Evidence := .unknown
  deriving Repr

private def LimitationClaim.scope (l : LimitationClaim) (c : PledgePosition) : Guard :=
  let refs := [l.kind.source]
  .all [c.roles refs,
    .check "Spezieller Verjährungsbefund gehört zu einer bezeichneten Forderung aus genau dieser Pfandbeziehung"
      (l.pledge == c.security.key && !l.id.isEmpty),
    premise "Der konkrete Anspruch fällt in die bezeichnete gesetzliche Anspruchsgruppe"
      l.belongsToTheIdentifiedStatutoryClass refs,
    match l.kind with
    | .pledgorsDamageFromChangeOrDeterioration => .check "Anspruch des Verpfänders richtet sich gegen den Pfandgläubiger"
        (l.claimant == c.pledgor && l.against == c.security.holder)
    | .pledgeesExpenses | .pledgeesPermissionToRemoveInstallation => .check "Anspruch des Pfandgläubigers richtet sich gegen den Verpfänder"
        (l.claimant == c.security.holder && l.against == c.pledgor)
    | .outside => .bottom
    | .unknown => gap "Typ des konkreten geltend gemachten Anspruchs" refs
    | .disputed => premise "Anspruchstyp ist streitig" .disputed refs]

structure CalendarStart where
  pledge : PledgeKey
  atTime : Observation
  sameLegalTrigger : Evidence := .unknown
  deriving Repr

structure ReturnLimitation where
  pledge : PledgeKey
  returnClaim : String
  returnClaimant : String
  formerHolder : String
  limitationBeganToBarReturn : Observation
  correspondingReturnClaimLegallyTimeBarred : Evidence := .unknown
  deriving Repr

inductive LimitationCalendar where
  | unadjusted (allAdjustmentsRuledOut : Evidence)
  | adjusted (firstTimeAfterExpiration : Observation) (adjustmentGround : String)
      (correctlyDeterminedIncludingAnyCalendarAndLimitationEvents : Evidence)
  | unknown | disputed
  deriving Repr

structure PledgeLimitationReview where
  recovered : Option CalendarStart := none
  endedRelation : Option CalendarStart := none
  returnClaimBar : Option ReturnLimitation := none
  calendar : LimitationCalendar := .unknown
  deriving Repr

private def CalendarStart.target (start : Option CalendarStart) (c : PledgePosition) (label : String)
    (refs : List String) : Observation × Guard :=
  match start with
  | none => (.unknown, gap label refs)
  | some s =>
    if s.pledge != c.security.key then (.unknown, gap (label ++ " für genau dieses Pfand") refs)
    else (s.atTime, .all [s.atTime.seen c.asOf label refs,
      compareTime c.security.pledge.completed s.atTime Moment.noLaterThan "Verjährungsbeginn betrifft ein Ereignis in der konkret belegten Pfandbeziehung" refs,
      premise "Dieses Ereignis ist für den berechneten Verjährungsbeginn rechtlich maßgeblich" s.sameLegalTrigger refs])

private def PledgeLimitationReview.actualStart (f : PledgeLimitationReview) (l : LimitationClaim)
    (c : PledgePosition) : Observation × Guard :=
  match l.kind with
  | .pledgorsDamageFromChangeOrDeterioration => CalendarStart.target f.recovered c
      "Tatsächlicher Rückerhalt gerade dieser Pfandsache durch den Verpfänder" [recoveryStartSource]
  | .pledgeesExpenses | .pledgeesPermissionToRemoveInstallation => CalendarStart.target f.endedRelation c
      "Rechtliche Beendigung gerade dieses Pfandverhältnisses" [terminationStartSource]
  | .outside => (.absent, .bottom)
  | .unknown => (.unknown, gap "Auf die Anspruchsart bezogener Anfang der kurzen Verjährung" [l.kind.source])
  | .disputed => (.disputed, premise "Anspruchstyp und möglicher Verjährungsbeginn sind streitig" .disputed [l.kind.source])

def unadjustedSixMonthEnd (o : Observation) : Option Moment := do
  let mark ← o.when?
  let during ← (Deadlines.periodEnd mark.day .event (.months 6)).toOption
  return ⟨during.lastDay.addDays 1, 0⟩

private def PledgeLimitationReview.bounds (f : PledgeLimitationReview) (l : LimitationClaim) (c : PledgePosition) :
    Option Tick × Guard :=
  let refs := [l.kind.source]
  let (start, qualified) := f.actualStart l c
  let boundary := match f.calendar with
    | .unadjusted ruledOut =>
      let scope := premise "Für dieses Intervall sind gesetzlich erhebliche Abweichungen, einschließlich Wochenend- und Feiertagsregeln, Hemmung und Neubeginn ausgeschlossen"
        ruledOut refs
      match unadjustedSixMonthEnd start with
      | some ending => (some ending, scope)
      | none => (none, .all [scope, gap "Sechs Kalendermonate ab dem qualifizierten Ereignis sind noch nicht berechenbar" refs])
    | .adjusted legalEnd cause settled => (legalEnd.when?, .all [
        .check "Abweichungs- oder Unterbrechungsgrund ist konkret bezeichnet" !cause.isEmpty,
        compareTime start legalEnd before "Ende dieser Verjährungsfrist liegt nach ihrem einschlägigen Anfang" refs,
        premise "Erster Zeitpunkt nach endgültigem Ablauf bestimmt sich unter Einrechnung aller rechtlich einschlägigen Ereignisse und Fristregeln"
          settled refs])
    | .unknown => (none, gap "Maßgebliches Ende bei kalender- und verjährungsbezogenen Besonderheiten" refs)
    | .disputed => (none, premise "Maßgebliche Kalender- oder Verjährungsereignisse sind widersprüchlich festgestellt" .disputed refs)
  let passed := match boundary.1 with
    | some ending => .check "Bewertung liegt bei oder nach der ersten Zeitmarke nach Ablauf der Verjährungsfrist"
        (ending.noLaterThan c.asOf)
    | none => gap "Rechtlich abschließendes Fristende dieser Anspruchsposition" refs
  (boundary.1.bind Moment.tick?, .all [l.scope c, qualified, boundary.2, passed])

private def PledgeLimitationReview.alsoBarredWithReturnClaim (f : PledgeLimitationReview) (l : LimitationClaim)
    (c : PledgePosition) : Option Tick × Guard :=
  let refs := [l.kind.source, returnClaimExpirySource]
  match l.kind with
  | .pledgorsDamageFromChangeOrDeterioration =>
    match f.returnClaimBar with
    | none => (none, gap "Ein dem Verpfänder gegen den Gläubiger zustehender Rückgabeanspruch und seine Verjährung" refs)
    | some r =>
      if r.pledge != c.security.key || r.returnClaimant != l.claimant || r.formerHolder != l.against ||
          r.returnClaim.isEmpty || r.returnClaim == l.id then
        (none, gap "Verjährung des genau dieser Pfandsache zugeordneten Rückgabeanspruchs" refs)
      else (tick r.limitationBeganToBarReturn, .all [l.scope c,
        r.limitationBeganToBarReturn.seen c.asOf "Verjährung des zugeordneten Anspruchs des Verpfänders auf Rückgabe" refs,
        compareTime c.security.pledge.completed r.limitationBeganToBarReturn Moment.noLaterThan
          "Verjährung des Rückgabeanspruchs folgt dem Beginn des Pfandverhältnisses" refs,
        premise "Die Verjährung des genau passenden Rückgabeanspruchs ist entsprechend § 548 Absatz 1 Satz 3 rechtlich festgestellt"
          r.correspondingReturnClaimLegallyTimeBarred refs])
  | .unknown => (none, gap "Gleichlauf mit dem Rückgabeanspruch setzt einen Ersatzanspruch des Verpfänders voraus" refs)
  | .disputed => (none, premise "Anspruchstyp für den Gleichlauf mit dem Rückgabeanspruch ist streitig" .disputed refs)
  | _ => (none, .bottom)

def limitationRules (c : PledgePosition) (l : LimitationClaim) (f : PledgeLimitationReview) : List (Branch String) :=
  let (start, observed) := f.actualStart l c
  let (regularAt, elapsed) := f.bounds l c
  let (parallelAt, parallel) := f.alsoBarredWithReturnClaim l c
  let src := l.kind.source
  let startRef := if l.kind == .pledgorsDamageFromChangeOrDeterioration then recoveryStartSource else terminationStartSource
  [branch "1226-six-month-limitation-starts-at-identified-event" [src, startRef] l.id
      "Die sechsmonatige Frist beginnt beim rechtlich festgestellten Ereignis für genau diesen Anspruchstyp."
      (.all [l.scope c, observed]) (tick start),
   branch "1226-six-month-limitation-period-has-expired" [src, startRef] l.id
      "Die kurze Verjährungsfrist des bezeichneten Anspruchs ist im festgestellten zeitlichen Umfang abgelaufen."
      elapsed regularAt,
   branch "1226-pledgors-damage-claim-is-barred-with-the-return-claim" [returnClaimExpirySource] l.id
      "Aus der Verjährung des zugeordneten Rückgabeanspruchs folgt entsprechend § 548 Absatz 1 Satz 3, dass der Ersatzanspruch des Verpfänders spätestens zu dieser Zeit verjährt ist."
      parallel parallelAt]

inductive Interference where
  | deprivedOrWithheld (defendantPossessesOrWithholds : Evidence) (defendantHasRightToPossessAgainstPledgee : Evidence)
  | other (defendantResponsibleForThisInterference : Evidence) (currentInterference : Evidence)
      (furtherInterferenceLegallyExpected : Evidence) (toleranceForRemoval : Evidence) (toleranceForPrevention : Evidence)
  | outside | unknown | disputed
  deriving Repr

structure PledgeInterference where
  pledge : PledgeKey
  id : String
  interferenceAt : Observation
  defendant : String
  mode : Interference
  impairsSpecificallyThisPledge : Evidence := .unknown
  legalOwnershipAnalogyAppliesToThisCase : Evidence := .unknown
  deriving Repr

private def PledgeInterference.guard (r : PledgeInterference) (c : PledgePosition) (refs : List String) : Guard :=
  .all [c.security.guard refs,
    .check "Beeinträchtigung bezeichnet die geschützte Pfandsache und den konkreten anderen Anspruchsgegner"
      (r.pledge == c.security.key && !r.id.isEmpty && !r.defendant.isEmpty && r.defendant != c.security.holder),
    compareTime c.security.pledge.completed r.interferenceAt Moment.noLaterThan "Beeinträchtigung betrifft das bereits bestellte Pfandrecht" refs,
    compareTime r.interferenceAt c.security.atTime Moment.noLaterThan "Die als maßgeblich bezeichnete Beeinträchtigung liegt bei oder vor der Prüfung" refs,
    premise "Die rechtlich festgestellte Beeinträchtigung betrifft gerade dieses Pfandrecht" r.impairsSpecificallyThisPledge refs,
    premise "Voraussetzungen des konkreten dinglichen Schutzwegs sind entsprechend auf dieses Pfandrecht anzuwenden"
      r.legalOwnershipAnalogyAppliesToThisCase refs]

def protectionRules (c : PledgePosition) (r : PledgeInterference) : List (Branch String) :=
  let returnRefs := [recoveryAnalogySource, OwnershipClaims.vindicationSource, OwnershipClaims.possessionDefenseSource]
  let removeRefs := [interferenceAnalogySource, OwnershipProtectionAndCoownership.removalSource, OwnershipProtectionAndCoownership.toleranceSource]
  let preventRefs := [interferenceAnalogySource, OwnershipProtectionAndCoownership.preventionSource, OwnershipProtectionAndCoownership.toleranceSource]
  let (recovery, remove, prevent) := match r.mode with
    | .deprivedOrWithheld possess defense => (.all [premise "Der Anspruchsgegner besitzt die Sache oder hält sie vor"
        possess returnRefs,
      .deny (premise "Anspruchsgegner hat gegenüber diesem Pfandgläubiger ein wirksames Recht zum Besitz"
        defense returnRefs)], .bottom, .bottom)
    | .other responsible occurs expected toleranceRemoval tolerancePrevention =>
      (.bottom,
       .all [premise "Konkreter Störer ist für die Beeinträchtigung verantwortlich" responsible removeRefs,
         premise "Beeinträchtigung dauert zum maßgeblichen Zeitpunkt fort" occurs removeRefs,
         .deny (premise "Im geprüften Umfang trifft den Pfandgläubiger eine Duldungspflicht gegenüber diesem Störer" toleranceRemoval removeRefs)],
       .all [premise "Konkreter Störer ist für die zu besorgende Beeinträchtigung verantwortlich" responsible preventRefs,
         premise "Weitere Beeinträchtigungen sind konkret zu besorgen" expected preventRefs,
         .deny (premise "Im geprüften Umfang sind weitere Beeinträchtigungen zu dulden" tolerancePrevention preventRefs)])
    | .outside => (.bottom, .bottom, .bottom)
    | .unknown =>
      let kind := gap "Entziehung, Vorenthaltung oder andere Beeinträchtigung dieser konkreten Pfandposition"
        [recoveryAnalogySource, interferenceAnalogySource]
      (kind, kind, kind)
    | .disputed =>
      let kind := premise "Art der Beeinträchtigung der konkreten Pfandposition ist streitig"
        .disputed [recoveryAnalogySource, interferenceAnalogySource]
      (kind, kind, kind)
  let when := tick c.security.atTime
  [branch "1227-recovery-under-corresponding-ownership-rules" returnRefs r.id
    "Der Pfandgläubiger kann in entsprechender Anwendung der Eigentumsschutzregeln die konkret entzogene oder vorenthaltene Pfandsache herausverlangen."
    (.all [r.guard c returnRefs, recovery]) when,
   branch "1227-removal-of-matching-impairment" removeRefs r.id
    "Der Pfandgläubiger kann die konkret festgestellte, andauernde Pfandbeeinträchtigung von dem verantwortlichen Störer beseitigen lassen."
    (.all [r.guard c removeRefs, remove]) when,
   branch "1227-prevention-of-further-matching-impairment" preventRefs r.id
    "Der Pfandgläubiger kann hinsichtlich der konkret zu besorgenden weiteren Beeinträchtigungen Unterlassung verlangen."
    (.all [r.guard c preventRefs, prevent]) when]

inductive FollowUpKind where
  | usesAfterLitigation | damageAfterLitigation | anotherOwnershipClaim (authority : String)
  deriving Repr

structure FollowUpClaim where
  pledge : PledgeKey
  interference : String
  id : String
  defendant : String
  kind : FollowUpKind
  amount : Money
  otherSpecificRequirementsUnderCorrespondingOwnershipProvision : Evidence := .unknown
  deriving Repr

def followUpRule (c : PledgePosition) (r : PledgeInterference) (f : FollowUpClaim) : Branch String :=
  let (label, related) := match f.kind with
    | .usesAfterLitigation => ("Nutzungen nach Rechtshängigkeit", [OwnershipClaims.accruedUseSource])
    | .damageAfterLitigation => ("Schaden nach Rechtshängigkeit", [OwnershipClaims.litigationDamageSource])
    | .anotherOwnershipClaim norm => (norm, [])
  let refs := relatedAnalogySource :: related
  branch "1227-separately-qualified-followup-under-corresponding-ownership-law" refs f.id
    s!"Der konkret belegte Folgeanspruch aus der entsprechenden Eigentumsvorschrift ({label}) erfasst {f.amount.units} {f.amount.currencyUnit}."
    (.all [r.guard c refs,
      .check "Folgeanspruch ist derselben Pfandsache, Beeinträchtigung und Person zugeordnet sowie beziffert"
        (f.pledge == r.pledge && f.interference == r.id && f.defendant == r.defendant && !f.id.isEmpty && !label.isEmpty && f.amount.positive),
      premise "Rechtsgrund und sämtliche besonderen Voraussetzungen dieses Folgeanspruchs sind für die beurteilte Pfandposition eigenständig festgestellt"
        f.otherSpecificRequirementsUnderCorrespondingOwnershipProvision refs]) (tick c.security.atTime)

private def date (month : Std.Time.Month.Ordinal) (day : Std.Time.Day.Ordinal) : Moment :=
  ⟨Std.Time.PlainDate.ofYearMonthDayClip 2030 month day, 0⟩
private def occurredOn (month : Std.Time.Month.Ordinal) (day : Std.Time.Day.Ordinal) : Observation := .occurred (date month day)
private def debtor := "Evren"
private def creditor := "Alya"
private def pledgor := "Noemi"
private def securityClaim := "Forderung F91"
private def firstObject : MovablesTitle.Object := ⟨⟨"Beweglicher Gegenstand A3", .movable⟩, none⟩
private def secondObject : MovablesTitle.Object := ⟨⟨"Beweglicher Gegenstand B2", .movable⟩, none⟩
private def otherKey : PledgeKey := ⟨"Fremdes Pfand P0", ⟨"Gegenstand Y", none⟩⟩
private def standardAsOf := date 10 20

private def createWith (name : String) (thing : MovablesTitle.Object) (owner personal : String) (asOf : Moment) : MovablePledges.PledgeCase := {
  context := ⟨name, thing, owner, creditor, asOf, .yes,
    [⟨thing.key, date 1 2, .before, .ownership owner, .yes⟩,
     ⟨thing.key, date 1 2, .before, .directPossession owner, .yes⟩,
     ⟨thing.key, date 1 2, .atTime, .directPossession creditor, .yes⟩]⟩
  claim := ⟨securityClaim, personal, creditor, .yes, .present .yes⟩
  agreement := ⟨⟨thing.key, owner, creditor, occurredOn 1 1, .yes⟩, securityClaim, .yes, .yes⟩
  route := .delivery ⟨⟨thing.key, owner, creditor, occurredOn 1 2, .yes⟩, .pledgor, .yes, .yes⟩ }

private def actOfSatisfaction := occurredOn 4 5
private def activeAsOf (asOf : Moment := standardAsOf) : PledgePosition :=
  ⟨⟨createWith "Pfand A91" firstObject pledgor debtor asOf, .byOwner, actOfSatisfaction, creditor, .yes⟩, pledgor, debtor, .yes, .yes⟩
private def position := activeAsOf standardAsOf
private def personalPosition : PledgePosition :=
  ⟨⟨createWith "Eigenpfand E91" firstObject pledgor pledgor standardAsOf, .byOwner, actOfSatisfaction, creditor, .yes⟩, pledgor, pledgor, .yes, .yes⟩
private def activationFor (s : PledgeAt) : SecuredClaimActivation := {
  pledge := s.key.id, claim := s.pledge.claim.id, exactClaimStillSecuredInThisReview := .yes }
private def activation := activationFor position.security
private def key := position.security.key
private def joint : MultiplePledge := ⟨"Mehrere Pfandsachen MF3", securityClaim, creditor, actOfSatisfaction, .yes, .yes⟩
private def firstMember : PledgedMember := ⟨joint.id, position.security, activation, .yes⟩
private def secondSecurity : PledgeAt := ⟨createWith "Pfand B91" secondObject "Andreas" debtor standardAsOf,
  .byOwner, actOfSatisfaction, creditor, .yes⟩
private def secondMember : PledgedMember := ⟨joint.id, secondSecurity, activationFor secondSecurity, .yes⟩
private def contradictorySecond : List PledgedMember :=
  [firstMember, secondMember, { secondMember with belongsToSameMultiplePledge := .no }]
private def independentSecurity : PledgeAt := ⟨createWith "Pfand C91" ⟨⟨"Beweglicher Gegenstand C3", .movable⟩, none⟩
  "Ingo" debtor standardAsOf, .byOwner, actOfSatisfaction, creditor, .yes⟩
private def independentMember : PledgedMember := ⟨joint.id, independentSecurity, activationFor independentSecurity, .yes⟩
private def ended : PledgeExtinction := ⟨key, creditor, pledgor, "Belegtes vollständiges Erlöschen", occurredOn 6 1, .yes⟩
private def performedReturn : ActualReturn := ⟨key, creditor, pledgor, occurredOn 6 2, .yes⟩
private def mayPay : PerformancePower := ⟨key, securityClaim, debtor, actOfSatisfaction, .yes⟩
private def partialSatisfaction : Satisfaction := ⟨key, securityClaim, "Teilleistung L7", pledgor, creditor, actOfSatisfaction,
  ⟨3200, "Cent"⟩, ⟨11000, "Cent"⟩, .yes, .payment .yes⟩
private def fullSatisfaction : Satisfaction := { partialSatisfaction with credited := ⟨11000, "Cent"⟩ }
private def byDeposit : Satisfaction := { partialSatisfaction with manner := .deposit "Hinterlegungsstelle H" .yes .yes .yes }
private def depositWithdrawable : Satisfaction := { byDeposit with manner := .deposit "Hinterlegungsstelle H" .yes .yes .no }
private def pledgedSetOff : PledgorSetOff := ⟨"Gegenforderung G32", pledgor, creditor, .yes, .yes, occurredOn 4 3⟩
private def byPledgedSetOff : Satisfaction := { partialSatisfaction with manner := .setOff pledgedSetOff }
private def unassertedSetOff : Satisfaction := { partialSatisfaction with
  manner := .setOff { pledgedSetOff with effectiveDeclarationInThisMatter := .no } }
private def shareReview : CoPledgorReview := ⟨key, securityClaim, pledgor, "Andreas", .yes, .yes, ⟨1300, "Cent"⟩⟩

private def asTick (o : Observation) : Tick := (tick o).getD 0
private def trueSetOff : SetOff.Facts :=
  let claims : SetOff.Claims := ⟨⟨"Eigene Gegenforderung GF1", "Geld", "Geldschuld K2", creditor, pledgor⟩,
    ⟨securityClaim, "Geld", "Persönliche Forderung", pledgor, creditor⟩⟩
  let noticeTick := asTick actOfSatisfaction
  let firstTick := asTick (occurredOn 4 3)
  let current : SetOff.Position := ⟨claims, noticeTick, .yes, .yes, .yes, .yes, .yes, .no, .no, .yes⟩
  { id := "Aufrechnung AP2", description := "Der selbst persönlich schuldende Verpfänder rechnet mit eigener fälliger Forderung auf."
    current, asOf := noticeTick, pinnedApplies := .yes
    notice := some ⟨claims, "Aufrechnungserklärung A2", pledgor, creditor, ⟨"Abgabe", noticeTick, .yes⟩,
      ⟨"Zugang", noticeTick, .yes⟩, .yes, .yes, .unconditionalWithoutTime .yes⟩
    first := some ⟨{ current with atTime := firstTick }, .yes⟩
    amounts := some ⟨claims, noticeTick, "Cent", .found 3200, .found 11000, .yes, .yes⟩ }

private def personalSatisfaction : Satisfaction := { partialSatisfaction with
  pledge := personalPosition.security.key, manner := .ordinarySetOff trueSetOff }
private def personalMayPay : PerformancePower := { mayPay with pledge := personalPosition.security.key, debtor := pledgor }

private def damage : LimitationClaim := ⟨key, "Ersatzanspruch des Verpfänders V23", pledgor, creditor,
  .pledgorsDamageFromChangeOrDeterioration, .yes⟩
private def expense : LimitationClaim := ⟨key, "Verwendungsersatz E23", creditor, pledgor, .pledgeesExpenses, .yes⟩
private def fixtureRight : LimitationClaim := { expense with id := "Wegnahmegestattung W2", kind := .pledgeesPermissionToRemoveInstallation }
private def recovery : CalendarStart := ⟨key, occurredOn 4 16, .yes⟩
private def endOfRelation : CalendarStart := ⟨key, occurredOn 2 12, .yes⟩
private def clocks : PledgeLimitationReview := ⟨some recovery, some endOfRelation, none, .unadjusted .yes⟩
private def barWithReturn : ReturnLimitation := ⟨key, "Herausgabeanspruch R23", pledgor, creditor, occurredOn 7 12, .yes⟩
private def oldDamage := { clocks with recovered := none, returnClaimBar := some barWithReturn }
private def suspended : PledgeLimitationReview := { clocks with
  calendar := .adjusted (occurredOn 11 2) "Rechtlich festgestellte Hemmung im konkret geprüften Verfahren" .yes }

private def withholding : PledgeInterference := ⟨key, "Beeinträchtigung I1", occurredOn 3 10, "Inhaberin Faye",
  .deprivedOrWithheld .yes .no, .yes, .yes⟩
private def disturbance : PledgeInterference := { withholding with mode := .other .yes .yes .yes .no .no }
private def damagedAfterSuit : FollowUpClaim := ⟨key, withholding.id, "Schaden nach Rechtshängigkeit S1", withholding.defendant,
  .damageAfterLitigation, ⟨800, "Cent"⟩, .yes⟩

private def findBranch (result : List (Branch String)) (id : String) : Option (Branch String) := result.find? (·.id == id)
private def supported (result : List (Branch String)) (id : String) : Bool := ((findBranch result id).map (·.supported)).getD false
private def rejected (result : List (Branch String)) (id : String) : Bool := ((findBranch result id).map (·.guard.established false)).getD false
private def unresolved (result : List (Branch String)) (id : String) : Bool :=
  ((findBranch result id).map (fun b => !b.supported && !(b.guard.established false))).getD false
private def disputedMembership (result : List (Branch String)) (id : String) : Bool :=
  ((findBranch result id).map (fun b => (b.guard.gaps).any (·.evidence == .disputed))).getD false
private def effect (result : List (Branch String)) (id : String) : Option Tick := (findBranch result id).bind (·.eventAt)

private def jointBranch := "1222-each-identified-pledged-thing-covers-the-whole-debt"
private def returnDutyBranch := "1223-duty-to-return-the-pledged-thing-after-extinction"
private def actualReturnBranch := "1223-actual-return-after-extinction-is-separately-established"
private def qualifiesFulfilmentBranch := "1223-full-satisfaction-attested-for-concrete-return-demand"
private def depositBranch := "1224-satisfaction-through-effective-deposit"
private def setOffBranch := "1224-satisfaction-through-effective-setoff"
private def setOffBackdateBranch := "1224-setoff-effect-kept-separate-from-actual-declaration"
private def transferBranch := "1225-claim-passes-to-paying-third-party-pledgor-in-satisfied-extent"
private def residualBranch := "1225-original-creditor-is-protected-on-the-remaining-claim"
private def contributionBranch := "1225-co-pledgor-contribution-requires-the-appropriate-relationship"
private def startsBranch := "1226-six-month-limitation-starts-at-identified-event"
private def elapsedBranch := "1226-six-month-limitation-period-has-expired"
private def parallelBranch := "1226-pledgors-damage-claim-is-barred-with-the-return-claim"
private def handOverBranch := "1227-recovery-under-corresponding-ownership-rules"
private def removeBranch := "1227-removal-of-matching-impairment"
private def preventBranch := "1227-prevention-of-further-matching-impairment"

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem multiplePledgeRequiresDistinctObjectsWithTheSameSecuredClaim :
    (multiplePledgeRules joint [firstMember, secondMember]).map Branch.supported = [true, true] ∧
    rejected (multiplePledgeRules joint [firstMember, firstMember]) jointBranch = true ∧
    unresolved (multiplePledgeRules { joint with completeMemberReview := .unknown } [firstMember]) jointBranch = true ∧
    rejected (multiplePledgeRules joint [firstMember, { secondMember with commonPledge := "Anderer Zusammenhang" }]) jointBranch = true ∧
    unresolved (multiplePledgeRules joint contradictorySecond) jointBranch = true ∧
    disputedMembership (multiplePledgeRules joint contradictorySecond) jointBranch = true ∧
    supported (multiplePledgeRules joint (contradictorySecond ++ [independentMember])) jointBranch = true := by decide

set_option maxRecDepth 8192 in
theorem rightExtinctionAndPerformancePowerGiveSeparateReturnFindings :
    supported (returnAfterExtinctionRules position ended) returnDutyBranch = true ∧
    unresolved (returnAfterExtinctionRules position ended) actualReturnBranch = true ∧
    supported (returnAfterExtinctionRules position ended (some performedReturn)) actualReturnBranch = true ∧
    unresolved (returnAfterExtinctionRules position ended (some { performedReturn with pledge := otherKey })) actualReturnBranch = true ∧
    rejected (returnAfterExtinctionRules position { ended with occurrence := occurredOn 11 1 }) returnDutyBranch = true ∧
    (returnAgainstSatisfactionRule position activation mayPay).supported = true ∧
    (returnAgainstSatisfactionRule position activation { mayPay with mayPerformThisClaimAtThatTime := .no }).guard.established false = true ∧
    supported (satisfactionRules position activation mayPay fullSatisfaction) qualifiesFulfilmentBranch = true ∧
    rejected (satisfactionRules position activation mayPay partialSatisfaction) qualifiesFulfilmentBranch = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem actualDepositAndSetOffRequireEffectAndProperClaimBoundaries :
    supported (satisfactionRules position activation mayPay byDeposit) depositBranch = true ∧
    rejected (satisfactionRules position activation mayPay depositWithdrawable) depositBranch = true ∧
    supported (satisfactionRules position activation mayPay byPledgedSetOff) setOffBranch = true ∧
    rejected (satisfactionRules position activation mayPay unassertedSetOff) setOffBranch = true ∧
    effect (satisfactionRules position activation mayPay byPledgedSetOff) setOffBackdateBranch = tick (occurredOn 4 3) ∧
    effect (satisfactionRules position activation mayPay byPledgedSetOff) setOffBranch = tick actOfSatisfaction ∧
    supported (satisfactionRules personalPosition (activationFor personalPosition.security) personalMayPay personalSatisfaction) setOffBranch = true ∧
    rejected (satisfactionRules personalPosition (activationFor personalPosition.security) personalMayPay
      { personalSatisfaction with credited := ⟨3300, "Cent"⟩ }) setOffBranch = true := by decide

set_option maxRecDepth 8192 in
theorem thirdPledgorReceivesTheSatisfiedPartAndPersonalDebtorDoesNot :
    supported (subrogationRules position activation partialSatisfaction) transferBranch = true ∧
    supported (subrogationRules position activation partialSatisfaction) residualBranch = true ∧
    supported (subrogationRules position activation partialSatisfaction (some shareReview)) contributionBranch = true ∧
    rejected (subrogationRules personalPosition (activationFor personalPosition.security) personalSatisfaction) transferBranch = true ∧
    rejected (subrogationRules position activation fullSatisfaction) residualBranch = true ∧
    rejected (subrogationRules position activation { partialSatisfaction with credited := ⟨12000, "Cent"⟩ }) transferBranch = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem specialLimitationKeepsBothStartsAndTheIndependentReturnClaimLimit :
    effect (limitationRules position damage clocks) startsBranch = tick (occurredOn 4 16) ∧
    effect (limitationRules position expense clocks) startsBranch = tick (occurredOn 2 12) ∧
    effect (limitationRules position fixtureRight clocks) startsBranch = tick (occurredOn 2 12) ∧
    effect (limitationRules position expense clocks) elapsedBranch = tick (occurredOn 8 13) ∧
    rejected (limitationRules (activeAsOf (date 10 16)) damage clocks) elapsedBranch = true ∧
    supported (limitationRules (activeAsOf (date 10 17)) damage clocks) elapsedBranch = true ∧
    supported (limitationRules position damage oldDamage) parallelBranch = true ∧
    unresolved (limitationRules position damage oldDamage) elapsedBranch = true ∧
    rejected (limitationRules position expense oldDamage) parallelBranch = true ∧
    rejected (limitationRules position damage suspended) elapsedBranch = true ∧
    unresolved (limitationRules position expense { clocks with calendar := .unknown }) elapsedBranch = true := by decide

set_option maxRecDepth 8192 in
theorem ownershipAnalogyDistinguishesDeliveryRemovalAndInjunction :
    supported (protectionRules position withholding) handOverBranch = true ∧
    rejected (protectionRules position { withholding with mode := .deprivedOrWithheld .yes .yes }) handOverBranch = true ∧
    rejected (protectionRules position withholding) removeBranch = true ∧
    supported (protectionRules position disturbance) removeBranch = true ∧
    supported (protectionRules position disturbance) preventBranch = true ∧
    rejected (protectionRules position { disturbance with mode := .other .yes .yes .yes .yes .no }) removeBranch = true ∧
    supported (protectionRules position { disturbance with mode := .other .yes .yes .yes .yes .no }) preventBranch = true ∧
    (followUpRule position withholding damagedAfterSuit).supported = true ∧
    (followUpRule position withholding { damagedAfterSuit with pledge := otherKey }).guard.established false = true := by decide

private def scenario (id description : String) (findings : List (Branch String)) (asOf : Moment := standardAsOf)
    (issues : List String := []) : PackageCase := ⟨"PR-" ++ id, description, findings, asOf.tick?, [], issues⟩

private def settlementCases : List PackageCase := [
  scenario "1222-TWO-OBJECTS-WHOLE-LIABILITY" "Zwei bezeichnete, verschiedene bewegliche Sachen haften aufgrund des festgestellten gemeinsamen Pfandzusammenhangs für dieselbe Forderung."
    (multiplePledgeRules joint [firstMember, secondMember]),
  scenario "1222-DUPLICATE-NOT-ANOTHER-OBJECT" "Zwei Datensätze bezeichnen dieselbe einzige Pfandsache. Der Gegenstandsbestand ist abschließend geprüft."
    (multiplePledgeRules joint [firstMember, firstMember]),
  scenario "1222-ADDITIONAL-THING-OPEN" "Eine Pfandsache ist belegt. Weitere gemeinsam haftende Sachen sind offen."
    (multiplePledgeRules { joint with completeMemberReview := .unknown } [firstMember]),
  scenario "1222-DIFFERENT-PLEDGE-RELATIONSHIP" "Zwei verschiedene Sachen sind verpfändet. Die zweite gehört ausdrücklich nicht zu demselben Pfandzusammenhang."
    (multiplePledgeRules joint [firstMember, { secondMember with commonPledge := "Anderer Zusammenhang" }]),
  scenario "1222-CONFLICTING-SECOND-PLEDGE-DOES-NOT-ESTABLISH-MULTIPLE-THINGS" "Nur für die erste Sache ist die Zugehörigkeit klar. Zur einzigen anderen Sache liegen bei identischem Pfand, Anspruch und Zeitpunkt entgegengesetzte Belege vor."
    (multiplePledgeRules joint contradictorySecond),
  scenario "1222-INDEPENDENT-THIRD-PLEDGE-SUFFICIENT" "Trotz der streitigen Zugehörigkeit der zweiten Sache sind die erste und die zusätzlich belegte dritte Sache demselben Pfandzusammenhang eindeutig zugeordnet."
    (multiplePledgeRules joint (contradictorySecond ++ [independentMember])),
  scenario "1223-AFTER-EXTINCTION-RETURN-DUTY" "Die konkret festgestellte Pfandposition ist seit dem bezeichneten Rechtsereignis erloschen. Die Rückgabe der Sache bleibt in der Akte offen."
    (returnAfterExtinctionRules position ended),
  scenario "1223-ACTUAL-RETURN-THE-NEXT-DAY" "Nach dem Erlöschen hat der Verpfänder die einzelne Pfandsache rechtlich ordnungsgemäß zurückerhalten."
    (returnAfterExtinctionRules position ended (some performedReturn)),
  scenario "1223-OTHER-THING-RETURNED" "Das Rückgabeprotokoll betrifft eine andere Pfandsache."
    (returnAfterExtinctionRules position ended (some { performedReturn with pledge := otherKey })),
  scenario "1223-ENDING-LIES-AFTER-THE-EVALUATION" "Das Erlöschensereignis liegt nach der gewählten Auswertung."
    (returnAfterExtinctionRules position { ended with occurrence := occurredOn 11 1 }),
  scenario "1223-RETURN-AGAINST-PAYMENT-BEFORE-MATURITY" "Der persönliche Schuldner ist zur Leistung bereits berechtigt, obwohl Fälligkeit noch aussteht. Die Pfandbeziehung und der genaue Leistungszeitpunkt sind festgestellt."
    [returnAgainstSatisfactionRule position activation mayPay],
  scenario "1223-DEBTOR-MAY-NOT-YET-PERFORM" "Für den konkret geprüften Zeitpunkt darf der persönliche Schuldner ausdrücklich noch nicht leisten."
    [returnAgainstSatisfactionRule position activation { mayPay with mayPerformThisClaimAtThatTime := .no }],
  scenario "1223-FULL-PAYMENT-FOR-RETURN" "Der Verpfänder hat die genau bezeichnete Forderung bei bestehender Leistungsberechtigung des Schuldners vollständig befriedigt."
    (satisfactionRules position activation mayPay fullSatisfaction),
  scenario "1223-ONLY-PARTIAL-SATISFACTION" "Der Verpfänder befriedigt nur einen Teil der gesamten gesicherten Forderung."
    (satisfactionRules position activation mayPay partialSatisfaction),
  scenario "1224-DEPOSIT-ACTUALLY-LIBERATES" "Die für diese Forderung geeignete Hinterlegung des Verpfänders ist vollzogen und ihr konkret befriedigender Umfang belegt."
    (satisfactionRules position activation mayPay byDeposit),
  scenario "1224-WITHDRAWABLE-DEPOSIT-INSUFFICIENT" "Die Hinterlegung kann weiterhin zurückgenommen werden. Eine sonstige befriedigende Wirkung ist ausdrücklich ausgeschlossen."
    (satisfactionRules position activation mayPay depositWithdrawable),
  scenario "1224-EFFECTIVE-SPECIAL-PLEDGOR-SETOFF" "Für diesen Verpfänder ist das konkrete Forderungspaar im Rahmen des Pfandes rechtlich zur Aufrechnung geeignet. Wirkung und Erklärung haben verschiedene Zeitmarken."
    (satisfactionRules position activation mayPay byPledgedSetOff),
  scenario "1224-ORDINARY-SETOFF-CHECKED-WITH-387-390" "Der Verpfänder ist hier zugleich persönlicher Schuldner. Die gegenseitige Aufrechnung wird aus den vorhandenen Regeln mit Betrag und Rechtshandlung geprüft."
    (satisfactionRules personalPosition (activationFor personalPosition.security) personalMayPay personalSatisfaction),
  scenario "1224-NO-SET-OFF-DECLARATION" "Die an sich rechtlich mögliche Aufrechnung ist für diese Forderung ausdrücklich nicht erklärt."
    (satisfactionRules position activation mayPay unassertedSetOff),
  scenario "1225-PARTIAL-SUBROGATION-AND-PROTECTED-REMAINDER" "Der Verpfänder ist vom persönlichen Schuldner verschieden und hat nur einen konkret bezifferten Teil des Gläubigers befriedigt."
    (subrogationRules position activation partialSatisfaction),
  scenario "1225-PERSONAL-DEBTOR-DOES-NOT-ACQUIRE-THE-CLAIM" "Der leistende Verpfänder ist selbst persönlich haftender Schuldner."
    (subrogationRules personalPosition (activationFor personalPosition.security) personalSatisfaction),
  scenario "1225-QUALIFIED-INTERNAL-CONTRIBUTION" "Ein konkret begründeter Innenausgleich zwischen den Mitverpfändern ist nach den entsprechend anzuwendenden Vorschriften belegt."
    (subrogationRules position activation partialSatisfaction (some shareReview)),
  scenario "1225-NO-REMAINDER-AFTER-FULL-SATISFACTION" "Die dritte Verpfänderin befriedigt die persönliche Forderung vollständig. Ein offener Restbetrag des bisherigen Gläubigers besteht in dieser Akte nicht."
    (subrogationRules position activation fullSatisfaction)]

private def limitationAndProtectionCases : List PackageCase := [
  scenario "1226-DAMAGE-STARTS-ON-ACTUAL-RECOVERY" "Der Verpfänder hat die Pfandsache am 16. April tatsächlich zurückerhalten. Am 16. Oktober läuft die kurze Frist noch."
    (limitationRules (activeAsOf (date 10 16)) damage clocks) (date 10 16),
  scenario "1226-DAMAGE-AFTER-SIX-CALENDAR-MONTHS" "Der 17. Oktober ist nach der rechtlich geprüften unbereinigten Sechsmonatsfrist der erste Tag nach ihrem Ablauf."
    (limitationRules (activeAsOf (date 10 17)) damage clocks) (date 10 17),
  scenario "1226-EXPENSE-STARTS-AT-END-OF-PLEDGE-RELATION" "Das Ende der konkreten Pfandbeziehung liegt am 12. Februar. Tatsächlicher Rückerhalt durch den Verpfänder folgt erst im April."
    (limitationRules position expense clocks),
  scenario "1226-PERMISSION-TO-REMOVE-ALSO-FOLLOWS-RELATION-END" "Die rechtlich bezeichnete Gestattung der Wegnahme einer Einrichtung verjährt nach der bestätigten Endzeit der Pfandbeziehung."
    (limitationRules position fixtureRight clocks),
  scenario "1226-INDEPENDENT-RETURN-CLAIM-LIMIT" "Tatsächlicher Rückerhalt bleibt offen. Die Verjährung des zugeordneten Rückgabeanspruchs ist eigenständig festgestellt."
    (limitationRules position damage oldDamage),
  scenario "1226-DIFFERENT-RETURN-CLAIM-KEEPS-CAP-OPEN" "Die einzige bekannte Verjährung eines Rückgabeanspruchs betrifft eine andere Pfandsache."
    (limitationRules position damage { oldDamage with returnClaimBar := some { barWithReturn with pledge := otherKey } }),
  scenario "1226-SEPARATE-SUSPENSION-FACTS" "Ein rechtlich bestätigter Hemmungsbefund verschiebt den maßgeblichen Fristablauf über die Auswertung hinaus."
    (limitationRules position damage suspended),
  scenario "1226-CALENDAR-MODIFICATION-OPEN" "Das Anfangsereignis ist belegt. Ob Frist- und Verjährungsregeln die konkrete Dauer verändern, ist ungeklärt."
    (limitationRules position expense { clocks with calendar := .unknown }),
  scenario "1227-WITHHELD-PLEDGE-RECOVERY" "Die genau bezeichnete Pfandsache wird der Pfandgläubigerin von einem konkret bestimmten Besitzer ohne Recht zum Besitz vorenthalten."
    (protectionRules position withholding),
  scenario "1227-OPPONENT-PROTECTED-POSSESSION" "Der Besitzer hat nach den ausdrücklich festgestellten Belegen gegenüber der Pfandgläubigerin ein wirksames Recht zum Besitz."
    (protectionRules position { withholding with mode := .deprivedOrWithheld .yes .yes }),
  scenario "1227-DISTURBANCE-REMEDIES" "Die gegenwärtige Störung des konkret geprüften Pfandrechts sowie die Wiederholungsgefahr sind festgestellt. Duldungspflichten sind ausgeschlossen."
    (protectionRules position disturbance),
  scenario "1227-TOLERANCE-FOR-ONE-REMEDY" "Allein gegenüber der Beseitigung der gegenwärtigen Störung ist eine Duldungspflicht belegt."
    (protectionRules position { disturbance with mode := .other .yes .yes .yes .yes .no }),
  scenario "1227-SEPARATE-FOLLOWUP-AFTER-LITIGATION" "Für genau dieselbe Pfandsache und denselben Anspruchsgegner ist ein zusätzlicher konkreter Schaden nach Rechtshängigkeit rechtlich geprüft."
    [followUpRule position withholding damagedAfterSuit],
  scenario "1227-FOLLOWUP-REQUIREMENTS-OPEN" "Die konkrete Pfandbeeinträchtigung ist belegt. Die rechtlich maßgebliche Rechtshängigkeit und der Umfang eines Schadensersatzanspruchs bleiben offen."
    [followUpRule position withholding { damagedAfterSuit with otherSpecificRequirementsUnderCorrespondingOwnershipProvision := .unknown }]]

def package : Package :=
  ⟨"pledge-return-and-claims", "Mehrere Pfandsachen, Rückgabe, Forderungsübergang und Pfandrechtsschutz nach §§ 1222–1227 BGB",
    settlementCases ++ limitationAndProtectionCases⟩

end GermanLegalLean.BGB.PledgeReturnAndClaims
