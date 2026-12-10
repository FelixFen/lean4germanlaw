import GermanLegalLean.Statutes.BGB.PartnershipInternalEnding
import GermanLegalLean.Statutes.BGB.PartnershipExitAccounting

namespace GermanLegalLean.BGB.PartnershipInternalMemberExit

open PartnershipFormationAndSeat (Company distinctPeople followsOrSameEvent)
open PartnershipInternalScope (InternalContext)
open PartnershipInternalEnding (EndingCase)
open PartnershipLiquidationBasis (MemberAt)
open PartnershipMemberExit (ExpulsionKey ExpulsionResolution)
open PartnershipPartnerLiability (Matter)
open PartnershipExitAccounting (AccountKey Amount ExitBalance LossAllocation Remedy Terms Valuation)
open PaidBusinessManagement (chronology fact gap ordered)
open PerformanceBreach (Occurrence)
open Std.Internal (Rat)

abbrev expulsionSource := "bgb.740c.2.1.section-727-applies-to-internal-exit"
abbrev exitCompensationSource := "bgb.740c.2.1.section-728-applies-to-internal-exit"
abbrev exitDeficitSource := "bgb.740c.2.1.section-728a-applies-to-internal-exit"

structure InternalExpulsion where
  context : InternalContext
  vote : ExpulsionResolution
  deriving Repr

def InternalExpulsion.validOtherVote (r : InternalExpulsion) (c : Company) : Guard :=
  let voted := r.vote
  let s := expulsionSource
  .all [
    r.context.applies c voted.vote.atTime s,
    voted.key.membership.inSociety ({company := c} : Matter),
    voted.roster.matches c.formation voted.vote.atTime s,
    .check "Beschluss, ausgelöste Mitgliedschaft und die davon betroffene Person sind genau bezeichnet"
      (!voted.key.resolution.isEmpty && !voted.vote.name.isEmpty && voted.roster.people.contains voted.key.membership.member),
    voted.vote.observed c.formation.asOf "Die übrigen Mitglieder haben über genau diesen Ausschluss tatsächlich abgestimmt" [s],
    chronology s [c.formation.founded,voted.vote],
    fact s "Die konkret abgegebenen Stimmen und ihr rechtlicher Status sind vollständig erfasst" voted.votesCompletelyRecorded,
    .check "Mindestens eine zustimmende Stimme ist belegt und alle zustimmenden Stimmen stammen eindeutig von anderen Gesellschaftern"
      (!voted.votedInFavour.isEmpty && distinctPeople voted.votedInFavour && voted.votedInFavour.all voted.electorate.contains),
    match voted.basis with
    | .defaultUnanimity fallback => .all [
      fact s "Der Gesellschaftsvertrag verdrängt für genau diese Ausschließung die gesetzliche Einstimmigkeit nicht" fallback,
      .check "Alle anderen Gesellschafter stimmten für genau diesen Ausschluss"
        (voted.electorate.all voted.votedInFavour.contains)]
    | .agreedThreshold clause met => .all [
      .check "Wirksame und maßgebliche gesellschaftsvertragliche Stimmregel ist bezeichnet" !clause.isEmpty,
      fact s "Die für genau diese Ausschließung geltende abweichende Beschlussanforderung ist erfüllt" met]
    | .unknown => gap s "Gesetzliche Einstimmigkeit oder rechtlich geltende abweichende Stimmrechtsklausel für diesen Ausschluss"
    | .disputed => fact s "Die Stimmregel für diesen Ausschluss ist streitig" .disputed,
    fact s "Die übrigen rechtlichen Voraussetzungen für genau diesen Ausschlussbeschluss sind geprüft"
      voted.allRelevantOtherRequirementsOfThisVote]

def InternalExpulsion.importantGround (r : InternalExpulsion) (c : Company) : Guard := .all [
  chronology expulsionSource (c.formation.founded :: r.vote.vote :: r.vote.cause.events),
  r.vote.cause.established r.vote.key.membership ({company := c} : Matter) r.vote.vote.atTime true expulsionSource]

def InternalExpulsion.qualified (r : InternalExpulsion) (c : Company) : Guard :=
  .all [r.validOtherVote c,r.importantGround c]

def InternalExpulsion.allowedWithOneOther (r : InternalExpulsion) (c : Company) : Guard := .all [
  r.qualified c,
  .check "Von den erwiesenen Gesellschaftern würde nur ein anderer nach diesem Ausschluss übrig bleiben"
    (r.vote.electorate.length == 1)]

inductive ExpulsionEffectRoute where
  | communicated (recipient : String) (receipt : Occurrence) (legallyAppliesToThisExclusion : Evidence)
      (receivedAfterVoteAtSharedMarker : Evidence) (operativeAfterReceiptAtSharedMarker : Evidence)
  | anotherLegallyEstablishedWay (reason : String) (confirmedForThisDecisionAndEffectiveTime : Evidence)
  | unknown | disputed
  deriving Repr

structure EffectiveExpulsion where
  decision : InternalExpulsion
  key : ExpulsionKey
  affected : String
  effective : Occurrence
  thisDecisionActuallyEndsThisMembership : Evidence := .unknown
  afterVoteAtSharedMarker : Evidence := .unknown
  route : ExpulsionEffectRoute := .unknown
  deriving Repr

def EffectiveExpulsion.ended (r : EffectiveExpulsion) (c : Company) (asOf : Tick) : Guard := .all [
  r.decision.qualified c,
  .check "Der als wirksam geprüfte Ausschluss betrifft den Beschluss und genau den bezeichneten ausgeschlossenen Gesellschafter"
    (r.key == r.decision.vote.key && r.affected == r.key.membership.member && !r.effective.name.isEmpty),
  r.effective.observed asOf "Der konkret zugeordnete rechtliche Wirkungszeitpunkt des Ausschlusses ist eingetreten" [expulsionSource],
  chronology expulsionSource (c.formation.founded :: r.decision.vote.vote :: r.effective :: r.decision.vote.cause.events),
  ordered expulsionSource "Rechtliche Wirksamkeit des Ausschlusses folgt der tatsächlichen Beschlussfassung"
    r.decision.vote.vote r.effective r.afterVoteAtSharedMarker,
  (match r.route with
  | .communicated recipient receipt attached afterVote afterReceipt => .all [
    .check "Tatsächliche Mitteilung hat das konkret betroffene Mitglied als genau bestimmten Empfänger"
      (recipient == r.affected && !receipt.name.isEmpty),
    receipt.observed asOf "Die konkret geprüfte Mitteilung des Ausschlusses ist dem betroffenen Mitglied tatsächlich zugegangen" [expulsionSource],
    chronology expulsionSource (c.formation.founded :: r.decision.vote.vote :: receipt :: r.effective :: r.decision.vote.cause.events),
    ordered expulsionSource "Die Mitteilung dieses Beschlusses folgt auf die konkret zugehörige Beschlussfassung"
      r.decision.vote.vote receipt afterVote,
    followsOrSameEvent expulsionSource "Die rechtlich zugeordnete Beendigung tritt spätestens im geprüften Wirkungszeitpunkt nach der Mitteilung ein"
      receipt r.effective afterReceipt,
    fact expulsionSource "Mitteilung und Zugang genügen den im konkreten Innenverhältnis geltenden Anforderungen für genau diesen Ausschluss" attached]
  | .anotherLegallyEstablishedWay reason confirmed => .all [
    .check "Abweichender fallbezogener rechtlicher Wirksamkeitsweg ist bestimmt" !reason.isEmpty,
    fact expulsionSource "Der konkret benannte abweichende Weg bestimmt die rechtliche Wirksamkeit dieses Ausschlusses zum festgestellten Zeitpunkt" confirmed]
  | .unknown => gap expulsionSource "Maßgebliche Bekanntgabe oder ein gesondert rechtlich geprüfter Wirksamkeitsweg für diesen konkreten Ausschluss"
  | .disputed => fact expulsionSource "Besondere Wirkungsvoraussetzung für diesen konkreten Ausschluss ist streitig" .disputed),
  fact expulsionSource "Genau dieser Beschluss beendet die konkret bezeichnete Mitgliedschaft zu diesem Zeitpunkt rechtlich"
    r.thisDecisionActuallyEndsThisMembership]

inductive ExitCause where
  | underContinuance (ending : EndingCase)
  | exclusion (r : EffectiveExpulsion)
  deriving Repr

def ExitCause.occurrence : ExitCause → Occurrence
  | .underContinuance e => e.ground.event
  | .exclusion r => r.effective

structure InternalExit where
  account : AccountKey
  cause : ExitCause
  preciseMembershipPeriodAssigned : Evidence := .unknown
  deriving Repr

def InternalExit.confirmed (r : InternalExit) (c : Company) (asOf : Tick) : Guard :=
  let s := exitCompensationSource
  .all [
    r.account.membership.inSociety ({company := c} : Matter),
    .check "Ausscheidensabgleich betrifft genau den belegten Auslöser und das tatsächliche Ausscheidensdatum"
      (r.cause.occurrence.name == r.account.departed && r.cause.occurrence.atTime == r.account.departureTime),
    fact s "Diese konkret identifizierte Mitgliedschaft der Person ist die vom Ausscheiden tatsächlich betroffene"
      r.preciseMembershipPeriodAssigned,
    match r.cause with
    | .underContinuance e => e.memberLeavesInstead c asOf r.account.membership.member
    | .exclusion x => .all [
      .check "Ausschlussakte betrifft dieselbe konkrete Mitgliedschaft" (x.key.membership == r.account.membership),
      x.ended c asOf]]

structure PrivateExitParty where
  account : AccountKey
  counterparty : MemberAt
  remedy : Remedy
  exactPosition : String
  personallyEntitledOrObligedForThisPosition : Evidence := .unknown
  deriving Repr

def PrivateExitParty.assigned (p : PrivateExitParty) (r : InternalExit) (c : Company)
    (remedy : Remedy) (position source : String) : Guard :=
  if p.account != r.account || p.remedy != remedy || p.exactPosition != position then
    gap source "Persönlicher Gegenpart ist für diese Mitgliedschaft und gerade den geprüften Anspruch oder die geprüfte Pflicht bestimmt"
  else .all [
    .check "Benannter privater Gegenpart ist eine andere Person als das ausgeschiedene Mitglied"
      (!position.isEmpty && p.counterparty.person != r.account.membership.member && p.counterparty.person != c.formation.ref.company),
    p.counterparty.atMarker c r.account.departureTime source,
    fact source "In der konkreten Innenbeziehung ist dieser andere Gesellschafter persönlich Berechtigter oder Verpflichteter dieser Position"
      p.personallyEntitledOrObligedForThisPosition]

structure PersonalExitDebt where
  account : AccountKey
  id : String
  personalCreditor : String
  liableFormerMember : String
  incurred : Occurrence
  existingBeforeExitIfSameMarker : Evidence := .unknown
  specificallyAssignedToThisInternalRelationship : Evidence := .unknown
  formerMemberStillPersonallyLiable : Evidence := .unknown
  deriving Repr

def PersonalExitDebt.bound (d : PersonalExitDebt) (r : InternalExit) (c : Company) : Guard :=
  let s := exitCompensationSource
  .all [
    .check "Tatsächliche private Schuld gehört genau zum bezeichneten Ausscheiden und benennt Gläubiger und persönlich haftendes ehemaliges Mitglied"
      (d.account == r.account && !d.id.isEmpty && !d.incurred.name.isEmpty && !d.personalCreditor.isEmpty &&
        d.personalCreditor != d.liableFormerMember && d.liableFormerMember == r.account.membership.member),
    d.incurred.observed r.account.departureTime "Diese persönliche Verbindlichkeit wurde bis zum Ausscheiden tatsächlich begründet" [s],
    chronology s [c.formation.founded,d.incurred,r.cause.occurrence],
    (if d.incurred.atTime == r.account.departureTime then
      fact s "Die persönlich entstandene konkrete Schuld lag bei derselben Marke bereits unmittelbar vor dem Ausscheiden vor"
        d.existingBeforeExitIfSameMarker
    else .top),
    fact s "Die Schuld des ausgeschiedenen Gesellschafters ist gerade dem geprüften Innenverhältnis rechtlich zugeordnet"
      d.specificallyAssignedToThisInternalRelationship,
    fact s "Der konkret Ausgeschiedene haftet weiterhin persönlich für diese Verbindlichkeit"
      d.formerMemberStillPersonallyLiable]

structure InteriorRelease where
  exit : InternalExit
  terms : Terms
  debt : PersonalExitDebt
  party : PrivateExitParty
  deriving Repr

def InteriorRelease.owed (r : InteriorRelease) (c : Company) (asOf : Tick) : Guard := .all [
  r.exit.confirmed c asOf,r.terms.usesStatute r.exit.account .release exitCompensationSource,
  r.debt.bound r.exit c,r.party.assigned r.exit c .release r.debt.id exitCompensationSource]

structure DebtMaturity where
  account : AccountKey
  debt : String
  assessedAt : Tick
  notYetDue : Evidence := .unknown
  deriving Repr

def InteriorRelease.mayGiveSecurity (r : InteriorRelease) (c : Company) (asOf : Tick) (maturity : DebtMaturity) : Guard :=
  .all [r.owed c asOf,
    if maturity.account != r.exit.account || maturity.debt != r.debt.id || maturity.assessedAt != asOf then
      gap exitCompensationSource "Fälligkeitsbeurteilung betrifft genau diese persönliche Verbindlichkeit und ihren maßgeblichen Zeitpunkt"
    else fact exitCompensationSource "Diese konkrete persönliche Schuld ist im Prüfzeitpunkt noch nicht fällig" maturity.notYetDue]

structure InteriorCompensation where
  exit : InternalExit
  terms : Terms
  valuation : Valuation
  party : PrivateExitParty
  adequateForThisParticularInterest : Evidence := .unknown
  deriving Repr

def InteriorCompensation.basis (r : InteriorCompensation) (c : Company) (asOf : Tick) : Guard := .all [
  r.exit.confirmed c asOf,
  r.terms.usesStatute r.exit.account .compensation exitCompensationSource,
  r.party.assigned r.exit c .compensation r.valuation.key.interest exitCompensationSource]

def InteriorCompensation.estimateUsed (r : InteriorCompensation) (c : Company) (asOf : Tick) : Guard :=
  .all [r.basis c asOf,r.valuation.bound r.exit.account,r.valuation.estimateUsed]

def InteriorCompensation.withAmount (r : InteriorCompensation) (c : Company) (asOf : Tick) (next : Amount → Guard) : Guard :=
  .all [r.basis c asOf,
    r.valuation.withValue r.exit.account fun a => .all [
      .check "Die angemessene Abfindung für diese Beteiligung ergibt einen positiven Zahlungsbetrag" (a.units > 0),
      fact exitCompensationSource "Gerade dieser Wert entspricht der für den konkret geprüften Anteil angemessenen Abfindung"
        r.adequateForThisParticularInterest,
      next a]]

structure InteriorExitDeficit where
  exit : InternalExit
  terms : Terms
  balance : ExitBalance
  position : String
  party : PrivateExitParty
  privatePositionsComparedAsOneLegallyRelevantAccount : Evidence := .unknown
  lossAllocation : LossAllocation
  deriving Repr

private def InteriorExitDeficit.withLossShare (r : InteriorExitDeficit) (c : Company) (next : Rat → Guard) : Guard :=
  let s := exitDeficitSource
  let k := r.exit.account
  let apply := fun q => Guard.all [.check "Der konkret zugeordnete Gewinn- und Verlustanteil liegt zwischen null und eins" (q ≥ 0 && q ≤ 1),next q]
  match r.lossAllocation with
  | .calculatedUnder709 account review => .all [
    .check "Berechnete §709-Verlustquote betrifft die ausgeschiedene Mitgliedschaft zum konkret maßgeblichen Zeitpunkt"
      (account == k && review.issue == .loss && review.atTime == k.departureTime),
    review.withStatutoryQuota c k.membership.member apply]
  | .otherwiseLegallyEstablished account clause share e => .all [
    .check "Vorgegebene Quote gehört zur konkret geprüften privaten Ausscheidensrechnung und ihre rechtliche Grundlage ist bezeichnet"
      (account == k && !clause.isEmpty),
    fact s "Die vorgegebene Quote ist der konkret maßgebliche Gewinn- und Verlustanteil im geprüften Innenverhältnis" e,
    apply share]
  | .unknown => gap s "Maßgeblicher konkreter Anteil am Gewinn und Verlust"
  | .disputed => fact s "Die konkrete Gewinn- und Verlustquote ist streitig" .disputed

def InteriorExitDeficit.withDebt (r : InteriorExitDeficit) (c : Company) (asOf : Tick) (next : Amount → Guard) : Guard :=
  let eligible := Guard.all [
    r.exit.confirmed c asOf,
    r.terms.usesStatute r.exit.account .deficit exitDeficitSource,
    r.party.assigned r.exit c .deficit r.position exitDeficitSource,
    fact exitDeficitSource "Privat zugeordnete Vermögens- und Schuldpositionen bilden rechtlich die einschlägige Ausscheidensrechnung"
      r.privatePositionsComparedAsOneLegallyRelevantAccount,
    r.balance.qualified r.exit.account]
  if !eligible.established then eligible
  else .all [eligible,
    .check "Die nachgewiesenen Verbindlichkeiten übersteigen den Wert der maßgeblichen Vermögenspositionen"
      (r.balance.deficit > 0),
    r.withLossShare c fun share => .all [
      .check "Die konkrete Verlustbeteiligung des ausgeschiedenen Mitglieds führt zu einer positiven Schuld" (share > 0),
      next ⟨r.balance.deficit * share,r.balance.currency⟩]]

end GermanLegalLean.BGB.PartnershipInternalMemberExit
