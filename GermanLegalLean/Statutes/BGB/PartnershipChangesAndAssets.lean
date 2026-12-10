import GermanLegalLean.Statutes.BGB.PartnershipMemberContributions

namespace GermanLegalLean.BGB.PartnershipChangesAndAssets

open PartnershipFormationAndSeat PartnershipMemberContributions
open PaidBusinessManagement (fact gap chronology ordered)
open PerformanceBreach (Occurrence)
open Obligations (Datum)
open Std.Internal (Rat)

abbrev accretionSource := "bgb.712.1.1.departing-share-accrues-proportionally-to-other-partners-in-doubt"
abbrev dilutionSource := "bgb.712.2.1.incoming-share-reduces-old-shares-proportionally-in-doubt"
abbrev endsSource := "bgb.712a.1.1.sole-remaining-member-ends-society-without-liquidation"
abbrev successionSource := "bgb.712a.1.2.all-assets-and-debts-pass-at-departure-to-remaining-member"
abbrev exitRulesSource := "bgb.712a.2.1.sections-728-through-728b-apply-to-penultimate-member"
abbrev contributionsSource := "bgb.713.0.1.contributions-belong-to-partnership-estate"
abbrev acquiredForSource := "bgb.713.0.1.rights-acquired-for-partnership-belong-to-its-estate"
abbrev acquiredBySource := "bgb.713.0.1.rights-acquired-by-partnership-belong-to-its-estate"
abbrev obligationsSource := "bgb.713.0.1.obligations-against-partnership-belong-to-its-estate"

structure ShareRow where
  member : String
  share : String
  quota : Datum Rat
  legallyHeldImmediatelyBeforeChange : Evidence := .unknown
  deriving Repr

structure ShareFile where
  current : Members
  rows : List ShareRow
  immediatelyBeforeSpecificChange : Evidence := .unknown
  deriving Repr

def ShareFile.bound (f : ShareFile) (c : Company) (change : Occurrence) (source : String) : Guard := .all [
  f.current.matches c.formation change.atTime source,
  .check "Rechtlich vor der Änderung beteiligte Personen sind genau den bezeichneten Anteilen zugeordnet"
    (distinctPeople (f.rows.map (·.member)) && distinctPeople (f.rows.map (·.share)) &&
      f.rows.length == f.current.people.length && f.current.people.all (fun who => f.rows.any (·.member == who))),
  fact source "Anteile und Mitglieder sind der geprüften Rechtslage unmittelbar vor der konkreten Änderung zugeordnet"
    f.immediatelyBeforeSpecificChange]

def ShareFile.withQuotas (f : ShareFile) (c : Company) (change : Occurrence) (source : String)
    (next : List (String × Rat) → Guard) : Guard :=
  let proof := Guard.all [f.bound c change source,
    .all (f.rows.map fun row => .all [
      fact source "Der bezeichnete Anteil stand diesem Gesellschafter unmittelbar vor der Änderung tatsächlich zu" row.legallyHeldImmediatelyBeforeChange,
      row.quota.checked "Rechtlich bestehende Quote des Gesellschafters vor dieser Änderung" [source] fun value =>
        .check "Quote dieses Anteils liegt zwischen null und eins" (0 ≤ value && value ≤ 1)])]
  if !proof.established then proof
  else
    let quotas := f.rows.filterMap (fun row => match row.quota with | .found q => some (row.member,q) | _ => none)
    .all [proof,.check "Festgestellte ursprüngliche Quoten ergeben zusammen den vollständigen Gesellschaftsanteil"
      (quotas.foldl (fun sum row => sum + row.2) (0 : Rat) == 1),next quotas]

structure Departure where
  ref : Ref
  departed : String
  interest : String
  left : Occurrence
  previous : ShareFile
  sharesAreGovernedByRuleForActualExit : Evidence := .unknown
  noOtherSimultaneousChangeInMembers : Evidence := .unknown
  deriving Repr

def Departure.remaining (d : Departure) : List String := d.previous.current.people.filter (· != d.departed)

def Departure.bound (d : Departure) (c : Company) (source : String) : Guard := .all [
  d.previous.bound c d.left source,
  .check "Ausscheiden betrifft genau den bezeichneten Gesellschafter und seinen konkreten bisherigen Anteil"
    (d.ref == c.formation.ref && !d.left.name.isEmpty && d.previous.current.people.contains d.departed &&
      d.previous.rows.any (fun row => row.member == d.departed && row.share == d.interest)),
  d.left.observed c.formation.asOf "Ausscheiden dieses konkreten Gesellschafters ist rechtlich wirksam eingetreten" [source],
  .any (d.previous.rows.filter (fun row => row.member == d.departed && row.share == d.interest) |>.map (fun row =>
    fact source "Genau dieser Anteil stand dem ausgeschiedenen Gesellschafter unmittelbar zuvor zu" row.legallyHeldImmediatelyBeforeChange)),
  chronology source [c.formation.founded,d.left],
  fact source "Die Anteilsfolge richtet sich hier nach dem tatsächlichen Ausscheiden und nicht nach einer abweichend wirksamen besonderen Nachfolge"
    d.sharesAreGovernedByRuleForActualExit,
  fact source "Der tatsächlich verbleibende Mitgliederkreis steht fest, weitere Änderungen zum gleichen Zeitpunkt sind ausgeschlossen"
    d.noOtherSimultaneousChangeInMembers]

def Departure.withAccretion (d : Departure) (c : Company) (rule : DefaultReview) (recipient : String) (next : Rat → Guard) : Guard :=
  let scope := Guard.all [d.bound c accretionSource,
    rule.statutory c (.chapter .section712) d.left.atTime,
    .check "Anwachsung in der weiterbestehenden Gesellschaft betrifft einen von wenigstens zwei verbleibenden Gesellschaftern"
      (2 ≤ d.remaining.length && d.remaining.contains recipient)]
  if !scope.established then scope
  else .all [scope,d.previous.withQuotas c d.left accretionSource fun positions =>
    match positions.find? (fun row => row.1 == d.departed),positions.find? (fun row => row.1 == recipient) with
    | some (_,departed),some (_,previous) =>
      let remainder := (1 : Rat) - departed
      if remainder ≤ 0 then gap accretionSource "Das gesetzliche Verhältnis lässt sich mit einer verbliebenen Ausgangssumme null nicht bestimmen"
      else next (previous + departed * previous / remainder)
    | _,_ => .bottom]

structure Admission where
  ref : Ref
  incoming : String
  joined : Occurrence
  assignedQuota : Datum Rat
  previous : ShareFile
  actualAdmissionAndAssignedNewShare : Evidence := .unknown
  noOtherSimultaneousChangeInMembers : Evidence := .unknown
  deriving Repr

def Admission.withDilution (d : Admission) (c : Company) (rule : DefaultReview) (recipient : String) (next : Rat → Guard) : Guard :=
  let scope := Guard.all [d.previous.bound c d.joined dilutionSource,
  rule.statutory c (.chapter .section712) d.joined.atTime,
  .check "Eintritt eines neuen Gesellschafters betrifft genau diese Gesellschaft und einen der bisherigen Gesellschafter"
    (d.ref == c.formation.ref && !d.incoming.isEmpty && !d.joined.name.isEmpty && !d.previous.current.people.contains d.incoming &&
      d.previous.current.people.contains recipient),
  d.joined.observed c.formation.asOf "Der konkret bezeichnete neue Gesellschafter ist tatsächlich eingetreten" [dilutionSource],
  chronology dilutionSource [c.formation.founded,d.joined],
  fact dilutionSource "Der neue Anteil ist durch den wirklichen Eintritt rechtlich zugeordnet"
    d.actualAdmissionAndAssignedNewShare,
  fact dilutionSource "Der Eintritt ist von anderen möglichen zeitgleichen Änderungen eindeutig abgegrenzt" d.noOtherSimultaneousChangeInMembers]
  if !scope.established then scope
  else .all [scope,d.assignedQuota.checked "Rechtlich festgestellte Quote des neu eingetretenen Gesellschafters" [dilutionSource] fun assigned => .all [
    .check "Neu zugeordnetes Beteiligungsverhältnis liegt zwischen null und eins" (0 ≤ assigned && assigned ≤ 1),
    d.previous.withQuotas c d.joined dilutionSource fun positions =>
      match positions.find? (fun row => row.1 == recipient) with
      | some (_,previous) => next (previous * (1 - assigned))
      | none => .bottom]]

structure TerminalParticipant where
  member : String
  departed : Occurrence
  legallyLeftAtThisPreciselyAssignedMoment : Evidence := .unknown
  deriving Repr

structure TerminalDeparture where
  ref : Ref
  previousMembers : Members
  ended : Occurrence
  departures : List TerminalParticipant
  previousMembershipImmediatelyBeforeEnding : Evidence := .unknown
  fileContainsAllLegallySimultaneousMembershipChanges : Evidence := .unknown
  deriving Repr

def TerminalDeparture.remaining (e : TerminalDeparture) : List String :=
  e.previousMembers.people.filter (fun who => !(e.departures.any (·.member == who)))

def TerminalDeparture.endsWithoutLiquidation (e : TerminalDeparture) (c : Company) (left : String) : Guard := .all [
  c.canHoldRightsAndDebts e.ended.atTime,
  e.previousMembers.matches c.formation e.ended.atTime endsSource,
  .check "Tatsächlich erloschene Gesellschaft, ihr vorheriger Mitgliederkreis und der Endzeitpunkt sind eindeutig bezeichnet"
    (e.ref == c.formation.ref && !e.ended.name.isEmpty && !e.departures.isEmpty && distinctPeople (e.departures.map (·.member))),
  e.ended.observed c.formation.asOf "Zeitpunkt der rechtlich wirksamen letzten Mitgliedschaftsänderung" [endsSource],
  chronology endsSource (c.formation.founded :: e.ended :: e.departures.map (·.departed)),
  fact endsSource "Der Mitgliederkreis unmittelbar vor genau diesem Vorgang steht rechtlich fest"
    e.previousMembershipImmediatelyBeforeEnding,
  fact endsSource "Alle tatsächlich zu diesem genau bestimmten Zeitpunkt eintretenden Mitgliedschaftsänderungen sind abschließend erfasst"
    e.fileContainsAllLegallySimultaneousMembershipChanges,
  .all (e.departures.map (fun who => .all [
    .check "Rechtswirksam zum selben Zeitpunkt ausgeschiedene Person war zuvor Gesellschafter"
      (e.previousMembers.people.contains who.member && !who.departed.name.isEmpty && who.departed.atTime == e.ended.atTime),
    who.departed.observed c.formation.asOf "Ausscheiden gerade dieser vorher beteiligten Person ist tatsächlich eingetreten" [endsSource],
    fact endsSource "Das individuell geprüfte Ausscheiden fällt im rechtlichen Sinn genau in diesen maßgeblichen Endzeitpunkt"
      who.legallyLeftAtThisPreciselyAssignedMoment])),
  .check "Nach den belegten tatsächlichen Austritten bleibt genau die bezeichnete Person übrig" (e.remaining == [left])]

def Departure.terminal (d : Departure) : TerminalDeparture :=
  ⟨d.ref,d.previous.current,d.left,[⟨d.departed,d.left,d.left.established⟩],
    d.previous.immediatelyBeforeSpecificChange,d.noOtherSimultaneousChangeInMembers⟩

def Departure.endsWithoutLiquidation (d : Departure) (c : Company) (left : String) : Guard :=
  d.terminal.endsWithoutLiquidation c left

inductive AssetOrigin where
  | contributionClaim (debtor : String) (bindingContributionObligation : Evidence)
  | paidContribution (contributor : String) (heldForPartnershipAfterTransfer : Evidence)
  | acquiredForCompany (actor : String) (rightActuallyVestedInCompany : Evidence)
  | acquiredByCompany (directAcquisitionForThisCompany : Evidence)
  | debtAgainstCompany (creditor : String) (debtLegallyOwedByCompany : Evidence)
  deriving Repr

def AssetOrigin.source : AssetOrigin → String
  | .contributionClaim .. | .paidContribution .. => contributionsSource
  | .acquiredForCompany .. => acquiredForSource
  | .acquiredByCompany .. => acquiredBySource
  | .debtAgainstCompany .. => obligationsSource

structure AssetPosition where
  ref : Ref
  id : String
  recognized : Occurrence
  origin : AssetOrigin
  actuallyAffectsThisLegalPerson : Evidence := .unknown
  remainsAnAssetOrDebtAtEvaluation : Evidence := .unknown
  afterFormationAtSharedMarker : Evidence := .unknown
  includedBeforeEvaluationAtSharedMarker : Evidence := .unknown
  deriving Repr

private def AssetPosition.constituentPosition (a : AssetPosition) (c : Company) (atTime : Tick) : Guard :=
  let source := a.origin.source
  .all [c.canHoldRightsAndDebts atTime,
    .check "Rechtsposition, Erwerbs- oder Entstehungsvorgang und konkrete Gesellschaft sind eindeutig zugeordnet"
      (a.ref == c.formation.ref && !a.id.isEmpty && !a.recognized.name.isEmpty),
    a.recognized.observed atTime "Maßgeblicher Erwerb oder Entstehung der konkreten Rechtsposition ist eingetreten" [source],
    chronology source [c.formation.founded,a.recognized],
    followsOrSameEvent source "Rechtsposition betrifft nach Zeitpunkt und Rechtszuordnung die errichtete Gesellschaft"
      c.formation.founded a.recognized a.afterFormationAtSharedMarker,
    (if a.recognized.atTime == atTime && a.recognized.name != c.formation.founded.name then
      fact source "Rechtsposition gehörte für den konkret geprüften Moment bereits zum Gesellschaftsvermögen"
        a.includedBeforeEvaluationAtSharedMarker else .top),
    fact source "Die konkrete Rechtsposition betrifft rechtlich genau diese Gesellschaft als selbständigen Rechtsträger"
      a.actuallyAffectsThisLegalPerson,
    fact source "Die konkrete Forderung, Sache, das Recht oder die Verbindlichkeit gehört im geprüften Moment weiterhin zu diesem Vermögen"
      a.remainsAnAssetOrDebtAtEvaluation,
    match a.origin with
    | .contributionClaim debtor agreed => .all [.check "Beitragsschuldner ist bestimmt" !debtor.isEmpty,
      fact source "Die rechtlich bestehende Beitragspflicht begründet die konkrete Forderung der Gesellschaft" agreed]
    | .paidContribution contributor transferred => .all [.check "Leistender Gesellschafter ist bestimmt" !contributor.isEmpty,
      fact source "Der tatsächlich geleistete Beitrag wurde rechtlich zum Gegenstand des Gesellschaftsvermögens" transferred]
    | .acquiredForCompany actor vested => .all [.check "Im erfassten Erwerb handelnde Person ist bestimmt" !actor.isEmpty,
      fact source "Für die Gesellschaft ist das konkrete Recht tatsächlich wirksam erworben worden" vested]
    | .acquiredByCompany acquired => fact source "Die Gesellschaft hat dieses Recht durch den konkreten Erwerb tatsächlich erworben" acquired
    | .debtAgainstCompany creditor owed => .all [.check "Gläubiger der konkreten Verbindlichkeit ist bestimmt" !creditor.isEmpty,
      fact source "Die Gesellschaft wurde aus genau diesem Vorgang als eigene Schuldnerin rechtlich verpflichtet" owed]]

inductive Continuance where
  | stillExists (ref : Ref) (atTime : Tick) (legallyConfirmed : Evidence)
  | finalDeparture (events : TerminalDeparture) (remaining : String)
  | unknown | disputed
  deriving Repr

def Continuance.operatesAt (r : Continuance) (c : Company) (atTime : Tick) : Guard :=
  let source := contributionsSource
  match r with
  | .stillExists ref assessed known =>
    if ref != c.formation.ref || assessed != atTime then gap source "Fortbestand muss für dieselbe Gesellschaft und den maßgeblichen Zeitpunkt festgestellt sein"
    else fact source "Genau diese Gesellschaft besteht zum geprüften Zeitpunkt als Rechtsträger fort" known
  | .finalDeparture ends remaining =>
    let termination := ends.endsWithoutLiquidation c remaining
    if termination.established then
      if atTime < ends.ended.atTime then
        fact source "Geprüfter Zeitpunkt liegt vor der bestätigten Beendigung desselben Rechtsträgers" .yes
      else .deny termination
    else if termination.established false then gap source "Ein unzureichender Beendigungsnachweis beweist keinen fortbestehenden Rechtsträger"
    else termination
  | .unknown => gap source "Tatsächlicher rechtlicher Fortbestand der Gesellschaft für diese Vermögensprüfung"
  | .disputed => fact source "Fortbestehen der Gesellschaft als Rechtsträger ist streitig" .disputed

def AssetPosition.withinEstate (a : AssetPosition) (c : Company) (history : Continuance) (atTime : Tick) : Guard := .all [
  history.operatesAt c atTime,a.constituentPosition c atTime]

def TerminalDeparture.transfersEstatePosition (e : TerminalDeparture) (c : Company) (remaining : String) (a : AssetPosition)
    (inEstateImmediatelyBeforeDeparture : Evidence) (next : Tick → Guard) : Guard := .all [
  e.endsWithoutLiquidation c remaining,a.constituentPosition c e.ended.atTime,
  chronology successionSource (c.formation.founded :: a.recognized :: e.ended :: e.departures.map (·.departed)),
  .check "Übergegangene Rechtsposition gehört zu genau der erlöschenden Gesellschaft" (a.ref == e.ref),
  fact successionSource "Diese Forderung, dieses Recht oder diese Verbindlichkeit gehörte schon unmittelbar vor dem wirksamen Ausscheiden zum Gesellschaftsvermögen"
    inEstateImmediatelyBeforeDeparture,
  next e.ended.atTime]

def Departure.transfersEstatePosition (d : Departure) (c : Company) (remaining : String) (a : AssetPosition)
    (inEstateImmediatelyBeforeDeparture : Evidence) (next : Tick → Guard) : Guard :=
  d.terminal.transfersEstatePosition c remaining a inEstateImmediatelyBeforeDeparture next

inductive ExitRule where | severance | deficit | continuingLiability
  deriving BEq, Repr

structure PenultimateExitReview where
  ref : Ref
  departed : String
  forDeparture : String
  candidate : ExitRule
  preciselyAssignedRightOrDuty : String
  assignedToThatExitingMember : Evidence := .unknown
  deriving Repr

def PenultimateExitReview.appliesToTerminal (p : PenultimateExitReview) (endings : TerminalDeparture) (c : Company)
    (remaining : String) (which : ExitRule) : Guard := .all [endings.endsWithoutLiquidation c remaining,
  .check "Verweisungsfrage betrifft genau eine ausgeschiedene Person und ihren konkreten Ausscheidensvorgang in der beendeten Gesellschaft"
    (p.ref == endings.ref && endings.departures.any (fun who => who.member == p.departed && who.departed.name == p.forDeparture) &&
      p.candidate == which && !p.preciselyAssignedRightOrDuty.isEmpty),
  fact exitRulesSource "Die Rechte oder Pflichten sind nach ihrer rechtlichen Einordnung gerade dem Ausscheiden im letzten Mitgliedschaftsvorgang zuzuordnen"
    p.assignedToThatExitingMember]

def PenultimateExitReview.appliesReferencedRule (p : PenultimateExitReview) (d : Departure) (c : Company) (remaining : String)
    (which : ExitRule) : Guard := p.appliesToTerminal d.terminal c remaining which

end GermanLegalLean.BGB.PartnershipChangesAndAssets
