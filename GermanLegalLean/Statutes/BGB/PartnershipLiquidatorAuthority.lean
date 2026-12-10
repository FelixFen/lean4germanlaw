import GermanLegalLean.Statutes.BGB.PartnershipLiquidatorsCourt
import GermanLegalLean.Statutes.BGB.PartnershipRegistration

namespace GermanLegalLean.BGB.PartnershipLiquidatorAuthority

open PartnershipFormationAndSeat (Company Ref RegisterReview Members distinctPeople followsOrSameEvent)
open PartnershipDissolutionGrounds (GroundKey)
open PartnershipLiquidationBasis (Phase WindingUp MemberAt ChapterReview OfficeChange)
open PartnershipLiquidatorsCourt (JudicialApplication JudicialOrder)
open PartnershipRegistration (Filing FilingParticipation)
open PaidBusinessManagement (chronology fact gap ordered)
open PerformanceBreach (Occurrence)
open Obligations (Datum)

abbrev expiresManagementSource := "bgb.736b.1.1.contractual-management-authority-ceases-on-dissolution"
abbrev expiresRepresentationSource := "bgb.736b.1.1.contractual-representation-authority-ceases-on-dissolution"
abbrev collectiveManagementSource := "bgb.736b.1.2.liquidators-manage-jointly-from-dissolution"
abbrev collectiveRepresentationSource := "bgb.736b.1.2.liquidators-represent-jointly-from-dissolution"
abbrev relianceManagementSource := "bgb.736b.2.1.former-management-preserved-in-partners-favour-until-knowledge"
abbrev relianceRepresentationSource := "bgb.736b.2.1.former-representation-preserved-in-partners-favour-only-if-unregistered"
abbrev initialFilingSource := "bgb.736c.1.1.all-members-must-file-liquidators-and-representation"
abbrev changeFilingSource := "bgb.736c.1.2.all-members-must-file-changes-to-liquidators-or-authority"
abbrev heirsFilingSource := "bgb.736c.1.3.entry-without-heirs-with-special-obstacles"
abbrev courtEntryAppointmentSource := "bgb.736c.2.1.court-appointment-entered-ex-officio"
abbrev courtEntryRemovalSource := "bgb.736c.2.1.court-removal-entered-ex-officio"

inductive Capacity where | management | representation
  deriving BEq, Repr

def Capacity.expirySource : Capacity → String
  | .management => expiresManagementSource | .representation => expiresRepresentationSource

def Capacity.collectiveSource : Capacity → String
  | .management => collectiveManagementSource | .representation => collectiveRepresentationSource

def Capacity.reliefSource : Capacity → String
  | .management => relianceManagementSource | .representation => relianceRepresentationSource

structure FormerAuthority where
  dissolution : GroundKey
  member : MemberAt
  kind : Capacity
  scope : String
  agreed : Occurrence
  contractAppointmentInForceImmediatelyBeforeDissolution : Evidence := .unknown
  earlierTermsAdoptedInThisCompany : Evidence := .unknown
  agreedBeforeDissolutionAtSharedMarker : Evidence := .unknown
  deriving Repr

def FormerAuthority.ceases (r : FormerAuthority) (c : Company) (p : Phase) : Guard :=
  let s := r.kind.expirySource
  .all [p.applies c s,r.member.atMarker c p.key.time s,
    .check "Frühere Befugnis betrifft genau die zur Prüfung stehende Auflösung und die sachlich zugeordnete Aufgabe"
      (r.dissolution == p.key && !r.scope.isEmpty && !r.agreed.name.isEmpty),
    r.agreed.observed p.key.time "Gesellschaftsvertragliche Übertragung der früheren konkreten Befugnis ist als Vorgang bestätigt" [s],
    chronology s [c.formation.founded,p.trigger c,r.agreed],
    ordered s "Die frühere Befugnis war vor der rechtlich wirksamen Auflösung übertragen" r.agreed (p.trigger c)
      r.agreedBeforeDissolutionAtSharedMarker,
    (if r.agreed.atTime < c.formation.founded.atTime then fact s "Die frühere Zuständigkeitsvereinbarung wurde rechtlich in diesen Gesellschaftsvertrag übernommen"
      r.earlierTermsAdoptedInThisCompany else .top),
    fact s "Die individuell zugeordnete gesellschaftsvertragliche Befugnis galt unmittelbar vor der Auflösung"
      r.contractAppointmentInForceImmediatelyBeforeDissolution]

structure ActingSeat where
  position : String
  officeHolder : String
  currentlyActing : String
  officeRoleAndAnySubstitutionProven : Evidence := .unknown
  deriving Repr

structure ActingRoster where
  dissolution : GroundKey
  atTime : Tick
  seats : List ActingSeat
  allEffectiveLiquidatorPositionsIncluded : Evidence := .unknown
  simultaneousActionForDistinctSeatsPermitted : Evidence := .unknown
  deriving Repr

def ActingRoster.actors (r : ActingRoster) : List String := (r.seats.map (·.currentlyActing)).eraseDups

def ActingRoster.covered (r : ActingRoster) (c : Company) (p : Phase) (atTime : Tick) (source : String) : Guard :=
  if r.dissolution != p.key || r.atTime != atTime then gap source "Die ermittelten Liquidatorensitze sind dieser Auflösung und dem konkreten Zeitpunkt zuzuordnen"
  else .all [p.applies c source,
    .check "Es ist mindestens ein amtierender Liquidatorensitz vorhanden und jeder hat eine eindeutige Stellung"
      (!r.seats.isEmpty && distinctPeople (r.seats.map (·.position))),
    fact source "Alle rechtlich wirksamen Amtspositionen einschließlich einschlägiger Berufungen, Abberufungen und Substitutionen sind erfasst"
      r.allEffectiveLiquidatorPositionsIncluded,
    .all (r.seats.map fun seat => .all [
      .check "Amtsinhaber und tatsächlich zuständige Person sind je Sitz einzeln bestimmt" (!seat.officeHolder.isEmpty && !seat.currentlyActing.isEmpty),
      fact source s!"Stellung {seat.position} und dort gegebenenfalls anwendbare Substitution tragen im beurteilten Zeitpunkt gerade Befugnisse von {seat.currentlyActing}"
        seat.officeRoleAndAnySubstitutionProven]),
    (if r.actors.length < r.seats.length then fact source "Die bezeichnete Person darf bei diesem Vorgang mehrere erfasste Positionen zugleich ausüben"
      r.simultaneousActionForDistinctSeatsPermitted else .top)]

structure JointAct where
  dissolution : GroundKey
  kind : Capacity
  transaction : String
  acted : Occurrence
  acting : List String
  fallsWithinWindingUpScope : Evidence := .unknown
  afterDissolutionAtSharedMarker : Evidence := .unknown
  deriving Repr

def JointAct.authorized (a : JointAct) (c : Company) (w : WindingUp) (r : ActingRoster) (default : ChapterReview) : Guard :=
  let s := a.kind.collectiveSource
  .all [default.statutoryFor c w .authority,r.covered c w.phase w.phase.asOf s,
    .check "Tatsächliche Teilnehmer und Amtsbefugnis sind genau der abwickelnden Angelegenheit zugeordnet"
      (a.dissolution == w.phase.key && !a.transaction.isEmpty && !a.acted.name.isEmpty && a.acted.atTime == r.atTime),
    a.acted.observed w.phase.asOf "In der bezeichneten Angelegenheit wurde tatsächlich gehandelt" [s],
    chronology s [c.formation.founded,w.phase.trigger c,a.acted],
    followsOrSameEvent s "Die Handlung geschieht im Zeitpunkt nach der wirksamen Auflösung"
      (w.phase.trigger c) a.acted a.afterDissolutionAtSharedMarker,
    .check "Tatsächlich wirken alle für genau diese Handlung zuständigen Liquidatoren oder ihre rechtlich gebundenen Ersatzpersonen gemeinsam"
      (distinctPeople a.acting && a.acting.length == r.actors.length && r.actors.all a.acting.contains),
    fact s "Die konkrete Handlung betrifft die tatsächlich erfasste Liquidationsbefugnis" a.fallsWithinWindingUpScope]

structure KnowledgeRecord where
  dissolution : GroundKey
  partner : String
  actualFirstKnowledge : Datum (Option Occurrence)
  earlierKnowledgeCheckedThrough : Datum Tick := .unknown
  mustKnowAtEvaluation : Evidence := .unknown
  knowsAtSharedReviewMarker : Evidence := .unknown
  learnedAfterDissolutionAtSharedMarker : Evidence := .unknown
  deriving Repr

def KnowledgeRecord.withoutActualKnowledge (r : KnowledgeRecord) (c : Company) (p : Phase) (source : String) : Guard :=
  let closed := r.earlierKnowledgeCheckedThrough.checked "Bis zur Prüfmarke abgeschlossene Akte zur tatsächlichen Kenntnis" [source] fun t =>
    .check "Die negative Prüfung der tatsächlichen Kenntnis reicht bis zum konkret beurteilten Moment" (p.asOf ≤ t && t ≤ c.formation.asOf)
  r.actualFirstKnowledge.checked "Erste nachgewiesene tatsächliche Kenntnis gerade von dieser Auflösung" [source] fun
  | none => if closed.established false then gap source "Eine nicht weit genug reichende Kenntnisakte beweist bisher fehlende Kenntnis nicht" else closed
  | some knew =>
    let observed := knew.observed c.formation.asOf "Die erstmalige Kenntnis dieser konkret wirksamen Auflösung ist tatsächlich dokumentiert" [source]
    let dates := chronology source [p.trigger c,knew]
    if !dates.established then dates
    else if !observed.established then
      if observed.established false then gap source "Die vorliegende Kenntnisakte beweist das Ausbleiben rechtlich maßgeblicher Kenntnis nicht" else observed
    else if knew.atTime < p.key.time then
      fact source "Die behauptete tatsächliche Kenntnis dieser bereits erfolgten Auflösung ist vor ihrem nachgewiesenen Wirksamwerden datiert" .disputed
    else
      let after := if knew.atTime == p.key.time then fact source "Kenntnis wurde bei gleichem Marker erst von der wirksamen Auflösung erworben"
        r.learnedAfterDissolutionAtSharedMarker else .top
      if !after.established then after
      else if knew.atTime < p.asOf then .deny observed
      else if knew.atTime == p.asOf then .deny (fact source "Bei gemeinsamer Zeitmarke bestand die tatsächliche Kenntnis im geprüften Moment bereits"
        r.knowsAtSharedReviewMarker)
      else if closed.established false then gap source "Mögliche früher erlangte Kenntnis ist durch den späteren Einzelbeleg noch nicht ausgeschlossen"
      else closed

structure PersonalReliance where
  dissolution : GroundKey
  formerMember : String
  benefitPosition : String
  relevantScope : String
  action : Occurrence
  registration : RegisterReview
  knowledge : KnowledgeRecord
  legalBenefitIsForThisFormerAuthorityHolder : Evidence := .unknown
  afterDissolutionAtSharedMarker : Evidence := .unknown
  deriving Repr

def PersonalReliance.protectsFormerPower (r : PersonalReliance) (a : FormerAuthority) (p : Phase) (c : Company) : Guard :=
  let s := a.kind.reliefSource
  if r.dissolution != p.key || r.knowledge.dissolution != p.key || r.knowledge.partner != r.formerMember ||
      r.formerMember != a.member.person || r.relevantScope != a.scope then
    gap s "Die Fortbestandsfiktion ist genau der Person, der aufgelösten Gesellschaft und der früheren Befugnis zuzuordnen"
  else .all [
    a.ceases c p,
    .check "Persönlich zugunsten zu beurteilende Position und konkrete Handlung sind bestimmt"
      (!r.benefitPosition.isEmpty && !r.action.name.isEmpty && r.action.atTime == p.asOf),
    r.action.observed p.asOf "Konkrete Handlung der bislang vertraglich zuständigen Person ist belegt" [s],
    chronology s ([c.formation.founded,a.agreed,p.trigger c,r.action] ++
      (match r.knowledge.actualFirstKnowledge with | .found (some notice) => [notice] | _ => []) ++
      (match r.registration with | .entered entry => if entry.ref == c.formation.ref && entry.register == .society then [entry.entered] else [] | _ => [])),
    followsOrSameEvent s "Handlung der früher zuständigen Person liegt nach Wirksamwerden der Auflösung"
      (p.trigger c) r.action r.afterDissolutionAtSharedMarker,
    fact s "Die geltend gemachte Folge dient gerade der bisher befugten Person bei der bezeichneten Rechtsfrage"
      r.legalBenefitIsForThisFormerAuthorityHolder,
    (match a.kind with
    | .management => .top
    | .representation => .deny (r.registration.activeAt c.formation .society p.asOf s)),
    r.knowledge.withoutActualKnowledge c p s,
    .deny (fact s "Der konkret früher zuständige Gesellschafter musste im geprüften Moment von der Auflösung wissen"
      r.knowledge.mustKnowAtEvaluation)]

inductive RegisterChange where
  | initial (appointmentPackageEstablished : Evidence)
  | officeHolder (prior next : Option String) (actuallyChanged : Evidence)
  | representationAuthority (holder priorAuthority nextAuthority : String) (actuallyChanged : Evidence)
  deriving Repr

def RegisterChange.source : RegisterChange → String
  | .initial _ => initialFilingSource | _ => changeFilingSource

def RegisterChange.established (r : RegisterChange) : Guard :=
  match r with
  | .initial e => fact initialFilingSource "Die Ausgangsbesetzung und die Vertretungsbefugnisse der Liquidatoren sind tatsächlich festgestellt" e
  | .officeHolder before after e => .all [
    .check "Die konkret erfasste Änderung der Liquidatorenperson ist eindeutig bezeichnet"
      (before.all (fun holder => !holder.isEmpty) && after.all (fun holder => !holder.isEmpty) && before != after),
    fact changeFilingSource "Der zuständige Liquidator hat sich infolge dieser Änderung tatsächlich geändert" e]
  | .representationAuthority holder before after e => .all [
    .check "Geänderte Vertretung ist auf dieselbe konkrete Liquidatorenstellung bezogen" (!holder.isEmpty && !before.isEmpty && !after.isEmpty && before != after),
    fact changeFilingSource "Die rechtlich wirksame Vertretungsbefugnis genau dieses Liquidators hat sich tatsächlich geändert" e]

structure MemberRegistration where
  dissolution : GroundKey
  registration : RegisterReview
  atTime : Tick
  trigger : Occurrence
  change : RegisterChange
  fellAfterDissolutionAtSharedMarker : Evidence := .unknown
  mustBeReportedByAffectedMembers : Evidence := .unknown
  deriving Repr

def MemberRegistration.allMembersMustReport (a : MemberRegistration) (w : WindingUp) (c : Company) : Guard :=
  let s := a.change.source
  .all [w.ordinaryLiquidation c,
    .check "Anmeldevorgang und Liquidationsanlass betreffen genau diese Gesellschaft in der bezeichneten Phase"
      (a.dissolution == w.phase.key && a.atTime == w.phase.asOf && !a.trigger.name.isEmpty),
    a.registration.activeAt c.formation .society a.atTime s,
    a.change.established,
    a.trigger.observed a.atTime "Ausgangsbesetzung oder konkret anmeldepflichtige Änderung ist tatsächlich eingetreten" [s],
    chronology s ([w.phase.trigger c,a.trigger] ++
      (match a.registration with | .entered entry => if entry.ref == c.formation.ref && entry.register == .society then [entry.entered] else [] | _ => [])),
    followsOrSameEvent s "Tatsächlicher Anlass ist dieser Liquidationsphase zugeordnet" (w.phase.trigger c) a.trigger a.fellAfterDissolutionAtSharedMarker,
    fact s "Die Eintragung betrifft die vollständige Besetzung oder deren Änderung im gewöhnlichen Anmeldeweg durch die beteiligten Gesellschafter"
      a.mustBeReportedByAffectedMembers]

structure RegistrationWithMissingHeirs where
  dissolution : GroundKey
  filing : String
  memberWhoDied : MemberAt
  death : Occurrence
  exactNecessaryHeirs : List String
  court : String
  genuinelySpecialObstacles : Evidence := .unknown
  filingPresumedAccurateForThisChange : Evidence := .unknown
  requiredHeirsOfThisMember : Evidence := .unknown
  deathBeforeApplicationAtSharedMark : Evidence := .unknown
  deriving Repr

def MemberRegistration.appliesAtFilingCourt (a : MemberRegistration) (f : Filing) (c : Company) (source : String) : Guard :=
  match a.registration with
  | .entered entry => .check "Die Anmeldung ist genau dem zuständigen Gericht des konkret nachgewiesenen Gesellschaftsregisters zugeordnet"
      (a.dissolution.company == c.formation.ref && entry.ref == f.ref && f.ref == c.formation.ref && entry.register == .society && entry.court == f.court)
  | _ => gap source "Das für diese nachgewiesene Registereintragung tatsächlich zuständige Gericht ist zu bestimmen"

def RegistrationWithMissingHeirs.eligible (r : RegistrationWithMissingHeirs) (c : Company) (w : WindingUp) (a : MemberRegistration)
    (submitted : Filing) : Guard := .all [
  a.allMembersMustReport w c,
  a.appliesAtFilingCourt submitted c heirsFilingSource,
  .check "Erbenbefund beurteilt genau diese Anmeldung, Gesellschaft, Auflösung und dieses Registergericht"
    (r.dissolution == w.phase.key && r.filing == submitted.identity && r.court == submitted.court && submitted.ref == c.formation.ref &&
      !r.death.name.isEmpty && !r.exactNecessaryHeirs.isEmpty && distinctPeople r.exactNecessaryHeirs &&
      !r.exactNecessaryHeirs.contains r.memberWhoDied.person),
  r.memberWhoDied.atMarker c r.death.atTime heirsFilingSource,
  r.death.observed submitted.atTime "Der konkret zugeordnete Gesellschafter ist tatsächlich verstorben" [heirsFilingSource],
  submitted.receivedAt c heirsFilingSource fun reached => .all [
    chronology heirsFilingSource ([c.formation.founded,w.phase.trigger c,r.death,a.trigger,reached] ++
      (match a.registration with | .entered entry => if entry.ref == c.formation.ref && entry.register == .society then [entry.entered] else [] | _ => [])),
    ordered heirsFilingSource "Der Tod ist der in dieser Anmeldung betroffenen Erbfolge zeitlich zugeordnet"
      r.death reached r.deathBeforeApplicationAtSharedMark,
    fact heirsFilingSource "Die bezeichneten Personen sind in dieser Anmeldung die konkret mitwirkungsbedürftigen Erben dieses Gesellschafters"
      r.requiredHeirsOfThisMember,
    fact heirsFilingSource "Für die konkret betroffenen Erben bestehen besondere Hindernisse der Mitwirkung" r.genuinelySpecialObstacles,
    fact heirsFilingSource "Der für die Entscheidung zuständige Vorgang stützt, dass genau diese Anmeldung den Tatsachen entspricht"
      r.filingPresumedAccurateForThisChange]]

structure MembersFiling where
  dissolution : GroundKey
  submitted : Filing
  activePartners : Members
  participation : List FilingParticipation
  entiretyOfActionsChecked : Evidence := .unknown
  filingCoversLiquidatorsAndAuthority : Evidence := .unknown
  afterCauseAtSharedMarker : Evidence := .unknown
  deriving Repr

private def participationContradicts (x y : FilingParticipation) : Bool :=
  x.forParty == y.forParty && x.acted.name == y.acted.name && !x.acted.name.isEmpty && x.acted.atTime == y.acted.atTime &&
    x.acted.established == .yes &&
    (y.acted.established == .no || (y.acted.established == .yes && x.legallyActsForPartyHere == .yes && y.legallyActsForPartyHere == .no))

def MembersFiling.reportedByAll (f : MembersFiling) (a : MemberRegistration) (w : WindingUp) (c : Company) : Guard :=
  let s := a.change.source
  let related := f.participation.filter (fun r => r.ref == f.submitted.ref && r.filing == f.submitted.identity && f.activePartners.people.contains r.forParty)
  if related.any (fun first => related.any (participationContradicts first)) then
    fact s "Tatsächliche Mitwirkung oder ihre rechtliche Zuordnung ist für genau dieselbe Person und Handlung zugleich bestätigt und ausdrücklich verneint" .disputed
  else .all [a.allMembersMustReport w c,a.appliesAtFilingCourt f.submitted c s,
    .check "Tatsächlich eingereichte Anmeldung bezieht sich auf den zuvor ermittelten Liquidations- und Anmeldungsanlass"
      (f.dissolution == a.dissolution && f.submitted.atTime == a.atTime),
    f.activePartners.matches c.formation f.submitted.atTime s,
    f.submitted.receivedAt c s fun reached => .all [
      chronology s (a.trigger :: reached :: (related.map (·.acted) ++
        (match a.registration with | .entered entry => if entry.ref == c.formation.ref && entry.register == .society then [entry.entered] else [] | _ => []))),
      followsOrSameEvent s "Der konkret angemeldete Anlass war bei Eingang bereits wirksam" a.trigger reached f.afterCauseAtSharedMarker,
      fact s "Die konkrete Anmeldung erfasst die eintragungspflichtigen Liquidatoren und ihre Vertretung beziehungsweise deren Änderungen"
        f.filingCoversLiquidatorsAndAuthority,
      .all (f.activePartners.people.map fun person =>
        .any ((related.filter (·.forParty == person)).map (fun r => r.countsFor f.submitted c person s) ++
          [if f.entiretyOfActionsChecked == .yes then .bottom
           else gap s s!"Tatsächliche rechtlich wirksame Mitwirkung für {person} ist noch zu klären"]))]]

structure ExOfficioRegistration where
  dissolution : GroundKey
  application : JudicialApplication
  order : JudicialOrder
  registration : RegisterReview
  atTime : Tick
  deriving Repr

def ExOfficioRegistration.source (r : ExOfficioRegistration) : String :=
  match r.order.act with | .appoint => courtEntryAppointmentSource | .remove => courtEntryRemovalSource

def ExOfficioRegistration.mustEnter (r : ExOfficioRegistration) (c : Company) : Guard :=
  let s := r.source
  .all [
    .check "Eintragung von Amts wegen betrifft denselben tatsächlich gerichtlich entschiedenen Vorgang" (r.dissolution == r.order.dissolution),
    r.order.effective r.application c r.atTime,
    r.registration.activeAt c.formation .society r.atTime s,
    chronology s ([r.application.filed,r.order.tookEffect] ++
      (match r.registration with | .entered entry => if entry.ref == c.formation.ref && entry.register == .society then [entry.entered] else [] | _ => []))]

end GermanLegalLean.BGB.PartnershipLiquidatorAuthority
