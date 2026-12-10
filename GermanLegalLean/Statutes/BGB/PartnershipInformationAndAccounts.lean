import GermanLegalLean.Statutes.BGB.PartnershipManagementReimbursement
import GermanLegalLean.Statutes.BGB.Deadlines

namespace GermanLegalLean.BGB.PartnershipInformationAndAccounts

open PartnershipFormationAndSeat PartnershipMemberContributions PartnershipManagement
open PartnershipManagementReimbursement (Relationship)
open PaidBusinessManagement (fact gap chronology ordered)
open PerformanceBreach (Occurrence)
open Obligations (Datum)
open Std.Time (Year PlainDate)

abbrev inspectSource := "bgb.717.1.1.member-may-inspect-company-documents"
abbrev extractSource := "bgb.717.1.1.member-may-make-extracts-from-company-documents"
abbrev complementaryInfoSource := "bgb.717.1.2.supplementary-information-on-company-affairs"
abbrev indispensableInfoSource := "bgb.717.1.3.contractual-restriction-yields-for-necessary-membership-information"
abbrev dishonestySource := "bgb.717.1.3.dishonest-management-indication-as-protected-information-ground"
abbrev updatesSource := "bgb.717.2.1.managers-owe-required-news-without-request"
abbrev answerDemandSource := "bgb.717.2.1.managers-owe-information-on-request"
abbrev accountSource := "bgb.717.2.1.managers-owe-accounting-at-end-of-management"
abbrev noExclusionSource := "bgb.717.2.2.excluding-managers-information-duties-invalid"
abbrev yearEndAccountsSource := "bgb.718.0.1.annual-accounting-at-calendar-year-end-in-doubt"
abbrev yearEndDistributionSource := "bgb.718.0.1.profit-distribution-at-calendar-year-end-in-doubt"

inductive InspectionKind where | inspect | extract | supplementaryInformation
  deriving BEq, Repr

def InspectionKind.source : InspectionKind → String
  | .inspect => inspectSource | .extract => extractSource | .supplementaryInformation => complementaryInfoSource

structure AccessRequest where
  ref : Ref
  member : String
  id : String
  subject : String
  kind : InspectionKind
  members : Members
  atTime : Tick
  relation : Relationship
  matterOfThisSociety : Evidence := .unknown
  informationIsSupplementaryForThisIssue : Evidence := .unknown
  deriving Repr

def AccessRequest.withTarget (r : AccessRequest) (c : Company) (answer : String → Guard) : Guard :=
  let source := r.kind.source
  .all [r.members.matches c.formation r.atTime source,
    .check "Mitglied und konkret bestimmte Unterlage oder Gesellschaftsangelegenheit sind eindeutig bezeichnet"
      (r.ref == c.formation.ref && !r.id.isEmpty && !r.subject.isEmpty && r.members.people.contains r.member),
    fact source "Die konkrete Unterlage oder begehrte Information gehört genau zu dieser Gesellschaft" r.matterOfThisSociety,
    (match r.kind with
    | .inspect | .extract => .top
    | .supplementaryInformation => fact complementaryInfoSource "Das konkret verlangte Wissen betrifft die gesetzlich ergänzende Information in dieser Gesellschaftsangelegenheit"
        r.informationIsSupplementaryForThisIssue),
    r.relation.withCounterparty c r.atTime source answer]

structure Restriction where
  ref : Ref
  access : String
  restrictedKind : InspectionKind
  clauseId : String
  agreed : Occurrence
  actuallyAppliesApartFromMandatoryProtection : Evidence := .unknown
  alreadyInForceAtSharedMarker : Evidence := .unknown
  deriving Repr

def Restriction.appliesTo (w : Restriction) (r : AccessRequest) (c : Company) : Guard :=
  if w.ref != r.ref || w.access != r.id || w.restrictedKind != r.kind then
    gap indispensableInfoSource "Die konkrete Klausel betrifft nicht dieses Informationsrecht in diesem Vorgang"
  else .all [
    .check "Konkrete gesellschaftsvertragliche Informationsbeschränkung ist bezeichnet" (!w.clauseId.isEmpty && !w.agreed.name.isEmpty),
    w.agreed.observed r.atTime "Konkret einschlägige Klausel ist tatsächlich vereinbart" [indispensableInfoSource],
    chronology indispensableInfoSource [c.formation.founded,w.agreed],
    (if r.atTime == w.agreed.atTime && w.agreed.name != c.formation.founded.name then
      fact indispensableInfoSource "Klausel gilt im beurteilten Moment bei gleicher Zeitmarke bereits" w.alreadyInForceAtSharedMarker else .top),
    fact indispensableInfoSource "Die Klausel würde ohne zwingende gesetzliche Grenze genau das geprüfte Mitgliedschaftsrecht beschränken"
      w.actuallyAppliesApartFromMandatoryProtection]

structure NeedForAccess where
  ref : Ref
  access : String
  member : String
  atTime : Tick
  neededForExerciseOfOwnMembershipRights : Evidence := .unknown
  reasonableIndicationOfDishonestManagement : Evidence := .unknown
  scopeNeededToReviewThatIndication : Evidence := .unknown
  deriving Repr

def NeedForAccess.protects (n : NeedForAccess) (r : AccessRequest) : Guard :=
  if n.ref != r.ref || n.access != r.id || n.member != r.member || n.atTime != r.atTime then
    gap indispensableInfoSource "Erforderlichkeit betrifft nicht genau die geprüfte Ausübung dieses Mitgliedschaftsrechts"
  else
    let required := fact indispensableInfoSource "Die konkret begehrte Information ist zur Wahrnehmung eigener Mitgliedschaftsrechte erforderlich"
      n.neededForExerciseOfOwnMembershipRights
    let suspicion := Guard.all [fact dishonestySource "Ein konkret begründeter Anlass für die Annahme unredlicher Geschäftsführung besteht"
      n.reasonableIndicationOfDishonestManagement,
      fact dishonestySource "Genau dieser Informationsumfang ist zur Prüfung der konkret begründeten Annahme erforderlich"
        n.scopeNeededToReviewThatIndication]
    if required.established false && suspicion.established then
      fact indispensableInfoSource "Erforderlichkeit genau dieser Information ist ausdrücklich in beiden Richtungen belegt" .disputed
    else .any [required,suspicion]

inductive AccessReview where
  | ordinary (rules : DefaultReview)
  | restricted (clause : Restriction) (need : NeedForAccess)
  | unknown | disputed
  deriving Repr

def AccessRequest.mayObtain (r : AccessRequest) (c : Company) (a : AccessReview) : Guard := .all [
  r.withTarget c (fun _ => .top),
  match a with
  | .ordinary rules => rules.statutory c (.chapter .section717Paragraph1) r.atTime
  | .restricted clause need =>
    let applicable := clause.appliesTo r c
    if applicable.established then need.protects r
    else if applicable.established false then gap indispensableInfoSource "Nicht einschlägige einzelne Klausel klärt andere mögliche rechtliche Beschränkungen noch nicht"
    else applicable
  | .unknown => gap r.kind.source "Gesellschaftsvertragliche Ausgestaltung des konkret beanspruchten Informationsrechts"
  | .disputed => fact r.kind.source "Informationsrecht ist in dieser konkreten Vertragslage streitig" .disputed]

def AccessRequest.displacesRestriction (r : AccessRequest) (c : Company) (w : Restriction) (need : NeedForAccess) : Guard := .all [
  r.withTarget c (fun _ => .top),w.appliesTo r c,need.protects r]

structure ManagementInformation where
  ref : Ref
  manager : String
  topic : String
  evaluated : Tick
  actors : ManagementAt
  concernsThisCompanysManagement : Evidence := .unknown
  deriving Repr

def ManagementInformation.bound (m : ManagementInformation) (c : Company) (source : String) : Guard := .all [
  c.canHoldRightsAndDebts m.evaluated,m.actors.manager c m.manager source,
  .check "Geschäftsführender, Gesellschaft, Angelegenheit und Zeitpunkt sind zusammengehörig"
    (m.ref == c.formation.ref && m.evaluated == m.actors.asAt && !m.topic.isEmpty && !m.manager.isEmpty),
  fact source "Konkret verlangte Information fällt in die Geschäftsführung für diese Gesellschaft" m.concernsThisCompanysManagement]

def ManagementInformation.mustNotifyWithoutRequest (m : ManagementInformation) (c : Company) (needed : Evidence) : Guard := .all [m.bound c updatesSource,
  fact updatesSource "Die konkret ermittelte Nachricht ist für die Gesellschaft nach der gesetzlichen Pflicht erforderlich" needed]

structure CompanyDemand where
  ref : Ref
  topic : String
  demandedBySociety : String
  reachedManager : String
  access : Occurrence
  validRequestForThisBusiness : Evidence := .unknown
  accessEffectiveAtReviewSharedMarker : Evidence := .unknown
  deriving Repr

def ManagementInformation.mustAnswerDemand (m : ManagementInformation) (c : Company) (r : CompanyDemand) : Guard :=
  if r.ref == c.formation.ref && r.demandedBySociety == c.formation.ref.company && r.access.established == .yes &&
      r.access.atTime < c.formation.founded.atTime then
    fact answerDemandSource "Das vor Gründung datierte Auskunftsverlangen derselben Gesellschaft ist widersprüchlich zugeordnet" .disputed
  else .all [m.bound c answerDemandSource,
  .check "Auskunftsverlangen stammt von dieser Gesellschaft und richtet sich in dieser konkreten Frage an genau den geprüften Geschäftsführer"
    (r.ref == m.ref && r.topic == m.topic && r.demandedBySociety == c.formation.ref.company && r.reachedManager == m.manager && !r.access.name.isEmpty),
  r.access.observed m.evaluated "Auskunftsverlangen ging dem konkret geschäftsführenden Gesellschafter tatsächlich zu" [answerDemandSource],
  chronology answerDemandSource [c.formation.founded,r.access],
  (if r.access.atTime == m.evaluated then fact answerDemandSource "Das Verlangen ist im geprüften Moment bereits rechtlich wirksam"
    r.accessEffectiveAtReviewSharedMarker else .top),
  fact answerDemandSource "Die Gesellschaft verlangt die Auskunft rechtlich wirksam in genau dieser Geschäftsführungsangelegenheit"
    r.validRequestForThisBusiness]

structure EndOfManagement where
  ref : Ref
  manager : String
  topic : String
  ended : Occurrence
  prior : ManagementAt
  actualEndOfThisManagementScope : Evidence := .unknown
  afterFormerAuthorityAtSharedMarker : Evidence := .unknown
  deriving Repr

def EndOfManagement.mustAccount (r : EndOfManagement) (c : Company) (atTime : Tick) : Guard := .all [
  c.canHoldRightsAndDebts atTime,r.prior.manager c r.manager accountSource,
  .check "Ende der Tätigkeit betrifft den konkret zur Rechenschaft verpflichteten Geschäftsführenden und die bezeichnete Angelegenheit"
    (r.ref == c.formation.ref && !r.topic.isEmpty && !r.ended.name.isEmpty && r.prior.asAt ≤ r.ended.atTime),
  r.ended.observed atTime "Die konkret durch den Gesellschafter ausgeübte Geschäftsführung ist beendet" [accountSource],
  chronology accountSource [c.formation.founded,r.ended],
  (if r.prior.asAt == r.ended.atTime then fact accountSource "Bisherige Befugnis bestand unmittelbar vor dem bei gleicher Marke festgestellten Ende"
    r.afterFormerAuthorityAtSharedMarker else .top),
  fact accountSource "Die konkrete Geschäftsführertätigkeit ist in dem tatsächlich geprüften Umfang beendet" r.actualEndOfThisManagementScope]

inductive AccountingReading where
  | wording | billRequiresDemand
  deriving Repr

structure AccountingDemand where
  ref : Ref
  managementTopic : String
  demandingSociety : String
  formerManager : String
  reached : Occurrence
  legallyEffectiveForFinalAccount : Evidence := .unknown
  existingDemandStillEffectiveAtEnd : Evidence := .unknown
  deriving Repr

def AccountingDemand.effectiveFor (d : AccountingDemand) (r : EndOfManagement) (c : Company) (atTime : Tick) : Guard :=
  if d.ref != r.ref || d.managementTopic != r.topic || d.demandingSociety != c.formation.ref.company || d.formerManager != r.manager then
    gap accountSource "Das Verlangen ist noch nicht der Rechenschaft genau dieses früheren Geschäftsführers gegenüber dieser Gesellschaft zugeordnet"
  else .all [
    .check "Konkretes Rechenschaftsverlangen ist identifiziert" !d.reached.name.isEmpty,
    d.reached.observed atTime "Verlangen nach Rechenschaft ist dem konkret bezeichneten Geschäftsführenden tatsächlich zugegangen" [accountSource],
    chronology accountSource [c.formation.founded,r.ended,d.reached],
    (if d.reached.atTime < c.formation.founded.atTime then
      fact accountSource "Ein eigenes Rechenschaftsverlangen derselben Gesellschaft vor ihrer Gründung ist widersprüchlich zugeordnet" .disputed
    else .top),
    (if d.reached.atTime ≤ r.ended.atTime then
      fact accountSource "Das Verlangen war beim Ende der Tätigkeit auch bei früherem Zugang oder gemeinsamer Zeitmarke rechtlich wirksam"
        d.existingDemandStillEffectiveAtEnd else .top),
    fact accountSource "Die Gesellschaft verlangt gerade die abschließende Rechenschaft in dieser Geschäftsführungsangelegenheit"
      d.legallyEffectiveForFinalAccount]

def EndOfManagement.mustAccountUnder (r : EndOfManagement) (c : Company) (atTime : Tick) (reading : AccountingReading)
    (demand : Datum (Option AccountingDemand)) : Guard :=
  match reading with
  | .wording => .all [r.mustAccount c atTime,
    fact accountSource "Wortlaut-Lesart ordnet das Verlangen nur der Auskunftspflicht zu" .yes]
  | .billRequiresDemand => .all [r.mustAccount c atTime,
    fact accountSource "Lesart nach BT-Drs. 19/27635, S. 160 verlangt auch für die abschließende Rechenschaft ein Verlangen" .yes,
    demand.checked "Konkretes wirksames Rechenschaftsverlangen in dieser Geschäftsführungsangelegenheit" [accountSource] fun
      | none => .deny (fact accountSource "Die vollständige Akte schließt ein wirksames Rechenschaftsverlangen aus" .yes)
      | some d => d.effectiveFor r c atTime]

inductive ReportingDuty where | notify | answerOnRequest | accountAfterEnd
  deriving Repr

structure ReportingExclusion where
  ref : Ref
  clause : String
  signed : Occurrence
  kind : ReportingDuty
  actuallyExcludesThisStatutoryDuty : Evidence := .unknown
  deriving Repr

def ReportingExclusion.invalid (r : ReportingExclusion) (c : Company) (atTime : Tick) : Guard := .all [
  c.canHoldRightsAndDebts atTime,
  .check "Ausschlussklausel ist konkret als Teil dieses Gesellschaftsvertrags bezeichnet"
    (r.ref == c.formation.ref && !r.clause.isEmpty && !r.signed.name.isEmpty),
  r.signed.observed atTime "Klausel zum Ausschluss der gesetzlichen Geschäftsführendenpflicht wurde tatsächlich getroffen" [noExclusionSource],
  chronology noExclusionSource [c.formation.founded,r.signed],
  fact noExclusionSource (match r.kind with
    | .notify => "Die Klausel schließt die gesetzliche Pflicht zu erforderlichen Nachrichten aus"
    | .answerOnRequest => "Die Klausel schließt die gesetzliche Auskunftspflicht bei Verlangen aus"
    | .accountAfterEnd => "Die Klausel schließt die gesetzliche Rechenschaftspflicht nach dem Ende der Geschäftsführung aus")
    r.actuallyExcludesThisStatutoryDuty]

inductive AnnualTask where | closeAccounts | distributeProfit
  deriving BEq, Repr

def AnnualTask.source : AnnualTask → String
  | .closeAccounts => yearEndAccountsSource | .distributeProfit => yearEndDistributionSource

structure AnnualDefault where
  ref : Ref
  atTime : Tick
  year : Year.Offset
  task : AnnualTask
  termsReview : DefaultReview
  deriving Repr

structure AnnualReview where
  ref : Ref
  atTime : Tick
  year : Year.Offset
  assumedDefault : AnnualDefault
  task : AnnualTask
  concernsPreciselyThisLegalBusinessPeriod : Evidence := .unknown
  deriving Repr

def AnnualReview.withAccountingBoundary (a : AnnualReview) (c : Company) (next : Deadlines.Date → Guard) : Guard := .all [
  c.memberRulesApply a.atTime,
  .check "Abrechnungs- oder Gewinnverteilungspflicht betrifft gerade diese Gesellschaft"
    (a.ref == c.formation.ref),
  (if a.assumedDefault.ref == a.ref && a.assumedDefault.atTime == a.atTime && a.assumedDefault.year == a.year &&
      a.assumedDefault.task == a.task then a.assumedDefault.termsReview.statutory c (.chapter .section718) a.atTime
  else gap a.task.source "Vertragsprüfung muss sich auf genau diese Gesellschaft, dieses Jahr und die konkrete Abrechnungs- oder Verteilungsfrage beziehen"),
  fact a.task.source "Die konkret geprüfte Abrechnung oder Gewinnverteilung ist gerade dem bestätigten Kalenderjahr zugeordnet"
    a.concernsPreciselyThisLegalBusinessPeriod,
  next (PlainDate.ofYearMonthDayClip a.year 12 31)]

end GermanLegalLean.BGB.PartnershipInformationAndAccounts
