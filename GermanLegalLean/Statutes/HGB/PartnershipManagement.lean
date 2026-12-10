import GermanLegalLean.Statutes.HGB.PartnershipChallengeProcedure

namespace GermanLegalLean.HGB.PartnershipManagement

open BGB.AvoidanceGrounds (Moment Observation)

abbrev officeSource := "hgb.116.1.1.all-partners-manage-by-default"
abbrev ordinarySource := "hgb.116.2.1.ordinary-business"
abbrev extraordinarySource := "hgb.116.2.1.all-partners-resolve-extraordinary-business"
abbrev grantSource := "hgb.116.2.2.grant-procuration-with-managers-consent"
abbrev revokeSource := "hgb.116.2.3.each-eligible-partner-may-revoke-procuration"
abbrev individualSource := "hgb.116.3.1.individual-management-by-default"
abbrev doubtfulSource := "hgb.116.3.2.individual-management-in-case-of-doubt"
abbrev objectionSource := "hgb.116.3.3.timely-manager-objection-blocks-act"
abbrev jointSource := "hgb.116.4.1.all-joint-managers-consent-except-emergency"
abbrev withdrawalSource := "hgb.116.5.1.court-withdrawal-for-important-cause"
abbrev examplesSource := "hgb.116.5.2.serious-breach-or-inability"
abbrev resignationSource := "hgb.116.6.1.resignation-for-important-cause"
abbrev timingSource := "hgb.116.6.2.timely-resignation-and-liability"

inductive Arrangement where
  | statutory | assignedInDoubt | individuallyAssigned | jointlyAssigned | unresolved
  deriving BEq, Repr

structure Office where
  partner : String
  currentlyAssigned : Evidence
  ableToGrantOrParticipate : Evidence
  deriving Repr

structure Governance where
  company : GeneralPartnership.Company
  arrangement : Arrangement
  roster : List Office
  deriving Repr

def Governance.asOf (g : Governance) : Moment := g.company.business.atTime

def Governance.companyId (g : Governance) : String := g.company.business.business.id

def Governance.scope (g : Governance) : Guard :=
  let ids := g.roster.map Office.partner
  let members := g.company.partners.map GeneralPartnership.Partner.id
  .all [g.company.isGeneralPartnership,
    .check "Der maßgebliche Gesellschafterbestand ist in der Prüfung vollständig zugeordnet"
      (ids.length == members.length && ids.eraseDups.length == ids.length && members.all ids.contains)]

def Governance.manager (g : Governance) (o : Office) (source : String) : Guard :=
  match g.arrangement with
  | .statutory => .top
  | .assignedInDoubt | .individuallyAssigned | .jointlyAssigned =>
    .fact "Der Gesellschafter wurde mit der Geschäftsführung betraut" o.currentlyAssigned [source]
  | .unresolved => .fact "Gesellschaftsvertragliche Geschäftsführungsregelung ist ungeklärt" .unknown [source]

def Governance.managerById (g : Governance) (person source : String) : Guard := .all [
  g.scope,
  .any ((g.roster.filter (·.partner == person)).map fun o => g.manager o source)]

def Governance.statutorilyHoldsOffice (g : Governance) (person : String) : Guard := .all [
  match g.arrangement with
  | .statutory => .top
  | .unresolved => .fact "Geltung der gesetzlichen Verteilung der Geschäftsführungsbefugnis ist ungeklärt" .unknown [officeSource]
  | _ => .bottom,
  g.managerById person officeSource]

def Governance.individualOffice (g : Governance) (person : String) : Guard := .all [
  g.managerById person individualSource,
  match g.arrangement with
  | .statutory | .assignedInDoubt | .individuallyAssigned => .top
  | .jointlyAssigned => .bottom
  | .unresolved => .fact "Einzel- oder Gesamtgeschäftsführung steht noch nicht fest" .unknown [individualSource]]

def Governance.individualInDoubt (g : Governance) (person : String) : Guard := .all [
  g.managerById person doubtfulSource,
  .check "Mehreren Gesellschaftern ist die Geschäftsführung ohne geklärte Art der Ausübung übertragen"
    (g.arrangement == .assignedInDoubt),
  .any ((g.roster.filter (·.partner != person)).map fun o => g.manager o doubtfulSource)]

structure Consent where
  subjectId : String
  partner : String
  approvedAt : Observation
  deriving Repr

structure Objection where
  subjectId : String
  partner : String
  received : Observation
  deriving Repr

structure Transaction where
  id : String
  actor : String
  atTime : Moment
  partOfOrdinaryBusiness : Evidence
  consents : List Consent
  consentHistoryComplete : Evidence
  properlyAdoptedResolution : Evidence
  objections : List Objection
  objectionHistoryComplete : Evidence
  delayEndangersCompanyOrProperty : Evidence
  deriving Repr

def Transaction.scope (t : Transaction) (g : Governance) : Guard := .all [
  g.scope,
  .check "Das Geschäftsführungsereignis ist bestimmt und liegt im Prüfzeitraum"
    (!t.id.isEmpty && t.atTime.noLaterThan g.asOf)]

def Transaction.approvedBy (t : Transaction) (person source : String) : Guard :=
  let proven := (t.consents.filter fun c => c.partner == person && c.subjectId == t.id).map fun c =>
    c.approvedAt.seen t.atTime "Der Gesellschafter hat der konkreten Maßnahme bis zur Vornahme zugestimmt" [source]
  if t.consentHistoryComplete == .yes then .any proven
  else .any (proven ++ [.fact "Die für die Prüfung maßgeblichen Zustimmungen sind unvollständig ermittelt" .unknown [source]])

def Transaction.allManagersApprove (t : Transaction) (g : Governance) (source : String) : Guard :=
  .all (g.roster.map fun o => .any [.deny (g.manager o source),t.approvedBy o.partner source])

def Transaction.mustRefrainAfterObjection (t : Transaction) (g : Governance) : Guard := .all [
  t.scope g,
  g.individualOffice t.actor,
  .any (t.objections.map fun o => .all [
    .check "Der Widerspruch stammt von einem anderen Gesellschafter und betrifft dieses Geschäft"
      (o.partner != t.actor && o.subjectId == t.id),
    g.managerById o.partner objectionSource,
    o.received.seen t.atTime "Der Widerspruch ist vor der Vornahme des Geschäfts wirksam" [objectionSource]])]

def Transaction.jointOfficeAllows (t : Transaction) (g : Governance) : Guard := .all [
  t.scope g,
  g.managerById t.actor jointSource,
  .check "Der Gesellschaftsvertrag ordnet gemeinschaftliche Geschäftsführung an" (g.arrangement == .jointlyAssigned),
  .any [t.allManagersApprove g jointSource,
    .fact "Aufschub gefährdet die Gesellschaft oder das Gesellschaftsvermögen"
      t.delayEndangersCompanyOrProperty [jointSource]]]

def Transaction.managementModeAllows (t : Transaction) (g : Governance) : Guard := .any [
  .all [g.individualOffice t.actor,
    .fact "Die für die Prüfung maßgeblichen Widersprüche sind vollständig ermittelt"
      t.objectionHistoryComplete [objectionSource],
    .deny (t.mustRefrainAfterObjection g)],
  t.jointOfficeAllows g]

def Transaction.ordinaryAuthorized (t : Transaction) (g : Governance) : Guard := .all [
  t.scope g,
  .fact "Das Geschäft gehört zum gewöhnlichen Betrieb des konkreten Handelsgewerbes"
    t.partOfOrdinaryBusiness [ordinarySource],
  t.managementModeAllows g]

def Transaction.extraordinaryAuthorized (t : Transaction) (g : Governance) : Guard := .all [
  t.scope g,
  .deny (.fact "Das Geschäft gehört zum gewöhnlichen Betrieb des konkreten Handelsgewerbes"
    t.partOfOrdinaryBusiness [extraordinarySource]),
  .all (g.roster.map fun o => t.approvedBy o.partner extraordinarySource),
  .fact "Ein wirksamer Gesellschafterbeschluss über das außergewöhnliche Geschäft liegt vor"
    t.properlyAdoptedResolution [extraordinarySource],
  t.managementModeAllows g]

def Transaction.mayGrantProcuration (t : Transaction) (g : Governance) : Guard := .all [
  t.scope g,
  g.managerById t.actor grantSource,
  .any [t.allManagersApprove g grantSource,
    .fact "Aufschub der Bestellung gefährdet die Gesellschaft oder das Gesellschaftsvermögen"
      t.delayEndangersCompanyOrProperty [grantSource]]]

def Transaction.mayRevokeProcuration (t : Transaction) (g : Governance) : Guard := .all [
  t.scope g,
  .any ((g.roster.filter (·.partner == t.actor)).map fun o =>
    .fact "Der Gesellschafter darf Prokura erteilen oder bei der Erteilung mitwirken" o.ableToGrantOrParticipate [revokeSource])]

inductive Reduction where
  | entirely | specifiedTasks (tasks : List String)
  deriving Repr

def Reduction.specified : Reduction → Bool
  | .entirely => true
  | .specifiedTasks tasks => !tasks.isEmpty && tasks.all (!·.isEmpty)

structure Withdrawal where
  target : String
  applicants : List String
  extent : Reduction
  courtRuleApplies : Evidence
  applied : Observation
  effectiveOrder : Observation
  grossBreach : Evidence
  unableToManageProperly : Evidence
  anotherImportantCause : Evidence
  extentJustified : Evidence
  deriving Repr

def Withdrawal.statutoryCauseExample (w : Withdrawal) : Guard := .any [
  .fact "Eine grobe Pflichtverletzung trägt die Entziehung" w.grossBreach [examplesSource],
  .fact "Die Person ist zur ordnungsgemäßen Geschäftsführung unfähig" w.unableToManageProperly [examplesSource]]

def Withdrawal.effective (w : Withdrawal) (g : Governance) : Guard :=
  let others := g.roster.filter (·.partner != w.target)
  .all [g.managerById w.target withdrawalSource,
    .fact "Die gesetzliche gerichtliche Entziehungsregel ist für diesen Fall anwendbar" w.courtRuleApplies [withdrawalSource],
    .check "Die übrigen Gesellschafter beantragen die bezeichnete ganze oder teilweise Entziehung"
      (!others.isEmpty && w.extent.specified && w.applicants.eraseDups.length == others.length &&
        others.all (fun o => w.applicants.contains o.partner)),
    w.applied.seen g.asOf "Der Entziehungsantrag wurde gestellt" [withdrawalSource],
    w.effectiveOrder.seen g.asOf "Eine gerichtliche Entziehungsentscheidung ist wirksam" [withdrawalSource],
    PartnershipChallengeProcedure.ordered w.applied w.effectiveOrder withdrawalSource,
    .any [w.statutoryCauseExample,
      .fact "Ein sonstiger wichtiger Grund trägt die Entziehung" w.anotherImportantCause [withdrawalSource]],
    .fact "Der wichtige Grund rechtfertigt den Entzug im bezeichneten Umfang" w.extentJustified [withdrawalSource]]

structure Resignation where
  id : String
  partner : String
  companyId : String
  extent : Reduction
  received : Observation
  importantCause : Evidence
  waiver : Evidence
  arrangementsPossible : Evidence
  importantCauseForIllTiming : Evidence
  damageFromIllTiming : Evidence
  deriving Repr

def Resignation.effective (n : Resignation) (g : Governance) : Guard := .all [
  g.managerById n.partner resignationSource,
  .check "Die Erklärung bezeichnet Gesellschaft und ganze oder teilweise Kündigung"
    (!n.id.isEmpty && n.companyId == g.companyId && n.extent.specified),
  n.received.seen g.asOf "Die Kündigung ist der Gesellschaft wirksam zugegangen" [resignationSource],
  .fact "Ein wichtiger Grund trägt die ganze oder teilweise Kündigung" n.importantCause [resignationSource]]

def Resignation.effectiveDespiteWaiver (n : Resignation) (g : Governance) : Guard := .all [
  n.effective g,
  .fact "Die Person hatte im Voraus auf ihr Kündigungsrecht verzichtet" n.waiver [timingSource]]

def Resignation.permissibleTiming (n : Resignation) (g : Governance) : Guard := .all [
  n.effective g,
  .any [.fact "Die Gesellschaft kann anderweit für die Geschäftsführung sorgen" n.arrangementsPossible [timingSource],
    .fact "Ein wichtiger Grund trägt gerade die Kündigung zur Unzeit" n.importantCauseForIllTiming [timingSource]]]

def Resignation.owesDamages (n : Resignation) (g : Governance) : Guard := .all [
  n.effective g,
  .deny (n.permissibleTiming g),
  .fact "Der Gesellschaft ist gerade durch die unzeitige Kündigung ein Schaden entstanden"
    n.damageFromIllTiming [timingSource]]

end GermanLegalLean.HGB.PartnershipManagement
