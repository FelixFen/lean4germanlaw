import GermanLegalLean.Statutes.BGB.AdultCareTransactionApprovals

namespace GermanLegalLean.BGB.AdultCareBusinessAndContractApprovals

open AdultCareAppointment (Area CaseEvent CaseRef)
open AdultCareDutiesAndWishes (Matter)
open AdultCareTransactionApprovals (ReviewedTransaction fact gap report)
open KinshipAndParentage (Event)

abbrev businessId := "bgb.1852.1.commercial-and-company-approval"
abbrev operationId := "bgb.1852.1.1.disposition-and-commitment-to-acquire-or-dispose"
abbrev enterpriseId := "bgb.1852.1.1.a.commercial-enterprise-acquisition-or-sale"
abbrev interestId := "bgb.1852.1.1.b.company-interest-acquisition-or-sale"
abbrev articlesId := "bgb.1852.1.2.company-agreement-for-commercial-business"
abbrev prokuraId := "bgb.1852.1.3.grant-commercial-power-of-procuration"
abbrev contractsId := "bgb.1853.1.approval-of-contracts-for-recurring-performance"
abbrev durationId := "bgb.1853.1.1.contracts-longer-than-four-years"
abbrev businessLeaseId := "bgb.1853.1.2.operating-business-lease"
abbrev earlyExitId := "bgb.1853.2.no-disadvantage-early-termination-of-number-one"

inductive TransferStage where
  | disposition | commitment | other | unknown | disputed
  deriving Repr

def TransferStage.governed (f : TransferStage) : Guard :=
  match f with
  | .disposition | .commitment => .top
  | .other => .bottom
  | .unknown => gap operationId "Verfügung oder Eingehung der Verpflichtung zu dieser Verfügung ist eingeordnet"
  | .disputed => fact operationId "Der rechtliche Gegenstand der Verfügung oder Verpflichtung ist streitig" .disputed

inductive TransferDirection where
  | acquire | alienate | other | unknown | disputed
  deriving Repr

def TransferDirection.governed (f : TransferDirection) : Guard :=
  match f with
  | .acquire | .alienate => .top
  | .other => .bottom
  | .unknown => gap operationId "Erwerb oder Veräußerung für die betreute Person ist rechtlich bestimmt"
  | .disputed => fact operationId "Die Einordnung als Erwerb oder Veräußerung ist streitig" .disputed

inductive BusinessPosition where
  | enterprise (constitutesAnEnterprise : Evidence)
  | partnershipInterest (conductsBusiness : Evidence)
  | capitalCompanyInterest (conductsBusiness : Evidence)
  | securityPortfolioShare (ordinarySecurityTransaction : Evidence)
  | other | unknown | disputed
  deriving Repr

def BusinessPosition.selected (f : BusinessPosition) : String × Guard :=
  match f with
  | .enterprise qualifies => (enterpriseId, fact enterpriseId "Der geprüfte Gegenstand ist als Erwerbsgeschäft eingeordnet" qualifies)
  | .partnershipInterest active | .capitalCompanyInterest active =>
    (interestId, fact interestId "Die Gesellschaft des tatsächlich betroffenen Anteils betreibt ein Erwerbsgeschäft" active)
  | .securityPortfolioShare classification => (interestId, .all [
    .assumed "Der nach der Gesetzesbegründung abgegrenzte gewöhnliche Handel mit Aktien wird als Wertpapiergeschäft geprüft" true [interestId],
    match classification with
    | .yes => .bottom
    | .disputed => fact interestId "Einordnung als reiner Wertpapierumsatz oder Unternehmensbeteiligung ist streitig" .disputed
    | _ => gap interestId "Einordnung des konkret bezeichneten Geschäfts als Wertpapierumsatz ist geprüft"])
  | .other => (operationId, .bottom)
  | .unknown => (operationId, gap operationId "Erwerbsgeschäft oder betroffener Gesellschaftsanteil ist rechtlich eingeordnet")
  | .disputed => (operationId, fact operationId "Gegenstand des handels- oder gesellschaftsrechtlichen Geschäfts ist streitig" .disputed)

inductive BusinessAction where
  | transfer (stage : TransferStage) (direction : TransferDirection) (object : BusinessPosition)
  | companyAgreement (actualAgreement : Evidence) (purposeToOperateBusiness : Evidence)
  | grantProkura (residentIsBusinessProprietor : Evidence) (expressGrantUnderHgb : Evidence)
  | other | unknown | disputed
  deriving Repr

def BusinessAction.governed (f : BusinessAction) : List String × Guard :=
  match f with
  | .transfer stage direction position =>
    let (source, property) := position.selected
    let sources := if source == operationId then [operationId] else [operationId, source]
    (sources, .all [stage.governed, direction.governed, property])
  | .companyAgreement actual purpose => ([articlesId], .all [
    fact articlesId "Abschluss eines Gesellschaftsvertrags ist Inhalt des geprüften Geschäfts" actual,
    fact articlesId "Der Gesellschaftsvertrag wird zum Betrieb eines Erwerbsgeschäfts eingegangen" purpose])
  | .grantProkura proprietor express => ([prokuraId], .all [
    fact prokuraId "Die betreute Person ist Inhaber des konkret betroffenen Handelsgeschäfts im Sinne von § 48 HGB" proprietor,
    fact prokuraId "Die konkret bezeichnete Erklärung erteilt die Prokura ausdrücklich im Sinne von § 48 HGB" express])
  | .other => ([], .bottom)
  | .unknown => ([], gap businessId "Art des handels- oder gesellschaftsrechtlichen Geschäfts ist festgestellt")
  | .disputed => ([], fact businessId "Art des handels- oder gesellschaftsrechtlichen Geschäfts ist streitig" .disputed)

structure BusinessReview where
  matter : Matter
  transaction : ReviewedTransaction
  position : String
  action : BusinessAction
  relationToThisPosition : Evidence := .unknown
  deriving Repr

def BusinessReview.approvalRequired (f : BusinessReview) : Guard := .all [
  f.transaction.scoped f.matter businessId,
  .check "Erwerbsgeschäft, Beteiligung oder konkrete Erklärung ist genau bezeichnet" !f.position.isEmpty,
  fact businessId "Die wirtschaftliche Position oder Erklärung betrifft genau das geprüfte Geschäft" f.relationToThisPosition,
  f.action.governed.2]

def BusinessReview.findings (f : BusinessReview) : List (Branch String) := [
  report "adult-care-business-approvals" f.transaction.id "required" (businessId :: f.action.governed.1)
    "Das geprüfte Handels- oder Gesellschaftsgeschäft bedarf nach § 1852 der Genehmigung des Betreuungsgerichts."
    f.approvalRequired (f.transaction.event.timeFor f.matter)]

inductive LeaseOperation where
  | commercial | agricultural | forestry | other | unknown | disputed
  deriving Repr

def LeaseOperation.governed (f : LeaseOperation) : Guard :=
  match f with
  | .commercial | .agricultural | .forestry => .top
  | .other => .bottom
  | .unknown => gap businessLeaseId "Der Pachtgegenstand ist als einschlägiger Betrieb eingeordnet"
  | .disputed => fact businessLeaseId "Die rechtliche Einordnung des Pachtgegenstands ist streitig" .disputed

inductive ContractKind where
  | rental
  | lease (operation : LeaseOperation)
  | otherRecurring (residentOwesRecurringPerformance : Evidence)
  | other | unknown | disputed
  deriving Repr

def ContractKind.durationRoute (f : ContractKind) : Guard :=
  match f with
  | .rental | .lease _ => .top
  | .otherRecurring recurring => fact durationId "Der andere Vertrag verpflichtet die betreute Person zu wiederkehrenden Leistungen" recurring
  | .other => .bottom
  | .unknown => gap durationId "Miete, Pacht oder andere Verpflichtung zu wiederkehrender Leistung ist festgestellt"
  | .disputed => fact durationId "Rechtliche Einordnung des Vertrags für die Laufzeitregel ist streitig" .disputed

def ContractKind.operatingLease (f : ContractKind) : Guard :=
  match f with
  | .lease operation => operation.governed
  | .unknown => gap businessLeaseId "Pachtvertrag über einen einschlägigen Betrieb ist festgestellt"
  | .disputed => fact businessLeaseId "Einordnung als Pachtvertrag über einen einschlägigen Betrieb ist streitig" .disputed
  | _ => .bottom

structure TermAssessment where
  context : CaseRef
  transaction : String
  starts : Tick
  fourYearBoundary : Tick
  fourYearBoundaryLegallyEstablished : Evidence := .unknown
  deriving Repr

inductive ContractTerm where
  | fixed (date : TermAssessment) (ends : Tick)
  | additionalPeriodExpected (record : TermAssessment) (intendedBeyondBoundary : Evidence)
  | unknown | disputed
  deriving Repr

def TermAssessment.matches (t : TermAssessment) (m : Matter) (act : ReviewedTransaction) : Guard :=
  if t.context != m.context || t.transaction != act.id then
    gap durationId "Maßgeblicher Beginn und Vierjahresgrenze sind gerade für diesen Vertrag beurteilt"
  else if t.fourYearBoundary ≤ t.starts then
    fact durationId "Der angegebene Ablauf von vier Jahren liegt bei oder vor dem Vertragsbeginn" .disputed
  else fact durationId "Die vierjährige Vergleichsfrist wurde für die konkrete Vertragsgestaltung rechtlich bestimmt"
    t.fourYearBoundaryLegallyEstablished

def ContractTerm.longerThanFourYears (f : ContractTerm) (m : Matter) (act : ReviewedTransaction) : Guard :=
  match f with
  | .fixed date ends =>
    let baseline := date.matches m act
    if baseline.established then
      if ends < date.starts then fact durationId "Das eingetragene Vertragsende liegt vor dem Vertragsbeginn" .disputed
      else .all [baseline, .check "Das maßgebliche Vertragsende liegt nach Ablauf von vier Jahren" (date.fourYearBoundary < ends)]
    else baseline
  | .additionalPeriodExpected date beyond =>
    let baseline := date.matches m act
    if baseline.established then .all [baseline,
      fact durationId "Nach rechtlicher Beurteilung soll das Vertragsverhältnis länger als vier Jahre dauern" beyond]
    else baseline
  | .unknown => gap durationId "Beabsichtigte rechtliche Dauer des Vertragsverhältnisses ist festgestellt"
  | .disputed => fact durationId "Die maßgebliche Dauer des Vertragsverhältnisses ist streitig" .disputed

structure ExitAssessment where
  context : CaseRef
  transaction : String
  residentCanTerminateEarly : Evidence := .unknown
  terminatesWithoutOwnDisadvantage : Evidence := .unknown
  deriving Repr

def ExitAssessment.freeEarlyExit (f : ExitAssessment) (m : Matter) (act : ReviewedTransaction) : Guard :=
  if f.transaction != act.id || f.context != m.context then gap earlyExitId "Kündigungsbefugnis und Nachteile sind für diesen Vertrag beurteilt"
  else .all [fact earlyExitId "Die betreute Person kann das konkrete Vertragsverhältnis vorzeitig kündigen" f.residentCanTerminateEarly,
    fact earlyExitId "Die vorzeitige Kündigung verursacht der betreuten Person keine eigenen Nachteile" f.terminatesWithoutOwnDisadvantage]

structure ContractReview where
  matter : Matter
  transaction : ReviewedTransaction
  kind : ContractKind
  term : ContractTerm := .unknown
  exit : Option ExitAssessment := none
  formationOrCommitmentForThisContract : Evidence := .unknown
  deriving Repr

def ContractReview.scoped (f : ContractReview) : Guard := .all [f.transaction.scoped f.matter contractsId,
  fact contractsId "Der Betreuer schließt für die betreute Person den genau bezeichneten Vertrag" f.formationOrCommitmentForThisContract]

def ContractReview.durationBasis (f : ContractReview) : Guard := .all [f.scoped, f.kind.durationRoute,
  f.term.longerThanFourYears f.matter f.transaction]

def ContractReview.withEarlyExit (f : ContractReview) : Guard :=
  f.exit.map (·.freeEarlyExit f.matter f.transaction) |>.getD
    (gap earlyExitId "Vertraglich belegte Möglichkeit einer vorzeitigen Kündigung ohne eigene Nachteile")

def ContractReview.durationRequirement (f : ContractReview) : Guard := .all [f.durationBasis, .deny f.withEarlyExit]
def ContractReview.earlyExitException (f : ContractReview) : Guard := .all [f.durationBasis, f.withEarlyExit]
def ContractReview.businessLeaseRequirement (f : ContractReview) : Guard := .all [f.scoped, f.kind.operatingLease]
def ContractReview.approvalRequired (f : ContractReview) : Guard := .any [f.durationRequirement, f.businessLeaseRequirement]

def ContractReview.findings (f : ContractReview) : List (Branch String) :=
  let emit := report "adult-care-contract-approvals" f.transaction.id
  let timing := f.transaction.event.timeFor f.matter
  [emit "required" [contractsId] "Der Abschluss dieses Vertrags bedarf nach § 1853 der Genehmigung des Betreuungsgerichts." f.approvalRequired timing,
   emit "due-to-duration" [durationId, earlyExitId] "Der Abschluss dieses langfristigen Vertrags bedarf nach der Laufzeitregel der Genehmigung." f.durationRequirement timing,
   emit "early-exit" [earlyExitId, durationId] "Die vorzeitige Kündigung ohne eigene Nachteile beseitigt das Genehmigungserfordernis nach der Laufzeitregel." f.earlyExitException timing,
   emit "due-to-business-lease" [businessLeaseId] "Für den Pachtvertrag über den bezeichneten Betrieb ist eine gerichtliche Genehmigung erforderlich." f.businessLeaseRequirement timing]

namespace Examples

private def ctx : CaseRef := ⟨"AG U · XVII 154", "Rika Reis", 95⟩
private def court := "Betreuungsgericht U"
private def caretaker := "Noa Öz"
private def area : Area := .ordinary "Vermögens- und Gesellschaftsangelegenheiten"
private def event (id actor recipient subject : String) (time : Tick) : CaseEvent :=
  ⟨ctx.docket, ctx.person, id, actor, recipient, subject, Event.known time, .yes⟩
private def matter (question : String) : Matter :=
  let order : AdultCareAppointment.CourtOrder := {
    context := ctx, court := court, holder := caretaker, reference := "BESTELLUNG U154",
    issued := event "ERLASS U154" court "Akte" "BESTELLUNG U154" 17, appointsThisHolderInThisCase := .yes,
    notice := .ordinary (event "BEKANNTGABE U154" court caretaker "BESTELLUNG U154" 22) }
  let office : AdultCareAppointment.Scope.Facts := {
    order := order, assignments := [⟨area, .yes, .no⟩], completeAssignmentList := .yes,
    effectBasis := .ordinary ⟨{ ctx with asOf := 17 }, court, order.reference, order.issued.eventId, some 62, .yes⟩,
    stillOperativeInThisCase := .yes }
  ⟨office, area, question, "", .yes⟩

private def business (id : String) (action : BusinessAction) : BusinessReview :=
  ⟨matter id, ⟨id, .planned .yes, .yes⟩, "Betrieb K19", action, .yes⟩
private def giftOfEnterprise := business "Unentgeltliche Betriebsübertragung" (.transfer .disposition .acquire (.enterprise .yes))
private def businessPromise := business "Verpflichtung zum Betriebsverkauf" (.transfer .commitment .alienate (.enterprise .yes))
private def privateAssets := { businessPromise with action := .transfer .commitment .alienate (.enterprise .no) }
private def capitalInterest := business "Kauf einer tätigen GmbH-Beteiligung" (.transfer .commitment .acquire (.capitalCompanyInterest .yes))
private def partnership := business "Abtretung des Anteils am tätigen Personengesellschaftsbetrieb" (.transfer .disposition .alienate (.partnershipInterest .yes))
private def inactiveCompany := { capitalInterest with action := .transfer .commitment .acquire (.capitalCompanyInterest .no) }
private def businessActivityOpen := { partnership with action := .transfer .disposition .alienate (.partnershipInterest .unknown) }
private def portfolio := business "Erwerb börsengehandelter Einzelaktien" (.transfer .disposition .acquire (.securityPortfolioShare .yes))
private def company := business "Vertrag zur Gründung des Erwerbsgeschäfts" (.companyAgreement .yes .yes)
private def familyPool := { company with action := .companyAgreement .yes .no }
private def companyPurposeOpen := { company with action := .companyAgreement .yes .unknown }
private def prokura := business "Ausdrückliche Prokura für das zugeordnete Handelsgeschäft" (.grantProkura .yes .yes)
private def ambiguousGrant := { prokura with action := .grantProkura .yes .unknown }
private def generalAuthority := { prokura with action := .grantProkura .yes .no }
private def prokuraOfOther := { prokura with action := .grantProkura .no .yes }

private def contract (id : String) (kind : ContractKind) :=
  let start := 100
  let fourYearBoundary := 500
  let m := matter id
  let tx : ReviewedTransaction := ⟨id, .planned .yes, .yes⟩
  let timeline : TermAssessment := ⟨ctx,id,start,fourYearBoundary,.yes⟩
  (m, tx, kind, timeline)
private def housingLease := contract "Mietvertrag M4" .rental
private def longRental : ContractReview :=
  let (m, t, kind, term) := housingLease
  ⟨m, t, kind, .fixed term 501, some ⟨ctx,t.id,.no,.unknown⟩, .yes⟩
private def exactFourYears : ContractReview := { longRental with term := .fixed housingLease.2.2.2 500 }
private def indefiniteSet : ContractReview := { longRental with term := .additionalPeriodExpected housingLease.2.2.2 .yes }
private def durationOpen : ContractReview := { longRental with term := .unknown }
private def incoherentDates : ContractReview := { longRental with term := .fixed { housingLease.2.2.2 with fourYearBoundary := 91 } 501 }
private def dateForOtherContract : ContractReview := { longRental with term := .fixed { housingLease.2.2.2 with transaction := "Mietvertrag N18" } 800 }
private def freeExit (f : ContractReview) := some (⟨ctx,f.transaction.id,.yes,.yes⟩ : ExitAssessment)
private def withoutPenalty : ContractReview := { longRental with exit := freeExit longRental }
private def withPenalty : ContractReview := { longRental with exit := some ⟨ctx,longRental.transaction.id,.yes,.no⟩ }
private def unknownConsequence : ContractReview := { longRental with exit := some ⟨ctx,longRental.transaction.id,.yes,.unknown⟩ }
private def unrelatedExit : ContractReview := { longRental with exit := some ⟨ctx,"Vertrag D93",.yes,.yes⟩ }
private def longRecurring := { longRental with kind := .otherRecurring .yes }
private def noRecurringObligation := { longRental with kind := .otherRecurring .no }

private def lease (id : String) (kind : LeaseOperation) (ends : Tick) : ContractReview :=
  let (m, t, typ, terms) := contract id (.lease kind)
  ⟨m,t,typ,.fixed terms ends,some ⟨ctx,t.id,.yes,.yes⟩,.yes⟩
private def commercial := lease "Pacht Gewerbebetrieb P92" .commercial 600
private def forestry := lease "Kurzpacht Forstbetrieb F84" .forestry 130
private def agriculture := lease "Pacht Landwirtschaft L15" .agricultural 200
private def simplePacht := lease "Pacht unbebauter Stellfläche P12" .other 200
private def unresolvedOperation := lease "Pacht Betriebseinheit G11" .unknown 200

private def yes (g : Guard) : Prop := g.established = true
private def no (g : Guard) : Prop := g.established false = true
private def openBy (g : Guard) : Prop := g.established = false ∧ g.established false = false
private instance (g : Guard) : Decidable (yes g) := inferInstanceAs (Decidable (g.established = true))
private instance (g : Guard) : Decidable (no g) := inferInstanceAs (Decidable (g.established false = true))
private instance (g : Guard) : Decidable (openBy g) := inferInstanceAs (Decidable (g.established = false ∧ g.established false = false))

theorem transfer_of_operating_company_is_distinct_from_ordinary_securities :
    yes giftOfEnterprise.approvalRequired ∧ yes businessPromise.approvalRequired ∧ no privateAssets.approvalRequired ∧
    yes capitalInterest.approvalRequired ∧ yes partnership.approvalRequired ∧ no inactiveCompany.approvalRequired ∧
    openBy businessActivityOpen.approvalRequired ∧ no portfolio.approvalRequired := by decide

theorem company_purpose_and_express_prokura_are_different_requirements :
    yes company.approvalRequired ∧ no familyPool.approvalRequired ∧ openBy companyPurposeOpen.approvalRequired ∧
    yes prokura.approvalRequired ∧ openBy ambiguousGrant.approvalRequired ∧ no generalAuthority.approvalRequired ∧ no prokuraOfOther.approvalRequired := by decide

theorem precise_contract_boundary_is_inclusive_only_for_the_refusal_of_duration_trigger :
    yes longRental.approvalRequired ∧ no exactFourYears.approvalRequired ∧ yes indefiniteSet.approvalRequired ∧
    openBy durationOpen.approvalRequired ∧ openBy incoherentDates.approvalRequired ∧ openBy dateForOtherContract.approvalRequired ∧
    yes longRecurring.approvalRequired ∧ no noRecurringObligation.approvalRequired := by decide

theorem early_cancellation_requires_no_own_disadvantage_and_only_exempts_number_one :
    yes withoutPenalty.earlyExitException ∧ no withoutPenalty.approvalRequired ∧ yes withPenalty.approvalRequired ∧
    openBy unknownConsequence.approvalRequired ∧ openBy unrelatedExit.approvalRequired ∧ yes commercial.earlyExitException ∧
    yes commercial.businessLeaseRequirement ∧ yes commercial.approvalRequired ∧ yes forestry.approvalRequired ∧
    yes agriculture.approvalRequired ∧ no simplePacht.approvalRequired ∧ openBy unresolvedOperation.approvalRequired := by decide

private def row (id description : String) (findings : List (Branch String)) : PackageCase :=
  ⟨"GENEHMIGUNG-GEWERBE-" ++ id, description, findings, some ctx.asOf, [], []⟩

def cases : List PackageCase := [
  row "ENTERPRISE-GIFT" "Die betreute Person erwirbt einen vollständigen Gewerbebetrieb unentgeltlich durch eine übertragende Verfügung." giftOfEnterprise.findings,
  row "COMMITMENT-TO-SELL-ENTERPRISE" "Der Vertrag verpflichtet die betreute Person zur Veräußerung eines Erwerbsgeschäfts." businessPromise.findings,
  row "NON-BUSINESS-ASSET-SALE" "Die Verpflichtung hat die Veräußerung eines privaten Gegenstands zum Inhalt." privateAssets.findings,
  row "ACQUIRE-ACTIVE-CAPITAL-COMPANY-INTEREST" "Die betreute Person verpflichtet sich zum Erwerb eines Anteils an einer wirtschaftlich tätigen GmbH." capitalInterest.findings,
  row "TRANSFER-ACTIVE-PARTNERSHIP-INTEREST" "Der Betreuer veräußert den Anteil an einer Personengesellschaft, die ein Erwerbsgeschäft betreibt." partnership.findings,
  row "INACTIVE-COMPANY" "Für die betroffene Kapitalgesellschaft ist der Betrieb eines Erwerbsgeschäfts ausdrücklich ausgeschlossen." inactiveCompany.findings,
  row "COMPANY-ACTIVITY-OPEN" "Ob die zugehörige Personengesellschaft ein Erwerbsgeschäft betreibt, ist offen." businessActivityOpen.findings,
  row "ORDINARY-PORTFOLIO-SHARE" "Das Geschäft wurde als gewöhnlicher Erwerb börsengehandelter Aktien eingeordnet. Der Wertpapierbezug wird im Auslegungsprofil nach der Gesetzesbegründung berücksichtigt." portfolio.findings,
  row "COMPANY-AGREEMENT-TO-OPERATE-BUSINESS" "Der Betreuer schließt einen Gesellschaftsvertrag zum Betrieb einer Werkstatt." company.findings,
  row "AGREEMENT-FOR-NONCOMMERCIAL-PURPOSE" "Die Parteien gründen einen als außerhalb des Erwerbsgeschäfts eingeordneten Familienzusammenschluss." familyPool.findings,
  row "COMPANY-PURPOSE-OPEN" "Ob der Vertrag dem Betrieb eines Erwerbsgeschäfts dient, ist offen." companyPurposeOpen.findings,
  row "PROKURA-EXPRESS-GRANT" "Der Betreuer erteilt für die betreute Inhaberin des Handelsgeschäfts ausdrücklich Prokura." prokura.findings,
  row "PROKURA-CLASSIFICATION-OPEN" "Ob die konkret zugeordnete Erklärung ausdrücklich Prokura erteilt hat, ist offen." ambiguousGrant.findings,
  row "GENERAL-AUTHORITY-ONLY" "Die Erklärung erteilt eine gewöhnliche Vollmacht. Eine ausdrückliche Prokura ist ausgeschlossen." generalAuthority.findings,
  row "PROKURA-OTHER-OWNER" "Die betreute Person ist nicht Inhaberin des betroffenen Handelsgeschäfts." prokuraOfOther.findings,
  row "LONG-RENTAL-CONTRACT" "Das festgelegte Vertragsende liegt einen Fallzeitpunkt nach der rechtlich bestimmten Vierjahresgrenze. Ein nachteilsfreies vorzeitiges Kündigungsrecht ist ausgeschlossen." longRental.findings,
  row "RENTAL-EXACTLY-FOUR-YEARS" "Das vereinbarte Vertragsende fällt genau auf die rechtlich bestimmte Vierjahresgrenze." exactFourYears.findings,
  row "INDEFINITE-INTENDED-BEYOND-FOUR-YEARS" "Für den unbefristeten Vertrag ist eine rechtlich zugeordnete Soll-Dauer über die Vierjahresgrenze hinaus belegt." indefiniteSet.findings,
  row "RENTAL-DURATION-OPEN" "Die maßgebliche Vertragsdauer ist offen." durationOpen.findings,
  row "TERM-DATES-INCONSISTENT" "Der als bestätigt eingegebene Ablauf von vier Jahren liegt vor dem Vertragsbeginn." incoherentDates.findings,
  row "TERM-DATES-BELONG-TO-OTHER-LEASE" "Die vorgelegten Fristdaten gehören zu einem anderen Vertrag." dateForOtherContract.findings,
  row "OTHER-LONG-RECURRING-OBLIGATION" "Ein länger als vier Jahre geplanter Vertrag verpflichtet die betreute Person zu wiederkehrenden Leistungen." longRecurring.findings,
  row "OTHER-AGREEMENT-WITHOUT-RECURRING-DUTY" "Der sonstige Vertrag hat für die betreute Person keine wiederkehrende Leistungspflicht zum Gegenstand." noRecurringObligation.findings,
  row "EARLY-EXIT-WITHOUT-OWN-DISADVANTAGE" "Die betreute Person kann das langfristige Mietverhältnis ohne rechtlich erhebliche eigene Nachteile vorzeitig kündigen." withoutPenalty.findings,
  row "EARLY-EXIT-WITH-CONTRACTUAL-PENALTY" "Bei vorzeitiger Kündigung des Mietverhältnisses wurde ein eigener Nachteil der betreuten Person festgestellt." withPenalty.findings,
  row "EARLY-EXIT-CONSEQUENCES-OPEN" "Eine vorzeitige Kündigung ist möglich. Ob sie zu eigenen Nachteilen führt, ist offen." unknownConsequence.findings,
  row "EARLY-EXIT-FOR-OTHER-CONTRACT" "Die Kündigungsklausel gehört nach den Akten zu einem anderen Mietvertrag." unrelatedExit.findings,
  row "LONG-COMMERCIAL-LEASE-WITH-FREE-EXIT" "Ein langfristiger Pachtvertrag betrifft einen Gewerbebetrieb. Die betreute Person kann den Vertrag ohne eigene Nachteile vorzeitig kündigen." commercial.findings,
  row "SHORT-FORESTRY-LEASE" "Der Pachtvertrag über einen Forstbetrieb endet vor der Vierjahresgrenze." forestry.findings,
  row "AGRICULTURAL-LEASE" "Gegenstand des kurzfristigen Pachtvertrags ist ein landwirtschaftlicher Betrieb." agriculture.findings,
  row "SHORT-PACHT-WITHOUT-BUSINESS" "Eine kurzfristig gepachtete Stellfläche ist kein gewerblicher, land- oder forstwirtschaftlicher Betrieb." simplePacht.findings,
  row "PACHT-OPERATING-BUSINESS-OPEN" "Der kurzfristige Pachtvertrag betrifft möglicherweise einen der gesetzlich genannten Betriebe." unresolvedOperation.findings]

end Examples

def package : Package := ⟨"adult-care-business-and-contract-approvals", "Handels- und Gesellschaftsgeschäfte und Dauerschuldverhältnisse nach §§ 1852–1853 BGB", Examples.cases⟩

end GermanLegalLean.BGB.AdultCareBusinessAndContractApprovals
