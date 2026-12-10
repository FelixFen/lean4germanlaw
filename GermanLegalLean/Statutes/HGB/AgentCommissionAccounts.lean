import GermanLegalLean.Statutes.HGB.AgentCommissionAccrual

namespace GermanLegalLean.HGB.AgentCommissionAccounts

open BGB.AvoidanceGrounds (Observation)
open BGB.Deadlines (Date)

abbrev monthlySource := "hgb.87c.1.1.monthly-account"
abbrev extensionSource := "hgb.87c.1.1.quarterly-maximum"
abbrev deadlineSource := "hgb.87c.1.2.prompt-and-outer-limit"
abbrev extractSource := "hgb.87c.2.1.book-extract"
abbrev disclosureSource := "hgb.87c.3.1.material-information"
abbrev examSource := "hgb.87c.4.1.inspection-grounds"
abbrev choiceSource := "hgb.87c.4.1.inspection-choice"
abbrev recordsSource := "hgb.87c.4.1.necessary-records"
abbrev protectionSource := "hgb.87c.5.1.mandatory-rights"

inductive Interval where
  | monthlyDefault | agreed (months : Nat) | unknown
  deriving Repr

inductive Transaction where
  | commissionable | potentiallyCommissionable | clearlyOutside | unknown
  deriving Repr

structure Materiality where
  entitlement : Evidence
  maturity : Evidence
  amount : Evidence
  deriving Repr

structure InspectionGrounds where
  extractRefused : Evidence
  /-- Die Zweifel sind nach den Einzelfallfeststellungen objektiv begründet. -/
  accountsIncorrect : Evidence
  accountsIncomplete : Evidence
  extractIncorrect : Evidence
  extractIncomplete : Evidence
  deriving Repr

inductive PrincipalChoice where
  | agent | qualifiedExpert | undecided
  deriving Repr

inductive Inspector where
  | agent | auditor | swornBookExpert | other | unknown
  deriving Repr

inductive RecordKind where
  | commercialBook | otherDocument | outside | unknown
  deriving Repr

inductive Term where
  | excludeProtectedRight | limitProtectedRight | preserveRights | otherSubject | unknown
  deriving Repr

structure Review where
  assessment : CompanyRegister.Assessment
  agencyRelationship : Evidence
  commissionForPeriod : Evidence
  interval : Interval
  /-- Länge des zur Beurteilung vorgelegten regulären Turnus in Monaten. -/
  proposedInterval : Nat
  periodEnd : Option Date
  statement : Observation
  withoutCulpableDelay : Evidence
  /-- Abrechnung ist erteilt oder die Voraussetzungen, sie zu verlangen, liegen vor. -/
  accountingStageReached : Evidence
  transaction : Transaction
  materiality : Materiality
  grounds : InspectionGrounds
  principalChoice : PrincipalChoice
  inspector : Inspector
  designatedByAgent : Evidence
  recordKind : RecordKind
  recordNecessaryToVerify : Evidence
  term : Term
  deriving Repr

def Review.scope (r : Review) (source : String) : Guard := .all [
  r.assessment.scope source,
  .fact "Das zu prüfende Handelsvertreterverhältnis steht fest" r.agencyRelationship [source]]

def Review.monthlyDuty (r : Review) : Guard := .all [
  r.scope monthlySource,
  .fact "Die Abrechnung betrifft dem Vertreter zustehende Provision" r.commissionForPeriod [monthlySource],
  match r.interval with
  | .monthlyDefault | .agreed 1 => .check "Es wird über einen Monat abgerechnet" (r.proposedInterval == 1)
  | .agreed _ => .bottom
  | .unknown => .fact "Die vereinbarte Abrechnungsperiode ist ungeklärt" .unknown [monthlySource]]

def Review.permittedExtension (r : Review) : Guard := .all [
  r.scope extensionSource,
  match r.interval with
  | .agreed n => .check "Vereinbart ist der geprüfte Turnus von über einem bis höchstens drei Monaten"
      (n > 1 && n ≤ 3 && n == r.proposedInterval)
  | .monthlyDefault => .bottom
  | .unknown => .fact "Eine Verlängerungsvereinbarung ist ungeklärt" .unknown [extensionSource]]

def Review.outerDeadline (r : Review) : Option Date :=
  r.periodEnd.map (fun d => AgentCommissionAccrual.monthEnd d 1)

def Review.timelyStatement (r : Review) : Guard := .all [
  r.scope deadlineSource,
  .fact "Die Abrechnung betrifft dem Vertreter zustehende Provision" r.commissionForPeriod [deadlineSource],
  r.statement.seen r.assessment.asOf "Die vollständige Abrechnung für die Periode wurde erteilt" [deadlineSource],
  .fact "Die Abrechnung wurde ohne schuldhaftes Zögern erteilt" r.withoutCulpableDelay [deadlineSource],
  match r.periodEnd, r.statement.when?, r.outerDeadline with
  | some last, some actual, some deadline =>
    .check "Die Abrechnung liegt zwischen Periodenende und Ende des folgenden Kalendermonats"
      ((compare last actual.day).isLE && (compare actual.day deadline).isLE)
  | _, _, _ => .fact "Periodenende oder tatsächlicher Abrechnungstag ist ungeklärt" .unknown [deadlineSource]]

/-- Einzelgeschäft im verlangten Auszug. Vollständigkeit verlangt die Aufnahme jedes
    provisionsrelevanten Geschäfts des Abrechnungszeitraums. -/
def Review.extractMustInclude (r : Review) : Guard := .all [
  r.scope extractSource,
  .fact "Die Abrechnung für den betreffenden Zeitraum ist erteilt oder kann verlangt werden"
    r.accountingStageReached [extractSource],
  match r.transaction with
  | .commissionable | .potentiallyCommissionable => .top
  | .clearlyOutside => .bottom
  | .unknown => .fact "Die mögliche Provisionsrelevanz des bezeichneten Geschäfts ist ungeklärt" .unknown [extractSource]]

def Review.informationRight (r : Review) : Guard := .all [
  r.scope disclosureSource,
  .any [
    .fact "Umstand ist für den Provisionsanspruch wesentlich" r.materiality.entitlement [disclosureSource],
    .fact "Umstand ist für die Fälligkeit wesentlich" r.materiality.maturity [disclosureSource],
    .fact "Umstand ist für die Berechnung wesentlich" r.materiality.amount [disclosureSource]]]

def Review.inspectionRight (r : Review) : Guard := .all [
  r.scope examSource,
  .any [
    .fact "Der verlangte Buchauszug wurde verweigert" r.grounds.extractRefused [examSource],
    .fact "Begründete Zweifel an der Richtigkeit der Abrechnung" r.grounds.accountsIncorrect [examSource],
    .fact "Begründete Zweifel an der Vollständigkeit der Abrechnung" r.grounds.accountsIncomplete [examSource],
    .fact "Begründete Zweifel an der Richtigkeit des Buchauszugs" r.grounds.extractIncorrect [examSource],
    .fact "Begründete Zweifel an der Vollständigkeit des Buchauszugs" r.grounds.extractIncomplete [examSource]]]

def Review.permittedInspector (r : Review) : Guard := .all [
  r.inspectionRight,
  match r.principalChoice, r.inspector with
  | .agent, .agent => .top
  | .qualifiedExpert, .auditor | .qualifiedExpert, .swornBookExpert =>
    .fact "Der Handelsvertreter hat diese qualifizierte Person bestimmt" r.designatedByAgent [choiceSource]
  | .undecided, _ | _, .unknown =>
    .fact "Der Einsichtsweg oder die konkrete Person ist noch offen" .unknown [choiceSource]
  | _, _ => .bottom]

def Review.recordWithinInspection (r : Review) : Guard := .all [
  r.inspectionRight,
  match r.recordKind with
  | .commercialBook | .otherDocument => .top
  | .outside => .bottom
  | .unknown => .fact "Einordnung als Geschäftsbuch oder sonstige Urkunde ist ungeklärt" .unknown [recordsSource],
  .fact "Einsicht in die konkrete Unterlage ist zur Feststellung der Richtigkeit oder Vollständigkeit der Abrechnung oder des Auszugs erforderlich"
    r.recordNecessaryToVerify [recordsSource]]

def Review.ineffectiveRestriction (r : Review) : Guard := .all [
  r.scope protectionSource,
  match r.term with
  | .excludeProtectedRight | .limitProtectedRight => .top
  | .preserveRights | .otherSubject => .bottom
  | .unknown => .fact "Reichweite der Vertragsklausel für ein gesetzliches Kontrollrecht ist ungeklärt" .unknown [protectionSource]]

end GermanLegalLean.HGB.AgentCommissionAccounts
