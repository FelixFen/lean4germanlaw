import GermanLegalLean.Statutes.BGB.LoanBrokerageAdvice
import GermanLegalLean.Statutes.BGB.Form
import GermanLegalLean.Statutes.BGB.ConsumerLoanContractForm

namespace GermanLegalLean.BGB.LoanBrokerageContractForm

open LoanBrokerageScope
open LoanBrokerageInformation (Delivery CommissionNotice MortgageNotice)
open LoanBrokerageAdvice (Advice PreliminaryDetails)
open ConsumerLoanContractForm (Selection)
open Obligations (Datum)

abbrev formSource := "bgb.655b.1.1.consumer-brokerage-requires-text-form"
abbrev separationSource := "bgb.655b.1.2.separation-from-application-for-financing"
abbrev checkboxSource := "bgb.655b.1.3.corresponding-checkbox-protection"
abbrev contentsSource := "bgb.655b.1.4.actual-communication-of-contract-contents-in-text-form"
abbrev voidSource := "bgb.655b.2.1.void-for-specified-form-separation-and-precontract-defects"

def contractConcluded (c : Case) (source : String) : Guard := .all [
  c.consumerContract source,
  c.chronology.brokerageConcluded.seen c.chronology.asOf source "Abschluss des konkret untersuchten Vermittlungsvertrages"]

structure TextEvidence where
  ref : Reference
  agreementAsRecorded : Form.Facts
  belongsToTwoContractingParties : Evidence := .unknown
  deriving Repr

def TextEvidence.satisfied (f : TextEvidence) (c : Case) : Guard :=
  if f.ref != c.ref then gap formSource "Textformakte für genau diesen Vermittlungsvertrag"
  else .all [
    .check "Textformakte erfasst die Erklärungen beider Seiten des Vermittlungsvertrags"
      f.agreementAsRecorded.declarations.isContract,
    fact formSource "Formfeststellungen gehören zu den Erklärungen beider konkreter Vertragsparteien"
      f.belongsToTwoContractingParties,
    Form.textForm f.agreementAsRecorded]

structure Separation where
  ref : Reference
  brokerageDocument : String
  financingRequest : String
  combinedWithFinancingRequest : Evidence := .unknown
  deriving Repr

def Separation.satisfied (s : Separation) (c : Case) : Guard :=
  if s.ref != c.ref then gap separationSource "Vermittlungsvertrag und Darlehensantrag gerade dieses Vorgangs"
  else .all [
    .check "Vermittlungsunterlage und zu prüfender Finanzierungsvorgang sind bezeichnet"
      (!s.brokerageDocument.isEmpty && !s.financingRequest.isEmpty),
    if s.brokerageDocument == s.financingRequest then
      if s.combinedWithFinancingRequest == .no then
        fact separationSource "Zwei behauptete getrennte Unterlagen tragen die Kennung derselben Urkunde" .disputed
      else fact separationSource "Vermittlungsvertrag ist mit der angeführten Antragstellung verbunden" .no
    else .deny (fact separationSource "Vermittlungsvertrag ist mit dem Antrag auf diese Finanzierung verbunden"
      s.combinedWithFinancingRequest)]

structure CheckboxEvidence where
  ref : Reference
  statement : Event
  instruction : Event
  selection : Selection
  aboutContentAndEssence : Evidence := .unknown
  noticeBeforeStatementAtSharedMarker : Evidence := .unknown
  clearlyTheBorrowersOwnDeclaration : Evidence := .unknown
  deriving Repr

def CheckboxEvidence.bound (f : CheckboxEvidence) (c : Case) : Guard := .all [
  c.general,c.principal.isConsumer c.ref checkboxSource,
  .check "Erklärung der Verbraucherseite betrifft gerade den geprüften Vermittlungsvertrag" (f.ref == c.ref),
  f.statement.seen c.chronology.asOf checkboxSource "Abgabe der abgeprüften Erklärung des Verbrauchers",
  fact checkboxSource "Die Erklärung ist dem Verbraucher in der Funktion als konkreter Auftraggeber zuzurechnen"
    f.clearlyTheBorrowersOwnDeclaration]

def CheckboxEvidence.sufficient (f : CheckboxEvidence) (c : Case) : Guard := .all [
  f.bound c,
  match f.selection with
  | .preselected only =>
    if only == .yes then fact checkboxSource "Die voreingestellte Auswahl genügt in dieser Erklärung zum Abschluss" .no
    else fact checkboxSource "Eine eigenständige wirksame Zustimmung zum konkreten Vertragsinhalt ist festzustellen"
      (if only == .disputed then .disputed else .unknown)
  | .active clear => .all [
    f.instruction.seen c.chronology.asOf checkboxSource "Belegter Hinweis über die markierte Zustimmung",
    Event.consistent [f.instruction,f.statement] checkboxSource,
    f.instruction.before f.statement checkboxSource "Hinweis über Inhalt und Wesensgehalt ging der Erklärung voraus"
      f.noticeBeforeStatementAtSharedMarker,
    fact checkboxSource "Die Angabe beschreibt Inhalt und Wesensgehalt des zu markierenden Punkts" f.aboutContentAndEssence,
    fact checkboxSource "Willen zur vereinbarten Rechtsfolge hat der Verbraucher eindeutig und unmissverständlich selbst erklärt" clear]
  | .withoutCheckbox => .top
  | .unknown => gap checkboxSource "Der vereinbarten Leistung zugeordnetes Zustimmungsverfahren"
  | .disputed => fact checkboxSource "Erklärung über ein Kästchen und ihre Zuordnung sind streitig" .disputed]

structure ContentsDelivery where
  communication : Delivery
  text : Form.DeclarationFacts
  exactContentsOfThisContract : Evidence := .unknown
  deriving Repr

def ContentsDelivery.satisfied (d : ContentsDelivery) (c : Case) : Guard := .all [
  contractConcluded c contentsSource,
  d.communication.bound c contentsSource,
  Form.textForm {declarations := .single d.text},
  fact contentsSource "Der mitgeteilte Text enthält den Inhalt gerade des konkret geschlossenen Vermittlungsvertrags"
    d.exactContentsOfThisContract]

inductive Section18Duty where
  | notDueForThisBrokerage (legalAbsenceAtConclusion : Evidence)
  | dueForThisAdvice (a : Advice) (details : Datum (Option PreliminaryDetails))
      (requiredBeforeTheBrokerageAgreement : Evidence)
  | unknown | disputed
  deriving Repr

def Section18Duty.satisfiedWhenApplicable (d : Section18Duty) (c : Case) : Guard :=
  match d with
  | .notDueForThisBrokerage verified =>
    fact voidSource "Eine vor diesem Vermittlungsabschluss fällige Unterrichtung zu Beratungsleistungen ist nachweislich nicht vorgeschrieben"
      (if verified == .no then .unknown else verified)
  | .dueForThisAdvice a evidence due =>
    let prerequisite := Guard.all [a.scope c,
      fact voidSource "Die Unterrichtung nach Art. 247 § 18 war für diese konkrete Beratung schon vor diesem Abschluss zu leisten" due]
    if !prerequisite.established then
      .any [prerequisite,gap voidSource "Ob gerade dieser Vermittlungsabschluss die erfasste fällige Beratungsunterrichtung voraussetzt"]
    else .all [prerequisite,
      evidence.checked "Beleg der erforderlichen Unterrichtung zu Beratungsleistungen" [voidSource] fun
        | none => fact voidSource "Erforderliche Beratungshinweise wurden vor dem Vermittlungsabschluss erteilt" .no
        | some notice => .all [notice.beforeAdvice a c,
          notice.communication.before c c.chronology.brokerageConcluded voidSource]]
  | .unknown => gap voidSource "Ob und wie vor Vertragsschluss über Beratungsleistungen nach § 18 zu unterrichten war"
  | .disputed => fact voidSource "Unterrichtungspflicht nach Art. 247 § 18 beim Abschluss ist streitig" .disputed

structure Conditions where
  written : Datum TextEvidence
  separation : Datum Separation
  ordinaryNotice : Datum (Option CommissionNotice)
  mortgageNotice : Datum (Option MortgageNotice)
  adviceNotice : Section18Duty
  deriving Repr

def Conditions.commissionInformation (f : Conditions) (c : Case) : Guard :=
  f.ordinaryNotice.checked "Nachgewiesener Informationsvorgang für die Vermittlung nach Art. 247 § 13 Abs. 2" [voidSource] fun
    | none => fact voidSource "Vorvertragliche Unterrichtung nach Art. 247 § 13 Abs. 2 ist nachgewiesen" .no
    | some n => n.complete c

def Conditions.mortgageInformation (f : Conditions) (c : Case) : Guard :=
  f.mortgageNotice.checked "Zusatzunterrichtung der einschlägigen Immobilienvermittlung nach Art. 247 § 13b Abs. 1" [voidSource] fun
    | none => fact voidSource "Vorgeschriebene zusätzliche Unterrichtung der Immobilienvermittlung ist nachgewiesen" .no
    | some n => f.ordinaryNotice.checked "Zum selben Informationsvorgang gehörige §-13-Unterrichtung" [voidSource] fun
      | none => fact voidSource "Zur Zusatzinformation gehört die §-13-Unterrichtung" .no
      | some base => n.complete base c

def Conditions.textForm (f : Conditions) (c : Case) : Guard :=
  f.written.checked "Eigenständige Formakte beider Parteien des Vermittlungsvertrags" [formSource] (·.satisfied c)

def Conditions.keptApart (f : Conditions) (c : Case) : Guard :=
  f.separation.checked "Zuordnung von Vermittlungsvertrag und Finanzierungsantrag" [separationSource] (·.satisfied c)

def Conditions.void (f : Conditions) (c : Case) : Guard := .all [
  contractConcluded c voidSource,.any [
    .deny (f.textForm c),.deny (f.keptApart c),.deny (f.commissionInformation c),
    .all [c.immovable,.deny (f.mortgageInformation c)],
    .deny (f.adviceNotice.satisfiedWhenApplicable c)]]

end GermanLegalLean.BGB.LoanBrokerageContractForm
