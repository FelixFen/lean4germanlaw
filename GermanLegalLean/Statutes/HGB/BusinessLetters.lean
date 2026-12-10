import GermanLegalLean.Statutes.HGB.LegalEntityRegistration
import GermanLegalLean.Statutes.HGB.CommercialFirm
import GermanLegalLean.Statutes.HGB.CommercialRegisterCoercion

namespace GermanLegalLean.HGB.BusinessLetters

open BGB.AvoidanceGrounds (Moment Observation)

abbrev dutySource := "hgb.37a.1.1.mandatory-details-on-addressed-business-letters"
abbrev formSource := "hgb.37a.2.1.exempt-routine-forms-in-existing-relationship"
abbrev orderSource := "hgb.37a.3.1.order-forms-are-business-letters"
abbrev noExceptionSource := "hgb.37a.3.2.order-forms-never-get-the-form-exception"
abbrev coercionSource := "hgb.37a.4.1.register-court-enforces-letter-duty"
abbrev capSource := "hgb.37a.4.2.apply-individual-coercive-payment-cap"

inductive Sender where
  | individual (firm : CommercialFirm.Assessment)
  | legalEntity (entity : LegalEntityRegistration.Entity)
  deriving Repr

def Sender.name : Sender → String
  | .individual firm => firm.name
  | .legalEntity entity => entity.firm

def Sender.id : Sender → String
  | .individual firm => firm.operation.business.operator
  | .legalEntity entity => entity.id

def Sender.eligibleAt (sender : Sender) (whenSent : Moment) : Guard :=
  match sender with
  | .individual firm => ({ firm with operation := { firm.operation with atTime := whenSent } }).isFirm
  | .legalEntity entity => ({ entity with assessment := { entity.assessment with asOf := whenSent } }).lettersApply

inductive LetterKind where
  | correspondence | reportOrNotification | orderForm | other | unresolved
  deriving BEq, Repr

inductive Medium where
  | paper | email | fax | otherText | oral
  deriving BEq, Repr

structure MandatoryDetails where
  firm : String
  designation : String
  place : String
  court : String
  registerNumber : String
  deriving BEq, Repr

structure Letter where
  assessment : CompanyRegister.Assessment
  sender : Sender
  id : String
  recipient : String
  kind : LetterKind
  medium : Medium
  sent : Observation
  externalBusinessCommunication : Evidence
  existingBusinessRelationship : Evidence
  customaryForm : Evidence
  onlySpecificDetailsAdded : Evidence
  details : MandatoryDetails
  deriving Repr

def Letter.addressedText (l : Letter) (source : String) : Guard := .all [
  l.assessment.scope source,
  .check "Das Schreiben und seine geschäftlichen Empfänger sind bezeichnet, und die Mitteilung liegt als Text vor"
    (!l.id.isEmpty && !l.recipient.isEmpty && l.medium != .oral),
  l.sent.seen l.assessment.asOf "Das Schreiben ist im maßgeblichen Zeitraum versandt worden" [source],
  (match l.sent.when? with
   | some whenSent => l.sender.eligibleAt whenSent
   | none => .fact "Eigenschaft des Absenders zum Zeitpunkt des Versands ist ungeklärt" .unknown [source]),
  .fact "Das Schreiben gehört zum externen Geschäftsverkehr" l.externalBusinessCommunication [source]]

def Letter.businessLetter (l : Letter) : Guard := .all [
  l.addressedText dutySource,
  match l.kind with
  | .correspondence | .reportOrNotification | .orderForm => .top
  | .other => .bottom
  | .unresolved => .fact "Funktion der Korrespondenz als Geschäftsbrief ist ungeklärt" .unknown [dutySource]]

def Letter.orderForm (l : Letter) : Guard := .all [
  l.addressedText orderSource,
  .check "Das Schreiben ist ein Bestellschein" (l.kind == .orderForm)]

def Letter.routineFormConditions (l : Letter) (source : String) : Guard := .all [
  .fact "Die Mitteilung erfolgt im Rahmen einer bereits bestehenden Geschäftsverbindung"
    l.existingBusinessRelationship [source],
  .fact "Für diese Art der Mitteilung werden üblicherweise Vordrucke verwendet" l.customaryForm [source],
  .fact "Der Vordruck braucht nur um die erforderlichen Angaben des Einzelfalls ergänzt zu werden"
    l.onlySpecificDetailsAdded [source]]

def Letter.formExemption (l : Letter) : Guard := .all [
  l.businessLetter,
  .check "Das Schreiben ist eine Mitteilung oder ein Bericht" (l.kind == .reportOrNotification),
  l.routineFormConditions formSource]

def Letter.orderFormOverridesExemption (l : Letter) : Guard := .all [
  l.orderForm, .deny l.formExemption]

def Letter.detailsRequired (l : Letter) : Guard := .all [
  l.businessLetter,
  .deny l.formExemption]

structure SenderRecord where
  senderId : String
  place : String
  court : String
  registerNumber : String
  permittedDesignations : List String
  deriving Repr

def Letter.detailsCorrect (l : Letter) (official : SenderRecord) : Guard := .all [
  .check "Die Referenzangaben gehören zum Absender des konkreten Schreibens" (official.senderId == l.sender.id),
  .check "Die vollständige Firma des Absenders ist angegeben" (!l.sender.name.isEmpty && l.details.firm == l.sender.name),
  .check "Die einschlägige Bezeichnung zur Rechtsform ist enthalten"
    (!l.details.designation.isEmpty && official.permittedDesignations.contains l.details.designation),
  .check "Der Ort der Handelsniederlassung ist richtig angegeben"
    (!official.place.isEmpty && l.details.place == official.place),
  .check "Das zuständige Registergericht ist richtig angegeben"
    (!official.court.isEmpty && l.details.court == official.court),
  .check "Die Nummer der Eintragung im Handelsregister ist richtig angegeben"
    (!official.registerNumber.isEmpty && l.details.registerNumber == official.registerNumber)]

def Letter.compliant (l : Letter) (official : SenderRecord) : Guard :=
  .all [l.detailsRequired, l.detailsCorrect official]

def Letter.violatesDuty (l : Letter) (official : SenderRecord) : Guard := .all [
  l.detailsRequired,
  .check "Die Pflichtangaben werden mit dem Registerbezug dieses Absenders abgeglichen" (official.senderId == l.sender.id),
  .deny (l.detailsCorrect official)]

structure Enforcement where
  letterId : String
  court : String
  senderId : String
  liablePerson : String
  properlyAddressed : Evidence
  noticeEffective : Evidence
  threatened : Observation
  complianceDeadline : Moment
  objectionResolvedOrAbsent : Evidence
  noncomplianceContinues : Evidence
  decisionIssued : Observation
  cents : Nat
  deriving Repr

def Enforcement.mayImpose (e : Enforcement) (l : Letter) (official : SenderRecord) : Guard := .all [
  l.violatesDuty official,
  .check "Gericht, Pflichtiger und Geschäftsbrief sind demselben Zwangsgeldverfahren zugeordnet"
    (e.letterId == l.id && e.court == official.court && !e.court.isEmpty &&
      e.senderId == l.sender.id && !e.liablePerson.isEmpty),
  .fact "Das Verfahren richtet sich gegen die zur Erfüllung verpflichtete Person" e.properlyAddressed [coercionSource],
  .fact "Androhung und Aufforderung mit Einspruchsmöglichkeit sind wirksam" e.noticeEffective [coercionSource],
  e.threatened.seen l.assessment.asOf "Die wirksame Androhung ist bekanntgegeben" [coercionSource],
  .fact "Es steht kein wirksamer Einspruch der Festsetzung entgegen" e.objectionResolvedOrAbsent [coercionSource],
  .fact "Die Pflichten werden weiterhin nicht erfüllt" e.noncomplianceContinues [coercionSource],
  e.decisionIssued.seen l.assessment.asOf "Die gerichtliche Festsetzung ist im Prüfzeitraum ergangen" [coercionSource],
  (match l.sent.when?, e.threatened.when?, e.decisionIssued.when? with
   | some sent, some notified, some issued =>
     .check "Der Brief geht der Androhung voraus, die wirksame Frist ist vor der Festsetzung abgelaufen"
       (sent.noLaterThan notified && !e.complianceDeadline.noLaterThan notified &&
         !issued.noLaterThan e.complianceDeadline)
   | _, _, _ => .fact "Versand, Bekanntgabe und Festsetzungszeitpunkt sind festgestellt" .unknown [coercionSource]),
  CommercialRegisterCoercion.amountAllowed e.cents]

end GermanLegalLean.HGB.BusinessLetters
