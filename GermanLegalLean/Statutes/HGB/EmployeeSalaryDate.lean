import GermanLegalLean.Statutes.HGB.CommercialEmployeeTerms

namespace GermanLegalLean.HGB.EmployeeSalaryDate

abbrev paymentSource := "hgb.64.1.salary-payable-monthly"
abbrev invalidSource := "hgb.64.2.invalid-later-payment-term"

open BGB.Deadlines (Date Holidays)

inductive PayItem where
  | salary | commission | reimbursement
  deriving BEq, Repr

inductive Agreement where
  | none | fixed (date : Date) | unknown | disputed
  deriving Repr

structure Review where
  relationship : CommercialEmployeeTerms.Relationship
  item : PayItem
  entitledForMonth : Evidence
  salaryMonth : Date
  assessmentDay : Date
  agreement : Agreement
  place : String
  holidays : Holidays
  deriving Repr

def Review.scope (r : Review) : Guard := .all [
  r.relationship.qualifies, .check "Die Zahlung ist Gehalt" (r.item == .salary),
  .fact "Dem Gehilfen steht für den bezeichneten Monat Gehalt zu" r.entitledForMonth [paymentSource,invalidSource]]

def Review.lastCalendarDay (r : Review) : Date :=
  (BGB.Deadlines.interpretMonthTerm r.salaryMonth.year r.salaryMonth.month .last).lastDay

def Review.paymentDay (r : Review) (nominal : Date) : Option Date :=
  if r.place.isEmpty then none else (BGB.Deadlines.firstWorkday r.holidays r.place nominal 14).final.toOption

def Review.statutoryDay (r : Review) : Option Date := r.paymentDay r.lastCalendarDay

def Review.invalidLaterAgreement (r : Review) : Guard := .all [r.scope,
  match r.agreement with
  | .none => .check "Spätere Zahlung vereinbart" false
  | .unknown => .fact "Vereinbarter Zahlungstermin" .unknown [invalidSource]
  | .disputed => .fact "Vereinbarter Zahlungstermin" .disputed [invalidSource]
  | .fixed date =>
    if (compare date r.lastCalendarDay).isLE then .check "Spätere Zahlung vereinbart" false
    else match r.statutoryDay with
    | some statutory => .check "Die Abrede gestattet Zahlung nach dem gesetzlichen Leistungstag"
        (compare statutory date == .lt)
    | none => .fact "Gesetzlicher Leistungstag am Zahlungsort" .unknown [invalidSource]]

def Review.reached (r : Review) (day : Option Date) : Guard :=
  match day with
  | some d => .check "Der maßgebliche Leistungstag ist erreicht" (compare d r.assessmentDay).isLE
  | none => .fact "Der Leistungstag ist am Zahlungsort bestimmt" .unknown [paymentSource]

def Review.due (r : Review) : Guard := .all [r.scope,
  .any [r.reached r.statutoryDay,
    match r.agreement with
    | .fixed d => r.reached (r.paymentDay d)
    | .none => .check "Früherer Leistungstag vereinbart" false
    | .unknown => .fact "Frühere Fälligkeit vereinbart" .unknown [paymentSource]
    | .disputed => .fact "Frühere Fälligkeit vereinbart" .disputed [paymentSource]]]

end GermanLegalLean.HGB.EmployeeSalaryDate
