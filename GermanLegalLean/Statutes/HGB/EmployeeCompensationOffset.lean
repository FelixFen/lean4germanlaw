import GermanLegalLean.Statutes.HGB.EmployeeNoncompete

namespace GermanLegalLean.HGB.EmployeeCompensationOffset

abbrev workSource := "hgb.74c.1.1.other-employment-income"
abbrev omissionSource := "hgb.74c.1.1.maliciously-foregone-work"
abbrev thresholdSource := "hgb.74c.1.1.tenth-threshold"
abbrev relocationSource := "hgb.74c.1.2.compelled-relocation-quarter"
abbrev sentenceSource := "hgb.74c.1.3.serving-custodial-sentence"
abbrev disclosureSource := "hgb.74c.2.1.earnings-information-on-request"

inductive Receipt where
  | labourIncome | foregoneLabour (malicious : Evidence) | otherIncome
  deriving Repr

structure Entry where
  period : String
  amount : Nat
  origin : Receipt
  deriving Repr

inductive Custody where
  | free | serving | suspended | remand | unknown
  deriving Repr

structure Review where
  covenant : EmployeeNoncompete.Review
  payPeriod : String
  paymentDue : Evidence
  compensation : Nat
  comparableBenefits : Nat
  earnings : List Entry
  complete : Evidence
  movedHome : Evidence
  moveCompelledByCovenant : Evidence
  custodyThroughoutPeriod : Custody
  informationRequested : Evidence
  requestingPerson : String
  deriving Repr

def Review.assessment (r : Review) := r.covenant.assessment

def Entry.actual (e : Entry) (period : String) : Nat :=
  match e.origin with
  | .labourIncome => if e.period == period then e.amount else 0
  | _ => 0

def Entry.omitted (e : Entry) (period : String) : Option Nat :=
  if e.period != period || e.amount == 0 then some 0 else
    match e.origin with
    | .foregoneLabour .yes => some e.amount
    | .foregoneLabour .unknown | .foregoneLabour .disputed => none
    | _ => some 0

def Review.earningsBasis (r : Review) : Guard := .all [r.covenant.scope,
  .fact "Eine Karenzentschädigung ist für diesen Bezugszeitraum fällig" r.paymentDue [thresholdSource],
  .fact "Die Zuordnung der anderweitigen Einkünfte und Erwerbsmöglichkeiten ist vollständig"
    r.complete [workSource,omissionSource]]

def Review.actualIncome (r : Review) : Nat := (r.earnings.map (·.actual r.payPeriod)).sum

def Review.foregoneIncome (r : Review) : Option Nat :=
  (r.earnings.mapM (fun (entry : Entry) => entry.omitted r.payPeriod)).map List.sum

def Review.countsActual (r : Review) : Guard := .all [r.earningsBasis,
  .check "Im geprüften Zeitraum wurde durch anderweitige Arbeit ein positiver Erwerb erzielt" (r.actualIncome != 0)]

def Review.countsOmission (r : Review) : Guard := .all [r.earningsBasis,
  match r.foregoneIncome with
  | some n => .check "Ein positiver Erwerb aus einer böswillig ausgeschlagenen Arbeitsmöglichkeit ist anzusetzen" (n != 0)
  | none => .fact "Die Böswilligkeit steht nicht fest" .unknown [omissionSource]]

def Review.forcedMove (r : Review) : Guard := .all [r.covenant.scope,
  .fact "Der Gehilfe verlegte seinen Wohnsitz" r.movedHome [relocationSource],
  .fact "Das Wettbewerbsverbot zwang zum Wohnsitzwechsel" r.moveCompelledByCovenant [relocationSource]]

def Review.custodyBar (r : Review) : Guard := .all [r.covenant.scope,
  match r.custodyThroughoutPeriod with
  | .serving => .fact "Im Bezugszeitraum wird eine Freiheitsstrafe verbüßt" .yes [sentenceSource]
  | .unknown => .fact "Ob eine Freiheitsstrafe verbüßt wird, ist ungeklärt" .unknown [sentenceSource]
  | _ => .fact "Für diesen Zeitraum ist die Verbüßung einer Freiheitsstrafe ausgeschlossen" .no [sentenceSource]]

/-- Ergebnis in Zwanzigsteln derselben Geldeinheit. Der Abzug ist durch den
    zurechenbaren Erwerb und durch die fällige Entschädigung begrenzt. -/
def Review.creditTwentieths (r : Review) (forced : Bool) (foregone : Nat) : Nat :=
  let income := r.actualIncome + foregone
  let limit := (if forced then 25 else 22) * r.comparableBenefits
  min (20 * income) (min (20 * r.compensation) (20 * (r.compensation + income) - limit))

def Review.appliesCredit (r : Review) : Guard := .all [r.earningsBasis,.deny r.custodyBar,
  match r.foregoneIncome with
  | none => .fact "Die Höhe des zu berücksichtigenden Erwerbs ist offen" .unknown [omissionSource]
  | some n =>
    let ordinary := .check "Die Entschädigung wird bei 110 Prozent gekürzt" (r.creditTwentieths false n != 0)
    let moved := .check "Die Entschädigung wird bei 125 Prozent gekürzt" (r.creditTwentieths true n != 0)
    .disj (.all [ordinary,moved]) (.disj (.all [.deny r.forcedMove,ordinary]) (.all [r.forcedMove,moved]))]

def Review.mustDisclose (r : Review) : Guard := .all [r.covenant.scope,
  .check "Die Anforderung stammt vom Prinzipal" (r.requestingPerson == r.covenant.relationship.operation.business.operator),
  .fact "Der Prinzipal verlangt Auskunft über die Höhe des Erwerbs im Bezugszeitraum" r.informationRequested [disclosureSource]]

end GermanLegalLean.HGB.EmployeeCompensationOffset
