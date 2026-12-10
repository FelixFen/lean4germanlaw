import GermanLegalLean.Statutes.HGB.EmployeeNoncompete

namespace GermanLegalLean.HGB.EmployeeCompensationBasis

abbrev dueSource := "hgb.74b.1.1.month-end"
abbrev averageSource := "hgb.74b.2.1.variable-benefits-three-years"
abbrev shorterSource := "hgb.74b.2.2.younger-contract-term"
abbrev expensesSource := "hgb.74b.3.1.special-service-expenses"

structure Pay where
  commission : Nat
  otherVariable : Nat
  specialServiceExpenses : Nat
  deriving Repr

structure FractionalMonth where
  pay : Pay
  part : Nat
  whole : Nat
  deriving Repr

structure History where
  /-- Vollständige Monatsintervalle rückwärts vom Ende des Dienstverhältnisses,
      ausschließlich unter der dann maßgeblichen Vertragsbestimmung. -/
  newestFirst : List Pay
  initialStub : Option FractionalMonth
  complete : Evidence
  deriving Repr

structure Ratio where
  amount : Nat
  periods : Nat
  deriving Repr

def Ratio.matches (a b : Ratio) : Bool :=
  a.periods != 0 && b.periods != 0 && a.amount * b.periods == b.amount * a.periods

def History.valid (h : History) : Guard := .all [
  .fact "Beträge und Dauer der bei Beendigung maßgebenden Vergütungsabrede sind vollständig belegt"
    h.complete [averageSource,shorterSource],
  .check "Es ist ein positiver Zeitraum mit zulässigem Bruchteil belegt"
    (!h.newestFirst.isEmpty || h.initialStub.isSome),
  .check "Ein benötigter Teilmonat hat eine Länge echt zwischen null und einem Monat"
    (h.newestFirst.length >= 36 || h.initialStub.all (fun s => decide (0 < s.part ∧ s.part < s.whole)))]

def Pay.variable (p : Pay) : Nat := p.commission + p.otherVariable

/-- Exakter Monatsdurchschnitt der Provisionen und sonstigen wechselnden Bezüge.
    Die zeitanteilige Zuordnung eines angebrochenen Monats wird als Bruch übergeben. -/
def History.average (h : History) : Ratio :=
  let recent := h.newestFirst.take 36
  let total := (recent.map Pay.variable).sum
  match if recent.length < 36 then h.initialStub else none with
  | none => ⟨total,recent.length⟩
  | some stub => ⟨(total + stub.pay.variable) * stub.whole,recent.length * stub.whole + stub.part⟩

structure Review where
  covenant : EmployeeNoncompete.Review
  entitlementForMonth : Evidence
  monthOfPayment : BGB.Deadlines.Date
  asOf : BGB.Deadlines.Date
  history : History
  claimedVariableMonthly : Ratio
  lastFixedMonthly : Nat
  claimedTotalMonthly : Ratio
  deriving Repr

def Review.assessment (r : Review) : CompanyRegister.Assessment :=
  ⟨r.covenant.relationship.employee,⟨r.asOf,86399⟩,r.covenant.relationship.operation.pinnedVersionApplies⟩

def Review.monthEndReached (r : Review) : Guard := .all [r.covenant.scope,
  .fact "Für diesen Monat steht dem Gehilfen Karenzentschädigung zu" r.entitlementForMonth [dueSource],
  .check "Der letzte Kalendertag des Bezugsmonats ist erreicht"
    (compare (BGB.Deadlines.interpretMonthTerm r.monthOfPayment.year r.monthOfPayment.month .last).lastDay r.asOf != .gt)]

def Review.averageCorrect (r : Review) : Guard := .all [r.covenant.scope,r.history.valid,
  .check "Der angesetzte Monatsdurchschnitt entspricht den berücksichtigungsfähigen wechselnden Bezügen"
    (r.history.average.matches r.claimedVariableMonthly)]

def Review.threeYearAverage (r : Review) : Guard := .all [r.averageCorrect,
  .check "Die maßgebende Vertragsbestimmung bestand mindestens 36 Monate" (decide (36 ≤ r.history.newestFirst.length))]

def Review.shorterAverage (r : Review) : Guard := .all [r.averageCorrect,
  .check "Die maßgebende Vertragsbestimmung bestand weniger als 36 Monate" (decide (r.history.newestFirst.length < 36))]

def Review.basisWithoutExpenses (r : Review) : Guard :=
  let a := r.history.average
  let expected : Ratio := ⟨r.lastFixedMonthly * a.periods + a.amount,a.periods⟩
  .all [r.covenant.scope,r.history.valid,
    .check "Die Vergleichsbasis besteht aus festen Vertragsbezügen und dem Durchschnitt ohne besonderen Auslagenersatz"
      (expected.matches r.claimedTotalMonthly)]

end GermanLegalLean.HGB.EmployeeCompensationBasis
