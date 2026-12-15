import GermanLegalLean.Statutes.BGB.Package

namespace GermanLegalLean.KSchG.SocialJustification

open BGB (Branch Package PackageCase)

abbrev wartezeitSource := "kschg.1.1.wartezeit-more-than-six-months"
abbrev groundsSource := "kschg.1.2.person-conduct-or-operational-grounds"
abbrev socialSelectionSource := "kschg.1.3.social-selection-criteria"
abbrev excludedSource := "kschg.1.3.employees-excluded-justified-operational-interest"
abbrev grossErrorSource := "kschg.1.4.grobe-fehlerhaftigkeit"
abbrev interessenausgleichSource := "kschg.1.5.interessenausgleich-presumption"
abbrev claimSource := "kschg.1a.1.claim-when-no-action-and-notice"
abbrev formulaSource := "kschg.1a.2.half-monthly-per-year"
abbrev vorbehaltSource := "kschg.2.1.vorbehalt-within-twenty-one-days-and-notice-period"
abbrev einspruchSource := "kschg.3.1.einspruch-one-week"

/-- Gerundete Jahre nach § 1a Abs. 2 Satz 3: ein Rest von mehr als sechs
    Monaten wird aufgerundet, `(totalMonths + 5) / 12`. Bei genau sechs
    Monaten (oder weniger) ergibt dies `0`, nicht `1`. -/
def roundedYears (totalMonths : Nat) : Nat := (totalMonths + 5) / 12

/-- Halbe Monatsverdienste je Jahr; Nat-Division kürzt ungerade Produkte ab. -/
def abfindungFromYears (monthlySalaryCents years : Nat) : Nat :=
  monthlySalaryCents * years / 2

def abfindungCents (monthlySalaryCents totalMonths : Nat) : Nat :=
  abfindungFromYears monthlySalaryCents (roundedYears totalMonths)

structure Termination where
  employee : String
  employmentMonths : Nat := 12
  uninterruptedSameBusiness : Evidence := .yes
  personGround : Evidence := .no
  conductGround : Evidence := .no
  operationalGround : Evidence := .no
  consideredDuration : Evidence := .yes
  consideredAge : Evidence := .yes
  consideredDependents : Evidence := .yes
  consideredDisability : Evidence := .yes
  excludedJustifiedInterest : Evidence := .no
  tariffScaleExists : Evidence := .no
  grossErrorOnlyReview : Evidence := .no
  operationalChange111 : Evidence := .no
  namedInInteressenausgleich : Evidence := .no
  circumstancesEssentiallyChanged : Evidence := .no
  noActionWithinPeriod : Evidence := .no
  noticeInDismissal : Evidence := .no
  monthlySalaryCents : Nat := 400000
  offeredChangedTerms : Evidence := .yes
  reservationTick : Tick := 999
  accessTick : Tick := 10
  noticePeriodEndTick : Tick := 40
  employeeConsidersUnjustified : Evidence := .yes
  objectionTick : Tick := 999
  dismissalTick : Tick := 10
  deriving Repr

/-- § 1 Abs. 1: länger als sechs Monate, ohne Unterbrechung im selben
    Betrieb oder Unternehmen (letzteres als Evidence-Prämisse). -/
def Termination.wartezeit (t : Termination) : Guard := .all [
  .check "länger als sechs Monate bestanden (employmentMonths > 6)" (t.employmentMonths > 6),
  .fact "ohne Unterbrechung in demselben Betrieb oder Unternehmen (§ 1 Abs. 1)" t.uninterruptedSameBusiness [wartezeitSource]]

def Termination.anyGround (t : Termination) : Guard := .any [
  .fact "Grund in der Person des Arbeitnehmers (§ 1 Abs. 2 Satz 1)" t.personGround [groundsSource],
  .fact "Grund im Verhalten des Arbeitnehmers (§ 1 Abs. 2 Satz 1)" t.conductGround [groundsSource],
  .fact "dringende betriebliche Erfordernisse (§ 1 Abs. 2 Satz 1)" t.operationalGround [groundsSource]]

/-- § 1 Abs. 2 Satz 1: Wartezeit erfüllt und kein Grund festgestellt. -/
def Termination.unjustifiedAbs2 (t : Termination) : Guard := .all [
  t.wartezeit, .deny t.anyGround]

def Termination.selectionConsidered (t : Termination) : Guard := .all [
  .fact "Dauer der Betriebszugehörigkeit berücksichtigt (§ 1 Abs. 3 Satz 1)" t.consideredDuration [socialSelectionSource],
  .fact "Lebensalter berücksichtigt (§ 1 Abs. 3 Satz 1)" t.consideredAge [socialSelectionSource],
  .fact "Unterhaltspflichten berücksichtigt (§ 1 Abs. 3 Satz 1)" t.consideredDependents [socialSelectionSource],
  .fact "Schwerbehinderung berücksichtigt (§ 1 Abs. 3 Satz 1)" t.consideredDisability [socialSelectionSource]]

/-- § 1 Abs. 3 Satz 1: trotz betrieblichen Grundes ist die Auswahl fehlerhaft. -/
def Termination.unjustifiedAbs3 (t : Termination) : Guard := .all [
  .fact "Kündigung aus dringenden betrieblichen Erfordernissen (§ 1 Abs. 3 Satz 1)" t.operationalGround [socialSelectionSource],
  .deny t.selectionConsidered]

/-- § 1 Abs. 3 Satz 2: Ausschluss aus der sozialen Auswahl. -/
def Termination.excludedEmployee (t : Termination) : Guard :=
  .fact "Weiterbeschäftigung liegt im berechtigten betrieblichen Interesse (§ 1 Abs. 3 Satz 2)" t.excludedJustifiedInterest [excludedSource]

/-- § 1 Abs. 4: Festlegung der Bewertung und nur grobe Fehlerhaftigkeit. -/
def Termination.grossErrorReview (t : Termination) : Guard := .all [
  .fact "Festlegung, wie die sozialen Gesichtspunkte zu bewerten sind (§ 1 Abs. 4)" t.tariffScaleExists [grossErrorSource],
  .fact "Bewertung kann nur auf grobe Fehlerhaftigkeit überprüft werden (§ 1 Abs. 4)" t.grossErrorOnlyReview [grossErrorSource]]

/-- § 1 Abs. 5 Satz 1 mit der Ausschlussprämisse des Satzes 3. -/
def Termination.interessenausgleichPresumption (t : Termination) : Guard := .all [
  .fact "Betriebsänderung nach § 111 des Betriebsverfassungsgesetzes (§ 1 Abs. 5 Satz 1)" t.operationalChange111 [interessenausgleichSource],
  .fact "Arbeitnehmer in einem Interessenausgleich namentlich bezeichnet (§ 1 Abs. 5 Satz 1)" t.namedInInteressenausgleich [interessenausgleichSource],
  .deny (.fact "Sachlage nach Zustandekommen des Interessenausgleichs wesentlich geändert (§ 1 Abs. 5 Satz 3, Prämisse)" t.circumstancesEssentiallyChanged [interessenausgleichSource])]

/-- § 1a Abs. 1: betriebsbedingte Kündigung, keine Klage, Hinweis erteilt. -/
def Termination.severanceClaim (t : Termination) : Guard := .all [
  .fact "Kündigung wegen dringender betrieblicher Erfordernisse (§ 1a Abs. 1 Satz 1)" t.operationalGround [claimSource],
  .fact "keine Klage auf Feststellung bis zum Ablauf der Frist des § 4 Satz 1 (§ 1a Abs. 1 Satz 1)" t.noActionWithinPeriod [claimSource],
  .fact "Hinweis in der Kündigungserklärung (§ 1a Abs. 1 Satz 2)" t.noticeInDismissal [claimSource]]

/-- § 2 Satz 2: Vorbehalt spätestens drei Wochen nach Zugang und innerhalb
    der Kündigungsfrist. Nat-Ticks sind abstrakte Tageszählungen. -/
def Termination.reservation (t : Termination) : Guard := .all [
  .fact "Angebot der Fortsetzung zu geänderten Arbeitsbedingungen im Zusammenhang mit der Kündigung (§ 2 Satz 1)" t.offeredChangedTerms [vorbehaltSource],
  .check "Vorbehalt spätestens innerhalb von drei Wochen nach Zugang (≤ Zugang+21)" (t.reservationTick ≤ t.accessTick + 21),
  .check "Vorbehalt innerhalb der Kündigungsfrist (≤ Ende der Kündigungsfrist)" (t.reservationTick ≤ t.noticePeriodEndTick)]

/-- § 3 Satz 1: Einspruch binnen einer Woche nach der Kündigung (nicht:
    nach Zugang; die Kündigungstick ist Eingabe). -/
def Termination.objection (t : Termination) : Guard := .all [
  .fact "Arbeitnehmer hält die Kündigung für sozial ungerechtfertigt (§ 3 Satz 1)" t.employeeConsidersUnjustified [einspruchSource],
  .check "Einspruch binnen einer Woche nach der Kündigung (≤ Kündigung+7)" (t.objectionTick ≤ t.dismissalTick + 7)]

def Termination.findings (t : Termination) : List (Branch String) :=
  [⟨"kschg-1-wartezeit", [wartezeitSource], t.employee,
     "Die Wartezeit des § 1 Abs. 1 ist erfüllt", t.wartezeit, none⟩,
   ⟨"kschg-1-grounds", [wartezeitSource, groundsSource], t.employee,
     "Sozial ungerechtfertigt nach § 1 Abs. 2 Satz 1: kein personen- oder verhaltensbedingter Grund und keine dringenden betrieblichen Erfordernisse festgestellt",
     t.unjustifiedAbs2, none⟩,
   ⟨"kschg-1-social-selection", [socialSelectionSource], t.employee,
     "Trotz dringender betrieblicher Erfordernisse sozial ungerechtfertigt nach § 1 Abs. 3 Satz 1: die soziale Auswahl berücksichtigt ein Kriterium nicht oder nicht ausreichend",
     t.unjustifiedAbs3, none⟩,
   ⟨"kschg-1-excluded-employee", [excludedSource], t.employee,
     "Der Arbeitnehmer ist nach § 1 Abs. 3 Satz 2 nicht in die soziale Auswahl einzubeziehen",
     t.excludedEmployee, none⟩,
   ⟨"kschg-1-gross-error", [grossErrorSource], t.employee,
     "Die Bewertung der sozialen Gesichtspunkte kann nur auf grobe Fehlerhaftigkeit überprüft werden (§ 1 Abs. 4)",
     t.grossErrorReview, none⟩,
   ⟨"kschg-1-interessenausgleich", [interessenausgleichSource], t.employee,
     "Es wird vermutet, dass die Kündigung durch dringende betriebliche Erfordernisse bedingt ist, und die soziale Auswahl kann nur auf grobe Fehlerhaftigkeit überprüft werden (§ 1 Abs. 5 Satz 1-2)",
     t.interessenausgleichPresumption, none⟩,
   ⟨"kschg-1a-claim", [claimSource], t.employee,
     "Anspruch auf eine Abfindung mit dem Ablauf der Kündigungsfrist (§ 1a Abs. 1)",
     t.severanceClaim, none⟩,
   ⟨"kschg-1a-amount", [claimSource, formulaSource], t.employee,
     s!"Abfindung nach § 1a Abs. 2: {abfindungCents t.monthlySalaryCents t.employmentMonths} Cent (0,5 Monatsverdienste je Jahr, gerundete Jahre: {roundedYears t.employmentMonths})",
     t.severanceClaim, none⟩,
   ⟨"kschg-2-vorbehalt", [vorbehaltSource], t.employee,
     "Annahme der geänderten Arbeitsbedingungen unter Vorbehalt (§ 2)",
     t.reservation, none⟩,
   ⟨"kschg-3-einspruch", [einspruchSource], t.employee,
     "Einspruch beim Betriebsrat binnen einer Woche nach der Kündigung (§ 3 Satz 1)",
     t.objection, none⟩]

namespace Examples

def noGround : Termination := { employee := "Beate Beispiel", employmentMonths := 18 }
def withinWartezeit : Termination := { noGround with employee := "Carla Cengiz", employmentMonths := 6 }
def selectionDeficient : Termination :=
  { employee := "David Dorn", employmentMonths := 36, operationalGround := .yes, consideredAge := .no }
def selectionConsideredCase : Termination :=
  { selectionDeficient with employee := "Elena Engel", consideredAge := .yes }
def excludedGross : Termination :=
  { employee := "Frank Fuchs", employmentMonths := 36, operationalGround := .unknown,
    excludedJustifiedInterest := .yes, tariffScaleExists := .yes, grossErrorOnlyReview := .yes }
def interessenausgleichCase : Termination :=
  { employee := "Grete Grimm", employmentMonths := 48, operationalGround := .unknown,
    operationalChange111 := .yes, namedInInteressenausgleich := .yes }
def severanceCase : Termination :=
  { employee := "Hannes Hahn", employmentMonths := 120, operationalGround := .yes,
    noActionWithinPeriod := .yes, noticeInDismissal := .yes }
def severanceNoNotice : Termination := { severanceCase with noticeInDismissal := .no }
def timelyReservationObjection : Termination :=
  { employee := "Ina Imhof", employmentMonths := 24,
    accessTick := 10, reservationTick := 31, noticePeriodEndTick := 40,
    dismissalTick := 10, objectionTick := 17 }
def lateReservationObjection : Termination :=
  { timelyReservationObjection with reservationTick := 32, objectionTick := 18 }

theorem wartezeit_and_unjustified_abs2 :
    noGround.wartezeit.established ∧
    noGround.unjustifiedAbs2.established ∧
    ({ noGround with conductGround := .yes } : Termination).unjustifiedAbs2.established false ∧
    ({ noGround with employmentMonths := 6 } : Termination).wartezeit.established false ∧
    ¬ ({ noGround with operationalGround := .unknown } : Termination).unjustifiedAbs2.established ∧
    ¬ ({ noGround with operationalGround := .unknown } : Termination).unjustifiedAbs2.established false := by decide

theorem operational_selection_deficient_abs3 :
    selectionDeficient.unjustifiedAbs3.established ∧
    selectionDeficient.selectionConsidered.established false ∧
    selectionConsideredCase.unjustifiedAbs3.established false ∧
    ({ selectionDeficient with operationalGround := .no } : Termination).unjustifiedAbs3.established false := by decide

theorem excluded_interest_and_gross_error_review :
    excludedGross.excludedEmployee.established ∧
    excludedGross.grossErrorReview.established ∧
    ({ excludedGross with excludedJustifiedInterest := .no } : Termination).excludedEmployee.established false ∧
    ({ excludedGross with grossErrorOnlyReview := .no } : Termination).grossErrorReview.established false := by decide

theorem interessenausgleich_presumption_cases :
    interessenausgleichCase.interessenausgleichPresumption.established ∧
    ({ interessenausgleichCase with circumstancesEssentiallyChanged := .yes } : Termination).interessenausgleichPresumption.established false ∧
    ({ interessenausgleichCase with namedInInteressenausgleich := .no } : Termination).interessenausgleichPresumption.established false := by decide

theorem severance_claim_cases :
    severanceCase.severanceClaim.established ∧
    severanceNoNotice.severanceClaim.established false ∧
    ({ severanceCase with noActionWithinPeriod := .no } : Termination).severanceClaim.established false := by decide

theorem rounded_years_and_severance_amounts :
    roundedYears 72 = 6 ∧
    roundedYears 78 = 6 ∧
    roundedYears 79 = 7 ∧
    roundedYears 90 = 7 ∧
    roundedYears 6 = 0 ∧
    abfindungCents 400000 120 = 2000000 ∧
    abfindungCents 400000 144 = 2400000 ∧
    abfindungFromYears 400001 1 = 200000 := by decide

theorem reservation_and_objection_deadlines :
    timelyReservationObjection.reservation.established ∧
    timelyReservationObjection.objection.established ∧
    lateReservationObjection.reservation.established false ∧
    lateReservationObjection.objection.established false ∧
    ({ timelyReservationObjection with reservationTick := 30, noticePeriodEndTick := 25 } : Termination).reservation.established false ∧
    ({ timelyReservationObjection with objectionTick := 18 } : Termination).objection.established false := by decide

private def demo (id description : String) (t : Termination) : PackageCase :=
  ⟨"kschg-" ++ id, description, t.findings, none, [],
    ["Evidence-Prämissen, Monatsangaben und Tick-Kalenderumrechnung sind Eingaben; siehe Paketgrenzen zu §§ 1, 1a, 2, 3 KSchG."]⟩

def cases : List PackageCase := [
  demo "1-no-ground" "Nach 18 Monaten ohne Unterbrechung ist kein personen-, verhaltensbedingter oder betrieblicher Grund festgestellt." noGround,
  demo "1-within-wartezeit-six-months" "Das Arbeitsverhältnis besteht erst seit sechs Monaten; die Wartezeit des § 1 Abs. 1 ist nicht erfüllt." withinWartezeit,
  demo "1-operational-selection-deficient" "Betriebsbedingte Kündigung, aber das Lebensalter wurde bei der sozialen Auswahl nicht berücksichtigt." selectionDeficient,
  demo "1-operational-selection-considered" "Betriebsbedingte Kündigung mit Berücksichtigung aller Kriterien der sozialen Auswahl." selectionConsideredCase,
  demo "1-excluded-gross-error-review" "Der Arbeitnehmer liegt im berechtigten betrieblichen Interesse; ein Tarifvertrag legt die Bewertung der sozialen Gesichtspunkte fest." excludedGross,
  demo "1-interessenausgleich-presumption" "Bei einer Betriebsänderung ist der Arbeitnehmer in einem Interessenausgleich namentlich bezeichnet." interessenausgleichCase,
  demo "1a-severance-claim" "Betriebsbedingte Kündigung nach 120 Monaten ohne Klage innerhalb der Frist und mit Hinweis in der Kündigungserklärung." severanceCase,
  demo "1a-no-claim-without-notice" "Betriebsbedingte Kündigung nach 120 Monaten ohne den Hinweis in der Kündigungserklärung." severanceNoNotice,
  demo "2-3-timely-reservation-and-objection" "Änderungskündigung: Vorbehalt am 21. Tag nach Zugang innerhalb der Kündigungsfrist und Einspruch innerhalb einer Woche nach der Kündigung." timelyReservationObjection,
  demo "2-3-late-reservation-and-objection" "Änderungskündigung: Vorbehalt erst am 22. Tag nach Zugang und Einspruch erst am achten Tag nach der Kündigung." lateReservationObjection
]

end Examples

def package : Package := ⟨"social-justification", "Sozial ungerechtfertigte Kündigungen, Abfindung, Änderungskündigung und Kündigungseinspruch nach §§ 1, 1a, 2, 3 KSchG", Examples.cases⟩

end GermanLegalLean.KSchG.SocialJustification
