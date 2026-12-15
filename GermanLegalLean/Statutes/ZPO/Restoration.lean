import GermanLegalLean.Statutes.BGB.Package

namespace GermanLegalLean.ZPO.Restoration

open BGB (Branch Package PackageCase)

abbrev bgbCalcSource := "zpo.222.1.1.deadline-calculation-under-bgb-rules"
abbrev agreementSource := "zpo.224.1.1.deadlines-may-be-shortened-except-notfristen"
abbrev notfristSource := "zpo.224.1.2.notfristen-only-those-designated-as-such"
abbrev noFaultSource := "zpo.233.1.1.restoration-if-prevented-without-fault"
abbrev presumedSource := "zpo.233.2.1.no-fault-presumed-if-instruction-defective"
abbrev twoWeeksSource := "zpo.234.1.1.restoration-application-within-two-weeks"
abbrev monthSource := "zpo.234.1.2.one-month-for-statement-of-grounds-deadlines"
abbrev startSource := "zpo.234.2.1.deadline-starts-when-obstacle-removed"
abbrev yearSource := "zpo.234.3.1.no-restoration-after-one-year"
abbrev formSource := "zpo.236.1.1.application-form-follows-missed-act"
abbrev groundsSource := "zpo.236.2.1.grounds-must-be-stated-and-made-credible"
abbrev madeUpSource := "zpo.236.2.2.missed-act-to-be-made-up-within-deadline"
abbrev competentSource := "zpo.237.1.1.court-competent-for-made-up-act-decides"
abbrev unchallengeableSource := "zpo.238.3.1.restoration-is-unchallengeable"
abbrev costsSource := "zpo.238.4.1.restoration-costs-on-applicant"

/-- Fristende in Tagen (Tick): zwei Wochen als 14 Tage; der Monatsfall des
    § 234 Abs. 1 Satz 2 wird vereinfachend als 30 Tage gezählt. -/
def restorationDeadline (obstacleRemovedTick : Tick) (groundsDeadline : Bool) : Tick :=
  obstacleRemovedTick + (if groundsDeadline then 30 else 14)

def withinOneYear (missedDeadlineEndTick applicationTick : Tick) : Bool :=
  applicationTick ≤ missedDeadlineEndTick + 365

structure RestorationCase where
  person : String
  appliesBGBCalculation : Evidence := .unknown
  agreementShortensDeadline : Evidence := .unknown
  deadlineIsNotfrist : Evidence := .unknown
  deadlineDesignatedNotfrist : Evidence := .unknown
  preventedWithoutFault : Evidence := .unknown
  instructionOmittedOrDefective : Evidence := .unknown
  obstacleRemovedEstablished : Evidence := .unknown
  obstacleRemovedTick : Tick := 0
  missedIsGroundsDeadline : Bool := false
  applicationTick : Tick := 0
  missedDeadlineEndTick : Tick := 0
  applicationFormMatchesMissedAct : Evidence := .unknown
  groundsStatedAndCredible : Evidence := .unknown
  missedActMadeUp : Evidence := .unknown
  missedActTick : Tick := 0
  competentCourtDecides : Evidence := .unknown
  restorationGranted : Evidence := .unknown
  applicantBearsRestorationCosts : Evidence := .unknown
  opponentUnfoundedObjectionCosts : Evidence := .unknown
  deriving Repr

def RestorationCase.deadlineTick (r : RestorationCase) : Tick :=
  restorationDeadline r.obstacleRemovedTick r.missedIsGroundsDeadline

def RestorationCase.timely (r : RestorationCase) : Bool := r.applicationTick ≤ r.deadlineTick

def RestorationCase.withinYear (r : RestorationCase) : Bool :=
  withinOneYear r.missedDeadlineEndTick r.applicationTick

def RestorationCase.bgbCalculation (r : RestorationCase) : Guard := .all [
  .fact "Für die Fristberechnung gelten die Vorschriften des Bürgerlichen Gesetzbuchs" r.appliesBGBCalculation [bgbCalcSource]]

def RestorationCase.agreedShortening (r : RestorationCase) : Guard := .all [
  .fact "Die Parteien vereinbaren eine Fristverkürzung" r.agreementShortensDeadline [agreementSource],
  .deny (.fact "Die Frist ist eine Notfrist" r.deadlineIsNotfrist [agreementSource])]

def RestorationCase.notfristDefinition (r : RestorationCase) : Guard := .all [
  .fact "Die Frist ist in der Zivilprozessordnung als Notfrist bezeichnet" r.deadlineDesignatedNotfrist [notfristSource]]

def RestorationCase.noFault (r : RestorationCase) : Guard := .all [
  .fact "Die Partei war ohne ihr Verschulden an der Fristwahrung verhindert" r.preventedWithoutFault [noFaultSource]]

def RestorationCase.faultPresumed (r : RestorationCase) : Guard := .all [
  .fact "Eine Rechtsbehelfsbelehrung ist unterblieben oder fehlerhaft" r.instructionOmittedOrDefective [presumedSource]]

def RestorationCase.twoWeekDeadline (r : RestorationCase) : Guard := .all [
  .check "Keine Begründungsfrist, Antrag innerhalb der zweiwöchigen Frist" (!r.missedIsGroundsDeadline && r.timely)]

def RestorationCase.monthDeadline (r : RestorationCase) : Guard := .all [
  .check "Begründungsfrist, Antrag innerhalb der Monatsfrist" (r.missedIsGroundsDeadline && r.timely)]

def RestorationCase.deadlineStarts (r : RestorationCase) : Guard := .all [
  .fact "Das Hindernis ist an dem festgestellten Tick behoben" r.obstacleRemovedEstablished [startSource]]

def RestorationCase.yearLimit (r : RestorationCase) : Guard := .all [
  .check "Der Antrag liegt nicht nach Ablauf eines Jahres seit dem Ende der versäumten Frist" r.withinYear]

def RestorationCase.applicationForm (r : RestorationCase) : Guard := .all [
  .fact "Die Form des Antrags richtet sich nach den Vorschriften für die versäumte Prozesshandlung" r.applicationFormMatchesMissedAct [formSource]]

def RestorationCase.grounds (r : RestorationCase) : Guard := .all [
  .fact "Tatsachen zur Begründung sind angegeben und glaubhaft gemacht" r.groundsStatedAndCredible [groundsSource]]

def RestorationCase.madeUpAct (r : RestorationCase) : Guard := .all [
  .fact "Die versäumte Prozesshandlung ist innerhalb der Antragsfrist nachgeholt" r.missedActMadeUp [madeUpSource],
  .check "Die Nachholung liegt bis zur Fristgrenze" (r.missedActTick ≤ r.deadlineTick)]

def RestorationCase.competentCourt (r : RestorationCase) : Guard := .all [
  .fact "Das Gericht der nachgeholten Handlung entscheidet über den Antrag" r.competentCourtDecides [competentSource]]

def RestorationCase.unchallengeable (r : RestorationCase) : Guard := .all [
  .fact "Die Wiedereinsetzung ist gewährt" r.restorationGranted [unchallengeableSource]]

def RestorationCase.restorationCosts (r : RestorationCase) : Guard := .all [
  .fact "Die Kosten der Wiedereinsetzung fallen dem Antragsteller zur Last" r.applicantBearsRestorationCosts [costsSource],
  .deny (.fact "Die Kosten sind durch einen unbegründeten Widerspruch des Gegners entstanden" r.opponentUnfoundedObjectionCosts [costsSource])]

def RestorationCase.restorationGrantedByApplication (r : RestorationCase) : Guard := .all [
  .check "Die Partei ist bezeichnet" !r.person.isEmpty,
  .any [
    .fact "Die Partei war ohne ihr Verschulden verhindert" r.preventedWithoutFault [noFaultSource],
    .fact "Fehlendes Verschulden wird wegen unterbliebener oder fehlerhafter Belehrung vermutet" r.instructionOmittedOrDefective [presumedSource]],
  .check "Der Antrag ist fristgerecht" r.timely,
  .check "Der Antrag liegt innerhalb der Jahresgrenze" r.withinYear,
  .fact "Die begründenden Tatsachen sind angegeben und glaubhaft gemacht" r.groundsStatedAndCredible [groundsSource],
  .fact "Die versäumte Prozesshandlung ist nachgeholt" r.missedActMadeUp [madeUpSource],
  .check "Die Nachholung liegt innerhalb der Antragsfrist" (r.missedActTick ≤ r.deadlineTick)]

def RestorationCase.findings (r : RestorationCase) : List (Branch String) := [
  ⟨"bgb-calculation", [bgbCalcSource], r.person, "Fristberechnung nach den Vorschriften des BGB", r.bgbCalculation, none⟩,
  ⟨"agreed-shortening", [agreementSource], r.person, "Vereinbarte Verkürzung einer Nicht-Notfrist", r.agreedShortening, none⟩,
  ⟨"notfrist-definition", [notfristSource], r.person, "Nur gesetzlich als solche bezeichnete Fristen sind Notfristen", r.notfristDefinition, none⟩,
  ⟨"no-fault", [noFaultSource], r.person, "Verhinderung ohne Verschulden", r.noFault, none⟩,
  ⟨"fault-presumed", [presumedSource], r.person, "Vermutung fehlenden Verschuldens bei fehlender Belehrung", r.faultPresumed, none⟩,
  ⟨"two-week-deadline", [twoWeeksSource], r.person, s!"Wiedereinsetzungsfrist endet an Tick {r.deadlineTick}", r.twoWeekDeadline, none⟩,
  ⟨"month-deadline", [monthSource], r.person, s!"Monatsfrist für Begründungsversäumnis endet an Tick {r.deadlineTick}", r.monthDeadline, none⟩,
  ⟨"deadline-start", [startSource], r.person, "Fristbeginn an dem Tag der Hindernisbeseitigung", r.deadlineStarts, none⟩,
  ⟨"year-limit", [yearSource], r.person, "Antrag vor Ablauf eines Jahres seit Fristende", r.yearLimit, none⟩,
  ⟨"application-form", [formSource], r.person, "Form des Antrags nach der versäumten Handlung", r.applicationForm, none⟩,
  ⟨"application-grounds", [groundsSource], r.person, "Angabe und Glaubhaftmachung der Wiedereinsetzungsgründe", r.grounds, none⟩,
  ⟨"made-up-act", [madeUpSource], r.person, "Nachholung der versäumten Prozesshandlung in der Frist", r.madeUpAct, some r.missedActTick⟩,
  ⟨"competent-court", [competentSource], r.person, "Zuständigkeit des Gerichts der nachgeholten Handlung", r.competentCourt, none⟩,
  ⟨"restoration-unchallengeable", [unchallengeableSource], r.person, "Die Wiedereinsetzung ist unanfechtbar", r.unchallengeable, none⟩,
  ⟨"restoration-costs", [costsSource], r.person, "Kosten der Wiedereinsetzung beim Antragsteller", r.restorationCosts, none⟩,
  ⟨"restoration-granted", [noFaultSource, presumedSource, twoWeeksSource, monthSource, startSource, yearSource, groundsSource, madeUpSource], r.person,
    "Wiedereinsetzung in den vorigen Stand ist zu gewähren", r.restorationGrantedByApplication, some r.applicationTick⟩]

namespace Examples

def timelyCase : RestorationCase := { person := "Anna Frist", appliesBGBCalculation := .yes, agreementShortensDeadline := .yes, deadlineIsNotfrist := .no, deadlineDesignatedNotfrist := .yes, preventedWithoutFault := .yes, instructionOmittedOrDefective := .no, obstacleRemovedEstablished := .yes, obstacleRemovedTick := 10, applicationTick := 20, missedDeadlineEndTick := 0, applicationFormMatchesMissedAct := .yes, groundsStatedAndCredible := .yes, missedActMadeUp := .yes, missedActTick := 22, competentCourtDecides := .yes, restorationGranted := .yes, applicantBearsRestorationCosts := .yes, opponentUnfoundedObjectionCosts := .no }
def lateCase : RestorationCase := { timelyCase with person := "Ben Verspätet", applicationTick := 30 }
def monthCase : RestorationCase := { timelyCase with person := "Clara Begründung", missedIsGroundsDeadline := true, applicationTick := 35, missedActTick := 36 }
def yearCase : RestorationCase := { timelyCase with person := "Dora Jahr", obstacleRemovedTick := 400, applicationTick := 410, missedActTick := 412 }
def presumedCase : RestorationCase := { timelyCase with person := "Egon Belehrung", preventedWithoutFault := .unknown, instructionOmittedOrDefective := .yes }

theorem deadlineArithmeticChecked :
    restorationDeadline 10 false = 24 ∧ restorationDeadline 10 true = 40 ∧
    timelyCase.timely = true ∧ timelyCase.deadlineTick = 24 ∧ lateCase.timely = false ∧
    monthCase.timely = true ∧ monthCase.deadlineTick = 40 ∧ yearCase.withinYear = false ∧
    withinOneYear 0 365 = true ∧ withinOneYear 0 366 = false := by
  decide

theorem restorationConditionsChecked :
    timelyCase.bgbCalculation.established ∧ timelyCase.agreedShortening.established ∧
    timelyCase.notfristDefinition.established ∧ timelyCase.noFault.established ∧
    timelyCase.twoWeekDeadline.established ∧ timelyCase.monthDeadline.established = false ∧
    timelyCase.deadlineStarts.established ∧ timelyCase.yearLimit.established ∧
    timelyCase.applicationForm.established ∧ timelyCase.grounds.established ∧
    timelyCase.madeUpAct.established ∧ timelyCase.competentCourt.established ∧
    timelyCase.unchallengeable.established ∧ timelyCase.restorationCosts.established ∧
    timelyCase.restorationGrantedByApplication.established := by
  decide

theorem presumedAndBoundaryChecked :
    presumedCase.faultPresumed.established ∧ presumedCase.restorationGrantedByApplication.established ∧
    lateCase.restorationGrantedByApplication.established = false ∧ monthCase.restorationGrantedByApplication.established ∧
    yearCase.restorationGrantedByApplication.established = false := by
  decide

private def demo (id description : String) (r : RestorationCase) : PackageCase :=
  ⟨"zpo-" ++ id, description, r.findings, none, [], ["Hindernis, Belehrung und nachgeholte Handlung sind als Prämissen festgestellt. Tick sind Tage; zwei Wochen sind 14, ein Monat vereinfachend 30 und ein Jahr 365 Tage."]⟩

def cases : List PackageCase := [
  demo "restoration-timely" "Hindernis an Tick 10 beseitigt, Antrag an Tick 20, Handlung an Tick 22 nachgeholt." timelyCase,
  demo "restoration-late" "Antrag erst an Tick 30 nach der Zweiwochenfrist." lateCase,
  demo "restoration-month" "Begründungsfrist mit Monatsfrist bis Tick 40." monthCase,
  demo "restoration-year" "Antrag nach Ablauf der Jahresgrenze." yearCase,
  demo "restoration-presumed" "Fehlende Rechtsbehelfsbelehrung mit gesetzlicher Vermutung." presumedCase
]

end Examples

def package : Package := ⟨"restoration",
  "Wiedereinsetzung in den vorigen Stand und Fristberechnung (§§ 222–238 ZPO)", Examples.cases⟩

end GermanLegalLean.ZPO.Restoration
