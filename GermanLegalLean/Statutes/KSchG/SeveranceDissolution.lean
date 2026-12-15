import GermanLegalLean.Statutes.BGB.Package

namespace GermanLegalLean.KSchG.SeveranceDissolution

open BGB (Branch Package PackageCase)

abbrev dissolutionEmployeeSource := "kschg.9.1.dissolution-on-employee-request"
abbrev dissolutionEmployerSource := "kschg.9.1.dissolution-on-employer-request"
abbrev dissolutionDateSource := "kschg.9.2.dissolution-date"
abbrev maxTwelveSource := "kschg.10.1.max-twelve-monthly"
abbrev elevatedCapsSource := "kschg.10.2.elevated-caps-age-service"
abbrev monthlyEarningsSource := "kschg.10.3.monthly-earnings-definition"
abbrev creditingSource := "kschg.11.1.crediting-interim-earnings"
abbrev refusalSource := "kschg.12.1.refuse-after-new-employment-one-week"
abbrev extraordinarySource := "kschg.13.1.extraordinary-termination-unaffected"
abbrev immoralSource := "kschg.13.2.immoral-termination"
abbrev otherInvalidSource := "kschg.13.3.other-invalid-terminations-excluded"

/-- Höchstzahl der Monatsverdienste nach § 10 Abs. 1 und 2. Die erreichte
    Regelaltersgrenze (SGB VI) ist eine Bool-Prämisse; ihr Lebensalter steht
    nicht im KSchG und wird hier nicht berechnet. -/
def capMonths (ageYears yearsOfService : Nat) (reachedRegelaltersgrenze : Bool) : Nat :=
  if reachedRegelaltersgrenze then 12
  else if 55 ≤ ageYears && 20 ≤ yearsOfService then 18
  else if 50 ≤ ageYears && 15 ≤ yearsOfService then 15
  else 12

structure Dissolution where
  actor : String
  /-- Das Gericht stellt fest, dass das Arbeitsverhältnis durch die Kündigung
      nicht aufgelöst ist (§ 9 Abs. 1). -/
  courtFoundNotDissolved : Evidence := .yes
  /-- Dem Arbeitnehmer ist die Fortsetzung nicht zuzumuten (§ 9 Abs. 1 Satz 1). -/
  continuationUnreasonable : Evidence := .yes
  employeeApplication : Evidence := .yes
  employerApplication : Evidence := .no
  /-- Gründe, die eine den Betriebszwecken dienliche weitere Zusammenarbeit
      nicht erwarten lassen (§ 9 Abs. 1 Satz 2). -/
  employerGrounds : Evidence := .no
  /-- Abstrakte Tage (Ticks) für den Antragsschluss (§ 9 Abs. 1 Satz 3). -/
  applicationTick : Nat := 10
  closingHearingTick : Nat := 20
  courtSetDissolutionDate : Evidence := .yes
  dissolutionTick : Nat := 30
  sociallyJustifiedEndTick : Nat := 30
  ageYears : Nat := 40
  yearsOfService : Nat := 5
  reachedRegelaltersgrenze : Bool := false
  /-- Monatsverdienst nach § 10 Abs. 3 ist festgestellt (Eingabe). -/
  monthlyEarningsDetermined : Evidence := .yes
  monthlyEarnings : Nat := 3000
  requestedMonths : Nat := 12
  /-- Das Arbeitsverhältnis besteht nach der Entscheidung fort (§§ 11, 12). -/
  employmentContinues : Evidence := .no
  /-- Beträge zu § 11 Nr. 1 bis 3 (Eingaben, gleiche Einheit wie Monatsverdienst). -/
  interimEarned : Nat := 0
  earnableForgone : Nat := 0
  publicBenefits : Nat := 0
  newEmploymentEntered : Evidence := .no
  rechtskraftTick : Nat := 100
  /-- Erklärungszeitpunkt der Verweigerung; Postaufgabe ist Eingabe (§ 12 Satz 2). -/
  refusalTick : Nat := 105
  dismissalTick : Nat := 0
  newEmploymentStartTick : Nat := 80
  earningsClaimEndTick : Nat := 80
  extraordinaryRightUnaffected : Evidence := .yes
  extraordinaryInvalidityVia4To7Only : Evidence := .yes
  immoralTermination : Evidence := .no
  otherInvalidTermination : Evidence := .no
  deriving Repr

def Dissolution.maxSeverance (d : Dissolution) : Nat :=
  d.monthlyEarnings * capMonths d.ageYears d.yearsOfService d.reachedRegelaltersgrenze

def Dissolution.creditableTotal (d : Dissolution) : Nat :=
  d.interimEarned + d.earnableForgone + d.publicBenefits

def Dissolution.employeeDissolution (d : Dissolution) : Guard := .all [
  .fact "Das Gericht stellt fest, dass das Arbeitsverhältnis durch die Kündigung nicht aufgelöst ist" d.courtFoundNotDissolved [dissolutionEmployeeSource],
  .fact "Dem Arbeitnehmer ist die Fortsetzung des Arbeitsverhältnisses nicht zuzumuten" d.continuationUnreasonable [dissolutionEmployeeSource],
  .fact "Antrag des Arbeitnehmers auf Auflösung des Arbeitsverhältnisses" d.employeeApplication [dissolutionEmployeeSource],
  .check "Antrag bis zum Schluss der letzten mündlichen Verhandlung in der Berufungsinstanz gestellt" (d.applicationTick ≤ d.closingHearingTick)]

def Dissolution.employerDissolution (d : Dissolution) : Guard := .all [
  .fact "Das Gericht stellt fest, dass das Arbeitsverhältnis durch die Kündigung nicht aufgelöst ist" d.courtFoundNotDissolved [dissolutionEmployerSource],
  .fact "Antrag des Arbeitgebers auf die gleiche Entscheidung" d.employerApplication [dissolutionEmployerSource],
  .fact "Gründe, die eine den Betriebszwecken dienliche weitere Zusammenarbeit nicht erwarten lassen" d.employerGrounds [dissolutionEmployerSource],
  .check "Antrag bis zum Schluss der letzten mündlichen Verhandlung in der Berufungsinstanz gestellt" (d.applicationTick ≤ d.closingHearingTick)]

def Dissolution.dissolutionDateGuard (d : Dissolution) : Guard := .all [
  .fact "Das Gericht setzt den Zeitpunkt für die Auflösung des Arbeitsverhältnisses fest" d.courtSetDissolutionDate [dissolutionDateSource],
  .check "Festgesetzter Zeitpunkt ist der Zeitpunkt, an dem das Arbeitsverhältnis bei sozial gerechtfertigter Kündigung geendet hätte" (d.dissolutionTick == d.sociallyJustifiedEndTick)]

def Dissolution.withinCap (d : Dissolution) : Guard := .all [
  .fact "Monatsverdienst nach § 10 Abs. 3 festgestellt (Geld- und Sachbezüge bei maßgebender regelmäßiger Arbeitszeit im Monat des Endes nach § 9 Abs. 2)" d.monthlyEarningsDetermined [monthlyEarningsSource],
  .check "Beantragte Monatsverdienstzahl überschreitet die Höchstzahl des § 10 Abs. 1 und 2 nicht" (d.requestedMonths ≤ capMonths d.ageYears d.yearsOfService d.reachedRegelaltersgrenze),
  .check "Abfindungsbetrag überschreitet Monatsverdienst mal Höchstzahl nicht" (d.requestedMonths * d.monthlyEarnings ≤ d.maxSeverance)]

def Dissolution.creditingApplies (d : Dissolution) : Guard := .all [
  .fact "Das Arbeitsverhältnis besteht nach der Entscheidung des Gerichts fort" d.employmentContinues [creditingSource],
  .check "Anrechenbare Beträge nach § 11 Nr. 1 bis 3 vorhanden (anderweitig verdient, böswillig unterlassen oder öffentlich-rechtliche Leistungen)" (decide (0 < d.creditableTotal))]

def Dissolution.refusalApplies (d : Dissolution) : Guard := .all [
  .fact "Das Arbeitsverhältnis besteht nach der Entscheidung des Gerichts fort" d.employmentContinues [refusalSource],
  .fact "Der Arbeitnehmer ist inzwischen ein neues Arbeitsverhältnis eingegangen" d.newEmploymentEntered [refusalSource],
  .check "Verweigerung binnen einer Woche nach Rechtskraft (Tick = abstrakte Tage; Postaufgabe zählt als eingegebener Erklärungszeitpunkt)" (d.refusalTick ≤ d.rechtskraftTick + 7),
  .check "Entgangener Verdienst nur für die Zeit zwischen Entlassung und Eintritt in das neue Arbeitsverhältnis" (d.dismissalTick ≤ d.earningsClaimEndTick && d.earningsClaimEndTick ≤ d.newEmploymentStartTick)]

def Dissolution.extraordinaryApplies (d : Dissolution) : Guard := .all [
  .fact "Die Vorschriften über das Recht zur außerordentlichen Kündigung werden durch das KSchG nicht berührt" d.extraordinaryRightUnaffected [extraordinarySource],
  .fact "Rechtsunwirksamkeit einer außerordentlichen Kündigung nur nach Maßgabe des § 4 Satz 1 und der §§ 5 bis 7 geltend zu machen" d.extraordinaryInvalidityVia4To7Only [extraordinarySource]]

def Dissolution.immoralApplies (d : Dissolution) : Guard :=
  .fact "Die Kündigung verstößt gegen die guten Sitten" d.immoralTermination [immoralSource]

def Dissolution.otherInvalidExcludedApplies (d : Dissolution) : Guard :=
  .fact "Die Kündigung ist bereits aus anderen als den in § 1 Abs. 2 und 3 bezeichneten Gründen rechtsunwirksam" d.otherInvalidTermination [otherInvalidSource]

def Dissolution.findings (d : Dissolution) : List (Branch String) :=
  [⟨"kschg-9-dissolution-employee", [dissolutionEmployeeSource], d.actor,
     "Auflösung auf Antrag des Arbeitnehmers und angemessene Abfindung (§ 9 Abs. 1 Satz 1)", d.employeeDissolution, none⟩,
   ⟨"kschg-9-dissolution-employer", [dissolutionEmployerSource], d.actor,
     "Gleiche Entscheidung auf Antrag des Arbeitgebers (§ 9 Abs. 1 Satz 2)", d.employerDissolution, none⟩,
   ⟨"kschg-9-dissolution-date", [dissolutionDateSource], d.actor,
     s!"Festgesetzter Auflösungszeitpunkt, Tick {d.dissolutionTick} (§ 9 Abs. 2)", d.dissolutionDateGuard, none⟩,
   ⟨"kschg-10-severance-cap", [maxTwelveSource, elevatedCapsSource, monthlyEarningsSource], d.actor,
     s!"Abfindung bis zu {capMonths d.ageYears d.yearsOfService d.reachedRegelaltersgrenze} Monatsverdiensten, höchstens {d.maxSeverance} (§ 10)", d.withinCap, none⟩,
   ⟨"kschg-11-crediting", [creditingSource], d.actor,
     s!"Anrechnung von {d.creditableTotal} auf das geschuldete Arbeitsentgelt (§ 11)", d.creditingApplies, none⟩,
   ⟨"kschg-12-refusal-new-employment", [refusalSource], d.actor,
     "Verweigerung der Fortsetzung beim alten Arbeitgeber wirksam; Verdienst nur bis zum Eintritt in das neue Arbeitsverhältnis (§ 12)", d.refusalApplies, none⟩,
   ⟨"kschg-13-extraordinary-unaffected", [extraordinarySource], d.actor,
     "Recht zur außerordentlichen Kündigung unberührt; Unwirksamkeit nur nach § 4 Satz 1 und §§ 5 bis 7 (§ 13 Abs. 1)", d.extraordinaryApplies, none⟩,
   ⟨"kschg-13-immoral-termination", [immoralSource], d.actor,
     "§ 9 Abs. 1 Satz 1 und Abs. 2 sowie §§ 10 bis 12 finden entsprechende Anwendung (§ 13 Abs. 2)", d.immoralApplies, none⟩,
   ⟨"kschg-13-other-invalid-excluded", [otherInvalidSource], d.actor,
     "Dieser Abschnitt (mit Ausnahme der §§ 4 bis 7) findet keine Anwendung (§ 13 Abs. 3)", d.otherInvalidExcludedApplies, none⟩]

namespace Examples

def employeeCase : Dissolution := { actor := "Alex Beispiel" }
def employerCase : Dissolution :=
  { employeeCase with employeeApplication := .no, employerApplication := .yes, employerGrounds := .yes }
def continuationReasonableCase : Dissolution :=
  { employeeCase with continuationUnreasonable := .no }
def lateApplicationCase : Dissolution :=
  { employeeCase with applicationTick := 21 }
def elevatedCapCase : Dissolution :=
  { employeeCase with ageYears := 55, yearsOfService := 20, requestedMonths := 18 }
def reachedLimitCase : Dissolution :=
  { elevatedCapCase with reachedRegelaltersgrenze := true }
def creditingCase : Dissolution :=
  { employeeCase with employmentContinues := .yes, interimEarned := 1000, earnableForgone := 500, publicBenefits := 300 }
def refusalCase : Dissolution :=
  { creditingCase with newEmploymentEntered := .yes }
def lateRefusalCase : Dissolution :=
  { refusalCase with refusalTick := 108 }
def specialTerminationsCase : Dissolution :=
  { employeeCase with immoralTermination := .yes, otherInvalidTermination := .yes }

theorem cap_months_age_service_and_regelaltersgrenze :
    capMonths 49 20 false = 12 ∧
    capMonths 50 15 false = 15 ∧
    capMonths 54 20 false = 15 ∧
    capMonths 55 20 false = 18 ∧
    capMonths 55 19 false = 15 ∧
    capMonths 55 20 true = 12 ∧
    capMonths 50 14 false = 12 := by decide

theorem employee_dissolution_requires_court_finding_and_unreasonable_continuation :
    employeeCase.employeeDissolution.established ∧
    ({ employeeCase with continuationUnreasonable := .no } : Dissolution).employeeDissolution.established false ∧
    ({ employeeCase with employeeApplication := .no } : Dissolution).employeeDissolution.established false ∧
    ({ employeeCase with courtFoundNotDissolved := .no } : Dissolution).employeeDissolution.established false ∧
    ({ employeeCase with applicationTick := 21 } : Dissolution).employeeDissolution.established false := by decide

theorem employer_dissolution_requires_operational_grounds :
    employerCase.employerDissolution.established ∧
    ({ employerCase with employerGrounds := .no } : Dissolution).employerDissolution.established false ∧
    ({ employerCase with employerApplication := .no } : Dissolution).employerDissolution.established false ∧
    ({ employerCase with courtFoundNotDissolved := .no } : Dissolution).employerDissolution.established false := by decide

theorem dissolution_date_is_end_of_socially_justified_termination :
    employeeCase.dissolutionDateGuard.established ∧
    ({ employeeCase with dissolutionTick := 31 } : Dissolution).dissolutionDateGuard.established false ∧
    ({ employeeCase with courtSetDissolutionDate := .no } : Dissolution).dissolutionDateGuard.established false := by decide

theorem within_cap_and_maximum_amount :
    employeeCase.withinCap.established ∧
    elevatedCapCase.withinCap.established ∧
    reachedLimitCase.withinCap.established false ∧
    ({ employeeCase with requestedMonths := 13 } : Dissolution).withinCap.established false ∧
    ({ employeeCase with monthlyEarningsDetermined := .no } : Dissolution).withinCap.established false ∧
    employeeCase.maxSeverance = 36000 ∧
    elevatedCapCase.maxSeverance = 54000 := by decide

theorem crediting_requires_continuation_and_creditable_amount :
    creditingCase.creditingApplies.established ∧
    ({ creditingCase with employmentContinues := .no } : Dissolution).creditingApplies.established false ∧
    ({ creditingCase with interimEarned := 0, earnableForgone := 0, publicBenefits := 0 } : Dissolution).creditingApplies.established false ∧
    creditingCase.creditableTotal = 1800 := by decide

theorem refusal_within_one_week_earnings_only_until_new_job :
    refusalCase.refusalApplies.established ∧
    ({ refusalCase with refusalTick := 107 } : Dissolution).refusalApplies.established ∧
    ({ refusalCase with refusalTick := 108 } : Dissolution).refusalApplies.established false ∧
    ({ refusalCase with earningsClaimEndTick := 81 } : Dissolution).refusalApplies.established false ∧
    ({ refusalCase with newEmploymentEntered := .no } : Dissolution).refusalApplies.established false ∧
    ({ refusalCase with employmentContinues := .no } : Dissolution).refusalApplies.established false := by decide

theorem extraordinary_immoral_and_other_invalid_terminations :
    specialTerminationsCase.extraordinaryApplies.established ∧
    specialTerminationsCase.immoralApplies.established ∧
    specialTerminationsCase.otherInvalidExcludedApplies.established ∧
    ({ specialTerminationsCase with extraordinaryRightUnaffected := .no } : Dissolution).extraordinaryApplies.established false ∧
    ({ specialTerminationsCase with extraordinaryInvalidityVia4To7Only := .no } : Dissolution).extraordinaryApplies.established false ∧
    ({ specialTerminationsCase with immoralTermination := .no } : Dissolution).immoralApplies.established false ∧
    ({ specialTerminationsCase with otherInvalidTermination := .no } : Dissolution).otherInvalidExcludedApplies.established false := by decide

private def demo (id description : String) (d : Dissolution) : PackageCase :=
  ⟨"kschg-" ++ id, description, d.findings, none, [],
    ["Zumutbarkeit, Betriebszweckgründe, Gerichtsfeststellungen, Monatsverdienst, Beträge und Zeitpunkte sind Eingaben (Evidence/Nat/Bool); Tick-Werte sind abstrakte Tage, die Kalenderumrechnung ist Prämisse."]⟩

def cases : List PackageCase := [
  demo "9-employee" "Kündigung unwirksam festgestellt, Fortsetzung unzumutbar, Arbeitnehmer beantragt Auflösung." employeeCase,
  demo "9-employer" "Arbeitgeber beantragt Auflösung, weil betriebsdienliche Zusammenarbeit nicht zu erwarten ist." employerCase,
  demo "9-continuation-reasonable" "Fortsetzung des Arbeitsverhältnisses ist dem Arbeitnehmer zumutbar." continuationReasonableCase,
  demo "9-late-application" "Antrag erst nach Schluss der letzten mündlichen Verhandlung in der Berufungsinstanz." lateApplicationCase,
  demo "10-elevated-cap" "55 Jahre, 20 Dienstjahre, Regelaltersgrenze nicht erreicht, 18 Monatsverdienste beantragt." elevatedCapCase,
  demo "10-reached-limit" "55 Jahre, 20 Dienstjahre, aber Regelaltersgrenze erreicht, 18 Monatsverdienste beantragt." reachedLimitCase,
  demo "11-crediting" "Arbeitsverhältnis besteht fort, Zwischenverdienst und Leistungen werden angerechnet." creditingCase,
  demo "12-refusal" "Arbeitnehmer verweigert binnen einer Woche nach Rechtskraft die Fortsetzung beim alten Arbeitgeber." refusalCase,
  demo "12-late-refusal" "Verweigerung erst acht Tage nach Rechtskraft (Tick 108 statt höchstens 107)." lateRefusalCase,
  demo "13-special-terminations" "Sittenwidrige und sonstige rechtsunwirksame Kündigung; außerordentliche Kündigung unberührt." specialTerminationsCase
]

end Examples

def package : Package := ⟨"severance-dissolution", "Auflösung des Arbeitsverhältnisses durch Urteil, Abfindung und Anrechnung nach §§ 9–13 KSchG", Examples.cases⟩

end GermanLegalLean.KSchG.SeveranceDissolution
