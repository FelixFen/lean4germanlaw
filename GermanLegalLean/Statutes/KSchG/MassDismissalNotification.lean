import GermanLegalLean.Statutes.BGB.Package

namespace GermanLegalLean.KSchG.MassDismissalNotification

open BGB (Branch Package PackageCase)

abbrev tierOneSource := "kschg.17.1.notification-thresholds"
abbrev tierTwoSource := "kschg.17.1.notification-threshold-60-to-500"
abbrev tierThreeSource := "kschg.17.1.notification-threshold-500-plus"
abbrev worksCouncilSource := "kschg.17.2.works-council-information"
abbrev writtenSource := "kschg.17.3.written-notification-to-agency"
abbrev summarySource := "kschg.17.4.summary-dismissal-remains"
abbrev excludedSource := "kschg.17.5.excluded-persons"
abbrev oneMonthSource := "kschg.18.1.one-month-bar"
abbrev twoMonthsSource := "kschg.18.2.up-to-two-months"
abbrev renewedSource := "kschg.18.4.renewed-notification-90-days"
abbrev shortTimeSource := "kschg.19.1.short-time-work"
abbrev decisionBodySource := "kschg.20.1.decision-body-under-50"
abbrev centralSource := "kschg.21.1.central-decisions-over-500"
abbrev seasonalSource := "kschg.22.1.seasonal-businesses-exempt"

/-- Schwellen des § 17 Abs. 1: Anzeigepflicht innerhalb von 30 Kalendertagen. -/
def notificationRequired (employees dismissals : Nat) : Bool :=
  if decide (employees > 20) && decide (employees < 60) then decide (dismissals > 5)
  else if decide (employees ≥ 60) && decide (employees < 500) then
    decide (dismissals * 10 ≥ employees) || decide (dismissals > 25)
  else if decide (employees ≥ 500) then decide (dismissals ≥ 30)
  else false

def tierOneRequired (employees dismissals : Nat) : Bool :=
  decide (employees > 20) && decide (employees < 60) && decide (dismissals > 5)

def tierTwoRequired (employees dismissals : Nat) : Bool :=
  decide (employees ≥ 60) && decide (employees < 500) &&
    (decide (dismissals * 10 ≥ employees) || decide (dismissals > 25))

def tierThreeRequired (employees dismissals : Nat) : Bool :=
  decide (employees ≥ 500) && decide (dismissals ≥ 30)

def withinThirtyDays (windowDays : Nat) : Bool := decide (windowDays ≤ 30)

def afterOneMonth (receiptTick effectiveTick : Nat) : Bool :=
  decide (receiptTick + 30 ≤ effectiveTick)

def withinTwoMonths (months : Nat) : Bool := decide (months ≤ 2)

def renewedNotificationRequired (permissibleTick executionTick : Nat) : Bool :=
  decide (permissibleTick + 90 < executionTick)

def decisionBody (dismissals : Nat) : String :=
  if dismissals < 50 then "Geschäftsführung" else "Ausschuss"

def managementMayDecide (dismissals : Nat) : Bool := decide (dismissals < 50)

def committeeDecides (dismissals : Nat) : Bool := decide (50 ≤ dismissals)

def moreThanFiveHundred (dismissals : Nat) : Bool := decide (500 < dismissals)

structure MassNotification where
  employer : String
  employees : Nat := 100
  dismissals : Nat := 10
  dismissalWindowDays : Nat := 20
  worksCouncilInformedTimely : Evidence := .yes
  informedItems : List Nat := [1, 2, 3, 4, 5, 6]
  consultationHeld : Evidence := .yes
  notificationWritten : Evidence := .yes
  statementPresent : Evidence := .yes
  informedTwoWeeksBefore : Evidence := .yes
  consultationStatusPresented : Evidence := .yes
  summaryDismissal : Evidence := .yes
  excludedPerson : Evidence := .no
  receiptTick : Nat := 0
  effectiveTick : Nat := 65
  agencyConsent : Evidence := .no
  agencyBlockDetermined : Evidence := .yes
  agencyBlockMonths : Nat := 2
  permissibleTick : Nat := 60
  executionTick : Nat := 70
  cannotFullyEmploy : Evidence := .yes
  shortTimeWorkApproved : Evidence := .yes
  agencyDecision : Evidence := .yes
  transportBusiness : Evidence := .no
  seasonalBusiness : Evidence := .no
  dismissalCausedBySeasonalNature : Evidence := .no
  constructionPromoted : Evidence := .no
  deriving Repr

def MassNotification.tierOneGuard (m : MassNotification) : Guard := .all [
  .check "§ 17 Abs. 1 Nr. 1: mehr als 20 und weniger als 60 Arbeitnehmer, mehr als 5 Entlassungen"
    (tierOneRequired m.employees m.dismissals),
  .check "Entlassungen innerhalb von 30 Kalendertagen" (withinThirtyDays m.dismissalWindowDays)]

def MassNotification.tierTwoGuard (m : MassNotification) : Guard := .all [
  .check "§ 17 Abs. 1 Nr. 2: mindestens 60 und weniger als 500 Arbeitnehmer, 10 vom Hundert oder mehr als 25 Entlassungen"
    (tierTwoRequired m.employees m.dismissals),
  .check "Entlassungen innerhalb von 30 Kalendertagen" (withinThirtyDays m.dismissalWindowDays)]

def MassNotification.tierThreeGuard (m : MassNotification) : Guard := .all [
  .check "§ 17 Abs. 1 Nr. 3: mindestens 500 Arbeitnehmer, mindestens 30 Entlassungen"
    (tierThreeRequired m.employees m.dismissals),
  .check "Entlassungen innerhalb von 30 Kalendertagen" (withinThirtyDays m.dismissalWindowDays)]

def MassNotification.worksCouncilGuard (m : MassNotification) : Guard := .all [
  .check "Nach Absatz 1 anzeigepflichtige Entlassungen beabsichtigt"
    (notificationRequired m.employees m.dismissals),
  .fact "Betriebsrat rechtzeitig informiert und zweckdienliche Auskünfte erteilt (§ 17 Abs. 2 Satz 1)"
    m.worksCouncilInformedTimely [worksCouncilSource],
  .check "Schriftliche Unterrichtung über die Nummern 1 bis 6 des § 17 Abs. 2 Satz 1"
    ([1, 2, 3, 4, 5, 6].all fun n => m.informedItems.contains n),
  .fact "Möglichkeiten beraten, Entlassungen zu vermeiden oder einzuschränken und ihre Folgen zu mildern (§ 17 Abs. 2)"
    m.consultationHeld [worksCouncilSource]]

def MassNotification.writtenNotificationGuard (m : MassNotification) : Guard := .all [
  .check "Anzeigepflichtige Entlassungen nach § 17 Abs. 1"
    (notificationRequired m.employees m.dismissals),
  .fact "Die Anzeige an die Agentur für Arbeit ist schriftlich erstattet (§ 17 Abs. 3 Satz 2)"
    m.notificationWritten [writtenSource],
  .any [.fact "Stellungnahme des Betriebsrats zu den Entlassungen beigefügt (§ 17 Abs. 3 Satz 2)"
          m.statementPresent [writtenSource],
        .all [.deny (.fact "Stellungnahme des Betriebsrats liegt vor (§ 17 Abs. 3 Satz 3)"
                  m.statementPresent [writtenSource]),
              .fact "Glaubhaft gemacht: Betriebsrat mindestens zwei Wochen vor der Anzeige unterrichtet (§ 17 Abs. 3 Satz 3)"
                m.informedTwoWeeksBefore [writtenSource],
              .fact "Stand der Beratungen dargelegt (§ 17 Abs. 3 Satz 3)"
                m.consultationStatusPresented [writtenSource]]]]

def MassNotification.summaryGuard (m : MassNotification) : Guard :=
  .fact "Fristlose Entlassung liegt vor (§ 17 Abs. 4)" m.summaryDismissal [summarySource]

def MassNotification.excludedGuard (m : MassNotification) : Guard :=
  .fact "Entlassene Person ist ausgeschlossene Person im Sinne des § 17 Abs. 5 (Organmitglied, gesetzlicher Vertreter oder leitende Person mit Einstellungs- oder Entlassungsbefugnis)"
    m.excludedPerson [excludedSource]

def MassNotification.oneMonthGuard (m : MassNotification) : Guard := .all [
  .check "Entlassungen sind nach § 17 anzuzeigen" (notificationRequired m.employees m.dismissals),
  .any [.check "Ablauf eines Monats nach Eingang der Anzeige (30-Tage-Tick)"
          (afterOneMonth m.receiptTick m.effectiveTick),
        .fact "Zustimmung der Agentur für Arbeit erteilt, auch rückwirkend bis zum Tage der Antragstellung (§ 18 Abs. 1)"
          m.agencyConsent [oneMonthSource]]]

def MassNotification.twoMonthGuard (m : MassNotification) : Guard := .all [
  .fact "Agentur für Arbeit bestimmt im Einzelfall einen längeren Zeitraum (§ 18 Abs. 2)"
    m.agencyBlockDetermined [twoMonthsSource],
  .check "Bestimmter Zeitraum von längstens zwei Monaten" (withinTwoMonths m.agencyBlockMonths),
  .check "Wirksamkeit erst nach Ablauf der bestimmten Frist (receiptTick + Monate×30 ≤ effectiveTick)"
    (decide (m.receiptTick + m.agencyBlockMonths * 30 ≤ m.effectiveTick))]

def MassNotification.renewedGuard (m : MassNotification) : Guard := .all [
  .check "Voraussetzungen des § 17 Abs. 1 vorliegen" (notificationRequired m.employees m.dismissals),
  .check "Entlassungen nicht innerhalb von 90 Tagen nach dem zulässigen Zeitpunkt durchgeführt"
    (renewedNotificationRequired m.permissibleTick m.executionTick)]

def MassNotification.shortTimeGuard (m : MassNotification) : Guard := .all [
  .fact "Arbeitgeber kann die Arbeitnehmer bis zum Zeitpunkt des § 18 Abs. 1 und 2 nicht voll beschäftigen (§ 19 Abs. 1)"
    m.cannotFullyEmploy [shortTimeSource],
  .fact "Bundesagentur für Arbeit lässt Kurzarbeit für die Zwischenzeit zu (§ 19 Abs. 1)"
    m.shortTimeWorkApproved [shortTimeSource]]

def MassNotification.managementGuard (m : MassNotification) : Guard := .all [
  .check "Entscheidung nach § 18 Abs. 1 und 2 mit anzeigepflichtigen Entlassungen"
    (notificationRequired m.employees m.dismissals),
  .fact "Entscheidung der Agentur für Arbeit nach § 18 Abs. 1 und 2 (§ 20 Abs. 1)"
    m.agencyDecision [decisionBodySource],
  .check "Geschäftsführung nur, wenn die Zahl der Entlassungen weniger als 50 beträgt"
    (managementMayDecide m.dismissals)]

def MassNotification.committeeGuard (m : MassNotification) : Guard := .all [
  .check "Entscheidung nach § 18 Abs. 1 und 2 mit anzeigepflichtigen Entlassungen"
    (notificationRequired m.employees m.dismissals),
  .fact "Entscheidung der Agentur für Arbeit nach § 18 Abs. 1 und 2 (§ 20 Abs. 1)"
    m.agencyDecision [decisionBodySource],
  .check "Ausschuss, wenn die Zahl der Entlassungen mindestens 50 beträgt"
    (committeeDecides m.dismissals)]

def MassNotification.centralGuard (m : MassNotification) : Guard := .all [
  .fact "Betrieb gehört zum Geschäftsbereich des Bundesministers für Verkehr oder des Bundesministers für Post und Telekommunikation (§ 21)"
    m.transportBusiness [centralSource],
  .check "Mehr als 500 Arbeitnehmer sollen entlassen werden (§ 21)" (moreThanFiveHundred m.dismissals),
  .check "Anzeigepflichtige Entlassungen nach § 17 Abs. 1"
    (notificationRequired m.employees m.dismissals)]

def MassNotification.seasonalGuard (m : MassNotification) : Guard := .all [
  .fact "Saisonbetrieb oder Kampagne-Betrieb (§ 22 Abs. 1)" m.seasonalBusiness [seasonalSource],
  .fact "Entlassung ist durch die Eigenart des Betriebs bedingt (§ 22 Abs. 1)"
    m.dismissalCausedBySeasonalNature [seasonalSource],
  .deny (.fact "Baugewerbe mit geförderter ganzjähriger Beschäftigung (§ 22 Abs. 2)"
    m.constructionPromoted [seasonalSource])]

def MassNotification.findings (m : MassNotification) : List (Branch String) :=
  [⟨"kschg-17-notification-thresholds-20-to-60", [tierOneSource], m.employer,
      "Anzeige an die Agentur für Arbeit vor den Entlassungen erforderlich (§ 17 Abs. 1 Nr. 1)",
      m.tierOneGuard, none⟩,
   ⟨"kschg-17-notification-threshold-60-to-500", [tierTwoSource], m.employer,
      "Anzeige an die Agentur für Arbeit vor den Entlassungen erforderlich (§ 17 Abs. 1 Nr. 2)",
      m.tierTwoGuard, none⟩,
   ⟨"kschg-17-notification-threshold-500-plus", [tierThreeSource], m.employer,
      "Anzeige an die Agentur für Arbeit vor den Entlassungen erforderlich (§ 17 Abs. 1 Nr. 3)",
      m.tierThreeGuard, none⟩,
   ⟨"kschg-17-works-council-information", [worksCouncilSource], m.employer,
      "Betriebsrat rechtzeitig informiert, schriftlich über die Nummern 1 bis 6 unterrichtet und beraten (§ 17 Abs. 2)",
      m.worksCouncilGuard, none⟩,
   ⟨"kschg-17-written-notification-to-agency", [writtenSource], m.employer,
      "Schriftliche Anzeige an die Agentur für Arbeit mit Stellungnahme des Betriebsrats oder Satz-3-Auskunft (§ 17 Abs. 3)",
      m.writtenNotificationGuard, none⟩,
   ⟨"kschg-17-summary-dismissal-remains", [summarySource], m.employer,
      "Recht zur fristlosen Entlassung bleibt unberührt; fristlose Entlassungen bei der Mindestzahl nicht mitgerechnet (§ 17 Abs. 4)",
      m.summaryGuard, none⟩,
   ⟨"kschg-17-excluded-persons", [excludedSource], m.employer,
      "Betroffene Person gilt nicht als Arbeitnehmer im Sinne des § 17 Abs. 5",
      m.excludedGuard, none⟩,
   ⟨"kschg-18-one-month-bar", [oneMonthSource], m.employer,
      "Entlassungen vor Ablauf eines Monats nach Eingang der Anzeige nur mit Zustimmung der Agentur wirksam (§ 18 Abs. 1)",
      m.oneMonthGuard, none⟩,
   ⟨"kschg-18-up-to-two-months", [twoMonthsSource], m.employer,
      "Agentur kann bestimmen, dass Entlassungen nicht vor Ablauf von längstens zwei Monaten wirksam werden (§ 18 Abs. 2)",
      m.twoMonthGuard, none⟩,
   ⟨"kschg-18-renewed-notification-90-days", [renewedSource], m.employer,
      "Erneute Anzeige erforderlich, wenn Entlassungen nicht innerhalb von 90 Tagen nach dem zulässigen Zeitpunkt durchgeführt werden (§ 18 Abs. 4)",
      m.renewedGuard, none⟩,
   ⟨"kschg-19-short-time-work", [shortTimeSource], m.employer,
      "Bundesagentur kann für die Zwischenzeit Kurzarbeit zulassen (§ 19 Abs. 1)",
      m.shortTimeGuard, none⟩,
   ⟨"kschg-20-decision-body-under-50", [decisionBodySource], m.employer,
      s!"Entscheidungsträger: {decisionBody m.dismissals} (§ 20 Abs. 1)",
      m.managementGuard, none⟩,
   ⟨"kschg-20-committee-50-or-more", [decisionBodySource], m.employer,
      s!"Entscheidungsträger: {decisionBody m.dismissals} (§ 20 Abs. 1)",
      m.committeeGuard, none⟩,
   ⟨"kschg-21-central-decisions-over-500", [centralSource], m.employer,
      "Entscheidungen durch den bei der Zentrale gebildeten Ausschuss; Anzeigen an die Zentrale (§ 21)",
      m.centralGuard, none⟩,
   ⟨"kschg-22-seasonal-businesses-exempt", [seasonalSource], m.employer,
      "Vorschriften über die Anzeigepflicht finden keine Anwendung (§ 22 Abs. 1)",
      m.seasonalGuard, none⟩]

namespace Examples

def mainCase : MassNotification := { employer := "Musterbetrieb GmbH" }

def tierOneCase : MassNotification := { mainCase with employer := "Kleinbetrieb GmbH", employees := 59, dismissals := 6, dismissalWindowDays := 30 }

def tierThreeCase : MassNotification := { mainCase with employer := "Großbetrieb AG", employees := 500, dismissals := 30, dismissalWindowDays := 30 }

def belowThresholdCase : MassNotification := { mainCase with employer := "Kleinbetrieb GmbH", employees := 59, dismissals := 5, dismissalWindowDays := 10, effectiveTick := 10, agencyConsent := .no, agencyBlockDetermined := .no, agencyBlockMonths := 0, shortTimeWorkApproved := .no }

def earlyConsentCase : MassNotification := { mainCase with effectiveTick := 10, agencyConsent := .yes, agencyBlockDetermined := .no, agencyBlockMonths := 0, permissibleTick := 30, executionTick := 40 }

def renewalCase : MassNotification :=
  { mainCase with permissibleTick := 60, executionTick := 151 }

def committeeCase : MassNotification :=
  { mainCase with employer := "Mittelbetrieb GmbH", employees := 200, dismissals := 50 }

def centralCase : MassNotification := { mainCase with employer := "Verkehrsbetrieb GmbH", employees := 600, dismissals := 501, dismissalWindowDays := 30, transportBusiness := .yes, excludedPerson := .yes }

def seasonalCase : MassNotification := { mainCase with employer := "Saisonbetrieb GmbH", seasonalBusiness := .yes, dismissalCausedBySeasonalNature := .yes }

theorem notification_thresholds_by_employee_bands :
    notificationRequired 59 6 = true ∧
    notificationRequired 59 5 = false ∧
    notificationRequired 60 6 = true ∧
    notificationRequired 60 5 = false ∧
    notificationRequired 100 26 = true ∧
    notificationRequired 500 30 = true ∧
    notificationRequired 500 29 = false ∧
    notificationRequired 20 99 = false ∧
    tierOneRequired 59 6 = true ∧
    tierTwoRequired 100 10 = true ∧
    tierThreeRequired 600 501 = true := by decide

theorem tier_guards_and_thirty_day_window :
    mainCase.tierTwoGuard.established ∧
    tierOneCase.tierOneGuard.established ∧
    tierThreeCase.tierThreeGuard.established ∧
    belowThresholdCase.tierOneGuard.established false ∧
    belowThresholdCase.tierTwoGuard.established false ∧
    belowThresholdCase.tierThreeGuard.established false ∧
    ({ tierOneCase with dismissalWindowDays := 31 } : MassNotification).tierOneGuard.established false := by
  decide

theorem works_council_information_requires_all_six_items :
    mainCase.worksCouncilGuard.established ∧
    ({ mainCase with informedItems := [1, 2, 3] } : MassNotification).worksCouncilGuard.established false ∧
    ({ mainCase with worksCouncilInformedTimely := .no } : MassNotification).worksCouncilGuard.established false ∧
    ({ mainCase with consultationHeld := .no } : MassNotification).worksCouncilGuard.established false ∧
    ¬ ({ mainCase with worksCouncilInformedTimely := .unknown } : MassNotification).worksCouncilGuard.established := by
  decide

theorem written_notification_with_or_without_statement :
    mainCase.writtenNotificationGuard.established ∧
    ({ mainCase with statementPresent := .no, informedTwoWeeksBefore := .yes, consultationStatusPresented := .yes } : MassNotification).writtenNotificationGuard.established ∧
    ({ mainCase with statementPresent := .no, informedTwoWeeksBefore := .no } : MassNotification).writtenNotificationGuard.established false ∧
    ({ mainCase with notificationWritten := .no } : MassNotification).writtenNotificationGuard.established false := by
  decide

theorem summary_dismissal_and_excluded_persons :
    mainCase.summaryGuard.established ∧
    ({ mainCase with summaryDismissal := .no } : MassNotification).summaryGuard.established false ∧
    centralCase.excludedGuard.established ∧
    mainCase.excludedGuard.established false := by decide

theorem one_month_bar_by_time_or_consent :
    mainCase.oneMonthGuard.established ∧
    earlyConsentCase.oneMonthGuard.established ∧
    ({ mainCase with effectiveTick := 10, agencyConsent := .no } : MassNotification).oneMonthGuard.established false ∧
    afterOneMonth 0 30 = true ∧
    afterOneMonth 0 29 = false := by decide

theorem two_month_block_at_most :
    mainCase.twoMonthGuard.established ∧
    ({ mainCase with agencyBlockMonths := 3 } : MassNotification).twoMonthGuard.established false ∧
    ({ mainCase with agencyBlockDetermined := .no } : MassNotification).twoMonthGuard.established false ∧
    withinTwoMonths 2 = true ∧
    withinTwoMonths 3 = false := by decide

theorem renewed_notification_after_ninety_days :
    renewalCase.renewedGuard.established ∧
    mainCase.renewedGuard.established false ∧
    ({ renewalCase with executionTick := 150 } : MassNotification).renewedGuard.established false ∧
    renewedNotificationRequired 60 151 = true ∧
    renewedNotificationRequired 60 150 = false := by decide

theorem short_time_work_during_interim_period :
    mainCase.shortTimeGuard.established ∧
    ({ mainCase with shortTimeWorkApproved := .no } : MassNotification).shortTimeGuard.established false ∧
    ({ mainCase with cannotFullyEmploy := .no } : MassNotification).shortTimeGuard.established false := by
  decide

theorem decision_body_under_and_at_fifty :
    decisionBody 49 = "Geschäftsführung" ∧
    decisionBody 50 = "Ausschuss" ∧
    decisionBody 51 = "Ausschuss" ∧
    mainCase.managementGuard.established ∧
    committeeCase.managementGuard.established false ∧
    committeeCase.committeeGuard.established := by decide

theorem central_committee_over_five_hundred :
    centralCase.centralGuard.established ∧
    ({ centralCase with dismissals := 500 } : MassNotification).centralGuard.established false ∧
    ({ centralCase with transportBusiness := .no } : MassNotification).centralGuard.established false ∧
    moreThanFiveHundred 501 = true ∧
    moreThanFiveHundred 500 = false := by decide

theorem seasonal_businesses_exempt :
    seasonalCase.seasonalGuard.established ∧
    mainCase.seasonalGuard.established false ∧
    ({ seasonalCase with dismissalCausedBySeasonalNature := .no } : MassNotification).seasonalGuard.established false ∧
    ({ seasonalCase with constructionPromoted := .yes } : MassNotification).seasonalGuard.established false := by
  decide

private def demo (id description : String) (m : MassNotification) : PackageCase :=
  ⟨"kschg-" ++ id, description, m.findings, none, [],
    ["Arbeitnehmer- und Entlassungszahlen, Betriebsrat-Unterrichtung, Zustimmungen und Frist-Ticks sind Eingaben; ein Monat wird als 30 Ticks und die Kalenderumrechnung als Prämisse modelliert."]⟩

def cases : List PackageCase := [
  demo "17-main-tier2" "100 Arbeitnehmer und 10 Entlassungen innerhalb von 20 Tagen; Anzeige, Betriebsrat und Agentur-Fristen sind erfüllt." mainCase,
  demo "17-tier1-59-6" "59 Arbeitnehmer und 6 Entlassungen innerhalb von 30 Kalendertagen (Nr. 1)." tierOneCase,
  demo "17-tier3-500-30" "500 Arbeitnehmer und 30 Entlassungen innerhalb von 30 Kalendertagen (Nr. 3)." tierThreeCase,
  demo "17-below-threshold" "59 Arbeitnehmer und nur 5 Entlassungen; keine Anzeige nach § 17 Abs. 1 und keine Zustimmung nach § 18." belowThresholdCase,
  demo "18-early-consent" "Wirksamwerden bereits nach 10 Ticks, aber mit Zustimmung der Agentur nach § 18 Abs. 1." earlyConsentCase,
  demo "18-renewal-90" "Entlassungen werden erst 91 Ticks nach dem zulässigen Zeitpunkt durchgeführt; erneute Anzeige nach § 18 Abs. 4." renewalCase,
  demo "20-committee-50" "50 Entlassungen: Entscheidung durch den Ausschuss, nicht durch die Geschäftsführung (§ 20 Abs. 1)." committeeCase,
  demo "21-central-501" "Verkehrsbetrieb mit 501 Entlassungen: Zentrale entscheidet (§ 21); eine ausgeschlossene Leitungsperson ist betroffen (§ 17 Abs. 5)." centralCase,
  demo "22-seasonal" "Saisonbetrieb mit saisonbedingter Entlassung: Ausnahme nach § 22 Abs. 1." seasonalCase
]

end Examples

def package : Package :=
  ⟨"mass-dismissal-notification",
    "Anzeige bei Massenentlassungen, Entlassungssperre und Entscheidungen der Agentur nach §§ 17–22 KSchG",
    Examples.cases⟩

end GermanLegalLean.KSchG.MassDismissalNotification
