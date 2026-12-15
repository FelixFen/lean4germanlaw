import GermanLegalLean.Statutes.BGB.Package

namespace GermanLegalLean.BDSG.DataProtectionOfficers

open BGB (Branch Package PackageCase)

abbrev qualificationSource := "bdsg.5.3.1.appointment-based-on-qualification-and-expertise"
abbrev earlySource := "bdsg.6.1.1.early-and-proper-involvement"
abbrev resourcesSource := "bdsg.6.2.1.resources-and-access-provided"
abbrev positionSource := "bdsg.6.3.1.no-instructions-direct-report-no-disadvantage"
abbrev conflictSource := "bdsg.7.2.2.no-conflict-from-other-tasks"
abbrev thresholdSource := "bdsg.38.1.1.appointment-at-least-twenty-persons"
abbrev activitySource := "bdsg.38.1.2.appointment-for-dpia-or-commercial-processing-regardless-of-number"
abbrev mandatorySource := "bdsg.38.2.1.dismissal-protection-only-if-appointment-mandatory"

structure Appointment where
  body : String
  personsProcessing : Nat := 0
  dpiaRequired : Bool := false
  commercialTransfer : Bool := false
  marketOpinionResearch : Bool := false
  qualificationProven : Evidence := .unknown
  involvedEarly : Evidence := .unknown
  resourcesProvided : Evidence := .unknown
  accessGranted : Evidence := .unknown
  noInstructions : Evidence := .unknown
  reportsToHighestLevel : Evidence := .unknown
  notDisadvantagedForDuties : Evidence := .unknown
  noConflictFromOtherTasks : Evidence := .unknown
  appointmentMandatoryObs : Evidence := .unknown
  importantReason : Bool := false
  yearsSinceEnd : Nat := 0
  deriving Repr

/-- Schwelle des § 38 Abs. 1 Satz 1 BDSG: mindestens 20 Personen ständig mit
    automatisierter Verarbeitung beschäftigt. -/
def dpoRequiredThreshold (personsProcessing : Nat) : Bool := 20 ≤ personsProcessing

/-- Tätigkeitstatbestände des § 38 Abs. 1 Satz 2 BDSG: DSFA-pflichtige Verarbeitung
    oder geschäftsmäßige Übermittlung, anonymisierte Übermittlung oder Markt- und
    Meinungsforschung, jeweils unabhängig von der Zahl der Beschäftigten. -/
def activityMandatory (a : Appointment) : Bool :=
  a.dpiaRequired || a.commercialTransfer || a.marketOpinionResearch

/-- Verpflichtende Benennung nach § 38 Abs. 1 BDSG (Schwelle oder Tätigkeitstatbestand). -/
def mandatoryAppointment (a : Appointment) : Bool :=
  dpoRequiredThreshold a.personsProcessing || activityMandatory a

def Appointment.qualificationGuard (a : Appointment) : Guard := .all [
  .check "Die Stelle ist bezeichnet" !a.body.isEmpty,
  .fact "Benennung auf Grundlage beruflicher Qualifikation, insbesondere des Fachwissens auf dem Gebiet des Datenschutzrechts und der Datenschutzpraxis, sowie der Fähigkeit zur Erfüllung der Aufgaben nach § 7" a.qualificationProven [qualificationSource]]

def Appointment.earlyInvolvementGuard (a : Appointment) : Guard := .all [
  .check "Die Stelle ist bezeichnet" !a.body.isEmpty,
  .fact "Die oder der Datenschutzbeauftragte wird ordnungsgemäß und frühzeitig in alle mit dem Schutz personenbezogener Daten zusammenhängenden Fragen eingebunden" a.involvedEarly [earlySource]]

def Appointment.resourcesGuard (a : Appointment) : Guard := .all [
  .fact "Die für die Erfüllung der Aufgaben erforderlichen Ressourcen werden zur Verfügung gestellt" a.resourcesProvided [resourcesSource],
  .fact "Der Zugang zu personenbezogenen Daten und Verarbeitungsvorgängen wird gewährt" a.accessGranted [resourcesSource]]

def Appointment.independentPositionGuard (a : Appointment) : Guard := .all [
  .fact "Keine Anweisungen bezüglich der Ausübung der Aufgaben" a.noInstructions [positionSource],
  .fact "Unmittelbarer Bericht an die höchste Leitungsebene" a.reportsToHighestLevel [positionSource],
  .fact "Keine Abberufung oder Benachteiligung wegen der Erfüllung der Aufgaben" a.notDisadvantagedForDuties [positionSource]]

def Appointment.noConflictGuard (a : Appointment) : Guard := .all [
  .check "Die Stelle ist bezeichnet" !a.body.isEmpty,
  .fact "Andere Aufgaben und Pflichten führen nicht zu einem Interessenkonflikt" a.noConflictFromOtherTasks [conflictSource]]

def Appointment.thresholdGuard (a : Appointment) : Guard := .all [
  .check "In der Regel mindestens 20 Personen ständig mit der automatisierten Verarbeitung personenbezogener Daten beschäftigt" (dpoRequiredThreshold a.personsProcessing)]

def Appointment.activityGuard (a : Appointment) : Guard := .all [
  .any [
    .check "Verarbeitung unterliegt einer Datenschutz-Folgenabschätzung nach Artikel 35 DSGVO" a.dpiaRequired,
    .check "Geschäftsmäßige Verarbeitung zum Zweck der Übermittlung oder anonymisierten Übermittlung" a.commercialTransfer,
    .check "Geschäftsmäßige Verarbeitung für Zwecke der Markt- oder Meinungsforschung" a.marketOpinionResearch]]

/-- Kündigungsschutz nach § 6 Abs. 4 BDSG, über § 38 Abs. 2 BDSG nur bei verpflichtender
    Benennung anwendbar: Abberufung nur in entsprechender Anwendung des § 626 BGB;
    Kündigung innerhalb eines Jahres nach Ende der Tätigkeit unzulässig, außer bei
    wichtigem Grund. -/
def Appointment.dismissalProtectionGuard (a : Appointment) : Guard := .all [
  .fact "Die Benennung einer Datenschutzbeauftragten oder eines Datenschutzbeauftragten ist verpflichtend" a.appointmentMandatoryObs [mandatorySource],
  .check "Benennungspflicht nach § 38 Abs. 1 (Schwelle oder Tätigkeitstatbestand)" (mandatoryAppointment a),
  .check "Abberufung nur in entsprechender Anwendung des § 626 BGB: kein wichtiger Grund festgestellt" !a.importantReason,
  .check "Kündigung innerhalb eines Jahres nach Ende der Tätigkeit als Datenschutzbeauftragte oder Datenschutzbeauftragter" (a.yearsSinceEnd ≤ 1)]

def Appointment.findings (a : Appointment) : List (Branch String) :=
  [⟨"bdsg-dpo-qualification", [qualificationSource], a.body,
     s!"{a.body} benennt die Datenschutzbeauftragte oder den Datenschutzbeauftragten auf Grundlage der beruflichen Qualifikation, des Fachwissens und der Fähigkeit zur Erfüllung der Aufgaben nach § 7", a.qualificationGuard, none⟩,
   ⟨"bdsg-dpo-early-involvement", [earlySource], a.body,
     s!"{a.body} stellt sicher, dass die Datenschutzbeauftragte oder der Datenschutzbeauftragte ordnungsgemäß und frühzeitig eingebunden wird", a.earlyInvolvementGuard, none⟩,
   ⟨"bdsg-dpo-resources", [resourcesSource], a.body,
     s!"{a.body} stellt die erforderlichen Ressourcen und den Zugang zu personenbezogenen Daten und Verarbeitungsvorgängen zur Verfügung", a.resourcesGuard, none⟩,
   ⟨"bdsg-dpo-independent-position", [positionSource], a.body,
     s!"{a.body} gewährleistet Weisungsfreiheit, unmittelbaren Bericht an die höchste Leitungsebene und Schutz vor Abberufung oder Benachteiligung wegen der Aufgabenerfüllung", a.independentPositionGuard, none⟩,
   ⟨"bdsg-dpo-no-conflict", [conflictSource], a.body,
     s!"{a.body} stellt sicher, dass andere Aufgaben und Pflichten der Datenschutzbeauftragten oder des Datenschutzbeauftragten nicht zu einem Interessenkonflikt führen", a.noConflictGuard, none⟩,
   ⟨"bdsg-dpo-threshold-38", [thresholdSource], a.body,
     s!"Benennungspflicht nach § 38 Abs. 1 Satz 1 BDSG (mindestens 20 Personen; hier: {a.personsProcessing})", a.thresholdGuard, none⟩,
   ⟨"bdsg-dpo-activity-38", [activitySource], a.body,
     "Benennungspflicht unabhängig von der Anzahl der beschäftigten Personen nach § 38 Abs. 1 Satz 2 BDSG", a.activityGuard, none⟩,
   ⟨"bdsg-dpo-dismissal-protection", [mandatorySource], a.body,
     "Abberufung nur in entsprechender Anwendung des § 626 BGB zulässig; Kündigung innerhalb eines Jahres nach Ende der Tätigkeit unzulässig, außer bei wichtigem Grund (§ 38 Abs. 2 i.V.m. § 6 Abs. 4 BDSG)", a.dismissalProtectionGuard, none⟩]

namespace Examples

def controller : Appointment where
  body := "Beispiel GmbH"
  personsProcessing := 20
  qualificationProven := .yes
  involvedEarly := .yes
  resourcesProvided := .yes
  accessGranted := .yes
  noInstructions := .yes
  reportsToHighestLevel := .yes
  notDisadvantagedForDuties := .yes
  noConflictFromOtherTasks := .yes
  appointmentMandatoryObs := .yes

theorem threshold_boundary_at_twenty_persons :
    dpoRequiredThreshold 19 = false ∧ dpoRequiredThreshold 20 = true ∧
    ({ controller with personsProcessing := 19 } : Appointment).thresholdGuard.established = false ∧
    controller.thresholdGuard.established := by decide

theorem activity_mandates_appointment_regardless_of_number :
    ({ controller with personsProcessing := 3, dpiaRequired := true } : Appointment).activityGuard.established ∧
    mandatoryAppointment { controller with personsProcessing := 3, dpiaRequired := true } ∧
    ({ controller with personsProcessing := 2, commercialTransfer := true } : Appointment).activityGuard.established ∧
    ({ controller with personsProcessing := 1, marketOpinionResearch := true } : Appointment).activityGuard.established ∧
    ({ controller with personsProcessing := 3 } : Appointment).activityGuard.established = false ∧
    mandatoryAppointment { controller with personsProcessing := 19 } = false := by decide

theorem qualified_supported_position_and_resources :
    controller.qualificationGuard.established ∧
    controller.earlyInvolvementGuard.established ∧
    controller.resourcesGuard.established ∧
    controller.independentPositionGuard.established ∧
    controller.noConflictGuard.established ∧
    ({ controller with qualificationProven := .unknown } : Appointment).qualificationGuard.established = false ∧
    ({ controller with noInstructions := .no } : Appointment).independentPositionGuard.established = false := by decide

theorem one_year_dismissal_protection_window :
    controller.dismissalProtectionGuard.established ∧
    ({ controller with yearsSinceEnd := 1 } : Appointment).dismissalProtectionGuard.established ∧
    ({ controller with yearsSinceEnd := 2 } : Appointment).dismissalProtectionGuard.established = false ∧
    ({ controller with importantReason := true } : Appointment).dismissalProtectionGuard.established = false ∧
    ({ controller with appointmentMandatoryObs := .no } : Appointment).dismissalProtectionGuard.established = false := by decide

private def demo (id description : String) (a : Appointment) : PackageCase :=
  ⟨"bdsg-dpo-" ++ id, description, a.findings, none, [],
    ["Zahl der mit automatisierter Verarbeitung beschäftigten Personen, die Tätigkeitstatbestände des § 38 Abs. 1 Satz 2, Qualifikation, Einbindung, Ressourcen, Weisungsfreiheit, Berichtswege, Interessenkonflikte, wichtiger Grund und Zeit seit Ende der Tätigkeit sind festgestellt."]⟩

def cases : List PackageCase := [
  demo "qualification" "Die Datenschutzbeauftragte wird aufgrund festgestellter Qualifikation und Fachwissens benannt (§ 5 Abs. 3)." controller,
  demo "position" "Frühzeitige Einbindung, Ressourcen und Zugang, Weisungsfreiheit, Bericht an die höchste Leitung und Benachteiligungsverbot sind festgestellt (§ 6 Abs. 1 bis 3)." controller,
  demo "conflict" "Die Übertragung weiterer Aufgaben führt zu keinem Interessenkonflikt (§ 7 Abs. 2)." controller,
  demo "38-threshold-20" "20 Personen sind ständig mit automatisierter Verarbeitung beschäftigt; die Benennung ist verpflichtend (§ 38 Abs. 1 Satz 1)." controller,
  demo "38-threshold-19" "Nur 19 Personen sind ständig mit automatisierter Verarbeitung beschäftigt und kein Tätigkeitstatbestand des § 38 Abs. 1 Satz 2 liegt vor; keine Benennungspflicht aus der Zahl." { controller with personsProcessing := 19, appointmentMandatoryObs := .no },
  demo "38-dpia-3-persons" "Nur 3 Personen sind beschäftigt, aber eine Verarbeitung unterliegt der Datenschutz-Folgenabschätzung; Benennung unabhängig von der Anzahl (§ 38 Abs. 1 Satz 2)." { controller with personsProcessing := 3, dpiaRequired := true },
  demo "38-commercial-transfer" "Nur 2 Personen sind beschäftigt, personenbezogene Daten werden aber geschäftsmäßig zum Zweck der Übermittlung verarbeitet (§ 38 Abs. 1 Satz 2)." { controller with personsProcessing := 2, commercialTransfer := true },
  demo "dismissal-protection" "Die Benennung ist verpflichtend, kein wichtiger Grund liegt vor und die Kündigung soll unmittelbar nach Ende der Tätigkeit erfolgen; Kündigungsschutz nach § 38 Abs. 2 i.V.m. § 6 Abs. 4." controller,
  demo "dismissal-important-reason" "Ein wichtiger Grund liegt vor; Abberufung und Kündigung innerhalb eines Jahres sind ausnahmsweise zulässig (§ 38 Abs. 2 i.V.m. § 6 Abs. 4)." { controller with importantReason := true }
]

end Examples

def package : Package := ⟨"data-protection-officers","Datenschutzbeauftragte öffentlicher und nichtöffentlicher Stellen nach §§ 5, 6, 7, 38 BDSG",Examples.cases⟩

end GermanLegalLean.BDSG.DataProtectionOfficers
