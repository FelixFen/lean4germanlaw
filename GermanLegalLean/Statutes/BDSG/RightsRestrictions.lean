import GermanLegalLean.Statutes.BGB.Package

namespace GermanLegalLean.BDSG.RightsRestrictions

open BGB (Branch Package PackageCase)

abbrev noInfoTasksSource := "bdsg.32.1.1.no-information-public-tasks"
abbrev noInfoSafetySource := "bdsg.32.1.1.no-information-public-safety"
abbrev protectiveSource := "bdsg.32.2.1.protective-measures"
abbrev writtenRecordSource := "bdsg.32.2.2.written-record"
abbrev lateInfoSource := "bdsg.32.3.1.late-information-two-weeks"
abbrev noInfo33Source := "bdsg.33.1.1.no-information-public-body"
abbrev noAccessSource := "bdsg.34.1.1.no-access-retention-backup"
abbrev access34Source := "bdsg.34.4.1.access-conditions-nonautomated-public"
abbrev restriction35Source := "bdsg.35.1.2.restriction-instead-of-deletion"
abbrev retention35Source := "bdsg.35.3.1.retention-periods-bar-deletion"
abbrev objection36Source := "bdsg.36.1.1.objection-barred-public-interest-or-law"

/-- Festgestellte Umstände zu den Ausnahmen der §§ 32 bis 36 BDSG.
    Die Abwägungen (Gefährdungen, Interessenüberwiegen, Aufwände) sind
    Evidence-Eingaben; der Stelle-Typ (`isPublic`) und die Verarbeitungsart
    sind Bool-Felder. -/
structure Facts where
  person : String
  isPublic : Bool := false
  endangersPublicTasks : Evidence := .unknown
  endangersPublicSafety32 : Evidence := .unknown
  nonInformationInterestsPrevail : Evidence := .unknown
  protectiveMeasures : Evidence := .unknown
  writtenRecord : Evidence := .unknown
  temporaryObstacle : Bool := false
  daysAfterRemoval : Nat := 0
  endangers33 : Evidence := .unknown
  interestMustYield33 : Evidence := .unknown
  retentionOrBackupOnly : Evidence := .unknown
  disproportionateEffort34 : Evidence := .unknown
  otherPurposesExcluded : Evidence := .unknown
  automated : Bool := false
  inFileSystem : Bool := false
  locatingDetailsProvided : Evidence := .unknown
  effortNotDisproportionate34Abs4 : Evidence := .unknown
  nonAutomated35 : Evidence := .unknown
  disproportionateDeletionEffort : Evidence := .unknown
  lowDeletionInterest : Evidence := .unknown
  unlawfullyProcessed : Evidence := .unknown
  retentionPeriodsConflict : Evidence := .unknown
  compellingPublicInterestPrevails : Evidence := .unknown
  legalProvisionObliges : Evidence := .unknown
  deriving Repr

/-- § 32 Abs. 1: Keine Informationspflicht bei Gefährdung der Aufgabenerfüllung
    (Nr. 2, nur öffentliche Stellen) oder der öffentlichen Sicherheit (Nr. 3),
    wenn jeweils die Interessen des Verantwortlichen an der Nichterteilung überwiegen. -/
def Facts.noInformation32 (f : Facts) : Guard := .any [
  .all [
    .check "Öffentliche Stelle" f.isPublic,
    .fact "Die ordnungsgemäße Erfüllung der Aufgaben würde gefährdet" f.endangersPublicTasks [noInfoTasksSource],
    .fact "Die Interessen des Verantwortlichen an der Nichterteilung überwiegen" f.nonInformationInterestsPrevail [noInfoTasksSource]],
  .all [
    .fact "Die öffentliche Sicherheit oder Ordnung würde gefährdet oder dem Wohl des Bundes oder eines Landes Nachteile bereitet" f.endangersPublicSafety32 [noInfoSafetySource],
    .fact "Die Interessen des Verantwortlichen an der Nichterteilung überwiegen" f.nonInformationInterestsPrevail [noInfoSafetySource]]]

/-- § 32 Abs. 2: Schutzmaßnahmen und schriftliche Festhaltung der Gründe. -/
def Facts.safeguards32 (f : Facts) : Guard := .all [
  f.noInformation32,
  .fact "Geeignete Maßnahmen zum Schutz der berechtigten Interessen der betroffenen Person" f.protectiveMeasures [protectiveSource],
  .fact "Die Gründe für das Absehen von der Information sind schriftlich festgehalten" f.writtenRecord [writtenRecordSource]]

/-- § 32 Abs. 3: Nachholung der Information spätestens innerhalb von zwei Wochen
    (14 Tagen) nach Fortfall des vorübergehenden Hinderungsgrundes. -/
def Facts.lateInformation32 (f : Facts) : Guard := .all [
  f.noInformation32,
  .check "Die Benachrichtigung unterblieb wegen eines vorübergehenden Hinderungsgrundes" f.temporaryObstacle,
  .check "Nachholung spätestens innerhalb von zwei Wochen (14 Tagen) nach Fortfall des Hinderungsgrundes" (decide (f.daysAfterRemoval ≤ 14))]

/-- § 33 Abs. 1 Nr. 1: Keine Informationspflicht öffentlicher Stellen bei
    Gefährdung (Buchstabe a oder b als eine Eingabe), wenn das
    Informationsinteresse zurücktreten muss. -/
def Facts.noInformation33 (f : Facts) : Guard := .all [
  .check "Öffentliche Stelle" f.isPublic,
  .fact "Die Information würde die Aufgabenerfüllung, die öffentliche Sicherheit oder Ordnung gefährden oder dem Wohl des Bundes oder eines Landes Nachteile bereiten" f.endangers33 [noInfo33Source],
  .fact "Das Interesse der betroffenen Person an der Informationserteilung muss zurücktreten" f.interestMustYield33 [noInfo33Source]]

/-- § 34 Abs. 1 Nr. 2: Kein Auskunftsrecht bei Daten, die nur wegen
    Aufbewahrungsvorschriften gespeichert sind oder ausschließlich der
    Datensicherung oder Datenschutzkontrolle dienen, bei unverhältnismäßigem
    Aufwand und ausgeschlossenem anderen Zweck. -/
def Facts.noAccess34 (f : Facts) : Guard := .all [
  .fact "Die Daten sind nur wegen Aufbewahrungsvorschriften gespeichert oder dienen ausschließlich der Datensicherung oder Datenschutzkontrolle" f.retentionOrBackupOnly [noAccessSource],
  .fact "Die Auskunftserteilung würde einen unverhältnismäßigen Aufwand erfordern" f.disproportionateEffort34 [noAccessSource],
  .fact "Eine Verarbeitung zu anderen Zwecken ist durch technische und organisatorische Maßnahmen ausgeschlossen" f.otherPurposesExcluded [noAccessSource]]

/-- § 34 Abs. 4: Auskunft bei öffentlicher Stelle ohne automatisierte und
    ohne Dateisystem-Speicherung nur bei auffindbaren Angaben und
    verhältnismäßigem Aufwand. -/
def Facts.accessConditions34 (f : Facts) : Guard := .all [
  .check "Öffentliche Stelle" f.isPublic,
  .check "Keine automatisierte Verarbeitung" !f.automated,
  .check "Keine Speicherung in einem Dateisystem" !f.inFileSystem,
  .fact "Die betroffene Person macht Angaben, die das Auffinden der Daten ermöglichen" f.locatingDetailsProvided [access34Source],
  .fact "Der Aufwand steht nicht außer Verhältnis zum Informationsinteresse" f.effortNotDisproportionate34Abs4 [access34Source]]

/-- § 35 Abs. 1: Statt Löschung Einschränkung der Verarbeitung bei nicht
    automatisierter Verarbeitung mit unverhältnismäßigem Löschaufwand und
    geringem Löschinteresse; unrechtmäßige Verarbeitung schließt dies aus. -/
def Facts.restrictionInstead35 (f : Facts) : Guard := .all [
  .fact "Nicht automatisierte Datenverarbeitung mit besonderer Art der Speicherung" f.nonAutomated35 [restriction35Source],
  .fact "Löschung nur mit unverhältnismäßig hohem Aufwand möglich" f.disproportionateDeletionEffort [restriction35Source],
  .fact "Das Interesse der betroffenen Person an der Löschung ist als gering anzusehen" f.lowDeletionInterest [restriction35Source],
  .deny (.fact "Die personenbezogenen Daten wurden unrechtmäßig verarbeitet" f.unlawfullyProcessed [restriction35Source])]

/-- § 35 Abs. 3: Entsprechende Anwendung des Absatzes 1 bei entgegenstehenden
    Aufbewahrungsfristen. -/
def Facts.retentionBar35 (f : Facts) : Guard := .all [
  .fact "Einer Löschung stehen satzungsgemäße oder vertragliche Aufbewahrungsfristen entgegen" f.retentionPeriodsConflict [retention35Source]]

/-- § 36: Kein Widerspruchsrecht gegenüber öffentlichen Stellen bei
    überwiegendem zwingenden öffentlichen Interesse oder gesetzlicher
    Verarbeitungspflicht. -/
def Facts.objectionBarred36 (f : Facts) : Guard := .all [
  .check "Öffentliche Stelle" f.isPublic,
  .any [
    .fact "Ein zwingendes öffentliches Interesse überwiegt die Interessen der betroffenen Person" f.compellingPublicInterestPrevails [objection36Source],
    .fact "Eine Rechtsvorschrift verpflichtet zur Verarbeitung" f.legalProvisionObliges [objection36Source]]]

def Facts.findings (f : Facts) : List (Branch String) :=
  [⟨"bdsg-32-no-information", [noInfoTasksSource, noInfoSafetySource], f.person,
     "Die Information über die beabsichtigte Weiterverarbeitung unterbleibt", f.noInformation32, none⟩,
   ⟨"bdsg-32-safeguards", [noInfoTasksSource, noInfoSafetySource, protectiveSource, writtenRecordSource], f.person,
     "Geeignete Schutzmaßnahmen werden ergriffen und die Gründe schriftlich festgehalten", f.safeguards32, none⟩,
   ⟨"bdsg-32-late-information", [noInfoTasksSource, noInfoSafetySource, lateInfoSource], f.person,
     "Die Information wird spätestens innerhalb von zwei Wochen nach Fortfall des Hinderungsgrundes nachgeholt", f.lateInformation32, none⟩,
   ⟨"bdsg-33-no-information", [noInfo33Source], f.person,
     "Die Information der betroffenen Person unterbleibt", f.noInformation33, none⟩,
   ⟨"bdsg-34-no-access", [noAccessSource], f.person,
     "Das Auskunftsrecht besteht nicht", f.noAccess34, none⟩,
   ⟨"bdsg-34-access-conditions", [access34Source], f.person,
     "Auskunft wird unter den Voraussetzungen des § 34 Abs. 4 erteilt", f.accessConditions34, none⟩,
   ⟨"bdsg-35-restriction", [restriction35Source], f.person,
     "An die Stelle der Löschung tritt die Einschränkung der Verarbeitung", f.restrictionInstead35, none⟩,
   ⟨"bdsg-35-retention", [retention35Source], f.person,
     "§ 35 Abs. 1 gilt entsprechend; eine Löschung unterbleibt", f.retentionBar35, none⟩,
   ⟨"bdsg-36-objection-barred", [objection36Source], f.person,
     "Das Widerspruchsrecht besteht nicht", f.objectionBarred36, none⟩]

namespace Examples

def base : Facts := { person := "Beate Beispiel" }

theorem late_information_within_two_weeks_not_after_fifteen_days :
    let f : Facts := { base with endangersPublicSafety32 := .yes, nonInformationInterestsPrevail := .yes, temporaryObstacle := true, daysAfterRemoval := 14 }
    f.lateInformation32.established ∧ f.daysAfterRemoval = 14 ∧
    ({ f with daysAfterRemoval := 15 } : Facts).lateInformation32.established = false := by decide

theorem no_information32_needs_endangerment_and_prevailing_interests :
    ({ base with isPublic := true, endangersPublicTasks := .yes, nonInformationInterestsPrevail := .yes } : Facts).noInformation32.established ∧
    ({ base with endangersPublicSafety32 := .yes, nonInformationInterestsPrevail := .yes } : Facts).noInformation32.established ∧
    ({ base with endangersPublicSafety32 := .yes, nonInformationInterestsPrevail := .no } : Facts).noInformation32.established = false ∧
    ({ base with endangersPublicTasks := .yes, nonInformationInterestsPrevail := .yes, endangersPublicSafety32 := .no } : Facts).noInformation32.established = false := by decide

theorem safeguards32_need_measures_and_written_record :
    ({ base with endangersPublicSafety32 := .yes, nonInformationInterestsPrevail := .yes, protectiveMeasures := .yes, writtenRecord := .yes } : Facts).safeguards32.established ∧
    ({ base with endangersPublicSafety32 := .yes, nonInformationInterestsPrevail := .yes, protectiveMeasures := .yes, writtenRecord := .no } : Facts).safeguards32.established = false := by decide

theorem no_information33_needs_must_yield :
    ({ base with isPublic := true, endangers33 := .yes, interestMustYield33 := .yes } : Facts).noInformation33.established ∧
    ({ base with isPublic := true, endangers33 := .yes, interestMustYield33 := .no } : Facts).noInformation33.established = false ∧
    ({ base with endangers33 := .yes, interestMustYield33 := .yes } : Facts).noInformation33.established = false := by decide

theorem access34_bar_and_abs4_conditions :
    ({ base with retentionOrBackupOnly := .yes, disproportionateEffort34 := .yes, otherPurposesExcluded := .yes } : Facts).noAccess34.established ∧
    ({ base with retentionOrBackupOnly := .yes, disproportionateEffort34 := .no, otherPurposesExcluded := .yes } : Facts).noAccess34.established = false ∧
    ({ base with isPublic := true, locatingDetailsProvided := .yes, effortNotDisproportionate34Abs4 := .yes } : Facts).accessConditions34.established ∧
    ({ base with isPublic := true, locatingDetailsProvided := .no, effortNotDisproportionate34Abs4 := .yes } : Facts).accessConditions34.established = false := by decide

theorem restriction35_and_retention_bar :
    ({ base with nonAutomated35 := .yes, disproportionateDeletionEffort := .yes, lowDeletionInterest := .yes, unlawfullyProcessed := .no } : Facts).restrictionInstead35.established ∧
    ({ base with nonAutomated35 := .yes, disproportionateDeletionEffort := .yes, lowDeletionInterest := .yes, unlawfullyProcessed := .yes } : Facts).restrictionInstead35.established = false ∧
    ({ base with nonAutomated35 := .yes, disproportionateDeletionEffort := .yes, lowDeletionInterest := .no, unlawfullyProcessed := .no } : Facts).restrictionInstead35.established = false ∧
    ({ base with retentionPeriodsConflict := .yes } : Facts).retentionBar35.established ∧
    ({ base with retentionPeriodsConflict := .no } : Facts).retentionBar35.established = false := by decide

theorem objection36_any_of_interest_or_legal_duty :
    ({ base with isPublic := true, compellingPublicInterestPrevails := .yes, legalProvisionObliges := .no } : Facts).objectionBarred36.established ∧
    ({ base with isPublic := true, compellingPublicInterestPrevails := .no, legalProvisionObliges := .yes } : Facts).objectionBarred36.established ∧
    ({ base with isPublic := true, compellingPublicInterestPrevails := .no, legalProvisionObliges := .no } : Facts).objectionBarred36.established = false ∧
    ({ base with compellingPublicInterestPrevails := .yes, legalProvisionObliges := .no } : Facts).objectionBarred36.established = false := by decide

private def demo (id description : String) (f : Facts) : PackageCase :=
  ⟨"bdsg-rights-" ++ id, description, f.findings, none, [],
    ["Die in den Facts-Feldern festgestellten Umstände – insbesondere die Gefahren-, Interessen- und Aufwandsabwägungen – liegen als Eingaben vor."]⟩

def cases : List PackageCase := [
  demo "32-no-information" "Öffentliche Stelle: Aufgabenerfüllung gefährdet, Interessen des Verantwortlichen überwiegen."
    { base with isPublic := true, endangersPublicTasks := .yes, nonInformationInterestsPrevail := .yes },
  demo "32-information-refuted" "Keine Gefährdung der Aufgabenerfüllung oder der öffentlichen Sicherheit."
    { base with isPublic := true, endangersPublicTasks := .no, endangersPublicSafety32 := .no, nonInformationInterestsPrevail := .yes },
  demo "32-protective-measures" "Öffentliche Sicherheit gefährdet; Schutzmaßnahmen ergriffen und Gründe schriftlich festgehalten."
    { base with endangersPublicSafety32 := .yes, nonInformationInterestsPrevail := .yes, protectiveMeasures := .yes, writtenRecord := .yes },
  demo "32-late-information" "Vorübergehender Hinderungsgrund; Nachholung nach 14 Tagen."
    { base with endangersPublicSafety32 := .yes, nonInformationInterestsPrevail := .yes, temporaryObstacle := true, daysAfterRemoval := 14 },
  demo "32-late-information-too-late" "Vorübergehender Hinderungsgrund; Nachholung erst nach 15 Tagen."
    { base with endangersPublicSafety32 := .yes, nonInformationInterestsPrevail := .yes, temporaryObstacle := true, daysAfterRemoval := 15 },
  demo "33-no-information" "Öffentliche Stelle: Gefährdung festgestellt, Informationsinteresse muss zurücktreten."
    { base with isPublic := true, endangers33 := .yes, interestMustYield33 := .yes },
  demo "33-information-refuted" "Öffentliche Stelle: Informationsinteresse muss nicht zurücktreten."
    { base with isPublic := true, endangers33 := .yes, interestMustYield33 := .no },
  demo "34-no-access" "Daten nur zur Aufbewahrung oder Datensicherung; unverhältnismäßiger Aufwand; anderer Zweck ausgeschlossen."
    { base with retentionOrBackupOnly := .yes, disproportionateEffort34 := .yes, otherPurposesExcluded := .yes },
  demo "34-access-not-barred" "Auskunftserteilung erfordert keinen unverhältnismäßigen Aufwand."
    { base with retentionOrBackupOnly := .yes, disproportionateEffort34 := .no, otherPurposesExcluded := .yes },
  demo "34-access-conditions-met" "Öffentliche Stelle, nicht automatisiert, ohne Dateisystem; Angaben ermöglichen Auffinden, Aufwand verhältnismäßig."
    { base with isPublic := true, locatingDetailsProvided := .yes, effortNotDisproportionate34Abs4 := .yes },
  demo "34-access-conditions-missing" "Angaben ermöglichen das Auffinden der Daten nicht."
    { base with isPublic := true, locatingDetailsProvided := .no, effortNotDisproportionate34Abs4 := .yes },
  demo "35-restriction-instead-of-deletion" "Nicht automatisiert, hoher Löschaufwand, geringes Löschinteresse, Verarbeitung rechtmäßig."
    { base with nonAutomated35 := .yes, disproportionateDeletionEffort := .yes, lowDeletionInterest := .yes, unlawfullyProcessed := .no },
  demo "35-unlawful-processing" "Die Verarbeitung war unrechtmäßig; § 35 Abs. 1 findet keine Anwendung."
    { base with nonAutomated35 := .yes, disproportionateDeletionEffort := .yes, lowDeletionInterest := .yes, unlawfullyProcessed := .yes },
  demo "35-retention-periods-bar-deletion" "Einer Löschung stehen Aufbewahrungsfristen entgegen."
    { base with retentionPeriodsConflict := .yes },
  demo "35-deletion-not-barred-by-retention" "Keine Aufbewahrungsfrist steht der Löschung entgegen."
    { base with retentionPeriodsConflict := .no },
  demo "36-objection-barred-interest" "Zwingendes öffentliches Interesse überwiegt."
    { base with isPublic := true, compellingPublicInterestPrevails := .yes, legalProvisionObliges := .no },
  demo "36-objection-barred-by-law" "Rechtsvorschrift verpflichtet zur Verarbeitung."
    { base with isPublic := true, compellingPublicInterestPrevails := .no, legalProvisionObliges := .yes },
  demo "36-objection-open" "Kein überwiegendes öffentliches Interesse und keine Rechtspflicht."
    { base with isPublic := true, compellingPublicInterestPrevails := .no, legalProvisionObliges := .no }
]

end Examples

def package : Package := ⟨"rights-restrictions","Informationspflichten, Auskunft, Löschung/Einschränkung und Widerspruch nach §§ 32–36 BDSG",Examples.cases⟩

end GermanLegalLean.BDSG.RightsRestrictions
