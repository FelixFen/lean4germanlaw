import GermanLegalLean.Statutes.BGB.Package

namespace GermanLegalLean.KSchG.ComplaintDeadlines

open BGB (Branch Package PackageCase)

abbrev actionSource := "kschg.4.1.action-within-three-weeks"
abbrev behoerdeSource := "kschg.4.1.behoerde-frist-start"
abbrev preventedSource := "kschg.5.1.late-admission-prevented"
abbrev pregnancySource := "kschg.5.1.pregnancy-knowledge"
abbrev applicationSource := "kschg.5.2.application-with-action"
abbrev twoWeeksSource := "kschg.5.3.two-weeks-and-six-months"
abbrev jointSource := "kschg.5.4.joint-procedure-interim-judgment"
abbrev extendedSource := "kschg.6.1.extended-invocation-new-grounds"
abbrev deemedEffectiveSource := "kschg.7.1.deemed-effective-if-not-timely"
abbrev restorationSource := "kschg.8.1.restoration-of-conditions"

/-- Frist- und Verfahrensangaben zu §§ 4 bis 8 KSchG.

Ticks sind abstrakte Nat-Tage; für § 5 Abs. 3 werden zusätzlich getrennte
Monatszählungen geführt. Ob eine Verhinderung trotz aller zumutbaren
Sorgfalt, eine behördliche Zustimmungsbedürftigkeit, eine späte
Schwangerschaftskenntnis ohne eigenes Vertreten, die Verbindung des
Antrags mit der Klage, eine Beschränkung auf den Antrag oder die
gerichtliche Feststellung nach § 8 vorliegen, sind Evidence-Prämissen. -/
structure Klage where
  actor : String
  zugangTick : Nat := 0
  klageTick : Nat := 0
  /-- Bekanntgabe-Tick der Behördenentscheidung (§ 4 Satz 4); `none` ohne sie. -/
  startTick : Option Nat := none
  behoerdeZustimmung : Evidence := .no
  preventedDespiteCare : Evidence := .no
  pregnancyKnowledgeLate : Evidence := .no
  antragMitKlageVerbunden : Evidence := .no
  antragTick : Nat := 0
  hindernisBehobenTick : Nat := 0
  antragMonth : Nat := 0
  fristEndeMonth : Nat := 0
  gerichtBeschraenktAufAntrag : Evidence := .no
  neueGruendeBisSchluss : Evidence := .no
  newGroundsAfterDeadline : Bool := false
  newGroundsTick : Option Nat := none
  verhandlungsSchlussTick : Option Nat := none
  gerichtFeststellungSozialUngerechtfertigt : Evidence := .no
  deriving Repr

/-- Maßgeblicher Fristbeginn: Bekanntgabe, falls angegeben, sonst Zugang. -/
def Klage.effectiveStartTick (k : Klage) : Nat :=
  match k.startTick with
  | some s => max k.zugangTick s
  | none => k.zugangTick

def Klage.timelyAction (k : Klage) : Guard :=
  .check "Klage innerhalb von drei Wochen nach Zugang bzw. ab Bekanntgabe (§ 4)"
    (k.klageTick <= k.effectiveStartTick + 21)

def Klage.authorityTriggeredStart (k : Klage) : Guard := .all [
  .fact "Die Kündigung bedarf der Zustimmung einer Behörde (§ 4 Satz 4)" k.behoerdeZustimmung [behoerdeSource],
  .check "Bekanntgabe-Tick ist angegeben" k.startTick.isSome,
  .check "Klage innerhalb von drei Wochen ab Bekanntgabe der Behördenentscheidung"
    (k.klageTick <= k.effectiveStartTick + 21)]

def Klage.preventedGround (k : Klage) : Guard :=
  .fact "Trotz Anwendung aller zumutbaren Sorgfalt an der rechtzeitigen Klage verhindert (§ 5 Abs. 1 Satz 1)"
    k.preventedDespiteCare [preventedSource]

def Klage.pregnancyGround (k : Klage) : Guard :=
  .fact "Kenntnis der Schwangerschaft aus einem nicht zu vertretenden Grund erst nach Ablauf der Frist des § 4 Satz 1 (§ 5 Abs. 1 Satz 2)"
    k.pregnancyKnowledgeLate [pregnancySource]

def Klage.applicationWithAction (k : Klage) : Guard :=
  .fact "Antrag ist mit der Klageerhebung verbunden bzw. nimmt auf die eingereichte Klage Bezug und enthält Tatsachen und Glaubhaftmachungsmittel (§ 5 Abs. 2)"
    k.antragMitKlageVerbunden [applicationSource]

/-- Zwei getrennte Nat-Uhren: Tage für die Zweiwochenfrist, Monate für die
Sechsmonatsfrist ab Ende der versäumten Frist (§ 5 Abs. 3). -/
def Klage.applicationTimely (k : Klage) : Guard := .all [
  .check "Antrag innerhalb von zwei Wochen nach Behebung des Hindernisses (§ 5 Abs. 3 Satz 1)"
    (k.antragTick <= k.hindernisBehobenTick + 14),
  .check "Antrag nicht nach Ablauf von sechs Monaten ab Ende der versäumten Frist (§ 5 Abs. 3 Satz 2)"
    (k.antragMonth <= k.fristEndeMonth + 6)]

def Klage.lateAdmissionAfterPrevention (k : Klage) : Guard :=
  .all [k.preventedGround, k.applicationWithAction, k.applicationTimely]

def Klage.lateAdmissionAfterPregnancy (k : Klage) : Guard :=
  .all [k.pregnancyGround, k.applicationWithAction, k.applicationTimely]

def Klage.lateAdmission (k : Klage) : Guard :=
  .any [k.lateAdmissionAfterPrevention, k.lateAdmissionAfterPregnancy]

def Klage.jointProcedureInterim (k : Klage) : Guard := .all [
  k.lateAdmission,
  .fact "Das Arbeitsgericht beschränkt das Verfahren zunächst auf die Verhandlung und Entscheidung über den Antrag, Entscheidung durch Zwischenurteil (§ 5 Abs. 4)"
    k.gerichtBeschraenktAufAntrag [jointSource]]

def Klage.extendedInvocation (k : Klage) : Guard := .all [
  k.timelyAction,
  .fact "Berufung auf innerhalb der Klagefrist nicht geltend gemachte Gründe bis zum Schluss der mündlichen Verhandlung erster Instanz (§ 6)"
    k.neueGruendeBisSchluss [extendedSource],
  .check "Neue Gründe wurden nach Ablauf der Klagefrist geltend gemacht" k.newGroundsAfterDeadline,
  .check "Neue Gründe bis zum Schluss der mündlichen Verhandlung erster Instanz"
    (k.newGroundsTick.isSome && k.verhandlungsSchlussTick.isSome &&
      k.newGroundsTick.getD 0 <= k.verhandlungsSchlussTick.getD 0)]

def Klage.timelyAssertion (k : Klage) : Guard :=
  .any [k.timelyAction, k.lateAdmission]

def Klage.deemedEffective (k : Klage) : Guard :=
  .deny k.timelyAssertion

def Klage.restoration (k : Klage) : Guard :=
  .fact "Das Gericht stellt fest, dass die Änderung der Arbeitsbedingungen sozial ungerechtfertigt ist (§ 8)"
    k.gerichtFeststellungSozialUngerechtfertigt [restorationSource]

def Klage.findings (k : Klage) : List (Branch String) :=
  [⟨"kschg-4-action-within-three-weeks", [actionSource], k.actor,
      "Die Klage auf Feststellung, dass das Arbeitsverhältnis durch die Kündigung nicht aufgelöst ist, ist innerhalb von drei Wochen erhoben (§ 4 Satz 1)",
      k.timelyAction, none⟩,
   ⟨"kschg-4-behoerde-frist-start", [behoerdeSource, actionSource], k.actor,
      "Die Frist zur Anrufung des Arbeitsgerichts läuft erst ab Bekanntgabe der Entscheidung der Behörde an den Arbeitnehmer (§ 4 Satz 4)",
      k.authorityTriggeredStart, none⟩,
   ⟨"kschg-5-late-admission-prevented", [preventedSource, applicationSource, twoWeeksSource], k.actor,
      "Die Klage ist auf Antrag nachträglich zuzulassen, weil der Arbeitnehmer trotz aller zumutbaren Sorgfalt verhindert war (§ 5 Abs. 1 Satz 1)",
      k.lateAdmissionAfterPrevention, none⟩,
   ⟨"kschg-5-pregnancy-knowledge", [pregnancySource, applicationSource, twoWeeksSource], k.actor,
      "Die Klage ist auf Antrag nachträglich zuzulassen, weil die Arbeitnehmerin von der Schwangerschaft erst nach Ablauf der Frist ohne eigenes Vertreten Kenntnis erlangt hat (§ 5 Abs. 1 Satz 2)",
      k.lateAdmissionAfterPregnancy, none⟩,
   ⟨"kschg-5-application-with-action", [applicationSource, preventedSource, pregnancySource, twoWeeksSource], k.actor,
      "Der Antrag auf nachträgliche Zulassung ist mit der Klageerhebung zu verbinden bzw. nimmt auf die eingereichte Klage Bezug und enthält die begründenden Tatsachen und Glaubhaftmachungsmittel (§ 5 Abs. 2)",
      k.lateAdmission, none⟩,
   ⟨"kschg-5-two-weeks-and-six-months", [twoWeeksSource], k.actor,
      "Der Antrag ist nur innerhalb von zwei Wochen nach Behebung des Hindernisses und nicht nach Ablauf von sechs Monaten ab Ende der versäumten Frist zulässig (§ 5 Abs. 3)",
      k.applicationTimely, none⟩,
   ⟨"kschg-5-joint-procedure-interim-judgment", [jointSource, preventedSource, pregnancySource, applicationSource, twoWeeksSource], k.actor,
      "Das Verfahren über den Antrag ist mit dem Verfahren über die Klage zu verbinden; bei Beschränkung zunächst auf den Antrag ergeht die Entscheidung durch Zwischenurteil (§ 5 Abs. 4)",
      k.jointProcedureInterim, none⟩,
   ⟨"kschg-6-extended-invocation-new-grounds", [extendedSource, actionSource], k.actor,
      "Der Arbeitnehmer kann sich bis zum Schluss der mündlichen Verhandlung erster Instanz auch auf innerhalb der Klagefrist nicht geltend gemachte Gründe berufen (§ 6)",
      k.extendedInvocation, none⟩,
   ⟨"kschg-7-deemed-effective-if-not-timely", [deemedEffectiveSource, actionSource, preventedSource, pregnancySource, applicationSource, twoWeeksSource], k.actor,
      "Wird die Rechtsunwirksamkeit nicht rechtzeitig geltend gemacht, gilt die Kündigung als von Anfang an rechtswirksam; ein Vorbehalt nach § 2 erlischt (§ 7)",
      k.deemedEffective, none⟩,
   ⟨"kschg-8-restoration-of-conditions", [restorationSource], k.actor,
      "Die Änderungskündigung gilt als von Anfang an rechtsunwirksam, wenn das Gericht feststellt, dass die Änderung der Arbeitsbedingungen sozial ungerechtfertigt ist (§ 8)",
      k.restoration, none⟩]

namespace Examples

def timely : Klage := { actor := "Anna Behr", zugangTick := 0, klageTick := 10 }
def late : Klage := { actor := "Ben Roth", zugangTick := 0, klageTick := 30 }
def authority : Klage :=
  { actor := "Clara Wolf", zugangTick := 0, klageTick := 30, startTick := some 20, behoerdeZustimmung := .yes }
def prevented : Klage :=
  { actor := "David Lang", zugangTick := 0, klageTick := 40, preventedDespiteCare := .yes,
    antragMitKlageVerbunden := .yes, antragTick := 50, hindernisBehobenTick := 45,
    antragMonth := 3, fristEndeMonth := 0 }
def pregnancy : Klage :=
  { prevented with actor := "Eva Stein", preventedDespiteCare := .no, pregnancyKnowledgeLate := .yes }
def joint : Klage :=
  { prevented with actor := "Frank Kurz", gerichtBeschraenktAufAntrag := .yes }
def lateApplication : Klage :=
  { prevented with actor := "Greta Mohr", antragTick := 100 }
def extended : Klage :=
  { actor := "Hanna Selig", zugangTick := 0, klageTick := 10, neueGruendeBisSchluss := .yes,
    newGroundsAfterDeadline := true, newGroundsTick := some 20, verhandlungsSchlussTick := some 30 }
def restoration : Klage :=
  { timely with actor := "Jonas Beck", gerichtFeststellungSozialUngerechtfertigt := .yes }

theorem timely_action_within_three_weeks :
    timely.timelyAction.established ∧
    ({ timely with klageTick := 21 } : Klage).timelyAction.established ∧
    authority.timelyAction.established ∧
    late.timelyAction.established false ∧
    ({ timely with klageTick := 22 } : Klage).timelyAction.established false := by decide

theorem authority_approval_shifts_frist_start :
    authority.effectiveStartTick = 20 ∧
    timely.effectiveStartTick = 0 ∧
    authority.authorityTriggeredStart.established ∧
    ({ authority with behoerdeZustimmung := .no } : Klage).authorityTriggeredStart.established false ∧
    ({ authority with behoerdeZustimmung := .unknown } : Klage).authorityTriggeredStart.established = false ∧
    ({ authority with klageTick := 50 } : Klage).authorityTriggeredStart.established false ∧
    ({ authority with startTick := none } : Klage).authorityTriggeredStart.established false := by decide

theorem late_admission_after_prevention :
    prevented.lateAdmissionAfterPrevention.established ∧
    ({ prevented with preventedDespiteCare := .no } : Klage).lateAdmissionAfterPrevention.established false ∧
    ({ prevented with antragMitKlageVerbunden := .no } : Klage).lateAdmissionAfterPrevention.established false ∧
    ({ prevented with antragTick := 60 } : Klage).lateAdmissionAfterPrevention.established false ∧
    pregnancy.lateAdmissionAfterPrevention.established false := by decide

theorem pregnancy_knowledge_late_admission :
    pregnancy.lateAdmissionAfterPregnancy.established ∧
    ({ pregnancy with pregnancyKnowledgeLate := .no } : Klage).lateAdmissionAfterPregnancy.established false ∧
    ({ pregnancy with antragTick := 60 } : Klage).lateAdmissionAfterPregnancy.established false ∧
    prevented.lateAdmissionAfterPregnancy.established false := by decide

theorem application_must_be_combined_with_action :
    prevented.lateAdmission.established ∧
    pregnancy.lateAdmission.established ∧
    ({ prevented with antragMitKlageVerbunden := .no } : Klage).applicationWithAction.established false ∧
    ({ prevented with antragMitKlageVerbunden := .no } : Klage).lateAdmission.established false ∧
    ({ prevented with antragMitKlageVerbunden := .unknown } : Klage).applicationWithAction.established = false := by decide

theorem application_within_two_weeks_and_six_months :
    prevented.applicationTimely.established ∧
    ({ prevented with antragTick := 59, antragMonth := 6 } : Klage).applicationTimely.established ∧
    ({ prevented with antragTick := 60 } : Klage).applicationTimely.established false ∧
    ({ prevented with antragMonth := 7 } : Klage).applicationTimely.established false ∧
    lateApplication.applicationTimely.established false := by decide

theorem joint_procedure_and_interim_judgment :
    joint.jointProcedureInterim.established ∧
    ({ joint with gerichtBeschraenktAufAntrag := .no } : Klage).jointProcedureInterim.established false ∧
    prevented.jointProcedureInterim.established false := by decide

theorem extended_invocation_new_grounds :
    extended.extendedInvocation.established ∧
    ({ extended with klageTick := 30 } : Klage).extendedInvocation.established false ∧
    ({ extended with neueGruendeBisSchluss := .no } : Klage).extendedInvocation.established false ∧
    ({ extended with newGroundsTick := some 40 } : Klage).extendedInvocation.established false ∧
    ({ extended with verhandlungsSchlussTick := some 15 } : Klage).extendedInvocation.established false ∧
    ({ extended with newGroundsAfterDeadline := false } : Klage).extendedInvocation.established false := by decide

theorem deemed_effective_if_not_timely :
    late.deemedEffective.established ∧
    lateApplication.deemedEffective.established ∧
    timely.deemedEffective.established false ∧
    prevented.deemedEffective.established false ∧
    pregnancy.deemedEffective.established false := by decide

theorem restoration_when_court_finds_socially_unjustified :
    restoration.restoration.established ∧
    timely.restoration.established false ∧
    ({ restoration with gerichtFeststellungSozialUngerechtfertigt := .unknown } : Klage).restoration.established = false := by decide

private def demo (id description : String) (k : Klage) : PackageCase :=
  ⟨"kschg-" ++ id, description, k.findings, none, [],
    ["Frist-Ticks als abstrakte Nat-Tage sowie getrennte Monatszählungen für § 5 Abs. 3; Zugangs-, Bekanntgabe-, Hindernis- und Verhandlungsschluss-Zeitpunkte, Verhinderung, Schwangerschaftskenntnis, Verbindung des Antrags mit der Klage, Beschränkung auf den Antrag und die Feststellung nach § 8 sind als Prämissen gesetzt."]⟩

def cases : List PackageCase := [
  demo "4-timely-action" "Klage zehn Tage nach Zugang der schriftlichen Kündigung." timely,
  demo "4-behoerde-start" "Kündigung mit Behördenzustimmung; Klage 30 Tage nach Zugang, aber innerhalb von drei Wochen ab Bekanntgabe am Tag 20." authority,
  demo "4-late-deemed-effective" "Klage erst am Tag 30 und ohne Nachzulassungsgrund." late,
  demo "5-prevented-late-admission" "Arbeitnehmer trotz zumutbarer Sorgfalt verhindert; Antrag fünf Tage nach Hindernisbehebung und im dritten Monat." prevented,
  demo "5-pregnancy-late-admission" "Arbeitnehmerin erfährt erst nach Fristablauf ohne eigenes Vertreten von der Schwangerschaft; Antrag fristgerecht." pregnancy,
  demo "5-joint-interim-judgment" "Gericht beschränkt das verbundene Verfahren zunächst auf den Zulassungsantrag." joint,
  demo "5-late-application" "Antrag erst lange nach Behebung des Hindernisses gestellt." lateApplication,
  demo "6-extended-new-grounds" "Fristgerechte Klage; neue Gründe werden vor Schluss der mündlichen Verhandlung erster Instanz geltend gemacht." extended,
  demo "8-restoration" "Gericht stellt die soziale Ungerechtfertigtheit der Änderung der Arbeitsbedingungen fest." restoration
]

end Examples

def package : Package := ⟨"complaint-deadlines", "Anrufung des Arbeitsgerichts, verspätete Klage, verlängerte Anrufungsfrist, Wirksamwerden und Wiederherstellung nach §§ 4–8 KSchG", Examples.cases⟩

end GermanLegalLean.KSchG.ComplaintDeadlines
