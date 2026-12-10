import GermanLegalLean.Statutes.HGB.LegalEntityRegisterChanges
import GermanLegalLean.Statutes.HGB.LegalEntityRegistrationCases

namespace GermanLegalLean.HGB.LegalEntityRegisterChanges

namespace Examples

def entity := LegalEntityRegistration.Examples.entity
def original := LegalEntityRegistration.Examples.entry

def ordinary : Review :=
  ⟨entity,.registeredFacts original { original with firm := "Werkstiftung Nord" },.occurred ⟨date("2026-03-10"),0⟩,.yes⟩

def forEvent (event : Event) : Review := { ordinary with event := event }
def boardReordered : Review := forEvent (.registeredFacts original { original with directors := original.directors.reverse })
def changedDuration : Review := forEvent (.registeredFacts original { original with duration := some "bis 31.12.2045" })
def charter : Review := forEvent (.charter "Änderung A" .no)
def charterWithRegisterChange : Review := forEvent (.charter "Änderung A" .yes)
def charterChangeOpen : Review := forEvent (.charter "Änderung A" .unknown)
def dissolution : Review := forEvent (.dissolution .no)
def insolvencyDissolution : Review := forEvent (.dissolution .yes)
def liquidatorPersons : Review := forEvent (.liquidators .persons)
def liquidatorAuthority : Review := forEvent (.liquidators .authority)
def liquidatorsChanged : Review := forEvent (.liquidators .changedPersons)
def authorityChanged : Review := forEvent (.liquidators .changedAuthority)
def judicialBoard : Review := forEvent (.judicialAppointment .board "Lea Bock")
def judicialLiquidator : Review := forEvent (.judicialAppointment .liquidator "Eva Brandt")
def otherAppointee : Review := forEvent (.judicialAppointment .other "Unbeteiligte Person")
def differentEntity : Review := forEvent (.registeredFacts original { original with entityId := "Andere Person", firm := "Werkstiftung Süd" })

def insolvency : Review :=
  forEvent (.insolvency "IN 21" ⟨"IN 21",entity.id,.opened,.occurred ⟨date("2026-03-10"),0⟩,.yes⟩)
def misattributedInsolvency : Review :=
  forEvent (.insolvency "IN 21" ⟨"IN 21","Andere Person",.opened,.occurred ⟨date("2026-03-10"),0⟩,.yes⟩)
def insolvencyIncorrectlyEntered : Review :=
  forEvent (.insolvency "IN 21" ⟨"IN 21",entity.id,.opened,.occurred ⟨date("2026-03-10"),0⟩,.no⟩)

def document : DocumentReference := ⟨"Änderung A",entity.id,entity.court,.occurred ⟨date("2026-03-15"),0⟩,.yes⟩
def wrongDocument : DocumentReference := { document with amendmentId := "Änderung B" }
def documentAbsent : DocumentReference := { document with filed := .absent }

def boardFiling : UpdateApplication :=
  ⟨entity.id,.board,.absent,⟨date("2026-03-18"),0⟩,CommercialRegisterFiling.Examples.standard,.yes⟩

def boardAfter : UpdateApplication :=
  { boardFiling with firstLiquidatorsApplied := .occurred ⟨date("2026-03-17"),0⟩ }
def liquidatorsAfter : UpdateApplication := { boardAfter with filer := .liquidator }
def liquidatorsBefore : UpdateApplication := { boardFiling with filer := .liquidator }
def actorOpen : UpdateApplication := { boardFiling with firstLiquidatorsApplied := .unknown }
def ordinarySignature : UpdateApplication :=
  { boardFiling with receiver := CommercialRegisterFiling.Examples.ordinarySignature }

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

theorem admissible_reporting_depends_on_actual_register_changes_and_dissolution_cause :
    ordinary.requiresFactsFiling.established ∧ boardReordered.requiresFactsFiling.established false ∧
    changedDuration.requiresFactsFiling.established ∧ charter.requiresFactsFiling.established ∧
    differentEntity.requiresFactsFiling.established false ∧ dissolution.requiresDissolutionFiling.established ∧
    insolvencyDissolution.requiresDissolutionFiling.established false ∧ authorityChanged.requiresLiquidatorFiling.established := by decide

theorem cross_reference_suffices_only_for_a_filed_charter_amendment_outside_register_particulars :
    (document.suffices charter).established ∧ (document.suffices charterWithRegisterChange).established false ∧
    (wrongDocument.suffices charter).established false ∧ (documentAbsent.suffices charter).established false ∧
    !((document.suffices charterChangeOpen).established || (document.suffices charterChangeOpen).established false) := by decide

theorem board_and_liquidators_are_selected_by_the_timing_of_first_liquidators_filing :
    (boardFiling.correctOrgan ordinary).established ∧ (boardAfter.correctOrgan ordinary).established false ∧
    (liquidatorsAfter.correctOrgan ordinary).established ∧ (liquidatorsBefore.correctOrgan ordinary).established false ∧
    (ordinarySignature.correctOrgan ordinary).established false ∧
    !((actorOpen.correctOrgan ordinary).established || (actorOpen.correctOrgan ordinary).established false) := by decide

theorem judicial_appointments_and_insolvency_follow_their_ex_officio_routes :
    judicialBoard.judicialAppointmentEntry.established ∧ judicialLiquidator.judicialAppointmentEntry.established ∧
    otherAppointee.judicialAppointmentEntry.established false ∧ liquidatorPersons.judicialAppointmentEntry.established false ∧
    insolvency.insolvencyCase.established ∧ insolvency.insolvencyEntry.established ∧
    misattributedInsolvency.insolvencyEntry.established false ∧ insolvencyIncorrectlyEntered.insolvencyCase.established ∧
    insolvencyIncorrectlyEntered.insolvencyEntry.established false := by decide

private def row (id details : String) (r : Review := ordinary) (ref : DocumentReference := document)
    (a : UpdateApplication := boardFiling) : BGB.PackageCase :=
  let assessment := r.entity.assessment
  ⟨"hgb-legal-entity-register-changes-" ++ id,details,[
    assessment.finding factsSource [factsSource] "Die Änderung der Registertatsache oder Satzung ist anzumelden" r.requiresFactsFiling,
    assessment.finding dissolutionSource [dissolutionSource] "Die Auflösung der juristischen Person ist anzumelden" r.requiresDissolutionFiling,
    assessment.finding liquidatorsSource [liquidatorsSource] "Die Angaben zu Liquidatoren oder deren Änderung sind anzumelden" r.requiresLiquidatorFiling,
    assessment.finding referenceSource [referenceSource] "Für die Eintragung genügt die Bezugnahme auf die eingereichte Änderungsurkunde" (ref.suffices r),
    assessment.finding actorsSource [actorsSource] "Das zur Anmeldung zuständige Organ hat formgerecht angemeldet" (a.correctOrgan r),
    assessment.finding courtsSource [courtsSource] "Die gerichtliche Bestellung ist von Amts wegen einzutragen" r.judicialAppointmentEntry,
    assessment.finding insolvencySource [insolvencySource] "§ 32 HGB ist auf die bestimmte Insolvenzregistertatsache anwendbar" r.insolvencyCase,
    assessment.finding (insolvencySource ++ ".entry") [insolvencySource] "Die Insolvenzentscheidung ist von Amts wegen einzutragen" r.insolvencyEntry],
    assessment.asOf.tick?,[],[]⟩

def cases : List BGB.PackageCase := [
  row "changed-firm" "Die juristische Person führt eine wirksam geänderte Firma.",
  row "board-reordered" "Die Registerangaben sind gleich, die Vorstandsmitglieder stehen in anderer Reihenfolge." (r := boardReordered),
  row "duration-changed" "Eine besondere satzungsmäßige Bestimmung über die Zeitdauer ist geändert." (r := changedDuration),
  row "different-entity" "Die vermeintliche Registeränderung betrifft eine andere juristische Person." (r := differentEntity),
  row "charter-reference" "Eine sonstige Satzungsänderung wird mittels Bezugnahme auf die eingereichte Änderungsurkunde eingetragen." (r := charter),
  row "charter-changes-register-particulars" "Die Satzungsänderung betrifft eine einzutragende Angabe nach § 33 Absatz 2." (r := charterWithRegisterChange),
  row "charter-effect-open" "Ob die Satzungsänderung eine einzutragende Angabe betrifft, ist ungeklärt." (r := charterChangeOpen),
  row "wrong-document" "Der Verweis führt zu einer Urkunde über eine andere Satzungsänderung." (r := charter) (ref := wrongDocument),
  row "no-document" "Die bezeichnete Urkunde hat das Registergericht noch nicht erhalten." (r := charter) (ref := documentAbsent),
  row "ordinary-dissolution" "Die juristische Person wird außerhalb einer Verfahrenseröffnung aufgelöst." (r := dissolution),
  row "dissolved-by-opening" "Die Auflösung ist Folge der Insolvenzeröffnung." (r := insolvencyDissolution),
  row "liquidators" "Die Personen der ersten Liquidatoren sind festgestellt." (r := liquidatorPersons),
  row "initial-liquidators-authority" "Die Vertretungsmacht der Liquidatoren ist erstmals festzustellen." (r := liquidatorAuthority),
  row "liquidator-replaced" "Ein Liquidator wird ersetzt." (r := liquidatorsChanged),
  row "liquidator-authority-changed" "Die Vertretungsmacht eines Liquidators ändert sich." (r := authorityChanged),
  row "board-files-after-liquidators" "Die Eintragung ist nach Anmeldung der ersten Liquidatoren vorgesehen, der Vorstand meldet an." (a := boardAfter),
  row "liquidators-file-after-their-appointment" "Die Liquidatoren melden für eine Eintragung nach Anmeldung der ersten Liquidatoren an." (a := liquidatorsAfter),
  row "liquidators-file-too-soon" "Die Liquidatoren melden vor Anmeldung der ersten Liquidatoren an." (a := liquidatorsBefore),
  row "stage-open" "Der Anmeldezeitpunkt der ersten Liquidatoren ist ungeklärt." (a := actorOpen),
  row "ordinary-signature" "Die Erklärung des zuständigen Organs trägt nur eine einfache Unterschrift." (a := ordinarySignature),
  row "judicial-board" "Das Gericht bestellt ein Vorstandsmitglied." (r := judicialBoard),
  row "judicial-liquidator" "Das Gericht bestellt einen Liquidator." (r := judicialLiquidator),
  row "other-court-appointment" "Das Gericht bestellt eine Person für eine andere Aufgabe." (r := otherAppointee),
  row "insolvency-opening" "Das Insolvenzgericht eröffnet das Insolvenzverfahren über das Vermögen der juristischen Person." (r := insolvency),
  row "other-debtors-insolvency" "Der Eröffnungsbeschluss betrifft einen anderen Schuldner." (r := misattributedInsolvency),
  row "false-insolvency-entry" "Die behauptete Eröffnungsentscheidung ist unwirksam." (r := insolvencyIncorrectlyEntered)
]

end Examples

def package : BGB.Package :=
  ⟨"legal-entity-register-changes","Änderungsanmeldungen und Eintragungen juristischer Personen nach § 34 HGB",Examples.cases⟩

end GermanLegalLean.HGB.LegalEntityRegisterChanges
