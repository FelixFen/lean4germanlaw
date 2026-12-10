import GermanLegalLean.Statutes.HGB.FirmRegisterChanges
import GermanLegalLean.Statutes.HGB.CommercialRegisterFilingCases

namespace GermanLegalLean.HGB.FirmRegisterChanges

namespace Examples

def original : RegisteredFacts :=
  ⟨"Kern Maschinenbau e.K.","Nora Kern","Leipzig","Nordstraße 1, 04105 Leipzig"⟩

def changed : RegisteredFacts :=
  ⟨"Linden Anlagenbau e.K.","Franz Linden","Halle (Saale)","Werkstraße 2, 06112 Halle (Saale)"⟩

def both : Review :=
  ⟨CommercialRegisterFiling.Examples.review,"HRA 123","Registergericht",original,
    .changed changed .yes,.occurred ⟨date("2026-03-10"),0⟩,.yes,.yes,.absent⟩

def unchanged : Review := { both with event := .changed original .yes }
def addressOnly : Review := { both with event := .changed { original with domesticAddress := "Nordstraße 2, 04105 Leipzig" } .yes }
def overseas : Review := { both with event := .changed changed .no }
def unresolvedChange : Review := { both with event := .unresolved }
def identityDisputed : Review := { both with legallyEffective := .disputed }
def futureChange : Review := { both with effective := .occurred ⟨date("2027-05-01"),0⟩ }
def extinct : Review := { both with event := .ceased }
def extinctionUnknown : Review := { extinct with legallyEffective := .unknown }
def deleted : Review := { extinct with alreadyUpdated := .occurred ⟨date("2026-03-11"),0⟩ }
def neverEntered : Review := { extinct with previouslyRegistered := .no }

def complete : UpdateApplication :=
  ⟨both.registerSheet,CommercialRegisterFiling.Examples.standard,
    [(.firm,changed.firm),(.holder,changed.holder),(.place,changed.place),(.domesticAddress,changed.domesticAddress)],false,.yes⟩

def onlyFirmFiled : UpdateApplication := { complete with reportedChanges := [(.firm,changed.firm)] }
def conflictingPlace : UpdateApplication := { complete with reportedChanges := complete.reportedChanges ++ [(.place,"Dresden")] }
def wrongSheet : UpdateApplication := { complete with sheet := "HRA 999" }
def unauthorised : UpdateApplication := { complete with applicantAuthorised := .no }
def paper : UpdateApplication := { complete with form := CommercialRegisterFiling.Examples.writtenOnly }
def reported : UpdateApplication := { complete with reportedChanges := [], reportsCessation := true }
def result : CoercionResult := ⟨extinct.registerSheet,extinct.competentCourt,.yes⟩
def feasible : CoercionResult := { result with applicationCannotBeObtained := .no }
def pending : CoercionResult := { result with applicationCannotBeObtained := .unknown }
def different : CoercionResult := { result with sheet := "HRA 999" }

def notice : DeletionProcedure :=
  ⟨extinct.registerSheet,.yes,⟨date("2026-03-19"),0⟩,.noneFiled⟩

def deadlineOpen : DeletionProcedure := { notice with objectionDeadline := ⟨date("2027-03-19"),0⟩ }
def objectionPending : DeletionProcedure := { notice with objection := .pending }
def objectionRejected : DeletionProcedure :=
  { notice with objection := .finalRejection (.occurred ⟨date("2026-04-04"),0⟩) }

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

theorem each_effective_change_creates_its_own_application_duty :
    (both.changeDuty .firm).established ∧ (both.changeDuty .holder).established ∧
    (both.changeDuty .place).established ∧ (both.changeDuty .domesticAddress).established ∧
    (addressOnly.changeDuty .place).established false ∧ (addressOnly.changeDuty .domesticAddress).established ∧
    (unchanged.changeDuty .firm).established false ∧ (futureChange.changeDuty .firm).established false ∧
    (overseas.changeDuty .domesticAddress).established false := by decide

theorem valid_filing_checks_each_changed_fact_and_the_correct_register_application :
    (complete.reportsChange both .holder).established ∧ (complete.reportsChange both .place).established ∧
    (onlyFirmFiled.reportsChange both .firm).established ∧ (onlyFirmFiled.reportsChange both .holder).established false ∧
    (conflictingPlace.reportsChange both .place).established false ∧ (wrongSheet.reportsChange both .firm).established false ∧
    (paper.reportsChange both .firm).established false ∧ (unauthorised.reportsChange both .firm).established false := by decide

theorem cessation_has_a_registration_duty_and_ex_officio_route_if_coercion_fails :
    extinct.cessationDuty.established ∧ (reported.reportsExtinction extinct).established ∧
    (complete.reportsExtinction extinct).established false ∧ (extinct.exOfficioCessation result).established ∧
    (extinct.exOfficioCessation feasible).established false ∧
    !((extinct.exOfficioCessation pending).established || (extinct.exOfficioCessation pending).established false) ∧
    (extinct.exOfficioCessation different).established false ∧
    (deleted.exOfficioCessation result).established false ∧ (neverEntered.exOfficioCessation result).established false := by decide

theorem pending_objection_or_unexpired_deadline_prevents_ex_officio_entry :
    (notice.canEnter extinct result).established ∧ (deadlineOpen.canEnter extinct result).established false ∧
    (objectionPending.canEnter extinct result).established false ∧ (objectionRejected.canEnter extinct result).established := by decide

private def row (id details : String) (r : Review) (application : UpdateApplication) (coercion : CoercionResult := result)
    (procedure : DeletionProcedure := notice) :
    BGB.PackageCase :=
  let a := r.assessment
  let fields := [Field.firm,.holder,.place,.domesticAddress]
  let reports := fields.flatMap fun field => [
    a.finding field.source [field.source] "Die Änderung der Registerangabe ist anzumelden" (r.changeDuty field),
    a.finding (field.source ++ ".filed") [field.source]
      "Die richtige Änderung wurde formgerecht angemeldet" (application.reportsChange r field)]
  ⟨"hgb-firm-register-changes-" ++ id,details,reports ++ [
    a.finding cessationSource [cessationSource] "Das Erlöschen der Firma ist anzumelden" r.cessationDuty,
    a.finding (cessationSource ++ ".filed") [cessationSource]
      "Das Erlöschen der Firma wurde formgerecht angemeldet" (application.reportsExtinction r),
    a.finding courtSource [courtSource]
      "Das Registergericht muss das Erlöschen der eingetragenen Firma von Amts wegen eintragen"
      (r.exOfficioCessation coercion),
    a.finding (courtSource ++ ".ready") [courtSource]
      "Die Voraussetzungen des Löschungsverfahrens für den Registervollzug sind erfüllt"
      (procedure.canEnter r coercion)],
    a.asOf.tick?,[],[]⟩

def cases : List BGB.PackageCase := [
  row "all-changes-filed" "Firma, Inhaber, Ort und inländische Geschäftsanschrift haben sich geändert und sind vollständig angemeldet." both complete,
  row "unchanged" "Die Angaben sind inhaltlich unverändert." unchanged complete,
  row "address-only" "Die Niederlassung wechselt ihre Hausanschrift innerhalb desselben Ortes." addressOnly complete,
  row "foreign-address" "Die angeblich geänderte inländische Anschrift liegt im Ausland." overseas complete,
  row "future-change" "Die angemeldete Änderung wird erst nach dem Stichtag wirksam." futureChange complete,
  row "unresolved-change" "Ob überhaupt ein Fall der Änderung oder des Erlöschens vorliegt, ist ungeklärt." unresolvedChange complete,
  row "disputed-effect" "Die rechtliche Wirksamkeit der Änderung ist bestritten." identityDisputed complete,
  row "name-only-filed" "Bei mehreren Änderungen wird nur die neue Firma angemeldet." both onlyFirmFiled,
  row "conflicting-submissions" "Die Anmeldung gibt zwei widersprüchliche neue Niederlassungsorte an." both conflictingPlace,
  row "wrong-register-sheet" "Die Anmeldung bezeichnet ein anderes Registerblatt." both wrongSheet,
  row "unauthorised-applicant" "Die Anmeldung geht auf eine nicht zur Anmeldung berechtigte Person zurück." both unauthorised,
  row "paper-only" "Das Registergericht erhält die Anmeldung nur auf Papier." both paper,
  row "extinction-reported" "Das Erlöschen der Firma wird formgerecht gemeldet, der Zwangsweg war noch möglich." extinct reported feasible,
  row "extinction-not-reported" "Die Firma ist erloschen, ihre Anmeldung kann von den Verpflichteten noch erzwungen werden." extinct complete feasible,
  row "coercion-failed" "Die den Verpflichteten obliegende Anmeldung lässt sich im Zwangsverfahren nicht erlangen." extinct complete,
  row "objection-deadline-open" "Die Anmeldung ist nicht erzwingbar, die Widerspruchsfrist ist noch offen." extinct complete result deadlineOpen,
  row "objection-pending" "Ein Widerspruch gegen die Löschung ist anhängig." extinct complete result objectionPending,
  row "objection-final-rejection" "Die Zurückweisung des erhobenen Widerspruchs ist rechtskräftig." extinct complete result objectionRejected,
  row "coercion-open" "Die Erfolgsaussicht des Verfahrens nach § 14 HGB ist noch ungeklärt." extinct complete pending,
  row "coercion-different-sheet" "Der Nachweis zum Scheitern des Zwangsverfahrens gehört zu einem anderen Registerblatt." extinct complete different,
  row "already-deleted" "Das Erlöschen wurde bereits im Handelsregister eingetragen." deleted complete,
  row "firm-never-registered" "Das Erlöschen betrifft eine Firma ohne vorherige Registereintragung." neverEntered complete,
  row "extinction-open" "Die rechtliche Wirksamkeit des behaupteten Erlöschens ist offen." extinctionUnknown complete
]

end Examples

def package : BGB.Package :=
  ⟨"firm-register-changes","Änderung und Erlöschen der Handelsfirma nach § 31 HGB",Examples.cases⟩

end GermanLegalLean.HGB.FirmRegisterChanges
