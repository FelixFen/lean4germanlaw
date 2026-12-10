import GermanLegalLean.Statutes.HGB.DomesticBranchRegistration
import GermanLegalLean.Statutes.HGB.CommercialRegisterFilingCases

namespace GermanLegalLean.HGB.DomesticBranchRegistration.Examples

open BGB (Branch PackageCase)
open BGB.AvoidanceGrounds (Moment Observation)
open CompanyRegister (Assessment)

def review : Assessment :=
  { CommercialRegisterFiling.Examples.review with subject := "Handelsregister · Inländische Zweigniederlassung" }

def mainCourt : String := CommercialRegisterFiling.Examples.filing.register.collection.keeper

def mainForum : Forum := ⟨mainCourt,"HRA 10"⟩
def branchForum : Forum := ⟨"Amtsgericht am Ort der Zweigniederlassung","HRA 99"⟩

def soleTrader : BranchOffice := {
  assessment := review
  ownerId := "Inhaber A"
  ownerKind := .individualMerchant
  branchId := "Zweigstelle A"
  headOffice := some mainForum
  companySeat := some branchForum
  domesticOwner := .yes
  domesticBranch := .yes
  separatedOperation := .yes
  lastingBusinessAutonomy := .yes
  hasRequiredOrganisation := .yes
  partOfSameOwner := .yes
}
def tradingCompany : BranchOffice :=
  { soleTrader with ownerId := "Gesellschaft A", ownerKind := .commercialCompany, headOffice := some branchForum, companySeat := some mainForum }
def legalPerson : BranchOffice := { soleTrader with ownerId := "Juristische Person A", ownerKind := .legalPerson }

def application : CommercialRegisterFiling.RegisterApplication :=
  { CommercialRegisterFiling.Examples.standard with filing := { CommercialRegisterFiling.Examples.filing with assessment := review } }

def details : BranchDetails := ⟨"Potsdam","Musterstraße 1, 14467 Potsdam",.yes,some "Zweigniederlassung Potsdam",.yes⟩
def event : Observation := .occurred CommercialRegisterFiling.Examples.filedAt

def proposed : Report := ⟨soleTrader,.establishment,event,application,details,.yes⟩
def companyReport : Report := { proposed with branch := tradingCompany }
def legalPersonReport : Report := { proposed with branch := legalPerson }
def foreignReport : Report := { proposed with branch := { soleTrader with domesticOwner := .no } }
def dependentOutlet : Report := { proposed with branch := { soleTrader with lastingBusinessAutonomy := .no } }
def unconfirmedOrganisation : Report := { proposed with branch := { soleTrader with hasRequiredOrganisation := .unknown } }
def wrongCourt : Report := { proposed with branch := { soleTrader with headOffice := some branchForum } }
def missingCourt : Report := { proposed with branch := { soleTrader with headOffice := none } }
def omittedSuffix : Report := { proposed with details := { details with suffixReported := .no } }
def noSuffix : Report := { proposed with details := { details with nameSuffix := none, suffixReported := .no } }
def noAddress : Report := { proposed with details := { details with serviceAddress := "" } }

def establishmentEntry : Registration := ⟨proposed,mainForum.registerSheet,.no,.yes⟩
def noOtherSheet : Registration := { establishmentEntry with targetSheet := branchForum.registerSheet }
def evidentNoOffice : Registration := { establishmentEntry with report := dependentOutlet, obviouslyNotEstablished := .yes }
def insufficientEvidence : Registration := { establishmentEntry with report := unconfirmedOrganisation }
def disputedObviousness : Registration := { insufficientEvidence with obviouslyNotEstablished := .disputed }
def unlawfulFirm : Registration := { establishmentEntry with otherEntryConditions := .no }

def amendment : Registration :=
  { establishmentEntry with report := { proposed with event := .change .yes .yes } }
def nonRegistrableAmendment : Registration := { amendment with report := { proposed with event := .change .no .yes } }
def openAmendment : Registration := { amendment with report := { proposed with event := .change .unknown .yes } }
def closure : Registration :=
  { establishmentEntry with report := { proposed with event := .closure .yes, branch := dependentOutlet.branch } }
def unrelatedClosure : Registration := { closure with report := { closure.report with event := .closure .no } }
def plannedClosure : Registration := { closure with report := { closure.report with occurred := .absent } }

set_option maxRecDepth 8192

theorem reportable_establishment_and_court_depend_on_branch_and_enterprise :
    proposed.reportable.established ∧ companyReport.reportable.established ∧ legalPersonReport.reportable.established ∧
    companyReport.correctCourt.established ∧ legalPersonReport.correctCourt.established ∧
    foreignReport.reportable.established false ∧ dependentOutlet.reportable.established false ∧
    wrongCourt.correctCourt.established false ∧ !(missingCourt.correctCourt.established || missingCourt.correctCourt.established false) := by decide

theorem application_details_and_entry_belong_to_the_primary_commercial_register :
    proposed.applicationForm.established ∧ noSuffix.applicationForm.established ∧
    omittedSuffix.applicationForm.established false ∧ noAddress.applicationForm.established false ∧
    establishmentEntry.enter.established ∧ noOtherSheet.enter.established false ∧ unlawfulFirm.enter.established false := by decide

theorem obvious_non_establishment_is_a_separate_court_finding :
    evidentNoOffice.refuseForObviousNonEstablishment.established ∧ evidentNoOffice.enter.established false ∧
    insufficientEvidence.refuseForObviousNonEstablishment.established false ∧ insufficientEvidence.enter.established ∧
    !(disputedObviousness.enter.established || disputedObviousness.enter.established false) := by decide

theorem subsequent_changes_and_closure_keep_the_same_competent_court_and_sheet :
    amendment.report.reportable.established ∧ amendment.enter.established ∧ nonRegistrableAmendment.enter.established false ∧
    !(openAmendment.enter.established || openAmendment.enter.established false) ∧
    closure.report.reportable.established ∧ closure.enter.established ∧ unrelatedClosure.enter.established false ∧
    plannedClosure.report.reportable.established false := by decide

private def caseRow (asOf : Moment) (id details : String) (answers : List (Branch String)) : PackageCase :=
  ⟨"hgb-domestic-branch-" ++ id,details,answers,asOf.tick?,[],[]⟩

private def reportCase (id text : String) (r : Report) : PackageCase :=
  let a := r.branch.assessment
  caseRow a.asOf id text [
    a.finding "domestic-branch-reportable" [establishmentSource]
      "Die Errichtung dieser inländischen Zweigniederlassung ist anzumelden" r.reportable,
    a.finding "domestic-branch-court" [courtSource]
      "Das Hauptniederlassungs- oder Sitzgericht ist als Anmeldegericht gewählt" r.correctCourt,
    a.finding "domestic-branch-application" [detailsSource]
      "Die nach § 13 Abs. 1 Satz 1 erforderlichen Angaben und die Anmeldeform sind erfüllt" r.applicationForm]

private def entryCase (id text : String) (r : Registration) : PackageCase :=
  let a := r.report.branch.assessment
  caseRow a.asOf id text [
    a.finding "entry-on-primary-sheet" [entrySource]
      "Die Zweigniederlassung ist mit den erforderlichen Angaben auf dem Hauptregisterblatt einzutragen" r.enter,
    a.finding "obvious-non-establishment" [exclusionSource]
      "Die offensichtliche Nichterrichtung steht der Eintragung entgegen" r.refuseForObviousNonEstablishment]

private def updateCase (id text source : String) (r : Registration) : PackageCase :=
  let a := r.report.branch.assessment
  caseRow a.asOf id text [
    a.finding "branch-update-required" [source] "Die Veränderung ist bei demselben zuständigen Gericht anzumelden" r.report.reportable,
    a.finding "branch-update-entered" [source] "Die Veränderung ist auf demselben Hauptregisterblatt einzutragen" r.enter]

def cases : List PackageCase := [
  reportCase "merchant" "Ein Einzelkaufmann meldet den auf Dauer eigenständig organisierten Betriebsteil an." proposed,
  reportCase "company-seat" "Eine Handelsgesellschaft meldet die Zweigniederlassung beim Gericht ihres Sitzes an." companyReport,
  reportCase "legal-person" "Eine juristische Person meldet die Zweigniederlassung am Ort der Hauptniederlassung an." legalPersonReport,
  reportCase "foreign-head" "Das Unternehmen hat keinen inländischen Sitz oder keine inländische Hauptniederlassung." foreignReport,
  reportCase "dependent-outlet" "Eine unselbstständige Verkaufsstelle ist auf Dauer nicht zur eigenen Geschäftstätigkeit eingerichtet." dependentOutlet,
  reportCase "branch-court" "Der Eingang erfolgt beim Gericht der Zweigniederlassung statt beim Gericht der Hauptniederlassung." wrongCourt,
  reportCase "court-open" "Die Zuständigkeit für die Hauptniederlassung ist noch ungeklärt." missingCourt,
  reportCase "suffix-omitted" "Der tatsächlich verwendete Firmenzusatz fehlt in der Anmeldung." omittedSuffix,
  reportCase "no-suffix-used" "Der Firma der Zweigniederlassung wurde kein Zusatz beigefügt." noSuffix,
  reportCase "address-omitted" "Der Ort ist bezeichnet. Die Geschäftsanschrift fehlt." noAddress,
  entryCase "primary-sheet" "Die Anmeldung ist formwirksam und der Eintrag gehört auf das Blatt der Hauptniederlassung." establishmentEntry,
  entryCase "separate-branch-sheet" "Die Angaben sollen auf einem gesonderten Blatt beim Gericht der Zweigniederlassung eingetragen werden." noOtherSheet,
  entryCase "obvious-no-branch" "Die Nichterrichtung ist im gerichtlichen Verfahren offensichtlich." evidentNoOffice,
  entryCase "no-positive-proof" "Mangels organisatorischer Unterlagen ist die Errichtung nicht umfassend aufgeklärt. Ihre Nichterrichtung ist aber nicht offensichtlich." insufficientEvidence,
  entryCase "obviousness-open" "Ob die Zweigniederlassung offensichtlich nicht errichtet wurde, ist streitig." disputedObviousness,
  entryCase "other-register-defect" "Die Bildung einer abweichenden Firma erfüllt eine materielle Eintragungsvoraussetzung nicht." unlawfulFirm,
  updateCase "registrable-change" "Die inländische Geschäftsanschrift der eingetragenen Zweigniederlassung ändert sich." changesSource amendment,
  updateCase "non-registrable-change" "Die geänderte Tatsache ist nicht eintragungspflichtig." changesSource nonRegistrableAmendment,
  updateCase "registrability-open" "Die Eintragungspflicht der Änderung ist ungeklärt." changesSource openAmendment,
  updateCase "actual-closure" "Die bisher eingetragene Zweigniederlassung wurde aufgehoben." closureSource closure,
  updateCase "unrelated-closure" "Die Aufhebung betrifft eine andere Zweigniederlassung." closureSource unrelatedClosure,
  updateCase "planned-closure" "Die Aufhebung soll künftig erfolgen." closureSource plannedClosure
]

end GermanLegalLean.HGB.DomesticBranchRegistration.Examples

namespace GermanLegalLean.HGB.DomesticBranchRegistration

def package : BGB.Package :=
  ⟨"domestic-branch-registration","Anmeldung inländischer Zweigniederlassungen nach § 13 HGB",Examples.cases⟩

end GermanLegalLean.HGB.DomesticBranchRegistration
