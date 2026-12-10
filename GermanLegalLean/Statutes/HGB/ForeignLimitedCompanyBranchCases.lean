import GermanLegalLean.Statutes.HGB.ForeignLimitedCompanyBranch
import GermanLegalLean.Statutes.HGB.ForeignCapitalCompanyBranchCases

namespace GermanLegalLean.HGB.ForeignLimitedCompanyBranch.Examples

open BGB (Branch PackageCase)
open BGB.AvoidanceGrounds (Moment)
open CompanyRegister (Assessment)
open ForeignCapitalCompanyBranch (CapitalBranch)

def review : Assessment := ForeignCapitalCompanyBranch.Examples.review
def third : CapitalBranch := ForeignCapitalCompanyBranch.Examples.thirdBranch
def eu : CapitalBranch := ⟨{ third.statutoryBranch with homeCountry := "AT" }, .otherEU⟩
def eea : CapitalBranch := ⟨{ eu.statutoryBranch with homeCountry := "NO" }, .otherEEA⟩
def foreignAG : CapitalBranch := ForeignCapitalCompanyBranch.Examples.euBranch
def court := ForeignCapitalCompanyBranch.Examples.district.court
def homeRegistered : Moment := ⟨date("2024-03-16"), 3600⟩
def filedOnLastDay : Moment := ⟨date("2026-03-16"), 86399⟩
def filedNextDay : Moment := ⟨date("2026-03-17"), 0⟩

def filing : BranchFiling :=
  ⟨eu, ⟨eu.statutoryBranch, .application, court, .yes⟩, .occurred filedOnLastDay, .occurred homeRegistered, .yes⟩
def thirdFiling : BranchFiling := { filing with branch := third, process := { filing.process with branch := third.statutoryBranch } }
def eeaFiling : BranchFiling := { filing with branch := eea, process := { filing.process with branch := eea.statutoryBranch } }

def attached : AgreementAttachment := ⟨filing, .anotherLanguage, .yes, .yes, .yes, .yes, .yes, none, .unknown⟩
def uncertifiedCopy : AgreementAttachment := { attached with agreementCopyCertified := .no }
def unrelatedTranslation : AgreementAttachment := { attached with germanTranslationMatchesAgreement := .no }
def germanAgreement : AgreementAttachment := { attached with language := .german }

def centralChoice : ForeignCapitalCompanyBranch.CentralFilingChoice := {
  ForeignCapitalCompanyBranch.Examples.choice with
  branch := eu
  selectedBranch := "Zweigstelle B"
  document := .companyAgreement
}
def centralReference : ForeignCapitalCompanyBranch.CrossReferenceFiling :=
  ⟨centralChoice, eu.statutoryBranch.branchId, centralChoice.selectedRegister, centralChoice.selectedEntryNumber, .yes, .yes⟩
def deposited : AgreementAttachment := {
  attached with
  filedWithApplication := .no
  depositAtSelectedRegister := some centralReference
  relevantDocumentsDeposited := .yes
}
def wrongCentralNumber : AgreementAttachment :=
  { deposited with depositAtSelectedRegister := some { centralReference with entryNumberReported := "HRB 999" } }

def managers : ManagementFiling := {
  filing := thirdFiling
  allManagersAppointedInAgreement := .no
  appointmentProofForOtherManagers := .yes
  managersAssured := .yes
  assuranceCoversPrecludedAppointment := .yes
  advisedOfUnrestrictedDisclosureDuty := .yes
  branchAddress := "Hafenstraße 4, Kiel"
  addressBelongsToBranch := .yes
  natureAndExtentOfAllManagerPowers := .yes
}
def appointmentInAgreement : ManagementFiling :=
  { managers with allManagersAppointedInAgreement := .yes, appointmentProofForOtherManagers := .no }
def missingAppointment : ManagementFiling := { managers with appointmentProofForOtherManagers := .no }
def euManagers : ManagementFiling := { managers with filing := filing }
def eeaManagers : ManagementFiling := { managers with filing := eeaFiling }
def noAdvice : ManagementFiling := { managers with advisedOfUnrestrictedDisclosureDuty := .no }
def euMissingPowers : ManagementFiling := { euManagers with natureAndExtentOfAllManagerPowers := .no }

def contributions : ContributionDisclosure := ⟨filing, .yes, .yes, .no, .yes, .yes⟩
def lateContributions : ContributionDisclosure :=
  { contributions with filing := { filing with filingReceived := .occurred filedNextDay } }
def cashOnly : ContributionDisclosure := { contributions with contributionsInKind := .no }
def nominalMissing : ContributionDisclosure := { contributions with relatedNominalAmountsSpecified := .no }
def differentForeignLaw : ContributionDisclosure := { contributions with foreignLawRequiresDeviation := .yes }
def homeDateUnknown : ContributionDisclosure :=
  { contributions with filing := { filing with homeRegistration := .unknown } }
def notEstablishment : ContributionDisclosure :=
  { contributions with establishesBranch := .no }

def registration : RegisterEntry := {
  branch := eu
  establishment := {
    ForeignCompanyBranchRegistration.Examples.info with
    process := ⟨eu.statutoryBranch, .entry, court, .yes⟩
  }
  identityAndBusinessPurpose := .yes
  capitalAndAgreementDate := .yes
  managersAndPowers := .yes
  durationOrAuthorisedCapitalIfApplicable := .yes
  receivingAgentIfApplicable := .yes
  branchPurpose := "Ersatzteilhandel"
  homeRegistrationWhenRequired := .yes
  companyForm := "GmbH"
  permanentRepresentativesAndPowers := .yes
}
def missingCapital : RegisterEntry := { registration with capitalAndAgreementDate := .no }
def missingBranchPurpose : RegisterEntry := { registration with branchPurpose := "" }
def missingThirdCountryLaw : RegisterEntry :=
  { registration with branch := third }

def amendment : AgreementAmendment := ⟨filing, .yes, .yes, .no, .yes, .yes, .yes, .no, .yes⟩
def wrongApplicant : AgreementAmendment := { amendment with managersFiled := .no }
def priorTextUncertified : AgreementAmendment := { amendment with notaryMatchesUnchangedTermsToPriorText := .no }
def needsFieldEntry : AgreementAmendment := { amendment with affectsSection10Information := .yes }
def foreignFormNeeded : AgreementAmendment := { amendment with foreignLawRequiresDeviation := .yes }

def later : LaterFiling := {
  filing := thirdFiling
  matter := .managerAppointment
  organ := .managers
  authorisedForFiling := .yes
  foreignLawRequiresDeviation := .no
  changeDocumentsAuthentic := .yes
  includesLiquidatorsPowers := .yes
  newManagersAssured := .yes
  newManagersAdvised := .yes
}
def deficientManagerChange : LaterFiling := { later with changeDocumentsAuthentic := .no }
def endingAuthority : LaterFiling := { later with matter := .endOfRepresentingPower }
def differentAuthorityChange : LaterFiling := { later with matter := .otherChangeOfAuthority }
def newEUManager : LaterFiling := { later with filing := filing, newManagersAssured := .no }
def onlyDeparture : LaterFiling := { newEUManager with matter := .managerDeparture }
def dissolved : LaterFiling := { later with matter := .reportableDissolution }
def openedInsolvency : LaterFiling := { later with matter := .insolvencyRuling }
def firstLiquidators : LaterFiling := { later with matter := .firstLiquidators }
def replacedLiquidators : LaterFiling :=
  { firstLiquidators with matter := .laterLiquidatorChange, organ := .liquidators }
def wrongLiquidatorFiler : LaterFiling := { replacedLiquidators with organ := .managers }
def liquidatorPowersOnly : LaterFiling :=
  { replacedLiquidators with matter := .liquidatorAuthorityChange, changeDocumentsAuthentic := .no }
def liquidated : LaterFiling := {
  replacedLiquidators with
  matter := .completionOfLiquidation
  liquidationCompleted := .yes
  closingAccountsPresented := .yes
}
def accountsMissing : LaterFiling := { liquidated with closingAccountsPresented := .no }

def closure : ClosureFiling := ⟨filing, .occurred homeRegistered, .yes, .yes⟩
def differentBranchClosed : ClosureFiling := { closure with proofOfEndingMatchesBranch := .no }

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

theorem company_agreement_and_manager_evidence_follow_form_and_applicable_law :
    (appliesTo eu scopeSource).established ∧ (appliesTo foreignAG scopeSource).established false ∧
    attached.copyComplies.established ∧ uncertifiedCopy.copyComplies.established false ∧
    attached.translationComplies.established ∧ unrelatedTranslation.translationComplies.established false ∧
    germanAgreement.translationRequired.established false ∧
    deposited.copyComplies.established ∧ deposited.translationComplies.established ∧
    wrongCentralNumber.copyComplies.established false ∧
    managers.appointmentProof.established ∧ appointmentInAgreement.appointmentProof.established ∧
    missingAppointment.appointmentProof.established false ∧
    managers.assuranceComplies.established ∧ noAdvice.assuranceComplies.established false ∧
    euManagers.assuranceException.established ∧ eeaManagers.assuranceException.established ∧
    managers.assuranceException.established false ∧ euManagers.assuranceRequired.established false ∧
    euManagers.addressAndPowers.established ∧ euMissingPowers.addressAndPowers.established false := by decide

theorem only_a_timely_establishment_with_applicable_contributions_requires_their_disclosure :
    contributions.complies.established ∧ lateContributions.required.established false ∧
    nominalMissing.complies.established false ∧ cashOnly.required.established false ∧
    differentForeignLaw.required.established false ∧ notEstablishment.required.established false ∧
    !(homeDateUnknown.required.established || homeDateUnknown.required.established false) := by decide

theorem entry_and_amendment_distinguish_company_data_and_applicable_documents :
    registration.companyFields.established ∧ registration.branchFields.established ∧
    missingCapital.companyFields.established false ∧ missingBranchPurpose.branchFields.established false ∧
    missingThirdCountryLaw.branchFields.established false ∧
    amendment.managersFile.established ∧ wrongApplicant.managersFile.established false ∧
    amendment.completeTextCertified.established ∧ priorTextUncertified.completeTextCertified.established false ∧
    foreignFormNeeded.completeTextCertified.established false ∧
    amendment.referenceSuffices.established ∧ needsFieldEntry.referenceSuffices.established false := by decide

theorem subsequent_filings_depend_on_the_actual_event_and_filing_organ :
    later.managementChange.established ∧ endingAuthority.managementChange.established ∧
    deficientManagerChange.managementChange.established false ∧ differentAuthorityChange.managementChange.established false ∧
    later.newManagerAssuranceComplies.established ∧ later.newManagerAssuranceException.established false ∧
    newEUManager.newManagerAssuranceException.established ∧ onlyDeparture.newManagerAssuranceException.established false ∧
    dissolved.dissolution.established ∧ openedInsolvency.dissolution.established false ∧
    firstLiquidators.liquidatorChange.established ∧ replacedLiquidators.liquidatorChange.established ∧
    wrongLiquidatorFiler.liquidatorChange.established false ∧ liquidatorPowersOnly.liquidatorChange.established ∧
    liquidated.completion.established ∧ accountsMissing.completion.established false := by decide

theorem closure_applies_the_appropriate_formalities_to_the_identified_branch :
    closure.complies.established ∧ differentBranchClosed.complies.established false := by decide

private def outcome (source text : String) (guard : Guard) : Branch String :=
  review.finding source [source] text guard

private def row (id text : String) (findings : List (Branch String)) : PackageCase :=
  ⟨"hgb-limited-branch-" ++ id, text, findings, review.asOf.tick?, [], []⟩

private def one (id text source label : String) (guard : Guard) : PackageCase :=
  row id text [outcome source label guard]

private def attachments (id text : String) (a : AgreementAttachment) : PackageCase := row id text [
  outcome agreementSource "Eine öffentlich beglaubigte Vertragsabschrift liegt ordnungsgemäß vor" a.copyComplies,
  outcome translationSource "Die erforderliche deutsche Übersetzung ist beglaubigt und passt zum Vertrag" a.translationComplies]

private def management (id text : String) (m : ManagementFiling) : PackageCase := row id text [
  outcome appointmentSource "Die Legitimation jedes Geschäftsführers ist belegt" m.appointmentProof,
  outcome assuranceSource "Die erforderliche Versicherung mit Belehrung liegt vor" m.assuranceComplies,
  outcome assuranceExceptionSource "Die EU- oder EWR-Ausnahme greift" m.assuranceException,
  outcome representationSource "Anschrift und Vertretungsbefugnisse sind angegeben" m.addressAndPowers]

private def contribution (id text : String) (d : ContributionDisclosure) : PackageCase := row id text [
  review.finding "contribution-disclosure-required" [initialWindowSource] "Die Sacheinlagefestsetzungen müssen angegeben werden" d.required,
  review.finding "contribution-disclosure-complies" [initialWindowSource] "Gegenstände und zugehörige Nennbeträge sind vollständig angegeben" d.complies]

private def entry (id text : String) (e : RegisterEntry) : PackageCase := row id text [
  outcome companyEntrySource "Die Eintragung enthält die Gesellschaftsangaben nach § 10 GmbHG" e.companyFields,
  outcome branchEntrySource "Die Eintragung enthält die Zweigniederlassungsangaben nach § 13e HGB" e.branchFields]

private def amendmentCase (id text : String) (a : AgreementAmendment) : PackageCase := row id text [
  outcome amendmentSource "Die Geschäftsführer haben die Vertragsänderung angemeldet" a.managersFile,
  outcome amendmentDocumentSource "Der vollständige Wortlaut ist in beiden Teilen bescheinigt" a.completeTextCertified,
  outcome amendmentReferenceSource "Für die Eintragung genügt die Bezugnahme auf die eingereichten Urkunden" a.referenceSuffices]

private def laterCase (id text : String) (a : LaterFiling) : PackageCase := row id text [
  outcome managementChangeSource "Geschäftsführerwechsel oder Ende der Vertretungsbefugnis ist ordnungsgemäß angemeldet" a.managementChange,
  outcome dissolutionSource "Die anzumeldende Auflösung ist ordnungsgemäß angemeldet" a.dissolution,
  outcome liquidatorsSource "Liquidatoren oder ihre Befugnisse wurden durch das zuständige Organ angemeldet" a.liquidatorChange,
  outcome liquidationEndSource "Der Abschluss der Liquidation wurde nach Legung der Schlussrechnung angemeldet" a.completion,
  review.finding "new-manager-assurance-exception" [newManagerAssuranceSource] "Die EU- oder EWR-Ausnahme gilt für die neuen Geschäftsführer" a.newManagerAssuranceException,
  review.finding "new-manager-assurance-complies" [newManagerAssuranceSource] "Die erforderliche Versicherung der neuen Geschäftsführer liegt vor" a.newManagerAssuranceComplies]

def cases : List PackageCase := [
  one "foreign-gmbh" "Eine österreichische GmbH errichtet die inländische Zweigniederlassung." scopeSource "Die ergänzenden GmbH-Regeln gelten" (appliesTo eu scopeSource),
  one "foreign-ag" "Die ausländische Gesellschaft ist eine AG." scopeSource "Die ergänzenden GmbH-Regeln gelten" (appliesTo foreignAG scopeSource),
  attachments "certified-agreement" "Abschrift und Übersetzung des Gesellschaftsvertrags sind ordnungsgemäß beigefügt." attached,
  attachments "uncertified-copy" "Für die vorgelegte Vertragsabschrift fehlt die öffentliche Beglaubigung." uncertifiedCopy,
  attachments "unrelated-translation" "Die beglaubigte Übersetzung bezieht sich auf einen früheren Vertrag." unrelatedTranslation,
  attachments "german-agreement" "Der Gesellschaftsvertrag ist bereits deutschsprachig." germanAgreement,
  attachments "chosen-register" "Der Vertrag und die richtige Übersetzung sind beim gewählten Register belegt." deposited,
  attachments "wrong-central-number" "Die Verweisanmeldung gibt die Nummer eines anderen Eintrags an." wrongCentralNumber,
  management "evidenced-appointment" "Ein außerhalb des Vertrags bestellter Geschäftsführer weist die Bestellung nach." managers,
  management "appointment-in-contract" "Alle Geschäftsführer sind bereits im Gesellschaftsvertrag bestellt." appointmentInAgreement,
  management "missing-appointment" "Für einen außerhalb des Vertrags bestellten Geschäftsführer fehlt der Nachweis." missingAppointment,
  management "eu-managers" "Die Gesellschaft unterliegt EU-Recht und legt die Vertretungsbefugnisse offen." euManagers,
  management "eea-managers" "Die Gesellschaft unterliegt dem Recht eines EWR-Vertragsstaats." eeaManagers,
  management "missing-advice" "Der Geschäftsführer einer Drittstaatengesellschaft wurde nicht ordnungsgemäß belehrt." noAdvice,
  management "eu-missing-powers" "Die EU-Gesellschaft gibt die Vertretungsbefugnisse der Geschäftsführung nicht an." euMissingPowers,
  contribution "last-day" "Die Anmeldung geht am letzten Tag des Zweijahreszeitraums ein und nennt die erforderlichen Festsetzungen." contributions,
  contribution "after-window" "Die Anmeldung geht nach dem Zweijahreszeitraum ein." lateContributions,
  contribution "cash-only" "Der Gesellschaftsvertrag sieht nur Bareinlagen vor." cashOnly,
  contribution "nominal-missing" "Die Sacheinlage ist bezeichnet, der zugehörige Nennbetrag des Geschäftsanteils fehlt." nominalMissing,
  contribution "foreign-deviation" "Die konkrete Festsetzung erfordert eine Abweichung aufgrund des ausländischen Rechts." differentForeignLaw,
  contribution "home-date-open" "Das Eintragungsdatum im Register am Sitz ist offen." homeDateUnknown,
  contribution "post-formation-change" "Die Anmeldung betrifft eine spätere Änderung, während die Zweijahresfrist noch läuft." notEstablishment,
  entry "complete-entry" "Gesellschafts- und Zweigniederlassungsangaben sind im Register vollständig." registration,
  entry "capital-missing" "Angaben zum Stammkapital fehlen." missingCapital,
  entry "branch-purpose-missing" "Der Gegenstand der Zweigniederlassung fehlt." missingBranchPurpose,
  entry "third-country-law-missing" "Das Drittstaatenrecht wurde nicht angegeben." missingThirdCountryLaw,
  amendmentCase "amendment-filed" "Die Geschäftsführer melden einen vollständig bescheinigten Vertragswortlaut an." amendment,
  amendmentCase "wrong-applicant" "Die Änderung wurde dem zuständigen Geschäftsführer nicht zugeordnet." wrongApplicant,
  amendmentCase "prior-text-uncertified" "Die unveränderten Vertragsbestimmungen sind nicht bescheinigt." priorTextUncertified,
  amendmentCase "register-field-change" "Die Änderung betrifft eines der nach § 10 GmbHG eingetragenen Datenfelder." needsFieldEntry,
  amendmentCase "different-amendment-form" "Das ausländische Recht macht eine Abweichung von der inländischen Form nötig." foreignFormNeeded,
  laterCase "manager-appointed" "Ein neuer Geschäftsführer der Drittstaatengesellschaft wird mit Nachweisen und Versicherung angemeldet." later,
  laterCase "manager-evidence-incomplete" "Die Anmeldung eines neuen Geschäftsführers enthält keinen ordnungsgemäßen urkundlichen Nachweis." deficientManagerChange,
  laterCase "manager-authority-ends" "Die Vertretungsbefugnis eines Geschäftsführers endet." endingAuthority,
  laterCase "authority-altered-only" "Der Vorgang betrifft eine Änderung ohne Beendigung der Vertretungsbefugnis." differentAuthorityChange,
  laterCase "eu-manager-appointed" "Der neue Geschäftsführer einer EU-Gesellschaft reicht die Bestellungsunterlagen ein." newEUManager,
  laterCase "departure-only" "Ein Geschäftsführer scheidet ohne Neubestellung aus." onlyDeparture,
  laterCase "dissolved" "Die zur Anmeldung verpflichtete Person meldet die durch Beschluss aufgelöste Gesellschaft an." dissolved,
  laterCase "insolvency-ruling" "Das Gericht entscheidet über die Eröffnung des Insolvenzverfahrens." openedInsolvency,
  laterCase "first-liquidators" "Die Geschäftsführer melden die ersten Liquidatoren mit ihren Vertretungsbefugnissen an." firstLiquidators,
  laterCase "later-liquidators" "Die Liquidatoren melden einen Wechsel mit Bestellungsdokument an." replacedLiquidators,
  laterCase "wrong-liquidator-actor" "Die Geschäftsführer melden den späteren Wechsel der Liquidatoren." wrongLiquidatorFiler,
  laterCase "liquidator-powers-altered" "Die Liquidatoren melden eine Änderung ihrer Vertretungsbefugnisse bei unveränderter Bestellung." liquidatorPowersOnly,
  laterCase "liquidated" "Die Liquidatoren melden den Abschluss nach Legung der Schlussrechnung." liquidated,
  laterCase "missing-accounts" "Die Schlussrechnung ist noch nicht gelegt." accountsMissing,
  one "branch-closed" "Die Aufhebung dieser Zweigniederlassung wurde nach den entsprechenden Anforderungen angemeldet." closureSource "Die Aufhebung ist ordnungsgemäß angemeldet" closure.complies,
  one "different-branch-closed" "Die Unterlagen betreffen die Aufhebung einer anderen Zweigniederlassung." closureSource "Die Aufhebung ist ordnungsgemäß angemeldet" differentBranchClosed.complies
]

end GermanLegalLean.HGB.ForeignLimitedCompanyBranch.Examples

namespace GermanLegalLean.HGB.ForeignLimitedCompanyBranch

def package : BGB.Package :=
  ⟨"foreign-limited-company-branch", "Inländische Zweigniederlassungen ausländischer GmbH nach § 13g HGB", Examples.cases⟩

end GermanLegalLean.HGB.ForeignLimitedCompanyBranch
