import GermanLegalLean.Statutes.HGB.ForeignStockCompanyBranch
import GermanLegalLean.Statutes.HGB.ForeignCapitalCompanyBranchCases

namespace GermanLegalLean.HGB.ForeignStockCompanyBranch.Examples

open BGB (Branch PackageCase)
open BGB.AvoidanceGrounds (Moment)
open CompanyRegister (Assessment)

def review : Assessment := ForeignCapitalCompanyBranch.Examples.review
def eu : StockBranch := ⟨ForeignCapitalCompanyBranch.Examples.euBranch⟩
def eea : StockBranch := ⟨{ eu.branch with governingLaw := .otherEEA }⟩
def third : StockBranch := ⟨{ eu.branch with governingLaw := .thirdCountry }⟩
def foreignGmbH : StockBranch := ⟨ForeignCapitalCompanyBranch.Examples.thirdBranch⟩
def foreignKGaA : StockBranch :=
  ⟨{ eu.branch with statutoryBranch := { eu.branch.statutoryBranch with kind := .partnershipLimitedByShares } }⟩
def forum := ForeignCapitalCompanyBranch.Examples.district
def filedOnAnniversary : Moment := ⟨date("2026-03-16"),86399⟩
def filedAfterAnniversary : Moment := ⟨date("2026-03-17"),0⟩
def homeRegistered : Moment := ⟨date("2024-03-16"),3600⟩

def filing : BranchFiling :=
  ⟨eu,⟨eu.branch.statutoryBranch,.application,forum.court,.yes⟩,.occurred filedOnAnniversary,.occurred homeRegistered,.yes⟩
def lateFiling : BranchFiling := { filing with filingReceived := .occurred filedAfterAnniversary }
def unprovedHomeDate : BranchFiling := { filing with homeRegistration := .unknown }
def differentCompanyDate : BranchFiling := { filing with homeRegisterFactMatchesCompany := .no }

def attachments : ArticlesAttachment := ⟨filing,.anotherLanguage,.yes,.yes,.yes,.yes,.yes,none,.unknown⟩
def uncertifiedCopy : ArticlesAttachment := { attachments with certifiedCopy := .no }
def unrelatedTranslation : ArticlesAttachment := { attachments with translationMatchesArticles := .no }
def germanArticles : ArticlesAttachment := { attachments with language := .german }

def centralChoice : ForeignCapitalCompanyBranch.CentralFilingChoice := {
  ForeignCapitalCompanyBranch.Examples.choice with
  selectedBranch := "Zweigstelle B"
  document := .articles
}
def centralReference : ForeignCapitalCompanyBranch.CrossReferenceFiling :=
  ⟨centralChoice,eu.branch.statutoryBranch.branchId,centralChoice.selectedRegister,centralChoice.selectedEntryNumber,.yes,.yes⟩
def deposited : ArticlesAttachment := {
  attachments with
  filedWithApplication := .no
  depositAtSelectedRegister := some centralReference
  relevantDocumentsDeposited := .yes
}
def referencedButUncertified : ArticlesAttachment := { deposited with certifiedCopy := .no, germanTranslationCertified := .no }

def board : OriginalBoardFiling :=
  ⟨{ filing with stock := third },.yes,.yes,.yes,"Hafenstraße 4, Kiel",.yes,.yes⟩
def euBoard : OriginalBoardFiling := { board with filing := filing }
def eeaBoard : OriginalBoardFiling := { board with filing := { filing with stock := eea } }
def notAdvised : OriginalBoardFiling := { board with advisedOfUnrestrictedDisclosureDuty := .no }
def withoutAuthority : OriginalBoardFiling := { euBoard with natureAndExtentOfAllBoardPowers := .no }

def fields : ArticlesFields := ⟨filing,.no,.yes,.yes,.yes,.yes,.yes,.yes,.yes⟩
def differentLaw : ArticlesFields := { fields with foreignLawRequiresDeviation := .yes }
def shareClassesMissing : ArticlesFields := { fields with typesNominalsNumberAndCategoriesOfShares := .no }
def startup : InitialDisclosure := ⟨filing,.no,.yes,.yes,.yes,.yes⟩
def missingFounders : InitialDisclosure := { startup with foundersNamesAndResidencesComplete := .no }
def lateStartup : InitialDisclosure := { startup with filing := lateFiling }
def openDate : InitialDisclosure := { startup with filing := unprovedHomeDate }
def otherCompanyDate : InitialDisclosure := { startup with filing := differentCompanyDate }
def homeNotice : HomeCourtNotice := ⟨filing,.yes,.yes,.yes⟩
def privateNotice : HomeCourtNotice := { homeNotice with judicialPublication := .no }

def registration : ClaimedBranchEntry := {
  stock := eu
  establishment := {
    ForeignCompanyBranchRegistration.Examples.info with
    process := ⟨eu.branch.statutoryBranch,.entry,forum.court,.yes⟩
  }
  stockIdentityAndPurpose := .yes
  capitalAndDateArticlesEstablished := .yes
  boardMembersAndPowers := .yes
  agentDisclosureWhenApplicable := .yes
  durationAndAuthorisedCapitalIfApplicable := .yes
  branchPurpose := "Ersatzteilhandel"
  homeRegisterFactsWhenRequired := .yes
  legalForm := "AG"
  branchRepresentativesAndPowers := .yes
}
def absentStockCapital : ClaimedBranchEntry := { registration with capitalAndDateArticlesEstablished := .no }
def absentBranchPurpose : ClaimedBranchEntry := { registration with branchPurpose := "" }
def thirdMissingLaw : ClaimedBranchEntry := { registration with stock := third }

def amendment : ArticlesAmendment := ⟨filing,.yes,.yes,.no,.yes,.yes,.yes,.no,.yes⟩
def unrelatedBoard : ArticlesAmendment := { amendment with boardFiled := .no }
def wrongOldText : ArticlesAmendment := { amendment with notaryMatchesOtherTermsToPreviousFiledText := .no }
def touchesRegister : ArticlesAmendment := { amendment with affectsSection39Information := .yes }
def amendedUnderDifferentLaw : ArticlesAmendment := { amendment with foreignLawRequiresDeviation := .yes }

def subsequent : LaterFiling := {
  filing := { filing with stock := third }
  matter := .boardAppointment
  organ := .board
  foreignLawRequiresDeviation := .no
  changeDocumentsAuthentic := .yes
  newBoardAssured := .yes
  membersAdvisedOfDisclosureDuty := .yes
}
def incorrectEvidence : LaterFiling := { subsequent with changeDocumentsAuthentic := .no }
def euNewBoard : LaterFiling := { subsequent with filing := filing, newBoardAssured := .no }
def noNewBoard : LaterFiling := { euNewBoard with matter := .boardAuthorityChange }
def ordinaryDissolution : LaterFiling := { subsequent with matter := .dissolution }
def wrongDissolutionOrgan : LaterFiling := { ordinaryDissolution with organ := .liquidators }
def firstLiquidators : LaterFiling := { subsequent with matter := .firstLiquidators, includesLiquidatorsPowers := .yes }
def changedLiquidators : LaterFiling := { firstLiquidators with matter := .laterLiquidatorChange, organ := .liquidators }
def wrongLiquidatorOrgan : LaterFiling := { changedLiquidators with organ := .board }
def completion : LaterFiling := {
  changedLiquidators with
  matter := .completionOfLiquidation
  liquidationCompleted := .yes
  closingAccountsPresented := .yes
}
def noClosingAccounts : LaterFiling := { completion with closingAccountsPresented := .no }

def closure : ClosureFiling := ⟨filing,.occurred homeRegistered,.yes,.yes,.yes⟩
def otherBranchClosure : ClosureFiling := { closure with endedThisBranch := .no }
def analogy : CorrespondingStockRule := ⟨foreignKGaA,.yes,.no,.no⟩
def partnerInsteadOfBoard : CorrespondingStockRule := { analogy with noBoardRequiresDifference := .yes }
def specialPartnershipRule : CorrespondingStockRule := { partnerInsteadOfBoard with partnershipLawRequiresDifference := .yes }
def ordinaryCompany : CorrespondingStockRule := { analogy with stock := foreignGmbH }

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

theorem formalities_match_the_company_its_articles_and_the_applicable_board_rules :
    (eu.inScope scopeSource).established ∧ (foreignGmbH.inScope scopeSource).established false ∧
    attachments.copyComplies.established ∧ uncertifiedCopy.copyComplies.established false ∧
    attachments.translationComplies.established ∧ unrelatedTranslation.translationComplies.established false ∧
    germanArticles.translationRequired.established false ∧
    deposited.copyComplies.established ∧ deposited.translationComplies.established ∧
    referencedButUncertified.copyComplies.established false ∧ referencedButUncertified.translationComplies.established false ∧
    board.assuranceComplies.established ∧ notAdvised.assuranceComplies.established false ∧
    euBoard.assuranceException.established ∧ eeaBoard.assuranceException.established ∧
    board.assuranceException.established false ∧ euBoard.assuranceRequired.established false ∧
    euBoard.addressAndPowers.established ∧ withoutAuthority.addressAndPowers.established false := by decide

theorem time_for_initial_disclosures_runs_from_the_correct_home_registration :
    fields.supplied.established ∧ differentLaw.supplied.established false ∧
    shareClassesMissing.supplied.established false ∧ startup.complies.established ∧
    lateStartup.required.established false ∧ missingFounders.complies.established false ∧
    otherCompanyDate.required.established false ∧ !(openDate.required.established || openDate.required.established false) ∧
    homeNotice.complies.established ∧ privateNotice.complies.established false := by decide

theorem the_entry_and_amendment_apply_distinct_disclosure_and_document_rules :
    registration.stockFields.established ∧ registration.branchFields.established ∧
    absentStockCapital.stockFields.established false ∧ absentBranchPurpose.branchFields.established false ∧
    thirdMissingLaw.branchFields.established false ∧
    amendment.boardFiling.established ∧ unrelatedBoard.boardFiling.established false ∧
    amendment.completeTextCertified.established ∧ wrongOldText.completeTextCertified.established false ∧
    amendedUnderDifferentLaw.completeTextCertified.established false ∧
    amendment.referenceSuffices.established ∧ touchesRegister.referenceSuffices.established false := by decide

theorem later_applications_follow_the_event_and_the_responsible_organ :
    subsequent.boardChange.established ∧ incorrectEvidence.boardChange.established false ∧
    euNewBoard.boardChange.established ∧ euNewBoard.newBoardAssuranceException.established ∧
    subsequent.newBoardAssuranceException.established false ∧ noNewBoard.newBoardAssuranceException.established false ∧
    subsequent.newBoardAssuranceComplies.established ∧
    ordinaryDissolution.dissolution.established ∧ wrongDissolutionOrgan.dissolution.established false ∧
    firstLiquidators.liquidatorChange.established ∧ changedLiquidators.liquidatorChange.established ∧
    wrongLiquidatorOrgan.liquidatorChange.established false ∧
    completion.completion.established ∧ noClosingAccounts.completion.established false := by decide

theorem closure_and_partnership_require_their_specific_corresponding_application :
    closure.complies.established ∧ otherBranchClosure.complies.established false ∧
    analogy.directAnalogy.established ∧ partnerInsteadOfBoard.directAnalogy.established false ∧
    (partnerInsteadOfBoard.generalPartnerFiles .yes).established ∧
    (specialPartnershipRule.generalPartnerFiles .yes).established false ∧
    ordinaryCompany.directAnalogy.established false := by decide

private def outcome (source text : String) (guard : Guard) : Branch String :=
  review.finding source [source] text guard

private def row (id text : String) (findings : List (Branch String)) : PackageCase :=
  ⟨"hgb-stock-branch-" ++ id,text,findings,review.asOf.tick?,[],[]⟩

private def one (id text source label : String) (guard : Guard) : PackageCase :=
  row id text [outcome source label guard]

private def attached (id text : String) (a : ArticlesAttachment) : PackageCase := row id text [
  outcome articlesSource "Eine geeignete öffentlich beglaubigte Satzungsabschrift ist nachgewiesen" a.copyComplies,
  outcome translationSource "Die erforderliche beglaubigte deutsche Übersetzung gehört zur Satzung" a.translationComplies]

private def boardFiled (id text : String) (a : OriginalBoardFiling) : PackageCase := row id text [
  outcome assuranceSource "Die vorgeschriebene Versicherung mit Belehrung liegt vor" a.assuranceComplies,
  outcome assuranceExceptionSource "Die Versicherung ist nach der EU- oder EWR-Ausnahme entbehrlich" a.assuranceException,
  outcome representationSource "Anschrift und Vertretungsbefugnisse sind angegeben" a.addressAndPowers]

private def changeFiled (id text : String) (a : ArticlesAmendment) : PackageCase := row id text [
  outcome amendmentSource "Der Vorstand hat die Satzungsänderung angemeldet" a.boardFiling,
  outcome amendmentDocumentSource "Der vollständige Wortlaut ist in beiden Teilen bescheinigt" a.completeTextCertified,
  outcome amendmentReferenceSource "Für die Eintragung genügt der Verweis auf die eingereichten Urkunden" a.referenceSuffices]

private def register (id text : String) (e : ClaimedBranchEntry) : PackageCase := row id text [
  outcome stockEntrySource "Die Angaben nach § 39 AktG sind enthalten" e.stockFields,
  outcome branchEntrySource "Die Angaben nach § 13e Abs. 2 Satz 3 bis 5 HGB sind enthalten" e.branchFields]

private def later (id text : String) (f : LaterFiling) : PackageCase := row id text [
  outcome boardChangeSource "Die Änderung von Vorstand oder Befugnis wurde nachgewiesen" f.boardChange,
  outcome dissolutionSource "Die Auflösung wurde durch den Vorstand angemeldet" f.dissolution,
  outcome liquidatorsSource "Die Abwickler und ihre Befugnisse wurden durch das zuständige Organ angemeldet" f.liquidatorChange,
  outcome liquidationEndSource "Die Abwicklung ist beendet und die Schlussrechnung vorgelegt" f.completion,
  outcome newBoardAssuranceSource "Neue Vorstandsmitglieder fallen unter die EU- oder EWR-Ausnahme" f.newBoardAssuranceException]

def cases : List PackageCase := [
  one "foreign-ag" "Eine österreichische AG errichtet eine inländische Zweigniederlassung." scopeSource "Die AG-Regeln gelten unmittelbar" (eu.inScope scopeSource),
  one "foreign-gmbh" "Die ausländische Gesellschaft ist eine GmbH." scopeSource "Die AG-Regeln gelten unmittelbar" (foreignGmbH.inScope scopeSource),
  attached "certified-articles" "Satzung und passende beglaubigte deutsche Übersetzung sind beigefügt." attachments,
  attached "uncertified-copy" "Die Satzungsabschrift ist nicht öffentlich beglaubigt." uncertifiedCopy,
  attached "wrong-translation" "Die beglaubigte Übersetzung bezieht sich auf eine ältere Fassung." unrelatedTranslation,
  attached "chosen-register" "Beglaubigte Abschrift und Übersetzung sind beim gewählten anderen Zweigniederlassungsregister hinterlegt, auf das die Anmeldung verweist." deposited,
  attached "uncertified-chosen-register" "Der Verweis trifft zu, doch die im gewählten Register hinterlegten Dokumente sind nicht beglaubigt." referencedButUncertified,
  attached "german-articles" "Die Satzung ist bereits in deutscher Sprache erstellt." germanArticles,
  boardFiled "third-country-board" "Ein Drittstaatenvorstand versichert nach erteilter Belehrung." board,
  boardFiled "eu-board" "Die AG unterliegt EU-Recht und gibt die Vorstandsvertretungsbefugnisse an." euBoard,
  boardFiled "eea-board" "Die AG unterliegt dem Recht eines EWR-Vertragsstaats." eeaBoard,
  boardFiled "missing-advice" "Der Drittstaatenvorstand hat die vorgeschriebene Belehrung nicht erhalten." notAdvised,
  boardFiled "missing-board-powers" "Bei der EU-AG fehlt die Angabe der Vorstandsvertretungsbefugnisse." withoutAuthority,
  one "all-fields" "Die gesetzlichen Satzungsangaben sind vollständig." mandatoryFieldsSource "Die Angaben sind in der regelmäßigen Form erforderlich und enthalten" fields.supplied,
  one "foreign-law-deviation" "Für die Satzungsangaben ist eine Abweichung wegen Auslandsrechts nötig." mandatoryFieldsSource "Die Angaben sind in der regelmäßigen Form erforderlich und enthalten" differentLaw.supplied,
  one "missing-share-classes" "Angaben zu Aktiengattungen fehlen." mandatoryFieldsSource "Die Angaben sind in der regelmäßigen Form erforderlich und enthalten" shareClassesMissing.supplied,
  one "anniversary" "Die Anmeldung geht am zweiten Jahrestag der Eintragung am Sitz ein." initialWindowSource "Die im Zweijahreszeitraum erforderlichen Gründungsangaben liegen vor" startup.complies,
  one "after-anniversary" "Die Anmeldung geht erst nach dem zweiten Jahrestag ein." initialWindowSource "Die zusätzlichen Gründungsangaben sind erforderlich" lateStartup.required,
  one "founders-missing" "Die Anmeldung im Zweijahreszeitraum nennt die Gründer nicht vollständig." initialWindowSource "Die im Zweijahreszeitraum erforderlichen Gründungsangaben liegen vor" missingFounders.complies,
  one "home-date-open" "Der Eintragungszeitpunkt am Sitz ist noch nicht ermittelt." initialWindowSource "Die zusätzlichen Gründungsangaben sind erforderlich" openDate.required,
  one "another-company-date" "Der beigebrachte Nachweis stammt vom Registerblatt einer anderen Gesellschaft." initialWindowSource "Der Eintrag belegt den Zweijahreszeitraum" otherCompanyDate.required,
  one "official-notice" "Die Bekanntmachung des Gerichts am Sitz ist dieser Anmeldung beigefügt." courtNoticeSource "Die erforderliche gerichtliche Bekanntmachung liegt vor" homeNotice.complies,
  one "private-notice" "Die Gesellschaft legt eine private Veröffentlichung vor." courtNoticeSource "Die erforderliche gerichtliche Bekanntmachung liegt vor" privateNotice.complies,
  register "complete-entry" "Die Eintragung nennt alle Aktiengesellschafts- und Zweigniederlassungsangaben." registration,
  register "capital-not-entered" "Im Eintrag fehlt die Höhe des Grundkapitals." absentStockCapital,
  register "branch-purpose-missing" "Der Gegenstand der Zweigniederlassung fehlt im Eintrag." absentBranchPurpose,
  register "third-country-law-missing" "Das Drittstaatenrecht fehlt im Eintrag." thirdMissingLaw,
  changeFiled "amended-articles" "Der Vorstand meldet die Satzungsänderung mit vollständig bescheinigtem Wortlaut." amendment,
  changeFiled "wrong-amendment-applicant" "Die Anmeldung ist dem Vorstand nicht zuzuordnen." unrelatedBoard,
  changeFiled "previous-text-mismatch" "Die unveränderten Bestimmungen sind nicht mit der zuletzt eingereichten Satzung abgeglichen." wrongOldText,
  changeFiled "register-field-change" "Die Satzungsänderung ändert ein Registerdatenfeld nach § 39 AktG." touchesRegister,
  changeFiled "foreign-amendment-form" "Das anwendbare Auslandsrecht erfordert eine Abweichung bei der Form der Satzungsanmeldung." amendedUnderDifferentLaw,
  later "board-change" "Der Vorstand weist die Bestellung eines neuen Drittstaatenvorstands nach." subsequent,
  later "board-change-unsupported" "Die Urkunden zum Vorstandswechsel wurden ohne den erforderlichen Nachweis vorgelegt." incorrectEvidence,
  later "eu-new-board" "Ein neu bestellter Vorstand einer dem EU-Recht unterliegenden AG meldet den Wechsel mit Nachweisen an." euNewBoard,
  later "authority-change-only" "Die Befugnis eines bestehenden Vorstandsmitglieds wird geändert." noNewBoard,
  later "dissolved" "Der Vorstand meldet die Auflösung." ordinaryDissolution,
  later "wrong-dissolution-organ" "Die Auflösung wird von einem Abwickler angemeldet." wrongDissolutionOrgan,
  later "first-liquidators" "Der Vorstand meldet die ersten Abwickler und deren Befugnisse an." firstLiquidators,
  later "later-liquidator" "Die amtierenden Abwickler melden ihren Wechsel an." changedLiquidators,
  later "wrong-liquidator-organ" "Den späteren Wechsel meldet der Vorstand." wrongLiquidatorOrgan,
  later "liquidation-complete" "Die Abwickler melden den Abschluss mit gelegter Schlussrechnung." completion,
  later "accounts-not-presented" "Die Abwickler haben die Schlussrechnung noch nicht gelegt." noClosingAccounts,
  one "branch-closure" "Die Zweigniederlassung wurde aufgehoben und das entsprechend erforderliche Verfahren durchgeführt." closureSource "Die Aufhebung wurde ordnungsgemäß angemeldet" closure.complies,
  one "closure-other-branch" "Die Unterlagen betreffen die Aufhebung einer anderen Zweigniederlassung." closureSource "Die Aufhebung wurde ordnungsgemäß angemeldet" otherBranchClosure.complies,
  one "stock-partnership" "Die Regel wird ohne organbedingte Abweichung auf eine ausländische KGaA angewandt." partnershipSource "Die AG-Regel gilt für diesen Vorgang entsprechend" analogy.directAnalogy,
  one "general-partner" "Für die KGaA handelt der vertretungsbefugte persönlich haftende Gesellschafter." partnershipSource "Der zuständige persönlich haftende Gesellschafter kann entsprechend anmelden" (partnerInsteadOfBoard.generalPartnerFiles .yes),
  one "partnership-specific-rule" "Die besondere KGaA-Regelung schließt die geprüfte Anmeldung aus." partnershipSource "Der zuständige persönlich haftende Gesellschafter kann entsprechend anmelden" (specialPartnershipRule.generalPartnerFiles .yes),
  one "partnership-rule-for-gmbh" "Der Antrag betrifft eine GmbH." partnershipSource "Die AG-Regel gilt für diesen Vorgang entsprechend" ordinaryCompany.directAnalogy
]

end GermanLegalLean.HGB.ForeignStockCompanyBranch.Examples

namespace GermanLegalLean.HGB.ForeignStockCompanyBranch

def package : BGB.Package :=
  ⟨"foreign-stock-company-branch","Inländische Zweigniederlassungen ausländischer AG und KGaA nach § 13f HGB",Examples.cases⟩

end GermanLegalLean.HGB.ForeignStockCompanyBranch
