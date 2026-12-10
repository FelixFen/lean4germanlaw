import GermanLegalLean.Statutes.HGB.ForeignCapitalCompanyBranch

namespace GermanLegalLean.HGB.ForeignStockCompanyBranch

open BGB.AvoidanceGrounds (Moment Observation)
open ForeignCapitalCompanyBranch (CapitalBranch CrossReferenceFiling)
open ForeignCompanyBranchRegistration (BranchProcess)

abbrev scopeSource := "hgb.13f.1.1.supplementary-stock-corporation-rules"
abbrev articlesSource := "hgb.13f.2.1.authenticated-articles"
abbrev translationSource := "hgb.13f.2.1.certified-german-translation"
abbrev assuranceSource := "hgb.13f.2.2.board-assurance"
abbrev representationSource := "hgb.13f.2.2.address-and-board-powers"
abbrev assuranceExceptionSource := "hgb.13f.2.3.eu-eea-exemption-from-assurance"
abbrev mandatoryFieldsSource := "hgb.13f.2.4.mandatory-articles-fields"
abbrev initialWindowSource := "hgb.13f.2.4.early-filing-founder-and-capital-disclosures"
abbrev courtNoticeSource := "hgb.13f.2.5.home-court-notice"
abbrev stockEntrySource := "hgb.13f.3.1.stock-company-register-data"
abbrev branchEntrySource := "hgb.13f.3.1.branch-register-data"
abbrev amendmentSource := "hgb.13f.4.1.board-files-articles-amendment"
abbrev amendmentDocumentSource := "hgb.13f.4.2.authenticated-complete-amended-articles"
abbrev amendmentReferenceSource := "hgb.13f.4.2.reference-to-filed-documents"
abbrev boardChangeSource := "hgb.13f.5.1.board-or-authority-change"
abbrev dissolutionSource := "hgb.13f.5.1.board-files-dissolution"
abbrev liquidatorsSource := "hgb.13f.5.1.register-liquidators-and-powers"
abbrev liquidationEndSource := "hgb.13f.5.1.liquidators-file-end-of-liquidation"
abbrev newBoardAssuranceSource := "hgb.13f.5.2.eu-eea-exemption-from-new-board-assurance"
abbrev closureSource := "hgb.13f.6.1.corresponding-branch-closure-procedure"
abbrev partnershipSource := "hgb.13f.7.1.corresponding-application-to-stock-partnerships"

structure StockBranch where
  branch : CapitalBranch
  deriving Repr

def StockBranch.inScope (s : StockBranch) (source : String) : Guard := .all [
  s.branch.statutoryBranch.scope source,
  .check "Die geprüfte Fassung des § 13f gilt seit dem DiRUG"
    (CommercialRegisterPublication.dirugStart.noLaterThan s.branch.statutoryBranch.assessment.asOf),
  match s.branch.statutoryBranch.kind with
  | .stockCorporation => .top
  | .unresolved => .fact "Einordnung als ausländische Aktiengesellschaft ist offen" .unknown [source]
  | _ => .bottom]

def StockBranch.partnershipInScope (s : StockBranch) : Guard := .all [
  s.branch.statutoryBranch.scope partnershipSource,
  .check "Die geprüfte Fassung gilt seit dem DiRUG"
    (CommercialRegisterPublication.dirugStart.noLaterThan s.branch.statutoryBranch.assessment.asOf),
  match s.branch.statutoryBranch.kind with
  | .partnershipLimitedByShares => .top
  | .unresolved => .fact "Einordnung als ausländische Kommanditgesellschaft auf Aktien ist offen" .unknown [partnershipSource]
  | _ => .bottom]

structure CorrespondingStockRule where
  stock : StockBranch
  matchingBranchMatter : Evidence := .unknown
  partnershipLawRequiresDifference : Evidence := .unknown
  noBoardRequiresDifference : Evidence := .unknown
  deriving Repr

def CorrespondingStockRule.directAnalogy (r : CorrespondingStockRule) : Guard := .all [
  r.stock.partnershipInScope,
  .fact "Die Regel für die ausländische Aktiengesellschaft betrifft genau diesen Zweigniederlassungsvorgang"
    r.matchingBranchMatter [partnershipSource],
  .deny (.fact "Die §§ 278 bis 290 AktG verlangen eine andere Behandlung" r.partnershipLawRequiresDifference [partnershipSource]),
  .deny (.fact "Das Fehlen eines Vorstands verlangt eine andere Behandlung" r.noBoardRequiresDifference [partnershipSource])]

structure BranchFiling where
  stock : StockBranch
  process : BranchProcess
  filingReceived : Observation
  homeRegistration : Observation
  homeRegisterFactMatchesCompany : Evidence := .unknown
  deriving Repr

def BranchFiling.inScope (f : BranchFiling) (source : String) : Guard := .all [
  f.stock.inScope source,
  ({ f.process with branch := f.stock.branch.statutoryBranch, operation := .application } : BranchProcess).venue,
  .check "Die Anmeldung hat die inländische Zweigniederlassung der konkret benannten Aktiengesellschaft zum Gegenstand"
    (f.process.branch.ownerId == f.stock.branch.statutoryBranch.ownerId &&
      f.process.branch.branchId == f.stock.branch.statutoryBranch.branchId),
  (match f.process.operation with
   | .application => .top
   | .unresolved => .fact "Art des Registervorgangs" .unknown [source]
   | _ => .bottom),
  f.filingReceived.seen f.stock.branch.statutoryBranch.assessment.asOf "Anmeldung beim inländischen Registergericht" [source],
  match f.filingReceived.when? with
  | some filed => .check "Die Anmeldung ist seit Inkrafttreten der geprüften Fassung eingegangen"
      (CommercialRegisterPublication.dirugStart.noLaterThan filed)
  | none => .fact "Tag der Anmeldung für die Normfassung" .unknown [source]]

def BranchFiling.inFirstTwoYears (f : BranchFiling) : Guard := .all [
  f.inScope initialWindowSource,
  .fact "Die Eintragung bezieht sich auf diese Aktiengesellschaft im Handelsregister ihres Sitzes"
    f.homeRegisterFactMatchesCompany [initialWindowSource],
  f.homeRegistration.seen f.stock.branch.statutoryBranch.assessment.asOf "Eintragung der Gesellschaft im Register des Sitzes" [initialWindowSource],
  match f.homeRegistration.when?, f.filingReceived.when? with
  | some registration, some filing =>
    match BGB.Deadlines.periodEnd registration.day .event (.years 2) with
    | .ok boundary =>
      .check "Anmeldung nach der Sitzeintragung und bis zum Ablauf ihres zweiten Jahrestags"
        (registration.noLaterThan filing && (compare filing.day boundary.lastDay).isLE)
    | .error _ => .fact "Ende des Zweijahreszeitraums" .unknown [initialWindowSource]
  | _, _ => .fact "Eintragungs- oder Anmeldedatum für die Zweijahresprüfung" .unknown [initialWindowSource]]

inductive ArticlesLanguage where
  | german | anotherLanguage | unresolved
  deriving Repr

structure ArticlesAttachment where
  filing : BranchFiling
  language : ArticlesLanguage
  articlesMatchCompany : Evidence := .unknown
  certifiedCopy : Evidence := .unknown
  germanTranslationCertified : Evidence := .unknown
  translationMatchesArticles : Evidence := .unknown
  filedWithApplication : Evidence := .unknown
  depositAtSelectedRegister : Option CrossReferenceFiling := none
  relevantDocumentsDeposited : Evidence := .unknown
  deriving Repr

def ArticlesAttachment.correctReference (a : ArticlesAttachment) (source : String) : Guard :=
  match a.depositAtSelectedRegister with
  | none => .bottom
  | some ref => .all [
    ref.complies,
    .check "Verweis betrifft diese Aktiengesellschaft, ihre Zweigniederlassung und die Satzung"
      (ref.choice.branch.statutoryBranch.ownerId == a.filing.stock.branch.statutoryBranch.ownerId &&
        ref.referencingBranch == a.filing.stock.branch.statutoryBranch.branchId),
    .fact "Die für die Prüfung maßgeblichen Unterlagen wurden beim gewählten Register eingereicht"
      a.relevantDocumentsDeposited [source],
    match ref.choice.document with
    | .articles => .top
    | .unresolved => .fact "Einreichung der Satzung im gewählten Register" .unknown [source]
    | _ => .bottom]

def ArticlesAttachment.copyComplies (a : ArticlesAttachment) : Guard := .all [
  a.filing.inScope articlesSource,
  .fact "Die beigefügte Satzung gehört zu dieser Gesellschaft" a.articlesMatchCompany [articlesSource],
  .fact "Die Abschrift der Satzung ist öffentlich beglaubigt" a.certifiedCopy [articlesSource],
  .any [
    .fact "Die Abschrift ist der Anmeldung beigefügt" a.filedWithApplication [articlesSource],
    a.correctReference articlesSource]]

def ArticlesAttachment.translationRequired (a : ArticlesAttachment) : Guard := .all [
  a.filing.inScope translationSource,
  .fact "Die vorgelegte Satzung gehört zu dieser Gesellschaft" a.articlesMatchCompany [translationSource],
  match a.language with
  | .german => .bottom
  | .anotherLanguage => .top
  | .unresolved => .fact "Sprache der Originalsatzung ist festgestellt" .unknown [translationSource]]

def ArticlesAttachment.translationComplies (a : ArticlesAttachment) : Guard := .all [
  a.translationRequired,
  .fact "Die deutsche Übersetzung ist beglaubigt" a.germanTranslationCertified [translationSource],
  .fact "Die deutsche Übersetzung bezieht sich auf die beigefügte Satzung" a.translationMatchesArticles [translationSource],
  .any [
    .fact "Die deutsche Übersetzung ist der Anmeldung beigefügt" a.filedWithApplication [translationSource],
    a.correctReference translationSource]]

structure OriginalBoardFiling where
  filing : BranchFiling
  allRelevantBoardMembersAssured : Evidence := .unknown
  assuranceCoversPrecludedAppointment : Evidence := .unknown
  advisedOfUnrestrictedDisclosureDuty : Evidence := .unknown
  branchAddress : String
  addressBelongsToBranch : Evidence := .unknown
  natureAndExtentOfAllBoardPowers : Evidence := .unknown
  deriving Repr

def OriginalBoardFiling.assuranceRequired (a : OriginalBoardFiling) : Guard :=
  .all [a.filing.inScope assuranceSource, a.filing.stock.branch.thirdCountryLaw assuranceExceptionSource]

def OriginalBoardFiling.assuranceException (a : OriginalBoardFiling) : Guard :=
  .all [a.filing.inScope assuranceExceptionSource,
    a.filing.stock.branch.governingLaw.otherContractingState assuranceExceptionSource]

def OriginalBoardFiling.assuranceComplies (a : OriginalBoardFiling) : Guard := .all [
  a.assuranceRequired,
  .fact "Die Vorstandsmitglieder haben selbst versichert" a.allRelevantBoardMembersAssured [assuranceSource],
  .fact "Die Versicherung erfasst die Bestellungshindernisse des § 37 Abs. 2 Satz 1 AktG"
    a.assuranceCoversPrecludedAppointment [assuranceSource],
  .fact "Die Vorstandsmitglieder wurden über ihre unbeschränkte Auskunftspflicht belehrt"
    a.advisedOfUnrestrictedDisclosureDuty [assuranceSource]]

def OriginalBoardFiling.addressAndPowers (a : OriginalBoardFiling) : Guard := .all [
  a.filing.inScope representationSource,
  .check "Die inländische Geschäftsanschrift ist angegeben" (!a.branchAddress.isEmpty),
  .fact "Die Anschrift gehört zur inländischen Zweigniederlassung" a.addressBelongsToBranch [representationSource],
  .fact "Art und Umfang der Vertretungsbefugnis der Vorstandsmitglieder sind angegeben"
    a.natureAndExtentOfAllBoardPowers [representationSource]]

structure ArticlesFields where
  filing : BranchFiling
  foreignLawRequiresDeviation : Evidence := .unknown
  firmAndSeat : Evidence := .unknown
  companyPurpose : Evidence := .unknown
  shareCapital : Evidence := .unknown
  typesNominalsNumberAndCategoriesOfShares : Evidence := .unknown
  bearerOrRegistered : Evidence := .unknown
  boardSizeAndComposition : Evidence := .unknown
  publicationProcedure : Evidence := .unknown
  deriving Repr

def ArticlesFields.supplied (a : ArticlesFields) : Guard := .all [
  a.filing.inScope mandatoryFieldsSource,
  .deny (.fact "Ausländisches Recht erfordert für diese Angaben eine Abweichung"
    a.foreignLawRequiresDeviation [mandatoryFieldsSource]),
  .fact "Firma und Sitz" a.firmAndSeat [mandatoryFieldsSource],
  .fact "Unternehmensgegenstand einschließlich der konkret erforderlichen Angaben über Erzeugnisse und Waren"
    a.companyPurpose [mandatoryFieldsSource],
  .fact "Höhe des Grundkapitals" a.shareCapital [mandatoryFieldsSource],
  .fact "Zerlegung und Gattungen des Grundkapitals" a.typesNominalsNumberAndCategoriesOfShares [mandatoryFieldsSource],
  .fact "Inhaber- oder Namensaktien" a.bearerOrRegistered [mandatoryFieldsSource],
  .fact "Vorstandsgröße und Zusammensetzung nach der Satzung" a.boardSizeAndComposition [mandatoryFieldsSource],
  .fact "Form der Bekanntmachungen" a.publicationProcedure [mandatoryFieldsSource]]

structure InitialDisclosure where
  filing : BranchFiling
  foreignLawRequiresDeviation : Evidence := .unknown
  specialAdvantagesAndFormationExpenseComplete : Evidence := .unknown
  contributionInKindAndAcquisitionDetailsComplete : Evidence := .unknown
  issuePriceReported : Evidence := .unknown
  foundersNamesAndResidencesComplete : Evidence := .unknown
  deriving Repr

def InitialDisclosure.required (d : InitialDisclosure) : Guard := .all [
  d.filing.inFirstTwoYears,
  .deny (.fact "Ausländisches Recht erfordert eine Abweichung bei den Gründungsangaben"
    d.foreignLawRequiresDeviation [initialWindowSource])]

def InitialDisclosure.complies (d : InitialDisclosure) : Guard := .all [
  d.required,
  .fact "Anwendbare Festsetzungen zu Sondervorteilen und Gründungsaufwand vollständig"
    d.specialAdvantagesAndFormationExpenseComplete [initialWindowSource],
  .fact "Anwendbare Festsetzungen zu Sacheinlagen und Sachübernahmen vollständig"
    d.contributionInKindAndAcquisitionDetailsComplete [initialWindowSource],
  .fact "Ausgabebetrag der Aktien angegeben" d.issuePriceReported [initialWindowSource],
  .fact "Name und Wohnort der Gründer angegeben" d.foundersNamesAndResidencesComplete [initialWindowSource]]

structure HomeCourtNotice where
  filing : BranchFiling
  issuedForRegisteredSeat : Evidence := .unknown
  judicialPublication : Evidence := .unknown
  attached : Evidence := .unknown
  deriving Repr

def HomeCourtNotice.complies (n : HomeCourtNotice) : Guard := .all [
  n.filing.inScope courtNoticeSource,
  .fact "Die Bekanntmachung ist für den Sitz dieser ausländischen Aktiengesellschaft ergangen"
    n.issuedForRegisteredSeat [courtNoticeSource],
  .fact "Der Nachweis ist die gerichtliche Bekanntmachung" n.judicialPublication [courtNoticeSource],
  .fact "Die Bekanntmachung ist dieser Anmeldung beigefügt" n.attached [courtNoticeSource]]

structure ClaimedBranchEntry where
  stock : StockBranch
  establishment : ForeignCompanyBranchRegistration.EstablishmentRecord
  stockIdentityAndPurpose : Evidence := .unknown
  capitalAndDateArticlesEstablished : Evidence := .unknown
  boardMembersAndPowers : Evidence := .unknown
  agentDisclosureWhenApplicable : Evidence := .unknown
  durationAndAuthorisedCapitalIfApplicable : Evidence := .unknown
  branchPurpose : String
  homeRegisterFactsWhenRequired : Evidence := .unknown
  legalForm : String
  branchRepresentativesAndPowers : Evidence := .unknown
  applicableThirdCountryLaw : String := ""
  deriving Repr

def ClaimedBranchEntry.inScope (e : ClaimedBranchEntry) (source : String) : Guard := .all [
  e.stock.inScope source,
  e.establishment.locationAndAddress,
  .check "Die Eintragung betrifft genau die Zweigniederlassung der ausländischen Aktiengesellschaft"
    (e.establishment.process.branch.ownerId == e.stock.branch.statutoryBranch.ownerId &&
      e.establishment.process.branch.branchId == e.stock.branch.statutoryBranch.branchId)]

def ClaimedBranchEntry.stockFields (e : ClaimedBranchEntry) : Guard := .all [
  e.inScope stockEntrySource,
  .fact "Firma, Sitz und Unternehmensgegenstand sind zutreffend verzeichnet"
    e.stockIdentityAndPurpose [stockEntrySource],
  .fact "Grundkapital und Tag der Satzungsfeststellung sind verzeichnet"
    e.capitalAndDateArticlesEstablished [stockEntrySource],
  .fact "Mitglieder des Vorstands und ihre Vertretungsbefugnisse sind verzeichnet"
    e.boardMembersAndPowers [stockEntrySource],
  .fact "Eine gegebenenfalls angemeldete Empfangsperson ist mit ihrer Anschrift verzeichnet"
    e.agentDisclosureWhenApplicable [stockEntrySource],
  .fact "Satzungsangaben über Dauer und genehmigtes Kapital sind berücksichtigt, sofern vorhanden"
    e.durationAndAuthorisedCapitalIfApplicable [stockEntrySource]]

def ClaimedBranchEntry.branchFields (e : ClaimedBranchEntry) : Guard := .all [
  e.inScope branchEntrySource,
  .check "Gegenstand der Zweigniederlassung und Rechtsform der Gesellschaft sind angegeben"
    (!e.branchPurpose.isEmpty && !e.legalForm.isEmpty),
  .fact "Gegebenenfalls nach Sitzrecht erforderliche Registerbezeichnung und Eintragungsnummer sind erfasst"
    e.homeRegisterFactsWhenRequired [branchEntrySource],
  .fact "Ständige Vertreter und deren Befugnisse sind vollständig erfasst"
    e.branchRepresentativesAndPowers [branchEntrySource],
  .fact "Eine gegebenenfalls angemeldete Empfangsperson ist mit ihrer Anschrift verzeichnet"
    e.agentDisclosureWhenApplicable [branchEntrySource],
  match e.stock.branch.governingLaw with
  | .otherEU | .otherEEA => .top
  | .thirdCountry => .check "Das maßgebliche Drittstaatenrecht ist angegeben"
      (!e.applicableThirdCountryLaw.isEmpty)
  | .germany => .bottom
  | .unknown => .fact "Das maßgebliche Gesellschaftsrecht ist ermittelt" .unknown [branchEntrySource]
  | .disputed => .fact "Das maßgebliche Gesellschaftsrecht ist streitig" .disputed [branchEntrySource]]

structure ArticlesAmendment where
  filing : BranchFiling
  adoptedAmendment : Evidence := .unknown
  boardFiled : Evidence := .unknown
  foreignLawRequiresDeviation : Evidence := .unknown
  fullTextFiled : Evidence := .unknown
  notaryMatchesAmendedTermsToResolution : Evidence := .unknown
  notaryMatchesOtherTermsToPreviousFiledText : Evidence := .unknown
  affectsSection39Information : Evidence := .unknown
  referencesActualFiledDocuments : Evidence := .unknown
  deriving Repr

def ArticlesAmendment.boardFiling (a : ArticlesAmendment) : Guard := .all [
  a.filing.inScope amendmentSource,
  .fact "Die Satzungsänderung der ausländischen Gesellschaft ist beschlossen" a.adoptedAmendment [amendmentSource],
  .fact "Der Vorstand dieser Gesellschaft hat die Änderung angemeldet" a.boardFiled [amendmentSource]]

def ArticlesAmendment.domesticProcedure (a : ArticlesAmendment) (source : String) : Guard := .all [
  a.boardFiling,
  .deny (.fact "Das auf die Satzung anwendbare ausländische Recht macht eine Abweichung nötig"
    a.foreignLawRequiresDeviation [source])]

def ArticlesAmendment.completeTextCertified (a : ArticlesAmendment) : Guard := .all [
  a.domesticProcedure amendmentDocumentSource,
  .fact "Der vollständige Wortlaut der Satzung ist beigefügt" a.fullTextFiled [amendmentDocumentSource],
  .fact "Der Notar bescheinigt die Übereinstimmung der geänderten Bestimmungen mit dem Änderungsbeschluss"
    a.notaryMatchesAmendedTermsToResolution [amendmentDocumentSource],
  .fact "Der Notar bescheinigt die Übereinstimmung des übrigen Wortlauts mit der zuletzt eingereichten vollständigen Satzung"
    a.notaryMatchesOtherTermsToPreviousFiledText [amendmentDocumentSource]]

def ArticlesAmendment.referenceSuffices (a : ArticlesAmendment) : Guard := .all [
  a.domesticProcedure amendmentReferenceSource,
  .deny (.fact "Die Änderung betrifft eines der nach § 39 AktG einzutragenden Datenfelder"
    a.affectsSection39Information [amendmentReferenceSource]),
  .fact "Die Eintragung verweist auf die tatsächlich eingereichten Änderungsunterlagen"
    a.referencesActualFiledDocuments [amendmentReferenceSource]]

inductive SubsequentMatter where
  | boardAppointment | otherBoardChange | boardAuthorityChange | dissolution
  | firstLiquidators | laterLiquidatorChange | liquidatorAuthorityChange | completionOfLiquidation
  | other | unresolved
  deriving Repr

inductive FilingOrgan where
  | board | liquidators | anotherPerson | unresolved
  deriving Repr

def FilingOrgan.isBoard (organ : FilingOrgan) (source : String) : Guard :=
  match organ with
  | .board => .top
  | .unresolved => .fact "Die Anmeldung ist dem Vorstand zuzuordnen" .unknown [source]
  | _ => .bottom

def FilingOrgan.isLiquidator (organ : FilingOrgan) (source : String) : Guard :=
  match organ with
  | .liquidators => .top
  | .unresolved => .fact "Die Anmeldung ist den Abwicklern zuzuordnen" .unknown [source]
  | _ => .bottom

structure LaterFiling where
  filing : BranchFiling
  matter : SubsequentMatter
  organ : FilingOrgan
  foreignLawRequiresDeviation : Evidence := .unknown
  changeDocumentsAuthentic : Evidence := .unknown
  includesLiquidatorsPowers : Evidence := .unknown
  liquidationCompleted : Evidence := .unknown
  closingAccountsPresented : Evidence := .unknown
  newBoardAssured : Evidence := .unknown
  membersAdvisedOfDisclosureDuty : Evidence := .unknown
  deriving Repr

def LaterFiling.domesticProcedure (f : LaterFiling) (source : String) : Guard := .all [
  f.filing.inScope source,
  .deny (.fact "Ausländisches Recht erfordert für den Vorgang eine Abweichung"
    f.foreignLawRequiresDeviation [source])]

def LaterFiling.boardChange (f : LaterFiling) : Guard := .all [
  f.domesticProcedure boardChangeSource,
  (match f.matter with
   | .boardAppointment | .otherBoardChange | .boardAuthorityChange => .top
   | .unresolved => .fact "Eine Änderung von Vorstand oder Vorstandsvertretungsbefugnis liegt vor" .unknown [boardChangeSource]
   | _ => .bottom),
  f.organ.isBoard boardChangeSource,
  .fact "Änderungsurkunden im Original oder in öffentlich beglaubigter Abschrift liegen vor"
    f.changeDocumentsAuthentic [boardChangeSource]]

def LaterFiling.dissolution (f : LaterFiling) : Guard := .all [
  f.domesticProcedure dissolutionSource,
  (match f.matter with
   | .dissolution => .top
   | .unresolved => .fact "Auflösung der Gesellschaft" .unknown [dissolutionSource]
   | _ => .bottom),
  f.organ.isBoard dissolutionSource]

def LaterFiling.liquidatorChange (f : LaterFiling) : Guard := .all [
  f.domesticProcedure liquidatorsSource,
  (match f.matter with
   | .firstLiquidators => f.organ.isBoard liquidatorsSource
   | .laterLiquidatorChange | .liquidatorAuthorityChange => f.organ.isLiquidator liquidatorsSource
   | .unresolved => .fact "Art der Änderung der Abwickler oder ihrer Vertretungsbefugnisse" .unknown [liquidatorsSource]
   | _ => .bottom),
  .fact "Die erforderlichen Angaben über die Vertretungsbefugnis liegen vor"
    f.includesLiquidatorsPowers [liquidatorsSource],
  .fact "Urkunden über Bestellung, Abberufung oder Befugnisse liegen im geeigneten Nachweis vor"
    f.changeDocumentsAuthentic [liquidatorsSource]]

def LaterFiling.completion (f : LaterFiling) : Guard := .all [
  f.domesticProcedure liquidationEndSource,
  (match f.matter with
   | .completionOfLiquidation => .top
   | .unresolved => .fact "Abschluss der Abwicklung als Gegenstand der Anmeldung" .unknown [liquidationEndSource]
   | _ => .bottom),
  f.organ.isLiquidator liquidationEndSource,
  .fact "Die Abwicklung ist beendet" f.liquidationCompleted [liquidationEndSource],
  .fact "Die Schlussrechnung ist gelegt" f.closingAccountsPresented [liquidationEndSource]]

def LaterFiling.newBoardCase (f : LaterFiling) : Guard :=
  match f.matter with
  | .boardAppointment => .top
  | .unresolved => .fact "Die Änderung betrifft das neu bestellte Vorstandsmitglied" .unknown [newBoardAssuranceSource]
  | _ => .bottom

def LaterFiling.newBoardAssuranceException (f : LaterFiling) : Guard := .all [
  f.filing.inScope newBoardAssuranceSource, f.newBoardCase,
  f.filing.stock.branch.governingLaw.otherContractingState newBoardAssuranceSource]

def LaterFiling.newBoardAssuranceComplies (f : LaterFiling) : Guard := .all [
  f.boardChange, f.newBoardCase,
  f.filing.stock.branch.thirdCountryLaw newBoardAssuranceSource,
  .fact "Die neuen Vorstandsmitglieder haben zu den einschlägigen Bestellungshindernissen versichert"
    f.newBoardAssured [newBoardAssuranceSource],
  .fact "Die neuen Vorstandsmitglieder wurden über ihre unbeschränkte Auskunftspflicht belehrt"
    f.membersAdvisedOfDisclosureDuty [newBoardAssuranceSource]]

structure ClosureFiling where
  filing : BranchFiling
  ending : Observation
  endedThisBranch : Evidence := .unknown
  proofBelongsToClosure : Evidence := .unknown
  adaptedEstablishmentFormalitiesSatisfied : Evidence := .unknown
  deriving Repr

def ClosureFiling.complies (f : ClosureFiling) : Guard := .all [
  f.filing.inScope closureSource,
  f.ending.seen f.filing.stock.branch.statutoryBranch.assessment.asOf "Aufhebung der inländischen Zweigniederlassung" [closureSource],
  .fact "Die Aufhebung betrifft genau diese Zweigniederlassung" f.endedThisBranch [closureSource],
  .fact "Die Unterlagen beziehen sich auf die Aufhebung dieser Zweigniederlassung" f.proofBelongsToClosure [closureSource],
  .fact "Die Errichtungsregeln sind für den Aufhebungsvorgang sinngemäß erfüllt"
    f.adaptedEstablishmentFormalitiesSatisfied [closureSource]]

def CorrespondingStockRule.generalPartnerFiles (r : CorrespondingStockRule) (personIsGeneralPartner : Evidence) : Guard := .all [
  r.stock.partnershipInScope,
  .fact "Es handelt sich um eine dem Vorstand entsprechende Anmeldung der Zweigniederlassung" r.matchingBranchMatter [partnershipSource],
  .deny (.fact "Eine weitere Regel der §§ 278 bis 290 AktG hindert die Anmeldung" r.partnershipLawRequiresDifference [partnershipSource]),
  .fact "Wegen des fehlenden Vorstands tritt der vertretungsbefugte persönlich haftende Gesellschafter an seine Stelle"
    r.noBoardRequiresDifference [partnershipSource],
  .fact "Die Anmeldung erfolgt durch den vertretungsbefugten persönlich haftenden Gesellschafter"
    personIsGeneralPartner [partnershipSource]]

end GermanLegalLean.HGB.ForeignStockCompanyBranch
