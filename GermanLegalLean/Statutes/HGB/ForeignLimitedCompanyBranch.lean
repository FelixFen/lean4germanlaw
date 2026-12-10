import GermanLegalLean.Statutes.HGB.ForeignCapitalCompanyBranch

namespace GermanLegalLean.HGB.ForeignLimitedCompanyBranch

open BGB.AvoidanceGrounds (Moment Observation)
open ForeignCapitalCompanyBranch (CapitalBranch CrossReferenceFiling)
open ForeignCompanyBranchRegistration (BranchProcess EstablishmentRecord)

abbrev scopeSource := "hgb.13g.1.1.supplementary-limited-liability-company-rules"
abbrev agreementSource := "hgb.13g.2.1.authenticated-company-agreement"
abbrev translationSource := "hgb.13g.2.1.certified-german-translation"
abbrev appointmentSource := "hgb.13g.2.2.manager-appointment-evidence"
abbrev assuranceSource := "hgb.13g.2.2.manager-assurance"
abbrev representationSource := "hgb.13g.2.2.address-and-management-powers"
abbrev assuranceExceptionSource := "hgb.13g.2.3.eu-eea-exemption-from-assurance"
abbrev initialWindowSource := "hgb.13g.2.4.early-disclosure-of-contributions-in-kind"
abbrev companyEntrySource := "hgb.13g.3.1.limited-company-register-data"
abbrev branchEntrySource := "hgb.13g.3.1.branch-register-data"
abbrev amendmentSource := "hgb.13g.4.1.managers-file-agreement-amendment"
abbrev amendmentDocumentSource := "hgb.13g.4.2.authenticated-complete-agreement"
abbrev amendmentReferenceSource := "hgb.13g.4.2.reference-to-filed-documents"
abbrev managementChangeSource := "hgb.13g.5.1.manager-change-or-end-of-authority"
abbrev dissolutionSource := "hgb.13g.5.1.file-dissolution"
abbrev liquidatorsSource := "hgb.13g.5.1.register-liquidators-and-powers"
abbrev liquidationEndSource := "hgb.13g.5.1.liquidators-file-end-of-liquidation"
abbrev newManagerAssuranceSource := "hgb.13g.5.2.eu-eea-exemption-from-new-manager-assurance"
abbrev closureSource := "hgb.13g.6.1.corresponding-branch-closure-procedure"

def appliesTo (b : CapitalBranch) (source : String) : Guard := .all [
  b.inScope source,
  match b.statutoryBranch.kind with
  | .limitedLiabilityCompany => .top
  | .unresolved => .fact "Einordnung als ausländische Gesellschaft mit beschränkter Haftung" .unknown [source]
  | _ => .bottom]

structure BranchFiling where
  branch : CapitalBranch
  process : BranchProcess
  filingReceived : Observation
  homeRegistration : Observation
  homeRegisterFactMatchesCompany : Evidence := .unknown
  deriving Repr

def BranchFiling.inScope (f : BranchFiling) (source : String) : Guard := .all [
  appliesTo f.branch source,
  ({ f.process with branch := f.branch.statutoryBranch, operation := .application } : BranchProcess).venue,
  .check "Anmeldung und Zweigniederlassung betreffen dieselbe ausländische Gesellschaft"
    (f.process.branch.ownerId == f.branch.statutoryBranch.ownerId &&
      f.process.branch.branchId == f.branch.statutoryBranch.branchId),
  (match f.process.operation with
   | .application => .top
   | .unresolved => .fact "Art des Registervorgangs" .unknown [source]
   | _ => .bottom),
  f.filingReceived.seen f.branch.statutoryBranch.assessment.asOf "Anmeldung beim inländischen Registergericht" [source],
  match f.filingReceived.when? with
  | some filed => .check "Anmeldung im Geltungszeitraum der geprüften Fassung"
      (CommercialRegisterPublication.dirugStart.noLaterThan filed)
  | none => .fact "Zeitpunkt der Anmeldung" .unknown [source]]

def BranchFiling.inFirstTwoYears (f : BranchFiling) : Guard := .all [
  f.inScope initialWindowSource,
  .fact "Die Eintragung im Handelsregister des Sitzes betrifft dieselbe Gesellschaft"
    f.homeRegisterFactMatchesCompany [initialWindowSource],
  f.homeRegistration.seen f.branch.statutoryBranch.assessment.asOf "Eintragung der Gesellschaft im Handelsregister des Sitzes" [initialWindowSource],
  match f.homeRegistration.when?, f.filingReceived.when? with
  | some registered, some filed =>
    match BGB.Deadlines.periodEnd registered.day .event (.years 2) with
    | .ok boundary =>
      .check "Die Anmeldung geht nach der Sitzeintragung und bis zum Ablauf des zweiten Jahrestags ein"
        (registered.noLaterThan filed && (compare filed.day boundary.lastDay).isLE)
    | .error _ => .fact "Ende des Zweijahreszeitraums" .unknown [initialWindowSource]
  | _, _ => .fact "Zeit der maßgeblichen Eintragung oder Anmeldung" .unknown [initialWindowSource]]

inductive AgreementLanguage where
  | german | anotherLanguage | unresolved
  deriving Repr

structure AgreementAttachment where
  filing : BranchFiling
  language : AgreementLanguage
  agreementMatchesCompany : Evidence := .unknown
  agreementCopyCertified : Evidence := .unknown
  translationCertified : Evidence := .unknown
  germanTranslationMatchesAgreement : Evidence := .unknown
  filedWithApplication : Evidence := .unknown
  depositAtSelectedRegister : Option CrossReferenceFiling := none
  relevantDocumentsDeposited : Evidence := .unknown
  deriving Repr

def AgreementAttachment.filingRoute (a : AgreementAttachment) (source : String) : Guard := .any [
  .fact "Das Dokument ist dieser Anmeldung beigefügt" a.filedWithApplication [source],
  match a.depositAtSelectedRegister with
  | none => .bottom
  | some ref => .all [
    ref.complies,
    .check "Der Verweis betrifft dieselbe Gesellschaft und diese Zweigniederlassung"
      (ref.choice.branch.statutoryBranch.ownerId == a.filing.branch.statutoryBranch.ownerId &&
        ref.referencingBranch == a.filing.branch.statutoryBranch.branchId),
    .fact "Das maßgebliche Dokument ist im gewählten Register hinterlegt" a.relevantDocumentsDeposited [source],
    match ref.choice.document with
    | .companyAgreement => .top
    | .unresolved => .fact "Verweis auf den Vertrag im gewählten Register" .unknown [source]
    | _ => .bottom]]

def AgreementAttachment.copyComplies (a : AgreementAttachment) : Guard := .all [
  a.filing.inScope agreementSource,
  .fact "Der Gesellschaftsvertrag gehört zu dieser ausländischen Gesellschaft" a.agreementMatchesCompany [agreementSource],
  .fact "Die Abschrift des Gesellschaftsvertrags ist öffentlich beglaubigt" a.agreementCopyCertified [agreementSource],
  a.filingRoute agreementSource]

def AgreementAttachment.translationRequired (a : AgreementAttachment) : Guard := .all [
  a.filing.inScope translationSource,
  .fact "Der Gesellschaftsvertrag gehört zu dieser ausländischen Gesellschaft" a.agreementMatchesCompany [translationSource],
  match a.language with
  | .anotherLanguage => .top
  | .german => .bottom
  | .unresolved => .fact "Ursprungssprache des Gesellschaftsvertrags" .unknown [translationSource]]

def AgreementAttachment.translationComplies (a : AgreementAttachment) : Guard := .all [
  a.translationRequired,
  .fact "Die deutsche Übersetzung ist beglaubigt" a.translationCertified [translationSource],
  .fact "Die Übersetzung entspricht dem geprüften Gesellschaftsvertrag"
    a.germanTranslationMatchesAgreement [translationSource],
  a.filingRoute translationSource]

structure ManagementFiling where
  filing : BranchFiling
  allManagersAppointedInAgreement : Evidence := .unknown
  appointmentProofForOtherManagers : Evidence := .unknown
  managersAssured : Evidence := .unknown
  assuranceCoversPrecludedAppointment : Evidence := .unknown
  advisedOfUnrestrictedDisclosureDuty : Evidence := .unknown
  branchAddress : String
  addressBelongsToBranch : Evidence := .unknown
  natureAndExtentOfAllManagerPowers : Evidence := .unknown
  deriving Repr

def ManagementFiling.appointmentProof (a : ManagementFiling) : Guard := .all [
  a.filing.inScope appointmentSource,
  .any [
    .fact "Alle Geschäftsführer sind im Gesellschaftsvertrag bestellt" a.allManagersAppointedInAgreement [appointmentSource],
    .fact "Die Legitimation jedes außerhalb des Vertrags bestellten Geschäftsführers ist beigefügt"
      a.appointmentProofForOtherManagers [appointmentSource]]]

def ManagementFiling.assuranceRequired (a : ManagementFiling) : Guard :=
  .all [a.filing.inScope assuranceSource, a.filing.branch.thirdCountryLaw assuranceExceptionSource]

def ManagementFiling.assuranceException (a : ManagementFiling) : Guard :=
  .all [a.filing.inScope assuranceExceptionSource, a.filing.branch.governingLaw.otherContractingState assuranceExceptionSource]

def ManagementFiling.assuranceComplies (a : ManagementFiling) : Guard := .all [
  a.assuranceRequired,
  .fact "Die Geschäftsführer haben die Versicherung abgegeben" a.managersAssured [assuranceSource],
  .fact "Die Versicherung bezieht sich auf die Bestellungshindernisse des § 8 Abs. 3 GmbHG"
    a.assuranceCoversPrecludedAppointment [assuranceSource],
  .fact "Die Geschäftsführer sind über die unbeschränkte gerichtliche Auskunftspflicht belehrt"
    a.advisedOfUnrestrictedDisclosureDuty [assuranceSource]]

def ManagementFiling.addressAndPowers (a : ManagementFiling) : Guard := .all [
  a.filing.inScope representationSource,
  .check "Inländische Geschäftsanschrift ist angegeben" (!a.branchAddress.isEmpty),
  .fact "Die Anschrift gehört zur inländischen Zweigniederlassung" a.addressBelongsToBranch [representationSource],
  .fact "Art und Umfang der Vertretungsbefugnisse jedes Geschäftsführers sind angegeben"
    a.natureAndExtentOfAllManagerPowers [representationSource]]

structure ContributionDisclosure where
  filing : BranchFiling
  establishesBranch : Evidence := .unknown
  contributionsInKind : Evidence := .unknown
  foreignLawRequiresDeviation : Evidence := .unknown
  contributionSubjectsSpecified : Evidence := .unknown
  relatedNominalAmountsSpecified : Evidence := .unknown
  deriving Repr

def ContributionDisclosure.required (d : ContributionDisclosure) : Guard := .all [
  d.filing.inFirstTwoYears,
  .fact "Die Anmeldung betrifft die Errichtung dieser Zweigniederlassung" d.establishesBranch [initialWindowSource],
  .fact "Der Gesellschaftsvertrag enthält Sacheinlagen" d.contributionsInKind [initialWindowSource],
  .deny (.fact "Das ausländische Recht macht bei den Festsetzungen eine Abweichung nötig"
    d.foreignLawRequiresDeviation [initialWindowSource])]

def ContributionDisclosure.complies (d : ContributionDisclosure) : Guard := .all [
  d.required,
  .fact "Die Gegenstände der Sacheinlagen sind vollständig angegeben" d.contributionSubjectsSpecified [initialWindowSource],
  .fact "Die Nennbeträge der Geschäftsanteile sind den Sacheinlagen zugeordnet" d.relatedNominalAmountsSpecified [initialWindowSource]]

structure RegisterEntry where
  branch : CapitalBranch
  establishment : EstablishmentRecord
  identityAndBusinessPurpose : Evidence := .unknown
  capitalAndAgreementDate : Evidence := .unknown
  managersAndPowers : Evidence := .unknown
  durationOrAuthorisedCapitalIfApplicable : Evidence := .unknown
  receivingAgentIfApplicable : Evidence := .unknown
  branchPurpose : String
  homeRegistrationWhenRequired : Evidence := .unknown
  companyForm : String
  permanentRepresentativesAndPowers : Evidence := .unknown
  applicableThirdCountryLaw : String := ""
  deriving Repr

def RegisterEntry.inScope (e : RegisterEntry) (source : String) : Guard := .all [
  appliesTo e.branch source, e.establishment.locationAndAddress,
  .check "Die Eintragung betrifft genau die Zweigniederlassung der ausländischen Gesellschaft"
    (e.establishment.process.branch.ownerId == e.branch.statutoryBranch.ownerId &&
      e.establishment.process.branch.branchId == e.branch.statutoryBranch.branchId)]

def RegisterEntry.companyFields (e : RegisterEntry) : Guard := .all [
  e.inScope companyEntrySource,
  .fact "Firma, Sitz und Unternehmensgegenstand sind zutreffend verzeichnet"
    e.identityAndBusinessPurpose [companyEntrySource],
  .fact "Stammkapital und Tag des Abschlusses des Gesellschaftsvertrags sind verzeichnet"
    e.capitalAndAgreementDate [companyEntrySource],
  .fact "Geschäftsführer und ihre Vertretungsbefugnisse sind verzeichnet" e.managersAndPowers [companyEntrySource],
  .fact "Vertragsangaben zu Dauer oder genehmigtem Kapital sind verzeichnet, sofern vorhanden"
    e.durationOrAuthorisedCapitalIfApplicable [companyEntrySource],
  .fact "Die gegebenenfalls angemeldete Empfangsperson ist mit ihrer Anschrift verzeichnet"
    e.receivingAgentIfApplicable [companyEntrySource]]

def RegisterEntry.branchFields (e : RegisterEntry) : Guard := .all [
  e.inScope branchEntrySource,
  .check "Der Gegenstand der Zweigniederlassung und die Rechtsform der Gesellschaft sind angegeben"
    (!e.branchPurpose.isEmpty && !e.companyForm.isEmpty),
  .fact "Das ausländische Register und die Nummer sind angegeben, sofern eine Eintragung nach Sitzrecht vorgesehen ist"
    e.homeRegistrationWhenRequired [branchEntrySource],
  .fact "Ständige Vertreter und deren Befugnisse sind verzeichnet"
    e.permanentRepresentativesAndPowers [branchEntrySource],
  .fact "Die gegebenenfalls angemeldete Empfangsperson ist mit ihrer Anschrift verzeichnet"
    e.receivingAgentIfApplicable [branchEntrySource],
  match e.branch.governingLaw with
  | .otherEU | .otherEEA => .top
  | .thirdCountry => .check "Das maßgebliche Drittstaatenrecht ist angegeben"
      (!e.applicableThirdCountryLaw.isEmpty)
  | .germany => .bottom
  | .unknown => .fact "Das maßgebliche Gesellschaftsrecht ist ermittelt" .unknown [branchEntrySource]
  | .disputed => .fact "Das maßgebliche Gesellschaftsrecht ist streitig" .disputed [branchEntrySource]]

structure AgreementAmendment where
  filing : BranchFiling
  amendmentAdopted : Evidence := .unknown
  managersFiled : Evidence := .unknown
  foreignLawRequiresDeviation : Evidence := .unknown
  fullTextFiled : Evidence := .unknown
  notaryMatchesChangesToResolution : Evidence := .unknown
  notaryMatchesUnchangedTermsToPriorText : Evidence := .unknown
  affectsSection10Information : Evidence := .unknown
  referencesActualDocuments : Evidence := .unknown
  deriving Repr

def AgreementAmendment.managersFile (a : AgreementAmendment) : Guard := .all [
  a.filing.inScope amendmentSource,
  .fact "Die betreffende Vertragsänderung wurde beschlossen" a.amendmentAdopted [amendmentSource],
  .fact "Die zuständigen Geschäftsführer haben die Änderung angemeldet" a.managersFiled [amendmentSource]]

def AgreementAmendment.domesticProcedure (a : AgreementAmendment) (source : String) : Guard := .all [
  a.managersFile,
  .deny (.fact "Das ausländische Recht macht eine Abweichung bei der Anmeldung nötig"
    a.foreignLawRequiresDeviation [source])]

def AgreementAmendment.completeTextCertified (a : AgreementAmendment) : Guard := .all [
  a.domesticProcedure amendmentDocumentSource,
  .fact "Der vollständige Wortlaut des Gesellschaftsvertrags ist eingereicht"
    a.fullTextFiled [amendmentDocumentSource],
  .fact "Notarielle Bescheinigung zum Änderungsbeschluss liegt vor"
    a.notaryMatchesChangesToResolution [amendmentDocumentSource],
  .fact "Notarielle Bescheinigung zum zuletzt eingereichten unveränderten Vertragswortlaut liegt vor"
    a.notaryMatchesUnchangedTermsToPriorText [amendmentDocumentSource]]

def AgreementAmendment.referenceSuffices (a : AgreementAmendment) : Guard := .all [
  a.domesticProcedure amendmentReferenceSource,
  .deny (.fact "Die Änderung betrifft eines der nach § 10 GmbHG einzutragenden Datenfelder"
    a.affectsSection10Information [amendmentReferenceSource]),
  .fact "Die Eintragung verweist auf die tatsächlich eingereichten Änderungsunterlagen"
    a.referencesActualDocuments [amendmentReferenceSource]]

inductive SubsequentMatter where
  | managerAppointment | managerDeparture | endOfRepresentingPower | otherChangeOfAuthority
  | reportableDissolution | insolvencyRuling | defectInAgreement
  | firstLiquidators | laterLiquidatorChange | liquidatorAuthorityChange | completionOfLiquidation
  | other | unresolved
  deriving Repr

inductive FilingOrgan where
  | managers | liquidators | anotherPerson | unresolved
  deriving Repr

structure LaterFiling where
  filing : BranchFiling
  matter : SubsequentMatter
  organ : FilingOrgan
  authorisedForFiling : Evidence := .unknown
  foreignLawRequiresDeviation : Evidence := .unknown
  changeDocumentsAuthentic : Evidence := .unknown
  includesLiquidatorsPowers : Evidence := .unknown
  liquidationCompleted : Evidence := .unknown
  closingAccountsPresented : Evidence := .unknown
  newManagersAssured : Evidence := .unknown
  newManagersAdvised : Evidence := .unknown
  deriving Repr

def LaterFiling.domesticProcedure (f : LaterFiling) (source : String) : Guard := .all [
  f.filing.inScope source,
  .fact "Die anmeldende Person ist für den konkreten Vorgang befugt" f.authorisedForFiling [source],
  .deny (.fact "Ausländisches Recht erfordert eine Abweichung für diesen Vorgang"
    f.foreignLawRequiresDeviation [source])]

def LaterFiling.managementChange (f : LaterFiling) : Guard := .all [
  f.domesticProcedure managementChangeSource,
  (match f.matter with
   | .managerAppointment | .managerDeparture | .endOfRepresentingPower => .top
   | .unresolved => .fact "Personenwechsel oder Beendigung der Vertretungsbefugnis" .unknown [managementChangeSource]
   | _ => .bottom),
  .fact "Die erforderlichen Urkunden zur Bestellung oder Beendigung liegen in Urschrift oder öffentlich beglaubigter Abschrift vor"
    f.changeDocumentsAuthentic [managementChangeSource]]

def LaterFiling.dissolution (f : LaterFiling) : Guard := .all [
  f.domesticProcedure dissolutionSource,
  match f.matter with
  | .reportableDissolution => .top
  | .unresolved => .fact "Eine anzumeldende Auflösung der Gesellschaft liegt vor" .unknown [dissolutionSource]
  | _ => .bottom]

def LaterFiling.liquidatorChange (f : LaterFiling) : Guard := .all [
  f.domesticProcedure liquidatorsSource,
  .fact "Die erforderlichen Angaben über die Vertretungsbefugnis der Liquidatoren liegen vor"
    f.includesLiquidatorsPowers [liquidatorsSource],
  match f.matter, f.organ with
  | .firstLiquidators, .managers | .laterLiquidatorChange, .liquidators =>
    .fact "Die Urkunden zur Bestellung oder zum Personenwechsel liegen in der vorgeschriebenen Form bei"
      f.changeDocumentsAuthentic [liquidatorsSource]
  | .liquidatorAuthorityChange, .liquidators => .top
  | .unresolved, _ | _, .unresolved => .fact "Änderung und zuständiges Anmeldeorgan sind festgestellt" .unknown [liquidatorsSource]
  | _, _ => .bottom]

def LaterFiling.completion (f : LaterFiling) : Guard := .all [
  f.domesticProcedure liquidationEndSource,
  (match f.matter, f.organ with
   | .completionOfLiquidation, .liquidators => .top
   | .unresolved, _ | _, .unresolved =>
     .fact "Der Abschluss der Liquidation wird durch die Liquidatoren angemeldet" .unknown [liquidationEndSource]
   | _, _ => .bottom),
  .fact "Die Liquidation ist beendet" f.liquidationCompleted [liquidationEndSource],
  .fact "Die Schlussrechnung ist gelegt" f.closingAccountsPresented [liquidationEndSource]]

def LaterFiling.newManagerCase (f : LaterFiling) : Guard :=
  match f.matter with
  | .managerAppointment => .top
  | .unresolved => .fact "Die Anmeldung betrifft neu bestellte Geschäftsführer" .unknown [newManagerAssuranceSource]
  | _ => .bottom

def LaterFiling.newManagerAssuranceException (f : LaterFiling) : Guard := .all [
  f.filing.inScope newManagerAssuranceSource, f.newManagerCase,
  f.filing.branch.governingLaw.otherContractingState newManagerAssuranceSource]

def LaterFiling.newManagerAssuranceComplies (f : LaterFiling) : Guard := .all [
  f.managementChange, f.newManagerCase,
  f.filing.branch.thirdCountryLaw newManagerAssuranceSource,
  .fact "Neue Geschäftsführer haben die erforderliche Versicherung abgegeben"
    f.newManagersAssured [newManagerAssuranceSource],
  .fact "Neue Geschäftsführer sind über die Auskunftspflicht belehrt"
    f.newManagersAdvised [newManagerAssuranceSource]]

structure ClosureFiling where
  filing : BranchFiling
  branchEnded : Observation
  proofOfEndingMatchesBranch : Evidence := .unknown
  adaptedEstablishmentFormalitiesSatisfied : Evidence := .unknown
  deriving Repr

def ClosureFiling.complies (f : ClosureFiling) : Guard := .all [
  f.filing.inScope closureSource,
  f.branchEnded.seen f.filing.branch.statutoryBranch.assessment.asOf "Aufhebung der inländischen Zweigniederlassung" [closureSource],
  .fact "Die vorgelegten Nachweise betreffen die Aufhebung dieser Zweigniederlassung" f.proofOfEndingMatchesBranch [closureSource],
  .fact "Die für die Aufhebung sinngemäß geltenden Errichtungsregeln sind erfüllt"
    f.adaptedEstablishmentFormalitiesSatisfied [closureSource]]

end GermanLegalLean.HGB.ForeignLimitedCompanyBranch
