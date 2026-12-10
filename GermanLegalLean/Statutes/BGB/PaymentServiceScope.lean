import GermanLegalLean.Statutes.BGB.PaidBusinessManagement

namespace GermanLegalLean.BGB.PaymentServiceScope

open PaidBusinessManagement (MandateProvision SpecialProvision fact gap evaluatedNonAcceptanceOffer
  nonAcceptancePositionForNotice nonAcceptanceNoticeProvided)
open MandatePerformance (NonAcceptance)
open PerformanceBreach (Occurrence)

abbrev mandateSource := "bgb.675c.1.1.corresponding-mandate-law-for-payment-service-contract"
abbrev exceptionSource := "bgb.675c.1.1.priority-of-different-payment-subtitle-provisions"
abbrev moneySource := "bgb.675c.2.1.subtitle-applies-to-issue-and-use-of-e-money"
abbrev definitionsSource := "bgb.675c.3.1.kwg-and-zag-definitions-apply"
abbrev accountExclusionSource := "bgb.675c.4.1.account-information-contract-excluded-from-the-rest-of-subtitle"
abbrev accountNoticeSource := "bgb.675c.4.1.section-675d-paragraph-2-sentence-2-remains-applicable"
abbrev accountProofSource := "bgb.675c.4.1.section-675d-paragraph-3-remains-applicable"

structure Reference where
  contract : String
  user : String
  serviceProvider : String
  component : String
  deriving BEq, Repr

def Reference.identified (r : Reference) : Guard :=
  .check "Vertrag, Dienstleister, verwendende Person und geprüfter Vertragsbestandteil sind bezeichnet"
    (!r.contract.isEmpty && !r.user.isEmpty && !r.serviceProvider.isEmpty && r.user != r.serviceProvider &&
      !r.component.isEmpty)

structure AccountInformation where
  scope : Reference
  externalAccountProviders : List String
  servesConsolidatedInformationOnThisUsersPaymentAccounts : Evidence := .unknown
  actuallyIsOnlineService : Evidence := .unknown
  deriving Repr

def AccountInformation.qualifies (a : AccountInformation) (r : Reference) : Guard :=
  if a.scope != r then gap definitionsSource "Prüfung eines Kontoinformationsdienstes für genau diesen Vertragsbestandteil"
  else .all [
  .check "Kontoinformationsdienst betrifft diesen Vertragsbestandteil und Zahlungskonten bei bezeichneten anderen Diensten"
    (!a.externalAccountProviders.isEmpty && a.externalAccountProviders.Nodup &&
      a.externalAccountProviders.all (fun x => !x.isEmpty && x != r.serviceProvider)),
  fact definitionsSource "Online-Dienst im Sinne des § 1 Abs. 34 ZAG"
    a.actuallyIsOnlineService,
  fact definitionsSource "Dienst teilt konsolidierte Informationen über die konkreten Zahlungskonten des Zahlungsdienstnutzers mit"
    a.servesConsolidatedInformationOnThisUsersPaymentAccounts]

/-- § 1 Abs. 1 Satz 2 ZAG. Der konkrete Ausschlusskatalog des § 2 bleibt eine eigene Prüfung. -/
inductive ServiceKind where
  | cashDeposit | cashWithdrawal | paymentWithoutCredit | paymentWithCredit | acquiring
  | moneyRemittance | initiation | accountInformation (account : AccountInformation)
  | other | unknown | disputed
  deriving Repr

def ServiceKind.classification (k : ServiceKind) (r : Reference) : Guard :=
  match k with
  | .cashDeposit => fact definitionsSource "Einzahlungsgeschäft nach § 1 Abs. 1 Satz 2 Nr. 1 ZAG" .yes
  | .cashWithdrawal => fact definitionsSource "Auszahlungsgeschäft nach § 1 Abs. 1 Satz 2 Nr. 2 ZAG" .yes
  | .paymentWithoutCredit => fact definitionsSource "Zahlungsgeschäft ohne Kreditgewährung nach § 1 Abs. 1 Satz 2 Nr. 3 ZAG" .yes
  | .paymentWithCredit => fact definitionsSource "Zahlungsgeschäft mit Kreditgewährung nach § 1 Abs. 1 Satz 2 Nr. 4 ZAG" .yes
  | .acquiring => fact definitionsSource "Akquisitionsgeschäft nach § 1 Abs. 1 Satz 2 Nr. 5 ZAG" .yes
  | .moneyRemittance => fact definitionsSource "Finanztransfergeschäft nach § 1 Abs. 1 Satz 2 Nr. 6 ZAG" .yes
  | .initiation => fact definitionsSource "Zahlungsauslösedienst nach § 1 Abs. 1 Satz 2 Nr. 7 ZAG" .yes
  | .accountInformation details => details.qualifies r
  | .other => fact definitionsSource "Die konkrete Leistung ist ein gesetzlich erfasster Zahlungsdienst" .no
  | .unknown => gap definitionsSource "Einordnung der bezeichneten Leistung gemäß Zahlungsdiensteaufsichtsgesetz"
  | .disputed => fact definitionsSource "Einordnung der bezeichneten Leistung ist streitig" .disputed

structure PaymentTerms where
  scope : Reference
  services : ServiceKind
  termsIdentifyThisServiceInThisComponent : Evidence := .unknown
  correspondingBusinessManagementContract : Evidence := .unknown
  excludedUnderSection2Zag : Evidence := .unknown
  deriving Repr

def PaymentTerms.serviceClassifies (p : PaymentTerms) (r : Reference) : Guard :=
  if p.scope != r then gap definitionsSource "Zahlungsdiensteprüfung für genau diesen Vertragsbestandteil"
  else .all [
  p.services.classification r,
  .deny (fact definitionsSource "Für die ganz konkret geprüfte Zahlungsleistung greift eine Ausnahme nach dem ZAG"
    p.excludedUnderSection2Zag)]

def PaymentTerms.qualifies (p : PaymentTerms) (r : Reference) : Guard := .all [
  p.serviceClassifies r,
  fact definitionsSource "Gerade dieser bezeichnete Bestandteil hat die eingeordnete Zahlungsleistung zum Gegenstand"
    p.termsIdentifyThisServiceInThisComponent]

def PaymentTerms.businessManagementKind (p : PaymentTerms) : Guard :=
  fact mandateSource "Der bezeichnete Vertragsbestandteil ist Geschäftsbesorgung über die konkret eingeordneten Zahlungsdienste"
    p.correspondingBusinessManagementContract

inductive Storage where
  | electronic | magnetic | other | unknown | disputed
  deriving Repr

def Storage.qualifies : Storage → Guard
  | .electronic | .magnetic => fact definitionsSource "Geldwert wird elektronisch einschließlich magnetischer Speicherung gespeichert" .yes
  | .other => fact definitionsSource "Die im Vertrag bezeichnete Art der Speicherung erfüllt die Definition" .no
  | .unknown => gap definitionsSource "Elektronische oder magnetische Speicherung des bezeichneten Werts"
  | .disputed => fact definitionsSource "Die Art der Speicherung ist streitig" .disputed

structure ElectronicValue where
  scope : Reference
  value : String
  storage : Storage
  claimAgainstIssuer : Evidence := .unknown
  issuedAgainstPaymentForPaymentTransactions : Evidence := .unknown
  acceptedByOthersBesidesIssuer : Evidence := .unknown
  usesExcludedInstrumentUnderSection2No10 : Evidence := .unknown
  usedOnlyForTransactionsUnderSection2No11 : Evidence := .unknown
  contractedForIssueAndUseOfThisValue : Evidence := .unknown
  deriving Repr

def ElectronicValue.qualifies (e : ElectronicValue) (r : Reference) : Guard :=
  if e.scope != r then gap moneySource "E-Geld-Prüfung für genau diesen Vertragsbestandteil und monetären Wert"
  else .all [
  .check "Monetärer Wert und der genau darauf bezogene Vertragsbestandteil sind bestimmt"
    !e.value.isEmpty,
  e.storage.qualifies,
  fact definitionsSource "Wert verkörpert eine Forderung gegen den im Vertrag bezeichneten Emittenten" e.claimAgainstIssuer,
  fact definitionsSource "Ausgabe ist gegen Zahlung eines Geldbetrags für Zahlungsvorgänge im Sinne des § 675f Abs. 4 Satz 1 vorgesehen"
    e.issuedAgainstPaymentForPaymentTransactions,
  fact definitionsSource "Auch vom Emittenten verschiedene natürliche oder juristische Personen nehmen den Wert an"
    e.acceptedByOthersBesidesIssuer,
  .deny (fact definitionsSource "Wert ist auf einem ausgenommenen Instrument nach § 2 Abs. 1 Nr. 10 ZAG gespeichert"
    e.usesExcludedInstrumentUnderSection2No10),
  .deny (fact definitionsSource "Wert wird ausschließlich für ausgenommene Vorgänge nach § 2 Abs. 1 Nr. 11 ZAG eingesetzt"
    e.usedOnlyForTransactionsUnderSection2No11),
  fact moneySource "Der bezeichnete konkrete Vertrag hat die Ausgabe und Nutzung dieses E-Gelds zum Gegenstand"
    e.contractedForIssueAndUseOfThisValue]

inductive Basis where
  | paymentService (p : PaymentTerms)
  | electronicMoney (e : ElectronicValue)
  | other | unknown | disputed
  deriving Repr

structure Contract where
  ref : Reference
  concluded : Occurrence
  asOf : Tick
  applicableVersion : Evidence := .unknown
  conclusionLegallyEstablished : Evidence := .unknown
  reviewedComponentIsIdentified : Evidence := .unknown
  basis : Basis
  deriving Repr

def Contract.bound (c : Contract) (source : String) : Guard := .all [
  c.ref.identified,
  .check "Rechtlich geprüfter Vertragsschluss ist identifiziert" !c.concluded.name.isEmpty,
  c.concluded.observed c.asOf "Der konkrete Vertrag dieses Dienstes ist geschlossen" [source],
  fact source "Gepinnte Normfassung gilt für dieses Vertragsverhältnis" c.applicableVersion,
  fact source "Entstehung des konkreten Vertrags und seine Anwendungsvoraussetzungen sind rechtlich festgestellt"
    c.conclusionLegallyEstablished,
  fact source "Der sachliche Umfang der konkreten Leistung ist beurteilt und bei gemischtem Vertrag eigenständig abgegrenzt"
    c.reviewedComponentIsIdentified]

def Contract.paymentService (c : Contract) : Guard := .all [
  c.bound mandateSource,
  match c.basis with
  | .paymentService assessment => assessment.qualifies c.ref
  | .electronicMoney _ | .other => fact mandateSource "Dieser konkrete Vertragsbestandteil hat eine Geschäftsbesorgung über Zahlungsdienste zum Gegenstand" .no
  | .unknown => gap mandateSource "Einschlägiger Vertragsgegenstand"
  | .disputed => fact mandateSource "Vertragsgegenstand ist streitig" .disputed]

def Contract.mandateRelationship (c : Contract) : Guard := .all [
  c.paymentService,
  match c.basis with
  | .paymentService p => p.businessManagementKind
  | _ => .top]

def Contract.electronicMoney (c : Contract) : Guard := .all [
  c.bound moneySource,
  match c.basis with
  | .electronicMoney assessment => assessment.qualifies c.ref
  | .paymentService _ | .other => fact moneySource "Dieser Vertragsbestandteil betrifft die Ausgabe und Nutzung von E-Geld" .no
  | .unknown => gap moneySource "Vertragsgegenstand als Ausgabe und Nutzung von E-Geld nach ZAG"
  | .disputed => fact moneySource "Vertragsgegenstand als Ausgabe und Nutzung von E-Geld ist streitig" .disputed]

def Contract.accountInformation (c : Contract) : Guard := .all [
  c.paymentService,
  match c.basis with
  | .paymentService assessment => match assessment.services with
    | .accountInformation _ => fact accountExclusionSource "Konkret abgegrenzte Leistung ist ein Kontoinformationsdienst" .yes
    | .unknown => gap accountExclusionSource "Vertragsgegenstand als Kontoinformationsdienst"
    | .disputed => fact accountExclusionSource "Vorliegen eines Kontoinformationsdienstes ist streitig" .disputed
    | _ => fact accountExclusionSource "Konkret abgegrenzte Leistung ist ein Kontoinformationsdienst" .no
  | .unknown => gap accountExclusionSource "Vertragsgegenstand als Kontoinformationsdienst"
  | .disputed => fact accountExclusionSource "Einordnung des Vertragsgegenstands ist streitig" .disputed
  | _ => .bottom]

inductive Target where
  | accountInformationNotice | informationBurden | remainingPaymentSubtitle
  deriving Repr

def Target.source : Target → String
  | .accountInformationNotice => accountNoticeSource
  | .informationBurden => accountProofSource
  | .remainingPaymentSubtitle => accountExclusionSource

def Target.accountException (target : Target) : Guard :=
  match target with
  | .accountInformationNotice =>
    fact target.source "§ 675d Abs. 2 Satz 2 bleibt auch für Kontoinformationsdienste anwendbar" .yes
  | .informationBurden =>
    fact target.source "§ 675d Abs. 3 bleibt auch für Kontoinformationsdienste anwendbar" .yes
  | .remainingPaymentSubtitle =>
    fact target.source "Für den abgegrenzten Kontoinformationsdienst ist der übrige Zahlungsdiensteuntertitel ausgeschlossen" .no

def Contract.subtitleApplies (c : Contract) (target : Target) : Guard := .any [
  c.electronicMoney,
  .all [c.paymentService,
    .any [.deny c.accountInformation,.all [c.accountInformation,target.accountException]]]]

def Contract.accountExcludedFromRemainder (c : Contract) : Guard :=
  .all [c.accountInformation,.deny (Target.accountException .remainingPaymentSubtitle)]

structure ReferenceReview where
  scope : Reference
  provision : MandateProvision
  special : SpecialProvision
  deriving Repr

def ReferenceReview.relevant (r : ReferenceReview) (c : Contract) : Guard := .all [
  c.mandateRelationship,.deny c.accountInformation,
  .check "Verweisung betrifft genau den bezeichneten Vertrag und seinen abgegrenzten Zahlungsdienst" (r.scope == c.ref),
  if r.provision == .terminationProtection then
    fact mandateSource "§ 671 Abs. 2 gehört zu den in § 675c Abs. 1 ausdrücklich genannten Verweisungen" .no
  else fact mandateSource (r.provision.location ++ " gehört zu den in § 675c Abs. 1 ausdrücklich genannten Verweisungen") .yes]

def ReferenceReview.corresponds (r : ReferenceReview) (c : Contract) : Guard :=
  .all [r.relevant c,r.special.allowsReference r.provision .paymentServices exceptionSource]

def ReferenceReview.preempted (r : ReferenceReview) (c : Contract) : Guard :=
  .all [r.relevant c,r.special.displaces r.provision .paymentServices exceptionSource]

structure RejectedServiceOffer where
  ref : Reference
  terms : PaymentTerms
  request : NonAcceptance
  special : SpecialProvision
  rejectedAfterOfferAtSameMark : Evidence := .unknown
  noticeAfterRejectionAtSameMark : Evidence := .unknown
  deriving Repr

def RejectedServiceOffer.mustReportRejection (r : RejectedServiceOffer) : Guard :=
  let offer := r.request.offer.ref
  .all [r.ref.identified,r.terms.qualifies r.ref,r.terms.businessManagementKind,
    .check "Nichtannahme betrifft genau den angebotenen Zahlungsdienst und die bezeichneten Beteiligten"
      (offer.id == r.ref.contract && offer.principal == r.ref.user && offer.agent == r.ref.serviceProvider &&
        offer.business == r.ref.component),
    match r.terms.services with
    | .accountInformation _ => fact accountExclusionSource "Die §-663-Verweisung gilt im Zahlungsdiensteuntertitel für Kontoinformationsdienste" .no
    | _ => .top,
    evaluatedNonAcceptanceOffer r.request mandateSource r.rejectedAfterOfferAtSameMark,
    nonAcceptancePositionForNotice r.request,
    r.special.allowsReference .rejectionNotice .paymentServices exceptionSource]

def RejectedServiceOffer.reportedPromptly (r : RejectedServiceOffer) : Guard :=
  .all [r.mustReportRejection,nonAcceptanceNoticeProvided r.request r.noticeAfterRejectionAtSameMark]

inductive DefinitionStatute where
  | bankingAct | paymentServicesSupervisionAct
  deriving Repr

def Contract.definitionsApply (c : Contract) (statute : DefinitionStatute) : Guard := .all [
  .any [c.paymentService,c.electronicMoney],
  match statute with
  | .bankingAct => fact definitionsSource "Für den konkret geprüften Zahlungsdienstbereich gelten die Begriffsbestimmungen des KWG" .yes
  | .paymentServicesSupervisionAct => fact definitionsSource "Für den konkret geprüften Zahlungsdienstbereich gelten die Begriffsbestimmungen des ZAG" .yes]

structure CrrProvider where
  scope : Reference
  isCrrCreditInstitutionUnderSection1Paragraph3dKwg : Evidence := .unknown
  legallyAdmittedToRelevantDomesticOperations : Evidence := .unknown
  actuallyProvidesIdentifiedPaymentServices : Evidence := .unknown
  deriving Repr

def CrrProvider.qualifies (p : CrrProvider) (c : Contract) : Guard := .all [
  c.ref.identified,
  fact definitionsSource "Rechtsfassung für den konkret untersuchten Dienstleister ist bestimmt" c.applicableVersion,
  match c.basis with
  | .paymentService terms => terms.serviceClassifies c.ref
  | .unknown => gap definitionsSource "Konkrete Tätigkeit ist als Zahlungsdienst gemäß ZAG eingeordnet"
  | .disputed => fact definitionsSource "Einordnung der tatsächlichen Tätigkeit als Zahlungsdienst ist streitig" .disputed
  | _ => .bottom,
  .check "Einstufung als inländisch zugelassenes CRR-Kreditinstitut ist genau dem konkreten Zahlungsdienst zugeordnet"
    (p.scope == c.ref),
  fact definitionsSource "Identifiziertes Unternehmen ist CRR-Kreditinstitut im Sinne von § 1 Abs. 3d Satz 1 KWG"
    p.isCrrCreditInstitutionUnderSection1Paragraph3dKwg,
  fact definitionsSource "Institut ist nach der konkret beurteilten Zulassung oder Zweigstellenregel im Inland für die einschlägigen Geschäfte zugelassen"
    p.legallyAdmittedToRelevantDomesticOperations,
  fact definitionsSource "Institut erbringt wirklich die konkret eingeordneten Zahlungsdienste, § 1 Abs. 1 Satz 1 Nr. 3 ZAG"
    p.actuallyProvidesIdentifiedPaymentServices]

end GermanLegalLean.BGB.PaymentServiceScope
