import GermanLegalLean.Statutes.BGB.HolidayConsumerInformation

namespace GermanLegalLean.BGB.HolidayContractFormAndLanguage

open HolidayConsumerInformation (Negotiation NegotiationRef MarketOffer ContractClass
  Conclusion ConsumerDeclaration PriorInformation AnnexPacket RelativeOrder Transmission)
open PerformanceBreach (Occurrence)

abbrev languageSource := "bgb.483.1.1.consumer-residence-language"
abbrev nationalitySource := "bgb.483.1.2.optional-other-member-state-nationality-language"
abbrev informationLanguageSource := "bgb.483.1.3.same-language-rules-for-information-and-withdrawal"
abbrev notarialLanguageSource := "bgb.483.2.1.german-notarial-and-certified-translation"
abbrev languageNullitySource := "bgb.483.3.1.nullity-for-contract-language-or-notarial-translation"
abbrev formSource := "bgb.484.1.1.written-form-unless-stricter"
abbrev termSource := "bgb.484.2.1.prior-information-becomes-agreed-content"
abbrev forceMajeureSource := "bgb.484.2.2.unilateral-variation-requires-force-majeure"
abbrev notificationSource := "bgb.484.2.3.text-notice-of-changes-before-conclusion"
abbrev amendmentSource := "bgb.484.2.4.changes-effective-only-if-included-and-flagged"
abbrev detailsSource := "bgb.484.2.5.mandatory-contract-document-contents"
abbrev informationContentSource := "bgb.484.2.5.1.include-precontractual-information"
abbrev partyContentSource := "bgb.484.2.5.2.include-names-and-service-addresses"
abbrev expressionContentSource := "bgb.484.2.5.3.include-date-and-place-of-declarations"
abbrev documentSource := "bgb.484.3.1.provide-original-or-copy"
abbrev locationLanguageSource := "bgb.484.3.2.certified-housing-location-translation"
abbrev stockExceptionSource := "bgb.484.3.3.no-translation-duty-for-multinational-stock"

private def branch (id src subject outcome : String) (guard : Guard) (t : Option Tick := none) : Branch String :=
  ⟨"holiday-contract-" ++ id, [src], subject, outcome, guard, if guard.established then t else none⟩

inductive Membership where
  | eu | eeaOnly | outside | unknown | disputed
  deriving BEq, Repr

def Membership.qualifies (m : Membership) (allowsEea : Bool) : Evidence :=
  match m with
  | .eu => .yes | .eeaOnly => if allowsEea then .yes else .no | .outside => .no
  | .unknown => .unknown | .disputed => .disputed

structure StateLanguageRecord where
  state : String
  membership : Membership
  officialLanguages : List String
  legallyVerifiedAt : Tick
  completeOfficialLanguageList : Evidence := .unknown
  deriving Repr

def StateLanguageRecord.membershipAt (s : StateLanguageRecord) (t : Tick) (allowsEea : Bool) (src : String) : Guard :=
  .all [.check "Staat ist konkret bezeichnet und Mitgliedschaft zeitlich zugeordnet" (!s.state.isEmpty && s.legallyVerifiedAt == t),
    .fact (if allowsEea then "Der bezeichnete Staat gehört zur EU oder zum EWR" else "Der bezeichnete Staat ist EU-Mitgliedstaat")
      (s.membership.qualifies allowsEea) [src]]

def StateLanguageRecord.inventory (s : StateLanguageRecord) (t : Tick) (src : String) : Guard := .all [
  .check "Sprachstatus ist rechtlich für diesen Staat und denselben Zeitpunkt bestimmt" (!s.state.isEmpty && s.legallyVerifiedAt == t),
  .fact "Liste der Amtssprachen ist rechtlich vollständig und eindeutig"
    (match s.completeOfficialLanguageList with
      | .yes =>
        if !s.officialLanguages.isEmpty && s.officialLanguages.length == s.officialLanguages.eraseDups.length &&
          s.officialLanguages.all (!·.isEmpty) then .yes else .disputed
      | .disputed => .disputed
      | _ => .unknown) [src]]

def StateLanguageRecord.sameFrame (a b : StateLanguageRecord) : Bool :=
  a.state == b.state && a.membership == b.membership && a.legallyVerifiedAt == b.legallyVerifiedAt &&
    a.officialLanguages.all b.officialLanguages.contains && b.officialLanguages.all a.officialLanguages.contains &&
    a.completeOfficialLanguageList == b.completeOfficialLanguageList

inductive LanguageRoute where
  | residence (noNationalityAlternativeIsExercised : Evidence)
  | electedNationality (nationality : StateLanguageRecord) (hasThisNationality : Evidence) (electsThisState : Evidence)
  | unknown | disputed
  deriving Repr

structure LanguageBasis where
  negotiation : NegotiationRef
  legallyRelevantAt : Tick
  timeLegallyDetermined : Evidence := .unknown
  residence : StateLanguageRecord
  thisConsumersLegalResidence : Evidence := .unknown
  route : LanguageRoute
  chosenLanguage : Option String := none
  choiceLegallyMadeByConsumer : Evidence := .unknown
  deriving Repr

def LanguageBasis.source (b : LanguageBasis) : String :=
  match b.route with | .electedNationality .. => nationalitySource | _ => languageSource

def LanguageBasis.selectedState (b : LanguageBasis) : StateLanguageRecord :=
  match b.route with | .electedNationality state .. => state | _ => b.residence

def LanguageBasis.expectedLanguage (b : LanguageBasis) : Option String :=
  match b.selectedState.officialLanguages with
  | [only] => some only
  | _ => b.chosenLanguage

def LanguageBasis.scope (b : LanguageBasis) (f : Negotiation) : Guard :=
  let src := b.source
  .all [f.scope src, b.negotiation.scope f, .check "Sprachprüfung betrifft einen Zeitpunkt bis zur Bewertung"
    (b.legallyRelevantAt ≤ f.offer.asOf),
    .fact "Maßgeblicher Zeitpunkt für Wohnsitz, Staatsangehörigkeit und Sprachwahl ist rechtlich zugeordnet"
      b.timeLegallyDetermined [src],
    .fact "Dieser Staat ist für den konkret bezeichneten Verbraucher der rechtlich maßgebliche Wohnsitzstaat"
      b.thisConsumersLegalResidence [src],
    b.residence.membershipAt b.legallyRelevantAt true src,
    (match b.route with
    | .residence defaultApplies =>
      .fact "Für diesen Verbraucher ist die Wohnsitzregel maßgeblich"
        (if defaultApplies == .no then .unknown else defaultApplies) [src]
    | .electedNationality n national elected => .all [
      .check "Gewählte Staatsangehörigkeit gehört zu einem anderen Staat als der Wohnsitz" (n.state != b.residence.state),
      n.membershipAt b.legallyRelevantAt false src,
      .fact "Verbraucher besitzt die bezeichnete Staatsangehörigkeit" national [src],
      .fact "Verbraucher hat sein Wahlrecht für die Amtssprache dieses anderen Staates ausgeübt" elected [src]]
    | .unknown => .fact "Ob Verbraucher sein Wahlrecht zugunsten seines anderen Mitgliedstaats ausgeübt hat" .unknown [src]
    | .disputed => .fact "Maßgeblicher Sprachweg für diesen Verbraucher ist streitig" .disputed [src]),
    b.selectedState.inventory b.legallyRelevantAt src,
    match b.selectedState.officialLanguages with
    | [_] => .top
    | _ => .all [.fact "Verbraucher wählt die Amtssprache für diesen konkreten Vertrag"
        (if b.choiceLegallyMadeByConsumer == .no then .unknown else b.choiceLegallyMadeByConsumer) [src],
      match b.chosenLanguage with
      | some language => .check "Die gewählte Sprache ist im rechtlich ausgewählten Staat Amtssprache"
          (b.selectedState.officialLanguages.contains language)
      | none => .fact "Konkrete gewählte Amtssprache fehlt" .unknown [src]]]

def LanguageBasis.matches (b : LanguageBasis) (stated : String) : Guard :=
  match b.expectedLanguage with
  | some required => .check s!"Das Dokument ist in der maßgeblichen Sprache {required} abgefasst" (stated == required)
  | none => .fact "Maßgebliche gesetzliche oder gewählte Amtssprache" .unknown [b.source]

def LanguageBasis.permits (b : LanguageBasis) (f : Negotiation) (language : String) : Guard :=
  let basis := b.scope f
  if basis.established then .all [basis, b.matches language]
  else if basis.established false then
    .fact "Maßgebliche Amtssprache bleibt nach Prüfung der eingegebenen Sprachwahl offen" .unknown [b.source]
  else basis

inductive DocumentKind where
  | contract | information | withdrawalNotice
  deriving BEq, Repr

def DocumentKind.label : DocumentKind → String
  | .contract => "Vertrag" | .information => "vorvertragliche Informationen" | .withdrawalNotice => "Widerrufsbelehrung"

structure Document where
  negotiation : NegotiationRef
  id : String
  kind : DocumentKind
  inLanguage : String
  identifiesAuthenticDocumentOfThisKind : Evidence := .unknown
  languageEstablished : Evidence := .unknown
  deriving Repr

def Document.identity (d : Document) (f : Negotiation) (src : String) : Guard := .all [
  d.negotiation.scope f, .check "Genau bezeichnetes Dokument ist identifizierbar" !d.id.isEmpty,
  .fact "Das Dokument ist für diesen konkreten Vertrag oder seine Anbahnung rechtlich zugeordnet"
    d.identifiesAuthenticDocumentOfThisKind [src]]

def Document.scope (d : Document) (f : Negotiation) (src : String) : Guard := .all [
  d.identity f src, .check "Bezeichnete Sprache ist identifizierbar" !d.inLanguage.isEmpty,
  .fact "Die Sprache des gesamten konkret geprüften Dokuments ist hinreichend bestimmt"
    d.languageEstablished [src]]

def documentLanguageRule (f : Negotiation) (b : LanguageBasis) (d : Document) : Branch String :=
  let src := if d.kind == .contract then b.source else informationLanguageSource
  branch "document-uses-the-applicable-official-language" src (f.subject ++ ", " ++ d.id)
    s!"Die für dieses Dokument ({d.kind.label}) rechtlich maßgebliche Amtssprache ist gewahrt."
    (.all [d.scope f src, b.permits f d.inLanguage])

inductive NotarialRequirement where
  | germanNotary (notary : String) (mustNotarizeUnderGermanLaw : Evidence)
  | outside (confirmed : Evidence)
  | unknown | disputed
  deriving Repr

def NotarialRequirement.germanGuard (r : NotarialRequirement) : Guard :=
  let src := notarialLanguageSource
  match r with
  | .germanNotary notary e => .all [.check "Deutscher Notar ist bezeichnet" !notary.isEmpty,
    .fact "Gerade dieser Vertrag ist durch den bezeichneten deutschen Notar zu beurkunden" e [src]]
  | .outside e => .deny (.fact "Eine Beurkundung durch einen deutschen Notar ist für diesen Vertrag rechtlich nicht vorgeschrieben" e [src])
  | .unknown => .fact "Erforderliche Beurkundung durch einen deutschen Notar" .unknown [src]
  | .disputed => .fact "Erforderliche Beurkundung durch einen deutschen Notar ist streitig" .disputed [src]

def NotarialRequirement.ordinaryLanguageGuard (r : NotarialRequirement) : Guard :=
  let src := notarialLanguageSource
  match r with
  | .outside e => .fact "Die sprachbezogene Sonderregel für einen deutschen Notar ist für diesen Vertrag rechtlich ausgeschlossen" e [src]
  | .germanNotary _ .yes => .bottom
  | .unknown | .germanNotary .. => .fact "Welche Sprachregel für diesen Vertrag rechtlich greift" .unknown [src]
  | .disputed => .fact "Welche Sprachregel für diesen Vertrag rechtlich greift, ist streitig" .disputed [src]

structure CertifiedTranslation where
  negotiation : NegotiationRef
  originalDocument : String
  translationId : String
  language : String
  providedAt : Occurrence
  legallyCertifiedForThisOriginal : Evidence := .unknown
  actuallyProvidedToConsumer : Evidence := .unknown
  handedAtLegallyRequiredStage : Evidence := .unknown
  deriving Repr

def CertifiedTranslation.identity (p : CertifiedTranslation) (f : Negotiation) (d : Document) : Guard :=
  .all [p.negotiation.scope f,
    .check "Übersetzung gehört zum geprüften Original und ist eigenständig bestimmt"
      (p.originalDocument == d.id && !p.translationId.isEmpty && p.translationId != d.id && !p.language.isEmpty)]

def CertifiedTranslation.delivery (p : CertifiedTranslation) (f : Negotiation) (src : String) : Guard := .all [
  p.providedAt.observed f.offer.asOf "Rechtlich zugehörige Aushändigung dieser Übersetzung" [src],
  .fact "Genau die Übersetzung dieses Vertrags ist rechtlich beglaubigt" p.legallyCertifiedForThisOriginal [src],
  .fact "Beglaubigte Übersetzung wurde dem konkret bezeichneten Verbraucher ausgehändigt" p.actuallyProvidedToConsumer [src],
  .fact "Aushändigung erfolgte zur im konkreten Fall rechtlich gebotenen Verfahrensphase" p.handedAtLegallyRequiredStage [src]]

inductive TranslationRecord where
  | provided (copy : CertifiedTranslation)
  | absent (completeReviewShowsNoQualifyingTranslation : Evidence)
  | unknown | disputed
  deriving Repr

def TranslationRecord.conformance (r : TranslationRecord) (f : Negotiation) (d : Document) (src : String)
    (contentCheck : String → Guard) : Guard :=
  match r with
  | .provided p =>
    if (p.identity f d).established then .all [p.identity f d, contentCheck p.language, p.delivery f src]
    else .fact "Aushändigung einer zum konkreten Vertrag gehörenden beglaubigten Übersetzung ist ungeklärt" .unknown [src]
  | .absent e =>
    .fact "Für diesen konkreten Vertrag erforderliche beglaubigte Übersetzung ist ausgehändigt"
      (if e == .yes then .no else if e == .disputed then .disputed else .unknown) [src]
  | .unknown => .fact "Beglaubigte Übersetzung und ihr Empfang durch den Verbraucher" .unknown [src]
  | .disputed => .fact "Aushändigung einer beglaubigten Übersetzung an den Verbraucher ist streitig" .disputed [src]

structure NotarialLanguage where
  requirement : NotarialRequirement
  deed : Document
  section5DeedLanguageLegallyFulfilled : Evidence := .unknown
  section16AssistanceLegallyFulfilled : Evidence := .unknown
  translation : TranslationRecord
  deriving Repr

def NotarialLanguage.needsTranslation (r : NotarialLanguage) (f : Negotiation) (b : LanguageBasis) : Guard :=
  let src := notarialLanguageSource
  .all [r.requirement.germanGuard, r.deed.scope f src, b.scope f,
    .check "Das geprüfte notariell zu beurkundende Dokument ist der Vertrag" (r.deed.kind == .contract),
    .deny (b.matches r.deed.inLanguage)]

def NotarialLanguage.translationCompliance (r : NotarialLanguage) (f : Negotiation) (b : LanguageBasis) : Guard :=
  .any [b.matches r.deed.inLanguage,
    r.translation.conformance f r.deed notarialLanguageSource b.matches]

def NotarialLanguage.otherProcedure (r : NotarialLanguage) : Guard :=
  let src := notarialLanguageSource
  .all [.fact "Für diese Urkunde rechtlich einschlägige Sprachanforderungen nach § 5 BeurkG sind erfüllt"
      r.section5DeedLanguageLegallyFulfilled [src],
    .fact "Für diese Urkunde relevante Übersetzungs-, Dolmetsch- und Verfahrensanforderungen nach § 16 BeurkG sind erfüllt"
      r.section16AssistanceLegallyFulfilled [src]]

def notarialLanguageDutyRule (f : Negotiation) (b : LanguageBasis) (r : NotarialLanguage) : Branch String :=
  branch "german-notary-must-supply-certified-consumer-language-translation" notarialLanguageSource f.subject
    "Bei erforderlicher deutscher Beurkundung gelten §§ 5 und 16 BeurkG. Wegen der unterschiedlichen Sprachen muss dem Verbraucher eine beglaubigte Übersetzung in seiner nach § 483 bestimmten Amtssprache ausgehändigt werden."
    (r.needsTranslation f b)

def notarialLanguageComplianceRule (f : Negotiation) (b : LanguageBasis) (r : NotarialLanguage) : Branch String :=
  let src := notarialLanguageSource
  branch "german-notarial-translation-condition-satisfied" src f.subject
    "Für diesen konkret deutsch notariell zu beurkundenden Vertrag sind die sprachbezogenen Anforderungen einschließlich der erforderlichen beglaubigten Übersetzung erfüllt."
    (.all [r.requirement.germanGuard, r.deed.scope f src, b.scope f,
      .check "Geprüft wird die Sprache des notariell zu beurkundenden Vertrags" (r.deed.kind == .contract),
      r.otherProcedure, r.translationCompliance f b])

def languageNullityRule (f : Negotiation) (c : Conclusion) (b : LanguageBasis) (r : NotarialLanguage) : Branch String :=
  let src := languageNullitySource
  branch "contract-void-for-established-statutory-language-defect" src (f.subject ++ ", " ++ r.deed.id)
    "Der konkret bezeichnete Vertrag ist nach § 483 Abs. 3 wegen des nachgewiesenen Verstoßes gegen die für den Vertrag maßgebliche Sprach- oder Übersetzungsanforderung nichtig."
    (.all [c.scope f, r.deed.scope f src, b.scope f,
      .check "Sprachmangel betrifft den Vertrag selbst" (r.deed.kind == .contract),
      .any [.all [r.requirement.ordinaryLanguageGuard, .deny (b.matches r.deed.inLanguage)],
        .all [r.requirement.germanGuard,
          .any [.deny (r.translationCompliance f b),
            if r.otherProcedure.established then .bottom
            else .fact "Nichtigkeitsrelevanz eines etwaigen weiteren konkreten Beurkundungsmangels"
              .unknown [src, notarialLanguageSource]]]]])

inductive RequiredForm where
  | ordinaryWriting (nothingStricterRequired : Evidence)
  | stricter (kind : Form.FormKind) (bindingSpecialRequirement : Evidence)
  | unknown | disputed
  deriving Repr

def RequiredForm.scope : RequiredForm → Guard
  | .ordinaryWriting e => .fact "Für den bezeichneten Vertrag greift die gesetzliche Schriftform ohne strengere Spezialvorschrift" e [formSource]
  | .stricter kind e => .all [
    .check "Die bezeichnete Spezialform ist rechtlich abgrenzbar"
      (kind == .notarial || kind == .authentication || kind == .other),
    .fact "Diese abgegrenzte strengere Form ist nach einer für diesen Vertrag geltenden Vorschrift tatsächlich vorgeschrieben"
      e [formSource]]
  | .unknown => .fact "Schriftform oder für den Vertrag strengere Form" .unknown [formSource]
  | .disputed => .fact "Maßgeblicher gesetzlicher Formstandard ist streitig" .disputed [formSource]

def RequiredForm.compliance (r : RequiredForm) (f : Form.Facts) : Guard :=
  match r with
  | .ordinaryWriting _ => Form.writtenForm f
  | .stricter kind _ => Form.normForm { subject := "Urlaubsvertrag", kind := kind, origin := .statutory, facts := f }
  | .unknown | .disputed => r.scope

structure ContractForm where
  document : Document
  required : RequiredForm
  facts : Form.Facts
  formEvidenceBelongsToThisContract : Evidence := .unknown
  deriving Repr

def contractFormDutyRule (f : Negotiation) (r : RequiredForm) : Branch String :=
  branch "contract-requires-writing-or-applicable-stricter-form" formSource f.subject
    "Für diesen Urlaubsvertrag ist gesetzliche Schriftform vorgeschrieben, soweit eine konkret einschlägige Vorschrift keine strengere Form verlangt."
    (.all [f.scope formSource, r.scope])

def ContractForm.scope (r : ContractForm) (f : Negotiation) : Guard := .all [
  f.scope formSource, r.document.identity f formSource, r.required.scope,
  .check "Prüfung erfasst diesen Vertrag und Erklärungen beider Parteien"
    (r.document.kind == .contract && r.facts.declarations.isContract),
  .fact "Formbelege sind dem Original genau dieses Vertrags zugeordnet" r.formEvidenceBelongsToThisContract [formSource]]

def contractFormComplianceRule (f : Negotiation) (r : ContractForm) : Branch String :=
  branch "applicable-contract-form-is-proved" formSource (f.subject ++ ", " ++ r.document.id)
    "Der konkret bezeichnete Vertrag erfüllt die für ihn tatsächlich einschlägige gesetzliche Form."
    (.all [r.scope f, r.required.compliance r.facts])

def invalidityAfterFormDefectRule (f : Negotiation) (c : Conclusion) (r : ContractForm)
    (noAdditionalCureOrException : Evidence) : Branch String :=
  branch "established-contract-form-defect-causes-invalidity-under-general-rule" formSource (f.subject ++ ", " ++ r.document.id)
    "Der konkret festgestellte Mangel der gesetzlich erforderlichen Vertragsform begründet Nichtigkeit nach § 125 Satz 1 im geprüften Anwendungsbereich."
    (.all [r.scope f, c.scope f, .deny (r.required.compliance r.facts),
      .fact "Eine einschlägige gesetzliche Sonderwirkung oder Heilung ist für den konkreten Prüfabschnitt ausgeschlossen"
        noAdditionalCureOrException [formSource, "bgb.125.1.statutory-form-invalidity"]])

inductive PriorTermLocation where
  | standardForm | separatePartThree
  deriving Repr

structure PriorTerm where
  negotiation : NegotiationRef
  id : String
  occurrence : ConsumerDeclaration
  provided : PriorInformation
  isThisSpecificPrecontractualTerm : Evidence := .unknown
  location : PriorTermLocation := .standardForm
  deriving Repr

def PriorTerm.transmission (t : PriorTerm) : Option Transmission :=
  match t.location with
  | .standardForm => some t.provided.transmission
  | .separatePartThree => t.provided.separatelyTransmittedDetails

def PriorTerm.documentScope (t : PriorTerm) (document : Transmission) : Guard :=
  let packet := t.provided.packet
  match t.location, packet.details with
  | .standardForm, _ => .check "Konkrete Angabe stammt aus genau dem bezeichneten und bereitgestellten Formblatt"
      (!packet.document.isEmpty && packet.document == document.document)
  | .separatePartThree, .otherwiseProvided expected _ indicated =>
    .all [.check "Die einzelne Angabe steht in genau dem verknüpften zusätzlichen Dokument mit Teil 3"
        (!expected.isEmpty && expected == document.document && document.document != t.provided.transmission.document),
      .fact "Formblatt nennt das für diese einzelne Angabe maßgebliche gesonderte Dokument" indicated [termSource]]
  | .separatePartThree, .disputed => .fact "Dokument der gesonderten Angaben ist streitig" .disputed [termSource]
  | .separatePartThree, _ => .fact "Zuordnung des gesonderten Dokuments mit dieser einzelnen Angabe" .unknown [termSource]

def PriorTerm.scope (t : PriorTerm) (f : Negotiation) : Guard :=
  let src := termSource
  .all [f.scope src, t.negotiation.scope f, .check "Konkrete vorvertragliche Angabe ist bezeichnet" !t.id.isEmpty,
    t.occurrence.scope f, t.provided.packet.offer.scope f.offer,
    f.offer.classGuard (fun kind => kind.annex == some t.provided.packet.annex) src
      "Die einzeln geprüfte Pflichtangabe gehört zum richtigen Anhang nach Art. 242 § 1 EGBGB",
    .fact "Einzelangabe ist tatsächlich im bezeichneten Dokument als Information nach § 482 Abs. 1 enthalten"
      t.isThisSpecificPrecontractualTerm [src],
    match t.transmission with
    | some document =>
      let order := match t.location with
        | .standardForm => t.provided.orderAtSharedStamp
        | .separatePartThree => t.provided.separateDetailsOrderAtSharedStamp
      .all [t.documentScope document, document.scope f src, document.textForm,
        RelativeOrder.strictlyBefore document.available.atTime t.occurrence.occurred.atTime order src
          "Die konkrete einzelne Angabe war vor der Verbrauchererklärung verfügbar"]
    | none => .fact "Tatsächlich bereitgestelltes Dokument mit dieser einzelnen Angabe" .unknown [src]]

inductive ChangeMechanism where
  | agreed (expressAgreement : Evidence)
  | unilateral (cause : Occurrence) (causedByForceMajeure : Evidence) (modificationAdaptsToItsEffects : Evidence)
  | unknown | disputed
  deriving Repr

structure Amendment where
  negotiation : NegotiationRef
  priorDocument : String
  term : String
  amendmentId : String
  contractDocument : Document
  mechanism : ChangeMechanism
  notifiedChange : Transmission
  transmissionExplainsThisAmendment : Evidence := .unknown
  noticeOrderAtSharedStamp : RelativeOrder := .unknown
  forceMajeureOrderAtSharedStamp : RelativeOrder := .unknown
  includedInThisContractDocument : Evidence := .unknown
  flaggedAsDepartureFromPriorInformation : Evidence := .unknown
  deriving Repr

def Amendment.identity (a : Amendment) (f : Negotiation) (t : PriorTerm) (src : String) : Guard := .all [
  a.negotiation.scope f, a.contractDocument.identity f src,
  .check "Änderung ist wirksamkeitsbezogen genau dieser Information und diesem Vertragsdokument zugeordnet"
    (t.transmission.any (·.document == a.priorDocument) && a.term == t.id && !a.amendmentId.isEmpty &&
      a.contractDocument.kind == .contract)]

def Amendment.mechanismGuard (a : Amendment) (f : Negotiation) (t : PriorTerm) (c : Conclusion) : Guard :=
  match a.mechanism with
  | .agreed e => .fact "Beide Parteien haben dieser konkreten Abweichung ausdrücklich zugestimmt" e [termSource]
  | .unilateral cause force adapts => .all [
    cause.observed f.offer.asOf "Veränderte Umstände infolge höherer Gewalt" [forceMajeureSource],
    (match t.transmission with
    | some original => .check "Veränderte Umstände liegen nach Überlassung dieser einzelnen Angabe und spätestens bei Vertragsschluss"
        (original.available.atTime < cause.atTime && cause.atTime ≤ c.occurred.atTime)
    | none => .fact "Überlassungszeitpunkt gerade dieser Angabe für die Prüfung höherer Gewalt"
        .unknown [forceMajeureSource]),
    RelativeOrder.strictlyBefore cause.atTime a.notifiedChange.available.atTime a.forceMajeureOrderAtSharedStamp forceMajeureSource
      "Die durch höhere Gewalt veränderten Umstände sind vor der konkreten Änderungsmitteilung eingetreten",
    .fact "Veränderte Umstände wurden tatsächlich durch höhere Gewalt verursacht" force [forceMajeureSource],
    .fact "Konkrete Änderung dient gerade der Anpassung an die Folgen dieser höheren Gewalt" adapts [forceMajeureSource]]
  | .unknown => .fact "Ob eine einvernehmliche Änderung oder ein gesetzlich zulässiger einseitiger Anlass vorliegt" .unknown [termSource]
  | .disputed => .fact "Wirksame Übereinkunft oder rechtlicher Anlass der Änderung ist streitig" .disputed [termSource]

def Amendment.noticeGuard (a : Amendment) (f : Negotiation) (c : Conclusion) : Guard :=
  let src := notificationSource
  if a.notifiedChange.negotiation != NegotiationRef.from f then
    .fact "Mitteilung über die Änderung für genau diesen Vertragsbezug ist ungeklärt" .unknown [src]
  else
    .all [a.notifiedChange.scope f src, a.notifiedChange.textForm,
      RelativeOrder.strictlyBefore a.notifiedChange.available.atTime c.occurred.atTime a.noticeOrderAtSharedStamp src
        "Mitteilung dieser Änderung war vor dem Abschluss des konkreten Vertrags verfügbar",
      .fact "Mitteilung bezieht sich vollständig auf genau diese Änderung" a.transmissionExplainsThisAmendment [src]]

def Amendment.contractRecord (a : Amendment) : Guard := .all [
  .fact "Genau diese Änderung wurde in ihre bezeichneten Vertragsdokumente aufgenommen"
    a.includedInThisContractDocument [amendmentSource],
  .fact "Vertragsdokumente weisen ausdrücklich auf die Abweichung von der vorvertraglichen Information hin"
    a.flaggedAsDepartureFromPriorInformation [amendmentSource]]

def Amendment.materialCompliance (a : Amendment) (f : Negotiation) (t : PriorTerm) (c : Conclusion) : Guard :=
  .all [a.mechanismGuard f t c, a.noticeGuard f c, a.contractRecord]

def unilateralAmendmentBasisRule (f : Negotiation) (c : Conclusion) (t : PriorTerm) (a : Amendment) : Branch String :=
  let src := forceMajeureSource
  branch "unilateral-amendment-only-to-adapt-to-force-majeure" src (f.subject ++ ", " ++ t.id)
    "Die konkrete einseitige Änderung dient der Anpassung an nachgewiesene, durch höhere Gewalt verursachte Veränderungen. Zusätzlich gelten die Mitteilungs- und Dokumentanforderungen."
    (.all [t.scope f, c.scope f, a.identity f t src,
      (match a.mechanism with | .unilateral .. => a.mechanismGuard f t c | .agreed _ => .bottom | _ => a.mechanismGuard f t c)])

def amendmentNoticeRule (f : Negotiation) (c : Conclusion) (t : PriorTerm) (a : Amendment) : Branch String :=
  let src := notificationSource
  branch "concrete-amendment-notified-in-text-before-conclusion" src (f.subject ++ ", " ++ t.id)
    "Diese konkrete Änderung wurde dem Verbraucher vor Vertragsschluss in Textform mitgeteilt."
    (.all [t.scope f, c.scope f, a.identity f t src, a.noticeGuard f c]) (some a.notifiedChange.available.atTime)

def effectiveAmendmentRule (f : Negotiation) (c : Conclusion) (t : PriorTerm) (a : Amendment) : Branch String :=
  let src := amendmentSource
  branch "amendment-is-effective-under-the-mandatory-requirements" src (f.subject ++ ", " ++ t.id)
    "Die konkret bezeichnete Abweichung von dieser vorvertraglichen Angabe ist nach den geprüften Voraussetzungen wirksam."
    (.all [t.scope f, c.scope f, a.identity f t src, a.materialCompliance f t c]) (some c.occurred.atTime)

inductive AmendmentHistory where
  | none (completeReview : Evidence)
  | assessed (candidate : Amendment) (allOtherDeparturesRuledOut : Evidence)
  | unknown | disputed
  deriving Repr

def AmendmentHistory.noEffectiveChange (h : AmendmentHistory) (f : Negotiation) (t : PriorTerm) (c : Conclusion) : Guard :=
  let src := termSource
  match h with
  | .none e => .fact "Vollständige Prüfung belegt, dass für diese Angabe keine Abweichung vereinbart oder vorgenommen wurde"
      (if e == .no then .unknown else e) [src]
  | .assessed a e =>
    if (a.identity f t src).established then
      .all [.fact "Weitere mögliche Änderungen für genau diese Angabe sind geprüft und ausgeschlossen" e [src],
        .deny (a.materialCompliance f t c)]
    else .fact "Wirksame Abweichung für diese Angabe bleibt mangels zugeordneten Änderungsbelegs offen" .unknown [src]
  | .unknown => .fact "Ob eine wirksame Änderung genau dieser vorvertraglichen Angabe besteht" .unknown [src]
  | .disputed => .fact "Wirksamkeit einer konkreten Abweichung von dieser Angabe ist streitig" .disputed [src]

def priorTermIncorporatedRule (f : Negotiation) (c : Conclusion) (t : PriorTerm) (h : AmendmentHistory) : Branch String :=
  branch "identified-prior-information-becomes-contractual-term" termSource (f.subject ++ ", " ++ t.id)
    "Die bezeichnete vorvertragliche Angabe wird bei Abschluss Bestandteil des Vertrags."
    (.all [t.scope f, c.scope f, h.noEffectiveChange f t c]) (some c.occurred.atTime)

structure PartyEntry where
  actor : String
  nameActuallyStated : Evidence := .unknown
  serviceableAddressActuallyStated : Evidence := .unknown
  deriving Repr

structure ExpressionEntry where
  declaration : String
  issuer : String
  dateActuallyStated : Evidence := .unknown
  placeActuallyStated : Evidence := .unknown
  deriving Repr

structure ContractContents where
  document : Document
  priorInformation : AnnexPacket
  includesAllPrecontractualInformation : Evidence := .unknown
  partyEntries : List PartyEntry
  declarations : List ExpressionEntry
  declarationsFullyIdentified : Evidence := .unknown
  deriving Repr

def ContractContents.identity (p : ContractContents) (f : Negotiation) (src : String) : Guard := .all [
  p.document.identity f src, .check "Geprüft wird das Vertragsdokument selbst" (p.document.kind == .contract)]

inductive ContractContent where
  | priorInformation | partyIdentities | declarationCoordinates
  deriving Repr

def ContractContent.source : ContractContent → String
  | .priorInformation => informationContentSource | .partyIdentities => partyContentSource
  | .declarationCoordinates => expressionContentSource

def ContractContent.key : ContractContent → String
  | .priorInformation => "includes-prior-information" | .partyIdentities => "includes-the-parties-identities"
  | .declarationCoordinates => "includes-dates-and-places-of-declarations"

def ContractContent.description : ContractContent → String
  | .priorInformation => "die zugeordneten vollständigen vorvertraglichen Informationen"
  | .partyIdentities => "Namen und ladungsfähige Anschriften beider Parteien"
  | .declarationCoordinates => "Datum und Ort der Abgabe sämtlicher enthaltener Vertragserklärungen"

def ContractContents.evidenceFor (p : ContractContents) (f : Negotiation) (k : ContractContent) : Guard :=
  let src := k.source
  let parties := [f.parties.customer, f.parties.business]
  match k with
  | .priorInformation => .all [
    p.priorInformation.offer.scope f.offer,
    .check "Zugrunde liegendes Formblatt mit dem ursprünglichen Informationssatz ist konkret bezeichnet"
      !p.priorInformation.document.isEmpty,
    f.offer.classGuard (fun kind => kind.annex == some p.priorInformation.annex) src
      "Formblatt gehört zu der in § 482 Abs. 1 bezeichneten Vertragsart",
    .fact "Das konkrete Vertragsdokument enthält auch sämtliche nach § 482 Abs. 1 relevanten Angaben"
      p.includesAllPrecontractualInformation [src]]
  | .partyIdentities =>
    .all (parties.map fun name =>
      match p.partyEntries.filter (·.actor == name) with
      | [a] => .all [.fact s!"Der Name von {name} ist im Vertragsdokument angegeben" a.nameActuallyStated [src],
        .fact s!"Die ladungsfähige Anschrift von {name} ist im Vertragsdokument angegeben"
          a.serviceableAddressActuallyStated [src]]
      | [] => .fact s!"Angaben für {name} sind ungeklärt" .unknown [src]
      | _ => .fact s!"Mehrere Einträge zu {name} bedürfen der Klärung" .disputed [src])
  | .declarationCoordinates =>
    .all [.fact "Sämtliche im Vertrag enthaltenen Erklärungen sind identifiziert"
      (if p.declarationsFullyIdentified == .no then .unknown else p.declarationsFullyIdentified) [src],
      (if p.declarationsFullyIdentified == .yes then
        .check "Die vollständige Auflistung enthält die Erklärungen beider Parteien mit jeweils eindeutiger Zuordnung"
          (parties.all (fun name => p.declarations.any (·.issuer == name)) &&
            (p.declarations.map (·.declaration)).eraseDups.length == p.declarations.length &&
            p.declarations.all (fun e => !e.declaration.isEmpty))
        else .top),
      .all (p.declarations.map fun e => .all [
        .fact s!"Datum der Abgabe ({e.declaration}) ist im Vertragsdokument angegeben" e.dateActuallyStated [src],
        .fact s!"Ort der Abgabe ({e.declaration}) ist im Vertragsdokument angegeben" e.placeActuallyStated [src]])]

def contractualContentsDutyRule (f : Negotiation) : Branch String :=
  branch "contract-documents-require-all-listed-items" detailsSource f.subject
    "Die gesetzlich bezeichneten vorvertraglichen Informationen, Angaben zu beiden Parteien und Abgabedaten gehören in die Vertragsdokumente."
    (f.scope detailsSource)

def contractualContentRule (f : Negotiation) (p : ContractContents) (k : ContractContent) : Branch String :=
  branch k.key k.source (f.subject ++ ", " ++ p.document.id)
    s!"Die Vertragsdokumente enthalten {k.description}."
    (.all [f.scope k.source, p.identity f k.source, p.evidenceFor f k])

def allContractualContentsRule (f : Negotiation) (p : ContractContents) : Branch String :=
  branch "all-listed-items-are-in-the-contract-documents" detailsSource (f.subject ++ ", " ++ p.document.id)
    "Sämtliche drei gesetzlich bezeichneten Pflichtinhalte sind in den Vertragsdokumenten enthalten."
    (.all [f.scope detailsSource, p.identity f detailsSource,
      .all ([.priorInformation, .partyIdentities, .declarationCoordinates].map (p.evidenceFor f))])

inductive ContractCopyKind where
  | original | copy | anotherDocument | unknown | disputed
  deriving Repr

structure ContractCopy where
  contract : Document
  transmission : Transmission
  copyKind : ContractCopyKind
  actuallyThisContractVersion : Evidence := .unknown
  deriving Repr

def ContractCopy.scope (p : ContractCopy) (f : Negotiation) : Guard :=
  let src := documentSource
  .all [p.contract.identity f src, p.transmission.scope f src,
    .check "Zu prüfender Gegenstand ist der Vertrag" (p.contract.kind == .contract),
    .fact "Konkrete Überlassung betrifft die Urkunde oder Abschrift genau dieses abgeschlossenen Vertrags"
      p.actuallyThisContractVersion [src],
    .fact "Dokument ist die Vertragsurkunde oder eine Abschrift davon"
      (match p.copyKind with | .original | .copy => .yes | .anotherDocument => .no | .unknown => .unknown | .disputed => .disputed) [src]]

def contractCopyDutyRule (f : Negotiation) (c : Conclusion) : Branch String :=
  branch "trader-must-give-original-or-copy-of-contract" documentSource f.subject
    "Der Unternehmer muss dem Verbraucher die Vertragsurkunde oder eine Abschrift dieses Vertrags überlassen."
    (.all [f.scope documentSource, c.scope f])

def contractCopyDeliveredRule (f : Negotiation) (c : Conclusion) (p : ContractCopy) : Branch String :=
  branch "original-or-copy-of-this-contract-delivered" documentSource f.subject
    "Die Vertragsurkunde oder eine Abschrift des konkreten Vertrags wurde dem Verbraucher tatsächlich überlassen."
    (.all [f.scope documentSource, c.scope f, p.scope f,
      .check "Überlassung erfolgt spätestens bei Bewertung und frühestens beim Vertragsabschluss"
        (c.occurred.atTime ≤ p.transmission.available.atTime)]) (some p.transmission.available.atTime)

structure BuildingLocation where
  id : String
  state : StateLanguageRecord
  legallyBuildingCoveredByThisContract : Evidence := .unknown
  locationEstablished : Evidence := .unknown
  deriving Repr

def BuildingLocation.scope (b : BuildingLocation) (src : String) : Guard := .all [
  .check "Wohngebäude und Belegenheitsstaat sind bezeichnet" (!b.id.isEmpty && !b.state.state.isEmpty),
  .fact "Das bezeichnete Gebäude ist Wohngebäude und gehört zum konkreten Nutzungsrecht"
    b.legallyBuildingCoveredByThisContract [src],
  .fact "Wohngebäude liegt nachweislich in genau diesem Staat" b.locationEstablished [src]]

inductive HousingReach where
  | individual (building : BuildingLocation)
  | stock (buildings : List BuildingLocation) (complete : Evidence)
  | unknown | disputed
  deriving Repr

structure HousingTerms where
  negotiation : NegotiationRef
  identifiesTheActualContractedHousing : Evidence := .unknown
  reach : HousingReach
  deriving Repr

def HousingTerms.scope (h : HousingTerms) (f : Negotiation) (src : String) : Guard := .all [
  f.scope src, h.negotiation.scope f,
  f.offer.classGuard (· == .timeshare) src "Diese Vorschrift betrifft den konkret bezeichneten Teilzeit-Wohnrechtevertrag",
  .fact "Geprüfte Wohngebäude oder Wohnbestand sind den konkreten Vertragsrechten rechtlich zugeordnet"
    h.identifiesTheActualContractedHousing [src]]

def HousingReach.multinational (r : HousingReach) : Guard :=
  let src := stockExceptionSource
  match r with
  | .individual _ => .fact "Vertrag bezieht sich auf einen Bestand von Wohngebäuden in verschiedenen Staaten" .no [src]
  | .stock locations complete =>
    let distinctIds := (locations.map (·.id)).eraseDups.length == locations.length
    let confirmed := locations.filter (fun b =>
      (locations.filter (·.id == b.id)).length == 1 && (b.scope src).established)
    let states := (confirmed.map (·.state.state)).eraseDups
    if states.length > 1 then
      .all [.fact "Mindestens zwei bezeichnete Wohngebäude des Bestands liegen in verschiedenen Staaten" .yes [src],
        .all (confirmed.map (·.scope src))]
    else
      .fact "Vertrag bezieht sich auf einen Bestand von Wohngebäuden in verschiedenen Staaten"
        (if complete == .yes && !confirmed.isEmpty && confirmed.length == locations.length then .no
         else if !distinctIds || complete == .disputed || locations.any (fun b => (b.scope src).premises.any (fun p => p.evidence == .disputed))
           then .disputed else .unknown) [src]
  | .unknown => .fact "Einzelnes Wohngebäude oder länderübergreifender Wohnbestand" .unknown [src]
  | .disputed => .fact "Grenzüberschreitende Reichweite des konkreten Wohnbestands ist streitig" .disputed [src]

def HousingReach.singleState (r : HousingReach) : Option StateLanguageRecord :=
  match r with
  | .individual building => if (building.scope locationLanguageSource).established then some building.state else none
  | .stock (b :: bs) .yes =>
    if (b :: bs).all (fun location => location.state.sameFrame b.state &&
        (location.scope locationLanguageSource).established) &&
      ((b :: bs).map (·.id)).eraseDups.length == (b :: bs).length then some b.state else none
  | _ => none

def locationTranslationGate (f : Negotiation) (c : Conclusion) (d : Document) (h : HousingTerms) : Guard :=
  let src := locationLanguageSource
  .all [h.scope f src, c.scope f, d.scope f src, .check "Geprüfte Sprache gehört zum konkreten Vertrag" (d.kind == .contract),
    .deny h.reach.multinational,
    match h.reach.singleState with
    | some state => .all [state.membershipAt c.occurred.atTime true src, state.inventory c.occurred.atTime src,
      .check "Vertragssprache ist keine Amtssprache des nachgewiesenen Belegenheitsstaats"
        (!state.officialLanguages.contains d.inLanguage)]
    | none => .fact "Rechtlich zugeordneter Belegenheitsstaat für die Pflicht zur beglaubigten Übersetzung"
        .unknown [src]]

def locationTranslationDutyRule (f : Negotiation) (c : Conclusion) (d : Document) (h : HousingTerms) :
    Branch String :=
  branch "certified-translation-required-in-a-language-of-the-property-state" locationLanguageSource f.subject
    "Der Unternehmer muss eine beglaubigte Übersetzung des bezeichneten Vertrags in einer Amtssprache des Belegenheitsstaats beifügen."
    (locationTranslationGate f c d h)

def locationTranslationAttachedRule (f : Negotiation) (c : Conclusion) (p : ContractCopy) (h : HousingTerms)
    (translated : CertifiedTranslation) (attachedToDeliveredVersion : Evidence) : Branch String :=
  let src := locationLanguageSource
  branch "certified-local-language-translation-attached-to-this-contract-copy" src f.subject
    "Der konkret überlassenen Urkunde oder Abschrift ist die beglaubigte Übersetzung in einer Amtssprache des Belegenheitsstaates beigefügt."
    (.all [locationTranslationGate f c p.contract h, (contractCopyDeliveredRule f c p).guard,
      translated.identity f p.contract, translated.delivery f src,
      .check "Geprüfte Übersetzung ist bei der Überlassung dieser Urkunde oder Abschrift verfügbar"
        (translated.providedAt.atTime == p.transmission.available.atTime),
      .fact "Zugeordnete Übersetzung ist gerade der überlassenen Fassung des Vertrags beigefügt" attachedToDeliveredVersion [src],
      match h.reach.singleState with
      | some state => .check "Diese Übersetzung ist in einer Amtssprache des Belegenheitsstaates"
          (state.officialLanguages.contains translated.language)
      | none => .fact "Amtssprache des konkreten Belegenheitsstaates" .unknown [src]])
    (some translated.providedAt.atTime)

def multinationalStockExceptionRule (f : Negotiation) (h : HousingTerms) : Branch String :=
  branch "location-translation-not-required-for-multinational-housing-stock" stockExceptionSource f.subject
    "Bei diesem Teilzeit-Wohnrechtevertrag entfällt die Pflicht zur Beifügung einer beglaubigten Übersetzung nach § 484 Abs. 3 Satz 2, weil der Vertragsbestand Wohngebäude in verschiedenen Staaten umfasst."
    (.all [h.scope f stockExceptionSource, h.reach.multinational])

private def offer : MarketOffer := ⟨"Geschäft Z", "Übernachtungsrecht A", "Veranstalter V", .timeshare,
  40, .yes, .yes, .yes, none⟩
private def negotiation : Negotiation := ⟨offer, ⟨offer.id, "Verbraucherin N", offer.supplier, 25,
  .yes, .unknown, .given .yes, .given .yes, .yes⟩, .yes⟩
private def ref := NegotiationRef.from negotiation
private def concluded : Conclusion := ⟨ref, ⟨"Abschluss durch wirksame Annahmeerklärung", 25, .yes⟩, .yes⟩

private def germany : StateLanguageRecord := ⟨"DE", .eu, ["de"], 25, .yes⟩
private def france : StateLanguageRecord := ⟨"FR", .eu, ["fr"], 25, .yes⟩
private def belgium : StateLanguageRecord := ⟨"BE", .eu, ["fr", "nl", "de"], 25, .yes⟩
private def italy : StateLanguageRecord := ⟨"IT", .eu, ["it"], 25, .yes⟩
private def norway : StateLanguageRecord := ⟨"NO", .eeaOnly, ["no"], 25, .yes⟩

private def byResidence : LanguageBasis := ⟨ref, 25, .yes, germany, .yes, .residence .yes, none, .unknown⟩
private def frenchResidence := { byResidence with residence := france }
private def belgianChoice := { byResidence with
  residence := belgium
  chosenLanguage := some "nl"
  choiceLegallyMadeByConsumer := .yes }
private def chosenNationality := { belgianChoice with route := .electedNationality italy .yes .yes }
private def deed : Document := ⟨ref, "Vertragsurkunde D", .contract, "de", .yes, .yes⟩
private def frenchDeed := { deed with inLanguage := "fr" }
private def ordinaryLanguage : NotarialLanguage := ⟨.outside .yes, deed, .unknown, .unknown, .unknown⟩
private def translated : CertifiedTranslation :=
  ⟨ref, deed.id, "Beglaubigte Übersetzung D-FR", "fr", ⟨"Übersetzung an Verbraucher ausgehändigt", 25, .yes⟩,
    .yes, .yes, .yes⟩
private def germanNotary : NotarialLanguage := ⟨.germanNotary "Notar N" .yes, deed, .yes, .yes, .provided translated⟩

private def paperSignature : Form.DeclarationFacts := { actualDocument := .yes, handwrittenNameSignature := .yes }
private def qesSignature : Form.DeclarationFacts := { actualElectronicDocument := .yes, addedName := .yes, ownQualifiedSignature := .yes }
private def paperForm : ContractForm := ⟨deed, .ordinaryWriting .yes,
  { declarations := .bilateral paperSignature paperSignature, samePaperDocument := .yes }, .yes⟩
private def qesForm : ContractForm := { paperForm with facts := {
  declarations := .bilateral qesSignature qesSignature, equalElectronicDocuments := .yes,
  electronicReplacementExcluded := .no, jointNotarialRecording := .no, recordedOffer := .no,
  recordedAcceptance := .no, judicialSettlement := .no } }
private def requiresBeurkundung := { qesForm with required := .stricter .notarial .yes }
private def documentedBeurkundung := { requiresBeurkundung with facts := { qesForm.facts with jointNotarialRecording := .yes } }

private def textEvidence : Form.DeclarationFacts := {
  readable := .yes, declarantNamed := .yes, declarationOnMedium := .yes, personallyAddressed := .yes,
  sufficientlyAccessibleRetention := .yes, unchangedReproduction := .yes
}
private def send (id : String) (time : Tick) : Transmission :=
  ⟨ref, id, offer.supplier, negotiation.parties.customer, ⟨id ++ " dem Verbraucher verfügbar", time, .yes⟩,
    .yes, .yes, textEvidence⟩
private def consumerAct : ConsumerDeclaration := ⟨ref, ⟨"Abgabe der Verbrauchererklärung", 20, .yes⟩, .yes⟩
private def paperInformation : PriorInformation :=
  ⟨send "Vorvertragliches Formblatt I" 10,
    ⟨HolidayConsumerInformation.OfferRef.from offer, .timeshareI, "Vorvertragliches Formblatt I", .yes, .yes, .inForm .yes⟩,
    none, .yes, .yes, .unknown, .unknown⟩
private def guaranteedTimes : PriorTerm := ⟨ref, "Nutzungszeitraum R", consumerAct, paperInformation, .yes, .standardForm⟩
private def termWithoutOtherInformation : PriorTerm := { guaranteedTimes with
  provided := { paperInformation with
    packet := { paperInformation.packet with details := .otherwiseProvided "Fehlender zusätzlicher Teil 3" .no .yes } } }
private def termFromPartThree : PriorTerm := { guaranteedTimes with
  location := .separatePartThree
  provided := { paperInformation with
    packet := { paperInformation.packet with details := .otherwiseProvided "Gesonderte Angaben aus Teil 3" .yes .yes }
    separatelyTransmittedDetails := some (send "Gesonderte Angaben aus Teil 3" 15) } }
private def agreedAmendment : Amendment := {
  negotiation := ref, priorDocument := paperInformation.transmission.document, term := guaranteedTimes.id, amendmentId := "Änderung A",
  contractDocument := deed, mechanism := .agreed .yes, notifiedChange := send "Mitteilung hinsichtlich Änderung A" 22,
  transmissionExplainsThisAmendment := .yes, includedInThisContractDocument := .yes, flaggedAsDepartureFromPriorInformation := .yes
}
private def unilateral := { agreedAmendment with mechanism := .unilateral ⟨"Umstände nach höherer Gewalt verändert", 18, .yes⟩ .yes .yes }
private def lateChange := { agreedAmendment with notifiedChange := send "Mitteilung nach Vertragsabschluss" 26 }
private def undisclosed := { agreedAmendment with flaggedAsDepartureFromPriorInformation := .no }
private def missingCopyInfo : ContractContents := {
  document := deed, priorInformation := paperInformation.packet,
  includesAllPrecontractualInformation := .no,
  partyEntries := [⟨negotiation.parties.customer, .yes, .yes⟩, ⟨offer.supplier, .yes, .yes⟩],
  declarations := [⟨"Verbraucherangebot", negotiation.parties.customer, .yes, .yes⟩,
    ⟨"Unternehmerannahme", offer.supplier, .yes, .yes⟩], declarationsFullyIdentified := .yes
}
private def contents := { missingCopyInfo with includesAllPrecontractualInformation := .yes }
private def deliveredCopy : ContractCopy := ⟨deed, send "Abschrift von D" 25, .copy, .yes⟩
private def frenchHousing : BuildingLocation := ⟨"Wohngebäude F", france, .yes, .yes⟩
private def germanHousing : BuildingLocation := ⟨"Wohngebäude G", germany, .yes, .yes⟩
private def abroad : HousingTerms := ⟨ref, .yes, .individual frenchHousing⟩
private def stock := { abroad with reach := .stock [frenchHousing, germanHousing] .yes }

private def isOpen (b : Branch String) : Bool := !b.supported && !(b.guard.established false)

set_option maxHeartbeats 4200000 in
set_option maxRecDepth 8192 in
theorem consumerLanguageDependsOnResidenceOrProvedMemberStateElection :
    (documentLanguageRule negotiation byResidence deed).supported = true ∧
    (documentLanguageRule negotiation { byResidence with residence := norway } { deed with inLanguage := "no" }).supported = true ∧
    (documentLanguageRule negotiation belgianChoice { deed with inLanguage := "nl" }).supported = true ∧
    (documentLanguageRule negotiation belgianChoice frenchDeed).guard.established false = true ∧
    isOpen (documentLanguageRule negotiation { belgianChoice with chosenLanguage := none } frenchDeed) = true ∧
    (documentLanguageRule negotiation chosenNationality { deed with inLanguage := "it" }).supported = true ∧
    (documentLanguageRule negotiation chosenNationality frenchDeed).guard.established false = true ∧
    (documentLanguageRule negotiation byResidence { deed with kind := .information }).supported = true ∧
    (documentLanguageRule negotiation byResidence { frenchDeed with kind := .withdrawalNotice }).guard.established false = true := by decide

set_option maxHeartbeats 4600000 in
set_option maxRecDepth 8192 in
theorem contractLanguageNullityUsesTheApplicableNotarialOrOrdinaryBranch :
    (notarialLanguageDutyRule negotiation frenchResidence germanNotary).supported = true ∧
    (notarialLanguageComplianceRule negotiation frenchResidence germanNotary).supported = true ∧
    (languageNullityRule negotiation concluded frenchResidence germanNotary).guard.established false = true ∧
    isOpen (languageNullityRule negotiation concluded frenchResidence { germanNotary with
      section16AssistanceLegallyFulfilled := .no }) = true ∧
    (languageNullityRule negotiation concluded frenchResidence { germanNotary with translation := .absent .yes }).supported = true ∧
    isOpen (languageNullityRule negotiation concluded frenchResidence { germanNotary with
      translation := .provided { translated with originalDocument := "Anderer Vertrag" } }) = true ∧
    (languageNullityRule negotiation concluded byResidence { ordinaryLanguage with deed := frenchDeed }).supported = true ∧
    isOpen (languageNullityRule negotiation concluded byResidence { ordinaryLanguage with
      deed := frenchDeed, requirement := .unknown }) = true ∧
    (languageNullityRule negotiation concluded byResidence { ordinaryLanguage with deed := { frenchDeed with
      kind := .withdrawalNotice } }).guard.established false = true := by decide

set_option maxHeartbeats 3700000 in
theorem stricterFormAndMandatoryContentsAreSeparateFromDocumentLanguage :
    (contractFormDutyRule negotiation paperForm.required).supported = true ∧
    (contractFormDutyRule negotiation requiresBeurkundung.required).supported = true ∧
    (contractFormComplianceRule negotiation paperForm).supported = true ∧
    (contractFormComplianceRule negotiation qesForm).supported = true ∧
    (contractFormComplianceRule negotiation requiresBeurkundung).guard.established false = true ∧
    (contractFormComplianceRule negotiation documentedBeurkundung).supported = true ∧
    (invalidityAfterFormDefectRule negotiation concluded requiresBeurkundung .yes).supported = true ∧
    isOpen (invalidityAfterFormDefectRule negotiation concluded requiresBeurkundung .unknown) = true ∧
    (contractFormComplianceRule negotiation { paperForm with document := { deed with languageEstablished := .unknown } }).supported = true ∧
    (contractualContentsDutyRule negotiation).supported = true ∧
    (allContractualContentsRule negotiation contents).supported = true ∧
    (contractualContentRule negotiation missingCopyInfo .priorInformation).guard.established false = true ∧
    (contractualContentRule negotiation missingCopyInfo .partyIdentities).supported = true ∧
    (contractualContentRule negotiation missingCopyInfo .declarationCoordinates).supported = true := by decide

set_option maxHeartbeats 7100000 in
set_option maxRecDepth 8192 in
theorem priorInformationRemainsUnlessTheExactAmendmentMeetsEveryRelevantRequirement :
    (priorTermIncorporatedRule negotiation concluded guaranteedTimes (.none .yes)).supported = true ∧
    (priorTermIncorporatedRule negotiation concluded termWithoutOtherInformation (.none .yes)).supported = true ∧
    (priorTermIncorporatedRule negotiation concluded termFromPartThree (.none .yes)).supported = true ∧
    (priorTermIncorporatedRule negotiation concluded guaranteedTimes (.assessed agreedAmendment .yes)).guard.established false = true ∧
    (effectiveAmendmentRule negotiation concluded guaranteedTimes agreedAmendment).eventAt = some 25 ∧
    (unilateralAmendmentBasisRule negotiation concluded guaranteedTimes unilateral).supported = true ∧
    (effectiveAmendmentRule negotiation concluded guaranteedTimes unilateral).supported = true ∧
    (unilateralAmendmentBasisRule negotiation concluded guaranteedTimes { unilateral with
      mechanism := .unilateral ⟨"Ursache erst nach der Mitteilung", 23, .yes⟩ .yes .yes }).guard.established false = true ∧
    (amendmentNoticeRule negotiation concluded guaranteedTimes agreedAmendment).eventAt = some 22 ∧
    (amendmentNoticeRule negotiation concluded guaranteedTimes lateChange).guard.established false = true ∧
    (effectiveAmendmentRule negotiation concluded guaranteedTimes undisclosed).guard.established false = true ∧
    (priorTermIncorporatedRule negotiation concluded guaranteedTimes (.assessed undisclosed .yes)).supported = true ∧
    isOpen (priorTermIncorporatedRule negotiation concluded guaranteedTimes (.assessed
      { agreedAmendment with priorDocument := "Fremder Vorgang" } .yes)) = true := by decide

set_option maxHeartbeats 4700000 in
set_option maxRecDepth 8192 in
theorem copyAndCertifiedPropertyStateTranslationAreBoundToThisContract :
    (contractCopyDutyRule negotiation concluded).supported = true ∧
    (contractCopyDeliveredRule negotiation concluded deliveredCopy).eventAt = some 25 ∧
    (contractCopyDeliveredRule negotiation concluded { deliveredCopy with actuallyThisContractVersion := .no }).guard.established false = true ∧
    (locationTranslationDutyRule negotiation concluded deed abroad).supported = true ∧
    (locationTranslationDutyRule negotiation concluded frenchDeed abroad).guard.established false = true ∧
    (locationTranslationAttachedRule negotiation concluded deliveredCopy abroad translated .yes).eventAt = some 25 ∧
    (locationTranslationAttachedRule negotiation concluded deliveredCopy abroad { translated with
      language := "de" } .yes).guard.established false = true ∧
    isOpen (locationTranslationAttachedRule negotiation concluded deliveredCopy abroad translated .unknown) = true ∧
    (multinationalStockExceptionRule negotiation stock).supported = true ∧
    (locationTranslationDutyRule negotiation concluded deed stock).guard.established false = true ∧
    (contractCopyDeliveredRule negotiation concluded deliveredCopy).supported = true := by decide

private def demo (id description : String) (findings : List (Branch String)) (issues : List String := []) : PackageCase :=
  ⟨"UF-" ++ id, description, findings, some offer.asOf, [], issues⟩

private def languageCases : List PackageCase := [
  demo "VERTRAG-WOHNSITZSPRACHE" "Die Verbraucherin wohnt in Deutschland. Der Vertrag ist in seiner rechtlich relevanten Fassung auf Deutsch abgefasst."
    [documentLanguageRule negotiation byResidence deed],
  demo "WOHNSITZ-IM-EWR-STAAT" "Die Verbraucherin wohnt in Norwegen. Die maßgebliche Amtssprache am belegten Wohnsitz ist Norwegisch, ebenso die Vertragssprache."
    [documentLanguageRule negotiation { byResidence with residence := norway } { deed with inLanguage := "no" }],
  demo "MEHRERE-AMTSSPRACHEN-SELBST-GEWAEHLT" "Bei mehreren Amtssprachen des belgischen Wohnsitzstaats hat die Verbraucherin auf die konkret geprüfte Vertragsfassung bezogen Niederländisch wirksam gewählt."
    [documentLanguageRule negotiation belgianChoice { deed with inLanguage := "nl" }],
  demo "MEHRERE-AMTSSPRACHEN-WAHL-OFFEN" "Es sind mehrere Amtssprachen am Wohnsitz nachgewiesen. Die für diese Verbraucherin gewählte Sprache bleibt ausdrücklich ungeklärt."
    [documentLanguageRule negotiation { belgianChoice with chosenLanguage := none } frenchDeed],
  demo "AMTSSPRACHE-ANDERER-MITGLIEDSTAATSANGEHOERIGKEIT" "Die Verbraucherin wohnt in Belgien, ist italienische Staatsangehörige und wählt für diesen Vertrag rechtlich wirksam Italienisch."
    [documentLanguageRule negotiation chosenNationality { deed with inLanguage := "it" }],
  demo "INFORMATION-UND-BELEHRUNGSPRACHE-EIGENSTAENDIG" "Die vorvertraglichen Informationen verwenden die in Deutschland maßgebliche deutsche Sprache. Die gesonderte Widerrufsbelehrung ist auf Französisch."
    [documentLanguageRule negotiation byResidence { deed with id := "Information I", kind := .information },
      documentLanguageRule negotiation byResidence { frenchDeed with id := "Belehrung B", kind := .withdrawalNotice },
      languageNullityRule negotiation concluded byResidence { ordinaryLanguage with deed :=
        { frenchDeed with id := "Belehrung B", kind := .withdrawalNotice } }]
    ["Zeitfolgen der abweichenden Belehrung gehören zum Prüfpfad nach § 356c."],
  demo "DEUTSCHE-BEURKUNDUNG-MIT-GEWAEHLTER-UEBERSETZUNG" "Das Gesetz verlangt Beurkundung durch einen deutschen Notar. Die deutsch errichtete Urkunde wird im selben Verfahren mit der beglaubigten französischen Übersetzung in der belegten Verbrauchersprache ausgehändigt."
    [notarialLanguageDutyRule negotiation frenchResidence germanNotary,
      notarialLanguageComplianceRule negotiation frenchResidence germanNotary,
      languageNullityRule negotiation concluded frenchResidence germanNotary],
  demo "DEUTSCHE-BEURKUNDUNG-OHNE-ERFORDERLICHE-UEBERSETZUNG" "Im konkret beurteilten notariellen Verfahren wurde die erforderliche beglaubigte Übersetzung für den bezeichneten Vertrag ausdrücklich nicht ausgehändigt."
    [notarialLanguageDutyRule negotiation frenchResidence { germanNotary with translation := .absent .yes },
      notarialLanguageComplianceRule negotiation frenchResidence { germanNotary with translation := .absent .yes },
      languageNullityRule negotiation concluded frenchResidence { germanNotary with translation := .absent .yes }],
  demo "UEBERSETZUNG-FUER-FREMDEN-VERTRAG" "Die Akte enthält eine beglaubigte französische Übersetzung einer anderen Vertragsurkunde. Die verlangte Übersetzung für den fraglichen Vertrag bleibt offen."
    [languageNullityRule negotiation concluded frenchResidence { germanNotary with
      translation := .provided { translated with originalDocument := "Anderer Vertrag" } }],
  demo "SONSTIGER-BEURKUNDUNGSBEFUND-OFFEN" "Die erforderliche beglaubigte Übersetzung wurde ausgehändigt. Die Akte meldet einen gesonderten Verfahrensmangel nach § 16 BeurkG. Ob er sich auf die Wirksamkeit auswirkt, bleibt offen."
    [notarialLanguageComplianceRule negotiation frenchResidence { germanNotary with section16AssistanceLegallyFulfilled := .no },
      languageNullityRule negotiation concluded frenchResidence { germanNotary with section16AssistanceLegallyFulfilled := .no }],
  demo "ORDENTLICHER-VERTRAG-FALSCHE-SPRACHE" "Für den am deutschen Wohnsitz sprachlich zugeordneten Vertrag greift keine deutsche notarielle Sonderregel. Der Vertragstext ist auf Französisch."
    [documentLanguageRule negotiation byResidence frenchDeed,
      languageNullityRule negotiation concluded byResidence { ordinaryLanguage with deed := frenchDeed }]]

private def formAndAmendmentCases : List PackageCase := [
  demo "PAPIER-SCHRIFTFORM" "Die gesetzliche Schriftform gilt. Beide Parteien haben die gemeinsame Vertragsurkunde nachweislich eigenhändig unterschrieben."
    [contractFormDutyRule negotiation paperForm.required, contractFormComplianceRule negotiation paperForm],
  demo "QUALIFIZIERTE-SIGNATUREN" "Beide Parteien haben gleichlautende elektronische Dokumente qualifiziert signiert. Die elektronische Ersetzung ist im konkreten Fall rechtlich zugelassen."
    [contractFormDutyRule negotiation qesForm.required, contractFormComplianceRule negotiation qesForm],
  demo "STRENGERE-FORM-VERLANGT-BEURKUNDUNG" "Für dieses konkrete Recht ist notarielle Beurkundung rechtlich vorgeschrieben. Es liegen ausschließlich die qualifizierten elektronischen Signaturen vor. Eine einschlägige Heilung ist ausgeschlossen."
    [contractFormDutyRule negotiation requiresBeurkundung.required, contractFormComplianceRule negotiation requiresBeurkundung,
      invalidityAfterFormDefectRule negotiation concluded requiresBeurkundung .yes],
  demo "STRENGERE-FORM-ERFUELLT" "Die einschlägige notarielle Beurkundung ist für beide Erklärungen tatsächlich nachgewiesen."
    [contractFormComplianceRule negotiation documentedBeurkundung],
  demo "VORINFORMATION-GILT-TROTZ-FEHLENDER-WIEDERGABE" "Die vorvertragliche Angabe wurde nach § 482 qualifiziert übermittelt. Sie fehlt in den Vertragsdokumenten und eine Abweichung ist ausgeschlossen."
    [priorTermIncorporatedRule negotiation concluded guaranteedTimes (.none .yes),
      contractualContentRule negotiation missingCopyInfo .priorInformation],
  demo "EINZELANGABE-GILT-TROTZ-FEHLENDER-WEITERER-DETAILS" "Die Nutzungszeit ist als konkrete Pflichtangabe richtig zugeordnet und rechtzeitig übermittelt worden. Andere Pflichtangaben aus Teil 3 fehlen. Wirksame Änderungen der mitgeteilten Nutzungszeit sind ausgeschlossen."
    [priorTermIncorporatedRule negotiation concluded termWithoutOtherInformation (.none .yes),
      contractualContentRule negotiation missingCopyInfo .priorInformation],
  demo "EINZELANGABE-AUS-ZUGEORDNETEM-TEIL-DREI" "Die konkrete Nutzungszeit steht in den gesonderten Angaben aus Teil 3, die im Formblatt genau bezeichnet und der Verbraucherin rechtzeitig übermittelt worden sind."
    [priorTermIncorporatedRule negotiation concluded termFromPartThree (.none .yes)],
  demo "EINVERNEHMLICHE-WIRKSAME-AENDERUNG" "Die Parteien stimmen der bestimmten Änderung ausdrücklich zu. Mitteilung in Textform und ausdrücklicher Abweichungshinweis im Vertragsdokument sind belegt."
    [amendmentNoticeRule negotiation concluded guaranteedTimes agreedAmendment,
      effectiveAmendmentRule negotiation concluded guaranteedTimes agreedAmendment,
      priorTermIncorporatedRule negotiation concluded guaranteedTimes (.assessed agreedAmendment .yes)],
  demo "EINSEITIGE-ANPASSUNG-NACH-HOEHERER-GEWALT" "Höhere Gewalt verändert die Umstände nach Erteilung der ursprünglichen Informationen. Die klar zugeordnete einseitige Anpassung wird vor Vertragsschluss vollständig mitgeteilt und im Vertrag ausgewiesen."
    [unilateralAmendmentBasisRule negotiation concluded guaranteedTimes unilateral,
      amendmentNoticeRule negotiation concluded guaranteedTimes unilateral,
      effectiveAmendmentRule negotiation concluded guaranteedTimes unilateral],
  demo "HOEHERE-GEWALT-ERST-NACH-BEKANNTGABE" "Die in Textform mitgeteilte Abweichung ging der als höherer Gewalt eingeordneten Veränderung zeitlich voraus."
    [unilateralAmendmentBasisRule negotiation concluded guaranteedTimes { unilateral with
      mechanism := .unilateral ⟨"Veränderte Umstände treten erst später ein", 23, .yes⟩ .yes .yes }],
  demo "AENDERUNGSMITTEILUNG-ERST-NACH-ABSCHLUSS" "Mitteilung in Textform und Abweichungshinweis sind jeweils belegt. Die konkrete Mitteilung war erst nach Vertragsschluss verfügbar."
    [amendmentNoticeRule negotiation concluded guaranteedTimes lateChange,
      effectiveAmendmentRule negotiation concluded guaranteedTimes lateChange],
  demo "ABWEICHUNGSHINWEIS-FEHLT" "Das Vertragsdokument enthält eine Abweichung ohne den erforderlichen ausdrücklichen Hinweis. Eine andere Änderung dieser Angabe ist geprüft und ausgeschlossen."
    [effectiveAmendmentRule negotiation concluded guaranteedTimes undisclosed,
      priorTermIncorporatedRule negotiation concluded guaranteedTimes (.assessed undisclosed .yes)],
  demo "ZUORDNUNG-DER-AENDERUNG-OFFEN" "Die vorgelegte Änderungsakte gehört zu einem anderen Informationsdokument. Die Akte zum vorliegenden Vertrag bestätigt keine wirksame Änderung und schließt sie auch nicht aus."
    [priorTermIncorporatedRule negotiation concluded guaranteedTimes
      (.assessed { agreedAmendment with priorDocument := "Fremder Vorgang" } .yes)],
  demo "DREI-VERTRAGSDOKUMENT-INHALTE" "Die Vertragsunterlagen enthalten die vorvertraglichen Informationen, die Namen und ladungsfähigen Anschriften beider Parteien sowie Daten und Orte der darin enthaltenen Erklärungen."
    [contractualContentsDutyRule negotiation, allContractualContentsRule negotiation contents,
      contractualContentRule negotiation contents .priorInformation, contractualContentRule negotiation contents .partyIdentities,
      contractualContentRule negotiation contents .declarationCoordinates],
  demo "ADRESSE-EINER-PARTEI-FEHLT" "Beide Namen sind angegeben. Die ladungsfähige Anschrift des Unternehmers fehlt ausdrücklich."
    [contractualContentRule negotiation { contents with partyEntries :=
      [⟨negotiation.parties.customer, .yes, .yes⟩, ⟨offer.supplier, .yes, .no⟩] } .partyIdentities]]

private def copyCases : List PackageCase := [
  demo "RICHTIGE-VERTRAGSABSCHRIFT-UEBERLASSEN" "Nachweislich erhält die Verbraucherin die zugeordnete Abschrift des geschlossenen Vertrags."
    [contractCopyDutyRule negotiation concluded, contractCopyDeliveredRule negotiation concluded deliveredCopy],
  demo "FREMDVERSION-UEBERLASSEN" "Die überlassene Abschrift enthält ausdrücklich eine andere Vertragsfassung."
    [contractCopyDeliveredRule negotiation concluded { deliveredCopy with actuallyThisContractVersion := .no }],
  demo "BELEGENHEITSSPRACHE-UEBERSETZUNG-BEIGEFUEGT" "Ein französisches Wohngebäude ist das einzige Wohngebäude des konkret geprüften deutschen Vertrags. Der überlassenen Abschrift ist die zugeordnete beglaubigte französische Übersetzung beigefügt."
    [locationTranslationDutyRule negotiation concluded deed abroad,
      locationTranslationAttachedRule negotiation concluded deliveredCopy abroad translated .yes],
  demo "VERTRAGSSPRACHE-IST-AUCH-AMTSSPRACHE-DES-BELEGENHEITSSTAATES" "Bei Lage des Wohngebäudes in Frankreich lautet der Vertrag auf Französisch."
    [locationTranslationDutyRule negotiation concluded frenchDeed abroad],
  demo "UEBERSETZUNG-IN-FALSCHER-SPRACHE" "Dem deutschen Vertrag über ein französisches Wohngebäude wurde eine Übersetzung beigefügt, die ausdrücklich in keiner maßgeblichen Amtssprache des Belegenheitsstaats abgefasst ist."
    [locationTranslationDutyRule negotiation concluded deed abroad,
      locationTranslationAttachedRule negotiation concluded deliveredCopy abroad { translated with language := "de" } .yes],
  demo "MEHRSTAATLICHER-BESTAND" "Der Vertrag erfasst konkret nachgewiesene Wohngebäude in Frankreich und Deutschland. Die Vertragsabschrift wurde der Verbraucherin überlassen."
    [multinationalStockExceptionRule negotiation stock, locationTranslationDutyRule negotiation concluded deed stock,
      contractCopyDeliveredRule negotiation concluded deliveredCopy]]

def package : Package := {
  id := "holiday-contract-form-and-language"
  title := "Sprache, Form und Inhalt von Urlaubsverträgen (§§ 483–484 BGB)"
  cases := languageCases ++ formAndAmendmentCases ++ copyCases
}

end GermanLegalLean.BGB.HolidayContractFormAndLanguage
