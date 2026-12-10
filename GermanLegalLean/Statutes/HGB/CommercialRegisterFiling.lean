import GermanLegalLean.Statutes.HGB.CommercialRegisterPublication

namespace GermanLegalLean.HGB.CommercialRegisterFiling

open BGB.AvoidanceGrounds (Moment Observation)
open CompanyRegister (Assessment)

abbrev electronicApplicationSource := "hgb.12.1.1.electronic-application"
abbrev publicFormSource := "hgb.12.1.1.public-authentication"
abbrev videoSource := "hgb.12.1.2.video-authentication"
abbrev authorityFormSource := "hgb.12.1.3.same-form-for-power-of-attorney"
abbrev authorityCertificateSource := "hgb.12.1.4.notarial-power-of-attorney-certificate"
abbrev successionSource := "hgb.12.1.5.public-evidence-of-succession"
abbrev electronicDocumentsSource := "hgb.12.2.1.electronic-submission"
abbrev documentFormatSource := "hgb.12.2.1.machine-readable-and-searchable-format"
abbrev electronicRecordSource := "hgb.12.2.2.electronic-record-suffices"
abbrev electronicCertificateSource := "hgb.12.2.2.notarial-document-or-certified-copy"

def onlineExpansion : Moment := ⟨date("2027-01-01"),0⟩

structure Filing where
  assessment : Assessment
  register : CommercialRegister.Assessment
  item : String
  acted : Observation
  sentElectronically : Evidence := .unknown
  deriving Repr

def Filing.scope (f : Filing) (source : String) : Guard := .all [
  f.assessment.scope source,
  f.register.officialElectronicRegister,
  .check "Der konkrete Registervorgang ist bezeichnet" (!f.item.isEmpty),
  f.acted.seen f.assessment.asOf "Die Einreichung ist bis zum Prüfzeitpunkt erfolgt" [source],
  match f.acted.when? with
  | some atTime => .check "Einreichung ab Beginn der geprüften elektronischen Registerregel des DiRUG"
      (CommercialRegisterPublication.dirugStart.noLaterThan atTime)
  | none => .fact "Zeit der Einreichung" .unknown [source]]

def Filing.electronic (f : Filing) (source : String) : Guard := .all [
  f.scope source,
  .fact "Das konkrete Dokument ist dem zuständigen Registergericht elektronisch zugegangen"
    f.sentElectronically [source]]

structure ElectronicCertificate where
  target : String
  signedByNotaryWithQES : Evidence := .unknown
  officialProofOfCapacity : Evidence := .unknown
  validDocumentLink : Evidence := .unknown
  deriving Repr

def ElectronicCertificate.complies (e : ElectronicCertificate) (item source : String) : Guard := .all [
  .check "Das Zeugnis bezeichnet genau das eingereichte elektronische Dokument" (e.target == item && !item.isEmpty),
  .fact "Das notarielle elektronische Zeugnis trägt die qualifizierte elektronische Signatur"
    e.signedByNotaryWithQES [source],
  .fact "Die Bestätigung der Notareigenschaft durch die zuständige Stelle liegt vor"
    e.officialProofOfCapacity [source],
  .fact "Der gesetzlich erforderliche Bezug zwischen Zeugnis und Dokument ist gesichert"
    e.validDocumentLink [source]]

structure VideoAuthentication where
  certificate : ElectronicCertificate
  qualifiedSigner : Evidence := .unknown
  acknowledgedBeforeNotary : Evidence := .unknown
  usesOfficialSystem : Evidence := .unknown
  identityVerified : Evidence := .unknown
  acknowledgementIdentifiesSigner : Evidence := .unknown
  deriving Repr

inductive PublicForm where
  | notarialInstrument (proved : Evidence)
  | publicAuthentication (certificate : ElectronicCertificate) (signatureAttested : Evidence)
  | videoAuthentication (authentication : VideoAuthentication)
  | ordinarySignature | unresolved
  deriving Repr

def VideoAuthentication.valid (v : VideoAuthentication) (f : Filing) (source : String) : Guard := .all [
  v.certificate.complies f.item source,
  .fact "Die anerkannte elektronische Signatur ist qualifiziert" v.qualifiedSigner [source],
  .fact "Die signierende Person hat die Signatur vor dem Notar anerkannt" v.acknowledgedBeforeNotary [source],
  .fact "Für die Beglaubigung wurde das Videokommunikationssystem der Bundesnotarkammer verwendet"
    v.usesOfficialSystem [source],
  .fact "Die notarielle Identitätsfeststellung nach § 40a Abs. 4 und § 16c BeurkG ist belegt"
    v.identityVerified [source],
  .fact "Der Vermerk bezeichnet die Person, die die Signatur anerkannt hat"
    v.acknowledgementIdentifiesSigner [source]]

def PublicForm.meets (form : PublicForm) (f : Filing) (source : String) : Guard :=
  match form with
  | .notarialInstrument proved => .fact "Die Erklärung selbst ist formgerecht notariell beurkundet" proved [source]
  | .publicAuthentication certificate signatureAttested => .all [
    certificate.complies f.item source,
    .fact "Die einschlägige Unterschrift oder Signatur ist öffentlich beglaubigt" signatureAttested [source]]
  | .videoAuthentication evidence => evidence.valid f source
  | .ordinarySignature => .bottom
  | .unresolved => .fact "Formgerechte öffentliche Beglaubigung oder notarielle Beurkundung" .unknown [source]

structure RegisterApplication where
  filing : Filing
  publicForm : PublicForm
  deriving Repr

def RegisterApplication.electronic (a : RegisterApplication) : Guard :=
  a.filing.electronic electronicApplicationSource

def RegisterApplication.authenticated (a : RegisterApplication) : Guard := .all [
  a.filing.scope publicFormSource,
  a.publicForm.meets a.filing publicFormSource]

def RegisterApplication.authenticatedReceiptAt (a : RegisterApplication)
    (assessment : Assessment) (court : String) : Guard :=
  let application := { a with filing := { a.filing with assessment := assessment } }
  .all [
    .check "Der elektronische Eingang ist dem zuständigen Registergericht zugeordnet"
      (!court.isEmpty && application.filing.register.collection.keeper == court),
    application.electronic,
    application.authenticated]

def RegisterApplication.videoAuthenticated (a : RegisterApplication) : Guard := .all [
  a.filing.electronic videoSource,
  match a.publicForm with
  | .videoAuthentication evidence => evidence.valid a.filing videoSource
  | .unresolved => .fact "Einordnung der gewählten Beglaubigung als Videobeglaubigung" .unknown [videoSource]
  | _ => .bottom]

structure NotarialAuthorityEvidence where
  authorityId : String
  notarialEvidence : ElectronicCertificate
  underlyingPublicInstrument : Evidence := .unknown
  notaryPreviouslyInspected : Evidence := .unknown
  specifiesFormAndInspectionDate : Evidence := .unknown
  deriving Repr

structure AuthorityFiling where
  application : RegisterApplication
  attachment : Filing
  authorityId : String
  authorisesThisOperation : Evidence := .unknown
  deriving Repr

def AuthorityFiling.scope (a : AuthorityFiling) (source : String) : Guard := .all [
  a.application.filing.electronic source,
  a.attachment.electronic source,
  .check "Register und Vollmacht sind demselben Anmeldevorgang zugeordnet"
    (a.application.filing.register.collection.id == a.attachment.register.collection.id && !a.authorityId.isEmpty),
  .fact "Die Vollmacht umfasst die konkrete Anmeldung" a.authorisesThisOperation [source]]

def AuthorityFiling.directForm (a : AuthorityFiling) (form : PublicForm) : Guard := .all [
  a.scope authorityFormSource,
  .check "Die eingereichte Urkunde ist die bezeichnete Vollmacht" (a.attachment.item == a.authorityId),
  form.meets a.attachment authorityFormSource]

def AuthorityFiling.byNotarialCertificate (a : AuthorityFiling) (e : NotarialAuthorityEvidence) : Guard := .all [
  a.scope authorityCertificateSource,
  .check "Die notarielle Bescheinigung betrifft genau die bezeichnete Vollmacht" (e.authorityId == a.authorityId),
  e.notarialEvidence.complies a.attachment.item authorityCertificateSource,
  .fact "Die Vollmachtsurkunde ist öffentlich oder öffentlich beglaubigt"
    e.underlyingPublicInstrument [authorityCertificateSource],
  .fact "Der Notar hat sich zuvor durch Einsicht in die Urkunde vergewissert"
    e.notaryPreviouslyInspected [authorityCertificateSource],
  .fact "Die Bescheinigung gibt Form und Tag der Vorlage an"
    e.specifiesFormAndInspectionDate [authorityCertificateSource]]

structure OnlineNotarialAuthority where
  notarised : Observation
  usesOfficialSystem : Evidence := .unknown
  electronicRecordAndSignatures : Evidence := .unknown
  safeguardsApplied : Evidence := .unknown
  deriving Repr

def AuthorityFiling.onlineNotarialInstrument (a : AuthorityFiling) (e : OnlineNotarialAuthority) : Guard := .all [
  a.scope authorityFormSource,
  .check "Die eingereichte elektronische Niederschrift betrifft genau diese Vollmacht"
    (a.attachment.item == a.authorityId),
  match e.notarised.when?, a.attachment.acted.when? with
  | some notarised, some filed => .check "Die Videobeurkundung erfolgt ab Inkrafttreten des Art. 3 GesRegRMG und vor der Einreichung"
      (onlineExpansion.noLaterThan notarised && notarised.noLaterThan filed)
  | _, _ => .fact "Zeitverhältnis zwischen Online-Beurkundung und Einreichung" .unknown [authorityFormSource],
  .fact "Das Urkundsverfahren nutzt das Videokommunikationssystem der Bundesnotarkammer"
    e.usesOfficialSystem [authorityFormSource],
  .fact "Die elektronische Niederschrift und ihre qualifizierten elektronischen Signaturen liegen vor"
    e.electronicRecordAndSignatures [authorityFormSource],
  .fact "Identitätsfeststellung und weitere Anforderungen der §§ 16a bis 16e BeurkG sind erfüllt"
    e.safeguardsApplied [authorityFormSource]]

structure SuccessionEvidence where
  filing : Filing
  establishedSuccession : Evidence := .unknown
  publicInstrumentPracticable : Evidence := .unknown
  publicInstrumentSupplied : Evidence := .unknown
  substituteEvidenceSufficient : Evidence := .unknown
  deriving Repr

def SuccessionEvidence.sufficient (s : SuccessionEvidence) : Guard := .all [
  s.filing.electronic successionSource,
  .fact "Die Nachfolge betrifft genau die Beteiligten der Anmeldung" s.establishedSuccession [successionSource],
  .any [
    .fact "Die Rechtsnachfolge wird durch einschlägige öffentliche Urkunden nachgewiesen"
      s.publicInstrumentSupplied [successionSource],
    .all [
      .deny (.fact "Der Nachweis durch öffentliche Urkunden ist tunlich" s.publicInstrumentPracticable [successionSource]),
      .fact "Das alternative Beweismittel weist die konkrete Rechtsnachfolge ausreichend nach"
        s.substituteEvidenceSufficient [successionSource]]]]

inductive DocumentRequirement where
  | original | simpleCopy | writtenForm | notarised | publiclyCertifiedCopy | unresolved
  deriving Repr

structure DocumentFiling where
  filing : Filing
  requirement : DocumentRequirement
  machineReadable : Evidence := .unknown
  searchable : Evidence := .unknown
  electronicRecordOfDocument : Evidence := .unknown
  electronicCertificate : Option ElectronicCertificate := none
  certificateRecordComplete : Evidence := .unknown
  deriving Repr

def DocumentFiling.electronic (d : DocumentFiling) : Guard := d.filing.electronic electronicDocumentsSource

def DocumentFiling.formatComplies (d : DocumentFiling) : Guard := .all [
  d.filing.electronic documentFormatSource,
  .fact "Das Datenformat erlaubt die maschinelle Verarbeitung der dafür geeigneten Inhalte" d.machineReadable [documentFormatSource],
  .fact "Das Dokument lässt sich elektronisch durchsuchen" d.searchable [documentFormatSource]]

def DocumentFiling.electronicRecordSuffices (d : DocumentFiling) : Guard := .all [
  d.formatComplies,
  match d.requirement with
  | .original | .simpleCopy | .writtenForm => .fact "Die elektronische Aufzeichnung gibt das einzureichende Dokument wieder"
      d.electronicRecordOfDocument [electronicRecordSource]
  | .unresolved => .fact "Formanforderung an das einzureichende Dokument" .unknown [electronicRecordSource]
  | _ => .bottom]

def DocumentFiling.simpleElectronicCertificateSuffices (d : DocumentFiling) : Guard := .all [
  d.formatComplies,
  match d.requirement with
  | .notarised | .publiclyCertifiedCopy => .all [
    .fact "Die elektronische Aufzeichnung gibt die geforderte notarielle Urkunde oder beglaubigte Abschrift wieder"
      d.electronicRecordOfDocument [electronicCertificateSource],
    match d.electronicCertificate with
    | some e => e.complies d.filing.item electronicCertificateSource
    | none => .all [
      .deny (.fact "Vollständig geprüfter Vorgang enthält kein einfaches elektronisches Zeugnis nach § 39a BeurkG"
        d.certificateRecordComplete [electronicCertificateSource]),
      .fact "Einfaches elektronisches Zeugnis nach § 39a BeurkG ist vorgelegt" .unknown [electronicCertificateSource]]]
  | .unresolved => .fact "Erfordernis einer notariellen Urkunde oder öffentlich beglaubigten Abschrift"
      .unknown [electronicCertificateSource]
  | _ => .bottom]

end GermanLegalLean.HGB.CommercialRegisterFiling
