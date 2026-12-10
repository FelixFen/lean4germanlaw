import GermanLegalLean.Statutes.HGB.CommercialRegisterPublication

namespace GermanLegalLean.HGB.CommercialRegisterPrivacy

open BGB.AvoidanceGrounds (Observation)
open CompanyRegister (Assessment)

abbrev accessSource := "hgb.10a.1.1.access-through-register-inspection"
abbrev copySource := "hgb.10a.1.1.copy-through-register-inspection"
abbrev recipientsSource := "hgb.10a.1.2.no-individual-recipient-disclosure"
abbrev correctionSource := "hgb.10a.2.1.rectification-through-register-procedures"
abbrev oppositionSource := "hgb.10a.3.1.no-article-twenty-one-objection"

inductive RecordKind where
  | entry | notice | requiredFiling | other | unresolved
  deriving Repr, DecidableEq

structure RegisterDatum where
  assessment : Assessment
  register : CommercialRegister.Assessment
  recordId : String
  personId : String
  item : String
  kind : RecordKind
  containsPersonalDataOfNaturalPerson : Evidence := .unknown
  belongsToRegister : Evidence := .unknown
  deriving Repr

def RegisterDatum.scope (d : RegisterDatum) (source : String) : Guard := .all [
  d.assessment.scope source,
  .check "Der geprüfte Wortlaut des § 10a gilt seit dem 1. August 2022"
    (CommercialRegisterPublication.dirugStart.noLaterThan d.assessment.asOf),
  d.register.officialElectronicRegister,
  .check "Registergegenstand, Datum und betroffene Person sind genau bezeichnet"
    (!d.recordId.isEmpty && !d.personId.isEmpty && !d.item.isEmpty),
  .fact "Das konkrete Datum betrifft diese natürliche Person" d.containsPersonalDataOfNaturalPerson [source],
  .fact "Die Unterlage oder Eintragung gehört zu diesem Handelsregister" d.belongsToRegister [source],
  match d.kind with
  | .entry | .notice | .requiredFiling => .top
  | .other => .bottom
  | .unresolved => .fact "Zuordnung zu einer Registereintragung, -bekanntmachung oder einzureichenden Unterlage"
      .unknown [source]]

structure Request where
  datum : RegisterDatum
  requester : String
  onBehalfOfPerson : Evidence := .unknown
  deriving Repr

def Request.fromDataSubject (r : Request) (source : String) : Guard := .all [
  r.datum.scope source,
  if r.requester == r.datum.personId then .top else .all [
    .check "Die anfragende Person ist bezeichnet" (!r.requester.isEmpty),
    .fact "Die anfragende Person handelt wirksam für die betroffene Person" r.onBehalfOfPerson [source]]]

structure Inspection where
  request : Request
  material : CommercialRegisterAccess.Material
  inspectionAvailable : Evidence := .unknown
  coversRequestedData : Evidence := .unknown
  deriving Repr

def Inspection.satisfies (i : Inspection) (source : String) : Guard := .all [
  i.request.fromDataSubject source,
  .check "Die Möglichkeit der Einsicht betrifft genau das bezeichnete Register und denselben Gegenstand"
    (i.request.datum.register.collection.id == i.material.register.collection.id &&
      i.request.datum.recordId == i.material.id),
  i.material.belongsToRegister i.request.datum.assessment.asOf source,
  match i.request.datum.kind, i.material.content with
  | .entry, .entry _ | .requiredFiling, .filedDocument .. => .top
  | .unresolved, _ | _, .unresolved => .fact "Der Gegenstand der verfügbaren Registereinsicht ist geklärt"
      .unknown [source]
  | _, _ => .bottom,
  .fact "Die betroffene Person kann die konkrete Eintragung oder eingereichte Unterlage einsehen"
    i.inspectionAvailable [source],
  .fact "Die mögliche Einsicht erfasst die im Antrag bezeichneten personenbezogenen Daten"
    i.coversRequestedData [source]]

def Inspection.accessFulfilled (i : Inspection) : Guard := i.satisfies accessSource

def Inspection.copyFulfilled (i : Inspection) : Guard := i.satisfies copySource

structure Disclosure where
  request : Request
  disclosed : Observation
  plannedDisclosure : Evidence := .no
  originatesFromRegisterRecord : Evidence := .unknown
  specificRecipientRequested : Evidence := .unknown
  deriving Repr

def Disclosure.excludesRecipientNotice (d : Disclosure) : Guard := .all [
  d.request.fromDataSubject recipientsSource,
  .fact "Die Anfrage betrifft konkrete Empfänger der Registerdaten" d.specificRecipientRequested [recipientsSource],
  .any [
    d.disclosed.seen d.request.datum.assessment.asOf "Die erfragte Offenlegung hat stattgefunden" [recipientsSource],
    .fact "Die erfragte Offenlegung ist beabsichtigt" d.plannedDisclosure [recipientsSource]],
  .fact "Die Offenlegung betrifft das personenbezogene Datum aus genau diesem Registergegenstand"
    d.originatesFromRegisterRecord [recipientsSource]]

inductive CourtProcedure where
  | expiredFirm | assetlessEntity | inadmissibleEntry | voidEntity | voidResolution | defectiveCharter
  deriving Repr

def CourtProcedure.citation : CourtProcedure → String
  | .expiredFirm => "§ 393 FamFG"
  | .assetlessEntity => "§ 394 FamFG"
  | .inadmissibleEntry => "§ 395 FamFG"
  | .voidEntity => "§ 397 FamFG"
  | .voidResolution => "§ 398 FamFG"
  | .defectiveCharter => "§ 399 FamFG"

inductive CorrectionRoute where
  | courtProcedure (procedure : CourtProcedure) (statutoryGround : Evidence) (procedureRequirements : Evidence)
  | obviousEntryError (obviousError : Evidence) (orderedByJudge : Evidence) (markedAndNotified : Evidence)
  | mistakenMark (mistaken : Evidence) (removalRecorded : Evidence)
  | updatedDocument (replacementFiled : Observation) (correctionIdentified : Evidence) (exchangeRecorded : Evidence)
  | independentErasure | immediateOverwrite | unresolved
  deriving Repr

structure Rectification where
  request : Request
  concernsCorrectionOfPersonalData : Evidence := .unknown
  targetsSameData : Evidence := .unknown
  route : CorrectionRoute
  deriving Repr

def Rectification.registerRouteAvailable (c : Rectification) : Guard := .all [
  c.request.fromDataSubject correctionSource,
  .fact "Beantragt ist eine Berichtigung im Sinne des Art. 16 DS-GVO" c.concernsCorrectionOfPersonalData
    [correctionSource],
  .fact "Der geltend gemachte Registerweg betrifft genau dieses Datum" c.targetsSameData [correctionSource],
  match c.route with
  | .courtProcedure procedure statutoryGround requirements => .all [
    .fact ("Der konkrete Gegenstand erfüllt den gesetzlichen Grund des Verfahrens nach " ++ procedure.citation)
      statutoryGround [correctionSource],
    .fact "Die registergerichtlichen Zuständigkeits- und Verfahrensvoraussetzungen für die konkrete Berichtigung sind erfüllt"
      requirements [correctionSource]]
  | .obviousEntryError obvious ordered marked => .all [
    .check "Es handelt sich um eine Berichtigung einer Eintragung" (c.request.datum.kind == .entry),
    .fact "Die Eintragung enthält ein Schreibversehen oder eine ähnliche offenbare Unrichtigkeit"
      obvious [correctionSource],
    .fact "Der Richter berichtigt die Eintragung oder ordnet die Berichtigung an" ordered [correctionSource],
    .fact "Die Berichtigung ist eindeutig kenntlich gemacht und wird den Beteiligten bekanntgegeben"
      marked [correctionSource]]
  | .mistakenMark mistaken recorded => .all [
    .check "Die Markierung betrifft eine Eintragung" (c.request.datum.kind == .entry),
    .fact "Eine Rötung oder Kenntlichmachung wurde versehentlich vorgenommen" mistaken [correctionSource],
    .fact "Die Löschung oder sonstige Beseitigung der Markierung wird vermerkt" recorded [correctionSource]]
  | .updatedDocument filed identified recorded => .all [
    .check "Der Austausch betrifft ein einzureichendes Dokument" (c.request.datum.kind == .requiredFiling),
    filed.seen c.request.datum.assessment.asOf "Die aktualisierte Fassung wurde eingereicht" [correctionSource],
    .fact "Die Ersatzfassung berichtigt das konkrete Datum und ist für die Einstellung zulässig"
      identified [correctionSource],
    .fact "Der Austausch und das Datum der Aufnahme des alten Dokuments sind kenntlich gemacht"
      recorded [correctionSource]]
  | .unresolved => .fact "Einschlägiges registerrechtliches Berichtigungs- oder Löschungsverfahren"
      .unknown [correctionSource]
  | .independentErasure | .immediateOverwrite => .bottom]

structure Objection where
  request : Request
  madeUnderArticle21 : Evidence := .unknown
  publicTaskOrLegitimateInterest : Evidence := .unknown
  targetsRegisterProcessing : Evidence := .unknown
  deriving Repr

def Objection.excluded (o : Objection) : Guard := .all [
  o.request.fromDataSubject oppositionSource,
  .fact "Das Begehren wird auf das Widerspruchsrecht nach Art. 21 DS-GVO gestützt"
    o.madeUnderArticle21 [oppositionSource],
  .fact "Der Widerspruch betrifft eine Verarbeitung nach Art. 6 Abs. 1 Buchstabe e oder f DS-GVO"
    o.publicTaskOrLegitimateInterest [oppositionSource],
  .fact "Der Widerspruch betrifft die Verarbeitung dieses personenbezogenen Datums im sachlichen Anwendungsbereich des § 10a Abs. 3"
    o.targetsRegisterProcessing [oppositionSource]]

end GermanLegalLean.HGB.CommercialRegisterPrivacy
