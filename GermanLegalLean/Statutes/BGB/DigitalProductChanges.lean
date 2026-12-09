import GermanLegalLean.Statutes.BGB.DigitalProductSettlement
import GermanLegalLean.Statutes.BGB.Form

namespace GermanLegalLean.BGB.DigitalProductChanges

open DigitalProductScope (UnitRef ConsumerNotice)
open DigitalProductConformity (Interval)
open DigitalProductSettlement (DeclarationParties)
open PerformanceBreach (Occurrence Record)

abbrev Quality := DigitalProductConformity.Facts
abbrev SupplyContext := DigitalProductScope.Context

abbrev privacyValidityId := "bgb.327q.1.1.privacy-action-preserves-validity"
abbrev privacyExitConsentId := "bgb.327q.2.1.consent-withdrawal"
abbrev privacyExitObjectionId := "bgb.327q.2.1.objection-to-continuing-processing"
abbrev privacyExitTermId := "bgb.327q.2.1.series-or-continuous-supply"
abbrev privacyExitBalanceId := "bgb.327q.2.1.unreasonable-continuation-after-balancing"
abbrev privacyNoCompensationId := "bgb.327q.3.1.no-claims-caused-by-privacy-restriction"
abbrev extraChangeId := "bgb.327r.1.1.continuous-beyond-conformity"
abbrev contractAuthorityId := "bgb.327r.1.1.1.contractual-authority-and-good-reason"
abbrev changeCostId := "bgb.327r.1.1.2.no-additional-cost"
abbrev plainNoticeId := "bgb.327r.1.1.3.clear-and-understandable-notice"
abbrev advanceNoticeId := "bgb.327r.2.1.prior-reasonable-durable-notice"
abbrev featuresAndTimeId := "bgb.327r.2.2.1.features-and-time"
abbrev statutoryRightsId := "bgb.327r.2.2.2.information-on-consumer-rights"
abbrev noAdvanceMinorId := "bgb.327r.2.3.minor-impact-exception"
abbrev changeExitId := "bgb.327r.3.1.free-termination-within-thirty-days"
abbrev accessAnchorId := "bgb.327r.3.2.period-starts-at-information"
abbrev laterChangeAnchorId := "bgb.327r.3.3.later-change-replaces-information-anchor"
abbrev changeExitMinorId := "bgb.327r.4.1.1.minor-impact-bars-termination"
abbrev retainedVersionId := "bgb.327r.4.1.2.unchanged-version-remains-usable-free"
abbrev changeSettlementId := "bgb.327r.5.1.termination-and-settlement-analogy"
abbrev telecomExceptionId := "bgb.327r.6.1.telecommunications-exception"
abbrev deviationId := "bgb.327s.1.1.detrimental-deviation"
abbrev afterComplaintId := "bgb.327s.1.1.agreement-after-complaint"
abbrev changeDeviationId := "bgb.327s.2.1.detrimental-change-agreement"
abbrev afterInformationId := "bgb.327s.2.1.agreement-after-change-information"
abbrev antiAvoidanceId := "bgb.327s.3.1.circumvention-preserves-application"
abbrev compensationExceptionId := "bgb.327s.4.1.damages-exception-for-1-and-2"
abbrev specialConformityDeviationId := "bgb.327s.5.1.section-327h-unaffected"

private def premise (source label : String) (value : Evidence) : Guard := .fact label value [source]
private def unresolved (source label : String) : Guard := premise source label .unknown
private def branch (id subject outcome : String) (sources : List String) (guard : Guard) (t : Option Tick := none) : Branch String :=
  ⟨id, sources, subject, outcome, guard, if guard.established then t else none⟩

private def before (earlier later : Tick) (coincidingOrder : Evidence) (source label : String) : Guard :=
  if earlier == later then premise source (label ++ " trotz gleicher Zeitmarke") coincidingOrder
  else .check label (earlier < later)

private def dueAssessment (q : Quality) (t : Tick) (source : String) : Guard :=
  .all [q.scope, .check s!"Bezugspunkt t={t} liegt beim oder nach dem Vertragsschluss und spätestens bei der Bewertung"
    (q.context.contract.atTime ≤ t && t ≤ q.context.asOf),
    premise source "Fallakte bezeichnet den zeitlich und sachlich einschlägigen Vertrag" q.context.contract.normApplicable]

inductive PrivacyKind where
  | withdrawalOfConsent | objectionToFurtherProcessing | dataSubjectRight (right : String) | otherPrivacyDeclaration
  | unrelated | unknown | disputed
  deriving BEq, Repr

def PrivacyKind.qualified (kind : PrivacyKind) : Guard :=
  match kind with
  | .withdrawalOfConsent | .objectionToFurtherProcessing | .otherPrivacyDeclaration => .top
  | .dataSubjectRight right => .check "Das ausgeübte datenschutzrechtliche Betroffenenrecht ist bezeichnet" !right.isEmpty
  | .unrelated => .bottom
  | .unknown => unresolved privacyValidityId "Bezeichnete Handlung ist ein Datenschutzrecht oder eine datenschutzrechtliche Erklärung"
  | .disputed => premise privacyValidityId "Rechtliche Einordnung der Datenschutzhandlung ist streitig" .disputed

structure PrivacyAct where
  event : Occurrence
  unit : UnitRef
  consumer : String
  kind : PrivacyKind
  concernsThisContractAndProcessing : Evidence := .unknown
  legallyClassified : Evidence := .unknown
  issuedAfterConclusionAtSameMark : Evidence := .unknown
  ownPreviousConsent : Evidence := .unknown
  objectionTargetsThisConsumersPersonalData : Evidence := .unknown
  legallyLimitsFurtherProcessing : Evidence := .unknown
  deriving Repr

def PrivacyAct.related (a : PrivacyAct) (q : Quality) (t : Tick) (source : String) : Guard :=
  .all [.check "Datenschutzvorgang ist dem Verbraucher, Vertrag und digitalen Produkt zugeordnet"
      (a.unit == q.duty.ref && a.consumer == q.context.contract.customer && !a.event.name.isEmpty),
    a.event.observed t "Ausgeübtes Datenschutzrecht oder abgegebene Erklärung" [source],
    a.kind.qualified,
    premise source "Datenschutzrecht oder Erklärung betrifft diesen Vertrag und Verarbeitungsvorgang" a.concernsThisContractAndProcessing,
    premise source "Ausübung oder Abgabe ist im einschlägigen Datenschutzrecht als solcher Vorgang eingeordnet" a.legallyClassified]

def PrivacyAct.afterConclusion (a : PrivacyAct) (q : Quality) (source : String) : Guard :=
  before q.context.contract.atTime a.event.atTime a.issuedAfterConclusionAtSameMark source "Vorgang erfolgte nach dem Schluss dieses Vertrags"

def PrivacyKind.is (kind expected : PrivacyKind) (source label : String) : Guard :=
  match kind with
  | .unknown => unresolved source label
  | .disputed => premise source label .disputed
  | _ => .check label (kind == expected)

def PrivacyAct.withdrawalPath (a : PrivacyAct) : Guard :=
  .all [a.kind.is .withdrawalOfConsent privacyExitConsentId "Verbraucher widerruft die datenschutzrechtliche Einwilligung",
    premise privacyExitConsentId "Gerade dieser Verbraucher hatte die betroffene datenschutzrechtliche Einwilligung erteilt" a.ownPreviousConsent,
    premise privacyExitConsentId "Der konkrete Widerruf beschränkt die weitere zulässige Verarbeitung" a.legallyLimitsFurtherProcessing]

def PrivacyAct.objectionPath (a : PrivacyAct) : Guard :=
  .all [a.kind.is .objectionToFurtherProcessing privacyExitObjectionId "Verbraucher widerspricht der weiteren Verarbeitung",
    premise privacyExitObjectionId "Der Widerspruch betrifft die weitere Verarbeitung personenbezogener Daten genau dieses Verbrauchers"
      a.objectionTargetsThisConsumersPersonalData,
    premise privacyExitObjectionId "Der konkrete Widerspruch beschränkt die weitere zulässige Verarbeitung" a.legallyLimitsFurtherProcessing]

def PrivacyAct.exitQualified (a : PrivacyAct) (q : Quality) (t : Tick) : Guard :=
  .all [a.related q t privacyExitBalanceId, a.afterConclusion q privacyExitBalanceId,
    match a.kind with
    | .unknown => unresolved privacyExitBalanceId "Widerruf der Einwilligung oder Widerspruch gegen weitere Verarbeitung"
    | .disputed => premise privacyExitBalanceId "Art der Datenschutzhandlung ist streitig" .disputed
    | _ => .any [a.withdrawalPath, a.objectionPath]]

structure SeriesSupply where
  unit : UnitRef
  series : String
  itemIds : List String
  thisSeriesContractuallyOwed : Evidence := .unknown
  deriving Repr

def SeriesSupply.qualifies (s : SeriesSupply) (q : Quality) : Guard :=
  .all [.check "Reihe ist diesem Vertrag und der bezeichneten verpflichtenden Einzelbereitstellung zugeordnet"
      (s.unit == q.duty.ref && !s.series.isEmpty && q.duty.ref.series == some s.series && s.itemIds.contains s.unit.item),
    .check "Zwei oder mehr unterschiedliche Einzelbereitstellungen sind identifizierbar"
      (s.itemIds.any fun first => !first.isEmpty && (s.itemIds.any fun other => !other.isEmpty && first != other)),
    premise privacyExitTermId "Der Vertrag verpflichtet die Parteien für diese Reihe einzelner Bereitstellungen" s.thisSeriesContractuallyOwed]

inductive PermissibleExtent where
  | noneRemaining | limited (scope : String) | unchanged | unknown | disputed
  deriving Repr

def PermissibleExtent.assessed : PermissibleExtent → Guard
  | .noneRemaining => .top
  | .limited text => .check "Weiterhin zulässiger Verarbeitungsumfang ist konkret beschrieben" !text.isEmpty
  | .unchanged => .bottom
  | .unknown => unresolved privacyExitBalanceId "Rechtlich verbleibender Umfang der Datenverarbeitung"
  | .disputed => premise privacyExitBalanceId "Weiterhin gestattete Verarbeitung ist streitig" .disputed

inductive ContinuationCutoff where
  | agreedEnd (time : Tick) | statutoryOrdinaryNoticeEnd (time : Tick) | contractualOrdinaryNoticeEnd (time : Tick)
  | unknown | disputed
  deriving Repr

def ContinuationCutoff.after (horizon : ContinuationCutoff) (cutoff : Tick) : Guard :=
  match horizon with
  | .agreedEnd time | .statutoryOrdinaryNoticeEnd time | .contractualOrdinaryNoticeEnd time =>
      .check s!"Rechtlich maßgeblicher Fortsetzungshorizont t={time} liegt nach dem Prüfungspunkt t={cutoff}" (cutoff < time)
  | .unknown => unresolved privacyExitBalanceId "Vereinbartes Vertragsende oder maßgeblicher Ablauf der normalen Kündigungsfrist"
  | .disputed => premise privacyExitBalanceId "Fortsetzungshorizont ist streitig" .disputed

structure PrivacyBalance where
  event : Occurrence
  unit : UnitRef
  action : String
  permissibleExtent : PermissibleExtent
  assessedContinuedLawfulness : Evidence := .unknown
  untilOrdinaryEnd : ContinuationCutoff
  legallyDecisiveEnd : Evidence := .unknown
  balancesBothParties : Evidence := .unknown
  continuationUnreasonable : Evidence := .unknown
  deriving Repr

def PrivacyBalance.qualifies (b : PrivacyBalance) (q : Quality) (a : PrivacyAct) (cutoff : Tick) : Guard :=
  .all [.check "Abwägung ist dem bezeichneten Vertrag und der relevanten Datenschutzhandlung zugeordnet"
      (b.unit == q.duty.ref && b.action == a.event.name),
    b.event.observed cutoff "Abwägungsbefund zum maßgeblichen Zeitpunkt" [privacyExitBalanceId],
    .check "Abwägung erfasst die Wirkung des Datenschutzvorgangs" (a.event.atTime ≤ b.event.atTime),
    b.permissibleExtent.assessed,
    premise privacyExitBalanceId "Weiterhin zulässige Verarbeitung im konkreten Fall rechtlich beurteilt" b.assessedContinuedLawfulness,
    b.untilOrdinaryEnd.after cutoff,
    premise privacyExitBalanceId "Abgewogen wird bis zum rechtlich maßgeblichen vereinbarten Vertragsende oder Ablauf der gesetzlichen oder vertraglichen Frist"
      b.legallyDecisiveEnd,
    premise privacyExitBalanceId "Interessen beider Vertragsparteien wurden einbezogen" b.balancesBothParties,
    premise privacyExitBalanceId "Fortsetzung bis zu diesem Zeitpunkt ist dem Unternehmer unzumutbar" b.continuationUnreasonable]

structure PrivacyTermination where
  event : Occurrence
  unit : UnitRef
  actor : String
  recipient : String
  action : String
  legallyReceived : Evidence := .unknown
  declaresImmediateTermination : Evidence := .unknown
  furtherLegalRequirements : Evidence := .unknown
  deriving Repr

inductive ClaimNature where
  | damages | compensationForUse | resultingContractualCompensation | restitutionaryCompensation | otherLegallyReplacement
  | ordinaryUnrelatedCharge | unknown | disputed
  deriving Repr

def ClaimNature.replacement : ClaimNature → Guard
  | .damages | .compensationForUse | .resultingContractualCompensation | .restitutionaryCompensation | .otherLegallyReplacement => .top
  | .ordinaryUnrelatedCharge => .bottom
  | .unknown => unresolved privacyNoCompensationId "Bezeichnetes Begehren ist rechtlich ein Ersatzanspruch"
  | .disputed => premise privacyNoCompensationId "Rechtliche Art des geltend gemachten Anspruchs ist streitig" .disputed

structure PrivacyClaim where
  id : String
  unit : UnitRef
  claimant : String
  respondent : String
  action : String
  nature : ClaimNature
  claimBecauseProcessingWasRestricted : Evidence := .unknown
  deriving Repr

def PrivacyClaim.excluded (p : PrivacyClaim) (q : Quality) (a : PrivacyAct) : Guard :=
  .all [.check "Ersatzanspruch gehört zu bezeichneter Datenschutzhandlung dieses Vertrags und richtet sich vom Unternehmer gegen den Verbraucher"
      (!p.id.isEmpty && p.unit == q.duty.ref && p.claimant == q.context.contract.business && p.respondent == q.context.contract.customer &&
        p.action == a.event.name),
    p.nature.replacement,
    premise privacyNoCompensationId "Ausübung oder Erklärung schränkt die zulässige Verarbeitung für dieses Geschäft tatsächlich ein"
      a.legallyLimitsFurtherProcessing,
    premise privacyNoCompensationId "Gerade die dadurch bewirkte Einschränkung ist der Anspruchsgrund für diesen Ersatz"
      p.claimBecauseProcessingWasRestricted]

structure PrivacyFacts where
  quality : Quality
  act : PrivacyAct
  series : Record SeriesSupply := {}
  balance : Record PrivacyBalance := {}
  termination : Record PrivacyTermination := {}
  claim : Option PrivacyClaim := none
  deriving Repr

def PrivacyFacts.supplyPattern (f : PrivacyFacts) : Guard := .any [
  f.quality.mode.continuousAgreed f.quality.context,
  f.series.guard "Vertrag schuldet eine Reihe von Einzelbereitstellungen" [privacyExitTermId] (·.qualifies f.quality)]

def PrivacyFacts.exitRightAt (f : PrivacyFacts) (time : Tick) : Guard :=
  .all [dueAssessment f.quality time privacyExitBalanceId, f.act.exitQualified f.quality time, f.supplyPattern,
    f.balance.guard "Interessenabwägung zu diesem Datenschutzvorgang" [privacyExitBalanceId]
      (fun balance => balance.qualifies f.quality f.act time)]

def PrivacyFacts.terminationEffective (f : PrivacyFacts) : Guard :=
  let q := f.quality
  let parties := q.context.contract
  f.termination.guard "Konkrete Ausübung der datenschutzbezogenen fristlosen Kündigung" [privacyExitBalanceId] (fun n =>
    .all [.check "Fristlose Kündigung betrifft diesen Verbraucher, Vertrag und Datenschutzvorgang"
        (n.unit == q.duty.ref && n.actor == parties.business && n.recipient == parties.customer && n.action == f.act.event.name),
      n.event.observed q.context.asOf "Kündigungserklärung ging dem Verbraucher zu" [privacyExitBalanceId],
      premise privacyExitBalanceId "Erklärung ist diesem Verbraucher rechtlich zugegangen" n.legallyReceived,
      premise privacyExitBalanceId "Erklärung bringt den Entschluss zur fristlosen Kündigung im betroffenen Umfang zum Ausdruck"
        n.declaresImmediateTermination,
      premise privacyExitBalanceId "Weitere Anforderungen an die wirksame Ausübung der konkreten Kündigung sind erfüllt"
        n.furtherLegalRequirements,
      f.exitRightAt n.event.atTime])

def PrivacyFacts.rules (f : PrivacyFacts) : List (Branch String) :=
  let q := f.quality
  let now := q.context.asOf
  let subject := q.context.contract.id
  let related := .all [dueAssessment q now privacyValidityId, f.act.related q now privacyValidityId]
  let after := f.act.afterConclusion q privacyValidityId
  let actionAt := some f.act.event.atTime
  [branch "privacy-act-preserves-contract-validity" subject "Dieser Datenschutzvorgang lässt die Wirksamkeit des bezeichneten Vertrags unberührt"
      [privacyValidityId] (.all [related, after]) actionAt,
   branch "qualified-withdrawal-of-consent" subject "Der einschlägige Widerruf einer eigenen Datenschutzeinwilligung ist belegt"
      [privacyExitConsentId] (.all [related, after, f.act.withdrawalPath]) actionAt,
   branch "qualified-objection-to-processing" subject "Der einschlägige Einwand gegen künftige Verarbeitung der personenbezogenen Daten dieses Verbrauchers ist belegt"
      [privacyExitObjectionId] (.all [related, after, f.act.objectionPath]) actionAt,
   branch "privacy-exit-recurring-contract" subject "Die Vertragspflicht betrifft eine Reihe oder dauerhafte Bereitstellung"
      [privacyExitTermId] (.all [q.scope, f.supplyPattern]),
   branch "trader-may-terminate-without-notice" subject "Der Unternehmer kann den bezeichneten Vertrag aufgrund der gesetzlichen Abwägung fristlos kündigen"
      [privacyExitBalanceId] (.all [f.exitRightAt now, .deny f.terminationEffective]),
   branch "trader-privacy-termination-effective" subject "Die Kündigungserklärung aufgrund des Datenschutzvorgangs ist wirksam"
      [privacyExitBalanceId] f.terminationEffective (f.termination.selected.map (·.event.atTime)),
   branch "privacy-caused-replacement-claim-excluded" (f.claim.elim subject (·.id))
      "Der auf der Einschränkung der zulässigen Verarbeitung beruhende bezeichnete Ersatzanspruch ist ausgeschlossen"
      [privacyNoCompensationId] (.all [related, match f.claim with
        | some claim => claim.excluded q f.act
        | none => unresolved privacyNoCompensationId "Bestimmter Ersatzanspruch und seine Kausalgrundlage"])]

inductive TelecomService where
  | internetAccess | numberBasedInterpersonal (publiclyAvailable : Evidence) | numberIndependentInterpersonal
  | other | unknown | disputed
  deriving Repr

def TelecomService.qualifies : TelecomService → Guard
  | .internetAccess => premise telecomExceptionId "Leistung ist ein Internetzugangsdienst im Sinne von § 3 Nummer 23 TKG" .yes
  | .numberBasedInterpersonal publiclyAvailable => premise telecomExceptionId
      "Der nummerngebundene interpersonelle Telekommunikationsdienst nach § 3 Nummer 37 TKG ist öffentlich zugänglich" publiclyAvailable
  | .numberIndependentInterpersonal | .other => .bottom
  | .unknown => unresolved telecomExceptionId "Telekommunikationsart dieses Paketbestandteils"
  | .disputed => premise telecomExceptionId "Einordnung der Telekommunikationsleistung ist streitig" .disputed

structure TelecomPart where
  id : String
  package : String
  service : TelecomService
  includedInThisPackage : Evidence := .unknown
  deriving Repr

def TelecomPart.qualifies (p : TelecomPart) (bundle product : String) : Guard :=
  .all [.check "Der Telekommunikationsdienst ist ein anderer Bestandteil genau dieses Pakets"
      (!p.id.isEmpty && p.package == bundle && p.id != product),
    premise telecomExceptionId "Bezeichneter Dienst gehört tatsächlich zu dem Paket mit diesem Digitalprodukt" p.includedInThisPackage,
    p.service.qualifies]

structure TelecomPackage where
  id : String
  unit : UnitRef
  offeredToConsumers : Evidence := .unknown
  qualifiesServicePackageUnder66 : Evidence := .unknown
  parts : List TelecomPart
  partsReviewed : Evidence := .unknown
  deriving Repr

def TelecomPackage.excludes (b : TelecomPackage) (q : Quality) : Guard :=
  .all [.check "Das Telekommunikationspaket betrifft den geprüften Digitalvertrag und Bestandteil"
      (b.unit == q.duty.ref && !b.id.isEmpty),
    premise telecomExceptionId "Dieses Dienstpaket oder Dienst- und Endgerätepaket wurde Verbrauchern angeboten" b.offeredToConsumers,
    premise telecomExceptionId "Dieses Paket einschließlich des Digitalprodukts ist nach § 66 Absatz 1 TKG eingeordnet" b.qualifiesServicePackageUnder66,
    .any ((b.parts.map (·.qualifies b.id q.context.product.id)) ++
      [.all [.deny (premise telecomExceptionId "Alle anderen Bestandteile dieses Pakets wurden geprüft" b.partsReviewed),
        unresolved telecomExceptionId "Weiterer Telekommunikationsbestandteil dieses Pakets"]])]

structure Amendment where
  id : String
  unit : UnitRef
  event : Occurrence
  byTrader : String
  originalVersion : String
  changedVersion : String
  unilaterallyChangesThisSupply : Evidence := .unknown
  beyondContinuingConformity : Evidence := .unknown
  causesAdditionalConsumerCost : Evidence := .unknown
  limitsAccess : Evidence := .unknown
  limitsUsability : Evidence := .unknown
  onlyMinorImpact : Evidence := .unknown
  deriving Repr

def Amendment.concerns (a : Amendment) (q : Quality) : Guard :=
  .all [.check "Änderung ist dieser digitalen Pflicht, dem Unternehmer und zwei bestimmten Produktversionen zugeordnet"
      (a.unit == q.duty.ref && a.byTrader == q.context.contract.business && !a.id.isEmpty &&
        !a.originalVersion.isEmpty && !a.changedVersion.isEmpty && a.originalVersion != a.changedVersion && !a.event.name.isEmpty),
    premise extraChangeId "Unternehmer ändert gerade die bezeichnete Bereitstellung im laufenden Vertrag einseitig"
      a.unilaterallyChangesThisSupply]

def Amendment.impairs (a : Amendment) : Guard := .any [
  premise advanceNoticeId "Änderung beeinträchtigt die Möglichkeit des Verbrauchers, auf das Produkt zuzugreifen" a.limitsAccess,
  premise advanceNoticeId "Änderung beeinträchtigt die Nutzbarkeit des digitalen Produkts für diesen Verbraucher" a.limitsUsability]

def Amendment.slight (a : Amendment) : Guard :=
  premise changeExitMinorId "Auswirkung auf Zugriff oder Nutzbarkeit ist nur unerheblich" a.onlyMinorImpact

def Amendment.costFree (a : Amendment) : Guard :=
  .deny (premise changeCostId "Die konkrete Produktänderung verursacht dem Verbraucher zusätzliche Kosten" a.causesAdditionalConsumerCost)

structure ChangeAuthority where
  unit : UnitRef
  change : String
  clause : String
  permitsThisChange : Evidence := .unknown
  containsGoodReason : Evidence := .unknown
  actualReasonIsTheContractualOne : Evidence := .unknown
  effectiveClause : Evidence := .unknown
  deriving Repr

def ChangeAuthority.applies (rule : ChangeAuthority) (a : Amendment) : Guard :=
  .all [.check "Die Vertragsregelung ist gerade dieser Änderung zugeordnet"
      (rule.unit == a.unit && rule.change == a.id && !rule.clause.isEmpty),
    premise contractAuthorityId "Der Vertrag sieht die für diese Änderung benötigte Möglichkeit vor" rule.permitsThisChange,
    premise contractAuthorityId "Die einschlägige Abrede enthält einen triftigen Grund" rule.containsGoodReason,
    premise contractAuthorityId "Dieser triftige Grund liegt für genau die konkrete Änderung vor" rule.actualReasonIsTheContractualOne,
    premise contractAuthorityId "Sonstige Voraussetzungen der Wirksamkeit der vertraglichen Ermächtigung wurden geprüft" rule.effectiveClause]

structure Disclosure where
  receipt : Occurrence
  unit : UnitRef
  change : String
  sender : String
  recipient : String
  rightRecipientReceived : Evidence := .unknown
  clearAndUnderstandable : Evidence := .unknown
  correctlyDescribesFeatures : Evidence := .unknown
  statesThatChangesEffectiveDate : Evidence := .unknown
  explainsTerminationRight : Evidence := .unknown
  explainsRetentionOption : Evidence := .unknown
  medium : Form.DeclarationFacts := {}
  reasonableAdvanceTime : Evidence := .unknown
  receiptPrecedesEffectiveChangeIfCoincident : Evidence := .unknown
  firstLegallySuitableDisclosureEstablished : Evidence := .unknown
  deriving Repr

def Disclosure.received (d : Disclosure) (q : Quality) (a : Amendment) (cutoff : Tick) (source : String) : Guard :=
  .all [.check "Mitteilung betrifft die konkrete Änderung und ging vom Unternehmer an den Verbraucher des bezeichneten Vertrags"
      (d.unit == q.duty.ref && d.change == a.id && d.sender == q.context.contract.business &&
        d.recipient == q.context.contract.customer && !d.receipt.name.isEmpty),
    .check "Änderungsinformation ging bei oder nach Schluss des bezeichneten Vertrags zu" (q.context.contract.atTime ≤ d.receipt.atTime),
    d.receipt.observed cutoff "Zugang der bezeichneten Änderungsinformation" [source],
    premise source "Die konkrete Information ist dem Verbraucher rechtlich zugegangen" d.rightRecipientReceived,
    premise plainNoticeId "Verbraucher wurde klar und verständlich über diese Änderung informiert" d.clearAndUnderstandable]

def Disclosure.features (d : Disclosure) : Guard := .all [
  premise featuresAndTimeId "Information enthält die Merkmale gerade dieser Änderung" d.correctlyDescribesFeatures,
  premise featuresAndTimeId "Information benennt den maßgeblichen Zeitpunkt der konkreten Änderung" d.statesThatChangesEffectiveDate]

def Disclosure.rights (d : Disclosure) : Guard := .all [
  premise statutoryRightsId "Information erläutert das Beendigungsrecht nach Absatz 3 und seine Voraussetzungen" d.explainsTerminationRight,
  premise statutoryRightsId "Information erläutert die einschlägige Möglichkeit nach Absatz 4" d.explainsRetentionOption]

def Disclosure.onDurableMedium (d : Disclosure) : Guard :=
  .all [premise advanceNoticeId "Die konkrete Information wurde auf dem geprüften Datenträger übermittelt" d.medium.declarationOnMedium,
    Form.retention "Änderungsinformation" d.medium, Form.reproduction "Änderungsinformation" d.medium]

def Disclosure.forMaterialChange (d : Disclosure) (q : Quality) (a : Amendment) (cutoff : Tick) : Guard :=
  .all [d.received q a cutoff advanceNoticeId, d.onDurableMedium, d.features, d.rights]

def Disclosure.inAdvance (d : Disclosure) (q : Quality) (a : Amendment) (cutoff : Tick) : Guard :=
  .all [d.forMaterialChange q a cutoff,
    before d.receipt.atTime a.event.atTime d.receiptPrecedesEffectiveChangeIfCoincident advanceNoticeId
      "Die geeignete Information ging vor der konkreten Änderung zu",
    premise advanceNoticeId "Abstand zur Änderung entspricht der fallbezogenen angemessenen Vorabfrist" d.reasonableAdvanceTime]

structure RetainedVersion where
  unit : UnitRef
  change : String
  version : String
  through : Tick
  continuouslyAccessible : Evidence := .unknown
  continuouslyUsable : Evidence := .unknown
  noAddedCost : Evidence := .unknown
  deriving Repr

def RetainedVersion.preserved (version : RetainedVersion) (q : Quality) (a : Amendment) (cutoff : Tick) : Guard :=
  .all [.check "Der Befund betrifft genau die unveränderte vorherige Version des bezeichneten Digitalprodukts"
      (version.unit == a.unit && version.change == a.id && version.version == a.originalVersion),
    if a.event.atTime ≤ cutoff && cutoff ≤ version.through && version.through ≤ q.context.asOf then .top
      else unresolved retainedVersionId "Zugriff und Nutzung werden bis zur rechtlich erheblichen Zeit festgestellt",
    premise retainedVersionId "Bisherige Version bleibt dem Verbraucher seit der Änderung zugänglich" version.continuouslyAccessible,
    premise retainedVersionId "Bisherige Version bleibt dem Verbraucher seit der Änderung nutzbar" version.continuouslyUsable,
    premise retainedVersionId "Nutzung und Zugriff auf die unveränderte Version sind ohne zusätzliche Kosten möglich" version.noAddedCost]

inductive PeriodOrigin where
  | information | modification
  deriving BEq, Repr

structure StartingEvent where
  kind : PeriodOrigin
  id : String
  atTime : Tick
  deriving BEq, Repr

structure ChangeDeadline where
  unit : UnitRef
  change : String
  start : StartingEvent
  lastAllowed : Tick
  legalCalculation : Evidence := .unknown
  deriving Repr

def ChangeDeadline.includes (d : ChangeDeadline) (a : Amendment) (s : StartingEvent) (cutoff : Tick) : Guard :=
  if d.unit == a.unit && d.change == a.id && d.start == s then
    .all [.check "Das rechtlich bestimmte Fristende liegt am oder nach diesem Beginn" (s.atTime ≤ d.lastAllowed),
      premise changeExitId s!"Die 30-Tage-Frist ist mit letzter zulässiger Marke t={d.lastAllowed} kalendarisch bestimmt" d.legalCalculation,
      match d.legalCalculation with
      | .yes => .check "Beendigung liegt spätestens an der letzten rechtlich zulässigen Zeitmarke" (cutoff ≤ d.lastAllowed)
      | _ => unresolved changeExitId "Rechtlich bestätigte Grenze der Beendigung"]
  else unresolved changeExitId "Angegebener 30-Tage-Fristbeleg gehört zu einem anderen Ereignis oder Produkt"

structure ConsumerEnding where
  notice : ConsumerNotice
  change : String
  declaresEndingForThisChange : Evidence := .unknown
  requiredParticipants : DeclarationParties
  deriving Repr

structure IndependentEnding where
  unit : UnitRef
  event : Occurrence
  endsThisPartOfContract : Evidence := .unknown
  deriving Repr

structure ChangeFacts where
  quality : Quality
  change : Amendment
  telecomPackages : Record TelecomPackage := {}
  authority : Record ChangeAuthority := {}
  disclosure : Record Disclosure := {}
  originalRemains : Record RetainedVersion := {}
  deadline : Option ChangeDeadline := none
  ending : Record ConsumerEnding := {}
  independentEnding : Record IndependentEnding := {}
  deriving Repr

def ChangeFacts.now (f : ChangeFacts) : Tick := f.quality.context.asOf

def ChangeFacts.protectedDate (f : ChangeFacts) : Guard :=
  let value := match f.quality.context.transition with
    | .contractFrom2022 => Evidence.yes
    | .earlierContract _ => .no
    | .unknown => .unknown
    | .disputed => .disputed
  premise extraChangeId "Verbrauchervertrag ist nach Art. 229 § 57 Absatz 3 EGBGB am oder nach dem 1. Januar 2022 geschlossen" value

def ChangeFacts.telecomException (f : ChangeFacts) : Guard :=
  f.telecomPackages.guard "Einschlägiges Telekommunikationspaket nach § 66 Absatz 1 TKG" [telecomExceptionId] (·.excludes f.quality)

def ChangeFacts.scopeBase (f : ChangeFacts) : Guard :=
  let q := f.quality
  .all [q.scope, f.protectedDate, f.change.concerns q, q.mode.continuousAgreed q.context,
    match q.mode with
    | .continuous period _ => .check "Die Änderung liegt innerhalb der Dauerbereitstellung des bezeichneten Vertrags"
        (period.contains f.change.event.atTime)
    | .atPoint _ => .bottom
    | _ => unresolved extraChangeId "Zeitraum der dauerhaften Bereitstellung",
    premise extraChangeId "Die Änderung geht im konkreten Umfang über die nach §§ 327e Absatz 2 und 3, 327f erforderliche Vertragsmäßigkeit hinaus"
      f.change.beyondContinuingConformity]

def ChangeFacts.scope (f : ChangeFacts) : Guard := .all [f.scopeBase, .deny f.telecomException]

def ChangeFacts.plainNotice (f : ChangeFacts) (time : Tick) : Guard :=
  f.disclosure.guard "Klare und verständliche Änderungsinformation" [plainNoticeId] (fun n =>
    n.received f.quality f.change time plainNoticeId)

def ChangeFacts.advanceNotice (f : ChangeFacts) (time : Tick) : Guard :=
  f.disclosure.guard "Rechtzeitig im Voraus geeigneter dauerhafter Datenträger" [advanceNoticeId]
    (fun n => n.inAdvance f.quality f.change time)

def ChangeFacts.priorNoticeNecessary (f : ChangeFacts) : Guard :=
  .all [f.scope, f.change.impairs, .deny f.change.slight]

def ChangeFacts.authorized (f : ChangeFacts) : Guard :=
  let time := min f.now f.change.event.atTime
  .all [f.scope,
    f.authority.guard "Wirksame vertragliche Änderungsermächtigung mit triftigem Grund" [contractAuthorityId] (·.applies f.change),
    f.change.costFree,
    f.plainNotice time,
    .any [.deny f.change.impairs, f.change.slight, f.advanceNotice time]]

def ChangeFacts.informationAt (f : ChangeFacts) (time : Tick) : Guard :=
  f.disclosure.guard "Gesetzlich inhaltlich und medial geeignete Information nach § 327r Absatz 2" [accessAnchorId]
    (fun actual => actual.forMaterialChange f.quality f.change time)

def ChangeFacts.startAt (f : ChangeFacts) (time : Tick) : Option StartingEvent :=
  let first := f.disclosure.guard "Erste rechtlich geeignete Änderungsinformation" [accessAnchorId] (fun n =>
    .all [n.forMaterialChange f.quality f.change time,
      premise accessAnchorId "Dies ist die erste rechtlich geeignete Information zu dieser Änderung" n.firstLegallySuitableDisclosureEstablished])
  if first.established then f.disclosure.selected.map fun info =>
    if info.receipt.atTime < f.change.event.atTime then
      ⟨.modification, f.change.event.name, f.change.event.atTime⟩
    else ⟨.information, info.receipt.name, info.receipt.atTime⟩
  else none

def ChangeFacts.unchangedAvailable (f : ChangeFacts) (time : Tick) : Guard :=
  f.originalRemains.guard "Beibehaltung der unveränderten vorherigen Version ohne Mehrkosten" [retainedVersionId]
    (fun record => record.preserved f.quality f.change time)

def ChangeFacts.underlyingRightAt (f : ChangeFacts) (time : Tick) : Guard :=
  .all [f.scope,
    f.change.event.observed time "Tatsächlich für den Verbraucher wirksame Produktänderung" [changeExitId],
    f.change.impairs, .deny f.change.slight,
    .deny (f.unchangedAvailable time)]

def ChangeFacts.inPeriod (f : ChangeFacts) (time : Tick) : Guard :=
  match f.startAt time with
  | some start =>
      .all [.check "Ausübung war frühestens bei der relevanten Änderung und ihrem Fristbezug möglich"
          (f.change.event.atTime ≤ time && start.atTime ≤ time),
        if start.atTime == time then .top else match f.deadline with
          | some ending => ending.includes f.change start time
          | none => unresolved changeExitId "Rechtlich kalendarisch bestimmtes Ende der 30-Tage-Frist"]
  | none =>
      if (f.informationAt time).established false then .assumed
        "Grundprofil zu § 327r Absatz 3 Satz 2 und 3: Ohne geeignete Information vor oder bis zur Ausübung hat die 30-Tage-Frist noch nicht begonnen"
        true [accessAnchorId, laterChangeAnchorId]
      else if f.change.event.atTime == time then .top
      else unresolved changeExitId "Zugang der geeigneten Information und maßgeblicher Fristbeginn"

def ChangeFacts.stillBoundAt (f : ChangeFacts) (time : Tick) : Guard :=
  .all [match f.quality.mode with
      | .continuous period _ =>
        if period.contains time then .top else unresolved changeExitId "Fortbestehender Vertrag außerhalb des bezeichneten Dauerbereitstellungszeitraums"
      | _ => unresolved changeExitId "Zeitlicher Fortbestand des für die Beendigung maßgeblichen Vertrags",
    .deny (f.independentEnding.guard "Bereits aus anderem Rechtsgrund beendete Vertragsposition" [changeExitId] (fun prior => .all [
      .check "Anderweitige Beendigung betrifft genau diese Vertragsposition" (prior.unit == f.quality.duty.ref),
      prior.event.observed time "Anderweitige Beendigung vor oder bei der geprüften Ausübung" [changeExitId],
      premise changeExitId "Anderweitiger Vorgang hat diese Position bereits rechtlich beendet" prior.endsThisPartOfContract]))]

def ChangeFacts.exitRightAt (f : ChangeFacts) (time : Tick) : Guard :=
  .all [dueAssessment f.quality time changeExitId, f.stillBoundAt time, f.underlyingRightAt time, f.inPeriod time]

def ChangeFacts.endingEffective (f : ChangeFacts) : Guard :=
  let q := f.quality
  f.ending.guard "Wirksame Beendigung wegen der konkreten Produktänderung" [changeSettlementId] (fun ending =>
    .all [ending.notice.received q.context q.duty f.now changeSettlementId,
      .check "Beendigungserklärung betrifft genau die geprüfte Produktänderung" (ending.change == f.change.id),
      premise changeSettlementId "Verbraucher erklärt die Beendigung für den geprüften Vertragsumfang"
        ending.declaresEndingForThisChange,
      ending.requiredParticipants.applies q.context changeSettlementId,
      f.exitRightAt ending.notice.event.atTime])

structure SettlementRequest where
  unit : UnitRef
  change : String
  modifiedAt : Tick
  effectiveTerminationAccess : Occurrence
  applicability : Guard
  deriving Repr

def ChangeFacts.settlement (f : ChangeFacts) : Option SettlementRequest :=
  if f.endingEffective.established then f.ending.selected.map fun action =>
    ⟨f.quality.duty.ref, f.change.id, f.change.event.atTime, action.notice.event, f.endingEffective⟩
  else none

def ChangeFacts.changeAgreementInformationAt (f : ChangeFacts) (time : Tick) : Guard :=
  .all [f.scope, .any [
    .all [f.priorNoticeNecessary, f.informationAt time],
    .all [.any [.deny f.change.impairs, f.change.slight], f.plainNotice time]]]

def ChangeFacts.rules (f : ChangeFacts) : List (Branch String) :=
  let act := f.change
  let subject := act.id
  let timely := f.advanceNotice (min f.now act.event.atTime)
  let needed := f.priorNoticeNecessary
  let endAt := f.ending.selected.map (·.notice.event.atTime)
  let starts := f.startAt f.now
  let anchor (kind : PeriodOrigin) := .all [f.underlyingRightAt f.now,
    match starts with
    | some start => .check "Der gesetzliche Fristbeginn folgt aus der Abfolge von Zugang und tatsächlicher Änderung" (start.kind == kind)
    | none => if (f.informationAt f.now).established false then .bottom else unresolved accessAnchorId "Maßgeblicher Fristbeginn"]
  [branch "section-327r-ongoing-change-in-scope" subject "Dieser über die Vertragsmäßigkeit hinausgehende Änderungsteil fällt unter § 327r"
      [extraChangeId] f.scope,
   branch "telecom-package-excludes-section-327r" subject "Das nach § 66 Absatz 1 TKG erfasste Paket schließt § 327r Absätze 1 bis 5 aus"
      [telecomExceptionId] (.all [f.scopeBase, f.telecomException]),
   branch "contract-provides-good-reason-for-change" subject "Die bezeichnete wirksame Änderungsabrede und ihr triftiger Grund tragen die Änderung"
      [contractAuthorityId] (.all [f.scope, f.authority.guard "Bezeichnete Änderungsklausel" [contractAuthorityId] (·.applies act)]),
   branch "change-adds-no-consumer-cost" subject "Aus der bezeichneten Änderung entstehen dem Verbraucher keine Zusatzkosten"
      [changeCostId] (.all [f.scope, act.costFree]),
   branch "clear-change-notice" subject "Unternehmer hat klar und verständlich über die bezeichnete Änderung informiert"
      [plainNoticeId] (.all [f.scope, f.plainNotice (min f.now act.event.atTime)]),
   branch "prior-durable-disclosure-required" subject "Die erhebliche Zugangs- oder Nutzungsbeeinträchtigung erfordert vorherige Information auf dauerhaftem Datenträger"
      [advanceNoticeId] needed,
   branch "prior-durable-disclosure-complies" subject "Die zusätzliche Vorabinformation erfolgte in angemessener Zeit und auf geeignetem Datenträger"
      [advanceNoticeId] (.all [needed, timely]) (f.disclosure.selected.map (·.receipt.atTime)),
   branch "disclosure-describes-features-and-time" subject "Information enthält Merkmale und Zeitpunkt der Änderung"
      [featuresAndTimeId] (.all [needed, f.disclosure.guard "Information mit Merkmalen und Zeit" [featuresAndTimeId] (fun info =>
        .all [info.received f.quality act f.now advanceNoticeId, info.features])]),
   branch "disclosure-explains-consumer-rights" subject "Information beschreibt die Rechte aus § 327r Absätzen 3 und 4"
      [statutoryRightsId] (.all [needed, f.disclosure.guard "Information über Beendigung und unveränderte Version" [statutoryRightsId] (fun info =>
        .all [info.received f.quality act f.now advanceNoticeId, info.rights])]),
   branch "minor-impact-exempts-advance-notice" subject "Die nur unerhebliche Beeinträchtigung fällt unter die Ausnahme von der zusätzlichen Vorabinformation"
      [noAdvanceMinorId] (.all [f.scope, act.impairs, act.slight]),
   branch "trader-authorized-to-change" subject "Änderung ist im bezeichneten Umfang nach § 327r zulässig"
      [extraChangeId, contractAuthorityId, changeCostId, plainNoticeId] f.authorized,
   branch "consumer-may-end-change-free-of-charge" subject "Verbraucher kann den bezeichneten Vertrag wegen dieser Änderung fristgerecht und kostenfrei beenden"
      [changeExitId] (.all [f.exitRightAt f.now, .deny f.endingEffective]),
   branch "change-period-starts-at-information" subject "Rechtlich geeignete Änderungsinformation ist die spätere maßgebliche Zeitmarke"
      [accessAnchorId] (anchor .information) (starts.map (·.atTime)),
   branch "change-period-starts-at-modification" subject "Die spätere tatsächliche Änderung ersetzt den Zugang der Information als Fristbeginn"
      [laterChangeAnchorId] (anchor .modification) (starts.map (·.atTime)),
   branch "minor-impact-bars-change-exit" subject "Unwesentliche Beeinträchtigung schließt die Beendigung nach § 327r Absatz 3 aus"
      [changeExitMinorId] (.all [f.scope, act.impairs, act.slight]),
   branch "unchanged-version-bars-change-exit" subject "Zugängliche, nutzbare und kostenfrei erhaltene unveränderte Version schließt die Beendigung aus"
      [retainedVersionId] (.all [f.scope, act.impairs, f.unchangedAvailable f.now]),
   branch "consumer-effectively-ended-after-change" subject "Der Verbraucher hat den Vertrag wegen der Änderung durch wirksame Erklärung beendet"
      [changeSettlementId] f.endingEffective endAt,
   branch "sections-327o-and-327p-apply-to-change-exit" subject "Auf die wirksame Beendigung und ihre Abwicklung sind §§ 327o und 327p entsprechend anzuwenden"
      [changeSettlementId] f.endingEffective endAt]

inductive ProtectedRule where
  | scope | provision | conformity | update | remedies | limitation | settlement | privacy | change | protection
  | otherLaw | unknown | disputed
  deriving BEq, Repr

def ProtectedRule.underSubtitle : ProtectedRule → Guard
  | .scope | .provision | .conformity | .update | .remedies | .limitation | .settlement | .privacy | .change | .protection => .top
  | .otherLaw => .bottom
  | .unknown => unresolved deviationId "Abweichung betrifft eine Vorschrift des einschlägigen Untertitels"
  | .disputed => premise deviationId "Zuordnung der abweichenden Vereinbarung zum Untertitel ist streitig" .disputed

def ProtectedRule.featureMayGovern : ProtectedRule → Guard
  | .conformity | .update => .top
  | .unknown => unresolved specialConformityDeviationId "Betroffene Vorschrift gehört zur Konformitäts- oder Aktualisierungspflicht"
  | .disputed => premise specialConformityDeviationId "Bezug zu einer von § 327h erfassten Vorschrift ist streitig" .disputed
  | _ => .bottom

inductive AgreementSubject where
  | ordinary | productChange (change : String) | unknown | disputed
  deriving Repr

def AgreementSubject.aboutChange : AgreementSubject → Guard
  | .ordinary => .bottom
  | .productChange id => if id.isEmpty then unresolved changeDeviationId "Bestimmung des durch die Abrede betroffenen Änderungsereignisses" else .top
  | .unknown => unresolved changeDeviationId "Abrede bezieht sich auf eine Änderung des Digitalprodukts"
  | .disputed => premise changeDeviationId "Änderungsgegenstand der Abrede ist streitig" .disputed

inductive LiabilityTerm where
  | exclusionOfDamages | limitationOfDamages | otherDeviation | unknown | disputed
  deriving Repr

def LiabilityTerm.damagesException : LiabilityTerm → Guard
  | .exclusionOfDamages | .limitationOfDamages => .top
  | .otherDeviation => .bottom
  | .unknown => unresolved compensationExceptionId "Klausel schließt einen Schadensersatzanspruch aus oder beschränkt gerade dessen Umfang"
  | .disputed => premise compensationExceptionId "Betroffenheit eines Schadensersatzanspruchs ist streitig" .disputed

structure FeatureTarget where
  requirement : DigitalProductConformity.Requirement
  feature : String
  deriving Repr

structure Agreement where
  id : String
  event : Occurrence
  unit : UnitRef
  consumer : String
  trader : String
  protectedRule : ProtectedRule
  citation : String
  subject : AgreementSubject
  nature : LiabilityTerm
  feature : Option FeatureTarget := none
  featureClassificationComplete : Evidence := .unknown
  madeBetweenTheContractParties : Evidence := .unknown
  deviatesFromApplicableRule : Evidence := .unknown
  detrimentalToConsumer : Evidence := .unknown
  laterIfSameTick : Evidence := .unknown
  deriving Repr

def Agreement.qualifies (a : Agreement) (q : Quality) : Guard :=
  .all [q.scope,
    .check "Konkrete Abrede betrifft den Verbraucher, Unternehmer und digitalen Vertragsteil sowie die bezeichnete Norm"
      (!a.id.isEmpty && !a.citation.isEmpty && a.unit == q.duty.ref && a.consumer == q.context.contract.customer && a.trader == q.context.contract.business),
    a.event.observed q.context.asOf "Konkrete abweichende Vereinbarung" [deviationId],
    a.protectedRule.underSubtitle,
    premise deviationId "Abrede wurde mit diesem Verbraucher getroffen" a.madeBetweenTheContractParties,
    premise deviationId "Abrede weicht tatsächlich von der einschlägigen Vorschrift dieses Untertitels ab" a.deviatesFromApplicableRule,
    premise deviationId "Konkrete Abweichung ist für den Verbraucher nachteilig" a.detrimentalToConsumer]

inductive ComplaintTopic where
  | omission | defect | unrelated | unknown | disputed
  deriving Repr

def ComplaintTopic.qualifies : ComplaintTopic → Guard
  | .omission | .defect => .top
  | .unrelated => .bottom
  | .unknown => unresolved afterComplaintId "Mitteilung betrifft unterbliebene oder mangelhafte Bereitstellung"
  | .disputed => premise afterComplaintId "Inhalt der Beanstandung ist streitig" .disputed

structure Complaint where
  notice : ConsumerNotice
  topic : ComplaintTopic
  relevantToThisDeviation : Evidence := .unknown
  deriving Repr

def Complaint.beforeAgreement (n : Complaint) (a : Agreement) (q : Quality) : Guard :=
  .all [n.notice.received q.context q.duty q.context.asOf afterComplaintId,
    n.topic.qualifies,
    premise afterComplaintId "Die konkrete Beanstandung betrifft die von der Abrede behandelte unterbliebene Bereitstellung oder den Mangel"
      n.relevantToThisDeviation,
    before n.notice.event.atTime a.event.atTime a.laterIfSameTick afterComplaintId "Die Abrede wurde erst nach der Mitteilung getroffen"]

structure Circumvention where
  id : String
  unit : UnitRef
  protectedRule : ProtectedRule
  citation : String
  occursInThisTransaction : Evidence := .unknown
  avoidsThisRuleByAnotherArrangement : Evidence := .unknown
  deriving Repr

def Circumvention.applies (b : Circumvention) (q : Quality) : Guard :=
  .all [q.scope,
    .check "Gestaltung und umgangene konkrete Regel sind für dieselbe digitale Vertragspflicht bezeichnet"
      (!b.id.isEmpty && b.unit == q.duty.ref && !b.citation.isEmpty),
    b.protectedRule.underSubtitle,
    premise antiAvoidanceId "Die konkrete anderweitige Gestaltung liegt bei diesem Geschäft vor" b.occursInThisTransaction,
    premise antiAvoidanceId "Diese Gestaltung umgeht gerade die bezeichnete Vorschrift des Untertitels"
      b.avoidsThisRuleByAnotherArrangement]

structure DeviationFacts where
  quality : Quality
  agreement : Agreement
  complaints : Record Complaint := {}
  changeFacts : Option ChangeFacts := none
  featureAgreement : Record DigitalProductConformity.FeatureNotice := {}
  circumvention : Option Circumvention := none
  deriving Repr

def DeviationFacts.afterRelevantComplaint (f : DeviationFacts) : Guard :=
  f.complaints.guard "Vorherige Mitteilung über unterbliebene Bereitstellung oder einen Mangel" [afterComplaintId]
    (fun n => n.beforeAgreement f.agreement f.quality)

def DeviationFacts.sameCase (f : DeviationFacts) (ch : ChangeFacts) : Guard :=
  let a := f.quality.context
  let b := ch.quality.context
  .check "Änderungsakte und Abrede betreffen denselben Vertrag, dieselbe Einzelpflicht, die Parteien und den Bewertungspunkt"
    (a.contract.id == b.contract.id && a.contract.atTime == b.contract.atTime && a.contract.customer == b.contract.customer &&
      a.contract.business == b.contract.business && a.product.id == b.product.id && a.asOf == b.asOf && f.quality.duty.ref == ch.quality.duty.ref)

def DeviationFacts.afterChangeInformation (f : DeviationFacts) : Guard :=
  match f.agreement.subject with
  | .productChange change => match f.changeFacts with
    | none => unresolved afterInformationId "Fallakte zu genau der Änderung, auf die sich die Abrede bezieht"
    | some details => .all [f.sameCase details, .check "Mitteilung betraf die konkrete Änderung der Abrede" (details.change.id == change),
        details.changeAgreementInformationAt f.agreement.event.atTime,
        details.disclosure.guard "Reihenfolge der geeigneten Änderungsmitteilung und Abrede" [afterInformationId]
          (fun disclosure => .all [
            disclosure.received details.quality details.change f.agreement.event.atTime afterInformationId,
            before disclosure.receipt.atTime f.agreement.event.atTime f.agreement.laterIfSameTick afterInformationId
              "Die Vereinbarung wurde nach der geeigneten Information über die Änderung getroffen"]) ]
  | .ordinary => .bottom
  | .unknown => unresolved afterInformationId "Änderung, auf die die konkrete Vereinbarung bezogen ist"
  | .disputed => premise afterInformationId "Änderungsbezug ist streitig" .disputed

def DeviationFacts.featurePermitted (f : DeviationFacts) : Guard :=
  match f.agreement.feature with
  | some target =>
      .all [f.quality.scope, f.agreement.protectedRule.featureMayGovern, f.featureAgreement.guard "Besondere Beschaffenheitsabweichung nach § 327h" [specialConformityDeviationId]
        (fun assessment => .all [
          .check "Abrede und der nach § 327h bewertete Einzelbefund haben dasselbe Merkmal und dasselbe Vereinbarungsereignis"
            (assessment.feature == target.feature && !target.feature.isEmpty && assessment.agreement.name == f.agreement.event.name &&
              assessment.agreement.atTime == f.agreement.event.atTime),
          assessment.permitted f.quality.context f.quality.duty.ref target.requirement])]
  | none => .all [.deny (premise specialConformityDeviationId "Keine einschlägige Beschaffenheitsabweichung für diese Klausel" f.agreement.featureClassificationComplete),
      unresolved specialConformityDeviationId "Anwendungsbereich des besonderen § 327h für die geprüfte Vereinbarung"]

def DeviationFacts.barsReliance (f : DeviationFacts) (changeAgreement : Bool) : Guard :=
  let a := f.agreement
  .all [a.qualifies f.quality, .deny a.nature.damagesException, .deny f.featurePermitted,
    if changeAgreement then .all [a.subject.aboutChange, .deny f.afterChangeInformation]
    else .all [.deny a.subject.aboutChange, .deny f.afterRelevantComplaint]]

def DeviationFacts.rules (f : DeviationFacts) : List (Branch String) :=
  let a := f.agreement
  let adm := a.qualifies f.quality
  let damage := a.nature.damagesException
  let subject := a.id
  [branch "ordinary-detrimental-deviation-ineffective-against-consumer" subject
      "Der Unternehmer kann sich nach § 327s Absatz 1 auf die konkrete nachteilige Abrede nicht berufen"
      [deviationId] (f.barsReliance false) (some a.event.atTime),
   branch "ordinary-agreement-after-qualifying-complaint" subject
      "Die zeitliche Ausnahme des § 327s Absatz 1 für diese nach der einschlägigen Beanstandung getroffene Vereinbarung ist belegt"
      [afterComplaintId] (.all [adm, .deny damage, .deny a.subject.aboutChange, f.afterRelevantComplaint]) (some a.event.atTime),
   branch "detrimental-change-agreement-ineffective-against-consumer" subject
      "Der Unternehmer kann sich nach § 327s Absatz 2 auf die nachteilige Abrede zur konkreten Änderung nicht berufen"
      [changeDeviationId] (f.barsReliance true) (some a.event.atTime),
   branch "change-agreement-after-qualifying-information" subject
      "Die zeitliche Ausnahme des § 327s Absatz 2 ist für die belegt spätere Abrede zur informierten Änderung erfüllt"
      [afterInformationId] (.all [adm, .deny damage, a.subject.aboutChange, f.afterChangeInformation]) (some a.event.atTime),
   branch "damages-deviation-exempt-from-327s-one-and-two" subject
      "§ 327s Absätze 1 und 2 sind auf den Ausschluss oder die Beschränkung dieses Schadensersatzanspruchs nicht anzuwenden"
      [compensationExceptionId] (.all [adm, damage]),
   branch "specific-feature-deviation-remains-under-section-327h" subject
      "Die besondere Zulässigkeit dieser Beschaffenheitsabweichung wird eigenständig nach § 327h bestimmt"
      [specialConformityDeviationId] f.featurePermitted (some a.event.atTime),
   branch "rule-applies-despite-circumvention" (f.circumvention.elim subject (·.id))
      "Die konkret bezeichnete Vorschrift bleibt bei der festgestellten anderweitigen Gestaltung anwendbar"
      [antiAvoidanceId] (match f.circumvention with
        | some design => design.applies f.quality
        | none => unresolved antiAvoidanceId "Konkrete Gestaltung zur Umgehung einer Vorschrift des Untertitels")]

def state (findings : List (Branch String)) (id : String) : Option Evidence :=
  (findings.find? (·.id == id)).map fun b =>
    if b.supported then .yes else if b.guard.established false then .no else
    if b.guard.gaps.any (fun p => p.evidence == .disputed) then .disputed else .unknown

theorem foreign_deadline_neither_allows_nor_bars (d : ChangeDeadline) (a : Amendment) (s : StartingEvent)
    (t : Tick) (wrongChange : (d.change == a.id) = false) :
    (d.includes a s t).established = false ∧ (d.includes a s t).established false = false := by
  simp [ChangeDeadline.includes, wrongChange, unresolved, premise, Guard.fact, Guard.established]


namespace Examples

private def noEvent : Record α := ⟨none, .yes⟩
private def recorded (a : α) : Record α := ⟨some a, .yes⟩
private def occurred (label : String) (t : Tick) : Occurrence := ⟨label, t, .yes⟩
private def consumer := "Karin"
private def trader := "Atelier F"
private def unit : UnitRef := ⟨"Vertrag-Fotos", "Fotoablage", "Betreiberleistung", none⟩
private def requirement := DigitalProductConformity.Requirement.ordinaryUse
private def context : SupplyContext := {
  contract := {
    id := unit.contract, customer := consumer, business := trader, atTime := 1, concluded := .yes, otherwiseEffective := .yes,
    customerStatus := .given .yes, businessStatus := .given .yes, normApplicable := .yes },
  asOf := 50, product := {
    id := unit.product, kind := .service { enablesStorage := .yes }, objectOfPromisedSupplyByTrader := .yes,
    carrier := .noPhysicalCarrier }, price := .monetary, transition := .contractFrom2022, linked := .independent,
  exceptions := {
    telecommunications := .notTelecom, treatmentUnder630a := .no, gambling := { gamblingService := .no }, financialService := .no,
    software := { provisionOfSoftware := .no }, publicEvent := { toThePublic := .no }, informationWithinReferencedIwg := .no } }
private def quality : Quality := {
  context, duty := { ref := unit, specificallyOwed := .yes }, mode := .continuous ⟨8, 95⟩ .yes }
private def before2022 (q : Quality) : Quality := {
  q with context := { q.context with transition := .earlierContract .yes } }
private def qualityAt (q : Quality) (asOf : Tick) : Quality := { q with context := { q.context with asOf } }
private def notice (label : String) (t : Tick) : ConsumerNotice := ⟨occurred label t, unit, consumer, trader, .yes⟩
private def rightsAction : PrivacyAct := {
  event := occurred "Datenerlaubnis widerrufen" 20, unit, consumer, kind := .withdrawalOfConsent,
  concernsThisContractAndProcessing := .yes, legallyClassified := .yes, ownPreviousConsent := .yes,
  objectionTargetsThisConsumersPersonalData := .yes, legallyLimitsFurtherProcessing := .yes }
private def balance : PrivacyBalance := {
  event := occurred "Konkrete Abwägung abgeschlossen" 22, unit, action := rightsAction.event.name,
  permissibleExtent := .limited "Verbleibende Verarbeitung zur Abrechnung belegter Vorschriften", assessedContinuedLawfulness := .yes,
  untilOrdinaryEnd := .agreedEnd 95, legallyDecisiveEnd := .yes, balancesBothParties := .yes, continuationUnreasonable := .yes }
private def plannedClaim : PrivacyClaim :=
  ⟨"Vom Datenentzug getragener Ersatz", unit, trader, consumer, rightsAction.event.name, .damages, .yes⟩
private def privacy : PrivacyFacts := ⟨quality, rightsAction, noEvent, recorded balance, noEvent, some plannedClaim⟩
private def privacyAlt := { privacy with quality := before2022 privacy.quality }
private def privacyObjection : PrivacyFacts := { privacy with act := { rightsAction with
  kind := .objectionToFurtherProcessing, ownPreviousConsent := .no } }
private def privacyRightOnly : PrivacyFacts := { privacy with act := { rightsAction with
  kind := .dataSubjectRight "Berichtigung", legallyLimitsFurtherProcessing := .no } }
private def noOwnConsent : PrivacyFacts := { privacy with act := { rightsAction with ownPreviousConsent := .no } }
private def openPrivacyAct : PrivacyFacts := { privacy with act := { rightsAction with kind := .unknown } }
private def oneSupply : PrivacyFacts := { privacy with quality := { quality with mode := .atPoint .unknown } }
private def availabilityElsewhere : PrivacyFacts := { privacy with balance := recorded { balance with permissibleExtent := .unchanged } }
private def balanceOpen : PrivacyFacts := { privacy with balance := recorded { balance with continuationUnreasonable := .unknown } }
private def noBilateralBalance : PrivacyFacts := { privacy with balance := recorded { balance with balancesBothParties := .no } }
private def withoutCausalClaim : PrivacyFacts := { privacy with claim := some { plannedClaim with claimBecauseProcessingWasRestricted := .no } }
private def mundaneClaim : PrivacyFacts := { privacy with claim := some { plannedClaim with nature := .ordinaryUnrelatedCharge } }
private def wrongClaim : PrivacyFacts := { privacy with claim := some { plannedClaim with action := "Andere Ausübung" } }
private def endedPrivacyNotice (t : Tick) : PrivacyTermination :=
  ⟨occurred "Kündigung aus Datenschutzanlass" t, unit, trader, consumer, rightsAction.event.name, .yes, .yes, .yes⟩
private def endedPrivacy : PrivacyFacts := { privacy with termination := recorded (endedPrivacyNotice 26) }
private def prematurePrivacyExit : PrivacyFacts := { privacy with termination := recorded (endedPrivacyNotice 21) }
private def seriesUnit : UnitRef := { unit with series := some "Albenreihe" }
private def series : SeriesSupply := ⟨seriesUnit, "Albenreihe", [unit.item, "Folgebereitstellung"], .yes⟩
private def seriesPrivacy : PrivacyFacts := {
  oneSupply with
  quality := { oneSupply.quality with duty := { oneSupply.quality.duty with ref := seriesUnit } }
  act := { rightsAction with unit := seriesUnit }
  balance := recorded { balance with unit := seriesUnit, untilOrdinaryEnd := .statutoryOrdinaryNoticeEnd 90 }
  series := recorded series
  claim := none }
private def seriesOnlyOne : PrivacyFacts := { seriesPrivacy with series := recorded { series with itemIds := [unit.item, unit.item] } }

private def edit : Amendment := {
  id := "Editor-Auslieferung", unit, event := occurred "Neue Editor-Version aktiv" 30, byTrader := trader,
  originalVersion := "Editor 1", changedVersion := "Editor 2", unilaterallyChangesThisSupply := .yes, beyondContinuingConformity := .yes,
  causesAdditionalConsumerCost := .no, limitsAccess := .no, limitsUsability := .yes, onlyMinorImpact := .no }
private def authority : ChangeAuthority := ⟨unit, edit.id, "Nr. 8 der wirksamen Vertragsabrede", .yes, .yes, .yes, .yes⟩
private def goodMedium : Form.DeclarationFacts := {
  declarationOnMedium := .yes, personallyAddressed := .yes, sufficientlyAccessibleRetention := .yes, unchangedReproduction := .yes }
private def earlyInfo : Disclosure := {
  receipt := occurred "Vorherige Änderungserläuterung" 18, unit, change := edit.id, sender := trader, recipient := consumer,
  rightRecipientReceived := .yes, clearAndUnderstandable := .yes, correctlyDescribesFeatures := .yes,
  statesThatChangesEffectiveDate := .yes, explainsTerminationRight := .yes, explainsRetentionOption := .yes,
  medium := goodMedium, reasonableAdvanceTime := .yes, firstLegallySuitableDisclosureEstablished := .yes }
private def modificationStart : StartingEvent := ⟨.modification, edit.event.name, 30⟩
private def deadline : ChangeDeadline := ⟨unit, edit.id, modificationStart, 60, .yes⟩
private def change : ChangeFacts := ⟨quality, edit, noEvent, recorded authority, recorded earlyInfo, noEvent, some deadline, noEvent, noEvent⟩
private def withInfo (d : Disclosure) : ChangeFacts := { change with disclosure := recorded d }
private def withEdit (a : Amendment) : ChangeFacts := { change with change := a }
private def oldContract : ChangeFacts := { change with quality := before2022 change.quality }
private def requiredUpdate : ChangeFacts := withEdit { edit with beyondContinuingConformity := .no }
private def negotiatedNewTerms : ChangeFacts := withEdit { edit with unilaterallyChangesThisSupply := .no }
private def noContinuedScope : ChangeFacts := { change with quality := { quality with mode := .atPoint .unknown } }
private def addedCost : ChangeFacts := withEdit { edit with causesAdditionalConsumerCost := .yes }
private def noGoodReason : ChangeFacts := { change with authority := recorded { authority with actualReasonIsTheContractualOne := .no } }
private def wrongChangeClause : ChangeFacts := { change with authority := recorded { authority with change := "Anderer Eingriff" } }
private def noticeWithoutRights : ChangeFacts := withInfo { earlyInfo with explainsTerminationRight := .no }
private def unstableMedium : ChangeFacts := withInfo { earlyInfo with medium := { goodMedium with unchangedReproduction := .no } }
private def noticeToAnother := withInfo { earlyInfo with recipient := "Nachbar" }
private def noticeFirstOpen := withInfo { earlyInfo with firstLegallySuitableDisclosureEstablished := .unknown }
private def noticeAbsent : ChangeFacts := { change with disclosure := noEvent, deadline := none }
private def noticeOpen : ChangeFacts := { change with disclosure := {}, deadline := none }
private def lateInfo : Disclosure := { earlyInfo with receipt := occurred "Später zugegangene Änderungserläuterung" 35, reasonableAdvanceTime := .no }
private def lateStart : StartingEvent := ⟨.information, lateInfo.receipt.name, lateInfo.receipt.atTime⟩
private def laterNotice : ChangeFacts := { (withInfo lateInfo) with deadline := some { deadline with start := lateStart, lastAllowed := 65 } }
private def slight : ChangeFacts := { (withEdit { edit with onlyMinorImpact := .yes }) with disclosure := recorded {
  earlyInfo with receipt := occurred "Zeitgleiche verständliche Information" 30, medium := {} } }
private def harmless : ChangeFacts := { (withEdit { edit with limitsUsability := .no, onlyMinorImpact := .unknown }) with disclosure := recorded {
  earlyInfo with receipt := occurred "Mit der Änderung informiert" 30, medium := {} } }
private def materialityOpen : ChangeFacts := withEdit { edit with onlyMinorImpact := .unknown }
private def priorMediumOpen : ChangeFacts := withInfo { earlyInfo with reasonableAdvanceTime := .unknown }
private def retained : RetainedVersion := ⟨unit, edit.id, edit.originalVersion, 50, .yes, .yes, .yes⟩
private def retention (version : RetainedVersion) : ChangeFacts := { change with originalRemains := recorded version }
private def preserved := retention retained
private def accessButNotUse := retention { retained with continuouslyUsable := .no }
private def preservedExpensive := retention { retained with noAddedCost := .no }
private def preservedDifferentVersion := retention { retained with version := "Editor 0" }
private def preservedOpen := retention { retained with continuouslyAccessible := .unknown }
private def afterPeriod (time : Tick) : ChangeFacts := { change with quality := qualityAt change.quality time }
private def wrongDeadline : ChangeFacts := { change with deadline := some { deadline with change := "Änderung eines anderen Vertrags", lastAllowed := 31 } }
private def parties : DeclarationParties := ⟨[consumer], [trader], .yes, .yes, .no⟩
private def endingAt (t : Tick) : ConsumerEnding := ⟨notice "Ausdrückliche Vertragsbeendigung" t, edit.id, .yes, parties⟩
private def withEnding (f : ChangeFacts) (ending : ConsumerEnding) : ChangeFacts := { f with ending := recorded ending }
private def properlyEnded := withEnding change (endingAt 42)
private def endedBeforeChange := withEnding change (endingAt 28)
private def endingToWrongOne := withEnding change { (endingAt 42) with notice := { (endingAt 42).notice with toParty := "Auskunft X" } }
private def alreadyEnded : ChangeFacts := { properlyEnded with independentEnding := recorded ⟨unit, occurred "Schon anderweitig beendet" 38, .yes⟩ }
private def endingLacksParticipant := withEnding change { (endingAt 42) with requiredParticipants := { parties with allConsumersExercise := .no } }
private def endedWithInformationMissing := withEnding noticeAbsent (endingAt 42)
private def laterNoticeButEarlierExit := withEnding laterNotice (endingAt 32)
private def telecomPackage (service : TelecomService) : TelecomPackage := {
  id := "Verbraucher-Dienstepaket M", unit, offeredToConsumers := .yes, qualifiesServicePackageUnder66 := .yes,
  parts := [⟨"Separater Kommunikationsdienst", "Verbraucher-Dienstepaket M", service, .yes⟩], partsReviewed := .yes }
private def withTelecom (b : TelecomPackage) : ChangeFacts := { change with telecomPackages := recorded b }
private def internetPackage := withTelecom (telecomPackage .internetAccess)
private def publicNumberPackage := withTelecom (telecomPackage (.numberBasedInterpersonal .yes))
private def privateNumberPackage := withTelecom (telecomPackage (.numberBasedInterpersonal .no))
private def independentNumberPackage := withTelecom (telecomPackage .numberIndependentInterpersonal)
private def foreignTelecomPackage := withTelecom { (telecomPackage .internetAccess) with parts := [⟨"Internetzugang", "Anderes Paket", .internetAccess, .yes⟩] }
private def uncertainTelecomPackage := withTelecom { (telecomPackage .internetAccess) with partsReviewed := .unknown, parts := [] }

private def agreement : Agreement := {
  id := "Abrede über Mängelrechte", event := occurred "Abrede über Mängelrechte" 23, unit, consumer, trader,
  protectedRule := .remedies, citation := "§ 327l", subject := .ordinary, nature := .otherDeviation, featureClassificationComplete := .yes,
  madeBetweenTheContractParties := .yes, deviatesFromApplicableRule := .yes, detrimentalToConsumer := .yes }
private def deviation : DeviationFacts := ⟨quality, agreement, noEvent, none, noEvent, none⟩
private def deviationOld := { deviation with quality := before2022 quality }
private def complaintAt (t : Tick) (kind : ComplaintTopic) : Complaint := ⟨notice "Einschlägige Beanstandung" t, kind, .yes⟩
private def defectComplaint := { deviation with complaints := recorded (complaintAt 18 .defect) }
private def omissionComplaint := { deviation with complaints := recorded (complaintAt 18 .omission) }
private def earlierAbrede := { deviation with complaints := recorded (complaintAt 24 .defect) }
private def uncertainAbrede := { deviation with complaints := recorded (complaintAt 23 .defect) }
private def confirmedOrder := { uncertainAbrede with agreement := { agreement with laterIfSameTick := .yes } }
private def unrelatedComplaint := { deviation with complaints := recorded { (complaintAt 18 .defect) with relevantToThisDeviation := .no } }
private def changeAbrede : Agreement := { agreement with subject := .productChange edit.id, protectedRule := .change, citation := "§ 327r Absatz 3" }
private def changeDeviation : DeviationFacts := { deviation with agreement := changeAbrede, changeFacts := some change }
private def noChangeDisclosure := { changeDeviation with changeFacts := some noticeAbsent, complaints := recorded (complaintAt 18 .defect) }
private def lateChangeDisclosure := { changeDeviation with changeFacts := some laterNotice }
private def wrongChangeDisclosure := { changeDeviation with changeFacts := some (withInfo { earlyInfo with change := "Andere Änderung" }) }
private def deficientChangeDisclosure := { changeDeviation with changeFacts := some noticeWithoutRights }
private def afterSuitableLateChangeDisclosure := { lateChangeDisclosure with agreement := { changeAbrede with event := occurred "Abrede über Änderung" 38 } }
private def unknownDamageScope := { deviation with agreement := { agreement with nature := .unknown } }
private def damagesLimit := { deviation with agreement := { agreement with nature := .limitationOfDamages } }
private def damagesExclusion := { changeDeviation with agreement := { changeAbrede with nature := .exclusionOfDamages } }
private def relativeCircumvention : Circumvention := ⟨"Umetikettierte Nebenabrede", unit, .remedies, "§ 327l", .yes, .yes⟩
private def circumventOnly := { damagesLimit with circumvention := some relativeCircumvention }
private def unrelatedCircumvention := { deviation with circumvention := some { relativeCircumvention with protectedRule := .otherLaw } }
private def agreedFeature : Agreement := {
  agreement with
  event := occurred "Gesonderte Merkmalabrede" 1
  protectedRule := .conformity
  citation := "§ 327e Absatz 3"
  feature := some ⟨requirement, "Export nur als Text"⟩ }
private def featureRecord : DigitalProductConformity.FeatureNotice := {
  notice := occurred "Besonderer Hinweis an Verbraucherin" 0,
  consumerDeclaration := occurred "Verbraucherin erklärt Vertragsschluss" 1, agreement := agreedFeature.event,
  unit, requirement, feature := "Export nur als Text", specificallyInformedOfNamedDeviation := .yes,
  agreedAsPartOfThisContract := .yes, agreedExpressly := .yes, separatelyAgreed := .yes }
private def featureDeviation : DeviationFacts := { deviation with agreement := agreedFeature, featureAgreement := recorded featureRecord }
private def wronglyMatchedFeature := { featureDeviation with featureAgreement := recorded { featureRecord with feature := "Vorschaubild nur klein" } }
private def featureCannotPermitUnrelatedChange : DeviationFacts := {
  featureDeviation with
  agreement := { agreedFeature with subject := .productChange edit.id, protectedRule := .change }
  changeFacts := some noticeAbsent }
private def inseparateFeature := { featureDeviation with featureAgreement := recorded { featureRecord with separatelyAgreed := .no } }

private def qstatus (f : PrivacyFacts) := state f.rules
private def rstatus (f : ChangeFacts) := state f.rules
private def sstatus (f : DeviationFacts) := state f.rules
private def dateOf (findings : List (Branch String)) (id : String) : Option Tick :=
  (findings.find? (·.id == id)).bind Branch.eventAt

set_option maxRecDepth 4096
set_option maxHeartbeats 6000000

theorem privacy_act_and_contract_validity_remain_distinct :
    qstatus privacy "privacy-act-preserves-contract-validity" = some .yes ∧
    qstatus privacyRightOnly "privacy-act-preserves-contract-validity" = some .yes ∧
    qstatus privacyRightOnly "trader-may-terminate-without-notice" = some .no ∧
    qstatus endedPrivacy "privacy-act-preserves-contract-validity" = some .yes ∧
    qstatus endedPrivacy "trader-privacy-termination-effective" = some .yes ∧
    qstatus endedPrivacy "trader-may-terminate-without-notice" = some .no := by decide

theorem consent_withdrawal_and_objection_are_distinct :
    qstatus privacy "qualified-withdrawal-of-consent" = some .yes ∧
    qstatus privacyObjection "qualified-objection-to-processing" = some .yes ∧
    qstatus privacyObjection "trader-may-terminate-without-notice" = some .yes ∧
    qstatus noOwnConsent "trader-may-terminate-without-notice" = some .no ∧
    qstatus openPrivacyAct "qualified-withdrawal-of-consent" = some .unknown := by decide

theorem existing_contract_and_recurring_obligations_matter :
    qstatus privacyAlt "trader-may-terminate-without-notice" = some .yes ∧
    qstatus privacy "privacy-exit-recurring-contract" = some .yes ∧
    qstatus oneSupply "privacy-exit-recurring-contract" = some .no ∧
    qstatus oneSupply "trader-may-terminate-without-notice" = some .no ∧
    qstatus seriesPrivacy "privacy-exit-recurring-contract" = some .yes ∧
    qstatus seriesOnlyOne "privacy-exit-recurring-contract" = some .no := by decide

theorem privacy_termination_relies_on_balance_and_time :
    qstatus privacy "trader-may-terminate-without-notice" = some .yes ∧
    qstatus availabilityElsewhere "trader-may-terminate-without-notice" = some .no ∧
    qstatus noBilateralBalance "trader-may-terminate-without-notice" = some .no ∧
    qstatus balanceOpen "trader-may-terminate-without-notice" = some .unknown ∧
    qstatus prematurePrivacyExit "trader-privacy-termination-effective" = some .no ∧
    dateOf endedPrivacy.rules "trader-privacy-termination-effective" = some 26 := by decide

theorem only_related_replacement_claim_is_excluded :
    qstatus privacy "privacy-caused-replacement-claim-excluded" = some .yes ∧
    qstatus withoutCausalClaim "privacy-caused-replacement-claim-excluded" = some .no ∧
    qstatus mundaneClaim "privacy-caused-replacement-claim-excluded" = some .no ∧
    qstatus wrongClaim "privacy-caused-replacement-claim-excluded" = some .no := by decide

theorem amendment_requires_new_contract_date_and_extra_continuous_change :
    rstatus change "section-327r-ongoing-change-in-scope" = some .yes ∧
    rstatus oldContract "section-327r-ongoing-change-in-scope" = some .no ∧
    rstatus requiredUpdate "section-327r-ongoing-change-in-scope" = some .no ∧
    rstatus noContinuedScope "section-327r-ongoing-change-in-scope" = some .no ∧
    rstatus negotiatedNewTerms "section-327r-ongoing-change-in-scope" = some .no := by decide

theorem authorization_checks_clause_reason_cost_and_information :
    rstatus change "trader-authorized-to-change" = some .yes ∧
    rstatus addedCost "trader-authorized-to-change" = some .no ∧
    rstatus noGoodReason "trader-authorized-to-change" = some .no ∧
    rstatus wrongChangeClause "trader-authorized-to-change" = some .no ∧
    rstatus noticeToAnother "clear-change-notice" = some .no := by decide

theorem additional_disclosure_has_independent_form_contents_and_time :
    rstatus change "prior-durable-disclosure-required" = some .yes ∧
    rstatus change "prior-durable-disclosure-complies" = some .yes ∧
    rstatus change "disclosure-describes-features-and-time" = some .yes ∧
    rstatus change "disclosure-explains-consumer-rights" = some .yes ∧
    rstatus noticeWithoutRights "prior-durable-disclosure-complies" = some .no ∧
    rstatus unstableMedium "prior-durable-disclosure-complies" = some .no ∧
    rstatus priorMediumOpen "prior-durable-disclosure-complies" = some .unknown ∧
    rstatus laterNotice "prior-durable-disclosure-complies" = some .no := by decide

theorem minor_and_neutral_changes_use_the_basic_notice_path :
    rstatus slight "minor-impact-exempts-advance-notice" = some .yes ∧
    rstatus slight "trader-authorized-to-change" = some .yes ∧
    rstatus slight "minor-impact-bars-change-exit" = some .yes ∧
    rstatus slight "consumer-may-end-change-free-of-charge" = some .no ∧
    rstatus harmless "trader-authorized-to-change" = some .yes ∧
    rstatus harmless "prior-durable-disclosure-required" = some .no ∧
    rstatus materialityOpen "consumer-may-end-change-free-of-charge" = some .unknown := by decide

theorem termination_window_uses_the_later_qualifying_event :
    dateOf change.rules "change-period-starts-at-modification" = some 30 ∧
    dateOf laterNotice.rules "change-period-starts-at-information" = some 35 ∧
    rstatus (afterPeriod 60) "consumer-may-end-change-free-of-charge" = some .yes ∧
    rstatus (afterPeriod 61) "consumer-may-end-change-free-of-charge" = some .no ∧
    rstatus wrongDeadline "consumer-may-end-change-free-of-charge" = some .unknown ∧
    rstatus noticeFirstOpen "consumer-may-end-change-free-of-charge" = some .unknown := by decide

theorem deficient_notice_does_not_remove_the_termination_ground :
    rstatus noticeAbsent "trader-authorized-to-change" = some .no ∧
    rstatus noticeAbsent "consumer-may-end-change-free-of-charge" = some .yes ∧
    rstatus noticeAbsent "change-period-starts-at-information" = some .no ∧
    rstatus noticeOpen "consumer-may-end-change-free-of-charge" = some .unknown ∧
    rstatus laterNoticeButEarlierExit "consumer-effectively-ended-after-change" = some .yes ∧
    rstatus endedWithInformationMissing "sections-327o-and-327p-apply-to-change-exit" = some .yes := by decide

theorem only_the_same_unchanged_functional_free_version_bars_termination :
    rstatus preserved "unchanged-version-bars-change-exit" = some .yes ∧
    rstatus preserved "consumer-may-end-change-free-of-charge" = some .no ∧
    rstatus accessButNotUse "consumer-may-end-change-free-of-charge" = some .yes ∧
    rstatus preservedExpensive "consumer-may-end-change-free-of-charge" = some .yes ∧
    rstatus preservedDifferentVersion "consumer-may-end-change-free-of-charge" = some .yes ∧
    rstatus preservedOpen "consumer-may-end-change-free-of-charge" = some .unknown := by decide

theorem settlement_requires_actual_timely_ending_and_preserves_its_scope :
    rstatus properlyEnded "sections-327o-and-327p-apply-to-change-exit" = some .yes ∧
    (properlyEnded.settlement.map (·.unit) == some unit) = true ∧
    properlyEnded.settlement.map (·.modifiedAt) = some 30 ∧
    properlyEnded.settlement.map (·.effectiveTerminationAccess.atTime) = some 42 ∧
    rstatus properlyEnded "consumer-may-end-change-free-of-charge" = some .no ∧
    rstatus endedBeforeChange "sections-327o-and-327p-apply-to-change-exit" = some .no ∧
    rstatus endingToWrongOne "sections-327o-and-327p-apply-to-change-exit" = some .no ∧
    rstatus endingLacksParticipant "sections-327o-and-327p-apply-to-change-exit" = some .no ∧
    rstatus alreadyEnded "sections-327o-and-327p-apply-to-change-exit" = some .no := by decide

theorem telecom_exception_targets_only_the_linked_statutory_services :
    rstatus internetPackage "telecom-package-excludes-section-327r" = some .yes ∧
    rstatus internetPackage "consumer-may-end-change-free-of-charge" = some .no ∧
    rstatus publicNumberPackage "telecom-package-excludes-section-327r" = some .yes ∧
    rstatus privateNumberPackage "telecom-package-excludes-section-327r" = some .no ∧
    rstatus independentNumberPackage "trader-authorized-to-change" = some .yes ∧
    rstatus foreignTelecomPackage "telecom-package-excludes-section-327r" = some .no ∧
    rstatus uncertainTelecomPackage "section-327r-ongoing-change-in-scope" = some .unknown := by decide

theorem ordinary_exception_relates_to_proven_complaint_before_agreement :
    sstatus deviation "ordinary-detrimental-deviation-ineffective-against-consumer" = some .yes ∧
    sstatus deviationOld "ordinary-detrimental-deviation-ineffective-against-consumer" = some .yes ∧
    sstatus defectComplaint "ordinary-agreement-after-qualifying-complaint" = some .yes ∧
    sstatus omissionComplaint "ordinary-agreement-after-qualifying-complaint" = some .yes ∧
    sstatus earlierAbrede "ordinary-detrimental-deviation-ineffective-against-consumer" = some .yes ∧
    sstatus unrelatedComplaint "ordinary-detrimental-deviation-ineffective-against-consumer" = some .yes ∧
    sstatus uncertainAbrede "ordinary-agreement-after-qualifying-complaint" = some .unknown ∧
    sstatus confirmedOrder "ordinary-agreement-after-qualifying-complaint" = some .yes := by decide

theorem change_agreement_requires_information_about_that_change :
    sstatus changeDeviation "change-agreement-after-qualifying-information" = some .yes ∧
    sstatus noChangeDisclosure "detrimental-change-agreement-ineffective-against-consumer" = some .yes ∧
    sstatus lateChangeDisclosure "detrimental-change-agreement-ineffective-against-consumer" = some .yes ∧
    sstatus wrongChangeDisclosure "detrimental-change-agreement-ineffective-against-consumer" = some .yes ∧
    sstatus deficientChangeDisclosure "detrimental-change-agreement-ineffective-against-consumer" = some .yes ∧
    sstatus afterSuitableLateChangeDisclosure "change-agreement-after-qualifying-information" = some .yes := by decide

theorem damages_exception_does_not_displace_anti_circumvention :
    sstatus damagesLimit "damages-deviation-exempt-from-327s-one-and-two" = some .yes ∧
    sstatus damagesLimit "ordinary-detrimental-deviation-ineffective-against-consumer" = some .no ∧
    sstatus damagesExclusion "detrimental-change-agreement-ineffective-against-consumer" = some .no ∧
    sstatus unknownDamageScope "ordinary-detrimental-deviation-ineffective-against-consumer" = some .unknown ∧
    sstatus circumventOnly "rule-applies-despite-circumvention" = some .yes ∧
    sstatus unrelatedCircumvention "rule-applies-despite-circumvention" = some .no := by decide

theorem special_feature_exception_is_limited_to_its_subject :
    sstatus featureDeviation "specific-feature-deviation-remains-under-section-327h" = some .yes ∧
    sstatus featureDeviation "ordinary-detrimental-deviation-ineffective-against-consumer" = some .no ∧
    sstatus wronglyMatchedFeature "ordinary-detrimental-deviation-ineffective-against-consumer" = some .yes ∧
    sstatus inseparateFeature "specific-feature-deviation-remains-under-section-327h" = some .no ∧
    sstatus featureCannotPermitUnrelatedChange "detrimental-change-agreement-ineffective-against-consumer" = some .yes := by decide

private def qcase (suffix description : String) (f : PrivacyFacts) : PackageCase := {
  id := "DIGI-QS-" ++ suffix, description, findings := f.rules, asOf := some f.quality.context.asOf,
  issues := ["Datenschutzrechtliche Wirksamkeit, rechtlich maßgeblicher Verarbeitungsspielraum und Interessenabwägung werden für den konkreten Fall vorausgesetzt oder als offen dargestellt."] }
private def rcase (suffix description : String) (f : ChangeFacts) : PackageCase := {
  id := "DIGI-QS-" ++ suffix, description, findings := f.rules, asOf := some f.now,
  issues := ["Haftungs-, Erstattungs- und Inhaltsfolgen werden nach dem ausgewiesenen Abwicklungsauftrag gesondert beurteilt. Die Änderung, ihr Zugang und ihre kalendarischen Fristgrenzen werden als konkrete Ereignisse geprüft."] }
private def scase (suffix description : String) (f : DeviationFacts) : PackageCase := {
  id := "DIGI-QS-" ++ suffix, description, findings := f.rules, asOf := some f.quality.context.asOf,
  issues := ["Berufbarkeit der benannten Abrede und tatsächliche Umgehung sind jeweils eigenständige Prüfungsfragen. Eine eigenständige Inhaltskontrolle nach §§ 305–310 und eine allgemeine Wirksamkeitsprüfung sind gesondert erforderlich."] }

def cases : List PackageCase := [
  qcase "PRIVACY-WITHDRAWAL" "Verbraucherin widerruft t20 ihre Einwilligung in die Verarbeitung. Die festgestellte Begrenzung ist t22 in der Abwägung zum Dauervertrag berücksichtigt." privacy,
  qcase "PRIVACY-OLD-CONTRACT" "Der Vertrag wurde vor 2022 geschlossen. Die einschlägige fortlaufende Bereitstellung erfolgt ab 2022." privacyAlt,
  qcase "PRIVACY-OBJECTION" "Die Verbraucherin widerspricht einer weiteren rechtlich zugeordneten Verarbeitung ihrer personenbezogenen Daten. Sie hat ursprünglich keine Einwilligung erteilt." privacyObjection,
  qcase "PRIVACY-DATA-SUBJECT-RIGHT" "Verbraucherin übt nur ein Recht auf Berichtigung aus. Eine Auswirkung auf die erlaubte weitere Verarbeitung ist verneint." privacyRightOnly,
  qcase "PRIVACY-NO-OWN-CONSENT" "Bei der als Widerruf erklärten Handlung fehlt die vorherige Einwilligung gerade dieser Verbraucherin." noOwnConsent,
  qcase "PRIVACY-ACTION-OPEN" "Die Art der geschäftsbezogenen Datenschutzhandlung ist offen." openPrivacyAct,
  qcase "PRIVACY-ONE-SUPPLY" "Der Vertrag verpflichtet zu einer einzelnen digitalen Leistung. Eine Reihe ist ausgeschlossen." oneSupply,
  qcase "PRIVACY-SUPPLY-SERIES" "Zwei bestimmte Einzelbereitstellungen sind als Reihe vertraglich geschuldet. Der ansonsten maßgebliche gesetzliche Kündigungshorizont reicht bis t90." seriesPrivacy,
  qcase "PRIVACY-SERIES-DUPLICATE" "In der Liste der vermeintlichen Reihe ist nur dieselbe Pflicht zweimal aufgeführt." seriesOnlyOne,
  qcase "PRIVACY-PROCESSING-UNCHANGED" "Nach rechtlicher Prüfung ist ein behaupteter Nachteil durch Beschränkung widerlegt. Alle bisher relevanten Verarbeitungsmöglichkeiten bleiben im selben Umfang zulässig." availabilityElsewhere,
  qcase "PRIVACY-ONE-SIDED-BALANCE" "Die tatsächliche Abwägung berücksichtigt nur Interessen des Unternehmers." noBilateralBalance,
  qcase "PRIVACY-BALANCE-OPEN" "Die Zumutbarkeit nach Prüfung beider Interessen und des verbleibenden Verarbeitungsspielraums ist offen." balanceOpen,
  qcase "PRIVACY-TERMINATION" "Kündigung des Unternehmers geht nach Abwägung und Widerruf t26 wirksam zu. Der Widerruf allein berührt die Wirksamkeit weiterhin nicht." endedPrivacy,
  qcase "PRIVACY-TERMINATION-EARLY" "Rechtlich erhebliche Abwägung erstmals t22. Die beurteilte Kündigungserklärung ging t21 zu." prematurePrivacyExit,
  qcase "PRIVACY-CLAIM-UNRELATED" "Der bezeichnete Ersatzanspruch beruht nach der Fallakte auf einer anderen Ursache." withoutCausalClaim,
  qcase "PRIVACY-NORMAL-PRICE" "Der Unternehmer macht einen gewöhnlichen vereinbarten Preis unabhängig von der Datenschutzhandlung geltend." mundaneClaim,
  qcase "PRIVACY-WRONG-ACT" "Der bezeichnete Ersatzanspruch wird einer anderen Handlung zugeordnet." wrongClaim,
  rcase "CHANGE-REGULAR" "Dauerbereitstellung seit einem ab 2022 geschlossenen Vertrag. Änderungsabrede mit vorliegendem triftigem Grund. Dauerhafte Information t18. Änderung t30." change,
  rcase "CHANGE-OLD-CONTRACT" "Die Dauerbereitstellung erfolgt ab 2022 aufgrund eines vor dem Stichtag geschlossenen Verbrauchervertrags." oldContract,
  rcase "CHANGE-CONFORMITY-ONLY" "Die ausgewertete technische Maßnahme dient ausschließlich der geschuldeten Erhaltung der Vertragsmäßigkeit." requiredUpdate,
  rcase "CHANGE-NEW-NEGOTIATED-TERMS" "Beide Seiten handeln nach der Fallakte neue Bedingungen aus. Eine einseitige Änderung der laufenden Leistung liegt ausdrücklich nicht vor." negotiatedNewTerms,
  rcase "CHANGE-ONE-SUPPLY" "Die vermeintliche Änderung betrifft eine einzelne Bereitstellung." noContinuedScope,
  rcase "CHANGE-COST" "Gerade diese Änderung führt zu Zusatzkosten beim Verbraucher." addedCost,
  rcase "CHANGE-REASON-NOT-PRESENT" "Die wirksame Vertragsklausel nennt einen triftigen Grund. Dieser Grund liegt für die Änderung nicht vor." noGoodReason,
  rcase "CHANGE-OTHER-CLAUSE" "Die vorgelegte Änderungsbefugnis betrifft einen anderen Vorgang." wrongChangeClause,
  rcase "CHANGE-NOTICE-OTHER-RECIPIENT" "Information richtet sich an einen anderen Empfänger." noticeToAnother,
  rcase "CHANGE-NOTICE-RIGHTS-MISSING" "Änderungsinformation enthält Merkmale und Zeitpunkt, beschreibt aber das Beendigungsrecht nicht." noticeWithoutRights,
  rcase "CHANGE-MEDIUM-UNSTABLE" "Die konkrete Nachricht lässt sich auf dem Medium nicht unverändert wiedergeben." unstableMedium,
  rcase "CHANGE-ADVANCE-REASONABLENESS-OPEN" "Der Empfänger hat vorher verständliche Information auf dauerhaftem Datenträger erhalten. Angemessenheit der Vorabfrist bleibt offen." priorMediumOpen,
  rcase "CHANGE-NOTICE-AFTER-MODIFICATION" "Die inhaltlich geeignete Mitteilung geht erst t35 nach tatsächlicher Änderung t30 zu. Rechtzeitige Vorabunterrichtung ist verneint." laterNotice,
  rcase "CHANGE-NO-NOTICE" "Vollständig erfasste Akte ohne Änderungsinformation. Die reale Beeinträchtigung ist rechtlich mehr als unerheblich." noticeAbsent,
  rcase "CHANGE-NOTICE-OPEN" "Zum Zugang einer rechtlich passenden Änderungsinformation liegen offene Befunde vor." noticeOpen,
  rcase "CHANGE-NOTICE-FIRST-OPEN" "Es liegt eine geeignete Information vor. Es ist offen, ob eine frühere geeignete Information zuging." noticeFirstOpen,
  rcase "CHANGE-MINOR" "Unerhebliche Zugangs- oder Nutzungsbeeinträchtigung. Verständliche Information erfolgt zugleich mit der Änderung." slight,
  rcase "CHANGE-NEUTRAL" "Es fehlt jede Einschränkung von Zugriff oder Nutzbarkeit. Verständliche Information geht zeitgleich zu." harmless,
  rcase "CHANGE-IMPACT-OPEN" "Eine Beeinträchtigung ist belegt. Ihre Erheblichkeit bleibt offen." materialityOpen,
  rcase "CHANGE-LAST-DAY" "Bewertung erfolgt an der kalendarisch bestimmten letzten Zeitmarke t60." (afterPeriod 60),
  rcase "CHANGE-AFTER-DEADLINE" "Bewertung erfolgt t61 nach der letzten zulässigen Zeitmarke t60." (afterPeriod 61),
  rcase "CHANGE-FOREIGN-DEADLINE" "Vorgelegter Fristbeleg gehört zu einer anderen Änderung und kann für die beurteilte Änderung keine Grenze setzen." wrongDeadline,
  rcase "CHANGE-ORIGINAL-AVAILABLE" "Unveränderte Vorgängerversion bleibt der Verbraucherin seit der Änderung zugänglich, rechtlich nutzbar und ohne Mehrkosten." preserved,
  rcase "CHANGE-ORIGINAL-ACCESS-ONLY" "Ehemalige Version ist noch sichtbar. Funktionsnutzung ist gesperrt." accessButNotUse,
  rcase "CHANGE-ORIGINAL-COSTLY" "Die tatsächlich verfügbare und nutzbare ursprüngliche Version erfordert eine kostenpflichtige Zusatzbuchung." preservedExpensive,
  rcase "CHANGE-OTHER-LEGACY-VERSION" "Kostenfrei verfügbar wäre eine andere ältere Version, nicht die vor der Änderung verwendete Produktversion." preservedDifferentVersion,
  rcase "CHANGE-ORIGINAL-AVAILABILITY-OPEN" "Ob Zugriff auf die sonst nutzbare und kostenfrei belassene Vorgängerversion möglich bleibt, ist offen." preservedOpen,
  rcase "CHANGE-EFFECTIVE-ENDING" "Verbraucherin erklärt t42 wirksam die Beendigung wegen der konkreten Änderung. Eigenständiger Abwicklungsauftrag für diese Pflicht." properlyEnded,
  rcase "CHANGE-PREMATURE-ENDING" "Beendigungserklärung t28 vor Wirksamwerden der Änderung t30." endedBeforeChange,
  rcase "CHANGE-ENDING-OTHER-RECIPIENT" "Beendigungsentschluss wurde nur gegenüber einem anderen Empfänger erklärt." endingToWrongOne,
  rcase "CHANGE-ENDING-MISSING-PARTY" "Nicht alle nach § 351 erforderlichen Berechtigten haben ausgeübt." endingLacksParticipant,
  rcase "CHANGE-PREVIOUS-END" "Dieselbe Vertragsposition war schon t38 aufgrund eines anderen belegten Rechtsgrundes beendet. Die Erklärung nach § 327r geht t42 zu." alreadyEnded,
  rcase "CHANGE-ENDING-WITHOUT-NOTICE" "Verbraucherin beendet nach Eintritt einer materiellen Änderung t30. Ein Zugang geeigneter Information fehlt laut vollständiger Fallakte." endedWithInformationMissing,
  rcase "CHANGE-ENDING-BEFORE-LATE-NOTICE" "Beendigung t32 nach tatsächlicher Beeinträchtigung t30. Erst t35 folgt eine inhaltlich geeignete später erhaltene Information." laterNoticeButEarlierExit,
  rcase "CHANGE-TKG-INTERNET" "Ein anderer Bestandteil desselben qualifizierten Verbraucherpakets nach § 66 Absatz 1 TKG ist ein Internetzugangsdienst." internetPackage,
  rcase "CHANGE-TKG-PUBLIC-NUMBERED" "Das qualifizierte Paket umfasst einen anderen öffentlich zugänglichen nummerngebundenen interpersonellen Dienst." publicNumberPackage,
  rcase "CHANGE-TKG-PRIVATE-NUMBERED" "Nummerngebundener Dienst gehört zum Paket, ist aber ausdrücklich nicht öffentlich zugänglich." privateNumberPackage,
  rcase "CHANGE-TKG-NUMBER-INDEPENDENT" "Der andere Telefondienst ist nummernunabhängig." independentNumberPackage,
  rcase "CHANGE-TKG-OTHER-PACKAGE" "Der Internetzugang ist Bestandteil eines anderen Pakets." foreignTelecomPackage,
  rcase "CHANGE-TKG-OPEN" "Die möglichen anderen Elemente des Telekommunikationspakets sind noch nicht vollständig festgestellt." uncertainTelecomPackage,
  scase "TERMS-BAR" "Abweichung verkürzt die gesetzlichen Mängelrechte. Einschlägige vorherige Beanstandung fehlt in der vollständigen Akte." deviation,
  scase "TERMS-OLD-CONTRACT" "Abweichende Klausel in einem Altvertrag mit einschlägiger späterer Bereitstellung." deviationOld,
  scase "TERMS-AFTER-DEFECT" "Die einschlägige Mitteilung über einen Mangel geht t18 zu. Spätere Abrede t23." defectComplaint,
  scase "TERMS-AFTER-OMISSION" "Vor der nachteiligen Abrede hat die Verbraucherin die unterbliebene Bereitstellung in derselben Frage mitgeteilt." omissionComplaint,
  scase "TERMS-PRECEDES-COMPLAINT" "Die Beanstandung t24 geht erst nach der Abrede t23 zu." earlierAbrede,
  scase "TERMS-COMPLAINT-OTHER-ISSUE" "Der frühere Bericht beschreibt einen anderen Mangel außerhalb des Gegenstands der Abrede." unrelatedComplaint,
  scase "TERMS-SAME-TICK-OPEN" "Mitteilung und Abrede tragen dieselbe Zeitmarke. Die rechtlich maßgebliche Reihenfolge ist offen." uncertainAbrede,
  scase "TERMS-SAME-TICK-KNOWN" "Trotz gleicher Zeitmarke ist durch die Fallakte ausdrücklich festgestellt, dass die Abrede der Mitteilung nachfolgte." confirmedOrder,
  scase "TERMS-CHANGE-AFTER-NOTICE" "Die Abrede über eine Änderung t23 folgt der geeigneten Änderungserläuterung t18." changeDeviation,
  scase "TERMS-CHANGE-ONLY-DEFECT-NOTICE" "Eine frühere Mangelanzeige betrifft dieselbe Pflicht. Geeignete Information über die konkrete Änderung fehlt." noChangeDisclosure,
  scase "TERMS-CHANGE-PREVIOUS-AGREEMENT" "Änderungsabrede wird t23 getroffen. Geeignete Information geht erst t35 zu." lateChangeDisclosure,
  scase "TERMS-CHANGE-UNRELATED-NOTICE" "Die frühere Mitteilung gehört zu einem anderen Änderungsvorgang." wrongChangeDisclosure,
  scase "TERMS-CHANGE-DEFICIENT-NOTICE" "Die Information über die erhebliche Änderung enthält die gesetzlich erforderlichen Angaben über die Beendigungsrechte nicht." deficientChangeDisclosure,
  scase "TERMS-CHANGE-AFTER-LATE-NOTICE" "Vollständige Information geht erst t35 nach tatsächlicher Änderung t30 zu. Gesonderte Abrede nach Kenntnis t38." afterSuitableLateChangeDisclosure,
  scase "TERMS-DAMAGES-LIMITATION" "Die gewöhnliche Abrede beschränkt erkennbar nur die bezeichnete Schadensersatzposition." damagesLimit,
  scase "TERMS-DAMAGES-EXCLUSION" "Abrede zur Produktänderung schließt nur die konkrete Schadensersatzposition aus." damagesExclusion,
  scase "TERMS-DAMAGES-SCOPE-OPEN" "Ob die Abrede gerade Schadensersatz oder ein anderes Recht beschränkt, ist offen." unknownDamageScope,
  scase "TERMS-CIRCUMVENTION" "Eine gesonderte Gestaltung umgeht eine bestimmte Vorschrift des Untertitels. Die Sachakte enthält zusätzlich eine eigenständige Schadensersatzklausel." circumventOnly,
  scase "TERMS-CIRCUMVENTION-OTHER-LAW" "Die behauptete Umgehung betrifft eine Regel außerhalb des gesetzlichen Untertitels." unrelatedCircumvention,
  scase "TERMS-FEATURE-SECTION-327H" "Merkmal wurde vor der Verbrauchererklärung besonders offengelegt und später ausdrücklich und gesondert vereinbart." featureDeviation,
  scase "TERMS-FEATURE-WRONG-MERKMAL" "Besonderer Hinweis und gesonderte Einigung betreffen ein anderes Produktmerkmal." wronglyMatchedFeature,
  scase "TERMS-FEATURE-NOT-SEPARATE" "Individuelle gesonderte Vereinbarung über die von § 327h erfasste Abweichung fehlt." inseparateFeature,
  scase "TERMS-FEATURE-UNRELATED-CHANGE-RULE" "Ein passender § 327h-Merkmalshinweis wird zusätzlich für eine separate, von § 327r abweichende Abrede vorgebracht." featureCannotPermitUnrelatedChange]

end Examples

def package : Package :=
  ⟨"digital-product-changes", "Datenschutz, Produktänderung und Unabdingbarkeit nach §§ 327q–327s BGB", Examples.cases⟩

end GermanLegalLean.BGB.DigitalProductChanges
