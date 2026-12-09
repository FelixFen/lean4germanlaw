import GermanLegalLean.Statutes.BGB.PurchaseObligationsAndLegalDefects
import GermanLegalLean.Statutes.BGB.Deadlines

namespace GermanLegalLean.BGB.PurchaseProductConformity

open PurchaseObligationsAndLegalDefects (Sale)
open PerformanceBreach (Occurrence)

abbrev riskSource := "bgb.434.1.1.cumulative-requirements-at-risk-transfer"
abbrev subjectiveSource := "bgb.434.2.1.subjective-requirements"
abbrev agreedQualitySource := "bgb.434.2.1.1.agreed-quality"
abbrev contractedUseSource := "bgb.434.2.1.2.contracted-use"
abbrev agreedAttachmentsSource := "bgb.434.2.1.3.agreed-accessories-and-instructions"
abbrev agreedFeaturesSource := "bgb.434.2.2.agreed-quality-features"
abbrev objectiveSource := "bgb.434.3.1.objective-requirements-unless-validly-varied"
abbrev ordinaryUseSource := "bgb.434.3.1.1.ordinary-use"
abbrev usualQualitySource := "bgb.434.3.1.2.usual-and-expected-features"
abbrev typeSource := "bgb.434.3.1.2.a.nature-of-thing"
abbrev publicStatementSource := "bgb.434.3.1.2.b.public-statements-in-contract-chain"
abbrev sampleSource := "bgb.434.3.1.3.prior-sample-or-model"
abbrev expectedAttachmentsSource := "bgb.434.3.1.4.expected-accessories-and-instructions"
abbrev usualFeaturesSource := "bgb.434.3.2.usual-quality-features"
abbrev statementExceptionsSource := "bgb.434.3.3.exceptions-to-binding-statement"
abbrev sameRoleDeviationSource := "bgb.434.3.4.variant-usual-features-between-same-role-parties"
abbrev assemblySource := "bgb.434.4.1.assembly-requirements"
abbrev properAssemblySource := "bgb.434.4.1.1.proper-assembly"
abbrev independentAssemblySource := "bgb.434.4.1.2.improper-assembly-without-attribution"
abbrev otherThingSource := "bgb.434.5.1.wrong-thing-equivalence"
abbrev consumerNoticeSource := "bgb.476.1.2.1.prior-consumer-notice-of-named-deviation"
abbrev consumerAgreementSource := "bgb.476.1.2.2.express-and-separate-consumer-agreement"

inductive PurchaseSetting where
  | businessToBusiness | consumerToConsumer | consumerGoodsSale | other | unknown | disputed
  deriving Repr, BEq

structure Examination where
  sale : Sale
  conclusionDay : Option Deadlines.Date := none
  assignedToThisContractConclusion : Evidence := .unknown
  riskAt : Option Tick := none
  riskTransferEstablished : Evidence := .unknown
  pinnedWarrantiesApply : Evidence := .unknown
  setting : PurchaseSetting := .unknown
  deriving Repr

def Examination.onOrAfter (f : Examination) (year : Std.Time.Year.Offset) (month : Std.Time.Month.Ordinal)
    (day : Std.Time.Day.Ordinal) (source : String) : Guard := .all [
  .fact "Kalendertag ist rechtlich diesem Vertragsschluss zugeordnet" f.assignedToThisContractConclusion [source],
  match f.conclusionDay with
  | some date =>
      let cutoff := Std.Time.PlainDate.ofYearMonthDayClip year month day
      .check s!"Vertragsschluss am {Deadlines.dateText date} liegt am oder nach dem {Deadlines.dateText cutoff}"
        (compare cutoff date).isLE
  | none => .fact "Kalendertag des konkreten Vertragsschlusses" .unknown [source]]

def Examination.postTransition (f : Examination) : Guard := .all [
  f.onOrAfter 2022 1 1 riskSource, f.onOrAfter 2026 7 31 riskSource]

def Examination.scope (f : Examination) : Guard := .all [f.sale.scope riskSource,
  f.postTransition,
  .fact "Zeitlicher und sachlicher Anwendungsbereich dieser Sachmängelfassung für den geprüften Sachkauf"
    f.pinnedWarrantiesApply [riskSource],
  .fact "Gefahrübergang für den konkret bezeichneten Kaufgegenstand rechtlich festgestellt"
    f.riskTransferEstablished [riskSource],
  match f.riskAt with
  | some t => .check s!"Gefahrübergang t={t} zwischen Vertragsschluss und Bewertung"
      (f.sale.conclusion.atTime ≤ t && t ≤ f.sale.asOf)
  | none => .fact "Rechtlich maßgeblicher Zeitpunkt des Gefahrübergangs" .unknown [riskSource]]

structure AtRisk where
  saleId : String
  thing : String
  atTime : Tick
  deriving Repr, BEq

def AtRisk.scope (position : AtRisk) (f : Examination) : Guard :=
  match f.riskAt with
  | some t => .check "Beobachtung betrifft genau diesen Kaufgegenstand bei dessen Gefahrübergang"
      (position.saleId == f.sale.id && position.thing == f.sale.thing && position.atTime == t)
  | none => .fact "Zeitliche Zuordnung dieser Beobachtung zum Gefahrübergang" .unknown [riskSource]

inductive Requirement where
  | agreedKind | agreedQuantity | agreedQuality | agreedFunctionality | agreedCompatibility
  | agreedInteroperability | otherAgreedFeature | contractedUse | agreedAccessory | agreedInstruction
  | ordinaryUse | usualQuantity | usualQuality | durability | repairability | usualFunctionality
  | usualCompatibility | safety | otherUsualFeature | sampleOrModel | publicStatement | packing
  | expectedAccessory | expectedInstruction
  deriving Repr, BEq

def Requirement.source : Requirement → String
  | .agreedKind | .agreedQuantity | .agreedQuality | .agreedFunctionality | .agreedCompatibility
  | .agreedInteroperability | .otherAgreedFeature => agreedQualitySource
  | .contractedUse => contractedUseSource
  | .agreedAccessory | .agreedInstruction => agreedAttachmentsSource
  | .ordinaryUse => ordinaryUseSource
  | .usualQuantity | .usualQuality | .durability | .repairability | .usualFunctionality
  | .usualCompatibility | .safety | .otherUsualFeature => usualQualitySource
  | .sampleOrModel => sampleSource
  | .publicStatement => publicStatementSource
  | .packing | .expectedAccessory | .expectedInstruction => expectedAttachmentsSource

def Requirement.detail (kind : Requirement) : List String :=
  if kind.source == agreedQualitySource then [agreedFeaturesSource]
  else if kind.source == usualQualitySource then [typeSource, usualFeaturesSource]
  else []

def Requirement.description : Requirement → String
  | .agreedKind => "vereinbarte Art"
  | .agreedQuantity => "vereinbarte Menge"
  | .agreedQuality => "vereinbarte Qualität"
  | .agreedFunctionality => "vereinbarte Funktionalität"
  | .agreedCompatibility => "vereinbarte Kompatibilität"
  | .agreedInteroperability => "vereinbarte Interoperabilität"
  | .otherAgreedFeature => "sonstiges vereinbartes Merkmal"
  | .contractedUse => "nach dem Vertrag vorausgesetzte Verwendung"
  | .agreedAccessory => "vereinbartes Zubehör"
  | .agreedInstruction => "vereinbarte Anleitung"
  | .ordinaryUse => "gewöhnliche Verwendung"
  | .usualQuantity => "übliche und zu erwartende Menge"
  | .usualQuality => "übliche und zu erwartende Qualität"
  | .durability => "übliche und zu erwartende Haltbarkeit im Zeitpunkt der Gefahrtragung"
  | .repairability => "übliche und zu erwartende Reparierbarkeit"
  | .usualFunctionality => "übliche und zu erwartende Funktionalität"
  | .usualCompatibility => "übliche und zu erwartende Kompatibilität"
  | .safety => "übliche und zu erwartende Sicherheit"
  | .otherUsualFeature => "weiteres übliches und zu erwartendes Merkmal"
  | .sampleOrModel => "Beschaffenheit der vorherigen Probe oder des vorherigen Musters"
  | .publicStatement => "berechtigte Erwartung aus qualifizierter öffentlicher Äußerung"
  | .packing => "erwartbare Verpackung"
  | .expectedAccessory => "erwartbares Zubehör"
  | .expectedInstruction => "erwartbare Montage-, Installations- oder sonstige Anleitung"

def Requirement.subjective (k : Requirement) : Bool :=
  [agreedQualitySource, contractedUseSource, agreedAttachmentsSource].contains k.source

def Requirement.usualFeature (k : Requirement) : Bool := k.source == usualQualitySource

def Examination.featureApplicable (f : Examination) (kind : Requirement) : Guard :=
  if kind != .repairability then .top else match f.setting with
  | .businessToBusiness => f.onOrAfter 2028 1 1 usualFeaturesSource
  | .unknown => .fact "Einordnung als Kauf zwischen Unternehmern für den Übergang zur Reparierbarkeitsregel"
      .unknown [usualFeaturesSource]
  | .disputed => .fact "Einordnung als Kauf zwischen Unternehmern für den Übergang zur Reparierbarkeitsregel"
      .disputed [usualFeaturesSource]
  | _ => .top

structure Attribute where
  id : String
  kind : Requirement
  observation : AtRisk
  applicable : Evidence := .unknown
  metAtRisk : Evidence := .unknown
  deriving Repr

structure TermNotice where
  event : Occurrence
  saleId : String
  feature : String
  informedBuyer : String
  particularlyInformedAboutSpecificDeviation : Evidence := .unknown
  deriving Repr

structure Deviation where
  id : String
  saleId : String
  thing : String
  targetsFeature : String
  targetKind : Requirement
  agreedAsPartOfContract : Evidence := .unknown
  validOnOtherGrounds : Evidence := .unknown
  agreedBeforeDefectReported : Evidence := .unknown
  declarationOfConsumer : Option Occurrence := none
  notice : Option TermNotice := none
  expresslyAgreed : Evidence := .unknown
  separatelyAgreed : Evidence := .unknown
  suppliedWithinAgreement : Evidence := .unknown
  deriving Repr

def Deviation.noticeGiven (f : Deviation) (c : Examination) : Guard := .all [
  match f.notice, f.declarationOfConsumer with
  | some notice, some declaration => .all [
      .check "Hinweis, Merkmal und Adressat stimmen mit dieser Abrede und diesem Kauf überein"
        (notice.saleId == c.sale.id && notice.feature == f.targetsFeature && notice.informedBuyer == c.sale.buyer),
      notice.event.observed c.sale.asOf "Besonderer Hinweis" [consumerNoticeSource],
      declaration.observed c.sale.asOf "Vertragserklärung des Verbrauchers" [consumerNoticeSource],
      .check "Hinweis ging der Vertragserklärung des Verbrauchers voraus"
        (notice.event.atTime < declaration.atTime && declaration.atTime ≤ c.sale.conclusion.atTime),
      .fact "Der Verbraucher wurde eigens auf die Abweichung genau dieses Merkmals hingewiesen"
        notice.particularlyInformedAboutSpecificDeviation [consumerNoticeSource]]
  | _, _ => .fact "Besonderer Hinweis und Reihenfolge zur Vertragserklärung werden noch geprüft"
      .unknown [consumerNoticeSource]]

def Deviation.inScope (f : Deviation) (c : Examination) (feature : String) (kind : Requirement) : Guard :=
  .check "Abweichung betrifft die konkrete objektive Anforderung, den Kaufgegenstand und denselben Vertrag"
    (!f.id.isEmpty && !feature.isEmpty && !kind.subjective && f.targetsFeature == feature && f.targetKind == kind &&
      f.saleId == c.sale.id && f.thing == c.sale.thing)

def Deviation.valid (f : Deviation) (c : Examination) (feature : String) (kind : Requirement) : Guard := .all [
  f.inScope c feature kind, c.featureApplicable kind,
  .fact "Abweichung ist gerade in diesem Vertrag vereinbart" f.agreedAsPartOfContract [objectiveSource],
  .fact "Sonstige rechtliche Anforderungen an diese Abrede sind erfüllt" f.validOnOtherGrounds [objectiveSource],
  match c.setting with
  | .consumerGoodsSale => .all [f.noticeGiven c,
      .fact "Vertragliche Vereinbarung wurde vor der konkreten Mängelmitteilung getroffen"
        f.agreedBeforeDefectReported [consumerAgreementSource],
      .fact "Abweichung ist ausdrücklich vereinbart" f.expresslyAgreed [consumerAgreementSource],
      .fact "Abweichung ist gesondert vereinbart" f.separatelyAgreed [consumerAgreementSource]]
  | .unknown => .fact "Rollen und Anwendungsbereich des Verbrauchsgüterkaufs" .unknown [objectiveSource]
  | .disputed => .fact "Rollen und Anwendungsbereich des Verbrauchsgüterkaufs" .disputed [objectiveSource]
  | _ => .top]

def Deviation.sameRole (f : Deviation) (c : Examination) : Guard := .all [
  .check "Abrede schließt eine Art der üblichen Beschaffenheit aus" f.targetKind.usualFeature,
  match c.setting with
  | .businessToBusiness | .consumerToConsumer => .top
  | .unknown => .fact "Beide Vertragspartner handeln jeweils als Unternehmer oder jeweils als Verbraucher"
      .unknown [sameRoleDeviationSource]
  | .disputed => .fact "Rollen der Vertragspartner sind streitig" .disputed [sameRoleDeviationSource]
  | _ => .bottom,
  f.valid c f.targetsFeature f.targetKind]

inductive StatementSpeaker where
  | seller | chainMember (person : String) | commissioned (person principal : String) (inChainAndAuthorized : Evidence)
  | other | unknown | disputed
  deriving Repr

def StatementSpeaker.qualification : StatementSpeaker → Guard
  | .seller => .fact "Äußerung stammt vom Verkäufer" .yes [publicStatementSource]
  | .chainMember p => .check "Äußernde Person ist als Glied der Vertragskette bezeichnet" (!p.isEmpty)
  | .commissioned p principal e => .all [.check "Äußernde und beauftragende Person bezeichnet"
      (!p.isEmpty && !principal.isEmpty && p != principal),
      .fact "Person handelte im Auftrag des Verkäufers oder eines Kettenglieds" e [publicStatementSource]]
  | .other => .bottom
  | .unknown => .fact "Einordnung der äußernden Person in die Vertragskette und Auftragsbezug" .unknown [publicStatementSource]
  | .disputed => .fact "Zurechnung der öffentlichen Äußerung" .disputed [publicStatementSource]

structure Correction where
  event : Occurrence
  statement : String
  equivalentManner : Evidence := .unknown
  deriving Repr

structure PublicStatement where
  id : String
  feature : String
  reading : AtRisk
  event : Occurrence
  speaker : StatementSpeaker := .unknown
  publicAndConcernsThisObject : Evidence := .unknown
  createsJustifiedExpectation : Evidence := .unknown
  sellerKnew : Evidence := .unknown
  sellerCouldKnow : Evidence := .unknown
  buyingDecisionCouldBeInfluenced : Evidence := .unknown
  corrections : List Correction := []
  correctionsReviewClosed : Evidence := .unknown
  metAtRisk : Evidence := .unknown
  deriving Repr

def closedGap (label source : String) (review : Evidence) : Guard := .fact label
  (match review with | .yes => .no | .disputed => .disputed | .no | .unknown => .unknown) [source]

def PublicStatement.candidate (f : PublicStatement) (c : Examination) : Guard := .all [
  .check "Öffentliche Äußerung und Merkmal bezeichnet" (!f.id.isEmpty && !f.feature.isEmpty),
  f.reading.scope c,
  f.event.observed c.sale.asOf "Veröffentlichung der Äußerung" [publicStatementSource],
  .check "Äußerung war spätestens bei Vertragsschluss verfügbar" (f.event.atTime ≤ c.sale.conclusion.atTime),
  f.speaker.qualification,
  .fact "Aussage ist öffentlich und bezieht sich auf den konkreten Kaufgegenstand"
    f.publicAndConcernsThisObject [publicStatementSource, typeSource],
  .fact "Käufer durfte genau diese Beschaffenheit aufgrund der Aussage erwarten"
    f.createsJustifiedExpectation [publicStatementSource, usualQualitySource]]

def PublicStatement.exception (f : PublicStatement) (c : Examination) : Guard :=
  let source := statementExceptionsSource
  let ignorance := Guard.all [
    .deny (.fact "Verkäufer kannte gerade diese Äußerung" f.sellerKnew [source]),
    .deny (.fact "Verkäufer konnte gerade diese Äußerung kennen" f.sellerCouldKnow [source])]
  let correction := fun a : Correction => .all [
    .check "Berichtigung betrifft genau diese Äußerung" (a.statement == f.id),
    a.event.observed c.sale.asOf "Berichtigung" [source],
    .check "Berichtigung wurde spätestens bei Vertragsschluss und seit der Veröffentlichung vorgenommen"
      (f.event.atTime ≤ a.event.atTime && a.event.atTime ≤ c.sale.conclusion.atTime),
    .fact "Berichtigung geschah in derselben oder gleichwertiger Weise" a.equivalentManner [source]]
  .any ([ignorance, .deny (.fact "Äußerung konnte die Kaufentscheidung beeinflussen"
      f.buyingDecisionCouldBeInfluenced [source])]
    ++ f.corrections.map correction ++ [closedGap "Mögliche rechtzeitige gleichwertige Berichtigungen sind geprüft" source
      f.correctionsReviewClosed])

inductive SampleKind where
  | sample | model
  deriving Repr

structure Sample where
  feature : String
  reading : AtRisk
  kind : SampleKind
  event : Occurrence
  suppliedBySellerToThisBuyer : Evidence := .unknown
  matchesSample : Evidence := .unknown
  deriving Repr

def Sample.relevant (f : Sample) (c : Examination) : Guard := .all [
  .check "Merkmal der Probe oder des Musters bezeichnet" (!f.feature.isEmpty),
  f.event.observed c.sale.asOf (match f.kind with | .sample => "Bereitstellung der Probe" | .model => "Bereitstellung des Musters") [sampleSource],
  .check "Probe oder Muster wurde vor Vertragsschluss zur Verfügung gestellt" (f.event.atTime < c.sale.conclusion.atTime),
  .fact "Probe oder Muster wurde gerade diesem Käufer von diesem Verkäufer für diese Sache bereitgestellt"
    f.suppliedBySellerToThisBuyer [sampleSource]]

structure Assembly where
  reading : AtRisk
  requiredAtReference : Evidence := .unknown
  actuallyAssembled : Evidence := .unknown
  isProper : Evidence := .unknown
  dueToWrongAssemblyBySellerOrTheirAuxiliary : Evidence := .unknown
  dueToDefectInInstructionsFromSeller : Evidence := .unknown
  deriving Repr

def Assembly.applicable (f : Assembly) : Guard :=
  .fact "Montageanforderungen sind am maßgeblichen Zeitpunkt für diese Sache zu prüfen"
    f.requiredAtReference [assemblySource]

def Assembly.done (f : Assembly) : Guard := .fact "Montage wurde zu diesem Bezugspunkt ausgeführt"
  f.actuallyAssembled [assemblySource]

def Assembly.proper (f : Assembly) : Guard := .all [f.applicable, f.done,
  .fact "Montage wurde sachgemäß ausgeführt" f.isProper [properAssemblySource]]

def Assembly.independent (f : Assembly) : Guard := .all [f.applicable, f.done,
  .deny (.fact "Montage wurde sachgemäß ausgeführt" f.isProper [properAssemblySource]),
  .deny (.fact "Unsachgemäße Montage beruht auf Verkäufer oder dessen Erfüllungsgehilfen"
    f.dueToWrongAssemblyBySellerOrTheirAuxiliary [independentAssemblySource]),
  .deny (.fact "Unsachgemäße Montage beruht auf einem Mangel in vom Verkäufer übergebener Anleitung"
    f.dueToDefectInInstructionsFromSeller [independentAssemblySource])]

def Assembly.satisfied (f : Assembly) (c : Examination) : Guard :=
  let matched := f.reading.scope c
  if matched.established then .any [.deny f.applicable, f.proper, f.independent]
  else .fact "Montagebefund für das konkrete Kaufobjekt und seinen Gefahrübergang" .unknown [assemblySource]

structure DeliveryComparison where
  reading : AtRisk
  identifiableDeliveredObject : String
  event : Occurrence
  deliveredBySellerOnThisSale : Evidence := .unknown
  differentFromThingDueUnderContract : Evidence := .unknown
  deriving Repr

def DeliveryComparison.different (f : DeliveryComparison) (c : Examination) : Guard := .all [
  f.reading.scope c,
  .check "Tatsächlich gelieferte Sache bezeichnet" (!f.identifiableDeliveredObject.isEmpty),
  f.event.observed c.sale.asOf "Lieferung dieser Sache" [otherThingSource],
  .check "Lieferung ist bis zum rechtlich maßgeblichen Zeitpunkt erfolgt" (f.event.atTime ≤ f.reading.atTime),
  .fact "Verkäufer hat diese Sache als Leistung aus dem bezeichneten Kauf geliefert" f.deliveredBySellerOnThisSale [otherThingSource],
  .fact "Gelieferte Sache ist eine andere als die vertraglich geschuldete Sache"
    f.differentFromThingDueUnderContract [otherThingSource]]

structure Criterion where
  id : String
  kind : Requirement
  presence : Guard
  metAtRisk : Guard
  observation : AtRisk
  deriving Repr

def Attribute.criterion (a : Attribute) : Criterion :=
  let refs := a.kind.source :: a.kind.detail
  ⟨a.id, a.kind, if a.kind == .ordinaryUse then .top else
    .fact ("Einschlägig ist die Anforderung " ++ a.kind.description) a.applicable refs,
    .fact ("Beschaffenheit entspricht bei Gefahrübergang der Anforderung " ++ a.kind.description) a.metAtRisk refs,
    a.observation⟩

def PublicStatement.criterion (f : PublicStatement) (c : Examination) : Criterion :=
  ⟨f.feature, .publicStatement, .all [f.candidate c, .deny (f.exception c)],
    .fact "Kaufsache entspricht der durch diese öffentliche Äußerung begründeten Erwartung" f.metAtRisk [publicStatementSource],
    f.reading⟩

def Sample.criterion (f : Sample) (c : Examination) : Criterion :=
  ⟨f.feature, .sampleOrModel, f.relevant c, .fact "Kaufsache entspricht der Probe oder dem Muster"
    f.matchesSample [sampleSource], f.reading⟩

structure Facts where
  exam : Examination
  subjective : List Attribute := []
  subjectiveReviewComplete : Evidence := .unknown
  ordinary : Attribute
  objective : List Attribute := []
  statements : List PublicStatement := []
  samples : List Sample := []
  objectiveReviewComplete : Evidence := .unknown
  deviations : List Deviation := []
  deviationReviewComplete : Evidence := .unknown
  assembly : Assembly
  deliveries : List DeliveryComparison := []
  deliveryReviewComplete : Evidence := .unknown
  deriving Repr

def Facts.deviationReview (f : Facts) (entry : Criterion) (acceptance : Bool) : Guard :=
  .any (f.deviations.map (fun v => .all [v.valid f.exam entry.id entry.kind,
    if acceptance then .fact "Konkrete Beschaffenheit entspricht der wirksam abweichend vereinbarten Anforderung"
      v.suppliedWithinAgreement [objectiveSource] else .top]) ++
    [closedGap "Weitere für dieses Merkmal wirksame Beschaffenheitsvereinbarungen geprüft"
      objectiveSource f.deviationReviewComplete])

def Facts.criteria (f : Facts) (subjective : Bool) : List Criterion :=
  if subjective then (f.subjective.filter (·.kind.subjective)).map Attribute.criterion
  else [({ f.ordinary with kind := .ordinaryUse } : Attribute).criterion] ++
    (f.objective.filter (fun a => !a.kind.subjective && a.kind != .ordinaryUse &&
      a.kind != .publicStatement && a.kind != .sampleOrModel)).map Attribute.criterion ++
    f.statements.map (·.criterion f.exam) ++ f.samples.map (·.criterion f.exam)

def Facts.rawSatisfied (f : Facts) (entry : Criterion) : Guard :=
  let matched := entry.observation.scope f.exam
  let merits := if entry.kind.subjective then entry.metAtRisk else
    Guard.any [f.deviationReview entry true, .all [.deny (f.deviationReview entry false), entry.metAtRisk]]
  let required := Guard.all [entry.presence, f.exam.featureApplicable entry.kind]
  if matched.established && !entry.id.isEmpty then
    .any [.deny required, .all [required, merits]]
  else .fact "Merkmalsbefund gehört zum geprüften Vertrag, zur Sache und zum Zeitpunkt des Gefahrübergangs"
    .unknown [entry.kind.source, riskSource]

def Facts.satisfied (f : Facts) (entry : Criterion) : Guard :=
  let related := (f.criteria entry.kind.subjective).filter (fun a =>
    a.kind == entry.kind && a.id == entry.id && a.observation == entry.observation)
  let signed := related.map f.rawSatisfied
  if signed.any (·.established) && signed.any (·.established false) then
    .fact "Zu derselben konkreten Anforderung am gleichen Prüftag liegen widersprechende Merkmalsbefunde vor"
      .disputed [entry.kind.source, riskSource]
  else f.rawSatisfied entry

def Facts.classScope (f : Facts) (subjective : Bool) : Guard := .fact
  (if subjective then "Sämtliche einschlägigen subjektiven Anforderungen wurden ermittelt"
    else "Sämtliche einschlägigen objektiven Anforderungen einschließlich Probe und öffentlicher Erwartungen wurden ermittelt")
  (match (if subjective then f.subjectiveReviewComplete else f.objectiveReviewComplete) with
  | .no => .unknown | other => other)
  [if subjective then subjectiveSource else objectiveSource]

def Facts.classSatisfied (f : Facts) (subjective : Bool) : Guard := .all
  (f.classScope subjective :: (f.criteria subjective).map f.satisfied)

def Facts.anyWrongDelivery (f : Facts) : Guard := .any
  (f.deliveries.map (·.different f.exam) ++
    [closedGap "Alle erheblichen Art- oder Identitätsabweichungen der gelieferten Sache sind überprüft"
      otherThingSource f.deliveryReviewComplete])

def Facts.conforming (f : Facts) : Guard := .all [f.exam.scope,
  f.classSatisfied true, f.classSatisfied false, f.assembly.satisfied f.exam, .deny f.anyWrongDelivery]

inductive Effect where
  | materialDefectFree | materialDefect | wrongThingEquivalent
  | satisfiesGroup | satisfiesCriterion | requirementFailed | statementBinds | statementException
  | sameRoleCanAdjust | consumerSpecificDeviation | assemblyProper | assemblyImproperWithoutAttribution
  deriving Repr, DecidableEq

def Effect.label : Effect → String
  | .materialDefectFree => "Für diesen Kauf ist die Sache nach den ermittelten subjektiven, objektiven und Montageanforderungen bei Gefahrübergang sachmangelfrei."
  | .materialDefect => "Die bezeichnete eigenständige Sachanforderung wird bei Gefahrübergang nicht erfüllt. Darin liegt ein Sachmangel nach § 434."
  | .wrongThingEquivalent => "Die Lieferung einer anderen als der geschuldeten Sache wird einem Sachmangel gleichgestellt."
  | .satisfiesGroup => "Die einschlägigen Anforderungen der bezeichneten Gruppe sind im geprüften Umfang erfüllt."
  | .satisfiesCriterion => "Die bezeichnete Anforderung ist erfüllt oder für diesen Kauf ausdrücklich ausgeschieden."
  | .requirementFailed => "Die bezeichnete Anforderung ist für diesen Kauf einschlägig und wird nicht eingehalten."
  | .statementBinds => "Die bezeichnete öffentliche Äußerung ist für die objektive Käufererwartung zu berücksichtigen."
  | .statementException => "Eine gesetzliche Ausnahme von der Bindung an die bezeichnete öffentliche Äußerung greift."
  | .sameRoleCanAdjust => "Zwischen den konkret bezeichneten Parteien ist die Abweichung vom bezeichneten üblichen Beschaffenheitsmerkmal wirksam vereinbart."
  | .consumerSpecificDeviation => "Der Verkäufer kann sich in diesem Verbrauchsgüterkauf auf die wirksame Abrede zum bezeichneten einzelnen Merkmal berufen."
  | .assemblyProper => "Die durchzuführende Montage ist sachgemäß erfolgt."
  | .assemblyImproperWithoutAttribution => "Die unsachgemäße Montage ist weder einer Verkäufermontage noch einer mangelhaften Verkäuferanleitung zuzuordnen."

def Facts.rules (f : Facts) : List (Branch Effect) :=
  let c := f.exam
  let subject := c.sale.subject
  let t := c.riskAt
  let fit := f.assembly.satisfied c
  let criterionFindings := fun (entry : Criterion) =>
    let subject' := s!"{subject}, {entry.kind.description} ({entry.id})"
    let refs := entry.kind.source :: entry.kind.detail
    let assessment := f.satisfied entry
    [⟨"purchase-criterion-satisfied", refs, subject', .satisfiesCriterion, .all [c.scope, assessment], t⟩,
     ⟨"purchase-criterion-failed", refs, subject', .requirementFailed, .all [c.scope, .deny assessment], t⟩,
     ⟨"material-defect-from-criterion", riskSource :: refs, subject', .materialDefect, .all [c.scope, .deny assessment], t⟩]
  [⟨"purchase-subjective-conditions-satisfied", [subjectiveSource], subject, .satisfiesGroup,
      .all [c.scope, f.classSatisfied true], t⟩,
   ⟨"purchase-objective-conditions-satisfied", [objectiveSource], subject, .satisfiesGroup,
      .all [c.scope, f.classSatisfied false], t⟩,
   ⟨"purchase-assembly-satisfied", [assemblySource], subject, .satisfiesGroup, .all [c.scope, fit], t⟩,
   ⟨"purchase-assembly-proper", [properAssemblySource], subject, .assemblyProper,
      .all [c.scope, f.assembly.reading.scope c, f.assembly.proper], t⟩,
   ⟨"purchase-improper-assembly-unattributed", [independentAssemblySource], subject, .assemblyImproperWithoutAttribution,
      .all [c.scope, f.assembly.reading.scope c, f.assembly.independent], t⟩,
   ⟨"material-defect-from-assembly", [riskSource, assemblySource], subject, .materialDefect,
      .all [c.scope, .deny fit], t⟩,
   ⟨"purchase-sache-free-of-material-defects", [riskSource], subject, .materialDefectFree, f.conforming, t⟩] ++
  ((f.criteria true ++ f.criteria false).flatMap criterionFindings) ++
  f.statements.flatMap (fun s =>
    [⟨"purchase-public-statement-binds", [publicStatementSource], s.id, .statementBinds,
        .all [c.scope, (s.criterion c).presence], t⟩,
     ⟨"purchase-public-statement-excepted", [statementExceptionsSource], s.id, .statementException,
        .all [c.scope, s.candidate c, s.exception c], t⟩]) ++
  f.deviations.flatMap (fun d =>
    [⟨"purchase-same-role-modified-usual-feature", [sameRoleDeviationSource, objectiveSource], d.id, .sameRoleCanAdjust,
        .all [c.scope, d.sameRole c], t⟩,
     ⟨"purchase-consumer-specific-deviation", [objectiveSource, consumerNoticeSource, consumerAgreementSource],
       d.id, .consumerSpecificDeviation, .all [c.scope,
          .check "Rechtlich eingeordneter Verbrauchsgüterkauf" (match c.setting with | .consumerGoodsSale => true | _ => false),
          d.valid c d.targetsFeature d.targetKind], t⟩]) ++
  f.deliveries.map (fun d => ⟨"purchase-wrong-thing-equivalent", [otherThingSource], d.identifiableDeliveredObject,
    .wrongThingEquivalent, .all [c.scope, d.different c], t⟩)

def examplePosition : AtRisk := ⟨"Kauf K", "Baukasten S", 32⟩

def exampleInspection : Examination := {
  sale := { PurchaseObligationsAndLegalDefects.exampleSale with thing := examplePosition.thing, asLand := .no },
  conclusionDay := some (Std.Time.PlainDate.ofYearMonthDayClip 2028 1 1), assignedToThisContractConclusion := .yes,
  riskAt := some 32, riskTransferEstablished := .yes,
  pinnedWarrantiesApply := .yes, setting := .businessToBusiness }

def exampleQuality : Attribute := ⟨"Höhe 250", .agreedQuality, examplePosition, .yes, .yes⟩

def exampleQuantity : Attribute := ⟨"vertragliche Teilstückzahl", .agreedQuantity, examplePosition, .yes, .yes⟩

def exampleUse : Attribute := ⟨"beanspruchter Verwendungszweck", .contractedUse, examplePosition, .yes, .yes⟩

def exampleInstructions : Attribute := ⟨"vereinbarte Aufbauanleitung", .agreedInstruction, examplePosition, .yes, .yes⟩

def exampleRepair : Attribute := ⟨"Reparaturzugänglichkeit", .repairability, examplePosition, .yes, .yes⟩

def exampleStandard : Attribute := ⟨"übliche Verwendung", .ordinaryUse, examplePosition, .yes, .yes⟩

def examplePacking : Attribute := ⟨"kennzeichnende Verpackung", .packing, examplePosition, .yes, .yes⟩

def exampleBaseline : Facts := {
  exam := exampleInspection, subjective := [exampleQuality, exampleQuantity, exampleUse, exampleInstructions],
  subjectiveReviewComplete := .yes, ordinary := exampleStandard, objective := [exampleRepair, examplePacking],
  objectiveReviewComplete := .yes, deviationReviewComplete := .yes,
  assembly := { reading := examplePosition, requiredAtReference := .no }, deliveryReviewComplete := .yes }

def examplePublic : PublicStatement := {
  id := "Werbeaussage A", feature := "Tragfähigkeit laut Werbung", reading := examplePosition,
  event := ⟨"Werbung A", 12, .yes⟩, speaker := .chainMember "Lieferant L", publicAndConcernsThisObject := .yes,
  createsJustifiedExpectation := .yes, sellerKnew := .yes, sellerCouldKnow := .yes,
  buyingDecisionCouldBeInfluenced := .yes, correctionsReviewClosed := .yes, metAtRisk := .no }

def exampleSample : Sample := ⟨"Farbmuster M", examplePosition, .model, ⟨"Muster M für den konkreten Kauf", 15, .yes⟩, .yes, .no⟩

def exampleAssembly : Assembly := ⟨examplePosition, .yes, .yes, .no, .no, .no⟩

def exampleDeviation : Deviation := {
  id := "Abrede D", saleId := examplePosition.saleId, thing := examplePosition.thing,
  targetsFeature := exampleRepair.id, targetKind := .repairability, agreedAsPartOfContract := .yes,
  validOnOtherGrounds := .yes, agreedBeforeDefectReported := .yes,
  declarationOfConsumer := some ⟨"Vertragserklärung B", 18, .yes⟩,
  notice := some ⟨⟨"Besonderer Hinweis", 17, .yes⟩, examplePosition.saleId, exampleRepair.id, exampleInspection.sale.buyer, .yes⟩,
  expresslyAgreed := .yes, separatelyAgreed := .yes, suppliedWithinAgreement := .yes }

def exampleWithDeviation : Facts := { exampleBaseline with
  objective := [{ exampleRepair with metAtRisk := .no }, examplePacking], deviations := [exampleDeviation] }

def exampleConsumer : Facts := { exampleWithDeviation with
  exam := { exampleInspection with
    setting := .consumerGoodsSale, conclusionDay := some (Std.Time.PlainDate.ofYearMonthDayClip 2026 9 10) } }

def repairQualification : Facts := { exampleBaseline with objective := [{ exampleRepair with metAtRisk := .no }] }

def exampleChangedThing : DeliveryComparison :=
  ⟨examplePosition, "andere Kaufsache Q", ⟨"andere Sache übergeben", 31, .yes⟩, .yes, .yes⟩

def has (f : Facts) (effect : Effect) : Bool :=
  f.rules.any (fun b => decide (b.outcome = effect) && b.supported)

def status (f : Facts) (id : String) : Option Evidence :=
  (f.rules.find? (fun b => b.id == id)).map fun b =>
    if b.supported then .yes else if b.guard.established false then .no else
    if b.guard.gaps.any (fun p => p.evidence == .disputed) then .disputed else .unknown

theorem cumulativeConformityRequiresEachCategoryAtRisk :
    has exampleBaseline .materialDefectFree ∧
    has { exampleBaseline with subjective := [{ exampleQuantity with metAtRisk := .no }] } .materialDefect ∧
    has { exampleBaseline with ordinary := { exampleStandard with metAtRisk := .no } } .materialDefect ∧
    !(has { exampleBaseline with subjective := [{ exampleUse with
      observation := { examplePosition with atTime := 31 }, metAtRisk := .no }] } .materialDefect) ∧
    status { exampleBaseline with objectiveReviewComplete := .no } "purchase-sache-free-of-material-defects" =
      some .unknown := by decide

theorem conflictingObservationsDoNotBecomeDefectOrProofOfConformity :
    status { exampleBaseline with subjective := [exampleQuality, { exampleQuality with metAtRisk := .no }] }
      "purchase-sache-free-of-material-defects" = some .disputed ∧
    !(has { exampleBaseline with subjective := [exampleQuality, { exampleQuality with metAtRisk := .no }] }
      .materialDefect) := by decide

theorem subjectiveUseAndPromisedInstructionsAreDistinct :
    has { exampleBaseline with subjective := [exampleQuality, { exampleUse with metAtRisk := .no }] } .materialDefect ∧
    has { exampleBaseline with subjective := [exampleQuality, { exampleInstructions with metAtRisk := .no }] } .materialDefect ∧
    has { exampleBaseline with subjective := [exampleQuality, { exampleInstructions with
      applicable := .no, metAtRisk := .unknown }] } .materialDefectFree := by decide

theorem validDeviationAffectsNamedFeatureAndDoesNotMaskOtherDefect :
    has exampleWithDeviation .sameRoleCanAdjust ∧
    has exampleWithDeviation .materialDefectFree ∧
    has { exampleWithDeviation with objective := [{ exampleRepair with metAtRisk := .no },
      { examplePacking with metAtRisk := .no }] } .materialDefect ∧
    has { exampleWithDeviation with deviations := [{ exampleDeviation with thing := "andere Sache" }] }
      .materialDefect := by decide

theorem explicitRepairabilityFollowsItsOwnBusinessTransition :
    has repairQualification .materialDefect ∧
    has { repairQualification with exam := { exampleInspection with
      conclusionDay := some (Std.Time.PlainDate.ofYearMonthDayClip 2027 12 31) } } .materialDefectFree ∧
    has { repairQualification with exam := { exampleInspection with
      setting := .consumerToConsumer, conclusionDay := some (Std.Time.PlainDate.ofYearMonthDayClip 2026 7 31) } }
      .materialDefect ∧
    status { repairQualification with exam := { exampleInspection with
      setting := .consumerToConsumer, conclusionDay := some (Std.Time.PlainDate.ofYearMonthDayClip 2026 7 30) } }
      "purchase-sache-free-of-material-defects" = some .no := by decide

theorem consumerDeviationNeedsSpecialNoticeBeforeBuyersDeclarationAndSeparateAgreement :
    has exampleConsumer .consumerSpecificDeviation ∧ has exampleConsumer .materialDefectFree ∧
    !(has exampleConsumer .sameRoleCanAdjust) ∧
    has { exampleConsumer with deviations := [{ exampleDeviation with separatelyAgreed := .no }] } .materialDefect ∧
    has { exampleConsumer with deviations := [{ exampleDeviation with
      notice := some ⟨⟨"Hinweis nach Verbraucherabgabe", 19, .yes⟩, examplePosition.saleId, exampleRepair.id,
        exampleInspection.sale.buyer, .yes⟩ }] } .materialDefect := by decide

theorem announcementExceptionsNeedEitherBothKindsOfIgnoranceOrAnotherException :
    has { exampleBaseline with statements := [examplePublic] } .statementBinds ∧
    has { exampleBaseline with statements := [examplePublic] } .materialDefect ∧
    has { exampleBaseline with statements := [{ examplePublic with sellerKnew := .no, sellerCouldKnow := .yes }] }
      .materialDefect ∧
    has { exampleBaseline with statements := [{ examplePublic with sellerKnew := .no, sellerCouldKnow := .no }] }
      .statementException ∧
    has { exampleBaseline with statements := [{ examplePublic with buyingDecisionCouldBeInfluenced := .no }] }
      .materialDefectFree := by decide

theorem statementAboutAnotherItemDoesNotCreateThisPurchasersExpectation :
    status { exampleBaseline with statements := [{ examplePublic with
      reading := { examplePosition with thing := "andere Kaufsache" } }] }
      "purchase-public-statement-binds" = some .no ∧
    !(has { exampleBaseline with statements := [{ examplePublic with
      reading := { examplePosition with thing := "andere Kaufsache" } }] } .materialDefect) := by decide

theorem onlyTimelyEquivalentCorrectionAndEarlierSampleCount :
    has { exampleBaseline with statements := [{ examplePublic with
      corrections := [⟨⟨"rechtzeitige Berichtigung", 18, .yes⟩, examplePublic.id, .yes⟩] }] } .materialDefectFree ∧
    has { exampleBaseline with statements := [{ examplePublic with
      corrections := [⟨⟨"verspätete Berichtigung", 21, .yes⟩, examplePublic.id, .yes⟩] }] } .materialDefect ∧
    has { exampleBaseline with samples := [exampleSample] } .materialDefect ∧
    has { exampleBaseline with samples := [{ exampleSample with event := ⟨"spätes Muster", 25, .yes⟩ }] }
      .materialDefectFree := by decide

theorem poorAssemblyRequiresAttributionAndProperAssemblyIsSufficient :
    has { exampleBaseline with assembly := exampleAssembly } .assemblyImproperWithoutAttribution ∧
    has { exampleBaseline with assembly := exampleAssembly } .materialDefectFree ∧
    has { exampleBaseline with assembly := { exampleAssembly with dueToWrongAssemblyBySellerOrTheirAuxiliary := .yes } }
      .materialDefect ∧
    has { exampleBaseline with assembly := { exampleAssembly with dueToDefectInInstructionsFromSeller := .yes } }
      .materialDefect ∧
    has { exampleBaseline with assembly := { exampleAssembly with isProper := .yes } } .assemblyProper := by decide

theorem wrongItemEquivalenceAndQuantityDefectHaveDifferentProofs :
    has { exampleBaseline with deliveries := [exampleChangedThing] } .wrongThingEquivalent ∧
    !(has { exampleBaseline with deliveries := [exampleChangedThing] } .materialDefectFree) ∧
    !(has { exampleBaseline with deliveries := [exampleChangedThing] } .materialDefect) ∧
    has { exampleBaseline with subjective := [{ exampleQuantity with metAtRisk := .no }] } .materialDefect ∧
    !(has { exampleBaseline with subjective := [{ exampleQuantity with metAtRisk := .no }] } .wrongThingEquivalent) := by decide

private def sample (id description : String) (f : Facts) : PackageCase :=
  ⟨"ppc-" ++ id, description, f.rules.map (Branch.map Effect.label), some f.exam.sale.asOf, [], []⟩

def cases : List PackageCase := [
  sample "baseline" "Die bei Gefahrübergang einschlägigen drei Gruppen sind vollständig als erfüllt festgestellt." exampleBaseline,
  sample "agreed-shortage" "Der Verkäufer liefert bewusst zu wenige Stücke. Die vereinbarte Menge wird nicht erreicht."
    { exampleBaseline with subjective := [{ exampleQuantity with metAtRisk := .no }] },
  sample "contract-use-failed" "Die vereinbarte Qualität ist belegt, die konkret vorausgesetzte Verwendung bleibt unerfüllt."
    { exampleBaseline with subjective := [exampleQuality, { exampleUse with metAtRisk := .no }] },
  sample "agreed-instruction-missing" "Die ausdrücklich vereinbarte Anleitung fehlt."
    { exampleBaseline with subjective := [exampleQuality, { exampleInstructions with metAtRisk := .no }] },
  sample "ordinary-use-failed" "Die gewöhnliche Verwendung ist bei Gefahrübergang ausgeschlossen."
    { exampleBaseline with ordinary := { exampleStandard with metAtRisk := .no } },
  sample "old-observation" "Ein früherer Merkmalstest betrifft nicht den maßgeblichen Gefahrübergang."
    { exampleBaseline with subjective := [{ exampleUse with
      observation := { examplePosition with atTime := 31 }, metAtRisk := .no }] },
  sample "incomplete-objective-review" "Messungen liegen vor. Die Ermittlungen zu weiteren objektiven Anforderungen sind unvollständig."
    { exampleBaseline with objectiveReviewComplete := .no },
  sample "conflicting-observations" "Zwei Befunde zur identischen Anforderung und Zeit sind widersprüchlich."
    { exampleBaseline with subjective := [exampleQuality, { exampleQuality with metAtRisk := .no }] },
  sample "business-deviation" "Zwei Unternehmer regeln eine von der üblichen Beschaffenheit abweichende Reparierbarkeit wirksam." exampleWithDeviation,
  sample "repair-business-on-first-day" "Synthetischer Unternehmerkauf am 1. Januar 2028 bei unverändert unterstelltem Wortlaut. Der festgestellte Reparierbarkeitsmangel wird berücksichtigt."
    repairQualification,
  sample "repair-business-before-first-day" "Unternehmerkauf am 31. Dezember 2027. Die ausdrückliche Neuregelung zur Reparierbarkeit ist noch nicht einschlägig."
    { repairQualification with exam := { exampleInspection with
      conclusionDay := some (Std.Time.PlainDate.ofYearMonthDayClip 2027 12 31) } },
  sample "repair-consumer-on-first-day" "Kauf zwischen Verbrauchern am 31. Juli 2026 im Anwendungsbereich der Neuregelung zur Reparierbarkeit."
    { repairQualification with exam := { exampleInspection with
      setting := .consumerToConsumer, conclusionDay := some (Std.Time.PlainDate.ofYearMonthDayClip 2026 7 31) } },
  sample "prior-warranty-version" "Kauf am 30. Juli 2026. Die gesetzliche Übergangsregel verweist auf eine frühere Fassung."
    { repairQualification with exam := { exampleInspection with
      setting := .consumerToConsumer, conclusionDay := some (Std.Time.PlainDate.ofYearMonthDayClip 2026 7 30) } },
  sample "consumer-to-consumer" "Zwei als Verbraucher handelnde Parteien vereinbaren dieselbe Abweichung wirksam."
    { exampleWithDeviation with exam := { exampleInspection with setting := .consumerToConsumer } },
  sample "packing-failed" "Die Abrede zur Reparierbarkeit ist rechtlich wirksam. Die erwartbare Verpackung fehlt trotzdem."
    { exampleWithDeviation with objective := [{ exampleRepair with metAtRisk := .no }, { examplePacking with metAtRisk := .no }] },
  sample "different-thing-deviation" "Der als Abrede vorgelegte Beleg betrifft eine andere Kaufsache."
    { exampleWithDeviation with deviations := [{ exampleDeviation with thing := "andere Sache" }] },
  sample "consumer-specific-terms" "Besonderer vorvertraglicher Hinweis und ausdrückliche gesonderte Abrede im Verbrauchsgüterkauf." exampleConsumer,
  sample "unseparated-consumer-terms" "Die Verbrauchervereinbarung wurde nicht gesondert getroffen."
    { exampleConsumer with deviations := [{ exampleDeviation with separatelyAgreed := .no }] },
  sample "consumer-notice-too-late" "Der Hinweis folgt der Vertragserklärung des Verbrauchers und geht dem späteren Vertragsschluss voraus."
    { exampleConsumer with deviations := [{ exampleDeviation with
      notice := some ⟨⟨"Hinweis nach Verbraucherabgabe", 19, .yes⟩, examplePosition.saleId, exampleRepair.id,
        exampleInspection.sale.buyer, .yes⟩ }] },
  sample "public-statement" "Qualifizierte öffentliche Werbung eines Vertragskettenglieds begründet eine nicht erfüllte Erwartung."
    { exampleBaseline with statements := [examplePublic] },
  sample "public-statement-other-thing" "Die Werbung ist qualifiziert, der konkrete Merkmalsbefund gehört aber zu einer anderen Kaufsache."
    { exampleBaseline with statements := [{ examplePublic with reading := { examplePosition with thing := "andere Kaufsache" } }] },
  sample "publication-ignorance" "Der Verkäufer kannte diese Äußerung weder noch konnte er sie kennen."
    { exampleBaseline with statements := [{ examplePublic with sellerKnew := .no, sellerCouldKnow := .no }] },
  sample "publication-could-know" "Verkäufer hatte keine Kenntnis, hätte diese Äußerung aber kennen können."
    { exampleBaseline with statements := [{ examplePublic with sellerKnew := .no, sellerCouldKnow := .yes }] },
  sample "publication-no-influence" "Die Äußerung konnte die Kaufentscheidung nach festgestelltem Sachverhalt nicht beeinflussen."
    { exampleBaseline with statements := [{ examplePublic with buyingDecisionCouldBeInfluenced := .no }] },
  sample "publication-corrected" "Der Verkäufer berichtigt dieselbe Äußerung gleichwertig vor Vertragsschluss."
    { exampleBaseline with statements := [{ examplePublic with
      corrections := [⟨⟨"rechtzeitige Berichtigung", 18, .yes⟩, examplePublic.id, .yes⟩] }] },
  sample "publication-late-correction" "Die gleichwertige Berichtigung geht der Bewertung voraus, erfolgt aber nach Vertragsschluss."
    { exampleBaseline with statements := [{ examplePublic with
      corrections := [⟨⟨"verspätete Berichtigung", 21, .yes⟩, examplePublic.id, .yes⟩] }] },
  sample "prior-sample" "Die Beschaffenheit weicht von dem vor Vertragsschluss übergebenen Muster ab."
    { exampleBaseline with samples := [exampleSample] },
  sample "sample-after-contract" "Der Verkäufer zeigt das Muster erstmals nach Vertragsschluss."
    { exampleBaseline with samples := [{ exampleSample with event := ⟨"spätes Muster", 25, .yes⟩ }] },
  sample "proper-assembly" "Die zur maßgeblichen Zeit festgestellte Montage wurde ordnungsgemäß durchgeführt."
    { exampleBaseline with assembly := { exampleAssembly with isProper := .yes } },
  sample "assembly-unattributed" "Die unsachgemäße Montage beruht weder auf Verkäufer noch Verkäuferanleitung."
    { exampleBaseline with assembly := exampleAssembly },
  sample "seller-assembly" "Ein für den Verkäufer eingesetzter Gehilfe hat die Montage fehlerhaft vorgenommen."
    { exampleBaseline with assembly := { exampleAssembly with dueToWrongAssemblyBySellerOrTheirAuxiliary := .yes } },
  sample "defective-assembly-instructions" "Die unsachgemäße Montage beruht auf einer mangelhaften Verkäuferanleitung."
    { exampleBaseline with assembly := { exampleAssembly with dueToDefectInInstructionsFromSeller := .yes } },
  sample "wrong-thing-delivered" "Der Verkäufer liefert rechtlich eine andere Sache als die im Kaufvertrag geschuldete."
    { exampleBaseline with deliveries := [exampleChangedThing] }]

def package : Package := ⟨"purchase-product-conformity",
  "Sachmangelfreiheit beim Sachkauf und konkrete Beschaffenheitsabweichung (§ 434, Anschluss § 476 Abs. 1 BGB)", cases⟩

end GermanLegalLean.BGB.PurchaseProductConformity
