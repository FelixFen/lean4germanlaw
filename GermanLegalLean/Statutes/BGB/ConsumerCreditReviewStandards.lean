import GermanLegalLean.Statutes.BGB.ConsumerLoanCreditworthiness

namespace GermanLegalLean.BGB.ConsumerCreditReviewStandards

open AvoidanceGrounds (Moment Observation)
open ConsumerLoanCreditworthiness (LoanCase ReviewRecord)
open ConsumerLoanScope (Assessment)
open ConsumerLoanPrecontractInformation (Medium)
open LoanObligations (LoanRef)

abbrev jointSource := "bgb.505b.1.collective-capacity-of-joint-borrowers"
abbrev relevantSource := "bgb.505b.2.1.relevant-accurate-necessary-proportionate-information"
abbrev sensitiveSource := "bgb.505b.2.2.no-special-data-categories-in-general-credit-review"
abbrev factorsSource := "bgb.505b.2.3.consider-relevant-factors-properly"
abbrev propertyRelianceSource := "bgb.505b.2.4.restrict-main-reliance-on-property-value"
abbrev sourcesSource := "bgb.505b.3.1.relevant-internal-and-external-sources"
abbrev databaseSource := "bgb.505b.3.1.consult-database-if-needed"
abbrev networksSource := "bgb.505b.3.1.exclude-social-network-information"
abbrev brokerSource := "bgb.505b.3.2.consider-information-provided-to-intermediary"
abbrev verifySource := "bgb.505b.3.3.verify-information-appropriately"
abbrev documentsSource := "bgb.505b.3.3.inspect-independent-documents-when-required"
abbrev defineSource := "bgb.505b.4.define-procedures-and-information"
abbrev documentSource := "bgb.505b.4.document-procedures-and-information"
abbrev retainSource := "bgb.505b.4.retain-credit-review-documentation"
abbrev privacySource := "bgb.505b.5.data-protection-rules-remain-effective"

abbrev standardSource := "bgb.505c.1.reliable-residential-appraisal-standards"
abbrev appraiserSource := "bgb.505c.2.competent-independent-appraisers"
abbrev appraisalArchiveSource := "bgb.505c.3.record-and-retain-security-appraisal-on-durable-medium"

private def fact (sr text : String) (e : Evidence) : Guard := .fact text e [sr]
private def mark (o : Observation) : Option Tick := o.when?.bind Moment.tick?

private def afterOrAt (after before_ : Observation) (sr label : String) : Guard :=
  match after.when?, before_.when? with
  | some later, some earlier => .check label (earlier.noLaterThan later)
  | _, _ => fact sr label .unknown

def belongsToReview (actual target : String) (sr : String) : Guard :=
  if actual == target then .top else fact sr "Beleg ist für die exakt bezeichnete Kreditwürdigkeitsprüfung offen" .unknown

structure Session where
  c : LoanCase
  loan : LoanRef
  caseId : String
  review : String
  finished : Observation
  legallyConcernsThisCreditReview : Evidence := .unknown
  deriving Repr

def Session.ofReview (c : LoanCase) (r : ReviewRecord) (sameLegalReview : Evidence) : Session :=
  ⟨c, r.loan, r.forCase, r.review, r.completed, sameLegalReview⟩

def Session.scope (s : Session) (sr : String) : Guard :=
  s.c.credit.context.sameLoan s.loan sr "Bezeichnete Kreditwürdigkeitsprüfung" (.all [
    s.c.scope sr,
    belongsToReview s.caseId s.c.caseId sr,
    .check "Konkrete Kreditwürdigkeitsprüfung ist identifiziert" !s.review.isEmpty,
    s.finished.seen s.c.credit.context.asOf "Der bezeichnete Prüfvorgang ist beobachtet" [sr],
    fact sr "Prüfvorgang betrifft rechtlich genau das beurteilte Verbraucherdarlehen" s.legallyConcernsThisCreditReview])

structure JointBorrowers where
  review : String
  borrowers : List String
  exactlyAllBorrowersForThisLoan : Evidence := .unknown
  jointlyAssessedForThisGroup : Evidence := .unknown
  deriving Repr

def JointBorrowers.duty (b : JointBorrowers) (s : Session) : Guard :=
  let sr := jointSource
  .all [s.scope sr, belongsToReview b.review s.review sr,
    fact sr "Die vollständige Gruppe der für den konkreten Abschluss vorgesehenen Darlehensnehmer ist belegt"
      (match b.exactlyAllBorrowersForThisLoan with | .no => .unknown | other => other),
    if b.exactlyAllBorrowersForThisLoan == .yes then .check
      "Mindestens zwei verschiedene Darlehensnehmer derselben Gruppe sind benannt"
      (!b.borrowers.any String.isEmpty && b.borrowers.contains s.loan.borrower && 2 ≤ b.borrowers.eraseDups.length)
    else .top]

def JointBorrowers.complied (b : JointBorrowers) (s : Session) : Guard := .all [
  b.duty s,
  fact jointSource "Die konkret durchgeführte Prüfung beruht auf der gemeinsamen Rückzahlungsfähigkeit dieser Gruppe"
    b.jointlyAssessedForThisGroup]

inductive DataKind where
  | income | expenses | otherEconomicOrFinancialAspect | irrelevant | unknown | disputed
  deriving Repr

inductive DataSensitivity where
  | ordinary | specialUnderArticleNineOne | unknown | disputed
  deriving Repr

inductive SourceKind where
  | lenderInternal | externalRelevant | borrowerDisclosure | database | intermediary | socialNetwork | unknown | disputed
  deriving Repr

structure Item where
  loan : LoanRef
  review : String
  id : String
  kind : DataKind
  sensitivity : DataSensitivity
  origin : SourceKind
  collected : Observation
  linkedToThisBorrowerAndReview : Evidence := .unknown
  usedAsBasisInThisReview : Evidence := .unknown
  relevantAndAccurate : Evidence := .unknown
  necessaryForTheReview : Evidence := .unknown
  collectionProportionateForTypeTermAmountAndRisks : Evidence := .unknown
  sourceIsRelevantToThisInformation : Evidence := .unknown
  deriving Repr

def Item.scope (i : Item) (s : Session) (sr : String) : Guard :=
  s.c.credit.context.sameLoan i.loan sr "Verarbeitete Prüfungsinformation" (.all [
    s.scope sr, belongsToReview i.review s.review sr,
    .check "Konkrete Information mit ihrer Herkunft ist bezeichnet" !i.id.isEmpty,
    i.collected.seen s.c.credit.context.asOf "Die bezeichnete Information ist tatsächlich erhoben" [sr],
    afterOrAt s.finished i.collected sr "Die zugrunde gelegte Information ist spätestens bei Abschluss dieser Prüfung erhoben worden",
    fact sr "Die Information gehört zur geprüften Kreditwürdigkeit gerade dieses Darlehensnehmers"
      i.linkedToThisBorrowerAndReview])

def Item.sufficientQuality (i : Item) (s : Session) : Guard :=
  let sr := relevantSource
  .all [i.scope s sr,
    fact sr "Bezeichnete Information betrifft Einkommen, Ausgaben oder andere wirtschaftliche und finanzielle Umstände"
      (match i.kind with
       | .income | .expenses | .otherEconomicOrFinancialAspect => .yes
       | .irrelevant => .no | .unknown => .unknown | .disputed => .disputed),
    fact sr "Die Information wurde als Bestandteil der konkreten Prüfung zugrunde gelegt" i.usedAsBasisInThisReview,
    fact sr "Information ist für gerade die geprüfte Kreditwürdigkeit einschlägig und genau" i.relevantAndAccurate,
    fact sr "Information ist für diese Prüfung erforderlich" i.necessaryForTheReview,
    fact sr "Erhebung ist in Ansehung von Art, Laufzeit, Betrag und Risiken rechtlich verhältnismäßig"
      i.collectionProportionateForTypeTermAmountAndRisks]

def Item.prohibitedSpecialData (i : Item) (s : Session) : Guard :=
  .all [i.scope s sensitiveSource, s.c.credit.general,
    fact sensitiveSource "Diese Information gehört rechtlich zu einer besonderen Kategorie nach Art. 9 Abs. 1 der DSGVO"
      (match i.sensitivity with
       | .ordinary => .no | .specialUnderArticleNineOne => .yes
       | .unknown => .unknown | .disputed => .disputed)]

def Item.relevantSource (i : Item) (s : Session) : Guard :=
  .all [i.scope s sourcesSource,
    fact sourcesSource "Die konkrete Quelle ist für die beurteilte Information sachlich einschlägig"
      i.sourceIsRelevantToThisInformation,
    fact sourcesSource "Die Information stammt aus der für diesen Umfang anerkannten einschlägigen Quelle"
      (match i.origin with
       | .lenderInternal | .externalRelevant | .borrowerDisclosure | .database | .intermediary => .yes
       | .socialNetwork => .no | .unknown => .unknown | .disputed => .disputed)]

def Item.fromSocialNetwork (i : Item) (s : Session) : Guard :=
  .all [i.scope s networksSource,
    fact networksSource "Diese Information wurde für genau diese Kreditwürdigkeitsprüfung aus sozialen Netzwerken erhoben"
      (match i.origin with | .socialNetwork => .yes | .unknown => .unknown | .disputed => .disputed | _ => .no)]

structure InformationBasis where
  review : String
  items : List Item
  coversAllLegallyRequiredCircumstances : Evidence := .unknown
  deriving Repr

def InformationBasis.qualifies (b : InformationBasis) (s : Session) : Guard := .all [
  s.scope relevantSource, belongsToReview b.review s.review relevantSource,
  fact relevantSource "Geprüfte Informationsbasis deckt alle für diesen Fall rechtlich erforderlichen Umstände ab"
    b.coversAllLegallyRequiredCircumstances,
  .check "Mindestens eine tatsächlich berücksichtigte Information ist konkret bezeichnet" !b.items.isEmpty,
  if (b.items.map (·.id)).eraseDups.length == b.items.length then .top
  else fact relevantSource "Prüfakte enthält nicht eindeutig zugeordnete doppelte Informationskennungen" .disputed,
  .all (b.items.map (·.sufficientQuality s))]

structure ReviewFactors where
  review : String
  allRelevantFactorsForTheLoanConsidered : Evidence := .unknown
  proportionalLegalWeighting : Evidence := .unknown
  deriving Repr

def ReviewFactors.satisfies (f : ReviewFactors) (s : Session) : Guard := .all [
  s.scope factorsSource, belongsToReview f.review s.review factorsSource,
  fact factorsSource "Die für die voraussichtliche Erfüllung genau dieses Darlehens bedeutsamen Faktoren sind berücksichtigt"
    f.allRelevantFactorsForTheLoanConsidered,
  fact factorsSource "Diese Faktoren sind in dieser Prüfung rechtlich angemessen berücksichtigt" f.proportionalLegalWeighting]

inductive PropertyPurpose where
  | construction | renovation | other | unknown | disputed
  deriving Repr

structure PropertyReliance where
  review : String
  property : String
  legallyIdentifiedResidentialProperty : Evidence := .unknown
  chieflyReliesOnValueExceedingLoan : Evidence := .unknown
  chieflyReliesOnExpectedAppreciation : Evidence := .unknown
  chieflyReliesOnBothValuationAspects : Evidence := .unknown
  purpose : PropertyPurpose
  deriving Repr

def PropertyReliance.chieflyBased (v : PropertyReliance) (s : Session) : Guard :=
  let sr := propertyRelianceSource
  .all [s.scope sr, s.c.credit.immovable, belongsToReview v.review s.review sr,
    .check "Wohnimmobilie und Bewertungsbezug sind konkret identifiziert" !v.property.isEmpty,
    fact sr "Es handelt sich für die beurteilte Prüfung um die konkret zugeordnete Wohnimmobilie"
      v.legallyIdentifiedResidentialProperty,
    .any [fact sr "Prüfung stützt sich hauptsächlich auf den Wert oberhalb des Darlehensbetrags"
        v.chieflyReliesOnValueExceedingLoan,
      fact sr "Prüfung stützt sich hauptsächlich auf angenommene Wertsteigerung" v.chieflyReliesOnExpectedAppreciation,
      fact sr "Die Wert- und Steigerungsannahmen bilden zusammen hauptsächlich die Prüfungsgrundlage"
        v.chieflyReliesOnBothValuationAspects]]

def PropertyReliance.allowedPurpose (v : PropertyReliance) : Guard :=
  fact propertyRelianceSource "Darlehen dient zum Bau oder zur Renovierung genau dieser Wohnimmobilie"
    (match v.purpose with
     | .construction | .renovation => .yes | .other => .no
     | .unknown => .unknown | .disputed => .disputed)

structure DatabaseConsultation where
  loan : LoanRef
  review : String
  database : String
  necessaryInThisReview : Evidence := .unknown
  actuallyConsulted : Observation := .unknown
  requestForRelevantInformation : Evidence := .unknown
  deriving Repr

def DatabaseConsultation.scope (d : DatabaseConsultation) (s : Session) : Guard :=
  s.c.credit.context.sameLoan d.loan databaseSource "Datenbankbezug" (.all [
    s.scope databaseSource, belongsToReview d.review s.review databaseSource,
    .check "Datenbank ist als konkrete einschlägige Quelle bezeichnet" !d.database.isEmpty,
    fact databaseSource "Abfrage ist in dieser Prüfung für konkrete erforderliche Informationen notwendig"
      d.necessaryInThisReview])

def DatabaseConsultation.complied (d : DatabaseConsultation) (s : Session) : Guard := .all [
  d.scope s, d.actuallyConsulted.seen s.c.credit.context.asOf "Genau diese Datenbank wurde tatsächlich abgefragt" [databaseSource],
  afterOrAt s.finished d.actuallyConsulted databaseSource "Abfrage lag bis Abschluss des konkreten Prüfungszeitpunkts vor",
  fact databaseSource "Die Abfrage erfasst tatsächlich die bezeichnete notwendige Information"
    d.requestForRelevantInformation]

structure BrokerInformation where
  loan : LoanRef
  review : String
  broker : String
  providedToThisBrokerForThisReview : Observation
  properlyTakenIntoAccount : Evidence := .unknown
  deriving Repr

def BrokerInformation.scope (m : BrokerInformation) (s : Session) : Guard :=
  s.c.credit.context.sameLoan m.loan brokerSource "Auskunft an Darlehensvermittler" (.all [
    s.scope brokerSource, belongsToReview m.review s.review brokerSource,
    .check "Der konkret eingeschaltete Darlehensvermittler ist bezeichnet" !m.broker.isEmpty,
    m.providedToThisBrokerForThisReview.seen s.c.credit.context.asOf "Konkrete Auskunft ist dem Darlehensvermittler erteilt" [brokerSource],
    afterOrAt s.finished m.providedToThisBrokerForThisReview brokerSource
      "Auskunft an den Vermittler lag für die konkret beurteilte Prüfung vor"])

structure Verification where
  forInformation : String
  appropriateVerificationDone : Evidence := .unknown
  independentlyVerifiableDocumentsRequired : Evidence := .unknown
  actualDocumentInspection : Observation := .unknown
  documentsIndependentlyVerifiableForThisInformation : Evidence := .unknown
  deriving Repr

def Verification.scope (v : Verification) (i : Item) (s : Session) (sr : String) : Guard := .all [
  i.scope s sr,
  if v.forInformation == i.id then .top else fact sr "Nachprüfung gerade der konkret bezeichneten Information" .unknown]

def Verification.documentInspection (v : Verification) (i : Item) (s : Session) : Guard :=
  let sr := documentsSource
  .all [v.scope i s sr,
    fact sr "Für diese konkrete Information ist Einsicht in unabhängig nachprüfbare Unterlagen rechtlich erforderlich"
      v.independentlyVerifiableDocumentsRequired,
    v.actualDocumentInspection.seen s.c.credit.context.asOf "Tatsächliche Einsichtnahme in die bezeichneten Unterlagen" [sr],
    afterOrAt s.finished v.actualDocumentInspection sr "Einsichtnahme erfolgte spätestens bei Abschluss der zugeordneten Prüfung",
    fact sr "Die konkret eingesehenen Unterlagen sind unabhängig nachprüfbar und belegen diese Information"
      v.documentsIndependentlyVerifiableForThisInformation]

structure ReviewArchive where
  loan : LoanRef
  review : String
  file : String
  proceduresAndDataDefined : Evidence := .unknown
  proceduresAndDataDocumented : Evidence := .unknown
  availableThroughAsOf : Evidence := .unknown
  deriving Repr

def ReviewArchive.scope (a : ReviewArchive) (s : Session) (sr : String) : Guard :=
  s.c.credit.context.sameLoan a.loan sr "Prüfungsdokumentation" (.all [
    s.scope sr, belongsToReview a.review s.review sr,
    .check "Konkrete Prüfungsakte mit Verfahren und zugrunde gelegten Angaben ist bezeichnet" !a.file.isEmpty])

private def branch (id text : String) (s : Session) (refs : List String) (g : Guard) : Branch String :=
  ⟨"consumer-credit-review-standards-" ++ id, refs, s.c.credit.context.subject, text, g,
    if g.established then mark s.finished else none⟩

def jointBorrowersRule (s : Session) (b : JointBorrowers) : Branch String :=
  branch "common-repayment-capacity-required"
    "Die Betrachtung der gemeinsamen Rückzahlungsfähigkeit der vollständig zugeordneten mehreren Darlehensnehmer ist erforderlich."
    s [jointSource] (b.duty s)

def jointBorrowersAssessedRule (s : Session) (b : JointBorrowers) : Branch String :=
  branch "common-repayment-capacity-assessed" "Die tatsächlich durchgeführte Prüfung beruht auf der gemeinsamen Rückzahlungsfähigkeit der bezeugten Darlehensnehmer."
    s [jointSource] (b.complied s)

def informationQualityRule (s : Session) (i : Item) : Branch String :=
  branch "information-quality" "Die bezeichnete Prüfungsinformation erfüllt für genau den Darlehensumfang die geprüften Anforderungen an Einschlägigkeit, Genauigkeit, Erforderlichkeit und Verhältnismäßigkeit."
    s [relevantSource] (i.sufficientQuality s)

def informationBasisRule (s : Session) (b : InformationBasis) : Branch String :=
  branch "identified-required-information-basis"
    "In der konkret beurteilten Kreditwürdigkeitsprüfung liegt die insgesamt erforderliche Grundlage aus zugeordneten einschlägigen und verhältnismäßig erhobenen Informationen vor."
    s [relevantSource] (b.qualifies s)

def specialDataRule (s : Session) (i : Item) : Branch String :=
  branch "prohibited-special-category-in-general-loan"
    "Die Verwendung der konkret in einer besonderen Datenkategorie belegten Information ist nach § 505b Abs. 2 Satz 2 bei diesem Allgemein-Verbraucherdarlehen untersagt."
    s [sensitiveSource] (i.prohibitedSpecialData s)

def reviewFactorsRule (s : Session) (f : ReviewFactors) : Branch String :=
  branch "relevant-factors-appropriately-considered" "Die für die Rückzahlungswahrscheinlichkeit rechtlich relevanten Faktoren sind in dieser konkreten Prüfung angemessen berücksichtigt."
    s [factorsSource] (f.satisfies s)

def improperRelianceRule (s : Session) (v : PropertyReliance) : Branch String :=
  branch "main-reliance-on-property-value-prohibited" "Die hauptsächlich auf den geprüften Wertannahmen beruhende Prüfung fällt unter das Verbot im konkreten Immobiliar-Verbraucherdarlehen."
    s [propertyRelianceSource] (.all [v.chieflyBased s, .deny v.allowedPurpose])

def constructionExceptionRule (s : Session) (v : PropertyReliance) : Branch String :=
  branch "construction-or-renovation-exception"
    "Die besonders bezeugte Bau- oder Renovierungsbestimmung erfüllt die gesetzliche Ausnahme für die konkret bezeichnete Wohnimmobilie."
    s [propertyRelianceSource] (.all [v.chieflyBased s, v.allowedPurpose])

def qualifyingSourceRule (s : Session) (i : Item) : Branch String :=
  branch "source-qualified-for-credit-information" "Die konkrete Prüfungsinformation stammt aus einer einschlägigen zugelassenen internen oder externen Quelle."
    s [sourcesSource] (i.relevantSource s)

def socialNetworkInformationRule (s : Session) (i : Item) : Branch String :=
  branch "information-from-excluded-social-network"
    "Die konkret aus sozialen Netzwerken erhobene Information unterfällt dem gesetzlichen Erhebungsausschluss bei dieser Kreditwürdigkeitsprüfung."
    s [networksSource] (i.fromSocialNetwork s)

def databaseDutyRule (s : Session) (d : DatabaseConsultation) : Branch String :=
  branch "necessary-database-query" "Für die konkret benötigten Angaben ist die rechtlich notwendige Datenbankabfrage erforderlich."
    s [databaseSource] (d.scope s)

def databaseQueriedRule (s : Session) (d : DatabaseConsultation) : Branch String :=
  branch "necessary-database-actually-queried" "Die konkret notwendige Datenbank wurde für genau die maßgeblichen Informationen tatsächlich abgefragt."
    s [databaseSource] (d.complied s)

def brokerInfoDutyRule (s : Session) (m : BrokerInformation) : Branch String :=
  branch "consider-relevant-broker-information" "Die bezeugte Auskunft an den Darlehensvermittler ist bei dieser Prüfung zu berücksichtigen."
    s [brokerSource] (m.scope s)

def brokerInfoConsideredRule (s : Session) (m : BrokerInformation) : Branch String :=
  branch "relevant-broker-information-considered" "Die konkret an den Darlehensvermittler erteilte Auskunft wurde berücksichtigt."
    s [brokerSource] (.all [m.scope s,
      fact brokerSource "Diese Auskunft ist in die konkrete Kreditwürdigkeitsprüfung eingegangen" m.properlyTakenIntoAccount])

def verificationRule (s : Session) (i : Item) (v : Verification) : Branch String :=
  branch "information-reasonably-verified" "Die konkret zugeordnete Prüfungsinformation ist angemessen rechtlich überprüft."
    s [verifySource] (.all [v.scope i s verifySource,
      fact verifySource "Die Prüfung dieses konkreten Datums ist rechtlich angemessen erfolgt" v.appropriateVerificationDone])

def independentDocumentRule (s : Session) (i : Item) (v : Verification) : Branch String :=
  branch "independent-documents-inspected-as-required" "Die konkret erforderlichen unabhängig nachprüfbaren Unterlagen sind eingesehen worden."
    s [documentsSource] (v.documentInspection i s)

def procedureDefinedRule (s : Session) (a : ReviewArchive) : Branch String :=
  branch "procedures-and-inputs-defined" "Verfahren und Angaben, auf denen die beurteilte Prüfung beruht, sind konkret festgelegt."
    s [defineSource] (.all [a.scope s defineSource,
      fact defineSource "Verfahren und Angaben dieser Prüfung wurden konkret festgelegt" a.proceduresAndDataDefined])

def proceduresDocumentedRule (s : Session) (a : ReviewArchive) : Branch String :=
  branch "procedures-and-inputs-documented" "Die gesetzlich bestimmten Verfahren und Angaben sind für die bezeichnete Prüfung dokumentiert."
    s [documentSource] (.all [a.scope s documentSource,
      fact documentSource "Verfahren und Angaben sind im bezeichneten Umfang dokumentiert" a.proceduresAndDataDocumented])

def recordsRetainedRule (s : Session) (a : ReviewArchive) : Branch String :=
  branch "review-documentation-retained" "Die einschlägige Dokumentation wird bis zum konkret ausgewiesenen Zeitpunkt aufbewahrt."
    s [retainSource] (.all [a.scope s retainSource,
      fact retainSource "Dokumentation ist im konkret zugeordneten Umfang bis zum Bewertungszeitpunkt aufbewahrt"
        a.availableThroughAsOf])

def privacyReservationRule (s : Session) : Branch String :=
  branch "data-protection-continues"
    "Für die betrachtete Kreditwürdigkeitsprüfung bleiben die eigenständigen Datenschutzbestimmungen in ihrem jeweiligen Anwendungsbereich wirksam."
    s [privacySource] (s.scope privacySource)

inductive AppraiserOrigin where
  | internal | external | unidentified | disputed
  deriving Repr

structure Appraisal where
  c : LoanCase
  loan : LoanRef
  valuation : String
  property : String
  performed : Observation
  involvingResidentialProperty : Evidence := .unknown
  usesPropertyAsSecurityForThisLoan : Evidence := .unknown
  reliableValuationStandardsApplied : Evidence := .unknown
  origin : AppraiserOrigin
  appraiser : String
  professionallyCompetent : Evidence := .unknown
  independentFromLendingProcess : Evidence := .unknown
  enabledToPerformObjectiveValuation : Evidence := .unknown
  archived : Observation := .unknown
  medium : Medium := .unknown
  durableCopyCoversThisAppraisal : Evidence := .unknown
  retainedThroughAsOf : Evidence := .unknown
  deriving Repr

def Appraisal.scope (a : Appraisal) (sr : String) : Guard :=
  a.c.credit.context.sameLoan a.loan sr "Konkrete Immobilienbewertung" (.all [
    a.c.scope sr, a.c.credit.immovable, a.c.credit.hasSecurity,
    .check "Objekt und zugeordnete Immobilienbewertung sind identifiziert"
      (!a.valuation.isEmpty && !a.property.isEmpty),
    a.performed.seen a.c.credit.context.asOf "Konkret zugeordnete Bewertung durch den Darlehensgeber" [sr]])

private def appraisal (id text : String) (a : Appraisal) (source : String) (g : Guard) : Branch String :=
  ⟨"consumer-appraisal-standards-" ++ id, [source], a.c.credit.context.subject, text, g,
    if g.established then mark a.performed else none⟩

def valuationStandardRule (a : Appraisal) : Branch String :=
  appraisal "reliable-standards-for-residential-appraisal"
    "Bei der Bewertung dieser Wohnimmobilie wurden die rechtlich erforderlichen zuverlässigen Standards angewendet."
    a standardSource (.all [a.scope standardSource,
      fact standardSource "Bewertung betrifft die konkret bezeichnete Wohnimmobilie" a.involvingResidentialProperty,
      fact standardSource "Die rechtlich erforderlichen zuverlässigen Bewertungsstandards wurden tatsächlich angewendet"
        a.reliableValuationStandardsApplied])

def qualifiedAppraiserRule (a : Appraisal) : Branch String :=
  appraisal "competence-and-independence-of-appraiser"
    "Die bezeugte interne oder externe gutachtende Person war fachlich kompetent und so unabhängig, dass sie objektiv bewerten konnte."
    a appraiserSource (.all [a.scope appraiserSource,
      .check "Konkrete für den Darlehensgeber bewertende Person ist bezeichnet" !a.appraiser.isEmpty,
      fact appraiserSource "Gutachtende Person ist rechtlich dem internen oder externen Kreis für den Darlehensgeber zugeordnet"
        (match a.origin with | .internal | .external => .yes | .unidentified => .unknown | .disputed => .disputed),
      fact appraiserSource "Fachliche Kompetenz gerade für dieses Gutachten ist belegt" a.professionallyCompetent,
      fact appraiserSource "Gutachtende Person ist vom beurteilten Darlehensvergabeprozess ausreichend unabhängig"
        a.independentFromLendingProcess,
      fact appraiserSource "Dadurch kann in diesem Fall eine objektive Immobilienbewertung vorgenommen werden"
        a.enabledToPerformObjectiveValuation])

def appraisalArchivedRule (a : Appraisal) : Branch String :=
  appraisal "valuation-on-durable-medium-retained"
    "Die konkret zugeordnete Bewertung der sichernden Immobilie liegt dokumentiert auf einem dauerhaften Datenträger vor und ist aufbewahrt."
    a appraisalArchiveSource (.all [a.scope appraisalArchiveSource,
      fact appraisalArchiveSource "Die bewertete Immobilie dient gerade diesem Immobiliar-Verbraucherdarlehen als Sicherheit"
        a.usesPropertyAsSecurityForThisLoan,
      a.archived.seen a.c.credit.context.asOf "Bewertung wurde auf dem konkret bezeichneten Träger dokumentiert" [appraisalArchiveSource],
      afterOrAt a.archived a.performed appraisalArchiveSource "Dokumentation erfolgte bei oder nach der konkreten Bewertung",
      a.medium.durable appraisalArchiveSource,
      fact appraisalArchiveSource "Dokumentation bildet die konkret bezeichnete Bewertung ab" a.durableCopyCoversThisAppraisal,
      fact appraisalArchiveSource "Die beweisbare Dokumentation wird bis zum beurteilten Zeitpunkt aufbewahrt" a.retainedThroughAsOf])

namespace Examples

private def day (d : Std.Time.Day.Ordinal) : Moment := ⟨Std.Time.PlainDate.ofYearMonthDayClip 2026 12 d, 0⟩
private def t (d : Std.Time.Day.Ordinal) : Observation := .occurred (day d)
private def prior : Moment := ⟨Std.Time.PlainDate.ofYearMonthDayClip 2026 11 19, 0⟩
private def ref : LoanRef := ⟨"Darlehen W98", "Bank Immo T3", "Alina A23"⟩
private def ctx : ConsumerLoanScope.Context :=
  ⟨ref, day 10, day 24, .concluded, .given .yes, .given .yes, .yes, .yes, .yes⟩
private def plain : ConsumerLoanScope.Facts :=
  ⟨ctx, .yes, .absent .yes, .absent .yes, .absent .yes, .absent .yes, .absent .yes, .absent .yes,
    ⟨none, .yes⟩, .absent .yes⟩
private def credit : LoanCase := ⟨plain, "Prüfungskontext W98", .contract, .absent .yes⟩
private def secured : LoanCase := { credit with credit := { plain with
  security := .recorded ⟨ref, "Ledgerhypothek W98", .groundLien, .yes⟩ } }
private def landPurposeOnly : LoanCase := { credit with credit := { plain with
  landPurpose := .recorded ⟨ref, "Wohnimmobilie Haus W98", .existingBuildingOwnership, .acquire, .yes⟩ } }
private def old := { credit with credit := { plain with context := { ctx with atTime := prior } } }
private def recorded : ReviewRecord :=
  ⟨ref, credit.caseId, "Tatsächlich erfasste Kreditwürdigkeitsprüfung W98", t 7, .unknown, .unknown, .unknown⟩
private def session : Session := Session.ofReview credit recorded .yes
private def mortgage : Session := Session.ofReview secured recorded .yes
private def joint : JointBorrowers := ⟨recorded.review, [ref.borrower, "Boris B23"], .yes, .yes⟩
private def income : Item := {
  loan := ref, review := recorded.review, id := "Einkommensbeleg A-7", kind := .income, sensitivity := .ordinary,
  origin := .borrowerDisclosure, collected := t 4, linkedToThisBorrowerAndReview := .yes, usedAsBasisInThisReview := .yes,
  relevantAndAccurate := .yes, necessaryForTheReview := .yes, collectionProportionateForTypeTermAmountAndRisks := .yes,
  sourceIsRelevantToThisInformation := .yes }
private def expenses : Item := { income with id := "Ausgabenbeleg B-7", kind := .expenses, origin := .externalRelevant }
private def sensitive : Item := { income with id := "Rechtlich besonders geschützte Datenposition", sensitivity := .specialUnderArticleNineOne }
private def social : Item := { income with id := "Eintrag aus einem sozialen Netzwerk", origin := .socialNetwork }
private def basis : InformationBasis := ⟨session.review, [income, expenses], .yes⟩
private def factors : ReviewFactors := ⟨session.review, .yes, .yes⟩
private def reliance : PropertyReliance := ⟨session.review, "Haus W98", .yes, .no, .yes, .no, .other⟩
private def database : DatabaseConsultation := ⟨ref, session.review, "Konkrete Referenzdatenbank X8", .yes, t 3, .yes⟩
private def broker : BrokerInformation := ⟨ref, session.review, "Kreditvermittlung V8", t 4, .yes⟩
private def verified : Verification := ⟨income.id, .yes, .yes, t 6, .yes⟩
private def archive : ReviewArchive := ⟨ref, session.review, "Dokumentierte Kreditprüfakte R8", .yes, .yes, .yes⟩
private def value : Appraisal := {
  c := secured, loan := ref, valuation := "Bewertung W98-S", property := "Wohnimmobilie Haus W98", performed := t 5,
  involvingResidentialProperty := .yes, usesPropertyAsSecurityForThisLoan := .yes, reliableValuationStandardsApplied := .yes,
  origin := .external, appraiser := "Sachverständiger U-A", professionallyCompetent := .yes, independentFromLendingProcess := .yes,
  enabledToPerformObjectiveValuation := .yes, archived := t 6, medium := .paper, durableCopyCoversThisAppraisal := .yes,
  retainedThroughAsOf := .yes }
private def isOpen (b : Branch String) : Bool := !b.supported && !(b.guard.established false)

set_option maxRecDepth 8192
set_option maxHeartbeats 9700000

theorem relevantDataAndJointBorrowersRequireTheirOwnEvidence :
    (jointBorrowersRule session joint).supported = true ∧
    (jointBorrowersAssessedRule session joint).supported = true ∧
    (jointBorrowersRule session { joint with borrowers := [ref.borrower, ref.borrower] }).guard.established false = true ∧
    isOpen (jointBorrowersRule session { joint with exactlyAllBorrowersForThisLoan := .unknown }) = true ∧
    isOpen (jointBorrowersRule session { joint with exactlyAllBorrowersForThisLoan := .no }) = true ∧
    (informationBasisRule session basis).supported = true ∧
    (informationQualityRule session income).supported = true ∧
    (informationQualityRule session { income with collectionProportionateForTypeTermAmountAndRisks := .no }).guard.established false = true ∧
    isOpen (informationBasisRule session { basis with items := [income, income] }) = true ∧
    (specialDataRule session sensitive).supported = true ∧
    (specialDataRule mortgage sensitive).guard.established false = true ∧
    isOpen (specialDataRule session { sensitive with sensitivity := .unknown }) = true ∧
    (reviewFactorsRule session factors).supported = true := by decide

theorem appraisalPurposeAndSourcesKeepTheirStatutoryLimits :
    (improperRelianceRule mortgage reliance).supported = true ∧
    (improperRelianceRule mortgage { reliance with purpose := .renovation }).guard.established false = true ∧
    (constructionExceptionRule mortgage { reliance with purpose := .construction }).supported = true ∧
    isOpen (improperRelianceRule mortgage { reliance with purpose := .unknown }) = true ∧
    (improperRelianceRule session reliance).guard.established false = true ∧
    (qualifyingSourceRule session income).supported = true ∧
    (qualifyingSourceRule session { income with origin := .lenderInternal, sourceIsRelevantToThisInformation := .no }).guard.established false = true ∧
    (socialNetworkInformationRule session social).supported = true ∧
    (qualifyingSourceRule session social).guard.established false = true ∧
    (databaseDutyRule session database).supported = true ∧
    (databaseQueriedRule session database).supported = true ∧
    (databaseQueriedRule session { database with actuallyConsulted := t 9 }).guard.established false = true := by decide

theorem intermediaryInputsAndActualVerificationRemainSeparate :
    (brokerInfoDutyRule session broker).supported = true ∧
    (brokerInfoConsideredRule session broker).supported = true ∧
    (brokerInfoConsideredRule session { broker with properlyTakenIntoAccount := .no }).guard.established false = true ∧
    (verificationRule session income verified).supported = true ∧
    (independentDocumentRule session income verified).supported = true ∧
    isOpen (independentDocumentRule session income { verified with forInformation := expenses.id }) = true ∧
    (procedureDefinedRule session archive).supported = true ∧
    (proceduresDocumentedRule session archive).supported = true ∧
    (recordsRetainedRule session archive).supported = true ∧
    (recordsRetainedRule session { archive with availableThroughAsOf := .no }).guard.established false = true ∧
    (privacyReservationRule session).supported = true ∧
    (privacyReservationRule (Session.ofReview old recorded .yes)).guard.established false = true := by decide

theorem securedAssessmentNeedsReliabilityCompetenceIndependenceAndRetention :
    (valuationStandardRule value).supported = true ∧
    (qualifiedAppraiserRule value).supported = true ∧
    (qualifiedAppraiserRule { value with origin := .internal }).supported = true ∧
    (qualifiedAppraiserRule { value with independentFromLendingProcess := .no }).guard.established false = true ∧
    (appraisalArchivedRule value).supported = true ∧
    (appraisalArchivedRule { value with usesPropertyAsSecurityForThisLoan := .no }).guard.established false = true ∧
    (appraisalArchivedRule { value with archived := t 4 }).guard.established false = true ∧
    (valuationStandardRule { value with c := landPurposeOnly }).guard.established false = true := by decide

private def demo (id text : String) (findings : List (Branch String)) (issues : List String := []) : PackageCase :=
  ⟨"PS-" ++ id, text, findings, ctx.evaluationMark, [], issues⟩

def package : Package := {
  id := "consumer-credit-review-standards"
  title := "Datengrundlage und Immobilienbewertung bei der Kreditwürdigkeitsprüfung (§§ 505b und 505c BGB)"
  cases := [
    demo "GEMEINSAME-RUECKZAHLUNGSFAEHIGKEIT" "Die beiden vorgesehenen Darlehensnehmer sind vollständig identifiziert. Die Kreditwürdigkeitsprüfung erfasst ihre gemeinsame Rückzahlungsfähigkeit."
      [jointBorrowersRule session joint, jointBorrowersAssessedRule session joint],
    demo "DOPPELTE-PERSON-NUR-EINE-BETEILIGTE" "Die Hilfsliste enthält denselben Namen doppelt. In der vollständigen Fallakte ist nur eine Person als Darlehensnehmerin belegt."
      [jointBorrowersRule session { joint with borrowers := [ref.borrower, ref.borrower] }],
    demo "TEILERHEBUNG-DER-DARLEHENSNEHMER" "Die Bewerberliste ist nachweislich unvollständig. Die genaue Gruppe für die gemeinsame Prüfung bleibt offen."
      [jointBorrowersRule session { joint with exactlyAllBorrowersForThisLoan := .no },
        jointBorrowersAssessedRule session { joint with exactlyAllBorrowersForThisLoan := .no }],
    demo "EINSCHLAEGIGE-UND-VOLLSTAENDIGE-INFORMATION" "In der synthetischen vollständigen Prüfungsakte sind Einkommen und Ausgaben als die konkret notwendigen Umstände zugeordnet und rechtlich verhältnismäßig erhoben."
      [informationQualityRule session income, informationBasisRule session basis, reviewFactorsRule session factors],
    demo "UNVERHAELTNISMAESSIGE-INFORMATION" "Die Erhebung der bezeichneten zusätzlichen Information steht nach der rechtlichen Bewertung außer Verhältnis zu Art, Dauer, Höhe und Risiken des Darlehens."
      [informationQualityRule session { income with collectionProportionateForTypeTermAmountAndRisks := .no }],
    demo "GESCHUETZTE-DATENKATEGORIE-ALLGEMEIN" "Eine beigebrachte Kategorie ist rechtlich als besonders geschützt nach Art. 9 Abs. 1 DSGVO eingeordnet. Die tatsächliche Prüfung betrifft ein Allgemein-Verbraucherdarlehen."
      [specialDataRule session sensitive, privacyReservationRule session],
    demo "GESCHUETZTE-DATENKATEGORIE-IMMOBILIAR" "Die besonders geschützte Kategorie betrifft dieses Mal ein Immobiliar-Verbraucherdarlehen. Die eigenständige Datenschutzprüfung bleibt offen."
      [specialDataRule mortgage sensitive, privacyReservationRule mortgage],
    demo "BEWERTUNG-HAUPTSAECHLICH-ERWARTETE-WERTSTEIGERUNG" "In dem bezeugten Immobiliar-Verbraucherdarlehen stützt sich die Kreditprüfung hauptsächlich auf erwartete Wertsteigerung. Ein Bau- oder Renovierungszweck ist ausdrücklich ausgeschlossen."
      [improperRelianceRule mortgage reliance, constructionExceptionRule mortgage reliance],
    demo "BAU-ALS-EIGENSTAENDIGE-AUSNAHME" "Die rechtlich genau zugeordnete Wohnimmobilie soll mit diesem Darlehen gebaut werden."
      [improperRelianceRule mortgage { reliance with purpose := .construction },
        constructionExceptionRule mortgage { reliance with purpose := .construction }],
    demo "BAU-ODER-RENOVIERUNGSZWECK-OFFEN" "Die Prüfung stützt sich hauptsächlich auf die Wertannahme. Ob das Darlehen zum Bau oder zur Renovierung dient, ist offen."
      [improperRelianceRule mortgage { reliance with purpose := .unknown }],
    demo "EINSCHLAEGIGE-AUSKUNFT-UND-SOZIALES-NETZWERK" "Eine geeignete Auskunft des Darlehensnehmers und eine aus einem sozialen Netzwerk erhobene Information werden getrennt zugeordnet."
      [qualifyingSourceRule session income, socialNetworkInformationRule session social],
    demo "INTERNE-QUELLE-SACHLICH-UNEINSCHLAEGIG" "Die konkret aus einer internen Datenquelle stammende Information ist für diese Prüfung sachlich nicht einschlägig."
      [qualifyingSourceRule session { income with origin := .lenderInternal, sourceIsRelevantToThisInformation := .no }],
    demo "ERFORDERLICHE-DATENBANKABFRAGE" "Für konkret erforderliche Informationen wurde die bezeichnete Datenbank rechtzeitig abgefragt."
      [databaseDutyRule session database, databaseQueriedRule session database],
    demo "DATENBANKABFRAGE-ERST-NACH-PRUEFUNG" "Die ausgewiesene Abfrage liegt zeitlich nach Abschluss der konkret beurteilten Prüfung."
      [databaseQueriedRule session { database with actuallyConsulted := t 9 }],
    demo "AUSKUNFT-AN-DARLEHENSVERMITTLER" "Die Auskunft an den konkret beteiligten Vermittler liegt vor und wurde in die Prüfung einbezogen."
      [brokerInfoDutyRule session broker, brokerInfoConsideredRule session broker],
    demo "EIGENSTAENDIG-NACHPRUEFBARE-UNTERLAGEN" "Der Darlehensgeber hat die konkret zugeordnete Information angemessen überprüft und die dafür bezeugt erforderlichen unabhängig nachprüfbaren Unterlagen tatsächlich eingesehen."
      [verificationRule session income verified, independentDocumentRule session income verified],
    demo "UNTERLAGEN-ZUR-ANDEREN-INFORMATION" "Die ausgewiesene Einsichtnahme bezieht sich auf eine andere in derselben Prüfung verwendete Information."
      [independentDocumentRule session income { verified with forInformation := expenses.id }],
    demo "PRUEFAKTE-FESTGELEGT-DOKUMENTIERT-AUFBEWAHRT" "Verfahren und Angaben wurden festgelegt, dokumentiert und werden bis zum Prüfzeitpunkt aufbewahrt."
      [procedureDefinedRule session archive, proceduresDocumentedRule session archive, recordsRetainedRule session archive],
    demo "PRUEFAKTE-DOKUMENTIERT-ABER-VERLOREN" "Die zugeordnete Dokumentation wurde erstellt, wurde aber nach bezeugtem Sachverhalt bis heute nicht aufbewahrt."
      [proceduresDocumentedRule session archive, recordsRetainedRule session { archive with availableThroughAsOf := .no }],
    demo "WOHNIMMOBILIE-ZUVERLAESSIG-UND-UNABHAENGIG-BEWERTET" "Die Wohnimmobilie dient dem Darlehen als Sicherheit. Zuverlässige Bewertung, fachlich kompetenter unabhängiger externer Gutachter und aufbewahrte Dokumentation sind belegt."
      [valuationStandardRule value, qualifiedAppraiserRule value, appraisalArchivedRule value],
    demo "INTERNE-BEWERTUNG-GEKOPPELT-AN-VERGABE" "Der Gutachter ist fachlich kompetent. Seine konkrete Bewertung ist jedoch nachweislich vom Darlehensvergabeprozess abhängig."
      [qualifiedAppraiserRule { value with origin := .internal, independentFromLendingProcess := .no }],
    demo "IMMOBILIARZWECK-OHNE-PFAND-ODER-REALLAST" "Der Vertrag dient rechtlich einem Immobilienerwerb, wird aber ohne Grundpfandrecht oder Reallast gewährt."
      [valuationStandardRule { value with c := landPurposeOnly }, qualifiedAppraiserRule { value with c := landPurposeOnly },
        appraisalArchivedRule { value with c := landPurposeOnly }],
    demo "BEWERTUNG-NICHT-AUFBEWAHRT" "Die Bewertung war auf einem zulässigen dauerhaften Datenträger dokumentiert. Die notwendige Aufbewahrung bis zum Prüfzeitpunkt fehlte."
      [appraisalArchivedRule { value with retainedThroughAsOf := .no }]]
}

end Examples

def package : Package := Examples.package

end GermanLegalLean.BGB.ConsumerCreditReviewStandards
