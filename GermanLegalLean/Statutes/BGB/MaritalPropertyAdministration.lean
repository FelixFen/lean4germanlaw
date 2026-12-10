import GermanLegalLean.Statutes.BGB.FamilySupport

namespace GermanLegalLean.BGB.MaritalPropertyAdministration

open FamilySupport
open MarriageImpediments (Key)
open KinshipAndParentage (Event)

abbrev statutoryRegimeSource := "bgb.1363.1.1.statutory-community-of-accrued-gains"
abbrev separateAssetsSource := "bgb.1363.2.1.assets-remain-separate"
abbrev laterAssetsSource := "bgb.1363.2.1.assets-acquired-after-wedding-remain-separate"
abbrev gainSettlementSource := "bgb.1363.2.2.equalize-gains-at-termination"
abbrev managementSource := "bgb.1364.1.separate-management-of-spouses-own-assets"
abbrev managementLimitsSource := "bgb.1364.1.management-subject-to-specific-statutory-limitations"
abbrev wholeCommitmentSource := "bgb.1365.1.1.prior-consent-to-commitment-over-whole-assets"
abbrev wholePerformanceSource := "bgb.1365.1.2.prior-consent-to-fulfilment-after-commitment-without-consent"
abbrev wholeCourtSource := "bgb.1365.2.1.court-replacement-for-whole-asset-transaction"
abbrev unilateralSource := "bgb.1367.1.unilateral-act-without-required-prior-consent-invalid"
abbrev sueSource := "bgb.1368.1.other-spouse-can-assert-rights-from-invalid-disposition"
abbrev householdDispositionSource := "bgb.1369.1.1.prior-consent-to-disposition-of-own-household-goods"
abbrev householdCommitmentSource := "bgb.1369.1.1.prior-consent-to-commitment-over-own-household-goods"
abbrev householdCourtSource := "bgb.1369.2.1.court-replacement-for-household-goods"
abbrev householdContractReferenceSource := "bgb.1369.3.1.corresponding-contract-approval"
abbrev householdUnilateralReferenceSource := "bgb.1369.3.1.corresponding-invalidity-of-unilateral-act"
abbrev householdSuitReferenceSource := "bgb.1369.3.1.corresponding-assertion-against-third-party"

inductive MaritalAgreementStatus where
  | noEffectiveDifferentAgreement (complete : Evidence)
  | effectiveDifferentAgreement (agreement : String) (legallyOperative : Evidence)
  | unknown | disputed
  deriving Repr

structure Regime where
  marriage : Couple
  marriedAt : Tick
  regimeReviewAt : Tick
  agreement : MaritalAgreementStatus
  deriving Repr

def Regime.operative (r : Regime) (source : String) : Guard :=
  .all [r.marriage.bound source,
    .check "Rechtlicher Güterstand wurde für den konkret bezeichneten Vorgang seit der Eheschließung geprüft"
      (r.regimeReviewAt == r.marriage.atTime && r.marriedAt ≤ r.regimeReviewAt),
    match r.agreement with
    | .noEffectiveDifferentAgreement e => fact source "Kein abweichender Ehevertrag verändert den gesetzlichen Güterstand zu diesem Zeitpunkt" e
    | .effectiveDifferentAgreement id .yes => .all [.check "Der wirksame Ehevertrag ist bezeichnet" !id.isEmpty,
      fact source "Kein abweichender Ehevertrag verändert den gesetzlichen Güterstand zu diesem Zeitpunkt" .no]
    | .effectiveDifferentAgreement _ .disputed | .disputed => fact source "Abweichender Ehevertrag oder seine Wirkung ist streitig" .disputed
    | .effectiveDifferentAgreement _ _ | .unknown => gap source "Das Bestehen eines wirksamen abweichenden Ehevertrags ist geklärt"]

def Regime.rule (r : Regime) : Branch String :=
  emit "statutory-community-of-accrued-gains-applies" r.marriage.marriage.marriage
    "Die Ehegatten leben im gesetzlichen Güterstand der Zugewinngemeinschaft."
    [statutoryRegimeSource] (r.operative statutoryRegimeSource) (some r.regimeReviewAt)

structure SpousesAsset where
  marriage : Key
  asset : String
  holder : String
  acquired : Event
  weddingAt : Tick
  heldSeparatelyByThisSpouse : Evidence := .unknown
  deriving Repr

def SpousesAsset.bound (a : SpousesAsset) (r : Regime) (source : String) : Guard := .all [
  r.operative source,
  .check "Vermögensgegenstand und Ehegatte sind der betreffenden Ehe und ihrem Zeitraum zugeordnet"
    (a.marriage == r.marriage.marriage && r.marriage.marriage.contains a.holder && !a.asset.isEmpty &&
      a.weddingAt == r.marriedAt),
  a.acquired.byCutoff source "Der konkret bezeichnete Vermögensgegenstand wurde bis zum geprüften Zeitpunkt erworben" r.regimeReviewAt,
  fact source "Der Vermögensgegenstand gehört aufgrund der zugrunde liegenden Rechtsvorgänge zum Einzelvermögen dieses Ehegatten"
    a.heldSeparatelyByThisSpouse]

def SpousesAsset.afterWedding (a : SpousesAsset) (r : Regime) : Guard := .all [
  a.bound r laterAssetsSource,
  match a.acquired.time with
  | some time =>
    if a.weddingAt == time then gap laterAssetsSource "Reihenfolge von Erwerb und Eheschließung bei gleicher Zeitmarke ist geprüft"
    else .check "Der konkrete Erwerb erfolgte nach der Eheschließung" (a.weddingAt < time)
  | none => gap laterAssetsSource "Erwerbszeitpunkt ist zur Eheschließung eingeordnet"]

def SpousesAsset.rules (a : SpousesAsset) (r : Regime) : List (Branch String) :=
  [emit "marital-regime-does-not-merge-the-specified-assets" a.asset
    "Die Zugewinngemeinschaft macht den zum Einzelvermögen gehörenden Gegenstand nicht zu gemeinschaftlichem Vermögen."
    [separateAssetsSource] (a.bound r separateAssetsSource) (some r.regimeReviewAt),
   emit "asset-acquired-after-wedding-remains-separate" a.asset
    "Auch der nach der Eheschließung erworbene Gegenstand wird durch die Zugewinngemeinschaft nicht zu gemeinschaftlichem Vermögen."
    [laterAssetsSource] (a.afterWedding r) (some r.regimeReviewAt),
   emit "spouse-manages-own-asset-independently" a.asset
    "Der Ehegatte verwaltet das bezeichnete Einzelvermögen selbständig."
    [managementSource] (a.bound r managementSource) (some r.regimeReviewAt),
   emit "specific-marital-property-limits-remain-relevant" a.asset
    "Die selbständige Verwaltung unterliegt bei einschlägigen Geschäften den bestimmten Beschränkungen der nachstehenden Vorschriften."
    [managementLimitsSource] (a.bound r managementLimitsSource) (some r.regimeReviewAt)]

structure EndOfRegime where
  marriage : Key
  docket : String
  ended : Event
  endsThisCommunityOfAccruedGains : Evidence := .unknown
  deriving Repr

def EndOfRegime.equalizationApplies (e : EndOfRegime) (r : Regime) : Guard :=
  let source := gainSettlementSource
  .all [r.operative source,
    .check "Beendigung betrifft die bezeichneten Ehegatten und genau den zuvor geltenden Güterstand"
      (e.marriage == r.marriage.marriage && !e.docket.isEmpty),
    e.ended.byCutoff source "Der konkret bezeichnete Güterstand wurde bis zur Bewertung beendet" r.marriage.asOf,
    fact source "Das Ereignis beendet rechtlich diese Zugewinngemeinschaft" e.endsThisCommunityOfAccruedGains,
    match e.ended.time with
    | some time => .check "Die Beendigung liegt nach dem Befund zur bestehenden Zugewinngemeinschaft" (r.regimeReviewAt < time)
    | none => gap source "Zeitpunkt der Beendigung ist bestimmt"]

def EndOfRegime.rule (e : EndOfRegime) (r : Regime) : Branch String :=
  emit "accrued-gains-equalization-triggered-at-end-of-regime" e.docket
    "Der in der Ehe erzielte Zugewinn ist wegen der rechtlichen Beendigung dieser Zugewinngemeinschaft nach den dafür geltenden Vorschriften auszugleichen."
    [gainSettlementSource] (e.equalizationApplies r) e.ended.time

inductive ProtectedSubject where
  | wholeAssets (legallyRelatesToAssetsAsAWhole : Evidence)
  | ownHouseholdGoods (household : String) (isHouseholdObjectOfThisMarriage exclusivelyOwnedByActingSpouse : Evidence)
  | outside | unknown | disputed
  deriving Repr

def ProtectedSubject.covered : ProtectedSubject → Guard
  | .wholeAssets e => fact wholeCommitmentSource "Das konkrete Geschäft erfasst das Vermögen des Ehegatten rechtlich im Ganzen" e
  | .ownHouseholdGoods name household owned => .all [
    .check "Gegenstand ist dem konkret bezeichneten ehelichen Haushalt zugeordnet" !name.isEmpty,
    fact householdDispositionSource "Der Gegenstand gehört rechtlich zum ehelichen Haushalt" household,
    fact householdDispositionSource "Der Gegenstand gehört dem handelnden Ehegatten" owned]
  | .outside => .bottom
  | .unknown => gap managementLimitsSource "Zuordnung des Geschäfts zu einem gesetzlichen Schutzbereich ist geklärt"
  | .disputed => fact managementLimitsSource "Zuordnung des Geschäfts zu einem gesetzlichen Schutzbereich ist streitig" .disputed

inductive TransactionKind where
  | undertake | disposeForExistingObligation | disposition | unilateral
  deriving BEq, Repr

structure ProtectedTransaction where
  marriage : Key
  id : String
  actor : String
  protectedSpouse : String
  otherParty : String
  asset : String
  atTime : Tick
  kind : TransactionKind
  subject : ProtectedSubject
  scopeLegallyApplicableWithAnyTransitionalRules : Evidence := .unknown
  deriving Repr

def ProtectedTransaction.inScope (f : ProtectedTransaction) (r : Regime) (source : String) : Guard := .all [
  r.operative source,r.marriage.between f.actor f.protectedSpouse source,
  .check "Geschäft, betroffenes Vermögen, Ehegatten, möglicher Dritter und Zeit sind konkret zugeordnet"
    (f.marriage == r.marriage.marriage && f.atTime == r.regimeReviewAt &&
      !f.id.isEmpty && !f.asset.isEmpty &&
      (if f.otherParty.isEmpty then f.kind == .unilateral else !r.marriage.marriage.contains f.otherParty)),
  fact source "Der konkret bezeichnete Schutzbereich des gepinnten Wortlauts gilt unter Einbeziehung des für dieses Geschäft relevanten Übergangsrechts"
    f.scopeLegallyApplicableWithAnyTransitionalRules,
  f.subject.covered]

inductive PriorPermission where
  | reviewed (transaction : String) (author : String) (atTime : Tick) (unrevokedConsentBeforeAct : Evidence)
  | unknown | disputed
  deriving Repr

def PriorPermission.covers (p : PriorPermission) (f : ProtectedTransaction) (source : String) : Guard :=
  match p with
  | .reviewed id spouse atTime found =>
    if id == f.id && spouse == f.protectedSpouse && atTime == f.atTime then
      fact source "Die rechtlich erforderliche Einwilligung lag für genau dieses Geschäft vor seiner Vornahme wirksam vor" found
    else gap source "Einwilligungsbefund betrifft das konkrete Geschäft und den richtigen Ehegatten zum beurteilten Zeitpunkt"
  | .unknown => gap source "Vorherige wirksame Einwilligung des anderen Ehegatten ist geklärt"
  | .disputed => fact source "Vorherige wirksame Einwilligung ist streitig" .disputed

structure LinkedCommitment where
  marriage : Key
  id : String
  fulfillment : String
  asset : String
  party : String
  earlierAt : Tick
  existsForThisPerformance : Evidence := .unknown
  enteredWithoutRequiredConsent : Evidence := .unknown
  deriving Repr

def LinkedCommitment.requiresPermissionToFulfill (a : LinkedCommitment) (f : ProtectedTransaction) (r : Regime) : Guard :=
  let source := wholePerformanceSource
  .all [f.inScope r source,
    .check "Die konkrete Erfüllung gehört zu einem früheren Verpflichtungsgeschäft mit demselben Dritten über denselben Gegenstand"
      (a.marriage == f.marriage && a.fulfillment == f.id && a.asset == f.asset && a.party == f.otherParty &&
        !a.id.isEmpty && a.id != f.id && a.earlierAt < f.atTime && f.kind == .disposeForExistingObligation),
    .check "Die Erfüllung betrifft ein Rechtsgeschäft über das Vermögen im Ganzen"
      (match f.subject with | .wholeAssets _ => true | _ => false),
    fact source "Die konkret bezeichnete frühere Verpflichtung ist der Erfüllung rechtlich zugeordnet"
      a.existsForThisPerformance,
    fact source "Das frühere Verpflichtungsgeschäft erfolgte ohne damals erforderliche Zustimmung"
      a.enteredWithoutRequiredConsent]

def LinkedCommitment.rules (a : LinkedCommitment) (f : ProtectedTransaction) (r : Regime)
    (p : PriorPermission) : List (Branch String) :=
  let due := a.requiresPermissionToFulfill f r
  let source := wholePerformanceSource
  [emit "whole-asset-performance-needs-independent-prior-consent" f.id
    "Die eigenständige Erfüllung des ohne erforderliche Zustimmung eingegangenen Verpflichtungsgeschäfts bedarf der Einwilligung für diesen Vorgang."
    [source] due (some f.atTime),
   emit "whole-asset-performance-consent-established" f.id
    "Die Zustimmungsvoraussetzung für die bezeichnete Erfüllung ist nachgewiesen."
    [source] (.all [due,p.covers f source]) (some f.atTime)]

def ProtectedTransaction.commitmentRequirement (f : ProtectedTransaction) (r : Regime) : Guard :=
  let src := match f.subject with | .ownHouseholdGoods .. => householdCommitmentSource | _ => wholeCommitmentSource
  .all [f.inScope r src,.check "Geprüft wird das Verpflichtungsgeschäft" (f.kind == .undertake)]

def ProtectedTransaction.householdDispositionRequirement (f : ProtectedTransaction) (r : Regime) : Guard := .all [
  f.inScope r householdDispositionSource,
  .check "Geprüft wird die Verfügung über einen Gegenstand des ehelichen Haushalts"
    ((f.kind == .disposition || f.kind == .disposeForExistingObligation) &&
      (match f.subject with | .ownHouseholdGoods .. => true | _ => false))]

def ProtectedTransaction.requirementRules (f : ProtectedTransaction) (r : Regime) (p : PriorPermission) : List (Branch String) :=
  let source := match f.subject with | .ownHouseholdGoods .. => householdCommitmentSource | _ => wholeCommitmentSource
  let commitment := f.commitmentRequirement r
  let disposition := f.householdDispositionRequirement r
  [emit "protected-commitment-needs-prior-consent" f.id
    "Für das bezeichnete Verpflichtungsgeschäft ist die vorherige Zustimmung des anderen Ehegatten erforderlich."
    [source] commitment (some f.atTime),
   emit "protected-commitment-prior-consent-established" f.id
    "Für genau dieses Verpflichtungsgeschäft wurde die erforderliche vorherige Zustimmung wirksam erteilt."
    [source] (.all [commitment,p.covers f source]) (some f.atTime)] ++
  match f.subject with
  | .ownHouseholdGoods .. =>
    [emit "disposition-of-own-household-object-needs-prior-consent" f.id
      "Die Verfügung über den eigenen Haushaltsgegenstand bedarf einer auf sie bezogenen Einwilligung."
      [householdDispositionSource] disposition (some f.atTime),
     emit "disposition-of-own-household-object-consent-established" f.id
      "Die für genau diese Verfügung erforderliche vorherige Zustimmung ist nachgewiesen."
      [householdDispositionSource] (.all [disposition,p.covers f householdDispositionSource]) (some f.atTime)]
  | _ => []

inductive Prevention where
  | illness | absence | neither | unknown | disputed
  deriving Repr

def Prevention.qualifies : Prevention → Evidence
  | .illness | .absence => .yes
  | .neither => .no
  | .unknown => .unknown
  | .disputed => .disputed

structure CourtApplication where
  marriage : Key
  transaction : String
  docket : String
  court : String
  applicant : String
  received : Event
  properlyFiledAtFamilyCourt : Evidence := .unknown
  unreasonablyRefused : Evidence := .unknown
  prevented : Prevention := .unknown
  dangerInDelay : Evidence := .unknown
  consistentWithProperManagement : Evidence := .unknown
  deriving Repr

def CourtApplication.bound (a : CourtApplication) (f : ProtectedTransaction) (r : Regime) (source : String) : Guard :=
  .all [f.inScope r source,
    .check "Der Ehegatte hat in Bezug auf genau dieses Geschäft einen konkreten Antrag beim Familiengericht gestellt"
      (a.marriage == f.marriage && a.transaction == f.id && a.applicant == f.actor && !a.docket.isEmpty && !a.court.isEmpty),
    a.received.byCutoff source "Antrag wurde bis zum Stichtag gestellt" r.marriage.asOf,
    fact source "Familiengerichtlicher Antrag ist für genau dieses Geschäft verfahrensrechtlich zugeordnet" a.properlyFiledAtFamilyCourt]

def CourtApplication.replacementAvailable (a : CourtApplication) (f : ProtectedTransaction) (r : Regime) : Guard :=
  let refusal := fun source => fact source "Die Zustimmung wurde vom anderen Ehegatten ohne ausreichenden Grund verweigert" a.unreasonablyRefused
  let impeded := fun source => fact source "Der andere Ehegatte konnte wegen Krankheit oder Abwesenheit keine Erklärung abgeben" a.prevented.qualifies
  match f.subject with
  | .wholeAssets _ =>
    .all [a.bound f r wholeCourtSource,
      fact wholeCourtSource "Das konkret geprüfte Rechtsgeschäft entspricht einer ordnungsmäßigen Verwaltung" a.consistentWithProperManagement,
      .any [refusal wholeCourtSource,.all [impeded wholeCourtSource,
        fact wholeCourtSource "Mit weiterem Aufschub ist im konkret geprüften Fall Gefahr verbunden" a.dangerInDelay]]]
  | .ownHouseholdGoods .. => .all [a.bound f r householdCourtSource,
      .any [refusal householdCourtSource,impeded householdCourtSource]]
  | _ => f.subject.covered

def CourtApplication.rule (a : CourtApplication) (f : ProtectedTransaction) (r : Regime) : Branch String :=
  let source := match f.subject with | .ownHouseholdGoods .. => householdCourtSource | _ => wholeCourtSource
  emit "family-court-may-replace-missing-spousal-permission" a.docket
    "Das Familiengericht kann aufgrund des zugeordneten Antrags die erforderliche Zustimmung für genau dieses Geschäft ersetzen."
    [source] (a.replacementAvailable f r) a.received.time

def ProtectedTransaction.unilateralInvalid (f : ProtectedTransaction) (r : Regime) (p : PriorPermission) : Guard := .all [
  f.inScope r unilateralSource,.check "Geprüft wird das tatsächlich vorgenommene einseitige Rechtsgeschäft" (f.kind == .unilateral),
  .deny (p.covers f unilateralSource)]

def ProtectedTransaction.unilateralRule (f : ProtectedTransaction) (r : Regime) (p : PriorPermission) : Branch String :=
  let sources := match f.subject with | .ownHouseholdGoods .. => [unilateralSource,householdUnilateralReferenceSource] | _ => [unilateralSource]
  emit "protected-unilateral-act-is-invalid-without-required-prior-consent" f.id
    "Das bezeichnete einseitige Rechtsgeschäft ist wegen fehlender erforderlicher Einwilligung unwirksam."
    sources (f.unilateralInvalid r p) (some f.atTime)

structure InvalidDispositionClaim where
  marriage : Key
  affectedAct : String
  claimant : String
  defendant : String
  remedy : String
  rightsAriseFromInvalidityOfThisDisposition : Evidence := .unknown
  requiredConsentStillAbsentWhenJudiciallyAsserted : Evidence := .unknown
  deriving Repr

def InvalidDispositionClaim.maySue (a : InvalidDispositionClaim) (f : ProtectedTransaction) (r : Regime) : Guard :=
  .all [f.inScope r sueSource,
    .check "Es geht um eine tatsächlich vorgenommene Verfügung und den zugeordneten anderen Ehegatten gegen den beteiligten Dritten"
      ((f.kind == .disposition || f.kind == .disposeForExistingObligation) && a.marriage == f.marriage &&
        a.affectedAct == f.id && a.claimant == f.protectedSpouse && a.defendant == f.otherParty && !a.remedy.isEmpty),
    fact sueSource "Die rechtlich erforderliche Zustimmung zur genau bezeichneten Verfügung fehlt für diesen Prüfzeitpunkt"
      a.requiredConsentStillAbsentWhenJudiciallyAsserted,
    fact sueSource "Das geltend gemachte Recht ergibt sich gerade aus der Unwirksamkeit dieser Verfügung"
      a.rightsAriseFromInvalidityOfThisDisposition]

def InvalidDispositionClaim.rule (a : InvalidDispositionClaim) (f : ProtectedTransaction) (r : Regime) : Branch String :=
  let sources := match f.subject with | .ownHouseholdGoods .. => [sueSource,householdSuitReferenceSource] | _ => [sueSource]
  emit "other-spouse-may-judicially-assert-the-right-from-invalid-disposition" a.remedy
    "Der andere Ehegatte darf die gerade aus der Unwirksamkeit dieser Verfügung folgenden Rechte gegen den Dritten gerichtlich geltend machen."
    sources (a.maySue f r) (some r.marriage.asOf)

end GermanLegalLean.BGB.MaritalPropertyAdministration
