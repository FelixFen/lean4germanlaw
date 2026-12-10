import GermanLegalLean.Statutes.HGB.StorageContract

namespace GermanLegalLean.HGB.StorageDepositorDuties

abbrev dangerSource := "hgb.468.1.1.specific-danger-notice-in-text-form"
abbrev preparationSource := "hgb.468.1.2.packaging-marking-documents-and-information"
abbrev consumerPreparationSource := "hgb.468.2.1.1.warehouse-packs-consumer-goods"
abbrev consumerDangerSource := "hgb.468.2.1.2.informal-consumer-danger-notice"
abbrev adviceSource := "hgb.468.2.2.consumer-information-by-warehouse"
abbrev packagingLossSource := "hgb.468.3.1.1.loss-from-inadequate-packaging-or-marking"
abbrev dangerLossSource := "hgb.468.3.1.2.loss-from-omitted-danger-notice"
abbrev documentationLossSource := "hgb.468.3.1.3.loss-from-deficient-official-documents"
abbrev contributionSource := "hgb.468.3.2.warehouse-contribution-adjusts-liability"
abbrev faultSource := "hgb.468.4.1.consumer-liability-requires-fault"

structure Requirement where
  needed : Evidence
  complied : Evidence
  deriving Repr

def Requirement.met (r : Requirement) (topic source : String) : Guard := .any [
  .deny (.fact ("Erforderlichkeit: " ++ topic) r.needed [source]),
  .fact ("Erfüllung: " ++ topic) r.complied [source]]

structure Review where
  contract : StorageContract.Review
  consumer : Evidence
  dangerousGoods : Evidence
  specificDangerDisclosed : Evidence
  dangerNoticeTimely : Evidence
  inTextForm : Evidence
  generalDangerDisclosed : Evidence
  precautions : Requirement
  depositorPackaging : Requirement
  depositorMarking : Requirement
  warehousePackaging : Requirement
  warehouseMarking : Requirement
  careDocuments : Requirement
  careInformation : Requirement
  consumerAdvisedOnDangerDuty : Evidence
  officialRulesAdvice : Requirement
  deriving Repr

def Review.consumerStatus (r : Review) (source : String) : Guard :=
  .fact "Der Einlagerer ist Verbraucher für diesen Vertrag" r.consumer [source]

def Review.dangerStatus (r : Review) (source : String) : Guard :=
  .fact "Eingelagert werden soll ein von konkreter Gefahr betroffenes Gut" r.dangerousGoods [source]

def Review.requiredDetailedNotice (r : Review) : Guard := .all [
  r.contract.contractScope dangerSource,
  .deny (r.consumerStatus dangerSource),
  r.dangerStatus dangerSource]

def Review.properDetailedNotice (r : Review) : Guard := .all [
  r.requiredDetailedNotice,
  .fact "Die genaue Art der Gefahr wurde mitgeteilt" r.specificDangerDisclosed [dangerSource],
  .fact "Die Mitteilung erfolgte rechtzeitig" r.dangerNoticeTimely [dangerSource],
  .fact "Die Mitteilung wahrt die Textform" r.inTextForm [dangerSource],
  r.precautions.met "zu ergreifende Vorsichtsmaßnahmen mitteilen" dangerSource]

def Review.preparedByDepositor (r : Review) : Guard := .all [
  r.contract.contractScope preparationSource,
  .deny (r.consumerStatus preparationSource),
  r.depositorPackaging.met "Verpackung" preparationSource,
  r.depositorMarking.met "Kennzeichnung" preparationSource,
  r.careDocuments.met "Urkunden für die Pflichten des Lagerhalters" preparationSource,
  r.careInformation.met "Auskünfte für die Pflichten des Lagerhalters" preparationSource]

def Review.preparedByWarehouse (r : Review) : Guard := .all [
  r.contract.contractScope consumerPreparationSource,
  r.consumerStatus consumerPreparationSource,
  r.warehousePackaging.met "Verpackung durch den Lagerhalter" consumerPreparationSource,
  r.warehouseMarking.met "Kennzeichnung durch den Lagerhalter" consumerPreparationSource]

def Review.requiredConsumerNotice (r : Review) : Guard := .all [
  r.contract.contractScope consumerDangerSource,
  r.consumerStatus consumerDangerSource,
  r.dangerStatus consumerDangerSource]

def Review.properConsumerNotice (r : Review) : Guard := .all [
  r.requiredConsumerNotice,
  .fact "Der Verbraucher hat den Lagerhalter allgemein über die Gefahr unterrichtet"
    r.generalDangerDisclosed [consumerDangerSource]]

def Review.consumerWasAdvised (r : Review) : Guard := .all [
  r.contract.contractScope adviceSource,
  r.consumerStatus adviceSource,
  .fact "Der Lagerhalter hat den Verbraucher auf seine allgemeine Unterrichtungspflicht hingewiesen"
    r.consumerAdvisedOnDangerDuty [adviceSource],
  r.officialRulesAdvice.met "Hinweis auf zu beachtende Verwaltungsvorschriften" adviceSource]

inductive Cause where
  | inadequatePackagingOrMarking | omittedDangerNotice | deficientOfficialDocuments | other
  deriving BEq, Repr

def Cause.source : Cause → String
  | .inadequatePackagingOrMarking => packagingLossSource
  | .omittedDangerNotice => dangerLossSource
  | .deficientOfficialDocuments => documentationLossSource
  | .other => packagingLossSource

inductive Contribution where
  | none | share (warehouseBasisPoints : Nat) | unknown | disputed
  deriving Repr

structure Loss where
  review : Review
  cause : Cause
  attributablePackagingOrMarking : Evidence
  owedOfficialDocumentsOrInformation : Evidence
  officialDocumentsOrInformationDeficient : Evidence
  provenCausalLink : Evidence
  damageOrExpenseCents : Option Nat
  depositorFault : Evidence
  warehouseContribution : Contribution
  deriving Repr

def Loss.causalBreach (l : Loss) : Guard :=
  let source := l.cause.source
  match l.cause with
  | .inadequatePackagingOrMarking =>
      .fact "Ungenügende Verpackung oder Kennzeichnung fällt in den Pflichtenkreis des Einlagerers"
        l.attributablePackagingOrMarking [source]
  | .omittedDangerNotice => .any [
      .all [l.review.requiredDetailedNotice, .deny l.review.properDetailedNotice],
      .all [l.review.requiredConsumerNotice, .deny l.review.properConsumerNotice]]
  | .deficientOfficialDocuments => .all [
      .fact "Der Einlagerer schuldete gerade diese für amtliche Behandlung erforderlichen Urkunden oder Auskünfte"
        l.owedOfficialDocumentsOrInformation [source],
      .fact "Diese Urkunden oder Auskünfte fehlen, sind unvollständig oder unrichtig"
        l.officialDocumentsOrInformationDeficient [source]]
  | .other => .bottom

def Loss.ground (l : Loss) : Guard :=
  let source := l.cause.source
  .all [l.review.contract.contractScope source, l.causalBreach,
    .fact "Die konkrete Pflichtverletzung hat den Schaden oder die Aufwendungen verursacht"
      l.provenCausalLink [source],
    match l.damageOrExpenseCents with
    | some amount => .check "Es entstanden bezifferte Schäden oder Aufwendungen" (amount > 0)
    | none => .fact "Schäden oder Aufwendungen sind noch nicht beziffert" .unknown [source]]

def Loss.passesFaultThreshold (l : Loss) : Guard := .any [
  .deny (l.review.consumerStatus faultSource),
  .all [l.review.consumerStatus faultSource,
    .fact "Der Verbraucher hat die Verletzung zu vertreten" l.depositorFault [faultSource]]]

def Loss.hasWarehouseContribution (l : Loss) : Guard :=
  match l.warehouseContribution with
  | .none => .fact "Das Verhalten des Lagerhalters hat mitgewirkt" .no [contributionSource]
  | .share points =>
      if points > 10000 then .fact "Die ermittelte Mitverursachungsquote liegt außerhalb des zulässigen Bereichs"
        .disputed [contributionSource]
      else .check "Das Verhalten des Lagerhalters hat mitgewirkt" (points > 0)
  | .unknown => .fact "Eine Mitverursachung des Lagerhalters ist ungeklärt" .unknown [contributionSource]
  | .disputed => .fact "Eine Mitverursachung des Lagerhalters ist streitig" .disputed [contributionSource]

def Loss.passesContributionThreshold (l : Loss) : Guard :=
  match l.warehouseContribution with
  | .share points =>
      if points > 10000 then l.hasWarehouseContribution
      else .check "Der Schadensbeitrag des Lagerhalters erreicht nicht die volle Quote" (points < 10000)
  | .none => .top
  | .unknown | .disputed => .deny l.hasWarehouseContribution

def Loss.recoverable (l : Loss) : Guard := .all [
  l.ground, l.passesFaultThreshold, l.passesContributionThreshold]

def Loss.recoverableFractionOfCent (l : Loss) : Option (Nat × Nat) :=
  if !l.recoverable.established then none
  else
    l.damageOrExpenseCents.map fun amount =>
      match l.warehouseContribution with
      | .share points => (amount * (10000 - points),10000)
      | _ => (amount,1)

def Loss.appliesGround (l : Loss) (cause : Cause) : Guard := .all [
  .check "Der haftungsbegründende Fall ist zugeordnet" (l.cause == cause), l.recoverable]

def Loss.consumerLiability (l : Loss) : Guard := .all [
  l.review.consumerStatus faultSource, l.recoverable]

def Loss.contributionAdjustment (l : Loss) : Guard := .all [
  l.ground, l.passesFaultThreshold, l.hasWarehouseContribution]

end GermanLegalLean.HGB.StorageDepositorDuties
