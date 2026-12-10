import GermanLegalLean.Statutes.BGB.DevelopmentContracts

namespace GermanLegalLean.BGB.DevelopmentPaymentSafeguards

open WorkContracts (fact gap WorkRef)
open AvoidanceGrounds (Moment)

abbrev paymentSource := "bgb.650v.1.installments-only-under-authorised-agreement"

inductive PropertyRecord where
  | entireProperty
  | unit (unitLegallyCreatedInRegister : Evidence)
  | unknown | disputed
  deriving Repr

def PropertyRecord.completed : PropertyRecord → Guard
  | .entireProperty => .top
  | .unit recorded => fact paymentSource "Das Wohnungs-, Teil- oder entsprechende Erbbaurecht ist im Grundbuch begründet" recorded
  | .unknown => gap paymentSource "Die Wohnungs- oder Teileigentumslage für dieses Objekt ist geprüft"
  | .disputed => fact paymentSource "Eintragung beziehungsweise Begründung der bezeichneten Einheit ist streitig" .disputed

inductive ReleaseOnNoncompletion where
  | cancellationAfterProgressPayment (guaranteedPromptly : Evidence)
  | lenderRepayment (allEligiblePaymentsUpToValueSecured : Evidence)
  | unavailable | unknown | disputed
  deriving Repr

def ReleaseOnNoncompletion.covered : ReleaseOnNoncompletion → Guard
  | .cancellationAfterProgressPayment promised =>
    fact paymentSource "Unverzügliche Löschung ist bei unvollendetem Bau nach Zahlung des dem Baufortschritt entsprechenden Betrags gesichert" promised
  | .lenderRepayment promised =>
    fact paymentSource "Vorbehalt des Kreditgebers deckt vertragsgemäße Zahlungen bis zum anteiligen Objektwert" promised
  | .unavailable => .bottom
  | .unknown => gap paymentSource "Freistellung oder zulässiger Rückzahlungsersatz bei unvollendetem Bau"
  | .disputed => fact paymentSource "Absicherung für den Fall der Nichtvollendung ist streitig" .disputed

structure EncumbranceRelease where
  seniorOrEqualNonassumedRightsCovered : Evidence := .unknown
  cancellationAfterFullPaymentSecured : Evidence := .unknown
  unfinished : ReleaseOnNoncompletion := .unknown
  statementsDeliveredToPurchaser : Evidence := .unknown
  availableAtNotarialConclusion : Evidence := .unknown
  referencedInNotarialAgreement : Evidence := .unknown
  deliveryObligationAndNecessaryContentStated : Evidence := .unknown
  deriving Repr

def EncumbranceRelease.ready (r : EncumbranceRelease) : Guard :=
  let available := fact paymentSource "Freistellungserklärungen lagen beim notariellen Vertragsschluss bereits vor" r.availableAtNotarialConclusion
  .all [
    fact paymentSource "Gleich- und vorrangige nicht zu übernehmende Grundpfandrechte sind für dieses Objekt erfasst" r.seniorOrEqualNonassumedRightsCovered,
    fact paymentSource "Unverzügliche Löschung nach Zahlung der geschuldeten Vertragssumme bei Fertigstellung ist gesichert" r.cancellationAfterFullPaymentSecured,
    r.unfinished.covered,
    fact paymentSource "Erforderliche Freistellungserklärungen wurden dem Auftraggeber ausgehändigt" r.statementsDeliveredToPurchaser,
    .any [.all [available,fact paymentSource "Der notarielle Vertrag nimmt auf bereits vorliegende Erklärungen Bezug" r.referencedInNotarialAgreement],
      .all [.deny available,fact paymentSource "Der Vertrag nennt Übergabepflicht und notwendigen Inhalt künftiger Erklärungen" r.deliveryObligationAndNecessaryContentStated]]]

inductive EncumbranceSituation where
  | noneAfterReview (noSeniorOrEqualNonassumedRights : Evidence)
  | securedRelease (details : EncumbranceRelease)
  | unknown | disputed
  deriving Repr

def EncumbranceSituation.ready : EncumbranceSituation → Guard
  | .noneAfterReview noneOwed =>
    fact paymentSource "Gleich- oder vorrangige nicht zu übernehmende Grundpfandrechte sind für dieses Vertragsobjekt ausgeschlossen" noneOwed
  | .securedRelease details => details.ready
  | .unknown => gap paymentSource "Vorrangige oder gleichrangige Belastungen und Sicherung ihrer Freistellung sind geprüft"
  | .disputed => fact paymentSource "Belastungen oder Freistellung des konkreten Grundstücks sind streitig" .disputed

inductive BuildingApproval where
  | permit (granted : Evidence)
  | officialConfirmation (permitNotMandatory confirmsPermissionOrDeemedGrant : Evidence)
  | developerConfirmation (permitNotMandatory officialFormUnavailable confirmsPermissionOrDeemedGrant : Evidence)
      (firstEligible : Option Moment) (receivedAndMonthLegallyCalculated : Evidence)
  | blocked | unknown | disputed
  deriving Repr

def BuildingApproval.ready (approval : BuildingApproval) (asOf : Moment) : Guard :=
  match approval with
  | .permit granted => fact paymentSource "Baugenehmigung für genau das betroffene Vorhaben ist erteilt" granted
  | .officialConfirmation noPermit confirms => .all [
    fact paymentSource "Eine zwingend vorgeschriebene Baugenehmigung ist für dieses Vorhaben entbehrlich" noPermit,
    fact paymentSource "Zuständige Behörde bestätigt Genehmigungsfiktion oder zulässigen Baubeginn" confirms]
  | .developerConfirmation noPermit noOfficial confirms eligibility month => .all [
    fact paymentSource "Eine zwingend vorgeschriebene Baugenehmigung ist für dieses Vorhaben entbehrlich" noPermit,
    fact paymentSource "Eine Bestätigung der Behörde ist rechtlich nicht vorgesehen" noOfficial,
    fact paymentSource "Der Bauträger bestätigt die Genehmigungsfiktion oder den rechtlich zulässigen Baubeginn" confirms,
    fact paymentSource "Der bestätigte Zeitablauf bemisst sich ab Eingang beim Auftraggeber nach der einschlägigen Monatsfrist" month,
    match eligibility with
    | some first => .check "Ein Monat seit Eingang der Bestätigung ist nach der zugeordneten Berechnung bereits abgelaufen"
      (first.noLaterThan asOf)
    | none => gap paymentSource "Rechtlich bestimmter erster Tag nach der Wartezeit"]
  | .blocked => .bottom
  | .unknown => gap paymentSource "Baugenehmigung, amtliche Bestätigung oder Ersatzbestätigung mit Monatsablauf"
  | .disputed => fact paymentSource "Bauordnungsrechtliche Freigabe ist streitig" .disputed

structure OrdinarySafeguards where
  contract : WorkRef
  securedTitle : Option DevelopmentContracts.TitleClaim
  reviewedAt : Option Tick
  otherwiseContractLegallyEffective : Evidence := .unknown
  allNecessaryApprovals : Evidence := .unknown
  notaryConfirmedBothInWriting : Evidence := .unknown
  developerMayWithdrawUnderContract : Evidence := .unknown
  priorityNoticeProperlyEntered : Evidence := .unknown
  propertyRecord : PropertyRecord := .unknown
  release : EncumbranceSituation := .unknown
  permit : BuildingApproval := .unknown
  deriving Repr

def OrdinarySafeguards.ready (b : OrdinarySafeguards) (c : DevelopmentContracts.Case) (asOf : Moment) : Guard :=
  if b.contract != c.review.ref || b.reviewedAt != asOf.tick? || b.reviewedAt.isNone then
    gap paymentSource "Sicherungs- und Genehmigungslage ist für diesen Vertrag am Zeitpunkt der Forderung belegt"
  else .all [
    (match c.title,b.securedTitle with
     | .duty claim _,some title =>
       if title == claim then .top else gap paymentSource "Vormerkung und Freistellung betreffen den genau bezeichneten Anspruch und dasselbe Vertragsobjekt"
     | _,_ => gap paymentSource "Anspruch und Vertragsobjekt der Grundbuchprüfung sind eindeutig zugeordnet"),
    fact paymentSource "Vertrag ist rechtswirksam" b.otherwiseContractLegallyEffective,
    fact paymentSource "Für den Vollzug notwendige Genehmigungen liegen vor" b.allNecessaryApprovals,
    fact paymentSource "Notar hat Wirksamkeit und Genehmigungslage schriftlich bestätigt" b.notaryConfirmedBothInWriting,
    .deny (fact paymentSource "Der Vertrag räumt dem Bauträger ein Rücktrittsrecht ein" b.developerMayWithdrawUnderContract),
    fact paymentSource "Die Vormerkung für diesen Anspruch ist an der vereinbarten Rangstelle eingetragen" b.priorityNoticeProperlyEntered,
    b.propertyRecord.completed,b.release.ready,b.permit.ready asOf]

inductive WaivingAuthority where
  | publicEntityOrPublicFund
  | merchant (listedInCommercialOrCooperativeRegister : Evidence) (registerExcerptShown : Evidence)
  | other | unknown | disputed
  deriving Repr

def WaivingAuthority.eligible (authority : WaivingAuthority) (c : DevelopmentContracts.Case) : Guard :=
  match authority with
  | .publicEntityOrPublicFund =>
    fact paymentSource "Auftraggeber ist juristische Person des öffentlichen Rechts oder öffentlich-rechtliches Sondervermögen"
      (match c.purchaserKind with
       | .publicEntityOrPublicFund => .yes
       | .naturalPerson _ | .otherLegalPerson => .no
       | .unknown => .unknown
       | .disputed => .disputed)
  | .merchant listed shown => .all [
    fact paymentSource "Auftraggeber ist als Kaufmann im Handels- oder Genossenschaftsregister eingetragen" listed,
    fact paymentSource "Auftraggeber weist die Kaufmannseigenschaft durch den zugeordneten Registerauszug nach" shown]
  | .other => .bottom
  | .unknown => gap paymentSource "Auftraggeber gehört zum Kreis der nach § 7 Abs. 2 MaBV zugelassenen Personen"
  | .disputed => fact paymentSource "Persönliche Ausnahme nach § 7 Abs. 2 MaBV ist streitig" .disputed

inductive AlternateGround where
  | reimbursementSecurity (coversAllCoveredClaims : Evidence) (formAndProviderCompliant : Evidence)
      (presentAtRelevantTimeOrReleasedLawfully : Evidence)
  | separateWaiver (authority : WaivingAuthority) (validAndDocumented : Evidence)
  | unavailable | unknown | disputed
  deriving Repr

structure AlternateSafeguards where
  contract : WorkRef
  reviewedAt : Option Tick
  ground : AlternateGround
  deriving Repr

def AlternateSafeguards.ready (s : AlternateSafeguards) (c : DevelopmentContracts.Case) (asOf : Moment) : Guard :=
  if s.contract != c.review.ref || s.reviewedAt != asOf.tick? || s.reviewedAt.isNone then
    gap paymentSource "Abweichende Sicherungsform und Sachstand sind genau diesem Vertrag und Forderungszeitpunkt zugeordnet"
  else match s.ground with
  | .reimbursementSecurity covers qualified valid => .all [
    fact paymentSource "Erbrachte Sicherheit erfasst alle einschlägigen Rückgewähr- und Auszahlungsansprüche des Auftraggebers" covers,
    fact paymentSource "Sicherungsform und Sicherungsgeber erfüllen die über § 7 MaBV einbezogenen Anforderungen" qualified,
    fact paymentSource "Sicherheit besteht oder wurde erst nach Erfüllung der erforderlichen Voraussetzungen und voller Fertigstellung rechtmäßig abgelöst" valid]
  | .separateWaiver authority documented => .all [
    authority.eligible c,fact paymentSource "Der Auftraggeber verzichtet nachweislich in einer gesonderten, einschlägigen Urkunde" documented]
  | .unavailable => .bottom
  | .unknown => gap paymentSource "Sicherheit oder besondere Freistellung nach § 7 MaBV"
  | .disputed => fact paymentSource "Abweichende Absicherung nach § 7 MaBV ist streitig" .disputed

end GermanLegalLean.BGB.DevelopmentPaymentSafeguards
