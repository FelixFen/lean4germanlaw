import GermanLegalLean.Statutes.HGB.CompanyRegister

namespace GermanLegalLean.HGB.FirmContinuationOnAcquisition

open BGB (PackageCase)
open BGB.AvoidanceGrounds (Moment Observation)
open CompanyRegister (Assessment)

abbrev acquisitionSource := "hgb.22.1.1.acquisition-of-existing-commercial-business"
abbrev consentSource := "hgb.22.1.1.explicit-permission-of-holder-or-heirs"
abbrev suffixSource := "hgb.22.1.1.continuation-with-or-without-successor-suffix"
abbrev temporarySource := "hgb.22.2.1.corresponding-application-to-lease-and-usufruct"

inductive TransferBasis where
  | interVivos | inheritance | usufruct | lease
  | comparable (likeLeaseOrUsufruct : Evidence)
  | other | unresolved
  deriving Repr

def TransferBasis.acquisition (b : TransferBasis) : Guard :=
  match b with
  | .interVivos | .inheritance => .top
  | .unresolved => .fact "Der Erwerb unter Lebenden oder von Todes wegen ist geklärt" .unknown [acquisitionSource]
  | _ => .bottom

def TransferBasis.temporaryTakeover (b : TransferBasis) : Guard :=
  match b with
  | .usufruct | .lease => .top
  | .comparable evidence =>
    .fact "Das Überlassungsverhältnis ist für die Betriebsübernahme mit Nießbrauch oder Pacht vergleichbar"
      evidence [temporarySource]
  | .unresolved => .fact "Die Grundlage der vorübergehenden Betriebsübernahme ist geklärt" .unknown [temporarySource]
  | _ => .bottom

structure Takeover where
  assessment : Assessment
  business : String
  priorFirm : String
  priorFirmCore : String
  formerHolder : String
  newHolder : String
  basis : TransferBasis
  priorCommercialBusiness : Evidence := .unknown
  operatedUnderPriorFirm : Evidence := .unknown
  transferCoversBusinessCore : Evidence := .unknown
  validTransfer : Evidence := .unknown
  transferAt : Observation := .unknown
  permissionEndedAt : Observation := .unknown
  deriving Repr

def Takeover.establishedAtReview (a : Takeover) (source : String) : Guard := .all [
  a.assessment.scope source,
  .check "Handelsgeschäft, bisherige Firma und verschiedene Unternehmensträger sind bezeichnet"
    (!a.business.isEmpty && !a.priorFirm.isEmpty && !a.priorFirmCore.isEmpty && !a.formerHolder.isEmpty &&
      !a.newHolder.isEmpty && a.formerHolder != a.newHolder),
  .fact "Das übernommene Unternehmen war bereits ein Handelsgeschäft" a.priorCommercialBusiness [source],
  .fact "Die bisherige Firma wurde für genau dieses Handelsgeschäft geführt" a.operatedUnderPriorFirm [source],
  .fact "Die Übernahme erfasst den Kern des bestehenden Handelsgeschäfts" a.transferCoversBusinessCore [source],
  .fact "Die Rechtsgrundlage der Übergabe ist wirksam" a.validTransfer [source],
  a.transferAt.seen a.assessment.asOf "Das Handelsgeschäft wurde zum Stichtag übernommen" [source],
  .deny (a.permissionEndedAt.seen a.assessment.asOf "Die konkrete Rechtsgrundlage der Betriebsführung ist bereits beendet" [source])]

def Takeover.acquired (a : Takeover) : Guard :=
  .all [a.establishedAtReview acquisitionSource, a.basis.acquisition]

def Takeover.temporary (a : Takeover) : Guard :=
  .all [a.establishedAtReview temporarySource, a.basis.temporaryTakeover]

inductive ConsentingParty where
  | formerHolder (id : String)
  | heirs (ofHolder : String) (authorisedToGiveConsent : Evidence)
  | other | unresolved
  deriving Repr

def ConsentingParty.mayConsent (c : ConsentingParty) (formerHolder : String) : Guard :=
  match c with
  | .formerHolder id => .check "Die Erklärung stammt vom bisherigen Geschäftsinhaber" (id == formerHolder)
  | .heirs id authorised => .all [
    .check "Die Erklärung stammt aus der Rechtsnachfolge des bisherigen Geschäftsinhabers" (id == formerHolder),
    .fact "Die nachgewiesenen Erben oder ihre Vertretung dürfen über die Fortführung entscheiden" authorised [consentSource]]
  | .other => .bottom
  | .unresolved => .fact "Die Berechtigung der zustimmenden Person ist ungeklärt" .unknown [consentSource]

structure Permission where
  byParty : ConsentingParty
  business : String
  firm : String
  acquirer : String
  expresslyAllowsContinuation : Evidence := .unknown
  effectiveForAcquirer : Evidence := .unknown
  effectiveAt : Observation := .unknown
  deriving Repr

def Permission.covers (p : Permission) (a : Takeover) : Guard := .all [
  p.byParty.mayConsent a.formerHolder,
  .check "Einwilligung, erworbenes Geschäft, fortgeführte Firma und Erwerber sind einander zugeordnet"
    (p.business == a.business && p.firm == a.priorFirm && p.acquirer == a.newHolder),
  .fact "Die Einwilligung in die Fortführung ist ausdrücklich erklärt" p.expresslyAllowsContinuation [consentSource],
  .fact "Die konkrete Einwilligung ist für diesen Erwerb rechtlich wirksam geworden" p.effectiveForAcquirer [consentSource],
  p.effectiveAt.seen a.assessment.asOf "Die Einwilligung ist zum maßgeblichen Zeitpunkt wirksam" [consentSource]]

inductive Suffix where
  | absent
  | indicatesSuccession (text : String) (makesSuccessionClear : Evidence)
  | unrelated | unresolved
  deriving Repr

def Suffix.permitted (s : Suffix) : Guard :=
  match s with
  | .absent => .top
  | .indicatesSuccession text clear => .all [
    .check "Der beigefügte Zusatz ist bezeichnet" (!text.isEmpty),
    .fact "Der Zusatz deutet das Nachfolgeverhältnis an" clear [suffixSource]]
  | .unrelated => .bottom
  | .unresolved => .fact "Funktion des Firmenzusatzes" .unknown [suffixSource]

structure Continuation where
  takeover : Takeover
  permission : Permission
  continuedCore : String
  suffix : Suffix
  deriving Repr

def Continuation.sameFirm (a : Continuation) : Guard := .all [
  .check "Die Bezeichnung führt die bisherige Firma im Kern fort" (a.continuedCore == a.takeover.priorFirmCore),
  a.suffix.permitted]

def Continuation.allowedAfterAcquisition (a : Continuation) : Guard := .all [
  a.takeover.acquired, a.permission.covers a.takeover, a.sameFirm]

def Continuation.allowedAfterTemporaryTakeover (a : Continuation) : Guard := .all [
  a.takeover.temporary, a.permission.covers a.takeover, a.sameFirm]

namespace Examples

def assessment : Assessment := ⟨"Firmensache · Betriebsübernahme",CommercialBusiness.Examples.evaluation,.yes⟩
def handedOver : Moment := ⟨date("2026-03-01"),0⟩
def late : Moment := ⟨date("2027-01-03"),0⟩

def take : Takeover :=
  ⟨assessment,"Maschinenhandel 22","Kern Maschinenhandel e.K.","Kern Maschinenhandel","Vorinhaber","Erwerber",.interVivos,
    .yes,.yes,.yes,.yes,.occurred handedOver,.absent⟩
def purchased : Continuation :=
  ⟨take,⟨.formerHolder take.formerHolder,take.business,take.priorFirm,take.newHolder,.yes,.yes,.occurred handedOver⟩,
    take.priorFirmCore,.absent⟩
def permission := purchased.permission
def inherited : Continuation :=
  { purchased with
    takeover := { take with basis := .inheritance }
    permission := { permission with byParty := .heirs take.formerHolder .yes } }
def isolatedAssets : Continuation :=
  { purchased with takeover := { take with transferCoversBusinessCore := .no } }
def noExistingTrade : Continuation :=
  { purchased with takeover := { take with priorCommercialBusiness := .no } }
def transitionLater : Continuation := { purchased with takeover := { take with transferAt := .occurred late } }
def impliedOnly : Continuation :=
  { purchased with permission := { permission with expresslyAllowsContinuation := .no } }
def unknownPermission : Continuation :=
  { purchased with permission := { permission with expresslyAllowsContinuation := .unknown } }
def unacceptedOffer : Continuation :=
  { purchased with permission := { permission with effectiveForAcquirer := .no } }
def outsidePermission : Continuation :=
  { purchased with permission := { permission with byParty := .other } }
def wrongFirmPermission : Continuation :=
  { purchased with permission := { permission with firm := "Andere Firma" } }
def noBindingHeirs : Continuation :=
  { inherited with permission := { permission with byParty := .heirs take.formerHolder .no } }
def withSuccessor : Continuation := { purchased with suffix := .indicatesSuccession "Nachfolger" .yes }
def unrelatedSuffix : Continuation := { purchased with suffix := .unrelated }
def changedFirm : Continuation := { purchased with continuedCore := "Andere Firma" }
def leased : Continuation := { purchased with takeover := { take with basis := .lease } }
def usufruct : Continuation := { purchased with takeover := { take with basis := .usufruct } }
def comparable : Continuation := { purchased with takeover := { take with basis := .comparable .yes } }
def unlikeLease : Continuation := { purchased with takeover := { take with basis := .comparable .no } }
def leaseExpired : Continuation :=
  { leased with takeover := { leased.takeover with permissionEndedAt := .occurred ⟨date("2026-08-01"),0⟩ } }
def leasedWithoutConsent : Continuation := { leased with permission := impliedOnly.permission }

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

theorem the_acquisition_must_cover_the_existing_commercial_business :
    purchased.takeover.acquired.established ∧ inherited.takeover.acquired.established ∧
    isolatedAssets.takeover.acquired.established false ∧ noExistingTrade.takeover.acquired.established false ∧
    transitionLater.takeover.acquired.established false := by decide

theorem the_former_holder_or_authorised_heirs_must_expressly_consent_to_the_same_firm :
    (permission.covers take).established ∧ (inherited.permission.covers inherited.takeover).established ∧
    (impliedOnly.permission.covers take).established false ∧
    (outsidePermission.permission.covers take).established false ∧
    (unacceptedOffer.permission.covers take).established false ∧
    (wrongFirmPermission.permission.covers take).established false ∧
    (noBindingHeirs.permission.covers inherited.takeover).established false ∧
    !((unknownPermission.permission.covers take).established || (unknownPermission.permission.covers take).established false) := by decide

theorem the_old_firm_can_be_continued_with_or_without_a_successor_suffix :
    purchased.allowedAfterAcquisition.established ∧ withSuccessor.allowedAfterAcquisition.established ∧
    unrelatedSuffix.allowedAfterAcquisition.established false ∧ changedFirm.allowedAfterAcquisition.established false := by decide

theorem the_same_permission_is_available_for_an_effective_temporary_takeover :
    leased.allowedAfterTemporaryTakeover.established ∧ usufruct.allowedAfterTemporaryTakeover.established ∧
    comparable.allowedAfterTemporaryTakeover.established ∧ unlikeLease.allowedAfterTemporaryTakeover.established false ∧
    leaseExpired.allowedAfterTemporaryTakeover.established false ∧ leasedWithoutConsent.allowedAfterTemporaryTakeover.established false := by decide

private def row (id details source finding : String) (a : Continuation) (guard : Guard) : PackageCase :=
  let assessment := a.takeover.assessment
  ⟨"hgb-firm-acquisition-" ++ id,details,
    [assessment.finding source [source] finding guard],assessment.asOf.tick?,[],[]⟩

private def acquire (id details : String) (a : Continuation) : PackageCase :=
  row id details acquisitionSource "Ein bestehendes Handelsgeschäft wurde erworben" a a.takeover.acquired

private def consent (id details : String) (a : Continuation) : PackageCase :=
  row id details consentSource "Die berechtigte Person hat der Fortführung ausdrücklich zugestimmt" a
    (a.permission.covers a.takeover)

private def suffix (id details : String) (a : Continuation) : PackageCase :=
  row id details suffixSource "Der Erwerber darf die bisherige Firma in dieser Form fortführen" a a.allowedAfterAcquisition

private def temporary (id details : String) (a : Continuation) : PackageCase :=
  row id details temporarySource "Die Firma darf bei der vorübergehenden Betriebsübernahme fortgeführt werden" a
    a.allowedAfterTemporaryTakeover

def cases : List PackageCase := [
  acquire "whole-business-purchase" "Der Erwerb unter Lebenden erfasst das bestehende Handelsgeschäft." purchased,
  acquire "inheritance" "Der bestehende Betrieb geht von Todes wegen auf einen Erben über." inherited,
  acquire "separate-assets" "Die Übernahme einzelner Gegenstände erfasst den Betriebskern nicht." isolatedAssets,
  acquire "no-preexisting-commercial-operation" "Vor Übergabe bestand kein Handelsgeschäft." noExistingTrade,
  acquire "future-transfer" "Die Übernahme des Betriebs ist erst nach dem Stichtag wirksam." transitionLater,
  consent "former-holder-consents" "Der bisherige Inhaber willigt ausdrücklich für den Erwerber ein." purchased,
  consent "authorised-heirs-consent" "Die verfügungsbefugten Erben erklären die Einwilligung ausdrücklich." inherited,
  consent "merely-implied" "Die stillschweigende Duldung ersetzt eine ausdrückliche Einwilligung nicht." impliedOnly,
  consent "permission-open" "Ob eine ausdrückliche Einwilligung erklärt wurde, bleibt offen." unknownPermission,
  consent "unrelated-person" "Ein nicht verfügungsbefugter Dritter stimmt zu." outsidePermission,
  consent "unaccepted-offer" "Ein ausdrückliches Angebot zur Überlassung der Firma ist gegenüber dem Erwerber noch nicht wirksam geworden." unacceptedOffer,
  consent "another-firms-permission" "Die Erklärung bezieht sich auf eine andere Firma." wrongFirmPermission,
  consent "heirs-cannot-bind" "Die erklärende Person ist nicht für die Erben verfügungsbefugt." noBindingHeirs,
  suffix "continues-unchanged" "Der Erwerber belässt die bisherige Firma unverändert." purchased,
  suffix "uses-successor-indicator" "Der Erwerber ergänzt einen auf die Nachfolge hinweisenden Zusatz." withSuccessor,
  suffix "uses-unrelated-addition" "Der Zusatz steht in keinem Zusammenhang mit der Nachfolge." unrelatedSuffix,
  suffix "different-firm-core" "Die neue Bezeichnung übernimmt den bisherigen Firmenkern nicht." changedFirm,
  temporary "leased-business" "Ein vollständiger Betrieb wird aufgrund eines Pachtvertrags mit Einwilligung übernommen." leased,
  temporary "usufruct" "Ein Handelsgeschäft wird aufgrund eines wirksamen Nießbrauchs mit Einwilligung übernommen." usufruct,
  temporary "comparable-arrangement" "Die wirksame Übernahme beruht auf einer mit Pacht oder Nießbrauch vergleichbaren Grundlage." comparable,
  temporary "noncomparable-arrangement" "Die vorgelegte Überlassung ist mit Nießbrauch oder Pacht nicht vergleichbar." unlikeLease,
  temporary "expired-lease" "Die Pacht als Grundlage der hier geprüften Firmenführung ist vor dem Prüfungsstichtag beendet." leaseExpired,
  temporary "lease-without-express-consent" "Eine Pacht ist wirksam, doch der bisherige Inhaber hat der Fortführung nur stillschweigend zugesehen." leasedWithoutConsent
]

end Examples

def package : BGB.Package :=
  ⟨"firm-continuation-on-acquisition","Firmenfortführung bei Betriebsübernahme nach § 22 HGB",Examples.cases⟩

end GermanLegalLean.HGB.FirmContinuationOnAcquisition
