import GermanLegalLean.Statutes.BGB.MarriageContractEffects

namespace GermanLegalLean.BGB.CommunityAssetHoldings

open FamilySupport MarriageContracts MarriageContractEffects
open MarriageImpediments (Key)
open KinshipAndParentage (Event)

abbrev initialSource := "bgb.1416.1.1.existing-assets-enter-community-pool"
abbrev laterSource := "bgb.1416.1.2.later-acquisitions-enter-community-pool"
abbrev commonTitleSource := "bgb.1416.2.1.individual-assets-become-jointly-owned"
abbrev noConveyanceSource := "bgb.1416.2.1.no-individual-legal-transfer-required"
abbrev landSource := "bgb.1416.3.1.spouses-can-request-cooperation-in-land-register-correction"
abbrev vesselSource := "bgb.1416.3.2.corresponding-correction-in-vessel-registers"
abbrev specialExclusionSource := "bgb.1417.1.1.special-assets-excluded-from-community"
abbrev untransferableSource := "bgb.1417.2.1.assets-legally-nontransferable-form-special-assets"
abbrev specialManagementSource := "bgb.1417.3.1.each-spouse-manages-own-special-assets"
abbrev specialAccountSource := "bgb.1417.3.2.special-assets-administered-for-community-account"
abbrev reservedExclusionSource := "bgb.1418.1.1.reserved-assets-excluded-from-community"
abbrev agreementReservationSource := "bgb.1418.2.1.1.assets-declared-reserved-by-marriage-contract"
abbrev transferReservationSource := "bgb.1418.2.1.2.reserve-by-testamentary-direction-or-third-partys-gift"
abbrev substitutionSource := "bgb.1418.2.1.3.reserve-proceeds-replacements-and-related-acquisitions"
abbrev reservedManagementSource := "bgb.1418.3.1.each-spouse-manages-own-reserved-assets"
abbrev reservedAccountSource := "bgb.1418.3.2.reserved-assets-administered-for-own-account"
abbrev reservedThirdSource := "bgb.1418.4.1.reserved-property-effective-against-third-under-1412"

structure Community where
  agreement : OperativeAgreement
  reviewedAt : Tick
  sameCommunityContinuesAtReview : Evidence := .unknown
  deriving Repr

def Community.marriage (g : Community) : Key := g.agreement.contract.marriage

def Community.active (g : Community) (source : String) : Guard := .all [
  g.agreement.applies g.reviewedAt source,
  g.agreement.terms.identifiedChange source "Die bezeichnete Ehevereinbarung begründet Gütergemeinschaft" (· == .chooseCommunity),
  fact source "Die konkret bezeichnete Gütergemeinschaft besteht zum relevanten Zeitpunkt fort"
    g.sameCommunityContinuesAtReview]

inductive MembershipTime where
  | initial (heldBySpouseAtBeginning : Evidence)
  | later (acquired : Event) (legallyAcquiredByThisSpouseDuringCommunity : Evidence)
  | unknown | disputed
  deriving Repr

structure Asset where
  marriage : Key
  communityContract : String
  id : String
  spouse : String
  title : String
  origin : MembershipTime
  stillBelongsToThisCommunityOrSpouseAtReview : Evidence := .unknown
  transferableThroughLegalTransaction : Evidence := .unknown
  legalAssetClassHasContinuedAtReview : Evidence := .unknown
  deriving Repr

def Asset.originAt (a : Asset) (g : Community) : Option Tick :=
  match a.origin with
  | .initial _ => g.agreement.begins.time
  | .later acquisition _ => acquisition.time
  | _ => none

def Asset.identified (a : Asset) (g : Community) (source : String) : Guard := .all [
  g.active source,
  .check "Vermögensgegenstand, Titel und Ehegatte sind dieser konkreten Gütergemeinschaft zugeordnet"
    (a.marriage == g.marriage && a.communityContract == g.agreement.contract.id &&
      g.marriage.contains a.spouse && !a.id.isEmpty && !a.title.isEmpty)]

def Asset.historical (a : Asset) (g : Community) (source : String) : Guard := .all [
  a.identified g source,
  match a.origin with
  | .initial owned =>
    fact source "Der Gegenstand gehörte beim Eintritt in die Gütergemeinschaft zum Vermögen dieses Ehegatten" owned
  | .later acquisition legal => .all [
    acquisition.byCutoff source "Der konkrete Erwerb ist eingetreten" g.reviewedAt,
    (match acquisition.time,g.agreement.begins.time with
    | some acquired,some began => .check "Erwerb liegt zeitlich während der bezeichneten Gütergemeinschaft" (began ≤ acquired)
    | _,_ => gap source "Entstehung der Gütergemeinschaft und konkreter Einzelrechtserwerb sind zeitlich zugeordnet"),
    fact source "Der konkrete Eigentums- oder Rechtserwerb des Ehegatten während dieser Gütergemeinschaft ist rechtlich belegt" legal]
  | .unknown => gap source "Anfängliche Zugehörigkeit oder ein konkreter späterer Erwerb in dieser Gütergemeinschaft ist belegt"
  | .disputed => fact source "Zeit oder Rechtsgrund des Vermögenserwerbs sind streitig" .disputed]

def Asset.current (a : Asset) (g : Community) (source : String) : Guard := .all [
  a.historical g source,
  fact source "Der bezeichnete Gegenstand ist zum Prüfzeitpunkt noch für das Gesamtgut oder diesen Ehegatten vorhanden"
    a.stillBelongsToThisCommunityOrSpouseAtReview,
  fact source "Die geprüfte güterrechtliche Zuordnung wirkt bis zu diesem Zeitpunkt unverändert fort"
    a.legalAssetClassHasContinuedAtReview]

structure ContractReservation where
  agreement : OperativeAgreement
  asset : String
  holder : String
  clause : String
  designatedForThatSpouse : Evidence := .unknown
  deriving Repr

def ContractReservation.appliesAt (r : ContractReservation) (a : Asset) (g : Community) (atTime : Tick) : Guard :=
  .all [.check "Ehevertrag, Vorbehaltsklausel und Gegenstand sind derselben Ehe und Person zugeordnet"
    (r.agreement.contract.marriage == g.marriage && r.asset == a.id && r.holder == a.spouse && !r.clause.isEmpty),
    r.agreement.applies atTime agreementReservationSource,
    fact agreementReservationSource "Die Vereinbarung erklärt gerade diesen Vermögensgegenstand zum Vorbehaltsgut dieses Ehegatten"
      r.designatedForThatSpouse]

inductive IndepTransfer where
  | testamentary (disposition : String) (acquisitionOnDeathAndValidTestamentaryDirection : Evidence)
  | gift (acquisitionFromThirdGratuitous : Evidence) (directedReservedStatusOnGift : Evidence)
  deriving Repr

structure TransferReservation where
  asset : String
  acquiredBy : String
  transferor : String
  acquisition : Event
  basis : IndepTransfer
  deriving Repr

def TransferReservation.applies (r : TransferReservation) (a : Asset) (g : Community) : Guard :=
  .all [.check "Erwerb, Gegenstand, Zuwendender und erworbene Rechtsposition sind zugeordnet"
      (r.asset == a.id && r.acquiredBy == a.spouse && !r.transferor.isEmpty && r.transferor != r.acquiredBy),
    r.acquisition.byCutoff transferReservationSource "Der bezeichnete Erwerb hat stattgefunden" g.reviewedAt,
    (match r.acquisition.time,a.originAt g,a.origin with
      | some transferAt,some includedAt,.initial _ =>
        .check "Der das Vorbehaltsgut begründende Erwerb ist spätestens beim Güterstandswechsel eingetreten" (transferAt ≤ includedAt)
      | some transferAt,some includedAt,.later .. =>
        .check "Die Erwerbszeit des Vorbehaltsgrundes stimmt mit derjenigen des späteren Erwerbs überein" (transferAt == includedAt)
      | _,_,_ => gap transferReservationSource "Datum des zugeordneten Erwerbs und der für diese Gütergemeinschaft maßgeblichen Einbeziehung ist festgestellt"),
    match r.basis with
    | .testamentary disposition evidence => .all [
      .check "Die letztwillige Verfügung ist konkret bezeichnet" !disposition.isEmpty,
      fact transferReservationSource "Erwerb von Todes wegen und Bestimmung des Erblassers in der Verfügung sind für genau diesen Gegenstand festgestellt" evidence]
    | .gift gratuitous direction => .all [
      .check "Die unentgeltliche Zuwendung stammt von einem Dritten" (!g.marriage.contains r.transferor),
      fact transferReservationSource "Zuwendung dieses Gegenstands ist unentgeltlich" gratuitous,
      fact transferReservationSource "Der Dritte bestimmte bei der Zuwendung gerade für diesen Gegenstand den Status als Vorbehaltsgut"
        direction]]

inductive SuccessorGround where
  | exercisingAnExistingRight | replacementForDestruction
  | replacementForDamage | replacementForDeprivation | legalTransactionRelatingToOriginal
  deriving Repr

def SuccessorGround.label : SuccessorGround → String
  | .exercisingAnExistingRight => "Erwerb aufgrund des zum Vorbehaltsgut gehörenden Rechts"
  | .replacementForDestruction => "Ersatz für die Zerstörung des Gegenstands"
  | .replacementForDamage => "Ersatz für Beschädigung des Gegenstands"
  | .replacementForDeprivation => "Ersatz für Entziehung des Gegenstands"
  | .legalTransactionRelatingToOriginal => "Erwerb durch ein auf das Vorbehaltsgut bezogenes Rechtsgeschäft"

structure ReservedOrigin where
  marriage : Key
  communityContract : String
  spouse : String
  original : String
  atRelevantTime : Tick
  alreadyQualifiedAsThatSpousesReservedProperty : Evidence := .unknown
  deriving Repr

structure ReservedSuccessor where
  acquired : String
  predecessor : ReservedOrigin
  cause : Event
  received : Event
  basis : SuccessorGround
  legallyLinkedToPredecessor : Evidence := .unknown
  deriving Repr

def ReservedSuccessor.applies (r : ReservedSuccessor) (a : Asset) (g : Community) : Guard :=
  let p := r.predecessor
  .all [.check "Die ursprüngliche Vorbehaltsposition und der konkrete Erwerb sind für denselben Ehegatten bezeichnet"
    (p.marriage == g.marriage && p.communityContract == g.agreement.contract.id &&
      p.spouse == a.spouse && r.acquired == a.id && !p.original.isEmpty && p.original != a.id),
    r.cause.byCutoff substitutionSource "Das zugeordnete Recht oder auslösende Ersatzereignis ist zeitlich belegt" g.reviewedAt,
    r.received.byCutoff substitutionSource "Neuer erworbener Gegenstand steht fest" g.reviewedAt,
    (match r.cause.time,r.received.time,a.originAt g with
    | some cause,some received,some acquired =>
      .check "Der Vorbehaltsbefund besteht beim auslösenden Vorgang innerhalb derselben Gütergemeinschaft"
        (p.atRelevantTime == cause && cause ≤ received && received == acquired)
    | _,_,_ => gap substitutionSource "Zeit von Ursache, Vorbehaltsbefund und Ersatz- oder Folgeerwerb ist zugeordnet"),
    fact substitutionSource "Die Ausgangsposition ist zu diesem Zeitpunkt bereits eigenes Vorbehaltsgut dieses Ehegatten"
      p.alreadyQualifiedAsThatSpousesReservedProperty,
    fact substitutionSource s!"Der konkrete Erwerb erfüllt gerade den gesetzlichen Zusammenhang {r.basis.label}"
      r.legallyLinkedToPredecessor]

inductive ReservationGround where
  | agreement (evidence : ContractReservation)
  | transfer (evidence : TransferReservation)
  | substitute (evidence : ReservedSuccessor)
  deriving Repr

def ReservationGround.source : ReservationGround → String
  | .agreement _ => agreementReservationSource
  | .transfer _ => transferReservationSource
  | .substitute _ => substitutionSource

def ReservationGround.appliesAt (r : ReservationGround) (a : Asset) (g : Community) (atTime : Tick) : Guard :=
  match r with
  | .agreement evidence => evidence.appliesAt a g atTime
  | .transfer evidence => evidence.applies a g
  | .substitute evidence => evidence.applies a g

structure Classification where
  community : Community
  asset : Asset
  reservations : List ReservationGround
  allReservationPathsReviewed : Evidence := .unknown
  deriving Repr

def Classification.special (f : Classification) : Guard :=
  .all [f.asset.historical f.community untransferableSource,
    .deny (fact untransferableSource "Der konkrete Gegenstand ist durch Rechtsgeschäft übertragbar"
      f.asset.transferableThroughLegalTransaction)]

def Classification.reservedAt (f : Classification) (atTime : Tick) : Guard :=
  let found := Guard.any (f.reservations.map (·.appliesAt f.asset f.community atTime))
  let complete := match f.allReservationPathsReviewed with
    | .yes => Guard.bottom
    | .disputed => fact reservedExclusionSource "Die Akte zu möglichen Vorbehaltsgründen ist streitig" .disputed
    | _ => gap reservedExclusionSource "Alle einschlägigen Vorbehaltsgründe für diesen Gegenstand sind geprüft"
  .all [f.asset.historical f.community reservedExclusionSource,
    (match f.asset.originAt f.community with
    | some origin => .check "Der Vermögensgegenstand ist bis zum Zeitpunkt dieser Vorbehaltsprüfung erworben"
        (origin ≤ atTime && atTime ≤ f.community.reviewedAt)
    | none => gap reservedExclusionSource "Der Gegenstand ist einem bestimmten Erwerbszeitpunkt zugeordnet"),
    .any [found,complete]]

def Classification.reserved (f : Classification) : Guard :=
  .all [f.asset.current f.community reservedExclusionSource,f.reservedAt f.community.reviewedAt]

def Classification.initiallyReserved (f : Classification) : Guard :=
  match f.asset.originAt f.community with
  | some origin => f.reservedAt origin
  | none => gap reservedExclusionSource "Anfänglicher Vorbehaltsstatus setzt den bezeichneten Erwerbszeitpunkt voraus"

def Classification.communityAsset (f : Classification) : Guard := .all [
  f.asset.historical f.community commonTitleSource,.deny f.special,.deny f.initiallyReserved]

def Classification.currentCommunityAsset (f : Classification) : Guard := .all [
  f.asset.current f.community commonTitleSource,.deny f.special,.deny f.reserved]

def Classification.examinedAs (f : Classification) (source : String) (isReserved : Bool) : Guard := .all [
  f.asset.current f.community source,
  if isReserved then f.reserved else f.special,
  let competing := if isReserved then f.special else f.reserved
  if competing.established then
    gap source "Der Gegenstand erfüllt die beschriebenen Voraussetzungen beider Zuordnungen. Die Verwaltungs- und Rechnungspflichten bedürfen eines begründeten Vorrangbefunds."
  else .deny competing]

def Classification.predecessor (f : Classification) : Option ReservedOrigin :=
  if (f.examinedAs substitutionSource true).established then
    some ⟨f.community.marriage,f.community.agreement.contract.id,f.asset.spouse,f.asset.id,f.community.reviewedAt,.yes⟩
  else none

inductive RegisterKind where
  | land (entered canBeEntered : Evidence)
  | vessel (registered : Evidence)
  | vesselUnderConstruction (registered : Evidence)
  deriving Repr

structure RegistryCorrection where
  marriage : Key
  asset : String
  requester : String
  respondent : String
  right : String
  register : RegisterKind
  isPreciselyTheRightThatBecameCommon : Evidence := .unknown
  deriving Repr

def RegistryCorrection.source (r : RegistryCorrection) : String :=
  match r.register with
  | .land .. => landSource
  | _ => vesselSource

def RegistryCorrection.qualified (r : RegistryCorrection) (f : Classification) : Guard :=
  let source := r.source
  .all [f.communityAsset,f.currentCommunityAsset,
    .check "Der anzusprechende Ehegatte und das gerade gemeinschaftlich gewordene Recht sind konkret zugeordnet"
      (r.marriage == f.community.marriage && r.asset == f.asset.id && !r.right.isEmpty &&
        r.requester != r.respondent && r.marriage.contains r.requester && r.marriage.contains r.respondent),
    fact source "Das zu berichtigende Register betrifft gerade das gemeinschaftlich gewordene konkrete Recht"
      r.isPreciselyTheRightThatBecameCommon,
    match r.register with
    | .land entered eligible => .any [fact source "Das Recht ist im Grundbuch eingetragen" entered,
        fact source "Das Recht kann im Grundbuch eingetragen werden" eligible]
    | .vessel registered => fact source "Das Recht ist im Schiffsregister eingetragen" registered
    | .vesselUnderConstruction registered => fact source "Das Recht ist im Schiffsbauregister eingetragen" registered]

def RegistryCorrection.rule (r : RegistryCorrection) (f : Classification) : Branch String :=
  emit "registerberichtigung-mitwirkungsverlangen" (f.asset.id ++ " / " ++ r.right ++ " / " ++ r.requester ++ " gegen " ++ r.respondent)
    "Der Ehegatte kann vom anderen Mitwirkung an der Berichtigung des bezeichneten Registers verlangen."
    [r.source] (r.qualified f) (some f.community.reviewedAt)

def Classification.rules (f : Classification) : List (Branch String) :=
  let subject := f.asset.id ++ " / " ++ f.asset.title
  let acquired := f.asset.originAt f.community
  let common := f.communityAsset
  let first := match f.asset.origin with
    | .initial _ => Guard.top
    | .later .. => Guard.bottom
    | _ => gap initialSource "Zugehörigkeit zum Anfangsbestand ist belegt"
  let later := match f.asset.origin with
    | .later .. => Guard.top
    | .initial _ => Guard.bottom
    | _ => gap laterSource "Zeit des späteren Erwerbs ist belegt"
  [emit "vorhandener-vermoegensgegenstand-wird-gesamtgut" subject
    "Der bei Eintritt vorhandene Gegenstand fällt bei den geprüften Voraussetzungen in das Gesamtgut."
    [initialSource] (.all [common,first]) acquired,
   emit "spaeterer-erwerb-faellt-in-gesamtgut" subject
    "Der während der Gütergemeinschaft erworbene Gegenstand fällt bei den geprüften Voraussetzungen in das Gesamtgut."
    [laterSource] (.all [common,later]) acquired,
   emit "einzelgegenstand-wird-gemeinschaftlich" subject
    "Der konkret bezeichnete Gegenstand wird gemeinschaftliches Vermögen."
    [commonTitleSource] common acquired,
   emit "kein-einzelnes-uebertragungsgeschaeft-erforderlich" subject
    "Für das gesetzliche Gemeinschaftlichwerden ist ein einzelnes Übertragungsgeschäft entbehrlich."
    [noConveyanceSource] common acquired,
   emit "sondergut-vom-gesamtgut-ausgeschlossen" subject
    "Der als Sondergut erfasste Gegenstand ist vom Gesamtgut ausgeschlossen."
    [specialExclusionSource] f.special acquired,
   emit "nicht-uebertragbarer-gegenstand-als-sondergut" subject
    "Die rechtlich festgestellte Nichtübertragbarkeit ordnet diesen Gegenstand dem Sondergut zu."
    [untransferableSource] f.special acquired,
   emit "ehegatte-verwaltet-eigenes-sondergut-selbstaendig" subject
    "Der betreffende Ehegatte verwaltet den zugeordneten Gegenstand des Sonderguts selbständig."
    [specialManagementSource] (f.examinedAs specialManagementSource false) (some f.community.reviewedAt),
   emit "verwaltung-des-sonderguts-fuer-rechnung-des-gesamtguts" subject
    "Die selbständige Verwaltung des zugeordneten Sonderguts erfolgt für Rechnung des Gesamtguts."
    [specialAccountSource] (f.examinedAs specialAccountSource false) (some f.community.reviewedAt),
   emit "vorbehaltsgut-vom-gesamtgut-ausgeschlossen" subject
    "Der zum Vorbehaltsgut gehörende Gegenstand ist vom Gesamtgut ausgeschlossen."
    [reservedExclusionSource] f.reserved (some f.community.reviewedAt),
   emit "ehegatte-verwaltet-eigenes-vorbehaltsgut-selbstaendig" subject
    "Der betreffende Ehegatte verwaltet den zugeordneten Gegenstand des Vorbehaltsguts selbständig."
    [reservedManagementSource] (f.examinedAs reservedManagementSource true) (some f.community.reviewedAt),
   emit "verwaltung-des-vorbehaltsguts-fuer-eigene-rechnung" subject
    "Die selbständige Verwaltung des zugeordneten Vorbehaltsguts erfolgt für eigene Rechnung."
    [reservedAccountSource] (f.examinedAs reservedAccountSource true) (some f.community.reviewedAt)] ++
  f.reservations.map (fun r => emit ("zugeordneter-vorbehaltsgrund-" ++ r.source) subject
    "Der bezeichnete Erwerbs- oder Vertragsgrund weist den Gegenstand dem Vorbehaltsgut dieses Ehegatten zu."
    [r.source] (.all [f.asset.current f.community r.source,r.appliesAt f.asset f.community f.community.reviewedAt])
    (some f.community.reviewedAt))

end GermanLegalLean.BGB.CommunityAssetHoldings
