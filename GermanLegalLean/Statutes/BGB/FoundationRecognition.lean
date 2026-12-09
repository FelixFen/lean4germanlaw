import GermanLegalLean.Statutes.BGB.AssociationDissolution
import GermanLegalLean.Statutes.BGB.Form

namespace GermanLegalLean.BGB.FoundationRecognition

open AssociationDissolution (State)
open PerformanceBreach (Occurrence Record)

abbrev definitionSource := "bgb.80.1.1.foundation-characteristics"
abbrev permanentSource := "bgb.80.1.2.default-perpetual-foundation"
abbrev consumptionSource := "bgb.80.1.2.consumption-foundation"
abbrev formationSource := "bgb.80.2.1.transaction-and-recognition"
abbrev deathFictionSource := "bgb.80.2.2.recognition-after-settlor-death"
abbrev charterMinimumSource := "bgb.81.1.1.charter-minimum"
abbrev charterPurposeSource := "bgb.81.1.1.a.charter-purpose"
abbrev charterNameSource := "bgb.81.1.1.b.charter-name"
abbrev charterSeatSource := "bgb.81.1.1.c.charter-seat"
abbrev charterBoardSource := "bgb.81.1.1.d.charter-board"
abbrev endowmentSource := "bgb.81.1.2.dedicated-assets"
abbrev durationSource := "bgb.81.2.1.fixed-duration"
abbrev planSource := "bgb.81.2.2.asset-use-and-consumption-plan"
abbrev formSource := "bgb.81.3.1.transaction-form"
abbrev supplementSource := "bgb.81.4.1.supplement-after-settlor-death"
abbrev actualIntentSource := "bgb.81.4.2.actual-settlor-intent"
abbrev inferredIntentSource := "bgb.81.4.2.presumed-settlor-intent"
abbrev seatFallbackSource := "bgb.81.4.3.last-domestic-domicile"
abbrev revokeSource := "bgb.81a.1.settlor-revocation-before-recognition"
abbrev revocationAddresseeSource := "bgb.81a.2.authority-recipient-after-application"
abbrev heirExclusionSource := "bgb.81a.3.excluded-heir-revocation"
abbrev grantSource := "bgb.82.1.recognition-duty"
abbrev tenYearsSource := "bgb.82.2.ten-year-consumption-duration"
abbrev transferSource := "bgb.82a.1.transfer-duty"
abbrev automaticSource := "bgb.82a.2.assignable-right-passes"

inductive FoundationKind where
  | perpetual
  | consumption (durationAtLeastTenYears : Evidence)
  | unknown
  deriving Repr

structure Charter where
  purpose : Evidence := .unknown
  name : Evidence := .unknown
  seat : Evidence := .unknown
  boardFormation : Evidence := .unknown
  foundingDurationSet : Evidence := .unknown
  planSustainsPurposeAndConsumesAssets : Evidence := .unknown
  deriving Repr

def Charter.basic (f : Charter) : Guard := .all [
  .fact "Zweck der Stiftung ist festgelegt" f.purpose [charterPurposeSource],
  .fact "Name der Stiftung ist festgelegt" f.name [charterNameSource],
  .fact "Sitz der Stiftung ist festgelegt" f.seat [charterSeatSource],
  .fact "Bildung des Vorstands der Stiftung ist geregelt" f.boardFormation [charterBoardSource]]

def Charter.durationTerms (f : Charter) (kind : FoundationKind) : Guard :=
  match kind with
  | .perpetual => .top
  | .consumption _ => .all [
      .fact "Errichtungsdauer der Verbrauchsstiftung ist festgelegt" f.foundingDurationSet [durationSource],
      .fact "Vermögensverwendung lässt nachhaltige Erfüllung und vollständigen Verbrauch in dieser Zeit gesichert erscheinen"
        f.planSustainsPurposeAndConsumesAssets [planSource]]
  | .unknown => .fact "Errichtungsart der Stiftung geklärt" .unknown [durationSource, planSource]

inductive CreationDocument where
  | lifetime (facts : Form.Facts) (stricterExpresslyRequired stricterFormSatisfied : Evidence)
  | testamentary (includedInValidTestament : Evidence)
  | unknown
  deriving Repr

def CreationDocument.formSatisfied : CreationDocument → Guard
  | .lifetime facts stricter satisfied =>
    let required := Guard.fact "Andere Vorschrift ordnet ausdrücklich strengere Form an" stricter [formSource]
    .any [.all [.deny required, Form.writtenForm facts],
      .all [required, .fact "Ausdrücklich erforderliche strengere Form erfüllt" satisfied [formSource]]]
  | .testamentary included => .fact "Stiftungsgeschäft in formwirksamer Verfügung von Todes wegen enthalten" included [formSource]
  | .unknown => .fact "Errichtungsform des Stiftungsgeschäfts beurteilt" .unknown [formSource]

structure Supplement where
  order : Occurrence
  sameFoundationTransaction : Evidence := .unknown
  supplementedCharter : Charter
  deriving Repr

structure DomesticDomicile where
  locality : String
  state : State
  deriving Repr

structure FoundationCase where
  foundation : String
  settlor : String
  asOf : Tick
  kind : FoundationKind
  transaction : Occurrence
  charter : Charter
  creationDocument : CreationDocument
  memberlessEntity : Evidence := .unknown
  equippedForDurableAndSustainablePurpose : Evidence := .unknown
  purposeFixedBySettlor : Evidence := .unknown
  assetsDedicatedForPurpose : Evidence := .unknown
  dedicatedAssetsAtOwnDisposal : Evidence := .unknown
  intendedState : Option State := none
  stateAuthorityCompetent : Evidence := .unknown
  threatToPublicGood : Evidence := .unknown
  dangerNotProvenAfterCompleteReview : Evidence := .unknown
  durableFulfilmentAppearsSecured : Evidence := .unknown
  sustainableFulfilmentAppearsSecured : Evidence := .unknown
  recognised : Record Occurrence := {}
  revokedEffectively : Record Occurrence := {}
  settlorDeath : Record Occurrence := {}
  founderGiftInQuestion : Evidence := .unknown
  supplement : Record Supplement := {}
  actualIntentAscertainable : Evidence := .unknown
  actualIntentRespected : Evidence := .unknown
  presumedIntentAscertainable : Evidence := .unknown
  presumedIntentRespected : Evidence := .unknown
  lastDomesticDomicile : Option DomesticDomicile := none
  noEvidenceAgainstDefaultDomicile : Evidence := .unknown
  deriving Repr

def FoundationCase.identifiesFoundation (f : FoundationCase) : Guard :=
  .check "Stifter und Stiftung für dieses Geschäft identifiziert" (!f.settlor.isEmpty && !f.foundation.isEmpty)

def FoundationCase.dedication (f : FoundationCase) : Guard := .all [
  .fact "Vermögen für den vorgegebenen Stiftungszweck gewidmet" f.assetsDedicatedForPurpose [endowmentSource],
  .fact "Gewidmetes Vermögen ist der Stiftung zur eigenen Verfügung zu überlassen"
    f.dedicatedAssetsAtOwnDisposal [endowmentSource]]

def FoundationCase.charterSufficient (f : FoundationCase) (charter : Charter) : Guard :=
  .all [charter.basic, charter.durationTerms f.kind]

def FoundationCase.conformingAuthority (f : FoundationCase) : Guard := .all [
  (match f.intendedState with
    | some state => .fact s!"Vorgesehener Stiftungssitz liegt in {state.label}" .yes [formationSource]
    | none => .fact "Land des vorgesehenen Stiftungssitzes festgestellt" .unknown [formationSource]),
  .fact "Zuständige Behörde dieses Landes festgestellt" f.stateAuthorityCompetent [formationSource]]

def FoundationCase.unrevoked (f : FoundationCase) (atTime : Tick) : Guard :=
  .deny (f.revokedEffectively.guard "Wirksamer Widerruf desselben Stiftungsgeschäfts" [revokeSource]
    (·.observed atTime "Rechtlich wirksamer Widerruf" [revokeSource]))

def FoundationCase.correctedCharter (f : FoundationCase) (atTime : Tick) : Guard :=
  f.supplement.guard "Wirksame behördliche Ergänzung" [supplementSource] fun supplement => .all [
    supplement.order.observed atTime "Wirksame Ergänzung um Satzung oder fehlende Bestimmungen" [supplementSource],
    .fact "Ergänzung betrifft dieses Stiftungsgeschäft" supplement.sameFoundationTransaction [supplementSource],
    f.settlorDeath.guard "Tod des Stifters" [supplementSource] fun death => .all [
      death.observed supplement.order.atTime "Tod vor Ergänzung" [supplementSource],
      .check "Errichtung, Tod und Ergänzung folgen in dieser Reihenfolge aufeinander"
        (f.transaction.atTime < death.atTime && death.atTime < supplement.order.atTime)],
    .fact "Zweck bereits im Stiftungsgeschäft bestimmt" f.purposeFixedBySettlor [supplementSource],
    f.dedication,
    f.conformingAuthority,
    f.charterSufficient supplement.supplementedCharter]

def FoundationCase.formativeTransaction (f : FoundationCase) (atTime : Tick) : Guard := .all [
  f.identifiesFoundation, f.transaction.observed atTime "Konkretes Stiftungsgeschäft" [formationSource],
  f.unrevoked atTime, f.dedication, f.creationDocument.formSatisfied,
  .any [f.charterSufficient f.charter, f.correctedCharter atTime]]

def FoundationCase.recognition (f : FoundationCase) : Guard := .all [f.conformingAuthority,
  f.recognised.guard "Wirksame Anerkennung derselben Stiftung" [formationSource] fun order => .all [
    order.observed f.asOf "Anerkennungsentscheidung für diese Stiftung" [formationSource],
    f.formativeTransaction order.atTime]]

def FoundationCase.tenYears (f : FoundationCase) : Guard :=
  match f.kind with
  | .consumption duration => .all [
      .any [.fact "In der ursprünglichen Satzung ist die Errichtungsdauer bestimmt"
          f.charter.foundingDurationSet [durationSource], f.correctedCharter f.asOf],
      .fact "Die in der maßgeblichen Satzung bestimmte Dauer umfasst mindestens zehn Jahre"
        duration [tenYearsSource]]
  | .perpetual => .bottom
  | .unknown => .fact "Verbrauchsstiftung und satzungsmäßige Mindestdauer geklärt" .unknown [tenYearsSource]

def FoundationCase.prognosis (f : FoundationCase) : Guard := .all [
  .any [.fact "Die dauernde Erfüllung des Stiftungszwecks erscheint gesichert"
    f.durableFulfilmentAppearsSecured [grantSource], f.tenYears],
  .fact "Die nachhaltige Erfüllung des Stiftungszwecks erscheint gesichert"
    f.sustainableFulfilmentAppearsSecured [grantSource]]

def FoundationCase.publicGoodIsNoBarrier (f : FoundationCase) : Guard := .any [
  .deny (.fact "Die Stiftung würde das Gemeinwohl gefährden" f.threatToPublicGood [grantSource]),
  .all [.assumed "Behördliche Beweislast für die Ausnahme nach BT-Drs. 19/28173, S. 52" true [grantSource],
    .fact "Gefahr nach vollständiger Prüfung des behördlichen Sachverhalts nicht nachgewiesen"
      f.dangerNotProvenAfterCompleteReview [grantSource],
    .check "Kein entgegenstehender positiver oder widersprüchlicher Gefahrenbeleg"
      (f.threatToPublicGood == .unknown || f.threatToPublicGood == .no)]]

def foundationRules (f : FoundationCase) : List (Branch String) :=
  let s := f.foundation
  let scope := Guard.all [f.identifiesFoundation, f.transaction.observed f.asOf "Stiftungsgeschäft" [formationSource]]
  let perpetual := match f.kind with | .perpetual => Guard.top | .unknown => .fact "Errichtungsdauer geklärt" .unknown | _ => .bottom
  let consumption := match f.kind with
    | .consumption _ => .top
    | .unknown => .fact "Errichtung als Verbrauchsstiftung geklärt" .unknown [consumptionSource]
    | .perpetual => .bottom
  let tenYears := Guard.all [scope, f.tenYears]
  let recognition := f.recognition
  let afterDeath := f.recognised.guard "Zeitpunkt der Anerkennung" [deathFictionSource] fun order =>
    f.settlorDeath.guard "Tod des Stifters" [deathFictionSource] fun death => .all [
      death.observed order.atTime "Tod des Stifters bei Anerkennung" [deathFictionSource],
      if death.atTime == order.atTime then .fact "Die zeitliche Reihenfolge innerhalb der Zeitmarke ist geklärt"
        .unknown [deathFictionSource] else .check "Anerkennung nach dem Tod des Stifters" (death.atTime < order.atTime)]
  [⟨"foundation-definition-characteristics", [definitionSource], s,
    "Mitgliederlosigkeit, zweckgebundenes Vermögen und Stifterzweck sind für die errichtete Stiftung festgestellt.",
    .all [recognition, f.dedication, .fact "Die juristische Person ist mitgliederlos" f.memberlessEntity [definitionSource],
      .fact "Mit Vermögen zur dauernden und nachhaltigen Zweckerfüllung ausgestattet"
        f.equippedForDurableAndSustainablePurpose [definitionSource],
      .fact "Der Zweck ist vom Stifter vorgegeben" f.purposeFixedBySettlor [definitionSource]], none⟩,
   ⟨"foundation-planned-for-indefinite-duration", [permanentSource], s,
    "Die Stiftung ist zur Errichtung auf unbestimmte Zeit vorgesehen.", .all [scope, perpetual], none⟩,
   ⟨"consumption-foundation-terms-established", [consumptionSource, durationSource, planSource], s,
    "Die befristete Verbrauchsstiftung weist die vorgesehene Dauer und einen vollständigen Verbrauchsplan auf.",
    .all [scope, consumption, f.charter.durationTerms f.kind], none⟩,
   ⟨"foundation-created-by-transaction-and-recognition", [formationSource], s,
    "Stiftungsgeschäft und Anerkennung tragen die Entstehung der Stiftung ab der wirksamen Anerkennung.",
    recognition, f.recognised.selected.map (·.atTime)⟩,
   ⟨"foundation-deemed-to-preexist-death-for-settlor-gift", [deathFictionSource], s,
    "Für die bezeichnete Zuwendung des Stifters gilt die Stiftung als vor dessen Tod entstanden.", .all [recognition, afterDeath,
      .fact "Es geht um eine Zuwendung gerade des Stifters" f.founderGiftInQuestion [deathFictionSource]], none⟩,
   ⟨"settlor-must-provide-charter-with-statutory-minimum", [charterMinimumSource], s,
    "Der Stifter muss der Stiftung im Stiftungsgeschäft eine Satzung mit dem gesetzlichen Mindestinhalt geben.", scope, none⟩,
   ⟨"charter-includes-purpose", [charterPurposeSource], s, "Der Stiftungszweck ist in der Satzung festgelegt.",
    .all [scope, .fact "Zweck in der Satzung" f.charter.purpose [charterPurposeSource]], none⟩,
   ⟨"charter-includes-name", [charterNameSource], s, "Der Name ist in der Satzung festgelegt.",
    .all [scope, .fact "Name in der Satzung" f.charter.name [charterNameSource]], none⟩,
   ⟨"charter-includes-seat", [charterSeatSource], s, "Der Sitz ist in der Satzung festgelegt.",
    .all [scope, .fact "Sitz in der Satzung" f.charter.seat [charterSeatSource]], none⟩,
   ⟨"charter-sets-board-formation", [charterBoardSource], s, "Die Bildung des Vorstands ist in der Satzung geregelt.",
    .all [scope, .fact "Bildung des Vorstands in der Satzung" f.charter.boardFormation [charterBoardSource]], none⟩,
   ⟨"consumption-duration-specified-in-charter", [durationSource], s,
    "Die Satzung nennt die Zeit, für welche die Verbrauchsstiftung errichtet wird.",
    .all [scope, consumption, .fact "Errichtungsdauer bestimmt" f.charter.foundingDurationSet [durationSource]], none⟩,
   ⟨"consumption-charter-provides-purpose-and-complete-use", [planSource], s,
    "Die Satzung enthält geeignete Bestimmungen zur nachhaltigen Zweckerfüllung und zum vollständigen Vermögensverbrauch.",
    .all [scope, consumption,
      .fact "Satzungsbestimmungen zum rechtzeitigen Verbrauch für nachhaltige Zweckerfüllung genügen"
        f.charter.planSustainsPurposeAndConsumesAssets [planSource]], none⟩,
   ⟨"founder-dedicates-assets-for-purpose", [endowmentSource], s,
    "Der Stifter hat für den vorgegebenen Zweck Vermögen zur eigenen Verfügung der Stiftung gewidmet.", .all [scope, f.dedication], none⟩,
   ⟨"creation-transaction-form-satisfied", [formSource], s,
    "Das Stiftungsgeschäft ist nach dem einschlägigen Errichtungsweg formgerecht.", .all [scope, f.creationDocument.formSatisfied], none⟩,
   ⟨"ten-years-support-durable-consumption-purpose", [tenYearsSource], s,
    "Die gesetzliche Mindestdauer im Zehnjahrespfad lässt die dauernde Zweckerfüllung der Verbrauchsstiftung gesichert erscheinen.",
    tenYears, none⟩,
   ⟨"authority-must-recognise-foundation", [grantSource, tenYearsSource], s,
    "Die Stiftung ist bei belegten Voraussetzungen und ohne durchgreifendes Gemeinwohlhindernis anzuerkennen.",
    .all [f.formativeTransaction f.asOf, f.conformingAuthority, f.prognosis, f.publicGoodIsNoBarrier], none⟩,
   ⟨"established-public-danger-bars-recognition", [grantSource], s,
    "Die festgestellte Gefahr für das Gemeinwohl sperrt die Anerkennung.",
    .all [scope, f.conformingAuthority, .fact "Die Stiftung würde das Gemeinwohl gefährden"
      f.threatToPublicGood [grantSource]], none⟩]

def supplementationRules (f : FoundationCase) : List (Branch String) :=
  let s := f.foundation
  let scope := Guard.all [f.identifiesFoundation,
    f.transaction.observed f.asOf "Stiftungsgeschäft des verstorbenen Stifters" [supplementSource],
    f.settlorDeath.guard "Tod desselben Stifters" [supplementSource] fun event => .all [
      event.observed f.asOf "Tod des Stifters" [supplementSource],
      .check "Tod liegt nach Errichtung des Stiftungsgeschäfts" (f.transaction.atTime < event.atTime)],
    .fact "Der Stifter hat den Stiftungszweck festgelegt" f.purposeFixedBySettlor [supplementSource],
    .fact "Der Stifter hat ein Vermögen gewidmet" f.assetsDedicatedForPurpose [supplementSource],
    .deny (.all [f.charterSufficient f.charter, f.dedication]),
    .fact "Nach Landesrecht zuständige Behörde festgestellt" f.stateAuthorityCompetent [supplementSource],
    .assumed "Ergänzungspflicht bei tragfähiger Zweckprognose nach BT-Drs. 19/28173, S. 50"
      true [supplementSource],
    f.creationDocument.formSatisfied, f.prognosis]
  let actualIntent := Guard.fact "Der wirkliche Stifterwille ist im konkreten Punkt feststellbar"
    f.actualIntentAscertainable [actualIntentSource]
  let presumed := Guard.all [.deny actualIntent,
    .fact "Der mutmaßliche Stifterwille lässt sich in diesem Punkt bestimmen" f.presumedIntentAscertainable [inferredIntentSource]]
  let domicile := match f.lastDomesticDomicile with
    | some residence => Guard.check s!"Letzter inländischer Wohnsitz des Stifters ist {residence.locality} ({residence.state.label})"
        (!residence.locality.isEmpty)
    | none => .fact "Letzter inländischer Wohnsitz des Stifters festgestellt" .unknown [seatFallbackSource]
  [⟨"authority-must-supplement-charter-after-death", [supplementSource], s,
    "Die zuständige Behörde hat die noch fehlende Satzung oder vorgeschriebene Bestimmungen zu ergänzen.", scope, none⟩,
   ⟨"supplementation-uses-actual-intent", [actualIntentSource], s,
    "Der wirkliche Stifterwille ist für die Ergänzung maßgeblich.", .all [scope, actualIntent], none⟩,
   ⟨"actual-intent-respected-in-supplementation", [actualIntentSource], s,
    "Die konkrete Ergänzung berücksichtigt den festgestellten wirklichen Stifterwillen.",
    .all [scope, actualIntent, f.correctedCharter f.asOf,
      .fact "Konkrete Ergänzung folgt dem wirklichen Willen" f.actualIntentRespected [actualIntentSource]], none⟩,
   ⟨"supplementation-uses-presumed-intent", [inferredIntentSource], s,
    "Der mutmaßliche Stifterwille ist hilfsweise für die Ergänzung maßgeblich.", .all [scope, presumed], none⟩,
   ⟨"presumed-intent-respected-in-supplementation", [inferredIntentSource], s,
    "Die konkrete Ergänzung berücksichtigt den festgestellten mutmaßlichen Stifterwillen.",
    .all [scope, presumed, f.correctedCharter f.asOf,
      .fact "Konkrete Ergänzung folgt dem mutmaßlichen Willen" f.presumedIntentRespected [inferredIntentSource]], none⟩,
   ⟨"missing-seat-presumed-at-last-domestic-domicile", [seatFallbackSource], s,
    s!"Für den fehlenden Stiftungssitz ist im Zweifel {((f.lastDomesticDomicile.map (·.locality)).getD "der festzustellende letzte Inlandswohnsitz")} maßgeblich.",
    .all [scope, .deny (.fact "Im Stiftungsgeschäft wurde ein Stiftungssitz bestimmt" f.charter.seat [seatFallbackSource]),
      domicile, .fact "Die gesetzliche Zweifelslage liegt vor" f.noEvidenceAgainstDefaultDomicile [seatFallbackSource]], none⟩]

inductive RevokingActor where
  | settlor | heir | other | unknown
  deriving Repr

inductive RevocationRoute where
  | lifetime
  | testamentary
  | unknown
  deriving Repr

structure RevocationCase where
  foundation : String
  transaction : Occurrence
  asOf : Tick
  recognised : Record Occurrence := {}
  application : Record Occurrence := {}
  applicationToCompetentAuthority : Evidence := .unknown
  applicationFiledBySettlor : Evidence := .unknown
  transactionNotariallyRecorded : Evidence := .unknown
  notarialCommission : Record Occurrence := {}
  actor : RevokingActor
  route : RevocationRoute
  identityOfActorEstablished : Evidence := .unknown
  heirOtherwiseEntitled : Evidence := .unknown
  revocation : Record Occurrence := {}
  declaredToCompetentAuthority : Evidence := .unknown
  otherRecipientAllowed : Evidence := .unknown
  deriving Repr

def RevocationCase.pendingApplication (f : RevocationCase) (time : Tick) : Guard := .all [
  .fact "Der Anerkennungsantrag richtet sich an die zuständige Landesbehörde" f.applicationToCompetentAuthority
    [revocationAddresseeSource],
  f.application.guard "Anerkennungsantrag für dieses Stiftungsgeschäft" [revocationAddresseeSource]
    (·.observed time "Anerkennung beantragt" [revocationAddresseeSource])]

def RevocationCase.beforeRecognition (f : RevocationCase) (time : Tick) : Guard :=
  .deny (f.recognised.guard "Wirksame Anerkennung der Stiftung" [revokeSource]
    (·.observed time "Anerkennung" [revokeSource]))

def RevocationCase.heirRestriction (f : RevocationCase) (time : Tick) : Guard := .any [
  .all [f.pendingApplication time, .fact "Anerkennungsantrag stammt vom Stifter"
    f.applicationFiledBySettlor [heirExclusionSource]],
  .all [.fact "Das Stiftungsgeschäft ist notariell beurkundet" f.transactionNotariallyRecorded [heirExclusionSource],
    f.notarialCommission.guard "Antragstellung dem Notar von diesem Stifter übertragen" [heirExclusionSource]
      (·.observed time "Auftrag des Stifters an den Notar zur Antragstellung" [heirExclusionSource])]]

def RevocationCase.power (f : RevocationCase) (time : Tick) : Guard :=
  let identity := Guard.fact "Identität als Stifter oder Erbe für dieses Geschäft ist festgestellt"
    f.identityOfActorEstablished [revokeSource, heirExclusionSource]
  match f.actor with
  | .settlor => identity
  | .heir => .all [identity, .deny (f.heirRestriction time),
      .fact "Im Übrigen bestehende Widerrufsbefugnis des Erben ist rechtlich festgestellt"
        f.heirOtherwiseEntitled [heirExclusionSource]]
  | .other => .bottom
  | .unknown => .fact "Rolle der widerrufenden Person festgestellt" .unknown [revokeSource]

def revocationRules (f : RevocationCase) : List (Branch String) :=
  let s := f.foundation
  let lifetime := match f.route with
    | .lifetime => Guard.assumed "§ 81a für das Stiftungsgeschäft unter Lebenden nach BT-Drs. 19/28173, S. 51"
      true [revokeSource]
    | .testamentary => Guard.bottom
    | .unknown => Guard.fact "Stiftungsgeschäft unter Lebenden" .unknown [revokeSource]
  let scope := Guard.all [.check "Stiftungsgeschäft identifiziert" (!s.isEmpty),
    f.transaction.observed f.asOf "Stiftungsgeschäft" [revokeSource], lifetime]
  let applicable := Guard.all [scope, f.beforeRecognition f.asOf]
  let actorSettlor := match f.actor with
    | .settlor => Guard.top
    | .unknown => .fact "Rolle als Stifter festgestellt" .unknown [revokeSource]
    | _ => .bottom
  let actorHeir := match f.actor with
    | .heir => Guard.top
    | .unknown => .fact "Rolle als Erbe festgestellt" .unknown [heirExclusionSource]
    | _ => .bottom
  [⟨"settlor-may-revoke-before-recognition", [revokeSource], s,
    "Der Stifter ist bis zur Anerkennung zum Widerruf des Stiftungsgeschäfts berechtigt.",
    .all [applicable, actorSettlor, f.power f.asOf], none⟩,
   ⟨"revocation-addressed-to-authority-after-application", [revocationAddresseeSource], s,
    "Nach Antragstellung muss der Widerruf gegenüber der zuständigen Landesbehörde erklärt werden.",
    .all [applicable, f.pendingApplication f.asOf], none⟩,
   ⟨"heir-excluded-from-revocation", [heirExclusionSource], s,
    "Wegen des Antrags des Stifters oder seines einschlägigen Notarauftrags ist der Erbe zum Widerruf nicht berechtigt.",
    .all [applicable, actorHeir,
      .fact "Widerruf betrifft den Erben des Stifters" f.identityOfActorEstablished [heirExclusionSource],
      f.heirRestriction f.asOf], none⟩,
   ⟨"foundation-transaction-was-effectively-revoked", [revokeSource, revocationAddresseeSource, heirExclusionSource], s,
    "Das bezeichnete Stiftungsgeschäft wurde vor der Anerkennung durch eine dazu befugte Person wirksam widerrufen.",
    .all [scope, f.revocation.guard "Erklärung des Widerrufs" [revokeSource] fun event => .all [
      event.observed f.asOf "Wirksame Erklärung des Widerrufs im bezeichneten Zeitpunkt" [revokeSource],
      .check "Widerruf liegt nach Abgabe des Stiftungsgeschäfts" (f.transaction.atTime ≤ event.atTime),
      f.beforeRecognition event.atTime, f.power event.atTime,
      .any [.all [f.pendingApplication event.atTime,
          .fact "Zuständige Landesbehörde ist als Erklärungsadressatin belegt" f.declaredToCompetentAuthority [revocationAddresseeSource]],
        .all [.deny (f.pendingApplication event.atTime),
          .fact "Erklärung erfüllt die vor Antragstellung einschlägigen Adressatenvoraussetzungen" f.otherRecipientAllowed
            [revocationAddresseeSource]]]]], f.revocation.selected.map (·.atTime)⟩,
   ⟨"revocation-of-testamentary-transaction-file", [revokeSource], s,
    "Ein Widerruf der Verfügung von Todes wegen ist nach den erbrechtlichen Vorschriften gesondert zu prüfen.",
    .all [.check "Stiftungsgeschäft identifiziert" (!s.isEmpty),
      f.transaction.observed f.asOf "Stiftungsgeschäft" [revokeSource],
      match f.route with
      | .testamentary => .assumed "Erbrechtlicher Widerrufspfad nach BT-Drs. 19/28173, S. 51" true [revokeSource]
      | .lifetime => .bottom
      | .unknown => .fact "Stiftungsgeschäft von Todes wegen" .unknown [revokeSource]], none⟩]

structure EndowmentTransfer where
  foundation : FoundationCase
  asset : String
  dedicatedAsset : Evidence := .unknown
  cessionSuffices : Evidence := .unknown
  contraryIntent : Evidence := .unknown
  performed : Record Occurrence := {}
  deriving Repr

def transferRules (f : EndowmentTransfer) : List (Branch String) :=
  let scope := Guard.all [f.foundation.recognition, .check "Zugeordneter Vermögensgegenstand bezeichnet" (!f.asset.isEmpty),
    .fact "Vermögensgegenstand ist der Stiftung gewidmet" f.dedicatedAsset [transferSource]]
  let automatic := Guard.all [scope,
    .fact "Zur Übertragung dieses Rechts genügt eine Abtretung" f.cessionSuffices [automaticSource],
    .deny (.fact "Ein anderer Stifterwille ergibt sich aus dem Stiftungsgeschäft" f.contraryIntent [automaticSource])]
  let actual := f.performed.guard "Rechtlich wirksame Übertragung" [transferSource]
    (·.observed f.foundation.asOf "Übertragung des gewidmeten Vermögens" [transferSource])
  [⟨"settlor-must-transfer-dedicated-asset", [transferSource], f.asset,
    "Die Anerkennung begründet die Übertragungspflicht für den bezeichneten gewidmeten Gegenstand.",
    scope, f.foundation.recognised.selected.map (·.atTime)⟩,
   ⟨"dedicated-right-passes-with-recognition", [automaticSource], f.asset,
    "Das durch Abtretung übertragbare gewidmete Recht geht mit der Anerkennung auf die Stiftung über.",
    automatic, f.foundation.recognised.selected.map (·.atTime)⟩,
   ⟨"actual-transfer-of-dedicated-asset", [transferSource], f.asset,
    "Eine tatsächlich bewirkte Übertragung dieses Vermögensgegenstands ist belegt.",
    .all [scope, actual], f.performed.selected.map (·.atTime)⟩,
   ⟨"outstanding-transfer-by-settlor", [transferSource, automaticSource], f.asset,
    "Die Übertragungspflicht für den gewidmeten Gegenstand ist in dieser Akte noch offen zu erfüllen.",
    .all [scope, .deny automatic, .deny actual], none⟩]

private def occurred (name : String) (atTime : Tick) : Occurrence := ⟨name, atTime, .yes⟩

private def recorded (event : α) : Record α := ⟨some event, .yes⟩

private def emptyRecord : Record α := ⟨none, .yes⟩

def basicCharter : Charter :=
  { purpose := .yes, name := .yes, seat := .yes, boardFormation := .yes }

def consumptionCharter : Charter := {
  basicCharter with foundingDurationSet := .yes, planSustainsPurposeAndConsumesAssets := .yes }

def paperTransaction : CreationDocument :=
  .lifetime { declarations := .single { actualDocument := .yes, handwrittenNameSignature := .yes } }
    .no .unknown

def ordinary : FoundationCase := {
  foundation := "Stiftung Lesesaal", settlor := "S", asOf := 20, kind := .perpetual,
  transaction := occurred "Unterzeichnetes Stiftungsgeschäft" 1, charter := basicCharter,
  creationDocument := paperTransaction, memberlessEntity := .yes, purposeFixedBySettlor := .yes,
  equippedForDurableAndSustainablePurpose := .yes, assetsDedicatedForPurpose := .yes,
  dedicatedAssetsAtOwnDisposal := .yes, intendedState := some .hesse, stateAuthorityCompetent := .yes,
  durableFulfilmentAppearsSecured := .yes, sustainableFulfilmentAppearsSecured := .yes,
  threatToPublicGood := .no, recognised := emptyRecord, revokedEffectively := emptyRecord,
  settlorDeath := emptyRecord, supplement := emptyRecord }

def recognisedFoundation : FoundationCase := {
  ordinary with recognised := recorded (occurred "Wirksame Anerkennung derselben Stiftung" 12) }

def tenYearFoundation : FoundationCase := {
  ordinary with
  kind := .consumption .yes, charter := consumptionCharter,
  durableFulfilmentAppearsSecured := .unknown }

def missedCharter : FoundationCase := {
  ordinary with
  transaction := occurred "Stiftungsgeschäft in der letztwilligen Verfügung" 1,
  creationDocument := .testamentary .yes,
  settlorDeath := recorded (occurred "Tod des Stifters" 6),
  charter := { basicCharter with name := .no, seat := .no },
  actualIntentAscertainable := .yes, actualIntentRespected := .yes,
  presumedIntentAscertainable := .yes,
  lastDomesticDomicile := some ⟨"Fulda", .hesse⟩,
  noEvidenceAgainstDefaultDomicile := .yes }

def supplementedFoundation : FoundationCase := {
  missedCharter with
  supplement := recorded ⟨occurred "Wirksame Ergänzung im selben Anerkennungsverfahren" 8, .yes, basicCharter⟩,
  recognised := recorded (occurred "Wirksame Anerkennung derselben Stiftung" 12),
  founderGiftInQuestion := .yes }

def withdrawal : RevocationCase := {
  foundation := ordinary.foundation, transaction := ordinary.transaction, asOf := 20,
  recognised := emptyRecord, application := emptyRecord, applicationToCompetentAuthority := .yes,
  applicationFiledBySettlor := .no, actor := .settlor, route := .lifetime,
  identityOfActorEstablished := .yes, transactionNotariallyRecorded := .no,
  notarialCommission := emptyRecord, revocation := recorded (occurred "Widerruf" 9),
  declaredToCompetentAuthority := .no, otherRecipientAllowed := .yes }

def filedWithdrawal : RevocationCase := {
  withdrawal with
  application := recorded (occurred "Anerkennungsantrag" 5),
  applicationFiledBySettlor := .yes }

def endowedClaim : EndowmentTransfer := {
  foundation := recognisedFoundation, asset := "Darlehensrückzahlungsforderung F1",
  dedicatedAsset := .yes, cessionSuffices := .yes, contraryIntent := .no, performed := emptyRecord }

def endowedLand : EndowmentTransfer :=
  { endowedClaim with asset := "Grundstück Flurstück G1", cessionSuffices := .no }

private def result (findings : List (Branch String)) (id : String) : Option Evidence :=
  (findings.find? fun b => b.id == id).map fun branch =>
    if branch.supported then .yes else if branch.guard.established false then .no else .unknown

private def eventAt (findings : List (Branch String)) (id : String) : Option Tick :=
  (findings.find? fun b => b.id == id && b.supported).bind (·.eventAt)

theorem recognitionDutyAndFormationAreSeparate :
    result (foundationRules ordinary) "authority-must-recognise-foundation" = some .yes ∧
    result (foundationRules ordinary) "foundation-created-by-transaction-and-recognition" = some .no ∧
    result (foundationRules recognisedFoundation) "foundation-definition-characteristics" = some .yes ∧
    eventAt (foundationRules recognisedFoundation) "foundation-created-by-transaction-and-recognition" = some 12 ∧
    result (foundationRules { recognisedFoundation with asOf := 11 })
      "foundation-created-by-transaction-and-recognition" = some .no ∧
    result (foundationRules { recognisedFoundation with stateAuthorityCompetent := .no })
      "foundation-created-by-transaction-and-recognition" = some .no ∧
    result (foundationRules { recognisedFoundation with revokedEffectively := recorded (occurred "Widerruf" 9) })
      "foundation-created-by-transaction-and-recognition" = some .no := by decide

theorem charterContentAndDedicatedAssetsAreDifferentConditions :
    result (foundationRules ordinary) "foundation-planned-for-indefinite-duration" = some .yes ∧
    result (foundationRules ordinary) "consumption-foundation-terms-established" = some .no ∧
    result (foundationRules missedCharter) "settlor-must-provide-charter-with-statutory-minimum" = some .yes ∧
    result (foundationRules missedCharter) "charter-includes-purpose" = some .yes ∧
    result (foundationRules missedCharter) "charter-includes-name" = some .no ∧
    result (foundationRules missedCharter) "charter-includes-seat" = some .no ∧
    result (foundationRules missedCharter) "charter-sets-board-formation" = some .yes ∧
    result (foundationRules { ordinary with dedicatedAssetsAtOwnDisposal := .no })
      "founder-dedicates-assets-for-purpose" = some .no := by decide

theorem consumerCharterAndTenYearRuleAreIndependentOfSustainability :
    result (foundationRules tenYearFoundation) "consumption-foundation-terms-established" = some .yes ∧
    result (foundationRules tenYearFoundation) "consumption-duration-specified-in-charter" = some .yes ∧
    result (foundationRules tenYearFoundation) "ten-years-support-durable-consumption-purpose" = some .yes ∧
    result (foundationRules tenYearFoundation) "authority-must-recognise-foundation" = some .yes ∧
    result (foundationRules { tenYearFoundation with kind := .consumption .no })
      "authority-must-recognise-foundation" = some .unknown ∧
    result (foundationRules { tenYearFoundation with sustainableFulfilmentAppearsSecured := .no })
      "authority-must-recognise-foundation" = some .no ∧
    result (foundationRules { tenYearFoundation with charter := { consumptionCharter with
      planSustainsPurposeAndConsumesAssets := .no } }) "consumption-charter-provides-purpose-and-complete-use" =
      some .no := by decide

theorem foundationFormChoosesOnlyTheApplicableRoute :
    result (foundationRules ordinary) "creation-transaction-form-satisfied" = some .yes ∧
    result (foundationRules missedCharter) "creation-transaction-form-satisfied" = some .yes ∧
    result (foundationRules { ordinary with creationDocument := .testamentary .no })
      "creation-transaction-form-satisfied" = some .no ∧
    result (foundationRules { ordinary with creationDocument := .lifetime {} .yes .no })
      "creation-transaction-form-satisfied" = some .no ∧
    result (foundationRules { ordinary with creationDocument := .lifetime {} .yes .yes })
      "creation-transaction-form-satisfied" = some .yes ∧
    result (foundationRules { ordinary with creationDocument := .lifetime {} .yes .unknown })
      "authority-must-recognise-foundation" = some .unknown := by decide

theorem noPublicDutyWhenDangerIsProvedAndSilenceLeavesItOpen :
    result (foundationRules { ordinary with threatToPublicGood := .yes })
      "authority-must-recognise-foundation" = some .no ∧
    result (foundationRules { ordinary with threatToPublicGood := .yes })
      "established-public-danger-bars-recognition" = some .yes ∧
    result (foundationRules { ordinary with threatToPublicGood := .unknown })
      "authority-must-recognise-foundation" = some .unknown ∧
    result (foundationRules { ordinary with
      threatToPublicGood := .unknown, dangerNotProvenAfterCompleteReview := .yes })
      "authority-must-recognise-foundation" = some .yes ∧
    result (foundationRules { ordinary with
      threatToPublicGood := .disputed, dangerNotProvenAfterCompleteReview := .yes })
      "authority-must-recognise-foundation" = some .unknown :=
  by decide

theorem supplementRespectsDeathTransactionAndIntentionPriority :
    result (supplementationRules missedCharter) "authority-must-supplement-charter-after-death" = some .yes ∧
    result (supplementationRules supplementedFoundation) "actual-intent-respected-in-supplementation" = some .yes ∧
    result (supplementationRules missedCharter) "supplementation-uses-presumed-intent" = some .no ∧
    result (supplementationRules { missedCharter with actualIntentAscertainable := .no })
      "supplementation-uses-presumed-intent" = some .yes ∧
    result (supplementationRules { missedCharter with actualIntentAscertainable := .unknown })
      "supplementation-uses-presumed-intent" = some .unknown ∧
    result (supplementationRules { missedCharter with settlorDeath := emptyRecord })
      "authority-must-supplement-charter-after-death" = some .no ∧
    result (supplementationRules { missedCharter with purposeFixedBySettlor := .no })
      "authority-must-supplement-charter-after-death" = some .no ∧
    result (supplementationRules { missedCharter with sustainableFulfilmentAppearsSecured := .no })
      "authority-must-supplement-charter-after-death" = some .no := by decide

theorem domicileFallbackRequiresMissingSeatAndLegalDoubt :
    result (supplementationRules missedCharter) "missing-seat-presumed-at-last-domestic-domicile" = some .yes ∧
    result (supplementationRules { missedCharter with noEvidenceAgainstDefaultDomicile := .no })
      "missing-seat-presumed-at-last-domestic-domicile" = some .no ∧
    result (supplementationRules { missedCharter with lastDomesticDomicile := none })
      "missing-seat-presumed-at-last-domestic-domicile" = some .unknown ∧
    result (supplementationRules { missedCharter with charter := { missedCharter.charter with seat := .yes } })
      "missing-seat-presumed-at-last-domestic-domicile" = some .no := by decide

theorem lateRecognitionFictionOnlyCoversTheSettlorsGift :
    eventAt (foundationRules supplementedFoundation) "foundation-created-by-transaction-and-recognition" = some 12 ∧
    result (foundationRules supplementedFoundation) "foundation-deemed-to-preexist-death-for-settlor-gift" = some .yes ∧
    eventAt (foundationRules supplementedFoundation) "foundation-deemed-to-preexist-death-for-settlor-gift" = none ∧
    result (foundationRules { supplementedFoundation with founderGiftInQuestion := .no })
      "foundation-deemed-to-preexist-death-for-settlor-gift" = some .no ∧
    result (foundationRules { supplementedFoundation with supplement := emptyRecord })
      "foundation-deemed-to-preexist-death-for-settlor-gift" = some .no ∧
    result (foundationRules { supplementedFoundation with transaction := occurred "Errichtung nach dem Tod" 7 })
      "foundation-created-by-transaction-and-recognition" = some .no := by decide

theorem tenYearRuleRequiresADurationInTheApplicableCharter :
    result (foundationRules { tenYearFoundation with charter := { consumptionCharter with
      foundingDurationSet := .no } }) "ten-years-support-durable-consumption-purpose" = some .no ∧
    result (foundationRules { supplementedFoundation with
      kind := .consumption .yes, charter := { missedCharter.charter with foundingDurationSet := .no },
      supplement := recorded ⟨occurred "Satzung einschließlich Dauer ergänzt" 8, .yes, consumptionCharter⟩ })
      "ten-years-support-durable-consumption-purpose" = some .yes := by decide

theorem revocationBeforeRecognitionUsesTheCorrectRecipient :
    result (revocationRules withdrawal) "settlor-may-revoke-before-recognition" = some .yes ∧
    result (revocationRules withdrawal) "foundation-transaction-was-effectively-revoked" = some .yes ∧
    result (revocationRules filedWithdrawal) "revocation-addressed-to-authority-after-application" = some .yes ∧
    result (revocationRules filedWithdrawal) "foundation-transaction-was-effectively-revoked" = some .no ∧
    result (revocationRules { filedWithdrawal with declaredToCompetentAuthority := .yes })
      "foundation-transaction-was-effectively-revoked" = some .yes ∧
    result (revocationRules { withdrawal with recognised := recorded (occurred "Anerkennung" 8) })
      "foundation-transaction-was-effectively-revoked" = some .no ∧
    result (revocationRules { withdrawal with route := .testamentary })
      "revocation-of-testamentary-transaction-file" = some .yes ∧
    result (revocationRules { withdrawal with route := .testamentary })
      "foundation-transaction-was-effectively-revoked" = some .no := by decide

theorem heirExclusionHasTwoStatutoryRoutes :
    result (revocationRules { filedWithdrawal with actor := .heir, heirOtherwiseEntitled := .yes })
      "heir-excluded-from-revocation" = some .yes ∧
    result (revocationRules { withdrawal with
      actor := .heir, heirOtherwiseEntitled := .yes,
      transactionNotariallyRecorded := .yes, notarialCommission := recorded (occurred "Auftrag" 4) })
      "heir-excluded-from-revocation" = some .yes ∧
    result (revocationRules { withdrawal with
      actor := .heir, heirOtherwiseEntitled := .yes,
      notarialCommission := recorded (occurred "Auftrag ohne Beurkundung" 4) })
      "heir-excluded-from-revocation" = some .no ∧
    result (revocationRules { withdrawal with actor := .heir, heirOtherwiseEntitled := .unknown })
      "foundation-transaction-was-effectively-revoked" = some .unknown := by decide

theorem automaticAndOutstandingTransferRespectTheAssetAndContraryIntent :
    eventAt (transferRules endowedClaim) "dedicated-right-passes-with-recognition" = some 12 ∧
    result (transferRules endowedClaim) "outstanding-transfer-by-settlor" = some .no ∧
    result (transferRules endowedLand) "dedicated-right-passes-with-recognition" = some .no ∧
    result (transferRules endowedLand) "outstanding-transfer-by-settlor" = some .yes ∧
    result (transferRules { endowedClaim with contraryIntent := .yes })
      "dedicated-right-passes-with-recognition" = some .no ∧
    result (transferRules { endowedClaim with contraryIntent := .unknown })
      "outstanding-transfer-by-settlor" = some .unknown ∧
    result (transferRules { endowedLand with performed := recorded (occurred "Vollzogene Übereignung" 15) })
      "outstanding-transfer-by-settlor" = some .no ∧
    result (transferRules { endowedLand with foundation := ordinary })
      "settlor-must-transfer-dedicated-asset" = some .no := by decide

private def establishmentDemo (id description : String) (f : FoundationCase) : PackageCase :=
  ⟨id, description, foundationRules f ++ supplementationRules f, some f.asOf, [],
    ["Gemeinwohlprognose, zuständige Landesbehörde und Wirksamkeit des konkreten Bescheids werden als bezeichnete Befunde übernommen."]⟩

private def withdrawalDemo (id description : String) (f : RevocationCase) : PackageCase :=
  ⟨id, description, revocationRules f, some f.asOf, [],
    ["Empfang, sonstige Widerrufsform und die übrige Erbenbefugnis sind fallbezogene Eingaben."]⟩

private def transferDemo (id description : String) (f : EndowmentTransfer) : PackageCase :=
  ⟨id, description, transferRules f, some f.foundation.asOf, [],
    ["Geschäft oder Registervorgang einer rechtsgeschäftlichen Einzelübertragung bleibt eine eigene Prüfung."]⟩

def establishmentCases : List PackageCase := [
  establishmentDemo "fn-duty" "Vollständiges Stiftungsgeschäft mit Schriftform und tragfähiger Prognose vor Anerkennung." ordinary,
  establishmentDemo "fn-recognition" "Wirksame Anerkennung durch die zuständige Landesbehörde bei t=12." recognisedFoundation,
  establishmentDemo "fn-before-recognition" "Entstehung am Bewertungszeitpunkt t=11 vor der Anerkennung." { recognisedFoundation with asOf := 11 },
  establishmentDemo "fn-wrong-authority" "Die angerufene Behörde ist für den vorgesehenen Stiftungssitz unzuständig."
    { recognisedFoundation with stateAuthorityCompetent := .no },
  establishmentDemo "fn-no-assets-for-own-disposition" "Das gewidmete Vermögen soll nie zur eigenen Verfügung überlassen werden."
    { ordinary with dedicatedAssetsAtOwnDisposal := .no },
  establishmentDemo "fn-danger" "Eine Gemeinwohlgefahr ist festgestellt." { ordinary with threatToPublicGood := .yes },
  establishmentDemo "fn-danger-open" "Die Gemeinwohlfrage wurde in der unvollständigen Fallakte nicht abschließend untersucht."
    { ordinary with threatToPublicGood := .unknown },
  establishmentDemo "fn-risk-unproven-after-review" "Nach abgeschlossener behördlicher Prüfung ist eine befürchtete Gefahr unbelegt."
    { ordinary with threatToPublicGood := .unknown, dangerNotProvenAfterCompleteReview := .yes },
  establishmentDemo "fn-ten-years" "Satzung mit zehn Jahren, Verbrauchsplan und eigenständig belegter Nachhaltigkeit." tenYearFoundation,
  establishmentDemo "fn-less-than-ten" "Die Satzungsdauer erreicht zehn Jahre nicht. Die Dauerprognose ist offen."
    { tenYearFoundation with kind := .consumption .no },
  establishmentDemo "fn-no-sustainability" "Die Dauer genügt der Zehnjahresregel. Die nachhaltige Erfüllung ist ausdrücklich nicht gesichert."
    { tenYearFoundation with sustainableFulfilmentAppearsSecured := .no },
  establishmentDemo "fn-no-consumption-plan" "Die Satzung nennt die Dauer, enthält aber keinen geeigneten Verbrauchsplan."
    { tenYearFoundation with charter := { consumptionCharter with planSustainsPurposeAndConsumesAssets := .no } },
  establishmentDemo "fn-no-fixed-duration" "Zehnjahresprognose bejaht, die Fallakte weist aber keine bestimmte Errichtungsdauer in der Satzung aus."
    { tenYearFoundation with charter := { consumptionCharter with foundingDurationSet := .no } },
  establishmentDemo "fn-required-stricter-form-missing" "Eine ausdrücklich vorgeschriebene strengere Form wurde verfehlt."
    { ordinary with creationDocument := .lifetime {} .yes .no },
  establishmentDemo "fn-required-stricter-form-open" "Die Erfüllung einer ausdrücklich vorgeschriebenen strengeren Form ist ungeklärt."
    { ordinary with creationDocument := .lifetime {} .yes .unknown },
  establishmentDemo "fn-testamentary-form-invalid" "Das Stiftungsgeschäft ist in einer formunwirksamen letztwilligen Verfügung enthalten."
    { missedCharter with creationDocument := .testamentary .no },
  establishmentDemo "fn-supplement-required" "Stifter verstorben. Zweck und Vermögen sind festgelegt. Name und Sitz fehlen." missedCharter,
  establishmentDemo "fn-no-death" "Der Stifter lebt. Die Voraussetzungen einer behördlichen Ergänzung nach § 81 Abs. 4 fehlen."
    { missedCharter with settlorDeath := emptyRecord },
  establishmentDemo "fn-no-stated-purpose" "Der verstorbene Stifter hat im Geschäft noch keinen Zweck vorgegeben."
    { missedCharter with purposeFixedBySettlor := .no },
  establishmentDemo "fn-no-domestic-domicile-evidence" "Zum letzten inländischen Wohnsitz fehlt ein Befund."
    { missedCharter with lastDomesticDomicile := none },
  establishmentDemo "fn-presumed-will" "Wirklicher Wille nicht ermittelbar, mutmaßlicher Wille wird konkret festgestellt."
    { missedCharter with actualIntentAscertainable := .no },
  establishmentDemo "fn-will-open" "Zum wirklichen Willen fehlt ein Befund. Ein mutmaßlicher Wille steht zur Prüfung."
    { missedCharter with actualIntentAscertainable := .unknown },
  establishmentDemo "fn-recognition-after-death" "Ergänzung t=8 und wirksame Anerkennung t=12 nach Tod t=6. Zuwendung des Stifters."
    supplementedFoundation,
  establishmentDemo "fn-third-party-gift" "Anerkennung nach dem Tod des Stifters. Die gesonderte Zuwendung stammt von einer anderen Person."
    { supplementedFoundation with founderGiftInQuestion := .no },
  establishmentDemo "fn-impossible-supplement-order" "Die Zeitangaben würden das Stiftungsgeschäft erst nach dem Tod des Stifters ansetzen."
    { supplementedFoundation with transaction := occurred "Errichtung nach dem Tod" 7 },
  establishmentDemo "fn-revoked-transaction" "Der wirksame Widerruf t=9 liegt vor der behaupteten Anerkennung t=12."
    { recognisedFoundation with revokedEffectively := recorded (occurred "Widerruf" 9) }]

def withdrawalCases : List PackageCase := [
  withdrawalDemo "fn-withdrawal-no-application" "Widerruf der Stifterin vor Antragstellung beim zuvor rechtlich geeigneten Adressaten." withdrawal,
  withdrawalDemo "fn-withdrawal-wrong-recipient" "Die Erklärung t=9 geht nach Antrag t=5 an einen anderen Empfänger." filedWithdrawal,
  withdrawalDemo "fn-withdrawal-authority" "Die Erklärung t=9 richtet sich nach Antrag t=5 an die zuständige Landesbehörde."
    { filedWithdrawal with declaredToCompetentAuthority := .yes },
  withdrawalDemo "fn-withdrawal-after-recognition" "Widerruf t=9 erst nach wirksamer Anerkennung t=8."
    { withdrawal with recognised := recorded (occurred "Anerkennung" 8) },
  withdrawalDemo "fn-testamentary-withdrawal" "Das Stiftungsgeschäft ist in einer Verfügung von Todes wegen enthalten."
    { withdrawal with route := .testamentary },
  withdrawalDemo "fn-heir-filed" "Der Erbe will nach dem vom Stifter selbst eingereichten Antrag widerrufen."
    { filedWithdrawal with actor := .heir, heirOtherwiseEntitled := .yes },
  withdrawalDemo "fn-heir-notary-commission" "Der Stifter übertrug dem beurkundenden Notar vor dem Widerruf die Antragstellung."
    { withdrawal with
      actor := .heir, heirOtherwiseEntitled := .yes, transactionNotariallyRecorded := .yes,
      notarialCommission := recorded (occurred "Auftrag" 4) },
  withdrawalDemo "fn-heir-no-establishment" "Der Erbe hat möglicherweise eine sonstige Widerrufsbefugnis. Ein Befund dazu fehlt."
    { withdrawal with actor := .heir, heirOtherwiseEntitled := .unknown }]

def transferCases : List PackageCase := [
  transferDemo "fn-claim-passes" "Gewidmete und abtretbare Forderung ohne abweichenden Stifterwillen." endowedClaim,
  transferDemo "fn-land-still-to-transfer" "Gewidmetes Grundstück bedarf einer dinglichen Übertragung." endowedLand,
  transferDemo "fn-contrary-will" "Das Stiftungsgeschäft bestimmt einen anderen Übergang für die abtretbare Forderung."
    { endowedClaim with contraryIntent := .yes },
  transferDemo "fn-contrary-will-open" "Der genaue Wortlaut des Stiftungsgeschäfts zum Übergang liegt noch nicht vor."
    { endowedClaim with contraryIntent := .unknown },
  transferDemo "fn-land-transferred" "Die selbständig wirksame Übertragung des Grundstücks ist ab t=15 belegt."
    { endowedLand with performed := recorded (occurred "Vollzogene Übereignung" 15) },
  transferDemo "fn-no-transfer-before-recognition" "Es liegt zunächst nur ein Stiftungsgeschäft vor." { endowedLand with foundation := ordinary }]

def package : Package := ⟨"foundation-recognition", "Errichtung, Anerkennung und Anfangsvermögen der Stiftung (§§ 80–82a BGB)",
  establishmentCases ++ withdrawalCases ++ transferCases⟩

end GermanLegalLean.BGB.FoundationRecognition
