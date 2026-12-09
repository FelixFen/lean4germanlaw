import GermanLegalLean.Statutes.BGB.PerformanceBreach

namespace GermanLegalLean.BGB.FoundationConstitutionAndCapital

open PerformanceBreach (Occurrence Record)

abbrev constitutionSource := "bgb.83.1.1.constitution-bases"
abbrev actualWillSource := "bgb.83.2.1.original-expressed-will"
abbrev presumedWillSource := "bgb.83.2.1.presumed-will"
abbrev administrationSource := "bgb.83a.1.domestic-administration"
abbrev ordinaryAssetsSource := "bgb.83b.1.1.perpetual-foundation-assets"
abbrev consumptionAssetsSource := "bgb.83b.1.2.consumption-only-other-assets"
abbrev initialCapitalSource := "bgb.83b.2.1.initial-endowment"
abbrev donatedCapitalSource := "bgb.83b.2.2.designated-contribution"
abbrev allocatedCapitalSource := "bgb.83b.2.3.foundation-allocation"
abbrev founderReservationSource := "bgb.83b.3.1.founder-assigns-endowed-part"
abbrev assetSeparationSource := "bgb.83b.4.1.separate-administration"
abbrev purposeOnlySource := "bgb.83b.4.2.foundation-purpose-only"
abbrev preserveCapitalSource := "bgb.83c.1.1.preserve-capital"
abbrev useBenefitsSource := "bgb.83c.1.2.use-benefits-for-purpose"
abbrev reallocationGainSource := "bgb.83c.1.3.reallocation-gain"
abbrev permittedConsumptionSource := "bgb.83c.2.1.charter-permits-part-use"
abbrev restorationSource := "bgb.83c.2.2.foreseeable-restoration-duty"
abbrev landExceptionSource := "bgb.83c.3.1.state-exception"

inductive Duration
  | permanent
  | consumption
  | unknown
  deriving Repr

structure Situation where
  foundation : String
  asOf : Tick
  existsLegally : Evidence := .unknown
  duration : Duration := .unknown
  deriving Repr

def Situation.active (c : Situation) (sources : List String) : Guard := .all [
  .check "Rechtsfähige Stiftung für diese Frage bezeichnet" (!c.foundation.isEmpty),
  .fact "Diese rechtsfähige Stiftung besteht im Bewertungszeitpunkt" c.existsLegally sources]

def Situation.permanent (c : Situation) : Guard :=
  match c.duration with
  | .permanent => .top
  | .consumption => .bottom
  | .unknown => .fact "Stiftung auf unbestimmte Zeit errichtet" .unknown [ordinaryAssetsSource]

def Situation.consumption (c : Situation) : Guard :=
  match c.duration with
  | .permanent => .bottom
  | .consumption => .top
  | .unknown => .fact "Verbrauchsstiftung" .unknown [consumptionAssetsSource]

inductive ConstitutionActor
  | organ
  | supervisoryAuthority (competent : Evidence)
  | outsideActor
  | unknown
  deriving Repr

structure ConstitutionCase where
  situation : Situation
  issue : String
  federalLawGoverns : Evidence := .unknown
  stateLawGoverns : Evidence := .unknown
  transactionContainsTerm : Evidence := .unknown
  charterContainsTerm : Evidence := .unknown
  actor : ConstitutionActor := .unknown
  isActivityForThisFoundation : Evidence := .unknown
  originalWillAscertainable : Evidence := .unknown
  presumptionAscertainable : Evidence := .unknown
  actualActionFollowsWill : Evidence := .unknown
  domesticAdministration : Evidence := .unknown
  deriving Repr

def ConstitutionCase.applicableActor (c : ConstitutionCase) : Guard :=
  let activity := Guard.fact "Tätigkeit für diese Stiftung oder Aufsicht über diese Stiftung festgestellt"
    c.isActivityForThisFoundation [actualWillSource, presumedWillSource]
  match c.actor with
  | .organ => activity
  | .supervisoryAuthority competent => .all [activity,
    .fact "Für diesen Aufsichtsgegenstand zuständige Behörde" competent [actualWillSource, presumedWillSource]]
  | .outsideActor => .bottom
  | .unknown => .fact "Rolle als Organ oder zuständige Aufsichtsbehörde festgestellt" .unknown [actualWillSource]

def constitutionRules (c : ConstitutionCase) : List (Branch String) :=
  let subject := s!"{c.situation.foundation} · {c.issue}"
  let scope := Guard.all [c.situation.active [constitutionSource],
    .check "Konkrete Verfassungsfrage bezeichnet" (!c.issue.isEmpty)]
  let federal := Guard.fact "Bundesrecht bestimmt den konkreten Inhalt des untersuchten Verfassungspunkts"
    c.federalLawGoverns [constitutionSource]
  let state := Guard.fact "Landesrecht bestimmt den konkreten Inhalt des untersuchten Verfassungspunkts"
    c.stateLawGoverns [constitutionSource]
  let deed := Guard.fact "Einschlägige Bestimmung im wirksamen Stiftungsgeschäft festgestellt"
    c.transactionContainsTerm [constitutionSource]
  let charter := Guard.fact "Einschlägige Bestimmung in der anwendbaren Stiftungssatzung festgestellt"
    c.charterContainsTerm [constitutionSource]
  let privateBasis := Guard.all [scope, .deny (.any [federal, state])]
  let activity := Guard.all [scope, c.applicableActor]
  let actual := Guard.fact "Bei der Errichtung geäußerter wirklicher Stifterwille ist für diese Frage feststellbar"
    c.originalWillAscertainable [actualWillSource]
  let presumed := Guard.all [.deny actual,
    .fact "Mutmaßlicher Stifterwille ist für diese Frage feststellbar"
      c.presumptionAscertainable [presumedWillSource]]
  let domestic := Guard.fact "Tatsächliche Verwaltung der Stiftung findet im Inland statt"
    c.domesticAdministration [administrationSource]
  [⟨"federal-law-is-constitutional-basis", [constitutionSource], subject,
    "Der bezeichnete Teil der Stiftungsverfassung beruht auf Bundesrecht.", .all [scope, federal], none⟩,
   ⟨"state-law-is-constitutional-basis", [constitutionSource], subject,
    "Der bezeichnete Teil der Stiftungsverfassung beruht auf Landesrecht.", .all [scope, state], none⟩,
   ⟨"deed-governs-remaining-constitutional-issue", [constitutionSource], subject,
    "Der gesetzlich freie Verfassungspunkt bestimmt sich nach dem Stiftungsgeschäft.", .all [privateBasis, deed], none⟩,
   ⟨"charter-governs-remaining-constitutional-issue", [constitutionSource], subject,
    "Der gesetzlich freie Verfassungspunkt bestimmt sich nach der Satzung.", .all [privateBasis, charter], none⟩,
   ⟨"actor-must-follow-original-expressed-will", [actualWillSource], subject,
    "Für die Tätigkeit ist der bei Errichtung zum Ausdruck gekommene Wille des Stifters zu beachten.", .all [activity, actual], none⟩,
   ⟨"actor-must-follow-presumed-will-in-default", [presumedWillSource], subject,
    "Für diese Tätigkeit ist hilfsweise der mutmaßliche Stifterwille zu beachten.", .all [activity, presumed], none⟩,
   ⟨"actor-has-followed-applicable-settlor-will", [actualWillSource, presumedWillSource], subject,
    "Die konkrete Tätigkeit achtet den einschlägigen Stifterwillen.",
    .all [activity, .any [actual, presumed],
      .fact "Beachtung des festgestellten Willens ist für die Tätigkeit belegt"
        c.actualActionFollowsWill [actualWillSource, presumedWillSource]], none⟩,
   ⟨"foundation-must-administer-in-germany", [administrationSource], c.situation.foundation,
    "Die Stiftung hat ihre Verwaltung im Inland zu führen.", c.situation.active [administrationSource], none⟩,
   ⟨"foundation-administers-in-germany", [administrationSource], c.situation.foundation,
    "Der Ort der tatsächlichen Verwaltung erfüllt § 83a BGB.",
    .all [c.situation.active [administrationSource], domestic], none⟩]

inductive Origin
  | endowment
  | gift (donorAllocatedToCapital : Evidence)
  | other
  | unknown
  deriving Repr

structure AssetCase where
  situation : Situation
  asset : String
  belongsToFoundation : Evidence := .unknown
  origin : Origin
  founderReservation : Record Occurrence := {}
  reservationInCreationTransaction : Evidence := .unknown
  reservationSelectsOnlyPartOfEndowment : Evidence := .unknown
  reservationIncludesThisAsset : Evidence := .unknown
  foundationAllocation : Record Occurrence := {}
  allocationIncludesThisAsset : Evidence := .unknown
  separatedFromForeignAssets : Evidence := .unknown
  usedForStatutoryPurpose : Evidence := .unknown
  deriving Repr

def AssetCase.scope (c : AssetCase) : Guard := .all [
  c.situation.active [ordinaryAssetsSource, consumptionAssetsSource],
  .check "Vermögensgegenstand für diese rechtliche Zuordnung bezeichnet" (!c.asset.isEmpty),
  .fact "Vermögensgegenstand gehört der Stiftung" c.belongsToFoundation [ordinaryAssetsSource, consumptionAssetsSource]]

def AssetCase.endowed (c : AssetCase) : Guard :=
  match c.origin with
  | .endowment => .top
  | .unknown => .fact "Gegenstand gehört zum gewidmeten Vermögen" .unknown [initialCapitalSource]
  | _ => .bottom

def AssetCase.reserved (c : AssetCase) : Guard := .all [c.endowed,
  c.founderReservation.guard "Wirksame Bestimmung durch den Stifter" [founderReservationSource] fun event => .all [
    event.observed c.situation.asOf "Rechtlich einschlägige Bestimmung zu sonstigem Vermögen" [founderReservationSource],
    .fact "Bestimmung ist Teil des Stiftungsgeschäfts" c.reservationInCreationTransaction [founderReservationSource],
    .fact "Bestimmung umfasst nur einen Teil des gewidmeten Vermögens"
      c.reservationSelectsOnlyPartOfEndowment [founderReservationSource],
    .fact "Dieser Gegenstand gehört zum bezeichneten Teil" c.reservationIncludesThisAsset [founderReservationSource]]]

def AssetCase.addedByDonor (c : AssetCase) : Guard :=
  match c.origin with
  | .gift allocated => .fact "Zuwendender hat gerade dieses zugewendete Vermögen für das Grundstockvermögen bestimmt"
    allocated [donatedCapitalSource]
  | .unknown => .fact "Nachweis einer Zustiftung für diesen Gegenstand" .unknown [donatedCapitalSource]
  | _ => .bottom

def AssetCase.addedByFoundation (c : AssetCase) : Guard :=
  c.foundationAllocation.guard "Wirksame eigene Bestimmung zu Grundstockvermögen" [allocatedCapitalSource] fun event => .all [
    event.observed c.situation.asOf "Bestimmung durch diese Stiftung" [allocatedCapitalSource],
    .fact "Die Bestimmung erfasst den konkreten Vermögensgegenstand"
      c.allocationIncludesThisAsset [allocatedCapitalSource]]

def assetRules (c : AssetCase) : List (Branch String) :=
  let subject := s!"{c.situation.foundation} · {c.asset}"
  let scope := c.scope
  let permanent := Guard.all [scope, c.situation.permanent]
  let consumption := Guard.all [scope, c.situation.consumption]
  let initial := Guard.all [c.endowed, .deny c.reserved]
  let donor := c.addedByDonor
  let allocation := c.addedByFoundation
  let capitalRoute := Guard.any [initial, donor, allocation]
  [⟨"permanent-foundation-distinguishes-capital-and-other-assets", [ordinaryAssetsSource], c.situation.foundation,
    "Bei der auf unbestimmte Zeit errichteten Stiftung sind Grundstockvermögen und sonstiges Vermögen zu unterscheiden.",
    .all [c.situation.active [ordinaryAssetsSource], c.situation.permanent], none⟩,
   ⟨"consumption-foundation-has-only-other-assets", [consumptionAssetsSource], subject,
    "Bei der Verbrauchsstiftung gehört vorhandenes Stiftungsvermögen zum sonstigen Vermögen.", consumption, none⟩,
   ⟨"founder-reserves-endowed-part-as-other-assets", [founderReservationSource], subject,
    "Die wirksame Bestimmung des Stifters lässt diesen gewidmeten Teil zunächst zum sonstigen Vermögen zählen.",
    .all [permanent, c.reserved], c.founderReservation.selected.map (·.atTime)⟩,
   ⟨"asset-is-initial-foundation-capital", [initialCapitalSource, founderReservationSource], subject,
    "Der zugewiesene gewidmete Gegenstand gehört zum Grundstockvermögen.", .all [permanent, initial], none⟩,
   ⟨"asset-belongs-to-capital-by-donor-allocation", [donatedCapitalSource], subject,
    "Eingegangene Zustiftung dieses Gegenstands zum Grundstockvermögen.", .all [permanent, donor], none⟩,
   ⟨"asset-belongs-to-capital-by-foundation-allocation", [allocatedCapitalSource], subject,
    "Die Stiftung hat den Gegenstand wirksam zum Grundstockvermögen bestimmt.", .all [permanent, allocation],
    c.foundationAllocation.selected.map (·.atTime)⟩,
   ⟨"asset-classified-as-foundation-capital", [initialCapitalSource, donatedCapitalSource, allocatedCapitalSource], subject,
    "Der Gegenstand gehört im Bewertungszeitpunkt zum Grundstockvermögen.", .all [permanent, capitalRoute], none⟩,
   ⟨"asset-classified-as-other-foundation-assets", [ordinaryAssetsSource, consumptionAssetsSource, founderReservationSource], subject,
    "Der Gegenstand gehört im Bewertungszeitpunkt zum sonstigen Stiftungsvermögen.",
    .any [consumption, .all [permanent, .deny capitalRoute]], none⟩,
   ⟨"foundation-assets-must-be-administered-separately", [assetSeparationSource], subject,
    "Stiftungsvermögen ist getrennt von fremdem Vermögen zu verwalten.", scope, none⟩,
   ⟨"handling-keeps-foundation-assets-separate", [assetSeparationSource], subject,
    "Die geprüfte Verwaltung hält eigenes Stiftungsvermögen von fremdem Vermögen getrennt.",
    .all [scope, .fact "Getrennte Verwaltung im Umfang dieses Gegenstands belegt"
      c.separatedFromForeignAssets [assetSeparationSource]], none⟩,
   ⟨"foundation-assets-may-be-used-only-for-purpose", [purposeOnlySource], subject,
    "Der Umgang mit diesem Stiftungsvermögen ist auf den Stiftungszweck beschränkt.", scope, none⟩,
   ⟨"use-of-foundation-assets-serves-purpose", [purposeOnlySource], subject,
    "Die bezeichnete Verwendung erfüllt den Stiftungszweck.",
    .all [scope, .fact "Verwendung für den bestätigten Stiftungszweck belegt" c.usedForStatutoryPurpose [purposeOnlySource]], none⟩]

inductive CapitalUse
  | benefit
  | reallocationGain
  | capitalPart
  | other
  | unknown
  deriving BEq, Repr

structure CharterPermission where
  authorization : Occurrence
  coversThisPart : Evidence := .unknown
  confinedToPart : Evidence := .unknown
  requiresRestorationOfConsumedPart : Evidence := .unknown
  restorationForeseeable : Evidence := .unknown
  deriving Repr

structure RegulatoryOrder where
  order : Occurrence
  starts : Tick
  firstExcluded : Tick
  coversThisPart : Evidence := .unknown
  deriving Repr

structure CapitalCase where
  situation : Situation
  part : String
  withinCapital : Evidence := .unknown
  requestedUse : CapitalUse := .unknown
  servesFoundationPurpose : Evidence := .unknown
  gainFromReallocationEstablished : Evidence := .unknown
  charterForbidsReallocationGains : Evidence := .unknown
  preservationGuaranteed : Evidence := .unknown
  charterPermission : Record CharterPermission := {}
  actuallyConsumed : Record Occurrence := {}
  foundationApplication : Record Occurrence := {}
  appliesToThisPart : Evidence := .unknown
  stateLawAllowsAuthorization : Evidence := .unknown
  stateAuthorityCompetent : Evidence := .unknown
  leavesLongTermPurposeIntact : Evidence := .unknown
  receivedStateOrder : Record RegulatoryOrder := {}
  deriving Repr

def CapitalCase.scope (c : CapitalCase) : Guard := .all [
  c.situation.active [preserveCapitalSource], c.situation.permanent,
  .check "Betroffener Teil des Grundstockvermögens bezeichnet" (!c.part.isEmpty),
  .fact "Betroffener Teil gehört zum Grundstockvermögen" c.withinCapital [preserveCapitalSource]]

def CapitalCase.useMatches (c : CapitalCase) (kind : CapitalUse) (source : String) : Guard :=
  if c.requestedUse == .unknown then .fact "Art der konkret zu prüfenden Verwendung bestimmt" .unknown [source]
  else .check "Angegebene Verwendungsart entspricht diesem Regelzweig" (c.requestedUse == kind)

def CapitalCase.purpose (c : CapitalCase) : Guard :=
  .fact "Bezeichnete Verwendung verfolgt den Stiftungszweck" c.servesFoundationPurpose [purposeOnlySource]

def CapitalCase.charterUseAt (c : CapitalCase) (time : Tick) : Guard :=
  c.charterPermission.guard "Wirksame Satzungsbestimmung zur Teilverwendung"
    [permittedConsumptionSource, restorationSource] fun entry => .all [
    entry.authorization.observed time "Satzungsregel im maßgeblichen Zeitpunkt wirksam" [permittedConsumptionSource],
    .fact "Satzung lässt nur einen Teil des Grundstockvermögens zum Verbrauch zu"
      entry.confinedToPart [permittedConsumptionSource],
    .fact "Satzungsbestimmung erfasst gerade diesen Teil" entry.coversThisPart [permittedConsumptionSource],
    .fact "Satzung verpflichtet zur Aufstockung um den verbrauchten Teil"
      entry.requiresRestorationOfConsumedPart [restorationSource],
    .fact "Die Aufstockung soll in absehbarer Zeit erfolgen" entry.restorationForeseeable [restorationSource]]

def CapitalCase.statutoryAuthorizationAt (c : CapitalCase) (time : Tick) : Guard := .all [
  .fact "Landesrecht eröffnet die befristete Ausnahme für diese Stiftung" c.stateLawAllowsAuthorization
    [landExceptionSource],
  .fact "Nach Landesrecht zuständige Behörde für diesen Gegenstand festgestellt" c.stateAuthorityCompetent
    [landExceptionSource],
  c.foundationApplication.guard "Antrag dieser Stiftung" [landExceptionSource]
    (·.observed time "Konkreter Ausnahmeantrag" [landExceptionSource]),
  .fact "Antrag umfasst den bezeichneten Teil" c.appliesToThisPart [landExceptionSource],
  .fact "Dauernde und nachhaltige Zweckerfüllung bleibt unbeeinträchtigt" c.leavesLongTermPurposeIntact
    [landExceptionSource]]

def CapitalCase.stateExceptionAt (c : CapitalCase) (time : Tick) : Guard :=
  c.receivedStateOrder.guard "Tatsächlich wirksame landesrechtliche Ausnahme" [landExceptionSource] fun entry => .all [
    entry.order.observed time "Ausnahme tatsächlich erteilt und wirksam" [landExceptionSource],
    c.statutoryAuthorizationAt entry.order.atTime,
    .fact "Der Bescheid legt gerade diesen Teil des Grundstockvermögens fest" entry.coversThisPart [landExceptionSource],
    .check s!"Zeitpunkt t={time} liegt im Ausnahmezeitraum [{entry.starts}, {entry.firstExcluded})"
      (entry.starts ≤ time && time < entry.firstExcluded)]

def capitalRules (c : CapitalCase) : List (Branch String) :=
  let subject := s!"{c.situation.foundation} · {c.part}"
  let scope := c.scope
  let whole := Guard.all [c.situation.active [preserveCapitalSource], c.situation.permanent]
  let charterUse := c.charterUseAt c.situation.asOf
  let stateException := c.stateExceptionAt c.situation.asOf
  let reallocation := Guard.all [scope, c.useMatches .reallocationGain reallocationGainSource, c.purpose,
    .fact "Bezeichneter Zuwachs stammt aus der Umschichtung des Grundstockvermögens"
      c.gainFromReallocationEstablished [reallocationGainSource],
    .deny (.fact "Stiftungssatzung schließt die Verwendung dieser Zuwächse aus"
      c.charterForbidsReallocationGains [reallocationGainSource]),
    .fact "Die Erhaltung des Grundstockvermögens ist gewährleistet" c.preservationGuaranteed [reallocationGainSource]]
  [⟨"foundation-must-preserve-total-capital", [preserveCapitalSource], c.situation.foundation,
    "Im Grundsatz ist das Grundstockvermögen insgesamt ungeschmälert zu erhalten.", whole, none⟩,
   ⟨"preservation-duty-governs-part-at-assessment-time",
    [preserveCapitalSource, permittedConsumptionSource, landExceptionSource], subject,
    "Dieser Teil fällt im Bewertungszeitpunkt in den Umfang der Erhaltungspflicht für den gesamten Grundstock.",
    .all [scope, .deny (.any [charterUse, stateException])], none⟩,
   ⟨"foundation-must-dedicate-capital-benefits-to-purpose", [useBenefitsSource], c.situation.foundation,
    "Für die Erfüllung des Stiftungszwecks sind die Nutzungen des Grundstockvermögens einzusetzen.", whole, none⟩,
   ⟨"capital-benefits-used-for-foundation-purpose", [useBenefitsSource], subject,
    "Nutzungen des Grundstockvermögens dienen der Erfüllung des Stiftungszwecks.",
    .all [scope, c.useMatches .benefit useBenefitsSource, c.purpose], none⟩,
   ⟨"reallocation-gain-may-be-used-for-purpose", [reallocationGainSource], subject,
    "Der belegte Umschichtungszuwachs darf für den Stiftungszweck verwendet werden.", reallocation, none⟩,
   ⟨"charter-permits-consuming-this-capital-part", [permittedConsumptionSource, restorationSource], subject,
    "Die wirksame Satzung erlaubt die zweckentsprechende Teilverwendung mit Wiederaufstockungspflicht.",
    .all [scope, c.useMatches .capitalPart permittedConsumptionSource, c.purpose, charterUse], none⟩,
   ⟨"charter-consumption-clause-must-require-restoration", [restorationSource], subject,
    "Eine Satzungsklausel zum Teilverbrauch muss die Wiederaufstockung gerade des verbrauchten Teils in absehbarer Zeit vorsehen.",
    .all [scope, c.charterPermission.guard "Satzung enthält eine Klausel zum Verbrauch dieses Teils"
      [permittedConsumptionSource, restorationSource] fun entry => .all [
        entry.authorization.observed c.situation.asOf "Vorliegende Satzungsklausel" [restorationSource],
        .fact "Satzungsklausel erfasst gerade diesen Teil" entry.coversThisPart [restorationSource]]],
    c.charterPermission.selected.map (·.authorization.atTime)⟩,
   ⟨"consumed-part-must-be-restored", [restorationSource], subject,
    "Der aufgrund der Satzung verbrauchte Teil ist in absehbarer Zeit wieder aufzustocken.",
    .all [scope, c.actuallyConsumed.guard "Verbrauch dieses Teils" [restorationSource] fun event => .all [
      event.observed c.situation.asOf "Bezeichneter Verbrauch im konkreten Zeitpunkt" [restorationSource],
      c.charterUseAt event.atTime]], c.actuallyConsumed.selected.map (·.atTime)⟩,
   ⟨"state-law-may-provide-temporary-exemption", [landExceptionSource], subject,
    "Landesrecht kann eine befristete behördliche Ausnahme von der ungeschmälerten Kapitalerhaltung vorsehen.", scope, none⟩,
   ⟨"state-authority-may-grant-temporary-exemption", [landExceptionSource], subject,
    "Die zuständige Behörde kann für den beantragten Teil eine zeitlich begrenzte Ausnahme zulassen.",
    .all [scope, c.statutoryAuthorizationAt c.situation.asOf], none⟩,
   ⟨"temporary-exemption-effective-for-specific-part", [landExceptionSource], subject,
    "Die wirksame befristete Ausnahme suspendiert für diesen Teil die Kapitalerhaltung aus § 83c Abs. 1 Satz 1.",
    .all [scope, stateException], c.receivedStateOrder.selected.map (·.starts)⟩,
   ⟨"purpose-restriction-remains-for-capital-part", [purposeOnlySource, landExceptionSource], subject,
    "Die Zweckbindung gilt auch während einer Ausnahme von der Kapitalerhaltung.", scope, none⟩]

private def occurred (name : String) (atTime : Tick) : Occurrence := ⟨name, atTime, .yes⟩

private def one (entry : α) : Record α := ⟨some entry, .yes⟩

private def closed : Record α := ⟨none, .yes⟩

def existing : Situation := ⟨"Stiftung Lesesaal", 20, .yes, .permanent⟩

def constitution : ConstitutionCase := {
  situation := existing, issue := "Regel über die Beschlussvorbereitung",
  federalLawGoverns := .no, stateLawGoverns := .no, transactionContainsTerm := .yes,
  charterContainsTerm := .yes, actor := .organ, isActivityForThisFoundation := .yes,
  originalWillAscertainable := .yes, presumptionAscertainable := .yes,
  actualActionFollowsWill := .yes, domesticAdministration := .yes }

def endowed : AssetCase := {
  situation := existing, asset := "Anlage A", belongsToFoundation := .yes, origin := .endowment,
  founderReservation := closed, foundationAllocation := closed,
  separatedFromForeignAssets := .yes, usedForStatutoryPurpose := .yes }

def reserve : AssetCase := {
  endowed with
  founderReservation := one (occurred "Reservierung eines gewidmeten Teils im Stiftungsgeschäft" 1),
  reservationInCreationTransaction := .yes, reservationSelectsOnlyPartOfEndowment := .yes,
  reservationIncludesThisAsset := .yes }

def holding : CapitalCase := {
  situation := existing, part := "Teil A des Grundstockvermögens",
  withinCapital := .yes, requestedUse := .capitalPart, servesFoundationPurpose := .yes,
  charterPermission := closed, actuallyConsumed := closed,
  foundationApplication := closed, receivedStateOrder := closed }

def growth : CapitalCase := {
  holding with
  requestedUse := .reallocationGain, gainFromReallocationEstablished := .yes,
  charterForbidsReallocationGains := .no, preservationGuaranteed := .yes }

def charterRule : CharterPermission := {
  authorization := occurred "Klausel über die zweckgebundene Teilverwendung" 10,
  coversThisPart := .yes, confinedToPart := .yes, requiresRestorationOfConsumedPart := .yes,
  restorationForeseeable := .yes }

def charterConsumption : CapitalCase := { holding with charterPermission := one charterRule }

def application : CapitalCase := {
  holding with
  foundationApplication := one (occurred "Ausnahmeantrag der Stiftung" 9),
  appliesToThisPart := .yes, stateLawAllowsAuthorization := .yes, stateAuthorityCompetent := .yes,
  leavesLongTermPurposeIntact := .yes }

def approval : RegulatoryOrder :=
  ⟨occurred "Wirksame Ausnahme für Teil A" 14, 16, 23, .yes⟩

def administrativeException : CapitalCase := { application with receivedStateOrder := one approval }

private def status (branches : List (Branch String)) (key : String) : Option Evidence :=
  (branches.find? fun branch => branch.id == key).map fun branch =>
    if branch.supported then .yes else if branch.guard.established false then .no else .unknown

private def supportedTime (branches : List (Branch String)) (key : String) : Option Tick :=
  (branches.find? fun branch => branch.id == key && branch.supported).bind (·.eventAt)

theorem constitutionUsesPrivateSourcesWithinStatutoryGap :
    status (constitutionRules constitution) "deed-governs-remaining-constitutional-issue" = some .yes ∧
    status (constitutionRules constitution) "charter-governs-remaining-constitutional-issue" = some .yes ∧
    status (constitutionRules { constitution with federalLawGoverns := .yes })
      "federal-law-is-constitutional-basis" = some .yes ∧
    status (constitutionRules { constitution with stateLawGoverns := .yes })
      "state-law-is-constitutional-basis" = some .yes ∧
    status (constitutionRules { constitution with stateLawGoverns := .yes })
      "charter-governs-remaining-constitutional-issue" = some .no ∧
    status (constitutionRules { constitution with federalLawGoverns := .unknown })
      "charter-governs-remaining-constitutional-issue" = some .unknown := by decide

theorem expressedWillPrecedesPresumptionWithinActorScope :
    status (constitutionRules constitution) "actor-must-follow-original-expressed-will" = some .yes ∧
    status (constitutionRules constitution) "actor-must-follow-presumed-will-in-default" = some .no ∧
    status (constitutionRules { constitution with originalWillAscertainable := .no })
      "actor-must-follow-presumed-will-in-default" = some .yes ∧
    status (constitutionRules { constitution with originalWillAscertainable := .unknown })
      "actor-must-follow-presumed-will-in-default" = some .unknown ∧
    status (constitutionRules { constitution with actor := .supervisoryAuthority .yes })
      "actor-must-follow-original-expressed-will" = some .yes ∧
    status (constitutionRules { constitution with actor := .supervisoryAuthority .no })
      "actor-must-follow-original-expressed-will" = some .no := by decide

theorem administrationDutyAndActualLocalityAreSeparate :
    status (constitutionRules constitution) "foundation-administers-in-germany" = some .yes ∧
    status (constitutionRules { constitution with domesticAdministration := .no })
      "foundation-administers-in-germany" = some .no ∧
    status (constitutionRules { constitution with domesticAdministration := .no })
      "foundation-must-administer-in-germany" = some .yes ∧
    status (constitutionRules { constitution with domesticAdministration := .unknown })
      "foundation-administers-in-germany" = some .unknown := by decide

theorem endowedAssetClassificationDependsOnScopeOfReservation :
    status (assetRules endowed) "asset-is-initial-foundation-capital" = some .yes ∧
    status (assetRules reserve) "asset-is-initial-foundation-capital" = some .no ∧
    status (assetRules reserve) "asset-classified-as-other-foundation-assets" = some .yes ∧
    status (assetRules { reserve with reservationSelectsOnlyPartOfEndowment := .no })
      "asset-is-initial-foundation-capital" = some .yes ∧
    status (assetRules { reserve with reservationIncludesThisAsset := .unknown })
      "asset-classified-as-foundation-capital" = some .unknown ∧
    status (assetRules { reserve with reservationInCreationTransaction := .no })
      "founder-reserves-endowed-part-as-other-assets" = some .no := by decide

theorem donorAndFoundationAllocationCanOnlyCreatePermanentCapital :
    status (assetRules { endowed with origin := .gift .yes })
      "asset-belongs-to-capital-by-donor-allocation" = some .yes ∧
    status (assetRules { endowed with origin := .gift .no })
      "asset-classified-as-other-foundation-assets" = some .yes ∧
    status (assetRules { endowed with
      situation := { existing with duration := .consumption }, origin := .gift .yes })
      "consumption-foundation-has-only-other-assets" = some .yes ∧
    status (assetRules { endowed with
      situation := { existing with duration := .consumption }, origin := .gift .yes })
      "asset-classified-as-foundation-capital" = some .no ∧
    status (assetRules { reserve with
      foundationAllocation := one (occurred "Wirksame Zuweisung zum Grundstock" 18),
      allocationIncludesThisAsset := .yes }) "asset-classified-as-foundation-capital" = some .yes ∧
    status (assetRules { reserve with
      foundationAllocation := one (occurred "Erst spätere Zuweisung zum Grundstock" 25),
      allocationIncludesThisAsset := .yes }) "asset-classified-as-other-foundation-assets" = some .yes := by decide

theorem controlOfSeparationAndPurposeDoesNotFollowFromAssetClass :
    status (assetRules endowed) "handling-keeps-foundation-assets-separate" = some .yes ∧
    status (assetRules reserve) "use-of-foundation-assets-serves-purpose" = some .yes ∧
    status (assetRules { reserve with separatedFromForeignAssets := .no })
      "foundation-assets-must-be-administered-separately" = some .yes ∧
    status (assetRules { reserve with separatedFromForeignAssets := .no })
      "handling-keeps-foundation-assets-separate" = some .no ∧
    status (assetRules { endowed with usedForStatutoryPurpose := .unknown })
      "use-of-foundation-assets-serves-purpose" = some .unknown := by decide

theorem growthUseRequiresSeparateCharterAndPreservationProof :
    status (capitalRules growth) "reallocation-gain-may-be-used-for-purpose" = some .yes ∧
    status (capitalRules growth) "capital-benefits-used-for-foundation-purpose" = some .no ∧
    status (capitalRules { holding with requestedUse := .benefit })
      "capital-benefits-used-for-foundation-purpose" = some .yes ∧
    status (capitalRules { growth with gainFromReallocationEstablished := .no })
      "reallocation-gain-may-be-used-for-purpose" = some .no ∧
    status (capitalRules { growth with charterForbidsReallocationGains := .yes })
      "reallocation-gain-may-be-used-for-purpose" = some .no ∧
    status (capitalRules { growth with preservationGuaranteed := .unknown })
      "reallocation-gain-may-be-used-for-purpose" = some .unknown ∧
    status (capitalRules { growth with servesFoundationPurpose := .no })
      "reallocation-gain-may-be-used-for-purpose" = some .no := by decide

theorem charterConsumptionCreatesScopedExemptionAndRestorationOnlyAfterUse :
    status (capitalRules holding) "preservation-duty-governs-part-at-assessment-time" = some .yes ∧
    status (capitalRules charterConsumption) "charter-permits-consuming-this-capital-part" = some .yes ∧
    status (capitalRules charterConsumption) "preservation-duty-governs-part-at-assessment-time" = some .no ∧
    status (capitalRules charterConsumption) "consumed-part-must-be-restored" = some .no ∧
    supportedTime (capitalRules { charterConsumption with
      actuallyConsumed := one (occurred "Verbrauch dieses Teils" 15) })
      "consumed-part-must-be-restored" = some 15 ∧
    status (capitalRules { charterConsumption with
      actuallyConsumed := one (occurred "Verbrauch vor Wirksamwerden der Klausel" 8) })
      "consumed-part-must-be-restored" = some .no ∧
    status (capitalRules { charterConsumption with
      charterPermission := one { charterRule with requiresRestorationOfConsumedPart := .no } })
      "charter-permits-consuming-this-capital-part" = some .no ∧
    status (capitalRules { charterConsumption with
      charterPermission := one { charterRule with requiresRestorationOfConsumedPart := .no } })
      "charter-consumption-clause-must-require-restoration" = some .yes := by decide

theorem landExceptionDistinguishesAuthorizationPendingRequestAndActualOrder :
    status (capitalRules application) "state-authority-may-grant-temporary-exemption" = some .yes ∧
    status (capitalRules application) "temporary-exemption-effective-for-specific-part" = some .no ∧
    supportedTime (capitalRules administrativeException) "temporary-exemption-effective-for-specific-part" = some 16 ∧
    status (capitalRules administrativeException) "preservation-duty-governs-part-at-assessment-time" = some .no ∧
    status (capitalRules administrativeException) "purpose-restriction-remains-for-capital-part" = some .yes ∧
    status (capitalRules { administrativeException with situation := { existing with asOf := 15 } })
      "temporary-exemption-effective-for-specific-part" = some .no ∧
    status (capitalRules { administrativeException with situation := { existing with asOf := 23 } })
      "preservation-duty-governs-part-at-assessment-time" = some .yes ∧
    status (capitalRules { administrativeException with receivedStateOrder := one { approval with coversThisPart := .no } })
      "temporary-exemption-effective-for-specific-part" = some .no ∧
    status (capitalRules { administrativeException with leavesLongTermPurposeIntact := .unknown })
      "temporary-exemption-effective-for-specific-part" = some .unknown := by decide

private def sample (id description : String) (time : Tick) (findings : List (Branch String)) : PackageCase :=
  ⟨id, description, findings, some time, [], []⟩

def constitutionCases : List PackageCase := [
  sample "fv-gap" "Die Satzung regelt eine konkrete Frage im belegten gesetzlichen Freiraum." 20 (constitutionRules constitution),
  sample "fv-federal" "Der Inhalt des konkreten Verfassungspunkts ist bundesgesetzlich geregelt." 20
    (constitutionRules { constitution with federalLawGoverns := .yes }),
  sample "fv-state" "Ein Landesgesetz bestimmt den konkreten Inhalt des Verfassungspunkts." 20
    (constitutionRules { constitution with stateLawGoverns := .yes }),
  sample "fv-no-legislative-evidence" "Ob Bundesrecht gerade diesen Inhalt bestimmt, ist offen." 20
    (constitutionRules { constitution with federalLawGoverns := .unknown }),
  sample "fv-presumed-will" "Die zuständige Aufsichtsbehörde kann den ursprünglichen wirklichen Willen nachweislich nicht ermitteln." 20
    (constitutionRules { constitution with
      originalWillAscertainable := .no, actor := .supervisoryAuthority .yes }),
  sample "fv-will-open" "Die Feststellbarkeit des wirklichen Willens ist noch ungeklärt." 20
    (constitutionRules { constitution with originalWillAscertainable := .unknown }),
  sample "fv-administration-abroad" "Die Stiftung führt ihre Verwaltung tatsächlich im Ausland." 20
    (constitutionRules { constitution with domesticAdministration := .no }),
  sample "fv-administration-unknown" "Die Anschrift im Stiftungsgeschäft liegt in Deutschland, der tatsächliche Verwaltungsort ist unbekannt." 20
    (constitutionRules { constitution with domesticAdministration := .unknown })]

def assetCases : List PackageCase := [
  sample "fv-endowed" "Die Dauerstiftung erhält einen gewidmeten Vermögensgegenstand ohne abweichende Bestimmung." 20 (assetRules endowed),
  sample "fv-reserved" "Der Stifter hat im Stiftungsgeschäft diesen Teil des gewidmeten Vermögens wirksam anderweitig bestimmt." 20 (assetRules reserve),
  sample "fv-whole-claimed" "Eine Bestimmung erfasst das ganze gewidmete Vermögen." 20
    (assetRules { reserve with reservationSelectsOnlyPartOfEndowment := .no }),
  sample "fv-reservation-scope-open" "Ob gerade dieser Gegenstand von der wirksamen Teilbestimmung erfasst ist, bleibt offen." 20
    (assetRules { reserve with reservationIncludesThisAsset := .unknown }),
  sample "fv-donor-designated" "Ein bereits zugewendeter Gegenstand wurde zur Zustiftung bestimmt." 20
    (assetRules { endowed with origin := .gift .yes }),
  sample "fv-donor-simple-gift" "Der zugewendete Gegenstand wurde ausdrücklich nicht dem Grundstock zugewiesen." 20
    (assetRules { endowed with origin := .gift .no }),
  sample "fv-independent-allocation" "Die Stiftung widmet den ursprünglich ausgenommenen Gegenstand später zum Grundstockvermögen." 20
    (assetRules { reserve with
      foundationAllocation := one (occurred "Wirksame eigene Bestimmung" 18), allocationIncludesThisAsset := .yes }),
  sample "fv-later-allocation" "Die eigene Bestimmung der Stiftung wird erst nach dem Bewertungszeitpunkt wirksam." 20
    (assetRules { reserve with
      foundationAllocation := one (occurred "Wirksame eigene Bestimmung" 25), allocationIncludesThisAsset := .yes }),
  sample "fv-consumption-asset" "Bereits der Verbrauchsstiftung gehörender Gegenstand. Seine rechtswirksame Übertragung ist vorausgesetzt." 20
    (assetRules { endowed with situation := { existing with duration := .consumption } }),
  sample "fv-mixed-assets" "Die konkrete Buchführung vermischt Fremdvermögen mit dem fraglichen sonstigen Vermögen." 20
    (assetRules { reserve with separatedFromForeignAssets := .no }),
  sample "fv-purpose-open" "Die Zweckentsprechung der Verwendung ist ungeklärt." 20
    (assetRules { endowed with usedForStatutoryPurpose := .unknown })]

def capitalCases : List PackageCase := [
  sample "fv-preserve" "Für den bezeichneten Grundstockvermögensteil enthält die vollständige Fallakte keine Ausnahme." 20 (capitalRules holding),
  sample "fv-benefit" "Eine Nutzung des Grundstockvermögens dient dem Stiftungszweck." 20
    (capitalRules { holding with requestedUse := .benefit }),
  sample "fv-growth" "Belegter Umschichtungszuwachs ist satzungsmäßig verfügbar und lässt das Grundstockvermögen erhalten." 20 (capitalRules growth),
  sample "fv-gross-sales" "Der Erlös aus der Veräußerung belegt für sich keinen Umschichtungszuwachs." 20
    (capitalRules { growth with gainFromReallocationEstablished := .no }),
  sample "fv-growth-excluded" "Die Satzung schließt die Verwendung des Zuwachses aus." 20
    (capitalRules { growth with charterForbidsReallocationGains := .yes }),
  sample "fv-growth-risk-open" "Ob die Erhaltung des Grundstockvermögens gesichert ist, bleibt offen." 20
    (capitalRules { growth with preservationGuaranteed := .unknown }),
  sample "fv-charter-part" "Die Satzung erlaubt diesen Teilverbrauch und regelt die Wiederaufstockung." 20 (capitalRules charterConsumption),
  sample "fv-charter-restoration-missing" "Die Satzungsklausel lässt die Wiederaufstockung des verbrauchten Teils aus." 20
    (capitalRules { charterConsumption with
      charterPermission := one { charterRule with requiresRestorationOfConsumedPart := .no } }),
  sample "fv-restoration" "Tatsächlicher Verbrauch bei t=15 nach Wirksamwerden der einschlägigen Satzungsklausel bei t=10." 20
    (capitalRules { charterConsumption with actuallyConsumed := one (occurred "Bezeichneter Teil verbraucht" 15) }),
  sample "fv-state-application" "Antrag für den konkreten Teil und Öffnung nach Landesrecht sind belegt. Ein Bescheid fehlt ausdrücklich." 20
    (capitalRules application),
  sample "fv-state-no-opening" "Die angefragte Ausnahme hat keine landesrechtliche Grundlage." 20
    (capitalRules { application with stateLawAllowsAuthorization := .no }),
  sample "fv-state-bounded" "Der wirksame Bescheid beschränkt die Ausnahme für den bezeichneten Teil auf t=16 bis unmittelbar vor t=23." 20
    (capitalRules administrativeException),
  sample "fv-state-expired" "Der bei t=23 ausgeschlossene Bewertungszeitpunkt liegt nach der Zeit des Bescheids." 23
    (capitalRules { administrativeException with situation := { existing with asOf := 23 } }),
  sample "fv-state-wrong-part" "Der Bescheid betrifft einen anderen Teil des Grundstockvermögens." 20
    (capitalRules { administrativeException with receivedStateOrder := one { approval with coversThisPart := .no } }),
  sample "fv-state-prognosis-open" "Die Prognose der nachhaltigen und dauernden Zweckerfüllung ist noch offen." 20
    (capitalRules { administrativeException with leavesLongTermPurposeIntact := .unknown })]

def package : Package := ⟨"foundation-constitution-and-capital",
  "Stiftungsverfassung, Verwaltung und Grundstockvermögen (§§ 83–83c BGB)",
  constitutionCases ++ assetCases ++ capitalCases⟩

end GermanLegalLean.BGB.FoundationConstitutionAndCapital
