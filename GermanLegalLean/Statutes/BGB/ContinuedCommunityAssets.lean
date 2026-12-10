import GermanLegalLean.Statutes.BGB.ContinuedCommunityRefusal

namespace GermanLegalLean.BGB.ContinuedCommunityAssets

open FamilySupport CommunityAssetHoldings ContinuedCommunityEntry ContinuedCommunityRefusal
open KinshipAndParentage (Event)

abbrev formerPoolSource := "bgb.1485.1.1.former-pool-continues-except-for-nonparticipating-descendant"
abbrev estateAcquiredSource := "bgb.1485.1.1.survivor-acquisitions-from-estate-enter-pool"
abbrev laterAcquiredSource := "bgb.1485.1.1.survivor-later-acquisitions-enter-pool"
abbrev descendantPrivateSource := "bgb.1485.2.1.common-descendants-own-assets-excluded"
abbrev analogousTitleSource := "bgb.1485.3.1.corresponding-communal-title-without-conveyance"
abbrev analogousRegistrySource := "bgb.1485.3.1.corresponding-cooperation-in-register-correction"
abbrev priorReservedSource := "bgb.1486.1.1.survivors-existing-reserved-property-remains-reserved"
abbrev laterReservedSource := "bgb.1486.1.1.survivor-acquires-reserved-property-under-1418-2-2-3"
abbrev priorSpecialSource := "bgb.1486.2.1.survivors-existing-special-property-remains-special"
abbrev laterSpecialSource := "bgb.1486.2.1.survivor-later-special-property"

structure ActiveContinuation where
  proceeding : RefusalReview
  challenge : ChallengeFile
  continuedPool : String
  continuedPoolStillExistsAtAssessment : Evidence := .unknown
  deriving Repr

def ActiveContinuation.review (r : ActiveContinuation) : ContinuationReview := r.proceeding.continuation

def ActiveContinuation.opened (r : ActiveContinuation) : Guard := .all [
  .check "Die konkret fortgesetzte Gütergemeinschaft ist eindeutig bezeichnet" !r.continuedPool.isEmpty,
  r.review.continued (r.proceeding.finalRefusal r.challenge)]

def ActiveContinuation.active (r : ActiveContinuation) (source : String) : Guard := .all [
  r.opened,
  fact source "Genau diese fortgesetzte Gütergemeinschaft besteht bei der konkreten Bewertung weiterhin"
    r.continuedPoolStillExistsAtAssessment]

def ActiveContinuation.participant (r : ActiveContinuation) (person : String) (source : String) : Guard :=
  if person == r.review.death.survivor then .top
  else match r.review.roster.record person with
  | some found => r.review.individual found (r.proceeding.finalRefusal r.challenge)
  | none => gap source "Die konkret bezeichnete Person und ihre Stellung in derselben fortgesetzten Gütergemeinschaft sind geprüft"

def ActiveContinuation.acquisition (r : ActiveContinuation) (atTime : Event) (afterEntryAtSameMark : Evidence)
    (strictlyAfter : Bool) (source : String) : Guard := .all [
  atTime.byCutoff source "Der konkrete rechtliche Erwerb ist bis zur Bewertung festgestellt" r.review.death.assessedAt,
  match r.review.death.died.time,atTime.time with
  | some entry,some acquired =>
    if strictlyAfter && acquired == entry then
      fact source "Der Rechtserwerb erfolgte innerhalb derselben Zeitmarke nach Eintritt der fortgesetzten Gütergemeinschaft"
        afterEntryAtSameMark
    else .check "Der Erwerb ist der Zeitmarke des Eintritts oder der folgenden Zeit im konkret einschlägigen Umfang zugeordnet"
      (entry ≤ acquired)
  | _,_ => gap source "Eintritt in die Fortsetzung und konkreter Rechtserwerb sind zeitlich zugeordnet"]

structure OutsiderAward where
  item : String
  deceasedEstate : String
  descendant : String
  devolved : Event
  legallyFallsToDescendantUnder1483 : Evidence := .unknown
  duringContinuingSuccession : Evidence := .unknown
  deriving Repr

inductive OutsiderAwardFile where
  | awarded (award : OutsiderAward)
  | none (allRelevantClaimsReviewed : Evidence)
  | unknown | disputed
  deriving Repr

inductive AssetOrigin where
  | formerPool (classification : Classification) (stillHeldAtDeath : Evidence) (outside : OutsiderAwardFile)
  | inheritedBySurvivor (estate : String) (acquired : Event) (legallyAcquiredFromEstate : Evidence)
  | laterForSurvivor (acquired : Event) (legallyAcquired : Evidence) (afterContinuationWithinSameTick : Evidence)
  | childOwnsAtEntry (ownedAtEntry : Evidence)
  | childAcquiresLater (acquired : Event) (legallyAcquired : Evidence) (afterContinuationWithinSameTick : Evidence)
  | unknown | disputed
  deriving Repr

inductive Reservation where
  | earlier (classification : Classification) (reservedStatusRetainedBySurvivor : Evidence)
  | testamentOrGift (reservation : TransferReservation) (identifiedTitle : String) (concernsExactlyThisAcquisition : Evidence)
  | successor (predecessor : ReservedSuccessor) (arisesInPreciselyThisContinuedPool : Evidence)
  | none (completeForThisItem : Evidence)
  | unknown | disputed
  deriving Repr

inductive SpecialTreatment where
  | earlier (classification : Classification) (specialStatusContinues : Evidence)
  | later (legallyTransferable : Evidence)
  | none (examined : Evidence)
  | unknown | disputed
  deriving Repr

structure AssetReview where
  context : ActiveContinuation
  item : String
  title : String
  person : String
  origin : AssetOrigin
  reservations : Reservation
  specialTreatment : SpecialTreatment
  stillHeldWithThisTitle : Evidence := .unknown
  sameContinuedPoolStillExistedAtAcquisition : Evidence := .unknown
  deriving Repr

def AssetReview.identified (r : AssetReview) : Guard := .check
  "Gegenstand, Titel und konkret zugeordnete Person sind bezeichnet"
    (!r.item.isEmpty && !r.title.isEmpty && !r.person.isEmpty)

def AssetReview.bound (r : AssetReview) (source : String) : Guard := .all [
  r.context.active source,r.identified,
  fact source "Der konkret bezeichnete Gegenstand ist zum Bewertungszeitpunkt mit dem zugeordneten Titel noch vorhanden"
    r.stillHeldWithThisTitle]

def AssetReview.beforeDeath (r : AssetReview) (historical : Classification) (source : String) : Guard :=
  let s := historical.community
  let d := r.context.review.death
  if historical.asset.id != r.item || s.marriage != d.former.marriage ||
      s.agreement.contract.id != d.former.agreement.contract.id || s.agreement.begins.time != d.former.agreement.begins.time then
    gap source "Die historische Einordnung gehört zum selben Gegenstand und genau seiner früheren Gütergemeinschaft"
  else match d.died.time with
    | some died =>
      if s.reviewedAt == died then
        fact source "Der frühere Vermögensbefund liegt innerhalb derselben Zeitmarke noch vor dem Todesfall"
          d.earlierCommunityRecordedBeforeDeathWithinSameTick
      else .check "Die frühere Einordnung stammt aus der Zeit vor diesem Todesfall" (s.reviewedAt < died)
    | none => gap source "Die historische Einordnung und Zeitpunkt des Todesfalls sind zugeordnet"

def AssetReview.awardedToOther (r : AssetReview) (file : OutsiderAwardFile) : Guard :=
  let d := r.context.review
  let source := formerPoolSource
  match file with
  | .awarded a =>
    if a.item != r.item || a.deceasedEstate != d.death.estateId then
      gap source "Die konkrete Zuteilung betrifft gerade diesen Gegenstand und diesen Nachlass"
    else .all [
      (match d.roster.record a.descendant with
      | some claimant => d.ordinaryOutside claimant (r.context.proceeding.finalRefusal r.context.challenge)
      | none => gap source "Die Stellung der bezeichneten anderen Person als nicht anteilsberechtigter Abkömmling ist geprüft"),
      r.context.acquisition a.devolved .unknown false source,
      fact source "Der Zufall beruht gerade auf der für diesen anderen Abkömmling festgestellten Regel nach § 1483 Absatz 2"
        a.legallyFallsToDescendantUnder1483,
      fact source "Der konkrete Zufall ist rechtlich dem bezeichneten Erbfall nach Zeit und Umfang zugeordnet"
        a.duringContinuingSuccession]
  | .none .yes => .bottom
  | .disputed | .none .disputed => fact source "Ein Zufall an einen nicht anteilsberechtigten Abkömmling ist streitig" .disputed
  | _ => gap source "Ob der konkrete Gegenstand nach § 1483 Absatz 2 einem anderen Abkömmling zufällt, ist geprüft"

def AssetOrigin.source : AssetOrigin → String
  | .formerPool .. => formerPoolSource
  | .inheritedBySurvivor .. => estateAcquiredSource
  | .laterForSurvivor .. => laterAcquiredSource
  | .childOwnsAtEntry .. | .childAcquiresLater .. => descendantPrivateSource
  | _ => formerPoolSource

def AssetReview.heldFormerly (r : AssetReview) : Guard :=
  match r.origin with
  | .formerPool f still awards =>
    .all [r.beforeDeath f formerPoolSource,f.currentCommunityAsset,
      fact formerPoolSource "Der konkret bezeichnete Gegenstand gehörte unmittelbar vor Eintritt zur ehelichen Gütergemeinschaft" still,
      .deny (r.awardedToOther awards)]
  | _ => .bottom

def AssetReview.survivorOrigin (r : AssetReview) : Guard :=
  let c := r.context
  let d := c.review.death
  match r.origin with
  | .inheritedBySurvivor estate received proven => .all [
    .check "Erwerber ist der überlebende Ehegatte und Erwerbsquelle der konkret bezeichnete Nachlass"
      (r.person == d.survivor && estate == d.estateId),
    c.acquisition received .unknown false estateAcquiredSource,
    fact estateAcquiredSource "Der überlebende Ehegatte hat genau diesen Titel aus dem bezeichneten Nachlass erworben" proven]
  | .laterForSurvivor received proven after =>
    .all [.check "Erwerber dieses späteren Rechts ist der überlebende Ehegatte" (r.person == d.survivor),
      c.acquisition received after true laterAcquiredSource,
      fact laterAcquiredSource "Der überlebende Ehegatte hat genau diesen Gegenstand nach Eintritt wirksam erworben" proven]
  | .disputed => fact laterAcquiredSource "Die Herkunft des konkret bezeichneten Gegenstands ist streitig" .disputed
  | .unknown => gap laterAcquiredSource "Der konkret zu prüfende Erwerb des überlebenden Ehegatten ist mit Grund und Zeit bestimmt"
  | _ => .bottom

def AssetReview.childPrivate (r : AssetReview) : Guard :=
  let c := r.context
  let source := descendantPrivateSource
  .all [r.bound source,
    (match c.review.roster.record r.person with
    | some child => .all [child.identified c.review.death,
       fact source "Die bezeichnete Person ist rechtlich von dem verstorbenen Ehegatten abgestammt" child.legallyDescendsFromDeceased,
       fact source "Die bezeichnete Person ist rechtlich von dem überlebenden Ehegatten abgestammt" child.legallyDescendsFromSurvivor]
    | none => gap source "Die konkrete Person ist als gemeinschaftlicher Abkömmling in der zugeordneten Akte bestimmt"),
    match r.origin with
    | .childOwnsAtEntry verified =>
      fact source "Der konkret bezeichnete Gegenstand gehörte dem gemeinsamen Abkömmling bei Eintritt der Fortsetzung" verified
    | .childAcquiresLater acquired verified after => .all [
      c.acquisition acquired after true source,
      fact source "Der konkrete spätere Erwerb ist rechtlich diesem gemeinsamen Abkömmling zugeordnet" verified]
    | .unknown => gap source "Eigenes Vermögen oder späterer eigener Erwerb des gemeinsamen Abkömmlings ist geprüft"
    | .disputed => fact source "Der Erwerb des konkret bezeichneten gemeinsamen Abkömmlings ist streitig" .disputed
    | _ => .bottom]

def AssetReview.acquisitionMoment (r : AssetReview) : Option Tick :=
  match r.origin with
  | .inheritedBySurvivor _ acquired _ | .laterForSurvivor acquired _ _ => acquired.time
  | _ => none

def Reservation.source : Reservation → String
  | .earlier .. => priorReservedSource
  | _ => laterReservedSource

def AssetReview.reservedTitle (r : AssetReview) : Guard :=
  let source := r.reservations.source
  let c := r.context
  let d := c.review.death
  .all [r.identified,.check "Eigenes Vorbehaltsgut des konkret überlebenden Ehegatten" (r.person == d.survivor),
    match r.reservations with
    | .earlier earlier continued =>
      .all [r.beforeDeath earlier source,earlier.reserved,
        .check "Früherer Inhaber dieser eigenen Vorbehaltsposition ist der überlebende Ehegatte" (earlier.asset.spouse == r.person),
        fact source "Das eigenständige Vorbehaltsgut gehört dem Überlebenden seit dem früheren Güterstand weiter in dieser Zuordnung" continued]
    | .testamentOrGift transfer identifiedTitle exactAcquisition =>
      if transfer.asset != r.item || transfer.acquiredBy != r.person || transfer.acquisition.time != r.acquisitionMoment ||
          identifiedTitle != r.title then
        gap source "Die konkret bezeichnete Vorbehaltsbestimmung gehört zu genau diesem Rechtstitel und Erwerb des Überlebenden"
      else .all [r.survivorOrigin,
        fact source "Das Testament oder die Vorbehaltsbestimmung gehört nachweislich zu diesem konkreten Rechtsgeschäft oder Erbfall"
          exactAcquisition,
        (match r.origin with
        | .inheritedBySurvivor .. =>
          if transfer.transferor == d.whoDied then .top
          else gap source "Die für den Erwerb aus diesem Nachlass maßgebliche Verfügung stammt vom konkret verstorbenen Ehegatten"
        | _ => .top),
        .check "Der konkrete Zuwendende ist bezeichnet und eine andere Person" (!transfer.transferor.isEmpty && transfer.transferor != r.person),
        match transfer.basis with
        | .testamentary testament asReserved =>
          .all [.check "Die einschlägige letztwillige Verfügung ist bezeichnet" !testament.isEmpty,
            fact source "Erwerb von Todes wegen und wirksame letztwillige Vorbehaltsbestimmung gehören zusammen" asReserved]
        | .gift fromThird directed => .all [
            fact source "Konkrete Zuwendung eines Dritten ist unentgeltlich" fromThird,
            fact source "Der Dritte bestimmte beim konkret bezeichneten Erwerb die Eigenschaft als Vorbehaltsgut" directed]]
    | .successor saved inThis =>
      let previous := saved.predecessor
      if saved.acquired != r.item || previous.spouse != r.person || previous.marriage != d.former.marriage ||
          (previous.communityContract != c.continuedPool && previous.communityContract != d.former.agreement.contract.id) ||
          previous.original.isEmpty || previous.original == r.item then
        gap source "Ausgangsposition und Folgeerwerb sind demselben Ehegatten und konkret fortgesetzten oder früheren Vermögen zugeordnet"
      else .all [r.survivorOrigin,
        (if previous.communityContract == c.continuedPool then c.acquisition saved.cause .unknown false source
         else .all [saved.cause.byCutoff source "Die Ursache entstand noch im zugeordneten früheren Güterstand" d.assessedAt,
          match d.former.agreement.begins.time,saved.cause.time,d.died.time with
          | some entered,some cause,some died =>
            .check "Beim früheren Ursachenvorgang bestand die bezeichnete eheliche Gütergemeinschaft"
              (entered ≤ cause && cause < died)
          | _,_,_ => gap source "Beginn, Ursache und Ende der früheren Gütergemeinschaft sind eingeordnet"]),
        c.acquisition saved.received .unknown false source,
        (match saved.cause.time,saved.received.time,r.acquisitionMoment with
        | some cause,some received,some acquired =>
          .check "Die Vorbehaltsqualität bestand bei der Ursache und der geprüfte Folgeerwerb entstand ihr nachfolgend"
            (previous.atRelevantTime == cause && cause ≤ received && received == acquired)
        | _,_,_ => gap source "Die Vorbehaltseigenschaft ist zur Ursache und zu diesem Folgeerwerb eingeordnet"),
        fact source "Die rechtliche Zuordnung des Vorgängers bestand noch im auslösenden Zeitpunkt" previous.alreadyQualifiedAsThatSpousesReservedProperty,
        fact source "Der Vorgang betrifft genau das fortwirkende Vorbehaltsgut des Überlebenden aus der zugeordneten früheren oder fortgesetzten Gütergemeinschaft" inThis,
        fact source saved.basis.label saved.legallyLinkedToPredecessor]
    | .none .yes => .bottom
    | .disputed | .none .disputed => fact source "Vorbehaltseigenschaft des konkret bezeichneten Gegenstands ist streitig" .disputed
    | _ => gap source "Ob für diesen Gegenstand bisheriges oder nach § 1418 Absatz 2 Nummern 2 oder 3 erworbenes Vorbehaltsgut vorliegt, ist geprüft"]

def SpecialTreatment.source : SpecialTreatment → String
  | .earlier .. => priorSpecialSource
  | _ => laterSpecialSource

def AssetReview.specialTitle (r : AssetReview) : Guard :=
  let source := r.specialTreatment.source
  .all [r.identified,.check "Die behauptete Zuordnung ist eigenes Sondergut des überlebenden Ehegatten"
      (r.person == r.context.review.death.survivor),
    match r.specialTreatment with
    | .earlier f continuity =>
      .all [r.beforeDeath f source,f.special,f.asset.current f.community source,
        .check "Früherer Inhaber dieser eigenen Sonderposition ist der überlebende Ehegatte" (f.asset.spouse == r.person),
        fact source "Der konkrete Gegenstand ist beim Überlebenden in derselben Eigenschaft verblieben" continuity]
    | .later transferable =>
      .all [r.survivorOrigin,.deny (fact source "Der konkrete neuerworbene Vermögensgegenstand ist durch Rechtsgeschäft übertragbar" transferable)]
    | .none .yes => .bottom
    | .disputed | .none .disputed => fact source "Die Sondergutseigenschaft dieses Gegenstands ist streitig" .disputed
    | _ => gap source "Sondergutseigenschaft dieses konkret dem Überlebenden zugeordneten Gegenstands ist geprüft"]

def AssetReview.reserved (r : AssetReview) : Guard :=
  .all [r.bound r.reservations.source,r.reservedTitle]

def AssetReview.special (r : AssetReview) : Guard :=
  .all [r.bound r.specialTreatment.source,r.specialTitle]

def AssetReview.wasContinuingAtAcquisition (r : AssetReview) : Guard :=
  let c := r.context
  let source := analogousTitleSource
  if c.continuedPoolStillExistsAtAssessment == .yes then
    if r.sameContinuedPoolStillExistedAtAcquisition == .no ||
        r.sameContinuedPoolStillExistedAtAcquisition == .disputed then
      fact source "Aktueller Fortbestand und bestrittenes früheres Bestehen derselben Fortsetzung sind zeitlich nicht widerspruchsfrei zugeordnet"
        .disputed
    else .top
  else fact source "Die konkret fortgesetzte Masse bestand im früheren Erwerbszeitpunkt noch"
    r.sameContinuedPoolStillExistedAtAcquisition

def AssetReview.history (r : AssetReview) : Guard :=
  let c := r.context
  .all [c.opened,r.identified,
    match r.origin with
    | .inheritedBySurvivor _ acquired _ =>
      if acquired.time.isSome && acquired.time == c.review.death.died.time then .top
      else r.wasContinuingAtAcquisition
    | .laterForSurvivor .. => r.wasContinuingAtAcquisition
    | _ => .top]

def AssetReview.becameCommon (r : AssetReview) : Guard :=
  .all [r.history,.any [r.heldFormerly,r.survivorOrigin],.deny r.reservedTitle,.deny r.specialTitle]

def AssetReview.common (r : AssetReview) : Guard :=
  .all [r.bound r.origin.source,r.becameCommon]

def AssetReview.outsideAllocation (r : AssetReview) : Guard :=
  match r.origin with
  | .formerPool f still file =>
    .all [r.context.opened,r.identified,r.beforeDeath f formerPoolSource,f.currentCommunityAsset,
      fact formerPoolSource "Der Gegenstand gehörte im maßgeblichen Zeitpunkt zum früheren Gesamtgut" still,r.awardedToOther file]
  | _ => .bottom

def AssetReview.awardDate (r : AssetReview) : Option Tick :=
  match r.origin with
  | .formerPool _ _ (.awarded a) => a.devolved.time
  | _ => none

def AssetReview.rules (r : AssetReview) : List (Branch String) :=
  let c := r.context
  let subject := c.continuedPool ++ " / " ++ r.item
  let time := some c.review.death.assessedAt
  let becameCommon := r.acquisitionMoment.or c.review.death.died.time
  [emit "konkreter-gegenstand-gesamtgut-der-fortgesetzten-guetergemeinschaft" subject
    "Der konkret bezeichnete Gegenstand gehört im geprüften Umfang zum Gesamtgut der fortgesetzten Gütergemeinschaft."
    [r.origin.source] r.common time,
   emit "zugeordneter-gegenstand-faellt-dem-anderen-abkoemmling-zu" subject
    "Der andere Abkömmling erwirbt den konkreten Gegenstand entsprechend seiner nach § 1483 Absatz 2 bestimmten Stellung."
    [formerPoolSource] r.outsideAllocation r.awardDate,
   emit "eigenes-vermoegen-des-gemeinsam-abstammenden-kindes-vom-gesamtgut-ausgeschlossen" subject
    "Das bei Eintritt vorhandene oder später persönlich erworbene Vermögen dieses gemeinsamen Abkömmlings gehört nicht zur fortgesetzten Masse."
    [descendantPrivateSource] r.childPrivate time,
   emit "gegenstand-ohne-zusaetzliche-rechtsgeschaeftliche-uebertragung-gemeinschaftlich" subject
    "Der konkret zum Gesamtgut gehörende Gegenstand wird entsprechend § 1416 Absatz 2 kraft Gesetzes gemeinschaftlich."
    [analogousTitleSource,commonTitleSource,noConveyanceSource] r.becameCommon becameCommon,
   emit "eigenes-vorbehaltsgut-des-ueberlebenden-ehegatten" subject
    "Diese Position gehört zum Vorbehaltsgut des überlebenden Ehegatten."
    [r.reservations.source] r.reserved time,
   emit "eigenes-sondergut-des-ueberlebenden-ehegatten" subject
    "Diese Position gehört zum Sondergut des überlebenden Ehegatten."
    [r.specialTreatment.source] r.special time]

structure ContinuedRegistryCorrection where
  mass : String
  object : String
  right : String
  requester : String
  respondent : String
  register : RegisterKind
  exactlyTheRightThatBecameCommon : Evidence := .unknown
  rolesFitCorrespondingRegistryDuty : Evidence := .unknown
  deriving Repr

def ContinuedRegistryCorrection.registerSource (r : ContinuedRegistryCorrection) : String :=
  match r.register with | .land .. => landSource | _ => vesselSource

def ContinuedRegistryCorrection.applies (r : ContinuedRegistryCorrection) (a : AssetReview) : Guard :=
  let c := a.context
  let source := r.registerSource
  .all [
    a.common,
    .check "Schutzobjekt, Begehren und Personen sind der konkreten fortgesetzten Gütergemeinschaft zugeordnet"
      (r.mass == c.continuedPool && r.object == a.item && !r.right.isEmpty && r.requester != r.respondent),
    c.participant r.requester source,c.participant r.respondent source,
    fact source "Das konkret zu berichtigende Recht ist genau das gemeinschaftlich gewordene Recht" r.exactlyTheRightThatBecameCommon,
    fact source "Die rechtliche Stellung der beiden konkret bezeichneten Beteiligten trägt die entsprechende Mitwirkungspflicht"
      r.rolesFitCorrespondingRegistryDuty,
    match r.register with
    | .land entered eligible =>
      .any [fact source "Das gemeinschaftlich gewordene Recht ist im Grundbuch eingetragen" entered,
        fact source "Das Recht kann im Grundbuch eingetragen werden" eligible]
    | .vessel entered => fact source "Das gemeinschaftlich gewordene Recht ist im Schiffsregister eingetragen" entered
    | .vesselUnderConstruction entered => fact source "Das Recht ist im Schiffsbauregister eingetragen" entered]

def ContinuedRegistryCorrection.rule (r : ContinuedRegistryCorrection) (a : AssetReview) : Branch String :=
  emit "mitwirkung-an-registerberichtigung-im-konkret-entsprechenden-fall"
    (r.mass ++ " / " ++ r.right ++ " / " ++ r.requester ++ " / " ++ r.respondent)
    "Der bezeichnete Beteiligte kann im konkret entsprechenden Fall Mitwirkung an der Berichtigung des einschlägigen Registers verlangen."
    [analogousRegistrySource,r.registerSource] (r.applies a) (some a.context.review.death.assessedAt)

end GermanLegalLean.BGB.ContinuedCommunityAssets
