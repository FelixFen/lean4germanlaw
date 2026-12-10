import GermanLegalLean.Statutes.BGB.BearerDebtPerformance

namespace GermanLegalLean.BGB.PaperLegitimation

open BearerDebtInstruments BearerDebtPerformance
open SuretyAgreement (fact gap followedBy)
open PerformanceBreach (Occurrence)

def holdsOriginal (holder : Holding) (key : Key) (asOf : Tick) (source : String) : Guard :=
  if holder.key != key || holder.assessedAt != asOf || holder.holder.isEmpty then
    gap source "Tatsächliche Inhaberstellung für genau diese Urkunde im maßgeblichen Zeitpunkt"
  else fact source "Die bezeichnete Person hat die konkrete Urkunde inne" holder.possessesOriginal

/-- Each document type supplies the guard that establishes its own circulation. -/
structure PaymentFrame where
  key : Key
  subject : PromisedObject
  circulation : Occurrence
  binding : Guard

def PaymentFrame.paymentOccurred (frame : PaymentFrame) (payment : Redemption)
    (asOf : Tick) (source : String) : Guard :=
  if payment.key != frame.key || payment.payer != frame.key.issuer then
    gap source "Leistung des konkreten Schuldners auf das bezeichnete Versprechen"
  else .all [frame.binding,payment.performed.observed asOf "Tatsächlich bewirkte Leistung" [source],
    followedBy frame.circulation payment.performed payment.afterCirculationIfAtSameTime source,
    holdsOriginal payment.payee frame.key payment.performed.atTime source,
    .check "Die Leistung entspricht dem Gegenstand des Versprechens" (payment.subject == frame.subject),
    fact source "Die Leistung wurde gerade auf das geprüfte Versprechen bewirkt" payment.performedAsPaymentOfSamePromise,
    fact source "Weitere rechtliche Hindernisse wie eine Zahlungssperre sind für diese Leistung ausgeschlossen"
      payment.applicableOtherBarriersRuledOut,
    match payment.amount.value? with
    | some 0 => fact source "Positiver Leistungsvorgang und festgestellter Nullbetrag widersprechen sich"
        (if payment.performedAsPaymentOfSamePromise == .yes then .disputed else .no)
    | _ => .top]

def PaymentFrame.performedAmount (frame : PaymentFrame) (payment : Redemption) (asOf : Tick)
    (source : String) : Guard × Option Nat :=
  let qualified := Guard.all [frame.paymentOccurred payment asOf source,
    payment.amount.checked "Bezifferte tatsächlich bewirkte Leistung" [source]
      (fun amount => .check "Positiver Leistungsumfang ist festgestellt" (0 < amount)),
    payment.outstandingBeforeThisPayment.checked "Offener Betrag aus genau diesem Versprechen" [source]
      (fun amount => .check "Ein positiver Teil des Versprechens war noch offen" (0 < amount))]
  let amount := do
    let paid ← payment.amount.value?
    let outstanding ← payment.outstandingBeforeThisPayment.value?
    return min paid outstanding
  (qualified,if qualified.established then amount else none)

theorem PaymentFrame.amountWithinPaymentAndDebt (frame : PaymentFrame) (payment : Redemption) (asOf : Tick)
    (source : String) (paid outstanding discharged : Nat)
    (knownPayment : payment.amount.value? = some paid)
    (knownDebt : payment.outstandingBeforeThisPayment.value? = some outstanding)
    (establishedExtent : (frame.performedAmount payment asOf source).2 = some discharged) :
    discharged ≤ paid ∧ discharged ≤ outstanding := by
  simp only [performedAmount, knownPayment, knownDebt, Option.bind_some] at establishedExtent
  split at establishedExtent
  · obtain rfl := Option.some.inj establishedExtent
    exact ⟨Nat.min_le_left _ _, Nat.min_le_right _ _⟩
  · cases establishedExtent

def PaymentFrame.handover (frame : PaymentFrame) (returning : Redelivery) (asOf : Tick) (source : String) : Guard :=
  if returning.key != frame.key || returning.receiver != frame.key.issuer then
    gap source "Aushändigung der konkret gültigen Urkunde an ihren bezeichneten Schuldner"
  else .all [frame.binding,returning.act.observed asOf "Aushändigung oder tatsächliches Zug-um-Zug-Angebot" [source],
    followedBy frame.circulation returning.act returning.afterCirculationIfAtSameTime source,
    holdsOriginal returning.deliveredFrom frame.key returning.act.atTime source,
    fact source "Aushändigung oder Angebot betrifft die Einlösung genau dieser Urkunde" returning.legallyRelatesToRedemption,
    fact source "Die konkrete Urkunde wurde ausgehändigt oder ordnungsgemäß Zug um Zug angeboten"
      returning.actualHandoverOrProperConcurrentOffer]

end GermanLegalLean.BGB.PaperLegitimation

namespace GermanLegalLean.BGB.SmallBearerInstruments

open BearerDebtInstruments BearerDebtPerformance PaperLegitimation
open SuretyAgreement (fact gap followedBy)
open PerformanceBreach (Occurrence)
open Obligations (Datum)

abbrev claimSource := "bgb.807.1.analogous-bearer-entitlement-under-793-1-1"
abbrev dischargeSource := "bgb.807.1.analogous-discharge-by-performing-to-holder-under-793-1-2"
abbrev involuntarySource := "bgb.807.1.analogous-binding-on-involuntary-circulation-under-794-1"
abbrev laterChangeSource := "bgb.807.1.analogous-later-death-or-incapacity-under-794-2"
abbrev defenceSource := "bgb.807.1.analogous-limit-on-defences-under-796"
abbrev surrenderSource := "bgb.807.1.analogous-performance-only-against-handover-under-797-1"
abbrev ownershipSource := "bgb.807.1.analogous-transfer-of-document-ownership-under-797-2"

inductive ArtifactKind where
  | card | token | comparable (legalSimilarity : Evidence) | other | unknown | disputed
  deriving Repr

structure Artifact where
  key : Key
  kind : ArtifactKind
  prepared : Occurrence
  subject : PromisedObject
  dueAt : Datum Tick := .unknown
  actualArtifactIdentified : Evidence := .unknown
  creditorNotNamedInArtifact : Evidence := .unknown
  circumstancesConveyPromiseToBearer : Evidence := .unknown
  issuerActionsProperlyAttributedWhenPrepared : Evidence := .unknown
  normSetApplies : Evidence := .unknown
  deriving Repr

def Artifact.described (artifact : Artifact) (asOf : Tick) (source : String) : Guard := .all [
  .check "Urkunde, Schuldner und Versprechen sind bestimmt" (artifact.key.identified && artifact.subject.identified),
  artifact.prepared.observed asOf "Herstellung der bezeichneten Karte, Marke oder entsprechenden Urkunde" [source],
  match artifact.kind with
  | .card | .token => .top
  | .comparable similarity => fact source "Die festgestellte Urkunde ist einer Karte oder Marke rechtlich ähnlich" similarity
  | .other => .bottom
  | .unknown => gap source "Einordnung der genau bezeichneten Urkunde"
  | .disputed => fact source "Einordnung der Urkunde ist streitig" .disputed,
  fact source "Die tatsächlich bezeichnete Urkunde ist als Beleg geprüft" artifact.actualArtifactIdentified,
  fact source "In der konkreten Urkunde ist kein Gläubiger benannt" artifact.creditorNotNamedInArtifact,
  fact source "Die geprüfte Gesetzesfassung erfasst die konkrete Art des Inhaberpapiers" artifact.normSetApplies]

def Artifact.qualified (artifact : Artifact) (asOf : Tick) (source : String) : Guard := .all [
  artifact.described asOf source,
  fact source "Aus den konkret geprüften Ausgabeumständen ergibt sich ein Leistungsversprechen an den Inhaber"
    artifact.circumstancesConveyPromiseToBearer,
  fact source "Die maßgebliche Herstellung und das Versprechen sind dem Aussteller rechtlich zuzurechnen"
    artifact.issuerActionsProperlyAttributedWhenPrepared]

def Artifact.due (artifact : Artifact) (asOf : Tick) (source : String) : Guard :=
  artifact.dueAt.checked "Bestimmter Eintritt der Leistungszeit aus dem Inhaberversprechen" [source]
    (fun due => .check "Der konkrete Anspruch ist am Stichtag fällig" (due ≤ asOf))

def Artifact.involuntary (artifact : Artifact) (issued : Circulation) (asOf : Tick) : Guard :=
  if issued.key != artifact.key then gap involuntarySource "Unfreiwilliges Inverkehrgelangen genau der bezeichneten Urkunde"
  else match issued.route with
  | .withoutWill _ displacement applies before =>
    let sequence :=
      if displacement.name != issued.act.name then followedBy displacement issued.act before involuntarySource
      else if displacement.atTime != issued.act.atTime then
        fact involuntarySource "Dasselbe Umlaufereignis ist mit zwei verschiedenen Zeiten belegt" .disputed
      else fact involuntarySource "Der Verlust und das Inverkehrgelangen sind als derselbe Vorgang rechtlich belegt" before
    .all [artifact.qualified asOf involuntarySource,
      issued.act.observed asOf "Tatsächliches Inverkehrgelangen der ohne Willen ausgebrachten Urkunde" [involuntarySource],
      fact involuntarySource "Die konkrete Urkunde ist tatsächlich in den Verkehr gelangt" issued.actuallyPutIntoCirculation,
      displacement.observed asOf "Feststellung des Verlusts, Diebstahls oder sonstigen Abhandenkommens" [involuntarySource],
      .check "Die Herstellung derselben Urkunde liegt vor dem bestätigten Verlust" (artifact.prepared.atTime ≤ displacement.atTime),
      followedBy artifact.prepared issued.act issued.followsIssuanceIfAtSameTime involuntarySource,
      sequence,
      fact involuntarySource "Unfreiwillige Ausbringung ist exakt dieser Urkunde und diesem Aussteller zugeordnet" applies]
  | .withWill proof => fact involuntarySource "Für diesen Vorgang fehlt der Wille des Ausstellers" (absentEvidence proof)
  | .unknown => gap involuntarySource "Teilnahme des Ausstellers am Umlauf oder genau belegtes unfreiwilliges Ereignis"
  | .disputed => fact involuntarySource "Freiwillige und unfreiwillige Begebung sind für dieselbe Urkunde streitig" .disputed

def Artifact.bound (artifact : Artifact) (issued : Circulation) (asOf : Tick) (source : String) : Guard :=
  if issued.key != artifact.key then gap source "Ausgabe genau der bezeichneten Karte, Marke oder ähnlichen Urkunde"
  else match issued.route with
  | .withWill authorized => .all [artifact.qualified asOf source,
    issued.act.observed asOf "Tatsächliche Ausgabe der konkret bezeichneten Urkunde" [source],
    followedBy artifact.prepared issued.act issued.followsIssuanceIfAtSameTime source,
    fact source "Die konkrete Urkunde wurde mit Willen des Ausstellers tatsächlich ausgegeben" issued.actuallyPutIntoCirculation,
    fact source "Die Ausgabehandlung ist dem Aussteller rechtlich zuzurechnen" authorized]
  | _ => artifact.involuntary issued asOf

def Artifact.stillValidAfterChange (artifact : Artifact) (issued : Circulation) (change : IssuerEvent) (asOf : Tick) : Guard :=
  if change.key != artifact.key || change.issuer != artifact.key.issuer then
    gap laterChangeSource "Späterer persönlicher Umstand genau des Ausstellers der konkret bezeichneten Urkunde"
  else .all [artifact.bound issued asOf laterChangeSource,
    change.act.observed asOf "Späterer Tod oder spätere Geschäftsunfähigkeit des Ausstellers" [laterChangeSource],
    followedBy artifact.prepared change.act change.afterSignedIfAtSameTime laterChangeSource,
    followedBy change.act issued.act change.beforeCirculationIfAtSameTime laterChangeSource,
    fact laterChangeSource "Tod oder Eintritt der Geschäftsunfähigkeit des Ausstellers ist rechtlich nachgewiesen"
      change.deathOrLaterIncapacityIsLegallyProved]

def Artifact.holderMayClaim (artifact : Artifact) (issued : Circulation) (holder : Holding) (asOf : Tick) : Guard :=
  .all [artifact.bound issued asOf claimSource,artifact.due asOf claimSource,
    holdsOriginal holder artifact.key asOf claimSource,
    fact claimSource "Der Inhaber ist zur Verfügung über die bezeichnete Urkunde berechtigt" holder.authorizedToDispose]

def Artifact.paymentFrame (artifact : Artifact) (issued : Circulation) (asOf : Tick) (source : String) : PaymentFrame :=
  ⟨artifact.key,artifact.subject,issued.act,artifact.bound issued asOf source⟩

def Artifact.dischargeBasis (artifact : Artifact) (issued : Circulation) (paid : Redemption) (asOf : Tick) : Guard :=
  .all [(artifact.paymentFrame issued asOf dischargeSource).paymentOccurred paid asOf dischargeSource,
    paid.outstandingBeforeThisPayment.checked "Aus derselben Urkunde noch geschuldete Ausgangsleistung"
      [dischargeSource] (fun amount => .check "Vor der tatsächlichen Leistung war ein positiver Betrag offen" (0 < amount))]

def Artifact.discharge (artifact : Artifact) (issued : Circulation) (paid : Redemption) (asOf : Tick) :
    Guard × Option Nat :=
  (artifact.paymentFrame issued asOf dischargeSource).performedAmount paid asOf dischargeSource

def Artifact.defence (artifact : Artifact) (issued : Circulation) (defence : Objection) (holder : Holding) (asOf : Tick) : Guard :=
  let concrete := match defence with
    | .issueValidity creation operative =>
      if creation != artifact.prepared.name then gap defenceSource "Einwendung zur konkret behaupteten Herstellung der Urkunde"
      else fact defenceSource "Der Einwand betrifft die Gültigkeit der konkreten Ausstellung" operative
    | .instrumentTerms key operative =>
      if key != artifact.key then gap defenceSource "Einwendung aus dem Inhalt genau dieser Urkunde"
      else fact defenceSource "Der Einwand ergibt sich aus dem Inhalt der konkreten Urkunde" operative
    | .immediateAgainstHolder key issuer name relation operative =>
      if key != artifact.key || issuer != artifact.key.issuer || name != holder.holder || relation.isEmpty then
        gap defenceSource "Einwendung des Ausstellers unmittelbar gegenüber genau dem Inhaber"
      else fact defenceSource "Der Aussteller hat die konkrete Einwendung unmittelbar gegen den bezeichneten Inhaber" operative
    | .onlyAbsentVoluntaryRelease proved =>
      .all [fact defenceSource "Der Einwand stützt sich allein auf fehlenden Willen zum Inverkehrbringen" proved,
        if (artifact.bound issued asOf defenceSource).established then .bottom
        else gap defenceSource "Gültigkeit bei ungeklärtem wirklichen Umlauf benötigt einen eigenen rechtlichen Beleg"]
    | .outsideTheseBases classified =>
      fact defenceSource "Der Einwendungsgrund gehört nach rechtlicher Einordnung zu einer zulässigen Kategorie"
        (absentEvidence classified)
    | .unknown => gap defenceSource "Zulässige Art der geltend gemachten Einwendung"
    | .disputed => fact defenceSource "Die rechtliche Einordnung der Einwendung ist streitig" .disputed
  .all [artifact.described asOf defenceSource,holdsOriginal holder artifact.key asOf defenceSource,concrete]

def Artifact.againstSurrender (artifact : Artifact) (issued : Circulation) (handed : Redelivery) (asOf : Tick) : Guard :=
  .all [(artifact.paymentFrame issued asOf surrenderSource).handover handed asOf surrenderSource,
    artifact.due asOf surrenderSource,
    fact surrenderSource "Die Person war als Inhaber bei der Aushändigung oder dem Angebot verfügungsberechtigt"
      handed.deliveredFrom.authorizedToDispose,
    fact surrenderSource "Die Aushändigung oder das Zug-um-Zug-Angebot wirkt für die konkrete fällige Leistung fort"
      handed.remainsAssignedToThisDemandAtAssessment]

def Artifact.acquiresDocument (artifact : Artifact) (issued : Circulation) (handed : Redelivery) (asOf : Tick) : Guard :=
  .all [(artifact.paymentFrame issued asOf ownershipSource).handover handed asOf ownershipSource,
    .check "Der tatsächliche Aushändigungsvorgang ist erfasst" (handed.kind == .actual)]

end GermanLegalLean.BGB.SmallBearerInstruments
