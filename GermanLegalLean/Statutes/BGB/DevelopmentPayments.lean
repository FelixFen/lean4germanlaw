import GermanLegalLean.Statutes.BGB.DevelopmentPaymentSafeguards
import GermanLegalLean.Statutes.BGB.PerformanceBreach
import GermanLegalLean.Statutes.BGB.ConsumerProgressSecurity

namespace GermanLegalLean.BGB.DevelopmentPayments

open DevelopmentPaymentSafeguards (OrdinarySafeguards AlternateSafeguards paymentSource)
open WorkContracts (fact gap WorkRef)
open AvoidanceGrounds (Moment)
open PerformanceBreach (Occurrence)

inductive Stage where
  | groundworks | shell | roof | heating | plumbing | electrical | windows | interiorPlaster
  | screed | sanitaryTiles | occupiableAndHandover | facade | completed
  deriving DecidableEq, Repr

def Stage.restWeight : Stage → Nat
  | .groundworks => 0
  | .shell => 40
  | .roof => 8
  | .heating | .plumbing | .electrical | .screed | .facade => 3
  | .windows => 10
  | .interiorPlaster => 6
  | .sanitaryTiles => 4
  | .occupiableAndHandover => 12
  | .completed => 5

def Stage.label : Stage → String
  | .groundworks => "Beginn der Erdarbeiten"
  | .shell => "Rohbaufertigstellung einschließlich Zimmererarbeiten"
  | .roof => "Herstellung der Dachflächen und Dachrinnen"
  | .heating => "Rohinstallation der Heizung"
  | .plumbing => "Rohinstallation der Sanitäranlagen"
  | .electrical => "Rohinstallation der Elektroanlage"
  | .windows => "Einbau der Fenster einschließlich Verglasung"
  | .interiorPlaster => "Innenputz ohne Beiputzarbeiten"
  | .screed => "Herstellung des Estrichs"
  | .sanitaryTiles => "Fliesenarbeiten im Sanitärbereich"
  | .occupiableAndHandover => "Bezugsfertigkeit mit Zug-um-Zug-Besitzübergabe"
  | .facade => "Fassadenarbeiten"
  | .completed => "vollständige Fertigstellung"

structure Tranche where
  id : String
  components : List Stage
  agreedCents : Nat
  deriving Repr

structure RatePlan where
  contract : WorkRef
  contractCents : Nat
  totalSettled : Evidence := .unknown
  applicableStages : List Stage := []
  stageCoverageChecked : Evidence := .unknown
  agreedTranches : List Tranche := []
  wholePlanVerified : Evidence := .unknown
  deriving Repr

def firstShare : DevelopmentContracts.LandRight → Nat
  | .ownershipTransfer => 30
  | .buildingRightEstablishment | .buildingRightTransfer => 20

private def weight (stages : List Stage) : Nat := (stages.map Stage.restWeight).foldl (· + ·) 0

def RatePlan.fractionCents (p : RatePlan) (kind : DevelopmentContracts.LandRight) (stages : List Stage) : Nat × Nat :=
  let denominatorWeight := weight p.applicableStages
  let first := firstShare kind
  let ground := if stages.contains .groundworks then first * denominatorWeight else 0
  (p.contractCents * (ground + (100 - first) * weight stages),100 * denominatorWeight)

private def distinct [BEq α] (xs : List α) : Bool := xs.eraseDups.length == xs.length

def RatePlan.withinAmount (plan : RatePlan) (kind : DevelopmentContracts.LandRight) (r : Tranche) : Guard :=
  let (numerator,denominator) := plan.fractionCents kind r.components
  .check s!"Vereinbarte Rate {r.id} überschreitet ihren Anteil an der Vertragssumme nicht"
    (0 < denominator && 0 < r.agreedCents && r.agreedCents * denominator ≤ numerator)

def RatePlan.checked (p : RatePlan) (c : DevelopmentContracts.Case) : Guard :=
  let listedComponents := p.agreedTranches.flatMap (·.components)
  let trancheIds := p.agreedTranches.map (·.id)
  .all [
    .check "Ratenplan betrifft genau den bezeichneten Bauträgervertrag" (p.contract == c.review.ref),
    fact paymentSource "Zugrunde gelegte Vertragssumme ist für den Ratenplan belegt" p.totalSettled,
    fact paymentSource "Anfallende und entfallende Bauleistungen des Plans sind vollständig bestimmt" p.stageCoverageChecked,
    fact paymentSource "Sämtliche vereinbarten Abschläge dieses Ratenplans sind verzeichnet" p.wholePlanVerified,
    .check "Ratenplan enthält höchstens sieben unterscheidbare Abschläge" (p.agreedTranches.length ≤ 7 && distinct trancheIds),
    .check "Die anfallenden Leistungen sind einzeln erfasst und die Restvergütung hat einen eindeutigen Verteilungsschlüssel"
      (distinct p.applicableStages && 0 < weight p.applicableStages && 0 < p.contractCents),
    .check "Jeder bezeichnete Bauabschnitt wird höchstens einmal und nur bei anfallender Leistung als Abschlag zugeordnet"
      (distinct listedComponents && listedComponents.all (p.applicableStages.contains ·)),
    .all (p.agreedTranches.map (fun part =>
      .check "Jede Rate ist bezeichnet und setzt sich aus gesetzlich bestimmten Anteilen zusammen"
        (!part.id.isEmpty && !part.components.isEmpty))),
    match c.title with
    | .duty claim _ => .all (p.agreedTranches.map (p.withinAmount claim.right))
    | .noDutyAfterReview => .bottom
    | .unknown | .disputed => gap paymentSource "Eigentumsübertragung oder Erbbaurecht für die Berechnungsbasis"]

structure Demand where
  contract : WorkRef
  requestId : String
  installmentId : String
  requestedAt : Moment
  amountCents : Nat
  agreementForDemandLegallyEstablished : Evidence := .unknown
  pinnedOrdinancesApply : Evidence := .unknown
  deriving Repr

def Demand.matched (d : Demand) (c : DevelopmentContracts.Case) : Guard := .all [
  c.qualifies,
  .check "Forderung bezeichnet denselben Vertrag, einen bestimmten Abschlag und einen positiven Betrag"
    (d.contract == c.review.ref && !d.requestId.isEmpty && !d.installmentId.isEmpty && 0 < d.amountCents),
  c.review.onOrAfterConclusion (.occurred d.requestedAt) paymentSource,
  .check "Bewerteter Forderungszeitpunkt ist zum Stichtag bereits erreicht" (d.requestedAt.noLaterThan c.review.asOf),
  fact paymentSource "Die gespeicherten Fassungen der Abschlagszahlungsverordnung und MaBV sind zeitlich einschlägig"
    d.pinnedOrdinancesApply,
  fact paymentSource "Die Parteien haben genau diesen Abschlag rechtlich für die bezeichnete Forderung vereinbart"
    d.agreementForDemandLegallyEstablished]

inductive Milestone where
  | reached (record : Occurrence) (legallyThisStage : Evidence)
  | notReached | unknown | disputed
  deriving Repr

structure ProgressEntry where
  stage : Stage
  event : Milestone
  reachedBeforeDemandDespiteSameMark : Evidence := .unknown
  deriving Repr

structure ProgressFile where
  contract : WorkRef
  entries : List ProgressEntry
  possessionOfferedInExchange : Evidence := .unknown
  deriving Repr

def ProgressFile.confirmedStage (f : ProgressFile) (d : Demand) (stage : Stage) : Guard :=
  let entries := f.entries.filter (·.stage == stage)
  let standing := entries.filter fun entry => match entry.event with
    | .reached record _ => record.established != .no
    | _ => true
  match if standing.isEmpty then entries else standing with
  | [⟨_,.reached record relevance,sameMark⟩] =>
    let exact := fact paymentSource ("Nachgewiesener Baufortschritt betrifft " ++ stage.label) relevance
    let seen := match d.requestedAt.tick? with
      | some current => .all [
        record.observed current ("Baufortschritt bis zur Abschlagsforderung · " ++ stage.label) [paymentSource],
        if record.atTime == current then
          fact paymentSource "Bei gleicher Zeitmarke ging das Erreichen dieses Bauabschnitts der Forderung voraus" sameMark
        else .top]
      | none => gap paymentSource "Zeitpunkt der Abschlagsforderung ist bestimmt"
    let possession := if stage == .occupiableAndHandover then
        fact paymentSource "Bauträger bietet Besitzübergabe Zug um Zug gegen den Abschlag an" f.possessionOfferedInExchange
      else .top
    let conflict := f.entries.any fun entry => match entry.event with
      | .reached other _ => other.name == record.name && other.atTime != record.atTime &&
        (other.established == .yes || other.established == .disputed)
      | _ => false
    .all [exact,seen,possession,
      if record.name == d.requestId || conflict then
        fact paymentSource "Ein und dieselbe Ereigniskennung bezeichnet Forderung oder mehrere Zeitpunkte des Baufortschritts" .disputed
      else .check "Der Baufortschritt ist mit einem bezeichneten eigenen Vorgang belegt" !record.name.isEmpty]
  | [⟨_,.notReached,_⟩] => fact paymentSource ("Dieser Stand war bei der Abschlagsforderung erreicht · " ++ stage.label) .no
  | [⟨_,.disputed,_⟩] => fact paymentSource ("Erreichen des Baufortschritts ist streitig · " ++ stage.label) .disputed
  | [] | [⟨_,.unknown,_⟩] => gap paymentSource ("Erreichen des Baufortschritts ist geprüft · " ++ stage.label)
  | _ => fact paymentSource ("Derselbe Baufortschritt wird mehrfach verzeichnet · " ++ stage.label) .disputed

def ProgressFile.ready (f : ProgressFile) (d : Demand) (part : Tranche) : Guard := .all [
  .check "Baufortschrittsakte gehört zum bezeichneten Ratenplan und derselben Forderung" (f.contract == d.contract),
  .all (part.components.map (f.confirmedStage d))]

def ordinaryPayment (c : DevelopmentContracts.Case) (d : Demand) (p : RatePlan)
    (s : OrdinarySafeguards) (f : ProgressFile) : Guard := .all [
  d.matched c,p.checked c,s.ready c d.requestedAt,
  match p.agreedTranches.filter (·.id == d.installmentId) with
  | [part] => .all [
    .check "Angeforderter Betrag liegt innerhalb der bezeichneten vereinbarten Rate" (d.amountCents ≤ part.agreedCents),
    f.ready d part]
  | [] => fact paymentSource "Dieser Abschlag ist im geprüften Ratenplan tatsächlich vereinbart" .no
  | _ => fact paymentSource "Ratenplan enthält widersprüchliche Kennungen für den bezeichneten Abschlag" .disputed]

structure SecuredRate where
  contract : WorkRef
  installmentId : String
  agreedCents : Nat
  contractOtherwiseEffective : Evidence := .unknown
  deriving Repr

def alternativePayment (c : DevelopmentContracts.Case) (d : Demand) (rate : SecuredRate)
    (s : AlternateSafeguards) : Guard := .all [
  d.matched c,
  .check "Die konkret gesicherte Vereinbarung deckt genau diese Rate und ihren angeforderten Betrag"
    (rate.contract == c.review.ref && rate.installmentId == d.installmentId && d.amountCents ≤ rate.agreedCents),
  fact paymentSource "Der Bauträgervertrag ist im Übrigen wirksam und die Sicherheit ist dem Vertrag zugeordnet"
    rate.contractOtherwiseEffective,
  s.ready c d.requestedAt]

def consumerPerformanceSecurity (c : DevelopmentContracts.Case) : Guard := .all [
  c.qualifies,
  fact paymentSource "Auftraggeber ist Verbraucher für den beurteilten Bauträgervertrag"
    (match c.purchaserKind with
     | .naturalPerson consumer => consumer
     | .publicEntityOrPublicFund | .otherLegalPerson => .no
     | .unknown => .unknown
     | .disputed => .disputed)]

structure FirstSecurityCrossCheck where
  installmentId : String
  context : ConsumerProgressSecurity.ConstructionContext
  first : ConsumerProgressSecurity.FirstSecurity
  deriving Repr

def FirstSecurityCrossCheck.supportedForOrdinaryRate (f : FirstSecurityCrossCheck)
    (c : DevelopmentContracts.Case) (d : Demand) (p : RatePlan)
    (s : OrdinarySafeguards) (progress : ProgressFile) : Guard := .all [
  consumerPerformanceSecurity c,ordinaryPayment c d p s progress,
  .check "Beide Prüfungen betreffen denselben Bauvertrag, denselben Abschlag und dieselben Parteien"
    (f.context.contract.id == c.review.ref.id && f.context.contract.customer == c.review.ref.customer &&
      f.context.contract.business == c.review.ref.contractor && f.context.project.id == c.review.ref.work &&
      f.installmentId == d.installmentId && f.first.instalment.occasion.name != d.requestId),
  .check "Vertragsschluss und Stichtag sind in beiden Fallakten identisch"
    ((c.review.concluded.when?.bind Moment.tick?) == some f.context.contract.atTime &&
      c.review.asOf.tick? == some f.context.asOf),
  (match d.requestedAt.tick? with
   | some requested => .check "Die dem Abschlag zugeordnete Zahlung liegt bei oder nach der Forderung"
       (requested ≤ f.first.instalment.occasion.atTime)
   | none => gap paymentSource "Forderungs- und Zahlungszeitpunkt sind zusammengeführt"),
  f.first.instalment.cents.checked "Die erste Zahlung betrifft den verlangten Abschlagsbetrag in Cent" [paymentSource]
    fun paid => .check "Zahlung und zugeordneter Abschlag nennen denselben Betrag" (paid == d.amountCents),
  f.first.remuneration.cents.checked "Vereinbarte Gesamtvergütung für Abschlags- und Sicherheitsprüfung" [paymentSource]
    fun total => .check "Berechnungsgrundlage der Sicherheit ist dieselbe Vertragssumme wie im Ratenplan" (total == p.contractCents),
  if f.context.chapterApplies.established then f.first.owed f.context
  else gap paymentSource "Ausführbare § 650m-Sicherheitsprüfung für diesen von der AbschlagsV erfassten Bauträgervertrag"]

def FirstSecurityCrossCheck.numerator (f : FirstSecurityCrossCheck) (c : DevelopmentContracts.Case)
    (d : Demand) (p : RatePlan) (s : OrdinarySafeguards) (progress : ProgressFile) : Option Nat :=
  if (f.supportedForOrdinaryRate c d p s progress).established then f.first.numerator f.context else none

end GermanLegalLean.BGB.DevelopmentPayments
