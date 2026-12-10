import GermanLegalLean.Statutes.BGB.ContinuedCommunityDistribution

namespace GermanLegalLean.BGB.ContinuedCommunityCharges

open FamilySupport ContinuedCommunitySuccession ContinuedCommunitySettlement ContinuedCommunityDistribution
open KinshipAndParentage (Event)
open CommunityLiquidationBalances (DebtKey awaitedAmount)

abbrev chargesSource := "bgb.1499.1.exclusively-allocated-to-surviving-spouse-in-settlement"
abbrev entryDebtSource := "bgb.1499.1.1.survivors-debts-at-entry-under-former-pool-conditions"
abbrev laterDebtSource := "bgb.1499.1.2.later-debt-allocated-to-survivor-by-hypothetical-previous-regime"
abbrev excessEndowmentSource := "bgb.1499.1.3.excess-of-endowment-to-participating-descendant"
abbrev otherEndowmentSource := "bgb.1499.1.3.endowment-to-nonparticipating-descendant"

structure EntryDebtAssessment where
  key : DebtKey
  priorAgreement : String
  onEntry : Tick
  bindingDebtOfSurvivorImmediatelyOnEntry : Evidence := .unknown
  formerMatrimonialPoolLiableToCreditor : Evidence := .unknown
  formerSoleInternalBurdenOfSurvivor : Evidence := .unknown
  deriving Repr

structure LaterDebtAssessment where
  key : DebtKey
  arose : Event
  priorAgreement : String
  identityOfCounterfactualDebtor : String
  identifiesRelevantOriginalInternalRule : String
  aroseAfterEntryWithinSameTick : Evidence := .unknown
  legallyAssignedAsSoleBurdenInThisCounterfactual : Evidence := .unknown
  deriving Repr

inductive OriginsOfCharge where
  | entry (previous : EntryDebtAssessment)
  | afterEntry (later : LaterDebtAssessment)
  | unknown | disputed
  deriving Repr

structure SurvivorDebtCharge where
  distribution : Distribution
  debt : MassDebt
  origin : OriginsOfCharge
  deriving Repr

def SurvivorDebtCharge.entry (r : SurvivorDebtCharge) (e : EntryDebtAssessment) : Guard :=
  let c := r.distribution.phase.original.review.death
  if e.key != r.debt.key || e.priorAgreement != c.former.agreement.contract.id || c.died.time != some e.onEntry then
    gap entryDebtSource "Die frühere Haftungs- und Innenlastakte betrifft dieselbe Schuld, dieselbe Ehe und den Zeitpunkt des Eintritts"
  else .all [
    .check "Der bei Eintritt konkret haftende Schuldner ist der überlebende Ehegatte" (e.key.debtor == c.survivor),
    fact entryDebtSource "Die rechtlich zugeordnete Schuld oblag dem Überlebenden gerade beim Eintritt dieser Fortsetzung"
      e.bindingDebtOfSurvivorImmediatelyOnEntry,
    .any [
      .deny (fact entryDebtSource "Das frühere eheliche Gesamtgut haftete dem Gläubiger für diese konkrete Schuld"
        e.formerMatrimonialPoolLiableToCreditor),
      fact entryDebtSource "Die konkrete Verbindlichkeit fiel bei der Ehe im Innenverhältnis bereits allein dem Überlebenden zur Last"
        e.formerSoleInternalBurdenOfSurvivor]]

def SurvivorDebtCharge.later (r : SurvivorDebtCharge) (l : LaterDebtAssessment) : Guard :=
  let c := r.distribution.phase.original.review.death
  let source := laterDebtSource
  if l.key != r.debt.key || l.priorAgreement != c.former.agreement.contract.id || l.identityOfCounterfactualDebtor != c.survivor then
    gap source "Der im früheren Güterstand hypothetisch geprüfte Schuldner ist der Überlebende und die Akte betrifft genau diese Schuld"
  else .all [
    l.arose.byCutoff source "Der tatsächliche Entstehungszeitpunkt der zugeordneten Verbindlichkeit ist belegt" r.distribution.point.atTime,
    (match c.died.time,l.arose.time with
     | some entered,some arose =>
       if entered == arose then fact source "Die Verbindlichkeit entstand innerhalb derselben Zeitmarke nach Eintritt der Fortsetzung"
         l.aroseAfterEntryWithinSameTick
       else .check "Die konkrete Verbindlichkeit entstand nach Eintritt der fortgesetzten Gütergemeinschaft" (entered < arose)
     | _,_ => gap source "Schuldentstehung und Eintritt der Fortsetzung sind zeitlich geordnet"),
    .check "Die für den hypothetischen Sachverhalt geprüfte Grundlage der früheren ehelichen Innenlast ist bezeichnet"
      !l.identifiesRelevantOriginalInternalRule.isEmpty,
    fact source "Bei Entstehung dieser Schuld in seiner Person während des früheren ehelichen Güterstands hätte der Überlebende sie allein getragen"
      l.legallyAssignedAsSoleBurdenInThisCounterfactual]

def SurvivorDebtCharge.applies (r : SurvivorDebtCharge) : Guard := .all [
  r.distribution.pending chargesSource,
  r.debt.belongsAt r.distribution r.distribution.point.atTime chargesSource,
  match r.origin with
  | .entry e => r.entry e
  | .afterEntry e => r.later e
  | .unknown => gap chargesSource "Eine dem Überlebenden bei Eintritt obliegende Schuld oder eine später entstandene Schuld ist konkret zugeordnet"
  | .disputed => fact chargesSource "Zeitpunkt und rechtlicher Ursprung dieser konkret bezeichneten Gesamtgutsverbindlichkeit sind streitig" .disputed]

def SurvivorDebtCharge.inwardBurden (r : SurvivorDebtCharge) : InwardCharge :=
  let result := r.applies
  if result.established then .soleSide true .yes
  else if result.gaps.any (fun p => p.evidence == .disputed) then .disputed else .unknown

def SurvivorDebtCharge.rule (r : SurvivorDebtCharge) : Branch String :=
  let id := r.distribution.subject ++ " / " ++ r.debt.key.id ++ " / " ++ r.debt.key.creditor
  let sources := match r.origin with
    | .entry _ => [chargesSource,entryDebtSource]
    | .afterEntry _ => [chargesSource,laterDebtSource]
    | _ => [chargesSource]
  emit "diese-konkrete-gesamtgutsschuld-traegt-der-ueberlebende-intern-allein" id
    "Der Überlebende trägt die konkret geprüfte Gesamtgutsverbindlichkeit im Rahmen der Auseinandersetzung allein."
    sources r.applies (some r.distribution.point.atTime)

inductive EndowmentRecipient where
  | participating (share : ContinuedInterest)
  | outsideParticipation (recipient : String) (actuallyDescendant : Evidence)
      (rightToParticipateForThisEndowment : Evidence)
  | unknown | disputed
  deriving Repr

inductive EndowmentEvent where
  | promised (date : Event) (aLegallyRelevantPromise : Evidence)
  | given (date : Event) (aLegallyRelevantGrant : Evidence)
  | unknown | disputed
  deriving Repr

def EndowmentEvent.date : EndowmentEvent → Option Tick
  | .promised stamp _ | .given stamp _ => stamp.time
  | _ => none

def EndowmentEvent.established (e : EndowmentEvent) (time : Tick) (source : String) : Guard :=
  match e with
  | .promised date legal => .all [
    date.byCutoff source "Das Versprechen über die konkrete Ausstattung ist bis zur Abrechnung festgestellt" time,
    fact source "Es handelt sich um ein rechtlich zu berücksichtigendes konkretes Ausstattungsversprechen" legal]
  | .given date legal => .all [
    date.byCutoff source "Die konkrete Ausstattung wurde bis zur Abrechnung geleistet" time,
    fact source "Es handelt sich um die Gewährung genau dieser rechtlich zu berücksichtigenden Ausstattung" legal]
  | .unknown => gap source "Ob für diese Ausstattung ein einschlägiges Versprechen oder eine Leistung vorliegt, ist geprüft"
  | .disputed => fact source "Versprechen oder Leistung genau dieser Ausstattung sind streitig" .disputed

structure EndowmentCharge where
  distribution : Distribution
  endowment : String
  donor : String
  recipient : String
  conferral : EndowmentEvent
  legalCharacterOfEndowment : Evidence := .unknown
  participation : EndowmentRecipient
  membershipMeasuredAt : Tick
  selectedDateMattersForThisLegalAssessment : Evidence := .unknown
  value : MeasuredAmount
  properLevel : MeasuredAmount
  independentlyEstablishedAmountWasExcessive : Evidence := .unknown
  deriving Repr

def EndowmentCharge.bound (u : EndowmentCharge) (source : String) : Guard :=
  let c := u.distribution.phase.original.review.death
  let time := u.distribution.point.atTime
  .all [u.distribution.pending source,
    .check "Ausstattung, Überlebender, Abkömmling und Abrechnungszeitpunkt sind zugeordnet"
      (!u.endowment.isEmpty && u.donor == c.survivor && !u.recipient.isEmpty && u.donor != u.recipient &&
        u.membershipMeasuredAt ≤ time),
    (match c.died.time with
     | some began => .check "Der geprüfte Beteiligungszeitpunkt fällt in den zeitlich relevanten Zeitraum der Fortsetzung"
         (began ≤ u.membershipMeasuredAt)
     | none => gap source "Der zeitliche Eintritt der Fortsetzung ist für die Anteilszuordnung ermittelt"),
    u.conferral.established time source,
    fact source "Der bezeichnete Vorgang ist als Ausstattung im maßgeblichen Rechtssinn gewürdigt" u.legalCharacterOfEndowment,
    fact source "Der genannte Zeitpunkt ist für den Anteilsstatus bei genau dieser Ausstattung rechtlich maßgeblich"
      u.selectedDateMattersForThisLegalAssessment]

def EndowmentCharge.excess (u : EndowmentCharge) : Nat := u.value.cents - u.properLevel.cents

def EndowmentCharge.amountsKnown (u : EndowmentCharge) : Guard := .all [
  u.value.checked excessEndowmentSource "Wert der konkret versprochenen oder geleisteten Ausstattung ist festgestellt",
  u.properLevel.checked excessEndowmentSource "Das dieser Masse und dieser Ausstattung rechtlich entsprechende Maß ist beziffert"]

def EndowmentCharge.excessEstablished (u : EndowmentCharge) : Guard :=
  let source := excessEndowmentSource
  let separate := u.independentlyEstablishedAmountWasExcessive
  if u.amountsKnown.established then
    if (u.excess == 0 && separate == .yes) || (0 < u.excess && separate == .no) || separate == .disputed then
      fact source "Eigenständiger Beleg und beziffertes Maß zum Überschreiten widersprechen einander" .disputed
    else .check "Wert der Ausstattung übersteigt das rechtlich entsprechende Maß" (0 < u.excess)
  else fact source "Ein über dem entsprechenden Maß liegender Teil ist unabhängig von seiner genauen Höhe rechtlich belegt"
    separate

def EndowmentCharge.forParticipant (u : EndowmentCharge) : Guard :=
  let source := excessEndowmentSource
  .all [u.bound source,
    (match u.participation with
     | .participating share => .all [
       .check "Die betroffene Anteilsposition gehört genau der Person, der die Ausstattung versprochen oder gewährt wurde"
         (share.person == u.recipient),
       share.qualified u.distribution.phase.original u.membershipMeasuredAt source]
     | .outsideParticipation recipient _ .no =>
       if recipient == u.recipient then .bottom
       else gap source "Der negative Beteiligungsbeleg betrifft den konkreten Empfänger dieser Ausstattung"
     | .unknown | .outsideParticipation .. => gap source "Anteil genau dieses Abkömmlings ist gesetzlich geprüft"
     | .disputed => fact source "Anteil genau dieses Abkömmlings ist streitig" .disputed),
    u.excessEstablished]

def EndowmentCharge.forNonparticipant (u : EndowmentCharge) : Guard :=
  let source := otherEndowmentSource
  .all [u.bound source,
    (match u.participation with
     | .outsideParticipation recipient descendant right => .all [
       .check "Der konkret geprüfte nicht anteilsberechtigte Abkömmling ist der Empfänger dieser Ausstattung"
         (recipient == u.recipient),
       fact source "Die bezeichnete Person ist rechtlich als Abkömmling zugeordnet" descendant,
       .deny (fact source "Die Person ist für genau diese Ausstattung anteilsberechtigt" right)]
     | .participating share =>
       if share.person == u.recipient && (share.qualified u.distribution.phase.original u.membershipMeasuredAt source).established then
         .bottom
       else gap source "Das Fehlen jeder Anteilsberechtigung des Empfängers ist eigenständig geprüft"
     | .unknown => gap source "Abkömmling und fehlende Anteilsberechtigung sind für diese Ausstattung konkret geprüft"
     | .disputed => fact source "Anteil genau dieses Abkömmlings ist streitig" .disputed)]

def EndowmentCharge.rules (u : EndowmentCharge) : List (Branch String) :=
  let subject := u.distribution.subject ++ " / " ++ u.endowment ++ " / " ++ u.recipient
  let time := some u.distribution.point.atTime
  [emit "anteilsberechtigter-ausstattung-mehrbetrag-trifft-ueberlebenden" subject
    "Für einen anteilsberechtigten Empfänger trägt der Überlebende den Teil oberhalb des rechtlich entsprechenden Maßes."
    [chargesSource,excessEndowmentSource] u.forParticipant time,
   emit "hoehe-des-ausstattungsmehrbetrags-bestimmt" subject
    (if u.forParticipant.established && u.amountsKnown.established then
      s!"Der Mehrbetrag ist mit {u.excess} Cent beziffert." else "Die genaue Höhe des festgestellten Mehrbetrags hängt vom bezifferten Maß ab.")
    [excessEndowmentSource] (.all [u.forParticipant,u.amountsKnown]) time,
   emit "nicht-anteilsberechtigter-ausstattung-trifft-ueberlebenden-voll" subject
    "Für einen nicht anteilsberechtigten Abkömmling trifft die Ausstattung den Überlebenden in vollem Umfang."
    [chargesSource,otherEndowmentSource] u.forNonparticipant time,
   emit "hoehe-der-gesamten-ausstattung-bestimmt" subject
    (if u.forNonparticipant.established && u.value.provedExact == .yes then
      s!"Der volle Wert der Ausstattung ist mit {u.value.cents} Cent beziffert." else "Die genaue Höhe setzt die Bewertung der konkreten Ausstattung voraus.")
    [otherEndowmentSource] (.all [u.forNonparticipant,
      u.value.checked otherEndowmentSource "Der volle Wert der konkret zugeordneten Ausstattung ist festgestellt"]) time]

end GermanLegalLean.BGB.ContinuedCommunityCharges
