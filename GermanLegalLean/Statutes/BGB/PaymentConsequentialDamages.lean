import GermanLegalLean.Statutes.BGB.PaymentExecutionRemedies
import GermanLegalLean.Statutes.BGB.PaymentExecutionProof

namespace GermanLegalLean.BGB.PaymentConsequentialDamages

open PaidBusinessManagement (fact gap chronology)
open PaymentServiceAgreements (DatedEvent ordered)
open PaymentTransferAmounts (ComponentReference)
open PaymentExecutionRemedies (Dossier ExecutionProblem IdentifierDefense)
open PaymentExecutionDeadlines (Clearance)
open Obligations (Datum)

abbrev exclusivitySource := "bgb.675z.0.1.special-payment-remedies-are-exhaustive-for-covered-positions"
abbrev capSource := "bgb.675z.0.2.agreed-cap-for-separate-execution-loss"
abbrev capExceptionsSource := "bgb.675z.0.2.exception-to-consequential-damage-cap"
abbrev faultSource := "bgb.675z.0.3.intermediary-fault-attributed-as-own-fault"
abbrev nominatedSource := "bgb.675z.0.3.exception-for-customer-nominated-intermediary"
abbrev substituteSource := "bgb.675z.0.4.customers-nominated-intermediary-liable-instead"
abbrev codeSource := "bgb.675z.0.5.wrong-identifier-defence-applies-to-this-loss"
abbrev territorySource := "bgb.675z.0.6.no-statutory-attribution-for-mixed-eea-component"

private def excludeIfConfirmed (source label : String) (e : Evidence) : Guard :=
  if e == .yes then .deny (fact source label e)
  else if e == .disputed then fact source label e
  else gap source label

private def coverageIfConfirmed (label : String) (e : Evidence) : Guard :=
  if e == .no then gap exclusivitySource "Verneinte Deckung durch eine Spezialnorm lässt die Prüfung der anderen offen"
  else fact exclusivitySource label e

inductive Position where
  | sameAsUnauthorizedPaymentRemedy (comparedToThisPreciseStatutoryPosition : Evidence)
  | sameAsExecutionRemedy (comparedToThisPreciseStatutoryPosition : Evidence)
  | additionalLoss (notCoveredByEitherSpecialRemedy : Evidence)
  | unknown | disputed
  deriving Repr

/-- `relationship` determines the precise user and provider. An independent rule or other legal
    premise remains necessary for the claim from contract, tort or another legal basis. -/
structure Claim where
  subject : ComponentReference
  lossId : String
  relationship : PaymentServiceAgreements.Context
  position : Position
  providerServedThisUserInThisPayment : Evidence := .unknown
  role : PaymentExecutionProof.ServiceRelationship
  deriving Repr

def Claim.bound (c : Claim) (d : Dossier) (source : String) : Guard := .all [
  d.component.bound source,c.subject.matches d.component source,c.role.bound d.component c.relationship source,
  .check "Der bezeichnete Schaden ist als eigener Posten identifiziert" !c.lossId.isEmpty,
  fact source "Der bezeichnete Anbieter war für diesen Nutzer bei genau dieser Zahlung in der für die beanspruchte Position maßgeblichen Rolle tätig"
    c.providerServedThisUserInThisPayment]

def Claim.otherBasisDisplaced (c : Claim) (d : Dossier) : Guard := .all [
  c.bound d exclusivitySource,
  match c.position with
  | .sameAsUnauthorizedPaymentRemedy known => coverageIfConfirmed "Genau diese Forderung wird gegenüber demselben Anbieter durch § 675u geregelt" known
  | .sameAsExecutionRemedy known => coverageIfConfirmed "Genau diese Forderung wird gegenüber demselben Anbieter durch § 675y geregelt" known
  | .additionalLoss known => excludeIfConfirmed exclusivitySource "Rechtlich gesonderter, von §§ 675u, 675y nicht erfasster Schaden" known
  | .unknown => gap exclusivitySource "Reichweite der Spezialregelung für diesen konkreten Schadensposten"
  | .disputed => fact exclusivitySource "Deckung dieses Schadenspostens durch §§ 675u, 675y ist streitig" .disputed]

def Claim.additionalPosition (c : Claim) (d : Dossier) : Guard := .all [
  c.bound d exclusivitySource,
  match c.position with
  | .additionalLoss known => fact exclusivitySource "Der konkret zugeordnete Folgeschaden wird durch §§ 675u und 675y nicht geregelt" known
  | .sameAsUnauthorizedPaymentRemedy known | .sameAsExecutionRemedy known =>
    excludeIfConfirmed exclusivitySource "Genau diese Rechtsfolge fällt unter die abschließende Spezialregelung" known
  | .unknown => gap exclusivitySource "Beleg für eine vom Spezialrecht nicht erfasste Rechtsfolge"
  | .disputed => fact exclusivitySource "Reichweite der Spezialregeln für diesen Schadensposten streitig" .disputed]

inductive Cause where
  | executionIssue (classified : ExecutionProblem)
  | solelyUnauthorized (affirmativelyFound : Evidence)
  | other (affirmativelyFound : Evidence)
  | unknown | disputed
  deriving Repr

structure Loss where
  id : String
  event : DatedEvent
  cause : Cause
  cents : Datum Nat
  causeOfThisLoss : Evidence := .unknown
  afterIssueAtSameMark : Evidence := .unknown
  afterFailureAtSameMark : Evidence := .unknown
  euroValuationForThisClaim : Evidence := .unknown
  deriving Repr

def Loss.bound (l : Loss) (c : Claim) (d : Dossier) (source : String) : Guard := .all [
  c.additionalPosition d,.check "Schadensbeleg betrifft genau den zu beurteilenden selbständigen Schadensposten" (l.id == c.lossId),
  l.event.observed d.component.order.context.contract.asOf "Der konkrete Folgeschaden ist eingetreten" source,
  chronology source [c.relationship.contract.concluded,d.component.order.order.issued,l.event.event],
  ordered d.component.order.order.issued l.event.event l.afterIssueAtSameMark "Der konkret behauptete Zahlungsschaden folgt dem zugeordneten Auftrag" source,
  fact source "Der belegte Zahlungsvorgang hat genau den bezeichneten Schaden rechtlich zurechenbar verursacht" l.causeOfThisLoss]

def Loss.fromExecutionDefect (l : Loss) (c : Claim) (d : Dossier) (source : String) : Guard := .all [
  l.bound c d source,
  match l.cause with
  | .executionIssue (.latenessOnly established) =>
    fact source "Für diesen nun konkret betroffenen Zahlungsvorgang ist eine rechtlich maßgebliche Verspätung festgestellt" established
  | .executionIssue problem => .all [problem.notOrIncorrect d source,
    match problem with
    | .defective failed _ _ => .all [chronology source [d.component.order.order.issued,failed.event,l.event.event],
      ordered failed.event l.event.event l.afterFailureAtSameMark "Belegter Fehler muss vor dem von ihm verursachten konkreten Folgeschaden liegen" source]
    | _ => .top]
  | .solelyUnauthorized proven | .other proven =>
    excludeIfConfirmed source "Belegter Schadensgrund ist keine Nicht-, Fehl- oder verspätete Ausführung" proven
  | .unknown => gap source "Ob der Folgeschaden aus nicht erfolgter, fehlerhafter oder verspäteter Auftragsausführung stammt"
  | .disputed => fact source "Schadensursache für den konkreten Posten streitig" .disputed]

def Clearance.removesReceiptForDamages (r : Clearance) (d : Dossier) : Guard :=
  match r with
  | .noLawfulExecutionRefusal confirmed => .deny (fact PaymentOrderRefusal.fictionSource
      "Keine berechtigte Ausführungsablehnung dieses Auftrags nach den beurteilten Tatsachen" confirmed)
  | .actualRefusal refusal review =>
    if refusal.scope != d.component.order.context.scope || refusal.order != d.component.order.order.id then
      gap PaymentOrderRefusal.fictionSource "Berechtigte Ablehnung ist auf genau den Auftrag des Schadenspostens zu beziehen"
    else refusal.consideredNotReceived review d.component.order .damages675z
  | .unknown => gap PaymentOrderRefusal.fictionSource "Berechtigte Ablehnung als Grund für die Nichtzugangsfiktion bei diesem Schaden"
  | .disputed => fact PaymentOrderRefusal.fictionSource "Rechtmäßige Ablehnung dieses Auftrags für den Schadensersatz ist streitig" .disputed

structure IndependentBasis where
  claimId : String
  claimant : String
  debtor : String
  legalBasis : String
  allRemainingElementsForThisLossEstablished : Evidence := .unknown
  deriving Repr

def IndependentBasis.supports (b : IndependentBasis) (c : Claim) (debtor source : String) : Guard := .all [
  .check "Geprüfte selbständige Anspruchsgrundlage betrifft die richtige Forderung, Partei und den richtigen Schuldner"
    (b.claimId == c.lossId && b.claimant == c.relationship.scope.user && b.debtor == debtor && !b.legalBasis.isEmpty),
  fact source "Die übrigen Voraussetzungen der bezeichneten selbständigen Anspruchsgrundlage sind für diesen Schaden festgestellt"
    b.allRemainingElementsForThisLossEstablished]

def independentlySupportedClaim (c : Claim) (d : Dossier) (l : Loss) (basis : IndependentBasis) : Guard := .all [
  l.bound c d exclusivitySource,basis.supports c c.relationship.scope.serviceProvider exclusivitySource]

structure CapExceptions where
  intent : Evidence
  grossNegligence : Evidence
  interestDamage : Evidence
  speciallyAssumedRisk : Evidence
  deriving Repr

def CapExceptions.applies (e : CapExceptions) : Guard := .any [
  fact capExceptionsSource "Vorsatz des hier rechtlich Verantwortlichen für den konkreten Schaden" e.intent,
  fact capExceptionsSource "Grobe Fahrlässigkeit des hier Verantwortlichen für den konkreten Schaden" e.grossNegligence,
  fact capExceptionsSource "Gerade dieser konkrete Schadensposten ist ein Zinsschaden" e.interestDamage,
  fact capExceptionsSource "Konkrete schadensauslösende Gefahr wurde vom haftenden Zahlungsdienstleister besonders übernommen" e.speciallyAssumedRisk]

structure CapAgreement where
  subject : ComponentReference
  relationship : PaymentServiceScope.Reference
  agreed : DatedEvent
  capCents : Datum Nat
  validForThisClaim : Evidence := .unknown
  tookEffectBeforeLossAtSameMark : Evidence := .unknown
  agreedByConclusionAtSameMark : Evidence := .unknown
  deriving Repr

abbrev statutoryCapCents : Nat := 1250000

def CapAgreement.binding (a : CapAgreement) (c : Claim) (d : Dossier) (l : Loss) : Guard := .all [
  a.subject.matches d.component capSource,
  .check "Vereinbarung betrifft genau das Zahlungsdienstverhältnis der geprüften Haftung" (a.relationship == c.relationship.scope),
  a.agreed.observed c.relationship.contract.asOf "Konkrete Haftungsbegrenzung wurde vor Entstehung des Schadens vereinbart" capSource,
  chronology capSource [d.component.order.order.issued,c.relationship.contract.concluded,a.agreed.event,l.event.event],
  (if c.relationship.contract.concluded.name == a.agreed.event.name &&
      c.relationship.contract.concluded.atTime == a.agreed.event.atTime then .top else
    ordered c.relationship.contract.concluded a.agreed.event a.agreedByConclusionAtSameMark
      "Haftungshöchstgrenze gehört zu dem mindestens gleichzeitig rechtlich begründeten Zahlungsdienstverhältnis" capSource),
  ordered a.agreed.event l.event.event a.tookEffectBeforeLossAtSameMark "Abrede wirkt bereits bei dem maßgeblichen Schadenseintritt" capSource,
  a.capCents.checked "Vereinbarter Betrag ist in Cent beziffert" [capSource] fun cents =>
    .check "Der hier geprüfte gesetzlich erlaubte Höchstbetrag ist 12.500 Euro" (cents == statutoryCapCents),
  fact capSource "Die konkret vereinbarte Begrenzung ist für diesen Schaden einschließlich zusätzlicher Wirksamkeitsanforderungen rechtlich gültig" a.validForThisClaim]

inductive CapReview where
  | noAgreement (checkedComplete : Evidence)
  | agreed (agreement : CapAgreement) (exceptionsToThisClaim : CapExceptions)
  | unknown | disputed
  deriving Repr

def CapReview.applies (r : CapReview) (c : Claim) (d : Dossier) (l : Loss) : Guard :=
  match r with
  | .noAgreement known => excludeIfConfirmed capSource "Keine haftungsbegrenzende Abrede für diesen Vertrag und Schaden belegt" known
  | .agreed clause exceptions => .all [l.fromExecutionDefect c d capSource,clause.binding c d l,.deny exceptions.applies]
  | .unknown => gap capSource "Wirksame Haftungsbegrenzung für den bezeichneten Zahlungsdienstvertrag und Schaden"
  | .disputed => fact capSource "Vertragliche Begrenzung des konkreten Schadens ist streitig" .disputed

/-- The scope and monetary basis of the § 675y(5) objection must concern the loss being assessed. -/
structure LossIdentifierDefense where
  claim : String
  checkedOnEuroBasisOfThisLoss : Evidence := .unknown
  defense : IdentifierDefense
  deriving Repr

def LossIdentifierDefense.withRemaining (a : LossIdentifierDefense) (c : Claim) (d : Dossier) (l : Loss)
    (next : Nat → Guard) : Guard := .all [
  .check "Kennungseinrede ist auf genau den geprüften Anspruch bezogen" (a.claim == c.lossId),
  fact codeSource "Betrag der Kennungseinrede ist gegebenenfalls auf derselben Euro-Bewertungsgrundlage für genau diesen Schaden zugeordnet"
    a.checkedOnEuroBasisOfThisLoss,
  fact codeSource "Schadensbetrag ist auf der zum Kennungsvergleich benutzten Euro-Grundlage bewertet" l.euroValuationForThisClaim,
  l.cents.checked "Belegte Höhe genau dieses selbständigen Euro-Schadens" [capSource,codeSource] fun cents =>
    a.defense.withExcludedPartFor d c.relationship.scope.user fun excluded =>
      .all [.check "Kennungsanteil liegt innerhalb des konkreten Schadens" (excluded ≤ cents),next (cents - excluded)]]

def ordinaryAmount (c : Claim) (d : Dossier) (l : Loss) (basis : IndependentBasis) (cap : CapReview)
    (id : LossIdentifierDefense) (next : Nat → Guard) : Guard := .all [
  l.fromExecutionDefect c d capSource,.deny (Clearance.removesReceiptForDamages d.receiptForExecution d),
  basis.supports c c.relationship.scope.serviceProvider capSource,
  id.withRemaining c d l fun remaining =>
    let applicable := cap.applies c d l
    if !applicable.established && !applicable.established false then applicable
    else next (if applicable.established then min remaining statutoryCapCents else remaining)]

/-- A factually and legally bound intermediary. Its nomination is not inferred from its participation. -/
structure Intermediary where
  subject : ComponentReference
  lossId : String
  actor : String
  site : String
  involvedAsAnIntermediary : Evidence := .unknown
  relevantFault : Evidence := .unknown
  userSpecifiedThisIntermediary : Evidence := .unknown
  essentialCauseHere : Evidence := .unknown
  deriving Repr

def Intermediary.bound (i : Intermediary) (c : Claim) (d : Dossier) (l : Loss) (source : String) : Guard := .all [
  l.fromExecutionDefect c d source,.deny (Clearance.removesReceiptForDamages d.receiptForExecution d),
  i.subject.matches d.component source,
  .check "Die zwischengeschaltete Stelle ist vom eigenen Zahlungsdienstleister unterschieden und dem konkreten Schaden zugeordnet"
    (i.actor != c.relationship.scope.serviceProvider && i.lossId == c.lossId),
  d.component.knownSite i.actor i.site .intermediateOnly source,
  fact source "Die benannte Stelle war bei diesem Fehler in genau der beurteilten Zahlungskette zwischengeschaltet"
    i.involvedAsAnIntermediary,
  fact source "Gerade dieser zwischengeschalteten Stelle fällt ein für den konkreten Schaden erhebliches Verschulden zur Last" i.relevantFault]

def mixedInsideAttributionExcluded (d : Dossier) : Guard := .all [
  d.component.bound territorySource,d.component.geographic.placeOfComponent.isInEea territorySource,
  d.component.geographic.mixedProviders]

def attributionTerritoriallyExcluded (d : Dossier) : Guard := .any [
  mixedInsideAttributionExcluded d,
  .all [d.component.bound PaymentTermsMandatory.carveoutSource,d.component.geographic.thirdStateScope]]

def Intermediary.nominationException (i : Intermediary) (c : Claim) (d : Dossier) (l : Loss) : Guard := .all [
  i.bound c d l nominatedSource,.deny (attributionTerritoriallyExcluded d),
  fact nominatedSource "Gerade der betroffene Zahlungsdienstnutzer bestimmte die Einschaltung genau dieser Stelle" i.userSpecifiedThisIntermediary,
  fact nominatedSource "Bei genau dieser bezeichneten Stelle liegt die wesentliche Ursache des geprüften Fehlers" i.essentialCauseHere]

def Intermediary.faultAttributed (i : Intermediary) (c : Claim) (d : Dossier) (l : Loss) : Guard := .all [
  i.bound c d l faultSource,.deny (attributionTerritoriallyExcluded d),.deny (i.nominationException c d l)]

def Intermediary.amountViaAttribution (i : Intermediary) (c : Claim) (d : Dossier) (l : Loss) (basis : IndependentBasis)
    (cap : CapReview) (id : LossIdentifierDefense) (next : Nat → Guard) : Guard := .all [
  i.faultAttributed c d l,ordinaryAmount c d l basis cap id next]

def Intermediary.substituteAmount (i : Intermediary) (c : Claim) (d : Dossier) (l : Loss) (basis : IndependentBasis)
    (id : LossIdentifierDefense) (next : Nat → Guard) : Guard := .all [
  i.nominationException c d l,basis.supports c i.actor substituteSource,id.withRemaining c d l next]

end GermanLegalLean.BGB.PaymentConsequentialDamages
