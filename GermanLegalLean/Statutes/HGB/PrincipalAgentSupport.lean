import GermanLegalLean.Statutes.HGB.CommercialAgentDuties

namespace GermanLegalLean.HGB.PrincipalAgentSupport

abbrev supplySource := "hgb.86a.1.1.supply-necessary-materials"
abbrev newsSource := "hgb.86a.2.1.give-required-news"
abbrev decisionSource := "hgb.86a.2.2.notify-acceptance-or-rejection"
abbrev executionSource := "hgb.86a.2.2.notify-nonperformance"
abbrev forecastSource := "hgb.86a.2.3.warn-of-significantly-lower-volume"
abbrev mandatorySource := "hgb.86a.3.1.derogating-agreement-ineffective"

open BGB.AvoidanceGrounds (Observation)
inductive Origin where
  | mediated | closedWithPower | closedWithoutPower | other
  deriving BEq, Repr
inductive Occasion where
  | accepted | rejected | notPerformed | lowerCapacity | lowerIntention | other
  deriving BEq, Repr
inductive Clause where
  | supply | news | other
  deriving BEq, Repr
structure Review where
  relationship : CommercialAgentStatus.Relationship
  materialNecessary : Evidence
  materialAvailableToAgent : Evidence
  newsNecessary : Evidence
  origin : Origin
  occasion : Occasion
  id : String
  event : Observation
  notice : CommercialAgentDuties.Notice
  significantVsOrdinaryExpectation : Evidence
  derogatingClause : Clause
  deriving Repr

def Review.materialsSupplied (r : Review) : Guard := .all [
  r.relationship.isCommercialAgent,
  .fact "Die Unterlage ist für die Tätigkeit dieses Vertreters erforderlich" r.materialNecessary [supplySource],
  .fact "Der Unternehmer stellte sie dem Vertreter zur Verfügung" r.materialAvailableToAgent [supplySource]]

def Review.delivery (r : Review) (source : String) : Guard :=
  r.notice.given r.id r.relationship.principal r.relationship.operation.business.operator r.event r.relationship.assessment.asOf source

def Review.requiredNewsGiven (r : Review) : Guard := .all [
  r.relationship.isCommercialAgent, .fact "Die Nachricht ist für den Handelsvertreter erforderlich" r.newsNecessary [newsSource], r.delivery newsSource]

def Review.promptDelivery (r : Review) (source : String) : Guard := .all [
  r.relationship.isCommercialAgent, r.delivery source,
  .fact "Die Mitteilung erfolgte ohne schuldhaftes Zögern" r.notice.withoutCulpableDelay [source]]

def Review.decisionReported (r : Review) : Guard := .all [
  .check "Annahme oder Ablehnung des vermittelten oder ohne Vollmacht abgeschlossenen Geschäfts"
    ((r.occasion == .accepted || r.occasion == .rejected) && (r.origin == .mediated || r.origin == .closedWithoutPower)),
  r.promptDelivery decisionSource]

def Review.nonperformanceReported (r : Review) : Guard := .all [
  .check "Das vermittelte oder vom Vertreter abgeschlossene Geschäft wurde nicht ausgeführt" (r.occasion == .notPerformed && r.origin != .other),
  r.promptDelivery executionSource]

def Review.volumeWarningGiven (r : Review) : Guard := .all [
  .check "Der Unternehmer erwartet nach seiner Abschlussmöglichkeit oder -absicht ein geringeres Volumen" (r.occasion == .lowerCapacity || r.occasion == .lowerIntention),
  .fact "Der voraussichtliche Umfang unterschreitet die gewöhnliche Erwartung des Vertreters erheblich" r.significantVsOrdinaryExpectation [forecastSource],
  r.promptDelivery forecastSource]

def Review.derogationIneffective (r : Review) : Guard := .all [
  r.relationship.isCommercialAgent, .check "Die Abrede weicht von Absatz 1 oder 2 ab" (r.derogatingClause != .other)]

end GermanLegalLean.HGB.PrincipalAgentSupport
