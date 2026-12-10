import GermanLegalLean.Statutes.HGB.CommercialAgentStatus

namespace GermanLegalLean.HGB.CommercialAgentDuties

abbrev effortSource := "hgb.86.1.1.endeavour-to-mediate-or-conclude"
abbrev interestSource := "hgb.86.1.1.protect-principal-interests"
abbrev informationSource := "hgb.86.2.1.give-necessary-information"
abbrev promptSource := "hgb.86.2.1.report-each-intermediation-and-conclusion-without-delay"
abbrev careSource := "hgb.86.3.1.diligence-of-prudent-merchant"
abbrev mandatorySource := "hgb.86.4.1.agreements-derogating-from-first-two-paragraphs-ineffective"

open BGB.AvoidanceGrounds (Moment Observation)

inductive Occasion where
  | mediation | contractConclusion | otherNews (necessary : Evidence)
  deriving Repr

structure Notice where
  subject : String
  sender : String
  recipient : String
  received : Observation
  withoutCulpableDelay : Evidence
  deriving Repr

def Notice.given (n : Notice) (id fromParty toParty : String) (event : Observation)
    (asOf : Moment) (source : String) : Guard := .all [
  .check "Betreff, Absender und Empfänger stimmen mit dem berichteten Anlass überein"
    (!id.isEmpty && id == n.subject && n.sender == fromParty && n.recipient == toParty),
  event.seen asOf "Der berichtete Anlass ist eingetreten" [source],
  n.received.seen asOf "Die Mitteilung ist dem richtigen Empfänger zugegangen" [source],
  match event.when?, n.received.when? with
  | some occurred, some received => .check "Der Zugang liegt ab Eintritt des berichteten Ereignisses" (occurred.noLaterThan received)
  | _, _ => .fact "Die Reihenfolge von Ereignis und Zugang ist ungeklärt" .unknown [source]]

inductive Clause where
  | efforts | principalInterests | requiredInformation | diligence | other | none
  deriving Repr

structure Review where
  relationship : CommercialAgentStatus.Relationship
  reasonableEfforts : Evidence
  principalInterests : Evidence
  prudentDiligence : Evidence
  occasion : Occasion
  id : String
  event : Observation
  notice : Notice
  derogatingClause : Clause
  deriving Repr

def Review.effortComplies (r : Review) : Guard := .all [
  r.relationship.isCommercialAgent,
  .fact "Die nach Art des Auftrags gebotenen Vermittlungs- oder Abschlussbemühungen wurden erbracht" r.reasonableEfforts [effortSource]]

def Review.interestsObserved (r : Review) : Guard := .all [
  r.relationship.isCommercialAgent, .fact "Der Vertreter hat die Interessen des Prinzipals wahrgenommen" r.principalInterests [interestSource]]

def Review.necessaryInformationGiven (r : Review) : Guard := .all [
  r.relationship.isCommercialAgent,
  (match r.occasion with
   | .mediation | .contractConclusion => .top
   | .otherNews necessary => .fact "Die weitere Nachricht ist für den Unternehmer erforderlich" necessary [informationSource]),
  r.notice.given r.id r.relationship.operation.business.operator r.relationship.principal r.event r.relationship.assessment.asOf informationSource]

def Review.promptDealReport (r : Review) : Guard := .all [
  r.necessaryInformationGiven,
  (match r.occasion with | .mediation | .contractConclusion => .top | .otherNews _ => .bottom),
  .fact "Der Vertreter berichtete ohne schuldhaftes Zögern" r.notice.withoutCulpableDelay [promptSource]]

def Review.diligenceObserved (r : Review) : Guard := .all [
  r.relationship.isCommercialAgent, .fact "Die Tätigkeit entspricht der Sorgfalt eines ordentlichen Kaufmanns" r.prudentDiligence [careSource]]

def Review.derogationIneffective (r : Review) : Guard := .all [
  r.relationship.isCommercialAgent,
  match r.derogatingClause with
  | .efforts | .principalInterests | .requiredInformation => .top
  | .diligence | .other | .none => .bottom]

end GermanLegalLean.HGB.CommercialAgentDuties
