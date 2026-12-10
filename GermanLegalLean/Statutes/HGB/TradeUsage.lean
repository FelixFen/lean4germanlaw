import GermanLegalLean.Statutes.HGB.CommercialTransaction

namespace GermanLegalLean.HGB.TradeUsage

abbrev usageSource := "hgb.346.1.trade-usage-in-interpreting-commercial-conduct"

inductive Conduct where
  | act | omission | unresolved
  deriving Repr

structure Usage where
  appliesToTradeCircle : Evidence
  establishedAtRelevantTime : Evidence
  uniformPractice : Evidence
  voluntarilyObservedWithoutAgreement : Evidence
  appliesToComparableConduct : Evidence
  deriving Repr

def Usage.establishedInTrade (u : Usage) : Guard := .all [
  .fact "Der Brauch gilt für die beteiligten Verkehrskreise" u.appliesToTradeCircle [usageSource],
  .fact "Die Übung ist im maßgeblichen Zeitpunkt hinreichend gefestigt" u.establishedAtRelevantTime [usageSource],
  .fact "Die Verkehrskreise üben das Verhalten hinreichend einheitlich aus" u.uniformPractice [usageSource],
  .fact "Die Übung wird unabhängig von ausdrücklicher Vereinbarung freiwillig befolgt"
    u.voluntarilyObservedWithoutAgreement [usageSource]]

structure Review where
  deal : CommercialTransaction.Deal
  first : CommercialTransaction.Party
  second : CommercialTransaction.Party
  conduct : Conduct
  usage : Usage
  contraryAgreement : Evidence
  conflictsWithMandatoryLaw : Evidence
  deriving Repr

def Review.appliesToConduct (r : Review) : Guard := .all [
  r.deal.partyIsMerchant r.first usageSource,
  r.deal.partyIsMerchant r.second usageSource,
  .check "Es handelt sich um das Verhalten gegenüber einem anderen Kaufmann" (r.first.id != r.second.id),
  .fact "Das Verhalten der ersten Partei gehört hier zum kaufmännischen Verkehr"
    r.first.relatesToOperation [usageSource],
  .fact "Das Verhalten der zweiten Partei gehört hier zum kaufmännischen Verkehr"
    r.second.relatesToOperation [usageSource],
  (match r.conduct with
  | .act | .omission => .top
  | .unresolved => .fact "Die einzuordnende Handlung oder Unterlassung ist festgestellt" .unknown [usageSource]),
  r.usage.establishedInTrade,
  .fact "Die Verkehrsübung erfasst einen vergleichbaren Vorgang" r.usage.appliesToComparableConduct [usageSource]]

def Review.takesAccountOfUsage (r : Review) : Guard := .all [
  r.appliesToConduct,
  .deny (.fact "Das Auslegungsergebnis widerspricht einer vorrangigen Vereinbarung" r.contraryAgreement [usageSource]),
  .deny (.fact "Die Anwendung der Übung widerspricht zwingendem Recht" r.conflictsWithMandatoryLaw [usageSource])]

end GermanLegalLean.HGB.TradeUsage
