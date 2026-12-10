import GermanLegalLean.Statutes.HGB.EmployeeCompetition

namespace GermanLegalLean.HGB.EmployeeCompetitionRemedies

abbrev damageSource := "hgb.61.1.1.compensatory-damages"
abbrev entrySource := "hgb.61.1.1.own-account-entry"
abbrev paySource := "hgb.61.1.1.third-party-remuneration"
abbrev assignmentSource := "hgb.61.1.1.assignment-of-remuneration"
abbrev shortSource := "hgb.61.2.1.three-month-knowledge-period"
abbrev longSource := "hgb.61.2.1.five-year-outer-limit"

open BGB.AvoidanceGrounds (Moment Observation)
open BGB.Deadlines (Date Holidays Span)

inductive Election where
  | damages | transaction
  deriving BEq, Repr

structure Review where
  competition : EmployeeCompetition.Review
  election : Election
  causedLoss : Evidence
  attributableFault : Evidence
  remunerationReceived : Evidence
  remunerationOutstanding : Evidence
  closed : Observation
  actualKnowledge : Observation
  knowledgeWithoutGrossNegligence : Observation
  asOf : Moment
  place : String
  holidays : Holidays
  deriving Repr

def Review.damages (r : Review) : Guard := .all [
  r.competition.breaches, .check "Der Prinzipal wählt Ersatz seines Schadens" (r.election == .damages),
  .fact "Durch den Wettbewerbsverstoß ist dem Prinzipal ein Schaden entstanden" r.causedLoss [damageSource],
  .fact "Der Gehilfe hat die Pflichtverletzung zu vertreten" r.attributableFault [damageSource]]

def Review.transaction (r : Review) (activity : EmployeeCompetition.Activity) : Guard := .all [
  r.competition.prohibitedDealings, .check "Der Prinzipal wählt den Eintritt" (r.election == .transaction),
  .check "Das einzelne Geschäft wurde auf die bezeichnete Rechnung abgeschlossen" (r.competition.activity == activity),
  r.closed.seen r.asOf "Abschluss des Einzelgeschäfts" [entrySource,paySource,assignmentSource]]

def Review.entry (r : Review) : Guard := r.transaction .ownAccountDeal

def Review.handOver (r : Review) : Guard := .all [r.transaction .thirdPartyDeal,
  .fact "Der Gehilfe hat Vergütung gerade aus dem Drittgeschäft bezogen" r.remunerationReceived [paySource]]

def Review.assign (r : Review) : Guard := .all [r.transaction .thirdPartyDeal,
  .fact "Für das Drittgeschäft steht die Vergütungsforderung des Gehilfen aus" r.remunerationOutstanding [assignmentSource]]

def Review.elapsed (r : Review) (event : Observation) (span : Span) (source : String) : Guard :=
  match event with
  | .occurred m =>
    match (BGB.Deadlines.periodEnd m.day .event span).toOption with
    | some result =>
      match (BGB.Deadlines.firstWorkday r.holidays r.place result.lastDay 14).final.toOption with
      | some last => .check "Der letzte gegebenenfalls verschobene Fristtag ist vollständig abgelaufen"
          (compare last r.asOf.day == .lt)
      | none => .fact "Der letzte Werktag am maßgeblichen Ort ist belegt" .unknown [source]
    | none => .fact "Das kalendarische Fristende ist bestimmbar" .unknown [source]
  | _ => event.seen r.asOf "Fristauslösendes Ereignis" [source]

def Review.dealScope (r : Review) : Guard := .all [
  r.competition.prohibitedDealings,
  .check "Die Beurteilung betrifft ein bestimmtes Einzelgeschäft"
    ([EmployeeCompetition.Activity.ownAccountDeal,.thirdPartyDeal].contains r.competition.activity),
  r.closed.seen r.asOf "Abschluss des geprüften Geschäfts" [shortSource,longSource]]

def Review.knowledgePeriod (r : Review) (k : Observation) : Guard := .all [
  match r.closed.when?, k.when? with
  | some close, some knowledge => .check "Kenntnismöglichkeit ab Geschäftsabschluss" (close.noLaterThan knowledge)
  | _, _ => .top,
  r.elapsed k (.months 3) shortSource]

def Review.shortExpired (r : Review) : Guard := .all [r.dealScope,
  .any [r.knowledgePeriod r.actualKnowledge, r.knowledgePeriod r.knowledgeWithoutGrossNegligence]]

def Review.longExpired (r : Review) : Guard := .all [r.dealScope, r.elapsed r.closed (.years 5) longSource]

def Review.ordinaryPeriodExpired (r : Review) : Guard := .any [r.shortExpired,r.longExpired]

end GermanLegalLean.HGB.EmployeeCompetitionRemedies
