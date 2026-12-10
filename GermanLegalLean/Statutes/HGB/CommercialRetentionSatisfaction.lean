import GermanLegalLean.Statutes.HGB.CommercialRetention
import GermanLegalLean.Statutes.HGB.CommercialPledgeSalePeriod

namespace GermanLegalLean.HGB.CommercialRetentionSatisfaction

open BGB.AvoidanceGrounds (Observation)

abbrev rightSource := "hgb.371.1.1.satisfaction-from-retained-item"
abbrev prioritySource := "hgb.371.1.2.priority-over-bound-third-party-right"
abbrev pledgeRulesSource := "hgb.371.2.1.pledge-law-governs-satisfaction"
abbrev weekSource := "hgb.371.2.2.one-week-wait-for-pledge-sale"
abbrev titleSource := "hgb.371.3.1.enforceable-title-before-out-of-court-satisfaction"
abbrev debtorSource := "hgb.371.3.1.debtor-substitutes-for-creditor-as-owner"
abbrev unlawfulSource := "hgb.371.3.2.sale-unlawful-without-title"
abbrev venueSource := "hgb.371.4.1.creditors-general-or-branch-venue"

inductive Route where
  | selfHelpSale | enforcement | other | unresolved
  deriving BEq, Repr

inductive RelevantOwnership where
  | owner (party : String)
  | creditor
  | unresolved
  deriving Repr

structure Title where
  identity : String
  creditor : String
  against : String
  claim : String
  item : String
  obtained : Observation
  enforceableForSatisfaction : Evidence
  precedesSaleAtSameTime : Evidence
  deriving Repr

inductive TitleStatus where
  | identified (title : Title)
  | absent | unknown | disputed
  deriving Repr

structure Standstill where
  rightToSellArose : Observation
  warning : Observation
  warningOtherwiseEffective : Evidence
  warningFollowsAuthorityAtSameTime : Evidence
  warningImpracticable : Evidence
  ordinaryCalendarApplies : Evidence
  deriving Repr

structure Venue where
  court : String
  generalVenueForCreditor : Evidence
  branchVenueForCreditor : Evidence
  actionForPermissionToSatisfy : Evidence
  deriving Repr

structure Review where
  retention : CommercialRetention.Review
  route : Route
  saleAt : Observation
  ownerForSatisfaction : RelevantOwnership
  title : TitleStatus
  standstill : Standstill
  deriving Repr

def Review.canSeekSatisfaction (r : Review) : Guard :=
  .all [r.retention.scope rightSource,r.retention.mayExercise]

def Review.hasPriority (r : Review) (third : CommercialRetention.ThirdParty) (thirdRight : Evidence) : Guard :=
  .all [r.canSeekSatisfaction,r.retention.effectiveAgainstThird third,
    .fact "Die dritte Person hat das bezeichnete Recht am Gegenstand" thirdRight [prioritySource]]

def Review.isRoute (r : Review) (expected : Route) (source : String) : Guard :=
  match r.route with
  | .unresolved => .fact "Die Art der Befriedigung ist festgestellt" .unknown [source]
  | route => .check "Die Befriedigung erfolgt im bezeichneten Verfahren" (route == expected)

def Review.pledgeLawApplies (r : Review) : Guard :=
  .all [r.canSeekSatisfaction,.any [
    r.isRoute .selfHelpSale pledgeRulesSource,r.isRoute .enforcement pledgeRulesSource]]

def Review.weekApplies (r : Review) : Guard :=
  .all [r.pledgeLawApplies,r.isRoute .selfHelpSale weekSource]

def Review.titleRequired (r : Review) : Guard :=
  .all [r.canSeekSatisfaction,r.isRoute .selfHelpSale titleSource]

def Review.usesDebtorAsOwner (r : Review) : Guard :=
  .all [r.titleRequired,
    match r.ownerForSatisfaction with
    | .creditor => .top
    | .owner _ => .bottom
    | .unresolved => .fact "Der Gegenstand gehört dem Gläubiger" .unknown [debtorSource]]

def Review.titleTarget (r : Review) (t : Title) : Guard :=
  match r.ownerForSatisfaction with
  | .creditor =>
    .check "Der Titel richtet sich bei Eigentum des Gläubigers gegen den Schuldner" (t.against == r.retention.debtor.id)
  | .owner owner =>
    .check "Der Titel richtet sich gegen die für die Befriedigung maßgebliche Eigentümerperson"
      (!owner.isEmpty && owner != r.retention.creditor.id && t.against == owner)
  | .unresolved => .fact "Die für die Befriedigung maßgebliche Eigentümerperson ist festgestellt" .unknown [titleSource]

def Review.hasTimelyTitle (r : Review) : Guard :=
  match r.title with
  | .absent => .fact "Der Titel für diese Befriedigung wurde erlangt" .no [titleSource]
  | .unknown => .fact "Der Titel für diese Befriedigung wurde erlangt" .unknown [titleSource]
  | .disputed => .fact "Der Titel für diese Befriedigung wurde erlangt" .disputed [titleSource]
  | .identified t => .all [
    .check "Der Titel bezeichnet den Gläubiger und erfasst diese Forderung und diesen Gegenstand"
      (!t.identity.isEmpty && t.creditor == r.retention.creditor.id &&
       t.claim == r.retention.claim && t.item == r.retention.item),
    r.titleTarget t,
    .fact "Der Titel ist für das konkret bezeichnete Befriedigungsrecht vollstreckbar" t.enforceableForSatisfaction
      [titleSource],
    t.obtained.seen r.retention.receivableDeal.assessment.asOf "Zeitpunkt der Erlangung des Titels" [titleSource],
    match t.obtained.when?, r.saleAt.when? with
    | some obtained, some sale =>
      if obtained.noLaterThan sale && sale.noLaterThan obtained then
        .fact "Bei gleichen Zeitmarken lag der Titel nachweislich vor dem Verkauf vor" t.precedesSaleAtSameTime
          [titleSource]
      else .check "Der Titel wurde vor dem geprüften Verkauf erlangt" (obtained.noLaterThan sale)
    | _, _ => .fact "Die Reihenfolge von Titel und Verkauf ist festgestellt" .unknown [titleSource]]

def Review.titleConditionMet (r : Review) : Guard :=
  .all [r.titleRequired,r.hasTimelyTitle]

def Review.saleUnlawfulWithoutTitle (r : Review) : Guard := .all [
  r.titleRequired,
  r.saleAt.seen r.retention.receivableDeal.assessment.asOf "Durchführung des Pfandverkaufs" [unlawfulSource],
  .deny r.hasTimelyTitle]

def Review.permittedVenue (r : Review) (v : Venue) : Guard := .all [
  r.retention.scope venueSource,
  .check "Das geprüfte Gericht ist bezeichnet" !v.court.isEmpty,
  .fact "Die Klage betrifft die Gestattung der Befriedigung aus diesem Gegenstand" v.actionForPermissionToSatisfy
    [venueSource],
  .any [
    .fact "Das Gericht liegt am allgemeinen Gerichtsstand des Gläubigers" v.generalVenueForCreditor [venueSource],
    .fact "Das Gericht liegt am Gerichtsstand seiner Niederlassung" v.branchVenueForCreditor [venueSource]]]

def Review.weekElapsedFrom (r : Review) (start : Observation) : Guard :=
  match start.when?, r.saleAt.when? with
  | some anchor, some sale =>
    match CommercialPledgeSalePeriod.firstAfterWeek anchor with
    | some first => .check "Der Verkauf liegt nach Ablauf der Wartewoche" (first.noLaterThan sale)
    | none => .fact "Das Ende der Wartefrist lässt sich kalendarisch bestimmen" .unknown [weekSource]
  | _, _ => .fact "Fristbeginn und Verkaufszeitpunkt sind festgestellt" .unknown [weekSource]

def Review.weekElapsed (r : Review) : Guard :=
  let procedure := r.standstill
  let asOf := r.retention.receivableDeal.assessment.asOf
  let impracticable := Guard.fact "Die Androhung des konkreten Verkaufs ist untunlich"
    procedure.warningImpracticable [weekSource]
  .all [
    r.weekApplies,
    .fact "Für diese Wartefrist gilt die gewöhnliche Kalenderberechnung" procedure.ordinaryCalendarApplies [weekSource],
    r.saleAt.seen asOf "Durchführung des Pfandverkaufs" [weekSource],
    procedure.rightToSellArose.seen asOf "Eintritt der Verkaufsberechtigung" [weekSource],
    .any [
      .all [impracticable,r.weekElapsedFrom procedure.rightToSellArose],
      .all [
        .deny impracticable,
        .fact "Die Androhung ist für den konkreten Verkauf im Übrigen wirksam" procedure.warningOtherwiseEffective
          [weekSource],
        procedure.warning.seen asOf "Zeitpunkt der Androhung" [weekSource],
        (match procedure.rightToSellArose.when?, procedure.warning.when? with
         | some authority, some warning =>
           if authority.noLaterThan warning && warning.noLaterThan authority then
             .fact "Die Androhung folgte nachweislich auf den Eintritt der Verkaufsberechtigung"
               procedure.warningFollowsAuthorityAtSameTime [weekSource]
           else .check "Die Androhung folgt auf die Verkaufsberechtigung" (authority.noLaterThan warning)
         | _, _ => .fact "Die Reihenfolge von Verkaufsberechtigung und Androhung ist festgestellt" .unknown [weekSource]),
        r.weekElapsedFrom procedure.warning]]]

end GermanLegalLean.HGB.CommercialRetentionSatisfaction
