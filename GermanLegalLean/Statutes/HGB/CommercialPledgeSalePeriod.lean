import GermanLegalLean.Statutes.HGB.CommercialGoodFaith

namespace GermanLegalLean.HGB.CommercialPledgeSalePeriod

open BGB.AvoidanceGrounds (Moment Observation)

abbrev contractualSource := "hgb.368.1.1.one-week-for-bilateral-commercial-pledge"
abbrev statutorySource := "hgb.368.2.1.one-week-for-enumerated-statutory-pledges"
abbrev oneSideSource := "hgb.368.2.1.one-sided-carriage-shipping-or-forwarding-contract"

inductive Basis where
  | contractual
  | statutory (role : CommercialGoodFaith.StatutoryLienRole)
  | other | unresolved
  deriving Repr

structure Review where
  relationship : CommercialTransaction.Deal
  pledgee : CommercialTransaction.Party
  otherParty : CommercialTransaction.Party
  basis : Basis
  pledge : String
  applicablePledgeSaleProcedure : Evidence
  rightToSellArose : Observation
  saleWarned : Observation
  warningOtherwiseEffective : Evidence
  warningFollowsAuthorityAtSameTime : Evidence
  warningImpracticable : Evidence
  saleAt : Observation
  ordinaryCalendarApplies : Evidence
  deriving Repr

def Review.base (r : Review) (source : String) : Guard := .all [
  r.relationship.occurred source,
  .check "Das Pfand und die unterschiedlichen Parteien sind konkret bezeichnet"
    (!r.pledge.isEmpty && !r.otherParty.id.isEmpty && r.pledgee.id != r.otherParty.id),
  .fact "Die gesetzlichen Vorschriften über die Wartefrist bei diesem Pfandverkauf gelten"
    r.applicablePledgeSaleProcedure [source],
  r.relationship.isCommercialFor r.pledgee]

def Review.contractualWeek (r : Review) : Guard := .all [
  r.base contractualSource,
  (match r.basis with
  | .contractual => .top
  | .unresolved => .fact "Ein vertragliches Pfandrecht liegt vor" .unknown [contractualSource]
  | _ => .bottom),
  r.relationship.isCommercialFor r.otherParty]

def Review.bilateralStatutoryWeek (r : Review) : Guard := .all [
  r.base statutorySource,
  (match r.basis with
  | .statutory role => role.listed statutorySource
  | .unresolved => .fact "Das gesetzliche Pfandrecht gehört zu den genannten Gruppen" .unknown [statutorySource]
  | _ => .bottom),
  r.relationship.isCommercialFor r.otherParty]

def Review.singleSideStatutoryWeek (r : Review) : Guard := .all [
  r.base oneSideSource,
  (match r.basis with
  | .statutory .carrier | .statutory .maritimeCarrier | .statutory .freightForwarder => .top
  | .statutory .unresolved | .unresolved =>
    .fact "Das Pfandrecht ist ein gesetzliches Frachtführer-, Verfrachter- oder Spediteurpfandrecht" .unknown [oneSideSource]
  | _ => .bottom)]

def Review.weekApplies (r : Review) : Guard :=
  .any [r.contractualWeek,r.bilateralStatutoryWeek,r.singleSideStatutoryWeek]

def firstAfterWeek (anchor : Moment) : Option Moment := do
  let endOfPeriod ← (BGB.Deadlines.periodEnd anchor.day .event (.weeks 1)).toOption
  return ⟨endOfPeriod.lastDay.addDays 1,0⟩

def Review.weekElapsedFrom (r : Review) (anchor : Observation) : Guard := .all [
  .fact "Für die gesetzliche Mindestwartefrist gilt die gewöhnliche Kalenderberechnung"
    r.ordinaryCalendarApplies [contractualSource,statutorySource,oneSideSource],
  match anchor.when?, r.saleAt.when? with
  | some start, some sold =>
    match firstAfterWeek start with
    | some first => .check "Der Verkauf findet erst ab dem ersten Zeitpunkt nach Ende der Wartewoche statt"
      (first.noLaterThan sold)
    | none => .fact "Das Ende der Wartewoche ist kalendarisch bestimmt" .unknown [contractualSource]
  | _, _ => .fact "Fristbeginn und Zeitpunkt des Verkaufs sind festgestellt" .unknown [contractualSource]]

def Review.saleAfterWeek (r : Review) : Guard :=
  let refs := [contractualSource,statutorySource,oneSideSource]
  let impracticable := Guard.fact "Die Androhung ist für den konkreten Verkauf untunlich" r.warningImpracticable refs
  .all [r.weekApplies,
    r.rightToSellArose.seen r.relationship.assessment.asOf "Eintritt der Verkaufsberechtigung" refs,
    r.saleAt.seen r.relationship.assessment.asOf "Zeitpunkt des geprüften Pfandverkaufs" refs,
    .any [
      .all [impracticable,r.weekElapsedFrom r.rightToSellArose],
      .all [
        .deny impracticable,
        r.saleWarned.seen r.relationship.assessment.asOf "Zeitpunkt der Androhung" refs,
        .fact "Die Androhung entspricht den Anforderungen für den konkreten Pfandverkauf"
          r.warningOtherwiseEffective refs,
        match r.rightToSellArose.when?, r.saleWarned.when? with
        | some authority, some warning =>
          if authority.noLaterThan warning && warning.noLaterThan authority then
            .fact "Bei gleichen Zeitmarken trat die Verkaufsberechtigung nachweislich vor der Androhung ein"
              r.warningFollowsAuthorityAtSameTime refs
          else .check "Die Verkaufsberechtigung trat vor der Androhung ein" (authority.noLaterThan warning)
        | _, _ => .fact "Das Zeitverhältnis zwischen Verkaufsberechtigung und Androhung ist festgestellt"
          .unknown refs,
        r.weekElapsedFrom r.saleWarned]]]

end GermanLegalLean.HGB.CommercialPledgeSalePeriod
