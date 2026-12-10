import GermanLegalLean.Statutes.BGB.TortMultipleDebtors
import GermanLegalLean.Statutes.BGB.AnnuityPeriods

namespace GermanLegalLean.BGB.TortPersonalDamage

open TortMultipleDebtors (LiabilityPosition Loss)
open TortSpecialGrounds (TortGround)
open TortAccountability (Accountability)
open TortEquitableCompensation (EquitableClaim)
open AnnuityPeriods (AnnuityKey Period LifeEvidence)
open PerformanceBreach (Occurrence)
open Obligations (Datum)
open SuretyAgreement (fact gap)
open PaidBusinessManagement (chronology)

abbrev careerSource := "bgb.842.1.person_directed_tort_extends_to_loss_of_earnings_or_advancement"
abbrev earningCapacitySource := "bgb.843.1.1.cash_annuity_for_loss_or_reduction_of_earning_capacity"
abbrev increasedNeedsSource := "bgb.843.1.1.cash_annuity_for_increased_needs"
abbrev periodSource := "bgb.843.2.1.section_760_applies_to_the_cash_annuity"
abbrev securitySource := "bgb.843.2.2.requirement_kind_and_amount_of_security_depend_on_the_circumstances"
abbrev capitalSource := "bgb.843.3.1.capital_settlement_instead_of_annuity_for_important_reason"
abbrev otherSupportSource := "bgb.843.4.1.a_third_partys_maintenance_obligation_does_not_exclude_compensation"

inductive InjuryKind where | body | health | deprivationOfLiberty | death | otherPersonal | property
  deriving BEq, Repr

structure InjuryKey where
  loss : Loss
  occurrence : String
  injured : String
  debtor : String
  deriving BEq, Repr

structure TortInjury where
  key : InjuryKey
  injury : Occurrence
  kind : InjuryKind
  underlying : LiabilityPosition
  causingAct : Occurrence
  actMatchesTheUnderlyingLiability : Evidence := .unknown
  injuryCausedByTheEstablishedTort : Evidence := .unknown
  tortWasDirectedAgainstThisPerson : Evidence := .unknown
  deriving Repr

def TortInjury.fromOrdinary (key : InjuryKey) (injury : Occurrence) (kind : InjuryKind) (ground : TortGround)
    (accountability : Accountability) (asOf : Tick) (causallyInjured directedAtPerson : Evidence) : TortInjury :=
  ⟨key,injury,kind,.ordinary ground accountability asOf,ground.harm.conduct,.yes,causallyInjured,directedAtPerson⟩

def TortInjury.fromEquity (key : InjuryKey) (injury : Occurrence) (kind : InjuryKind) (claim : EquitableClaim)
    (asOf : Tick) (causallyInjured directedAtPerson : Evidence) : TortInjury :=
  ⟨key,injury,kind,.equitable claim asOf,claim.ground.harm.conduct,.yes,causallyInjured,directedAtPerson⟩

def TortInjury.established (record : TortInjury) (asOf : Tick) (source : String) : Guard :=
  .all [
    .check "Der Haftungsgrund und die konkrete Verletzung betreffen dieselbe verletzte Person und denselben Ersatzpflichtigen"
      (record.key.loss == record.underlying.loss && record.key.loss.injured == record.key.injured &&
        record.key.debtor == record.underlying.debtor && record.key.occurrence == record.injury.name &&
        record.underlying.assessedAt == asOf),
    record.underlying.responsibility,
    record.injury.observed asOf "Festgestellte Verletzung im bezeichneten deliktischen Vorgang" [source],
    record.causingAct.observed asOf "Schädigende Handlung oder rechtlich erfasster Vorgang" [source],
    chronology source [record.causingAct,record.injury,record.underlying.damage],
    fact source "Der schädigende Vorgang ist gerade diesem deliktischen Haftungsgrund zugeordnet"
      record.actMatchesTheUnderlyingLiability,
    if record.causingAct.atTime > record.injury.atTime && record.causingAct.established == .yes &&
        record.injury.established == .yes && record.injuryCausedByTheEstablishedTort == .yes then
      fact source "Belegte Schadensursache steht im Widerspruch zur belegten Reihenfolge von Handlung und Verletzung" .disputed
    else .check "Die schädigende Handlung ereignete sich spätestens bei der konkreten Verletzung"
      (record.causingAct.atTime ≤ record.injury.atTime),
    fact source "Die konkrete Verletzung folgt aus der bereits geprüften unerlaubten Handlung"
      record.injuryCausedByTheEstablishedTort]

inductive EconomicDisadvantage where
  | lossOfEarnings
  | lostAdvancement
  deriving Repr

def EconomicDisadvantage.description : EconomicDisadvantage → String
  | .lossOfEarnings => "Nachteil für den Erwerb"
  | .lostAdvancement => "Nachteil für das Fortkommen"

structure CareerLoss where
  injury : InjuryKey
  expense : String
  kind : EconomicDisadvantage
  occurred : Occurrence
  concreteEconomicDisadvantage : Evidence := .unknown
  legallyCausedByThisTort : Evidence := .unknown
  amount : Datum Nat := .unknown
  currency : String := ""
  deriving Repr

def CareerLoss.compensation (record : CareerLoss) (injury : TortInjury) (asOf : Tick) : Guard :=
  if record.injury != injury.key || record.expense.isEmpty then
    gap careerSource "Konkreter Erwerbs- oder Fortkommensnachteil aus dieser Verletzung der bezeichneten Person"
  else .all [injury.established asOf careerSource,
    .check "Dieser Erwerbs- oder Fortkommensnachteil beruht auf einer gegen die Person gerichteten Verletzungsart"
      (injury.kind != .property),
    fact careerSource "Die unerlaubte Handlung war im gesetzlichen Sinn gegen diese Person gerichtet"
      injury.tortWasDirectedAgainstThisPerson,
    record.occurred.observed asOf record.kind.description [careerSource],
    chronology careerSource [record.occurred,injury.injury,injury.underlying.damage],
    .check "Der konkret eingetretene Nachteil liegt zeitlich in der Folge der Verletzung"
      (injury.injury.atTime ≤ record.occurred.atTime),
    fact careerSource record.kind.description record.concreteEconomicDisadvantage,
    fact careerSource "Dieser konkrete wirtschaftliche Nachteil wurde durch die geprüfte unerlaubte Handlung verursacht"
      record.legallyCausedByThisTort]

def CareerLoss.compensableAmount (record : CareerLoss) (injury : TortInjury) (asOf : Tick) : Datum Nat :=
  if !(record.compensation injury asOf).established || record.currency.isEmpty then .unknown
  else match injury.underlying.maximum with
  | none => record.amount
  | some (unit,ceiling) =>
    if unit != record.currency then .unknown
    else match record.amount,ceiling with
    | .found before,.found upper => .found (min before upper)
    | .disputed,_ | _,.disputed => .disputed
    | _,_ => .unknown

structure LiabilityLimit where
  loss : Loss
  maximum : String × Datum Nat
  deriving Repr

structure PensionPosition where
  key : AnnuityKey
  basis : Guard
  assessedAt : Tick
  earliestStart : Datum Tick
  limit : Option LiabilityLimit := none
  deriving Repr

inductive InjuryPensionReason where
  | earningCapacityLost | earningCapacityReduced | needsIncreased
  deriving Repr

def InjuryPensionReason.source : InjuryPensionReason → String
  | .earningCapacityLost | .earningCapacityReduced => earningCapacitySource
  | .needsIncreased => increasedNeedsSource

def InjuryPensionReason.description : InjuryPensionReason → String
  | .earningCapacityLost => "Aufhebung der Erwerbsfähigkeit"
  | .earningCapacityReduced => "Minderung der Erwerbsfähigkeit"
  | .needsIncreased => "Vermehrung der Bedürfnisse"

structure InjuryPension where
  injury : InjuryKey
  component : String
  reason : InjuryPensionReason
  consequence : Occurrence
  reasonConfirmed : Evidence := .unknown
  causedByThisBodilyOrHealthInjury : Evidence := .unknown
  deriving Repr

def InjuryPension.basis (pension : InjuryPension) (injury : TortInjury) (asOf : Tick) : Guard :=
  let source := pension.reason.source
  if pension.injury != injury.key || pension.component.isEmpty then
    gap source "Rentenposition gerade aus der konkret bezeichneten Verletzung"
  else .all [injury.established asOf source,
    .check "Die zugrunde liegende Verletzung betrifft Körper oder Gesundheit" (injury.kind == .body || injury.kind == .health),
    pension.consequence.observed asOf pension.reason.description [source],
    chronology source [pension.consequence,injury.injury,injury.underlying.damage],
    .check "Die anspruchsbegründende Folge trat frühestens mit der Verletzung ein"
      (injury.injury.atTime ≤ pension.consequence.atTime),
    fact source pension.reason.description pension.reasonConfirmed,
    fact source "Die konkret nachgewiesene Körper- oder Gesundheitsverletzung verursachte diese Folge"
      pension.causedByThisBodilyOrHealthInjury]

def InjuryPension.position (pension : InjuryPension) (injury : TortInjury) (asOf : Tick) : PensionPosition :=
  ⟨⟨pension.component,injury.key.debtor,injury.key.injured⟩,pension.basis injury asOf,asOf,.found pension.consequence.atTime,
    injury.underlying.maximum.map (⟨injury.key.loss,·⟩)⟩

def PensionPosition.cashPeriod (pension : PensionPosition) (period : Period) (asOf : Tick)
    (source : String := periodSource) : Guard :=
  .all [.check "Rentenanspruch ist zum überprüften Stichtag bestimmt" (pension.assessedAt == asOf),
    match pension.earliestStart with
    | .found first => .check "Der Zahlungsabschnitt setzt erst mit der entstandenen gesetzlichen Rentenposition ein"
        (first ≤ period.startingAt)
    | .unknown => gap source "Rechtlich bestimmter Beginn dieser Rentenposition"
    | .disputed => fact source "Beginn der Rentenposition ist streitig" .disputed,
    match period.kind with
    | .money .. => period.determined pension.key pension.basis (some source)
    | .other .. => .bottom]

structure LiabilityLimitReview where
  loss : Loss
  liable : String
  currency : String
  assessedAt : Tick
  interval : String
  intervalStarts : Tick
  alreadyAllocatedFromThisLimit : Datum Nat := .unknown
  allRelevantAllocationsWereIncluded : Evidence := .unknown
  deriving Repr

def PensionPosition.moneyForPeriod (pension : PensionPosition) (period : Period) (life : LifeEvidence)
    (asOf : Tick) (balance : Option LiabilityLimitReview := none) (source : String := periodSource) : Datum Nat :=
  let available := period.moneyForWholePeriod pension.key (pension.cashPeriod period asOf source) life asOf (some source)
  match pension.limit with
  | none => available
  | some limit =>
    match balance,period.kind with
    | some review,.money currency _ =>
      if review.loss != limit.loss || review.liable != pension.key.debtor || review.currency != currency ||
          limit.maximum.1 != currency || review.assessedAt != asOf || review.interval != period.interval ||
          review.intervalStarts != period.startingAt then .unknown
      else if review.allRelevantAllocationsWereIncluded == .disputed then .disputed
      else if review.allRelevantAllocationsWereIncluded != .yes then .unknown
      else match available,limit.maximum.2,review.alreadyAllocatedFromThisLimit with
      | .found gross,.found ceiling,.found allocated =>
        if allocated > ceiling then .disputed else .found (min gross (ceiling - allocated))
      | .disputed,_,_ | _,.disputed,_ | _,_,.disputed => .disputed
      | _,_,_ => .unknown
    | _,_ => .unknown

structure SecurityReview where
  claim : AnnuityKey
  reviewedAt : Tick
  securityRequiredInTheCircumstances : Evidence := .unknown
  chosenKind : String := ""
  kindJustifiedInTheCircumstances : Evidence := .unknown
  amountRequired : Datum Nat := .unknown
  amountJustifiedInTheCircumstances : Evidence := .unknown
  deriving Repr

def SecurityReview.required (security : SecurityReview) (pension : PensionPosition) (asOf : Tick)
    (source : String := securitySource) : Guard :=
  if security.claim != pension.key || security.reviewedAt != asOf || pension.assessedAt != asOf then
    gap source "Erforderlichkeit der Sicherheitsleistung gerade für die konkrete Rentenposition"
  else .all [pension.basis,fact source "Die konkreten Umstände erfordern eine Sicherheitsleistung"
    security.securityRequiredInTheCircumstances]

def SecurityReview.specificSecurity (security : SecurityReview) (pension : PensionPosition) (asOf : Tick)
    (source : String := securitySource) : Guard :=
  .all [security.required pension asOf source,
    if security.chosenKind.isEmpty then gap source "Art der nach den Umständen erforderlichen Sicherheitsleistung"
    else fact source ("Rechtlich geeignete Sicherheitsleistung " ++ security.chosenKind) security.kindJustifiedInTheCircumstances,
    match security.amountRequired with
    | .found n => .all [.check "Bezifferter Betrag der Sicherheitsleistung ist positiv" (0 < n),
        fact source "Höhe der Sicherheitsleistung ist nach den konkreten Umständen gerechtfertigt"
          security.amountJustifiedInTheCircumstances]
    | .unknown => gap source "Rechtlich bewertete Höhe der Sicherheitsleistung"
    | .disputed => fact source "Die Höhe der Sicherheitsleistung ist streitig" .disputed]

structure CapitalReview where
  claim : AnnuityKey
  assessedAt : Tick
  importantReason : Evidence := .unknown
  deriving Repr

def CapitalReview.mayDemandInstead (capital : CapitalReview) (pension : PensionPosition) (asOf : Tick)
    (source : String := capitalSource) : Guard :=
  if capital.claim != pension.key || capital.assessedAt != asOf || pension.assessedAt != asOf then
    gap source "Wichtiger Grund für Kapitalabfindung gerade anstelle dieser Rentenposition"
  else .all [pension.basis,
    fact source "Ein wichtiger Grund für die Kapitalabfindung anstelle der Rente liegt vor" capital.importantReason]

structure OtherMaintenance where
  claim : AnnuityKey
  pledgedBy : String
  examinedAt : Tick
  owesSupportToThisPensionCreditor : Evidence := .unknown
  deriving Repr

def OtherMaintenance.coexists (maintenance : OtherMaintenance) (pension : PensionPosition) (asOf : Tick)
    (source : String := otherSupportSource) : Guard :=
  if maintenance.claim != pension.key || maintenance.examinedAt != asOf || pension.assessedAt != asOf then
    gap source "Rechtliche Unterhaltspflicht einer anderen Person gegenüber demselben Rentengläubiger"
  else .all [pension.basis,
    .check "Die andere unterhaltspflichtige Person ist konkret bezeichnet und vom Ersatzpflichtigen verschieden"
      (!maintenance.pledgedBy.isEmpty && maintenance.pledgedBy != pension.key.debtor && maintenance.pledgedBy != pension.key.creditor),
    fact source "Der anderen Person obliegt die konkrete Unterhaltsleistung an den Rentengläubiger"
      maintenance.owesSupportToThisPensionCreditor]

end GermanLegalLean.BGB.TortPersonalDamage
