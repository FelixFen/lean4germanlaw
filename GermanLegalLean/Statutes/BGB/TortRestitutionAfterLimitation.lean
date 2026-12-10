import GermanLegalLean.Statutes.BGB.TortPropertyDamage
import GermanLegalLean.Statutes.BGB.EnrichmentClaims

namespace GermanLegalLean.BGB.TortRestitutionAfterLimitation

open TortPropertyDamage (TortTakingGround)
open TortMultipleDebtors (Loss)
open EnrichmentClaims (Benefit BenefitKey)
open Obligations (Datum)
open PerformanceBreach (Occurrence)
open PaidBusinessManagement (chronology)
open SuretyAgreement (fact gap)

abbrev restitutionSource := "bgb.852.1.restitution_of_a_benefit_obtained_by_tort_survives_limitation_of_damages"
abbrev tenYearsSource := "bgb.852.2.ten_year_limitation_runs_from_accrual_of_the_restitution_claim"
abbrev thirtyYearsSource := "bgb.852.2.independent_thirty_year_limit_runs_from_the_tort_or_damage_trigger"
abbrev defenceSource := "bgb.853.1.performance_of_a_tortiously_acquired_claim_may_be_refused_after_limitation_of_its_removal"

structure TortGain where
  ground : TortTakingGround
  gained : Benefit
  gainObtainedThroughExactlyThisTort : Evidence := .unknown
  gainWasAtThisInjuredPersonsExpense : Evidence := .unknown
  deriving Repr

def TortGain.established (record : TortGain) (asOf : Tick) (source : String) : Guard :=
  let (position,act,linked) := record.ground.scope asOf
  .all [.check "Vorteil und Deliktsheft betreffen genau denselben Vorgang und dieselben Parteien"
      (record.gained.key.exchange == position.loss.incident && record.gained.key.claimant == position.loss.injured &&
        record.gained.key.recipient == position.debtor && position.assessedAt == asOf),
    position.responsibility,record.gained.acquired asOf source,
    act.observed asOf "Festgestellte Handlung, aus der der konkrete Vorteil erlangt wurde" [source],
    chronology source [act,record.gained.received,position.damage],
    .check "Der Vorteil wurde bei oder nach der schädigenden Handlung erworben"
      (act.atTime ≤ record.gained.received.atTime),
    fact source "Die Handlung ist gerade dem geprüften deliktischen Haftungsgrund zugeordnet" linked,
    fact source "Die ersatzpflichtige Person hat den bezeichneten Vorteil durch diese unerlaubte Handlung erlangt"
      record.gainObtainedThroughExactlyThisTort,
    fact source "Der Vorteil wurde auf Kosten gerade der bezeichneten verletzten Person erlangt"
      record.gainWasAtThisInjuredPersonsExpense]

structure DamageClaimLimitation where
  loss : Loss
  cause : String
  debtor : String
  assessedAt : Tick
  expiredForTheConcreteDamageClaim : Evidence := .unknown
  deriving Repr

def DamageClaimLimitation.applies (expiry : DamageClaimLimitation) (record : TortGain) (asOf : Tick) : Guard :=
  let (position,act,_) := record.ground.scope asOf
  if expiry.loss != position.loss || expiry.cause != act.name || expiry.debtor != position.debtor ||
      expiry.assessedAt != asOf then
    gap restitutionSource "Eintritt der Verjährung gerade für den konkret geprüften deliktischen Schadensersatzanspruch"
  else fact restitutionSource "Der Schadensersatzanspruch aus der konkreten unerlaubten Handlung ist verjährt"
    expiry.expiredForTheConcreteDamageClaim

inductive LimitationTrigger where
  | accrual (record : Occurrence) (thisClaimAccrued : Evidence)
  | wrong
  | otherDamageTrigger (record : Occurrence) (causedThisExactDamage : Evidence)
  deriving Repr

structure RestitutionDeadline where
  benefit : BenefitKey
  trigger : LimitationTrigger
  firstBarredAt : Datum Tick
  legallyDeterminedForThisTrigger : Evidence := .unknown
  deriving Repr

def RestitutionDeadline.expired (deadline : RestitutionDeadline) (record : TortGain) (asOf : Tick)
    (tenYears : Bool) : Guard :=
  let source := if tenYears then tenYearsSource else thirtyYearsSource
  let (_,act,_) := record.ground.scope asOf
  if deadline.benefit != record.gained.key then gap source "Verjährungsbeginn gerade des Herausgabeanspruchs für diesen Vorteil"
  else
    let start := match deadline.trigger with
      | .accrual start _ | .otherDamageTrigger start _ => start
      | .wrong => act
    let validated := Guard.all [start.observed asOf "Belegter Ausgangszeitpunkt der konkreten gesetzlichen Verjährungsfrist" [source],
      chronology source [act,start,record.gained.received],
      match tenYears,deadline.trigger with
      | true,.accrual _ qualifies =>
        .all [.check "Die Entstehung dieses Herausgabeanspruchs liegt bei oder nach dem Erlangen des Vorteils"
            (record.gained.received.atTime ≤ start.atTime),
          fact source "Der konkrete Herausgabeanspruch ist zu diesem Zeitpunkt entstanden" qualifies]
      | false,.wrong => .top
      | false,.otherDamageTrigger _ qualifies =>
        fact source "Das bezeichnete weitere Ereignis ist gerade für diesen Schaden maßgeblich" qualifies
      | _,_ => gap source "Für die Länge der Frist rechtlich zulässiger Beginn",
      fact source "Die Fristgrenze ist für diesen Rechtsgrund, Zeitraum und Ausgangszeitpunkt rechtlich bestimmt"
        deadline.legallyDeterminedForThisTrigger]
    if validated.gaps.any (·.evidence == .disputed) then
      fact source "Der Ausgangspunkt oder die rechtliche Bestimmung der konkreten Verjährungsfrist ist streitig" .disputed
    else if !validated.established then
      gap source "Belegter Ausgangspunkt und rechtlich gültig bestimmte Frist für den konkreten Herausgabeanspruch"
    else match deadline.firstBarredAt with
    | .found boundary =>
      if start.atTime < boundary then
        .all [validated,.check s!"Der erste Zeitpunkt der Verjährung t={boundary} ist erreicht" (boundary ≤ asOf)]
      else fact source "Die behauptete Fristgrenze liegt vor oder beim maßgeblichen Ausgangsereignis" .disputed
    | .unknown => gap source "Genaues rechtlich bestimmtes Fristende für diesen Herausgabeanspruch"
    | .disputed => fact source "Der erste Zeitpunkt der Verjährung des Herausgabeanspruchs ist streitig" .disputed

structure SurvivingRestitution where
  gain : TortGain
  damageLimitation : DamageClaimLimitation
  ordinaryPeriod : RestitutionDeadline
  absolutePeriod : RestitutionDeadline
  deriving Repr

def SurvivingRestitution.afterDamageLimitation (record : SurvivingRestitution) (asOf : Tick) : Guard :=
  .all [record.gain.established asOf restitutionSource,record.damageLimitation.applies record.gain asOf]

def SurvivingRestitution.current (record : SurvivingRestitution) (asOf : Tick) : Guard :=
  .all [record.afterDamageLimitation asOf,
    .deny (.any [record.ordinaryPeriod.expired record.gain asOf true,record.absolutePeriod.expired record.gain asOf false])]

inductive AcquirerConduct where
  | actedPersonally
  | legallyParticipated (actor : String) (tortEvent : Occurrence) (qualifiesForThisTort : Evidence)
  | unknown | disputed
  deriving Repr

structure AcquiredDemand where
  gain : TortGain
  demand : String
  creditor : String
  debtor : String
  legalPositionIsThisDemandAgainstInjuredPerson : Evidence := .unknown
  rightToRemovalOfThisDemandArisesFromThisTort : Evidence := .unknown
  acquirerConduct : AcquirerConduct := .unknown
  deriving Repr

def AcquiredDemand.established (claim : AcquiredDemand) (asOf : Tick) : Guard :=
  let (position,act,_) := claim.gain.ground.scope asOf
  .all [claim.gain.established asOf defenceSource,
    .check "Konkrete Forderung, Anspruchsgegner und Forderungsinhaber sind der erlangten Rechtsposition zugeordnet"
      (!claim.demand.isEmpty && claim.demand == claim.gain.gained.key.subject &&
        claim.debtor == claim.gain.gained.key.claimant && claim.creditor == claim.gain.gained.key.recipient),
    match claim.gain.gained.kind with
    | .legalPosition => .top
    | _ => .bottom,
    fact defenceSource "Das durch die unerlaubte Handlung Erlangte ist gerade diese Forderung gegen den Verletzten"
      claim.legalPositionIsThisDemandAgainstInjuredPerson,
    match claim.acquirerConduct with
    | .actedPersonally =>
      .check "Gerade der jetzige Forderungsinhaber hat die unerlaubte Handlung selbst begangen"
        (claim.creditor == position.harmCausedBy)
    | .legallyParticipated actor event proven =>
      .all [.check "Die Teilnahme des Forderungsinhabers gehört genau zur geprüften unerlaubten Handlung"
          (actor == claim.creditor && event.name == act.name),
        event.observed asOf "Konkret nachgewiesene Teilnahme am deliktischen Vorgang" [defenceSource],
        chronology defenceSource [act,event],
        fact defenceSource "Der Erwerber hat diese unerlaubte Handlung nach der konkreten Teilnahmeeinordnung begangen" proven]
    | .unknown => gap defenceSource "Täterschaft oder qualifizierte Teilnahme gerade des Forderungserwerbers"
    | .disputed => fact defenceSource "Täterschaft oder Teilnahme des Erwerbers ist streitig" .disputed]

def AcquiredDemand.mayWithhold (claim : AcquiredDemand) (asOf : Tick) : Guard :=
  claim.established asOf

structure RemovalLimitation where
  demand : String
  beneficiary : String
  defendant : String
  assessedAt : Tick
  rightToRemovalOfThisDemandIsTimeBarred : Evidence := .unknown
  deriving Repr

def RemovalLimitation.applies (expiry : RemovalLimitation) (claim : AcquiredDemand) (asOf : Tick) : Guard :=
  if expiry.demand != claim.demand || expiry.beneficiary != claim.debtor || expiry.defendant != claim.creditor ||
      expiry.assessedAt != asOf then
    gap defenceSource "Verjährung des Aufhebungsanspruchs gerade zu dieser Forderung und diesen Beteiligten"
  else fact defenceSource "Der konkret bezeichnete Anspruch auf Aufhebung dieser Forderung ist verjährt"
    expiry.rightToRemovalOfThisDemandIsTimeBarred

def AcquiredDemand.mayWithholdDespiteLimitation (claim : AcquiredDemand) (expiry : RemovalLimitation)
    (asOf : Tick) : Guard :=
  .all [claim.mayWithhold asOf,
    fact defenceSource "Der verletzten Person stand die Aufhebung der so erlangten Forderung dem Grunde nach zu"
      claim.rightToRemovalOfThisDemandArisesFromThisTort,
    expiry.applies claim asOf]

end GermanLegalLean.BGB.TortRestitutionAfterLimitation
