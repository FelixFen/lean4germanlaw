import GermanLegalLean.Statutes.BGB.TortMultipleDebtors
import GermanLegalLean.Statutes.BGB.CaseEvidence
import GermanLegalLean.Statutes.BGB.OwnershipExpenseClaims

namespace GermanLegalLean.BGB.TortPropertyDamage

open TortMultipleDebtors (LiabilityPosition Loss)
open TortSpecialGrounds (TortGround)
open TortAccountability (Accountability)
open PerformanceBreach (Occurrence)
open Obligations (Datum)
open PaidBusinessManagement (chronology ordered)
open SuretyAgreement (fact gap)

abbrev incidentalSource := "bgb.848.1.business_of_returning_a_tortiously_taken_thing_also_covers_accidental_loss_or_deterioration"
abbrev sameOutcomeSource := "bgb.848.1.no_additional_liability_if_the_same_outcome_would_have_occurred_without_the_taking"
abbrev interestSource := "bgb.849.1.interest_on_the_value_or_loss_of_value_runs_from_the_valuation_date"
abbrev expensesSource := "bgb.850.1.rights_for_expenses_on_the_tortiously_taken_thing_apply_against_the_injured_party"
abbrev paymentSource := "bgb.851.1.payment_to_possessor_at_the_time_of_deprivation_or_damage_can_discharge_the_claim"
abbrev otherRightSource := "bgb.851.1.known_or_grossly_negligently_unknown_third_party_right_prevents_discharge"

structure ThingKey where
  loss : Loss
  thing : String
  relevantAct : String
  debtor : String
  deriving BEq, Repr

inductive TortTakingGround where
  | ordinary (ground : TortGround) (accountability : Accountability)
  | independentlyAssessed (position : LiabilityPosition) (legallyAssociatedAct : Occurrence) (connection : Evidence)
  deriving Repr

def TortTakingGround.scope (ground : TortTakingGround) (asOf : Tick) : LiabilityPosition × Occurrence × Evidence :=
  match ground with
  | .ordinary tort capacity => (.ordinary tort capacity asOf,tort.harm.conduct,.yes)
  | .independentlyAssessed position act connection => (position,act,connection)

structure TakenThing where
  key : ThingKey
  taking : Occurrence
  ground : TortTakingGround
  takingWasTortiousAndConcernedThisThing : Evidence := .unknown
  deriving Repr

def TakenThing.established (record : TakenThing) (asOf : Tick) (source : String) : Guard :=
  let (underlying,act,connection) := record.ground.scope asOf
  .all [.check "Die Haftung betrifft die konkrete Sache, Entziehung und Ersatzpflicht"
      (record.key.loss == underlying.loss && record.key.relevantAct == record.taking.name &&
        record.taking.name == act.name && record.key.debtor == underlying.debtor && underlying.assessedAt == asOf &&
        !record.key.thing.isEmpty),
    underlying.responsibility,
    record.taking.observed asOf "Festgestellte Entziehung der bezeichneten Sache" [source],
    act.observed asOf "Festgestellte haftungsbegründende Handlung" [source],
    chronology source [record.taking,act,underlying.damage],
    fact source "Die Handlung ist dem konkret geprüften Haftungsgrund zugeordnet" connection,
    fact source "Die konkret geprüfte Sache wurde der früheren Person durch die gegebene unerlaubte Handlung entzogen"
      record.takingWasTortiousAndConcernedThisThing]

inductive AccidentalOutcome where
  | destruction
  | otherImpossibility (reason : String)
  | deterioration
  deriving Repr

def AccidentalOutcome.description : AccidentalOutcome → String
  | .destruction => "Untergang der Sache"
  | .otherImpossibility reason => "Anderweitige Unmöglichkeit der Herausgabe " ++ reason
  | .deterioration => "Verschlechterung der Sache"

structure ReturnExposure where
  thing : ThingKey
  incident : Occurrence
  outcome : AccidentalOutcome
  returnWasOwedWhenAccidentOccurred : Evidence := .unknown
  happenedAfterTakingAtEqualMark : Evidence := .unknown
  outcomeWasAccidental : Evidence := .unknown
  causingThisExactLegalOutcome : Evidence := .unknown
  wouldHaveOccurredEvenWithoutTaking : Evidence := .unknown
  deriving Repr

def ReturnExposure.basis (record : ReturnExposure) (taking : TakenThing) (asOf : Tick) : Guard :=
  if record.thing != taking.key then gap incidentalSource "Zufallsereignis und Rückgabepflicht für genau die entzogene Sache"
  else .all [taking.established asOf incidentalSource,
    record.incident.observed asOf record.outcome.description [incidentalSource],
    chronology incidentalSource [taking.taking,record.incident,(taking.ground.scope asOf).1.damage],
    ordered incidentalSource "Das konkrete Zufallsereignis folgte auf die Entziehung"
      taking.taking record.incident record.happenedAfterTakingAtEqualMark,
    fact incidentalSource "Die Sache war im Zeitpunkt des Zufallsereignisses aus der Entziehung herauszugeben"
      record.returnWasOwedWhenAccidentOccurred,
    match record.outcome with
    | .otherImpossibility reason => .check "Der konkrete andere Grund der Unmöglichkeit ist bestimmt" !reason.isEmpty
    | _ => .top,
    fact incidentalSource "Die konkrete schädigende Veränderung war zufällig" record.outcomeWasAccidental,
    fact incidentalSource ("Das Zufallsereignis verursachte genau diese Folge " ++ record.outcome.description)
      record.causingThisExactLegalOutcome]

def ReturnExposure.sameWithoutTaking (record : ReturnExposure) (taking : TakenThing) (asOf : Tick) : Guard :=
  .all [record.basis taking asOf,fact sameOutcomeSource
    "Dieselbe Folge wäre auch ohne die Entziehung der geprüften Sache eingetreten" record.wouldHaveOccurredEvenWithoutTaking]

def ReturnExposure.compensation (record : ReturnExposure) (taking : TakenThing) (asOf : Tick) : Guard :=
  .all [record.basis taking asOf,.deny (record.sameWithoutTaking taking asOf)]

inductive ValueDebtKind where | valueOfTakenThing | lossOfValueOfDamagedThing
  deriving Repr

structure ValueDebt where
  thing : ThingKey
  kind : ValueDebtKind
  underlying : LiabilityPosition
  moneyMeasured : Datum Nat
  currency : String
  valuationDate : Datum Tick
  genuineValueCompensationWasAssessed : Evidence := .unknown
  valuationIsLegallyBasedOnThisDate : Evidence := .unknown
  deriving Repr

def ValueDebt.principalBasis (claim : ValueDebt) (asOf : Tick) (source : String) : Guard :=
  .all [.check "Der Wertersatz betrifft eine konkrete Sache und den dazu geprüften deliktischen Haftungsgrund"
      (claim.underlying.loss == claim.thing.loss && claim.underlying.debtor == claim.thing.debtor &&
        claim.underlying.assessedAt == asOf && !claim.thing.thing.isEmpty && !claim.currency.isEmpty),
    claim.underlying.responsibility,
    fact source (match claim.kind with
      | .valueOfTakenThing => "Ersatz des Sachwerts gerade wegen Entziehung"
      | .lossOfValueOfDamagedThing => "Ersatz der Wertminderung gerade wegen Beschädigung")
      claim.genuineValueCompensationWasAssessed]

def ValueDebt.principal (claim : ValueDebt) (asOf : Tick) (source : String) : Guard :=
  .all [claim.principalBasis asOf source,
    match claim.moneyMeasured with
    | .found n => .check "Der konkrete zu verzinsende Betrag ist positiv" (0 < n)
    | .unknown => gap source "Nachgewiesener Wert oder nachgewiesene Wertminderung"
    | .disputed => fact source "Maßgeblicher Ersatzbetrag ist streitig" .disputed]

private def boundedMoney (amount : Datum Nat) (currency : String) (maximum : Option (String × Datum Nat)) : Datum Nat :=
  match maximum with
  | none => amount
  | some (unit,ceiling) =>
    if unit != currency then .unknown
    else match amount,ceiling with
    | .found measured,.found limit => .found (min measured limit)
    | .disputed,_ | _,.disputed => .disputed
    | _,.found 0 => .found 0
    | _,_ => .unknown

def ValueDebt.interestBasis (claim : ValueDebt) (asOf : Tick) : Guard :=
  .all [claim.principalBasis asOf interestSource,
    match boundedMoney claim.moneyMeasured claim.currency claim.underlying.maximum with
    | .found value => .check "Ein bekannter zu ersetzender Betrag ist positiv" (0 < value)
    | .unknown => .top
    | .disputed => fact interestSource "Der für die Zinsen maßgebliche Grundbetrag ist streitig" .disputed,
    fact interestSource "Die Wertermittlung ist rechtlich auf den ausgewiesenen Stichtag bezogen"
      claim.valuationIsLegallyBasedOnThisDate,
    match claim.valuationDate with
    | .found t => .check "Der Bewertungsstichtag hat den Prüfzeitpunkt erreicht" (t ≤ asOf)
    | .unknown => gap interestSource "Rechtlich maßgeblicher Stichtag der Wertbestimmung"
    | .disputed => fact interestSource "Maßgeblicher Zeitpunkt der Wertbestimmung ist streitig" .disputed]

def ValueDebt.interestBegins (claim : ValueDebt) (asOf : Tick) : Datum Tick :=
  if (claim.interestBasis asOf).established then claim.valuationDate else .unknown

def ValueDebt.payablePrincipal (claim : ValueDebt) (asOf : Tick) (source : String) : Datum Nat :=
  if !(claim.principal asOf source).established then .unknown
  else boundedMoney claim.moneyMeasured claim.currency claim.underlying.maximum

def ValueDebt.interestPrincipal (claim : ValueDebt) (asOf : Tick) : Datum Nat :=
  if (claim.interestBasis asOf).established then claim.payablePrincipal asOf interestSource else .unknown

def ValueDebt.statutoryRate (claim : ValueDebt) (asOf : Tick) (differentRateIsDetermined : Evidence) : Guard :=
  let obligation : Obligations.Obligation :=
    ⟨claim.thing.loss.position,⟨claim.thing.loss.injured,claim.thing.debtor⟩,
      if (claim.principalBasis asOf interestSource).established then .yes else .unknown⟩
  .all [claim.interestBasis asOf,
    (Obligations.defaultInterestRule ⟨obligation,.yes,differentRateIsDetermined⟩).guard]

inductive ExpenseReviewKind where
  | reimbursement (dossier : OwnershipExpenseClaims.Dossier)
  | removal (installation : OwnershipExpenseClaims.Removal)
  | procedure (dossier : OwnershipExpenseClaims.Dossier) (review : OwnershipExpenseClaims.Procedure)
  | realization (dossier : OwnershipExpenseClaims.Dossier) (review : OwnershipExpenseClaims.Realization)
  deriving Repr

def ExpenseReviewKind.rules (kind : ExpenseReviewKind) (context : OwnershipExpenseClaims.Context) : List (Branch String) :=
  match kind with
  | .reimbursement case => OwnershipExpenseClaims.expenseRules context case
  | .removal case => OwnershipExpenseClaims.removalRules context case
  | .procedure case review => OwnershipExpenseClaims.procedureRules context case review
  | .realization case review => OwnershipExpenseClaims.realizationRules context case review

structure TortExpense where
  key : ThingKey
  spent : Occurrence
  wasObligedToReturnWhenMakingTheExpense : Evidence := .unknown
  madeTheSpecificExpenseOnThisThing : Evidence := .unknown
  concernsPreciselyTheReviewedPossessorsRights : Evidence := .unknown
  deriving Repr

def TortExpense.basis (review : TortExpense) (taking : TakenThing) (asOf : Tick) : Guard :=
  if review.key != taking.key then gap expensesSource "Geltend gemachte Verwendung an derselben entzogenen Sache"
  else .all [taking.established asOf expensesSource,
    review.spent.observed asOf "Festgestellte konkrete Verwendung an der Sache" [expensesSource],
    chronology expensesSource [taking.taking,review.spent],
    .check "Die Verwendung geschah bei oder nach der Entziehung" (taking.taking.atTime ≤ review.spent.atTime),
    fact expensesSource "Die konkret ausgegebene Person war bei der Verwendung zur Herausgabe an den Verletzten verpflichtet"
      review.wasObligedToReturnWhenMakingTheExpense,
    fact expensesSource "Die konkret geprüfte Ausgabe war eine Verwendung auf diese Sache"
      review.madeTheSpecificExpenseOnThisThing,
    fact expensesSource "Die geprüften Besitzerrechte beziehen sich gerade auf die konkrete Verwendung"
      review.concernsPreciselyTheReviewedPossessorsRights]

def TortExpense.ownerReview (review : TortExpense) (taking : TakenThing) (context : OwnershipExpenseClaims.Context)
    (rights : ExpenseReviewKind) (asOf : Tick) : List (Branch String) :=
  let bound := Guard.all [review.basis taking asOf,
    .check "Besitzer, Verletzter in Eigentümerstellung, konkret betroffene Sache und Bewertungszeitpunkt stimmen überein"
      (context.thing.id == review.key.thing && context.claimant == review.key.debtor &&
        context.owner == review.key.loss.injured && context.asOf.tick? == some asOf),
    match rights with
    | .reimbursement file | .procedure file _ | .realization file _ =>
      .check "Der Leistungsbeleg in der Besitzerakte ist dieselbe konkrete Verwendung"
        (file.expense.incurred.id == review.spent.name &&
          (file.expense.incurred.event.when?.bind AvoidanceGrounds.Moment.tick?) == some review.spent.atTime)
    | .removal file =>
      .check "Die konkret aufgewendete Einbringung betrifft dieselbe Sache und Zeit"
        (file.principalThing == review.key.thing &&
          (file.installed.when?.bind AvoidanceGrounds.Moment.tick?) == some review.spent.atTime)]
  (rights.rules context).map (fun branch =>
    {branch with sources := expensesSource :: branch.sources, guard := .all [bound,branch.guard]})

structure CorrespondingExpenseRight where
  key : ThingKey
  spendingEvent : String
  reviewedAt : Tick
  right : String
  wouldApplyToAPossessorAgainstAnOwner : Evidence := .unknown
  extendsToThisParticularInjuredParty : Evidence := .unknown
  deriving Repr

def TortExpense.correspondingRight (review : TortExpense) (taking : TakenThing) (right : CorrespondingExpenseRight)
    (asOf : Tick) : Guard :=
  if right.key != review.key || right.spendingEvent != review.spent.name || right.reviewedAt != asOf then
    gap expensesSource "Entsprechendes Recht zur konkreten Verwendung gerade gegenüber dieser verletzten Person"
  else .all [review.basis taking asOf,
    .check "Das konkrete Verwendungsrecht des Besitzers ist bezeichnet" !right.right.isEmpty,
    fact expensesSource "Ein entsprechendes Recht bestünde für den Besitzer gegenüber dem Eigentümer"
      right.wouldApplyToAPossessorAgainstAnOwner,
    fact expensesSource "Dieses Verwendungsrecht kann gegenüber der konkret verletzten Person ausgeübt werden"
      right.extendsToThisParticularInjuredParty]

structure PossessionAtLoss where
  thing : ThingKey
  possessor : String
  relevantAct : Occurrence
  movable : Evidence := .unknown
  possessedAtEntitlementEvent : Evidence := .unknown
  deriving Repr

structure ReplacementPayment where
  thing : ThingKey
  payment : Occurrence
  payee : String
  payer : String
  amount : Nat
  currency : String
  actuallyPaidForThisReplacementClaim : Evidence := .unknown
  deriving Repr

inductive ReplacementReason where | deprivation | damage
  deriving Repr

structure ReplacementDebt where
  thing : ThingKey
  basis : TortTakingGround
  reason : ReplacementReason
  amount : Datum Nat
  currency : String
  damagesOwedForThisExactDeprivationOrDamage : Evidence := .unknown
  deriving Repr

def ReplacementDebt.applies (claim : ReplacementDebt) (asOf : Tick) : Guard :=
  let (position,act,connection) := claim.basis.scope asOf
  .all [.check "Die konkret geprüfte Ersatzpflicht gehört zum Sachschaden und haftungsbegründenden Vorgang"
      (claim.thing.loss == position.loss && claim.thing.debtor == position.debtor &&
        claim.thing.relevantAct == act.name && position.assessedAt == asOf &&
        !claim.thing.thing.isEmpty && !claim.currency.isEmpty),
    position.responsibility,
    act.observed asOf "Konkret zugeordnete Entziehung oder Beschädigung" [paymentSource],
    fact paymentSource "Die Entziehung oder Beschädigung stammt aus dem geprüften Haftungsgrund" connection,
    fact paymentSource (match claim.reason with
      | .deprivation => "Ersatzpflicht wegen Entziehung der bezeichneten Sache"
      | .damage => "Ersatzpflicht wegen Beschädigung der bezeichneten Sache")
      claim.damagesOwedForThisExactDeprivationOrDamage,
    match boundedMoney claim.amount claim.currency position.maximum with
    | .found n => .check "Der bekannte Ersatzbetrag ist positiv" (0 < n)
    | .unknown => .top
    | .disputed => fact paymentSource "Höhe der konkreten Ersatzpflicht ist streitig" .disputed]

structure ThirdPartyRight where
  thing : ThingKey
  paymentId : String
  assessedAtDeprivationOrDamage : Tick
  holder : String
  right : String
  existedForTheConcreteThing : Evidence := .unknown
  payerKnewAtPayment : Evidence := .unknown
  payerUnawareBecauseOfGrossNegligence : Evidence := .unknown
  deriving Repr

def ThirdPartyRight.impedes (right : ThirdPartyRight) (payment : ReplacementPayment) (recipient : PossessionAtLoss) : Guard :=
  if right.thing != payment.thing || right.paymentId != payment.payment.name ||
      right.assessedAtDeprivationOrDamage != recipient.relevantAct.atTime then
    gap otherRightSource "Drittrecht an der betroffenen Sache und Kenntnis gerade bei der geprüften Ersatzleistung"
  else .all [
    .check "Das betreffende Recht steht einer vom Leistungsempfänger verschiedenen Person zu"
      (!right.holder.isEmpty && right.holder != recipient.possessor && !right.right.isEmpty),
    fact otherRightSource "Eigentum oder ein anderes Recht des Dritten an der beweglichen Sache ist im Zeitpunkt der Entziehung oder Beschädigung belegt"
      right.existedForTheConcreteThing,
    .any [fact otherRightSource "Der Leistende kannte dieses Drittrecht bei der Ersatzleistung" right.payerKnewAtPayment,
      fact otherRightSource "Die Unkenntnis dieses Drittrechts beruhte auf grober Fahrlässigkeit"
        right.payerUnawareBecauseOfGrossNegligence]]

private def ThirdPartyRight.merge (first second : ThirdPartyRight) : ThirdPartyRight :=
  {first with
    existedForTheConcreteThing := CaseEvidence.merge first.existedForTheConcreteThing second.existedForTheConcreteThing
    payerKnewAtPayment := CaseEvidence.merge first.payerKnewAtPayment second.payerKnewAtPayment
    payerUnawareBecauseOfGrossNegligence := CaseEvidence.merge first.payerUnawareBecauseOfGrossNegligence
      second.payerUnawareBecauseOfGrossNegligence}

structure ReplacementAssessment where
  debt : ReplacementDebt
  former : PossessionAtLoss
  payment : ReplacementPayment
  rights : List ThirdPartyRight
  allRelevantThirdPartyRightsExamined : Evidence := .unknown
  deriving Repr

def ReplacementAssessment.paymentToFormerPossessor (record : ReplacementAssessment) (asOf : Tick) : Guard :=
  let payment := record.payment
  let debtor := record.debt.thing.debtor
  let actualAct := (record.debt.basis.scope asOf).2.1
  .all [record.debt.applies asOf,
    .check "Leistender und Empfänger sind mit dem konkreten Ersatzanspruch und der zeitlich richtigen Besitzposition verknüpft"
      (payment.thing == record.debt.thing && record.former.thing == payment.thing &&
        payment.payer == debtor && payment.payee == record.former.possessor && payment.payee != debtor &&
        !payment.payee.isEmpty && record.former.relevantAct.name == payment.thing.relevantAct),
    record.former.relevantAct.observed asOf "Festgestellte Entziehung oder Beschädigung" [paymentSource],
    payment.payment.observed asOf "Tatsächliche Ersatzleistung an den vormals besitzenden Empfänger" [paymentSource],
    chronology paymentSource [actualAct,record.former.relevantAct,payment.payment],
    .check "Der Leistungsvorgang war nach Entziehung oder Beschädigung und betrifft dieselbe Währung"
      (record.former.relevantAct.atTime ≤ payment.payment.atTime && payment.currency == record.debt.currency &&
        0 < payment.amount && payment.payment.name != record.former.relevantAct.name),
    fact paymentSource "Die betroffene Sache ist beweglich" record.former.movable,
    fact paymentSource "Der Empfänger besaß die Sache zum Zeitpunkt ihrer Entziehung oder Beschädigung"
      record.former.possessedAtEntitlementEvent,
    fact paymentSource "Die tatsächliche Leistung war auf genau diesen Ersatzanspruch bezogen"
      payment.actuallyPaidForThisReplacementClaim]

def ReplacementAssessment.thirdPartyException (record : ReplacementAssessment) : Guard :=
  let relevant := record.rights.filter (fun item => item.thing == record.payment.thing &&
    item.paymentId == record.payment.payment.name && item.assessedAtDeprivationOrDamage == record.former.relevantAct.atTime)
  let positions := relevant.map fun first =>
    let merged := relevant.foldl (fun combined second =>
      if second.right == first.right && second.holder == first.holder &&
          second.assessedAtDeprivationOrDamage == first.assessedAtDeprivationOrDamage then combined.merge second
      else combined) first
    merged.impedes record.payment record.former
  .any (positions ++
    [fact otherRightSource "Ein weiteres ungeprüftes Drittrecht könnte den Eintritt der Befreiung ausschließen"
      (absentEvidence record.allRelevantThirdPartyRightsExamined)])

def ReplacementAssessment.discharges (record : ReplacementAssessment) (asOf : Tick) : Guard :=
  .all [record.paymentToFormerPossessor asOf,.deny record.thirdPartyException]

def ReplacementAssessment.dischargeAmount (record : ReplacementAssessment) (asOf : Tick) : Datum Nat :=
  if !(record.discharges asOf).established then .unknown
  else match boundedMoney record.debt.amount record.debt.currency (record.debt.basis.scope asOf).1.maximum with
  | .found total => .found (min total record.payment.amount)
  | other => other

end GermanLegalLean.BGB.TortPropertyDamage
