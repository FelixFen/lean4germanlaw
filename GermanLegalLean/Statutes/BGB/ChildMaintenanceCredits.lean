import GermanLegalLean.Statutes.BGB.MaintenancePerformance

namespace GermanLegalLean.BGB.ChildMaintenanceCredits

open RelativeSupport (AtClaim Review AgeEvidence Kinship Measured)
open FamilySupport (fact gap)
open Obligations (Datum)
open Std.Internal (Rat mkRat)

abbrev benefitSource := "bgb.1612b.1.1.child-benefit-covers-cash-need"
abbrev halfSource := "bgb.1612b.1.1.1.half-if-parent-discharges-liability-by-care"
abbrev fullSource := "bgb.1612b.1.1.2.full-in-all-other-cases"
abbrev deductionSource := "bgb.1612b.1.2.cash-need-reduced-by-the-covered-amount"
abbrev siblingSource := "bgb.1612b.2.1.no-deduction-for-increase-due-to-non-joint-child"
abbrev replacementSource := "bgb.1612c.0.1.recurring-child-benefit-credited-only-to-the-extent-it-excludes-child-benefit"

structure CareCase where
  context : AtClaim
  caregiver : String
  family : Kinship
  minor : AgeEvidence
  actuallyFulfilsThisParentsDutyThroughCareUnder1606 : Evidence := .unknown
  deriving Repr

def CareCase.qualifies (c : CareCase) (r : Review) : Guard :=
  if !c.context.matches r then gap halfSource "Betreuungsbefund betrifft genau den konkret geprüften Bedarf und Zeitpunkt"
  else
    let ownClaim := {r with key.debtor := c.caregiver}
    .all [c.family.parentDebtor ownClaim halfSource,c.minor.minor r halfSource,
      fact halfSource "Der bezeichnete Elternteil erfüllt für genau dieses minderjährige Kind seine Unterhaltspflicht durch Betreuung nach § 1606 Abs. 3 Satz 2"
        c.actuallyFulfilsThisParentsDutyThroughCareUnder1606]

inductive Allocation where
  | byCare (care : CareCase)
  | allOtherCases (plausiblyCompleteNoParentDischargesThisWay : Evidence)
  | unknown | disputed
  deriving Repr

def Allocation.withRatio (a : Allocation) (r : Review) (next : Rat → Guard) : Guard :=
  match a with
  | .byCare c =>
    let qualified := c.qualifies r
    if qualified.established then .all [qualified,next (1 / 2)] else qualified
  | .allOtherCases e =>
    let qualified := fact fullSource "Die konkret geprüften Voraussetzungen der hälftigen Anwendung treffen hier auf keinen Elternteil zu" e
    if qualified.established then .all [qualified,next 1] else qualified
  | .unknown => gap benefitSource "Maßgeblicher Betreuungsbefund entscheidet zwischen hälftiger und voller Verwendung"
  | .disputed => fact benefitSource "Maßgeblicher Betreuungsbefund ist streitig" .disputed

inductive NonJointChildIncrease where
  | none (examination : String) (noSeparateIncreaseForANonJointChild : Evidence)
  | identified (child : String) (determination : String) (increaseCents : Nat)
      (theIncreaseInThisBenefitIsDueToThisPreciselyIdentifiedNonJointChild : Evidence)
  | unknown | disputed
  deriving Repr

inductive BenefitCategory where
  | statutoryKindergeld | otherChildBenefit (programme : String)
  | unknown | disputed
  deriving Repr

structure BenefitPosition where
  context : AtClaim
  id : String
  forChild : String
  legallyAssignedAsBenefitForThisChildForThisPeriod : Evidence := .unknown
  totalCents : Nat
  increase : NonJointChildIncrease
  legalCategory : BenefitCategory
  deriving Repr

def BenefitPosition.bound (b : BenefitPosition) (r : Review) (source : String) : Guard :=
  if !b.context.matches r then gap source "Leistungsakte gehört genau zum geprüften Kind und Barbedarf des beurteilten Zeitraums"
  else .all [r.bound source,
    .check "Der Leistungsbescheid bezeichnet das betroffene Kind und die konkret zugeordnete Leistung"
      (b.forChild == r.key.creditor && !b.id.isEmpty),
    fact source "Dieser konkret zugeordnete Betrag steht als rechtlich relevante Leistung für dieses Kind im beurteilten Zeitraum fest"
      b.legallyAssignedAsBenefitForThisChildForThisPeriod]

def BenefitPosition.withCountableAmount (b : BenefitPosition) (r : Review) (source : String) (next : Nat → Guard) : Guard :=
  let base := b.bound r source
  if !base.established then base
  else match b.increase with
    | .none id confirmation =>
      let confirmed := Guard.all [.check "Prüfung der nachrangigen Erhöhung hat eine bezeichnete nachvollziehbare Grundlage" !id.isEmpty,
        fact siblingSource "Der bezeichnete Betrag enthält keine Erhöhung wegen eines nicht gemeinschaftlichen Kindes" confirmation]
      if confirmed.established then .all [base,confirmed,next b.totalCents] else confirmed
    | .identified child determination increment e =>
      let confirmed := Guard.all [
        .check "Der gesondert berücksichtigte Erhöhungsbetrag und das andere Kind sind identifiziert"
          (!child.isEmpty && child != b.forChild && !determination.isEmpty),
        fact siblingSource "Gerade dieser Teilbetrag beruht auf der Berücksichtigung des konkret anderen nicht gemeinschaftlichen Kindes" e,
        if increment > b.totalCents then
          fact siblingSource "Der belegt angegebene Erhöhungsbetrag übersteigt den Gesamtbetrag derselben Leistung" .disputed
        else .top]
      if confirmed.established then .all [base,confirmed,next (b.totalCents - increment)] else confirmed
    | .unknown => gap siblingSource "Geprüfter Erhöhungsanteil wegen eines nicht gemeinschaftlichen Kindes"
    | .disputed => fact siblingSource "Erhöhung der konkret zugeordneten Leistung wegen eines nicht gemeinschaftlichen Kindes ist streitig" .disputed

structure ReplacementCase where
  benefit : BenefitPosition
  legalExclusionReference : String
  recurringAndRelatedToThisChild : Evidence := .unknown
  exactlyThisPartOfPaymentLegallyExcludesKindergeld : Evidence := .unknown
  qualifiedPartCents : Nat
  clearingAlreadyExcludesNonJointIncreaseInThisExactPart : Evidence := .unknown
  deriving Repr

def ReplacementCase.withExcludedPart (x : ReplacementCase) (r : Review) (next : Nat → Guard) : Guard :=
  let base := Guard.all [
    x.benefit.bound r replacementSource,
    .check "Genau der in Betracht kommende Ausschluss des Kindergeldanspruchs ist rechtlich bezeichnet" !x.legalExclusionReference.isEmpty,
    (match x.benefit.legalCategory with
     | .statutoryKindergeld => .check "Die konkret bezeichnete Leistung ist eine andere kindbezogene Leistung" false
     | .otherChildBenefit programme => .check "Die Rechtsgrundlage der anderen Leistung ist identifiziert" !programme.isEmpty
     | .unknown => gap replacementSource "Die Art der konkret beurteilten kindbezogenen Leistung ist noch offen"
     | .disputed => fact replacementSource "Die Art der konkret beurteilten kindbezogenen Leistung ist streitig" .disputed),
    fact replacementSource "Die konkret beurteilte Leistung ist regelmäßig wiederkehrend und auf dieses Kind bezogen"
      x.recurringAndRelatedToThisChild,
    fact replacementSource "Gerade für den bezifferten Teil der Leistung ist der Anspruch auf Kindergeld rechtlich ausgeschlossen"
      x.exactlyThisPartOfPaymentLegallyExcludesKindergeld,
    (match x.benefit.increase with
     | .identified .. => fact siblingSource "Bei betragsmäßigem Teilausschluss ist der Erhöhungsanteil wegen des anderen Kindes gerade aus dem anzurechnenden Teil herausgerechnet"
         x.clearingAlreadyExcludesNonJointIncreaseInThisExactPart
     | _ => .top)]
  if !base.established then base
  else x.benefit.withCountableAmount r replacementSource fun remaining =>
    if x.qualifiedPartCents > remaining then
      fact replacementSource "Zu berücksichtigender Teil übersteigt den nach dem Erhöhungsausschluss verbleibenden Betrag derselben Leistung" .disputed
    else if x.qualifiedPartCents == 0 then .check "Ein positiver Teil der zugeordneten Leistung fällt unter den Kindergeldausschluss" false
    else .all [base,next x.qualifiedPartCents]

inductive CreditBasis where
  | kindergeld (actualBenefit : BenefitPosition)
  | replacesKindergeld (benefit : ReplacementCase)
  deriving Repr

def CreditBasis.withCoveredAmount (basis : CreditBasis) (allocation : Allocation) (r : Review) (next : Rat → Guard) : Guard :=
  let apply := fun (cents : Nat) => allocation.withRatio r fun factor => next (mkRat (Int.ofNat cents) 1 * factor)
  match basis with
  | .kindergeld benefit =>
    match benefit.legalCategory with
    | .statutoryKindergeld => benefit.withCountableAmount r benefitSource apply
    | .otherChildBenefit _ => .check "Die konkret bezeichnete Leistung ist gesetzliches Kindergeld" false
    | .unknown => gap benefitSource "Rechtliche Zuordnung der konkreten Leistung als Kindergeld"
    | .disputed => fact benefitSource "Rechtliche Zuordnung der konkret bezeichneten Leistung als Kindergeld ist streitig" .disputed
  | .replacesKindergeld benefit => benefit.withExcludedPart r apply

structure CashNeedReview where
  context : AtClaim
  legalNeedBeforeThisCredit : Measured
  credit : CreditBasis
  allocation : Allocation
  deriving Repr

def CashNeedReview.withResidual (x : CashNeedReview) (r : Review) (next : Rat → Rat → Guard) : Guard :=
  if !x.context.matches r then gap deductionSource "Barbedarfsrechnung betrifft dieselbe konkrete Person, Leistungsposition und Zeit"
  else
    let raw := x.legalNeedBeforeThisCredit.checked r deductionSource "Berechneter Barbedarf vor dieser Kindergeldanrechnung"
    if !raw.established then raw
    else x.credit.withCoveredAmount x.allocation r fun eligible =>
      let need := mkRat (Int.ofNat x.legalNeedBeforeThisCredit.cents) 1
      let applied := if need ≤ eligible then need else eligible
      .all [raw,next applied (need - applied)]

end GermanLegalLean.BGB.ChildMaintenanceCredits
