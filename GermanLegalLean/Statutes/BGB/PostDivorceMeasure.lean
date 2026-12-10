import GermanLegalLean.Statutes.BGB.PostDivorceTraining
import GermanLegalLean.Statutes.BGB.PostDivorceNeed

namespace GermanLegalLean.BGB.PostDivorceMeasure

open FamilySupport
open PostDivorceCare (Review EarlierGround)
open PostDivorceNeed (AmountContext Ledger)
open KinshipAndParentage (Event)

abbrev maritalStandardSource := "bgb.1578.1.1.maintenance-measure-follows-marital-living-conditions"
abbrev fullNeedSource := "bgb.1578.1.2.maintenance-covers-the-entire-living-need"
abbrev healthCoverSource := "bgb.1578.2.1.appropriate-health-and-long-term-care-insurance-costs"
abbrev vocationalSource := "bgb.1578.2.1.eligible-educational-and-retraining-costs-under-1574-and-1575"
abbrev retirementSource := "bgb.1578.3.1.appropriate-retirement-and-reduced-earning-capacity-insurance"
abbrev damagesSource := "bgb.1578a.1.section-1610a-applies-to-health-and-personal-injury-expenses"

structure LivingStandard where
  context : AmountContext
  reflectsTheApplicableMaritalLivingConditions : Evidence := .unknown
  deriving Repr

def LivingStandard.qualifies (s : LivingStandard) (r : Review) : Guard :=
  if !s.context.equalsCase r then
    gap maritalStandardSource "Eheliche Lebensverhältnisse sind demselben Unterhaltsteil und Zeitraum rechtlich zugeordnet"
  else .all [r.scope maritalStandardSource,
    fact maritalStandardSource "Das Unterhaltsmaß ist nach den rechtlich maßgeblichen Lebensverhältnissen dieser Ehe bestimmt"
      s.reflectsTheApplicableMaritalLivingConditions]

inductive EducationBasis where
  | obligation (q : PostDivorceEmployment.QualificationDuty)
  | maintenance (a : PostDivorceTraining.EducationMaintenance)
  deriving Repr

def EducationBasis.qualified (b : EducationBasis) (course : String) (r : Review) : Guard :=
  match b with
  | .obligation q =>
    if course != q.course then gap vocationalSource "Ausbildungskosten beziehen sich auf dieselbe konkret erforderliche Maßnahme nach § 1574"
    else q.obligation r
  | .maintenance a =>
    if course != a.program.qualification.course then
      gap vocationalSource "Ausbildungskosten beziehen sich auf dieselbe konkret unter § 1575 fallende Maßnahme"
    else a.applies r

def EducationBasis.qualification : EducationBasis → PostDivorceEmployment.QualificationDuty
  | .obligation q => q
  | .maintenance a => a.program.qualification

def EducationBasis.under1575 : EducationBasis → Bool
  | .obligation _ => false
  | .maintenance _ => true

structure EducationCostReview where
  context : AmountContext
  course : String
  legalGrounds : List EducationBasis := []
  remainingGroundsReviewed : Evidence := .unknown
  deriving Repr

def EducationCostReview.qualified (s : EducationCostReview) (r : Review) : Guard :=
  if !s.context.equalsCase r || s.course.isEmpty then
    gap vocationalSource "Die Prüfung der Bildungskosten ist genau dieser Maßnahme, Person und Bewertungszeit zugeordnet"
  else
    let candidates := s.legalGrounds.filter fun b =>
      b.qualification.course == s.course && b.qualification.subject == r.key && b.qualification.assessedAt == r.claimedAt
    let assessKind := fun under1575 =>
      let options := (candidates.filter (·.under1575 == under1575)).map (·.qualified s.course r)
      if options.any (·.established) && options.any (·.established false) then
        fact vocationalSource "Die Befunde zur gesetzlichen Grundlage derselben Bildungsmaßnahme widersprechen sich" .disputed
      else .any options
    .any [assessKind false,assessKind true,
      fact vocationalSource "Eine weitere rechtlich einschlägige Grundlage der gleichen Bildungskosten bleibt möglich"
        (absentEvidence s.remainingGroundsReviewed)]

inductive InsuranceKind where
  | illness | longTermCare | age | reducedEarningCapacity
  deriving BEq, Repr

def InsuranceKind.label : InsuranceKind → String
  | .illness => "Krankheit"
  | .longTermCare => "Pflegebedürftigkeit"
  | .age => "Alter"
  | .reducedEarningCapacity => "verminderte Erwerbsfähigkeit"

def InsuranceKind.source : InsuranceKind → String
  | .illness | .longTermCare => healthCoverSource
  | .age | .reducedEarningCapacity => retirementSource

structure ExistingGround where
  context : AmountContext
  cause : EarlierGround
  relevantEntitlementHasBeenLegallyEstablished : Evidence := .unknown
  deriving Repr

def ExistingGround.forAdditionalCover (g : ExistingGround) (r : Review) : Guard :=
  if !g.context.equalsCase r then gap retirementSource "Der vorhandene Unterhaltsanspruch gehört zu derselben Person, Zeit und Rechtsbeziehung"
  else .all [
    .check "Der festgestellte Rechtsgrund fällt unter §§ 1570 bis 1573 oder § 1576"
      (g.cause != .training),
    fact retirementSource "Ein Anspruch aus dem konkret bezeichneten zulässigen Unterhaltstatbestand besteht"
      g.relevantEntitlementHasBeenLegallyEstablished]

structure ExistingGroundReview where
  context : AmountContext
  possibleGrounds : List ExistingGround := []
  remainingQualifyingClaimsReviewed : Evidence := .unknown
  deriving Repr

def ExistingGroundReview.assess (g : ExistingGroundReview) (r : Review) (item : ExistingGround) : Guard :=
  let related := g.possibleGrounds.filter (fun p => p.context == item.context && p.cause == item.cause)
  let guards := related.map (·.forAdditionalCover r)
  if guards.any (·.established) && guards.any (·.established false) then
    fact retirementSource "Die Beurteilungen zu demselben möglichen Anspruchsgrund widersprechen sich" .disputed
  else item.forAdditionalCover r

def ExistingGroundReview.covers (g : ExistingGroundReview) (r : Review) : Guard :=
  if !g.context.equalsCase r then
    gap retirementSource "Alle Anspruchsgrundlagen für die zusätzliche Alters- oder Erwerbsminderungsversicherung sind derselben Frage zugeordnet"
  else
    let relevant := g.possibleGrounds.filter (·.context.equalsCase r)
    .any ((relevant.map (g.assess r)) ++ [
      fact retirementSource "Ein weiterer einschlägiger Unterhaltstatbestand bleibt nach der konkreten Prüfung möglich"
        (absentEvidence g.remainingQualifyingClaimsReviewed)])

structure ActualCost where
  context : AmountContext
  position : String
  cents : Nat
  preciseAmountProved : Evidence := .unknown
  deriving Repr

def ActualCost.quantified (a : ActualCost) (r : Review) (id source : String) : Guard :=
  if !a.context.equalsCase r || a.position != id then
    gap source "Der Betrag gehört zu genau derselben Ausgabe, Unterhaltsbeziehung und Bewertungszeit"
  else fact source "Der konkret zugeordnete Bedarfsposten ist seinem tatsächlichen Betrag nach geprüft"
    (PostDivorceNeed.trueOrOpen a.preciseAmountProved)

structure SocialBenefit where
  context : AmountContext
  expense : String
  benefit : String
  actuallyTaken : Event
  benefitCents : Nat
  legallyConsumedOrClaimedForThisSpecificExpense : Evidence := .unknown
  legallyRelevantBenefitAmountProved : Evidence := .unknown
  legallySufficientCounterproofEstablished : Evidence := .unknown
  deriving Repr

def SocialBenefit.basis (b : SocialBenefit) (id : String) (r : Review) : Guard :=
  if !b.context.equalsCase r || b.expense != id then
    gap damagesSource "Die Sozialleistung bezieht sich auf genau den konkreten verletzungsbedingten Aufwand und Zeitraum"
  else .all [
    .check "Die konkret in Anspruch genommene Sozialleistung ist bezeichnet" !b.benefit.isEmpty,
    b.actuallyTaken.byCutoff damagesSource "Die bezeichnete Sozialleistung wird für den verletzungsbedingten Aufwand tatsächlich in Anspruch genommen"
      r.claimedAt,
    fact damagesSource "Die Leistung ist rechtlich gerade diesem bestimmten verletzungsbedingten Aufwand zugeordnet"
      b.legallyConsumedOrClaimedForThisSpecificExpense,
    fact damagesSource "Die für genau diesen Aufwand relevante Leistung ist der Höhe nach ermittelt"
      (PostDivorceNeed.trueOrOpen b.legallyRelevantBenefitAmountProved)]

inductive CostKind where
  | ordinary (description : String) (fallsWithinFullLivingNeed : Evidence)
  | insurance (kind : InsuranceKind) (policy : String) (appropriateCostsForThisRisk : Evidence)
    (existingGround : Option ExistingGroundReview := none)
  | education (review : EducationCostReview) (actuallyIncurredUnderThisMeasure : Evidence)
  | injuryExpense (injury : String) (expenseCausedByBodilyOrHealthInjury : Evidence)
    (socialBenefit : Option SocialBenefit := none)
  deriving Repr

def CostKind.source : CostKind → String
  | .ordinary .. => fullNeedSource
  | .insurance kind .. => kind.source
  | .education .. => vocationalSource
  | .injuryExpense .. => damagesSource

structure Cost where
  context : AmountContext
  position : String
  kind : CostKind
  price : Option ActualCost := none
  deriving Repr

private def identified (source label value : String) : Guard :=
  if value.isEmpty then gap source label else .check label true

def Cost.category (c : Cost) (s : LivingStandard) (r : Review) : Guard :=
  let source := c.kind.source
  if !c.context.equalsCase r then gap source "Die konkrete Ausgabe betrifft genau diesen Lebensbedarf und Zeitraum"
  else .all [s.qualifies r,identified source "Die konkrete Ausgabe ist identifiziert" c.position,
    match c.kind with
    | .ordinary description relevant => .all [
      identified fullNeedSource "Der konkrete sonstige Lebensbedarf ist bezeichnet" description,
      fact fullNeedSource "Die konkret bezeichnete Ausgabe gehört zum gesamten unterhaltsrechtlichen Lebensbedarf" relevant]
    | .insurance insured policy cost entitlement => .all [
      identified insured.source "Versicherung und das konkret versicherte Risiko sind bezeichnet" policy,
      fact insured.source s!"Die bezeichneten Versicherungskosten für {insured.label} sind angemessen" cost,
      match insured,entitlement with
      | .illness,_ | .longTermCare,_ => .top
      | _,some proof => proof.covers r
      | _,none => gap retirementSource "Für diese Versicherung ist ein bestehender Anspruch aus §§ 1570 bis 1573 oder § 1576 geprüft"]
    | .education reviewed cost => .all [
      reviewed.qualified r,
      fact vocationalSource "Die Kosten fallen bei der konkret zugeordneten gesetzlichen Ausbildungsmaßnahme an" cost]
    | .injuryExpense injury caused _ => .all [
      identified damagesSource "Körper- oder Gesundheitsschaden ist identifiziert" injury,
      fact damagesSource "Die konkret geltend gemachte Ausgabe ist durch diesen Körper- oder Gesundheitsschaden entstanden" caused]]

def Cost.exact (c : Cost) (s : LivingStandard) (r : Review) : Guard × Option Nat :=
  match c.price with
  | some a => let g := Guard.all [c.category s r,a.quantified r c.position c.kind.source]
              (g,if g.established then some a.cents else none)
  | none => (.all [c.category s r,gap c.kind.source "Die tatsächliche Höhe dieser Ausgabe ist konkret beziffert"],none)

def Cost.presumption (c : Cost) (s : LivingStandard) (r : Review) : Guard × Option Nat :=
  match c.kind with
  | .injuryExpense _ _ (some social) =>
    let basis := Guard.all [c.category s r,social.basis c.position r]
    let g := if !basis.established then basis
      else if (c.exact s r).2.any (· < social.benefitCents) then .all [basis,
        .deny (fact damagesSource "Ein tatsächlich nachgewiesener niedrigerer Betrag für genau diese Ausgabe widerlegt die Vermutung" .yes)]
      else .all [basis,
        .deny (fact damagesSource "Ein rechtlich ausreichender Gegenbeweis gegen die Vermutung ist festgestellt"
          social.legallySufficientCounterproofEstablished)]
    (g,if g.established then some social.benefitCents else none)
  | .injuryExpense .. =>
    (.all [c.category s r,gap damagesSource "Sozialleistung gerade für den konkret verursachten Aufwand und ihre Höhe sind belegt"],none)
  | _ => (.bottom,none)

def Cost.minimum (c : Cost) (s : LivingStandard) (r : Review) : Option Nat :=
  (c.exact s r).2.orElse fun _ => (c.presumption s r).2

def Cost.accounting (c : Cost) (s : LivingStandard) (r : Review) : Guard × Option Nat :=
  let category := c.category s r
  if c.context.equalsCase r && (s.qualifies r).established && !c.position.isEmpty && category.established false then
    (.all [s.qualifies r,.deny category],some 0)
  else c.exact s r

def Cost.rules (c : Cost) (s : LivingStandard) (r : Review) : List (Branch String) :=
  let name := c.position
  let result := match (c.exact s r).2 with
    | some cents => s!"Der tatsächlich geprüfte Lebensbedarfsbetrag dieser Ausgabe beträgt {cents} Cent."
    | none => "Die genaue unterhaltsrechtliche Höhe der Ausgabe ist nachgewiesen."
  [emit "post-divorce-cost-takes-part-in-full-living-need" name
      "Die bezeichnete Ausgabe gehört zum geprüften nachehelichen Lebensbedarf."
      [maritalStandardSource,fullNeedSource,c.kind.source] (c.category s r) (some r.claimedAt),
   emit "post-divorce-necessary-cost-amount" name result
      [maritalStandardSource,c.kind.source] (c.exact s r).1 (some r.claimedAt)] ++
  (match c.kind with
  | .injuryExpense .. =>
    let consequence := match (c.presumption s r).2 with
      | some floor => s!"Für diesen Aufwand werden gemäß § 1610a mindestens {floor} Cent vermutet."
      | none => "Die gesetzliche Vermutung zur Untergrenze der konkret verletzungsbedingten Aufwendungen greift."
    [emit "post-divorce-injury-expense-presumed-at-least-benefit" name consequence
      [damagesSource] (c.presumption s r).1 (some r.claimedAt)]
  | _ => [])

structure LivingNeed where
  standard : LivingStandard
  costs : List Cost
  positionsLegallySeparateAndNoOverlaps : Evidence := .unknown
  allRelevantCostsIncludedOrExamined : Evidence := .unknown
  fullNeedIsApplicableToThisComparisonWithOwnResources : Evidence := .unknown
  deriving Repr

def LivingNeed.base (a : LivingNeed) (r : Review) : Guard := .all [
  a.standard.qualifies r,
  fact fullNeedSource "Alle in dieser Rechnung berücksichtigten Teile des Lebensbedarfs sind rechtlich abgegrenzt und überschneiden sich nicht"
    (PostDivorceNeed.trueOrOpen a.positionsLegallySeparateAndNoOverlaps),
  if (a.costs.map (·.position)).Nodup then .top
  else fact fullNeedSource "Dieselbe Bedarfsposition darf nicht mehrfach in den Lebensbedarf eingehen" .disputed]

def LivingNeed.sumKnown (a : LivingNeed) (r : Review) (minimumOnly : Bool) : Nat :=
  (a.costs.filterMap fun c => if minimumOnly then c.minimum a.standard r else (c.accounting a.standard r).2).sum

def LivingNeed.exactGuard (a : LivingNeed) (r : Review) : Guard := .all [
  a.base r,
  fact fullNeedSource "Der gesamte unterhaltsrechtliche Lebensbedarf ist für den beanspruchten Zeitraum und Umfang vollständig erfasst"
    (PostDivorceNeed.trueOrOpen a.allRelevantCostsIncludedOrExamined),
  .all (a.costs.map (fun c => (c.accounting a.standard r).1))]

def LivingNeed.exact (a : LivingNeed) (r : Review) : Option Nat :=
  if (a.exactGuard r).established then some (a.sumKnown r false) else none

def LivingNeed.verifiedMinimum (a : LivingNeed) (r : Review) : Option Nat :=
  if (a.base r).established && a.costs.any (fun c => (c.minimum a.standard r).isSome) then
    some (a.sumKnown r true)
  else none

def LivingNeed.confirmedMinimum (a : LivingNeed) (r : Review) : Guard := .all [a.base r,
  Guard.any (a.costs.map fun c => .any [(c.exact a.standard r).1,(c.presumption a.standard r).1])]

def LivingNeed.rules (a : LivingNeed) (r : Review) : List (Branch String) :=
  let k := r.key.portion
  let date := some r.claimedAt
  let measured := match a.exact r with
    | some cents => s!"Der für den geprüften Zeitraum bestätigte gesamte Lebensbedarf beträgt {cents} Cent."
    | none => "Der gesamte Lebensbedarf ist als voller Unterhaltsbedarf beziffert."
  let minimum := match a.verifiedMinimum r with
    | some cents => s!"Die bestätigten Ausgaben und gesetzlichen Untergrenzen ergeben mindestens {cents} Cent Lebensbedarf."
    | none => "Ein prüfbarer Mindestbetrag aus dem Lebensbedarf steht fest."
  [emit "marital-circumstances-govern-post-divorce-maintenance-measure" k
      "Der Maßstab der nachehelichen Unterhaltshöhe ist für die konkret geprüften ehelichen Lebensverhältnisse bestimmt."
      [maritalStandardSource] (a.standard.qualifies r) date,
   emit "post-divorce-complete-living-need-measured" k measured
      [maritalStandardSource,fullNeedSource] (a.exactGuard r) date,
   emit "post-divorce-verified-minimum-living-need" k minimum
      [fullNeedSource,damagesSource] (a.confirmedMinimum r) date] ++
  a.costs.flatMap (·.rules a.standard r)

def LivingNeed.useForOwnResources (a : LivingNeed) (l : Ledger) (r : Review) : Guard × Option Ledger :=
  if !l.context.equalsCase r then
    (gap fullNeedSource "Bedarf und Eigenmittel dienen derselben Unterhaltsfrage zum gleichen Zeitpunkt",none)
  else
    let basis := Guard.all [a.exactGuard r,
      fact fullNeedSource "Das konkret bestimmte Maß des vollen Bedarfs gilt für diese Eigenmittelprüfung nach gesonderter Prüfung etwaiger Herabsetzung"
        a.fullNeedIsApplicableToThisComparisonWithOwnResources]
    if !basis.established then (basis,none)
    else match a.exact r with
      | some full =>
        if l.fullLegallyAssessed == .disputed || (l.fullLegallyAssessed == .yes && full != l.fullMaintenanceCents) then
          (fact fullNeedSource "Der bisher verwendete Vollunterhalt widerspricht dem aus dem Lebensbedarf exakt hergeleiteten Gesamtbetrag" .disputed,none)
        else (basis,some {l with fullMaintenanceCents := full,fullLegallyAssessed := .yes})
      | none => (basis,none)

def LivingNeed.remainingAfterOwnResources (a : LivingNeed) (l : Ledger) (r : Review) : Option Nat :=
  ((a.useForOwnResources l r).2).bind (·.residualCents r)

def LivingNeed.resourceRule (a : LivingNeed) (l : Ledger) (r : Review) : Branch String :=
  let remaining := a.remainingAfterOwnResources l r
  let value := match remaining with
    | some cents => s!"Nach dem aus dem Lebensbedarf hergeleiteten Vollunterhalt und den in § 1577 geprüften Eigenmitteln verbleiben {cents} Cent."
    | none => "Der verbleibende Betrag aus beziffertem Lebensbedarf und rechtlich bestätigten Eigenmitteln ist bestimmt."
  let (aGuard,converted) := a.useForOwnResources l r
  emit "post-divorce-measured-living-need-after-own-resources" r.key.portion value
    [maritalStandardSource,fullNeedSource,PostDivorceNeed.needSource]
    (.all [aGuard,match converted with
      | some needs => .all [needs.scope r,.any [needs.ableToSupportSelf r,.deny (needs.ableToSupportSelf r)]]
      | none => gap fullNeedSource "Vollständiger Bedarf und anrechenbare Eigenmittel sind zusammengeführt"])
    (some r.claimedAt)

end GermanLegalLean.BGB.PostDivorceMeasure
