import GermanLegalLean.Statutes.BGB.PostDivorceMeasure

namespace GermanLegalLean.BGB.PostDivorceAdjustment

open FamilySupport
open PostDivorceCare (Review Child)
open PostDivorceNeed (AmountContext)
open PostDivorceMeasure (LivingNeed)

abbrev reduceSource := "bgb.1578b.1.1.reduce-to-appropriate-living-need-when-marital-measure-is-inequitable"
abbrev disadvantagesSource := "bgb.1578b.1.2.consider-marital-economic-disadvantages-and-duration-of-marriage"
abbrev sourcesOfDisadvantageSource := "bgb.1578b.1.3.childcare-household-and-employment-as-sources-of-disadvantage"
abbrev durationSource := "bgb.1578b.2.1.limit-duration-where-unlimited-maintenance-would-be-inequitable"
abbrev correspondingFactorsSource := "bgb.1578b.2.2.apply-the-disadvantage-and-marital-factors-correspondingly"
abbrev togetherSource := "bgb.1578b.3.1.combine-reduction-in-amount-with-a-time-limit"

structure EntitledChild where
  child : Child
  assessedAt : Tick
  entrustedToCreditorsCareOrEducation : Evidence := .unknown
  interestsPreservedDespiteThisAdjustment : Evidence := .unknown
  deriving Repr

def EntitledChild.relevant (c : EntitledChild) (r : Review) (source : String) : Guard := .all [
  c.child.inCase r c.assessedAt source,
  fact source "Die Pflege oder Erziehung gerade dieses gemeinsamen Kindes ist dem Unterhaltsberechtigten anvertraut"
    c.entrustedToCreditorsCareOrEducation]

def EntitledChild.safe (c : EntitledChild) (r : Review) (source : String) : Guard := .any [
  .deny (c.relevant r source),
  fact source "Die Belange des konkret anvertrauten gemeinschaftlichen Kindes bleiben bei dieser Maßnahme gewahrt"
    c.interestsPreservedDespiteThisAdjustment]

structure ChildSafeguards where
  context : AmountContext
  children : List EntitledChild := []
  allPotentiallyEntrustedCommonChildrenConsidered : Evidence := .unknown
  deriving Repr

def ChildSafeguards.assess (s : ChildSafeguards) (r : Review) (source : String) (item : EntitledChild) : Guard :=
  let sameChild := s.children.filter fun c => c.child.child == item.child.child &&
    c.child.subject == item.child.subject && c.assessedAt == item.assessedAt
  let matters := sameChild.map (·.relevant r source)
  let safeguards := sameChild.filterMap fun c =>
    if (c.relevant r source).established then some c.interestsPreservedDespiteThisAdjustment else none
  if (matters.any (·.established) && matters.any (·.established false)) ||
      (safeguards.contains .yes && safeguards.contains .no) then
    fact source "Die zugeordneten Erkenntnisse zu demselben Kind und derselben Maßnahme widersprechen sich" .disputed
  else item.safe r source

def ChildSafeguards.holds (s : ChildSafeguards) (r : Review) (source : String) : Guard :=
  if !s.context.equalsCase r then gap source "Kindesbelange gehören zum selben Unterhaltsverhältnis und Prüfzeitpunkt"
  else
    let matching := s.children.filter (fun c => c.assessedAt == r.claimedAt && c.child.subject == r.key)
    .all [
      fact source "Alle in dieser Situation möglicherweise anvertrauten gemeinsamen Kinder sind geprüft"
        (PostDivorceNeed.trueOrOpen s.allPotentiallyEntrustedCommonChildrenConsidered),
      .all (matching.map (s.assess r source))]

structure Factors where
  context : AmountContext
  marriageDurationTakenIntoAccount : Evidence := .unknown
  effectOfMaritalDisadvantagesOnAbilityToMaintainSelfConsidered : Evidence := .unknown
  relevantDurationOfChildcareConsidered : Evidence := .unknown
  householdArrangementInMarriageConsidered : Evidence := .unknown
  employmentArrangementInMarriageConsidered : Evidence := .unknown
  deriving Repr

def Factors.wasConsidered (f : Factors) (r : Review) : Guard :=
  if !f.context.equalsCase r then gap disadvantagesSource "Ehedauer und ehebedingte Nachteile wurden für denselben Unterhaltsteil geprüft"
  else .all [
    fact disadvantagesSource "Die Dauer der konkret geschiedenen Ehe ging in die Billigkeitsprüfung ein"
      f.marriageDurationTakenIntoAccount,
    fact disadvantagesSource "Ausmaß der durch die Ehe bedingten Nachteile für den eigenen Unterhalt wurde rechtlich in die Billigkeitsprüfung eingestellt"
      f.effectOfMaritalDisadvantagesOnAbilityToMaintainSelfConsidered,
    fact sourcesOfDisadvantageSource "Die Dauer der Pflege oder Erziehung gemeinschaftlicher Kinder wurde als mögliche Ursache von Nachteilen berücksichtigt"
      f.relevantDurationOfChildcareConsidered,
    fact sourcesOfDisadvantageSource "Die Gestaltung der Haushaltsführung in der Ehe wurde als mögliche Ursache von Nachteilen berücksichtigt"
      f.householdArrangementInMarriageConsidered,
    fact sourcesOfDisadvantageSource "Die Gestaltung der Erwerbstätigkeit in der Ehe wurde als mögliche Ursache von Nachteilen berücksichtigt"
      f.employmentArrangementInMarriageConsidered]

inductive AdjustmentKind where
  | monetary | duration
  deriving BEq, Repr

def AdjustmentKind.source : AdjustmentKind → String
  | .monetary => reduceSource
  | .duration => durationSource

structure EquityAssessment where
  caseContext : AmountContext
  kind : AdjustmentKind
  statutoryClaimForThisPortionAlreadyEstablished : Evidence := .unknown
  childSafeguards : ChildSafeguards
  maritalFactors : Factors
  unadjustedAwardInequitableForThisIssue : Evidence := .unknown
  deriving Repr

def EquityAssessment.ground (a : EquityAssessment) (r : Review) (kind : AdjustmentKind) : Guard :=
  let source := kind.source
  if !a.caseContext.equalsCase r || a.kind != kind then
    gap source "Die Billigkeitsbewertung betrifft denselben gesetzlichen Anspruchsteil, Zeitraum und die jeweilige Höhe oder Dauer"
  else .all [r.scope source,
    fact source "Ein gesetzlicher Unterhaltsanspruch besteht im konkret beurteilten Umfang dem Grunde nach"
      a.statutoryClaimForThisPortionAlreadyEstablished,
    a.childSafeguards.holds r source,a.maritalFactors.wasConsidered r,
    fact source (match kind with
      | .monetary => "Eine unverändert an den ehelichen Lebensverhältnissen orientierte Höhe wäre auch bei gewahrten Kindesbelangen unbillig"
      | .duration => "Eine zeitlich unbeschränkte Unterhaltspflicht wäre auch bei gewahrten Kindesbelangen unbillig")
      a.unadjustedAwardInequitableForThisIssue]

structure AppropriateAmount where
  context : AmountContext
  reasonableLivingNeedCents : Nat
  concretelyAppropriateLivingNeedEstablished : Evidence := .unknown
  deriving Repr

structure Reduction where
  assessment : EquityAssessment
  fullUnreducedMeasure : LivingNeed
  amount : Option AppropriateAmount := none
  deriving Repr

def Reduction.established (a : Reduction) (r : Review) : Guard := a.assessment.ground r .monetary

def Reduction.measured (a : Reduction) (r : Review) : Guard :=
  match a.amount with
  | none => .all [a.established r,gap reduceSource "Der angemessene Lebensbedarf ist der Höhe nach bestimmt"]
  | some reasonable =>
    if !reasonable.context.equalsCase r then
      gap reduceSource "Angemessener Lebensbedarf und ehelicher Vollbedarf betreffen denselben Anspruchsteil und Zeitraum"
    else .all [
      a.established r,a.fullUnreducedMeasure.exactGuard r,
      fact reduceSource "Der angemessene Lebensbedarf ist in dieser bestimmten Höhe für den konkreten Zeitraum rechtlich festgestellt"
        (PostDivorceNeed.trueOrOpen reasonable.concretelyAppropriateLivingNeedEstablished),
      match a.fullUnreducedMeasure.exact r with
      | some full =>
        if reasonable.concretelyAppropriateLivingNeedEstablished == .yes && full < reasonable.reasonableLivingNeedCents then
          fact reduceSource "Der bestätigte angemessene Bedarf übersteigt den ungekürzten Bedarf und kann daher die festgestellte Herabsetzung nicht beziffern" .disputed
        else if reasonable.concretelyAppropriateLivingNeedEstablished == .yes then
          .check "Die bestätigte Herabsetzung senkt den ungekürzten Bedarf bei diesem Anspruch tatsächlich"
            (reasonable.reasonableLivingNeedCents < full)
        else gap reduceSource "Die konkrete Höhe des angemessenen Bedarfs ist für den betragsbezogenen Vergleich bestätigt"
      | none => gap reduceSource "Der zu vergleichende noch ungekürzte Bedarf ist rechtlich beziffert"]

def Reduction.adjustedCents (a : Reduction) (r : Review) : Option Nat :=
  if (a.measured r).established then a.amount.map (·.reasonableLivingNeedCents) else none

def Reduction.rules (a : Reduction) (r : Review) : List (Branch String) :=
  let key := r.key.portion
  let t := some r.claimedAt
  let amount := match a.adjustedCents r with
    | some cents => s!"Der nach § 1578b Absatz 1 herabgesetzte Bedarf beträgt {cents} Cent."
    | none => "Der nach § 1578b Absatz 1 herabgesetzte Bedarf ist rechtlich beziffert."
  [emit "post-divorce-unfair-marital-amount-must-be-reduced" key
      "Die nach ehelichen Verhältnissen bestimmte Unterhaltshöhe ist im konkreten Umfang auf angemessenen Lebensbedarf herabzusetzen."
      [reduceSource,disadvantagesSource,sourcesOfDisadvantageSource] (a.established r) t,
   emit "post-divorce-reduced-amount-to-reasonable-needs" key amount
      [reduceSource,disadvantagesSource,sourcesOfDisadvantageSource,PostDivorceMeasure.fullNeedSource] (a.measured r) t]

structure LimitDate where
  context : AmountContext
  entitlementBeganAt : Tick
  expiresFrom : Tick
  attributablePeriodAndItsEndLegallyDetermined : Evidence := .unknown
  deriving Repr

structure TimeLimit where
  assessment : EquityAssessment
  cutoff : Option LimitDate := none
  deriving Repr

def TimeLimit.established (a : TimeLimit) (r : Review) : Guard := a.assessment.ground r .duration

def TimeLimit.measured (a : TimeLimit) (r : Review) : Guard := .all [a.established r,
  match a.cutoff with
  | some cutoff =>
    if !cutoff.context.equalsCase r then
      gap durationSource "Befristungsdatum gehört genau zu diesem Unterhaltsverhältnis und Zeitraum"
    else .all [
      fact durationSource "Gesetzlich zulässiger Beginn und maßgebliches Ende der Befristung sind für diesen Unterhalt festgestellt"
        (PostDivorceNeed.trueOrOpen cutoff.attributablePeriodAndItsEndLegallyDetermined),
      match r.ruling.legallyEffectiveFinality.time with
      | some t =>
        if cutoff.attributablePeriodAndItsEndLegallyDetermined == .yes &&
            (cutoff.entitlementBeganAt < t || cutoff.expiresFrom < cutoff.entitlementBeganAt ||
              r.claimedAt < cutoff.entitlementBeganAt) then
          fact durationSource "Der behauptete Anspruchsbeginn widerspricht der Rechtskraft, dem Befristungsende oder dem beim Prüfzeitpunkt bereits bestehenden Anspruch" .disputed
        else .top
      | none => gap durationSource "Beginn des befristeten Unterhalts ist zur Rechtskraft der konkreten Scheidung eingeordnet"]
  | none => gap durationSource "Das konkret gebotene Befristungsende ist rechtlich bestimmt"]

def TimeLimit.lapsed (a : TimeLimit) (r : Review) : Guard := .all [a.measured r,
  match a.cutoff with
  | some cutoff =>
    if (a.measured r).established then
      .check "Der Unterhaltszeitpunkt liegt frühestens am ersten gesetzlich nicht mehr erfassten Zeitpunkt"
        (cutoff.expiresFrom ≤ r.claimedAt)
    else gap durationSource "Für das geprüfte Begehren gilt eine bestimmte zeitliche Höchstdauer"
  | none => gap durationSource "Das konkret bestimmte Ende ist mit dem beanspruchten Zeitraum verglichen"]

def TimeLimit.rules (a : TimeLimit) (r : Review) : List (Branch String) :=
  let scope := [durationSource,correspondingFactorsSource,disadvantagesSource,sourcesOfDisadvantageSource]
  [emit "post-divorce-unlimited-maintenance-must-be-limited" r.key.portion
      "Die unbefristete Leistung wäre im konkret geprüften Umfang unbillig. Der Unterhalt ist zeitlich zu begrenzen."
      scope (a.established r) (some r.claimedAt),
   emit "post-divorce-maintenance-limits-at-determined-end" r.key.portion
      "Das rechtlich berücksichtigte Befristungsende des konkret geprüften Zeitraums ist bestimmt."
      scope (a.measured r) (a.cutoff.map (·.expiresFrom)),
   emit "post-divorce-maintenance-expires-under-the-checked-limit" r.key.portion
      "Der konkret geprüfte Unterhaltszeitraum liegt außerhalb des bis zum belegten Ende befristeten Anspruchs."
      scope (a.lapsed r) (a.cutoff.map (·.expiresFrom))]

structure CombinedLimit where
  reduction : Reduction
  limit : TimeLimit
  jointChildSafeguards : ChildSafeguards
  interplayOfBothIndividuallyQualifiedEffects : Evidence := .unknown
  deriving Repr

def CombinedLimit.applies (c : CombinedLimit) (r : Review) : Guard := .all [
  c.reduction.established r,c.limit.established r,c.jointChildSafeguards.holds r togetherSource,
  fact togetherSource "Beide für sich gerechtfertigten Folgen können unter Berücksichtigung ihrer gemeinsamen Wirkung verbunden werden"
    c.interplayOfBothIndividuallyQualifiedEffects]

def CombinedLimit.extentCents (c : CombinedLimit) (r : Review) : Option Nat :=
  if !(c.applies r).established then none
  else if (c.limit.lapsed r).established then some 0
  else if (c.limit.lapsed r).established false then c.reduction.adjustedCents r
  else none

def CombinedLimit.rule (c : CombinedLimit) (r : Review) : Branch String :=
  let text := if (c.applies r).established && (c.limit.lapsed r).established then
      "Für diesen Zeitpunkt liegt der Anspruchsteil außerhalb seiner bestätigten Befristung."
    else match c.extentCents r with
      | some n => s!"Nach gemeinsamer Prüfung von Betrag und Zeit bleiben innerhalb der Befristung {n} Cent dieses konkreten Bedarfsteils."
      | none => "Die gesondert gerechtfertigte Herabsetzung und zeitliche Begrenzung können im geprüften Rahmen verbunden werden."
  emit "post-divorce-combine-equitable-amount-reduction-and-time-limit" r.key.portion text
    [togetherSource,reduceSource,durationSource,correspondingFactorsSource] (c.applies r) (some r.claimedAt)

end GermanLegalLean.BGB.PostDivorceAdjustment
