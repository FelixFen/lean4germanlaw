import GermanLegalLean.Statutes.BGB.PostDivorceCare

namespace GermanLegalLean.BGB.PostDivorceEmployment

open FamilySupport
open PostDivorceCare (ClaimKey Review FormerClaimEnded TrainingKind)
open KinshipAndParentage (Event)

abbrev searchSource := "bgb.1573.1.1.maintenance-for-inability-to-find-appropriate-employment"
abbrev differentialSource := "bgb.1573.2.1.supplement-is-difference-between-appropriate-employment-income-and-full-maintenance"
abbrev renewalSource := "bgb.1573.3.1.corresponding-search-and-supplement-after-loss-of-earlier-ground"
abbrev lossSource := "bgb.1573.4.1.maintenance-after-unsuccessfully-securing-sustainable-employment-income"
abbrev sustainableSource := "bgb.1573.4.2.difference-between-partly-sustained-and-full-maintenance"
abbrev dutySource := "bgb.1574.1.1.obligation-to-pursue-appropriate-employment"
abbrev suitableSource := "bgb.1574.2.1.match-training-skills-work-age-health-and-equity"
abbrev circumstancesSource := "bgb.1574.2.2.consider-marriage-duration-and-care-of-common-child"
abbrev qualificationSource := "bgb.1574.3.1.obligation-to-undertake-necessary-training-with-prospect-of-success"

structure EmploymentFactors where
  correspondsToTraining : Evidence := .unknown
  correspondsToSkills : Evidence := .unknown
  correspondsToPreviousEmployment : Evidence := .unknown
  correspondsToAge : Evidence := .unknown
  correspondsToHealth : Evidence := .unknown
  deriving Repr

def EmploymentFactors.fits (e : EmploymentFactors) : Guard := .all [
  fact suitableSource "Die konkret bezeichnete Erwerbstätigkeit entspricht der maßgeblichen Ausbildung" e.correspondsToTraining,
  fact suitableSource "Die konkret bezeichnete Erwerbstätigkeit entspricht den vorhandenen Fähigkeiten" e.correspondsToSkills,
  fact suitableSource "Die konkret bezeichnete Erwerbstätigkeit entspricht der rechtlich zu berücksichtigenden früheren Arbeit" e.correspondsToPreviousEmployment,
  fact suitableSource "Die konkret bezeichnete Erwerbstätigkeit entspricht dem Lebensalter" e.correspondsToAge,
  fact suitableSource "Die konkret bezeichnete Erwerbstätigkeit entspricht dem Gesundheitszustand" e.correspondsToHealth]

structure MaritalCircumstances where
  durationOfTheMarriageConsidered : Evidence := .unknown
  timeCaringForOrRaisingTheCommonChildConsidered : Evidence := .unknown
  unfairUnderMaritalCircumstances : Evidence := .unknown
  deriving Repr

def MaritalCircumstances.allows (c : MaritalCircumstances) : Guard := .all [
  fact circumstancesSource "Die Dauer dieser Ehe wurde bei den ehelichen Lebensverhältnissen berücksichtigt"
    c.durationOfTheMarriageConsidered,
  fact circumstancesSource "Die rechtlich einschlägige Dauer der Pflege oder Erziehung des gemeinschaftlichen Kindes wurde berücksichtigt"
    c.timeCaringForOrRaisingTheCommonChildConsidered,
  .deny (fact suitableSource "Die konkret geprüfte Tätigkeit wäre nach den ehelichen Lebensverhältnissen unbillig"
    c.unfairUnderMaritalCircumstances)]

structure Employment where
  subject : ClaimKey
  job : String
  assessedAt : Tick
  factors : EmploymentFactors
  marital : MaritalCircumstances
  deriving Repr

def Employment.appropriateAt (e : Employment) (r : Review) (t : Tick) : Guard :=
  if e.subject != r.key || e.assessedAt != t then
    gap suitableSource "Die Erwerbstätigkeit wird für dieselbe geschiedene Person am genau zugeordneten Zeitpunkt beurteilt"
  else .all [
    r.scope suitableSource,
    .check "Die Tätigkeit ist konkret bezeichnet und der Prüfzeitpunkt liegt seit derselben Scheidung"
      (!e.job.isEmpty && (r.ruling.legallyEffectiveFinality.time.any (· ≤ t)) && t ≤ r.claimedAt),
    e.factors.fits,e.marital.allows]

def employmentDuty (r : Review) : Branch String :=
  emit "post-divorce-obligation-to-pursue-appropriate-employment" r.key.creditor
    "Dem geschiedenen Ehegatten obliegt die Ausübung einer für ihn angemessenen Erwerbstätigkeit."
    [dutySource] (r.scope dutySource) (some r.claimedAt)

def Employment.rule (e : Employment) (r : Review) : Branch String :=
  emit "post-divorce-specific-employment-is-appropriate" e.job
    "Die konkrete Erwerbstätigkeit ist nach den persönlichen und ehelichen Verhältnissen für die geschiedene Person angemessen."
    [suitableSource,circumstancesSource] (e.appropriateAt r e.assessedAt) (some e.assessedAt)

structure QualificationDuty where
  subject : ClaimKey
  assessedAt : Tick
  planned : TrainingKind
  course : String
  occupation : Employment
  necessaryForTakingUpThisAppropriateOccupation : Evidence := .unknown
  successfulCompletionCanReasonablyBeExpected : Evidence := .unknown
  acquiredTrainingWillFitTheNamedOccupation : Evidence := .unknown
  acquiredSkillsWillFitTheNamedOccupation : Evidence := .unknown
  deriving Repr

def QualificationDuty.projectedAppropriate (q : QualificationDuty) (r : Review) : Guard :=
  if q.subject != r.key || q.assessedAt != r.claimedAt then
    gap qualificationSource "Maßnahme und konkrete Zieltätigkeit sind derselben Person und demselben Prüfdatum zugeordnet"
  else
    let projected := { q.occupation with factors := {q.occupation.factors with
      correspondsToTraining := q.acquiredTrainingWillFitTheNamedOccupation
      correspondsToSkills := q.acquiredSkillsWillFitTheNamedOccupation} }
    .all [
      .check "Die zur Berufstätigkeit führende Maßnahme ist konkret bezeichnet" !q.course.isEmpty,
      fact qualificationSource "Die Ausbildung nach erfolgreichem Abschluss gerade dieser Maßnahme entspricht der bezeichneten Zieltätigkeit"
        q.acquiredTrainingWillFitTheNamedOccupation,
      fact qualificationSource "Die nach erfolgreichem Abschluss erwarteten Fähigkeiten entsprechen der bezeichneten Zieltätigkeit"
        q.acquiredSkillsWillFitTheNamedOccupation,
      projected.appropriateAt r r.claimedAt]

def QualificationDuty.obligation (q : QualificationDuty) (r : Review) : Guard := .all [
    q.projectedAppropriate r,
    fact qualificationSource "Die bezeichnete Ausbildung, Fortbildung oder Umschulung ist zur Aufnahme der angemessenen Tätigkeit erforderlich"
      q.necessaryForTakingUpThisAppropriateOccupation,
    fact qualificationSource "Ein erfolgreicher Abschluss der konkret bezeichneten Maßnahme ist zu erwarten"
      q.successfulCompletionCanReasonablyBeExpected]

def QualificationDuty.rule (q : QualificationDuty) (r : Review) : Branch String :=
  let kind := match q.planned with
    | .education => "Ausbildung"
    | .furtherEducation => "Fortbildung"
    | .retraining => "Umschulung"
  emit "post-divorce-obligation-to-undertake-appropriate-qualification" q.course
    s!"Die geschiedene Person muss sich zur Aufnahme der konkreten angemessenen Tätigkeit der vorgesehenen {kind} unterziehen."
    [qualificationSource,suitableSource,circumstancesSource] (q.obligation r) (some q.assessedAt)

structure EarlierEntitlements where
  subject : ClaimKey
  assessedAt : Tick
  hasChildcareMaintenanceForThisExtent : Evidence := .unknown
  hasAgeMaintenanceForThisExtent : Evidence := .unknown
  hasHealthMaintenanceForThisExtent : Evidence := .unknown
  deriving Repr

def EarlierEntitlements.freeFor (e : EarlierEntitlements) (r : Review) (source : String) : Guard :=
  if e.subject != r.key || e.assessedAt != r.claimedAt then
    gap source "Vorrangige Unterhaltstatbestände sind gerade für denselben Anspruchsteil im konkreten Zeitraum geprüft"
  else .deny (.any [
    fact source "Diesen Umfang deckt bereits ein geprüfter Anspruch nach § 1570" e.hasChildcareMaintenanceForThisExtent,
    fact source "Diesen Umfang deckt bereits ein geprüfter Anspruch nach § 1571" e.hasAgeMaintenanceForThisExtent,
    fact source "Diesen Umfang deckt bereits ein geprüfter Anspruch nach § 1572" e.hasHealthMaintenanceForThisExtent])

structure WorkSearch where
  subject : ClaimKey
  assessedThrough : Tick
  unableToFindAppropriateEmploymentForThisExtent : Evidence := .unknown
  deriving Repr

def WorkSearch.unsuccessful (w : WorkSearch) (r : Review) : Guard :=
  if w.subject != r.key || w.assessedThrough != r.claimedAt then
    gap searchSource "Die geprüfte Möglichkeit, angemessene Arbeit zu finden, betrifft genau den betrachteten Unterhaltsteil und Zeitraum"
  else fact searchSource "Seit der Scheidung vermag die Eheperson im geprüften Umfang keine zumutbare angemessene Tätigkeit zu finden"
    w.unableToFindAppropriateEmploymentForThisExtent

inductive CoverageBasis where
  | currentEmployment (job : String)
  | sustainablySecured (job : String) (earlierAssessment : Tick) (lostAt : Tick)
  deriving BEq, Repr

structure LegalAmounts where
  subject : ClaimKey
  time : Tick
  basis : CoverageBasis
  fullMaintenanceCents : Nat
  coveredCents : Nat
  amountOfFullMaintenanceLegallyEstablished : Evidence := .unknown
  correspondingCoveredAmountLegallyEstablished : Evidence := .unknown
  deriving Repr

def LegalAmounts.bound (a : LegalAmounts) (r : Review) (source : String) (basis : CoverageBasis) : Guard :=
  if a.subject != r.key || a.time != r.claimedAt || a.basis != basis then
    gap source "Beträge sind demselben Unterhaltsteil, demselben Zeitraum und der genau zugeordneten Einkommensquelle zugewiesen"
  else .all [
    fact source "Der volle Unterhalt ist in für diesen Anspruch rechtlich maßgeblicher Höhe festgestellt"
      a.amountOfFullMaintenanceLegallyEstablished,
    fact source "Rechtlich anzusetzende Deckung des konkret beanspruchten Unterhaltsteils ist beziffert"
      a.correspondingCoveredAmountLegallyEstablished]

def LegalAmounts.difference (a : LegalAmounts) : Nat := a.fullMaintenanceCents - a.coveredCents

structure Shortfall where
  subject : ClaimKey
  assessedAt : Tick
  basis : CoverageBasis
  remainingShortfallEstablished : Evidence := .unknown
  amounts : Option LegalAmounts := none
  deriving Repr

def Shortfall.ground (s : Shortfall) (r : Review) (source : String) (basis : CoverageBasis) : Guard :=
  if s.subject != r.key || s.assessedAt != r.claimedAt || s.basis != basis then
    gap source "Die Unterhaltsdifferenz ist für den geprüften Teil und Zeitraum mit der richtigen Einkommensquelle beurteilt"
  else
    let evidence := s.remainingShortfallEstablished
    let unmeasured := fact source "Ein ungedeckter Teil des vollen Unterhalts verbleibt rechtlich im konkret geprüften Umfang" evidence
    match s.amounts with
    | some a =>
      let measured := a.bound r source basis
      if measured.established then
        let positive := 0 < a.difference
        if evidence == .disputed || (evidence == .yes && !positive) || (evidence == .no && positive) then
          fact source "Die bezifferten Beträge und der rechtlich beurteilte Deckungsbefund widersprechen sich" .disputed
        else .all [measured,.check "Die rechtlich angesetzte Deckung liegt unter dem vollen Unterhalt" positive]
      else unmeasured
    | none => unmeasured

def Shortfall.valued (s : Shortfall) (r : Review) (source : String) (basis : CoverageBasis) : Guard := .all [
  s.ground r source basis,
  match s.amounts with
  | some a => a.bound r source basis
  | none => gap source "Der rechtlich bestimmte volle Unterhalt und die anrechenbare Deckung sind jeweils beziffert"]

structure CurrentWorkIncome where
  occupation : Employment
  earnsIncomeInAppropriateActivityForThisPeriod : Evidence := .unknown
  deficit : Shortfall
  deriving Repr

def CurrentWorkIncome.ground (i : CurrentWorkIncome) (r : Review) : Guard := .all [
  i.occupation.appropriateAt r r.claimedAt,
  fact differentialSource "Die geschiedene Person erzielt im geprüften Zeitraum Einkünfte aus genau dieser angemessenen Tätigkeit"
    i.earnsIncomeInAppropriateActivityForThisPeriod,
  i.deficit.ground r differentialSource (.currentEmployment i.occupation.job)]

structure OrdinaryReview where
  earlier : EarlierEntitlements
  search : Option WorkSearch := none
  currentIncome : Option CurrentWorkIncome := none
  deriving Repr

def OrdinaryReview.searchGround (o : OrdinaryReview) (r : Review) : Guard := .all [
  r.need,o.earlier.freeFor r searchSource,
  match o.search with
  | some w => w.unsuccessful r
  | none => gap searchSource "Unmöglichkeit, für den konkret bezeichneten Teil angemessene Arbeit zu finden, ist beurteilt"]

def OrdinaryReview.differential (o : OrdinaryReview) (r : Review) : Guard := .all [
  r.need,o.earlier.freeFor r differentialSource,
  match o.currentIncome with
  | some w => w.ground r
  | none => gap differentialSource "Angemessene Tätigkeit und die dadurch abgedeckte Höhe des Lebensbedarfs sind geprüft"]

def OrdinaryReview.differentialAmount (o : OrdinaryReview) (r : Review) : Guard := .all [
  o.differential r,
  match o.currentIncome with
  | some i => i.deficit.valued r differentialSource (.currentEmployment i.occupation.job)
  | none => gap differentialSource "Der verbleibende Unterhaltsbetrag ist konkret beziffert"]

def OrdinaryReview.amountCents (o : OrdinaryReview) (r : Review) : Option Nat :=
  if (o.differentialAmount r).established then
    (o.currentIncome.bind (·.deficit.amounts)).map LegalAmounts.difference
  else none

def priorAllowsRenewal (f : FormerClaimEnded) (r : Review) : Guard :=
  if f.subject != r.key then gap renewalSource "Entfallener Anspruch betrifft dieselbe Unterhaltsbeziehung und den betrachteten Umfang"
  else .all [
    .check "Der frühere tatsächlich tragende Anspruch ist nach § 1570, § 1571, § 1572 oder § 1575 bezeichnet"
      (!f.priorClaim.isEmpty && match f.ground with
       | .childcare | .age | .illness | .training => true
       | _ => false),
    f.ended.byCutoff renewalSource "Der bezeichnete frühere Grund ist bis zum beanspruchten Zeitpunkt weggefallen" r.claimedAt,
    (match f.ended.time,r.ruling.legallyEffectiveFinality.time with
     | some ceased,some divorced => .check "Ende des früheren nachehelichen Anspruchs liegt seit Rechtskraft der Scheidung" (divorced ≤ ceased)
     | _,_ => gap renewalSource "Der rechtliche Wegfall ist zeitlich in die nacheheliche Unterhaltsgeschichte eingeordnet"),
    fact renewalSource "Unterhalt war aufgrund dieser konkreten früheren Vorschrift tatsächlich zu gewähren"
      f.priorSupportActuallyApplicableUnderThisSpecificGround,
    fact renewalSource "Die gesetzlichen Voraussetzungen des bezeichneten früheren Unterhaltsgrundes sind entfallen"
      f.legalConditionsOfThisGroundActuallyCeased]

def OrdinaryReview.renewed (o : OrdinaryReview) (r : Review) (f : FormerClaimEnded) (supplement : Bool) : Guard :=
  .all [priorAllowsRenewal f r, if supplement then o.differential r else o.searchGround r]

def OrdinaryReview.rules (o : OrdinaryReview) (r : Review) (previous : Option FormerClaimEnded := none) : List (Branch String) :=
  let name := r.key.portion
  let date := some r.claimedAt
  let amount := o.amountCents r
  let amountText := match amount with
    | some cents => s!"Der konkret belegte Unterschied zwischen anrechenbaren Einkünften und vollem Unterhalt beträgt {cents} Cent."
    | none => "Der Unterschied zwischen den anrechenbaren Einkünften und dem vollen Unterhalt ist konkret beziffert."
  [emit "post-divorce-support-because-no-appropriate-job-found" name
      "Die Eheperson kann im bezeichneten offenen Unterhaltsteil wegen der seit der Scheidung nicht erreichbaren angemessenen Erwerbstätigkeit Unterhalt verlangen."
      [searchSource,PostDivorceCare.limitedSource] (o.searchGround r) date,
   emit "post-divorce-supplement-if-appropriate-employment-income-insufficient" name
      "Das Einkommen aus angemessener Arbeit trägt den vollen Unterhalt im konkret geprüften Umfang nicht. Der verbleibende Teil begründet Aufstockungsunterhalt."
      [differentialSource,suitableSource,circumstancesSource,PostDivorceCare.limitedSource] (o.differential r) date,
   emit "post-divorce-quantified-employment-income-difference" name amountText [differentialSource] (o.differentialAmount r) date] ++
  (match previous with
  | some former =>
    [emit "post-divorce-renewed-support-for-job-search-after-earlier-entitlement-fails" name
        "Nach Wegfall des konkreten früheren Unterhaltstatbestands ist Unterhalt wegen Nichterreichens einer angemessenen Erwerbstätigkeit zu prüfen."
        [renewalSource,searchSource] (o.renewed r former false) date,
     emit "post-divorce-renewed-supplement-after-earlier-entitlement-fails" name
        "Nach Wegfall des konkreten früheren Unterhaltstatbestands trägt die festgestellte Erwerbseinkommensdifferenz den ergänzenden Unterhaltsgrund."
        [renewalSource,differentialSource] (o.renewed r former true) date]
  | none => [])

inductive SustainedMaintenance where
  | nothing (legallyNoPartOfMaintenanceSustainablyCovered : Evidence)
  | portion (legallySomeButNotAllMaintenanceSustainablyCovered : Evidence) (remaining : Shortfall)
  | whole (legallyAllMaintenanceSustainablyCovered : Evidence)
  | unknown | disputed
  deriving Repr

structure HistoricalIncomeLoss where
  subject : ClaimKey
  occupation : Employment
  assessedEarlierAt : Tick
  lost : Event
  workActuallyPerformedAfterDivorceInThisOccupation : Evidence := .unknown
  thisEmploymentIncomeActuallyCeased : Evidence := .unknown
  creditorTookLegallyRelevantEffortsToSecureMaintenance : Evidence := .unknown
  occurredBecauseSustainableCoverageCouldNotBeSecured : Evidence := .unknown
  sustained : SustainedMaintenance := .unknown
  laterReassessmentStillCoversThisIncomeLoss : Evidence := .unknown
  lossAfterOccupationWasAssessedWithinSameTick : Evidence := .unknown
  deriving Repr

def HistoricalIncomeLoss.main (h : HistoricalIncomeLoss) (r : Review) : Guard :=
  if h.subject != r.key then gap lossSource "Der Wegfall von Erwerbseinkünften gehört zum konkret beanspruchten Unterhaltsteil derselben Person"
  else .all [r.need,h.occupation.appropriateAt r h.assessedEarlierAt,
    h.lost.byCutoff lossSource "Die Einkünfte aus dieser angemessenen Tätigkeit sind weggebrochen" r.claimedAt,
    (match h.lost.time with
     | some lostAt => .all [
       (if lostAt == h.assessedEarlierAt then
           fact lossSource "Arbeit, Einkommen und ihr Wegfall sind innerhalb derselben Zeitmarke in rechtlich maßgeblicher Reihenfolge"
             h.lossAfterOccupationWasAssessedWithinSameTick
        else .check "Der Wegfall der Einkünfte folgt auf die nach Scheidung ausgeübte Arbeit" (h.assessedEarlierAt < lostAt)),
       if lostAt == r.claimedAt then .top
       else fact lossSource "Der konkret beurteilte Unterhaltsteil beruht auch beim beanspruchten späteren Zeitpunkt auf dem damaligen Wegfall"
         h.laterReassessmentStillCoversThisIncomeLoss]
     | none => gap lossSource "Der Zeitpunkt des Einkommensverlusts ist einschlägig bestimmt"),
    fact lossSource "Nach der Scheidung wurde die konkrete angemessene Erwerbstätigkeit tatsächlich ausgeübt"
      h.workActuallyPerformedAfterDivorceInThisOccupation,
    fact lossSource "Gerade diese Einkünfte der nachscheidungszeitlichen Tätigkeit sind tatsächlich weggefallen"
      h.thisEmploymentIncomeActuallyCeased,
    fact lossSource "Die geschiedene Person hat die konkret rechtlich berücksichtigten Bemühungen um nachhaltige Sicherung unternommen"
      h.creditorTookLegallyRelevantEffortsToSecureMaintenance,
    fact lossSource "Die Einkünfte sind weggefallen, weil die nachhaltige Deckung des konkret geprüften Bedarfs nicht erreicht wurde"
      h.occurredBecauseSustainableCoverageCouldNotBeSecured]

def HistoricalIncomeLoss.noSustainedIncome (h : HistoricalIncomeLoss) (r : Review) : Guard := .all [h.main r,
  match h.sustained with
  | .nothing confirmed => fact lossSource "Der Unterhalt konnte durch diese Tätigkeit in keinem Teil nachhaltig gesichert werden" confirmed
  | .portion .yes _ | .whole .yes => .bottom
  | .disputed => fact lossSource "Die damals tatsächlich nachhaltige Deckung ist streitig" .disputed
  | _ => gap lossSource "Das Fehlen jeder nachhaltigen Deckung aus der damaligen Erwerbstätigkeit ist geklärt"]

def HistoricalIncomeLoss.coverage (h : HistoricalIncomeLoss) : Option CoverageBasis :=
  h.lost.time.map (.sustainablySecured h.occupation.job h.assessedEarlierAt)

def HistoricalIncomeLoss.partial (h : HistoricalIncomeLoss) (r : Review) : Guard := .all [h.main r,
  match h.sustained,h.coverage with
  | .portion confirmed gapAmount,some basis =>
    let incompatible := gapAmount.amounts.any fun a =>
      (a.bound r sustainableSource basis).established && (a.coveredCents == 0 || a.fullMaintenanceCents ≤ a.coveredCents)
    if confirmed == .yes && incompatible then
      fact sustainableSource "Die bestätigte nachhaltige Teildeckung widerspricht den bezifferten Beträgen" .disputed
    else .all [
      fact sustainableSource "Positive teilweise, aber keine vollständige nachhaltige Deckung des vollen Unterhalts ist belegt" confirmed,
      gapAmount.ground r sustainableSource basis,
      .check "Die konkret bestätigten Beträge schließen eine nachhaltige Teildeckung nicht aus" (!incompatible)]
  | .nothing .yes,_ | .whole .yes,_ => .bottom
  | .disputed,_ => fact sustainableSource "Die damals tatsächlich nachhaltige Teildeckung ist streitig" .disputed
  | _,_ => gap sustainableSource "Das Vorliegen einer nur teilweisen nachhaltigen Deckung ist geklärt"]

def HistoricalIncomeLoss.partialAmount (h : HistoricalIncomeLoss) (r : Review) : Guard := .all [h.partial r,
  match h.sustained,h.coverage with
  | .portion _ figures,some basis => figures.valued r sustainableSource basis
  | _,_ => gap sustainableSource "Volle und nachhaltig gesicherte Höhe sind im konkreten Anspruchsteil beziffert"]

def HistoricalIncomeLoss.amountCents (h : HistoricalIncomeLoss) (r : Review) : Option Nat :=
  if (h.partialAmount r).established then
    match h.sustained with
    | .portion _ figures => figures.amounts.map LegalAmounts.difference
    | _ => none
  else none

def HistoricalIncomeLoss.rules (h : HistoricalIncomeLoss) (r : Review) : List (Branch String) :=
  let k := r.key.portion
  let time := some r.claimedAt
  let text := match h.amountCents r with
    | some cents => s!"Der konkret bezifferte Unterschied zwischen nachhaltig gesichertem und vollem Unterhalt beträgt {cents} Cent."
    | none => "Die Differenz aus bestätigter nachhaltiger Teildeckung und vollem Unterhalt ist beziffert."
  [emit "post-divorce-support-after-unsuccessful-sustainable-maintenance" k
      "Wegen des konkret belegten Einkommensverlusts nach gescheiterter nachhaltiger Sicherung kommt Unterhalt für den geprüften Teil in Betracht."
      [lossSource,suitableSource,circumstancesSource] (h.noSustainedIncome r) time,
   emit "post-divorce-partial-support-after-partly-sustained-maintenance" k
      "Bei lediglich teilweiser nachhaltiger Sicherung kann die Eheperson den ungedeckten Unterschied verlangen."
      [lossSource,sustainableSource] (h.partial r) time,
   emit "post-divorce-quantified-sustainably-covered-difference" k text
      [sustainableSource] (h.partialAmount r) time]

end GermanLegalLean.BGB.PostDivorceEmployment
