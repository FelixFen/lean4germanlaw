import GermanLegalLean.Statutes.BGB.MaintenanceOutsideMarriage
import GermanLegalLean.Statutes.BGB.MaintenanceWaiverAndDeath

namespace GermanLegalLean.BGB.ChildbirthMaintenance

open MaintenanceOutsideMarriage (FamilyKey FamilyScope)
open RelativeSupport (AtClaim Review Measured)
open MaintenancePerformance (DatedClaimEvent atOrBefore)
open MaintenanceArrears (Hindrance SpecialNeed TriggerFile RetrospectiveClaim)
open MaintenanceWaiverAndDeath (PartyDeath)
open Deadlines (Date)
open FamilySupport (fact gap)
open Obligations (Datum)

abbrev basicSource := "bgb.1615l.1.1.six-weeks-before-and-eight-weeks-after-birth"
abbrev medicalCostSource := "bgb.1615l.1.2.pregnancy-or-childbirth-costs-outside-the-main-period"
abbrev healthSource := "bgb.1615l.2.1.incapacity-to-work-due-to-pregnancy-or-related-illness"
abbrev careSource := "bgb.1615l.2.2.employment-not-reasonably-expected-because-of-child-care"
abbrev earliestSource := "bgb.1615l.2.3.period-starts-no-earlier-than-four-months-before-birth"
abbrev minimumYearsSource := "bgb.1615l.2.3.entitlement-continues-at-least-three-years-after-birth"
abbrev equitySource := "bgb.1615l.2.4.extension-where-equitable"
abbrev interestsSource := "bgb.1615l.2.5.child-interests-considered-in-the-equity-review"
abbrev careOptionsSource := "bgb.1615l.2.5.available-childcare-options-considered"
abbrev analogousRulesSource := "bgb.1615l.3.1.relative-maintenance-law-applies-accordingly"
abbrev prioritySource := "bgb.1615l.3.2.father-ranks-before-mothers-relatives"
abbrev arrearsSource := "bgb.1615l.3.3.section-1613-paragraph-two-applies-accordingly"
abbrev preservesSource := "bgb.1615l.3.4.claim-does-not-expire-on-fathers-death"
abbrev fatherCareSource := "bgb.1615l.4.1.fathers-childcare-claim-against-mother"
abbrev fatherReferencesSource := "bgb.1615l.4.2.paragraph-three-applies-accordingly-to-the-father"

inductive BirthPurpose where | normalPeriod | specialCosts | healthExtension | childCare | burial
  deriving BEq, Repr

inductive BirthKind where | live | stillborn
  deriving BEq, Repr

structure MiscarriageApplication where
  context : AtClaim
  purpose : BirthPurpose
  reference : String
  dateAdjustedToTheConcreteComparison : Date
  specificallyEquivalentUnder1615n : Evidence := .unknown
  deriving Repr

inductive BirthRecord where
  | anticipated (expected : Date) (legallyAssignedToThisPregnancyAndAssessment : Evidence)
  | occurred (event : DatedClaimEvent) (kind : BirthKind) (actuallyAttributedToThisMotherAndChild : Evidence)
  | miscarriage (event : DatedClaimEvent) (actuallyAttributedToThisPregnancy : Evidence)
      (adaptation : Datum MiscarriageApplication)
  | unknown | disputed
  deriving Repr

structure BirthContext where
  scope : FamilyScope
  birth : BirthRecord
  assessedDay : Date
  calendarDayPreciselyAssignedToThisPart : Evidence := .unknown
  deriving Repr

def BirthContext.bound (c : BirthContext) (r : Review) (s : String) : Guard := .all [
  c.scope.applies r,
  fact s "Der geprüfte Kalendertag und die konkrete Schwangerschaft oder Geburt gehören zum genau bezeichneten Unterhaltsteil"
    c.calendarDayPreciselyAssignedToThisPart]

def BirthContext.withReferenceDay (c : BirthContext) (r : Review) (q : BirthPurpose) (s : String)
    (next : Date → Guard) : Guard :=
  let qualified := c.bound r s
  if !qualified.established then qualified
  else match c.birth with
    | .anticipated expected tied =>
      let expectedBirth := Guard.all [
        .check "Der vorgeburtliche Leistungszeitpunkt liegt vor dem konkret erwarteten Geburtstermin"
          (c.assessedDay != expected && atOrBefore c.assessedDay expected),
        fact s "Der erwartete Geburtstermin ist der konkret bezeichneten Schwangerschaft und der maßgeblichen vorgeburtlichen rechtlichen Prüfung zugeordnet" tied]
      if expectedBirth.established then .all [qualified,expectedBirth,next expected] else expectedBirth
    | .occurred d _ tied =>
      let occurrence := Guard.all [d.bound r s "Tatsächlich belegter Zeitpunkt der Geburt dieses Kindes",
        fact s "Die belegte Geburt gehört zu genau dieser Mutter und diesem Kind" tied,
        if c.assessedDay == d.date then .top
        else if atOrBefore c.assessedDay d.date then
          .check "Unterhaltszeitpunkt vor dem Geburtstag hat keine nachgelagerte Ereignismarke" (r.claimedAt ≤ d.event.atTime)
        else .check "Unterhaltszeitpunkt nach dem Geburtstag hat keine frühere Ereignismarke" (d.event.atTime ≤ r.claimedAt)]
      if occurrence.established then .all [qualified,occurrence,next d.date] else occurrence
    | .miscarriage d established adaptation =>
      let active := Guard.all [d.bound r s "Der Fall der konkret bezeichneten Fehlgeburt ist tatsächlich eingetreten",
        fact s "Das medizinisch und rechtlich beurteilte Ereignis gehört genau zur in Betracht kommenden Schwangerschaft" established]
      if !active.established then active
      else adaptation.checked "Konkrete Zuordnung des sinngemäß anzuwendenden Regelungszwecks bei einer Fehlgeburt" [s] fun a =>
        if !a.context.matches r || a.purpose != q || a.reference.isEmpty then
          gap s "Sinngemäße Anwendung wurde für genau diese konkrete Anspruchsart und ihren kalendarischen Bezug geprüft"
        else
          let scope := fact s "Die Rechtsgrundlage trägt die sinngemäße Anwendung mit genau diesem maßgeblichen Zeitanknüpfungspunkt"
            a.specificallyEquivalentUnder1615n
          if scope.established then .all [qualified,active,scope,next a.dateAdjustedToTheConcreteComparison] else scope
    | .unknown => gap s "Maßgebliche tatsächliche Geburt, vorgeburtlicher Termin oder besonderer Geburtsausgang"
    | .disputed => fact s "Maßgebliche Geburts- oder Schwangerschaftsakte ist streitig" .disputed

def firstBasicDay (birth : Date) : Date := birth.addDays (-42)
def lastBasicDay (birth : Date) : Date := birth.addDays 56

def basicWindow (birth day : Date) : Bool :=
  atOrBefore (firstBasicDay birth) day && atOrBefore day (lastBasicDay birth)

def BirthContext.mothersReceivesFromFather (c : BirthContext) (r : Review) (s : String) : Guard := .all [
  c.bound r s,
  .check "Die Mutter fordert für sich gesetzlichen Unterhalt vom Vater dieses Kindes"
    (r.key.creditor == c.scope.family.mother && r.key.debtor == c.scope.family.father)]

def BirthContext.basicSupport (c : BirthContext) (r : Review) : Guard := .all [
  c.mothersReceivesFromFather r basicSource,
  c.withReferenceDay r .normalPeriod basicSource fun birth =>
    .check "Der geprüfte Tag liegt in den sechs Wochen vor oder bis acht Wochen nach der Geburt und im zugeordneten Geburtszeitraum"
      (basicWindow birth c.assessedDay)]

inductive MedicalCause where | pregnancy | childbirth
  deriving BEq, Repr

structure MedicalCost where
  context : AtClaim
  family : FamilyKey
  arising : DatedClaimEvent
  expense : String
  cause : MedicalCause
  expenseActuallyDueToThisExactPregnancyOrDelivery : Evidence := .unknown
  claimedCosts : Measured
  deriving Repr

def MedicalCost.withAmount (m : MedicalCost) (c : BirthContext) (r : Review) (next : Nat → Guard) : Guard :=
  if m.family != c.scope.family || !m.context.matches r then
    gap medicalCostSource "Kostenakte betrifft genau diese Schwangerschaft oder Entbindung und den konkreten Anspruchsteil"
  else
    let base := Guard.all [
      c.mothersReceivesFromFather r medicalCostSource,
      m.arising.bound r medicalCostSource "Tatsächlich entstandene individuell bestätigte Kosten",
      .check "Konkret bezeichnete Kostenposition ist dem beurteilten Entstehungstag und Unterhaltsteil zugeordnet"
        (!m.expense.isEmpty && m.arising.date == c.assessedDay && m.arising.event.atTime == r.claimedAt),
      fact medicalCostSource "Genau diese Kosten beruhen auf der konkret bezeichneten Schwangerschaft oder Entbindung"
        m.expenseActuallyDueToThisExactPregnancyOrDelivery,
      m.claimedCosts.checked r medicalCostSource "Konkrete Kosten sind dem geltend gemachten Unterhaltsteil betragsmäßig zugeordnet"]
    if !base.established then base
    else c.withReferenceDay r .specialCosts medicalCostSource fun birth => .all [
      base,
      .check "Die außerhalb des allgemeinen Zeitraums entstandene konkret zugeordnete Kostenposition ist positiv"
        (!basicWindow birth m.arising.date && m.claimedCosts.cents > 0),
      (if m.cause == .childbirth then
        .check "Die der Entbindung zugerechneten Kosten entstanden nicht vor der belegten Entbindung" (atOrBefore birth m.arising.date)
      else .top),
      next m.claimedCosts.cents]

inductive WorkIncapacityCause where | pregnancy | pregnancyRelatedIllness | birthRelatedIllness
  deriving BEq, Repr

structure WorkIncapacity where
  context : AtClaim
  family : FamilyKey
  cause : WorkIncapacityCause
  exactMedicalCondition : String
  notWorkingBecauseOfEstablishedIncapacity : Evidence := .unknown
  medicalGroundLinkedToThisPregnancyOrChildbirth : Evidence := .unknown
  deriving Repr

structure ChildCareReview where
  context : AtClaim
  family : FamilyKey
  providingCare : String
  actuallyCaringFrom : DatedClaimEvent
  careConnectedToThisChildAndClaimedDay : Evidence := .unknown
  employmentCannotReasonablyBeExpectedDueToCare : Evidence := .unknown
  afterBirthAtSharedMarker : Evidence := .unknown
  deriving Repr

inductive FatherBeginning where
  | fromActualCare | afterMothersEightWeekPeriod | unresolved
  deriving Repr

structure EquityExtension where
  context : AtClaim
  family : FamilyKey
  issue : String
  allRelevantChildInterestsConsidered : Evidence := .unknown
  existingCareOptionsConsidered : Evidence := .unknown
  reasonableExtentAndDurationInThisCase : Evidence := .unknown
  deriving Repr

def EquityExtension.applies (e : EquityExtension) (c : BirthContext) (r : Review) : Guard :=
  if !e.context.matches r || e.family != c.scope.family then gap equitySource "Billigkeitsprüfung betrifft genau die konkret beurteilte Elternrolle und dasselbe Kind"
  else .all [
    .check "Die konkret geprüfte Dauer oder Reichweite der Billigkeitsverlängerung ist ausgewiesen" !e.issue.isEmpty,
    fact interestsSource "Die konkret relevanten Belange dieses Kindes sind bei der rechtlichen Billigkeitsabwägung berücksichtigt" e.allRelevantChildInterestsConsidered,
    fact careOptionsSource "Die tatsächlich bestehenden und zugänglichen Möglichkeiten der Kinderbetreuung sind in die konkrete Entscheidung einbezogen" e.existingCareOptionsConsidered,
    fact equitySource "Genau für den konkret beurteilten Zeitraum und Umfang gebietet die Billigkeit eine Verlängerung des Unterhalts"
      e.reasonableExtentAndDurationInThisCase]

def earliestExpandedDay (birth : Date) : Date := birth.addMonthsClip (-4)

private def BirthContext.duration (c : BirthContext) (r : Review) (birth : Date) (extension : Datum EquityExtension) : Guard :=
  if !atOrBefore (earliestExpandedDay birth) c.assessedDay then
    .check "Der erweiterte Unterhalt beginnt frühestens vier Monate vor dem maßgeblichen Geburtstermin" false
  else match Deadlines.periodEnd birth .duringDay (.years 3) with
    | .error _ => gap minimumYearsSource "Das Ende der rechtlich bestimmten Dreijahresphase ist im konkret verwendeten Kalender ermittelbar"
    | .ok ordinary =>
      if atOrBefore c.assessedDay ordinary.lastDay then
        .check "Innerhalb der gesetzlich bestimmten Grunddauer ist für diesen Anspruchsteil kein Nachweis einer Billigkeitsverlängerung erforderlich" true
      else extension.checked "Konkrete Billigkeitsprüfung für die beantragte Verlängerung nach Ablauf der Grunddauer" [equitySource]
        (·.applies c r)

def WorkIncapacity.support (w : WorkIncapacity) (c : BirthContext) (r : Review) (extend : Datum EquityExtension) : Guard :=
  if w.family != c.scope.family || !w.context.matches r then gap healthSource "Arbeitsunfähigkeit betrifft genau diese Mutter und ihren hier bezogenen Unterhaltsteil"
  else .all [
    c.mothersReceivesFromFather r healthSource,
    .check "Schwangerschaft oder konkret darauf bezogene medizinische Beeinträchtigung ist bezeichnet" !w.exactMedicalCondition.isEmpty,
    fact healthSource "Die Mutter geht wegen der konkret belegten gesundheitlichen Unfähigkeit keiner Erwerbstätigkeit nach"
      w.notWorkingBecauseOfEstablishedIncapacity,
    fact healthSource "Die konkrete Arbeitsunfähigkeit beruht rechtlich auf der bezeichneten Schwangerschaft oder einer von ihr oder der Entbindung verursachten Krankheit"
      w.medicalGroundLinkedToThisPregnancyOrChildbirth,
    c.withReferenceDay r .healthExtension healthSource fun birth => .all [
      .check "Die beurteilte Erwerbsunfähigkeit trägt den hier geprüften Anspruch über den üblichen Geburtszeitraum hinaus"
        (!basicWindow birth c.assessedDay),
      (if w.cause == .birthRelatedIllness then
        .check "Eine durch die Entbindung verursachte Krankheit folgt dem konkret geprüften Geburtszeitpunkt" (atOrBefore birth c.assessedDay)
      else .top),
      c.duration r birth extend]]

private def ChildCareReview.actualCare (a : ChildCareReview) (c : BirthContext) (r : Review) : Guard :=
  if !a.context.matches r || a.family != c.scope.family then
    gap careSource "Betreuung bezieht sich auf genau dieses Kind und die beurteilte Person und Zeit"
  else
    let care := Guard.all [
      a.actuallyCaringFrom.bound r careSource "Die konkrete Betreuung des Kindes ist tatsächlich aufgenommen",
      fact careSource "Die Pflege oder Erziehung betrifft dasselbe Kind und den konkret geltend gemachten Leistungstag"
        a.careConnectedToThisChildAndClaimedDay,
      fact careSource "Von der genau betreuenden Person kann wegen dieser konkreten Pflege oder Erziehung keine Erwerbstätigkeit erwartet werden"
        a.employmentCannotReasonablyBeExpectedDueToCare]
    if !care.established then care
    else match c.birth with
      | .occurred actual .live _ =>
        let specific := actual.bound r careSource "Lebendgeburt des konkret betreuten Kindes"
        if !specific.established then specific
        else if actual.event.name == a.actuallyCaringFrom.event.name &&
            (actual.event.atTime != a.actuallyCaringFrom.event.atTime || actual.date != a.actuallyCaringFrom.date) then
          fact careSource "Geburt und Betreuungsbeginn sind unter derselben Ereigniskennung widersprüchlich datiert" .disputed
        else .all [care,specific,
          .check "Der konkret belegte Betreuungsbeginn liegt nach der Geburt und bis zum beurteilten Leistungstag"
            (atOrBefore actual.date a.actuallyCaringFrom.date && atOrBefore a.actuallyCaringFrom.date c.assessedDay &&
              actual.event.atTime ≤ a.actuallyCaringFrom.event.atTime && a.actuallyCaringFrom.event.atTime ≤ r.claimedAt),
          if actual.event.atTime == a.actuallyCaringFrom.event.atTime then
            fact careSource "Die konkret ausgewiesene Betreuung folgt bei gemeinsamer Zeitmarke der Lebendgeburt" a.afterBirthAtSharedMarker
          else .top]
      | .occurred _ .stillborn _ | .miscarriage .. => .check "Die beurteilte Pflege oder Erziehung betrifft das lebend geborene Kind dieses Anspruchsteils" false
      | .anticipated .. | .unknown => gap careSource "Tatsächliche Lebendgeburt und Betreuung des beurteilten Kindes"
      | .disputed => fact careSource "Lebendgeburt dieses betreuten Kindes ist streitig" .disputed

def ChildCareReview.mothersCareSupport (a : ChildCareReview) (c : BirthContext) (r : Review) (extend : Datum EquityExtension) : Guard := .all [
  c.mothersReceivesFromFather r careSource,
  .check "Die konkret betreuende Person ist hier die unterhaltsberechtigte Mutter" (a.providingCare == c.scope.family.mother),
  a.actualCare c r,
  c.withReferenceDay r .childCare careSource fun birth => .all [
    .check "Der Anspruch wegen Betreuung der Mutter wird hier für den Abschnitt über den gewöhnlichen Geburtszeitraum hinaus geprüft"
      (!basicWindow birth c.assessedDay),
    c.duration r birth extend]]

def ChildCareReview.fathersCareSupport (a : ChildCareReview) (c : BirthContext) (r : Review) (extend : Datum EquityExtension)
    (interpretation : FatherBeginning) : Guard := .all [
  c.bound r fatherCareSource,
  .check "Der tatsächlich betreuende Vater verlangt im konkret erfassten Familienverhältnis Unterhalt von der Mutter"
    (a.providingCare == c.scope.family.father && a.providingCare == r.key.creditor && r.key.debtor == c.scope.family.mother),
  a.actualCare c r,
  c.withReferenceDay r .childCare fatherCareSource fun birth => .all [
    (if !basicWindow birth c.assessedDay then .top else
      match interpretation with
      | .fromActualCare => .check "Für die hier gewählte Auslegung kann der Vater den Betreuungsanspruch bereits bei tatsächlich begonnener Betreuung geltend machen" true
      | .afterMothersEightWeekPeriod => .check "Für die hier gewählte Auslegung greift zunächst noch die gesetzliche Grundzeit der Mutter" false
      | .unresolved => gap fatherCareSource "Zeitlicher Beginn des Anspruchs des Vaters während des vor- und nachgeburtlichen Grundzeitraums in diesem Auslegungsmodell"),
    c.duration r birth extend]]

inductive ChildbirthGround where
  | basic
  | medical (m : MedicalCost)
  | health (w : WorkIncapacity) (extend : Datum EquityExtension)
  | mothersCare (a : ChildCareReview) (extend : Datum EquityExtension)
  | fathersCare (a : ChildCareReview) (extend : Datum EquityExtension) (interpretation : FatherBeginning)
  deriving Repr

def ChildbirthGround.qualifies (g : ChildbirthGround) (c : BirthContext) (r : Review) : Guard :=
  match g with
  | .basic => c.basicSupport r
  | .medical m => m.withAmount c r (fun _ => .top)
  | .health w e => w.support c r e
  | .mothersCare a e => a.mothersCareSupport c r e
  | .fathersCare a e mode => a.fathersCareSupport c r e mode

def ChildbirthGround.fatherClaims : ChildbirthGround → Bool
  | .fathersCare .. => true
  | _ => false

def ChildbirthGround.analogySource (g : ChildbirthGround) (anchor : String) : List String :=
  if g.fatherClaims then [anchor,fatherReferencesSource] else [anchor]

structure AnalogousFinancialReview where
  context : AtClaim
  benefitBeforeOwnResources : Measured
  legallyAvailableOwnResources : Measured
  debtorCapacityForThisDuty : Measured
  generalCriteriaLegallyApplyToThisPreciseBirthClaim : Evidence := .unknown
  deriving Repr

def AnalogousFinancialReview.withAmount (a : AnalogousFinancialReview) (g : ChildbirthGround) (c : BirthContext) (r : Review)
    (next : Nat → Guard) : Guard :=
  if !a.context.matches r then gap analogousRulesSource "Bedarf und Leistungsfähigkeit sind in gerade diesem Geburtsunterhaltsanspruch zu beurteilen"
  else
    let sources := g.analogySource analogousRulesSource
    let base := Guard.all [g.qualifies c r,
      .fact "Rechtlich entsprechend einschlägige Vorschriften über den Verwandtenunterhalt sind für diesen Anspruch ausgewiesen"
        a.generalCriteriaLegallyApplyToThisPreciseBirthClaim sources,
      a.benefitBeforeOwnResources.checked r analogousRulesSource "Rechtlich bestimmter Ausgangsbedarf",
      a.legallyAvailableOwnResources.checked r analogousRulesSource "Genau diesem Bedarf zuzuordnende eigene Mittel",
      a.debtorCapacityForThisDuty.checked r analogousRulesSource "Genau dieser gesetzlichen Pflicht zuzurechnende Leistungsfähigkeit"]
    if !base.established then base
    else .all [base,
      match g with
      | .medical cost => cost.withAmount c r fun proved => .check "Ausgangsbedarf für genau diese Kostenposition übersteigt die nachgewiesenen Kosten nicht"
          (a.benefitBeforeOwnResources.cents ≤ proved)
      | _ => .top,
      next (min a.debtorCapacityForThisDuty.cents (a.benefitBeforeOwnResources.cents - a.legallyAvailableOwnResources.cents))]

structure RelatedPriority where
  context : AtClaim
  relative : String
  scopeNote : String
  relativeOfThisCreditorOtherwiseActuallyOwes : Evidence := .unknown
  deriving Repr

def RelatedPriority.prioritizesOtherParent (a : RelatedPriority) (g : ChildbirthGround) (c : BirthContext) (r : Review) : Guard :=
  if !a.context.matches r then gap prioritySource "Vorrang betrifft genau diese Unterhaltsforderung und den beurteilten Zeitpunkt"
  else .all [g.qualifies c r,
    .check "Die verglichene Unterhaltspflicht eines konkret bezeichneten anderen Verwandten gehört zur Familie des Berechtigten"
      (!a.relative.isEmpty && !a.scopeNote.isEmpty && a.relative != r.key.creditor && a.relative != r.key.debtor),
    .fact "Die andere konkret beurteilte Person ist rechtlich ein Verwandter des Berechtigten und kommt für diese Leistung selbständig als Unterhaltspflichtige in Betracht"
      a.relativeOfThisCreditorOtherwiseActuallyOwes (g.analogySource prioritySource)]

inductive PastException where
  | exceptionalNeed (n : SpecialNeed) (triggers : TriggerFile)
  | prevented (h : Hindrance)
  deriving Repr

def ChildbirthGround.withPastException (g : ChildbirthGround) (c : BirthContext) (r : Review) (q : RetrospectiveClaim)
    (exception : PastException) : Guard :=
  let ground := g.qualifies c r
  if !ground.established then ground
  else if q.dayOfClaimedPortion != c.assessedDay then
    gap arrearsSource "Rückwirkender Unterhalt wird für denselben in der Geburtsunterhaltsprüfung festgestellten Leistungstag geltend gemacht"
  else
    let basis : MaintenancePerformance.Basis := .determined r.context "Im konkreten Fall geprüfter Anspruch nach § 1615l BGB" .yes
    .all [ground,
      .fact "Der gesetzliche Weg für Sonderbedarf oder Hindernis aus § 1613 Abs. 2 ist auf den konkret geprüften Anspruch bezogen" .yes
        (g.analogySource arrearsSource),
      match exception with
      | .exceptionalNeed n events => n.mayDemandForPast events q r basis
      | .prevented h => h.mayDemandForPast q r basis]

structure ParentDeathReview where
  theDeath : PartyDeath
  priorClaimActuallyExistedBeforeDeath : Evidence := .unknown
  deriving Repr

private def ParentDeathReview.consistentWithBirth (d : ParentDeathReview) (c : BirthContext) : Guard :=
  let actual := match c.birth with
    | .occurred birth _ .yes | .miscarriage birth .yes _ => some birth
    | _ => none
  match actual with
  | some birth =>
    let death := d.theDeath.death
    if birth.event.established == .yes && death.event.established == .yes && birth.event.name == death.event.name &&
        (birth.date != death.date || birth.event.atTime != death.event.atTime) then
      fact preservesSource "Geburt oder Fehlgeburt und der Tod des verpflichteten Elternteils sind unter derselben Kennung widersprüchlich datiert" .disputed
    else .top
  | none => .top

def ParentDeathReview.doesNotExtinguish (d : ParentDeathReview) (g : ChildbirthGround) (c : BirthContext) (r : Review) : Guard := .all [
  g.qualifies c r,d.theDeath.occurred r preservesSource,
  d.consistentWithBirth c,
  .check "Verstorben ist genau der nach der geprüften Rollenverteilung unterhaltspflichtige andere Elternteil" (d.theDeath.side == .debtor),
  .fact "Der konkret bezeichnete zuvor bestehende Anspruch erlischt mit dem Tod des verpflichteten Elternteils nicht"
    d.priorClaimActuallyExistedBeforeDeath (g.analogySource preservesSource)]

end GermanLegalLean.BGB.ChildbirthMaintenance
