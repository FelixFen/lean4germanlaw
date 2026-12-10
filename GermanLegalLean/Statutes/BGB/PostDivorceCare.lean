import GermanLegalLean.Statutes.BGB.DivorceRequirements

namespace GermanLegalLean.BGB.PostDivorceCare

open FamilySupport
open MarriageImpediments (Key)
open KinshipAndParentage (Event)

abbrev selfSource := "bgb.1569.1.each-divorced-spouse-is-responsible-for-own-maintenance"
abbrev limitedSource := "bgb.1569.2.unable-spouse-can-claim-only-under-the-following-rules"
abbrev minimumSource := "bgb.1570.1.1.care-or-education-of-common-child-for-at-least-three-years-from-birth"
abbrev extendSource := "bgb.1570.1.2.equity-may-extend-childcare-maintenance"
abbrev childFactorsSource := "bgb.1570.1.3.interests-of-child-and-existing-childcare-options"
abbrev maritalFactorsSource := "bgb.1570.2.1.further-extension-for-marital-childcare-employment-and-duration"
abbrev ageSource := "bgb.1571.1.no-longer-reasonable-to-work-due-to-age-at-qualifying-time"
abbrev ageDivorceSource := "bgb.1571.1.1.1.reference-time-of-divorce"
abbrev ageCareSource := "bgb.1571.1.1.2.reference-time-of-end-of-care-or-education-of-common-child"
abbrev ageEarlierSource := "bgb.1571.1.1.3.reference-time-of-loss-of-entitlement-under-1572-or-1573"
abbrev healthSource := "bgb.1572.1.no-reasonable-work-from-qualifying-time-due-to-illness-or-infirmity"
abbrev healthDivorceSource := "bgb.1572.1.1.1.reference-time-of-divorce"
abbrev healthCareSource := "bgb.1572.1.1.2.reference-time-of-ending-care-or-education-of-common-child"
abbrev healthTrainingSource := "bgb.1572.1.1.3.reference-time-of-ending-education-training-or-retraining"
abbrev healthEarlierSource := "bgb.1572.1.1.4.reference-time-of-loss-of-a-1573-entitlement"

structure ClaimKey where
  marriage : Key
  proceeding : String
  creditor : String
  debtor : String
  portion : String
  deriving BEq, Repr

structure Review where
  key : ClaimKey
  divorce : DivorceRequirements.Case
  petition : DivorceRequirements.Petition
  ruling : DivorceRequirements.Decision
  claimedAt : Tick
  notAbleToSupportSelfInThisPortion : Evidence := .unknown
  deriving Repr

def Review.finality (r : Review) : Guard := r.ruling.dissolves r.divorce r.petition

def Review.scope (r : Review) (source : String) : Guard := .all [
  .check "Genau die beiden geschiedenen Ehegatten sind dem bezeichneten Unterhaltsteil und Scheidungsverfahren zugeordnet"
    (r.key.marriage == r.divorce.marriage && r.key.proceeding == r.divorce.proceeding &&
      r.key.marriage.contains r.key.creditor && r.key.marriage.contains r.key.debtor &&
      r.key.creditor != r.key.debtor && !r.key.portion.isEmpty && r.claimedAt ≤ r.divorce.examinedAt),
  r.finality,
  match r.ruling.legallyEffectiveFinality.time with
  | some date => .check "Der Unterhaltszeitpunkt liegt bei oder nach der Rechtskraft der Scheidung" (date ≤ r.claimedAt)
  | none => gap source "Der Eintritt der konkreten Scheidungsrechtskraft ist zeitlich nachgewiesen"]

def Review.need (r : Review) : Guard := .all [r.scope limitedSource,
  fact limitedSource "Der Ehegatte kann in dem konkret bezeichneten Teil nicht hinreichend für den eigenen Unterhalt sorgen"
    r.notAbleToSupportSelfInThisPortion]

def Review.selfRules (r : Review) : List (Branch String) :=
  let k := r.key
  [emit "post-divorce-spouse-responsible-for-own-maintenance" k.creditor
      "Jeder geschiedene Ehegatte ist grundsätzlich für den eigenen Unterhalt verantwortlich."
      [selfSource] (r.scope selfSource) (some r.claimedAt),
   emit "post-divorce-support-needs-a-specific-statutory-ground" k.portion
      "Bei nachgewiesener Unfähigkeit zur Selbstversorgung kommt ein Anspruch gegen den anderen nur aufgrund der einzelnen gesetzlichen Unterhaltstatbestände in Betracht."
      [limitedSource] r.need (some r.claimedAt)]

structure Child where
  subject : ClaimKey
  child : String
  birth : Event
  legallyCommonChild : Evidence := .unknown
  deriving Repr

def Child.inCase (c : Child) (r : Review) (t : Tick) (source : String) : Guard :=
  if c.subject != r.key then gap source "Die Elternzuordnung des Kindes gehört zu denselben Ehepersonen und zu dieser Unterhaltsfrage"
  else .all [
    .check "Das konkret benannte Kind ist von beiden früheren Ehegatten verschieden"
      (!c.child.isEmpty && !r.key.marriage.contains c.child),
    c.birth.byCutoff source "Das konkret benannte Kind ist zum maßgeblichen Zeitpunkt geboren" t,
    fact source "Das konkret bezeichnete Kind ist rechtlich gemeinschaftliches Kind beider früherer Ehegatten" c.legallyCommonChild]

structure CareFacts where
  child : Child
  assessedAt : Tick
  creditorActuallyCaresForThisChild : Evidence := .unknown
  creditorActuallyRaisesThisChild : Evidence := .unknown
  needForThisPortionLegallyDueToCareOrEducation : Evidence := .unknown
  deriving Repr

def CareFacts.basis (c : CareFacts) (r : Review) : Guard :=
  if c.assessedAt != r.claimedAt then gap minimumSource "Pflege und Erziehung werden für das Kind zum beanspruchten Unterhaltszeitpunkt beurteilt"
  else .all [r.need,c.child.inCase r r.claimedAt minimumSource,
    .any [fact minimumSource "Der konkret Berechtigte pflegt das gemeinschaftliche Kind" c.creditorActuallyCaresForThisChild,
      fact minimumSource "Der konkret Berechtigte erzieht das gemeinschaftliche Kind" c.creditorActuallyRaisesThisChild],
    fact minimumSource "Der geprüfte ungedeckte Unterhaltsteil beruht rechtlich auf genau dieser Pflege oder Erziehung"
      c.needForThisPortionLegallyDueToCareOrEducation]

structure ThreeYearPeriod where
  child : String
  parentalClaim : ClaimKey
  birthTime : Tick
  basicPeriodEndsFrom : Tick
  dateLegallyCalculated : Evidence := .unknown
  deriving Repr

def ThreeYearPeriod.within (w : ThreeYearPeriod) (c : CareFacts) (r : Review) : Guard :=
  if w.child != c.child.child || w.parentalClaim != r.key || c.child.birth.time != some w.birthTime then
    gap minimumSource "Die gesetzliche Mindestzeit gehört zur Geburt desselben gemeinschaftlichen Kindes im konkreten Fall"
  else if w.basicPeriodEndsFrom ≤ w.birthTime then
    fact minimumSource "Das eingegebene Ende des Mindestzeitraums liegt vor oder bei der bestätigten Geburt" .disputed
  else if w.dateLegallyCalculated == .yes then .all [
    fact minimumSource "Das Ende des gesetzlichen Mindestzeitraums nach der konkreten Geburt ist kalendarisch richtig bestimmt" .yes,
    .check "Der beanspruchte Zeitraum liegt innerhalb der ersten drei rechtlich vollendeten Lebensjahre"
      (w.birthTime ≤ r.claimedAt && r.claimedAt < w.basicPeriodEndsFrom)]
  else fact minimumSource "Der gesetzliche Mindestzeitraum ist für diese Geburt rechtlich berechnet"
    (if w.dateLegallyCalculated == .disputed then .disputed else .unknown)

structure ChildEquity where
  child : String
  subject : ClaimKey
  assessedAt : Tick
  childsCircumstancesTakenIntoAccount : Evidence := .unknown
  actuallyExistingCareOptionsTakenIntoAccount : Evidence := .unknown
  ongoingExtensionForThisExtentEquitable : Evidence := .unknown
  deriving Repr

def ChildEquity.justifies (e : ChildEquity) (c : CareFacts) (r : Review) : Guard :=
  if e.child != c.child.child || e.subject != r.key || e.assessedAt != r.claimedAt then
    gap childFactorsSource "Die Kindesbelange und aktuellen Betreuungsangebote betreffen dasselbe Kind und den konkret beanspruchten Zeitraum"
  else .all [
    fact childFactorsSource "Die konkret geprüften Belange des Kindes sind berücksichtigt" e.childsCircumstancesTakenIntoAccount,
    fact childFactorsSource "Die vorhandenen Möglichkeiten der Kinderbetreuung sind berücksichtigt"
      e.actuallyExistingCareOptionsTakenIntoAccount,
    fact extendSource "Die Verlängerung ist unter diesen Umständen derzeit und im beanspruchten Umfang billig"
      e.ongoingExtensionForThisExtentEquitable]

structure MaritalEquity where
  subject : ClaimKey
  child : String
  assessedAt : Tick
  maritalArrangementOfChildcareAssessed : Evidence := .unknown
  maritalArrangementOfEmploymentAssessed : Evidence := .unknown
  durationOfMarriageAssessed : Evidence := .unknown
  furtherExtensionForThisExtentEquitable : Evidence := .unknown
  deriving Repr

def MaritalEquity.justifies (e : MaritalEquity) (c : CareFacts) (r : Review) : Guard :=
  if e.subject != r.key || e.child != c.child.child || e.assessedAt != r.claimedAt then
    gap maritalFactorsSource "Die früheren ehelichen Verhältnisse gehören zu dieser Ehe, dieser Kinderbetreuung und dem maßgeblichen Forderungsteil"
  else .all [
    fact maritalFactorsSource "Die Gestaltung der Kinderbetreuung in genau dieser Ehe ist berücksichtigt"
      e.maritalArrangementOfChildcareAssessed,
    fact maritalFactorsSource "Die Gestaltung der Erwerbstätigkeit in genau dieser Ehe ist berücksichtigt"
      e.maritalArrangementOfEmploymentAssessed,
    fact maritalFactorsSource "Die Dauer der konkret aufgelösten Ehe ist berücksichtigt" e.durationOfMarriageAssessed,
    fact maritalFactorsSource "Der betreffenden Eheperson steht insoweit nach rechtlicher Billigkeitsbeurteilung eine weitere Verlängerung zu"
      e.furtherExtensionForThisExtentEquitable]

structure ChildCareReview where
  facts : CareFacts
  period : ThreeYearPeriod
  childEquity : Option ChildEquity := none
  maritalEquity : Option MaritalEquity := none
  deriving Repr

def ChildCareReview.minimum (c : ChildCareReview) (r : Review) : Guard :=
  .all [c.facts.basis r,c.period.within c.facts r]

def ChildCareReview.childExtension (c : ChildCareReview) (r : Review) : Guard :=
  .all [c.facts.basis r,.deny (c.period.within c.facts r),
    match c.childEquity with
    | some e => e.justifies c.facts r
    | none => gap childFactorsSource "Kindesbelange und tatsächlich bestehende Betreuungsmöglichkeiten sind für eine Verlängerung gewürdigt"]

def ChildCareReview.maritalExtension (c : ChildCareReview) (r : Review) : Guard :=
  .all [c.facts.basis r,.deny (c.period.within c.facts r),
    match c.maritalEquity with
    | some e => e.justifies c.facts r
    | none => gap maritalFactorsSource "Eheliche Aufgabenteilung und Ehedauer sind für die konkrete Verlängerung gewürdigt"]

def ChildCareReview.ground (c : ChildCareReview) (r : Review) : Guard :=
  .any [c.minimum r,c.childExtension r,c.maritalExtension r]

def ChildCareReview.rules (c : ChildCareReview) (r : Review) : List (Branch String) :=
  let name := r.key.portion
  let time := some r.claimedAt
  [emit "post-divorce-childcare-minimum-maintenance-period" name
      "Die Pflege oder Erziehung des gemeinschaftlichen Kindes trägt den Betreuungsunterhalt innerhalb der gesetzlichen Mindestzeit ab Geburt."
      [minimumSource,limitedSource] (c.minimum r) time,
   emit "post-divorce-childcare-child-related-equitable-extension" name
      "Die konkret beurteilten Kindesbelange und Betreuungsmöglichkeiten tragen eine Verlängerung im geprüften Umfang."
      [minimumSource,extendSource,childFactorsSource,limitedSource] (c.childExtension r) time,
   emit "post-divorce-childcare-marriage-related-equitable-extension" name
      "Die eheliche Gestaltung von Kinderbetreuung und Erwerbstätigkeit und die Dauer der Ehe tragen die besondere Verlängerung."
      [minimumSource,maritalFactorsSource,limitedSource] (c.maritalExtension r) time]

inductive EarlierGround where
  | childcare | age | illness | employment | training | hardship
  deriving BEq, Repr

inductive TrainingKind where
  | education | furtherEducation | retraining
  deriving Repr

structure CareEnded where
  child : Child
  ended : Event
  actualEndOfCreditorCareOrEducation : Evidence := .unknown
  deriving Repr

structure TrainingEnded where
  subject : ClaimKey
  specificTraining : String
  kind : TrainingKind
  ended : Event
  finalLegallyRelevantEndForThisSpouse : Evidence := .unknown
  deriving Repr

structure FormerClaimEnded where
  subject : ClaimKey
  priorClaim : String
  ground : EarlierGround
  ended : Event
  priorSupportActuallyApplicableUnderThisSpecificGround : Evidence := .unknown
  legalConditionsOfThisGroundActuallyCeased : Evidence := .unknown
  deriving Repr

inductive Commencement where
  | divorce
  | childcare (history : CareEnded)
  | training (history : TrainingEnded)
  | earlier (history : FormerClaimEnded)
  deriving Repr

def Commencement.event (a : Commencement) (r : Review) : Event :=
  match a with
  | .divorce => r.ruling.legallyEffectiveFinality
  | .childcare h => h.ended
  | .training t => t.ended
  | .earlier h => h.ended

def Commencement.source (a : Commencement) (illness : Bool) : String :=
  match a,illness with
  | .divorce,false => ageDivorceSource
  | .divorce,true => healthDivorceSource
  | .childcare _,false => ageCareSource
  | .childcare _,true => healthCareSource
  | .training _,false => ageSource
  | .training _,true => healthTrainingSource
  | .earlier _,false => ageEarlierSource
  | .earlier _,true => healthEarlierSource

def Commencement.qualified (a : Commencement) (r : Review) (illness : Bool) : Guard :=
  let source := a.source illness
  .all [r.scope source,
    (a.event r).byCutoff source "Der gesetzlich bezeichnete Einsatzzeitpunkt ist tatsächlich eingetreten" r.claimedAt,
    (match (a.event r).time,r.ruling.legallyEffectiveFinality.time with
     | some start,some divorceDate => .check "Der konkrete Einsatzzeitpunkt betrifft die Zeit bei oder nach Eintritt der Scheidungsrechtskraft"
       (divorceDate ≤ start)
     | _,_ => gap source "Einsatzzeitpunkt und Scheidungsrechtskraft sind zueinander zeitlich zugeordnet"),
    match a with
    | .divorce => .top
    | .childcare h =>
      match h.ended.time with
      | some d => .all [h.child.inCase r d source,
        fact source "Die konkrete Pflege oder Erziehung des gemeinschaftlichen Kindes durch den Berechtigten ist tatsächlich beendet"
          h.actualEndOfCreditorCareOrEducation]
      | none => gap source "Das konkrete Betreuungsgeschehen und sein Ende gehören zur selben Vorgeschichte"
    | .training t =>
      if !illness then .bottom
      else if t.subject != r.key then gap source "Das Ende der Bildung gehört zum selben geschiedenen Ehegatten und der Unterhaltsgeschichte"
      else .all [.check "Ausbildung, Fortbildung oder Umschulung ist konkret bezeichnet" !t.specificTraining.isEmpty,
        fact source "Die dem geschiedenen Ehegatten zugeordnete Ausbildung, Fortbildung oder Umschulung ist rechtlich maßgeblich beendet"
          t.finalLegallyRelevantEndForThisSpouse]
    | .earlier h =>
      if h.subject != r.key then gap source "Der Wegfall des früheren Unterhaltsanspruchs ist demselben Berechtigten und Lebenssachverhalt zugeordnet"
      else .all [
        .check "Der rechtlich kennzeichnete frühere Unterhaltsgrund ist der für diese Anschlussnorm genannte Tatbestand"
          (!h.priorClaim.isEmpty && (h.ground == .employment || (!illness && h.ground == .illness))),
        fact source "Der Unterhalt war nach der konkret benannten vorherigen Vorschrift tatsächlich zu gewähren"
          h.priorSupportActuallyApplicableUnderThisSpecificGround,
        fact source "Die gesetzlichen Voraussetzungen des genannten vorherigen Unterhaltsgrunds sind wirklich entfallen"
          h.legalConditionsOfThisGroundActuallyCeased]]

structure AgeMaintenance where
  subject : ClaimKey
  anchor : Commencement
  inabilityFoundAt : Tick
  assessedAt : Tick
  workNoLongerReasonablyExpectedDueToAgeAtEntry : Evidence := .unknown
  laterRelevantInabilityAlreadyCausedByThatAgeContinuesForThisExtent : Evidence := .unknown
  deriving Repr

def AgeMaintenance.ground (a : AgeMaintenance) (r : Review) : Guard :=
  if a.subject != r.key || a.assessedAt != r.claimedAt || (a.anchor.event r).time != some a.inabilityFoundAt then
    gap ageSource "Die altersbedingt fehlende Erwerbserwartung ist dem genauen Einsatzzeitpunkt und dem konkreten Unterhaltsteil zugeordnet"
  else .all [r.need,a.anchor.qualified r false,
    fact ageSource "Beim qualifizierten Ereignis konnte vom geschiedenen Ehegatten wegen seines Alters Erwerbstätigkeit insoweit nicht mehr erwartet werden"
      a.workNoLongerReasonablyExpectedDueToAgeAtEntry,
    if a.inabilityFoundAt == a.assessedAt then .top
    else fact ageSource "Für den beanspruchten Unterhaltsteil besteht die einschlägige altersbedingte Einschränkung beim späteren Prüfzeitpunkt fort"
      a.laterRelevantInabilityAlreadyCausedByThatAgeContinuesForThisExtent]

def AgeMaintenance.rule (a : AgeMaintenance) (r : Review) : Branch String :=
  emit "post-divorce-age-maintenance-at-statutory-reference-time" r.key.portion
    "Im geprüften Umfang trägt die beim gesetzlich bezeichneten Ereignis bereits bestehende altersbedingte Einschränkung den Unterhaltsgrund."
    [ageSource,a.anchor.source false,limitedSource] (a.ground r) (some r.claimedAt)

inductive ImpairmentKind where
  | illness | infirmity | physicalWeakness | mentalWeakness
  deriving Repr

structure HealthMaintenance where
  subject : ClaimKey
  anchor : Commencement
  inabilityFoundAt : Tick
  assessedThrough : Tick
  cause : ImpairmentKind
  concreteCondition : String
  provesInabilityToWorkUnderThisConditionFromEntryAndThroughAssessment : Evidence := .unknown
  deriving Repr

def HealthMaintenance.ground (h : HealthMaintenance) (r : Review) : Guard :=
  if h.subject != r.key || h.assessedThrough != r.claimedAt || (h.anchor.event r).time != some h.inabilityFoundAt then
    gap healthSource "Die gesundheitliche Einschränkung ist an denselben gesetzlichen Einsatzzeitpunkt und denselben Unterhaltsteil gebunden"
  else .all [r.need,h.anchor.qualified r true,
    .check "Die einschlägige Krankheit, das Gebrechen oder die Schwäche dieser Person ist konkret identifiziert" !h.concreteCondition.isEmpty,
    fact healthSource "Wegen der konkret rechtlich bewerteten Einschränkung ist Erwerbstätigkeit seit dem Einsatzzeitpunkt im beanspruchten Umfang durchgängig nicht zu erwarten"
      h.provesInabilityToWorkUnderThisConditionFromEntryAndThroughAssessment]

def ImpairmentKind.label : ImpairmentKind → String
  | .illness => "Krankheit"
  | .infirmity => "anderes Gebrechen"
  | .physicalWeakness => "Schwäche der körperlichen Kräfte"
  | .mentalWeakness => "Schwäche der geistigen Kräfte"

def HealthMaintenance.rule (h : HealthMaintenance) (r : Review) : Branch String :=
  emit "post-divorce-health-maintenance-from-statutory-reference-time" r.key.portion
    s!"{h.cause.label} trägt den Unterhaltsgrund im konkret geprüften Umfang seit dem zugeordneten gesetzlichen Einsatzzeitpunkt."
    [healthSource,h.anchor.source true,limitedSource] (h.ground r) (some r.claimedAt)

end GermanLegalLean.BGB.PostDivorceCare
