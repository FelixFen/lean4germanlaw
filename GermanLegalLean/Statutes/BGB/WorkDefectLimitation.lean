import GermanLegalLean.Statutes.BGB.WorkDefects
import GermanLegalLean.Statutes.BGB.Limitation
import GermanLegalLean.Statutes.BGB.LimitationEffects

namespace GermanLegalLean.BGB.WorkDefectLimitation

open WorkContracts WorkDefects
open AvoidanceGrounds (Moment Observation)
open Deadlines (Date)
open Obligations (Datum)

abbrev claimsSource := "bgb.634a.1.claims-for-cure-expenses-and-compensation"
abbrev thingSource := "bgb.634a.1.1.two-years-for-work-on-things"
abbrev structureSource := "bgb.634a.1.2.five-years-for-construction-work"
abbrev residualSource := "bgb.634a.1.3.regular-period-for-other-work"
abbrev startSource := "bgb.634a.2.1.special-period-begins-with-acceptance"
abbrev fraudSource := "bgb.634a.3.1.regular-period-on-fraudulent-concealment"
abbrev constructionFloorSource := "bgb.634a.3.2.construction-period-as-minimum"
abbrev withdrawalSource := "bgb.634a.4.1.section-218-for-withdrawal"
abbrev withholdingSource := "bgb.634a.4.2.customer-retains-price-to-counterfactual-extent"
abbrev contractorSource := "bgb.634a.4.3.contractor-withdrawal-after-withholding"
abbrev reductionSource := "bgb.634a.5.1.section-218-and-price-withholding-for-reduction"

inductive ThingActivity where
  | manufacture | maintenance | alteration
  deriving Repr

inductive ThingWork where
  | direct (activity : ThingActivity)
  | planning (activity : ThingActivity)
  | supervision (activity : ThingActivity)
  deriving Repr

inductive ConstructionWork where
  | building | planningForBuilding | supervisionForBuilding
  deriving Repr

inductive WorkGroup where
  | thing (specifiedThing : String) (work : ThingWork) (qualifies constructionPriorityExcluded : Evidence)
  | construction (building : String) (work : ConstructionWork) (qualifies : Evidence)
  | other (doesNotFallWithinEitherSpecialGroup : Evidence)
  | unknown | disputed
  deriving Repr

inductive PeriodGroup where
  | twoYears | fiveYears | regular
  deriving Repr

def PeriodGroup.source : PeriodGroup → String
  | .twoYears => thingSource
  | .fiveYears => structureSource
  | .regular => residualSource

def WorkGroup.inGroup (w : WorkGroup) (group : PeriodGroup) : Guard :=
  match w,group with
  | .thing objectId _ qualifies noPriority,.twoYears => .all [
    .check "Sache, auf die diese Leistung bezogen ist, wurde bezeichnet" !objectId.isEmpty,
    fact thingSource "Geschuldeter Erfolg gehört für diese Sache zu den bezeichneten Leistungen" qualifies,
    fact thingSource "Der Vorrang der Bauwerksfrist ist für diese Tätigkeit ausgeschlossen" noPriority]
  | .construction building _ qualifies,.fiveYears => .all [
    .check "Das betroffene Bauwerk ist bezeichnet" !building.isEmpty,
    fact structureSource "Dieser geschuldete Erfolg betrifft genau das Bauwerk im Sinne der Vorschrift" qualifies]
  | .other excluded,.regular =>
    fact residualSource "Das geschuldete Werk fällt nach der Prüfung in keine der zwei speziellen Gruppen" excluded
  | .unknown,_ => gap group.source "Die rechtliche Einordnung des geschuldeten Werks ist geprüft"
  | .disputed,_ => fact group.source "Die rechtliche Einordnung des geschuldeten Werks ist streitig" .disputed
  | _,_ => .bottom

structure ClaimRef where
  defect : DefectRef
  id : String
  remedy : RemedyKind
  qualifiesAsClaimUnderThisRemedy : Evidence := .unknown
  deriving BEq, Repr

def ClaimRef.scope (c : ClaimRef) (d : DefectCase) (r : Review) : Guard := .all [
  d.examination.scope r claimsSource,d.established r,
  .check "Konkreter werkvertraglicher Mängelanspruch und sein Mangel sind zugeordnet"
    (!c.id.isEmpty && c.defect == d.examination.ref),
  .check "Anspruch gehört zu § 634 Nummer 1, 2 oder 4"
    (match c.remedy with
     | .cure | .selfRepair | .necessaryExpenses | .damages | .wastedExpenses => true
     | .withdrawal | .reduction => false),
  fact claimsSource "Anspruch beruht auf der zugeordneten Vorschrift und genau diesem Mangel"
    c.qualifiesAsClaimUnderThisRemedy]

inductive AcceptanceBasis where
  | acceptance (legalAcceptanceOfAffectedWork : Evidence)
  | substituteByCompletion (acceptanceExcludedByNature legalCompletionOfAffectedWork : Evidence)
  | absentAfterReview (allLegallyRelevantTriggersExcluded : Evidence)
  | unknown | disputed
  deriving Repr

structure AcceptanceStart where
  ref : WorkRef
  id : String
  receiptOrCompletion : Observation
  basis : AcceptanceBasis
  deriving Repr

def AcceptanceStart.effective (a : AcceptanceStart) (r : Review) : Guard := .all [
  r.inCase a.ref startSource,
  .check "Maßgebliche Abnahme oder Vollendung ist bezeichnet" !a.id.isEmpty,
  a.receiptOrCompletion.seen r.asOf "Maßgeblicher Beginn ist eingetreten" [startSource],
  r.onOrAfterConclusion a.receiptOrCompletion startSource,
  match a.basis with
  | .acceptance legal =>
    fact startSource "Am bestätigten Zeitpunkt ist für dieses Werk eine rechtlich wirksame Abnahme eingetreten" legal
  | .substituteByCompletion excluded completed => .all [
    fact startSource "Abnahme ist nach der Beschaffenheit des betroffenen Werkes ausgeschlossen" excluded,
    fact startSource "Das betroffene Werk ist am bezeichneten Zeitpunkt im Sinne von § 646 vollendet" completed]
  | .absentAfterReview .yes => .bottom
  | .absentAfterReview .disputed => fact startSource "Das Fehlen aller gesetzlichen Auslöser ist streitig" .disputed
  | .absentAfterReview _ => gap startSource "Das Fehlen aller gesetzlichen Auslöser ist geprüft"
  | .unknown => gap startSource "Rechtlich maßgebliche Abnahme oder an ihre Stelle tretende Vollendung ist geprüft"
  | .disputed => fact startSource "Rechtliche Wirksamkeit des Beginns ist streitig" .disputed]

structure RegularBasis where
  ref : ClaimRef
  claim : Limitation.Claim
  legallyUsesRegularDurationAndApplicableCommencement : Evidence := .unknown
  deriving Repr

private def contractExistsByDay (r : Review) (atDay : Date) (source : String) : Guard :=
  match r.concluded.when? with
  | some formed =>
    if (compare formed.day atDay).isLE then .top
    else fact source "Der Fristbefund setzt einen Zeitpunkt vor Abschluss desselben Vertrags voraus" .disputed
  | none => gap source "Vertragsschluss ist dem Fristbefund zeitlich zugeordnet"

def RegularBasis.lastDay (b : RegularBasis) (c : ClaimRef) (r : Review) (source : String) : Option Date :=
  let baseProjection := {b.claim with history := .noInfluenceGiven}
  let matchRegular := (Limitation.durationBranches baseProjection).any (fun branch =>
    branch.outcome.path == .regular && branch.supported)
  let exact : Guard := .all [
    .check "Datengrundlage der regelmäßigen Verjährung betrifft genau denselben Mängelanspruch"
      (b.ref == c && b.claim.id == c.id),
    .check "Grundmodell wählt die regelmäßige Verjährungsfrist" matchRegular,
    (match Limitation.effectiveCreation baseProjection with
     | .known creation => contractExistsByDay r creation source
     | .disputed => fact source "Entstehungszeit des bezeichneten Werkmängelanspruchs ist streitig" .disputed
     | .absent | .unknown => gap source "Entstehungszeit des bezeichneten Werkmängelanspruchs ist geklärt"),
    fact source "Die gesetzliche Regelverjährung ist mit dem einschlägigen Beginn und etwaigen Höchstgrenzen geprüft"
      b.legallyUsesRegularDurationAndApplicableCommencement]
  if exact.established then (Limitation.unmodifiedLastDay baseProjection).value? else none

inductive PeriodHistory where
  | unchangedAfterReview (allInfluencesOnThePeriodChecked : Evidence)
  | adjusted (ordinaryLastDay actualLastDay : Date) (sameClaimAndCheckedLegalBasis : Evidence)
  | unknown | disputed
  deriving Repr

structure Clock where
  claim : ClaimRef
  group : WorkGroup
  beginning : AcceptanceStart
  regular : Option RegularBasis := none
  contractorFraudulentlyConcealedThisDefect : Evidence := .unknown
  history : PeriodHistory := .unknown
  deriving Repr

def Clock.baseGroup (c : Clock) (d : DefectCase) (r : Review) (group : PeriodGroup) : Guard :=
  .all [c.claim.scope d r,c.group.inGroup group]

def Clock.fraudException (c : Clock) (d : DefectCase) (r : Review) : Guard := .all [
  .any [c.baseGroup d r .twoYears,c.baseGroup d r .fiveYears],
  fact fraudSource "Unternehmer hat genau diesen Mangel arglistig verschwiegen" c.contractorFraudulentlyConcealedThisDefect]

def Clock.acceptanceStart (c : Clock) (d : DefectCase) (r : Review) : Guard := .all [
  .any [c.baseGroup d r .twoYears,c.baseGroup d r .fiveYears],c.beginning.effective r]

def Clock.specialLastDay (c : Clock) (d : DefectCase) (r : Review) (years : Nat) : Option Date := do
  if !(c.acceptanceStart d r).established then none else
    let start ← c.beginning.receiptOrCompletion.when?
    let calendarEnd ← (Deadlines.periodEnd start.day .event (.years years)).toOption
    some calendarEnd.lastDay

def Clock.baseLastDay (c : Clock) (d : DefectCase) (r : Review) : Option Date :=
  if (c.baseGroup d r .regular).established then
    c.regular.bind (fun basis => basis.lastDay c.claim r residualSource)
  else if (c.fraudException d r).established then
    let ordinary := c.regular.bind (fun basis => basis.lastDay c.claim r fraudSource)
    if (c.baseGroup d r .fiveYears).established then
      ordinary.bind (fun regular => (c.specialLastDay d r 5).map (fun floor =>
        if compare regular floor == .lt then floor else regular))
    else ordinary
  else if c.contractorFraudulentlyConcealedThisDefect == .no then
    if (c.baseGroup d r .fiveYears).established then c.specialLastDay d r 5
    else if (c.baseGroup d r .twoYears).established then c.specialLastDay d r 2
    else none
  else none

def Clock.constructionFloor (c : Clock) (d : DefectCase) (r : Review) : Guard := .all [
  c.baseGroup d r .fiveYears,c.fraudException d r,c.acceptanceStart d r,
  match c.specialLastDay d r 5 with
  | some endDay => fact constructionFloorSource
    s!"Der Ablauf im Arglistfall liegt frühestens mit Ablauf des {Deadlines.dateText endDay} vor" .yes
  | none => gap constructionFloorSource "Der Mindestablauf nach der Bauwerksfrist ist kalendarisch bestimmt"]

def Clock.lastDay (c : Clock) (d : DefectCase) (r : Review) : Option Date := do
  let base ← c.baseLastDay d r
  match c.history with
  | .unchangedAfterReview .yes => some base
  | .adjusted ordinary actual .yes =>
    if compare ordinary base == .eq &&
       (contractExistsByDay r actual claimsSource).established &&
       (!(c.constructionFloor d r).established ||
        (c.specialLastDay d r 5).any (fun floor => (compare floor actual).isLE)) then
      some actual
    else none
  | _ => none

def Clock.elapsedAt (c : Clock) (d : DefectCase) (r : Review) (atTime : Moment) : Guard := .all [
  c.claim.scope d r,
  .check "Maßgeblicher Stichtag liegt bis zur Prüfung" (atTime.noLaterThan r.asOf),
  match c.lastDay d r with
  | some last => .fact s!"Fristablauf mit Ende des {Deadlines.dateText last}"
      (if compare last atTime.day == .lt then .yes else .no) [claimsSource]
  | none =>
    match c.beginning.basis,c.beginning.receiptOrCompletion,c.history with
    | .absentAfterReview .yes,.absent,.unchangedAfterReview .yes =>
      let two := (c.baseGroup d r .twoYears).established && c.contractorFraudulentlyConcealedThisDefect == .no
      let five := (c.baseGroup d r .fiveYears).established
      if c.beginning.ref == r.ref && !c.beginning.id.isEmpty && (two || five) then
        fact startSource "Bis zum Prüfzeitpunkt fehlt der für die Verjährung mindestens notwendige Beginn" .no
      else gap claimsSource "Anwendbare Frist mit Beginn und Ablauf ist geklärt"
    | _,_,_ => gap claimsSource "Anwendbare Frist mit Beginn, kalendarischem Ablauf und Fristgeschichte ist geklärt"]

inductive ActionKind where
  | withdrawal | reduction
  deriving BEq, Repr

def ActionKind.source : ActionKind → String
  | .withdrawal => withdrawalSource
  | .reduction => reductionSource

structure CustomerDeclaration where
  defect : DefectRef
  id : String
  customer : String
  receivedBy : String
  kind : ActionKind
  received : Observation
  actualDeclarationForThisDefect : Evidence := .unknown
  deriving Repr

def CustomerDeclaration.scope (a : CustomerDeclaration) (d : DefectCase) (r : Review) : Guard := .all [
  d.examination.scope r a.kind.source,d.established r,
  .check "Erklärung betrifft denselben Mangel und stammt vom Besteller gegenüber dem Unternehmer"
    (!a.id.isEmpty && a.defect == d.examination.ref && a.customer == r.ref.customer && a.receivedBy == r.ref.contractor),
  a.received.seen r.asOf "Mangelbezogene Erklärung wurde dem Unternehmer zugänglich" [a.kind.source],
  r.onOrAfterConclusion a.received a.kind.source,
  fact a.kind.source "Der identifizierte Akt ist eine rechtlich zugeordnete Erklärung gerade dieses Gestaltungsrechts"
    a.actualDeclarationForThisDefect]

structure OriginalPerformance where
  defect : DefectRef
  claim : String
  lastDay : Date
  regularOrSpecialPeriodAfterReview : Evidence := .unknown
  deriving Repr

inductive PerformanceClock where
  | cure (clock : Clock)
  | primary (clock : OriginalPerformance)
  | unknown | disputed
  deriving Repr

def PerformanceClock.id? : PerformanceClock → Option String
  | .cure clock => some clock.claim.id
  | .primary clock => some clock.claim
  | _ => none

def PerformanceClock.elapsedAt (p : PerformanceClock) (d : DefectCase) (r : Review) (atTime : Moment)
    (source : String) : Guard :=
  match p with
  | .cure clock => .all [
    .check "Geprüfter Anspruch ist der konkrete Nacherfüllungsanspruch" (clock.claim.remedy == .cure),
    clock.elapsedAt d r atTime]
  | .primary clock => .all [
    .check "Geprüfter ursprünglicher Leistungsanspruch betrifft diesen Vertrag und diesen Mangel"
      (clock.defect == d.examination.ref && !clock.claim.isEmpty),
    fact source "Gesetzlicher Ablauf dieses ursprünglichen Anspruchs ist mit Fristgeschichte rechtlich geprüft"
      clock.regularOrSpecialPeriodAfterReview,
    contractExistsByDay r clock.lastDay source,
    .check "Die bezeichnete Frist endete vor Zugang der Bestellererklärung"
      (compare clock.lastDay atTime.day == .lt)]
  | .unknown => gap source "Verjährung des einschlägigen Leistungs- oder Nacherfüllungsanspruchs ist geprüft"
  | .disputed => fact source "Die Verjährung des einschlägigen Leistungs- oder Nacherfüllungsanspruchs ist streitig" .disputed

inductive PerformanceStatus where
  | actual (claimApplicableToThisExercise : Evidence)
  | excusedBy275 (needNotPerform : Evidence)
  | excusedBy439Four (needNotPerform : Evidence)
  | excusedBy635Three (needNotPerform : Evidence)
  | unknown | disputed
  deriving Repr

def PerformanceStatus.scope : PerformanceStatus → Guard
  | .actual correct => fact LimitationEffects.rescissionSource "Der bezeichnete Leistungs- oder Nacherfüllungsanspruch ist tatsächlich einschlägig" correct
  | .excusedBy275 excused => fact LimitationEffects.hypotheticalSource "Schuldner braucht im Fall nach § 275 Absätze 1 bis 3 nicht zu leisten" excused
  | .excusedBy439Four excused => fact LimitationEffects.hypotheticalSource "Schuldner braucht im Fall nach § 439 Absatz 4 nicht zu leisten" excused
  | .excusedBy635Three excused => fact LimitationEffects.hypotheticalSource "Schuldner braucht im Fall nach § 635 Absatz 3 nicht zu leisten" excused
  | .unknown => gap LimitationEffects.rescissionSource "Tatsächliche oder hypothetische Verjährungsprüfung ist für diesen Anspruch eingeordnet"
  | .disputed => fact LimitationEffects.rescissionSource "Tatsächliche oder hypothetische Verjährungsprüfung ist streitig" .disputed

structure Invocation where
  ref : WorkRef
  actor : String
  claim : String
  declaration : String
  invoked : Observation
  legallyInvokedInThisAssessment : Evidence := .unknown
  deriving Repr

structure TimeBarEffect where
  declaration : CustomerDeclaration
  clock : PerformanceClock
  status : PerformanceStatus
  invokedByContractor : Option Invocation := none
  retentionOfTitleException : Evidence := .unknown
  deriving Repr

def TimeBarEffect.invoked (e : TimeBarEffect) (r : Review) : Guard :=
  let source := e.declaration.kind.source
  match e.invokedByContractor with
  | some i => .all [
    r.inCase i.ref source,
    .check "Der Unternehmer hat sich gegenüber dieser konkreten Erklärung auf den richtigen Anspruch berufen"
      (i.actor == r.ref.contractor && some i.claim == e.clock.id? && i.declaration == e.declaration.id),
    i.invoked.seen r.asOf "Berufung auf Verjährung liegt vor" [LimitationEffects.rescissionSource],
    r.onOrAfterConclusion i.invoked source,
    fact source "Die Berufung auf die Verjährung ist dieser Erklärung rechtlich zugeordnet" i.legallyInvokedInThisAssessment]
  | none => gap source "Ausdrücklicher Befund zur Berufung des Unternehmers auf diese Verjährung"

def TimeBarEffect.ineffective (e : TimeBarEffect) (d : DefectCase) (r : Review) : Guard :=
  let source := e.declaration.kind.source
  .all [e.declaration.scope d r,e.invoked r,e.status.scope,
    .deny (fact LimitationEffects.titlePrioritySource "Gesetzliche Ausnahme für Rücktritt aus Eigentumsvorbehalt greift im konkreten Fall ein"
      e.retentionOfTitleException),
    match e.declaration.received.when? with
    | some act => e.clock.elapsedAt d r act source
    | none => gap source "Zugang der Erklärung ist dem Fristablauf zeitlich zugeordnet"]

structure PaymentExtent where
  ref : WorkRef
  right : ActionKind
  declaration : String
  feeClaim : String
  outstandingFee : Datum Nat
  priceEffectIfDeclarationEffective : Datum Nat
  otherLegalConditionsOfThisRightMetAtDeclaration : Evidence := .unknown
  deriving Repr

def PaymentExtent.scope (w : PaymentExtent) (e : TimeBarEffect) (d : DefectCase) (r : Review) : Guard := .all [
  e.ineffective d r,
  r.inCase w.ref withholdingSource,
  .check "Offener Vergütungsanspruch und Wirkung betreffen gerade diese Erklärung"
    (w.right == e.declaration.kind && w.declaration == e.declaration.id && !w.feeClaim.isEmpty),
  fact withholdingSource "Alle übrigen Voraussetzungen des bezeichneten Rechts waren im maßgeblichen Zeitpunkt erfüllt"
    w.otherLegalConditionsOfThisRightMetAtDeclaration]

def PaymentExtent.amount (w : PaymentExtent) (e : TimeBarEffect) (d : DefectCase) (r : Review) : Option Nat := do
  if !(w.scope e d r).established then none else
    match w.outstandingFee,w.priceEffectIfDeclarationEffective with
    | .found outstanding,.found hypothetical => some (min outstanding hypothetical)
    | _,_ => none

def PaymentExtent.available (w : PaymentExtent) (e : TimeBarEffect) (d : DefectCase) (r : Review) : Guard := .all [
  w.scope e d r,
  match w.amount e d r with
  | some cents => fact withholdingSource s!"Der Besteller kann {cents} Cent insoweit verweigern" (if cents > 0 then .yes else .no)
  | none => gap withholdingSource "Offene Vergütung und hypothetische Rechtswirkung sind beziffert"]

structure WithholdingExercise where
  ref : WorkRef
  declaration : String
  actor : String
  feeClaim : String
  exercised : Observation
  exercisedCents : Datum Nat
  exercisedThisWithholdingRight : Evidence := .unknown
  earlierExerciseTakesEffectOnLaterInvocation : Evidence := .unknown
  deriving Repr

def WithholdingExercise.contractorMayWithdraw (u : WithholdingExercise) (w : PaymentExtent)
    (e : TimeBarEffect) (d : DefectCase) (r : Review) : Guard := .all [
  w.available e d r,r.inCase u.ref contractorSource,
  .check "Verweigerungsrecht folgt aus einem Rücktritt; der Besteller übt es zum bezeichneten Vergütungsanspruch aus"
    (e.declaration.kind == .withdrawal && u.declaration == e.declaration.id &&
      u.actor == r.ref.customer && u.feeClaim == w.feeClaim),
  u.exercised.seen r.asOf "Der Besteller hat von diesem Verweigerungsrecht tatsächlich Gebrauch gemacht" [contractorSource],
  (match w.amount e d r with
   | some available => u.exercisedCents.checked "Bezifferter Gebrauch dieses Verweigerungsrechts" [contractorSource]
      (fun cents => .check "Gebrauch liegt im rechtlich geprüften Umfang dieses Rechts" (cents > 0 && cents <= available))
   | none => gap contractorSource "Umfang des konkret gebrauchten Verweigerungsrechts ist geprüft"),
  (match e.declaration.received.when?,e.invokedByContractor.bind (fun i => i.invoked.when?),u.exercised.when? with
   | some earlier,some plea,some use => .all [
       .check "Die Bestellererklärung ist beim Gebrauch des Rechts zugegangen" (earlier.noLaterThan use),
       if plea.noLaterThan use then .top else
         fact contractorSource "Früherer Gebrauch gewinnt mit der späteren Verjährungseinrede rechtliche Wirkung"
           u.earlierExerciseTakesEffectOnLaterInvocation]
   | _,_,_ => gap contractorSource "Erklärung, Einrede und Gebrauch des Rechts sind zeitlich zugeordnet"),
  fact contractorSource "Besteller hat rechtlich von diesem konkreten Verweigerungsrecht Gebrauch gemacht" u.exercisedThisWithholdingRight]

namespace Examples

open WorkContracts.Examples (day)

structure Scenario where
  review : Review
  defect : DefectCase
  clock : Clock

def scenario (name work : String) (group : WorkGroup) : Scenario :=
  let r : Review := ⟨⟨name,"Atelier Salem","Ria",work⟩,day 2038 9 1,.occurred (day 2029 1 15),.yes,.yes,.yes⟩
  let defect : DefectRef := ⟨r.ref,"Mangel M64","Befund B33"⟩
  let examined : Examination := ⟨defect,.occurred (day 2029 4 15),day 2029 5 20,.yes⟩
  let deficient : MaterialDefect := ⟨defect,.agreed "Vertraglich bestimmte Belastbarkeit" .yes .no,.absentOnReview .yes⟩
  let claim : ClaimRef := ⟨defect,"Nacherfüllung P6",.cure,.yes⟩
  let acceptance : AcceptanceStart := ⟨r.ref,"Werkabnahme A20",.occurred (day 2029 5 20),.acceptance .yes⟩
  let basis := {Limitation.Claim.synthetic claim.id with
    creation := .known (day 2029 5 20).day
    knowledge := .known (day 2029 6 5).day}
  ⟨r,⟨examined,.material deficient⟩,⟨claim,group,acceptance,some ⟨claim,basis,.yes⟩,.no,.unchangedAfterReview .yes⟩⟩

def thing : Scenario :=
  scenario "Vertrag V140" "Wartung eines konkreten Gerätes" (.thing "Messgerät T8" (.direct .maintenance) .yes .yes)
def building : Scenario :=
  scenario "Vertrag V141" "Errichtung eines Gartenhauses" (.construction "Gartenhaus G8" .building .yes)
def otherWork : Scenario :=
  scenario "Vertrag V142" "Eigenständige Auswertung eines schriftlichen Datenbestands" (.other .yes)

def deceptive (s : Scenario) : Clock := {s.clock with contractorFraudulentlyConcealedThisDefect := .yes}

def absentAcceptance (s : Scenario) : AcceptanceStart :=
  ⟨s.review.ref,"Geprüfter Befund zur Abnahme F8",.absent,.absentAfterReview .yes⟩

def alternativeCompletion (s : Scenario) : AcceptanceStart :=
  ⟨s.review.ref,"Erforderliche Vollendung",.occurred (day 2029 6 10),.substituteByCompletion .yes .yes⟩

def effect (s : Scenario) (kind : ActionKind) : TimeBarEffect :=
  let a : CustomerDeclaration := ⟨s.clock.claim.defect,"Erklärung E5",s.review.ref.customer,s.review.ref.contractor,
    kind,.occurred (day 2031 5 21),.yes⟩
  let i : Invocation := ⟨s.review.ref,s.review.ref.contractor,s.clock.claim.id,a.id,.occurred (day 2031 6 1),.yes⟩
  ⟨a,.cure s.clock,.actual .yes,some i,.no⟩

def withhold (s : Scenario) (e : TimeBarEffect) : PaymentExtent :=
  ⟨s.review.ref,e.declaration.kind,e.declaration.id,"Vergütung R19",.found 88000,.found 12200,.yes⟩

def invokedWithholding (s : Scenario) (w : PaymentExtent) : WithholdingExercise :=
  ⟨s.review.ref,w.declaration,s.review.ref.customer,w.feeClaim,.occurred (day 2031 6 10),.found 11000,.yes,.unknown⟩

private def endsOn (s : Scenario) (c : Clock) (expected : Moment) : Bool :=
  (c.lastDay s.defect s.review).any (fun observed => compare observed expected.day == .eq)

set_option maxRecDepth 8192
set_option maxHeartbeats 18000000

theorem two_five_and_regular_periods_use_the_corresponding_work_and_claim :
    endsOn thing thing.clock (day 2031 5 20) = true ∧
      endsOn building building.clock (day 2034 5 20) = true ∧
      endsOn otherWork otherWork.clock (day 2032 12 31) = true ∧
      ({thing.clock with claim := {thing.clock.claim with remedy := .reduction}}).lastDay thing.defect thing.review = none ∧
      ({thing.clock with group := .thing "Messgerät T8" (.direct .maintenance) .yes .unknown}).lastDay
        thing.defect thing.review = none := by
  repeat' apply And.intro
  all_goals first | rfl | decide

theorem acceptance_completion_and_unresolved_history_control_special_expiry :
    let absent := {thing.clock with beginning := absentAcceptance thing}
    let fabricated := {thing.clock.beginning with receiptOrCompletion := .occurred (day 2029 1 1)}
    let completed := {thing.clock with beginning := alternativeCompletion thing}
    endsOn thing completed (day 2031 6 10) = true ∧
      absent.lastDay thing.defect thing.review = none ∧
      (absent.elapsedAt thing.defect thing.review (day 2034 1 1)).established false = true ∧
      ({thing.clock with beginning := fabricated}).lastDay thing.defect thing.review = none ∧
      ({thing.clock with history := .disputed}).lastDay thing.defect thing.review = none ∧
      (thing.clock.elapsedAt thing.defect thing.review (day 2031 5 20)).established false = true ∧
      (thing.clock.elapsedAt thing.defect thing.review (day 2031 5 21)).established = true := by
  repeat' apply And.intro
  all_goals first | rfl | decide

theorem concealment_uses_regular_period_with_an_acceptance_based_floor_for_construction :
    let shortened := {deceptive building with history := .adjusted (day 2034 5 20).day (day 2033 12 31).day .yes}
    let awaiting := {deceptive building with beginning := absentAcceptance building}
    endsOn thing (deceptive thing) (day 2032 12 31) = true ∧
      ((deceptive building).constructionFloor building.defect building.review).established = true ∧
      endsOn building (deceptive building) (day 2034 5 20) = true ∧
      shortened.lastDay building.defect building.review = none ∧
      (awaiting.elapsedAt building.defect building.review (day 2037 1 1)).established false = true := by
  repeat' apply And.intro
  all_goals first | rfl | decide

theorem limitation_plea_requires_the_actual_claim_declaration_and_expiry_at_its_receipt :
    let e := effect thing .withdrawal
    let early := {e with declaration.received := .occurred (day 2031 5 20)}
    let primary : OriginalPerformance := ⟨thing.clock.claim.defect,"Primäranspruch P2",(day 2031 4 4).day,.yes⟩
    let excused := {e with
      status := .excusedBy635Three .yes
      clock := .primary primary
      invokedByContractor := e.invokedByContractor.map (fun (i : Invocation) => {i with claim := primary.claim})}
    (e.ineffective thing.defect thing.review).established = true ∧
      (early.ineffective thing.defect thing.review).established false = true ∧
      (({e with retentionOfTitleException := .yes}).ineffective thing.defect thing.review).established false = true ∧
      (({e with invokedByContractor := e.invokedByContractor.map (fun (i : Invocation) => {i with claim := "anderer Anspruch"})}).ineffective
        thing.defect thing.review).established false = true ∧
      (excused.ineffective thing.defect thing.review).established = true := by
  repeat' apply And.intro
  all_goals first | rfl | decide

theorem limitation_chronology_is_bound_to_the_formation_of_this_contract :
    let earlyKnowledge := {Limitation.Claim.synthetic otherWork.clock.claim.id with
      creation := .known (day 2029 5 20).day
      knowledge := .known (day 2027 11 2).day}
    let earlierClaim := {earlyKnowledge with creation := .known (day 2027 10 7).day}
    let valid := {otherWork.clock with regular := some ⟨otherWork.clock.claim,earlyKnowledge,.yes⟩}
    let dateConflict := {valid with regular := some ⟨otherWork.clock.claim,earlierClaim,.yes⟩}
    let earlyMainClaim : PerformanceClock :=
      .primary ⟨thing.clock.claim.defect,thing.clock.claim.id,(day 2028 11 2).day,.yes⟩
    let pleading := {effect thing .withdrawal with clock := earlyMainClaim}
    endsOn otherWork valid (day 2032 12 31) = true ∧
      dateConflict.lastDay otherWork.defect otherWork.review = none ∧
      (dateConflict.elapsedAt otherWork.defect otherWork.review (day 2036 1 1)).established = false ∧
      (pleading.ineffective thing.defect thing.review).established = false ∧
      (pleading.ineffective thing.defect thing.review).established false = false := by
  repeat' apply And.intro
  all_goals first | rfl | decide

theorem actual_withholding_and_price_reduction_have_distinct_effects_for_the_contractor :
    let e := effect thing .withdrawal
    let w := withhold thing e
    let used := invokedWithholding thing w
    let reduced := effect thing .reduction
    let reductionExtent := withhold thing reduced
    w.amount e thing.defect thing.review = some 12200 ∧
      (used.contractorMayWithdraw w e thing.defect thing.review).established = true ∧
      (({used with exercised := .absent}).contractorMayWithdraw w e thing.defect thing.review).established false = true ∧
      (({used with exercisedCents := .found 12201}).contractorMayWithdraw w e thing.defect thing.review).established false = true ∧
      (reduced.ineffective thing.defect thing.review).established = true ∧
      reductionExtent.amount reduced thing.defect thing.review = some 12200 ∧
      (used.contractorMayWithdraw reductionExtent reduced thing.defect thing.review).established false = true := by
  repeat' apply And.intro
  all_goals first | rfl | decide

theorem withholding_before_invocation_requires_its_own_legal_attribution :
    let e := effect thing .withdrawal
    let w := withhold thing e
    let used := {invokedWithholding thing w with exercised := .occurred (day 2031 5 30)}
    (used.contractorMayWithdraw w e thing.defect thing.review).established = false ∧
      (used.contractorMayWithdraw w e thing.defect thing.review).established false = false ∧
      (({used with earlierExerciseTakesEffectOnLaterInvocation := .yes}).contractorMayWithdraw w e thing.defect
        thing.review).established = true := by
  repeat' apply And.intro
  all_goals first | rfl | decide

private def calendarCase (id title : String) (s : Scenario) (c : Clock) : PackageCase :=
  caseFor id title s.review [
    finding s.review "work-two-year-class" [claimsSource,thingSource] "Spezielle Zweijahresgruppe der Sachleistung ist einschlägig"
      (c.baseGroup s.defect s.review .twoYears),
    finding s.review "work-five-year-class" [claimsSource,structureSource] "Spezielle Fünfjahresgruppe des Bauwerks ist einschlägig"
      (c.baseGroup s.defect s.review .fiveYears),
    finding s.review "work-regular-period-class" [residualSource] "Das sonstige Werk fällt in die regelmäßige Verjährungsfrist"
      (c.baseGroup s.defect s.review .regular),
    finding s.review "work-special-period-start" [startSource] "Maßgebliche Abnahme oder an ihre Stelle tretende Vollendung ist eingetreten"
      (c.acceptanceStart s.defect s.review),
    finding s.review "work-fraud-regular-period" [fraudSource] "Arglistiges Verschweigen eröffnet die Regelverjährungsfrist"
      (c.fraudException s.defect s.review),
    finding s.review "work-fraud-construction-floor" [constructionFloorSource] "Bauwerksfrist setzt im Arglistfall den Mindestablauf"
      (c.constructionFloor s.defect s.review),
    finding s.review "work-defect-claim-elapsed" [claimsSource,thingSource,structureSource,residualSource]
      (match c.lastDay s.defect s.review with
       | some last => s!"Verjährungsfrist ist abgelaufen; letzter Tag {Deadlines.dateText last}"
       | none => "Verjährungsfrist ist am Prüfzeitpunkt abgelaufen")
      (c.elapsedAt s.defect s.review s.review.asOf)]

private def effectCase (id title : String) (s : Scenario) (e : TimeBarEffect) (w : PaymentExtent)
    (u : WithholdingExercise) : PackageCase := caseFor id title s.review [
  finding s.review "work-remedy-barred" [e.declaration.kind.source] "Die betreffende Erklärung ist wegen der Verjährungseinrede unwirksam"
    (e.ineffective s.defect s.review),
  finding s.review "work-fee-withholding-on-defect" [e.declaration.kind.source,withholdingSource]
    "Besteller kann die Werkvergütung im hypothetischen Umfang verweigern" (w.available e s.defect s.review),
  finding s.review "work-contractor-may-withdraw-after-withholding" [contractorSource]
    "Gebrauch des Zahlungsverweigerungsrechts erlaubt den Rücktritt des Unternehmers"
    (u.contractorMayWithdraw w e s.defect s.review)]

def cases : List PackageCase :=
  let withdrawal := effect thing .withdrawal
  let reduction := effect thing .reduction
  let withheld := withhold thing withdrawal
  let reductionExtent := withhold thing reduction
  let used := invokedWithholding thing withheld
  [calendarCase "WL-SACHE" "Zwei Jahre nach der Abnahme einer Wartungsleistung" thing thing.clock,
   calendarCase "WL-BAUWERK" "Fünf Jahre nach der Abnahme des Bauwerks" building building.clock,
   calendarCase "WL-SONSTIGES-WERK" "Sonstiges Werk mit regelmäßiger Verjährungsfrist" otherWork otherWork.clock,
   calendarCase "WL-KEINE-ABNAHME" "Alle für die Frist maßgeblichen Auslöser fehlen in der geprüften Lage"
     thing {thing.clock with beginning := absentAcceptance thing},
   calendarCase "WL-VOLLENDUNG" "Vollendung übernimmt in der konkreten Lage die Funktion der Abnahme"
     thing {thing.clock with beginning := alternativeCompletion thing},
   calendarCase "WL-ARGLIST" "Arglist führt bei der Sachleistung zur Regelverjährung" thing (deceptive thing),
   calendarCase "WL-ARGLIST-BAUWERK" "Arglist beim Bauwerk mit besonderem Mindestablauf" building (deceptive building),
   calendarCase "WL-FRISTGESCHICHTE-OFFEN" "Bei ungeklärter Fristgeschichte bleibt der Ablauf offen"
     thing {thing.clock with history := .disputed},
   effectCase "WL-RUECKTRITT-EINREDE" "Verjährungseinrede gegen den Rücktritt und tatsächlicher Gebrauch des Zahlungsverweigerungsrechts"
     thing withdrawal withheld used,
   effectCase "WL-RECHTZEITIGER-RUECKTRITT" "Rücktritt geht am letzten Tag der Nacherfüllungsverjährung zu"
     thing {withdrawal with declaration.received := .occurred (day 2031 5 20)} withheld used,
   effectCase "WL-VERWEIGERUNG-NICHT-AUSGEUEBT" "Der Besteller kann die Zahlung verweigern und hat davon keinen Gebrauch gemacht"
     thing withdrawal withheld {used with exercised := .absent},
   effectCase "WL-VERWEIGERUNG-VOR-EINREDE" "Zahlungsverweigerung lag vor der Einrede und ihre rechtliche Zuordnung ist offen"
     thing withdrawal withheld {used with exercised := .occurred (day 2031 5 30)},
   effectCase "WL-MINDERUNG" "Verjährungseinrede und Zahlungsverweigerung im konkreten Minderungsumfang"
     thing reduction reductionExtent used]

end Examples

def package : Package := ⟨"work-defect-limitation","Verjährung der werkvertraglichen Mängelrechte nach § 634a BGB",Examples.cases⟩

end GermanLegalLean.BGB.WorkDefectLimitation
