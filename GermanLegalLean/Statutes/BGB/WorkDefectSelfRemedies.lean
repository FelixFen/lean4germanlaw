import GermanLegalLean.Statutes.BGB.WorkDefectLimitation
import GermanLegalLean.Statutes.BGB.PerformanceRescission

namespace GermanLegalLean.BGB.WorkDefectSelfRemedies

open AvoidanceGrounds (Moment Observation)
open Obligations (Datum)
open PerformanceBreach (Record)
open WorkContracts (Review WorkRef fact gap caseFor finding)
open WorkDefects (DefectCase DefectRef CureRequest RefusalReview)

abbrev generalWaiverSource := "bgb.636.1.general-exceptions-remain-available"
abbrev refusalWaiverSource := "bgb.636.1.refusal-under-section-635-three"
abbrev failedWaiverSource := "bgb.636.1.failed-cure"
abbrev unreasonableWaiverSource := "bgb.636.1.cure-unreasonable-for-customer"
abbrev selfRepairSource := "bgb.637.1.1.self-cure-after-unsuccessful-reasonable-period"
abbrev reimbursementSource := "bgb.637.1.1.necessary-self-cure-expenses"
abbrev lawfulRefusalSource := "bgb.637.1.1.lawful-refusal-bars-self-cure"
abbrev analogousSource := "bgb.637.2.1.corresponding-section-323-two"
abbrev failedSelfSource := "bgb.637.2.2.failed-cure"
abbrev unreasonableSelfSource := "bgb.637.2.2.cure-unreasonable-for-customer"
abbrev advanceSource := "bgb.637.3.1.advance-of-necessary-costs"

structure CureMatter where
  ref : DefectRef
  duty : String
  warrantyRightsOperative : Evidence := .unknown
  deriving Repr

def CureMatter.scope (m : CureMatter) (d : DefectCase) (r : Review) (source : String) : Guard := .all [
  d.examination.scope r source, d.established r,
  .check "Geprüfte Nacherfüllungspflicht betrifft den bezeichneten Werkmangel"
    (m.ref == d.examination.ref && !m.duty.isEmpty),
  fact source "Das Werkmängelrecht ist im geprüften Stadium eröffnet" m.warrantyRightsOperative]

def CureMatter.sameFormation (r : Review) (formation : Tick) (source : String) : Guard :=
  match r.concluded.when?.bind Moment.tick? with
  | some time => .check "Vertragsschluss stimmt mit dem zugeordneten Leistungsbefund überein" (time == formation)
  | none => gap source "Vertragsschluss ist mit dem Leistungsbefund zeitlich verbunden"

inductive RefusalTrigger where
  | answerToDemand
  | onOwnInitiative (legallyExerciseForExistingRight : Evidence)
  | unknown | disputed
  deriving Repr

structure RefusalExercise where
  ref : DefectRef
  duty : String
  demand : CureRequest
  basis : RefusalReview
  occurred : Observation
  contractor : String
  customer : String
  trigger : RefusalTrigger := .unknown
  actualExerciseForThisCure : Evidence := .unknown
  otherwiseLegitimate : Evidence := .unknown
  deriving Repr

def RefusalExercise.triggered (f : RefusalExercise) (d : DefectCase) (r : Review) (source : String) : Guard :=
  match f.trigger with
  | .answerToDemand => .all [f.demand.valid d r,
    (match f.demand.requested.when?, f.occurred.when? with
    | some requested, some refused =>
      .check "Belegtes Nacherfüllungsverlangen liegt spätestens bei der darauf antwortenden Weigerung"
        (requested.noLaterThan refused)
    | _,_ => gap source "Verlangen und zugeordnete Antwort sind zeitlich bestimmt")]
  | .onOwnInitiative confirmed => fact source
      "Eigenständig erklärte Verweigerung ist als Ausübung eines für diese Nacherfüllung bestehenden Rechts eingeordnet"
      confirmed
  | .unknown => gap source "Zusammenhang von Weigerung und Nacherfüllungsverlangen ist festgestellt"
  | .disputed => fact source "Zusammenhang von Weigerung und Nacherfüllungsverlangen ist streitig" .disputed

def RefusalExercise.linked (f : RefusalExercise) (m : CureMatter) (d : DefectCase) (r : Review)
    (source : String) : Guard := .all [
  m.scope d r source, f.basis.sameCure f.demand d r,
  .check "Unternehmer verweigert diese Nacherfüllung gegenüber dem Besteller"
    (f.ref == m.ref && f.duty == m.duty && f.contractor == r.ref.contractor && f.customer == r.ref.customer),
  f.occurred.seen r.asOf "Die bezeichnete Weigerung wurde gegenüber dem Besteller wirksam ausgeübt" [source],
  r.onOrAfterConclusion f.occurred source,
  f.triggered d r source,
  fact source "Gerade diese Nacherfüllung wird durch die bezeichnete Erklärung verweigert" f.actualExerciseForThisCure]

def RefusalExercise.under635 (f : RefusalExercise) (m : CureMatter) (d : DefectCase) (r : Review) : Guard :=
  .all [f.linked m d r refusalWaiverSource, f.basis.disproportionate f.demand d r]

def RefusalExercise.lawful (f : RefusalExercise) (m : CureMatter) (d : DefectCase) (r : Review) : Guard :=
  .all [f.linked m d r lawfulRefusalSource,
    .any [f.basis.disproportionate f.demand d r, f.basis.otherGroundPreserved f.demand d r,
      fact lawfulRefusalSource "Für diese ausgeübte Weigerung besteht ein anderer rechtlich belegter Grund"
        f.otherwiseLegitimate]]

structure CureBarrier where
  ref : DefectRef
  duty : String
  eventId : String
  observed : Observation
  assessedForThisCure : Evidence := .unknown
  deriving Repr

def CureBarrier.applies (b : CureBarrier) (m : CureMatter) (d : DefectCase) (r : Review)
    (source label : String) : Guard := .all [
  m.scope d r source,
  .check "Befund ist demselben Mangel, Nacherfüllungsumfang und konkreten Vorgang zugeordnet"
    (b.ref == m.ref && b.duty == m.duty && !b.eventId.isEmpty),
  b.observed.seen r.asOf label [source], r.onOrAfterConclusion b.observed source,
  fact source label b.assessedForThisCure]

def CureMatter.rescissionPreparation (m : CureMatter) (f : PerformanceRescission.Facts) (d : DefectCase)
    (r : Review) (route : PerformanceRescission.Preparation) : Guard :=
  let source := route.source
  let x := f.context
  .all [m.scope d r source, CureMatter.sameFormation r x.formed.atTime source,
    .check "Prüfung nach § 323 betrifft diesen Werkvertrag, dieselbe Pflicht und dieselben Seiten"
      (x.contract == r.ref.id && x.own == m.duty && x.debtor == r.ref.contractor && x.other == r.ref.customer),
    match r.asOf.tick? with
    | some time => .all [x.validAt time source, f.preparation.route x f.due f.view route time]
    | none => gap source "Zeit des Werkvertragsfalls ist der Anschlussprüfung nach § 323 zugeordnet"]

structure DamagesFile where
  work : WorkRef
  facts : PerformanceBreach.Facts
  obligationBelongsToThisWork : Evidence := .unknown
  deriving Repr

def CureMatter.damagesPreparation (m : CureMatter) (file : DamagesFile) (d : DefectCase)
    (r : Review) (route : PerformanceBreach.CureRoute) : Guard :=
  let source := route.source
  let f := file.facts
  let trigger : Option PerformanceBreach.Occurrence := match route with
    | .elapsedPeriod => f.cure.period.selected.map (fun period => period.setting)
    | .finalRefusal => f.cure.finalRefusal.selected
    | .extraordinary => f.cure.extraordinaryBalance.selected
    | .warning => f.cure.warning.selected
  .all [m.scope d r source, r.inCase file.work source,
    .check "Prüfung nach § 281 betrifft die bezeichnete Nacherfüllungspflicht und beide Parteien"
      (f.obligation == m.duty && f.debtor == r.ref.contractor && f.creditor == r.ref.customer),
    fact source "Schuldverhältnis mit der geprüften Pflicht stammt aus genau diesem Werkvertrag"
      file.obligationBelongsToThisWork,
    (match r.concluded.when?.bind Moment.tick?, r.asOf.tick? with
    | some conclusion, some time => .all [
      .check "Das werkvertragliche Schuldverhältnis ist ab Vertragsschluss und für diesen Zeitpunkt geprüft"
        (conclusion ≤ f.aroseAt && time ≤ f.asOf),
      f.obligationBase time, f.cureRoute route time]
    | _,_ => gap source "Vertragsschluss und Bewertungszeit sind der Anschlussprüfung nach § 281 zugeordnet"),
    (match trigger with
    | some event => .check "Der Entbehrlichkeitsgrund ist ab Entstehen des bezeichneten Schuldverhältnisses belegt"
        (f.aroseAt ≤ event.atTime)
    | none => .top)]

structure PreparationFile where
  matter : CureMatter
  section323 : Record PerformanceRescission.Facts := {}
  section281 : Record DamagesFile := {}
  refused : Record RefusalExercise := {}
  failed : Record CureBarrier := {}
  unreasonable : Record CureBarrier := {}
  deriving Repr

inductive ExitUse where
  | withdrawal | reduction | damagesInLieu
  deriving BEq, Repr

inductive Waiver where
  | general | refusalForCosts | failed | unreasonable
  deriving BEq, Repr

def Waiver.source : Waiver → String
  | .general => generalWaiverSource
  | .refusalForCosts => refusalWaiverSource
  | .failed => failedWaiverSource
  | .unreasonable => unreasonableWaiverSource

def Waiver.id : Waiver → String
  | .general => "general"
  | .refusalForCosts => "cost-refusal"
  | .failed => "failure"
  | .unreasonable => "unreasonable"

def Waiver.label : Waiver → String
  | .general => "Entbehrlichkeit nach dem einschlägigen § 281 Abs. 2 oder § 323 Abs. 2"
  | .refusalForCosts => "Ausgeübte Verweigerung nach § 635 Abs. 3"
  | .failed => "Fehlgeschlagene Nacherfüllung"
  | .unreasonable => "Nacherfüllung ist dem Besteller unzumutbar"

def PreparationFile.via323 (f : PreparationFile) (d : DefectCase) (r : Review)
    (route : PerformanceRescission.Preparation) : Guard :=
  f.section323.guard "Befund nach § 323" [route.source] (fun facts => f.matter.rescissionPreparation facts d r route)

def PreparationFile.via281 (f : PreparationFile) (d : DefectCase) (r : Review)
    (route : PerformanceBreach.CureRoute) : Guard :=
  f.section281.guard "Befund nach § 281" [route.source] (fun facts => f.matter.damagesPreparation facts d r route)

def PreparationFile.general323 (f : PreparationFile) (d : DefectCase) (r : Review) : Guard :=
  .any [f.via323 d r .refusal, f.via323 d r .essential, f.via323 d r .special]

def PreparationFile.failure (f : PreparationFile) (d : DefectCase) (r : Review) (source : String) : Guard :=
  f.failed.guard "Geprüfter Fehlschlag" [source]
    (fun history => history.applies f.matter d r source "Die Nacherfüllung für diesen Mangel ist fehlgeschlagen")

def PreparationFile.intolerable (f : PreparationFile) (d : DefectCase) (r : Review) (source : String) : Guard :=
  f.unreasonable.guard "Geprüfte Unzumutbarkeit" [source]
    (fun assessment => assessment.applies f.matter d r source "Die Nacherfüllung ist dem Besteller für diesen Mangel unzumutbar")

def PreparationFile.waiver (f : PreparationFile) (d : DefectCase) (r : Review)
    (use : ExitUse) (path : Waiver) : Guard := .all [f.matter.scope d r path.source,
  match path with
  | .general => match use with
    | .withdrawal | .reduction => f.general323 d r
    | .damagesInLieu => .any [f.via281 d r .finalRefusal, f.via281 d r .extraordinary]
  | .refusalForCosts => f.refused.guard "Ausgeübte Verweigerung nach § 635 Abs. 3" [refusalWaiverSource]
      (fun assertion => assertion.under635 f.matter d r)
  | .failed => f.failure d r failedWaiverSource
  | .unreasonable => f.intolerable d r unreasonableWaiverSource]

def PreparationFile.periodForReduction (f : PreparationFile) (d : DefectCase) (r : Review) : Guard :=
  .any [f.via323 d r .period, f.via323 d r .warning,
    f.waiver d r .reduction .general, f.waiver d r .reduction .refusalForCosts,
    f.waiver d r .reduction .failed, f.waiver d r .reduction .unreasonable]

def PreparationFile.lawfulRefusal (f : PreparationFile) (d : DefectCase) (r : Review) : Guard :=
  f.refused.guard "Berechtigte und ausgeübte Verweigerung gerade dieser Nacherfüllung" [lawfulRefusalSource]
    (fun assertion => assertion.lawful f.matter d r)

structure SelfRemedy where
  preparation : PreparationFile
  definitePlan : String
  customer : String
  noEnforceableContractRestriction : Evidence := .unknown
  deriving Repr

def SelfRemedy.allowed (s : SelfRemedy) (d : DefectCase) (r : Review) : Guard :=
  let f := s.preparation
  .all [f.matter.scope d r selfRepairSource,
    .check "Der bezeichnete Besteller will den erfassten Mangel durch das konkrete Vorhaben beseitigen"
      (s.customer == r.ref.customer && !s.definitePlan.isEmpty),
    fact selfRepairSource "Der Unternehmer kann sich nach dem einschlägigen Klauselrecht einschließlich § 639 nicht auf eine Sperre dieses Vorhabens berufen"
      s.noEnforceableContractRestriction,
    .deny (f.lawfulRefusal d r),
    .any [f.via323 d r .period, f.general323 d r,
      f.failure d r failedSelfSource, f.intolerable d r unreasonableSelfSource]]

inductive ExpenseKind where
  | incurred | projected
  deriving BEq, Repr

structure SelfRemedyExpense where
  ref : DefectRef
  plan : String
  item : String
  kind : ExpenseKind
  assessed : Observation
  performed : Observation := .unknown
  amountCents : Datum Nat := .unknown
  necessaryForThatAction : Evidence := .unknown
  /-- Der Posten ist im geprüften Umfang der bereits ausgeführten oder der noch offenen Maßnahme zugeordnet. -/
  properlyAllocatedToKind : Evidence := .unknown
  deriving Repr

def SelfRemedyExpense.stillProjected (e : SelfRemedyExpense) (r : Review) : Guard :=
  let label := "Die mit diesem Aufwand bezeichnete Maßnahme ist noch nicht durchgeführt"
  match e.performed with
  | .absent => fact advanceSource label .yes
  | .occurred time =>
    if time.noLaterThan r.asOf then fact advanceSource label .no
    else gap advanceSource "Der als ausgeführt bezeichnete Vorgang liegt nach dem Prüfzeitpunkt"
  | .unknown => gap advanceSource label
  | .disputed => fact advanceSource label .disputed

def SelfRemedyExpense.applicable (e : SelfRemedyExpense) (s : SelfRemedy) (d : DefectCase)
    (r : Review) (kind : ExpenseKind) : Guard :=
  let source := if kind == .incurred then reimbursementSource else advanceSource
  let qualification := match kind with
    | .incurred => .all [e.performed.seen r.asOf "Der Besteller hat die Maßnahme zur Selbstvornahme durchgeführt" [source],
      match e.performed.when? with
      | some time => s.allowed d {r with asOf := time}
      | none => gap source "Berechtigung zur Selbstvornahme bei ihrem tatsächlichen Beginn"]
    | .projected => .all [s.allowed d r, e.stillProjected r]
  .all [d.examination.scope r source,
    .check "Aufwand betrifft genau das Vorhaben und den bezeichneten Mangel"
      (e.kind == kind && e.ref == s.preparation.matter.ref && e.plan == s.definitePlan && !e.item.isEmpty),
    e.assessed.seen r.asOf "Konkrete Aufwandsermittlung" [source], r.onOrAfterConclusion e.assessed source,
    fact source "Aufwand ist für die Beseitigung dieses Mangels erforderlich" e.necessaryForThatAction,
    fact source (if kind == .incurred then "Aufwand wurde für die bezeichnete Selbstvornahme tatsächlich erforderlich"
      else "Noch bevorstehender Aufwand ist diesem konkreten Vorhaben zugeordnet") e.properlyAllocatedToKind,
    qualification]

def SelfRemedyExpense.netCents (e : SelfRemedyExpense) (s : SelfRemedy) (d : DefectCase)
    (r : Review) (kind : ExpenseKind) : Option Nat :=
  if (e.applicable s d r kind).established then e.amountCents.value? else none

namespace Examples

open WorkContracts.Examples (ref contract day)
open WorkDefects.Examples (key review request refusal)
open PerformanceBreach (Occurrence LastAllowed)
open PerformanceRescission (Exchange RelatedEvent CureDemand)

def day4 (n : Std.Time.Day.Ordinal) : Moment := day 2029 4 n
def occ (name : String) (time : Moment) : Occurrence := ⟨name,time.tick?.getD 0,.yes⟩
def matter : CureMatter := ⟨key,"Nacherfüllung des Mangels F33",.yes⟩
def exchange : Exchange := ⟨ref.id,ref.contractor,ref.customer,matter.duty,"Werklohn",
  occ "Werkvertrag" (day 2029 1 15),contract.asOf.tick?.getD 0,.yes,.yes,.yes,.yes,.unknown⟩
def related (name actor : String) (n : Std.Time.Day.Ordinal) : RelatedEvent :=
  ⟨occ name (day4 n),ref.id,matter.duty,actor⟩
def notice : CureDemand := ⟨related "Zugang der Fristsetzung" ref.customer 5,ref.contractor,.yes,.yes,.yes,
  ⟨(day4 20).tick?,.yes⟩,.yes⟩
def emptyRecord : Record α := ⟨none,.yes⟩
def recorded (fact : α) : Record α := ⟨some fact,.yes⟩
def facts : PerformanceRescission.Facts := {PerformanceRescission.Examples.base with
  context := exchange
  due := ⟨(day4 2).tick?,.yes,.yes⟩
  view := ⟨⟨(day4 2).tick?.getD 0,.defective,.no,.no,.yes,.yes⟩,exchange.asOf,.yes⟩
  preparation := {
    period := recorded notice
    refusal := emptyRecord
    refusalSeriousAndFinal := .no
    fixed := {fixedInContract := .no}
    special := emptyRecord
    balancedImmediateRescission := .no
    unsuitableToSetPeriod := .no
    warning := emptyRecord}}
def preparation : PreparationFile := ⟨matter,recorded facts,emptyRecord,emptyRecord,emptyRecord,emptyRecord⟩
def refusedForCosts : RefusalExercise := ⟨key,matter.duty,request,refusal,.occurred (day4 6),ref.contractor,
  ref.customer,.answerToDemand,.yes,.no⟩
def failureRecord : CureBarrier := ⟨key,matter.duty,"Reparaturversuch V9",.occurred (day4 9),.yes⟩
def unbearable : CureBarrier := ⟨key,matter.duty,"Gefahr für funktionsfähiges Bauteil U3",.occurred (day4 8),.yes⟩
def self : SelfRemedy := ⟨preparation,"Fachreparatur R17",ref.customer,.yes⟩
def incurred : SelfRemedyExpense := ⟨key,self.definitePlan,"Rechnung R17",.incurred,.occurred (day4 27),
  .occurred (day4 23),.found 42500,.yes,.yes⟩
def estimate : SelfRemedyExpense := ⟨key,self.definitePlan,"Kostenschätzung K17",.projected,.occurred (day4 18),
  .absent,.found 51000,.yes,.yes⟩
def serious : PerformanceRescission.Facts := {facts with
  preparation.refusal := recorded (related "Endgültige Leistungsverweigerung" ref.contractor 7)
  preparation.refusalSeriousAndFinal := .yes}

def damagesCase : DamagesFile := ⟨ref,{PerformanceBreach.Examples.refused with
  obligation := matter.duty
  debtor := ref.contractor
  creditor := ref.customer
  aroseAt := (day4 2).tick?.getD 0
  asOf := contract.asOf.tick?.getD 0
  cure.finalRefusal := recorded (occ "Ernsthafte und endgültige Weigerung" (day4 7))},.yes⟩

private def openQuestion (g : Guard) : Bool := !g.established && !g.established false

set_option maxRecDepth 8192
set_option maxHeartbeats 15000000

theorem actual_refusal_failure_and_unreasonableness_are_separate_routes_under_636 :
    let withRefusal := {preparation with refused := recorded refusedForCosts}
    let merelyCostly := {preparation with refused := recorded {refusedForCosts with occurred := .absent}}
    let wrongDuty := {preparation with refused := recorded {refusedForCosts with duty := "Fremde Nacherfüllung"}}
    let beforeDemand := {refusedForCosts with occurred := .occurred (day4 4)}
    let allegedAnswer := {preparation with refused := recorded beforeDemand}
    let independentlyExercised := {preparation with refused := recorded {beforeDemand with trigger := .onOwnInitiative .yes}}
    let failed := {preparation with failed := recorded failureRecord}
    let different := {preparation with failed := recorded {failureRecord with duty := "Fremde Pflicht"}}
    let urgent := {preparation with unreasonable := recorded unbearable}
    (withRefusal.waiver review contract .withdrawal .refusalForCosts).established ∧
    (merelyCostly.waiver review contract .withdrawal .refusalForCosts).established false ∧
    (wrongDuty.waiver review contract .withdrawal .refusalForCosts).established false ∧
    (allegedAnswer.waiver review contract .withdrawal .refusalForCosts).established false ∧
    (independentlyExercised.waiver review contract .withdrawal .refusalForCosts).established ∧
    (failed.waiver review contract .damagesInLieu .failed).established ∧
    (different.waiver review contract .damagesInLieu .failed).established false ∧
    (urgent.waiver review contract .reduction .unreasonable).established := by decide

theorem the_general_323_exception_does_not_establish_a_different_281_case :
    let f := {preparation with section323 := recorded serious}
    let damages := {preparation with section281 := recorded damagesCase}
    (f.waiver review contract .withdrawal .general).established ∧
    (f.waiver review contract .damagesInLieu .general).established false ∧
    (damages.waiver review contract .damagesInLieu .general).established ∧
    (damages.waiver review contract .withdrawal .general).established false := by decide

theorem self_remedy_distinguishes_expiry_and_lawful_refusal_and_special_routes :
    let urgent := {self with preparation := {preparation with unreasonable := recorded unbearable}}
    let failed := {self with preparation := {preparation with failed := recorded failureRecord}}
    let withRefusal := {self with preparation := {preparation with refused := recorded refusedForCosts}}
    let during := {contract with asOf := day4 15}
    (self.allowed review contract).established ∧ (self.allowed review during).established false ∧
    (urgent.allowed review during).established ∧ (failed.allowed review during).established ∧
    (withRefusal.preparation.lawfulRefusal review contract).established ∧
    (withRefusal.allowed review contract).established false ∧
    openQuestion ({self with preparation := {preparation with refused := {}}}.allowed review contract) := by decide

theorem expenses_are_allocated_to_the_correct_exercise_and_only_future_costs_are_advanced :
    incurred.netCents self review contract .incurred = some 42500 ∧
    ({incurred with performed := .occurred (day4 18)}.netCents self review contract .incurred) = none ∧
    incurred.netCents self review contract .projected = none ∧
    estimate.netCents self review contract .projected = some 51000 ∧
    ({estimate with performed := .occurred (day4 23)}.applicable self review contract .projected).established false ∧
    openQuestion ({estimate with performed := .unknown}.applicable self review contract .projected) ∧
    ({estimate with necessaryForThatAction := .unknown}.netCents self review contract .projected) = none := by decide

private def waiverCase (id description : String) (f : PreparationFile) (use : ExitUse) : PackageCase :=
  caseFor id description contract (([.general,.refusalForCosts,.failed,.unreasonable] : List Waiver).map
    (fun w => finding contract ("work-period-waiver-" ++ w.id) [w.source] w.label (f.waiver review contract use w)))

private def selfCase (id description : String) (r : Review) (s : SelfRemedy) : PackageCase :=
  let f := s.preparation
  caseFor id description r [
    finding r "self-remedy-permitted" [selfRepairSource] "Der Besteller darf den bezeichneten Mangel selbst beseitigen."
      (s.allowed review r),
    finding r "lawful-refusal-bars-self-remedy" [lawfulRefusalSource] "Eine berechtigte Verweigerung sperrt die Selbstvornahme."
      (f.lawfulRefusal review r),
    finding r "section-323-two-corresponding" [analogousSource] "Ein Tatbestand des § 323 Abs. 2 erfüllt die entsprechende Fristausnahme."
      (f.general323 review r),
    finding r "self-remedy-period-waived-by-failure" [failedSelfSource] "Ein festgestellter Fehlschlag macht die Frist entbehrlich."
      (f.failure review r failedSelfSource),
    finding r "self-remedy-period-waived-by-unreasonableness" [unreasonableSelfSource]
      "Festgestellte Unzumutbarkeit macht die Frist entbehrlich." (f.intolerable review r unreasonableSelfSource)]

private def moneyCase (id description : String) (e : SelfRemedyExpense) (k : ExpenseKind) : PackageCase :=
  let amount := e.netCents self review contract k
  let caption := if k == .incurred then "Erstattung" else "Vorschuss"
  caseFor id description contract [finding contract ("self-remedy-" ++ caption)
    [if k == .incurred then reimbursementSource else advanceSource]
    (amount.elim (caption ++ " für erforderlichen Aufwand im geprüften Werkfall") (fun n => s!"{caption} von {n} Cent"))
    (e.applicable self review contract k)]

end Examples

def package : Package :=
  open Examples in open WorkContracts.Examples (contract) in
  ⟨"work-defect-self-remedies","Fristausnahmen, Selbstvornahme und Vorschuss beim Werkvertrag (§§ 636–637 BGB)",[
    waiverCase "636-AUSGEUEBTE-WEIGERUNG" "Der Unternehmer verweigert die Nacherfüllung tatsächlich wegen unverhältnismäßiger Kosten."
      {preparation with refused := recorded refusedForCosts} .withdrawal,
    waiverCase "636-NUR-KOSTENBEFUND" "Hohe Kosten sind belegt, eine ausgeübte Weigerung ist widerlegt."
      {preparation with refused := recorded {refusedForCosts with occurred := .absent}} .withdrawal,
    waiverCase "636-FREMDE-NACHERFUELLUNG" "Die Weigerung betrifft eine andere Nacherfüllungspflicht zum selben Werkmangel."
      {preparation with refused := recorded {refusedForCosts with duty := "Fremde Nacherfüllung"}} .withdrawal,
    waiverCase "636-FEHLGESCHLAGEN" "Der bezeichnete Reparaturversuch zum selben Mangel ist rechtlich fehlgeschlagen."
      {preparation with failed := recorded failureRecord} .damagesInLieu,
    waiverCase "636-FREMDER-FEHLSCHLAG" "Das vorgelegte Protokoll betrifft eine andere Pflicht."
      {preparation with failed := recorded {failureRecord with duty := "Fremde Pflicht"}} .damagesInLieu,
    waiverCase "636-UNZUMUTBAR" "Fortsetzung der Nacherfüllung ist dem Besteller hier nach der konkreten Lage unzumutbar."
      {preparation with unreasonable := recorded unbearable} .reduction,
    waiverCase "636-ALLGEMEINER-WEG" "Die endgültige Leistungsverweigerung ist für § 323 Abs. 2 geprüft."
      {preparation with section323 := recorded serious} .withdrawal,
    waiverCase "636-281-EIGENER-WEG" "Der Befund für § 281 Abs. 2 ist der Nacherfüllungspflicht aus diesem Vertrag zugeordnet."
      {preparation with section281 := recorded damagesCase} .damagesInLieu,
    selfCase "637-CURE-FRIST-ABGELAUFEN" "Die Nacherfüllungsfrist ist angemessen gesetzt und erfolglos verstrichen."
      contract self,
    selfCase "637-CURE-FRIST-LAEUFT" "Die rechtlich bestimmte Frist läuft noch und es ist keine Ausnahme belegt."
      {contract with asOf := day4 15} self,
    selfCase "637-CURE-VERWEIGERUNG-BERECHTIGT" "Die konkret ausgeübte Weigerung ist rechtlich begründet."
      contract {self with preparation := {preparation with refused := recorded refusedForCosts}},
    selfCase "637-CURE-VERWEIGERUNG-OFFEN" "Ob die Nacherfüllung zu Recht verweigert wurde, lässt die Akte offen."
      contract {self with preparation := {preparation with refused := {}}},
    selfCase "637-323-ENTSPRECHEND" "§ 323 Abs. 2 greift entsprechend ein. Ein rechtmäßiges Verweigerungsrecht ist ausdrücklich nicht ausgeübt."
      {contract with asOf := day4 15} {self with preparation := {preparation with section323 := recorded serious}},
    selfCase "637-REPARATUR-FEHLGESCHLAGEN" "Der konkret ausgewertete Fehlschlag macht die Frist entbehrlich."
      {contract with asOf := day4 15} {self with preparation := {preparation with failed := recorded failureRecord}},
    selfCase "637-REPARATUR-UNZUMUTBAR" "Rechtlich festgestellte Unzumutbarkeit ist dem bezeichneten Mangel zugeordnet."
      {contract with asOf := day4 15} {self with preparation := {preparation with unreasonable := recorded unbearable}},
    moneyCase "637-KOSTEN-TATSAECHLICH" "Die berechtigte Selbstvornahme wurde durchgeführt und die erforderliche Rechnung beziffert."
      incurred .incurred,
    moneyCase "637-KOSTEN-ZU-FRUEH" "Die Rechnung betrifft eine Selbstvornahme während noch laufender Nacherfüllungsfrist."
      {incurred with performed := .occurred (day4 18)} .incurred,
    moneyCase "637-VORSCHUSS-KOSTEN" "Die voraussichtlichen Kosten der noch bevorstehenden Selbstvornahme sind erforderlich und beziffert."
      estimate .projected,
    moneyCase "637-VORSCHUSS-BEREITS-DURCHGEFUEHRT" "Die Maßnahme, für die noch Vorschuss verlangt wird, wurde bereits durchgeführt."
      {estimate with performed := .occurred (day4 23)} .projected,
    moneyCase "637-VORSCHUSS-NICHT-ERFORDERLICH" "Der bezeichnete Zusatzaufwand ist ausdrücklich nicht erforderlich."
      {estimate with necessaryForThatAction := .no} .projected
  ]⟩

end GermanLegalLean.BGB.WorkDefectSelfRemedies
