import GermanLegalLean.Statutes.BGB.ServiceContracts

namespace GermanLegalLean.BGB.EmploymentContracts

open AvoidanceGrounds (Moment Observation)
open ServiceContracts (ServiceRef ServiceAgreement FeeReview)

abbrev workSource := "bgb.611a.1.1.dependent-directed-work-in-anothers-service"
abbrev contentSource := "bgb.611a.1.2.directed-content"
abbrev executionSource := "bgb.611a.1.2.directed-performance"
abbrev timeSource := "bgb.611a.1.2.directed-time"
abbrev placeSource := "bgb.611a.1.2.directed-place"
abbrev freedomSource := "bgb.611a.1.3.lack-of-essential-freedom"
abbrev natureSource := "bgb.611a.1.4.nature-of-the-work-affects-dependence"
abbrev overallSource := "bgb.611a.1.5.overall-appraisal-of-all-circumstances"
abbrev actualSource := "bgb.611a.1.6.actual-work-prevails-over-contractual-label"
abbrev feesSource := "bgb.611a.2.1.employer-must-pay-agreed-remuneration"
abbrev retaliatoryTermSource := "bgb.612a.1.retaliatory-agreement-prohibited"
abbrev retaliatoryMeasureSource := "bgb.612a.1.retaliatory-measure-prohibited"

private def premise (source label : String) (value : Evidence) : Guard := .fact label value [source]
private def missing (source label : String) : Guard := premise source label .unknown

/-- The domain is an object of the claim about a right to give directions. -/
inductive DirectionDomain where
  | content | performance | time | place
  deriving Repr, BEq

def DirectionDomain.source : DirectionDomain → String
  | .content => contentSource
  | .performance => executionSource
  | .time => timeSource
  | .place => placeSource

def DirectionDomain.label : DirectionDomain → String
  | .content => "Inhalt der Tätigkeit"
  | .performance => "Durchführung der Tätigkeit"
  | .time => "Arbeitszeit"
  | .place => "Arbeitsort"

def DirectionDomain.key : DirectionDomain → String
  | .content => "content"
  | .performance => "performance"
  | .time => "time"
  | .place => "place"

inductive Basis where
  | assignedDuties (details : String) (contractualDutiesDetermined : Evidence)
  | observedWork (occasion : String) (conduct : Observation) (showsTheWayThisContractIsCarriedOut : Evidence)
  | unknown | disputed
  deriving Repr

structure WorkReview where
  agreement : ServiceAgreement
  file : String
  basis : Basis
  labelInContract : String
  personallyObligedToWorkInServiceOfThisRecipient : Evidence := .unknown
  workDeterminedByRecipient : Evidence := .unknown
  canEssentiallyChooseOwnActivities : Evidence := .unknown
  canEssentiallyChooseOwnWorkingTime : Evidence := .unknown
  deriving Repr

def WorkReview.assessmentBasis (r : WorkReview) (src : String) : Guard := .all [
  r.agreement.scope src,
  .check "Die für diese Tätigkeit einschlägige Akte ist angegeben" !r.file.isEmpty,
  match r.basis with
  | .assignedDuties details verified => .all [
      .check "Die konkrete vertragliche Pflicht zur Arbeit ist bezeichnet" !details.isEmpty,
      premise src "Die Vertragsdurchführung ist für die bezeichneten Pflichten rechtlich bestimmt" verified]
  | .observedWork details occurred verified => .all [
      .check "Der Vorgang aus der tatsächlichen Durchführung ist zugeordnet" !details.isEmpty,
      occurred.seen r.agreement.asOf "Die konkrete Vertragsdurchführung ist beobachtet" [src],
      (match r.agreement.concluded.when?,occurred.when? with
       | some before,some atTime => .check "Beobachtung betrifft die Durchführung beim oder nach Vertragsschluss" (before.noLaterThan atTime)
       | _,_ => missing src "Tatsächliche Durchführung und konkreter Vertragsschluss sind zeitlich zugeordnet"),
      premise src "Der beobachtete Vorgang betrifft die tatsächliche Durchführung dieses Vertrags" verified]
  | .unknown => missing src "Einschlägige Vertragspflichten und tatsächliche Durchführung"
  | .disputed => premise src "Vertragspflichten oder tatsächliche Durchführung sind streitig" .disputed]

structure RightToDirect where
  ref : ServiceRef
  file : String
  holder : String
  worker : String
  domain : DirectionDomain
  established : Evidence := .unknown
  deriving Repr

def RightToDirect.applies (d : RightToDirect) (r : WorkReview) : Guard :=
  let src := d.domain.source
  if d.ref != r.agreement.ref || d.file != r.file || d.holder != r.agreement.ref.recipient ||
      d.worker != r.agreement.ref.provider then
    missing src "Befund über das Weisungsrecht derselben Beteiligten für die konkrete Tätigkeit"
  else .all [r.assessmentBasis src,
    premise src s!"Für {d.domain.label} besteht das bezeichnete Weisungsrecht" d.established]

/-- The specified reading tests whether the worker has essential freedom over work and working time together. -/
def WorkReview.boundByInstructions (r : WorkReview) : Guard := .all [r.assessmentBasis freedomSource,
  .deny (.all [
    premise freedomSource "Die tätige Person kann ihre Tätigkeit im Wesentlichen frei gestalten"
      r.canEssentiallyChooseOwnActivities,
    premise freedomSource "Die tätige Person kann die Arbeitszeit im Wesentlichen frei bestimmen"
      r.canEssentiallyChooseOwnWorkingTime])]

structure DependenceAssessment where
  ref : ServiceRef
  file : String
  jobNature : String
  extent : String
  natureLegallyConsideredInTheDetermination : Evidence := .unknown
  personIsSubordinatedToThisOrganisation : Evidence := .unknown
  deriving Repr

def DependenceAssessment.withNature (d : DependenceAssessment) (r : WorkReview) : Guard :=
  if d.ref != r.agreement.ref || d.file != r.file || d.jobNature.isEmpty || d.extent.isEmpty then
    missing natureSource "Eigenart und Grad der persönlichen Abhängigkeit betreffen dieselbe Tätigkeit"
  else .all [r.assessmentBasis natureSource,
    premise natureSource s!"Die Eigenart der Tätigkeit ({d.jobNature}) ist im festgestellten Grad ({d.extent}) berücksichtigt"
      d.natureLegallyConsideredInTheDetermination]

def DependenceAssessment.personal (d : DependenceAssessment) (r : WorkReview) : Guard := .all [d.withNature r,
  premise workSource "Für die bezeichneten Dienste ist die persönliche Eingliederung in die fremde Arbeitsorganisation rechtsbezogen beurteilt"
    d.personIsSubordinatedToThisOrganisation]

structure OverallAssessment where
  ref : ServiceRef
  file : String
  circumstances : List String
  evidenceFromBothPerspectivesExamined : Evidence := .unknown
  allRelevantCircumstancesTakenTogether : Evidence := .unknown
  deriving Repr

def OverallAssessment.qualified (o : OverallAssessment) (r : WorkReview) : Guard :=
  if o.ref != r.agreement.ref || o.file != r.file then
    missing overallSource "Gesamtbetrachtung für denselben Arbeitsplatz und Bewertungszeitpunkt"
  else .all [r.assessmentBasis overallSource,
    .check "Berücksichtigte Umstände sind konkret dokumentiert" (!o.circumstances.isEmpty && o.circumstances.all (!·.isEmpty)),
    premise overallSource "Die Akte berücksichtigt Belege zur Bindung und zu eigenen Gestaltungsmöglichkeiten"
      o.evidenceFromBothPerspectivesExamined,
    premise overallSource "Die für genau diese Tätigkeit maßgeblichen Umstände sind gemeinsam gewürdigt"
      o.allRelevantCircumstancesTakenTogether]

structure EmploymentAssessment where
  review : WorkReview
  personal : DependenceAssessment
  overall : OverallAssessment
  deriving Repr

def EmploymentAssessment.employee (e : EmploymentAssessment) : Guard := .all [
  e.review.boundByInstructions,e.personal.personal e.review,e.overall.qualified e.review,
  premise workSource "Die Person schuldet gerade diesem Empfänger persönliche Arbeit in dessen Diensten"
    e.review.personallyObligedToWorkInServiceOfThisRecipient,
  premise workSource "Die konkrete Arbeit ist nach der festgestellten Organisation fremdbestimmt"
    e.review.workDeterminedByRecipient]

def EmploymentAssessment.actualDespiteLabel (e : EmploymentAssessment) : Guard :=
  match e.review.basis with
  | .observedWork .. => e.employee
  | .disputed => premise actualSource "Tatsächliche Vertragsdurchführung ist streitig" .disputed
  | _ => missing actualSource "Geprüfte tatsächliche Durchführung gegenüber der Vertragsbezeichnung"

def EmploymentAssessment.payOwed (e : EmploymentAssessment) (fee : FeeReview) : Guard := .all [e.employee,
  .any [fee.expressOwed e.review.agreement, fee.implied e.review.agreement]]

structure RightsExercise where
  ref : ServiceRef
  file : String
  id : String
  exercisedBy : String
  assignedRight : String
  occurrence : Observation
  lawfulExerciseOfThisRight : Evidence := .unknown
  deriving Repr

def RightsExercise.qualified (x : RightsExercise) (a : EmploymentAssessment) (src : String) : Guard :=
  let r := a.review
  if x.ref != r.agreement.ref || x.file != r.file || x.exercisedBy != r.agreement.ref.provider ||
      x.id.isEmpty || x.assignedRight.isEmpty then
    missing src "Ausübung eines bezeichneten Rechts durch den betroffenen Arbeitnehmer"
  else .all [x.occurrence.seen r.agreement.asOf "Der Arbeitnehmer hat sein konkret bezeichnetes Recht ausgeübt" [src],
    (match r.agreement.concluded.when?,x.occurrence.when? with
     | some created,some exercised => .check "Die bezeichnete Rechtsausübung liegt beim oder nach Abschluss des Arbeitsvertrags"
         (created.noLaterThan exercised)
     | _,_ => missing src "Zuordnung der Rechtsausübung zum zeitlich einschlägigen Arbeitsverhältnis"),
    premise src "Diese Ausübung des bezeichneten Rechts war im konkreten Arbeitsverhältnis zulässig"
      x.lawfulExerciseOfThisRight]

inductive EmployerActionKind where
  | agreement | measure | unknown | disputed
  deriving BEq, Repr

def EmployerActionKind.source : EmployerActionKind → String
  | .agreement => retaliatoryTermSource
  | _ => retaliatoryMeasureSource

structure EmployerAction where
  ref : ServiceRef
  file : String
  id : String
  actedBy : String
  affectedWorker : String
  act : Observation
  kind : EmployerActionKind := .unknown
  linkedRightsExercise : String
  employeeStatusAtThisAct : Evidence := .unknown
  actualDisadvantageInThisAct : Evidence := .unknown
  legalCausalLinkToThisExercise : Evidence := .unknown
  rightsExercisedFirstAtCommonTime : Evidence := .unknown
  deriving Repr

def EmployerAction.retaliation (act : EmployerAction) (x : RightsExercise) (a : EmploymentAssessment)
    (expected : EmployerActionKind) : Guard :=
  let r := a.review
  let src := expected.source
  if act.ref != r.agreement.ref || act.file != r.file || act.id.isEmpty || act.linkedRightsExercise != x.id ||
      act.actedBy != r.agreement.ref.recipient || act.affectedWorker != r.agreement.ref.provider then
    missing src "Maßnahme oder Vereinbarung mit Nachteil und konkret zugeordneter Rechtsausübung desselben Arbeitnehmers"
  else .all [a.employee,x.qualified a src,
    act.act.seen r.agreement.asOf "Konkrete Vereinbarung oder Maßnahme ist erfolgt" [src],
    (match act.kind with
     | .agreement | .measure => .check "Die Benachteiligung betrifft die bezeichnete Art des Arbeitgeberhandelns" (act.kind == expected)
     | .unknown => missing src "Einordnung als Maßnahme oder Vereinbarung"
     | .disputed => premise src "Einordnung des Arbeitgeberhandelns ist streitig" .disputed),
    premise src "Arbeitgeberstellung und Arbeitnehmerstellung gelten zum Zeitpunkt dieses Arbeitgeberhandelns"
      act.employeeStatusAtThisAct,
    premise src "Das Arbeitgeberhandeln benachteiligt die konkret betroffene Person"
      act.actualDisadvantageInThisAct,
    (match x.occurrence.when?,act.act.when? with
     | some earlier,some later =>
       if earlier.noLaterThan later && later.noLaterThan earlier then
         premise src "Bei gleicher Zeitmarke ging die Rechtsausübung der Handlung voraus" act.rightsExercisedFirstAtCommonTime
       else .check "Das Arbeitgeberhandeln liegt nach der konkret bezeichneten Rechtsausübung" (earlier.noLaterThan later)
     | _,_ => missing src "Zeitliche Zuordnung der Rechtsausübung und der Benachteiligung"),
    premise src "Die Benachteiligung erfolgt gerade wegen dieser zulässigen Rechtsausübung"
      act.legalCausalLinkToThisExercise]

private def record (id description : String) (a : ServiceAgreement) (sources : List String) (check : Guard)
    (atTime : Option Tick := none) : Branch String :=
  ⟨"employment-" ++ id,sources,a.ref.subject,description,check,if check.established then atTime else none⟩

def RightToDirect.finding (d : RightToDirect) (r : WorkReview) : Branch String :=
  record s!"instruction-{d.domain.key}" s!"Das für die Arbeit bezeugte Weisungsrecht betrifft {d.domain.label}."
    r.agreement [d.domain.source] (d.applies r)

def EmploymentAssessment.findings (e : EmploymentAssessment) (f : FeeReview) : List (Branch String) :=
  let r := e.review
  [record "dependent-work" "Die festgestellte Arbeitsbeziehung besteht in weisungsgebundener, fremdbestimmter Arbeit in persönlicher Abhängigkeit."
      r.agreement [workSource] e.employee,
   record "restrictions-on-essential-freedom" "Die Person kann Tätigkeit und Arbeitszeit zusammen im festgestellten Umfang nicht im Wesentlichen frei bestimmen."
      r.agreement [freedomSource] r.boundByInstructions,
   record "nature-of-work-considered" "Die Eigenart der Tätigkeit ist bei der Prüfung des Grades persönlicher Abhängigkeit berücksichtigt."
      r.agreement [natureSource] (e.personal.withNature r),
   record "overall-appraisal-documented" "Die maßgeblichen Umstände des konkreten Arbeitsplatzes liegen in einer rechtlichen Gesamtbetrachtung vor."
      r.agreement [overallSource] (e.overall.qualified r),
   record "actual-performance-prevails-over-contract-name"
      s!"Die tatsächliche Vertragsdurchführung trägt die Einordnung als Arbeitsverhältnis. Die Akte bezeichnet den Vertrag als ‚{r.labelInContract}‘."
      r.agreement [actualSource] e.actualDespiteLabel,
   record "agreed-remuneration-from-employer" "Der Arbeitgeber schuldet die vereinbarte Vergütung für dieses Arbeitsverhältnis."
      r.agreement [feesSource] (e.payOwed f)]

def EmployerAction.prohibitionFindings (act : EmployerAction) (x : RightsExercise)
    (a : EmploymentAssessment) : List (Branch String) :=
  let time := act.act.when?.bind Moment.tick?
  [record "retaliatory-agreement-prohibited" "Die konkret benachteiligende Vereinbarung wegen zulässiger Rechtsausübung ist dem Arbeitgeber verboten."
      a.review.agreement [retaliatoryTermSource] (act.retaliation x a .agreement) time,
   record "retaliatory-measure-prohibited" "Die konkret benachteiligende Maßnahme wegen zulässiger Rechtsausübung ist dem Arbeitgeber verboten."
      a.review.agreement [retaliatoryMeasureSource] (act.retaliation x a .measure) time]

namespace Examples

open Std.Time

private def day (d : Day.Ordinal) : Moment := ⟨PlainDate.ofYearMonthDayClip 2027 9 d,0⟩
private def key : ServiceRef := ⟨"Werkstattvereinbarung W70","Gwen","Montagebetrieb Karo","Wartung von Werkzeugen"⟩
private def agreement : ServiceAgreement := ⟨key,day 23,.occurred (day 2),.yes,.yes,.yes⟩
private def r : WorkReview := ⟨agreement,"Arbeitsakte W70",
  .observedWork "Einsatz in der betrieblichen Wartungsschicht" (.occurred (day 7)) .yes,
  "Dienstleistung auf eigene Rechnung",.yes,.yes,.yes,.no⟩
private def dependence : DependenceAssessment := ⟨key,r.file,"Arbeit an vom Betrieb zugewiesenen Maschinen","In Schichtbetrieb eingebunden",.yes,.yes⟩
private def weighed : OverallAssessment := ⟨key,r.file,["Zuweisung der Arbeitsmittel", "Bindung an Schichtzeiten", "Freie Wahl einzelner Reparaturabläufe"],.yes,.yes⟩
private def worker : EmploymentAssessment := ⟨r,dependence,weighed⟩
private def fee : FeeReview := {
  ref := key
  payer := key.recipient
  payee := key.provider
  term := .express "Lohnabrede W70" (.agreed (.found 223000) .yes) .yes
}
private def instruction (d : DirectionDomain) : RightToDirect := ⟨key,r.file,key.recipient,key.provider,d,.yes⟩
private def exercise : RightsExercise := ⟨key,r.file,"Rechtsausübung Q4",key.provider,
  "Belegtes Recht aus demselben Arbeitsverhältnis",.occurred (day 11),.yes⟩
private def penalty : EmployerAction := ⟨key,r.file,"Maßnahme F4",key.recipient,key.provider,.occurred (day 14),
  .measure,exercise.id,.yes,.yes,.yes,.unknown⟩
private def harmfulAgreement := {penalty with id := "Vereinbarung X8",kind := .agreement}
private def openBy (g : Guard) : Bool := !g.established && !g.established false

set_option maxHeartbeats 13500000
set_option maxRecDepth 8192

theorem instructions_scope_four_domains_and_they_need_matching_parties :
  ((instruction .content).applies r).established = true ∧
  ((instruction .performance).applies r).established = true ∧
  ((instruction .time).applies r).established = true ∧
  ((instruction .place).applies r).established = true ∧
  (({instruction .performance with established := .no} : RightToDirect).applies r).established false = true ∧
  openBy (({instruction .content with holder := "Fremde Firma"} : RightToDirect).applies r) = true := by decide

theorem actual_obligations_essential_freedom_and_overall_review_are_separate :
  r.boundByInstructions.established = true ∧ worker.employee.established = true ∧
  ({worker with review := {r with canEssentiallyChooseOwnWorkingTime := .yes}}.employee).established false = true ∧
  ({worker with personal := {dependence with personIsSubordinatedToThisOrganisation := .no}}.employee).established false = true ∧
  openBy ({worker with overall := {weighed with allRelevantCircumstancesTakenTogether := .unknown}}.employee) = true ∧
  openBy ({worker with personal := {dependence with natureLegallyConsideredInTheDetermination := .unknown}}.employee) = true := by decide

theorem only_the_actual_path_disregards_a_different_name_and_pay_needs_its_agreement :
  worker.actualDespiteLabel.established = true ∧
  ({worker with review := {r with labelInContract := "Schichtvertrag"}}.actualDespiteLabel).established = true ∧
  ({worker with review := {r with basis := .assignedDuties "Schichtarbeit" .yes}}.employee).established = true ∧
  openBy ({worker with review := {r with basis := .assignedDuties "Schichtarbeit" .yes}}.actualDespiteLabel) = true ∧
  ({worker with review := {r with basis := .observedWork "Schichtarbeit" .absent .yes}}.actualDespiteLabel).established false = true ∧
  (worker.payOwed fee).established = true ∧
  (worker.payOwed {fee with payer := "Unbeteiligte Dritte"}).established false = true := by decide

theorem prohibited_disadvantage_depends_on_lawfulness_cause_and_its_specific_action :
  (penalty.retaliation exercise worker .measure).established = true ∧
  (harmfulAgreement.retaliation exercise worker .agreement).established = true ∧
  (penalty.retaliation exercise worker .agreement).established false = true ∧
  (penalty.retaliation {exercise with lawfulExerciseOfThisRight := .no} worker .measure).established false = true ∧
  ({penalty with legalCausalLinkToThisExercise := .no}.retaliation exercise worker .measure).established false = true ∧
  ({penalty with act := .occurred (day 10)}.retaliation exercise worker .measure).established false = true ∧
  openBy ({penalty with act := exercise.occurrence}.retaliation exercise worker .measure) = true := by decide

private def demo (id description : String) (findings : List (Branch String)) : PackageCase :=
  ⟨"employment-" ++ id,description,findings,agreement.asOf.tick?,[],[]⟩

def cases : List PackageCase := [
  demo "work-in-shift-organisation" "Die als freie Mitarbeit bezeichnete Tätigkeit läuft nachweislich in einer fremden Schichtorganisation. Einzelne Abläufe bleiben der Person überlassen."
    (worker.findings fee),
  demo "essential-freedom-on-both-questions" "Die Person kann im Wesentlichen sowohl ihre Tätigkeit gestalten als auch ihre Arbeitszeit selbst bestimmen."
    ({worker with review := {r with canEssentiallyChooseOwnWorkingTime := .yes}}.findings fee),
  demo "no-proven-overall-appraisal" "Für dieselbe Tätigkeit steht die Gesamtwürdigung noch aus."
    ({worker with overall := {weighed with allRelevantCircumstancesTakenTogether := .unknown}}.findings fee),
  demo "assigned-work-without-observed-practice" "Die vertraglich bestimmten Arbeitspflichten liegen als Grundlage vor. Die tatsächliche Durchführung ist noch nicht beobachtet."
    ({worker with review := {r with basis := .assignedDuties "Schichtarbeit" .yes}}.findings fee),
  demo "four-instruction-domains" "Vier zugeordnete Befunde belegen das Weisungsrecht in bestimmten Bereichen."
    ([DirectionDomain.content,.performance,.time,.place].map fun d => (instruction d).finding r),
  demo "different-employer-in-direction-evidence" "Die Akte zur Weisung über den Arbeitsort betrifft eine andere Firma."
    [({instruction .place with holder := "Fremde Firma"} : RightToDirect).finding r],
  demo "workplace-character-unassessed" "Belege zu Arbeitszeiten und Pflichten liegen vor. Ob die Tätigkeitsart bei der Abhängigkeit angemessen berücksichtigt ist, bleibt offen."
    ({worker with personal := {dependence with natureLegallyConsideredInTheDetermination := .unknown}}.findings fee),
  demo "retaliatory-measure-after-exercise" "Die Maßnahme benachteiligt die Arbeitnehmerin gerade wegen derselben nachgewiesen zulässigen Rechtsausübung."
    (penalty.prohibitionFindings exercise worker),
  demo "retaliatory-term-after-exercise" "Eine konkret zugeordnete Vereinbarung benachteiligt die Arbeitnehmerin wegen derselben zulässigen Rechtsausübung."
    (harmfulAgreement.prohibitionFindings exercise worker),
  demo "independent-reason-for-measure" "Die Maßnahme beruht erwiesenermaßen auf einem anderen Grund."
    ({penalty with legalCausalLinkToThisExercise := .no}.prohibitionFindings exercise worker),
  demo "exercise-and-action-in-open-order" "Die Nachweise datieren Rechtsausübung und Maßnahme auf dieselbe Zeitmarke. Die Reihenfolge bleibt offen."
    ({penalty with act := exercise.occurrence}.prohibitionFindings exercise worker)]

end Examples

def package : Package := ⟨"employment-contracts", "Weisungsgebundene Arbeit und Maßregelungsverbot nach §§ 611a und 612a BGB", Examples.cases⟩

end GermanLegalLean.BGB.EmploymentContracts
