import Std

namespace GermanLegalLean

abbrev Tick := Nat

/-- Nur ausdrücklich festgestellte Werte dienen als Prämissen. -/
inductive Evidence where
  | yes | no | unknown | disputed
  deriving BEq, DecidableEq, Repr, Inhabited

inductive Basis where
  | casePremise | comparison | interpretation
  deriving BEq, DecidableEq, Repr

structure Premise where
  label : String
  evidence : Evidence
  basis : Basis
  sources : List String := []
  deriving BEq, DecidableEq, Repr

/-- Endliche, vorzeichenbehaftete Bedingungen. Verneinung prüft negative
    Belege; sie ist keine Negation durch Fehlschlagen der Suche. -/
inductive Guard where
  | atom (premise : Premise)
  | constant (value : Bool)
  | neg (guard : Guard)
  | conj (left right : Guard)
  | disj (left right : Guard)
  deriving Repr

namespace Guard

def fact (label : String) (evidence : Evidence) (sources : List String := []) : Guard :=
  .atom ⟨label, evidence, .casePremise, sources⟩

def check (label : String) (value : Bool) : Guard :=
  .atom ⟨label, if value then .yes else .no, .comparison, []⟩

def assumed (label : String) (value : Bool) (sources : List String := []) : Guard :=
  .atom ⟨label, if value then .yes else .no, .interpretation, sources⟩

def top : Guard := .constant true

def bottom : Guard := .constant false

def deny := Guard.neg

def all : List Guard → Guard
  | [] => top
  | [guard] => guard
  | guard :: tail => .conj guard (all tail)

def any : List Guard → Guard
  | [] => bottom
  | [guard] => guard
  | guard :: tail => .disj guard (any tail)

/-- Independent propositional reading of positive and negative support. -/
def Holds (guard : Guard) (positive : Bool) : Prop :=
  match guard with
  | .atom p => p.evidence = (if positive then .yes else .no)
  | .constant value => value = positive
  | .neg condition => condition.Holds (!positive)
  | .conj left right =>
    if positive then left.Holds true ∧ right.Holds true else left.Holds false ∨ right.Holds false
  | .disj left right =>
    if positive then left.Holds true ∨ right.Holds true else left.Holds false ∧ right.Holds false

def established (guard : Guard) (positive : Bool := true) : Bool :=
  match guard with
  | .atom p => decide (p.evidence = (if positive then .yes else .no))
  | .constant value => value == positive
  | .neg condition => condition.established (!positive)
  | .conj left right =>
    if positive then left.established && right.established
    else left.established false || right.established false
  | .disj left right =>
    if positive then left.established || right.established
    else left.established false && right.established false

theorem established_iff (guard : Guard) (positive : Bool) :
    guard.established positive = true ↔ guard.Holds positive := by
  induction guard generalizing positive with
  | atom p => simp [established, Holds]
  | constant value => simp [established, Holds]
  | neg guard ih => exact ih (!positive)
  | conj left right ihL ihR =>
    cases positive <;> simp [established, Holds, ihL, ihR]
  | disj left right ihL ihR =>
    cases positive <;> simp [established, Holds, ihL, ihR]

def premises : Guard → List Premise
  | .atom p => [p]
  | .constant _ => []
  | .neg guard => guard.premises
  | .conj left right | .disj left right => left.premises ++ right.premises

/-- Liefert die relevanten Lücken eines derzeit weder belegten noch
    widerlegten Zweigs, unter Ausblendung definitiv gesperrter Teilzweige. -/
def gaps (guard : Guard) (positive : Bool := true) : List Premise :=
  if guard.established positive || guard.established (!positive) then [] else
  match guard with
  | .atom p => [p]
  | .constant _ => []
  | .neg child => child.gaps (!positive)
  | .conj left right | .disj left right => left.gaps positive ++ right.gaps positive

/-- Belegte Blätter eines Schlussweges. Bei mehreren belegten Alternativen
    liefert der Pfad die Belege aller dieser Alternativen. -/
def witnesses (guard : Guard) (positive : Bool := true) : List Premise :=
  if !guard.established positive then [] else
  match guard with
  | .atom p => [p]
  | .constant _ => []
  | .neg child => child.witnesses (!positive)
  | .conj left right | .disj left right => left.witnesses positive ++ right.witnesses positive

end Guard

inductive Subject where
  | person (id : String)
  | declaration (id : String)
  | contract (id : String)
  | unilateral (id : String)
  | performance (id : String)
  | consent (id : String)
  | authorization (id : String)
  | approval (id : String)
  | withdrawal (id : String)
  | disposition (id : String)
  deriving BEq, DecidableEq, Repr

inductive TransactionKind where
  | standalone | contract | unilateral
  deriving BEq, DecidableEq, Repr

structure Situation where
  id : String
  description : String := ""
  actor : String := "P"
  counterparty : String := "G"
  representative : String := "V"
  declaration : String := "E"
  act : String := "K"
  kind : TransactionKind := .contract
  declarationAt : Tick := 10
  actAt : Tick := 10
  asOf : Tick := 10
  normSet : String := "bgb-gii-xml-20261202-215508"
  temporalApplicability : Evidence := .unknown
  deriving Repr

def Situation.actSubject (s : Situation) : Subject :=
  match s.kind with
  | .standalone => .declaration s.declaration
  | .contract => .contract s.act
  | .unilateral => .unilateral s.act

inductive Question where
  | majority | capacity | declarationNullity | consentRequirement | consentEvent
  | transactionValidity | performanceRegime | approvalAuthority | approvalProcedure
  | approvalEvent | withdrawalRight | withdrawalEvent | authorization
  | adjudication | intermediateDisposition
  deriving BEq, DecidableEq, Repr

inductive Outcome where
  | adult | minor
  | incapable | limited | fullCapacity
  | declarationVoid
  | consentRequired | consentNotRequired | priorConsentGiven | priorConsentRevoked
  | consentRejectionBlocked | consentDeclarationRejected | consentFormIndependent
  | capacityEffective | approvalPending | capacityIneffective
  | performanceFiction | fictionExcluded
  | representativeApproves | personApproves | counterpartyOnly | deadlineApplies
  | approvalVoided | decisionRejected | approvalGranted | approvalTiming | approvalRefused | refusalDeemed
  | mayWithdraw | withdrawalExcluded | minorRecipientPermitted | withdrawalExercised
  | authorizationGranted | authorizationChanged | authorizationPresumed
  | judicialSubstitution | judicialSubstitutionPermitted | judicialDuty
  | authorizationCourtException | protectedDisposition
  deriving BEq, DecidableEq, Repr

def Outcome.question : Outcome → Question
  | .adult | .minor => .majority
  | .incapable | .limited | .fullCapacity => .capacity
  | .declarationVoid => .declarationNullity
  | .consentRequired | .consentNotRequired => .consentRequirement
  | .priorConsentGiven | .priorConsentRevoked | .consentRejectionBlocked |
    .consentDeclarationRejected | .consentFormIndependent => .consentEvent
  | .capacityEffective | .approvalPending | .capacityIneffective => .transactionValidity
  | .performanceFiction | .fictionExcluded => .performanceRegime
  | .representativeApproves | .personApproves => .approvalAuthority
  | .counterpartyOnly | .deadlineApplies => .approvalProcedure
  | .approvalVoided | .decisionRejected | .approvalGranted | .approvalTiming | .approvalRefused | .refusalDeemed =>
    .approvalEvent
  | .mayWithdraw | .withdrawalExcluded => .withdrawalRight
  | .minorRecipientPermitted | .withdrawalExercised => .withdrawalEvent
  | .authorizationGranted | .authorizationChanged | .authorizationPresumed |
    .authorizationCourtException => .authorization
  | .judicialSubstitution | .judicialSubstitutionPermitted | .judicialDuty => .adjudication
  | .protectedDisposition => .intermediateDisposition

/-- Geschlossene Liste begründeter Gegensätze für die Fragen des MVP. -/
def Outcome.incompatible (a b : Outcome) : Bool :=
  match a, b with
  | .adult, .minor | .minor, .adult
  | .incapable, .limited | .limited, .incapable
  | .incapable, .fullCapacity | .fullCapacity, .incapable
  | .limited, .fullCapacity | .fullCapacity, .limited
  | .consentRequired, .consentNotRequired | .consentNotRequired, .consentRequired
  | .capacityEffective, .capacityIneffective | .capacityIneffective, .capacityEffective
  | .capacityEffective, .approvalPending | .approvalPending, .capacityEffective
  | .capacityIneffective, .approvalPending | .approvalPending, .capacityIneffective
  | .performanceFiction, .fictionExcluded | .fictionExcluded, .performanceFiction
  | .representativeApproves, .personApproves | .personApproves, .representativeApproves
  | .mayWithdraw, .withdrawalExcluded | .withdrawalExcluded, .mayWithdraw => true
  | _, _ => false

structure Rule where
  id : String
  sources : List String
  subject : Subject
  outcome : Outcome
  guard : Guard
  fromAt : Option Tick := none
  eventAt : Option Tick := none
  deriving Repr

def mkRule (id : String) (sources : List String) (subject : Subject)
    (outcome : Outcome) (guard : Guard) (fromAt : Option Tick := none)
    (eventAt : Option Tick := none) : Rule :=
  ⟨id, sources, subject, outcome, guard, fromAt, eventAt⟩

structure Context where
  caseId : String
  normSet : String
  profile : String
  asOf : Tick
  deriving BEq, DecidableEq, Repr

/-- Gleicher Gegenstand, gleiche Rechtsfrage und überlappender aktueller
    Wirkungsumfang. Die Frage enthält den konkreten sachlichen Umfang. -/
def Rule.sameScope (left right : Rule) : Bool :=
  decide (left.subject = right.subject ∧ left.outcome.question = right.outcome.question)

def Rule.guardAt (rule : Rule) (time : Tick) : Guard :=
  .conj rule.guard (rule.fromAt.elim .top fun start => .check "Wirkungsbeginn erreicht" (start ≤ time))

def supported (time : Tick) (rules : List Rule) : List Rule :=
  rules.filter fun rule => (rule.guardAt time).established

theorem mem_supported_iff (time : Tick) (rules : List Rule) (rule : Rule) :
    rule ∈ supported time rules ↔ rule ∈ rules ∧ (rule.guardAt time).Holds true := by
  simp [supported, Guard.established_iff]

end GermanLegalLean
