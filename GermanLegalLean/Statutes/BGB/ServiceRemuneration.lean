import GermanLegalLean.Statutes.BGB.CreditorDefault
import GermanLegalLean.Statutes.BGB.ServiceContracts

namespace GermanLegalLean.BGB.ServiceRemuneration

open AvoidanceGrounds (Moment Observation)
open Obligations (Datum)
open ServiceContracts (ServiceAgreement ServiceRef Promise FeeReview)

abbrev performedSource := "bgb.614.1.remuneration-due-after-performance"
abbrev periodSource := "bgb.614.2.time-based-remuneration-due-after-each-period"
abbrev defaultSource := "bgb.615.1.agreed-remuneration-despite-nonperformance-in-acceptance-default"
abbrev noMakeupSource := "bgb.615.1.no-subsequent-performance-required"
abbrev savedSource := "bgb.615.2.deduction-of-expenses-saved"
abbrev earnedSource := "bgb.615.2.deduction-of-other-earnings"
abbrev forgoneSource := "bgb.615.2.deduction-of-maliciously-omitted-earnings"
abbrev riskSource := "bgb.615.3.corresponding-application-for-employer-borne-risk"
abbrev personalSource := "bgb.616.1.remuneration-kept-during-short-faultless-personal-prevention"
abbrev insuranceSource := "bgb.616.2.deduction-of-statutory-health-or-accident-insurance-benefits"

private def fact (source label : String) (value : Evidence) : Guard := .fact label value [source]
private def gap (source label : String) : Guard := fact source label .unknown

private def before (first second : Moment) : Bool :=
  first.noLaterThan second && !second.noLaterThan first

structure PartRef where
  service : ServiceRef
  part : String
  deriving Repr, BEq

structure ServicePart where
  ref : PartRef
  starts : Moment
  firstAfter : Moment
  legallyIdentifiedPartOfThisAgreement : Evidence := .unknown
  deriving Repr

def ServicePart.includes (part : ServicePart) (time : Moment) : Bool :=
  part.starts.noLaterThan time && before time part.firstAfter

structure PayContext where
  agreement : ServiceAgreement
  promised : Promise
  part : ServicePart
  fee : FeeReview
  deriving Repr

def PayContext.scope (c : PayContext) (src : String) : Guard :=
  c.agreement.inCase c.part.ref.service src (.all [
    .check "Eine konkrete, zusammenhängende Dienst- oder Vergütungsperiode ist bezeichnet"
      (!c.part.ref.part.isEmpty && before c.part.starts c.part.firstAfter),
    fact src "Zeitlicher Abschnitt und Dienst sind dem konkreten Vertrag rechtlich zugeordnet"
      c.part.legallyIdentifiedPartOfThisAgreement,
    c.promised.serviceOwed c.agreement,
    .any [c.fee.expressOwed c.agreement, c.fee.implied c.agreement]])

def PayContext.assigned (c : PayContext) (part : PartRef) (src : String) (g : Guard) : Guard :=
  if part == c.part.ref then .all [c.scope src, g]
  else gap src "Beleg betrifft dieselben Dienste und denselben Vergütungsabschnitt"

structure PayAllocation where
  part : PartRef
  cents : Datum Nat := .unknown
  amountCoversExactlyThisPart : Evidence := .unknown
  deriving Repr

def PayAllocation.guard (a : PayAllocation) (c : PayContext) (src : String) : Guard :=
  c.assigned a.part src (.all [
    fact src "Die vereinbarte Vergütung für genau diesen Ausschnitt ist vor Anrechnung festgestellt"
      a.amountCoversExactlyThisPart,
    a.cents.checked "Vergütung in Cent" [src] fun n => .check s!"Vergütung vor Anrechnung beträgt {n} Cent" (0 < n)])

inductive PayMethod where
  | wholePerformance (confirmed : Evidence)
  | timePeriods (confirmed : Evidence)
  | unknown | disputed
  deriving Repr

def PayMethod.isPeriodic (m : PayMethod) (source : String) : Guard :=
  match m with
  | .wholePerformance .yes => .bottom
  | .timePeriods e => fact source "Vergütung ist für den bezeichneten Zeitabschnitt bemessen" e
  | .disputed | .wholePerformance .disputed => fact source "Art der Vergütungsbemessung ist streitig" .disputed
  | _ => gap source "Art der Vergütungsbemessung ist rechtlich bestimmt"

structure Completion where
  part : PartRef
  occurred : Observation
  legallyCompletePerformanceOfThisPart : Evidence := .unknown
  deriving Repr

structure MaturityReview where
  context : PayContext
  method : PayMethod := .unknown
  statutoryTimingCoversThisPart : Evidence := .unknown
  completion : Option Completion := none
  deriving Repr

def MaturityReview.whenPerformed (r : MaturityReview) : Guard := .all [
  r.context.scope performedSource,
  fact performedSource "Die gesetzliche Fälligkeitsregel gilt für diese Vergütung" r.statutoryTimingCoversThisPart,
  .deny (r.method.isPeriodic performedSource),
  match r.completion with
  | some evidence => r.context.assigned evidence.part performedSource (.all [
      evidence.occurred.seen r.context.agreement.asOf "Der Dienst ist tatsächlich erbracht" [performedSource],
      fact performedSource "Alle Dienste für die geprüfte Vergütung sind vollständig bewirkt"
        evidence.legallyCompletePerformanceOfThisPart])
  | none => gap performedSource "Erbringung der vollständigen Dienste für diese Vergütung"]

def MaturityReview.whenPeriodEnds (r : MaturityReview) : Guard := .all [
  r.context.scope periodSource,
  fact periodSource "Die gesetzliche Fälligkeitsregel gilt für diese Vergütung" r.statutoryTimingCoversThisPart,
  r.method.isPeriodic periodSource,
  .check "Die rechtlich bestimmte Grenze unmittelbar nach Ablauf des Zeitabschnitts ist erreicht"
    (r.context.part.firstAfter.noLaterThan r.context.agreement.asOf)]

structure MissedPerformance where
  part : PartRef
  serviceWasDueAt : Observation
  nonperformanceOfExactlyTheseServices : Evidence := .unknown
  deriving Repr

def MissedPerformance.qualifies (m : MissedPerformance) (c : PayContext) (source : String) : Guard :=
  c.assigned m.part source (.all [
    m.serviceWasDueAt.seen c.agreement.asOf "Maßgeblicher Zeitpunkt der unterbliebenen Dienste ist eingetreten" [source],
    (match m.serviceWasDueAt.when? with
     | some point => .check "Ausfall gehört zeitlich zu den bezeichneten Diensten" (c.part.includes point)
     | none => gap source "Ausfallzeitpunkt der Dienste"),
    fact source "Diese Dienste sind nachweislich unterblieben" m.nonperformanceOfExactlyTheseServices])

structure EmployerRisk where
  part : PartRef
  legallyAnEmploymentRelationship : Evidence := .unknown
  particularCause : String
  employerBearsTheRiskOfThisCause : Evidence := .unknown
  preventedTheseServices : Evidence := .unknown
  deriving Repr

def EmployerRisk.applies (r : EmployerRisk) (c : PayContext) : Guard :=
  c.assigned r.part riskSource (.all [
    fact riskSource "Es liegt gerade für diese Dienste rechtlich ein Arbeitsverhältnis vor"
      r.legallyAnEmploymentRelationship,
    (if r.particularCause.isEmpty then gap riskSource "Konkreter Ausfallgrund"
      else fact riskSource s!"Der Arbeitgeber trägt das Risiko aus diesem Grund ({r.particularCause})" r.employerBearsTheRiskOfThisCause),
    fact riskSource "Gerade der erfasste Arbeitsausfall verhinderte die Dienste" r.preventedTheseServices])

structure RiskReview where
  context : PayContext
  missed : MissedPerformance
  lawAppliesToThisPayIssue : Evidence := .unknown
  defaultEvidence : Option CreditorDefault.Facts := none
  defaultCausedTheNonperformance : Evidence := .unknown
  risk : Option EmployerRisk := none
  deriving Repr

def RiskReview.scope (r : RiskReview) (source : String) : Guard := .all [
  r.missed.qualifies r.context source,
  fact source "Diese Vergütungsfolgen des Gesetzes sind für die betreffenden Dienste einschlägig"
    r.lawAppliesToThisPayIssue]

def RiskReview.inDefault (r : RiskReview) : Guard := .all [
  r.scope defaultSource,
  fact defaultSource "Gerade infolge dieses Annahmeverzugs ist die Dienstleistung unterblieben"
    r.defaultCausedTheNonperformance,
  match r.defaultEvidence, r.missed.serviceWasDueAt.when?.bind Moment.tick? with
  | some f, some tick =>
    let service := r.context.agreement.ref
    if f.key.obligation == service.agreement && f.key.item == service.service &&
        f.key.subject == r.context.part.ref.part && f.key.debtor == service.provider && f.key.creditor == service.recipient then
      if tick ≤ f.asOf then f.activeGuard tick
      else gap defaultSource "Annahmeverzugsakte deckt den Zeitpunkt dieses Dienstausfalls"
    else gap defaultSource "Annahmeverzug betrifft denselben Dienst, Abschnitt und dieselben Beteiligten"
  | _, _ => gap defaultSource "Zeitpassender Beleg zum Eintritt und Fortbestand des Annahmeverzugs dieses Gläubigers"]

def RiskReview.dueToEmployerRisk (r : RiskReview) : Guard := .all [
  r.scope riskSource,
  match r.risk with
  | some evidence => evidence.applies r.context
  | none => gap riskSource "Rechtliche Zuordnung des konkreten Ausfallrisikos zum Arbeitgeber"]

def RiskReview.entitlement (r : RiskReview) : Guard :=
  .any [r.inDefault, r.dueToEmployerRisk]

def RiskReview.noMakeupRequired (r : RiskReview) : Guard := r.entitlement

inductive OffsetKind where
  | savings | actualOtherEarnings | maliciouslyForegoneEarnings
  deriving Repr, BEq

def OffsetKind.source : OffsetKind → String
  | .savings => savedSource
  | .actualOtherEarnings => earnedSource
  | .maliciouslyForegoneEarnings => forgoneSource

def OffsetKind.question : OffsetKind → String
  | .savings => "Durch Unterbleiben gerade dieser Dienste ersparte Aufwendungen"
  | .actualOtherEarnings => "Durch anderweitige Verwendung der freigewordenen Dienste erzielter Erwerb"
  | .maliciouslyForegoneEarnings => "Böswillig unterlassener Erwerb aus anderweitiger Verwendung der Dienste"

structure OffsetPart where
  part : PartRef
  kind : OffsetKind
  cents : Datum Nat := .unknown
  legallyAttributableToThisCategory : Evidence := .unknown
  deriving Repr

def OffsetPart.assessed (x : OffsetPart) (c : PayContext) (kind : OffsetKind) : Guard :=
  let source := kind.source
  c.assigned x.part source (.all [
    .check "Betrag wird in der zutreffenden gesetzlichen Kategorie geprüft" (x.kind == kind),
    fact source kind.question x.legallyAttributableToThisCategory,
    x.cents.checked "Für diesen Abschnitt festgestellter Betrag in Cent" [source] fun n =>
      .check s!"In dieser Kategorie sind {n} Cent anzurechnen" true])

structure Offsets where
  part : PartRef
  saved : OffsetPart
  earned : OffsetPart
  forgone : OffsetPart
  noSameCentsCountedTwice : Evidence := .unknown
  deriving Repr

def Offsets.totalGuard (s : Offsets) (r : RiskReview) : Guard := .all [
  r.entitlement,
  r.context.assigned s.part savedSource (.all [
    s.saved.assessed r.context .savings, s.earned.assessed r.context .actualOtherEarnings,
    s.forgone.assessed r.context .maliciouslyForegoneEarnings,
    fact savedSource "Die festgestellten Beträge enthalten keine Doppelzählung für dieselbe Vergütung"
      s.noSameCentsCountedTwice])]

def centsAfterCredits (agreed credits : Nat) : Nat := agreed - credits

theorem credits_cannot_raise_remuneration (gross credits : Nat) :
    centsAfterCredits gross credits ≤ gross := Nat.sub_le _ _

def Offsets.amountAfter (s : Offsets) (r : RiskReview) (gross : PayAllocation) : Option Nat := do
  if !(s.totalGuard r).established || !(gross.guard r.context defaultSource).established then none else do
    let total ← gross.cents.value?
    let saved ← s.saved.cents.value?
    let earned ← s.earned.cents.value?
    let forgone ← s.forgone.cents.value?
    return centsAfterCredits total (saved + earned + forgone)

structure PersonalPrevention where
  context : PayContext
  missed : MissedPerformance
  illnessOrOtherCause : String
  started : Moment
  firstAfter : Moment
  arisesFromThisPerson : Evidence := .unknown
  thisCausePreventedTheServices : Evidence := .unknown
  relativelyInsignificantDuration : Evidence := .unknown
  responsibleForPrevention : Evidence := .unknown
  statuteApplicableToThisPayIssue : Evidence := .unknown
  deriving Repr

def PersonalPrevention.retainsPay (p : PersonalPrevention) : Guard := .all [
  p.missed.qualifies p.context personalSource,
  .check "Für das Diensthindernis ist ein zusammenhängender Zeitraum bestimmt"
    (before p.started p.firstAfter),
  (match p.missed.serviceWasDueAt.when? with
   | some missed => .check "Der erwiesene Dienstausfall liegt innerhalb des rechtlich beurteilten Hindernisses"
       (p.started.noLaterThan missed && before missed p.firstAfter)
   | none => gap personalSource "Zeitlicher Bezug dieses Ausfalls zum persönlichen Hindernis"),
  (if p.illnessOrOtherCause.isEmpty then gap personalSource "Konkreter persönlicher Hinderungsgrund"
   else fact personalSource s!"Der konkrete Grund ({p.illnessOrOtherCause}) liegt in der Person des Dienstverpflichteten"
     p.arisesFromThisPerson),
  fact personalSource "Der konkrete Grund führt zum Ausfall genau dieser Dienste" p.thisCausePreventedTheServices,
  fact personalSource "Die rechtlich relevanten Umstände ergeben eine verhältnismäßig nicht erhebliche Dauer"
    p.relativelyInsignificantDuration,
  .deny (fact personalSource "Der Dienstverpflichtete hat die Verhinderung verschuldet"
    p.responsibleForPrevention),
  fact personalSource "Die gesetzliche Fortzahlung ist für den Abschnitt einschlägig"
    p.statuteApplicableToThisPayIssue]

inductive InsuranceKind where
  | health | accident | other | unknown | disputed
  deriving Repr

structure InsuranceBenefit where
  part : PartRef
  identifiedPolicy : String
  kind : InsuranceKind
  existsByLegalObligation : Evidence := .unknown
  owedForThisPreventionPeriod : Evidence := .unknown
  cents : Datum Nat := .unknown
  deriving Repr

def InsuranceBenefit.creditable (i : InsuranceBenefit) (p : PersonalPrevention) : Guard :=
  p.context.assigned i.part insuranceSource (.all [
    .check "Die konkrete Versicherung ist bezeichnet" !i.identifiedPolicy.isEmpty,
    fact insuranceSource "Es handelt sich um Kranken- oder Unfallversicherung"
      (match i.kind with | .health | .accident => .yes | .other => .no | .unknown => .unknown | .disputed => .disputed),
    fact insuranceSource "Die Versicherung besteht aufgrund gesetzlicher Verpflichtung" i.existsByLegalObligation,
    fact insuranceSource "Der konkret bezifferte Betrag steht der Person für genau diese Verhinderungszeit zu"
      i.owedForThisPreventionPeriod,
    i.cents.checked "Zu berücksichtigende Versicherungsleistung in Cent" [insuranceSource] fun n =>
      .check s!"In dieser Versicherung stehen für die geprüfte Verhinderung {n} Cent zu" (0 < n)])

inductive InsuranceReview where
  | total (part : PartRef) (benefits : List InsuranceBenefit) (completeDistinctEligibleBenefits : Evidence)
  | unknown | disputed
  deriving Repr

def InsuranceReview.guard (input : InsuranceReview) (p : PersonalPrevention) : Guard :=
  match input with
  | .total part benefits coverage => p.context.assigned part insuranceSource (.all [
      .all (benefits.map (·.creditable p)),
      .check "Die Versicherungsnachweise sind ohne doppelte Kennungen erfasst"
        ((benefits.map (·.identifiedPolicy)).eraseDups.length == benefits.length),
      fact insuranceSource "Die berücksichtigungsfähigen Ansprüche sind für denselben Zeitraum vollständig erfasst" coverage])
  | .unknown => gap insuranceSource "Vollständige Belege zur gesetzlichen Kranken- oder Unfallversicherung"
  | .disputed => fact insuranceSource "Belege zur Anrechnung von Versicherungsleistungen sind streitig" .disputed

def InsuranceReview.netPay (input : InsuranceReview) (p : PersonalPrevention) (gross : PayAllocation) : Option Nat := do
  if !p.retainsPay.established || !(input.guard p).established ||
      !(gross.guard p.context personalSource).established then none else do
    let total ← gross.cents.value?
    match input with
    | .total _ benefits _ =>
      let amounts ← benefits.mapM (·.cents.value?)
      return centsAfterCredits total amounts.sum
    | _ => none

end GermanLegalLean.BGB.ServiceRemuneration
