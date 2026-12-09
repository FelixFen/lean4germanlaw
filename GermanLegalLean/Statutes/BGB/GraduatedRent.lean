import GermanLegalLean.Statutes.BGB.ResidentialRentAgreements
import GermanLegalLean.Statutes.BGB.Form

namespace GermanLegalLean.BGB.GraduatedRent

open ResidentialRentAgreements (Scope RentAgreement UnilateralDemand IncreaseBasis ProtectedRentClause premise missing issue futureAgreement)
open AvoidanceGrounds (Moment Observation)
open Obligations (Datum)
open Deadlines (Date dateText)

abbrev startSource := "bgb.557a.1.1.agreed-amounts-for-specified-periods"
abbrev writingSource := "bgb.557a.1.1.graduated-rent-in-writing"
abbrev cashSource := "bgb.557a.1.1.each-rent-or-increase-in-money"
abbrev yearSource := "bgb.557a.2.1.each-rent-unchanged-for-one-year"
abbrev exclusionSource := "bgb.557a.2.2.excludes-sections-558-to-559b-during-schedule"
abbrev lockSource := "bgb.557a.3.1.tenant-termination-lock-limited-to-four-years"
abbrev earliestEndSource := "bgb.557a.3.2.earliest-termination-at-end-of-agreed-lock"
abbrev stagesSource := "bgb.557a.4.1.rent-brake-applies-to-each-stage"
abbrev dueSource := "bgb.557a.4.2.later-stages-use-first-due-rent-time"
abbrev preservedSource := "bgb.557a.4.3.earlier-validly-established-stage-rent-preserved"
abbrev protectionSource := "bgb.557a.5.1.adverse-agreement-ineffective"

inductive MoneyQuote where
  | rentCents (amount : Nat)
  | increaseCents (amount : Nat) (legallyApplicableBaseRent : Datum Nat)
  | percentageOnly | unknown | disputed
  deriving Repr

def MoneyQuote.inMoney (quote : MoneyQuote) : Guard :=
  match quote with
  | .rentCents amount => premise cashSource s!"Die jeweilige Miete ist im Vertrag mit {amount} Cent bezeichnet" .yes
  | .increaseCents amount _ => .check s!"Die jeweilige Erhöhung ist mit einem positiven Geldbetrag von {amount} Cent bezeichnet" (0 < amount)
  | .percentageOnly => premise cashSource "Miete oder Erhöhung ist als Geldbetrag angegeben" .no
  | .unknown => missing cashSource "Geldbetrag im Vertrag ist bekannt"
  | .disputed => premise cashSource "Inhalt der Geldbetragsangabe ist streitig" .disputed

def MoneyQuote.value : MoneyQuote → Datum Nat
  | .rentCents amount => .found amount
  | .increaseCents delta (.found base) => .found (base + delta)
  | .increaseCents _ .disputed | .disputed => .disputed
  | _ => .unknown

structure Stage where
  id : String
  startDay : Datum Date
  quote : MoneyQuote
  firstDue : Observation := .unknown
  legallyFirstRentOfThisStageDueAt : Evidence := .unknown
  deriving Repr

def Stage.startRecorded (s : Stage) : Guard := .all [
  .check "Staffel ist innerhalb der konkreten Vereinbarung bezeichnet" !s.id.isEmpty,
  s.startDay.checked "Vertraglich bestimmter Beginn der Mietstaffel" [startSource] (fun day =>
    premise startSource s!"Beginn der maßgeblichen Mietstaffel am {dateText day}" .yes)]

structure Schedule where
  agreement : RentAgreement
  writing : Form.Facts
  stages : List Stage
  allStipulatedPeriodsRecorded : Evidence := .unknown
  deriving Repr

def Schedule.chosen (r : Schedule) (s : Scope) : Guard :=
  futureAgreement r.agreement .graduated .graduated s

def Schedule.written (r : Schedule) (s : Scope) : Guard := .all [
  r.chosen s, .check "Die Formprüfung erfasst das gegenseitige Staffelmietgeschäft" r.writing.declarations.isContract,
  Form.writtenForm r.writing]

def Schedule.periodsRecorded (r : Schedule) : Guard := .all [
  premise startSource "Die vereinbarten Zeiträume einschließlich der ersten Staffel sind vollständig erfasst"
    r.allStipulatedPeriodsRecorded,
  .check "Es sind mindestens zwei getrennt bezeichnete Staffelzeiträume erfasst"
    (2 ≤ r.stages.length && (r.stages.map (·.id)).eraseDups.length == r.stages.length),
  .all (r.stages.map Stage.startRecorded)]

def Schedule.quotesMoney (r : Schedule) : Guard :=
  .all [r.periodsRecorded, .all (r.stages.map (fun x => x.quote.inMoney))]

private def successive (stages : List Stage) : List (Stage × Stage) := stages.zip (stages.drop 1)

private def differentAmounts (prior next : Stage) : Guard :=
  prior.quote.value.checked "Miete der früheren Staffel" [startSource] fun base =>
    next.quote.value.checked "Miete der nachfolgenden Staffel" [startSource] fun changed =>
      .check "Zwei aufeinanderfolgende vereinbarte Miethöhen sind verschieden" (base != changed)

def Schedule.distinctAmounts (r : Schedule) : Guard := .all [r.quotesMoney,
  .all ((successive r.stages).map (fun (prior,next) => differentAmounts prior next))]

def firstAfterUnchangedYear (day : Date) : Option Date :=
  (Deadlines.periodEnd day .dayStart (.years 1)).toOption.map (·.lastDay.addDays 1)

def Stage.hasYearBefore (prior next : Stage) : Guard :=
  prior.startDay.checked "Beginn der vorangehenden Staffel" [yearSource] fun started =>
    next.startDay.checked "Beginn der folgenden Staffel" [yearSource] fun changes =>
      match firstAfterUnchangedYear started with
      | some boundary => .all [
          .atom ⟨s!"Das Kalenderjahr unveränderter Miete endet vor dem {dateText boundary}",.yes,.comparison,
            [yearSource, Deadlines.scopeSource, Deadlines.dayStartSource, Deadlines.monthsSource]⟩,
          .check "Die nächste Änderung liegt nach dem Mindestzeitraum" (compare boundary changes).isLE]
      | none => missing yearSource "Kalendergrenze des unveränderten Mietzeitraums"

def Schedule.annualIntervals (r : Schedule) : Guard := .all [r.periodsRecorded,
  .all ((successive r.stages).map (fun (prior,next) => prior.hasYearBefore next))]

def Schedule.qualifies (r : Schedule) (s : Scope) : Guard := .all [r.written s,r.distinctAmounts,r.annualIntervals]

def Schedule.findings (r : Schedule) (s : Scope) : List (Branch String) :=
  let subject := r.agreement.lease.subject ++ " · " ++ r.agreement.id
  let time := r.agreement.concluded.when?.bind Moment.tick?
  let named := r.chosen s
  [issue "557a-graduated-rent-specified-periods-and-different-amounts" [startSource] subject
      "Die Vereinbarung bezeichnet die jeweils unterschiedlichen Miethöhen für bestimmte Staffelzeiträume."
      (.all [named,r.distinctAmounts]) time,
   issue "557a-written-agreement" [writingSource] subject "Die Staffelmietvereinbarung erfüllt die Schriftform."
      (r.written s) time,
   issue "557a-monetary-amounts" [cashSource] subject "Jede Miete oder Erhöhung ist mit dem vorgesehenen Geldbetrag angegeben."
      (.all [named,r.quotesMoney]) time,
   issue "557a-one-year-between-scheduled-changes" [yearSource] subject
      "Die vereinbarten Staffelwechsel lassen jede Miethöhe mindestens ein Jahr unverändert."
      (.all [named,r.annualIntervals]) time,
   issue "557a-graduated-rent-under-paragraphs-1-and-2" [startSource,writingSource,cashSource,yearSource] subject
      "Die belegte Staffelmietvereinbarung erfüllt die geprüften Form-, Betrags- und Zeitvoraussetzungen."
      (r.qualifies s) time]

structure CompetingDemand where
  demand : UnilateralDemand
  agreementId : String
  appliesToTheSameRentComponentAtDemand : Evidence := .unknown
  scheduleStillInForceAtDemand : Evidence := .unknown
  deriving Repr

def scheduleBlocksBasis : IncreaseBasis → Guard
  | .comparativeRent558 | .modernisation559 | .simplified559c =>
    premise exclusionSource "Das Verlangen gehört zu dem durch den Staffelmiettatbestand gesperrten Erhöhungsweg" .yes
  | .operatingCosts560 | .other => premise exclusionSource "Das Verlangen gehört zu dem durch den Staffelmiettatbestand gesperrten Erhöhungsweg" .no
  | .heatingModernisation559e => missing exclusionSource "Eigenständiges Verhältnis des § 559e zur gesetzlichen Staffelmietsperre ist geprüft"
  | .unknown => missing exclusionSource "Erhöhungsweg bei laufender Staffelmiete"
  | .disputed => premise exclusionSource "Erhöhungsweg bei laufender Staffelmiete ist streitig" .disputed

def CompetingDemand.blocked (d : CompetingDemand) (r : Schedule) (s : Scope) : Guard := .all [
  r.qualifies s, d.demand.bound s,
  .check "Die angefragte Konkurrenz betrifft genau die wirksame Staffelmietvereinbarung" (d.agreementId == r.agreement.id),
  premise exclusionSource "Verlangen betrifft dieselbe Staffelmietkomponente zum rechtlich maßgeblichen Zeitpunkt"
    d.appliesToTheSameRentComponentAtDemand,
  premise exclusionSource "Die bezeichnete Staffelmiete gilt beim konkreten Erhöhungsverlangen fort"
    d.scheduleStillInForceAtDemand,
  d.demand.statutoryRoute.appliesInScope s,
  scheduleBlocksBasis d.demand.statutoryRoute]

def CompetingDemand.finding (d : CompetingDemand) (r : Schedule) (s : Scope) : Branch String :=
  issue "557a-running-schedule-blocks-particular-increase" [exclusionSource] (r.agreement.lease.subject ++ " · " ++ d.demand.id)
    "Das bezeichnete gesetzliche Erhöhungsverlangen ist während der Laufzeit dieser Staffelmiete ausgeschlossen."
    (d.blocked r s) (d.demand.made.when?.bind Moment.tick?)

structure TerminationLock where
  agreementId : String
  lastLockedDay : Datum Date
  tenantTerminationIsExcludedInThisScope : Evidence := .unknown
  includedInThisAgreement : Evidence := .unknown
  deriving Repr

def TerminationLock.maxDay (r : Schedule) : Option Date := do
  let contract ← r.agreement.concluded.when?
  let final ← (Deadlines.periodEnd contract.day .event (.years 4)).toOption
  pure final.lastDay

def TerminationLock.validDuration (l : TerminationLock) (r : Schedule) (s : Scope) : Guard := .all [
  r.qualifies s, .check "Kündigungsausschluss gehört genau zur bezeichneten Staffelmiete" (l.agreementId == r.agreement.id),
  premise lockSource "Vertraglich ausgeschlossene Kündigung betrifft diesen gesetzlich geprüften Bereich" l.tenantTerminationIsExcludedInThisScope,
  premise lockSource "Die bestimmte Dauer des Kündigungsausschlusses wurde in der Staffelmiete vereinbart" l.includedInThisAgreement,
  match r.agreement.concluded.when?, TerminationLock.maxDay r with
  | some start, some maximum =>
    l.lastLockedDay.checked "Letzter Tag des vereinbarten Kündigungsausschlusses" [lockSource] fun stated => .all [
      .atom ⟨s!"Vier Jahre nach dem Abschluss der Staffelmietvereinbarung enden am {dateText maximum}",.yes,.comparison,
        [lockSource,Deadlines.eventSource,Deadlines.monthsSource]⟩,
      .check s!"Die Sperre bis {dateText stated} liegt in dem gesetzlich begrenzten Zeitraum"
        ((compare start.day stated).isLE && (compare stated maximum).isLE)]
  | _, _ => missing lockSource "Abschlusszeit und kalendarische Grenze des Kündigungsausschlusses sind bestimmt"]

def TerminationLock.permitsEndAtClose (l : TerminationLock) (r : Schedule) (s : Scope)
    (endDay : Date) : Guard := .all [l.validDuration r s,
  l.lastLockedDay.checked "Ablauf der konkret vereinbarten Sperrzeit" [earliestEndSource] fun latest =>
    .check "Die angestrebte Beendigung liegt zum Ablauf der Sperre oder später" (compare latest endDay).isLE]

def TerminationLock.findings (l : TerminationLock) (r : Schedule) (s : Scope) (plannedEnd : Date) : List (Branch String) :=
  let subject := r.agreement.lease.subject ++ " · " ++ r.agreement.id
  [issue "557a-tenant-termination-lock-within-four-years" [lockSource] subject
      "Der vereinbarte Ausschluss liegt innerhalb der Vierjahresgrenze seit Abschluss der Staffelmiete."
      (l.validDuration r s) (r.agreement.concluded.when?.bind Moment.tick?),
   issue "557a-requested-end-is-no-earlier-than-lock-expiry" [earliestEndSource] subject
      "Der geprüfte Beendigungstermin liegt zum Ablauf der vereinbarten Sperre oder später."
      (l.permitsEndAtClose r s plannedEnd) s.atTime.tick?]

inductive BrakeBasis where
  | standard (regulation : RentCapAndDesignation.RegulationReview) (comparisonMonthlyCents : Datum Nat)
      (identifiedApartmentInDesignatedArea comparableAtThisTime noSpecialCap : Evidence)
  | particularLimit (maximumMonthlyCents : Datum Nat) (verifiedFollowingSections556dTo556g : Evidence)
  | exempt (legallyExemptInThisCase : Evidence)
  | unknown | disputed
  deriving Repr

inductive EarlierStageRent where
  | firstStage
  | established (earlierStage : String) (monthlyCents : Datum Nat) (verifiedEffectiveAmount : Evidence)
  | unknown | disputed
  deriving Repr

structure StageReview where
  agreementId : String
  stageId : String
  calculationTime : Moment
  earlier : EarlierStageRent
  brake : BrakeBasis
  deriving Repr

def Schedule.findStage (r : Schedule) (id : String) : Option (Stage × Nat) :=
  r.stages.zipIdx.find? (fun (stage, _) => stage.id == id)

def StageReview.temporalAnchor (e : StageReview) (r : Schedule) (s : Scope) : Guard := .all [
  .check "Die Prüfung der Preisgrenze ist genau dieser Staffelmiete und einer bezeichneten Staffel zugeordnet"
    (e.agreementId == r.agreement.id && !e.stageId.isEmpty),
  (match r.findStage e.stageId, e.calculationTime.tick? with
  | some (_,0), some time => .check "Die erste Staffel wird für den gesetzlichen Beginn des Mietverhältnisses beurteilt"
      (time == s.lease.period.beginsAt)
  | some (stage,_ + 1), some time => .all [
      stage.firstDue.seen s.atTime "Fälligkeit der ersten Miete genau dieser späteren Staffel" [dueSource],
      premise dueSource "Rechtlich bestimmter erster Fälligkeitstag dieser Staffel" stage.legallyFirstRentOfThisStageDueAt,
      (match stage.firstDue.when?.bind Moment.tick? with
       | some firstDue => .check "Die Preisprüfung bezieht sich auf den ersten Fälligkeitszeitpunkt der bestimmten Staffel" (firstDue == time)
       | none => missing dueSource "Erster Fälligkeitszeitpunkt der bestimmten Staffel ist belegt")]
  | _, _ => missing dueSource "Staffel und der rechtlich maßgebliche Berechnungszeitpunkt sind bezeichnet")]

def StageReview.applies (e : StageReview) (r : Schedule) (s : Scope) : Guard := .all [
  r.qualifies s, s.priceBrakeScope stagesSource,
  .check "Staffel ist im Mietvertrag identifiziert" (r.findStage e.stageId).isSome,
  .check "Staffelprüfung gehört zur bezeichneten Mietvereinbarung" (e.agreementId == r.agreement.id)]

def StageReview.laterAnchor (e : StageReview) (r : Schedule) (s : Scope) : Guard := .all [e.applies r s,
  (match r.findStage e.stageId with
   | some (_,n) => .check "Es handelt sich um die zweite oder eine weitere Mietstaffel" (0 < n)
   | none => missing dueSource "Die Position der Mietstaffel im Vertragsverlauf ist belegt"),
  e.temporalAnchor r s]

private def BrakeBasis.supportsCalculation (b : BrakeBasis) (t : Moment) : Guard :=
  match b with
  | .standard regulation comparable located verified noAlt => .all [
      regulation.covered, regulation.designation.activeOn t,
      premise stagesSource "Weitere Wirksamkeits- und Anwendungsfragen der Rechtsverordnung sind für diese Staffel geprüft"
        regulation.otherEnactmentRequirementsForThisDesignation,
      premise stagesSource "Wohnung liegt im räumlichen Bereich der Rechtsverordnung" located,
      premise stagesSource "Die ortsübliche Vergleichsmiete ist für diese Wohnung und den gesetzlichen Berechnungszeitpunkt belegt" verified,
      premise stagesSource "Für die gesetzliche Regelgrenze greifen keine abweichenden Umstände nach §§ 556e–556g" noAlt,
      comparable.checked "Maßgebliche ortsübliche Vergleichsmiete in Eurocent" [stagesSource] (fun rent =>
        .check "Ortsübliche Vergleichsmiete ist positiv" (0 < rent))]
  | .particularLimit cap evaluated => .all [
      premise stagesSource "Die besondere Grenze ergibt sich aus der konkret geprüften Anwendung der §§ 556d–556g" evaluated,
      cap.checked "Besondere gesetzlich geprüfte Betragsgrenze in Eurocent" [stagesSource] (fun n =>
        premise stagesSource s!"Die geprüft zulässige besondere Grenze beträgt {n} Cent" .yes)]
  | .exempt evaluated => premise stagesSource "Die geprüfte Staffel ist von einer Betragsgrenze befreit" evaluated
  | .unknown => missing stagesSource "Regelgrenze, Sondergrenze oder Befreiung für genau diese Mietstaffel ist festgestellt"
  | .disputed => premise stagesSource "Preisgrenze für die bezeichnete Staffel ist streitig" .disputed

private def EarlierStageRent.proven (earlier : EarlierStageRent) (r : Schedule) (index : Nat) : Guard :=
  match earlier with
  | .firstStage => .check "Die erste Staffel hat keinen früheren Staffelbetrag" (index == 0)
  | .established id amount effective => .all [
      (match r.findStage id with
       | some (_,prev) => .check "Der Betrag stammt aus einer Vorstaffel desselben Vertrags" (prev < index)
       | none => missing preservedSource "Vorherige Staffel ist der Vereinbarung zugeordnet"),
      premise preservedSource "Der ihr zugeordnete Betrag ist als wirksam begründete frühere Miete festgestellt" effective,
      amount.checked "Wirksam begründete frühere Staffelmiete in Eurocent" [preservedSource] (fun n =>
        premise preservedSource s!"Wirksam begründete frühere Staffelmiete beträgt {n} Eurocent" .yes)]
  | .unknown => missing preservedSource "Wirksame Miete aus vorheriger Mietstaffel"
  | .disputed => premise preservedSource "Wirksam begründete Miete aus vorheriger Staffel ist streitig" .disputed

private def EarlierStageRent.amount : EarlierStageRent → Option Nat
  | .firstStage => some 0
  | .established _ amount _ => amount.value?
  | _ => none

/-- The rent brake limits the newly agreed rent. A valid earlier staffel is
    protected from a lower cap, without raising a lower negotiated amount. -/
def limitedRent (agreed ceiling earlier : Nat) : Nat := min agreed (max earlier ceiling)

theorem earlierRentSurvivesLowerCap (agreed ceiling earlier : Nat)
    (lowerCap : ceiling ≤ earlier) (noLowerAgreement : earlier ≤ agreed) :
    limitedRent agreed ceiling earlier = earlier := by
  simp [limitedRent, Nat.max_eq_left lowerCap, Nat.min_eq_right noLowerAgreement]

def StageReview.amount (e : StageReview) (r : Schedule) : Option Nat := do
  let (stage,_) ← r.findStage e.stageId
  let agreed ← stage.quote.value.value?
  match e.brake with
  | .standard _ comparable .. => do
    let comparison ← comparable.value?
    let previous ← e.earlier.amount
    pure (limitedRent agreed (110 * comparison / 100) previous)
  | .particularLimit cap _ => do
    let maximum ← cap.value?
    let previous ← e.earlier.amount
    pure (limitedRent agreed maximum previous)
  | .exempt _ => some agreed
  | _ => none

def StageReview.quantifies (e : StageReview) (r : Schedule) (s : Scope) : Guard := .all [
  e.applies r s, e.temporalAnchor r s, e.brake.supportsCalculation e.calculationTime,
  (match r.findStage e.stageId, e.brake with
   | some _, .exempt _ => .top
   | some (_,idx), _ => e.earlier.proven r idx
   | _, _ => missing preservedSource "Die Vorgeschichte ist der konkreten Mietstaffel zugeordnet"),
  match e.amount r with
  | some amount => .atom ⟨s!"Aus vereinbarter Miete, Grenze und geschütztem Altbetrag folgen {amount} Eurocent",.yes,.comparison,[stagesSource,preservedSource]⟩
  | none => missing stagesSource "Der geschuldete Staffelbetrag kann aus den rechtlich zugeordneten Werten bestimmt werden"]

def StageReview.findings (e : StageReview) (r : Schedule) (s : Scope) : List (Branch String) :=
  let subject := r.agreement.lease.subject ++ " · " ++ e.stageId
  let time := e.calculationTime.tick?
  let result := e.amount r |>.map (fun cents => s!"Für diese Staffel ergibt sich nach der geprüften Betragsgrenze eine Monatsmiete von {cents} Eurocent.")
  [issue "557a-rent-brake-applies-to-this-stage" [stagesSource] subject
      "Die gesetzlichen Anforderungen zur Miethöhe sind für diese eigene Staffel zu prüfen." (e.applies r s) time,
   issue "557a-later-stage-anchor-is-first-due-rent" [dueSource] subject
      "Die spätere Staffel wird für die Fälligkeit ihrer ersten Miete beurteilt." (e.laterAnchor r s) time,
   issue "557a-amount-under-specified-price-brake" [stagesSource,preservedSource] subject
      (result.getD "Die geschuldete Miethöhe dieser Staffel kann nach den geprüften Regeln beziffert werden.")
      (e.quantifies r s) time]

def protectedFinding (c : ProtectedRentClause) (s : Scope) : Branch String :=
  issue "557a-adverse-clause-is-ineffective" [protectionSource] (c.agreement.lease.subject ++ " · " ++ c.agreement.id)
    "Die dem Mieter nachteilige Abweichung von § 557a ist unwirksam." (c.ineffectiveUnder s protectionSource) s.atTime.tick?

namespace Examples

open Std.Time
open LeaseObligationsAndRentReduction (LeaseRef LeaseContext)
open RentCapAndDesignation (Area Designation RegulationReview)

private def date (y : Year.Offset) (m : Month.Ordinal) (d : Day.Ordinal) : Date := PlainDate.ofYearMonthDayClip y m d
private def event (value : Date) : Observation := .occurred ⟨value,0⟩
private def tick (value : Date) : Tick := (Moment.mk value 0).tick?.getD 0
private def key : LeaseRef := ⟨"Vertrag S77","Wohnung W19","Uma","Bjarne"⟩
private def closure := date 2026 9 10
private def leaseStart := date 2027 2 1
private def secondStageStart := date 2028 2 1
private def firstDueSecond := date 2028 2 3
private def assessment := date 2028 5 1
private def horizon := tick (date 2029 9 1)
private def lease : LeaseContext := ⟨key,⟨"Grundvertrag",tick closure,.yes⟩,⟨tick leaseStart,none,horizon,.yes⟩,
  horizon,.residential,.yes,.yes,.yes⟩
private def ordinary : ResidentialLeaseScope.Review :=
  ⟨lease,tick assessment,⟨none,.yes⟩,⟨none,.yes⟩,⟨none,.yes⟩,⟨none,.yes⟩⟩
private def scope : Scope := ⟨ordinary,⟨assessment,0⟩,.expresslyExcluded⟩
private def institutional : Scope := {
  scope with
  residential := {ordinary with lease := {lease with kind := .nonResidentialRooms}}
  institutional := .documented ⟨key,key.tenant,.recognisedWelfareProvider .yes,.yes,.found leaseStart⟩}
private def oldOrigin := date 2018 12 31
private def olderInstitutional : Scope := {institutional with
  residential := {institutional.residential with
    lease := {institutional.lease with formation := ⟨"Vertrag 2018",tick oldOrigin,.yes⟩}}
  institutional := .documented ⟨key,key.tenant,.recognisedWelfareProvider .yes,.yes,.found oldOrigin⟩}
private def pact : RentAgreement := ⟨key,"Staffelmiete P21",key.landlord,key.tenant,"Nettokaltmiete",event closure,.yes⟩
private def signed : Form.DeclarationFacts := {actualDocument := .yes, handwrittenNameSignature := .yes}
private def writing : Form.Facts := {declarations := .bilateral signed signed,samePaperDocument := .yes}
private def first : Stage := ⟨"S1",.found leaseStart,.rentCents 75000,event leaseStart,.yes⟩
private def second : Stage := ⟨"S2",.found secondStageStart,.increaseCents 16000 (.found 75000),event firstDueSecond,.yes⟩
private def schedule : Schedule := ⟨pact,writing,[first,second],.yes⟩
private def percent := {schedule with stages := [first,{second with quote := .percentageOnly}]}
private def early := {schedule with stages := [first,{second with startDay := .found (date 2028 1 31)}]}
private def unclearDate := {schedule with stages := [first,{second with startDay := .unknown}]}
private def demand : CompetingDemand :=
  ⟨⟨key,"Verlangen E4",key.landlord,key.tenant,event (date 2028 3 2),.yes,.comparativeRent558,.yes,.no,.no⟩,pact.id,.yes,.yes⟩
private def lockEnd := date 2030 9 10
private def lock : TerminationLock := ⟨pact.id,.found lockEnd,.yes,.yes⟩
private def overdueLock := {lock with lastLockedDay := .found (date 2030 9 11)}
private def area : Area := ⟨.hessen,"Fiktive Gemeinde Beuren",none⟩
private def designation : Designation := ⟨"Fiktive Verordnung A28",area,.hessen,event (date 2026 1 10),⟨assessment,0⟩,
  .found (date 2026 2 1),.firstDayExcluded (date 2030 1 1),.areaDesignation,.yes,.yes,.yes,.yes⟩
private def regulation : RegulationReview := ⟨designation,⟨area,.yes,.yes,.no,.no,.no,.yes,.yes⟩,
  ⟨designation.id,area,.yes,.yes,.yes⟩,.yes⟩
private def brakeFirst : StageReview := ⟨pact.id,first.id,⟨leaseStart,0⟩,.firstStage,.standard regulation (.found 70000) .yes .yes .yes⟩
private def brakeSecond : StageReview :=
  ⟨pact.id,second.id,⟨firstDueSecond,0⟩,.established first.id (.found 75000) .yes,.particularLimit (.found 70000) .yes⟩
private def clause : ProtectedRentClause := ⟨{pact with id := "Nachteilig verkürzte Staffelperiode"},.yes⟩
private def undecided (g : Guard) : Bool := !g.established && !g.established false

set_option maxHeartbeats 4100000
set_option maxRecDepth 8192

theorem calendar_year_and_monetary_statement_are_separate_conditions :
    (schedule.qualifies scope).established && (schedule.written scope).established &&
    (percent.quotesMoney).established false &&
    (percent.annualIntervals).established &&
    (early.annualIntervals).established false && (early.quotesMoney).established &&
    undecided unclearDate.annualIntervals &&
    ({schedule with stages := [first,{second with quote := .rentCents 75000}]}.distinctAmounts).established false &&
    undecided ({schedule with stages := [first,{second with quote := .increaseCents 16000 .unknown}]}.distinctAmounts) &&
    ({schedule with writing := {writing with declarations := .single signed}}.written scope).established false &&
    (firstAfterUnchangedYear (date 2028 2 29)).map dateText == some "2029-03-01" := by decide

theorem exclusion_turns_on_the_actually_continuing_schedule_and_the_statutory_route :
    (demand.blocked schedule scope).established &&
    ({demand with demand := {demand.demand with statutoryRoute := .simplified559c}}.blocked schedule scope).established &&
    ({demand with demand := {demand.demand with statutoryRoute := .operatingCosts560}}.blocked schedule scope).established false &&
    undecided ({demand with demand := {demand.demand with statutoryRoute := .heatingModernisation559e}}.blocked schedule scope) &&
    undecided ({demand with scheduleStillInForceAtDemand := .unknown}.blocked schedule scope) := by decide

theorem termination_lock_is_counted_from_agreement_and_ends_on_the_agreed_day :
    (TerminationLock.maxDay schedule).map dateText == some "2030-09-10" &&
    (lock.validDuration schedule scope).established && (lock.permitsEndAtClose schedule scope lockEnd).established &&
    (lock.permitsEndAtClose schedule scope (date 2030 9 9)).established false &&
    (overdueLock.validDuration schedule scope).established false &&
    ({lock with lastLockedDay := .found (date 2027 7 11)}.permitsEndAtClose schedule scope (date 2027 7 11)).established := by decide

theorem later_brake_uses_first_payment_due_date_and_preserves_a_valid_earlier_amount :
    (brakeFirst.quantifies schedule scope).established && brakeFirst.amount schedule == some 75000 &&
    (brakeSecond.laterAnchor schedule scope).established && (brakeSecond.quantifies schedule scope).established &&
    brakeSecond.amount schedule == some 75000 &&
    ({brakeSecond with calculationTime := ⟨secondStageStart,0⟩}.quantifies schedule scope).established false &&
    undecided ({brakeSecond with earlier := .unknown}.quantifies schedule scope) &&
    (brakeSecond.applies schedule institutional).established false &&
    (schedule.qualifies institutional).established &&
    brakeSecond.amount {schedule with stages := [first,{second with quote := .rentCents 72000}]} == some 72000 := by decide

theorem protective_ineffectiveness_depends_on_this_departure :
    (clause.ineffectiveUnder scope protectionSource).established &&
    (clause.ineffectiveUnder institutional protectionSource).established &&
    (clause.ineffectiveUnder olderInstitutional protectionSource).established false &&
    (schedule.qualifies olderInstitutional).established false &&
    ({clause with harmsTenantByDepartingFromThisProvision := .no}.ineffectiveUnder scope protectionSource).established false := by decide

private def sample (id description : String) (findings : List (Branch String)) : PackageCase :=
  {id, description, asOf := some (tick assessment), findings,
   issues := ["Geprüft sind die jeweilige Staffelmiete, die bezeichnete Sperre oder die Betragsgrenze. Zahlungsansprüche, Rückforderung und weitere Wirksamkeitsfragen bleiben gesondert."]}

def cases : List PackageCase := [
  sample "RGS-557A-SCHRIFTLICH-GELD-JAHRESABSTAND" "Der schriftliche Vertrag nennt 750 Euro und eine folgende Erhöhung um 160 Euro. Die Staffeln liegen ein Kalenderjahr auseinander."
    (schedule.findings scope),
  sample "RGS-557A-NUR-PROZENT" "Die zweite Staffel enthält ausschließlich eine Prozentangabe."
    (percent.findings scope),
  sample "RGS-557A-WECHSEL-ZU-FRUEH" "Die zweite Staffel soll einen Tag vor dem ersten zulässigen Tag beginnen."
    (early.findings scope),
  sample "RGS-557A-DATUM-OFFEN" "Der Beginn der zweiten Staffel ist unbekannt."
    (unclearDate.findings scope),
  sample "RGS-557A-VERGLEICHSMIETE-AUSGESCHLOSSEN" "Das Verlangen nach Erhöhung auf die Vergleichsmiete betrifft die belegte laufende Staffelmiete."
    [demand.finding schedule scope],
  sample "RGS-557A-VEREINFACHTE-MODERNISIERUNG" "Der Vermieter verlangt während der Staffelmiete eine nach § 559c vereinfacht berechnete Modernisierungserhöhung."
    [({demand with demand := {demand.demand with statutoryRoute := .simplified559c}}).finding schedule scope],
  sample "RGS-557A-BETRIEBSKOSTEN" "Das Verlangen betrifft eine Änderung nach § 560."
    [({demand with demand := {demand.demand with statutoryRoute := .operatingCosts560}}).finding schedule scope],
  sample "RGS-557A-KUENDIGUNG-ZUM-ABLAUF" "Die Kündigung ist vertraglich für vier Jahre ab Abschluss ausgeschlossen. Solltermin ist der Ablauf des letzten zulässigen Sperrtags."
    (lock.findings schedule scope lockEnd),
  sample "RGS-557A-SPERRE-UEBER-VIER-JAHRE" "Der vereinbarte Kündigungsausschluss reicht einen Tag über die gesetzliche Höchstgrenze hinaus."
    (overdueLock.findings schedule scope lockEnd),
  sample "RGS-557A-ERSTE-STAFFEL" "Eine fiktive Verordnung und die Vergleichsmiete sind für die erste Staffel bei Mietbeginn eingeordnet."
    (brakeFirst.findings schedule scope),
  sample "RGS-557A-ZWEITE-STAFFEL-ALTMIETE" "Die erste Miete der zweiten Staffel ist am 3. Februar fällig. Die neu geprüfte Grenze liegt unter der wirksam begründeten ersten Staffel."
    (brakeSecond.findings schedule scope),
  sample "RGS-557A-ZWEITE-STAFFEL-FALSCHER-STICHTAG" "Die Miete der zweiten Staffel wird für das Beginndatum statt für die belegte erste Fälligkeit eingeordnet."
    ({brakeSecond with calculationTime := ⟨secondStageStart,0⟩}.findings schedule scope),
  sample "RGS-557A-INSTITUTION" "Für bestimmte institutionell angemietete Räume gilt § 557a teilweise entsprechend. Absatz 4 ist für diese Anmietung nicht einbezogen."
    (schedule.findings institutional ++ brakeSecond.findings schedule institutional),
  sample "RGS-557A-INSTITUTION-VOR-STICHTAG" "Das von dem Träger geschlossene Mietverhältnis entstand rechtlich am 31. Dezember 2018."
    (schedule.findings olderInstitutional ++ [protectedFinding clause olderInstitutional]),
  sample "RGS-557A-NACHTEILIGE-KLAUSEL" "Eine konkrete Abrede weicht zum Nachteil des Mieters von § 557a ab."
    [protectedFinding clause scope]]

end Examples

def package : Package where
  id := "graduated-rent"
  title := "Staffelmiete, Fristen und Preisgrenze jeder Staffel (§ 557a BGB)"
  cases := Examples.cases

end GermanLegalLean.BGB.GraduatedRent
