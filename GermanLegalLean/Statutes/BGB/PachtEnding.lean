import GermanLegalLean.Statutes.BGB.PachtContracts

namespace GermanLegalLean.BGB.PachtEnding

open AvoidanceGrounds (Moment Observation)
open Deadlines (Date)
open PachtContracts (PachtRef Review LandReview PachtEnding branch fact gap relate sameMoment)
open Std.Internal (Rat mkRat)

abbrev noticeSource := "bgb.584.1.1.ordinary-notice-by-third-workday-for-year-end"
abbrev extraordinarySource := "bgb.584.2.1.corresponding-deadline-for-extraordinary-notice"
abbrev tenantExclusionSource := "bgb.584a.1.1.exclude-rent-law-third-party-notice"
abbrev landlordExclusionSource := "bgb.584a.2.1.exclude-rent-law-landlord-death-notice"
abbrev retentionSource := "bgb.584b.1.withholding-compensation-by-proportion-of-yield"
abbrev damagesSource := "bgb.584b.2.further-withholding-damage-preserved"

inductive WorkdayPurpose where
  | ordinaryPachtNotice | landPachtPayment
  deriving BEq, Repr

structure WorkdayEntry where
  date : Date
  legallyAWorkday : Evidence := .unknown
  deriving Repr

inductive CalendarGap where
  | firstMissing (day : Date)
  | disputed (day : Date)
  deriving DecidableEq, Repr

/-- Count a contiguous file of legally reviewed dates in its given order. -/
def nthWorkday (expected : Date) (rank : Nat) : List WorkdayEntry → Except CalendarGap Date
  | [] => .error (.firstMissing expected)
  | entry :: rest =>
    if entry.date != expected then .error (.firstMissing expected)
    else match entry.legallyAWorkday with
    | .yes => if rank ≤ 1 then .ok expected else nthWorkday (expected.addDays 1) (rank - 1) rest
    | .no => nthWorkday (expected.addDays 1) rank rest
    | .unknown => .error (.firstMissing expected)
    | .disputed => .error (.disputed expected)

structure WorkdayCalendar where
  ref : PachtRef
  reviewedAt : Moment
  purpose : WorkdayPurpose
  relevantPlace : String
  days : List WorkdayEntry
  legalCriterionForThisPurpose : Evidence := .unknown
  deriving Repr

def WorkdayCalendar.identity (c : WorkdayCalendar) (r : Review) (purpose : WorkdayPurpose) (source : String) : Guard :=
  r.atSameTime c.ref c.reviewedAt source (.all [
    .check "Ort der Prüfung staatlich anerkannter Feiertage ist für die konkrete Frage bezeichnet" !c.relevantPlace.isEmpty,
    if c.purpose == purpose then .top else gap source "Rechtliche Werktagsprüfung muss dieselbe Art von Frist oder Leistung betreffen",
    fact source "Werktage und Feiertage wurden für den konkret maßgeblichen rechtlichen Maßstab beurteilt"
      c.legalCriterionForThisPurpose])

def WorkdayCalendar.withNth (c : WorkdayCalendar) (r : Review) (purpose : WorkdayPurpose)
    (source : String) (start : Date) (rank : Nat) (test : Date → Guard) : Guard :=
  let certified := c.identity r purpose source
  if certified.established then
    match nthWorkday start rank c.days with
    | .ok date => .all [certified, test date]
    | .error (.firstMissing day) => gap source s!"Werktagsbefund ist ab {Deadlines.dateText day} lückenlos zu ergänzen"
    | .error (.disputed day) => fact source s!"Werktagsbefund zu {Deadlines.dateText day} ist streitig" .disputed
  else certified

structure PachtYear where
  ref : PachtRef
  assessedAt : Moment
  yearStart : Date
  secondHalfStarts : Date
  firstDateAfterYear : Date
  legallyDecisivePachtYear : Evidence := .unknown
  deriving Repr

def PachtYear.applies (y : PachtYear) (r : Review) (source : String) : Guard :=
  r.atSameTime y.ref y.assessedAt source (
    let certified := fact source "Kalenderdaten sind das konkret maßgebliche Pachtjahr und sein letztes Halbjahr"
      y.legallyDecisivePachtYear
    if certified.established then
      let six := (Deadlines.evaluate .statute (.period y.yearStart .dayStart (.months 6) .other)).firstAfter?
      let twelve := (Deadlines.evaluate .statute (.period y.yearStart .dayStart (.years 1) .other)).firstAfter?
      .all [certified,.check "Die bezeichneten ersten Tage nach sechs und zwölf Monaten entsprechen dem Pachtjahr"
        (six == some y.secondHalfStarts && twelve == some y.firstDateAfterYear)]
    else certified)

inductive NoticeBasis where
  | ordinary (pachtTimeNotFixed : Evidence)
  | extraordinary (authorisedWithStatutoryNotice : Evidence)
  | unresolved | disputed
  deriving Repr

def NoticeBasis.source : NoticeBasis → String
  | .extraordinary _ => extraordinarySource
  | _ => noticeSource

def NoticeBasis.permission (b : NoticeBasis) : Guard :=
  match b with
  | .ordinary unfixed => fact noticeSource "Die Pachtzeit ist rechtlich unbestimmt" unfixed
  | .extraordinary authorised =>
    fact extraordinarySource "Für genau die beurteilte außerordentliche Kündigung gilt die gesetzliche Frist" authorised
  | .unresolved => gap noticeSource "Kündigungsgrund als ordentlich oder mit gesetzlicher Frist außerordentlich bestimmt"
  | .disputed => fact noticeSource "Kündigungsgrund ist streitig" .disputed

structure Notice where
  ref : PachtRef
  declarationId : String
  byPerson : String
  toPerson : String
  effectiveOn : Observation
  proposedEnd : Moment
  basis : NoticeBasis
  effectiveForThisCase : Evidence := .unknown
  deriving Repr

def Notice.delivered (n : Notice) (r : Review) : Guard :=
  let source := n.basis.source
  if n.ref != r.ref then gap source "Kündigung wurde genau für diese Pacht wirksam abgegeben"
  else .all [
    .check "Urheber, Erklärung und empfangender anderer Vertragsteil sind zugeordnet"
      (!n.declarationId.isEmpty && ((n.byPerson == r.ref.landlord && n.toPerson == r.ref.tenant) ||
        (n.byPerson == r.ref.tenant && n.toPerson == r.ref.landlord))),
    n.effectiveOn.seen r.asOf "Rechtlich erheblicher Zugang der konkret bezeichneten Kündigung" [source],
    relate r.conclusion n.effectiveOn Moment.noLaterThan source "Erklärung betrifft das bereits geschlossene Pachtverhältnis",
    fact source "Form, Zugang und Zurechnung der Erklärung sind für genau diese Kündigung belegt" n.effectiveForThisCase]

def Notice.timely (n : Notice) (y : PachtYear) (calendar : WorkdayCalendar) (land : LandReview) (r : Review) : Guard :=
  let source := n.basis.source
  let year := y.applies r source
  .all [land.ordinary r,.any [r.parcel source,r.objectIs .right source], n.basis.permission,
    n.delivered r,year,
    if year.established then
      .all [.check "Beabsichtigtes Ende liegt genau am Schluss des rechtlich maßgeblichen Pachtjahrs"
          (sameMoment n.proposedEnd ⟨y.firstDateAfterYear,0⟩),
        calendar.withNth r .ordinaryPachtNotice source y.secondHalfStarts 3 fun deadline =>
          match n.effectiveOn.when? with
          | some exact => .check s!"Kündigung geht spätestens am dritten maßgeblichen Werktag {Deadlines.dateText deadline} zu"
              !(compare exact.day deadline).isGT
          | none => gap source "Kalenderzeitpunkt des tatsächlichen Kündigungszugangs"]
    else year]

inductive ExcludedRentNotice where
  | tenantAfterPermissionDenial540 | landlordAfterTenantDeath580
  deriving Repr

def ExcludedRentNotice.source : ExcludedRentNotice → String
  | .tenantAfterPermissionDenial540 => tenantExclusionSource
  | .landlordAfterTenantDeath580 => landlordExclusionSource

structure RequestedRentRight where
  ref : PachtRef
  testedAt : Moment
  claimant : String
  purportedRight : ExcludedRentNotice
  deriving Repr

def RequestedRentRight.excluded (q : RequestedRentRight) (land : LandReview) (r : Review) : Guard :=
  r.atSameTime q.ref q.testedAt q.purportedRight.source (.all [
    land.ordinary r,
    .check "Der geltend gemachte Mietrechtsweg betrifft die konkret bezeichnete Partei der Pacht"
      (q.claimant == (match q.purportedRight with
        | .tenantAfterPermissionDenial540 => r.ref.tenant
        | .landlordAfterTenantDeath580 => r.ref.landlord))])

structure Withholding where
  ref : PachtRef
  assessedAt : Moment
  fromEnd : Observation
  through : Observation
  withheldThroughEntirePeriod : Evidence := .unknown
  deriving Repr

def Withholding.proven (w : Withholding) (e : PachtEnding) (land : LandReview) (r : Review)
    (source : String) : Guard :=
  r.atSameTime w.ref w.assessedAt source (.all [
    land.ordinary r,e.proven r source,
    match w.fromEnd,e.ended with
    | .occurred start,.occurred endPoint =>
      if sameMoment start endPoint then .top else gap source "Vorenthaltungszeitraum ist ab dem genauen Pachtende zu bestimmen"
    | .disputed,_ | _,.disputed => fact source "Vorenthaltungsbeginn ist streitig" .disputed
    | _,_ => gap source "Zeitlicher Beginn der Vorenthaltung genau nach Beendigung",
    w.through.seen r.asOf "Tatsächlich geprüfter Zeitraum ohne Rückgabe" [source],
    relate w.fromEnd w.through (fun start finish => start.noLaterThan finish && !finish.noLaterThan start)
      source "Der Zeitraum der tatsächlichen Vorenthaltung reicht über das Pachtende hinaus",
    fact source "Die Pachtsache wurde im bezeichneten Zeitraum rechtlich relevant vorenthalten" w.withheldThroughEntirePeriod])

structure YieldProportion where
  ref : PachtRef
  assessedAt : Moment
  assessedFrom : Observation
  assessedThrough : Observation
  annualAgreedRentCents : Nat
  totalYearComparableUses : Nat
  actualUsesDuringWithholding : Nat
  availableUsesDuringWithholding : Nat
  rentAndComparableUsesLegallyEstablished : Evidence := .unknown
  deriving Repr

def YieldProportion.compensation (m : YieldProportion) : Rat :=
  mkRat (Int.ofNat (m.annualAgreedRentCents * max m.actualUsesDuringWithholding m.availableUsesDuringWithholding))
    m.totalYearComparableUses

def YieldProportion.applies (m : YieldProportion) (w : Withholding) (e : PachtEnding)
    (land : LandReview) (r : Review) : Guard :=
  r.atSameTime m.ref m.assessedAt retentionSource (
    let evidence := Guard.all [
      w.proven e land r retentionSource,
      relate m.assessedFrom w.fromEnd sameMoment retentionSource "Nutzungen beginnen am Anfang genau dieser Vorenthaltung",
      relate m.assessedThrough w.through sameMoment retentionSource "Nutzungen sind bis zum beurteilten Ende der Vorenthaltung bezogen",
      fact retentionSource "Jahrespacht und tatsächlich gezogene sowie erzielbare Nutzungen sind auf gleicher rechtlich bewerteter Grundlage ermittelt"
        m.rentAndComparableUsesLegallyEstablished]
    if evidence.established then .all [evidence,
      if m.totalYearComparableUses == 0 then gap retentionSource "Vergleichswert der Nutzungen für das ganze Pachtjahr erforderlich"
      else .check "Vorenthaltung hat einen positiven rechtlich beurteilten Nutzungswert"
        (0 < max m.actualUsesDuringWithholding m.availableUsesDuringWithholding)]
    else evidence)

structure FurtherDamage where
  ref : PachtRef
  testedAt : Moment
  damage : Observation
  legallyCompensableAdditionalDamage : Evidence := .unknown
  deriving Repr

def FurtherDamage.available (d : FurtherDamage) (w : Withholding) (e : PachtEnding)
    (land : LandReview) (r : Review) : Guard :=
  r.atSameTime d.ref d.testedAt damagesSource (.all [
    w.proven e land r damagesSource, d.damage.seen r.asOf "Der weitere Schaden ist konkret festgestellt" [damagesSource],
    fact damagesSource "Der Schaden geht über die Nutzungsentschädigung hinaus und ist der Vorenthaltung rechtlich zuzurechnen"
      d.legallyCompensableAdditionalDamage])

def noticeRule (n : Notice) (y : PachtYear) (c : WorkdayCalendar) (land : LandReview) (r : Review) : Branch String :=
  let source := n.basis.source
  branch "pacht-ending" "notice-deadline" "Die Kündigung ist unter der geprüften gesetzlichen Frist zum Schluss des bezeichneten Pachtjahrs möglich."
    r (if source == extraordinarySource then [noticeSource,extraordinarySource] else [noticeSource])
    (n.timely y c land r) n.proposedEnd.tick?

def exclusionRule (q : RequestedRentRight) (land : LandReview) (r : Review) : Branch String :=
  branch "pacht-ending" "rent-notice-excluded"
    (match q.purportedRight with
     | .tenantAfterPermissionDenial540 => "Dem Pächter steht das mietrechtliche Kündigungsrecht des § 540 Absatz 1 in der gewöhnlichen Pacht nicht zu."
     | .landlordAfterTenantDeath580 => "Der Verpächter hat bei dieser gewöhnlichen Pacht kein Kündigungsrecht aus § 580.")
    r [q.purportedRight.source] (q.excluded land r)

def compensationRule (m : YieldProportion) (w : Withholding) (e : PachtEnding) (land : LandReview) (r : Review) : Branch String :=
  let applicable := m.applies w e land r
  let text := if applicable.established then
    s!"Die verhältnismäßige Entschädigung beträgt für den geprüften Vorenthaltungszeitraum genau {m.compensation} Cent."
    else "Eine anteilige Entschädigung nach den Nutzungen im konkret geprüften Vorenthaltungszeitraum ist belegt."
  branch "pacht-ending" "proportional-compensation" text r [retentionSource] applicable

def damagesRule (d : FurtherDamage) (w : Withholding) (e : PachtEnding) (land : LandReview) (r : Review) : Branch String :=
  branch "pacht-ending" "further-damage" "Ein eigenständig belegter weitergehender Schaden kann wegen dieser Vorenthaltung geltend gemacht werden."
    r [damagesSource] (d.available w e land r)

namespace Examples

open PachtContracts.Examples (rights rightsKey)

def civil (y : Std.Time.Year.Offset) (m : Std.Time.Month.Ordinal) (d : Std.Time.Day.Ordinal) : Moment :=
  ⟨Std.Time.PlainDate.ofYearMonthDayClip y m d,0⟩
private def endYear := civil 2027 7 1
def r : Review := {rights with asOf := civil 2027 7 8}
def plain : LandReview := ⟨rightsKey,r.asOf,.other .yes⟩
private def year : PachtYear := ⟨rightsKey,r.asOf,(civil 2026 7 1).day,(civil 2027 1 1).day,endYear.day,.yes⟩
private def cal : WorkdayCalendar := ⟨rightsKey,r.asOf,.ordinaryPachtNotice,"Leipzig",
  [⟨(civil 2027 1 1).day,.no⟩,⟨(civil 2027 1 2).day,.yes⟩,⟨(civil 2027 1 3).day,.no⟩,
   ⟨(civil 2027 1 4).day,.yes⟩,⟨(civil 2027 1 5).day,.yes⟩],.yes⟩
private def atDeadline : Notice := ⟨rightsKey,"Kündigung R19",rightsKey.tenant,rightsKey.landlord,
    .occurred {civil 2027 1 5 with second := 86399},endYear,.ordinary .yes,.yes⟩
private def late : Notice := {atDeadline with effectiveOn := .occurred (civil 2027 1 6)}
private def markedExtraordinary : Notice := {atDeadline with basis := .extraordinary .yes}
private def tenantRight : RequestedRentRight := ⟨rightsKey,r.asOf,rightsKey.tenant,.tenantAfterPermissionDenial540⟩
private def landlordRight : RequestedRentRight := ⟨rightsKey,r.asOf,rightsKey.landlord,.landlordAfterTenantDeath580⟩
private def ending : PachtEnding := ⟨rightsKey,.occurred endYear,"Wirksame Kündigung zum Jahresende",.yes⟩
private def refusedReturn : Withholding := ⟨rightsKey,r.asOf,ending.ended,.occurred (civil 2027 7 7),.yes⟩
private def amount : YieldProportion := ⟨rightsKey,r.asOf,refusedReturn.fromEnd,refusedReturn.through,90001,9,2,4,.yes⟩
private def additional : FurtherDamage := ⟨rightsKey,r.asOf,.occurred (civil 2027 7 5),.yes⟩
private def openBy (g : Guard) : Bool := !g.established && !g.established false

set_option maxHeartbeats 8500000
set_option maxRecDepth 8192

theorem deadlineUsesSuppliedContinuousWorkDaysAndTheCorrectYearEnd :
    (nthWorkday year.secondHalfStarts 3 cal.days).toOption = some (civil 2027 1 5).day ∧
    (noticeRule atDeadline year cal plain r).supported = true ∧
    (noticeRule late year cal plain r).guard.established false = true ∧
    (noticeRule {atDeadline with proposedEnd := civil 2027 6 30} year cal plain r).guard.established false = true ∧
    openBy (noticeRule atDeadline year {cal with days := cal.days.drop 1} plain r).guard = true ∧
    openBy (noticeRule atDeadline year {cal with purpose := .landPachtPayment} plain r).guard = true ∧
    (noticeRule markedExtraordinary year cal plain r).supported = true ∧
    (noticeRule {atDeadline with basis := .ordinary .no} year cal plain r).guard.established false = true := by decide

theorem excludedRentRightsKeepTheParticularClaimant :
    (exclusionRule tenantRight plain r).supported = true ∧ (exclusionRule landlordRight plain r).supported = true ∧
    (exclusionRule {tenantRight with claimant := rightsKey.landlord} plain r).guard.established false = true := by decide

theorem withholdingUsesAnExactRatioAndFurtherDamageHasSeparateProof :
    (compensationRule amount refusedReturn ending plain r).supported = true ∧
    (amount.compensation == mkRat 360004 9) = true ∧
    (compensationRule amount {refusedReturn with withheldThroughEntirePeriod := .no} ending plain r).guard.established false = true ∧
    openBy (compensationRule {amount with totalYearComparableUses := 0} refusedReturn ending plain r).guard = true ∧
    openBy (compensationRule {amount with rentAndComparableUsesLegallyEstablished := .unknown} refusedReturn ending plain r).guard = true ∧
    (damagesRule additional refusedReturn ending plain r).supported = true := by decide

private def demo (id description : String) (findings : List (Branch String)) : PackageCase :=
  ⟨"PE-" ++ id,description,findings,r.asOf.tick?,[],
    ["Die rechtlichen Werktage sind für Ort und Rechtsfrage eingegeben. Die Entschädigung vergleicht belegte Nutzungen und berechnet exakte Bruchteile von Cent."]⟩

def cases : List PackageCase := [
  demo "DRITTER-WERKTAG" "Die Kündigung ist am letzten bezeugten maßgeblichen Werktag zum Ablauf des Pachtjahres zugegangen."
    [noticeRule atDeadline year cal plain r],
  demo "ZUGANG-ZU-SPAET" "Die zugeordnete Kündigung ist einen Tag nach dem dritten Werktag zugegangen."
    [noticeRule late year cal plain r],
  demo "WERKTAGSLUECKE" "Für den Beginn des maßgeblichen Halbjahres fehlen aufeinanderfolgende rechtlich geprüfte Werktagsdaten."
    [noticeRule atDeadline year {cal with days := cal.days.drop 1} plain r],
  demo "AUSSERORDENTLICH-MIT-GESETZLICHER-FRIST" "Die besondere Berechtigung zur außerordentlichen Kündigung mit gesetzlicher Frist ist belegt."
    [noticeRule markedExtraordinary year cal plain r],
  demo "540-PACHTAUSSCHLUSS" "Der Pächter beruft sich auf das mietrechtliche Kündigungsrecht nach verweigerter Erlaubnis zur Drittüberlassung."
    [exclusionRule tenantRight plain r],
  demo "580-PACHTAUSSCHLUSS" "Der Verpächter möchte nach dem Tod des Pächters aus dem mietrechtlichen Recht des § 580 kündigen."
    [exclusionRule landlordRight plain r],
  demo "VORENTHALTUNG-NUTZUNGSANTEIL" "Rechtliches Pachtende, Vorenthaltungszeitraum, Pacht und Umfang der gezogenen und erzielbaren Nutzungen sind festgestellt."
    [compensationRule amount refusedReturn ending plain r],
  demo "RECHTZEITIGE-RUECKGABE" "Vorenthaltung des Pachtgegenstands nach Beendigung ist ausdrücklich ausgeschlossen."
    [compensationRule amount {refusedReturn with withheldThroughEntirePeriod := .no} ending plain r],
  demo "VORENTHALTUNG-JAHRESVERGLEICHSWERT-OFFEN" "Die Bewertungsakte enthält bislang keinen tragfähigen positiven Nutzungswert für das ganze Pachtjahr."
    [compensationRule {amount with totalYearComparableUses := 0} refusedReturn ending plain r],
  demo "ZUSAETZLICHER-SCHADEN" "Ein der Vorenthaltung zuzuschreibender konkreter zusätzlicher Schaden ist festgestellt. Die zugrunde liegende Vorenthaltung ist bekannt."
    [damagesRule additional refusedReturn ending plain r]
]

end Examples

def package : Package := ⟨"pacht-ending","Kündigungsfristen und verspätete Rückgabe gewöhnlicher Pacht nach §§ 584–584b BGB",Examples.cases⟩

end GermanLegalLean.BGB.PachtEnding
