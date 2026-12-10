import GermanLegalLean.Statutes.HGB.CompanyRegister

namespace GermanLegalLean.HGB.PartTimeAgency

open BGB.AvoidanceGrounds (Observation)

abbrev exceptionSource := "hgb.92b.1.1.sections-89-and-89b-excluded"
abbrev noticeSource := "hgb.92b.1.2.one-month-to-month-end"
abbrev equalitySource := "hgb.92b.1.2.equal-agreed-notice-periods"
abbrev advanceSource := "hgb.92b.1.3.excludable-advance"
abbrev expressSource := "hgb.92b.2.1.express-part-time-appointment"
abbrev usageSource := "hgb.92b.3.1.trade-understanding"
abbrev sectorSource := "hgb.92b.4.1.insurance-and-building-society-agents"

inductive Kind where
  | ordinary | insurance | buildingSociety | outside | unresolved
  deriving Repr

/-- Dauer nach ihrer rechtlichen Einheit. Tage und Wochen sowie Monate und Jahre
    lassen sich jeweils unmittelbar vergleichen. -/
inductive Duration where
  | days (n : Nat) | weeks (n : Nat) | months (n : Nat) | years (n : Nat)
  deriving Repr

def Duration.normalised : Duration → Bool × Nat
  | .days n => (false,n) | .weeks n => (false,7*n)
  | .months n => (true,n) | .years n => (true,12*n)

inductive Periods where
  | statutory | agreed (principal agent : Duration) | unresolved
  deriving Repr

structure Review where
  assessment : CompanyRegister.Assessment
  kind : Kind
  partTimeByTradeUsage : Evidence
  expressPartTimeAppointment : Evidence
  indefiniteTerm : Evidence
  periods : Periods
  noticeReceived : Observation
  effectiveDay : BGB.Deadlines.Date
  advanceExclusionAgreed : Evidence
  deriving Repr

def Review.representative (r : Review) : Guard :=
  match r.kind with
  | .ordinary | .insurance | .buildingSociety => .top
  | .outside => .bottom
  | .unresolved => .fact "Eigenschaft als Handels-, Versicherungs- oder Bausparkassenvertreter ist offen" .unknown [usageSource,sectorSource]

def Review.partTime (r : Review) : Guard := .all [
  r.assessment.scope usageSource,r.representative,
  .fact "Die konkrete Tätigkeit gilt nach der Verkehrsauffassung als Nebenberuf" r.partTimeByTradeUsage [usageSource]]

def Review.sectorExtension (r : Review) : Guard := .all [
  r.assessment.scope sectorSource,
  match r.kind with
  | .insurance | .buildingSociety => .top
  | .ordinary | .outside => .bottom
  | .unresolved => .fact "Eigenschaft als Versicherungs- oder Bausparkassenvertreter" .unknown [sectorSource]]

def Review.principalMayInvoke (r : Review) : Guard := .all [
  r.partTime,
  .fact "Der Unternehmer hat den Vertreter ausdrücklich im Nebenberuf mit Vermittlung oder Abschluss betraut"
    r.expressPartTimeAppointment [expressSource]]

/-- Gegenstand ist jeweils die Berufung des Unternehmers auf Absatz 1. -/
def Review.ordinaryNoticeAndIndemnityExcluded (r : Review) : Guard := r.principalMayInvoke

def Review.equalAgreedPeriods (r : Review) : Guard := .all [
  r.principalMayInvoke,.fact "Das Vertragsverhältnis ist unbefristet" r.indefiniteTerm [equalitySource],
  match r.periods with
  | .agreed principal agent => .check "Die beiderseits vereinbarten Kündigungsfristen sind gleich"
      (principal.normalised == agent.normalised)
  | .statutory => .bottom
  | .unresolved => .fact "Vereinbarung und Dauer beider Kündigungsfristen" .unknown [equalitySource]]

def Review.statutorilyTimely (r : Review) : Guard := .all [
  r.principalMayInvoke,.fact "Das Vertragsverhältnis ist unbefristet" r.indefiniteTerm [noticeSource],
  (match r.periods with
   | .statutory => .top
   | .agreed .. => .bottom
   | .unresolved => .fact "Es gilt die gesetzliche Kündigungsfrist" .unknown [noticeSource]),
  r.noticeReceived.seen r.assessment.asOf "Zugang der Kündigung für diesen Vertrag" [noticeSource],
  .check "Der erklärte Endtermin ist der letzte Tag eines Kalendermonats"
    (r.effectiveDay == (BGB.Deadlines.interpretMonthTerm r.effectiveDay.year r.effectiveDay.month .last).lastDay),
  match r.noticeReceived with
  | .occurred when_ =>
    match BGB.Deadlines.periodEnd when_.day .event (.months 1) with
    | .ok end_ => .check "Der Kündigungstermin liegt mindestens einen Monat nach Zugang"
        ((compare end_.lastDay r.effectiveDay).isLE)
    | .error _ => .fact "Ende der Monatsfrist" .unknown [noticeSource]
  | _ => .top]

def Review.advanceMayBeExcluded (r : Review) : Guard := r.principalMayInvoke

def Review.advanceExcluded (r : Review) : Guard := .all [
  r.advanceMayBeExcluded,
  .fact "Ein vertraglicher Ausschluss des angemessenen Vorschusses nach § 87a Absatz 1 Satz 2 ist vereinbart"
    r.advanceExclusionAgreed [advanceSource]]

end GermanLegalLean.HGB.PartTimeAgency
