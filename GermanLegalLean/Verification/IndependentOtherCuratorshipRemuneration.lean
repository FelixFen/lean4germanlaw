import GermanLegalLean.Statutes.BGB.OtherCuratorshipRemuneration

namespace GermanLegalLean.Verification.IndependentOtherCuratorshipRemuneration

open GermanLegalLean.BGB

open OtherCuratorshipRemuneration
open OtherCuratorshipOffice (OfficeKey AtTrigger)
open PerformanceBreach (Occurrence)
open Std.Time

def occ (name : String) (time : Tick) : Occurrence := ⟨name,time,.yes⟩

def date (year : Int) (month : Month.Ordinal) (day : Day.Ordinal) : Deadlines.Date :=
  PlainDate.ofYearMonthDayClip year month day

def caseFile : OtherCuratorshipOffice.Subject :=
  ⟨⟨"Betreuungsakte RH521", "Grundschuld RV-79"⟩,.propertyAffair "Lara Mentz" "Lastenfreistellung",900,.yes⟩

def key : OfficeKey :=
  ⟨caseFile.key,caseFile.scope,"Bestellungsakt 76","Lou Meier","AG Bonn"⟩

def inOffice : OtherCuratorshipOffice.Decision :=
  ⟨key,.absence "Lara Mentz",occ "Ernennungsbeschluss 76" 101,occ "Wirksame Bestellung 76" 110,.yes,.yes,
    some "Abwesenheit nach unerreichbarer Reise"⟩

def claim : ClaimKey := ⟨key,"Sechs erforderliche Stunden zur Freistellung","Lara Mentz","Lou Meier",.hourlyFee⟩

def occupation : ProfessionalStatus := ⟨key,.independent,"",.yes,.yes⟩

def wealthy : Review :=
  ⟨caseFile,inOffice,claim,occupation,.yes,some ⟨claim,900,.notIndigent,.yes⟩,.yes⟩

def poor : Review := {wealthy with resourceAssessment := some ⟨claim,900,.indigent,.yes⟩}

def actualWork : Service :=
  ⟨claim,occ "Sechs geleistete Arbeitsstunden aus Tätigkeitsbericht K3" 120,360,"Lastenfreistellung R79",.yes,.yes,.notCharged .yes⟩

def individual : Rate := .individual ⟨claim,4500,900,.yes,.yes,.yes,.yes⟩
def basic : Rate := .statutoryTier (.baseTier .yes) .unresolved
def sixty : Nat := 60

def ordinaryLine : FilingReview :=
  ⟨claim,⟨occ "Nach Abschluss der Leistung entstandene Vergütung" 125,date 2026 2 13,.yes⟩,.yes,
    date 2026 10 4,.yes,⟨"Bonn",[⟨date 2027 5 13,"Bonn",.no⟩,⟨date 2027 10 1,"Bonn",.no⟩],.yes⟩,
    .ordinary .yes,none,.no⟩

def unresolved (g : Guard) : Bool := !g.established && !g.established false
def contested (g : Guard) : Bool := g.gaps.any (·.evidence == .disputed)

theorem actual_hours_and_the_two_distinct_resource_paths :
    (actualWork.fee wealthy individual).1 = some (Amount.ofCents 27000) ∧
    (wealthy.feeDue actualWork individual .protectedPerson (some ordinaryLine)).established = true ∧
    (actualWork.fee poor basic).1 = some (Amount.ofCents 15600) ∧
    (poor.feeDue actualWork basic (.treasury "Landeskasse NRW") (some ordinaryLine)).established = true ∧
    (poor.feeDue actualWork individual (.treasury "Landeskasse NRW") (some ordinaryLine)).established false = true ∧
    (poor.feeDue actualWork basic .protectedPerson (some ordinaryLine)).established false = true := by
  decide +kernel

theorem necessary_actual_time_and_rate_for_the_same_exact_claim :
    (wealthy.feeDue {actualWork with actualNecessaryTimeSpentInThisOffice := .no}
      individual .protectedPerson (some ordinaryLine)).established false = true ∧
    unresolved (wealthy.feeDue actualWork
      (.individual ⟨{claim with reference := "Andere zu bewertende Klage"},4500,900,.yes,.yes,.yes,.yes⟩)
      .protectedPerson (some ordinaryLine)) = true ∧
    unresolved (wealthy.feeDue actualWork
      (.individual ⟨claim,4500,900,.yes,.yes,.unknown,.yes⟩)
      .protectedPerson (some ordinaryLine)) = true := by decide +kernel

def documentaryAnalogy : Analogy :=
  ⟨key,.handoverAfterEnd,"Herausgabe der aktenkundigen Grundpfandrechtsurkunde",900,.yes,.absentAfterReview .yes⟩

def documentaryExit : ExitTransfer := ⟨key,"Originalbrief RV79",.obtainedDocument,"Lara Mentz",.yes,.yes⟩

def completedMatter : OtherCuratorshipOffice.Completion :=
  ⟨⟨key,occ "Lastenfreistellung tatsächlich komplett vollzogen" 610,.yes,.unknown⟩,
    .singleAffair "Lastenfreistellung" .yes,"Lastenfreistellung",.yes⟩

theorem analogous_handover_requires_the_specific_offices_actual_end_and_no_special_rule :
    (documentaryExit.owed documentaryAnalogy inOffice caseFile (.byCompletion completedMatter)).established = true ∧
    (documentaryExit.owed {documentaryAnalogy with specialRules := .excludes "Gesetzliche besondere Verfügung zum Originalbrief" .yes}
      inOffice caseFile (.byCompletion completedMatter)).established false = true ∧
    (documentaryExit.owed documentaryAnalogy inOffice caseFile
      (.byCompletion {completedMatter with legallyCompletelySettledThisMatter := .no})).established false = true ∧
    ({documentaryAnalogy with analogue := .automaticEndOnActualDeath}.applies inOffice caseFile).established false = true := by
  decide +kernel

def particularOrder : CourtDeadline :=
  ⟨claim,⟨occ "Operative rechtswirksame gerichtliche Fristverlängerung 15/7" 170,date 2027 7 1,.yes⟩,
    date 2027 10 1,.yes⟩

def submission : Filing :=
  ⟨claim,⟨occ "Bestätigter gerichtlicher Eingang des Vergütungsantrags" 183,date 2027 8 1,.yes⟩,
    .atCuratorshipCourt "AG Bonn",.yes,.yes,.found (Amount.ofCents 27000),.unknown⟩

def afterOrdinary : FilingReview :=
  {ordinaryLine with
    asOf := date 2027 11 4
    term := .setByCourt particularOrder
    filing := some submission
    fileCompleteAsToAnyOtherTimelyFiling := .yes}

theorem the_effective_court_deadline_and_quantified_claim_are_needed_here :
    (wealthy.feeDue actualWork individual .protectedPerson (some afterOrdinary)).established = true ∧
    (wealthy.feeDue actualWork individual .protectedPerson
      (some {afterOrdinary with term := .ordinary .yes})).established false = true ∧
    unresolved (wealthy.feeDue actualWork individual .protectedPerson
      (some {afterOrdinary with filing := some {submission with determinedAmount := .unknown}})) = true := by
  decide +kernel

def aliasedOrder : CourtDeadline := {particularOrder with order.event.name := submission.received.event.name}

def aliasedLine : FilingReview := {afterOrdinary with term := .setByCourt aliasedOrder}

theorem the_court_order_and_later_filing_report_a_reused_event :
    (wealthy.feeDue actualWork individual .protectedPerson (some aliasedLine)).established = false ∧
    contested (wealthy.feeDue actualWork individual .protectedPerson (some aliasedLine)) = true := by
  decide +kernel

#print axioms actual_hours_and_the_two_distinct_resource_paths
#print axioms necessary_actual_time_and_rate_for_the_same_exact_claim
#print axioms analogous_handover_requires_the_specific_offices_actual_end_and_no_special_rule
#print axioms the_effective_court_deadline_and_quantified_claim_are_needed_here
#print axioms the_court_order_and_later_filing_report_a_reused_event

end GermanLegalLean.Verification.IndependentOtherCuratorshipRemuneration
