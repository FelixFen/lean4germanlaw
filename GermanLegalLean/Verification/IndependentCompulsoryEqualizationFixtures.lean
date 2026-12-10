import GermanLegalLean.Statutes.BGB.EstateEqualization

namespace GermanLegalLean.Independent2316Fixtures

open GermanLegalLean GermanLegalLean.BGB
open EstateEqualization

abbrev first := "Kind aus Stamm L01"
abbrev second := "Kind aus Stamm L02"
abbrev third := "Kind aus Stamm L03"
abbrev testator := "Zuwendender und Erblasser L10"
abbrev fallAt : Tick := 188
abbrev asOf : Tick := 606

def estate : EstateInterimAdministration.Estate :=
  ⟨"Bewertungsakte L11","Unabhängige Vorleistung und zweite Abkömmlingslinie",
    testator,"Nachlass L11",fallAt,asOf,.yes,.yes⟩

def communityMember (person : String) (n d : Nat) : EstateCommunity.Member :=
  ⟨person,.yes,fallAt,asOf,.yes,.no,some ⟨n,d⟩,.yes⟩

def partition (pool : List String := [first,second]) (d : Nat := 2) : EstatePartition.Matter :=
  ⟨⟨estate,pool.map (communityMember · 1 d),.yes,.yes,.undividedThrough asOf .yes⟩,.entireEstate,first,.yes,.yes⟩

def participants (people : List String := [first,second]) (d : Nat := 2) : ParticipantPool :=
  ⟨partition people d,people.map fun p => ⟨p,⟨1,d⟩,.yes,.yes⟩,some 1300000,.yes,.yes,.yes⟩

def gift (recipient : String) : Gift := ⟨"Eindeutige Ausstattung G71",testator,recipient,.at 115,.yes⟩

def advancement (recipient : String) (value : Nat) : Valuation.Entry :=
  ⟨gift recipient,recipient,some 115,some value,.yes,.yes⟩

def gifts (recipient : String) (value : Nat) (pool : ParticipantPool := participants) : Valuation.Facts :=
  ⟨pool,[advancement recipient value],.yes⟩

def care : Services.Facts := {
  matter := partition
  person := first
  performanceId := "Pflege im Zeitraum Z72"
  forDecedent := testator
  performanceBegins := .at 48
  performanceEnds := .at 175
  constitutedThisPerformance := .yes
  kind := .care
  qualifiesAsLongTerm := .yes
  significantlyPreservedOrIncreasedEstate := .no
  cohortBasis := .statutory .yes
  familyDuty := .other
  appropriateCompensationGiven := .no
  appropriateCompensationAgreed := .no
  sameExtentClaimOnAnotherGround := .no
}

def appraisal : Services.Assessment := ⟨care,some 200000,.yes,.yes,[first,second],.yes⟩

def services : Services.ServiceLedger := ⟨participants,[appraisal],.yes⟩

def receivedGifts (f : Valuation.Facts) (p : String) : Option Amount := do
  let c ← f.compute
  let row ← c.payouts.find? (·.person == p)
  pure row.receives

def receivedCare (f : Services.ServiceLedger) (p : String) : Option Amount := do
  let (_,rows) ← f.distribution
  let row ← rows.find? (·.person == p)
  pure row.total

set_option maxRecDepth 29000
set_option maxHeartbeats 92000000

theorem section_2055_yields_the_concrete_hypothetical_gift_shares :
    receivedGifts (gifts second 500000) first = some ⟨900000,1⟩ ∧
    receivedGifts (gifts second 500000) second = some ⟨400000,1⟩ ∧
    receivedGifts (gifts second 500000 (participants [first,second,third] 3)) first = some ⟨600000,1⟩ ∧
    receivedGifts (gifts first 300000) first = some ⟨500000,1⟩ := by decide +kernel

theorem section_2056_excludes_the_excessive_recipient_and_section_2057a_requires_eligible_services :
    ((gifts second 1600000).compute.map (·.removals.map (·.person))) = some [second] ∧
    receivedGifts (gifts second 1600000) first = some ⟨1300000,1⟩ ∧
    care.entitlement.established ∧
    receivedCare services first = some ⟨750000,1⟩ ∧
    receivedCare services second = some ⟨550000,1⟩ ∧
    ({care with appropriateCompensationAgreed := .yes}.entitlement).established false := by decide +kernel

#print axioms section_2055_yields_the_concrete_hypothetical_gift_shares
#print axioms section_2056_excludes_the_excessive_recipient_and_section_2057a_requires_eligible_services

end GermanLegalLean.Independent2316Fixtures
