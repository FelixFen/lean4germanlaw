import GermanLegalLean.Statutes.BGB.AdultCarePostTermination

namespace GermanLegalLean.BGB.IndependentCarePostTermination

open AdultCareAppointment
open AdultCareTermination
open AdultCarePostTermination
open AdultCareJudicialOversight (OfficeKey)
open KinshipAndParentage (Event)

private def ref : CaseRef := ⟨"XVII 397", "Jara Uzun", 250⟩
private def court := "Amtsgericht Lichtenborn"
private def holder := "Priska Möller"
private def agency := "Kanalversorger Lichtenborn"
private def utilities : Area := .ordinary "Versorgungsverträge des Haushalts"
private def care : CareReview := ⟨ref,court,"Betreuung K-397",.yes⟩

private def event (id actor recipient subject : String) (time : Tick) : CaseEvent :=
  ⟨ref.docket,ref.person,id,actor,recipient,subject,Event.known time,.yes⟩

private def office : Scope.Facts :=
  let snapshot := {ref with asOf := 78}
  let orderId := "Bestellung B-15"
  let order : CourtOrder :=
    ⟨snapshot,court,orderId,holder,event "Beschluss E-15" court "Gerichtsakte" orderId 11,.yes,
      .ordinary (event "Bekanntgabe B-15" court holder orderId 13)⟩
  ⟨order,[⟨utilities,.yes,.no⟩],.yes,
    .ordinary ⟨{ref with asOf := 11},court,orderId,"Beschluss E-15",some 71,.yes⟩,.yes⟩

private def change (id : String) (kind : DispositionKind) (becomesEffective : Tick) : JudicialChange :=
  ⟨care.key,OfficeKey.of office,id,kind,event ("Beschluss " ++ id) court "Gerichtsakte" id 89,
    .immediate .yes .yes .no
      (.affectedPerson (event ("Mitteilung " ++ id) court ref.person id becomesEffective)),.yes,.yes⟩

private def subsists : TerminationReview := ⟨care,.absentAfterReview,.absentAfterReview⟩

private def dismissed : SuccessorReview :=
  ⟨subsists,office,utilities,.yes,.yes,
    .documented (change "Ablösung B-18" (.dismisses (OfficeKey.of office)) 115) .yes,.absentAfterReview,.unknown⟩

private def endedInCourt : TerminationReview :=
  {subsists with courtAction := .documented (change "Aufhebung E-19" .endsCare 120) .yes}

private def endedByDeath : TerminationReview :=
  let deathFile : RecordedDeath := ⟨care.key,ref.person,"Standesamt Lichtenborn",Event.known 136,
    event "Sterbeurkunde K-16" "Standesamt Lichtenborn" "Betreuungsakte" ref.person 149,.yes⟩
  {subsists with deathOfResident := .documented deathFile .yes}

private def caseAt (ending : EndEvent) (actionAt : Tick) : Review :=
  ⟨ending,office,utilities,"Verlängerung einer Anschlussfrist Q-92",actionAt,.yes,.yes⟩

private def holderLearns (r : Review) (atTime : Tick := 151) : Knowledge :=
  ⟨r.key,holder,.firstAt atTime .yes,.absentThrough 169 .yes⟩

private def externalParty (r : Review) (knows mustKnow : Awareness) : ThirdParty :=
  ⟨⟨r,event "Vereinbarung P-12" holder agency r.affair r.actionAt⟩,
    agency,⟨r.key,agency,knows,mustKnow⟩,.yes⟩

private def urgency (r : Review) (canManage : Evidence := .no) : UrgencyReview :=
  ⟨r.key,r.actionAt,.yes,canManage⟩

private def falsified (g : Guard) : Bool := g.established false
private def unknown (g : Guard) : Bool := !g.established && !g.established false

theorem wording_and_legislative_materials_diverge_for_dismissal_only :
    let r := caseAt (.dismissal dismissed) 129
    let prior := caseAt (.dismissal dismissed) 114
    let next := caseAt (.dismissal dismissed) 154
    let revoked := caseAt (.endOfCare endedInCourt) 129
    falsified (r.mayContinue .wholeCareEnds (holderLearns r)) ∧
    (r.mayContinue .includesDismissal (holderLearns r)).established ∧
    falsified (prior.mayContinue .includesDismissal (holderLearns prior)) ∧
    falsified (next.mayContinue .includesDismissal (holderLearns next)) ∧
    falsified (r.mustHandleUrgent (urgency r)) ∧
    (revoked.mayContinue .includesDismissal (holderLearns revoked)).established ∧
    (revoked.mayContinue .wholeCareEnds (holderLearns revoked)).established := by decide

theorem third_party_knowledge_cuts_off_reliance_independently_for_that_transaction :
    let r := caseAt (.endOfCare endedInCourt) 129
    let good := externalParty r (.firstAt 137 .yes) (.absentThrough 135 .yes)
    let informed := externalParty r (.absentThrough 135 .yes) (.firstAt 128 .yes)
    let simultaneous := externalParty r (.firstAt 129 .yes) (.absentThrough 135 .yes)
    let separate := {good with isPartyToTheRecordedTransaction := .no}
    (good.relianceSupported .wholeCareEnds (holderLearns r)).established ∧
    falsified (good.relianceBar .wholeCareEnds) ∧
    (informed.relianceBar .wholeCareEnds).established ∧
    falsified (informed.relianceSupported .wholeCareEnds (holderLearns r)) ∧
    (r.mayContinue .wholeCareEnds (holderLearns r)).established ∧
    unknown (simultaneous.relianceBar .wholeCareEnds) ∧
    falsified (separate.relianceSupported .wholeCareEnds (holderLearns r)) ∧
    falsified (good.relianceSupported .wholeCareEnds (holderLearns r 125)) := by decide

theorem urgent_duty_requires_death_during_care_scope_and_current_heir_inability :
    let r := caseAt (.endOfCare endedByDeath) 153
    let predatesDeath := caseAt (.endOfCare endedByDeath) 135
    let outside := {r with area := .ordinary "Kreditaufnahme"}
    let earlierEnd := {r with ending := .endOfCare {endedByDeath with courtAction := endedInCourt.courtAction}}
    (r.mustHandleUrgent (urgency r)).established ∧
    falsified (r.mayContinue .wholeCareEnds (holderLearns r)) ∧
    falsified (r.mustHandleUrgent (urgency r .yes)) ∧
    unknown (r.mustHandleUrgent (urgency r .unknown)) ∧
    falsified (outside.mustHandleUrgent (urgency outside)) ∧
    falsified (predatesDeath.mustHandleUrgent (urgency predatesDeath)) ∧
    falsified (earlierEnd.mustHandleUrgent (urgency earlierEnd)) ∧
    unknown (r.mustHandleUrgent {urgency r with checkedAt := 152}) ∧
    falsified (r.mustHandleUrgent {urgency r with affairsCannotWait := .no}) := by decide

#print axioms wording_and_legislative_materials_diverge_for_dismissal_only
#print axioms third_party_knowledge_cuts_off_reliance_independently_for_that_transaction
#print axioms urgent_duty_requires_death_during_care_scope_and_current_heir_inability

end GermanLegalLean.BGB.IndependentCarePostTermination
