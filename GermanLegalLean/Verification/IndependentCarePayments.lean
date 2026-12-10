import GermanLegalLean.Statutes.BGB.AdultCareRemuneration

namespace GermanLegalLean.BGB.IndependentCarePayments

open Std.Time
open AdultCareAppointment
open AdultCareTermination (CareReview)
open AdultCareJudicialOversight (OfficeKey)
open AdultCareRemuneration
open KinshipAndParentage (Event)

private def caseRef : CaseRef := ⟨"XVII 39/29","Nele Busch",240⟩
private def judge := "Amtsgericht Elsterbrück Betreuungsabteilung"
private def agent := "Jan Noll"
private def estate : Area := .ordinary "Vermögensangelegenheiten"
private def care : CareReview := ⟨caseRef,judge,"Betreuung AB 613",.yes⟩

private def event (id who to item : String) (when : Tick) : CaseEvent :=
  ⟨caseRef.docket,caseRef.person,id,who,to,item,Event.known when,.yes⟩

private def order : CourtOrder :=
  ⟨{caseRef with asOf := 71},judge,"Bestellung AB 613",agent,
    event "A17" judge "Gerichtsakte" "Bestellung AB 613" 12,.yes,
    .ordinary (event "B18" judge agent "Bestellung AB 613" 17)⟩

private def office : Scope.Facts :=
  ⟨order,[⟨estate,.yes,.yes⟩],.yes,
    .ordinary ⟨{caseRef with asOf := 12},judge,order.reference,order.issued.eventId,some 54,.yes⟩,.yes⟩

private def voluntary : PaymentReview :=
  ⟨care,office,"Verwaltung des Hauses in der Ringstraße",.documented
    ⟨care.key,OfficeKey.of office,71,.volunteer,.yes⟩ .yes⟩

private def category (r : PaymentReview) (kind : Category) (when : Tick := 71) : PaymentReview :=
  {r with classification := .documented ⟨r.key.care,r.key.office,when,kind,.yes⟩ .yes}

private def quote : AwardProposal :=
  ⟨voluntary.key,"Antrag G71",140,17200,.yes,.no,.yes,.yes⟩
private def grant : Award :=
  ⟨voluntary.key,quote.reference,"Beschluss P99",17200,
    event "P99 Erlass" judge "Gerichtsakte" "Beschluss P99" 140,
    event "P99 Zugang" judge agent "Beschluss P99" 159,agent,.yes⟩

private def falseAt (g : Guard) : Bool := g.established false
private def openAt (g : Guard) : Bool := !g.established && !g.established false

set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

theorem only_the_specific_appointment_and_category_control_the_attached_regime :
    (voluntary.regime .volunteerBgb).established ∧
    ((category voluntary .independentProfessional).regime .professionalVbvg).established ∧
    falseAt ((category voluntary .independentProfessional).regime .volunteerBgb) ∧
    openAt ((category voluntary .independentProfessional 70).regime .professionalVbvg) ∧
    openAt (({voluntary with classification := .absentAfterReview}).regime .professionalVbvg) ∧
    falseAt (({voluntary with office.stillOperativeInThisCase := .no}).identified volunteerRegimeId) :=
  by decide

theorem a_well_founded_proposal_does_not_prove_the_award :
    (quote.mayGrant voluntary).established ∧
    ({quote with extentJustifiesPayment := .no, difficultyJustifiesPayment := .yes}.mayGrant voluntary).established ∧
    falseAt ({quote with residentNotIndigentForThisRemuneration := .no}.mayGrant voluntary) ∧
    falseAt (voluntary.awardEstablished quote .absentAfterReview) ∧
    (voluntary.noAwardForThisClaim quote .absentAfterReview).established ∧
    (voluntary.awardEstablished quote (.documented grant .yes)).established ∧
    falseAt (voluntary.awardEstablished quote (.documented {grant with amountCents := 15000} .yes)) :=
  by decide

#print axioms only_the_specific_appointment_and_category_control_the_attached_regime
#print axioms a_well_founded_proposal_does_not_prove_the_award

end GermanLegalLean.BGB.IndependentCarePayments
