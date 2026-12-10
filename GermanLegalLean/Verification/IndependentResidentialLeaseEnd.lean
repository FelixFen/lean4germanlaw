import GermanLegalLean.Statutes.BGB.ResidentialExtraordinaryTermination
import GermanLegalLean.Statutes.BGB.ResidentialLeaseReturnLimits

namespace GermanLegalLean.BGB.IndependentResidentialLeaseEnd

open AvoidanceGrounds (Moment)
open LeaseObligationsAndRentReduction (LeaseRef LeaseContext Handover)
open LeaseEnforcementAndDuration (LeaseParty)
open LeaseExtraordinaryTermination (GroundRef TerminationContext ImmediateNotice)
open LeaseTermEndAndRenewal (CivilOccurrence LeaseEnding)
open LeaseReturnAndSettlement (ReturnReview ReturnRef ReturnRecord CompensationReview FurtherLoss)
open PerformanceBreach (Occurrence)
open ResidentialTerminationForm (Notice ObjectionWarning)
open ResidentialExtraordinaryTermination ResidentialLeaseReturnLimits
open Std.Time

set_option maxHeartbeats 20000000
set_option maxRecDepth 16000

private def civil (y : Year.Offset) (m : Month.Ordinal) (d : Day.Ordinal) (second : Fin 86400 := 0) : Moment :=
  ⟨PlainDate.ofYearMonthDayClip y m d,second⟩
private def now (m : Month.Ordinal) (d : Day.Ordinal) : Moment := civil 2028 m d
private def tick (m : Moment) : Tick := m.tick?.getD 0
private def mark (m : Month.Ordinal) (d : Day.Ordinal) : Tick := tick (now m d)
private def cf (id : String) (point : Moment) : CivilOccurrence := ⟨⟨id,tick point,.yes⟩,point⟩
private def ev (id : String) (m : Month.Ordinal) (d : Day.Ordinal) : Occurrence := ⟨id,mark m d,.yes⟩
private def asOf := mark 10 7
private def key : LeaseRef := ⟨"Mietvertrag S19","Brauerstraße 81, Wohnung 2","Greta Okan","Miray Rau"⟩

private def signedAt (date : Moment) : LeaseContext :=
  let formed := tick date
  ⟨key,⟨"Mietvertrag S19 geschlossen",formed,.yes⟩,⟨formed,none,asOf,.yes⟩,asOf,.residential,.yes,.yes,.yes⟩
private def residence := signedAt (civil 2013 5 1)
private def formed := residence.formation.atTime

private def signed : Form.Facts := {declarations := .single {actualDocument := .yes,handwrittenNameSignature := .yes}}
private def emailOnly : Form.Facts := {
  declarations := .single {
    actualDocument := .no,actualElectronicDocument := .yes,ownQualifiedSignature := .no,
    certifiedQualifiedSignature := .no,certifiedHandwrittenElectronicSignature := .no,certifiedHandwrittenElectronicMark := .no }
  electronicReplacementExcluded := .no, jointNotarialRecording := .no, recordedOffer := .no, judicialSettlement := .no
}
private def writing : Notice :=
  ⟨key,formed,ev "Kündigung S19-K5" 5 17,key.landlord,key.tenant,.yes,.yes,signed⟩
private def housing : ResidentialLeaseScope.Review :=
  ⟨residence,writing.made.atTime,⟨none,.yes⟩,⟨none,.yes⟩,⟨none,.yes⟩,⟨none,.yes⟩⟩
private def advice : ObjectionWarning :=
  let e := ev "Hinweis H34" 5 19
  ⟨key,formed,writing.made.name,e,
    some (.assessed ⟨e.name,key.tenant,⟨e.atTime,mark 5 21,.yes,.yes⟩,.yes⟩),
    .yes,.yes,.yes,.yes,some (mark 5 21),.yes⟩

theorem writing_and_reasoned_warning_follow_separate_guards :
    (writing.meetsWrittenForm residence asOf).established ∧
    ({writing with form := emailOnly}.meetsWrittenForm residence asOf).established false ∧
    (advice.timelyAndComplete writing housing asOf .yes).established ∧
    ({advice with explainsApplicableDeadline := .no}.timelyAndComplete writing housing asOf .yes).established false ∧
    ({advice with lastTimelyReceiptAt := some (mark 5 20)}.timelyAndComplete writing housing asOf .yes).established false ∧
    ({advice with access := none}.timelyAndComplete writing housing asOf .yes).established = false := by decide

theorem warning_with_contradictory_dispatch_dates_is_open :
    let conflict := {advice with access := some (.assessed
      ⟨advice.declaration.name,key.tenant,⟨mark 5 20,mark 5 21,.yes,.yes⟩,.yes⟩)}
    let tested := conflict.timelyAndComplete writing housing asOf .yes
    tested.established = false ∧ tested.established false = false := by decide

private def context (l : LeaseContext) : TerminationContext :=
  ⟨l,⟨key,l.formation.atTime,"Kautionsrückstand K77",key.thing,mark 5 20⟩,.landlord,mark 5 20,asOf,.yes⟩
private def current := context residence
private def securityId : LeaseSecurity.SecurityRef := ⟨key,"Kaution K77"⟩
private def security (c : TerminationContext) : SecurityArrears := {
  ref := c.reason
  security := ⟨securityId,.money,.yes⟩
  monthlyRent := ⟨securityId,c.decisionAt,.found 102500,.found (.separatelyDeclared 17500),.yes⟩
  enforceablePrincipal := ⟨securityId,c.decisionAt,.found 255000,.yes⟩
  amountOverdueCents := .found 170000
  amountsDueAndInDefaultForThisSecurity := .yes
  isInitialSecurityObligation := .yes
}
private def arrearsNotice (c : TerminationContext) : ArrearsNotice :=
  ⟨⟨c.reason,.landlord,key.tenant,ev "Kündigung K77" 5 17,ev "Kündigung K77 zugestellt" 5 20,.yes,.yes,.yes⟩,
    .securityFacts (security c) .yes⟩
private def notice := arrearsNotice current
private def paidAt (point : Moment) : Settlement :=
  ⟨current.reason,notice.declaration.sent.name,key.landlord,cf "Kaution vollständig gezahlt" point,.payment .yes,.security .yes⟩
private def grace (paid : Moment) : GraceReview :=
  ⟨paidAt paid,.pending current.reason notice.declaration.sent.name "Räumung S19" (cf "Räumungsklage rechtshängig" (now 6 7)) .yes
    (.unadjusted .yes),now 5 20,[],.yes,.unknown⟩

theorem security_amount_net_rent_cap_and_2013_transition_are_distinct :
    let old := context (signedAt (civil 2013 4 30 86399))
    let unsupported := {security current with amountOverdueCents := .found 169999}
    let ineffective := {security current with amountsDueAndInDefaultForThisSecurity := .no}
    ((security current).threshold current).established ∧
    ((security old).threshold old).established false ∧ (unsupported.threshold current).established false ∧
    (ineffective.threshold current).established false ∧
    ((security current).findings current).all (·.supported) := by decide

theorem prior_satisfaction_and_two_calendar_month_cure_distinguish_timing_and_coverage :
    let finalTick := civil 2028 8 7 86399
    let unrelated := {grace finalTick with settlement := {paidAt finalTick with coverage := .rent .yes .yes}}
    ((paidAt (now 5 19)).paidBeforeSecurityNotice notice current).established ∧
    ((paidAt (now 5 21)).paidBeforeSecurityNotice notice current).established false ∧
    ((grace finalTick).undone notice current).established ∧
    ((grace (now 8 8)).undone notice current).established false ∧
    (unrelated.undone notice current).established false := by decide

theorem notice_and_security_grace_exclude_a_known_prior_independent_end :
    let alreadyEnded := {residence with period := {residence.period with endsBefore := some (mark 5 16)}}
    let considered := context alreadyEnded
    ((arrearsNotice considered).initiallyOperative considered).established false ∧
    ((grace (now 8 7)).undone (arrearsNotice considered) considered).established false := by decide

private def ending : LeaseEnding :=
  ⟨⟨key,formed,"Beendigung S19-E7"⟩,cf "Wirksames Mietende wegen Ablauf vereinbarter Mietzeit" (now 2 1),
    "Ablauf der rechtlich vereinbarten Mietzeit",.yes,.yes⟩
private def returned : ReturnReview :=
  ⟨residence,ending,⟨ending.ref,"Rückgabepflicht S19","Wohnung samt Schlüssel"⟩,asOf,.yes⟩
private def actualReturn : LeaseReturnAndSettlement.ReturnPerformance :=
  ⟨returned.ref,key.tenant,key.landlord,ev "Wohnung zurückgegeben" 4 20,.yes,.yes,.yes⟩
private def dossier : ReturnRecord := ⟨returned.ref,asOf,⟨some actualReturn,.yes⟩⟩
private def compensation (p : DamagePeriod) : CompensationReview :=
  ⟨dossier,⟨returned.ref,⟨mark 2 1,some (mark 4 20),asOf,.yes⟩,p.firstOutside - 1,.yes,.yes,.yes⟩,none,none⟩
private def retention : RetentionReview :=
  ⟨returned.ref,"Reparaturforderung R6",key.tenant,key.landlord,ev "Miray erklärt Zurückbehaltung" 2 3,.yes⟩

theorem retention_cannot_be_asserted_against_this_return_claim :
    (retention.excluded returned dossier).established ∧
    ({retention with isRightOfRetentionAgainstThisReturnClaim := .no}.excluded returned dossier).established false ∧
    ({retention with assertion := ev "Erklärung nach Rückgabe" 4 24}.excluded returned dossier).established false := by decide

private def protectedUntil := cf "Erste nicht geschützte Zeitmarke ab Fristende" (now 3 29)
private def protection : JudicialEvictionPeriod :=
  ⟨returned.ref,"Vollstreckungsakte R4",ev "Räumungsfrist nach vollstreckbarem Vergleich gewährt" 2 12,
    .section794a,protectedUntil,.yes⟩
private def loss (start stop manifest : Tick) (limit : JudicialEvictionPeriod := protection) : ResidentialDamage :=
  let claim : FurtherLoss := ⟨returned.ref,"Weitere Kosten P4",⟨"Weiterer Schaden tatsächlich entstanden",manifest,.yes⟩,
    .yes,.yes,.assessed .yes⟩
  ⟨claim,⟨start,stop⟩,.found 33800,.yes,.found 35000,.no,.yes,⟨some limit,.yes⟩⟩

theorem consequential_loss_depends_on_claimed_span_and_actual_nonreturn :
    let prior := loss (mark 1 21) (mark 1 31) (mark 1 22)
    let inside := loss (mark 3 28) (mark 3 29) (mark 3 28)
    let across := loss (mark 3 28) (mark 3 30) (mark 3 28)
    let later := loss (mark 4 5) (mark 4 10) (mark 4 6)
    let returnedAlready := loss (mark 4 21) (mark 4 25) (mark 4 22)
    (prior.recoverable returned (compensation prior.lossPeriod)).established false ∧
    (inside.protectedByEvictionPeriod returned).established ∧
    (inside.recoverable returned (compensation inside.lossPeriod)).established false ∧
    !(across.recoverable returned (compensation across.lossPeriod)).established ∧
    !(across.recoverable returned (compensation across.lossPeriod)).established false ∧
    (later.recoverable returned (compensation later.lossPeriod)).established ∧
    (returnedAlready.recoverable returned (compensation returnedAlready.lossPeriod)).established false := by decide

theorem tenant_termination_removes_special_equity_limit_but_not_eviction_protection :
    let byTenant := {returned with ending := {ending with identifiedLegalReason := "Fristgerechte Mieterkündigung"}}
    let exact := loss (mark 4 5) (mark 4 10) (mark 4 6)
    let outside := {exact with
      tenantResponsibleForNonreturn := .no
      equityAllowsCents := .unknown
      causedByTenantTerminationOfThisLease := .yes}
    let inPeriod := {outside with lossPeriod := ⟨mark 3 28,mark 3 29⟩}
    (outside.tenantNoticeException).established ∧
    (outside.recoverable byTenant (compensation outside.lossPeriod)).established ∧
    (inPeriod.recoverable byTenant (compensation inPeriod.lossPeriod)).established false := by decide

theorem refuted_eviction_period_end_leaves_damage_assessment_open :
    let falseEnd := {protection with firstExcluded := {protectedUntil with event := {protectedUntil.event with established := .no}}}
    let early := loss (mark 3 28) (mark 3 29) (mark 3 28) falseEnd
    let later := loss (mark 3 29) (mark 3 31) (mark 3 29) falseEnd
    let before := early.protectedByEvictionPeriod returned
    let after := later.recoverable returned (compensation later.lossPeriod)
    before.established = false ∧ before.established false = false ∧
    after.established = false ∧ after.established false = false := by decide

private def contractClause : Clause := ⟨key,formed,⟨"Vertragsklausel F95",formed,.yes⟩,.yes⟩
private def handover : Handover := ⟨key,key.thing,ev "Tatsächliche Wohnungsschlüsselübergabe" 1 15,.yes⟩
private def rescission : RescissionReview := ⟨contractClause,handover,key.landlord,ev "Vermieter beruft sich auf Rücktritt" 1 18,.yes⟩
private def condition : ResolutoryReview :=
  ⟨contractClause,key.landlord,ev "Vermieter beruft sich auf auflösende Bedingung" 1 18,.yes,.yes⟩

theorem agreed_rescission_depends_on_handover_and_resolutory_condition_on_tenant_disadvantage :
    (rescission.barred residence asOf).established ∧
    ({rescission with reliance := ev "Rücktritt vor Überlassung" 1 12}.barred residence asOf).established false ∧
    (condition.barred residence asOf).established ∧
    ({condition with adverseToTenant := .no}.barred residence asOf).established false ∧
    ({condition with raisedBy := key.tenant}.barred residence asOf).established false := by decide

#print axioms writing_and_reasoned_warning_follow_separate_guards
#print axioms warning_with_contradictory_dispatch_dates_is_open
#print axioms security_amount_net_rent_cap_and_2013_transition_are_distinct
#print axioms prior_satisfaction_and_two_calendar_month_cure_distinguish_timing_and_coverage
#print axioms notice_and_security_grace_exclude_a_known_prior_independent_end
#print axioms retention_cannot_be_asserted_against_this_return_claim
#print axioms consequential_loss_depends_on_claimed_span_and_actual_nonreturn
#print axioms tenant_termination_removes_special_equity_limit_but_not_eviction_protection
#print axioms refuted_eviction_period_end_leaves_damage_assessment_open
#print axioms agreed_rescission_depends_on_handover_and_resolutory_condition_on_tenant_disadvantage

end GermanLegalLean.BGB.IndependentResidentialLeaseEnd
