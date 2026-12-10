import GermanLegalLean.Statutes.BGB.InheritanceContractCancellation
import GermanLegalLean.Statutes.BGB.InheritanceContractWithdrawal

namespace GermanLegalLean.Verification.IndependentInheritanceCancellationAndWithdrawal

open GermanLegalLean GermanLegalLean.BGB
open InheritanceContractFormation (Contract Party Review NotarialAppearance NotarialRecord)
open InheritanceContractDispositions (ReviewedContract Disposition)
open InheritanceContractChallenge.Examples (syntheticAttempt)
open TestamentaryDesignations (Will)
open TestamentaryDesignations.Execution (Facts)
open InheritanceAcceptance (Observed)
open JointTestamentForms (JointInstrument)
open PerformanceBreach (Occurrence)
open InheritanceContractCancellation InheritanceContractWithdrawal

private def unresolved (g : Guard) : Bool := !g.established && !g.established false
private def contested (g : Guard) : Bool := g.gaps.any (·.evidence == .disputed)
private def occurrence (id : String) (time : Tick) : Occurrence := ⟨id,time,.yes⟩
private def initial := (syntheticAttempt 200 240 246 1000).matter
private def original : Contract := {initial.agreement.document with second.role := .counterpartyOnly}
private def agreement : ReviewedContract := .legallyAssessed original .yes
private def originalClause : InheritanceContractDispositions.Disposition := {initial.disposition with clause := "Vertragsvermächtnis Hofladen V63"}
private def document (id person : String) (time : Tick) : Will :=
  ⟨⟨original.caseId,"Unabhängige Fallakte H11",original.asOf,.yes⟩,id,person,Observed.at time⟩

private def after : Tick := 430
private def current (p : Party) : Party := {p with actorCapacity.atConclusion := after}
private def through (p : Party) (agent : String) : Party :=
  {p with
    contribution := .represented agent .yes
    actorCapacity := ⟨agent,after,p.actorCapacity.findings,.yes⟩
    separatelyCheckedPrincipalCapacity := some (current p).actorCapacity}
private def replacementBook (first second : Party) : Review :=
  let c : Contract := ⟨"Aufhebungsvertrag H17", original.caseId,first,second,
    occurrence "Notarieller Aufhebungsvertrag H18" after,original.asOf,.yes,.yes⟩
  let arrival (p : Party) (id : String) : NotarialAppearance := ⟨p.person,p.contribution.appearing,
    "Dieselbe notarielle Sitzung H19",occurrence id after,.no,.no,.direct .yes⟩
  let record : NotarialRecord := ⟨c.id,"Dieselbe notarielle Sitzung H19","Notar Hafen","Urkunde H21",
    arrival first "Persönlicher notarieller Beitrag H22",arrival second "Weiterer beurkundeter Beitrag H23",.yes⟩
  ⟨c,some record,none,.yes⟩
private def cancelled : RescissionAgreement := ⟨agreement,replacementBook (current original.first) (current original.second),
  .oneDisposition originalClause .yes,.lives original.first.person after .yes,.lives original.second.person after .yes,.yes⟩
private def agentOfCounterparty := {cancelled with newAgreement := replacementBook (current original.first) (through original.second "Konkrete Vertreterin der anderen Vertragspartei")}
private def agentOfTestator := {cancelled with newAgreement := replacementBook (through original.first "Ungeeignete Vertreterin des Erblassers") (current original.second)}

private def testamentary : TestamentaryCancellation := ⟨agreement,originalClause,
  document "Aufhebung letztwillig H30" original.first.person 525,"Konkrete Aufhebung H31",.yes,.yes⟩
private def approved : Consent := ⟨original.id,originalClause.clause,testamentary.newWill.id,original.second.person,
  occurrence "Beurkundung der genauen Zustimmung H34" 565,{jointNotarialRecording := .yes,judicialSettlement := .no},.yes,.yes,.unknown⟩
private def laterAttempt : ConsentWithdrawal :=
  ⟨approved.given.name,approved.actor,occurrence "Späterer Widerrufsversuch H35" 610,.yes⟩
private def testamentarian (p : String) (time : Tick) : Facts :=
  ⟨document "Späteres gemeinschaftliches Aufhebungstestament H37" p time,.yes,.personal p .yes⟩
private def joint : JointInstrument := ⟨testamentarian original.second.person 580,testamentarian original.first.person 640,
  "Dieselbe eingetragene Partnerschaft H38",.registeredPartners .yes,.yes⟩
private def jointCancellation : JointCancellation := ⟨agreement,.registeredLifePartners .yes,joint,
  "Gemeinschaftliche Aufhebungsanordnung H39",.yes,.separatelyAssessed joint.subject .yes⟩

private def right : RightCase := ⟨agreement,.first,.singleDisposition originalClause,550,.yes⟩
private def basis : Ground := .retained ⟨original.id,"Ausdrücklicher, genau einschlägiger Vorbehalt V65",.yes⟩
private def issue := occurrence "Persönliche beurkundete Abgabe V67" 510
private def notice : PersonalNotice := ⟨original.first.person,issue,.yes,.yes,.yes,
  {jointNotarialRecording := .yes,judicialSettlement := .no},.yes,
  .separatelyExamined issue.name original.second.person (occurrence "Tatsächlicher Zugang V68" 550) .yes,.yes⟩
private def duty : LifetimeObligation := ⟨originalClause.clause,"Zugeordnete Vermächtnisnehmerin",original.first.person,
  "Gesonderter Unterhaltsvertrag V69",occurrence "Aufhebungsvertrag des Unterhalts V70" 405,.yes,.yes,.yes,.yes,.yes⟩
private def wrongful : Misconduct := ⟨originalClause.clause,"Zugeordnete Vermächtnisnehmerin", "Erhebliche Verfehlung V72",
  occurrence "Ermittelte Verfehlung V73" 510,.outside .yes,.attacksLife,.yes,.yes⟩
private def willRight : RightCase := {right with appliesAt := 815}
private def withWill : WithdrawalByWill := ⟨original.second.person,occurrence "Tod des anderen Vertragschließenden V74" 700,
  document "Persönliches spätes Aufhebungstestament V75" original.first.person 815,"Letztwillige Aufhebung V76",.yes,.yes,
  some ⟨originalClause.clause,wrongful.cause,"Betroffene Person V79",.yes,.yes,.unknown⟩,some "Konkretes Vermächtnis V80"⟩
private def comparison : InheritanceContractPriority.Comparison :=
  ⟨⟨agreement,originalClause,"Zugeordnete Vermächtnisnehmerin","Konkreter Nachlass","Konkretes Vermächtnis V80",.yes⟩,
   ⟨withWill.testament,"Bezeichnete widersprechende Klausel V81",withWill.act,.testament .yes,
    "Konkreter Nachlass","Konkretes Vermächtnis V80",none,.yes⟩,.legallyAssessed .yes⟩
private def boundComparison (w : WithdrawalByWill) (r : RightCase) (g : Ground)
    (p : InheritanceContractPriority.Comparison) : InheritanceContractPriority.LaterReview :=
  ⟨p,.documented (w.forPriority r g p),.excludedAfterReview,none⟩

set_option maxRecDepth 25000
set_option maxHeartbeats 82000000

theorem agreement_attributed_to_same_parties_and_personal_only_for_testator :
    (cancelled.satisfies).established ∧ (agentOfCounterparty.satisfies).established ∧
    (agentOfTestator.satisfies).established false ∧
    ( {cancelled with newAgreement := replacementBook (current original.second) (current original.first)}.satisfies).established ∧
    ( {cancelled with secondLife := .death original.second.person (occurrence "Anderer Teil vor Aufhebungsvertrag verstorben" 380)}.satisfies).established false ∧
    unresolved ({cancelled with secondLife := .death original.second.person (occurrence "Andere Partei stirbt innerhalb derselben Zeitmarke" after)}.satisfies) := by decide +kernel

theorem distinct_times_reusing_one_death_identifier_are_disputed_for_both_parties :
    let contradictory := {cancelled with
      firstLife := .death original.first.person (occurrence "Geteilte Todeskennung H25" 711)
      secondLife := .death original.second.person (occurrence "Geteilte Todeskennung H25" 813)}
    unresolved contradictory.satisfies ∧ contested contradictory.bothLive := by decide +kernel

theorem testamentary_revocation_uses_formal_consent_for_the_exact_clause_and_the_same_person :
    (testamentary.effect (some approved)).established ∧
    (laterAttempt.barred approved testamentary).established ∧
    (testamentary.effect (some {approved with coveredClause := "Ähnliche aber andere Vertragsklausel"})).established false ∧
    (testamentary.effect (some {approved with actor := "Vermächtnisnehmerin"})).established false ∧
    (testamentary.effect (some {approved with form.jointNotarialRecording := .no})).established false ∧
    ( {testamentary with disposition.kind := .heirAppointment}.effect (some approved)).established false ∧
    ( {testamentary with disposition.kind := .choiceOfSuccessionLaw}.effect (some approved)).established ∧
    unresolved (testamentary.effect none) := by decide +kernel

theorem same_registered_partners_and_two_later_contributions_are_required :
    (jointCancellation.applies).established ∧
    ( {jointCancellation with originalRelationship := .other}.applies).established false ∧
    ( {jointCancellation with will.second := testamentarian "Vertraglich unbeteiligte Person" 640}.applies).established false ∧
    ( {jointCancellation with will.second := testamentarian original.first.person 195}.applies).established false ∧
    ( {jointCancellation with withdrawsThisSameContract := .no}.applies).established false := by decide +kernel

theorem legal_bases_and_exercise_are_distinct :
    (basis.permits right).established ∧ (duty.permits right).established ∧
    ( {duty with legallyEndedByThisOccurrence := .no}.permits right).established false ∧
    ( {duty with testatorAliveWhenAbolished := .no}.permits right).established false ∧
    (notice.effective right basis).established ∧
    ( {notice with access := .separatelyExamined issue.name "Bedachte ohne Vertragsbeteiligung" (occurrence "Zugang bei fremder Person" 550) .yes}.effective right basis).established false ∧
    ( {notice with personallyDeclared := .no}.effective right basis).established false ∧
    ( {notice with notarization.jointNotarialRecording := .no}.effective right basis).established false := by decide +kernel

theorem reused_formation_identifier_is_disputed_for_abolition_of_the_lifetime_obligation :
    let aliasedDuty := {duty with abolished.name := original.concluded.name}
    unresolved (aliasedDuty.permits right) ∧ contested (aliasedDuty.permits right) := by decide +kernel

theorem reused_formation_identifier_is_disputed_for_later_legal_access :
    let aliasedNotice := {notice with access := .separatelyExamined issue.name original.second.person (occurrence original.concluded.name 550) .yes}
    unresolved (aliasedNotice.effective right basis) ∧ contested (aliasedNotice.correctlyReceived right) := by decide +kernel

theorem subsequent_testament_requires_immediately_relevant_grounds_after_death_and_exact_extent :
    let g : Ground := .misconduct wrongful
    let otherExtent := {comparison with
      right.extent := "Anderer Ausschnitt derselben Klausel"
      other.extentToCompare := "Anderer Ausschnitt derselben Klausel"}
    (withWill.effective willRight g).established ∧
    ( {withWill with otherDeath.atTime := 850}.effective willRight g).established false ∧
    unresolved ({withWill with reason := none}.effective willRight g) ∧
    ( (boundComparison withWill willRight g comparison).withdrawalException).established ∧
    !( (boundComparison withWill willRight g otherExtent).withdrawalException).established := by decide +kernel

theorem a_misconduct_and_an_independent_death_with_one_identifier_leave_the_2297_exception_disputed :
    let aliased := {withWill with otherDeath.name := wrongful.act.name}
    let g : Ground := .misconduct wrongful
    unresolved (aliased.effective willRight g) ∧
    contested (aliased.effective willRight g) ∧
    unresolved (boundComparison aliased willRight g comparison).withdrawalException := by decide +kernel

#print axioms agreement_attributed_to_same_parties_and_personal_only_for_testator
#print axioms distinct_times_reusing_one_death_identifier_are_disputed_for_both_parties
#print axioms testamentary_revocation_uses_formal_consent_for_the_exact_clause_and_the_same_person
#print axioms same_registered_partners_and_two_later_contributions_are_required
#print axioms legal_bases_and_exercise_are_distinct
#print axioms reused_formation_identifier_is_disputed_for_abolition_of_the_lifetime_obligation
#print axioms reused_formation_identifier_is_disputed_for_later_legal_access
#print axioms subsequent_testament_requires_immediately_relevant_grounds_after_death_and_exact_extent
#print axioms a_misconduct_and_an_independent_death_with_one_identifier_leave_the_2297_exception_disputed

end GermanLegalLean.Verification.IndependentInheritanceCancellationAndWithdrawal
