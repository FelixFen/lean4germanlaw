import GermanLegalLean.Statutes.BGB.PartnershipLiquidationBasis

namespace GermanLegalLean.Verification.IndependentPartnershipLiquidationBasis

open GermanLegalLean GermanLegalLean.BGB PartnershipFormationAndSeat
open PartnershipDissolutionGrounds PartnershipLiquidationBasis
open PerformanceBreach (Occurrence)
open Obligations (Datum)

set_option maxRecDepth 17000
set_option maxHeartbeats 115000000

private def unresolved (g : Guard) : Bool := !g.established && !g.established false
private def disputed (g : Guard) : Bool := unresolved g && g.gaps.any (·.evidence == Evidence.disputed)
private def r : Ref := ⟨"Uferatelier-GbR","Bezeichneter Vertrag der Uferatelier-GbR R51"⟩
private def other : Ref := ⟨r.company,"Unabhängiger Gesellschaftsvertrag R91"⟩
private def e (identity : String) (marker : Tick) : Occurrence := ⟨identity,marker,.yes⟩
private def formed : Formation :=
  ⟨r,e "Juristisch bestätigte Gründung" 70,["Ina","Rana","Janosch"],"Betrieb einer gemeinsamen Grafikwerkstatt",350,.yes,.yes,.yes⟩
private def will : ActualWill := ⟨r,e "Gemeinsame tatsächliche Außenabsicht" 83,.yes,.unknown,.yes,.no,.unknown⟩
private def c : Company := ⟨formed,.found (some will),.found none⟩
private def event (identity : String) (atTime : Tick) : CompanyEvent := ⟨r,e identity atTime,.unknown⟩
private def dissolved : Resolution := ⟨event "Tatsächlich wirksam gewordener Auflösungsbeschluss" 130,"Beschluss L43",.yes⟩
private def p : Phase := ⟨.resolution dissolved,190,.yes,.unknown,.yes⟩
private def unafflicted (q : Phase) : CompanyInsolvency := .noApplicableProceeding q.key q.asOf .yes
private def normal (q : Phase) : WindingUp := ⟨q,unafflicted q,.unknown,.found none,.yes⟩
private def w := normal p
private def openLater : Opening :=
  ⟨event "Tatsächlicher Eröffnungsbeschluss über Gesellschaftsvermögen" 170,"Amtsgericht am Rechtssitz","V11 GbR-Verfahren",r,.yes⟩
private def confirmedOpening := {w with insolvency := .opened openLater .yes .unknown}
private def openingFromAnotherDebtor := {w with insolvency := .opened {openLater with debtor := other} .yes .unknown}
private def sharedOpening : Opening := {openLater with opened := event "Tatsächliche Eröffnung im bewerteten Zeitfenster" 190}
private def atTheMoment := {w with insolvency := .opened sharedOpening .yes .unknown}
private def primaryOpening : Phase := ⟨.opening openLater,170,.yes,.yes,.yes⟩
private def hardConflict := normal primaryOpening

theorem dissolution_and_actual_insolvency_are_distinct_and_one_positive_opening_displaces_liquidation_in_its_scope :
    (w.ordinaryLiquidation c).established ∧
    (confirmedOpening.ordinaryLiquidation c).established false ∧
    unresolved (openingFromAnotherDebtor.ordinaryLiquidation c) ∧
    unresolved (atTheMoment.ordinaryLiquidation c) ∧
    ({atTheMoment with insolvency := .opened sharedOpening .yes .yes}.ordinaryLiquidation c).established false ∧
    disputed (hardConflict.ordinaryLiquidation c) ∧
    ({hardConflict with insolvency := .unknown}.ordinaryLiquidation c).established false :=
  by decide +kernel

private def legalMembers : Company := {c with formation := {formed with founders := ["Polder GmbH","Raum GmbH"]}}
private def registered : Registration := ⟨r,.society,"Registergericht Wirkungsbezirk","GsR 481",
  e "Tatsächlich wirksame Eintragung" 100,.yes,.found 210,.yes,.yes,.unknown⟩
private def deleted : Deletion := ⟨event "Wirksamer Löschvorgang wegen Vermögenslosigkeit" 148,registered,
  registered.court,"Löschungsverfügung 118",.yes,.yes,.unknown,.unknown⟩
private def corporations : PartnerStructure := ⟨⟨r,148,[⟨"Polder GmbH",.legalEntity,.yes,.yes⟩,⟨"Raum GmbH",.legalEntity,.yes,.yes⟩],.yes⟩,[]⟩
private def deletedPhase : Phase := ⟨.deletion deleted corporations,190,.yes,.unknown,.yes⟩
private def laterCash : DiscoveredAsset := ⟨deletedPhase.key,"Nachträglich gefundenes verteilbares Kontoguthaben",
  e "Der konkrete Fund ist ausdrücklich belegt" 171,.yes,.yes,.unknown⟩
private def withCash : WindingUp := {normal deletedPhase with property := .discovered laterCash .unknown}
private def earlyCash := {laterCash with discovered := e "Bereits vor der Löschung gesehenes Guthaben" 141}
private def falseOwnership := {laterCash with belongsToThisDissolvedCompany := .no}

theorem only_distributable_and_later_discovered_property_can_support_liquidation_after_assetless_deletion :
    (withCash.ordinaryLiquidation legalMembers).established ∧
    ({withCash with property := .confirmedNone deletedPhase.key 190 .yes}.ordinaryLiquidation legalMembers).established false ∧
    unresolved ({withCash with property := .discovered falseOwnership .unknown}.ordinaryLiquidation legalMembers) ∧
    ({withCash with property := .discovered falseOwnership .yes}.ordinaryLiquidation legalMembers).established false ∧
    ({withCash with property := .discovered earlyCash .yes}.ordinaryLiquidation legalMembers).established false ∧
    unresolved ({withCash with property := .unknown}.ordinaryLiquidation legalMembers) :=
  by decide +kernel

private def creditorEvent : AdditionalGround :=
  ⟨event "Privatgläubigerkündigung löst die Gesellschaft tatsächlich auf" 134,"Konkrete Auflösungsklausel",
    .memberPrivateCreditorTermination "Ina" "Pia als kündigende Privatgläubigerin" .yes,.yes,.yes⟩
private def creditorPhase : Phase := ⟨.additional creditorEvent,190,.yes,.unknown,.yes⟩
private def titlePlan := "Andere Abwicklung durch konkrete Übertragung S44"
private def basePlan (q : Phase) : AlternativePlan :=
  ⟨q.key,titlePlan,e "Partner schließen wirksame Abwicklungsvereinbarung" 150,.yes,.unknown,.unknown,.unknown⟩
private def consent : SettlementConsent :=
  ⟨creditorPhase.key,titlePlan,"Pia als kündigende Privatgläubigerin",e "Pia stimmt der konkreten Abweichung zu" 161,.yes⟩
private def withPlan (q : Phase) (a : AlternativePlan) : WindingUp := {normal q with alternatives := .found (some a)}
private def privateCreditPlan := withPlan creditorPhase {basePlan creditorPhase with neededConsent := .creditor consent}
private def anotherLender := {consent with declaredBy := "Martin als fremder Kreditgeber"}
private def refused := {consent with legallyConsentedToThisSettlement := .no}

theorem approval_by_the_exact_terminating_creditor_controls_the_operative_alternative_way :
    (privateCreditPlan.otherForm c).established ∧
    (privateCreditPlan.ordinaryLiquidation c).established false ∧
    unresolved ((withPlan creditorPhase {basePlan creditorPhase with neededConsent := .creditor anotherLender}).otherForm c) ∧
    ((withPlan creditorPhase {basePlan creditorPhase with neededConsent := .creditor refused}).otherForm c).established false ∧
    ((withPlan creditorPhase {basePlan creditorPhase with neededConsent := .creditor refused}).ordinaryLiquidation c).established ∧
    ((withPlan p (basePlan p)).otherForm c).established :=
  by decide +kernel

private def privateOpening : AdditionalGround :=
  ⟨event "Persönliche Insolvenz der beteiligten Ina tatsächlich eröffnet" 138,"Auflösung wegen Privatinsolvenz",
  .memberInsolvency "Ina" .yes,.yes,.yes⟩
private def insolventPhase : Phase := ⟨.additional privateOpening,190,.yes,.unknown,.yes⟩
private def ownConsent : SettlementConsent := ⟨insolventPhase.key,titlePlan,"Ina",e "Ina handelt in Eigenverwaltung" 169,.yes⟩
private def selfRole : EstateAuthority := ⟨r,"Ina","Persönliches Verfahren 09",.selfAdministration,"Ina",
  privateOpening.event.occurrence,e "Bestellung erfolgt in Eigenverwaltung" 145,ownConsent.acted.name,ownConsent.acted.atTime,
  .yes,.yes,.unknown,.unknown⟩
private def privateInsoPlan := withPlan insolventPhase {basePlan insolventPhase with neededConsent := .selfAdministeredDebtor selfRole ownConsent}
private def foreignInsoRole := {selfRole with opened := e "Eröffnung eines anderen Insolvenzverfahrens" 138}
private def substitutionAct := e "Behördlich geprüfte Liquidationshandlung dieser Rolle" 190
private def inaAt := (show PartnershipLiquidationBasis.MemberAt from ⟨r,"Ina",190,.yes⟩)
private def adminRole : EstateAuthority := ⟨r,"Ina","Persönliches Verfahren 09",.administrator,"Justus",
  privateOpening.event.occurrence,e "Justus wurde rechtlich zum Verwalter bestellt" 145,substitutionAct.name,190,.yes,.yes,.unknown,.unknown⟩
private def substitute : AdministratorSubstitution := ⟨p.key,inaAt,adminRole,substitutionAct,.yes⟩
private def defaultRoles : ChapterReview := .statutory p.key .appointingMembers 190 .yes

theorem actor_specific_self_administration_and_later_administrator_substitution_require_the_particular_office :
    (privateInsoPlan.otherForm c).established ∧
    unresolved ((withPlan insolventPhase {basePlan insolventPhase with
      neededConsent := .selfAdministeredDebtor foreignInsoRole ownConsent}).otherForm c) ∧
    (substitute.actsInMembersPlace c w).established ∧
    unresolved ({substitute with appointment := {adminRole with member := "Rana"}}.actsInMembersPlace c w) ∧
    ({substitute with appointment := {adminRole with control := .selfAdministration}}.actsInMembersPlace c w).established false ∧
    (inaAt.calledByDefault c w defaultRoles).established :=
  by decide +kernel

private def inherited : JointHeirs := ⟨p.key,⟨r,"Rana",160,.yes⟩,e "Tatsächlicher Tod des betroffenen Mitglieds" 160,
  ["Eva","Dario"],.yes⟩
private def jointly : CommonAppointment := ⟨p.key,"Rana",["Dario","Eva"],"Candice",
  e "Gemeinsame wirksame Bestellung" 179,.yes,.unknown⟩

theorem one_representative_requires_the_separate_proof_of_participation_by_every_relevant_coheir :
    (inherited.mustAppoint c w).established ∧
    (jointly.effects inherited c w).established ∧
    ({jointly with personsActingTogether := ["Dario"]}.effects inherited c w).established false ∧
    ({inherited with heirs := ["Dario"]}.mustAppoint c w).established false ∧
    disputed ({jointly with made := e inherited.death.name 179}.effects inherited c w) :=
  by decide +kernel

private def unboundedVoting : VotingTerms := ⟨p.key,.appoint,190,"Wirksame generelle Mehrheitsklausel",.yes,.no,.unknown⟩
private def ordinaryVoting := {unboundedVoting with clauseOnlyConcernsOrdinaryDecisions := .yes}
private def officesVoting := {unboundedVoting with authorizesMajorityOnThisSpecificOfficeChange := .yes}
private def appoint : Selection :=
  ⟨p.key,"A37 Berufung der berufsfremden einzelzuständigen Liquidatorin", "Tanja",
   e "Tatsächlich ergangene Berufung Tanja" 170,.unanimousResolution .yes,.yes,.unknown⟩
private def majorityWeak := {appoint with basis := .majorityResolution {ordinaryVoting with atTime := 170} .yes}
private def majorityStrong := {appoint with basis := .majorityResolution {officesVoting with atTime := 170} .yes}

theorem a_concrete_appointment_and_the_independent_court_route_are_distinct_from_an_ordinary_vote_clause :
    (appoint.appoints w c).established ∧ (appoint.leavesCourtRouteAvailable w c).established ∧
    (majorityWeak.appoints w c).established false ∧
    (majorityStrong.appoints w c).established ∧
    (ordinaryVoting.doesNotCoverInDoubt w c .appoint).established ∧
    (officesVoting.doesNotCoverInDoubt w c .appoint).established false :=
  by decide +kernel

theorem an_expressly_inapplicable_generic_majority_clause_cannot_authorize_an_office_change :
    (unboundedVoting.doesNotCoverInDoubt w c .appoint).established ∧
    unresolved ({unboundedVoting with authorizesMajorityOnThisSpecificOfficeChange := .unknown}.doesNotCoverInDoubt w c .appoint) ∧
    disputed ({ordinaryVoting with authorizesMajorityOnThisSpecificOfficeChange := .yes}.doesNotCoverInDoubt w c .appoint) :=
  by decide +kernel

#print axioms dissolution_and_actual_insolvency_are_distinct_and_one_positive_opening_displaces_liquidation_in_its_scope
#print axioms only_distributable_and_later_discovered_property_can_support_liquidation_after_assetless_deletion
#print axioms approval_by_the_exact_terminating_creditor_controls_the_operative_alternative_way
#print axioms actor_specific_self_administration_and_later_administrator_substitution_require_the_particular_office
#print axioms one_representative_requires_the_separate_proof_of_participation_by_every_relevant_coheir
#print axioms a_concrete_appointment_and_the_independent_court_route_are_distinct_from_an_ordinary_vote_clause
#print axioms an_expressly_inapplicable_generic_majority_clause_cannot_authorize_an_office_change

end GermanLegalLean.Verification.IndependentPartnershipLiquidationBasis
