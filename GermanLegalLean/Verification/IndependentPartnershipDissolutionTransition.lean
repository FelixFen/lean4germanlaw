import GermanLegalLean.Statutes.BGB.PartnershipDissolutionTransition

namespace GermanLegalLean.Verification.IndependentPartnershipDissolutionTransition

open GermanLegalLean GermanLegalLean.BGB PartnershipFormationAndSeat
open PartnershipDissolutionGrounds PartnershipDissolutionTransition
open PerformanceBreach (Occurrence)
open Obligations (Datum)

set_option maxRecDepth 16000
set_option maxHeartbeats 95000000

private def unresolved (g : Guard) : Bool := !g.established && !g.established false
private def disputed (g : Guard) : Bool := unresolved g && g.gaps.any (·.evidence == Evidence.disputed)
private def ref : Ref := ⟨"Hainbrücke Gartenplanung-GbR","Wirksamer Fortführungs- und Auflösungsvertrag S8"⟩
private def e (label : String) (atTime : Tick) : Occurrence := ⟨label,atTime,.yes⟩
private def founded : Formation := ⟨ref,e "Rechtlich wirksame Gründung" 70,
  ["Paula","Lina","Ruben"],"Gemeinsame Gartenplanung und Auftragsbearbeitung",350,.yes,.yes,.yes⟩
private def will : ActualWill := ⟨ref,e "Gemeinsamer Außenwille" 84,.yes,.unknown,.yes,.no,.unknown⟩
private def company : Company := ⟨founded,.found (some will),.found none⟩
private def memberList : Members := ⟨ref,130,founded.founders,.yes⟩
private def death : AdditionalGround := ⟨⟨ref,e "Tatsächlich belegter Tod von Paula" 130,.unknown⟩,
  "Wirksame Auflösungsklausel gerade bei Paulas Tod",.death "Paula" .yes,.yes,.yes⟩
private def t : Transition := ⟨company,death,memberList,.yes⟩
private def heir : Heir := ⟨t.key,"Paula","Hannes als wirklicher Erbe",.yes⟩
private def message (recipient identifier : String) (atTime : Tick) : NoticeReceipt :=
  ⟨t.key,heir.legalHeirOrJointEstate,recipient,e identifier atTime,.yes,.yes,.unknown⟩
private def lina := message "Lina" "Tatsächlicher werthaltiger Zugang bei Lina" 143
private def ruben := message "Ruben" "Tatsächlicher werthaltiger Zugang bei Ruben" 148
private def strangerFoundOut := {ruben with sender := "Persönliche Nachbarin ohne Anzeigeauftrag"}
private def lateRuben := {ruben with withoutCulpableDelayInThisCase := .no}
private def records (xs : List NoticeReceipt) (complete : Evidence := .yes) : Datum NoticeRecord := .found ⟨xs,complete⟩

theorem obligation_exists_independently_of_proven_timely_legal_access_to_each_remaining_member :
    (heir.owesNotification t).established ∧
    (heir.notifiedEveryonePromptly t (records [lina,ruben])).established ∧
    (heir.notificationCompletion t (records [lina,ruben])) = some 148 ∧
    (heir.notifiedEveryonePromptly t (records [lina,strangerFoundOut])).established false ∧
    (heir.notifiedEveryonePromptly t (records [lina,lateRuben])).established false ∧
    unresolved (heir.notifiedEveryonePromptly t (records [lina] .unknown)) ∧
    ({heir with inheritedFrom := "Ruben"}.owesNotification t).established false :=
  by decide +kernel

private def groupMail := message "Lina" "Eine Nachricht in einem bestätigten gemeinsamen Empfangsvorgang" 148
private def theSameMailOtherActor := {groupMail with recipient := "Ruben"}
private def incongruentMail := {theSameMailOtherActor with access := e groupMail.access.name 150}

theorem same_mail_may_reach_both_partners_together_but_contradictory_time_data_is_disputed :
    (heir.notifiedEveryonePromptly t (records [groupMail,theSameMailOtherActor])).established ∧
    disputed (heir.notifiedEveryonePromptly t (records [groupMail,incongruentMail])) ∧
    disputed (heir.notifiedEveryonePromptly t (records [lina,ruben,{ruben with withoutCulpableDelayInThisCase := .no}])) :=
  by decide +kernel

private def action : PendingMeasure := ⟨t.key,"Schon begonnener Bewässerungsauftrag W28",
  e "Letzte noch nötige Frostsicherungsmaßnahme" 165,.companyAssets,.yes,.yes,.yes,.unknown⟩
private def window : Interim := ⟨t.key,action.business,.found (.able (e "Gemeinsame Fürsorge ist jetzt möglich" 188) .yes),.unknown,.unknown⟩
private def afterAbility := {action with review := e "Gewässersicherung erst am Folgetag" 189}
private def atAbility := {action with review := e "Belegte Schutzmaßnahme an derselben Marke" 188}

theorem provisional_continuation_depends_on_actual_ongoing_business_and_ends_when_joint_care_becomes_possible :
    (heir.owesContinuation t action window).established ∧
    (heir.owesContinuation t {action with inProgressAtTrigger := .no} window).established false ∧
    (heir.owesContinuation t {action with delayingThisMeasureEndangersTarget := .no} window).established false ∧
    (heir.owesContinuation t afterAbility window).established false ∧
    unresolved (heir.owesContinuation t atAbility window) ∧
    (heir.owesContinuation t atAbility {window with beforeAlternativeCareAtSharedTime := .yes}).established ∧
    unresolved (heir.owesContinuation t action {window with availability := .unknown}) :=
  by decide +kernel

private def authority (holder : String) (forThis : Capacity) : Grant :=
  ⟨t.key,holder,"Hier sachlich begrenzte Vertragsbefugnis für Bewässerungsauftrag W28",action.business,forThis,.yes,.yes⟩
private def justManage := authority "Paula" .management
private def canRepresent := authority "Paula" .representation

theorem transferred_internal_management_and_representation_are_separate_selected_powers :
    (heir.retainsPower t action window justManage .management).established ∧
    (heir.retainsPower t action window justManage .representation).established false ∧
    (heir.retainsPower t action window canRepresent .representation).established ∧
    unresolved (heir.retainsPower t action window {canRepresent with matchedIndividualScope := .unknown} .representation) ∧
    (heir.retainsPower t action window (authority "Lina" .representation) .representation).established false ∧
    (heir.retainsPower t afterAbility window canRepresent .representation).established false :=
  by decide +kernel

private def insolvency : Transition := {t with ground := {death with
  event := ⟨ref,e "Persönliches Insolvenzverfahren über Paula wirksam eröffnet" 130,.unknown⟩
  contractIdentifyingBindingClause := "Wirksame Auflösungsklausel für persönliche Insolvenz Paulas"
  cause := .memberInsolvency "Paula" .yes}}
private def insolventAction := {action with trigger := insolvency.key}
private def insolventWindow := {window with trigger := insolvency.key}
private def surviving : OtherPartner := ⟨"Ruben",.yes⟩
private def administrator : OtherPartner := ⟨"Ruth als Insolvenzverwalterin von Paula",.no⟩
private def affected : OtherPartner := ⟨"Paula",.yes⟩
private def independentGrant := {authority surviving.name .representation with trigger := insolvency.key}
private def claimedAdministratorGrant := {authority administrator.name .representation with trigger := insolvency.key}
private def affectedGrant := {authority affected.name .representation with trigger := insolvency.key}

theorem only_the_matching_surviving_partner_route_can_follow_the_personal_insolvency_trigger :
    (surviving.dutyAndAuthority insolvency .memberInsolvency insolventAction insolventWindow independentGrant .representation).established ∧
    (surviving.dutyAndAuthority insolvency .death insolventAction insolventWindow independentGrant .representation).established false ∧
    (administrator.dutyAndAuthority insolvency .memberInsolvency insolventAction insolventWindow claimedAdministratorGrant .representation).established false ∧
    (affected.dutyAndAuthority insolvency .memberInsolvency insolventAction insolventWindow affectedGrant .representation).established false ∧
    ({heir with trigger := insolvency.key}.owesNotification insolvency).established false :=
  by decide +kernel

private def statutoryManagement : StatutoryScope := ⟨t.key,surviving.name,action.business,.management,.yes⟩
private def noEarlierGrant := {authority surviving.name .representation with specificallyHeldAtTrigger := .no}

theorem death_and_member_insolvency_use_distinct_legal_scopes_for_the_partners_emergency_duty_and_entitlement :
    (surviving.owesContinuation t .death action window).established ∧
    (surviving.entitledToContinue t .death action window).established ∧
    unresolved (surviving.owesContinuation insolvency .memberInsolvency insolventAction insolventWindow) ∧
    unresolved (surviving.entitledToContinue insolvency .memberInsolvency insolventAction insolventWindow) ∧
    (surviving.owesContinuation insolvency .memberInsolvency insolventAction insolventWindow (some independentGrant)).established ∧
    (surviving.entitledToContinue insolvency .memberInsolvency insolventAction insolventWindow (some independentGrant)).established ∧
    (surviving.entitledToContinue insolvency .memberInsolvency insolventAction insolventWindow
      (some {independentGrant with holder := "Fremder Gesellschafter"})).established false ∧
    (surviving.dutyAndAuthority t .death action window noEarlierGrant .representation).established false ∧
    (surviving.mayExercise t .death action window .management (.statutory statutoryManagement)).established ∧
    (surviving.mayExercise t .death action window .representation (.statutory statutoryManagement)).established false ∧
    unresolved (surviving.mayExercise t .death action window .management
      (.statutory {statutoryManagement with theApplicableLegalRegimeProvidesThisPowerInTheExactCase := .unknown})) ∧
    (administrator.entitledToContinue insolvency .memberInsolvency insolventAction insolventWindow).established false ∧
    (surviving.entitledToContinue t .death afterAbility window).established false :=
  by decide +kernel

#print axioms death_and_member_insolvency_use_distinct_legal_scopes_for_the_partners_emergency_duty_and_entitlement

#print axioms obligation_exists_independently_of_proven_timely_legal_access_to_each_remaining_member
#print axioms same_mail_may_reach_both_partners_together_but_contradictory_time_data_is_disputed
#print axioms provisional_continuation_depends_on_actual_ongoing_business_and_ends_when_joint_care_becomes_possible
#print axioms transferred_internal_management_and_representation_are_separate_selected_powers
#print axioms only_the_matching_surviving_partner_route_can_follow_the_personal_insolvency_trigger

end GermanLegalLean.Verification.IndependentPartnershipDissolutionTransition
