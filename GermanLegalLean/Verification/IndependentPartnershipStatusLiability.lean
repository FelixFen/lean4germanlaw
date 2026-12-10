import GermanLegalLean.Statutes.BGB.PartnershipStatusChangeLiability

namespace GermanLegalLean.Verification.IndependentPartnershipStatusLiability

open GermanLegalLean GermanLegalLean.BGB PartnershipFormationAndSeat PartnershipRegistration PartnershipStatusChange
open PartnershipStatusChangeLiability
open PerformanceBreach (Occurrence)
open Obligations (Datum)

set_option maxRecDepth 16500
set_option maxHeartbeats 95000000

private def unresolved (g : Guard) : Bool := !g.established && !g.established false
private def disputed (g : Guard) : Bool := unresolved g && g.gaps.any (·.evidence == Evidence.disputed)
private def r : Ref := ⟨"Deichspeicher-GbR G218", "Wirksam gewordener Gesellschaftsvertrag 751"⟩
private def e (name : String) (atTime : Tick) : Occurrence := ⟨name,atTime,.yes⟩
private def foundation : Formation :=
  ⟨r,e "Gesellschaft nachweislich ab diesem Datum errichtet" 90,["Otto","Erla"],"Gemeinsame Lagerhalle",460,.yes,.yes,.yes⟩
private def will : ActualWill := ⟨r,e "Erfasste Rechtsverkehrsteilnahme" 110,.yes,.unknown,.yes,.no,.unknown⟩
private def c : Company := ⟨foundation,.found (some will),.found none⟩
private def src : Office := ⟨.society,"Gesellschaftsregister Zentralgericht Süd"⟩
private def dst : Office := ⟨.commercial,"Handelsregister Zentralgericht Nord"⟩
private def receipt : Occurrence := e "Rechtswirksamer Eingang im Gesellschaftsregister" 155
private def old : Registration :=
  ⟨r,.society,src.court,"GsR 218",e "Wirksame GsR-Eintragung" 131,.yes,.found 460,.yes,.yes,.unknown⟩
private def request : Filing := ⟨r,"Identischer Statuswechsel zur KG",src.court,155,.found (some receipt)⟩
private def matter : Matter := ⟨c,request,old,.civil,dst,.limitedCommercial,.yes,.yes,.unknown,.unknown,.unknown,.unknown⟩
private def stage (whereAt : Office) (name : String) (timeAt : Tick) : Stage := ⟨matter.key,whereAt,e name timeAt,.yes⟩
private def mark : Marker := ⟨stage src "Tatsächlich eingetragene Fortsetzung als KG" 170,.limitedCommercial,.unknown,.unknown,.unknown⟩
private def handover : Handover :=
  ⟨stage src "Tatsächliche vorherige Aktenabgabe" 189,mark.stage.act.name,dst,.yes,.yes,.unknown⟩
private def newReg : Registration :=
  ⟨r,.commercial,dst.court,"HRA 477",e "Tatsächliche Eintragung der fortgesetzten Gesellschaft als KG" 222,.yes,.found 460,.yes,.yes,.unknown⟩
private def newEntry : NewEntry := ⟨matter.key,newReg,.limitedCommercial,.unknown,.found none,.yes,.unknown,.unknown⟩
private def procedure : Procedure := ⟨matter,.found (some mark),.found (some handover),.found (some newEntry),.found none,.found none,.unknown⟩
private def person : PersonKey := ⟨matter.key,"Erla"⟩
private def change : MembershipChange := ⟨person,e "Rechtliche Umstellung von Erla zur Kommanditistin" 218,.yes,.yes,.yes⟩
private def row : PartnerEntry := ⟨person,stage dst "Tatsächliche Eintragung Erla als Kommanditistin" 230,newReg.number,.yes,.unknown,.unknown⟩
private def partner : PartnerReview := ⟨procedure,change,row⟩
private def claim : ClaimKey := ⟨person,"Gläubiger Till","Werklohnforderung aus Vertrag W6"⟩
private def debt : Debt := ⟨claim,e "Begründung der konkret geschuldeten Verbindlichkeit" 200,.ordinary,.yes,.unknown,
  .personallyLiableWithoutSeparatePublication .yes⟩
private def become : Clock := ⟨claim,row.stage.act.name,230,422,422,[],.yes,.yes⟩
private def written : Preservation := ⟨claim,.writtenAcknowledgment,e "Rechtlich wirksames schriftliches Anerkenntnis" 270,.yes⟩
private def legallyDue : DueDate := ⟨claim,270,.yes⟩
private def terms : DeadlineReview := ⟨.found none,.found legallyDue,.found become,[written],.found ⟨claim,460,.yes⟩⟩
private def manages : Management := ⟨person,e "Schlüssig belegte Tätigkeit im gesellschafterbeteiligten Unternehmen" 299,
  .withinMemberEnterprise ⟨"Lagertechnik GmbH","Rechtsidentität M5"⟩ .yes,.yes⟩
private def performance : LimitedExposure :=
  ⟨claim,row.stage.act.name,460,⟨100000,"EUR"⟩,⟨80000,"EUR"⟩,⟨42000,"EUR"⟩,.yes,.yes,.yes⟩
private def assessed : Assessment := ⟨partner,debt,terms,.found (some manages),.found (some performance)⟩
private def lateDebt := {debt with created := e "Erst nach Registereintrag rechtlich begründete Verbindlichkeit" 241}
private def byEntryOrderUnknown := {debt with created := e "Gesonderte Schuldbegründung zum geteilten Marker" 230}
private def afterChangeBeforeRegistration := {debt with
  created := e "Schuld in der Phase der noch nicht publizierten Haftungsänderung" 225
  priorPersonalLiability := .limitedRoleNotYetOpposableUnderSection15Hgb .yes}

theorem old_debts_are_separated_at_the_named_partners_registration_and_the_limited_role_is_independent :
    partner.memberCurrentlyRecorded.established ∧
    assessed.applicable.established ∧
    assessed.continuingPriorLiability.established ∧
    assessed.includesManagement.established ∧
    ({assessed with debt := lateDebt}.applicable).established false ∧
    ({assessed with debt := lateDebt}.independentLimitedRole).established ∧
    unresolved ({assessed with debt := byEntryOrderUnknown}.applicable) ∧
    ({assessed with debt := {byEntryOrderUnknown with existedByPartnerEntryAtSharedTime := .yes}}.applicable).established ∧
    ({assessed with debt := afterChangeBeforeRegistration}.applicable).established ∧
    (assessed.liabilityCap.map (·.units)) = some 20000 :=
  by decide +kernel

private def onLastLegalDay := {terms with dueDate := .found {legallyDue with dueAt := 421}}
private def nextDay := {terms with dueDate := .found {legallyDue with dueAt := 422}}
private def tooLatePreservation := {terms with protection := [{written with act := e "Erstes Anerkenntnis nach Fristablauf" 422}]}
private def unspecificClosedHistory := {tooLatePreservation with history := .unknown}
private def incorrectlyTypedOfficialDecision := {terms with protection := [{written with kind := .publicAssessment}]}
private def lowerActualDue := {terms with dueDate := .found {legallyDue with dueAt := 193}}

theorem legal_endpoints_preserving_acts_and_public_law_require_their_own_proved_relationship :
    ({assessed with period := onLastLegalDay}.continuingPriorLiability).established ∧
    ({assessed with period := nextDay}.continuingPriorLiability).established false ∧
    ({assessed with period := tooLatePreservation}.continuingPriorLiability).established false ∧
    unresolved ({assessed with period := unspecificClosedHistory}.continuingPriorLiability) ∧
    ({assessed with period := incorrectlyTypedOfficialDecision}.continuingPriorLiability).established false ∧
    ({assessed with debt := {debt with kind := .publicLaw}, period := incorrectlyTypedOfficialDecision}.continuingPriorLiability).established ∧
    disputed ({assessed with period := lowerActualDue}.continuingPriorLiability) :=
  by decide +kernel

private def crucialBreach : BreachReview := ⟨e "Konkrete verursachende Pflichtverletzung" 190,.yes,.yes,.unknown⟩
private def invalidBreach := {crucialBreach with dutyBreach := e "Erst nach dem Rollenwechsel festgestellte Pflichtverletzung" 224}
private def aliasBreach := {crucialBreach with dutyBreach := e debt.created.name 190}
private def managementAlias := {manages with takesPlace := e row.stage.act.name 299}

theorem damages_require_the_specifically_identified_breach_before_the_legally_relevant_change :
    ({assessed with debt := {debt with kind := .damages crucialBreach}}.continuingPriorLiability).established ∧
    ({assessed with debt := {debt with kind := .damages invalidBreach}}.continuingPriorLiability).established false ∧
    unresolved ({assessed with debt := {debt with kind := .damages {crucialBreach with
      legallyRelevantAnalogyBoundaryIsTheMembershipChange := .unknown}}}.continuingPriorLiability) :=
  by decide +kernel

theorem incompatible_dates_for_one_claim_or_management_event_are_reported_as_disputed :
    disputed ({assessed with debt := {debt with kind := .damages aliasBreach}}.continuingPriorLiability) ∧
    disputed ({assessed with management := .found (some managementAlias)}.includesManagement) :=
  by decide +kernel

private def beforeCompany := {debt with created := e "Begründung als unzweifelhaft eigene Schuld vor Errichtung der Gesellschaft" 70}

theorem an_impossible_creation_date_leaves_the_concrete_early_debt_unproved :
    disputed ({assessed with debt := beforeCompany}.applicable) ∧
    disputed ({assessed with debt := beforeCompany}.continuingPriorLiability) :=
  by decide +kernel

private def simultaneous := {partner with change := {change with operativeTransition := row.stage.act}}
private def unseenPossibleKnowledge := {terms with awareness := .unknown}

private def equalMarkerButDifferentEvent := {simultaneous with
  change := {change with operativeTransition := e "Separater Rollenwechsel am identischen Zeitmarker" 230}
  entry := {row with afterMembershipChangeAtSharedTime := .yes}}

theorem register_event_starts_the_clock_if_earlier_knowledge_is_impossible_and_a_separate_shared_marker_leaves_it_open :
    simultaneous.memberCurrentlyRecorded.established ∧
    ({assessed with partner := simultaneous}.continuingPriorLiability).established ∧
    ({assessed with partner := simultaneous, period := unseenPossibleKnowledge}.continuingPriorLiability).established ∧
    equalMarkerButDifferentEvent.memberCurrentlyRecorded.established ∧
    unresolved ({assessed with partner := equalMarkerButDifferentEvent, period := unseenPossibleKnowledge}.continuingPriorLiability) :=
  by decide +kernel

#print axioms old_debts_are_separated_at_the_named_partners_registration_and_the_limited_role_is_independent
#print axioms legal_endpoints_preserving_acts_and_public_law_require_their_own_proved_relationship
#print axioms damages_require_the_specifically_identified_breach_before_the_legally_relevant_change
#print axioms incompatible_dates_for_one_claim_or_management_event_are_reported_as_disputed
#print axioms an_impossible_creation_date_leaves_the_concrete_early_debt_unproved
#print axioms register_event_starts_the_clock_if_earlier_knowledge_is_impossible_and_a_separate_shared_marker_leaves_it_open

end GermanLegalLean.Verification.IndependentPartnershipStatusLiability
