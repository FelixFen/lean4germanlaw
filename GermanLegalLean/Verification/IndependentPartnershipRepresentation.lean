import GermanLegalLean.Statutes.BGB.PartnershipExternalRepresentation

namespace GermanLegalLean.Verification.IndependentPartnershipRepresentation

open GermanLegalLean GermanLegalLean.BGB PartnershipFormationAndSeat PartnershipExternalRepresentation
open PerformanceBreach (Occurrence)
open Obligations (Datum)

set_option maxRecDepth 15200
set_option maxHeartbeats 95000000

private def unresolved (g : Guard) : Bool := !g.established && !g.established false
private def disputed (g : Guard) : Bool := unresolved g && g.gaps.any (·.evidence == Evidence.disputed)
private def r : Ref := ⟨"Bergström Werkzeuge-GbR","Bergström Vertrag E841"⟩
private def e (name : String) (atTime : Tick) : Occurrence := ⟨name,atTime,.yes⟩
private def built : Formation :=
  ⟨r,e "Wirksamer Gesellschaftsabschluss" 90,["Gesa","Hao","Mira"],"Gemeinsamer Werkzeughandel",350,.yes,.yes,.yes⟩
private def will : ActualWill := ⟨r,e "Alle wollen grundsätzlich gemeinsam am Rechtsverkehr teilnehmen" 105,.yes,.unknown,.yes,.no,.unknown⟩
private def c : Company := ⟨built,.found (some will),.found none⟩
private def m (on : Tick) : Members := ⟨r,on,built.founders,.yes⟩
private def firstAct : PublicParticipation :=
  ⟨r,e "Mit Zustimmung aller eröffnetes Konto für die Gesellschaft" 138,m 138,.yes,.yes,.unknown⟩
private def entry : Registration := ⟨r,.society,"Gesellschaftsregister am Sitzgericht","GsR 784",
  e "Rechtlich wirksame Eintragung dieser Gesellschaft" 150,.yes,.found 350,.yes,.yes,.unknown⟩
private def history : OutwardHistory := ⟨r,.found (some firstAct),.entered entry,.yes,.found 350,.found 350⟩
private def precise (expected : Tick) : Tick → Guard := fun actual => .check "Tatsächlich maßgeblicher Beginn" (actual == expected)
private def registeredAndEarlierNotKnown := {history with participation := .unknown}
private def declineEntry := {history with registration := .unknown}
private def noneYet : OutwardHistory := ⟨r,.found none,.notEntered r .society 128 .yes,.unknown,.found 140,.found 128⟩
private def laterClause : LaterFormationClause :=
  ⟨r,e "Abrede zum späteren Außeneintritt" 125,e "Konkreter Zeitpunkt des Rechtsgeschäfts eines Außenstehenden" 180,
    "Externer Kunde 7",.found 200,.yes,.unknown⟩

theorem actual_outward_participation_and_effective_registration_supply_distinct_bounds_but_earliest_requires_complete_history :
    (history.existsBy c 140).established ∧
    (history.withFirstExternalMoment c 140 (precise 138)).established ∧
    (history.withFirstExternalMoment c 178 (precise 138)).established ∧
    (registeredAndEarlierNotKnown.existsBy c 180).established ∧
    unresolved (registeredAndEarlierNotKnown.withFirstExternalMoment c 180 (precise 150)) ∧
    unresolved (declineEntry.withFirstExternalMoment c 180 (precise 138)) ∧
    (noneYet.existsBy c 128).established false ∧
    (laterClause.ineffectiveAgainstThird c history).established :=
  by decide +kernel

private def withoutAllConsent := {firstAct with everyMemberConsentedToThisParticipation := .no}
private def onlyOneReview : OutwardHistory := ⟨r,.found (some withoutAllConsent),.notEntered r .society 180 .yes,.unknown,.unknown,.found 180⟩

theorem a_single_disqualified_act_leaves_earlier_outward_existence_open_unless_earlier_history_is_complete :
    unresolved (onlyOneReview.existsBy c 180) ∧
    ({onlyOneReview with participationHistoryCheckedThrough := .found 180}.existsBy c 180).established false ∧
    ({onlyOneReview with registration := .entered entry}.existsBy c 180).established :=
  by decide +kernel

private def defaultJoint (atTime : Tick) : RepresentationAt := ⟨m atTime,atTime,.statutoryJoint ⟨r,atTime,.yes⟩,.yes⟩
private def individualTerms : RepresentationAgreement :=
  ⟨r,e "Vertraglich festgestellte Alleinvertretung für Gesa ab diesem Ereignis" 132,[["Gesa"]],.yes,.unknown,.unknown,.unknown⟩
private def alternative : RepresentationAt := ⟨m 180,180,.agreed individualTerms,.yes⟩
private def tx : RepresentationTransaction :=
  ⟨r,"Werkzeugmiete spezifisch A01",.found "Normale Werkzeugmiete","Dritter Vermieter",
    e "Geschäft im Namen der Gesellschaft wurde vorgenommen" 180,["Gesa","Hao","Mira"],.yes,.yes,.yes⟩
private def solo := {tx with performers := ["Gesa"]}
private def grant : SpecialAuthorization := ⟨r,"Gesa",e "Alle Gesamtvertreter ermächtigen Gesa ausdrücklich zum Geschäft A01" 160,
  ["Gesa","Hao","Mira"],defaultJoint 160,.exactBusiness tx.action,.yes,.unknown⟩
private def unspecific := {grant with scope := .exactBusiness "Kauf eines anderen Werkzeugs"}
private def tooLate := {grant with granted := e "Später erteilter Auftrag" 185, grantingAuthority := defaultJoint 185}
private def subsetWithoutAuthorization := {grant with byRepresentatives := ["Gesa","Hao"]}
private def typeAuthorization := {grant with scope := .businessType "Normale Werkzeugmiete"}

theorem authorities_for_joint_organ_actions_specific_grants_and_agreed_sole_representation_have_distinct_memberships_and_scope :
    (tx.organAuthority c history (defaultJoint 180)).established ∧
    (solo.organAuthority c history (defaultJoint 180)).established false ∧
    (solo.organAuthority c history alternative).established ∧
    (grant.allows solo c history (m 180)).established ∧
    (typeAuthorization.allows solo c history (m 180)).established ∧
    (unspecific.allows solo c history (m 180)).established false ∧
    (subsetWithoutAuthorization.allows solo c history (m 180)).established false ∧
    (tooLate.allows solo c history (m 180)).established false ∧
    unresolved (typeAuthorization.allows {solo with group := .unknown} c history (m 180)) :=
  by decide +kernel

private def placeLimit : ScopeLimit :=
  ⟨r,tx.action,e "Die intern angeordnete örtliche Begrenzung" 168,.place,.yes,.unknown⟩
private def otherThanNamed := {placeLimit with kind := .otherScope}

theorem the_external_ineffectiveness_of_a_scope_limit_does_not_create_an_organic_power :
    (placeLimit.cannotInvokeAgainstThird tx c history (defaultJoint 180)).established ∧
    (placeLimit.namedExampleInvalid tx c history (defaultJoint 180)).established ∧
    (placeLimit.cannotInvokeAgainstThird solo c history (defaultJoint 180)).established false ∧
    (otherThanNamed.cannotInvokeAgainstThird tx c history (defaultJoint 180)).established ∧
    (otherThanNamed.namedExampleInvalid tx c history (defaultJoint 180)).established false :=
  by decide +kernel

private def addressed : AddressedDeclaration :=
  ⟨r,"Externe Kündigung der belegten Vertragsbeziehung","Hao",e "Tatsächliche Abgabe an den Gesellschafter Hao" 180,.yes,.unknown⟩

theorem one_authorized_member_suffices_as_addressee_even_though_a_sole_signature_cannot_represent_the_company :
    (addressed.suffices c history (defaultJoint 180)).established ∧
    unresolved (addressed.effectiveGivenOtherRequirements c history (defaultJoint 180)) ∧
    ({addressed with otherwiseValidAndEffectiveReceipt := .yes}.effectiveGivenOtherRequirements c history (defaultJoint 180)).established ∧
    (addressed.suffices c history alternative).established false ∧
    (solo.organAuthority c history (defaultJoint 180)).established false :=
  by decide +kernel

private def reusedAct := {tx with taken := e entry.entered.name 180}
private def reusedDeclaration := {addressed with given := e entry.entered.name 180}

theorem a_reused_registration_event_with_inconsistent_dates_precludes_the_claimed_act_or_declaration :
    disputed (reusedAct.organAuthority c history (defaultJoint 180)) ∧
    disputed (reusedDeclaration.suffices c history (defaultJoint 180)) :=
  by decide +kernel


private def duplicatedGrant := {grant with granted := e entry.entered.name 160}
private def duplicatedLimit := {placeLimit with agreed := e entry.entered.name 168}

private def aliasedOrganicAgreement := {alternative with sourceOfAuthority := .agreed {individualTerms with determined := e entry.entered.name 132}}

theorem unified_legal_event_dates_are_required_for_organic_specific_and_limited_authority :
    disputed (duplicatedGrant.allows solo c history (m 180)) ∧
    disputed (duplicatedLimit.cannotInvokeAgainstThird tx c history (defaultJoint 180)) ∧
    disputed (solo.organAuthority c history aliasedOrganicAgreement) ∧
    disputed ({addressed with addressedTo := "Gesa"}.suffices c history aliasedOrganicAgreement) :=
  by decide +kernel

#print axioms unified_legal_event_dates_are_required_for_organic_specific_and_limited_authority

private def noKnownMode := {c with actual := .unknown}
private def foreignEntry := {entry with ref := {r with agreement := "Fremder gleichnamiger Gesellschaftsvertrag"}}
private def onceRegisteredOnly := {registeredAndEarlierNotKnown with registration := .entered {entry with remainsEnteredThrough := .unknown}}

theorem effective_entry_proves_the_external_boundary_without_merging_full_external_membership_or_earliest_time :
    unresolved (noKnownMode.canHoldRightsAndDebts 180) ∧
    (registeredAndEarlierNotKnown.existsBy noKnownMode 180).established ∧
    unresolved (registeredAndEarlierNotKnown.withFirstExternalMoment noKnownMode 180 (precise 150)) ∧
    unresolved (registeredAndEarlierNotKnown.existsBy noKnownMode 149) ∧
    unresolved ({registeredAndEarlierNotKnown with registration := .unknown}.existsBy noKnownMode 180) ∧
    unresolved ({registeredAndEarlierNotKnown with registration := .entered foreignEntry}.existsBy noKnownMode 180) ∧
    (tx.organAuthority noKnownMode registeredAndEarlierNotKnown (defaultJoint 180)).established ∧
    ({tx with performers := ["Gesa","Hao"]}.organAuthority noKnownMode registeredAndEarlierNotKnown (defaultJoint 180)).established false :=
  by decide +kernel

theorem a_proved_past_entry_suffices_for_historical_formation_without_a_current_register_update :
    (onceRegisteredOnly.existsBy noKnownMode 180).established ∧
    unresolved (onceRegisteredOnly.withFirstExternalMoment noKnownMode 180 (precise 150)) ∧
    (tx.organAuthority noKnownMode onceRegisteredOnly (defaultJoint 180)).established :=
  by decide +kernel

#print axioms effective_entry_proves_the_external_boundary_without_merging_full_external_membership_or_earliest_time
#print axioms a_proved_past_entry_suffices_for_historical_formation_without_a_current_register_update

private def onlyCurrentAbsence := {noneYet with registrationHistoryCheckedThrough := .unknown}
private def onlyAffirmativeAct : OutwardHistory :=
  ⟨r,.found (some firstAct),.notEntered r .society 180 .yes,.yes,.found 180,.found 180⟩
private def explicitInward := {c with actual := .found (some {will with
  participationAsSociety := .no
  servesOnlyRelationsAmongMembers := .yes})}

theorem current_absence_requires_complete_register_history_to_disprove_historical_external_formation :
    unresolved (onlyCurrentAbsence.existsBy noKnownMode 128) ∧
    (noneYet.existsBy noKnownMode 128).established false :=
  by decide +kernel

theorem actual_unanimous_external_participation_can_establish_external_formation_unless_an_applicable_express_intent_conflicts :
    (onlyAffirmativeAct.existsBy noKnownMode 180).established ∧
    (tx.organAuthority noKnownMode onlyAffirmativeAct (defaultJoint 180)).established ∧
    disputed (onlyAffirmativeAct.existsBy explicitInward 180) :=
  by decide +kernel

#print axioms current_absence_requires_complete_register_history_to_disprove_historical_external_formation
#print axioms actual_unanimous_external_participation_can_establish_external_formation_unless_an_applicable_express_intent_conflicts

#print axioms actual_outward_participation_and_effective_registration_supply_distinct_bounds_but_earliest_requires_complete_history
#print axioms a_single_disqualified_act_leaves_earlier_outward_existence_open_unless_earlier_history_is_complete
#print axioms authorities_for_joint_organ_actions_specific_grants_and_agreed_sole_representation_have_distinct_memberships_and_scope
#print axioms the_external_ineffectiveness_of_a_scope_limit_does_not_create_an_organic_power
#print axioms one_authorized_member_suffices_as_addressee_even_though_a_sole_signature_cannot_represent_the_company
#print axioms a_reused_registration_event_with_inconsistent_dates_precludes_the_claimed_act_or_declaration

end GermanLegalLean.Verification.IndependentPartnershipRepresentation
