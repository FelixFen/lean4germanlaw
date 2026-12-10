import GermanLegalLean.Statutes.BGB.PartnershipFormationAndSeat

namespace GermanLegalLean.Verification.IndependentPartnershipFormation

open GermanLegalLean GermanLegalLean.BGB PartnershipFormationAndSeat
open PerformanceBreach (Occurrence)

set_option maxRecDepth 15000
set_option maxHeartbeats 90000000

private def unresolved (g : Guard) : Bool := !g.established && !g.established false
private def disputed (g : Guard) : Bool := unresolved g && g.gaps.any (·.evidence == Evidence.disputed)
private def r : Ref := ⟨"Gebundene Gesellschaft Uferwerk", "Konkrete ursprüngliche Gesellschaftsvereinbarung T7"⟩
private def e (label : String) (atTime : Tick) : Occurrence := ⟨label,atTime,.yes⟩
private def formation : Formation :=
  ⟨r,e "Wirksamer Abschluss des Vertrags" 110,["Sofia","Nicolas","Grit"],"Gemeinsamer Betrieb einer Werkstatt",288,.yes,.yes,.yes⟩
private def external : ActualWill := ⟨r,e "Gemeinsamer Willensbeleg aller Beteiligten" 115,.yes,.unknown,.yes,.no,.unknown⟩
private def internal : ActualWill := {external with participationAsSociety := .no, servesOnlyRelationsAmongMembers := .yes}
private def coherentEnterprise : EnterprisePurpose := ⟨r,e "Übereinstimmend festgelegter Unternehmensgegenstand" 116,
    .found "Uferwerk",.yes,.yes,.yes,.unknown,.unknown⟩
private def outside : Company := ⟨formation,.found (some external),.found none⟩
private def onlyInside : Company := {outside with actual := .found (some internal)}
private def presumed : Company := ⟨formation,.found none,.found (some coherentEnterprise)⟩
private def rebutted : Company := {presumed with actual := .found (some internal)}
private def ambiguous := {outside with actual := .found (some {external with servesOnlyRelationsAmongMembers := .yes})}

theorem the_proved_contract_creates_a_society_and_the_proved_collective_will_determines_its_legal_nature :
    (formation.existsAt 110).established ∧
    (formation.existsAt 109).established false ∧
    ({formation with founders := ["Grit","Grit"]}.existsAt 125).established false ∧
    ({formation with concludedEffectiveSocietyAgreement := .no}.existsAt 125).established false ∧
    unresolved ({formation with boundToFurtherCommonPurposeAsAgreed := .unknown}.existsAt 125) ∧
    (outside.canHoldRightsAndDebts 130).established ∧
    (onlyInside.canHoldRightsAndDebts 130).established false ∧
    (onlyInside.internalOnly 130).established ∧
    (onlyInside.memberRulesApply 130).established ∧
    disputed (ambiguous.canHoldRightsAndDebts 130) :=
  by decide +kernel

private def conflictingPurpose := {coherentEnterprise with statedIn := e external.establishedIn.name 116}
private def sharedPurpose := {coherentEnterprise with statedIn := external.establishedIn}

theorem a_confirmed_joint_business_triggers_a_rebuttable_presumption_and_its_own_event_binding :
    (presumed.presumesParticipation 130).established ∧
    (presumed.canHoldRightsAndDebts 130).established ∧
    (rebutted.presumptionRebutted 130).established ∧
    (rebutted.canHoldRightsAndDebts 130).established false ∧
    unresolved ({presumed with enterprise := .found (some {coherentEnterprise with nameUsedForThisJointEnterprise := .unknown})}.canHoldRightsAndDebts 130) ∧
    unresolved ({presumed with enterprise := .found (some {coherentEnterprise with nameUsedForThisJointEnterprise := .no})}.canHoldRightsAndDebts 130) ∧
    disputed ({outside with enterprise := .found (some conflictingPurpose)}.canHoldRightsAndDebts 130) ∧
    ({outside with enterprise := .found (some sharedPurpose)}.canHoldRightsAndDebts 130).established :=
  by decide +kernel

private def earlyCommon := {external with establishedIn := e "Genuiner gemeinsamer Wille vor Abschluss" 106}

private def adoptedWill := {outside with actual := .found (some {earlyCommon with earlierCommonWillAdoptedInThisAgreement := .yes})}

private def oldPurpose : EnterprisePurpose :=
  { coherentEnterprise with
    statedIn := e "Schon im Vorfeld determinierter Geschäftszweck" 106
    earlierPurposeAdoptedInThisAgreement := .yes }

private def adoptedPurpose := {presumed with enterprise := .found (some oldPurpose)}

theorem a_prior_collective_intention_and_business_purpose_can_be_appropriately_adopted_at_formation :
    (outside.canHoldRightsAndDebts 130).established ∧
    unresolved ({outside with actual := .found (some earlyCommon)}.canHoldRightsAndDebts 130) ∧
    (adoptedWill.canHoldRightsAndDebts 130).established ∧
    (adoptedWill.canHoldRightsAndDebts 109).established false ∧
    (adoptedPurpose.canHoldRightsAndDebts 130).established :=
  by decide +kernel

private def current : Members := ⟨r,151,["Sofia","Nicolas","Grit"],.yes⟩
private def candidateSingle := {current with people := ["Sofia"]}
private def candidateEmpty := {current with people := []}

theorem active_membership_for_the_continuing_society_cannot_be_grounded_in_one_or_no_person :
    (current.matches formation 151 internalSource).established ∧
    (candidateSingle.matches formation 151 internalSource).established false ∧
    (candidateEmpty.matches formation 151 internalSource).established false ∧
    ({current with people := ["Sofia","Sofia"]}.matches formation 151 internalSource).established false :=
  by decide +kernel

private def l : Location := ⟨"Lyon",.other "Frankreich"⟩
private def k : Location := ⟨"Köln",.germany⟩
private def lSeat : Location → Guard := fun loc => .check "Als maßgeblicher Sitz ist Lyon bestimmt" (loc == l)
private def kSeat : Location → Guard := fun loc => .check "Als maßgeblicher Sitz ist Köln bestimmt" (loc == k)
private def atReview : Tick := 151
private def admin : ManagementLocation := ⟨r,l,atReview,.yes⟩
private def chosen : AgreedLocation := ⟨r,k,e "Wirksame konkrete inländische Sitzabrede" 132,.yes,.unknown,.unknown,.unknown,.unknown⟩
private def registered : Registration :=
  ⟨r,.society,"Zuständiges Registergericht","GsR U71",e "Wirksame Eintragung im Gesellschaftsregister" 146,.yes,.found 288,.yes,.yes,.unknown⟩
private def seat : SeatReview := ⟨.found admin,.found (some chosen),.entered registered⟩
private def formerlyUnregistered := {seat with registration := .notEntered r .society atReview .yes}
private def foreignChoice := {chosen with location := l}
private def missingEarlierRegister := {registered with noPriorEffectiveEntry := .unknown}
private def decidedEarlier := {seat with administration := .found {admin with actualAt := 141}}

theorem the_contract_location_requires_actual_registration_and_a_domestic_agreement_for_this_society :
    (seat.withSeat outside atReview kSeat).established ∧
    (seat.withSeat outside atReview lSeat).established false ∧
    (formerlyUnregistered.withSeat outside atReview lSeat).established ∧
    ({seat with agreement := .found (some foreignChoice)}.withSeat outside atReview lSeat).established ∧
    (decidedEarlier.withSeat outside 141 lSeat).established ∧
    unresolved ({decidedEarlier with registration := .entered missingEarlierRegister}.withSeat outside 141 lSeat) ∧
    unresolved ({seat with registration := .entered {registered with register := .commercial}}.withSeat outside atReview lSeat) ∧
    (seat.withSeat onlyInside atReview kSeat).established false :=
  by decide +kernel

private def laterAgreement := {chosen with agreed := e "Sitzvereinbarung erst deutlich nach dem Prüfzeitpunkt" 165}
private def openSeatHistory := {seat with agreement := .found (some laterAgreement)}

private def closedSeatHistory :=
  {openSeatHistory with agreement := .found (some {laterAgreement with noEarlierEffectiveSeatAgreement := .yes})}

theorem a_later_seat_agreement_does_not_resolve_an_unreviewed_earlier_seat_history :
    (seat.withSeat outside atReview kSeat).established ∧
    unresolved (openSeatHistory.withAdministrativeSeat outside atReview lSeat) ∧
    (closedSeatHistory.withAdministrativeSeat outside atReview lSeat).established :=
  by decide +kernel

private def earlierSeat := {chosen with agreed := e "Gemeinsame vorvertragliche Vereinbarung des Vertragssitzes" 106}
private def earlierAcquiredSeat := {seat with agreement := .found (some earlierSeat)}

private def confirmedSeat :=
  {earlierAcquiredSeat with agreement := .found (some {earlierSeat with earlierAgreementAdoptedInThisCompany := .yes})}

theorem a_proved_preliminary_seat_agreement_can_take_effect_by_later_adoption :
    (confirmedSeat.withSeat outside atReview kSeat).established ∧
    (confirmedSeat.withAdministrativeSeat outside atReview lSeat).established false ∧
    unresolved (earlierAcquiredSeat.withSeat outside atReview kSeat) ∧
    unresolved (earlierAcquiredSeat.withAdministrativeSeat outside atReview lSeat) :=
  by decide +kernel

#print axioms a_proved_preliminary_seat_agreement_can_take_effect_by_later_adoption
#print axioms the_proved_contract_creates_a_society_and_the_proved_collective_will_determines_its_legal_nature
#print axioms a_confirmed_joint_business_triggers_a_rebuttable_presumption_and_its_own_event_binding
#print axioms a_prior_collective_intention_and_business_purpose_can_be_appropriately_adopted_at_formation
#print axioms active_membership_for_the_continuing_society_cannot_be_grounded_in_one_or_no_person
#print axioms the_contract_location_requires_actual_registration_and_a_domestic_agreement_for_this_society
#print axioms a_later_seat_agreement_does_not_resolve_an_unreviewed_earlier_seat_history

end GermanLegalLean.Verification.IndependentPartnershipFormation
