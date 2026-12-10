import GermanLegalLean.Statutes.BGB.CommunityJointTermination

namespace GermanLegalLean.BGB.CommunityJointTerminationCases

open FamilySupport MarriageContracts MarriageContractCare MarriageContractEffects
open CommunityAssetHoldings CommunityJointManagement CommunityJointTermination
open CommunityTerminationPowers (MaintenanceThreat PoolBalance AcquisitionThreat)
open CommunityTerminationEffects (JudicialTermination EndKnowledge)
open KinshipAndParentage (Event)
open MarriageImpediments (Key)
open AdultCareDutiesAndWishes (Matter)
open AdultCareAppointment

private def spouses : Key := ⟨"Ehe V37","Timo Kern","Zeynep Arslan"⟩
private def couple : Couple := ⟨spouses,155,720,.yes,.yes,.no⟩
private def contract : MarriageContracts.Contract :=
  ⟨spouses,"Ehevertrag Z11",.known 155,720,.existing couple,.yes,.yes⟩
private def terms : Terms := ⟨contract.id,"Gütergemeinschaft C2",.yes,[.chooseCommunity],.yes⟩
private def record : JointRecording := ⟨contract.id,"Termin L40","Notarin C71","Urkunde W8",
  ⟨spouses.first,spouses.first,"Termin L40",.known 155,.yes⟩,⟨spouses.second,spouses.second,"Termin L40",.known 155,.yes⟩,.yes⟩
private def participates (person : String) : SpouseParticipation :=
  ⟨person,person,.personally,⟨some 36,.no,.no,.no,.no,.no⟩,.noneApplicable .yes⟩
private def agreement : OperativeAgreement := ⟨contract,terms,.jointNotarial record,participates spouses.first,participates spouses.second,
  .noRestrictiveReferrals .yes,.known 190,.yes,.yes,.yes⟩
private def jointAt (date : Tick) : JointManagement := ⟨⟨agreement,date,.yes⟩,.joint "Gemeinsame Verwaltung K17" .yes⟩
private def initial : PetitionReview :=
  {management := jointAt 410,application := "Aufhebungsantrag M22",applicant := spouses.first,other := spouses.second}
private def action : JointActionReview :=
  ⟨jointAt 330,"Prozessführung Z7",.litigation "Verfahren K8 über Gesamtgut" .yes,none⟩
private def danger : ManagementActThreat :=
  ⟨initial.application,action.id,spouses.second,spouses.first,"Künftiges Gesamtgutsrecht im Verfahren K8",
    .known 330,jointAt 330,.by1450 action .yes,.yes,.yes⟩
private def unauthorized : PetitionReview := {initial with unilateral := some danger}
private def jointActionEvidence : JointActionReview :=
  {action with participation := some ⟨action.id,contract.id,spouses.first,spouses.second,330,.yes⟩}
private def conflictingParticipation : PetitionReview :=
  {unauthorized with unilateral := some {danger with cooperation := .by1450 jointActionEvidence .yes}}
private def refused : PersistentRefusal :=
  ⟨initial.application,spouses.second,"Notwendige Verwaltung des Gebäudes X9",.known 341,jointAt 341,.yes,.yes,.yes⟩
private def refusal : PetitionReview := {initial with persistent := some refused}
private def breach : MaintenanceThreat :=
  ⟨initial.application,spouses.second,"Beitrag zum Familienunterhalt F22",.known 305,.yes,.yes,.yes⟩
private def maintenance : PetitionReview := {initial with familySupport := some breach}
private def reverseMaintenance : PetitionReview := {initial with
  applicant := spouses.second
  other := spouses.first
  familySupport := some {breach with manager := spouses.first}}
private def balance : PoolBalance := ⟨contract.id,410,80000,100000,.yes⟩
private def threatened : AcquisitionThreat :=
  ⟨initial.application,balance,spouses.second,40000,"Späterer Erwerb G32",spouses.first,.yes,.yes,.yes,.yes,.unknown⟩
private def debtDanger : PetitionReview := {initial with acquisition := some threatened}

private def court := "Familiengericht Z9"
private def careContext : CaseRef := ⟨"Betreuungsverfahren L55",spouses.second,410⟩
private def careHolder := "Betreuer P4"
private def chosenArea : Area := .ordinary "Wahrnehmung des Gesamtgutsrechts R73"
private def careEvent (id recipient : String) (time : Tick) : CaseEvent :=
  ⟨careContext.docket,careContext.person,id,court,recipient,"Bestellung M9",.known time,.yes⟩
private def appointment : CourtOrder := {
  context := careContext,court := court,reference := "Bestellung M9",holder := careHolder,
  issued := careEvent "Erlass M9" "Akte" 312,appointsThisHolderInThisCase := .yes,
  notice := .ordinary (careEvent "Bekanntgabe M9" careHolder 320) }
private def office : Scope.Facts := {
  order := appointment,assignments := [⟨chosenArea,.yes,.no⟩],completeAssignmentList := .yes,
  effectBasis := .ordinary ⟨{careContext with asOf := 312},court,appointment.reference,appointment.issued.eventId,some 76,.yes⟩,
  stillOperativeInThisCase := .yes }
private def matter : Matter := ⟨office,chosenArea,"Gesamtgutsrecht R73","",.yes⟩
private def care : CoveredRight := ⟨initial.application,matter.question,matter,.yes,.yes⟩
private def careReview : PetitionReview := {initial with care := some care}
private def allGroundsNegative : PetitionReview := {initial with
  unilateral := some {danger with cooperation := .by1450 action .no}
  persistent := some {refused with withoutSufficientReason := .no}
  familySupport := some {breach with substantiallyEndangeredFutureMaintenance := .no}
  acquisition := some {threatened with chargedToDebtorBetweenSpouses := .no}
  care := some {care with rightArisesFromExactlyThisCommunity := .no}}

private def decision : JudicialTermination := ⟨initial.management.community,court,initial.application,"Aufhebungsbeschluss H81",
  .known 450,.known 490,.yes,.yes,.unknown⟩
private def termination : JointTermination := ⟨initial.management,decision,.yes⟩
private def third := "Geschäftspartnerin Q7"
private def deal : ProtectedSituation := .transaction "Rechtsgeschäft K56" (.known 520) .yes
private def awareness : EndKnowledge := ⟨decision.order,deal.id,third,520,.yes,.no⟩
private def outside : ThirdReview := ⟨termination,spouses.first,third,deal,670,.yes,some awareness,.excluded .yes⟩
private def judgment : ProtectedSituation :=
  .judgment "Urteil R19" "Verfahren X3" (.known 524) (.known 560) (.known 590) .yes
private def outsideJudgment : ThirdReview := {outside with
  target := judgment
  knowledge := some {awareness with target := judgment.id,atTime := 524}}
private def earlierDeal : ThirdReview := {outside with
  target := .transaction deal.id (.known 475) .yes
  knowledge := some {awareness with atTime := 475}}
private def laterKnowledge : ThirdReview := {outsideJudgment with
  knowledge := some {awareness with target := judgment.id,atTime := 560}}

private def openGuard (g : Guard) : Bool := !g.established && !g.established false
private def supported (findings : List (Branch String)) (id : String) : Bool :=
  findings.any (fun finding => finding.id == id && finding.supported)

set_option maxRecDepth 36000
set_option maxHeartbeats 60000000

theorem precisely_unauthorized_joint_management_acts_must_endanger_applicants_own_future_rights :
    unauthorized.unilateralGround.established ∧ unauthorized.mayFile.established ∧
    jointActionEvidence.actedTogether.established ∧ openGuard conflictingParticipation.unilateralGround ∧
    ({unauthorized with unilateral := some {danger with cooperation := .by1450 action .no}}.unilateralGround).established false ∧
    ({unauthorized with unilateral := some {danger with affected := spouses.second}}.unilateralGround).established false ∧
    openGuard ({unauthorized with unilateral := some {danger with substantialDangerToThisFutureRight := .unknown}}.unilateralGround) ∧
    openGuard ({unauthorized with unilateral := some {danger with managementAtUndertaking := jointAt 332}}.unilateralGround) :=
  by decide

theorem unexcused_refusal_and_family_maintenance_need_their_independent_legal_conditions :
    refusal.refusalGround.established ∧ maintenance.maintenanceGround.established ∧ reverseMaintenance.mayFile.established ∧
    ({refusal with persistent := some {refused with withoutSufficientReason := .no}}.refusalGround).established false ∧
    openGuard ({refusal with persistent := some {refused with persistentlyDeclinesCooperation := .unknown}}.refusalGround) ∧
    ({maintenance with familySupport := some {breach with substantiallyEndangeredFutureMaintenance := .no}}.maintenanceGround).established false ∧
    openGuard ({maintenance with familySupport := some {breach with establishedFamilySupportDuty := .unknown}}.maintenanceGround) :=
  by decide

theorem balance_shortfall_and_internal_allocation_contribute_distinct_acquisition_requirements :
    balance.shortfall = 20000 ∧ debtDanger.acquisitionGround.established ∧
    ({debtDanger with acquisition := some {threatened with balance.poolAssetsCents := 115000}}.acquisitionGround).established false ∧
    ({debtDanger with acquisition := some {threatened with debtor := spouses.first}}.acquisitionGround).established false ∧
    ({debtDanger with acquisition := some {threatened with chargedToDebtorBetweenSpouses := .no}}.acquisitionGround).established false ∧
    openGuard ({debtDanger with acquisition := some {threatened with laterAcquisitionSubstantiallyEndangered := .unknown}}.acquisitionGround) := by decide

theorem caregivers_assigned_scope_must_cover_that_right_of_other_spouse_and_independent_routes_can_fail :
    careReview.careGround.established ∧ careReview.mayFile.established ∧
    openGuard ({careReview with care := some {care with right := "Anderes Recht"}}.careGround) ∧
    ({careReview with care := some {care with rightArisesFromExactlyThisCommunity := .no}}.careGround).established false ∧
    allGroundsNegative.mayFile.established false ∧ openGuard initial.mayFile :=
  by decide

theorem finality_causes_termination_and_prospective_separation_for_the_identified_community :
    (termination.closesBy 480).established false ∧ (termination.closesBy 490).established ∧
    supported (termination.rules 500) "guetertrennung-ab-rechtskraft-der-aufhebung-nach-1469" ∧
    openGuard ({termination with decision.becameFinal := {}}.closesBy 500) ∧
    ({termination with decision.issued := .known 180}.closesBy 500).established false ∧
    openGuard ({termination with decision.precedingCommunity.reviewedAt := 411}.closesBy 500) :=
  by decide

theorem third_effect_depends_on_knowledge_at_the_relevant_event_after_the_final_order :
    outside.effective.established ∧ outsideJudgment.effective.established ∧ earlierDeal.effective.established false ∧
    openGuard laterKnowledge.effective ∧
    ({outside with knowledge := some {awareness with knewOperativeTermination := .no}}.effective).established false ∧
    ({outside with knowledge := some {awareness with knewOperativeTermination := .no,grosslyNegligentlyUnaware := .yes}}.effective).established ∧
    openGuard ({outside with knowledge := some {awareness with knewOperativeTermination := .no},register := .unknown}.effective) := by decide

private def petitionCase (id story : String) (review : PetitionReview) : PackageCase :=
  ⟨"AGA-" ++ id,story,review.rules,some review.management.community.reviewedAt,[],[]⟩
private def terminationCase (id story : String) (review : JointTermination) (assessment : Tick) : PackageCase :=
  ⟨"AGA-" ++ id,story,review.rules assessment,some assessment,[],[]⟩
private def outsideCase (id story : String) (review : ThirdReview) : PackageCase :=
  ⟨"AGA-" ++ id,story,[review.rule],some review.assessment,[],[]⟩

def cases : List PackageCase := [
  petitionCase "EINSEITIGE-VERWALTUNGSGEFAHR" "Der andere Ehegatte führt den Gesamtgutsprozess allein. Die konkrete Prozessführung erfordert gemeinsame Mitwirkung und gefährdet künftige Rechte des Antragstellers." unauthorized,
  petitionCase "GESONDERTE-EINZELBEFUGNIS" "Beim selben Vorgang wurde eine besondere Einzelbefugnis für den handelnden Ehegatten festgestellt."
    {unauthorized with unilateral := some {danger with cooperation := .by1450 action .no}},
  petitionCase "MITWIRKUNG-BEI-DERSELBEN-HANDLUNG-STREITIG"
    "Für dieselbe Verwaltungshandlung sind gemeinschaftliche Vornahme und Einzelhandeln ohne rechtliche Mitwirkung widersprüchlich belegt."
    conflictingParticipation,
  petitionCase "BEHARRLICHE-GRUNDLOSE-WEIGERUNG" "Der andere Ehegatte verweigert notwendige Mitwirkung an der ordnungsmäßigen Verwaltung beharrlich und ohne ausreichenden Grund." refusal,
  petitionCase "WEIGERUNG-MIT-AUSREICHENDEM-GRUND" "Ein ausreichender Grund für die festgestellte Nichtmitwirkung ist belegt."
    {refusal with persistent := some {refused with withoutSufficientReason := .no}},
  petitionCase "VERLETZUNG-UND-KUENFTIGE-UNTERHALTSGEFAHR" "Der andere Ehegatte hat die konkret bestehende Beitragspflicht verletzt. Eine erhebliche Gefährdung des künftigen Familienunterhalts ist festgestellt." maintenance,
  petitionCase "VERLETZUNG-BEI-OFFENER-UNTERHALTSPFLICHT" "Eine Leistung blieb aus. Ob der andere Ehegatte zur konkreten Leistung verpflichtet war, wird noch geprüft."
    {maintenance with familySupport := some {breach with establishedFamilySupportDuty := .unknown}},
  petitionCase "UEBERSCHULDUNG-DURCH-INNENLAST-DES-ANDEREN" "Die Gesamtgutsbilanz weist 200 Euro Fehlbetrag aus. Die ursächlichen Verbindlichkeiten fallen intern dem anderen Ehegatten zur Last und gefährden den späteren Erwerb des Antragstellers." debtDanger,
  petitionCase "URSACHENSCHULD-KEINE-EIGENE-INNENLAST" "Die Überschuldung steht fest. Die verursachenden Verbindlichkeiten fallen dem anderen Ehegatten nachweislich nicht im Innenverhältnis zur Last."
    {debtDanger with acquisition := some {threatened with chargedToDebtorBetweenSpouses := .no}},
  petitionCase "BETREUER-ZUR-WAHRNEHMUNG-DES-RECHTS-DES-ANDEREN" "Die wirksame Bestellung erfasst genau die Wahrnehmung dieses Rechts des anderen Ehegatten aus der bezeichneten Gütergemeinschaft." careReview,
  petitionCase "AUFGABENKREIS-NUR-FUER-ANDERES-RECHT" "Die Betreuung ist belegt, aber die vorliegende Aufgabenprüfung ist nur einem anderen Recht zugeordnet."
    {careReview with care := some {care with right := "Anderes Recht"}},
  petitionCase "ALLE-FUENF-ANTRAGSGRUENDE-WIDERLEGT" "Die fünf dargestellten Antragsgründe sind für den konkret beschriebenen Fall mit negativen Einzelfeststellungen geprüft." allGroundsNegative,
  terminationCase "ERLASS-VOR-RECHTSKRAFT" "Die gerichtliche Entscheidung wurde erlassen. Die Rechtskraft tritt erst nach dem gewählten Bewertungszeitpunkt ein." termination 480,
  terminationCase "BEENDIGUNG-MIT-RECHTSKRAFT" "Die konkret bezeichnete Aufhebungsentscheidung ist rechtskräftig und beendet die bislang gemeinschaftlich verwaltete Gütergemeinschaft." termination 500,
  terminationCase "RECHTSKRAFT-NOCH-UNBELEGT" "Der Erlass und die Zuordnung des Beschlusses sind belegt. Sein Rechtskrafteintritt ist noch ungeklärt." {termination with decision.becameFinal := {}} 500,
  outsideCase "DRITTGESCHAEFT-BEI-BEKANNTER-AUFHEBUNG" "Bei dem Rechtsgeschäft kannte die Geschäftspartnerin die bereits rechtskräftige konkret zugeordnete Aufhebung." outside,
  outsideCase "DRITTGESCHAEFT-VOR-RECHTSKRAFT" "Das zugeordnete Drittgeschäft liegt vor Eintritt der Rechtskraft der Aufhebungsentscheidung." earlierDeal,
  outsideCase "BEI-RECHTSHAENGIGKEIT-BEKANNTE-AUFHEBUNG" "Das Urteil ist rechtskräftig. Bei Rechtshängigkeit des Verfahrens kannte der Dritte die rechtskräftige Aufhebung." outsideJudgment,
  outsideCase "KENNTNIS-ERST-BEI-URTEIL" "Für den Dritten ist die Kenntnis bei Urteilserlass belegt. Für den früheren Eintritt der Rechtshängigkeit liegt kein Kenntnisbefund vor." laterKnowledge,
  outsideCase "GROB-FAHRLAESSIGE-UNBEKANNTHEIT" "Die Geschäftspartnerin kannte die bereits rechtskräftige Aufhebung infolge grober Fahrlässigkeit nicht."
    {outside with knowledge := some {awareness with knewOperativeTermination := .no,grosslyNegligentlyUnaware := .yes}}]

def package : Package :=
  ⟨"community-joint-termination","Aufhebungsantrag und richterliche Aufhebung der gemeinschaftlich verwalteten Gütergemeinschaft (§§ 1469–1470 BGB)",cases⟩

end GermanLegalLean.BGB.CommunityJointTerminationCases
