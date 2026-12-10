import GermanLegalLean.Statutes.BGB.CommunityTerminationPowers
import GermanLegalLean.Statutes.BGB.CommunityTerminationEffects

namespace GermanLegalLean.BGB.CommunityTerminationCases

open FamilySupport MarriageContracts MarriageContractCare MarriageContractEffects
open CommunityAssetHoldings CommunitySoleManagement CommunityTerminationPowers CommunityTerminationEffects
open AdultCareAppointment
open AvoidanceGrounds (Moment)
open KinshipAndParentage (Event)
open MarriageImpediments (Key)

private def spouses : Key := ⟨"Ehe KD8","Clara Yilmaz","Richard Mertens"⟩

private def makeAgreement (id : String) (signing beginning limit : Tick) : OperativeAgreement :=
  let couple : Couple := ⟨spouses,signing,limit,.yes,.yes,.no⟩
  let contract : MarriageContracts.Contract := ⟨spouses,id,.known signing,limit,.existing couple,.yes,.yes⟩
  let terms : Terms := ⟨contract.id,"Gütergemeinschaft G49",.yes,[.chooseCommunity],.yes⟩
  let presence (party : String) : Appearance := ⟨party,party,"Termin B29",.known signing,.yes⟩
  let instrument : JointRecording := ⟨contract.id,"Termin B29","Notarin M74","Urkunde W53",
    presence spouses.first,presence spouses.second,.yes⟩
  let participates (name : String) : SpouseParticipation :=
    ⟨name,name,.personally,⟨some 57,.no,.no,.no,.no,.no⟩,.noneApplicable .yes⟩
  ⟨contract,terms,.jointNotarial instrument,participates spouses.first,participates spouses.second,
    .noRestrictiveReferrals .yes,.known beginning,.yes,.yes,.yes⟩

private def agreement := makeAgreement "Ehevertrag M91" 200 220 650
private def community : Community := ⟨agreement,400,.yes⟩
private def manager : SoleManagement :=
  ⟨community,.sole spouses.first "Verwaltung N26" .yes,spouses.first,spouses.second⟩
private def initial : PetitionReview := {management := manager, applicant := spouses.second,docket := "Antragsakte A7"}
private def danger : ManagementThreat :=
  ⟨initial.docket,"Gefährdende Verwaltung H5",spouses.first,spouses.second,"Rechte am Gesamtgut",.inability,.yes,.yes⟩
private def declaredInability : PetitionReview := {initial with inability := some danger}
private def abusive : PetitionReview := {initial with abuse := some {danger with kind := .abuse}}
private def maintenance : MaintenanceThreat :=
  ⟨initial.docket,spouses.first,"Familienunterhalt V52",.known 370,.yes,.yes,.yes⟩
private def supportBreach : PetitionReview := {initial with maintenance := some maintenance}
private def balance : PoolBalance := ⟨agreement.contract.id,400,150000,210000,.yes⟩
private def risk : AcquisitionThreat := ⟨initial.docket,balance,spouses.first,100000,
  "Zu erwartender Erwerb F4",spouses.second,.yes,.yes,.yes,.unknown,.unknown⟩
private def threatenedParty : PetitionReview := {initial with indebtedness := some risk}
private def managerRisk : AcquisitionThreat := {risk with
  debtor := spouses.second
  acquiring := spouses.first
  chargedToDebtorBetweenSpouses := .yes}
private def managerPetition : PetitionReview := {initial with
  applicant := spouses.first
  indebtedness := some managerRisk}

private def court := "Betreuungsgericht H96"
private def careContext : CaseRef := ⟨"Betreuungsverfahren V6",spouses.first,400⟩
private def managementArea : Area := .ordinary "Verwaltung dieser Gütergemeinschaft"
private def caregiver := "Patricia Hall"
private def courtEvent (id recipient : String) (time : Tick) : CaseEvent :=
  ⟨careContext.docket,careContext.person,id,court,recipient,"Bestellung B27",Event.known time,.yes⟩
private def appointment : CourtOrder := {
  context := careContext,court := court,reference := "Bestellung B27",holder := caregiver,
  issued := courtEvent "Erlass B27" "Akte" 320,appointsThisHolderInThisCase := .yes,
  notice := .ordinary (courtEvent "Bekanntgabe B27" caregiver 330) }
private def office : Scope.Facts := {
  order := appointment,assignments := [⟨managementArea,.yes,.no⟩],completeAssignmentList := .yes,
  effectBasis := .ordinary ⟨{careContext with asOf := 320},court,appointment.reference,appointment.issued.eventId,some 57,.yes⟩,
  stillOperativeInThisCase := .yes }
private def care : ManagementCare :=
  ⟨initial.docket,⟨office,managementArea,"Betreuung umfasst Verwaltung dieses Gesamtguts","",.yes⟩,.yes⟩
private def underCare : PetitionReview := {initial with care := some care}

private def order : JudicialTermination :=
  ⟨community,"Familiengericht M21",initial.docket,"Aufhebung N79",.known 430,.known 460,.yes,.yes,.unknown⟩
private def third := "Dritte Person X62"
private def deal : ProtectedSituation := .transaction "Vertrag X9" (.known 490) .yes
private def revocationKnown : EndKnowledge := ⟨order.order,deal.id,third,490,.yes,.no⟩
private def outside : ExternalEndReview := ⟨order,spouses.second,third,deal,630,.yes,some revocationKnown,.excluded .yes⟩
private def dispute : ProtectedSituation := .judgment "Urteil S80" "Ausgangsverfahren R2"
  (.known 495) (.known 520) (.known 550) .yes
private def outsideJudgment : ExternalEndReview := {outside with
  target := dispute
  knowledge := some ⟨order.order,dispute.id,third,495,.yes,.no⟩}
private def earlierDispute : ProtectedSituation := .judgment "Urteil S80" "Ausgangsverfahren R2"
  (.known 445) (.known 520) (.known 550) .yes
private def outsideEarlierCase : ExternalEndReview := {outsideJudgment with
  target := earlierDispute
  knowledge := some ⟨order.order,dispute.id,third,445,.yes,.no⟩}

private def date (year : Std.Time.Year.Offset) (month : Std.Time.Month.Ordinal) (day : Std.Time.Day.Ordinal) : Moment :=
  ⟨Std.Time.PlainDate.ofYearMonthDayClip year month day,0⟩
private def stamp (year : Std.Time.Year.Offset) (month : Std.Time.Month.Ordinal) (day : Std.Time.Day.Ordinal) : Tick :=
  ((date year month day).tick?).getD 0
private def legacyAgreement :=
  makeAgreement "Ehevertrag vor Aufhebung H17" (stamp 2010 5 7) (stamp 2010 7 4) (stamp 2025 8 4)
private def oldOrder : JudicialTermination := ⟨⟨legacyAgreement,stamp 2021 2 3,.yes⟩,
  "Familiengericht F4","Aufhebungssache P77","Altbeschluss Z81",.known (stamp 2021 4 20),.known (stamp 2021 6 4),.yes,.yes,.unknown⟩
private def oldDeal : ProtectedSituation := .transaction "Vertrag P31" (.known (stamp 2025 5 6)) .yes
private def oldDefense : ThirdPartyDefense :=
  ⟨legacyAgreement.contract.id,spouses.second,third,"Aufhebung der früheren Gütergemeinschaft",.yes,oldDeal,
    ⟨legacyAgreement.contract.id,oldDeal.id,third,stamp 2025 5 6,.no,.no⟩⟩
private def priorEntry : LegacyRegistration := ⟨legacyAgreement.contract.id,oldDeal.id,"Altregistereintrag P12",
  .known (stamp 2021 8 1),date 2025 5 6,date 2025 7 2,.yes,.yes⟩
private def registered : ExternalEndReview :=
  ⟨oldOrder,spouses.second,third,oldDeal,stamp 2025 8 4,.yes,
    some ⟨oldOrder.order,oldDeal.id,third,stamp 2025 5 6,.no,.no⟩,
    .legacy priorEntry oldDefense oldOrder.order .yes⟩

private def row (findings : List (Branch String)) (id : String) : Bool :=
  findings.any (fun finding => finding.id == id && finding.supported)
private def openGuard (g : Guard) : Bool := !g.established && !g.established false

set_option maxRecDepth 35000
set_option maxHeartbeats 55000000

theorem rights_danger_and_maintenance_danger_have_distinct_causal_grounds :
    declaredInability.nonManagerMayFile.established ∧ abusive.nonManagerMayFile.established ∧
    ({declaredInability with inability := some {danger with exposesThisSpousesFutureRightsToSubstantialDanger := .no}}.managementDanger .inability).established false ∧
    supportBreach.supportDanger.established ∧
    ({supportBreach with maintenance := some {maintenance with substantiallyEndangeredFutureMaintenance := .no}}.supportDanger).established false ∧
    openGuard ({supportBreach with maintenance := some {maintenance with managerBreachedExactlyThisDuty := .unknown}}.supportDanger) := by decide

theorem overindebtedness_requires_actual_shortfall_and_different_spousal_links :
    balance.shortfall = 60000 ∧ threatenedParty.nonManagerAcquisitionDanger.established ∧
    managerPetition.managerAcquisitionDanger.established ∧ managerPetition.nonManagerAcquisitionDanger.established false ∧
    ({managerPetition with indebtedness := some {managerRisk with chargedToDebtorBetweenSpouses := .no}}.managerAcquisitionDanger).established false ∧
    ({managerPetition with indebtedness := some {managerRisk with acquiring := third}}.managerAcquisitionDanger).established false ∧
    openGuard ({managerPetition with indebtedness := some {managerRisk with acquiring := spouses.second}}.managerAcquisitionDanger) ∧
    ({managerPetition with indebtedness := some {managerRisk with
      acquiring := spouses.second
      otherSpousesAcquisitionQualifiesForThisPetition := .yes}}.managerAcquisitionDanger).established ∧
    ({threatenedParty with indebtedness := some {risk with balance.poolAssetsCents := 230000}}.nonManagerAcquisitionDanger).established false := by decide

theorem legally_assigned_management_care_is_its_own_ground :
    underCare.guardianScope.established ∧ underCare.nonManagerMayFile.established ∧
    ({underCare with care := some {care with matter.area := .ordinary "Gesundheitsangelegenheit"}}.guardianScope).established false ∧
    openGuard ({underCare with care := some {care with administrativeScopeForThisCommunity := .unknown}}.guardianScope) := by decide

theorem judgment_issuance_is_separate_from_finality_and_eventual_separation :
    (order.endsBy 450).established false ∧ (order.endsBy 460).established ∧
    row (order.rules 480) "aufhebung-der-guetergemeinschaft-mit-rechtskraft" ∧
    row (order.rules 480) "guetertrennung-fuer-die-zukunft-nach-aufhebung" ∧
    ((order.rules 480).map (·.eventAt)) = [some 460,some 460] ∧
    ({order with issued := .known 218}.endsBy 520).established false ∧
    openGuard ({order with issued := .known 220}.endsBy 520) ∧
    openGuard ({order with becameFinal := {}}.endsBy 520) := by decide

theorem third_party_effect_uses_informed_date_of_act_or_pending_under_assigned_procedure :
    outside.applies.established ∧ outsideJudgment.applies.established ∧ outsideEarlierCase.applies.established false ∧
    ({outside with knowledge := some {revocationKnown with knewOperativeTermination := .no,grosslyNegligentlyUnaware := .yes}}.applies).established ∧
    ({outside with knowledge := some {revocationKnown with knewOperativeTermination := .no}}.applies).established false ∧
    openGuard ({outside with knowledge := some {revocationKnown with atTime := 510}}.applies) := by decide

theorem transitional_entry_can_supply_third_party_effect_but_must_cover_this_final_order :
    registered.byKnowledge.established false ∧ registered.byEntry.established ∧ registered.applies.established ∧
    ({registered with register := .legacy {priorEntry with recorded := .known (stamp 2021 2 2)} oldDefense oldOrder.order .yes}.applies).established false ∧
    openGuard ({registered with register := .legacy priorEntry oldDefense "Anderer Beschluss" .yes}.applies) := by decide

private def demo (id description : String) (rules : List (Branch String)) : PackageCase :=
  ⟨"AU-" ++ id,description,rules,some agreement.contract.asOf,[],[]⟩

def cases : List PackageCase := [
  demo "VERWALTER-ZUR-VERWALTUNG-UNFAEHIG" "Die Unfähigkeit des Verwalters kann die künftigen Rechte des anderen Ehegatten erheblich gefährden."
    declaredInability.rules,
  demo "VERWALTER-MISSBRAUCHT-VERWALTUNGSRECHT" "Der Verwalter missbraucht sein Recht zur Verwaltung. Dadurch können die künftigen Rechte des anderen Ehegatten erheblich gefährdet werden."
    abusive.rules,
  demo "MASSGEBLICHE-GEFAHR-DURCH-MISSBRAUCH-OFFEN" "Der Missbrauch ist belegt. Die Frage der erheblichen künftigen Gefährdung bleibt offen."
    ({abusive with abuse := some {danger with kind := .abuse,exposesThisSpousesFutureRightsToSubstantialDanger := .unknown}}.rules),
  demo "FAMILIENUNTERHALT-VERLETZT-UND-KUENFTIG-GEFAEHRDET" "Eine konkrete Pflicht zum Familienunterhalt ist verletzt und eine erhebliche künftige Gefährdung des Unterhalts ist festgestellt."
    supportBreach.rules,
  demo "UNTERHALTSPFLICHTVERLETZUNG-OHNE-KUENFTIGE-GEFAHR" "Die vergangene Unterhaltspflichtverletzung steht fest. Eine erhebliche künftige Gefährdung des Unterhalts ist ausdrücklich ausgeschlossen."
    ({supportBreach with maintenance := some {maintenance with substantiallyEndangeredFutureMaintenance := .no}}.rules),
  demo "SCHULDEN-DES-VERWALTERS-GEFAEHRDEN-SPAETEREN-ERWERB" "Aus 2.100 Euro Verbindlichkeiten und 1.500 Euro Aktiva ergibt sich ein Fehlbetrag von 600 Euro. Ursächliche Schulden des Verwalters gefährden den späteren Erwerb des anderen Ehegatten erheblich."
    threatenedParty.rules,
  demo "ANTEIL-DES-ANDEREN-EHEGATTEN-TRAEGT-ANTRAG-DES-VERWALTERS" "Die für die Überschuldung ursächlichen Verbindlichkeiten sind im Innenverhältnis dem anderen Ehegatten zugeordnet. Der später gefährdete Erwerb ist festgestellt."
    managerPetition.rules,
  demo "INNENZUORDNUNG-DER-URSACHENSCHULDEN-OFFEN" "Gefährdung und Überschuldung wurden geprüft. Die Innenzuordnung der ursächlichen Verbindlichkeit des anderen Ehegatten ist offen."
    ({managerPetition with indebtedness := some {managerRisk with chargedToDebtorBetweenSpouses := .unknown}}.rules),
  demo "REICHWEITE-FUER-ERWERB-DES-ANDEREN-EHEGATTEN-OFFEN" "Der Verwalter stützt seinen Antrag auf einen gefährdeten Erwerb des anderen Ehegatten. Ob dieser Erwerb den Antrag tragen kann, ist in der Fallakte offen."
    ({managerPetition with indebtedness := some {managerRisk with acquiring := spouses.second}}.rules),
  demo "BETREUUNG-UMFASST-GESAMTGUTSVERWALTUNG" "Die Verwaltung des Gesamtguts ist vom gerichtlich zugewiesenen Aufgabenbereich des Betreuers der Verwalterin erfasst."
    underCare.rules,
  demo "AUFHEBUNGSENTSCHEIDUNG-ERLASSEN-ABER-NOCH-NICHT-RECHTSKRAEFTIG" "Die bezeichnete Aufhebungsentscheidung wurde erlassen. Der Bewertungszeitpunkt liegt noch vor Eintritt ihrer Rechtskraft."
    (order.rules 450),
  demo "AUFHEBUNGSBESCHLUSS-VOR-ENTSTEHUNG-DER-GUETERGEMEINSCHAFT" "Die Zeitangabe zum Erlass liegt vor Entstehung der Gütergemeinschaft, die der Beschluss aufheben soll."
    ({order with issued := .known 218}.rules 520),
  demo "RECHTSKRAFT-BEWIRKT-AUFHEBUNG-UND-KUENFTIGE-GUETERTRENNUNG" "Die konkrete Aufhebungsentscheidung ist rechtskräftig und ihre Folgen werden ab ihrem rechtlich bestimmten Zeitpunkt geprüft."
    (order.rules 480),
  demo "DRITTER-KENNT-AUFHEBUNG-BEI-RECHTSGESCHAEFT" "Der Dritte kannte die rechtskräftige Aufhebung beim maßgeblichen Rechtsgeschäft."
    [outside.rule],
  demo "DRITTER-KENNT-AUFHEBUNG-BEI-RECHTSHAENGIGKEIT" "Der Rechtsstreit endet mit einem rechtskräftigen Urteil. Der Dritte kannte die Aufhebung bei Eintritt der Rechtshängigkeit."
    [outsideJudgment.rule],
  demo "RECHTSHAENGIGKEIT-VOR-RECHTSKRAFT-DER-AUFHEBUNG" "Bei Eintritt der Rechtshängigkeit war die Aufhebung noch nicht rechtskräftig. Die spätere Rechtskraft wird gesondert erfasst."
    [outsideEarlierCase.rule],
  demo "FRUEHERE-KENNTNIS-DER-AUFHEBUNG-OFFEN" "Ein Kenntnisbeleg betrifft einen späteren Zeitpunkt. Die Kenntnis beim maßgeblichen Rechtsgeschäft ist offen."
    [{outside with knowledge := some {revocationKnown with atTime := 510}}.rule],
  ⟨"AU-FORTWIRKENDER-ALTREGISTEREINTRAG-ZUR-AUFHEBUNG",
    "Im synthetischen Übergangsfall ist die rechtskräftige Aufhebung durch die belegte alte Eintragung erfasst. Das spätere Rechtsgeschäft und die Erhebung der Einwendung halten die Übergangsgrenzen ein.",
    [registered.rule],some registered.assessment,[],[]⟩]

def package : Package :=
  ⟨"community-judicial-termination","Antrag, gerichtliche Aufhebung und Wirkung gegenüber Dritten (§§ 1447–1449 BGB)",cases⟩

end GermanLegalLean.BGB.CommunityTerminationCases
