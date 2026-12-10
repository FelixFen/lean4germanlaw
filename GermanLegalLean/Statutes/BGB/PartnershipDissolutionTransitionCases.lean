import GermanLegalLean.Statutes.BGB.PartnershipDissolutionTransition
import GermanLegalLean.Statutes.BGB.Package

namespace GermanLegalLean.BGB.PartnershipDissolutionTransitionCases

open PartnershipFormationAndSeat (Company Ref)
open PartnershipDissolutionGrounds (AdditionalGround ContractCause)
open PartnershipDissolutionTransition
open PerformanceBreach (Occurrence)
open Obligations (Datum)

private def event (id : String) (time : Tick) : Occurrence := ⟨id,time,.yes⟩

private def base (why : Trigger := .death) : Transition :=
  let ref : Ref := ⟨"Schleusen GbR","Vertrag der Schleusen GbR V5"⟩
  let formation := event "Gesellschaftsvertrag V5" 100
  let company : Company := ⟨⟨ref,formation,["Ada","Bela","Clara"],"Wartung der Schleuse",800,.yes,.yes,.yes⟩,
      .found (some ⟨ref,formation,.yes,.unknown,.yes,.no,.unknown⟩),.found none⟩
  let (id, contracted) := match why with
    | .death => ("Tatsächlicher Tod von Ada",ContractCause.death "Ada" .yes)
    | .memberInsolvency => ("Wirksame Insolvenzeröffnung gegen Ada 5 IN 76",ContractCause.memberInsolvency "Ada" .yes)
  let ground : AdditionalGround := ⟨⟨ref,event id 300,.unknown⟩,"§ 6 GG in V5",contracted,.yes,.yes⟩
  ⟨company,ground,⟨ref,300,["Ada","Bela","Clara"],.yes⟩,.yes⟩

private def heir (t : Transition) : Heir := ⟨t.key,"Ada","Erbengemeinschaft von Dana und Emil",.yes⟩

private def received (t : Transition) (recipient : String) (time : Tick) (prompt : Evidence := .yes) : NoticeReceipt :=
  ⟨t.key,(heir t).legalHeirOrJointEstate,recipient,event s!"Zugang der Todesanzeige an {recipient}" time,.yes,prompt,.unknown⟩

private def cleanNotices (t : Transition) : Datum NoticeRecord := .found ⟨[received t "Bela" 308,received t "Clara" 315],.yes⟩

private def action (t : Transition) : PendingMeasure :=
  ⟨t.key,"Laufende Dichtung der Bergschleuse",event "Konkrete Fortführungsmöglichkeit A11" 320,.companyAssets,.yes,.yes,.yes,.unknown⟩

private def window (t : Transition) : Interim :=
  ⟨t.key,(action t).business,.found (.able (event "Gesicherte gemeinsame Ersatzversorgung W14" 350) .yes),.unknown,.unknown⟩

private def grant (t : Transition) (who : String) (power : Capacity := .management) : Grant :=
  ⟨t.key,who,"Befugnisklausel § 4 V5",(action t).business,power,.yes,.yes⟩

private def other : OtherPartner := ⟨"Bela",.yes⟩
private def external (t : Transition) : OtherPartner := ⟨if t.member == some "Ada" then "Insolvenzverwalter Frank" else "Ada",.no⟩

private def emit (id subject outcome : String) (source : String) (g : Guard) (time : Tick) : Branch String :=
  ⟨id,[source],subject,outcome,g,if g.established then some time else none⟩

private def review (id description : String) (t : Transition) (notices : Datum NoticeRecord)
    (m : PendingMeasure) (i : Interim) (p : OtherPartner := other) (heirActualGrant : Option Grant := none)
    (statutory : Option StatutoryScope := none) : PackageCase :=
  let h := heir t
  let subject := t.company.formation.ref.company ++ " · " ++ t.key.event
  let why := match t.ground.cause with | .memberInsolvency _ _ => .memberInsolvency | _ => .death
  let authority := match statutory with
    | some given => p.mayExercise t why m i .management (.statutory given)
    | none => p.dutyAndAuthority t why m i (grant t p.name) .management
  let previous := if statutory.isSome then none else some (grant t p.name)
  let knownRepresentation : BasisOfAuthority := .statutory ⟨t.key,p.name,m.business,.representation,.unknown⟩
  let heirAuthority := h.retainsPower t m i (heirActualGrant.getD (grant t "Ada")) .management
  ⟨"V730-" ++ id,description,[
    emit "730-heir-owes-prompt-notification" (subject ++ " · " ++ h.legalHeirOrJointEstate)
      "Der Erbe muss den anderen Gesellschaftern den Tod dieses Gesellschafters unverzüglich anzeigen." noticeSource (h.owesNotification t) t.key.time,
    ⟨"730-all-other-partners-were-promptly-notified",[noticeSource],subject ++ " · " ++ String.intercalate ", " t.otherPartners,
      "Spätestens zum ausgewiesenen Zeitpunkt ist für sämtliche anderen Gesellschafter ein unverzüglicher rechtlicher Zugang belegt.",
      h.notifiedEveryonePromptly t notices,h.notificationCompletion t notices⟩,
    emit "730-heir-owes-provisional-continuance-of-actual-ongoing-business" (subject ++ " · " ++ m.business)
      "Der Erbe muss bei der konkret belegten Gefahr dieses laufende Geschäft vorläufig fortführen." heirDutySource
      (h.owesContinuation t m i) m.review.atTime,
    emit "730-heir-retains-matched-contractual-management-power" (subject ++ " · " ++ m.business)
      "Die konkret zugeordnete vertragliche Geschäftsführungsbefugnis des Erblassers bleibt hier zur vorläufigen Fortführung bestehen." inheritedPowerSource heirAuthority m.review.atTime,
    emit "730-heir-retains-matched-contractual-representation-power" (subject ++ " · " ++ m.business)
      "Die konkret zugeordnete vertragliche Vertretungsbefugnis des Erblassers bleibt hier zur vorläufigen Fortführung bestehen." inheritedPowerSource
      (h.retainsPower t m i (grant t "Ada" .representation) .representation) m.review.atTime,
    emit "730-other-partner-owes-provisional-continuance" (subject ++ " · " ++ p.name ++ " · " ++ m.business)
      "Der andere Gesellschafter ist zur konkret geprüften vorläufigen Fortführung verpflichtet." (otherSource why)
      (p.owesContinuation t why m i previous) m.review.atTime,
    emit "730-other-partner-has-statutory-emergency-entitlement" (subject ++ " · " ++ p.name ++ " · " ++ m.business)
      "Der andere Gesellschafter ist für dieses Geschäft und Gefahrenzeitfenster gesetzlich zur einstweiligen Fortführung berechtigt." (otherSource why)
      (p.entitledToContinue t why m i previous) m.review.atTime,
    emit "730-other-partner-has-provisional-management-power" (subject ++ " · " ++ p.name ++ " · " ++ m.business)
      "Der andere Gesellschafter ist in der geprüften Rolle zur konkret geprüften vorläufigen Geschäftsführung befugt." (otherSource why) authority m.review.atTime,
    emit "730-other-partner-has-provisional-representation-power" (subject ++ " · " ++ p.name ++ " · " ++ m.business)
      "Der andere Gesellschafter ist aufgrund der konkret geprüften eigenständigen Befugnis zur Vertretung bei dieser Maßnahme berechtigt." (otherSource why)
      (p.mayExercise t why m i .representation knownRepresentation previous) m.review.atTime
  ],some t.company.formation.asOf,[],[
    "Der bestätigte Todes- oder Insolvenzzeitpunkt und die einschlägige Vertragsklausel sind getrennt vom Bedarf an vorläufiger Fortführung. Erbenstellung, Gefahr und rechtliche Beurteilung der unverzüglichen Anzeige sind ausdrücklich als Fallbelege gesetzt."]⟩

set_option maxRecDepth 17600
set_option maxHeartbeats 1000000

theorem heir_owes_notice_independent_of_danger_and_all_accesses_matter :
    let t := base .death
    ((heir t).notifiedEveryonePromptly t (cleanNotices t)).established = true ∧
    ((heir t).notifiedEveryonePromptly t (.found ⟨[received t "Bela" 308],.yes⟩)).established false = true ∧
    ((heir t).notifiedEveryonePromptly t (.found ⟨[received t "Bela" 308],.unknown⟩)).established false = false ∧
    ((heir t).owesNotification t).established = true ∧
    ((heir t).owesContinuation t {action t with delayingThisMeasureEndangersTarget := .no} (window t)).established false = true := by decide +kernel

theorem receipt_time_ignores_foreign_notices_and_preserves_a_conflict_about_the_same_notice :
    let t := base .death
    let first := received t "Bela" 308
    let second := received t "Clara" 315
    let foreign := received t "Fremde Person" 600
    (heir t).notificationCompletion t (.found ⟨[first,second,foreign],.yes⟩) = some 315 ∧
    ((heir t).notifiedEveryonePromptly t (.found ⟨[first,second,{second with withoutCulpableDelayInThisCase := .no}],.yes⟩)).premises.any
      (fun p => p.evidence == Evidence.disputed) = true := by decide +kernel

theorem continued_duty_requires_ongoing_business_danger_and_unavailable_joint_alternative :
    let t := base .death
    ((heir t).owesContinuation t (action t) (window t)).established = true ∧
    ((heir t).owesContinuation t {action t with inProgressAtTrigger := .no} (window t)).established false = true ∧
    ((heir t).owesContinuation t {action t with review := event "Spätere Maßnahme" 370} (window t)).established false = true ∧
    ((heir t).owesContinuation t (action t) {window t with availability := .unknown}).established false = false := by decide +kernel

theorem continued_management_and_representation_require_the_correct_contractual_power :
    let t := base .death
    ((heir t).retainsPower t (action t) (window t) (grant t "Ada") .management).established = true ∧
    ((heir t).retainsPower t (action t) (window t) (grant t "Ada" .representation) .representation).established = true ∧
    ((heir t).retainsPower t (action t) (window t) (grant t "Bela") .management).established false = true ∧
    ((heir t).retainsPower t (action t) (window t) (grant t "Ada") .representation).established false = true := by decide +kernel

theorem remaining_partner_uses_own_position_and_own_contractual_scope :
    let t := base .death
    (other.dutyAndAuthority t .death (action t) (window t) (grant t "Bela") .management).established = true ∧
    (other.dutyAndAuthority t .death (action t) (window t) (grant t "Ada") .management).established false = true ∧
    (other.dutyAndAuthority t .death (action t) (window t) {grant t "Bela" with matchedIndividualScope := .unknown} .management).established false = false := by decide +kernel

theorem member_insolvency_extends_only_the_other_partners_route :
    let t := base .memberInsolvency
    (other.dutyAndAuthority t .memberInsolvency (action t) (window t) (grant t "Bela") .management).established = true ∧
    ((heir t).owesNotification t).established false = true ∧
    ((heir t).retainsPower t (action t) (window t) (grant t "Ada") .management).established false = true ∧
    ((external t).dutyAndAuthority t .memberInsolvency (action t) (window t) (grant t (external t).name) .management).established false = true := by decide +kernel

theorem other_partners_statutory_duty_is_independent_of_a_particular_contractual_grant :
    let t := base .death
    let v := base .memberInsolvency
    let legal : StatutoryScope := ⟨t.key,"Bela",(action t).business,.management,.yes⟩
    (other.owesContinuation t .death (action t) (window t)).established = true ∧
    (other.entitledToContinue t .death (action t) (window t)).established = true ∧
    (other.dutyAndAuthority t .death (action t) (window t) {grant t "Bela" with specificallyHeldAtTrigger := .no} .management).established false = true ∧
    (other.mayExercise t .death (action t) (window t) .management (.statutory legal)).established = true ∧
    (other.mayExercise t .death (action t) (window t) .representation (.statutory legal)).established false = true ∧
    (other.owesContinuation v .memberInsolvency (action v) (window v) (some (grant v "Bela"))).established = true ∧
    (other.entitledToContinue v .memberInsolvency (action v) (window v) (some (grant v "Bela"))).established = true ∧
    (other.mayExercise v .memberInsolvency (action v) (window v) .management (.statutory ⟨v.key,"Bela",(action v).business,.management,.unknown⟩)).established false = false := by decide +kernel

theorem personal_insolvency_requires_the_matching_prior_contractual_scope_for_both_ground_effects :
    let t := base .memberInsolvency
    let right := grant t "Bela"
    let unknownDuty := other.owesContinuation t .memberInsolvency (action t) (window t)
    let unknownPower := other.entitledToContinue t .memberInsolvency (action t) (window t)
    unknownDuty.established = false ∧ unknownDuty.established false = false ∧
    unknownPower.established = false ∧ unknownPower.established false = false ∧
    (other.owesContinuation t .memberInsolvency (action t) (window t) (some {right with specificallyHeldAtTrigger := .no})).established false = true ∧
    (other.entitledToContinue t .memberInsolvency (action t) (window t) (some right)).established = true := by decide +kernel

def package : Package := ⟨"partnership-dissolution-transition","Vorläufige Fortführung bei Tod oder Insolvenz eines GbR-Gesellschafters",[
  (let t := base .death
   review "tod-vollstaendige-anzeige-und-notgeschaeft" "Nach dem gesellschaftsvertraglichen Auflösungsfall erreichte die unverzügliche Anzeige beide anderen Mitglieder. Eine schon laufende Sicherungsmaßnahme duldet keinen Aufschub." t (cleanNotices t) (action t) (window t)),
  (let t := base .death
   review "nicht-alle-empfaenger" "Die vollständig geprüfte Akte belegt den Zugang nur bei einem der beiden anderen Gesellschafter." t (.found ⟨[received t "Bela" 308],.yes⟩) (action t) (window t)),
  (let t := base .death
   review "unvollstaendige-zugangsakte" "Ein Zugang ist geklärt. Die Akte enthält keine vollständigen Angaben zu den übrigen Gesellschaftern." t (.found ⟨[received t "Bela" 308],.unknown⟩) (action t) (window t)),
  (let t := base .death
   review "zweite-anzeige-verspaetet" "Die zweite Todesanzeige ist bei vollständig geklärtem Zugang rechtlich als schuldhaft verzögert bestimmt." t (.found ⟨[received t "Bela" 308,received t "Clara" 370 .no],.yes⟩) (action t) (window t)),
  (let t := base .death
   review "keine-gefahr-bei-aufschub" "Die Todesanzeige bleibt geschuldet. Der Aufschub dieses Geschäfts führt nach geprüftem Sachverhalt zu keiner Gefahr." t (cleanNotices t) {action t with delayingThisMeasureEndangersTarget := .no} (window t)),
  (let t := base .death
   review "keine-laufende-massnahme" "Die geplante Maßnahme wäre ein neues Geschäft. Eine allgemeine Fortführungsvollmacht ist aus der Notlage nicht ableitbar." t (cleanNotices t) {action t with inProgressAtTrigger := .no} (window t)),
  (let t := base .death
   review "anderweitige-fuersorge-schon-moeglich" "Die zuständigen Personen konnten bereits gemeinsam eine andere Versorgung treffen, als die konkrete Handlung geprüft wurde." t (cleanNotices t) {action t with review := event "Spätere Maßnahme" 370} (window t)),
  (let t := base .death
   review "anderweitige-fuersorge-offen" "Die Gefahr ist belegt. Wann eine andere gemeinsame Versorgung tatsächlich möglich war, bleibt offen." t (cleanNotices t) (action t) {window t with availability := .unknown}),
  (let t := base .death
   review "fremde-erblasserbefugnis" "Die für die Geschäftsführung vorgelegte vertragliche Befugnis gehörte einem anderen Gesellschafter. Die Vertretungsbefugnis des Erblassers wird gesondert geprüft." t (cleanNotices t) (action t) (window t) other (some (grant t "Bela"))),
  (let t := base .memberInsolvency
   review "mitgliedsinsolvenz-andere-partner" "Die Vertragsklausel führt bei der tatsächlich wirksamen Insolvenz eines Gesellschafters zur Auflösung. Der andere Gesellschafter handelt in seinem bisherigen Vertragsumfang." t .unknown (action t) (window t)),
  (let t := base .death
   review "tod-gesetzliche-notgeschaeftsfuehrung" "Für Bela greift der konkret geprüfte gesetzliche Geschäftsführungsumfang. Eine besondere Vertragsdelegation fehlt, und die Befugnis zur Außenvertretung bleibt gesondert offen." t (cleanNotices t) (action t) (window t) other none
     (some ⟨t.key,"Bela",(action t).business,.management,.yes⟩)),
  (let t := base .memberInsolvency
   review "mitgliedsinsolvenz-umfang-offen" "Beim Insolvenzfall ist nicht belegt, ob dem anderen Gesellschafter für das konkrete laufende Geschäft vorher die einschlägige Kompetenz im Gesellschaftsvertrag übertragen war. Seine Grundbefugnis und Pflicht bleiben dafür offen." t .unknown (action t) (window t) other none
     (some ⟨t.key,"Bela",(action t).business,.management,.unknown⟩)),
  (let t := base .memberInsolvency
   review "mitgliedsinsolvenz-verwalter" "Der Insolvenzverwalter ist kein anderer Gesellschafter. Seine behauptete Fortführungsbefugnis aus § 730 Abs. 2 wird konkret geprüft." t .unknown (action t) (window t) (external t))
]⟩

end GermanLegalLean.BGB.PartnershipDissolutionTransitionCases
