import GermanLegalLean.Statutes.BGB.CommunitySoleApproval

namespace GermanLegalLean.BGB.CommunitySoleApprovalCases

open FamilySupport MarriageContracts MarriageContractCare MarriageContractEffects
open CommunityAssetHoldings CommunitySoleManagement CommunitySoleApproval
open MarriageImpediments (Key)
open MaritalPropertyApproval (Notice Demand)

private def spouses : Key := ⟨"Ehe SV11","Nora Heim","Basel Elias"⟩
private def couple : Couple := ⟨spouses,200,600,.yes,.yes,.no⟩
private def marriageContract : MarriageContracts.Contract :=
  ⟨spouses,"Ehevertrag M7",.known 200,600,.existing couple,.yes,.yes⟩
private def terms : Terms := ⟨marriageContract.id,"Vereinbarung der Gütergemeinschaft",.yes,[.chooseCommunity],.yes⟩
private def recording : JointRecording := ⟨marriageContract.id,"Gemeinsamer Termin","Notarin Hoff","Urkunde B15",
  ⟨spouses.first,spouses.first,"Gemeinsamer Termin",.known 200,.yes⟩,
  ⟨spouses.second,spouses.second,"Gemeinsamer Termin",.known 200,.yes⟩,.yes⟩
private def side (name : String) : SpouseParticipation :=
  ⟨name,name,.personally,⟨some 55,.no,.no,.no,.no,.no⟩,.noneApplicable .yes⟩
private def agreement : OperativeAgreement := ⟨marriageContract,terms,.jointNotarial recording,
  side spouses.first,side spouses.second,.noRestrictiveReferrals .yes,.known 200,.yes,.yes,.yes⟩
private def community : Community := ⟨agreement,300,.yes⟩
private def manager : SoleManagement :=
  ⟨community,.sole spouses.first "Alleinverwaltung der Ehefrau" .yes,spouses.first,spouses.second⟩
private def outsider := "Grundstücksgesellschaft Tal"
private def plot : Classification := ⟨community,
  ⟨spouses,marriageContract.id,"Grundstück L71",spouses.first,"Zugeordnetes Grundstücksrecht",.initial .yes,.yes,.yes,.yes⟩,[],.yes⟩
private def obligation : Transaction :=
  ⟨manager,"Kaufverpflichtung V43","Akte V43",plot.asset.id,.undertaking,.no,.land plot .yes,.excludesGiftFromPool .yes,.yes⟩
private def dispose : Transaction := {obligation with id := "Verfügung S64",stage := .disposition}
private def knowledge : ThirdKnowledge := ⟨obligation.id,outsider,300,.no,.no,.no⟩
private def pending : ContractReview :=
  ⟨obligation,outsider,350,.yes,.expresslyMissing .yes,.noneTraced .yes,some knowledge,[],.yes⟩
private def note (id sender recipient : String) (time : Tick) : Notice :=
  ⟨obligation.id,id,sender,recipient,Stamp.known time,.yes⟩
private def internalApproval := Change.spousesDeclaration .approval (note "Genehmigung A1" spouses.second spouses.first 320)
private def exteriorApproval := Change.spousesDeclaration .approval (note "Genehmigung A2" spouses.second outsider 365)
private def exteriorBeforeDemand := Change.spousesDeclaration .approval (note "Genehmigung A3" spouses.second outsider 330)
private def refusal := Change.spousesDeclaration .refusal (note "Verweigerung N18" spouses.second outsider 330)
private def withdrawal := Change.thirdWithdrawal (note "Widerruf P7" outsider spouses.first 315)
private def request : Demand := ⟨note "Beschaffungsaufforderung A21" outsider spouses.first 340,.yes,some 400,.yes⟩
private def requiredReply : ContractReview := {pending with demand := .recorded request,file := [internalApproval]}
private def unrelated := Change.spousesDeclaration .refusal
  {note "Fremde Verweigerung" spouses.second outsider 340 with contract := "Fremder Vertrag"}
private def court : SubstituteOrder := ⟨spouses,obligation.id,"Familiengericht M16","Beschluss F6",.known 360,.yes,.yes⟩
private def courtNotice (atTime : Tick) : CommunitySoleApproval.Change :=
  .reportedSubstitution court (note "Mitteilung Gerichtsbeschluss" spouses.first outsider atTime) .yes .unknown
private def courtNoticeMadeAt (emission : Tick) (sequence : Evidence) : CommunitySoleApproval.Change :=
  .reportedSubstitution court
    {note "Mitteilung Gerichtsbeschluss" spouses.first outsider 385 with stamp.madeAt := emission} .yes sequence
private def assessedCourt (notice : CommunitySoleApproval.Change) : ContractReview :=
  {requiredReply with assessment := 410,file := [.courtSubstitution court,notice]}
private def approved : PriorAssent := ⟨spouses,dispose.id,spouses.second,.known 294,.yes⟩
private def unilateral : UnilateralReview := ⟨dispose,.expresslyMissing .yes,.yes⟩
private def claim : JudicialAssertion := ⟨dispose,plot,spouses.second,outsider,"Geltendmachung für die Gemeinschaft",
  440,.expresslyMissing .yes,.yes,.yes,.yes⟩

private def row (rows : List (Branch String)) (name : String) : Bool :=
  rows.any (fun b => b.id == name && b.supported)
private def openGuard (g : Guard) : Bool := !g.established && !g.established false

set_option maxRecDepth 29000
set_option maxHeartbeats 48000000

theorem missing_consent_on_formed_contract_is_pending_while_refusal_causes_ineffectiveness :
    pending.pending.established ∧
    openGuard {pending with priorPermission := .unknown}.pending ∧
    ({pending with contractEstablished := .no}.pending).established false ∧
    row {pending with file := [refusal]}.rules "gesamtgutsvertrag-wegen-verweigerung-unwirksam" ∧
    ({pending with file := [refusal]}.pending).established false := by decide

theorem procurement_demand_displaces_only_internal_decision_and_sets_deadline :
    row {pending with file := [internalApproval]}.rules "gesamtgutsvertrag-genehmigung-wirksam" ∧
    requiredReply.pending.established ∧
    row requiredReply.rules "aufforderung-macht-entscheidung-gegenueber-verwalter-unwirksam" ∧
    row {requiredReply with assessment := 410,file := [internalApproval,exteriorApproval]}.rules "gesamtgutsvertrag-genehmigung-wirksam" ∧
    ( {requiredReply with assessment := 410}.deemedRefused ).established ∧
    ({requiredReply with file := [exteriorBeforeDemand]}.requestAt
      ({requiredReply with file := [exteriorBeforeDemand]}.qualifiesToDemand) 350).established false ∧
    row {requiredReply with assessment := 410,file := [internalApproval,unrelated,exteriorApproval]}.rules
      "gesamtgutsvertrag-genehmigung-wirksam" ∧
    openGuard {pending with demand := .recorded {request with
      notice := {request.notice with contract := "Fremder Vertrag"}}}.pending := by decide

theorem absence_of_a_legally_determined_deadline_or_timely_contact_can_change_the_result :
    (assessedCourt (courtNotice 385)).deemedRefused.established false ∧
    row (assessedCourt (courtNotice 385)).rules "gerichtliche-ersetzung-dem-dritten-rechtzeitig-mitgeteilt" ∧
    (assessedCourt (courtNotice 400)).deemedRefused.established ∧
    row (assessedCourt (courtNotice 400)).rules "gerichtliche-ersetzung-mangels-rechtzeitiger-mitteilung-unwirksam" ∧
    ({court with competentFamilyCourtForThisOrder := .no}.bound requiredReply 410).established false ∧
    ({court with granted := .known 290}.bound requiredReply 410).established false ∧
    openGuard ({requiredReply with
      assessment := 410
      demand := .recorded {request with deadlineEstablishedForThisReceipt := .unknown}}.deemedRefused) := by decide

theorem a_court_order_must_exist_before_the_announcement_is_made :
    !(row (assessedCourt (courtNoticeMadeAt 355 .unknown)).rules
      "gerichtliche-ersetzung-dem-dritten-rechtzeitig-mitgeteilt") ∧
    openGuard (assessedCourt (courtNoticeMadeAt 355 .unknown)).deemedRefused ∧
    !(row (assessedCourt (courtNoticeMadeAt 360 .unknown)).rules
      "gerichtliche-ersetzung-dem-dritten-rechtzeitig-mitgeteilt") ∧
    row (assessedCourt (courtNoticeMadeAt 360 .yes)).rules
      "gerichtliche-ersetzung-dem-dritten-rechtzeitig-mitgeteilt" := by decide

theorem knowledge_of_community_is_distinct_from_claimed_consent_and_its_known_absence :
    row {pending with file := [withdrawal]}.rules "dritter-hat-gesamtgutsvertrag-widerrufen" ∧
    ({pending with knowledge := some {knowledge with knewOperativeCommunity := .yes}}.knowledgeGuard).established false ∧
    ({pending with knowledge := some {knowledge with
      knewOperativeCommunity := .yes
      managerFalselyClaimedOtherSpousesConsent := .yes}}.knowledgeGuard).established ∧
    ({pending with knowledge := some {knowledge with
      knewOperativeCommunity := .yes
      managerFalselyClaimedOtherSpousesConsent := .yes
      knewRequiredConsentAbsent := .yes}}.knowledgeGuard).established false ∧
    !(row {pending with assessment := 420,file := [withdrawal,exteriorApproval]}.rules
      "gesamtgutsvertrag-genehmigung-wirksam") := by decide

theorem unilateral_invalidation_and_later_judicial_assertion_are_different_legal_effects :
    unilateral.invalid.established ∧
    ({unilateral with priorPermission := .given approved}.invalid).established false ∧
    openGuard ({unilateral with priorPermission := .unknown}.invalid) ∧
    claim.allowed.established ∧
    row claim.rules "verwalter-muss-am-gesamtgutsstreit-nicht-mitwirken" ∧
    ({claim with claimant := spouses.first}.allowed).established false ∧
    ({claim with priorPermission := .given approved}.allowed).established false ∧
    ({claim with noLaterApprovalThroughAssessment := .no}.allowed).established false ∧
    openGuard {claim with noLaterApprovalThroughAssessment := .unknown}.allowed := by decide

private def demo (id description : String) (rules : List (Branch String)) : PackageCase :=
  ⟨"VG-" ++ id,description,rules,some marriageContract.asOf,[],[]⟩

def cases : List PackageCase := [
  demo "ANHAENGIGER-GENEHMIGUNGSZUSTAND" "Der Vertrag eines Alleinverwalters wurde ohne erforderliche Einwilligung geschlossen. Die Genehmigung steht aus."
    pending.rules,
  demo "VERWEIGERUNG-DER-GENEHMIGUNG" "Der andere Ehegatte verweigert dem Vertragspartner die Genehmigung ausdrücklich."
    ({pending with file := [refusal]}.rules),
  demo "FRUEHERE-GENEHMIGUNG-GEGENUEBER-VERWALTER" "Die vor der Aufforderung nur gegenüber dem Verwalter erklärte Genehmigung fällt mit Aufforderung weg."
    requiredReply.rules,
  demo "GENEHMIGUNG-GEGENUEBER-DRITTEM-IN-FRIST" "Der andere Ehegatte erklärt sich wirksam gegenüber dem Dritten innerhalb der rechtlich bestimmten Zweiwochenfrist."
    ({requiredReply with assessment := 410,file := [internalApproval,exteriorApproval]}.rules),
  demo "VERWEIGERUNG-ZU-FREMDEM-VERTRAG" "Die zum Zeitpunkt der Aufforderung erklärte Verweigerung betrifft einen anderen Vertrag. Für diesen Vertrag geht die Genehmigung fristgerecht zu."
    ({requiredReply with assessment := 410,file := [internalApproval,unrelated,exteriorApproval]}.rules),
  demo "GENEHMIGUNG-FEHLT-NACH-FRIST" "Die Zweiwochenfrist nach Empfang ist nachweislich abgelaufen. Die vollständige Verfahrensakte enthält keine rechtzeitige Genehmigung."
    ({requiredReply with assessment := 410}.rules),
  demo "FRISTENDE-OFFEN" "Die Aufforderung wurde empfangen. Ob die rechtlich noch zu berechnende Zweiwochenfrist abgelaufen ist, bleibt offen."
    ({requiredReply with assessment := 410,demand := .recorded {request with deadlineEstablishedForThisReceipt := .unknown}}.rules),
  demo "GERICHTSBESCHLUSS-FRISTGERECHT-MITGETEILT" "Dem Dritten wurde der einschlägige gerichtliche Ersetzungsbeschluss innerhalb der Zweiwochenfrist mitgeteilt."
    (assessedCourt (courtNotice 385)).rules,
  demo "GERICHTSBESCHLUSS-VERSPAETET-MITGETEILT" "Die Mitteilung des Ersetzungsbeschlusses ging erst nach Ablauf der rechtlich bestimmten Zweiwochenfrist zu."
    (assessedCourt (courtNotice 400)).rules,
  demo "MITTEILUNG-ABGEGEBEN-BEVOR-BESCHLUSS-EXISTIERTE" "Die behauptete Mitteilung ging innerhalb der Frist zu. Bei ihrer Abgabe war der darin angeblich mitgeteilte Beschluss noch gar nicht ergangen."
    (assessedCourt (courtNoticeMadeAt 355 .unknown)).rules,
  demo "DRITTER-WIDERRUFT-BEI-UNBEKANNTER-GUETERGEMEINSCHAFT" "Der Dritte kannte die Gütergemeinschaft bei Vertragsschluss tatsächlich nicht. Der Widerruf geht vor einer Genehmigung wirksam zu."
    ({pending with file := [withdrawal]}.rules),
  demo "DRITTER-WEISS-VOM-EINWILLIGUNGSMANGEL" "Dem Dritten sind bei Vertragsschluss Gütergemeinschaft und fehlende Einwilligung bekannt. Die behauptete Einwilligung ist als wahrheitswidrig belegt."
    ({pending with knowledge := some {knowledge with
      knewOperativeCommunity := .yes
      managerFalselyClaimedOtherSpousesConsent := .yes
      knewRequiredConsentAbsent := .yes},file := [withdrawal]}.rules),
  demo "BEKANNTE-GUETERGEMEINSCHAFT-BEI-FALSCHER-BEHAUPTUNG" "Der Dritte kennt die Gütergemeinschaft. Der Verwalter versichert ihm wahrheitswidrig eine vorhandene Einwilligung. Der Dritte kennt die fehlende Einwilligung nicht."
    ({pending with knowledge := some {knowledge with
      knewOperativeCommunity := .yes
      managerFalselyClaimedOtherSpousesConsent := .yes}}.rules),
  demo "EINSEITIGES-GESCHAEFT-BEI-FEHLENDER-EINWILLIGUNG" "Ein wirksam abgegebenes einseitiges Rechtsgeschäft erfordert für das Gesamtgut die Einwilligung des anderen Ehegatten, die nach vollständiger Prüfung fehlt."
    [unilateral.rule],
  demo "EINSEITIGES-GESCHAEFT-EINWILLIGUNG-OFFEN" "Die Einwilligung zum einseitigen Gesamtgutsgeschäft ist noch nicht ermittelt."
    [{unilateral with priorPermission := .unknown}.rule],
  demo "EHEGATTE-VERFOLGT-GESAMTGUTSRECHT-SELBST" "Der andere Ehegatte will ein Recht des Gesamtguts aus einer ohne notwendige Zustimmung erfolgten Verfügung gegen den Dritten gerichtlich geltend machen."
    claim.rules,
  demo "EHEGATTE-NACH-ERTEILTER-ZUSTIMMUNG" "Der andere Ehegatte hatte der Verfügung durch den Verwalter vorab zugestimmt."
    ({claim with priorPermission := .given approved}.rules),
  demo "NACHTRAEGLICHE-GENEHMIGUNG-DER-VERFUEGUNG-OFFEN" "Es ist noch ungeklärt, ob der andere Ehegatte die Verfügung bis zur Prüfung nachträglich genehmigt hat."
    ({claim with noLaterApprovalThroughAssessment := .unknown}.rules)]

def package : Package :=
  ⟨"community-sole-approval","Genehmigung, Vertragswiderruf und Geltendmachung von Gesamtgutsrechten (§§ 1427–1428 BGB)",cases⟩

end GermanLegalLean.BGB.CommunitySoleApprovalCases
