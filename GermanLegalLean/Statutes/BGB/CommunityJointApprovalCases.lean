import GermanLegalLean.Statutes.BGB.CommunityJointApproval

namespace GermanLegalLean.BGB.CommunityJointApprovalCases

open FamilySupport MarriageContracts MarriageContractCare MarriageContractEffects
open CommunityAssetHoldings CommunityJointManagement CommunityJointApproval
open MarriageImpediments (Key)
open MaritalPropertyApproval (Notice Demand)
open CommunitySoleApproval (ThirdKnowledge SubstituteOrder)

private def spouses : Key := ⟨"Ehe VF14","Sofia Wagner","Basil Mann"⟩
private def couple : Couple := ⟨spouses,190,610,.yes,.yes,.no⟩
private def contract : MarriageContracts.Contract :=
  ⟨spouses,"Ehevertrag Z71",.known 190,610,.existing couple,.yes,.yes⟩
private def terms : Terms := ⟨contract.id,"Gütergemeinschaft H3",.yes,[.chooseCommunity],.yes⟩
private def instrument : JointRecording := ⟨contract.id,"Termin L78","Notarin A3","Urkunde D18",
  ⟨spouses.first,spouses.first,"Termin L78",.known 190,.yes⟩,⟨spouses.second,spouses.second,"Termin L78",.known 190,.yes⟩,.yes⟩
private def participates (person : String) : SpouseParticipation :=
  ⟨person,person,.personally,⟨some 58,.no,.no,.no,.no,.no⟩,.noneApplicable .yes⟩
private def agreement : OperativeAgreement :=
  ⟨contract,terms,.jointNotarial instrument,participates spouses.first,participates spouses.second,
    .noRestrictiveReferrals .yes,.known 200,.yes,.yes,.yes⟩
private def jointAt (time : Tick) : JointManagement :=
  ⟨⟨agreement,time,.yes⟩,.joint "Gemeinsame Verwaltung S51" .yes⟩
private def right : Classification := ⟨(jointAt 300).community,
  ⟨spouses,contract.id,"Forderung E9",spouses.first,"Gemeinsame Forderung aus bezeichnetem Schuldverhältnis",
    .initial .yes,.yes,.yes,.yes⟩,[],.yes⟩
private def transaction := "Abtretungsvertrag K17"
private def disposition : CommunityJointApproval.Disposition := ⟨jointAt 300,transaction,right,spouses.first,spouses.second,.known 300,
  .reviewed transaction spouses.second 300 .no,.yes,.yes⟩
private def stranger := "Forderungskäufer GmbH"
private def ignorance : ThirdKnowledge := ⟨transaction,stranger,300,.no,.no,.no⟩
private def pending : DispositionContract :=
  ⟨disposition,stranger,370,.yes,.noneTraced .yes,some ignorance,[],.yes,none,none⟩
private def msg (id sender recipient : String) (time : Tick) : Notice := ⟨transaction,id,sender,recipient,.known time,.yes⟩
private def request : Demand := ⟨msg "Aufforderung B3" stranger spouses.first 330,.yes,some 380,.yes⟩
private def firstApproval : CommunitySoleApproval.Change := .spousesDeclaration .approval (msg "Genehmigung R4" spouses.second spouses.first 320)
private def laterApproval : CommunitySoleApproval.Change := .spousesDeclaration .approval (msg "Genehmigung D4" spouses.second stranger 365)
private def refusal : CommunitySoleApproval.Change := .spousesDeclaration .refusal (msg "Verweigerung F7" spouses.second stranger 360)
private def revoked : CommunitySoleApproval.Change := .thirdWithdrawal (msg "Widerruf G11" stranger spouses.first 310)
private def awaitingReply : DispositionContract := {pending with demand := .recorded request,file := [firstApproval]}
private def uncalculatedDeadline := {request with deadlineEstablishedForThisReceipt := .unknown}
private def falseAssurance : ThirdKnowledge :=
  {ignorance with knewOperativeCommunity := .yes,managerFalselyClaimedOtherSpousesConsent := .yes}
private def court : JointCourtPetition := ⟨jointAt 350,.poolTransaction .yes,transaction,spouses.first,spouses.second,
  "Zuständiges Familiengericht C10","Ersetzungsantrag R5",.known 337,.whileJointlyManaged (jointAt 337),.yes,.yes,.yes,.yes⟩
private def order : SubstituteOrder := ⟨spouses,transaction,court.tribunal,"Ersetzungsbeschluss H7",.known 352,.yes,.yes⟩
private def announcement (made received : Tick) : CommunitySoleApproval.Change :=
  let sent := msg "Bekanntgabe M13" spouses.first stranger received
  .reportedSubstitution order {sent with stamp.madeAt := made} .yes .unknown
private def informed : DispositionContract := {awaitingReply with
  assessment := 400
  courtApplication := some court
  file := [.courtSubstitution order,announcement 360 365]}
private def laterCourt : JointCourtPetition := {court with
  filed := .known 353,management := jointAt 355,legalFilingContext := .whileJointlyManaged (jointAt 353)}
private def otherCourt : JointCourtPetition := {court with tribunal := "Erstes Familiengericht P18"}
private def referred : CourtTransfer := ⟨court.petition,order.order,otherCourt.tribunal,order.court,.known 345,.yes⟩
private def transferredLate : DispositionContract :=
  {informed with courtApplication := some otherCourt,courtTransfer := some {referred with effective := .known 353}}
private def transferredForeign : DispositionContract :=
  {informed with courtApplication := some otherCourt,courtTransfer := some {referred with petition := "Fremder Antrag"}}
private def foreignKnowledge : ThirdKnowledge := {ignorance with
  otherParty := "Andere Forderungskäuferin",knewOperativeCommunity := .yes,knewRequiredConsentAbsent := .yes}
private def laterKnowledge : DispositionContract :=
  {pending with knowledge := some {foreignKnowledge with otherParty := stranger,atConclusion := 319}}
private def wrongAdministrativeDate : DispositionContract :=
  {pending with disposition.management := jointAt 310}
private def propertyTermination : UnilateralDisposition := ⟨disposition,.yes⟩

private def row (findings : List (Branch String)) (id : String) : Bool :=
  findings.any (fun finding => finding.id == id && finding.supported)
private def openGuard (g : Guard) : Bool := !g.established && !g.established false

set_option maxRecDepth 34000
set_option maxHeartbeats 50000000

theorem only_an_actual_disposition_without_necessary_consent_enters_joint_ratification :
    pending.procedure.pending.established ∧
    ({pending with disposition.actActuallyDisposesOfPoolAsset := .no}.procedure.pending).established false ∧
    ({pending with disposition.consentRequiredAfterExaminingApplicableExceptions := .no}.procedure.pending).established false ∧
    ({pending with disposition.prior := .reviewed transaction spouses.second 300 .yes}.procedure.pending).established false ∧
    openGuard ({pending with disposition.prior := .unknown}.procedure.pending) ∧
    openGuard wrongAdministrativeDate.procedure.pending ∧
    ({pending with disposition.management.arrangement := .sole spouses.first "Alleinverwaltung" .yes}.procedure.pending).established false := by decide

theorem a_procurement_demand_changes_the_addressee_and_refusal_ends_the_case :
    row awaitingReply.rules "aufforderung-macht-entscheidung-gegenueber-vertragsschliessendem-ehegatten-unwirksam" ∧
    awaitingReply.procedure.pending.established ∧
    row ({awaitingReply with file := [firstApproval,laterApproval]}.rules) "gesamtgutsvertrag-genehmigung-wirksam" ∧
    row ({awaitingReply with file := [refusal]}.rules) "gesamtgutsvertrag-wegen-verweigerung-unwirksam" ∧
    ({awaitingReply with assessment := 400}.procedure.deemedRefused).established ∧
    openGuard ({awaitingReply with assessment := 400,demand := .recorded uncalculatedDeadline}.procedure.deemedRefused) := by decide

theorem timely_notice_requires_actual_prior_issuance_of_the_linked_family_court_order :
    row informed.rules "gerichtliche-ersetzung-dem-dritten-rechtzeitig-mitgeteilt" ∧
    row ({informed with file := [.courtSubstitution order,announcement 360 380]}.rules)
      "gerichtliche-ersetzung-mangels-rechtzeitiger-mitteilung-unwirksam" ∧
    !(row ({informed with file := [.courtSubstitution order,announcement 350 365]}.rules)
      "gerichtliche-ersetzung-dem-dritten-rechtzeitig-mitgeteilt") ∧
    openGuard ({informed with courtApplication := none}.procedure.deemedRefused) := by decide

theorem court_substitution_requires_earlier_same_proceeding_petition_or_bound_transfer :
    (informed.procedure.bindsOrder order 365).established ∧
    ({informed with courtApplication := some laterCourt}.procedure.bindsOrder order 365).established false ∧
    openGuard ({informed with courtApplication := some otherCourt}.procedure.bindsOrder order 365) ∧
    ({informed with courtApplication := some otherCourt,courtTransfer := some referred}.procedure.bindsOrder order 365).established ∧
    (transferredLate.procedure.bindsOrder order 365).established false ∧
    openGuard (transferredForeign.procedure.bindsOrder order 365) := by decide

theorem knowledge_facts_carry_the_distinct_withdrawal_limits_of_joint_administration :
    row ({pending with file := [revoked]}.rules) "dritter-hat-gesamtgutsvertrag-widerrufen" ∧
    ({pending with knowledge := some {ignorance with knewOperativeCommunity := .yes}}.procedure.knowledgeGuard).established false ∧
    row ({pending with knowledge := some falseAssurance}.rules)
      "widerruf-bei-kenntnis-der-guetergemeinschaft-und-falscher-behauptung" ∧
    row ({pending with knowledge := some {falseAssurance with knewRequiredConsentAbsent := .yes}}.rules)
      "bekannter-einwilligungsmangel-schliesst-widerruf-trotz-falscher-behauptung-aus" ∧
    openGuard ({pending with knowledge := some foreignKnowledge}.procedure.knowledgeGuard) ∧
    openGuard laterKnowledge.procedure.knowledgeGuard ∧
    !(row ({pending with file := [revoked,laterApproval]}.rules) "gesamtgutsvertrag-genehmigung-wirksam") := by decide

theorem corresponding_1367_requires_a_unilateral_disposition_without_consent :
    propertyTermination.invalid.established ∧
    ({propertyTermination with legallyUnilateral := .no}.invalid).established false ∧
    ({propertyTermination with disposition.actActuallyDisposesOfPoolAsset := .no}.invalid).established false ∧
    openGuard ({propertyTermination with disposition.prior := .unknown}.invalid) := by decide

private def demo (id description : String) (rules : List (Branch String)) : PackageCase :=
  ⟨"JG-" ++ id,description,rules,some contract.asOf,[],[]⟩

def cases : List PackageCase := [
  demo "ABTRETUNG-HAENGT-VON-GENEHMIGUNG-AB" "Ein Ehegatte hat die gemeinsame Forderung ohne die notwendige Einwilligung vertraglich abgetreten."
    pending.rules,
  demo "VERTRAG-OHNE-VERFUEGUNGSCHARAKTER" "Der abgegrenzte Vertrag erschöpft sich in einer Verpflichtung zur späteren Verfügung über das Gesamtgut."
    ({pending with disposition.actActuallyDisposesOfPoolAsset := .no}.rules),
  demo "VERWALTUNGSFORM-NUR-FUER-SPAETERE-ZEIT" "Die gemeinsame Verwaltung ist für einen späteren Zeitpunkt belegt. Für den Tag der Verfügung fehlt die historische Zuordnung."
    wrongAdministrativeDate.rules,
  demo "FRUEHERE-ERKLAERUNG-GEGENUEBER-VERTRAGSSCHLIESSENDEM-EHEGATTEN" "Die nur dem vertragsschließenden Ehegatten gegenüber erklärte Genehmigung ist durch die spätere Aufforderung unwirksam geworden."
    awaitingReply.rules,
  demo "GENEHMIGUNG-GEGENUEBER-DEM-DRITTEN" "Der andere Ehegatte erklärt die erforderliche Genehmigung dem Dritten gegenüber fristgemäß."
    ({awaitingReply with file := [firstApproval,laterApproval]}.rules),
  demo "VERWEIGERUNG-GEGENUEBER-DEM-DRITTEN" "Die Genehmigung wird gegenüber dem Dritten wirksam verweigert."
    ({awaitingReply with file := [refusal]}.rules),
  demo "FRISTABLAUF-BEI-FEHLENDER-GENEHMIGUNG" "Die einschlägige Zweiwochenfrist ist nach der Fallprüfung abgelaufen. Eine rechtzeitige Erklärung fehlt."
    ({awaitingReply with assessment := 400}.rules),
  demo "GERICHTLICHER-ERSETZUNGSBESCHLUSS-FRISTGERECHT" "Die zu dieser Verfügung gehörende gerichtliche Zustimmungsersetzung wird dem Dritten rechtzeitig mitgeteilt."
    informed.rules,
  demo "GERICHTLICHE-ERSETZUNG-MIT-FRISTUEBERSCHREITUNG" "Der Ersetzungsbeschluss geht dem Dritten zum ersten rechtlich festgestellten Zeitpunkt nach dem Fristende zu."
    ({informed with file := [.courtSubstitution order,announcement 360 380]}.rules),
  demo "GERICHTLICHE-ERSETZUNG-BEHAUPTETER-ANTRAG-SPAETER" "Der belegte Ersetzungsantrag wurde erst nach Erlass des behaupteten Beschlusses gestellt."
    ({informed with courtApplication := some laterCourt}.rules),
  demo "ERSETZUNG-BEI-ANDEREM-GERICHT-OHNE-ZUORDNUNG" "Beschluss und Antrag stammen von verschiedenen Gerichten. Ob der Antrag im später entscheidenden Gericht wirksam fortgeführt wurde, ist noch offen."
    ({informed with courtApplication := some otherCourt}.rules),
  demo "ERSETZUNG-NACH-WIRKSAMER-VERWEISUNG" "Das zuerst befasste Familiengericht hat dasselbe Ersetzungsverfahren vor Erlass wirksam an das andere Familiengericht verwiesen."
    ({informed with courtApplication := some otherCourt,courtTransfer := some referred}.rules),
  demo "WIDERRUF-BEI-FEHLENDER-KENNTNIS-DER-GUETERGEMEINSCHAFT" "Der Dritte wusste beim Abschluss der Abtretung von der Gütergemeinschaft ausdrücklich nichts und widerruft vor Genehmigung."
    ({pending with file := [revoked]}.rules),
  demo "WIDERRUF-BEI-UNWAHRER-ZUSAGE-DER-EINWILLIGUNG" "Der Dritte kannte die Gütergemeinschaft, glaubte aber der wahrheitswidrigen Behauptung über die Einwilligung."
    ({pending with knowledge := some falseAssurance}.rules),
  demo "WIDERRUF-BEI-BEKANNTER-FEHLENDER-EINWILLIGUNG" "Der Dritte kannte bei Abschluss sowohl die Gütergemeinschaft als auch das Fehlen der konkret erforderlichen Einwilligung."
    ({pending with knowledge := some {falseAssurance with knewRequiredConsentAbsent := .yes}}.rules),
  demo "WIDERRUF-KENNTNIS-EINER-ANDEREN-PERSON" "Festgestellt ist die Kenntnis einer anderen Käuferin. Für den am Vertrag beteiligten Dritten bleibt sie offen."
    ({pending with knowledge := some foreignKnowledge}.rules),
  demo "EINSEITIGE-VERFUEGUNG-OHNE-EINWILLIGUNG" "Die konkret begutachtete Verfügung ist einseitig und der andere gemeinschaftlich verwaltende Ehegatte hat nicht eingewilligt."
    [propertyTermination.rule]]

def package : Package :=
  ⟨"community-joint-approval","Verfügung ohne Einwilligung bei gemeinschaftlicher Verwaltung (§ 1453 BGB)",cases⟩

end GermanLegalLean.BGB.CommunityJointApprovalCases
