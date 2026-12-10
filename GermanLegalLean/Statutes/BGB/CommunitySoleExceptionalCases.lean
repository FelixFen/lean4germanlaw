import GermanLegalLean.Statutes.BGB.CommunitySoleExceptionalPowers

namespace GermanLegalLean.BGB.CommunitySoleExceptionalCases

open FamilySupport MarriageContracts MarriageContractCare MarriageContractEffects
open CommunityAssetHoldings CommunitySoleManagement CommunitySoleExceptionalPowers
open MarriageImpediments (Key)

private def spouses : Key := ⟨"Ehe N42","Inge Straub","Noah Motz"⟩
private def married : Couple := ⟨spouses,200,600,.yes,.yes,.no⟩
private def contract : MarriageContracts.Contract := ⟨spouses,"Ehevertrag E84",.known 200,600,.existing married,.yes,.yes⟩
private def terms : Terms := ⟨contract.id,"Entstehung der Gütergemeinschaft",.yes,[.chooseCommunity],.yes⟩
private def recording : JointRecording := ⟨contract.id,"Termin T62","Notarin Schön","Urkunde S58",
  ⟨spouses.first,spouses.first,"Termin T62",.known 200,.yes⟩,⟨spouses.second,spouses.second,"Termin T62",.known 200,.yes⟩,.yes⟩
private def side (name : String) : SpouseParticipation :=
  ⟨name,name,.personally,⟨some 50,.no,.no,.no,.no,.no⟩,.noneApplicable .yes⟩
private def agreement : OperativeAgreement := ⟨contract,terms,.jointNotarial recording,side spouses.first,side spouses.second,
  .noRestrictiveReferrals .yes,.known 200,.yes,.yes,.yes⟩
private def community : Community := ⟨agreement,400,.yes⟩
private def manager : SoleManagement := ⟨community,.sole spouses.first "Verwaltung durch Inge" .yes,spouses.first,spouses.second⟩

private def emergency : EmergencyReview :=
  ⟨manager,spouses.second,"Beauftragung der Schadenssicherung",.transaction "Notgeschäft G95",.illness,.yes,.yes,.yes⟩
private def emergencyCase := {emergency with undertaking := .lawsuit "Einstweiliger Rechtsschutz zum Gesamtgutsvermögen"}
private def careForOwnBusiness : PersonalAffairReview :=
  ⟨manager,"Geschäft über Versorgung der eigenen Gesundheit","Ordnungsmäßige Besorgung der eigenen Angelegenheit",
    spouses.second,"Familiengericht F17","Antrag P82",.known 365,.yes,.yes,.yes,.yes,.yes⟩

private def occupation : Enterprise := ⟨manager,"Betrieb S77",spouses.second,"Eigenes Restaurierungsatelier",.known 220,.yes⟩
private def explicitPermit : ManagerConsent := ⟨spouses.first,occupation.id,"Benannte Einwilligung B73",.known 210,.yes⟩
private def knownBusiness : ManagerAwareness := ⟨spouses.first,occupation.id,.known 255,.yes⟩
private def explicit : BusinessReview := ⟨occupation,some explicitPermit,.yes,none,[],[],.yes⟩
private def silent : BusinessReview := ⟨occupation,none,.yes,some knownBusiness,[],[],.yes⟩
private def counterparty := "Zubehör GmbH"
private def ordinary : BusinessAction :=
  ⟨occupation.id,occupation.operator,counterparty,"Werkstoffbeschaffung X12",.transaction,.yes⟩
private def undertaking : ProtectedSituation := .transaction ordinary.id (.known 400) .yes
private def reservation : RestrictiveAct := ⟨occupation.id,spouses.first,"Schriftlicher Einspruch K31",.objection,.known 340,.yes⟩
private def externalEffect : ExternalOpposition :=
  ⟨reservation.id,ordinary.third,ordinary.id,undertaking,.checked 400 .yes .no,.excluded .yes,.yes⟩
private def protestDisclosed : BusinessReview := {silent with restrictions := [reservation],publicity := [externalEffect]}
private def noNotice : ExternalOpposition := {externalEffect with knowledge := .checked 400 .no .no}
private def withdrawal : RestrictiveAct := {reservation with kind := .revocation,id := "Widerruf W55"}
private def withdrawalKnown : ExternalOpposition := {externalEffect with restriction := withdrawal.id}
private def litigation : BusinessAction := {ordinary with matter := .litigation}
private def judgment : ProtectedSituation := .judgment litigation.id "Aktenzeichen F93" (.known 400) (.known 420) (.known 440) .yes
private def oppositionAtPendency : ExternalOpposition := {externalEffect with externalSubject := judgment}
private def unrelatedPartner : BusinessAction := {ordinary with third := "Ersatzteilhandel Silber"}
private def unilat : BusinessAction := {ordinary with matter := .unilateral spouses.second}

private def row (findings : List (Branch String)) (name : String) : Bool :=
  findings.any (fun b => b.id == name && b.supported)
private def openGuard (g : Guard) : Bool := !g.established && !g.established false

set_option maxRecDepth 28000
set_option maxHeartbeats 43000000

theorem emergency_powers_require_specific_prevention_and_danger_for_act_and_lawsuit :
    emergency.authorized.established ∧ emergencyCase.authorized.established ∧
    row emergency.rules "notverwaltung-kann-im-eigenen-namen-erfolgen" ∧
    row emergencyCase.rules "notverwaltung-kann-im-namen-des-verwalters-erfolgen" ∧
    ({emergency with managerPrevented := .absence}.authorized).established ∧
    ({emergency with actuallyUnableToTakeThisMeasureByThen := .no}.authorized).established false ∧
    ({emergencyCase with dangerIfThisMeasureIsDelayed := .no}.authorized).established false ∧
    openGuard ({emergency with dangerIfThisMeasureIsDelayed := .unknown}.authorized) := by decide

theorem personal_affairs_replacement_depends_on_need_pool_effect_and_refusal :
    careForOwnBusiness.courtPower.established ∧
    ({careForOwnBusiness with transactionNeededForProperPersonalBusiness := .no}.courtPower).established false ∧
    ({careForOwnBusiness with cannotAffectPoolWithoutThisConsent := .no}.courtPower).established false ∧
    ({careForOwnBusiness with managerRefusedConsentWithoutGoodReason := .no}.courtPower).established false ∧
    ({careForOwnBusiness with familyCourtCompetentForApplication := .no}.courtPower).established false ∧
    openGuard ({careForOwnBusiness with procedurallyProperApplicationForThisTransaction := .unknown}.courtPower) := by decide

theorem independent_business_permission_carries_transactions_and_litigation_but_not_private_purchases :
    (explicit.dispenses ordinary).established ∧
    (explicit.dispenses {ordinary with matter := .litigation}).established ∧
    (explicit.dispenses {ordinary with arisesOutOfThisBusinessOperation := .no}).established false ∧
    openGuard (explicit.dispenses {ordinary with arisesOutOfThisBusinessOperation := .unknown}) ∧
    row (explicit.rules unilat) "einseitiges-geschaeft-an-betreibenden-ehegatten-gerichtet" ∧
    !(row (explicit.rules {unilat with matter := .unilateral spouses.first})
      "einseitiges-geschaeft-an-betreibenden-ehegatten-gerichtet") := by decide

theorem tacit_permission_needs_actual_knowledge_and_reviewed_absence_of_objection :
    silent.tacit.established ∧ (silent.dispenses ordinary).established ∧
    ({silent with awareness := some {knownBusiness with knowsTheOtherOperatesThisIndependentBusiness := .no}}.tacit).established false ∧
    openGuard ({silent with awareness := some {knownBusiness with business := "Anderer Betrieb F9"}}.dispenses ordinary) ∧
    openGuard {explicit with approvalFileComplete := .unknown,liveOrder := some {explicitPermit with business := "Anderer Betrieb F9"}}.direct ∧
    ({explicit with liveOrder := some {explicitPermit with business := "Anderer Betrieb F9"}}.direct).established false ∧
    openGuard {silent with oppositionHistoryComplete := .unknown}.tacit ∧
    protestDisclosed.tacit.established false := by decide

theorem internal_protest_requires_own_publicity_to_restrict_this_third_party :
    (externalEffect.againstThird reservation occupation ordinary).established ∧
    (protestDisclosed.dispenses ordinary).established false ∧
    ({protestDisclosed with publicity := [noNotice]}.tacit).established false ∧
    ({protestDisclosed with publicity := [noNotice]}.dispenses ordinary).established ∧
    openGuard ({protestDisclosed with publicity := [{noNotice with legacy := .unknown}]}.dispenses ordinary) ∧
    openGuard ({protestDisclosed with
      publicity := [{externalEffect with knowledge := .checked 410 .yes .no}]}.dispenses ordinary) ∧
    ({explicit with restrictions := [withdrawal],publicity := [withdrawalKnown]}.dispenses ordinary).established false := by decide

theorem third_party_publicity_is_specific_to_person_and_litigation_or_transaction :
    openGuard (protestDisclosed.dispenses unrelatedPartner) ∧
    openGuard (protestDisclosed.dispenses litigation) ∧
    openGuard ({protestDisclosed with publicity := [oppositionAtPendency]}.dispenses ordinary) ∧
    ({protestDisclosed with publicity := [oppositionAtPendency]}.publicEffect litigation).established ∧
    (explicit.dispenses litigation).established := by decide

private def demo (id description : String) (rules : List (Branch String)) : PackageCase :=
  ⟨"NA-" ++ id,description,rules,some contract.asOf,[],[]⟩

def cases : List PackageCase := [
  demo "NOTVERWALTUNG-GEFAHR-BEI-KRANKHEIT" "Die Verwalterin ist wegen Krankheit an der bezeichneten Maßnahme für das Gesamtgut gehindert. Aufschub wäre gefährlich."
    emergency.rules,
  demo "NOTVERWALTUNG-FUER-GESAMTGUTSRECHTSSTREIT" "Die Verwalterin kann das dringend erforderliche Verfahren wegen Krankheit nicht rechtzeitig führen."
    emergencyCase.rules,
  demo "NOTVERWALTUNG-FOLGEN-DES-AUFSCHUBS-OFFEN" "Eine Erkrankung verhindert den Verwalter. Die Folgen des Aufschubs der konkret vorbereiteten Maßnahme sind noch offen."
    ({emergency with dangerIfThisMeasureIsDelayed := .unknown}.rules),
  demo "ERSATZ-DER-VERWALTERZUSTIMMUNG-ZUR-EIGENEN-ANGELEGENHEIT" "Das notwendige persönliche Geschäft kann ohne Zustimmung der Verwalterin nicht für das Gesamtgut wirken. Die Verweigerung war grundlos."
    [careForOwnBusiness.rule],
  demo "EIGENE-ANGELEGENHEIT-OHNE-AUSWIRKUNG-AUF-GESAMTGUT" "Die Zuordnung zum Gesamtgut ohne Zustimmung ist kein Hindernis. Die besondere gerichtliche Ersetzungsbefugnis wird geprüft."
    [{careForOwnBusiness with cannotAffectPoolWithoutThisConsent := .no}.rule],
  demo "ZUSTAENDIGKEIT-FUER-PERSOENLICHE-ANGELEGENHEIT-OFFEN" "Die Einordnung als zuständiges Familiengericht für den konkreten Antrag ist offen."
    [{careForOwnBusiness with familyCourtCompetentForApplication := .unknown}.rule],
  demo "GESCHAEFTSUEBLICHE-BESCHAFFUNG" "Die Verwalterin hat dem selbständigen Betrieb wirksam zugestimmt. Die im Betrieb notwendige Beschaffung ist konkret zugeordnet."
    (explicit.rules ordinary),
  demo "PRIVATKAUF-AUS-SACHFREMDEM-ZWECK" "Der Erwerb betrifft einen Privatkauf ohne den erforderlichen Bezug zum Unternehmen."
    (explicit.rules {ordinary with arisesOutOfThisBusinessOperation := .no}),
  demo "EINSEITIGES-GESCHAEFT-GEGENUEBER-BETREIBER" "Ein betriebliches einseitiges Geschäft wird gegenüber dem selbständig tätigen Ehegatten vorgenommen."
    (explicit.rules unilat),
  demo "KENNTNIS-OHNE-EINSPRUCH" "Die Verwalterin kennt den konkret betriebenen Betrieb. Ein Einspruch ist nach Prüfung der vollständigen Akte ausgeschlossen."
    (silent.rules ordinary),
  demo "KENNTNIS-UEBER-ANDEREN-BETRIEB" "Die Verwalterin kennt einen anderen Betrieb. Die Kenntnis des hier maßgeblichen Betriebs bleibt offen."
    ({silent with awareness := some {knownBusiness with business := "Anderer Betrieb F9"}}.rules ordinary),
  demo "DRITTER-KENNT-DEN-EINSPRUCH" "Die Verwalterin hat vor dem Geschäft wirksam Einspruch eingelegt. Die beteiligte Dritte kennt den maßgeblichen Umstand."
    (protestDisclosed.rules ordinary),
  demo "DRITTE-KENNT-EINSPRUCH-OHNE-GROBE-FAHRLAESSIGKEIT-NICHT" "Ein belegter interner Einspruch bleibt der Dritten zum maßgeblichen Zeitpunkt auch bei gehöriger Sorgfalt unbekannt."
    ({protestDisclosed with publicity := [noNotice]}.rules ordinary),
  demo "EINSPRUCH-DRITTWIRKUNG-BEIM-ANDEREN-KUNDEN-OFFEN" "Der Einspruch ist belegt. Eine mögliche Kenntnis des weiteren Kunden von demselben Einspruch bleibt offen."
    (protestDisclosed.rules unrelatedPartner),
  demo "EINSPRUCH-BEIM-RECHTSSTREIT-ZUR-RECHTSHAENGIGKEIT" "Das Urteil in der konkreten betrieblichen Streitigkeit ist rechtskräftig. Die Kenntnis bei Eintritt der Rechtshängigkeit ist belegt."
    ({protestDisclosed with publicity := [oppositionAtPendency]}.rules litigation),
  demo "EINSPRUCH-BEI-FALSCHER-VERFAHRENSART-OFFEN" "Die vorhandene Kenntnisfeststellung gehört zu einem Rechtsgeschäft. Für den Rechtsstreit ist die Kenntnis beim Eintritt der Rechtshängigkeit offen."
    (protestDisclosed.rules litigation),
  demo "EINSPRUCH-ALTREGISTERWIRKUNG-OFFEN" "Fehlende Kenntnis der Dritten ist belegt. Die Untersuchung einer einschlägigen Altregistereintragung steht noch aus."
    ({protestDisclosed with publicity := [{noNotice with legacy := .unknown}]}.rules ordinary),
  demo "DIREKTE-EINWILLIGUNG-SPAETER-WIDERRUFEN" "Die Verwalterin hat die bezeichnete Einwilligung widerrufen. Der Dritten ist der maßgebliche Umstand rechtzeitig bekannt."
    ({explicit with restrictions := [withdrawal],publicity := [withdrawalKnown]}.rules ordinary)]

def package : Package :=
  ⟨"community-sole-exceptional-powers","Notverwaltung, persönliche Angelegenheiten und Erwerbsgeschäft (§§ 1429–1431 BGB)",cases⟩

end GermanLegalLean.BGB.CommunitySoleExceptionalCases
