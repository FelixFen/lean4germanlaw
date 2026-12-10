import GermanLegalLean.Statutes.BGB.BusinessManagementSideDuties

namespace GermanLegalLean.BGB.BusinessManagementDutiesCases

open BusinessManagementWithoutMandate
open BusinessManagementSideDuties
open PerformanceBreach (Occurrence)

def atEvent (id : String) (atTime : Tick) : Occurrence := ⟨id,atTime,.yes⟩
def business : Ref := ⟨"Vorläufige Sicherung B19","Lea tatsächliche Geschäftsherrin","Emil Geschäftsführer","Sicherung der beschädigten fremden Halle"⟩
def point (id : String) (atTime : Tick) : Point := ⟨business,atEvent id atTime⟩
def m : Management := ⟨business,atEvent "Genaue Übernahme der Halle" 10,45,.objectivelyForeign .yes,
  ⟨.yes,.yes⟩,.forAnother (.found business.principal) .yes,.yes⟩
def authorized := {m with authority := ⟨.no,.yes⟩}
def presumedOwner : WillReview := ⟨business,business.principal,business.subject,10,.presumed .yes .yes,.agrees⟩
def opposed := {presumedOwner with mode := .actual .yes, attitude := .opposes}
def noPriority : PriorityReview := .noRelevantDuty .yes
def publicDuty : TimelyDuty := ⟨business,business.principal,"Konkrete öffentlich-rechtliche Sicherungspflicht",business.subject,10,.publicInterest .yes,.yes,.yes⟩
def maintenance := {publicDuty with legalObligation := "Konkrete gesetzliche Unterhaltsverpflichtung",kind := .statutoryMaintenance .yes}
def step : CourseOfConduct := ⟨business,"Das Tor mit einer Plane schützen",atEvent "Ausführungsfrage zur Torplane" 14,.yes,.unknown⟩
def stepWill := {presumedOwner with relatesTo := step.contemplatedStep, appliesAt := 14}
def stepDuty := {publicDuty with forThisStep := step.contemplatedStep,assessedAt := 14}
def adult : CapacityAt := ⟨business.manager,10,⟨some 23,.no,.no,.no,.no,.no⟩,.yes⟩
def minor := {adult with facts := {adult.facts with completedAge := some 16}}
def limitedPrincipal := {minor with person := business.principal}
def assessDamage : TakeoverDamage := ⟨business,business.principal,"Reparaturmehrkosten K19",atEvent "Tatsächlicher Folgeschaden durch Übernahme" 20,
  .found 6500,.yes,.yes,.unknown⟩
def withoutRescue : TakeoverRescueReview := .noEmergencyRestriction .yes
def rescue : Rescue := ⟨business,business.principal,m.undertook,"Drohen einer sofortigen weiteren Zerstörung",.yes,.yes,.unknown⟩
def fault : Fault := ⟨business.manager,m.undertook,.no,.yes⟩
def feasibility : NoticeOpportunity := ⟨business,atEvent "Erster tunlicher Zeitpunkt zur Anzeige" 12,.yes,.unknown⟩
def informs : Message := ⟨business,business.operation,business.manager,business.principal,business.principal,
  atEvent "Tatsächlicher Zugang der Anzeige" 13,.yes,.yes⟩
def earliestCounter := {informs with received := atEvent "Tatsächlicher früherer Zugang der Anzeige" 11}
def waiting : Waiting := ⟨business,"Fortführung der Sicherung",atEvent "Entscheidungsphase zum Geschäft" 14,.yes,.unknown⟩
def decision : Message := ⟨business,waiting.continuationId,business.principal,business.manager,business.manager,atEvent "Entschließung geht zu" 16,.yes,.yes⟩
def status : Information := ⟨business,"Zwischenstand an der Halle",.statusDemand {decision with contentId := "Zwischenstand an der Halle"}⟩
def asset : AssetReceipt := ⟨point "Vorgefundener zweckbestimmter Geldbestand" 11,"Werkzeugkasse dieses Geschäfts",business.manager,.receivedForExecution .yes,.unknown⟩
def ownUse : OwnUse := {
  previouslyReceived := asset, use := point "Tatsächlicher Verbrauch eines Teils für sich" 15,
  portion := "Belegter Teilbetrag", assetFromWhichTheMoneyWasUsed := asset.asset, ownUser := business.manager, cents := .found 2600,
  thisPortionQualifiesAsMoney := .yes, concretelyUsedForOneself := .yes, dutyToSurrenderExistingAtUse := .no,
  dutyToUseForPrincipalExistingAtUse := .yes, usedPortionWasPartOfThisExactMoney := .yes}

def moneyIs (expected actual : Nat) : Guard := .check "Geprüfter Eurobetrag stimmt mit der konkret gebundenen Position überein" (expected == actual)
def unknownGuard (g : Guard) : Bool := !(g.established || g.established false)

set_option maxRecDepth 27000
set_option maxHeartbeats 95000000

theorem duty_for_actual_foreign_business_respects_interest_and_only_established_will :
    (m.guidanceOwed .genuine).established ∧
    (authorized.guidanceOwed .genuine).established false ∧
    ({m with intention := .forAnother .unknown .yes}.guidanceOwed .genuine).established ∧
    unknownGuard ({m with intention := .forAnother (.found business.manager) .yes}.guidanceOwed .genuine) ∧
    (step.owed m .genuine stepWill noPriority).established ∧
    unknownGuard (step.owed m .genuine {stepWill with mode := .actual .unknown, attitude := .opposes} noPriority) ∧
    (step.owed m .genuine {stepWill with mode := .unknown, attitude := .unknown} (.duty stepDuty)).established ∧
    (step.owed m .genuine {stepWill with mode := .actual .yes, attitude := .opposes} (.duty stepDuty)).established ∧
    (step.owed m .genuine {stepWill with mode := .actual .yes, attitude := .opposes} noPriority).established false := by decide +kernel

theorem takeover_damage_requires_recognizable_opposition_and_loses_it_when_a_specific_duty_prevails :
    (assessDamage.owed m .genuine opposed noPriority adult withoutRescue (moneyIs 6500)).established ∧
    (assessDamage.entitlement m .genuine opposed noPriority adult withoutRescue).established ∧
    (assessDamage.owed m .genuine opposed (.duty publicDuty) adult withoutRescue (moneyIs 6500)).established false ∧
    (assessDamage.owed m .genuine opposed (.duty maintenance) adult withoutRescue (moneyIs 6500)).established false ∧
    (assessDamage.owed m .genuine opposed noPriority minor withoutRescue (moneyIs 6500)).established false ∧
    unknownGuard (assessDamage.owed m .genuine opposed noPriority limitedPrincipal withoutRescue (moneyIs 6500)) ∧
    unknownGuard ({assessDamage with shouldHaveRecognizedOpposingWill := .unknown}.owed
      m .genuine opposed noPriority adult withoutRescue (moneyIs 6500)) := by decide +kernel

theorem emergency_privilege_is_scoped_to_real_the_management_and_does_not_excuse_serious_fault :
    (rescue.privilege m m.undertook).established ∧
    (rescue.answersForConduct m m.undertook fault).established ∧
    (rescue.answersForConduct m m.undertook {fault with grosslyNegligent := .no}).established false ∧
    (rescue.privilege {m with intention := .believedEntirelyOwn .yes} m.undertook).established false ∧
    (rescue.privilege authorized m.undertook).established false ∧
    ({rescue with act := atEvent "Anderer vorangegangener Rettungseingriff" 8}.privilege m
      (atEvent "Anderer vorangegangener Rettungseingriff" 8)).established false := by decide +kernel

theorem actual_notice_waiting_and_analogous_information_are_three_separate_factual_results :
    (feasibility.fulfilled m .genuine informs .yes .unknown).established ∧
    unknownGuard (feasibility.fulfilled m .genuine earliestCounter .yes .unknown) ∧
    (waiting.fulfilled m .genuine (.actual (point waiting.continuationId 18) decision .unknown)).established ∧
    (waiting.fulfilled m .genuine (.actual (point waiting.continuationId 15) decision .unknown)).established false ∧
    ({waiting with noDangerFromDelayForThisStep := .no}.owed m .genuine).established false ∧
    (status.owed m .genuine).established ∧
    ({status with ground := .neededUpdate .yes}.owed m .genuine).established ∧
    ({status with ground := .completed (point "Konkrete Geschäftsführung wurde beendet" 24) .unknown}.owed m .genuine).established := by decide +kernel

theorem assets_and_own_use_interest_obey_actual_receipt_and_incapable_manager_has_only_named_grounds :
    (asset.owed m .genuine).established ∧
    ({asset with origin := .acquiredFromManagement .yes}.owed m .genuine).established ∧
    (ownUse.withInterestBase m .genuine (moneyIs 2600)).established ∧
    ownUse.interestStart m .genuine == some 15 ∧
    ({ownUse with assetFromWhichTheMoneyWasUsed := "Anderer Geldbestand"}.interestOwed m .genuine).established false ∧
    unknownGuard ({ownUse with usedPortionWasPartOfThisExactMoney := .unknown}.interestOwed m .genuine) ∧
    (CapacityAt.onlyTortOrEnrichment minor m .genuine ⟨business,m.undertook⟩ .unknown).established ∧
    (CapacityAt.responsibleOnRestrictedGround minor m .genuine ⟨business,m.undertook⟩ .unknown .other).established false ∧
    (CapacityAt.responsibleOnRestrictedGround minor m .genuine ⟨business,m.undertook⟩ .unknown
      (.tort "§§ 823, 828 BGB" .yes)).established := by decide +kernel

private def result (id label : String) (sources : List String) (g : Guard) : Branch String := ⟨id,sources,business.operation,label,g,none⟩
private def demo (id desc : String) (findings : List (Branch String)) : PackageCase := ⟨id,desc,findings,some m.asOf,[],[]⟩

def cases : List PackageCase := [
  demo "677-GESCHÄFT-FÜR-DEN-TATSÄCHLICHEN-HERRN" "Fremde Halle, tatsächliche Übernahme ohne Auftrag. Geprüft wird, welche Maßnahme der Sicherung dem Interesse und dem tatsächlichen oder mutmaßlichen Willen entspricht." [
    result "konkrete-durchführung" "Die konkrete Sicherungsmaßnahme schließt an Interesse und mutmaßlichen Willen an" [managementSource]
      (step.owed m .genuine stepWill noPriority),
    result "wille-offen" "Belegter wirklicher Wille trägt diese Sicherungsmaßnahme" [managementSource]
      (step.owed m .genuine {stepWill with mode := .actual .unknown,attitude := .opposes} noPriority),
    result "zielperson-streitig" "Der behauptete Fremdgeschäftsführungswille stimmt mit der zugleich als Ziel genannten eigenen Person überein" [managementSource]
      ({m with intention := .forAnother (.found business.manager) .yes}.guidanceOwed .genuine),
    result "auftrag-besteht" "Auch bei ausdrücklich vorliegendem Auftrag gilt diese Pflicht aus Geschäftsführung ohne Auftrag" [managementSource]
      (authorized.guidanceOwed .genuine)],
  demo "678-679-ÜBERNAHME-GEGEN-ERKENNBAREN-WILLEN" "Die Übernahme führt zu einem konkret belegten Folgeschaden. Ein erkennbare Ablehnung wird zusätzlich neben dem jeweiligen Pflichtgegenbeispiel ausgewertet." [
    result "übernahmeverschulden" "Der Geschäftsherr kann den verursachten Schaden von 65 Euro beanspruchen" [takeoverLiabilitySource]
      (assessDamage.owed m .genuine opposed noPriority adult withoutRescue (moneyIs 6500)),
    result "öffentliche-pflicht" "Eine rechtzeitig zu erfüllende Pflicht im öffentlichen Interesse verdrängt den konkreten entgegenstehenden Willen" [publicDutySource]
      (publicDuty.applies m m.undertook business.subject),
    result "gesetzlicher-unterhalt" "Die gesondert geprüfte gesetzliche Unterhaltspflicht verdrängt den konkreten entgegenstehenden Willen" [maintenanceSource]
      (maintenance.applies m m.undertook business.subject),
    result "offener-wille-bei-öffentlicher-pflicht" "Feststehende öffentliche Verpflichtung und belegtes Interesse tragen die notwendige Maßnahme bei ungeklärtem Willen" [managementSource,publicDutySource]
      (step.owed m .genuine {stepWill with mode := .unknown,attitude := .unknown} (.duty stepDuty)),
    result "vorrang-schützt" "Die Übernahmehaftung greift trotz der belegten gesetzlichen Unterhaltspflicht" [takeoverLiabilitySource,maintenanceSource]
      (assessDamage.entitlement m .genuine opposed (.duty maintenance) adult withoutRescue)],
  demo "680-DRINGENDE-GEFAHR" "Die Geschäftsführung bezweckt die Abwehr einer tatsächlich dringenden, dem wirklichen Geschäftsherrn drohenden Gefahr." [
    result "privileg" "Gefahrenprivileg gilt für die konkret geleistete Abwehr" [emergencySource] (rescue.privilege m m.undertook),
    result "grobes-verschulden" "Grob fahrlässige Durchführung fällt weiterhin unter das Vertretenmüssen" [emergencySource]
      (rescue.answersForConduct m m.undertook fault),
    result "leichte-fahrlässigkeit" "Bei ausdrücklich fehlendem Vorsatz und fehlender grober Fahrlässigkeit wird die Handlung nach § 680 zugerechnet" [emergencySource]
      (rescue.answersForConduct m m.undertook {fault with grosslyNegligent := .no})],
  demo "681-TUNLICHE-ANZEIGE-UND-ABWARTEN" "Ein belegter erster Zeitpunkt ermöglicht die Nachricht. Die Fortsetzung ist aufschiebbar. Nachricht, Verfügung und Nachweise werden einzeln ausgewertet." [
    result "anzeige-tunlich" "Die Übernahme wurde tatsächlich sobald tunlich mitgeteilt" [noticeSource]
      (feasibility.fulfilled m .genuine informs .yes .unknown),
    result "früher-gegangen" "Der protokollierte frühestmögliche Anzeigezeitpunkt stimmt mit der tatsächlichen Anzeige überein" [noticeSource]
      (feasibility.fulfilled m .genuine earliestCounter .yes .unknown),
    result "abgewartet" "Der Geschäftsführer hat die Entschließung über die konkrete Fortsetzung abgewartet" [waitingSource]
      (waiting.fulfilled m .genuine (.actual (point waiting.continuationId 18) decision .unknown)),
    result "notwendige-auskunft" "Die beantragte Auskunft zum Geschäftsstand wird entsprechend § 666 geschuldet" [informationSource]
      (status.owed m .genuine),
    result "erlangter-bestand" "Der zur Ausführung erhaltene konkrete Bestand ist entsprechend § 667 herauszugeben" [surrenderSource]
      (asset.owed m .genuine),
    result "anteil-verzinslich" "Der tatsächlich selbst verwendete Geldanteil unterliegt ab Verwendung der Verzinsung" [interestSource]
      (ownUse.withInterestBase m .genuine (moneyIs 2600))],
  demo "682-BESCHRÄNKTER-GESCHÄFTSFÜHRER" "Der Geschäftsführer ist beim Übernahmeakt rechtlich nur beschränkt geschäftsfähig. Die deliktsrechtlichen Voraussetzungen für einen bestimmten Anspruch werden gesondert gesetzt." [
    result "beschränkung" "Die besondere Verantwortung des Geschäftsführers ist auf Delikt und Bereicherung beschränkt" [incapacitySource]
      (CapacityAt.onlyTortOrEnrichment minor m .genuine ⟨business,m.undertook⟩ .unknown),
    result "delikt" "Der eigenständig festgestellte Deliktsanspruch fällt in den verbleibenden Prüfungsbereich" [incapacitySource]
      (CapacityAt.responsibleOnRestrictedGround minor m .genuine ⟨business,m.undertook⟩ .unknown (.tort "§§ 823, 828 BGB" .yes)),
    result "keine-andere-grundlage" "Eine weitere Verantwortungsgrundlage außerhalb Delikt und Bereicherung ist hier zulässig" [incapacitySource]
      (CapacityAt.responsibleOnRestrictedGround minor m .genuine ⟨business,m.undertook⟩ .unknown .other)]]

def package : Package := ⟨"business-management-duties","Übernahme, Verantwortlichkeit und Nebenpflichten bei Geschäftsführung ohne Auftrag nach §§ 677–682 BGB",cases⟩

end GermanLegalLean.BGB.BusinessManagementDutiesCases
