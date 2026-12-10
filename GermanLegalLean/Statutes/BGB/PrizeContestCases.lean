import GermanLegalLean.Statutes.BGB.PrizeContest
import GermanLegalLean.Statutes.BGB.PrizeNotices
import GermanLegalLean.Statutes.BGB.Package

namespace GermanLegalLean.BGB.PrizeContestCases

open PrizeContest
open PrizeNotices
open PublicReward (Announcement Revocation RevocationFile)
open RewardAllocation (LotDraw)
open PerformanceBreach (Occurrence)
open Std.Internal (mkRat)

private def event (id : String) (atTime : Tick) : Occurrence := ⟨id,atTime,.yes⟩
private def unsettled (g : Guard) : Bool := !(g.established || g.established false)

private def assessedAt : Tick := 1050
private def award : Announcement := {
  id := "Preis für Modell einer Brücke P43"
  issuer := "Stiftung P43"
  published := event "Preis öffentlich ausgeschrieben" 100
  manner := "Städtisches Amtsblatt"
  task := .act "Einreichung eines prüfbaren Brückenmodells"
  reward := .money (.found 260000)
  legalVersionApplies := .yes
  actuallyAndEffectivelyMadePublic := .yes
  promisesRewardForExactlyThisPerformance := .yes
  requiresOnlyOneRecipient := .no
  latestPerformance := .found (some 500)
  validPeriodAssignedForThisTask := .yes
  waiver := .doubt .yes }
private def contest : Contest := ⟨award,.yes,.found (some "Musin"),.no⟩
private def noJudge := {contest with publiclyDesignatesJudge := .found none}
private def uncertaintyJudge := {contest with publiclyDesignatesJudge := .unknown}
private def missingDeadline : Contest := {contest with announcement.latestPerformance := .found none}
private def deadlineNotEstablished : Contest := {contest with announcement.latestPerformance := .unknown}
private def checked : RevocationFile := ⟨award.id,[],.found assessedAt,.yes⟩
private def design (designer title : String) (when : Tick) : Submission :=
  ⟨award.id,designer,title,event ("Bewerbung mit " ++ title) when,.yes,.unknown,checked⟩
private def iris := design "Iris" "Brückenmodell K12" 420
private def farid := design "Farid" "Brückenmodell K13" 500
private def late := design "Burak" "Brückenmodell K14" 501
private def revocation : Revocation :=
  ⟨award.id,award.issuer,.yes,.public award.manner (event "Widerruf im Amtsblatt" 320) .yes,.unknown,.unknown⟩
private def withdrawnSubmission := {iris with revocations.notices := [revocation]}
private def revocableContest := {contest with announcement.waiver := .contrary .yes}
private def assessment (s : Submission) (who : String) (conforming : Evidence) : Admission :=
  ⟨s,who,event ("Entscheidung über " ++ s.work) 600,conforming,.yes,.unknown⟩
private def admittedIris := assessment iris "Musin" .yes
private def admittedFarid := assessment farid "Musin" .yes
private def declinedIris := assessment iris "Musin" .no
private def selected : Selection :=
  ⟨award.id,"Musin",event "Gremiumsentscheidung über den Vorrang" 700,
    [admittedIris,admittedFarid],.yes,.yes,.yes,.unknown,.unknown⟩
private def singleWinner := {selected with best := [admittedIris]}
private def trophy := {contest with announcement.reward := .item "Unteilbarer Wettbewerbspokal P43" .no}
private def lot : LotDraw := ⟨award.id,[iris.person,farid.person],farid.person,event "Zuständiges Preislos" 840,.yes,.unknown⟩
private def expresslyTransferred := {contest with announcedTransferOfOwnership := .yes}
private def request : OwnershipDemand := ⟨award.id,award.issuer,iris.person,iris.work,.yes⟩

private def personalPrize : Notice := {
  id := "Persönliche Zusendung P43-Z7"
  trader := "Versandunternehmen Z7"
  recipient := "Noor"
  dispatch := event "Unternehmen versendet persönlichen Brief" 380
  senderRole := .given .yes
  recipientRole := .given .yes
  normVersionApplies := .yes
  legallySentByThisTraderToThisRecipient := .yes
  communication := .received (event "Noor erhält den Brief" 530) .yes .unknown
  kind := .prizePromise
  appearanceOfExistingWinForThisRecipient := .yes
  sendsPreciselyThisPrizeInTheImpression := .yes
  statedPrize := .money (.found 154999)
  actualWinConfirmed := .no }

set_option maxRecDepth 18000
set_option maxHeartbeats 50000000

theorem competitive_announcement_requires_a_real_deadline_and_relevant_entry :
    (contest.valid assessedAt).established ∧
    (missingDeadline.valid assessedAt).established false ∧
    unsettled (deadlineNotEstablished.valid assessedAt) ∧
    (farid.timely contest assessedAt).established ∧
    (late.timely contest assessedAt).established false ∧
    (withdrawnSubmission.eligible contest assessedAt).established ∧
    (withdrawnSubmission.eligible revocableContest assessedAt).established false :=
  by decide +kernel

theorem the_designee_or_the_default_issuer_makes_a_binding_conformity_decision :
    (admittedIris.admitted contest assessedAt).established ∧
    (declinedIris.rejected contest assessedAt).established ∧
    (declinedIris.admitted contest assessedAt).established false ∧
    ((assessment iris award.issuer .yes).admitted contest assessedAt).established false ∧
    ((assessment iris award.issuer .yes).admitted noJudge assessedAt).established ∧
    unsettled ((assessment iris award.issuer .yes).admitted uncertaintyJudge assessedAt) ∧
    ((assessment late "Musin" .yes).effective contest assessedAt).established false :=
  by decide +kernel

theorem a_binding_comparison_awards_a_single_prize_shares_or_the_lot :
    (selected.binding contest assessedAt).established ∧
    (singleWinner.fullPrize contest iris.person assessedAt).established ∧
    (selected.fullPrize contest iris.person assessedAt).established false ∧
    (selected.equalShare contest iris.person assessedAt).2 = some (mkRat 1 2) ∧
    (selected.equalShare trophy iris.person assessedAt).2 = none ∧
    (selected.lotWinner trophy lot farid.person assessedAt).established ∧
    unsettled ({selected with identicalMeritIfSeveral := .unknown}.equalShare contest iris.person assessedAt).1 ∧
    ({selected with preferencesMade := event "Verfrühte Auswahl" 499}.binding contest assessedAt).established false :=
  by decide +kernel

theorem demand_for_a_work_depends_on_public_terms_and_the_same_object :
    (request.mayDemand expresslyTransferred iris assessedAt).established ∧
    (request.mayDemand contest iris assessedAt).established false ∧
    (request.mayDemand expresslyTransferred farid assessedAt).established false ∧
    unsettled (request.mayDemand {contest with announcedTransferOfOwnership := .unknown} iris assessedAt) :=
  by decide +kernel

theorem objective_prize_notice_and_the_parties_do_not_require_an_actual_win :
    personalPrize.actualWinConfirmed = .no ∧ (personalPrize.prizeOwed assessedAt).established ∧
    personalPrize.moneyOwed assessedAt = some 154999 ∧
    ({personalPrize with kind := .comparableNotice,actualWinConfirmed := .unknown}.prizeOwed assessedAt).established ∧
    ({personalPrize with appearanceOfExistingWinForThisRecipient := .no}.prizeOwed assessedAt).established false ∧
    ({personalPrize with recipientRole := .given .no}.prizeOwed assessedAt).established false ∧
    unsettled ({personalPrize with communication := .unknown}.prizeOwed assessedAt) ∧
    ({personalPrize with communication := .received (event "Vermeintlicher früherer Empfang" 300) .yes .unknown}.prizeOwed assessedAt).established false :=
  by decide +kernel

private def finding (id : String) (sources : List String) (subject outcome : String) (g : Guard) : Branch String :=
  ⟨id,sources,subject,outcome,g,none⟩
private def exhibit (id description : String) (findings : List (Branch String)) : PackageCase :=
  ⟨id,description,findings,some assessedAt,[],[]⟩
private def cFinding (id : String) (sources : List String) (outcome : String) (g : Guard) :=
  finding id sources award.id outcome g
private def nFinding (id : String) (sources : List String) (outcome : String) (g : Guard) :=
  finding id sources personalPrize.id outcome g

def cases : List PackageCase := [
  exhibit "661-BEWERBUNGSFRIST" "Die Frist steht in der Veröffentlichung. Eine Bewerbung geht genau zum festgestellten Ende ein, eine weitere danach." [
    cFinding "gueltig" [deadlineSource] "Preiswettbewerb mit Frist ist gültig" (contest.valid assessedAt),
    cFinding "fristende" [deadlineSource] "Farid hat sich fristgerecht beworben" (farid.timely contest assessedAt),
    cFinding "nachfrist" [deadlineSource] "Burak hat sich fristgerecht beworben" (late.timely contest assessedAt)],
  exhibit "661-FRIST-FEHLT-ODER-OFFEN" "Die Bekanntmachung nennt ausdrücklich keine Frist oder das Vorliegen einer Frist ist ungeklärt." [
    cFinding "ohne-frist" [deadlineSource] "Preiswettbewerb ohne Frist ist gültig" (missingDeadline.valid assessedAt),
    cFinding "offene-frist" [deadlineSource] "Preiswettbewerb bei ungeklärter Frist ist gültig" (deadlineNotEstablished.valid assessedAt)],
  exhibit "661-ZUGANG-TROTZ-WIDERRUF" "Ein Widerruf ist vor der Bewerbung bekannt gemacht. Bei verbindlicher Frist wird der rechtlich zuvor geklärte Verzicht bzw. Vorbehalt verglichen." [
    cFinding "unwiderruflich" [deadlineSource,PublicReward.fixedTimeSource] "Die Bewerbung bleibt beachtlich"
      (withdrawnSubmission.eligible contest assessedAt),
    cFinding "widerruflich" [deadlineSource,PublicReward.untilActionSource] "Die Bewerbung bleibt bei bestätigtem Widerrufsvorbehalt beachtlich"
      (withdrawnSubmission.eligible revocableContest assessedAt)],
  exhibit "661-ENTSCHEIDER" "Musin ist als Entscheider benannt. Im Vergleichsfall fehlt die Benennung." [
    cFinding "benannt" [judgeSource,bindingSource] "Die benannte Person lässt Iris verbindlich zu"
      (admittedIris.admitted contest assessedAt),
    cFinding "fremde-entscheidung" [judgeSource,bindingSource] "Die Stiftung ist trotz Benennung selbst zuständig"
      ((assessment iris award.issuer .yes).admitted contest assessedAt),
    cFinding "ersatz" [judgeSource,bindingSource] "Ohne Benennung ist die Stiftung als Auslobende zuständig"
      ((assessment iris award.issuer .yes).admitted noJudge assessedAt),
    cFinding "zurueckweisung" [judgeSource,bindingSource] "Die benannte Person weist die Bewerbung verbindlich zurück"
      (declinedIris.rejected contest assessedAt)],
  exhibit "661-AUSWAHL-UND-GLEICHER-RANG" "Die bindende Auswahl sieht einen alleinigen Vorrang oder zwei gleichwertige Bewerbungen vor." [
    cFinding "vorrang" [judgeSource,bindingSource] "Iris erhält den Preis als einzige Siegerin"
      (singleWinner.fullPrize contest iris.person assessedAt),
    cFinding "haelfte" [equalSource,RewardAllocation.equalSource] "Iris erhält die Hälfte der Geldbelohnung"
      (selected.equalShare contest iris.person assessedAt).1,
    cFinding "los" [equalSource,RewardAllocation.lotSource] "Farid erhält den unteilbaren Pokal nach dem Los"
      (selected.lotWinner trophy lot farid.person assessedAt)],
  exhibit "661-EIGENTUM-VERLANGEN" "Die Stiftung verlangt Übereignung genau des eingereichten Werks. Entscheidend ist die im Voraus veröffentlichte Bedingung." [
    cFinding "bestimmt" [ownershipSource] "Das konkret bezeichnete Werk darf zur Übereignung verlangt werden"
      (request.mayDemand expresslyTransferred iris assessedAt),
    cFinding "nicht-bestimmt" [ownershipSource] "Die Stiftung darf das Werk ohne veröffentlichte Übereignungsbedingung verlangen"
      (request.mayDemand contest iris assessedAt),
    cFinding "fremdes-werk" [ownershipSource] "Der Anspruch erfasst auch das fremde Werk"
      (request.mayDemand expresslyTransferred farid assessedAt)],
  exhibit "661a-GEWINNZUSAGE" "Ein Unternehmer sendet Noor eine persönlich gestaltete Gewinnzusage. Noor hat tatsächlich kein Los gewonnen." [
    nFinding "senden" [dispatchSource,impressionSource] "Der Brief vermittelt der Verbraucherin den Eindruck eines bereits gewonnenen Preises"
      (personalPrize.qualifies assessedAt),
    nFinding "preis" [deliverySource] "Der Unternehmer schuldet den für Noor bezeichneten Geldpreis, 1549,99 Euro"
      (personalPrize.prizeOwed assessedAt)],
  exhibit "661a-VERGLEICHBARE-MITTEILUNG" "Eine vergleichbare Mitteilung vermittelt nach geprüftem Inhalt denselben Eindruck." [
    nFinding "preis" [dispatchSource,impressionSource,deliverySource] "Der konkret bezeichnete Preis ist geschuldet"
      ({personalPrize with kind := .comparableNotice}.prizeOwed assessedAt)],
  exhibit "661a-CHANCE-UND-EMPFAENGER" "Eine Mitteilung enthält nur eine Gewinnchance. Ein Vergleich betrifft ein Unternehmen statt einer Verbraucherin." [
    nFinding "chance" [impressionSource,deliverySource] "Die Gewinnchance trägt einen Anspruch auf den Preis"
      ({personalPrize with appearanceOfExistingWinForThisRecipient := .no}.prizeOwed assessedAt),
    nFinding "gewerblich" [dispatchSource,deliverySource] "Der gewerbliche Empfänger hat einen Anspruch nach § 661a BGB"
      ({personalPrize with recipientRole := .given .no}.prizeOwed assessedAt),
    nFinding "zugang-offen" [dispatchSource,deliverySource] "Der Preis ist bei ungeklärter Reichweite der Absendung geschuldet"
      ({personalPrize with communication := .unknown}.prizeOwed assessedAt)]]

def package : Package := ⟨"prize-contests-and-notices","Preiswettbewerbe und Gewinnzusagen nach §§ 661 und 661a BGB",cases⟩

end GermanLegalLean.BGB.PrizeContestCases
