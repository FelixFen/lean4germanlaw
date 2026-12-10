import GermanLegalLean.Statutes.BGB.MaintenanceWaiverAndDeath
import GermanLegalLean.Statutes.BGB.MaintenanceOutsideMarriage
import GermanLegalLean.Statutes.BGB.MaintenancePerformanceCases

namespace GermanLegalLean.BGB.MaintenanceArrearsCases

open MaintenanceArrears MaintenanceWaiverAndDeath MaintenanceOutsideMarriage
open MaintenancePerformance (DatedClaimEvent)
open MaintenancePerformanceCases (date)
open RelativeSupport (Review)
open Deadlines (Date)

private def r : Review := ⟨⟨"Familienakte U-713","Maja","Piet","rechtlich ausgewiesener Teilbetrag P-53"⟩,20,160,.yes⟩
private def event (id : String) (t : Tick) (day : Date) : DatedClaimEvent := ⟨r.context,⟨id,t,.yes⟩,day,.yes⟩
private def basis : MaintenancePerformance.Basis := .determined r.context "Gesondert belegter gesetzlicher Unterhaltsanspruch genau für diesen Teil" .yes
private def claim : RetrospectiveClaim := ⟨r.context,date 2026 6 5,.yes,
  event "Dieselbe Unterhaltsposition wird tatsächlich geltend gemacht" 100 (date 2026 8 15),.yes,.performance⟩
private def initial : FirstOfMonthGround := ⟨r.context,date 2026 6 1,.yes⟩
private def dataRequest : PriorTrigger := ⟨
  event "Anforderung der Einkommens- und Vermögensauskunft geht konkret zu" 28 (date 2026 6 14),
  .demandForInformation,"Maja","Auskunft für den konkret ausgewiesenen Monatsanspruch",.yes,.unknown,.unknown⟩
private def lateDebtor : PriorTrigger := ⟨
  event "Verzug des Verpflichteten für den bezeichneten Unterhalt tritt ein" 14 (date 2026 6 3),
  .default,"Piet","Rechtlich bestätigter Verzug am 3. Juni",.yes,.unknown,.unknown⟩
private def pending : PriorTrigger := ⟨event "Die wirkliche Unterhaltsklage ist rechtshängig" 18 (date 2026 6 4),
  .pendingLawsuit,"Maja","Rechtshängige Klage über genau denselben Monatsteil",.yes,.unknown,.unknown⟩
private def history (entries : List PriorTrigger) (complete : Evidence := .yes) : TriggerFile := ⟨r.context,entries,complete⟩

private def exceptionalClaim : RetrospectiveClaim := {claim with
  dayOfClaimedPortion := date 2025 5 14
  asserted := event "Konkreter Sonderbedarf wird nach dem gewöhnlichen Jahresende geltend gemacht" 88 (date 2026 5 16)}
private def exceptionalNeed : SpecialNeed :=
  ⟨r.context,event "Sonderbedarf entsteht tatsächlich und rechtlich" 20 (date 2025 5 14),
    "Rechtlich bestätigte unregelmäßige außergewöhnlich hohe Aufwendung",.yes,.yes,.unknown,.no⟩
private def beforeNeed : PriorTrigger := {lateDebtor with
  dated := event "Vor der Entstehung als Verzug bezeichneter Vorgang" 18 (date 2025 5 14)}
private def afterNeed : PriorTrigger := {lateDebtor with
  dated := event "Wirksamer Verzug für gerade diesen bereits entstandenen Sonderbedarf" 24 (date 2025 5 14)}
private def filedOnLastDay : RetrospectiveClaim := {exceptionalClaim with
  asserted := event "Sonderbedarf wird am nachgewiesenen letzten Tag verlangt" 85 (date 2026 5 14)}

private def impediment : Hindrance := ⟨r.context,"Rechtlich gehinderte Geltendmachung H-3",date 2026 5 3,date 2026 6 15,.yes,
  .legal "Für diesen Anspruch rechtlich bestätigte formelle Hinderung" .yes⟩
private def realObstacle : Hindrance := {impediment with kind := .factual "Konkret festgestellte Verhinderung im Verantwortungsbereich des Verpflichteten" .yes .yes}
private def hardship : HardshipAssessment := ⟨r.context,impediment.scopeId,.originalRecipient,⟨r.context,65000,.yes⟩,
  .found (.installments [⟨date 2026 9 1,35000⟩,⟨date 2026 10 1,30000⟩]),.yes⟩
private def replacement : HardshipAssessment := {hardship with
  payee := .reimbursement "Karla" "Karla leistet tatsächlich anstelle des Verpflichteten" .yes .yes 65000}
private def excessiveInstallments := {hardship with result := .found (.installments [⟨date 2026 9 1,35000⟩,⟨date 2026 10 1,40000⟩])}

private def waiver : WaiverAttempt := ⟨r.context,event "Konkret beurteilte Abrede über den Verzicht auf die bevorstehende Zahlung" 9 (date 2026 5 18),
  date 2026 6 5,.yes,.yes,.unknown⟩
private def madeAdvance := event "Tatsächliche rechtlich zugeordnete Unterhaltsvorausleistung" 9 (date 2026 6 1)
private def prepayment : PrepaymentReview :=
  ⟨r.context,madeAdvance,event "Maja wird erneut bedürftig" 16 (date 2026 7 7),
    date 2026 8 31,.yes,.yes,.yes,.yes,.ordinaryMoneyRent (date 2026 6 1) .yes⟩
private def chosen : PrepaymentPeriod := .debtorDetermined (date 2026 6 1) (date 2026 9 2) madeAdvance .yes .yes
private def incompatibleDetermination : PrepaymentPeriod :=
  .debtorDetermined (date 2026 6 1) (date 2026 9 2) {madeAdvance with event.atTime := 8} .yes .yes

private def death : PartyDeath := ⟨r.context,.claimant,"Maja",
  event "Die genau bezeichnete Anspruchsberechtigte verstirbt" 61 (date 2026 6 22),.yes⟩
private def afterDeath := StatusAtDeath.ordinaryFuture r.context (date 2026 7 1) .yes
private def theirArrears := StatusAtDeath.past ⟨r.context,date 2026 5 15,.damagesForNonPerformance,.yes,.unknown⟩
private def alreadyDue := StatusAtDeath.dueInAdvance ⟨r.context,date 2026 6 22,.yes,.yes,.yes⟩
private def notYetDue := StatusAtDeath.dueInAdvance ⟨r.context,date 2026 7 1,.yes,.unknown,.yes⟩
private def funeral : FuneralGap := ⟨r.context,"Maja","Rechtlich geprüfte und konkret belegte Bestattung B-22",
  ⟨r.context,120000,.yes⟩,⟨r.context,40000,.yes⟩,.yes,.yes⟩

private def family : FamilyKey := ⟨"Maja","Nika","Piet","Personenstands- und Unterhaltsakte U-713"⟩
private def outside : FamilyScope := ⟨r.context,family,.yes,.yes,.yes,.yes,.yes⟩
private def normal : RuleSelection := ⟨family,r.context,.found none,.no,.yes⟩
private def special : RuleSelection := ⟨family,r.context,.found (some .birthMaintenance),.yes,.unknown⟩

private def openGuard (g : Guard) : Bool := !g.established && !g.established false
private def disputedGuard (g : Guard) : Bool := openGuard g && g.gaps.any (·.evidence == Evidence.disputed)
private def exact (a x : Nat) : Guard := .check s!"Der konkret berechnete Betrag beträgt genau {a} Cent" (a == x)
private def twoParts (out : Enforcement) : Guard :=
  match out with
  | .installments [a,b] => .all [exact 35000 a.cents,exact 30000 b.cents]
  | _ => .bottom

set_option maxRecDepth 36000
set_option maxHeartbeats 156000000

theorem each_ordinary_trigger_can_open_recovery_and_the_first_day_needs_its_own_legal_basis :
    ((history [dataRequest]).ordinaryRecovery claim r basis [initial]).established ∧
    ((history [dataRequest]).ordinaryRecovery claim r basis [{initial with liabilityAlreadyExistedInPrincipleOnThisDay := .no}]).established false ∧
    openGuard ((history [dataRequest]).ordinaryRecovery claim r basis []) ∧
    ((history [lateDebtor]).ordinaryRecovery claim r basis []).established ∧
    ((history [pending]).ordinaryRecovery claim r basis []).established ∧
    ((history []).ordinaryRecovery claim r basis []).established false ∧
    openGuard ((history [] .unknown).ordinaryRecovery claim r basis []) ∧
    disputedGuard ((history [dataRequest,{dataRequest with dated.date := date 2026 6 13}]).ordinaryRecovery claim r basis [initial]) := by decide +kernel

theorem special_need_stops_after_the_year_without_a_qualifying_prior_event :
    (exceptionalNeed.mayDemandForPast (history []) filedOnLastDay r basis).established ∧
    (exceptionalNeed.mayDemandForPast (history []) exceptionalClaim r basis).established false ∧
    (exceptionalNeed.mayDemandForPast (history [afterNeed]) exceptionalClaim r basis).established ∧
    (exceptionalNeed.mayDemandForPast (history [beforeNeed]) exceptionalClaim r basis).established false ∧
    ({exceptionalNeed with irregular := .no}.mayDemandForPast (history []) filedOnLastDay r basis).established false ∧
    openGuard ({exceptionalNeed with correctionLegallyAppliesToThisRecognizedLimit := .unknown}.mayDemandForPast (history []) exceptionalClaim r basis) := by decide +kernel

theorem recognized_hindrance_and_individual_hardship_are_separate_for_both_payees :
    (impediment.mayDemandForPast claim r basis).established ∧
    (realObstacle.mayDemandForPast claim r basis).established ∧
    ({realObstacle with kind := .factual "Festgestellter fremder Vorgang" .yes .no}.mayDemandForPast claim r basis).established false ∧
    (hardship.withEnforcement impediment claim r basis twoParts).established ∧
    (replacement.withEnforcement impediment claim r basis twoParts).established ∧
    (excessiveInstallments.withEnforcement impediment claim r basis twoParts).established false ∧
    openGuard ({replacement with result := .unknown}.withEnforcement impediment claim r basis twoParts) := by decide +kernel

theorem future_waiver_and_actual_prepayment_have_different_legal_limits :
    (waiver.prohibited r basis).established ∧
    ({waiver with targetDay := date 2026 5 14}.prohibited r basis).established false ∧
    (prepayment.stillDischarges r basis).established ∧
    ({prepayment with claimedDay := date 2026 9 1}.stillDischarges r basis).established false ∧
    ({prepayment with claimedDay := date 2026 9 1, chosenPeriod := chosen}.stillDischarges r basis).established ∧
    disputedGuard ({prepayment with chosenPeriod := incompatibleDetermination}.stillDischarges r basis) := by decide +kernel

theorem death_preserves_due_or_accrued_parts_and_funeral_duty_is_limited_to_the_unobtainable_amount :
    (afterDeath.extinguishes death r basis).established ∧
    (theirArrears.preserves death r).established ∧
    (theirArrears.extinguishes death r basis).established false ∧
    (alreadyDue.preserves death r).established ∧
    (notYetDue.extinguishes death r basis).established ∧
    (death.withBurialCostDuty funeral r basis (exact 80000)).established ∧
    openGuard (death.withBurialCostDuty {funeral with confirmedObtainingTheseCostsFromTheActualHeir := .unknown} r basis (exact 80000)) ∧
    (death.withBurialCostDuty {funeral with recoverableFromHeir.cents := 120000} r basis (exact 80000)).established false := by decide +kernel

theorem applicable_family_configuration_preserves_general_rules_except_for_a_verified_deviation :
    (outside.applies r).established ∧
    (normal.generalRulesApply outside r).established ∧
    (normal.priorityOf outside r .birthMaintenance).established false ∧
    disputedGuard ({normal with actuallyModifiesThisQuestion := .yes}.generalRulesApply outside r) ∧
    disputedGuard ({normal with actuallyModifiesThisQuestion := .yes}.priorityOf outside r .mothersFuneral) ∧
    (special.priorityOf outside r .birthMaintenance).established ∧
    (special.generalRulesApply outside r).established false ∧
    openGuard ({special with actuallyModifiesThisQuestion := .no}.generalRulesApply outside r) ∧
    ({outside with noFatherByDeathOfSpouseUnder1593 := .no}.applies r).established false ∧
    ({outside with parentsDidNotMarryEachOtherAfterTheBirth := .no}.applies r).established false := by decide +kernel

private def result (id label : String) (ids : List String) (g : Guard) : Branch String := ⟨id,ids,r.key.portion,label,g,none⟩
private def makeCase (id label : String) (findings : List (Branch String)) : PackageCase := ⟨id,label,findings,some r.examinedAt,[],[]⟩

def cases : List PackageCase := [
  makeCase "1613-AUSLOESER-UND-MONATSANFANG" "Drei verschiedene Ereignisse können Rückstände desselben genau bezeichneten Anspruchs eröffnen. Für die Auskunft am 14. Juni kommt es zusätzlich auf den am Monatsersten bestehenden Anspruchsgrund an." [
    result "auskunft" "Die wirksam zugegangene Auskunftsaufforderung trägt den Rückstand für den konkret beurteilten Monat"
      [informationSource] ((history [dataRequest]).ordinaryRecovery claim r basis [initial]),
    result "verzug" "Tatsächlich eingetretener Verzug trägt Zahlung für den anschließenden bereits vor der Erhebung liegenden Anspruchsteil"
      [delaySource] ((history [lateDebtor]).ordinaryRecovery claim r basis []),
    result "rechtshaengigkeit" "Die tatsächlich rechtshängige Klage betrifft diesen Unterhalt und trägt den konkret später entstandenen Teil"
      [litigationSource] ((history [pending]).ordinaryRecovery claim r basis []),
    result "monatserster" "Der konkret bestätigte Rechtsgrund am ersten Tag des Auslösermonats eröffnet den früheren Anspruchsteil"
      [monthSource] ((history [dataRequest]).ordinaryRecovery claim r basis [initial]),
    result "ungesicherter-erster" "Der Anspruch lässt sich für den Zeitraum vor dem Auslöser bei ungesichertem Grund am Monatsersten durchsetzen"
      [monthSource] ((history [dataRequest]).ordinaryRecovery claim r basis [])],
  makeCase "1613-SONDERBEDARF-EINJAHR" "Ein außergewöhnlich hoher unregelmäßiger Sonderbedarf ist entstanden. Die Varianten legen die Anspruchserhebung auf den letzten Tag und danach. Ein konkret geprüftes Verzugsereignis wird vor oder nach Entstehung angesetzt." [
    result "am-letzten-tag" "Der Sonderbedarf kann am letzten Tag des beurteilten Jahres ohne einen Auslöser nach Absatz 1 verlangt werden"
      [specialNeedSource] (exceptionalNeed.mayDemandForPast (history []) filedOnLastDay r basis),
    result "spaeter-mit-verzug" "Nach Ablauf des Jahres reicht der für genau diesen Bedarf rechtzeitig festgestellte Verzug aus"
      [oneYearSource] (exceptionalNeed.mayDemandForPast (history [afterNeed]) exceptionalClaim r basis),
    result "verzug-vor-entstehung" "Ein vor Entstehung als Verzug bezeichnetes Ereignis trägt die späte Geltendmachung auch bei deutlich geklärter Reihenfolge"
      [oneYearSource] (exceptionalNeed.mayDemandForPast (history [beforeNeed]) exceptionalClaim r basis)],
  makeCase "1613-HINDERNIS-HAERTE-UND-DRITTER" "Ein früherer Teil war konkret an der Geltendmachung gehindert. Zwei individuell festgestellte Teilbeträge und der Ersatz für die Leistung eines Dritten werden gesondert geprüft." [
    result "rechtliche-verhinderung" "Der rechtlich bestätigte Zeitraum der Verhinderung eröffnet eine Ausnahme für denselben Unterhaltsteil"
      [legalObstacleSource] (impediment.mayDemandForPast claim r basis),
    result "tatsaechliche-verhinderung" "Ein tatsächliches dem Verpflichteten rechtlich zugeordnetes Hindernis trägt die Wirkung für genau den beurteilten Zeitraum"
      [factualObstacleSource] (realObstacle.mayDemandForPast claim r basis),
    result "teilbetraege" "Die konkret beurteilte Härte erlaubt 350 EUR und 300 EUR in den zwei bestimmten Teilbeträgen"
      [hardshipSource] (hardship.withEnforcement impediment claim r basis twoParts),
    result "dritte" "Dieselbe rechtlich bestimmte Härtegrenze wirkt bei der Ersatzforderung der konkret belegt einspringenden Karla"
      [thirdPersonSource] (replacement.withEnforcement impediment claim r basis twoParts),
    result "inkonsistente-teilbetraege" "Die Teilbeträge dürfen den ursprünglichen konkret zugeordneten Zahlungsbetrag übersteigen"
      [hardshipSource] (excessiveInstallments.withEnforcement impediment claim r basis (fun _ => .top))],
  makeCase "1614-ZUKUNFT-UND-VORAUSLEISTUNG" "Eine Unterhaltsverzichtsabrede erfasst eine erst spätere Leistung. Die erneute Bedürftigkeit in anderen Varianten lässt die vorausgezahlten Abschnitte unterschiedlich wirken." [
    result "zukuenftiger-verzicht" "Die konkret ausgewiesene Vereinbarung verzichtet auf Unterhalt für die Zukunft und ist gesetzlich unzulässig"
      [waiverSource] (waiver.prohibited r basis),
    result "dreimonatszeitraum" "Der konkrete 31. August liegt noch innerhalb des § 760 Abs. 2 zugeordneten Dreimonatsabschnitts"
      [advance760Source] (prepayment.stillDischarges r basis),
    result "vierter-monat" "Der gesetzliche Dreimonatsabschnitt lässt den konkret geprüften 1. September weiterhin durch die Vorausleistung erfüllt sein"
      [advance760Source] ({prepayment with claimedDay := date 2026 9 1}.stillDischarges r basis),
    result "angemessener-zeitabschnitt" "Für genau diese eigene wirksame Bestimmung wurde der 1. September als innerhalb des angemessenen Abschnitts belegt"
      [chosenPeriodSource] ({prepayment with claimedDay := date 2026 9 1, chosenPeriod := chosen}.stillDischarges r basis)],
  makeCase "1615-ERLOESCHEN-ERHALTUNG-UND-BEERDIGUNG" "Die unterhaltsberechtigte Maja stirbt. Geprüft werden ein künftiger Anspruchsteil, Rückstände und jeweils schon oder noch nicht fällige Vorausleistungen. Der vom Erben zu erlangende Teil der Bestattungskosten wird ermittelt." [
    result "kuenftige-leistung" "Der konkret beurteilte spätere Anspruchsteil erlischt mit dem tatsächlich nachgewiesenen Tod der Partei"
      [extinctionSource] (afterDeath.extinguishes death r basis),
    result "vergangener-ersatz" "Der bereits vorher entstandene konkrete Schadensersatz wegen Nichterfüllung bleibt erhalten"
      [accruedSource] (theirArrears.preserves death r),
    result "faellige-vorausleistung" "Die im konkret bezeichneten Todeszeitpunkt fällige Vorausleistung bleibt erhalten"
      [matureAdvanceSource] (alreadyDue.preserves death r),
    result "nicht-faellige-vorausleistung" "Auch die erst im nachfolgenden Monat fällige Vorausleistung bleibt in dieser Variante erhalten"
      [matureAdvanceSource] (notYetDue.preserves death r),
    result "bestattungskosten" "Von 1.200 EUR Bestattungskosten trägt der Unterhaltspflichtige die 800 EUR, die vom Erben nicht zu erlangen sind"
      [burialSource] (death.withBurialCostDuty funeral r basis (exact 80000))],
  makeCase "1615A-ALLGEMEINER-ABWEICHENDER-WEG" "Für genau diese Familie sind die in Betracht kommenden ehebezogenen Vaterschafts- und Ehekonstellationen einzeln festgestellt. Danach wird eine konkret abweichende Sonderregel geprüft." [
    result "allgemeiner-weg" "Die allgemeinen Vorschriften gelten für den bezeichneten Anspruch im konkret erfassten Familienverhältnis"
      [applicabilitySource] (normal.generalRulesApply outside r),
    result "sondervorschrift" "Die zugeordnete Sondervorschrift zum Geburtsunterhalt hat im tatsächlich abweichend geregelten Teil Vorrang"
      [exceptionSource] (special.priorityOf outside r .birthMaintenance),
    result "spaetere-ehe" "Die Sonderabgrenzung gilt auch bei nachgewiesener späterer Ehe dieser Eltern"
      [applicabilitySource] ({outside with parentsDidNotMarryEachOtherAfterTheBirth := .no}.applies r)]]

def package : Package := ⟨"maintenance-arrears-and-survival","Rückwirkender Unterhalt, Vorausleistung, Tod und anwendbare Vorschriften",cases⟩

end GermanLegalLean.BGB.MaintenanceArrearsCases
