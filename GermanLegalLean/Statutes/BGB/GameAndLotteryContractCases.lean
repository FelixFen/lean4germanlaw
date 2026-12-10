import GermanLegalLean.Statutes.BGB.GameAndLotteryContracts
import GermanLegalLean.Statutes.BGB.AnnuityPromiseFormCases

namespace GermanLegalLean.BGB.GameAndLotteryContractCases

open GameAndLotteryContracts
open AnnuityPromiseFormCases.Fixtures (event row isOpen)

def first := "Miriam Latz"
def second := "Stefan Maier"

def agreement (kind : Kind) (id : String) : Agreement :=
  let activity : Activity := ⟨"Bezeichnetes Ereignis für " ++ id,"Genaue Regeln " ++ id,"Durchführung D4 " ++ id,first,"Gebiet L",kind⟩
  ⟨⟨id,activity,second⟩,event ("Vertrag " ++ id) 90,720,.yes,.yes,.yes⟩

def wager : Review := {agreement := agreement .wager "Privatwette W9"}
def game : Review := {agreement := agreement .game "Bezeichnetes Spiel S5"}
def publicLottery : Review := {agreement := agreement .lottery "Lotterievertrag L11"}
def raffle : Review := {agreement := agreement .raffle "Ausspielvertrag A11"}

def exactPermit (review : Review) : Permit :=
  ⟨review.agreement.key.activity,"Im Fall sicher zugeordneter Bescheid G13","Synthetische zuständige Landesbehörde",
    event "Tatsächliche Erteilung des Genehmigungsbescheids" 64,80,.found (some 550),.yes,.yes,.unknown,.unknown⟩

def verifiedAbsence (review : Review) : NoApplicableApproval :=
  ⟨review.agreement.key,review.agreement.concluded.name,review.agreement.concluded.atTime,.yes,.yes⟩

def permitted (r : Review) : Review :=
  {r with approval.document := .found (some (exactPermit r))}

def approved := permitted publicLottery
def approvedRaffle := permitted raffle

def unapproved : Review :=
  {publicLottery with approval.negativeReview := .found (verifiedAbsence publicLottery)}

def contradictoryPermit : Review :=
  {approved with approval.negativeReview := .found (verifiedAbsence publicLottery)}

def permitForOtherEvent : Review :=
  {publicLottery with approval.document := .found (some {exactPermit publicLottery with activity.occurrence := "Andere Ziehung"})}

def laterPermit : Review :=
  {publicLottery with approval.document := .found (some {exactPermit publicLottery with grant.atTime := 230})}

def resultOf (r : Review) : GameOutcome :=
  ⟨r.agreement.key,event "Rechtlich festgestellter Ausgang gerade dieses Spiels" 126,first,second,.yes,.unknown⟩

def agreementToSettle (r : Review) (kind : SettlementKind := .acknowledgment) : Settlement :=
  ⟨r.agreement.key,"Konkrete Erfüllungsabrede E15",event "Spätere Erfüllungsabrede" 175,
    second,first,kind,.yes,.yes,.unknown⟩

def delivered (r : Review) (purpose : PerformanceBasis := .directGamePerformance) : ProvidedPerformance :=
  ⟨r.agreement.key,"Konkret ermittelter Leistungsbezug F25",event "Tatsächliche Ausführung der Leistung F25" 230,
    second,first,.money ⟨3500,"EUR-Cent"⟩,purpose,.yes,.unknown⟩

def reclaim (p : ProvidedPerformance) : RecoveryRequest :=
  ⟨p.activityAgreement,p.transferId,p.transfer.name,p.transfer.atTime,p.payer,p.recipient,.onlyAbsenceOfGameDebt⟩

def directPay := delivered wager
def retainedItem : ProvidedPerformance :=
  {delivered game with object := .other "Tatsächlich übergebener konkret bezeichneter Pokal"}

def fulfilledAcknowledgment : ProvidedPerformance :=
  delivered wager (.performanceOfSettlement (agreementToSettle wager) (resultOf wager))

def independentlyAllegedRestitution : RecoveryRequest :=
  {reclaim directPay with reason := .separatelyInvokedGround "Eigenständig zu prüfende Rückforderung wegen behaupteten gesetzlichen Verbots nach §§ 134, 812, 817 BGB"}

theorem a_confirmed_game_or_wager_creates_no_debt_within_the_tested_rule :
    wager.noDebt.established = true ∧
      game.noDebt.established = true ∧
      isOpen ({wager with agreement.classificationOfThisActivity := .unknown}.noDebt) = true ∧
      ({wager with agreement.key.activity.kind := .outside}.noDebt).established false = true := by decide +kernel

theorem only_the_same_provided_performance_is_barred_for_absence_of_the_game_debt :
    ((reclaim directPay).barredForThisReason directPay wager).established = true ∧
      ((reclaim retainedItem).barredForThisReason retainedItem game).established = true ∧
      (independentlyAllegedRestitution.barredForThisReason directPay wager).established false = true ∧
      ((independentlyAllegedRestitution.findings directPay wager).any fun r =>
        r.id == "other-recovery-ground-requires-own-legal-review" && isOpen r.guard) = true ∧
      ({reclaim directPay with transferAt := 245}.barredForThisReason directPay wager).established false = true ∧
      ({reclaim directPay with claimant := "Unbeteiligter Dritter"}.barredForThisReason directPay wager).established false = true := by decide +kernel

theorem the_follow_up_agreement_is_bound_to_this_loser_this_winner_and_the_purpose :
    ((agreementToSettle wager).carriesNoDebt (resultOf wager) wager).established = true ∧
      ((agreementToSettle wager .undertaking).carriesNoDebt (resultOf wager) wager).established = true ∧
      ({agreementToSettle wager with purposeWasToSettleThisVeryGameOrWager := .no}.carriesNoDebt (resultOf wager) wager).established false = true ∧
      ({agreementToSettle wager with debtor := first, creditor := second}.carriesNoDebt (resultOf wager) wager).established false = true ∧
      ((agreementToSettle wager).carriesNoDebt {resultOf wager with resolved.atTime := 80} wager).established false = true ∧
      ((reclaim fulfilledAcknowledgment).barredForThisReason fulfilledAcknowledgment wager).established = true := by decide +kernel

theorem exact_state_approval_and_proved_absence_yield_the_two_distinct_legal_routes :
    approved.stateApprovedContract.established = true ∧
      approvedRaffle.stateApprovedContract.established = true ∧
      approved.appliesGameRuleToLottery.established false = true ∧
      unapproved.appliesGameRuleToLottery.established = true ∧
      unapproved.noDebt.established = true ∧
      ((reclaim (delivered unapproved)).barredForThisReason (delivered unapproved) unapproved).established = true ∧
      isOpen publicLottery.stateApprovedContract = true ∧
      isOpen publicLottery.appliesGameRuleToLottery = true ∧
      isOpen permitForOtherEvent.stateApprovedContract = true ∧
      isOpen laterPermit.stateApprovedContract = true ∧
      (contradictoryPermit.stateApprovedContract.gaps.any (·.evidence == Evidence.disputed)) = true := by decide +kernel

def gameRow (id description : String) (r : Review) (extra : List (Branch String) := []) : PackageCase :=
  row "game-contract" id description r.agreement.asOf (r.findings ++ extra)

def cases : List PackageCase := [
  gameRow "game-no-obligation" "Die zwei Personen schlossen die juristisch als Spiel eingeordnete Vereinbarung." game,
  gameRow "wager-payment-no-recovery-merely-for-absence" "Zwischen den Beteiligten liegt eine Wette vor. Nach der tatsächlichen Zahlung fordert der Verlierer sie allein wegen der fehlenden Wettschuld zurück."
    wager ((reclaim directPay).findings directPay wager),
  gameRow "delivered-item-is-also-the-relevant-performance" "Der konkrete Sachgegenstand wurde zur Erfüllung der Spielschuld übergeben. Behauptet wird eine Rückforderung allein wegen der ursprünglichen Nichtschuld."
    game ((reclaim retainedItem).findings retainedItem game),
  gameRow "another-restitution-ground-remains-separate" "Die Leistung wurde tatsächlich erbracht. Eine Rückforderung wird wegen eines eigenständig behaupteten gesetzlichen Verbots geltend gemacht."
    wager (independentlyAllegedRestitution.findings directPay wager),
  gameRow "the-loser-acknowledges-the-identified-wager" "Der Verlierer gibt gegenüber dem konkreten Gewinner genau für die frühere Wette ein Schuldanerkenntnis ab. Später leistet er tatsächlich für diese Abrede."
    wager ((agreementToSettle wager).finding (resultOf wager) wager ::
      (reclaim fulfilledAcknowledgment).findings fulfilledAcknowledgment wager),
  gameRow "the-loser-concludes-another-obligation-to-settle-the-wager" "Der Verlierer schließt mit dem konkreten Gewinner für dieselbe Wettschuld eine gesonderte Verpflichtungsvereinbarung."
    wager [(agreementToSettle wager .undertaking).finding (resultOf wager) wager],
  gameRow "independent-transaction-outside-wager-settlement" "Die neue Verpflichtungsvereinbarung wird ausdrücklich nicht zur Erfüllung der Wettschuld geschlossen."
    wager [{agreementToSettle wager with purposeWasToSettleThisVeryGameOrWager := .no}.finding (resultOf wager) wager],
  gameRow "synthetic-approved-lottery" "Ein für diese fiktive Lotterie tatsächlich wirksam erteilter staatlicher Genehmigungsbescheid ist als Fallprämisse mit Verfahren, Veranstalter, Gebiet und Laufzeit belegt." approved,
  gameRow "synthetic-approved-raffle" "Eine gesonderte fiktive Ausspielung ist im konkret ausgewerteten Staat, Gebiet und Zeitpunkt genehmigt." approvedRaffle,
  gameRow "synthetic-proved-unapproved-lottery" "Die vollständig geprüfte Genehmigungsakte garantiert die ausdrückliche Feststellung, dass für diese fiktive Lotterie keine einschlägige staatliche Genehmigung wirkte."
    unapproved ((reclaim (delivered unapproved)).findings (delivered unapproved) unapproved),
  gameRow "approval-unknown" "Für die konkret qualifizierte Lotterie fehlt die für diesen Vorgang maßgebliche vollständige Genehmigungsprüfung." publicLottery,
  gameRow "permit-belongs-to-another-draw" "Eine staatliche Genehmigung liegt für eine andere Ziehung vor. Der Rechtsstatus dieser Veranstaltung bleibt offen." permitForOtherEvent,
  gameRow "later-approval-with-unknown-earlier-coverage" "Der Bescheid wurde tatsächlich erst nach dem Vertrag erteilt. Die rechtliche Erstreckung auf den früheren Vertrag ist ungeklärt." laterPermit,
  gameRow "contradictory-approval-records" "Für genau denselben Zeitraum und Vertrag liegen eine wirksam erteilte Genehmigung und die positive Aussage ihres rechtlich vollständigen Ausschlusses vor." contradictoryPermit]

def package : Package :=
  ⟨"game-and-lottery-contracts","Spiel und Wette sowie genehmigte Lotterie und Ausspielung",cases⟩

end GermanLegalLean.BGB.GameAndLotteryContractCases
