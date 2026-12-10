import GermanLegalLean.Examples.EnrichmentInputs
import GermanLegalLean.Statutes.BGB.ContingentRestitution

namespace GermanLegalLean.BGB.ContingentRestitutionCases

open Examples.EnrichmentInputs EnrichmentLiability EnrichmentScope ContingentRestitution

private def receiptKey := ReceiptKey.fromBenefit simple.benefit
private def uncertainty : ContingentRecovery := ⟨receiptKey,.purpose intended,event "Inhalt der Vereinbarung U19" 35,.yes,.yes⟩
private def possibleLoss : ContingentRecovery := ⟨receiptKey,.legalGround title,event "Vorbehalt zum Titel U19 vereinbart" 36,.yes,.yes⟩
private def discovery : OutcomeKnowledge := ⟨receiptKey,.purpose intended,key.recipient,event "Empfänger erfährt vom Ausbleiben" 74,.yes,.yes⟩
private def learnedLoss : OutcomeKnowledge := {discovery with
  outcome := .legalGround title
  learned := event "Empfänger erfährt erstmals vom tatsächlich entfallenen Rechtsgrund" 79}
private def suspicion : OutcomeKnowledge := {discovery with
  learned := event "Empfänger erwartet Ausbleiben" 59
  actuallyLearnedTheRealOutcome := .no}

private def actualYield : FurtherBenefit := ⟨key,
  ⟨{key with subject := "Erlös aus Nutzung der erlangten Maschine"},.money "EUR" (.found 3000),
    event "Gezogene Nutzung U19" 58,.yes,.yes⟩,.yield "Erlös aus gezogener Nutzung" .yes⟩
private def atKnowledge : BalanceAtReview := ⟨actualYield.acquired.key,74,.yes,.yes,.amount "EUR" 1800⟩
private def asYieldValue : Valuation := ⟨actualYield.acquired.key,"EUR",event "Bewertung des Erlöses" 70,58,.found 3000,.yes⟩

theorem the_contingent_kind_of_performance_and_the_later_outcome_share_the_actual_origin :
    (uncertainty.liability failureBasis asOf).supported ∧
    (possibleLoss.liability lossBasis asOf).supported ∧
    (uncertainty.liability failureBasis asOf).eventAt = some 45 ∧
    (possibleLoss.liability lossBasis asOf).eventAt = some 45 ∧
    (uncertainty.applies failureBasis 62).established false ∧
    openGuard (possibleLoss.applies initialBasis asOf) ∧
    ({possibleLoss with anticipatedUncertaintyOrPossibleLoss := .no}.applies lossBasis asOf).established false := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

theorem interest_from_actual_knowledge_has_its_own_date_on_either_contingency :
    (discovery.interestFrom uncertainty failureBasis asOf).supported ∧
    (discovery.interestFrom uncertainty failureBasis asOf).eventAt = some 74 ∧
    (learnedLoss.interestFrom possibleLoss lossBasis asOf).supported ∧
    (learnedLoss.interestFrom possibleLoss lossBasis asOf).eventAt = some 79 ∧
    (suspicion.interestFrom uncertainty failureBasis asOf).guard.established false ∧
    openGuard ({discovery with learnedBy := "Fremde Person"}.established uncertainty failureBasis asOf interestSource) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

theorem yield_loss_is_measured_at_the_time_of_knowledge_instead_of_the_evaluation_date :
    (discovery.yieldLimit uncertainty failureBasis actualYield atKnowledge asYieldValue asOf).established ∧
    openGuard (discovery.yieldLimit uncertainty failureBasis actualYield
      {atKnowledge with determinedAt := asOf} asYieldValue asOf) ∧
    (discovery.yieldLimit uncertainty failureBasis actualYield {atKnowledge with remains := .full} asYieldValue
      asOf).established false ∧
    (discovery.yieldLimit uncertainty failureBasis
      {actualYield with acquired.received.atTime := 77} atKnowledge asYieldValue asOf).established false := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

private def report (id description : String) (branches : List (Branch String)) (asOf : Tick := 90) : PackageCase :=
  ⟨"enrichment-contingent-" ++ id,description,branches,some asOf,[],[]⟩

private def liabilityFinding (terms : ContingentRecovery) (basis : RestitutionBasis) (asOf : Tick := 90) : Branch String :=
  (terms.liability basis asOf).map (fun _ => "Die Haftung behandelt den Anspruch für diesen Nichteintritt oder Wegfall so, als sei er bei Empfang rechtshängig geworden.")

private def yieldFinding (balance : BalanceAtReview) : Branch String :=
  let guard := discovery.yieldLimit uncertainty failureBasis actualYield balance asYieldValue asOf
  let amount := match balance.cappedValue (.further failureBasis actualYield) asYieldValue discovery.learned.atTime with
    | .found n => s!" Bei Kenntniserlangung verbleiben {n} Cent."
    | _ => " Die Restbewertung zum Kenntniszeitpunkt ist offen."
  ⟨"yield-limit-at-knowledge",[usesSource],actualYield.acquired.key.subject,
    "Die Herausgabepflicht für die gezogene Nutzung ist durch den bei Kenntniserlangung verbliebenen Vorteil begrenzt." ++ amount,
    guard,some discovery.learned.atTime⟩

def package : Package := ⟨"enrichment-contingent-liability","Leistungszweck, Rechtsgrundwegfall und Kenntnis nach § 820 BGB",[
  report "failed-uncertain-purpose" "Der rechtlich als ungewiss behandelte Leistungserfolg bleibt später aus."
    [liabilityFinding uncertainty failureBasis,discovery.interestFrom uncertainty failureBasis asOf],
  report "planned-ground-loss" "Den Wegfall des ursprünglich wirksamen Titels sah das Geschäft als möglich an. Er tritt später tatsächlich ein."
    [liabilityFinding possibleLoss lossBasis,learnedLoss.interestFrom possibleLoss lossBasis asOf],
  report "unexpected-ground-loss" "Der Titel fällt später weg. Der Vertrag sah den Wegfall nach der vorgegebenen Beurteilung nicht als möglich an."
    [liabilityFinding {possibleLoss with anticipatedUncertaintyOrPossibleLoss := .no} lossBasis],
  report "future-failure" "Zum Bewertungszeitpunkt ist das belegte Ausbleiben des Leistungserfolgs noch nicht eingetreten."
    [liabilityFinding uncertainty failureBasis 62] 62,
  report "wrong-origin" "Die ursprüngliche Fallprüfung verneint einen Rechtsgrund bei Erwerb. Die Eintrittsfrage betrifft einen anderen Weg."
    [liabilityFinding possibleLoss initialBasis],
  report "suspicion-is-not-discovery" "Der Empfänger vermutet den späteren Nichteintritt bereits, ohne den wirklichen Ausgang zu kennen."
    [liabilityFinding uncertainty failureBasis,suspicion.interestFrom uncertainty failureBasis asOf],
  report "actual-use-at-knowledge" "Zum Zeitpunkt der tatsächlichen Kenntnis verbleiben 18 Euro aus der gezogenen Nutzung."
    [yieldFinding atKnowledge],
  report "use-balance-assessed-later" "Die Bilanz ist erst zum späteren Bewertungsstichtag festgestellt."
    [yieldFinding {atKnowledge with determinedAt := asOf}],
  report "full-use-value" "Bei Kenntniserlangung war die gesamte gezogene Nutzung noch vorhanden."
    [yieldFinding {atKnowledge with remains := .full}]
]⟩

end GermanLegalLean.BGB.ContingentRestitutionCases
