import GermanLegalLean.Statutes.BGB.TortPropertyDamage
import GermanLegalLean.Statutes.BGB.TortFoundationsCases

namespace GermanLegalLean.BGB.TortPropertyDamageCases

open TortPropertyDamage
open TortFoundationsCases (key harm injury negligence event asOf)
open TortSpecialGrounds (TortGround)
open TortAccountability (Accountability)
open TortMultipleDebtors (LiabilityPosition)

def personalGround : TortGround := .right harm injury negligence
def capacity : Accountability :=
  ⟨⟨key,100,.no,.no,.no⟩,.disproved .yes,⟨key,100,.found 23,.establishedOtherwise .yes,.yes⟩⟩
def liability : LiabilityPosition := .ordinary personalGround capacity asOf
private def thing : ThingKey := ⟨liability.loss,"Sache J4",harm.conduct.name,key.responsible⟩
private def taken : TakenThing := ⟨thing,harm.conduct,.ordinary personalGround capacity,.yes⟩
private def accident : ReturnExposure := ⟨thing,event "Zufallsschaden an Sache J4" 125,.destruction,.yes,.unknown,.yes,.yes,.no⟩
private def value : ValueDebt := ⟨thing,.valueOfTakenThing,liability,.found 6200,"EUR",.found 115,.yes,.yes⟩
private def expense : TortExpense := ⟨thing,event "Wertaufwand an Sache J4" 116,.yes,.yes,.yes⟩
private def analogousExpense : CorrespondingExpenseRight :=
  ⟨thing,expense.spent.name,asOf,"Belegter Ersatz notwendiger Verwendungen",.yes,.yes⟩

private def physicalDamage := event "Beschädigung der Sache J4" 104
private def repairThing : ThingKey := {thing with relevantAct := physicalDamage.name}
private def repairs : ReplacementDebt :=
  ⟨repairThing,.independentlyAssessed liability physicalDamage .yes,.damage,.found 7500,"EUR",.yes⟩
private def former : PossessionAtLoss := ⟨repairThing,"Jens",physicalDamage,.yes,.yes⟩
private def paid : ReplacementPayment :=
  ⟨repairThing,event "Teilzahlung an damaligen Besitzer" 119,"Jens",key.responsible,3000,"EUR",.yes⟩
private def thirdRight : ThirdPartyRight := ⟨repairThing,paid.payment.name,104,key.injured,"Eigentum",.yes,.no,.no⟩
private def replacement : ReplacementAssessment := ⟨repairs,former,paid,[thirdRight],.yes⟩
private def knownRight := {thirdRight with payerKnewAtPayment := .yes}
private def laterRight := {knownRight with assessedAtDeprivationOrDamage := 108}
private def earlierRightOpen : ReplacementAssessment :=
  {replacement with rights := [laterRight], allRelevantThirdPartyRightsExamined := .unknown}
private def isOpen (guard : Guard) : Bool := !guard.established && !guard.established false

theorem accidental_loss_of_the_taken_thing_needs_a_duty_and_an_independent_counterfactual :
    (accident.compensation taken asOf).established ∧
    ({accident with outcome := .otherImpossibility "Nicht auffindbare Sache"}.compensation taken asOf).established ∧
    ({accident with outcome := .deterioration}.compensation taken asOf).established ∧
    ({accident with wouldHaveOccurredEvenWithoutTaking := .yes}.compensation taken asOf).established false ∧
    isOpen ({accident with wouldHaveOccurredEvenWithoutTaking := .unknown}.compensation taken asOf) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide

theorem date_of_valuation_and_quantification_of_interest_are_separate :
    value.interestBegins asOf = .found 115 ∧
    ({value with moneyMeasured := .unknown}.interestBegins asOf = .found 115) ∧
    ({value with moneyMeasured := .unknown}.interestPrincipal asOf = .unknown) ∧
    ({value with moneyMeasured := .found 0}.interestBasis asOf).established false ∧
    (value.statutoryRate asOf .no).established := by
  refine ⟨rfl, rfl, rfl, ?_, ?_⟩ <;> decide

theorem expenses_against_the_injured_party_require_the_same_thing_and_a_corresponding_right :
    (expense.correspondingRight taken analogousExpense asOf).established ∧
    (expense.correspondingRight taken {analogousExpense with wouldApplyToAPossessorAgainstAnOwner := .no} asOf).established false ∧
    isOpen (expense.correspondingRight taken {analogousExpense with spendingEvent := "Andere Ausgabe"} asOf) := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

theorem payment_of_repair_costs_to_the_former_possessor_covers_its_amount_unless_a_third_party_right_matters :
    replacement.dischargeAmount asOf = .found 3000 ∧
    ({replacement with rights := [knownRight]}.discharges asOf).established false ∧
    ({replacement with rights := [{thirdRight with payerUnawareBecauseOfGrossNegligence := .yes}]}.discharges asOf).established false ∧
    isOpen ({replacement with rights := [thirdRight,knownRight]}.discharges asOf) ∧
    isOpen (earlierRightOpen.discharges asOf) ∧
    ({replacement with rights := [thirdRight,laterRight]}.discharges asOf).established := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

private def row (id description : String) (findings : List (Branch String)) : PackageCase :=
  ⟨"tort-property-" ++ id,description,findings,some asOf,[],[]⟩

private def findingsForAccident (record : ReturnExposure) : List (Branch String) := [
  ⟨"accidental-loss",[incidentalSource],thing.thing,"Die Ersatzpflicht umfasst die konkret nachgewiesene Zufallsfolge.",
    record.compensation taken asOf,some record.incident.atTime⟩,
  ⟨"outcome-without-deprivation",[sameOutcomeSource],thing.thing,
    "Dieselbe Folge wäre auch ohne die Entziehung eingetreten.",record.sameWithoutTaking taken asOf,some record.incident.atTime⟩]

private def interest (claim : ValueDebt) : Branch String :=
  let result := match claim.interestBegins asOf with
    | .found t => s!"Der Zinsbeginn liegt beim rechtlich maßgeblichen Bewertungszeitpunkt t={t}."
    | _ => "Der maßgebliche Zinsbeginn hängt vom Zeitpunkt der Wertbestimmung ab."
  ⟨"value-interest",[interestSource],thing.thing,result,claim.interestBasis asOf,(claim.interestBegins asOf).value?⟩

private def expenseFinding (right : CorrespondingExpenseRight) : Branch String :=
  ⟨"corresponding-expense",[expensesSource],thing.thing,
    "Das konkret geprüfte Besitzerrecht wegen der Verwendung besteht gegenüber dem Verletzten.",
    expense.correspondingRight taken right asOf,some expense.spent.atTime⟩

private def paymentFindings (assessed : ReplacementAssessment) : List (Branch String) :=
  let text := match assessed.dischargeAmount asOf with
    | .found n => s!"Die konkret geleistete Zahlung befreit im Umfang von {n} Cent."
    | _ => "Die Zahlung an den früheren Besitzer kann den konkret geprüften Anspruch tilgen."
  [⟨"discharge",[paymentSource],assessed.debt.thing.loss.position,text,
      assessed.discharges asOf,some assessed.payment.payment.atTime⟩,
    ⟨"third-party-exception",[otherRightSource],assessed.debt.thing.loss.position,
      "Das konkret beurteilte Drittrecht und die Kenntnisse bei Leistung schließen eine Befreiung aus.",
      .all [assessed.paymentToFormerPossessor asOf,assessed.thirdPartyException],some assessed.payment.payment.atTime⟩]

def package : Package := ⟨"tort-property-damage","Zufall, Zins und Ersatzleistung nach §§ 848–851 BGB",[
  row "accidental-destruction" "Für die entzogene Sache bestand eine Rückgabepflicht. Die Sache ging zufällig unter."
    (findingsForAccident accident),
  row "other-impossibility" "Nach der Entziehung wurde die Rückgabe der Sache zufällig aus einem anderweitig belegten Grund unmöglich."
    (findingsForAccident {accident with outcome := .otherImpossibility "Verschwinden des identifizierten Gegenstands"}),
  row "deterioration" "Die entzogene Sache verschlechterte sich nachträglich durch ein konkretes Zufallsereignis."
    (findingsForAccident {accident with outcome := .deterioration}),
  row "same-outcome" "Der konkrete Zufallsschaden wäre auch ohne die Entziehung der Sache eingetreten."
    (findingsForAccident {accident with wouldHaveOccurredEvenWithoutTaking := .yes}),
  row "counterfactual-open" "Offen bleibt, ob derselbe Schaden ohne die Entziehung eingetreten wäre."
    (findingsForAccident {accident with wouldHaveOccurredEvenWithoutTaking := .unknown}),
  row "valuation" "Der Wert der entzogenen Sache ist mit bekanntem rechtlich maßgeblichen Stichtag ermittelt."
    [interest value],
  row "unquantified-value" "Der Anspruch auf Wertersatz und sein Bewertungszeitpunkt stehen fest. Die genaue Höhe bleibt offen."
    [interest {value with moneyMeasured := .unknown}],
  row "no-replacement-value" "Ein zu ersetzender Wert ist nach der geprüften Bewertung ausdrücklich ausgeschlossen."
    [interest {value with moneyMeasured := .found 0}],
  row "corresponding-expenses" "Die rückgabepflichtige Person hat eine konkrete notwendige Verwendung auf die Sache gemacht."
    [expenseFinding analogousExpense],
  row "excluded-expenses" "Das in Anspruch genommene Verwendungsrecht gegenüber dem Eigentümer ist ausdrücklich ausgeschlossen."
    [expenseFinding {analogousExpense with wouldApplyToAPossessorAgainstAnOwner := .no}],
  row "repair-costs-partial-payment" "Für Reparaturkosten von 75 Euro zahlt die Ersatzpflichtige 30 Euro an den Besitzer bei der Beschädigung."
    (paymentFindings replacement),
  row "known-third-party-right" "Bei der Zahlung kennt die Ersatzpflichtige das konkret geprüfte Recht einer anderen Person an der Sache."
    (paymentFindings {replacement with rights := [knownRight]}),
  row "gross-negligence" "Die Ersatzpflichtige hat das bestehende Recht des Dritten bei Zahlung grob fahrlässig nicht gekannt."
    (paymentFindings {replacement with rights := [{thirdRight with payerUnawareBecauseOfGrossNegligence := .yes}]}),
  row "later-third-party-right" "Die vorgelegte Rechtsakte betrifft eine spätere Zeit. Die Drittrechtsposition zum Schadenszeitpunkt bleibt offen."
    (paymentFindings earlierRightOpen),
  row "later-right-with-closed-history" "Die vollständige frühere Akte belegt fehlende Kenntnis beim maßgeblichen Drittrecht. Die später bewertete Rechtslage betrifft einen anderen Zeitpunkt."
    (paymentFindings {replacement with rights := [thirdRight,laterRight]})
]⟩

end GermanLegalLean.BGB.TortPropertyDamageCases
