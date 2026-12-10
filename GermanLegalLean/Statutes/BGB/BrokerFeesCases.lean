import GermanLegalLean.Statutes.BGB.BrokerFees

namespace GermanLegalLean.BGB.BrokerFeesCases

open BrokerFees
open PerformanceBreach (Occurrence)

private def event (name : String) (atTime : Tick) : Occurrence := ⟨name,atTime,.yes⟩
private def otherParty := "River"
private def key : BrokerageKey := ⟨"Auftrag M16","Nell","Kaya",some otherParty,"Werkstattmiete O27"⟩
private def mandate : Mandate := ⟨key,event "Bevollmächtigte Vereinbarung" 10,.mediateConclusion,.otherContract,.yes,.yes⟩
private def deal : Deal := ⟨key,event "Vermittlung Schlichtgespräch" 20,.mediateConclusion,
  event "Mietvertragsabschluss" 40,.yes,.yes,.unknown,.unknown,.unconditional .yes,.unknown,.unknown⟩
private def request : Promise := .explicit .yes
private def noProhibition : DualService := .confirmedAbsentOfProhibitedWork .yes
private def priorAlreadyPerformed := {deal with action.atTime := 8}
private def expenses : Expenses := ⟨key,event "Aufwendungsbeleg Anfahrt" 24,.yes,.yes,.found 9200⟩
private def brokerActsForOther (prohibited : Evidence) : DualService :=
  .record key otherParty (event "Gegenauftrag" 30) .yes prohibited .unknown .yes
private def otherBrokerage := {key with mandate := "Auftrag M17"}
private def conditional : Deal := {deal with condition := .suspensive "Betriebsgenehmigung" .yes none .yes}
private def trigger : Trigger := ⟨key,"Betriebsgenehmigung",event "Genehmigung der tatsächlichen Nutzung" 80,.yes⟩
private def withTrigger (t : Trigger) (absence : Evidence := .unknown) : Deal :=
  {deal with condition := .suspensive "Betriebsgenehmigung" .yes (some t) absence}
private def rate : FeeRate := ⟨key,.notDetermined .yes,.applicable "Taxe M10" (.found 58000) .yes,.found 32000,.yes⟩
private def labour : Mandate := {mandate with subject := .serviceContract}
private def petition : ReductionApplication := ⟨key,key.client,event "Herabsetzungsantrag" 55,.yes⟩
private def reduction : ReductionReview := ⟨request,petition,.found 150000,.found 60000,.yes,.yes,.noFullPaymentBy key 90 .yes⟩
private def verdict : ReductionJudgment := ⟨key,petition.request.name,event "Urteil Lohnherabsetzung" 90,.found 60000,.yes,.unknown⟩
private def fullyPaid : PaidFee := .fullyPaid key (event "Vollständige Entrichtung" 70) .yes
private def marriage : Mandate := {mandate with subject := .marriage,otherwiseEffective := .unknown}
private def marry : MarriagePromise := ⟨key,event "Versprechen Ehemaklerlohn" 11,.yes⟩
private def acknowledgment : MarriageUndertaking := ⟨key,marry.promise.name,event "Schuldanerkenntnis" 38,.yes,.unknown⟩
private def pay : MarriagePayment := ⟨key,event "Leistung auf das Versprechen" 51,marry.promise.name,.yes,.yes,.unknown⟩
private def alternativePay := {pay with compensatedPromiseOrAgreement := acknowledgment.issue.name}
private def unidentifiedOther := {key with otherParty := none}
private def withoutOtherParty : Mandate := {mandate with key := unidentifiedOther}
private def unrelatedParty := "Behri"
private def differentDualService :=
  DualService.record {key with otherParty := some unrelatedParty} unrelatedParty (event "Andere Partei" 30)
    .yes .yes .unknown .yes
private def noConclusionInFullFile : Deal := {
  deal with
  key := unidentifiedOther
  conclusion.established := .no
  negativeConclusionCoversEntireMandate := .yes
}
private def undecided (g : Guard) : Bool := !g.established && !g.established false
private def disputed (g : Guard) : Bool := g.gaps.any (·.evidence == .disputed)

set_option maxRecDepth 6000
set_option maxHeartbeats 4000000

theorem noncausal_conclusion_and_a_broker_act_for_a_different_engagement_do_not_earn_this_fee :
    (feeDue mandate request deal noProhibition 100).established ∧
    (feeDue mandate request {deal with causedByThisBrokerage := .no} noProhibition 100).established false ∧
    (feeDue mandate request {deal with key := otherBrokerage} noProhibition 100).established false ∧
    (feeDue withoutOtherParty request deal noProhibition 100).established ∧
    undecided (feeDue mandate request {deal with causedByThisBrokerage := .unknown} noProhibition 100) ∧
    undecided (feeDue mandate request priorAlreadyPerformed noProhibition 100) ∧
    (feeDue mandate request {priorAlreadyPerformed with priorActLegallyCoveredByThisLaterPromise := .yes} noProhibition 100).established ∧
    undecided (feeDue mandate request {deal with action.atTime := mandate.engagement.atTime} noProhibition 100) := by decide

theorem exact_condition_occurrence_is_independent_of_a_valid_causal_conclusion :
    (conditional.success mandate 100).established ∧
    (feeDue mandate request conditional noProhibition 100).established false ∧
    (feeDue mandate request (withTrigger trigger) noProhibition 100).established ∧
    undecided (feeDue mandate request (withTrigger {trigger with clause := "Kreditfinanzierung"}) noProhibition 100) ∧
    (feeDue mandate request (withTrigger {trigger with clause := "Kreditfinanzierung"} .yes) noProhibition 100).established false ∧
    undecided (feeDue mandate request (withTrigger trigger) noProhibition 79) ∧
    disputed (feeDue mandate request (withTrigger trigger .yes) noProhibition 100) := by decide

theorem agreed_expense_does_not_depend_on_the_conclusion_of_the_main_contract :
    let failed := {deal with conclusion.established := .no}
    (feeDue mandate request failed noProhibition 100).established false ∧
    (expensesDue mandate expenses noProhibition 100).established ∧
    (expensesDue withoutOtherParty {expenses with key := unidentifiedOther} noProhibition 100).established ∧
    (expensesDespiteNoDeal mandate expenses failed noProhibition 100).established ∧
    undecided (expensesDespiteNoDeal withoutOtherParty {expenses with key := unidentifiedOther} failed noProhibition 100) ∧
    (expensesDespiteNoDeal withoutOtherParty {expenses with key := unidentifiedOther}
      {failed with negativeConclusionCoversEntireMandate := .yes} noProhibition 100).established ∧
    undecided (expensesDespiteNoDeal mandate expenses {failed with key := otherBrokerage} noProhibition 100) ∧
    (expensesDue mandate {expenses with incurred.atTime := 150} noProhibition 100).established false ∧
    (expensesDue mandate {expenses with agreed := .no} noProhibition 100).established false ∧
    undecided (expensesDue mandate {expenses with agreed := .unknown} noProhibition 100) := by decide

theorem the_tacit_agreement_and_the_tariff_and_local_custom_do_different_work :
    ((Promise.implicit .yes .yes).agreed mandate 100).established ∧
    ((Promise.implicit .yes .no).agreed mandate 100).established false ∧
    (rate.tariffAmount mandate).2 = some 58000 ∧
    (rate.customaryAmount mandate).2 = none ∧
    ({rate with tariff := .absent .yes}.customaryAmount mandate).2 = some 32000 ∧
    undecided ({rate with tariff := .unknown}.customaryAmount mandate).1 ∧
    ({rate with term := .determined (.found 99000)}.tariffAmount mandate).2 = none := by decide

theorem exact_prohibited_dual_work_blocks_both_possible_claims_independently :
    let prohibited := brokerActsForOther .yes
    let permitted := brokerActsForOther .no
    let foreign := DualService.record otherBrokerage otherParty (event "Anderer Auftrag" 30) .yes .yes
    (prohibited.forfeits mandate 100).established ∧
    (feeDue mandate request deal prohibited 100).established false ∧
    (expensesDue mandate expenses prohibited 100).established false ∧
    (feeDue mandate request deal permitted 100).established ∧
    (expensesDue mandate expenses permitted 100).established ∧
    undecided (feeDue mandate request deal foreign 100) ∧
    undecided (feeDue withoutOtherParty request deal differentDualService 100) ∧
    undecided (feeDue mandate request deal (.confirmedAbsentOfProhibitedWork .no) 100) := by decide

theorem the_judgment_reduces_to_the_proved_amount_only_on_the_debtors_own_applicable_application :
    (verdict.reducedTo reduction labour 100).2 = some 60000 ∧
    !(reduction.eligible mandate verdict.issue 100).established ∧
    ({verdict with requestName := "Andere Klage"}.reducedTo reduction labour 100).2 = none ∧
    (verdict.reducedTo {reduction with application.debtor := otherParty} labour 100).2 = none ∧
    (verdict.reducedTo {reduction with application.request.atTime := verdict.issue.atTime} labour 100).2 = none ∧
    ({verdict with requestBeforeDecisionIfSameTime := .yes}.reducedTo
      {reduction with application.request.atTime := verdict.issue.atTime} labour 100).2 = some 60000 ∧
    (verdict.reducedTo {reduction with payment := fullyPaid} labour 100).2 = none ∧
    undecided ({reduction with payment := .fullyPaid otherBrokerage (event "Fremdzahlung" 70) .yes}.eligible
      labour verdict.issue 100) := by decide

theorem marriage_remuneration_and_related_acknowledgment_have_no_debt_and_only_the_stated_refund_ground_is_barred :
    (marry.noBindingDebt marriage 100).established ∧
    ({marry with key := unidentifiedOther}.noBindingDebt {marriage with key := unidentifiedOther} 100).established ∧
    (acknowledgment.noBindingDebt marry marriage 100).established ∧
    (pay.recoveryBarred marry marriage .promise 100).established ∧
    (alternativePay.recoveryBarred marry marriage (.further acknowledgment) 100).established ∧
    (pay.recoveryBarred marry marriage (.further acknowledgment) 100).established false ∧
    ({pay with recoveryOnlyForAbsenceOfDebt := .no}.recoveryBarred marry marriage .promise 100).established false ∧
    ({acknowledgment with promiseName := "Anderes Versprechen"}.noBindingDebt marry marriage 100).established false := by decide

private def casePrefix := "broker-fees-"

private def finding (m : Mandate) (id source phrase : String) (g : Guard) : Branch String :=
  ⟨casePrefix ++ id,[source],s!"{m.key.mandate} · {m.key.intendedTransaction}",phrase,g,none⟩

private def demand (id story : String) (asOf : Tick := 100)
    (m : Mandate := mandate) (p : Promise := request) (d : Deal := deal) (dual : DualService := noProhibition)
    (outlay : Expenses := expenses) (scale : FeeRate := rate) : PackageCase :=
  let fee := feeDue m p d dual asOf
  let cost := expensesDue m outlay dual asOf
  let numbered := scale.tariffAmount m
  let custom := scale.customaryAmount m
  let proposedFee : Guard := .all [m.contractWork feeSource,p.agreed m asOf]
  let conditionGate := match d.condition with
    | .suspensive .. => .all [proposedFee,d.success m asOf,d.canDemandAt asOf]
    | .unknown | .disputed => d.canDemandAt asOf
    | _ => .bottom
  ⟨casePrefix ++ id,story,[
    finding m "earned" feeSource "Der konkrete Maklerlohn ist nach den hier geprüften Umständen entrichtbar." fee,
    finding m "condition" conditionSource "Der Maklerlohn zu diesem mit aufschiebender Bedingung geschlossenen Vertrag kann wegen belegten Bedingungseintritts verlangt werden." conditionGate,
    finding m "costs" expensesSource "Der vereinbarte Aufwendungsersatz für die belegte Position ist geschuldet." cost,
    finding m "cost-without-a-deal" noDealExpensesSource "Der vereinbarte Aufwand ist trotz ausgebliebenem Zielvertrag zu ersetzen."
      (expensesDespiteNoDeal m outlay d dual asOf),
    finding m "implied" tacitSource "Die Umstände tragen die gesetzliche Fiktion einer stillschweigenden Lohnvereinbarung."
      (p.tacit m asOf),
    finding m "tariff" tariffSource
      (numbered.2.elim "Taxmäßiger Betrag bleibt zu prüfen." (fun n => s!"Es gilt der zugeordnete taxmäßige Lohn von {n} Cent."))
      (.all [proposedFee,numbered.1]),
    finding m "custom" customarySource
      (custom.2.elim "Üblicher Betrag bleibt zu prüfen." (fun n => s!"Mangels Taxe gilt der ermittelte übliche Lohn von {n} Cent."))
      (.all [proposedFee,custom.1]),
    finding m "barred" forfeitureSource "Vertragswidrige Tätigkeit für die andere Vertragspartei schließt Lohn und Aufwand aus."
      (dual.forfeits m asOf)
  ],some asOf,[],[]⟩

private def judge (id story : String) (r : ReductionReview := reduction) (j : ReductionJudgment := verdict)
    (m : Mandate := labour) : PackageCase :=
  let (g,amount) := j.reducedTo r m 100
  ⟨casePrefix ++ id,story,[
    finding m "payment-bar" paidSource "Die vollständige Entrichtung dieses Maklerlohns sperrt die Herabsetzung."
      (r.payment.before m j.issue 100),
    finding m "court-reduction" reductionSource
      (amount.elim "Eine wirksame Herabsetzung ist nicht festgestellt." (fun n => s!"Der gerichtlich herabgesetzte Lohn beträgt {n} Cent.")) g
  ],some 100,[],[]⟩

private def marrying (id story : String) (payment : MarriagePayment := pay)
    (basis : MarriageBasis := .promise) : PackageCase :=
  let onAgreement := match basis with
    | .further agreement => agreement.noBindingDebt marry marriage 100
    | .promise => .bottom
  ⟨casePrefix ++ id,story,[
    finding marriage "marriage-fee" marriageDebtSource "Das konkrete Lohnversprechen für die Ehevermittlung begründet keine Verbindlichkeit."
      (marry.noBindingDebt marriage 100),
    finding marriage "later-promise" marriageUndertakingSource "Auch dieses auf den ursprünglichen Ehemaklerlohn bezogene Anerkenntnis begründet keine Verbindlichkeit."
      onAgreement,
    finding marriage "marriage-refund" marriageRefundSource
      "Die geleistete Zahlung kann wegen des bloßen Fehlens einer Verbindlichkeit nicht zurückgefordert werden."
      (payment.recoveryBarred marry marriage basis 100)
  ],some 100,[],[]⟩

def package : Package := ⟨"broker-fees","Maklerlohn, Aufwendungen und Ehemaklerrecht nach §§ 652–656 BGB",[
  demand "causal-conclusion" "Der zugeordnete Makler hat die für denselben Vertrag ursächliche Tätigkeit erbracht.",
  demand "no-causal-conclusion" "Der Zielvertrag wird geschlossen. Seine Ursache ist nachweislich eine andere." (d := {deal with causedByThisBrokerage := .no}),
  demand "causal-link-open" "Das Zustandekommen steht fest. Ob es auf genau die geprüfte Vermittlung zurückgeht, bleibt offen."
    (d := {deal with causedByThisBrokerage := .unknown}),
  demand "prior-work-covered" "Die frühere konkrete Tätigkeit ist vom später wirksamen Lohnversprechen gedeckt."
    (d := {priorAlreadyPerformed with priorActLegallyCoveredByThisLaterPromise := .yes}),
  demand "prior-work-open" "Die Vermittlung fand früher statt. Ob der spätere Auftrag sie umfasst, bleibt offen."
    (d := priorAlreadyPerformed),
  demand "no-condition-event" "Der Vertrag steht unter einer aufschiebenden Bedingung. Ihr Ausbleiben bis zur Prüfung ist belegt." (d := conditional),
  demand "condition-entered" "Die zugeordnete Genehmigung tritt nach dem Vertragsschluss bis zur Bewertung ein." (d := withTrigger trigger),
  demand "condition-not-yet" "Der bezeichnete Eintritt liegt nach dem Prüfpunkt in der Akte." 79 (d := withTrigger trigger),
  demand "other-condition" "Der vorgelegte Nachweis betrifft eine andere aufschiebende Bedingung."
    (d := withTrigger {trigger with clause := "Kreditfinanzierung"}),
  demand "condition-contested" "Der nachgewiesene Bedingungseintritt widerspricht der bestätigten Angabe, er sei ausgeblieben."
    (d := withTrigger trigger .yes),
  demand "costs-without-contract" "Der tatsächliche Abschluss bleibt nach gesicherter Akte aus. Die vorgesehene Aufwendung von 92 Euro ist entstanden."
    (d := {deal with conclusion.established := .no}),
  demand "expenses-no-identified-counterparty" "Der vorgesehene Vertrag ist ausgeblieben. Eine Gegenpartei wurde noch nicht identifiziert. Aufwand und Ersatzabrede stehen fest."
    (m := withoutOtherParty) (d := noConclusionInFullFile)
    (outlay := {expenses with key := unidentifiedOther}),
  demand "negative-only-one-proposal" "Der Suchauftrag war auf keine bestimmte Gegenseite beschränkt. Das Ausbleiben des Kaufs ist nur zu einer Möglichkeit belegt."
    (m := withoutOtherParty) (d := {deal with conclusion.established := .no}) (outlay := {expenses with key := unidentifiedOther}),
  demand "other-contract-did-not-close" "Nur für einen anderen Auftrag ist das Ausbleiben des Hauptvertrags bescheinigt. Die geltend gemachte Aufwendung gehört zum maßgeblichen Auftrag."
    (d := {deal with conclusion.established := .no,key := otherBrokerage}),
  demand "cost-after-review" "Die angekündigte, für den Auftrag vereinbarte Anfahrt findet erst nach dem gerichtlichen Prüfzeitpunkt statt."
    (outlay := {expenses with incurred.atTime := 150}),
  demand "no-cost-agreement" "Die Aufwendungen sind entstanden. Eine wirksame Vereinbarung über Ersatz besteht ausdrücklich nicht."
    (outlay := {expenses with agreed := .no}),
  demand "expected-fee" "Die konkrete Leistung ist nach den geprüften Umständen nur gegen Vergütung zu erwarten."
    (p := .implicit .yes .yes),
  demand "expectation-disproved" "Für diesen Auftrag ist die Vergütungserwartung ausdrücklich widerlegt."
    (p := .implicit .yes .no),
  demand "customary-without-tariff" "Es gibt keine anwendbare Taxe. Der übliche Lohn für die Tätigkeit beträgt 320 Euro."
    (scale := {rate with tariff := .absent .yes}),
  demand "tariff-unknown" "Das Bestehen einer Taxe bleibt offen, obwohl eine übliche Vergütung ermittelt ist."
    (scale := {rate with tariff := .unknown}),
  demand "fixed-fee" "Der Gebührenbetrag ist bestimmt. Die vorgelegte Taxe ersetzt diese Betragsabrede im Fall nicht."
    (scale := {rate with term := .determined (.found 99000)}),
  demand "forbidden-other-side" "Die zugeordnete Tätigkeit für die andere Partei verstößt gegen die Maklervereinbarung."
    (dual := brokerActsForOther .yes),
  demand "allowed-other-side" "Die Tätigkeit für die andere Seite ist nach Vertragsprüfung erlaubt."
    (dual := brokerActsForOther .no),
  demand "wrong-dual-file" "Die Prüfung des Gegenauftrags stammt aus einer anderen Sache."
    (dual := .record otherBrokerage otherParty (event "Anderer Auftrag" 30) .yes .yes),
  demand "wrong-dual-party-after-success" "Der offene Suchauftrag führte zu einem konkreten Vertrag. Die vorgelegte Gegenakte belegt ein Verhalten gegenüber einer davon verschiedenen Person."
    (m := withoutOtherParty) (dual := differentDualService) (outlay := {expenses with key := unidentifiedOther}),
  judge "excess-judgment" "Für die Dienstvertragsvermittlung setzt das wirksame Urteil auf den konkreten Schuldnerantrag den Lohn von 1.500 auf 600 Euro herab.",
  judge "entire-fee-already-paid" "Die betreffende Vergütung wurde vor dem gerichtlichen Bezugspunkt vollständig entrichtet."
    {reduction with payment := fullyPaid},
  judge "different-request" "Das Urteil nennt einen anderen Herabsetzungsantrag."
    (j := {verdict with requestName := "Andere Klage"}),
  judge "different-contract-kind" "Auftrag und Urteil betreffen im Fall keinen Dienstvertrag." (m := mandate),
  marrying "marriage-no-debt" "Die konkrete Zahlung auf das Ehemaklerlohnversprechen wird allein wegen fehlender Verbindlichkeit zurückverlangt.",
  marrying "marriage-other-refund-ground" "Die Rückforderung wird mit einem anderen Grund begründet."
    {pay with recoveryOnlyForAbsenceOfDebt := .no},
  marrying "marriage-acknowledgment" "Die später versprochene Erfüllung ist dem konkreten Ehemaklerlohn zugeordnet."
    alternativePay (.further acknowledgment),
  marrying "marriage-wrong-obligation" "Das Anerkenntnis gehört zu einem anderen Lohnversprechen."
    alternativePay (.further {acknowledgment with promiseName := "Anderes Versprechen"})
]⟩

end GermanLegalLean.BGB.BrokerFeesCases
