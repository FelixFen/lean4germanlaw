import GermanLegalLean.Statutes.BGB.ServiceRemuneration

namespace GermanLegalLean.BGB.ServiceRemunerationCases

open AvoidanceGrounds (Moment Observation)
open ServiceContracts (ServiceRef ServiceAgreement Promise FeeReview)
open ServiceRemuneration
open Std.Time

private def record (id outcome : String) (c : PayContext) (sources : List String) (guard : Guard)
    (whenAt : Option Tick := none) : Branch String :=
  ⟨"service-remuneration-" ++ id,sources,c.part.ref.service.subject ++ " · " ++ c.part.ref.part,
    outcome,guard,if guard.established then whenAt else none⟩

private def maturityFindings (r : MaturityReview) : List (Branch String) :=
  [record "performance-complete" "Die Fälligkeit der Vergütung nach Bewirkung der vollständigen Dienste ist eingetreten."
    r.context [performedSource] r.whenPerformed ((r.completion.bind (·.occurred.when?)).bind Moment.tick?),
   record "period-elapsed" "Die Fälligkeit der zeitabschnittsbezogenen Vergütung ist mit Ablauf dieses Abschnitts eingetreten."
    r.context [periodSource] r.whenPeriodEnds r.context.part.firstAfter.tick?]

private def amountKnown (source label : String) (amount : Option Nat) : Guard :=
  if amount.isSome then .top else .fact label .unknown [source]

private def riskFindings (r : RiskReview) (offsets : Offsets) (gross : PayAllocation) : List (Branch String) :=
  let due := r.missed.serviceWasDueAt.when?.bind Moment.tick?
  let net := offsets.amountAfter r gross
  let credit (x : OffsetPart) (kind : OffsetKind) :=
    record ("deduct-" ++ kind.source) kind.question r.context [kind.source]
      (.all [r.entitlement,x.assessed r.context kind])
  [record "contractual-remuneration-in-acceptance-default" "Der vereinbarte Vergütungsanspruch bleibt für die infolge Annahmeverzugs ausgefallenen Dienste dem Grund nach erhalten."
      r.context [defaultSource] r.inDefault due,
   record "remuneration-and-no-makeup-for-employer-risk" "Bei diesem vom Arbeitgeber getragenen Arbeitsausfall gelten der Vergütungserhalt und die Anrechnung entsprechend."
      r.context [riskSource] r.dueToEmployerRisk due,
   record "no-makeup" "Die ausgefallenen Dienste müssen in der erfassten Annahmeverzugs- oder Betriebsrisikokonstellation nicht nachgeleistet werden."
      r.context [noMakeupSource] r.noMakeupRequired due,
   credit offsets.saved .savings,
   credit offsets.earned .actualOtherEarnings,
   credit offsets.forgone .maliciouslyForegoneEarnings,
   record "amount-after-default-and-risk-credits"
      (net.elim "Die Höhe nach Anrechnung ist noch zu bestimmen." (fun cents => s!"Nach Anrechnung bleiben {cents} Cent Vergütung."))
      r.context [savedSource,earnedSource,forgoneSource]
      (.all [offsets.totalGuard r,gross.guard r.context defaultSource,
        amountKnown defaultSource "Ausgangsbetrag und alle anrechenbaren Beträge sind vollständig" net])]

private def personalFindings (p : PersonalPrevention) (candidate : InsuranceBenefit)
    (insurance : InsuranceReview) (gross : PayAllocation) : List (Branch String) :=
  let net := insurance.netPay p gross
  [record "no-loss-of-pay-for-faultless-short-personal-prevention" "Bei der eingeordneten vorübergehenden persönlichen Verhinderung geht der Vergütungsanspruch dem Grund nach nicht verloren."
    p.context [personalSource] p.retainsPay (p.missed.serviceWasDueAt.when?.bind Moment.tick?),
   record "statutory-health-or-accident-benefit-credit" "Der dem Dienstverpflichteten für die geprüfte Verhinderungszeit zustehende gesetzliche Versicherungsbetrag wird angerechnet."
    p.context [insuranceSource] (.all [p.retainsPay,candidate.creditable p]),
   record "amount-after-insurance-credit"
    (net.elim "Die Höhe nach Anrechnung der Versicherungsleistungen ist noch zu bestimmen." (fun cents => s!"Nach Anrechnung bleiben {cents} Cent Vergütung."))
    p.context [insuranceSource] (.all [p.retainsPay,insurance.guard p,gross.guard p.context personalSource,
      amountKnown insuranceSource "Ausgangsbetrag und Versicherungsansprüche für genau diesen Zeitraum" net])]

namespace Examples

private def point (month : Month.Ordinal) (day : Day.Ordinal) (second : Fin 86400 := 0) : Moment :=
  ⟨PlainDate.ofYearMonthDayClip 2028 month day,second⟩

private def service : ServiceRef := ⟨"Dienstvertrag D30","Taksin","August","Werkstattbetreuung"⟩
private def segment : ServicePart := ⟨⟨service,"Abschnitt C03"⟩,point 3 1,point 4 1,.yes⟩
private def agreement (now : Moment) : ServiceAgreement :=
  ⟨service,now,.occurred (point 2 25),.yes,.yes,.yes⟩
private def promised : Promise := ⟨service,service.provider,service.recipient,service.service,.yes,.yes⟩
private def fee : FeeReview := ⟨service,service.recipient,service.provider,
    .express "Zusage V03" (.agreed (.found 120000) .yes) .yes,none,.unknown,.unknown,.unknown,.unknown⟩
private def context (now : Moment) : PayContext := ⟨agreement now,promised,segment,fee⟩
private def gross : PayAllocation := ⟨segment.ref,.found 120000,.yes⟩
private def completion : Completion := ⟨segment.ref,.occurred (point 3 24 36000),.yes⟩
private def afterService : MaturityReview := ⟨context (point 4 1),.wholePerformance .yes,.yes,some completion⟩
private def periodBefore : MaturityReview := ⟨context (point 3 31 86399),.timePeriods .yes,.yes,some completion⟩
private def periodAt : MaturityReview := {periodBefore with context := context (point 4 1)}
private def missed : MissedPerformance := ⟨segment.ref,.occurred (point 3 20 36000),.yes⟩
private def missedTick : Tick := (point 3 20 36000).tick?.getD 0
private def performance : CreditorDefault.Performance :=
  ⟨service.agreement,service.service,segment.ref.part,service.provider,service.recipient⟩
private def defaultFacts : CreditorDefault.Facts := {
  key := performance
  asOf := (point 4 1).tick?.getD 0
  time := missedTick
  obligationExamined := .yes
  actualOffer := ⟨some ⟨performance,⟨"Tatsächliches Dienstangebot B19",missedTick,.yes⟩,.yes⟩,.yes⟩
  ability := some ⟨performance,missedTick,.yes⟩
  acceptance := .notAccepted
  tenderTime := .fixedTimeReached
  ended := ⟨none,.yes⟩
}
private def setDefault : RiskReview := ⟨context (point 4 1),missed,.yes,some defaultFacts,.yes,none⟩
private def setRisk : RiskReview := ⟨context (point 4 1),missed,.yes,none,.no,
    some ⟨segment.ref,.yes,"Ausfall der betrieblichen Anlage",.yes,.yes⟩⟩
private def savings : OffsetPart := ⟨segment.ref,.savings,.found 5000,.yes⟩
private def workElsewhere : OffsetPart := ⟨segment.ref,.actualOtherEarnings,.found 20000,.yes⟩
private def maliciouslySkipped : OffsetPart := ⟨segment.ref,.maliciouslyForegoneEarnings,.found 12500,.yes⟩
private def deductions : Offsets := ⟨segment.ref,savings,workElsewhere,maliciouslySkipped,.yes⟩
private def doubtfulCredits := {deductions with forgone := {maliciouslySkipped with legallyAttributableToThisCategory := .unknown}}
private def incapacity := {defaultFacts with ability := some ⟨performance,missedTick,.no⟩}
private def prevention : PersonalPrevention := ⟨context (point 4 1),missed,"Festgestelltes persönliches Hindernis",point 3 20,point 3 21,.yes,.yes,.yes,.no,.yes⟩
private def benefit : InsuranceBenefit := ⟨segment.ref,"Pflichtversicherung K1",.health,.yes,.yes,.found 7000⟩
private def voluntary := {benefit with identifiedPolicy := "Freiwilliger Vertrag P8",existsByLegalObligation := .no}
private def fullInsurance : InsuranceReview := .total segment.ref [benefit] .yes
private def provenNoOtherInsurance : InsuranceReview := .total segment.ref [] .yes
private def openBy (g : Guard) : Bool := !g.established && !g.established false

set_option maxHeartbeats 16000000
set_option maxRecDepth 8192

theorem time_period_can_mature_only_at_boundary_and_is_not_service_completion :
    afterService.whenPerformed.established = true ∧
    periodBefore.whenPerformed.established false = true ∧
    periodBefore.whenPeriodEnds.established false = true ∧
    periodAt.whenPeriodEnds.established = true ∧
    ({afterService with completion := some {completion with legallyCompletePerformanceOfThisPart := .no}}.whenPerformed).established false = true := by decide

theorem acceptance_default_requires_a_match_and_ability_to_perform :
    setDefault.inDefault.established = true ∧ setDefault.noMakeupRequired.established = true ∧
    ({setDefault with defaultEvidence := some incapacity}.inDefault).established false = true ∧
    openBy ({setDefault with defaultEvidence := some {defaultFacts with key := {performance with subject := "Anderer Zeitraum"}}}.inDefault) = true := by decide

theorem employer_risk_route_carries_the_credit_rule_independently :
    setRisk.inDefault.established false = true ∧ setRisk.dueToEmployerRisk.established = true ∧
    setRisk.noMakeupRequired.established = true ∧
    deductions.amountAfter setRisk gross = some 82500 ∧ deductions.amountAfter setDefault gross = some 82500 ∧
    doubtfulCredits.amountAfter setRisk gross = none ∧
    ({deductions with noSameCentsCountedTwice := .no}.amountAfter setRisk gross) = none := by decide

theorem distinct_credit_categories_are_enforced_and_floor_is_zero :
    (savings.assessed (context (point 4 1)) .savings).established = true ∧
    (workElsewhere.assessed (context (point 4 1)) .actualOtherEarnings).established = true ∧
    (maliciouslySkipped.assessed (context (point 4 1)) .maliciouslyForegoneEarnings).established = true ∧
    (savings.assessed (context (point 4 1)) .actualOtherEarnings).established false = true ∧
    deductions.amountAfter setRisk {gross with cents := .found 1} = some 0 := by decide

theorem temporal_scope_fault_and_legal_insurance_are_independent :
    prevention.retainsPay.established = true ∧
    ({prevention with responsibleForPrevention := .yes}.retainsPay).established false = true ∧
    ({prevention with firstAfter := point 3 20 35000}.retainsPay).established false = true ∧
    openBy ({prevention with relativelyInsignificantDuration := .unknown}.retainsPay) = true ∧
    (benefit.creditable prevention).established = true ∧
    (voluntary.creditable prevention).established false = true ∧
    fullInsurance.netPay prevention gross = some 113000 ∧
    provenNoOtherInsurance.netPay prevention gross = some 120000 ∧
    InsuranceReview.unknown.netPay prevention gross = none := by decide

private def demo (id description : String) (c : PayContext) (findings : List (Branch String)) : PackageCase :=
  ⟨"service-remuneration-" ++ id,description,findings,c.agreement.asOf.tick?,[],[]⟩

def cases : List PackageCase := [
  demo "completion-of-all-services" "Die einmalige Vergütung ist an die vollständige Bewirkung der bezeichneten Dienste gebunden."
    afterService.context (maturityFindings afterService),
  demo "some-services-remain-outstanding" "Ein Teil der bezeichneten Dienste ist noch nicht bewirkt."
    afterService.context (maturityFindings {afterService with completion := some {completion with legallyCompletePerformanceOfThisPart := .no}}),
  demo "one-second-before-pay-period-ends" "Die Vergütung ist monatlich bemessen. Der März ist zum Prüfzeitpunkt noch eine Sekunde offen."
    periodBefore.context (maturityFindings periodBefore),
  demo "first-instant-after-pay-period" "Der März ist abgelaufen. Vergütung für genau diesen Zeitabschnitt ist nach der geprüften Regel fällig."
    periodAt.context (maturityFindings periodAt),
  demo "creditor-default-and-three-deductions" "Die tatsächlich gehörig angebotene Arbeit wurde nicht angenommen. Offenlegungen und Beträge sind für drei getrennte Anrechnungskategorien belegt."
    setDefault.context (riskFindings setDefault deductions gross),
  demo "service-provider-unable-to-offer" "Zum Angebotszeitpunkt war die dienstverpflichtete Person nachweislich außerstande zu leisten."
    setDefault.context (riskFindings {setDefault with defaultEvidence := some incapacity,risk := some ⟨segment.ref,.yes,"Technischer Vorgang",.no,.no⟩} deductions gross),
  demo "default-record-about-different-period" "Die Verzugsakte nennt einen anderen Vergütungsabschnitt."
    setDefault.context (riskFindings {setDefault with defaultEvidence := some {defaultFacts with key := {performance with subject := "Anderer Zeitraum"}}} deductions gross),
  demo "employer-risk-independently-attached" "Der Arbeitgeber trägt das Risiko genau des belegten Betriebsausfalls. Ein Annahmeverzug hat ihn nachweislich nicht verursacht."
    setRisk.context (riskFindings setRisk deductions gross),
  demo "possible-maliciously-foregone-earnings" "Ob die Erwerbsmöglichkeit böswillig unterlassen wurde, bleibt ungeklärt."
    setRisk.context (riskFindings setRisk doubtfulCredits gross),
  demo "wrong-category-for-actual-earnings" "Der Beleg über ersparte Aufwendungen wird irrtümlich zusätzlich als anderweitiger Erwerb angegeben."
    setRisk.context (riskFindings setRisk {deductions with earned := savings} gross),
  demo "short-faultless-prevention-with-insurance" "Eine kurzfristige persönliche Verhinderung ist schuldlos. Für diesen Zeitraum besteht ein Anspruch auf 70 Euro aus Pflichtversicherung."
    prevention.context (personalFindings prevention benefit fullInsurance gross),
  demo "eligible-insurance-facts-still-open" "Die schuldlose persönliche Verhinderung steht fest. Höhe und Art möglicher Versicherungsleistungen bleiben ungeklärt."
    prevention.context (personalFindings prevention {benefit with owedForThisPreventionPeriod := .unknown,cents := .unknown} .unknown gross),
  demo "voluntary-policy-does-not-reduce-pay" "Es gibt eine freiwillige Police. Nach vollständiger Prüfung bestehen keine berücksichtigungsfähigen Versicherungsansprüche."
    prevention.context (personalFindings prevention voluntary provenNoOtherInsurance gross),
  demo "prevention-caused-by-own-fault" "Die vorübergehende persönliche Verhinderung ist durch eigenes Verschulden verursacht."
    prevention.context (personalFindings {prevention with responsibleForPrevention := .yes} benefit fullInsurance gross),
  demo "legal-significance-of-duration-open" "Der Zeitraum ist dokumentiert. Die rechtliche Erheblichkeit seiner Dauer ist noch offen."
    prevention.context (personalFindings {prevention with relativelyInsignificantDuration := .unknown} benefit fullInsurance gross)]

end Examples

def package : Package :=
  ⟨"service-remuneration","Fälligkeit, Annahmeverzug, Betriebsrisiko und persönliche Verhinderung (§§ 614–616 BGB)",Examples.cases⟩

end GermanLegalLean.BGB.ServiceRemunerationCases
