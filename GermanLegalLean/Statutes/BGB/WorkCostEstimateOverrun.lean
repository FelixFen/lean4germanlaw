import GermanLegalLean.Statutes.BGB.WorkTermination
import GermanLegalLean.Statutes.BGB.WorkRiskAndEnding

namespace GermanLegalLean.BGB.WorkCostEstimateOverrun

open AvoidanceGrounds (Moment Observation)
open WorkAcceptance (Scope)
open WorkContracts (EstimateReview Review WorkRef caseFor fact gap)
open WorkTermination (FreeSettlement FreeTermination branchAt)
open WorkRiskAndEnding (PriorWorkCosts)
open ServiceContractDuration (dates)

abbrev restrictionSource := WorkTermination.overrunRestrictionSource
abbrev dutySource := "bgb.649.2.1.prompt-notice-of-expected-material-overrun"

structure EstimateBasis where
  original : EstimateReview
  adopted : Observation
  formsBasisOfThisContract : Evidence := .unknown
  accuracyGuaranteedByContractor : Evidence := .unknown
  deriving Repr

def EstimateBasis.unwarranted (b : EstimateBasis) (r : Review) (source : String) : Guard := .all [
  r.inCase b.original.ref source,
  .check "Der dem Werkvertrag zugrunde gelegte Kostenanschlag ist bezeichnet" !b.original.id.isEmpty,
  b.original.actuallyPrepared.seen r.asOf "Der konkrete Kostenanschlag wurde erstellt" [source],
  b.adopted.seen r.asOf "Der Kostenanschlag wurde Grundlage des Werkvertrags" [source],
  dates b.original.actuallyPrepared b.adopted Moment.noLaterThan source
    "Der verwendete Kostenanschlag war bei seiner Übernahme bereits erstellt",
  r.onOrAfterConclusion b.adopted source,
  fact source "Gerade dieser Kostenanschlag wurde dem bezeichneten Vertrag als Grundlage zugeordnet"
    b.formsBasisOfThisContract,
  .deny (fact source "Der Unternehmer hat für die Richtigkeit dieses Kostenanschlags eine Gewähr übernommen"
    b.accuracyGuaranteedByContractor)]

structure Forecast where
  ref : WorkRef
  estimate : String
  knownAt : Observation
  materialIncrease : Evidence := .unknown
  cannotCompleteWithoutIt : Evidence := .unknown
  legallyExpectable : Evidence := .unknown
  affectedContractualWorkStillOwedAtForecast : Evidence := .unknown
  deriving Repr

def Forecast.bound (f : Forecast) (b : EstimateBasis) (r : Review) (source : String) : Guard :=
  if f.ref != r.ref || f.estimate != b.original.id then
    gap source "Mehrkostenbeurteilung ist dem bezeichneten Werk und Kostenanschlag zugeordnet"
  else .all [b.unwarranted r source,
    f.knownAt.seen r.asOf "Die konkrete Mehrkostenbeurteilung liegt vor" [source],
    dates b.adopted f.knownAt Moment.noLaterThan source
      "Mehrkostenbeurteilung betrifft den bereits zugrunde gelegten Kostenanschlag",
    fact source "Die betroffene Werkleistung war im Zeitpunkt der Mehrkostenbeurteilung noch geschuldet"
      f.affectedContractualWorkStillOwedAtForecast,
    fact source "Die bezeichnete Überschreitung des Kostenanschlags ist wesentlich" f.materialIncrease,
    if f.cannotCompleteWithoutIt == .yes && f.legallyExpectable == .no then
      fact source "Unvermeidbare und zugleich ausdrücklich unerwartete Mehrkosten sind für denselben Zeitpunkt widersprüchlich belegt"
        .disputed
    else .top]

def Forecast.definite (f : Forecast) (b : EstimateBasis) (r : Review) : Guard := .all [
  f.bound b r restrictionSource,
  fact restrictionSource "Das Werk ist nur mit der festgestellten wesentlichen Überschreitung ausführbar"
    f.cannotCompleteWithoutIt]

def Forecast.noticeObligation (f : Forecast) (b : EstimateBasis) (r : Review) : Guard := .all [
  f.bound b r dutySource,
  .any [fact dutySource "Eine wesentliche Überschreitung ist für den Unternehmer zu erwarten" f.legallyExpectable,
    fact dutySource "Der zu diesem Zeitpunkt bereits feststehende Mehrbedarf gibt Anlass zur unverzüglichen Anzeige"
      f.cannotCompleteWithoutIt]]

structure Warning where
  ref : WorkRef
  estimate : String
  id : String
  sentBy : String
  receivedBy : String
  delivered : Observation
  reportsTheIdentifiedOverrun : Evidence := .unknown
  withoutUndueDelay : Evidence := .unknown
  deriving Repr

def Warning.timely (w : Warning) (f : Forecast) (b : EstimateBasis) (r : Review) : Guard :=
  if w.ref != r.ref || w.estimate != f.estimate || w.sentBy != r.ref.contractor ||
      w.receivedBy != r.ref.customer || w.id.isEmpty then
    gap dutySource "Anzeige ist genau dieser Mehrkostenbeurteilung und den richtigen Vertragsparteien zugeordnet"
  else .all [f.noticeObligation b r,
    w.delivered.seen r.asOf "Anzeige der erwarteten Überschreitung ist dem Besteller zugegangen" [dutySource],
    dates f.knownAt w.delivered Moment.noLaterThan dutySource
      "Anzeige ist der konkreten Erwartung der Mehrkosten zeitlich zugeordnet",
    fact dutySource "Anzeige betrifft die bezeichnete wesentliche Überschreitung" w.reportsTheIdentifiedOverrun,
    fact dutySource "Anzeige erfolgte nach der konkreten Fallprüfung ohne schuldhaftes Zögern"
      w.withoutUndueDelay]

structure CostCancellation where
  ending : FreeTermination
  basis : EstimateBasis
  forecast : Forecast
  actuallyTerminatedForThisReason : Evidence := .unknown
  deriving Repr

def CostCancellation.restricts (c : CostCancellation) (r : Review) : Guard := .all [
  c.ending.operative r,
  c.forecast.definite c.basis r,
  (match c.ending.notice.content with
  | .forCostOverrun e =>
    if e == c.basis.original.id then .top
    else gap restrictionSource "Der Kündigungsgrund ist dem zugrunde gelegten Kostenanschlag zugeordnet"
  | .free => .top
  | .forCause _ => .bottom
  | .unknown => gap restrictionSource "Erklärung wurde rechtlich diesem Mehrkostengrund zugeordnet"
  | .disputed => fact restrictionSource "Kündigung wegen der bezeichneten Mehrkosten ist streitig" .disputed),
  (match (c.ending.notice.receipt r restrictionSource).2,c.forecast.knownAt.when?.bind Moment.tick? with
  | some exercise,some evaluated =>
    if exercise == evaluated then gap restrictionSource "Vorausgehen des Kündigungsgrundes bei gleicher Zeitmarke ist geklärt"
    else .check "Diese wesentliche Überschreitung war vor dem Kündigungszugang festgestellt" (evaluated < exercise)
  | _,_ => gap restrictionSource "Feststellung der Mehrkosten und Kündigungszugang sind zeitlich bestimmt"),
  fact restrictionSource "Der Besteller hat gerade wegen der bezeichneten wesentlichen Überschreitung gekündigt"
    c.actuallyTerminatedForThisReason]

def CostCancellation.specialRestriction (c : CostCancellation) (r : Review) (noOtherOverrunBasis : Evidence) : Guard :=
  .any [c.restricts r, fact restrictionSource "Ein weiterer einschlägiger Mehrkostengrund ist im geprüften Kündigungsvorgang belegt"
    (absentEvidence noOtherOverrunBasis)]

def CostCancellation.displaces (c : CostCancellation) (p : FreeSettlement) (r : Review) : Guard :=
  .all [p.candidate c.ending r,c.restricts r]

structure CostClaim where
  notice : String
  atEnding : Tick
  costs : PriorWorkCosts
  calculatedForPerformanceAtEnding : Evidence := .unknown
  deriving Repr

def CostClaim.applicable (x : CostClaim) (c : CostCancellation) (r : Review) : Guard := .all [
  c.restricts r,
  .check "Vergütungsteil und Sonderauslagen sind dieser konkreten Kündigung mit Wirkungstermin zugeordnet"
    (x.notice == c.ending.notice.id && x.costs.key == c.ending.notice.key &&
      (c.ending.notice.effect r restrictionSource).2 == some x.atEnding),
  fact restrictionSource "Der Vergütungsteil entspricht der bis zum Kündigungszeitpunkt tatsächlich geleisteten Arbeit"
    x.calculatedForPerformanceAtEnding]

def CostClaim.amount (x : CostClaim) (c : CostCancellation) (r : Review) : Option Nat :=
  x.costs.amount ⟨r,.whole,.unknown⟩ restrictionSource (x.applicable c r)


namespace Examples

open WorkTermination.Examples (atDay contract key itemized freeEnd tick work openIssue)

def initialEstimate : EstimateReview :=
  ⟨work,"Kostenanschlag R34",.occurred (atDay 1),.yes,.unknown⟩
def agreement : EstimateBasis := ⟨initialEstimate,.occurred (atDay 2),.yes,.no⟩
def identifiedExcess : Forecast := ⟨work,initialEstimate.id,.occurred (atDay 5),.yes,.yes,.yes,.yes⟩
def expectedExcess : Forecast := {identifiedExcess with cannotCompleteWithoutIt := .unknown}
def terminating : FreeTermination := {freeEnd with
  notice.content := .forCostOverrun initialEstimate.id
  stage.history := .noCompletionThrough (tick 10) .yes}
def cancellation : CostCancellation := ⟨terminating,agreement,identifiedExcess,.yes⟩
def warning : Warning :=
  ⟨work,initialEstimate.id,"Mehrkostenanzeige W11",work.contractor,work.customer,.occurred (atDay 6),.yes,.yes⟩
def bill : CostClaim := ⟨terminating.notice.id,tick 10,⟨key,.found 42000,.found 4000,.yes⟩,.yes⟩

set_option maxRecDepth 8192
set_option maxHeartbeats 25000000

theorem cost_estimate_restriction_depends_on_the_estimate_and_the_actual_reason_for_termination :
    let withoutStatedReason := {cancellation with ending.notice.content := .free}
    (cancellation.restricts contract).established ∧
    (withoutStatedReason.restricts contract).established ∧
    openIssue ({withoutStatedReason with actuallyTerminatedForThisReason := .unknown}.restricts contract) ∧
    ({withoutStatedReason with actuallyTerminatedForThisReason := .no}.restricts contract).established false ∧
    ({cancellation with basis.accuracyGuaranteedByContractor := .yes}.restricts contract).established false ∧
    ({cancellation with forecast.materialIncrease := .no}.restricts contract).established false ∧
    openIssue ({cancellation with forecast := expectedExcess}.restricts contract) ∧
    ({cancellation with actuallyTerminatedForThisReason := .no}.restricts contract).established false ∧
    ({cancellation with forecast.knownAt := .occurred (atDay 13)}.restricts contract).established false ∧
    openIssue ({cancellation with forecast.estimate := "Fremder Kostenanschlag"}.restricts contract) := by decide

theorem cost_estimate_claim_reuses_section_645_and_displaces_general_cancellation_fee :
    (cancellation.displaces itemized contract).established ∧
    (itemized.candidate cancellation.ending contract).established ∧
    bill.amount cancellation contract = some 46000 ∧
    ({bill with costs.bothCalculatedWithoutOverlap := .no}.amount cancellation contract) = none ∧
    ({bill with atEnding := tick 14}.amount cancellation contract) = none ∧
    itemized.agreedAmount cancellation.ending contract (cancellation.specialRestriction contract .yes) = none ∧
    let guaranteed := {cancellation with basis.accuracyGuaranteedByContractor := .yes}
    itemized.agreedAmount guaranteed.ending contract (guaranteed.specialRestriction contract .yes) = some 47000 := by decide

theorem duty_to_warn_arises_on_expectation_and_timeliness_is_independently_evaluated :
    (expectedExcess.noticeObligation agreement contract).established ∧
    openIssue (expectedExcess.definite agreement contract) ∧
    (warning.timely expectedExcess agreement contract).established ∧
    ({warning with withoutUndueDelay := .no}.timely expectedExcess agreement contract).established false ∧
    ({warning with delivered := .absent}.timely expectedExcess agreement contract).established false ∧
    openIssue ({warning with withoutUndueDelay := .unknown}.timely expectedExcess agreement contract) ∧
    ({expectedExcess with affectedContractualWorkStillOwedAtForecast := .no}.noticeObligation
      agreement contract).established false ∧
    ({expectedExcess with materialIncrease := .no}.noticeObligation agreement contract).established false := by decide

private def claimCase (id description : String) (c : CostCancellation) (amounts : CostClaim := bill) : PackageCase :=
  let event := (c.ending.notice.effect contract restrictionSource).2
  let supportedClaim := c.restricts contract
  let ordinary := itemized.regular c.ending contract (c.specialRestriction contract .yes)
  caseFor id description contract [
    branchAt contract "general-fee-candidate-before-priority" [WorkTermination.remunerationSource]
      "Die allgemeine Vergütungsfolge aus freier Kündigung ist vor der Prüfung des Vorrangs ein Kandidat."
      (itemized.candidate c.ending contract) event,
    branchAt contract "limited-claim-by-section-645" [restrictionSource]
      "Wegen der Kündigung aufgrund der wesentlichen Überschreitung ist der Unternehmer auf den Anspruch nach § 645 Abs. 1 beschränkt."
      supportedClaim event,
    branchAt contract "specific-cost-overrun-result-displaces-general-fee" [restrictionSource]
      "Die belegte Sonderfolge verdrängt den Kandidaten für die Vergütung aus freier Kündigung."
      (c.displaces itemized contract) event,
    branchAt contract "amount-with-terminated-work-and-separate-expenses" [restrictionSource]
      ((amounts.amount c contract).elim "Betrag aus bisheriger Leistung und gesonderten Auslagen bleibt offen."
        (fun n => s!"Der zugeordnete Anspruch aus Teilvergütung und gesonderten Auslagen beträgt {n} Cent."))
      (.all [amounts.applicable c contract,
        match amounts.amount c contract with
        | some _ => .top
        | none => gap restrictionSource "Anrechenbare Vergütung und gesonderte Auslagen sind überschneidungsfrei beziffert"])
      event,
    branchAt contract "general-fee-after-overrun-review" [WorkTermination.remunerationSource]
      "Die Vergütungsfolge der freien Kündigung gilt nach Prüfung der Sonderfolge."
      ordinary event]

private def warningCase (id description : String) (f : Forecast) (w : Warning) : PackageCase :=
  caseFor id description contract [
    branchAt contract "must-notify-expected-overrun-promptly" [dutySource]
      "Der Unternehmer schuldet die unverzügliche Anzeige der zu erwartenden wesentlichen Überschreitung."
      (f.noticeObligation agreement contract) (f.knownAt.when?.bind Moment.tick?),
    branchAt contract "expected-overrun-notified-promptly" [dutySource]
      "Der Unternehmer hat die bezeichnete Mehrkostenanzeige nach dem Fallbefund unverzüglich gemacht."
      (w.timely f agreement contract) (w.delivered.when?.bind Moment.tick?)]

def cases : List PackageCase := [
  claimCase "649-WESENTLICHE-UEBERSCHREITUNG" "Die unverbindliche Kostengrundlage wird wesentlich überschritten. Der Besteller kündigt deshalb."
    cancellation,
  claimCase "649-KUENDIGUNG-OHNE-MOTIVANGABE" "Das Kündigungsschreiben nennt keinen Grund. Der Besteller kündigte nach dem Beweisstand wegen der wesentlichen Mehrkosten."
    {cancellation with ending.notice.content := .free},
  claimCase "649-TATSAECHLICHER-GRUND-OFFEN" "Die Erklärung nennt keinen Grund. Ob die Mehrkosten die Kündigung veranlasst haben, bleibt offen."
    {cancellation with ending.notice.content := .free, actuallyTerminatedForThisReason := .unknown},
  claimCase "649-GEWAEHR-UEBERNOMMEN" "Der Unternehmer hat für die Richtigkeit des als Vertragsgrundlage verwendeten Anschlags Gewähr übernommen."
    {cancellation with basis.accuracyGuaranteedByContractor := .yes},
  claimCase "649-KUENDIGUNG-ANDERER-GRUND" "Der Besteller hat aus einem anderen Grund gekündigt."
    {cancellation with actuallyTerminatedForThisReason := .no},
  claimCase "649-NUR-ERWARTET" "Die Überschreitung ist zu erwarten. Ihre Unvermeidbarkeit ist bei Kündigung ungeklärt."
    {cancellation with forecast := expectedExcess},
  claimCase "649-RECHNUNG-ZWEIMAL-ANGESETZT" "Bereits in der Teilvergütung enthaltene Auslagen sollen erneut berücksichtigt werden."
    cancellation {bill with costs.bothCalculatedWithoutOverlap := .no},
  warningCase "649-ANZEIGEPFLICHT-BEI-PROGNOSE" "Die wesentliche Überschreitung ist zu erwarten. Der Unternehmer zeigt sie unverzüglich an."
    expectedExcess warning,
  warningCase "649-ANZEIGE-ZU-SPAET" "Die Mehrkostenanzeige ging erst nach schuldhaftem Zögern zu."
    expectedExcess {warning with withoutUndueDelay := .no},
  warningCase "649-ANZEIGE-OFFEN" "Ob der Unternehmer ohne schuldhaftes Zögern informiert hat, ist offen."
    expectedExcess {warning with withoutUndueDelay := .unknown},
  warningCase "649-KEINE-WESENTLICHE-UEBERSCHREITUNG" "Die erwartete Preisabweichung ist rechtlich unwesentlich."
    {expectedExcess with materialIncrease := .no} warning
]

end Examples

def package : Package :=
  ⟨"work-cost-estimate-overrun","Kündigung und Anzeige bei Überschreitung des Kostenanschlags nach § 649 BGB",Examples.cases⟩

end GermanLegalLean.BGB.WorkCostEstimateOverrun
