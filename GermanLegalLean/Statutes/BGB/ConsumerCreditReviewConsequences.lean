import GermanLegalLean.Statutes.BGB.ConsumerLoanCreditworthiness

namespace GermanLegalLean.BGB.ConsumerCreditReviewConsequences

open AvoidanceGrounds (Moment Observation)
open ConsumerLoanPrecontractInformation (observedConclusion)
open ConsumerLoanScope (Assessment)
open ConsumerLoanCreditworthiness (LoanCase ReviewRecord IncreasedContract UpdatedReview MortgageRenewal IncreaseRecord InabilityKnowledge RenewalReview)
open LoanObligations (LoanRef)

abbrev triggerSource := "bgb.505d.1.1.responsibility-for-credit-review-breach"
abbrev coveredRateSource := "bgb.505d.1.1.1.fixed-rate-reduction-covered-bond-market"
abbrev marketLoanRateSource := "bgb.505d.1.1.2.variable-rate-reduction-three-month-interbank-euro"
abbrev valuationTimeSource := "bgb.505d.1.2.contract-closure-and-contractual-rate-adjustment-times"
abbrev immediateExitSource := "bgb.505d.1.3.borrower-may-terminate-immediately"
abbrev noCompensationSource := "bgb.505d.1.3.no-prepayment-compensation"
abbrev updatedCopySource := "bgb.505d.1.4.updated-contract-copy"
abbrev wouldBeAllowedSource := "bgb.505d.1.5.correct-review-would-allow-contract"
abbrev noBreachClaimsSource := "bgb.505d.2.no-lender-breach-claims-in-causally-relevant-case"
abbrev misinformationSource := "bgb.505d.3.intentional-or-grossly-negligent-misinformation-exception"

private def fact (sr label : String) (e : Evidence) : Guard := .fact label e [sr]
private def mark (o : Observation) : Option Tick := o.when?.bind Moment.tick?
private def equalMoment (a b : Moment) : Bool := a.noLaterThan b && b.noLaterThan a

private def atOrAfter (later earlier : Observation) (sr label : String) : Guard :=
  match later.when?, earlier.when? with
  | some l, some e => .check label (e.noLaterThan l)
  | _, _ => fact sr label .unknown

private def latest (a b : Observation) : Observation :=
  match a.when?, b.when? with
  | some x, some y => .occurred (if x.noLaterThan y then y else x)
  | _, _ => .unknown

inductive ReviewBreach where
  | initial (review : Assessment ReviewRecord)
  | increase (requirement : IncreasedContract) (review : Assessment UpdatedReview)
  | renewal (mortgage : MortgageRenewal) (increase : Assessment IncreaseRecord)
      (knowledge : InabilityKnowledge) (review : Assessment RenewalReview)
  | externallyEstablished (loan : LoanRef) (forCase : String) (breach : String) (event : Observation)
      (verifiedApplicableRequirementAndBreach : Evidence)
  deriving Repr

def ReviewBreach.applies (r : ReviewBreach) (c : LoanCase) : Guard :=
  let sr := triggerSource
  .all [c.scope sr, c.credit.context.formed,
    match r with
    | .initial evidence => .all [c.ordinaryInitialScope,
        .deny (evidence.guard sr "Geschuldete konkrete eingehende Prüfung wurde rechtzeitig durchgeführt" (·.timely c))]
    | .increase a evidence => .all [a.duty c,
        .deny (evidence.guard sr "Geschuldete aktualisierte Kreditwürdigkeitsprüfung ist belegt" (·.satisfies a c))]
    | .renewal m i k e => m.correspondingRemedy c i k e
    | .externallyEstablished loan forCase breach event proof =>
      c.credit.context.sameLoan loan sr "Verletzte Kreditprüfungspflicht" (
        if forCase != c.caseId then fact sr "Beleg des Verstoßes im konkret bezeichneten Darlehensfall" .unknown
        else .all [.check "Verletzte normativ einschlägige Prüfungspflicht ist bezeichnet" !breach.isEmpty,
          event.seen c.credit.context.asOf "Zeitlich konkret zugeordneter Verstoß gegen Pflicht zur Kreditwürdigkeitsprüfung" [sr],
          fact sr "Einschlägige Pflicht und konkreter Verstoß sind eigenständig geprüft und rechtlich zugeordnet" proof])]

def ReviewBreach.event (r : ReviewBreach) (c : LoanCase) : Observation :=
  match r with
  | .initial _ => c.operationalDeadline
  | .increase a _ => a.record.legallyRelevantIncreaseAt
  | .renewal _ _ _ _ => observedConclusion c.credit.context
  | .externallyEstablished _ _ _ event _ => event

structure CorrectReviewCounterfactual where
  loan : LoanRef
  caseId : String
  assessedFor : String
  wouldHaveAllowedConclusion : Evidence := .unknown
  deriving Repr

def CorrectReviewCounterfactual.permitted (h : CorrectReviewCounterfactual) (c : LoanCase) (reviewScope : String) : Guard :=
  c.credit.context.sameLoan h.loan wouldBeAllowedSource "Hypothetische ordnungsgemäße Prüfung" (
    if h.caseId != c.caseId || h.assessedFor != reviewScope then
      fact wouldBeAllowedSource "Konkrete ordnungsgemäße Gegenprüfung für die beurteilte Abschlussfrage ist offen" .unknown
    else fact wouldBeAllowedSource "Eine ordnungsgemäße Kreditwürdigkeitsprüfung hätte genau diesen Abschluss rechtlich erlaubt"
        h.wouldHaveAllowedConclusion)

inductive BorrowerMisstatement where
  | falseInformation (intentionallyOrGrosslyNegligently : Evidence)
  | withheldInformation (intentionallyOrGrosslyNegligently : Evidence)
  | other | unknown | disputed
  deriving Repr

structure BorrowerContribution where
  loan : LoanRef
  forCase : String
  forScope : String
  information : String
  culpableConduct : BorrowerMisstatement
  isInformationUnder505bTwoOrThree : Evidence := .unknown
  causedDefectInTheIdentifiedReviewExtent : Evidence := .unknown
  deriving Repr

def BorrowerContribution.applies (b : BorrowerContribution) (c : LoanCase) (scope : String) : Guard :=
  let sr := misinformationSource
  c.credit.context.sameLoan b.loan sr "Ursächliche unrichtige oder vorenthaltene Prüfungsangabe" (
    if b.forCase != c.caseId || b.forScope != scope then fact sr "Rechts- und Kausalitätsbeleg für den exakt beurteilten Umfang fehlt" .unknown
    else .all [
      .check "Konkrete rechtsrelevante Prüfungsinformation ist bezeichnet" !b.information.isEmpty,
      fact sr "Bezeichnete Information fällt in § 505b Abs. 2 oder 3" b.isInformationUnder505bTwoOrThree,
      fact sr "Der Darlehensnehmer erteilte die Information unrichtig oder enthielt sie vorsätzlich oder grob fahrlässig vor"
        (match b.culpableConduct with
         | .falseInformation blame | .withheldInformation blame => blame
         | .other => .no | .unknown => .unknown | .disputed => .disputed),
      fact sr "Der konkrete Mangel der Kreditwürdigkeitsprüfung beruht in genau diesem Umfang auf dem Verhalten"
        b.causedDefectInTheIdentifiedReviewExtent])

structure EffectCase where
  c : LoanCase
  scope : String
  breach : ReviewBreach
  originalReviewCounterfactual : CorrectReviewCounterfactual
  borrower : Assessment BorrowerContribution := .unknown
  breachConcernsThisLegalScope : Evidence := .unknown
  deriving Repr

/-- Früheste Marke des beurteilten Rechtsfolgenbefunds. Eine mögliche Rückwirkung
    für frühere Zahlungen ist eine getrennte Rechtsfrage. -/
def EffectCase.recognition (e : EffectCase) : Observation :=
  latest (observedConclusion e.c.credit.context) (e.breach.event e.c)

def EffectCase.misinformation (e : EffectCase) : Guard :=
  e.borrower.guard misinformationSource "Kausalität einer einschlägigen unrichtigen oder fehlenden Angabe im konkret geprüften Umfang"
    (·.applies e.c e.scope)

def EffectCase.breachInScope (e : EffectCase) : Guard := .all [
  .check "Rechtsfolgen und Nachweis beziehen sich auf den gleichen bezeichneten Umfang" !e.scope.isEmpty,
  e.breach.applies e.c,
  fact triggerSource "Der bezeugte Prüfverstoß betrifft genau den beurteilten Teil des Darlehens"
    e.breachConcernsThisLegalScope]

def EffectCase.measuresAvailable (e : EffectCase) : Guard :=
  .all [e.breachInScope, .deny (e.originalReviewCounterfactual.permitted e.c e.scope), .deny e.misinformation]

inductive BorrowingRateKind where
  | fixedForTerm (period : String) | variable | unknown | disputed
  deriving Repr

inductive BenchmarkKind where
  | mortgageAndPublicCoveredBonds (comparableBondTerm : String)
  | threeMonthEuroInterbank | other | unknown | disputed
  deriving Repr

inductive RateMoment where
  | concluded
  | agreedAdjustment (event : String) (whenEffective : Observation) (contractuallyAgreedForTheSpecificRate : Evidence)
  | unknown | disputed
  deriving Repr

def RateMoment.event (p : RateMoment) (e : EffectCase) : Observation :=
  match p with
  | .concluded => observedConclusion e.c.credit.context
  | .agreedAdjustment _ atTime _ => atTime
  | .unknown => .unknown | .disputed => .disputed

def RateMoment.eligible (p : RateMoment) (e : EffectCase) : Guard :=
  let sr := valuationTimeSource
  match p with
  | .concluded => e.c.credit.context.formed
  | .agreedAdjustment id event applies => .all [
      .check "Vertraglich vereinbarte Zinsanpassung für diesen Darlehensteil hat eine eigene Kennung" !id.isEmpty,
      event.seen e.c.credit.context.asOf "Vertraglich vereinbarte konkret eingetretene Zinsanpassung" [sr],
      atOrAfter event (observedConclusion e.c.credit.context) sr "Vereinbarte Zinsanpassung liegt beim oder nach dem Vertragsschluss",
      fact sr "Gerade diese Zinsanpassung ist für die konkret beurteilte Zinsposition vertraglich maßgeblich" applies]
  | .unknown => fact sr "Vertragsschluss oder maßgeblicher Zinsanpassungszeitpunkt ist offen" .unknown
  | .disputed => fact sr "Maßgeblicher Punkt der Zinsberechnung ist streitig" .disputed

structure BorrowingRate where
  loan : LoanRef
  scope : String
  position : String
  atMoment : RateMoment
  kind : BorrowingRateKind
  perMillionPercentagePoint : Int
  provedOriginalRateForThisPosition : Evidence := .unknown
  deriving Repr

def BorrowingRate.eligible (r : BorrowingRate) (e : EffectCase) : Guard :=
  let sr := valuationTimeSource
  e.c.credit.context.sameLoan r.loan sr "Konkret vereinbarte Sollzinsposition" (
    if r.scope != e.scope then fact sr "Sollzinsposition für genau den beurteilten Darlehensteil ist offen" .unknown
    else .all [.check "Genau beurteilte vertragliche Zinsposition ist bezeichnet" !r.position.isEmpty,
      r.atMoment.eligible e,
      fact sr "Ursprünglicher Sollzinssatz gehört genau zu dieser Position und Zeitmarke"
        r.provedOriginalRateForThisPosition])

structure MarketBenchmark where
  loan : LoanRef
  forPosition : String
  quote : String
  assessedAt : Observation
  kind : BenchmarkKind
  perMillionPercentagePoint : Int
  comparisonTermLegallyMatches : Evidence := .unknown
  legallyMarketStandard : Evidence := .unknown
  deriving Repr

def MarketBenchmark.fits (b : MarketBenchmark) (r : BorrowingRate) (e : EffectCase) (fixed : Bool) : Guard :=
  let sr := if fixed then coveredRateSource else marketLoanRateSource
  e.c.credit.context.sameLoan b.loan sr "Zeitgleicher marktüblicher Zins" (
    if b.forPosition != r.position then fact sr "Ein rechtlich bezeugter Marktwert für genau diese Zinsposition ist offen" .unknown
    else .all [
      r.eligible e,
      .check "Marktbeleg für genau diese Zinsart ist identifiziert" !b.quote.isEmpty,
      match b.assessedAt.when?, (r.atMoment.event e).when? with
      | some x, some y => if equalMoment x y then .top
        else fact valuationTimeSource "Der bezeugte Marktwert für den rechtlich genau maßgeblichen Zeitpunkt fehlt" .unknown
      | _, _ => fact valuationTimeSource "Maßgeblicher rechtlicher Zeitpunkt und Datum des Marktbelegs sind noch offen" .unknown,
      (match fixed, r.kind, b.kind with
       | true, .fixedForTerm rateTerm, .mortgageAndPublicCoveredBonds bondTerm => .all [
           .check "Anlagefrist wird zur Zuordnung eindeutig benannt" (!rateTerm.isEmpty && !bondTerm.isEmpty),
           fact sr "Rechtlich beurteilte Laufzeit der einschlägigen Pfandbriefe ist gleich der konkreten Sollzinsbindung"
             b.comparisonTermLegallyMatches]
       | false, .variable, .threeMonthEuroInterbank => .top
       | _, .unknown, _ | _, _, .unknown => fact sr "Zinsart oder Art des bezeugten Marktsatzes bleibt offen" .unknown
       | _, .disputed, _ | _, _, .disputed => fact sr "Zinsart oder Art des bezeugten Marktsatzes ist streitig" .disputed
       | _, _, _ => .check "Zinsart und gesetzlichen Benchmark betreffen den konkret beurteilten Darlehensteil" false),
      fact sr "Der bezifferte bezeugte Marktzins ist für genau die beurteilte Art und den Zeitpunkt marktüblich"
        b.legallyMarketStandard])

structure BorrowerBreachClaim where
  c : LoanCase
  scope : String
  claimed : String
  obligation : String
  happened : Observation
  legallyCouldNotPerformDutiesUnderLoan : Evidence := .unknown
  failureCausedByTheSpecificallyIdentifiedCircumstance : Evidence := .unknown
  properReviewOfTheCircumstanceWouldHaveBarredThisLoan : Evidence := .unknown
  misinformation : Assessment BorrowerContribution := .unknown
  deriving Repr

def BorrowerBreachClaim.blocked (b : BorrowerBreachClaim) : Guard :=
  let sr := noBreachClaimsSource
  .all [b.c.scope sr, b.c.credit.context.formed,
    .check "Geforderter Anspruch wegen Pflichtverletzung, geschuldete Pflicht und Umfang sind konkret bezeichnet"
      (!b.claimed.isEmpty && !b.obligation.isEmpty && !b.scope.isEmpty),
    b.happened.seen b.c.credit.context.asOf "Die konkret beurteilte Pflicht wurde nachweislich nicht vertragsgemäß erfüllt" [sr],
    atOrAfter b.happened (observedConclusion b.c.credit.context) sr "Pflichtverletzung liegt nach dem beurteilten Darlehensabschluss",
    fact sr "Der Darlehensnehmer kann seine konkret vertraglich geschuldete Pflicht nicht vertragsgemäß erfüllen"
      b.legallyCouldNotPerformDutiesUnderLoan,
    fact sr "Die Pflichtverletzung beruht gerade auf dem konkret bezeichneten Umstand"
      b.failureCausedByTheSpecificallyIdentifiedCircumstance,
    fact sr "Genau dieser Umstand hätte bei einer ordnungsgemäßen Prüfung den Darlehensabschluss rechtlich ausgeschlossen"
      b.properReviewOfTheCircumstanceWouldHaveBarredThisLoan,
    .deny (b.misinformation.guard misinformationSource "Bezeugte verursachende unrichtige oder vorenthaltene Information im Umfang dieses Anspruchs"
      (·.applies b.c b.scope))]

structure ContractCopy where
  communication : ConsumerLoanPrecontractInformation.Communication
  forScope : String
  allEffectiveChangesFromSection505dRecorded : Evidence := .unknown
  changesAlreadyEffectiveAtDelivery : Evidence := .unknown
  deriving Repr

def ContractCopy.delivered (copy : ContractCopy) (e : EffectCase) : Guard :=
  .all [e.measuresAvailable,
    if copy.forScope == e.scope then .top else fact updatedCopySource "Berichtigte Dokumentation für genau diesen beurteilten Umfang" .unknown,
    copy.communication.guard e.c.credit.context .lenderToBorrower updatedCopySource,
    atOrAfter copy.communication.received e.recognition updatedCopySource
      "Berichtigte Vertragsabschrift folgt beim konkret beurteilten Verstoß auf Abschluss und Verletzung",
    fact updatedCopySource "Betroffene Änderungen waren bei Empfang der Abschrift im konkreten Umfang wirksam"
      copy.changesAlreadyEffectiveAtDelivery,
    fact updatedCopySource "Die Abschrift berücksichtigt alle konkret einschlägigen Vertragsänderungen nach Absatz 1 Satz 1 bis 3"
      copy.allEffectiveChangesFromSection505dRecorded]

private def branch (id text : String) (c : LoanCase) (refs : List String) (g : Guard)
    (atTime : Option Tick := none) : Branch String :=
  ⟨"consumer-credit-review-consequences-" ++ id, refs, c.credit.context.subject, text, g, if g.established then atTime else none⟩

def documentedBreachRule (e : EffectCase) : Branch String :=
  branch "individual-creditworthiness-review-breach" "Der konkret beurteilte Verstoß gegen die Pflicht zur Kreditwürdigkeitsprüfung ist belegt."
    e.c [triggerSource] e.breachInScope (mark (e.breach.event e.c))

def valuationTimeRule (e : EffectCase) (r : BorrowingRate) (b : MarketBenchmark) (fixed : Bool) : Branch String :=
  branch "benchmark-at-relevant-valuation-time"
    "Der bezeugte marktübliche Vergleichszins ist für die konkret vereinbarte Sollzinsposition dem einschlägigen Vertragsabschluss oder Zinsanpassungszeitpunkt zugeordnet."
    e.c [valuationTimeSource] (.all [e.measuresAvailable, b.fits r e fixed]) (mark (r.atMoment.event e))

def reductionRule (e : EffectCase) (r : BorrowingRate) (b : MarketBenchmark) (fixed : Bool) : Branch String :=
  let considered := b.fits r e fixed
  let sr := if fixed then coveredRateSource else marketLoanRateSource
  branch (if fixed then "reduce-fixed-rate" else "reduce-variable-rate")
    s!"Der Sollzins wird im konkret geprüften Umfang auf den gesetzlich bestimmten Marktvergleich von {b.perMillionPercentagePoint} Millionsteln eines Prozentpunkts ermäßigt."
    e.c [sr] (.all [e.measuresAvailable, considered,
      if considered.established then
        .check "Der zugeordnete Marktzinssatz liegt unter dem vereinbarten Sollzinssatz"
          (b.perMillionPercentagePoint < r.perMillionPercentagePoint)
      else .top])
    (mark (latest e.recognition (r.atMoment.event e)))

def noIncreaseRule (e : EffectCase) (r : BorrowingRate) (b : MarketBenchmark) (fixed : Bool) : Branch String :=
  let considered := b.fits r e fixed
  let sr := if fixed then coveredRateSource else marketLoanRateSource
  branch "no-increase-to-benchmark"
    "Aus der Ermäßigungsvorschrift folgt bei dem bereits gleich hohen oder niedrigeren Sollzins keine Erhöhung."
    e.c [sr] (.all [e.measuresAvailable, considered,
      if considered.established then
        .check "Der vereinbarte Sollzinssatz ist höchstens so hoch wie der bezeugte Marktwert"
          (r.perMillionPercentagePoint ≤ b.perMillionPercentagePoint)
      else .top])
    (mark (latest e.recognition (r.atMoment.event e)))

def immediateTerminationRule (e : EffectCase) : Branch String :=
  branch "borrower-may-terminate-immediately" "Der Darlehensnehmer kann im konkret erfassten Umfang jederzeit fristlos kündigen."
    e.c [immediateExitSource] e.measuresAvailable (mark e.recognition)

def compensationExcludedRule (e : EffectCase) : Branch String :=
  branch "prepayment-compensation-excluded" "Im konkret beurteilten Umfang besteht gemäß § 505d kein Anspruch auf Vorfälligkeitsentschädigung."
    e.c [noCompensationSource] e.measuresAvailable (mark e.recognition)

def revisedCopyDutyRule (e : EffectCase) : Branch String :=
  branch "revised-contract-copy-due" "Der Darlehensgeber schuldet eine Vertragsabschrift, die die konkreten Vertragsänderungen nach Absatz 1 Satz 1 bis 3 berücksichtigt."
    e.c [updatedCopySource] e.measuresAvailable (mark e.recognition)

def deliveredCopyRule (e : EffectCase) (copy : ContractCopy) : Branch String :=
  branch "revised-contract-copy-delivered" "Die bezeugte Abschrift enthält die im konkret beurteilten Umfang tatsächlich einschlägigen Änderungen."
    e.c [updatedCopySource] (copy.delivered e) (mark copy.communication.received)

def correctReviewExceptionRule (e : EffectCase) : Branch String :=
  branch "proper-review-would-permit-contract"
    "Eine ordnungsgemäße Kreditwürdigkeitsprüfung hätte diesen Abschluss rechtlich erlaubt. Damit entfällt der beurteilte Rechtsfolgenpfad aus Absatz 1 Satz 1 bis 4."
    e.c [wouldBeAllowedSource] (.all [e.breachInScope, e.originalReviewCounterfactual.permitted e.c e.scope])

def misleadingBorrowerExceptionRule (e : EffectCase) : Branch String :=
  branch "causal-intentional-or-grossly-negligent-misinformation"
    "Der konkret beurteilte Prüfungsfehler beruht im bezeichneten Umfang auf vorsätzlich oder grob fahrlässig unrichtigen oder vorenthaltenen einschlägigen Angaben."
    e.c [misinformationSource] (.all [e.breachInScope, e.misinformation])

def lenderEnforcementBlockedRule (b : BorrowerBreachClaim) : Branch String :=
  branch "lender-cannot-claim-this-borrower-breach"
    "Der Darlehensgeber kann den konkret geprüften Anspruch wegen der von Absatz 2 erfassten Pflichtverletzung nicht geltend machen."
    b.c [noBreachClaimsSource] b.blocked (mark b.happened)

namespace Examples

private def day (d : Std.Time.Day.Ordinal) : Moment := ⟨Std.Time.PlainDate.ofYearMonthDayClip 2026 12 d, 0⟩
private def t (d : Std.Time.Day.Ordinal) : Observation := .occurred (day d)
private def ref : LoanRef := ⟨"Verbraucherdarlehen A81", "Bank N8", "Moritz A9"⟩
private def context : ConsumerLoanScope.Context :=
  ⟨ref, day 5, day 26, .concluded, .given .yes, .given .yes, .yes, .yes, .yes⟩
private def basic : ConsumerLoanScope.Facts :=
  ⟨context, .yes, .absent .yes, .absent .yes, .absent .yes, .absent .yes, .absent .yes, .absent .yes,
    ⟨none, .yes⟩, .absent .yes⟩
private def credit : LoanCase := ⟨basic, "Kreditakte D-81", .contract, .absent .yes⟩
private def scope := "Geprüfte Vertragsfolgen für Darlehensteil 81/I"
private def whatIf : CorrectReviewCounterfactual := ⟨ref, credit.caseId, scope, .no⟩
private def base : EffectCase := ⟨credit, scope, .initial (.absent .yes), whatIf, .absent .yes, .yes⟩
private def fixed : BorrowingRate := ⟨ref, scope, "Sollzins Z-81", .concluded, .fixedForTerm "10 Jahre", 6500000, .yes⟩
private def variableRate : BorrowingRate :=
  ⟨ref, scope, "Variabler Sollzins S-81", .agreedAdjustment "Vereinbarte Zinsanpassung 18.12." (t 18) .yes,
    .variable, 5700000, .yes⟩
private def covered : MarketBenchmark :=
  ⟨ref, fixed.position, "Synthetische rechtliche Marktzuordnung F-81", t 5,
    .mortgageAndPublicCoveredBonds "10 Jahre", 2800000, .yes, .yes⟩
private def floating : MarketBenchmark :=
  ⟨ref, variableRate.position, "Synthetische rechtliche Marktzuordnung S-81", t 18,
    .threeMonthEuroInterbank, 2500000, .unknown, .yes⟩
private def misleading : BorrowerContribution :=
  ⟨ref, credit.caseId, scope, "Unrichtig belegte Auskunft A81", .falseInformation .yes, .yes, .yes⟩
private def violationClaim : BorrowerBreachClaim :=
  ⟨credit, scope, "Schadensersatz wegen ausgebliebener Leistung W-81", "Vertragspflicht Q81", t 23,
    .yes, .yes, .yes, .absent .yes⟩
private def copy : ContractCopy :=
  ⟨⟨ref, "Korrigierte Vertragsabschrift A81", ref.lender, ref.borrower, t 22, .yes⟩, scope, .yes, .yes⟩
private def increased : IncreasedContract :=
  ⟨⟨ref, credit.caseId, "Erhöhung A81", t 16, some 400000, some 700000, .yes, .yes, .no⟩, .yes, .yes⟩
private def laterIssue : EffectCase := { base with breach := .increase increased (.absent .yes) }
private def earlyCopy : ContractCopy := { copy with communication := { copy.communication with received := t 9 } }
private def isOpen (b : Branch String) : Bool := !b.supported && !(b.guard.established false)

set_option maxRecDepth 8192
set_option maxHeartbeats 9000000

theorem bothRateRulesAndTheExactValuationMomentAreConstrained :
    (documentedBreachRule base).supported = true ∧
    (valuationTimeRule base fixed covered true).eventAt = (day 5).tick? ∧
    (reductionRule base fixed covered true).supported = true ∧
    (reductionRule base variableRate floating false).eventAt = (day 18).tick? ∧
    (valuationTimeRule base variableRate floating false).supported = true ∧
    isOpen (reductionRule base variableRate { floating with assessedAt := t 5 } false) = true ∧
    (reductionRule base fixed { covered with comparisonTermLegallyMatches := .no } true).guard.established false = true ∧
    (reductionRule base variableRate { floating with kind := .other } false).guard.established false = true ∧
    (reductionRule base fixed { covered with perMillionPercentagePoint := 7000000 } true).guard.established false = true ∧
    (noIncreaseRule base fixed { covered with perMillionPercentagePoint := 7000000 } true).supported = true := by decide

theorem laterBreachKeepsItsOwnDateAndPriorValuationTime :
    (documentedBreachRule laterIssue).eventAt = (day 16).tick? ∧
    (valuationTimeRule laterIssue fixed covered true).eventAt = (day 5).tick? ∧
    (reductionRule laterIssue fixed covered true).eventAt = (day 16).tick? ∧
    (revisedCopyDutyRule laterIssue).eventAt = (day 16).tick? ∧
    (deliveredCopyRule laterIssue earlyCopy).guard.established false = true ∧
    (deliveredCopyRule laterIssue copy).eventAt = (day 22).tick? := by decide

theorem borrowerRemediesDependOnBreachAndBothCountervailingConditions :
    (immediateTerminationRule base).supported = true ∧
    (compensationExcludedRule base).supported = true ∧
    (revisedCopyDutyRule base).supported = true ∧
    (deliveredCopyRule base copy).eventAt = (day 22).tick? ∧
    (deliveredCopyRule base { copy with changesAlreadyEffectiveAtDelivery := .no }).guard.established false = true ∧
    (correctReviewExceptionRule { base with originalReviewCounterfactual := { whatIf with wouldHaveAllowedConclusion := .yes } }).supported = true ∧
    (immediateTerminationRule { base with originalReviewCounterfactual := { whatIf with wouldHaveAllowedConclusion := .yes } }).guard.established false = true ∧
    isOpen (immediateTerminationRule { base with originalReviewCounterfactual := { whatIf with wouldHaveAllowedConclusion := .unknown } }) = true ∧
    (misleadingBorrowerExceptionRule { base with borrower := .recorded misleading }).supported = true ∧
    (compensationExcludedRule { base with borrower := .recorded misleading }).guard.established false = true ∧
    (immediateTerminationRule { base with
      borrower := .recorded { misleading with causedDefectInTheIdentifiedReviewExtent := .no } }).supported = true := by decide

theorem specificBreachClaimNeedsCausationAndSeparateMisinformationAssessment :
    (lenderEnforcementBlockedRule violationClaim).supported = true ∧
    (lenderEnforcementBlockedRule { violationClaim with
      failureCausedByTheSpecificallyIdentifiedCircumstance := .no }).guard.established false = true ∧
    (lenderEnforcementBlockedRule { violationClaim with
      properReviewOfTheCircumstanceWouldHaveBarredThisLoan := .no }).guard.established false = true ∧
    isOpen (lenderEnforcementBlockedRule { violationClaim with
      properReviewOfTheCircumstanceWouldHaveBarredThisLoan := .unknown }) = true ∧
    (lenderEnforcementBlockedRule { violationClaim with
      misinformation := .recorded { misleading with culpableConduct := .withheldInformation .yes } }).guard.established false = true ∧
    (lenderEnforcementBlockedRule { violationClaim with
      misinformation := .recorded { misleading with culpableConduct := .falseInformation .no } }).supported = true ∧
    isOpen (lenderEnforcementBlockedRule { violationClaim with
      misinformation := .recorded { misleading with forScope := "Ein anderer Anspruch" } }) = true := by decide

private def demo (id text : String) (findings : List (Branch String)) (issues : List String := []) : PackageCase :=
  ⟨"PR-" ++ id, text, findings, context.evaluationMark, [], issues⟩

def package : Package := {
  id := "consumer-credit-review-consequences"
  title := "Rechtsfolgen fehlerhafter Kreditwürdigkeitsprüfung (§ 505d BGB)"
  cases := [
    demo "PRUEFPFLICHTVERSTOSS-FESTZINS-MARKT" "Im konkret zugeordneten Darlehen fehlte die geschuldete Prüfung. Ein synthetisch vorgegebener rechtlich passender Marktzinssatz für die gleich lange Pfandbriefanlage liegt beim Vertragsschluss vor."
      [documentedBreachRule base, valuationTimeRule base fixed covered true, reductionRule base fixed covered true],
    demo "FESTZINS-MIT-FALSCHER-PFANDBRIEFLAUFZEIT" "Die vorgelegten Pfandbriefdaten weisen nach der rechtlichen Prüfung eine andere Laufzeit als die beurteilte Bindungsdauer auf."
      [reductionRule base fixed { covered with comparisonTermLegallyMatches := .no } true],
    demo "VARIABLER-ZINS-ZUR-VEREINBARTEN-ANPASSUNG" "Eine vertraglich vorgesehene Anpassungsmarke und der bezeugte marktübliche Euro-Dreimonatssatz sind im selben Zeitpunkt belegt. Die Preise sind synthetische Fälleingaben."
      [valuationTimeRule base variableRate floating false, reductionRule base variableRate floating false],
    demo "MARKTZINS-NUR-ZUM-FALSCHEN-TERMIN" "Für den beurteilten Anpassungstermin wird nur ein Wert zum früheren Vertragsabschluss vorgelegt."
      [valuationTimeRule base variableRate { floating with assessedAt := t 5 } false,
        reductionRule base variableRate { floating with assessedAt := t 5 } false],
    demo "MARKTZINS-UEBER-VEREINBARTEM-SOLLZINS" "Der bezeugte Vergleichswert liegt über dem tatsächlich zugrunde gelegten Sollzins."
      [noIncreaseRule base fixed { covered with perMillionPercentagePoint := 7000000 } true,
        reductionRule base fixed { covered with perMillionPercentagePoint := 7000000 } true],
    demo "KUENDIGUNG-OHNE-VORFAELLIGKEITSENTSCHAEDIGUNG" "Der konkrete Prüfverstoß ist belegt. Eine ordnungsgemäße Prüfung hätte den Abschluss nach bezeugter Beurteilung nicht zugelassen. Der maßgebliche Ausschlusstatbestand ist ausdrücklich verneint."
      [immediateTerminationRule base, compensationExcludedRule base],
    demo "BERICHTIGTE-ABSCHRIFT-EMPFANGEN" "Die für dieses Darlehen bezeugten Folgen aus Absatz 1 lagen vor, als die aktualisierte Abschrift zugegangen ist."
      [revisedCopyDutyRule base, deliveredCopyRule base copy],
    demo "SPAETERER-VERSTOSS-ABSCHRIFT-ZEITANKER" "Das ursprüngliche Abschlussdatum ist Bewertungsstichtag des Zinssatzes. Der konkret bezeugte Prüfverstoß geschieht erst bei der späteren Erhöhung. Die ältere Abschrift kann die darauf beruhenden Änderungen noch nicht dokumentieren."
      [documentedBreachRule laterIssue, valuationTimeRule laterIssue fixed covered true,
        reductionRule laterIssue fixed covered true, revisedCopyDutyRule laterIssue,
        deliveredCopyRule laterIssue earlyCopy],
    demo "BERICHTIGTE-ABSCHRIFT-ZU-FRUEH" "Die zugeordnete Abschrift wurde nachweislich übermittelt, bevor die konkreten Vertragsänderungen wirksam waren."
      [deliveredCopyRule base { copy with changesAlreadyEffectiveAtDelivery := .no }],
    let e := { base with originalReviewCounterfactual := { whatIf with wouldHaveAllowedConclusion := .yes } }
    demo "BEI-ORDNUNGSGEMAESSER-PRUEFUNG-ABSCHLUSS-ERLAUBT" "Obwohl der konkrete Prüfverstoß feststeht, ist nach eigenständiger rechtlicher Beurteilung belegt, dass eine ordnungsgemäße Prüfung den beurteilten Abschluss erlaubt hätte."
      [correctReviewExceptionRule e, immediateTerminationRule e, reductionRule e fixed covered true],
    let e := { base with originalReviewCounterfactual := { whatIf with wouldHaveAllowedConclusion := .unknown } }
    demo "RECHTLICHE-GEGENPRUEFUNG-OFFEN" "Der konkrete Prüfverstoß ist belegt. Ob diese ordnungsgemäß durchgeführte Prüfung den Vertrag erlaubt hätte, bleibt offen."
      [documentedBreachRule e, correctReviewExceptionRule e, immediateTerminationRule e],
    let e := { base with borrower := .recorded misleading }
    demo "GROB-FAHRLAESSIG-UNRICHTIGE-ANGABE" "Die rechtlich einschlägige grob fahrlässig unrichtige Angabe verursacht den bezeugten konkreten Fehler der Kreditwürdigkeitsprüfung."
      [misleadingBorrowerExceptionRule e, compensationExcludedRule e, immediateTerminationRule e],
    let e := { base with borrower := .recorded { misleading with causedDefectInTheIdentifiedReviewExtent := .no } }
    demo "ANGABE-OHNE-URSACHLICHEN-EINFLUSS" "Eine unrichtige Angabe wurde belegt, verursachte aber ausdrücklich nicht den für diese Folge maßgeblichen Prüfungsfehler."
      [misleadingBorrowerExceptionRule e, immediateTerminationRule e],
    demo "ANSPRUCH-WEGEN-KONKRETER-PFLICHTVERLETZUNG-GESPERRT" "Gerade die bezeugte Pflichtverletzung beruht auf einem Umstand, der bei richtiger Prüfung den Darlehensabschluss ausgeschlossen hätte."
      [lenderEnforcementBlockedRule violationClaim],
    demo "ANDERER-GRUND-DER-PFLICHTVERLETZUNG" "Die konkrete Pflichtverletzung beruht nach rechtlicher Prüfung auf einem anderen Umstand als dem, der dem Abschluss entgegengestanden hätte."
      [lenderEnforcementBlockedRule { violationClaim with failureCausedByTheSpecificallyIdentifiedCircumstance := .no }],
    demo "KONKRETE-KAUSALWIRKUNG-GROB-FAHRLAESSIGER-VORENTHALTUNG" "Im Ergebnisumfang des Anspruchs verursacht die vorenthaltene einschlägige Angabe nach bezeugter Rechtsprüfung den konkreten Prüfungsmangel."
      [lenderEnforcementBlockedRule { violationClaim with
        misinformation := .recorded { misleading with culpableConduct := .withheldInformation .yes } }]]
}

end Examples

def package : Package := Examples.package

end GermanLegalLean.BGB.ConsumerCreditReviewConsequences
