import GermanLegalLean.Statutes.BGB.GiftDefectLiability

namespace GermanLegalLean.BGB.GiftsWithObligations

open AvoidanceGrounds (Moment Observation)
open GiftAgreementAndForm (GiftRef Review)
open GiftDefectLiability (GiftEvidence DefectRef DefectFile atSameTime compareEvents fact sameTime sameGift)

abbrev enforcementSource := "bgb.525.1.1.donor-performance-enables-demand-for-charge"
abbrev authoritySource := "bgb.525.2.1.competent-authority-after-death-for-public-interest"
abbrev refusalSource := "bgb.526.1.refusal-until-compensation-of-defect-caused-shortfall"
abbrev reimbursementSource := "bgb.526.2.unknown-defect-reimbursement-of-caused-excess-expense"

structure ChargeRef where
  gift : GiftRef
  charge : String
  claimedScope : String
  deriving BEq, Repr

structure Terms where
  ref : ChargeRef
  validChargeWithThisScope : Evidence := .unknown
  deriving Repr

structure DonorStatus where
  gift : GiftRef
  testedAt : Moment
  death : Observation := .unknown
  deriving Repr

structure ChargeCase where
  review : Review
  gift : GiftEvidence
  terms : Terms
  donorStatus : Option DonorStatus := none
  deriving Repr

def ChargeCase.baseline (c : ChargeCase) (source : String) : Guard :=
  sameGift c.review c.terms.ref.gift source (.all [
    c.gift.qualifies c.review,
    .check "Die bezeichnete Auflage und ihr konkret verlangter Umfang sind identifiziert"
      (!c.terms.ref.charge.isEmpty && !c.terms.ref.claimedScope.isEmpty),
    fact source "Schenkung enthält eine rechtlich wirksame Auflage in diesem Umfang" c.terms.validChargeWithThisScope])

structure DonorPerformance where
  reference : ChargeRef
  effected : Observation
  legallySufficientDonorPerformanceForThisScope : Evidence := .unknown
  deriving Repr

def DonorPerformance.proven (p : DonorPerformance) (c : ChargeCase) (source : String) : Guard :=
  if p.reference != c.terms.ref then fact source "Leistung des Schenkers für genau die bezeichnete Auflage" .unknown
  else .all [
    p.effected.seen c.review.asOf "Tatsächliche Leistung des Schenkers innerhalb des Prüfzeitraums" [source],
    fact source "Die Leistung des Schenkers genügt für den konkret verlangten Umfang der Auflage"
      p.legallySufficientDonorPerformanceForThisScope]

def ChargeCase.deathObservation (c : ChargeCase) : Observation :=
  match c.donorStatus with
  | some d => if d.gift == c.review.ref && sameTime d.testedAt c.review.asOf then d.death else .unknown
  | none => .unknown

def ChargeCase.donorMayDemand (c : ChargeCase) (p : DonorPerformance) : Guard := .all [
  c.baseline enforcementSource, p.proven c enforcementSource,
  .deny (c.deathObservation.seen c.review.asOf "Tod des Schenkers bei der Prüfung seines persönlichen Verlangens" [enforcementSource])]

structure AuthorityReview where
  reference : ChargeRef
  testedAt : Moment
  authority : String
  isCompetentAuthorityForThisCharge : Evidence := .unknown
  performanceIsInPublicInterest : Evidence := .unknown
  deriving Repr

def AuthorityReview.conditions (a : AuthorityReview) (c : ChargeCase) : Guard :=
  if a.reference != c.terms.ref || !sameTime a.testedAt c.review.asOf then
    fact authoritySource "Behördenzuständigkeit, öffentlicher Zweck und Zeitpunkt dieser Auflage" .unknown
  else .all [
    c.deathObservation.seen c.review.asOf "Tod des bezeichneten Schenkers" [authoritySource],
    compareEvents c.deathObservation (.occurred c.review.asOf)
      (fun death tested => death.noLaterThan tested && !tested.noLaterThan death)
      authoritySource "Behördliches Verlangen wird für die Zeit nach dem Tod des Schenkers geprüft",
    .check "Die anfragende Behörde ist konkret bezeichnet" (!a.authority.isEmpty),
    fact authoritySource "Genau diese Behörde ist für den Vollzug der bezeichneten Auflage in diesem Fall zuständig"
      a.isCompetentAuthorityForThisCharge,
    fact authoritySource "Vollziehung der genau bezeichneten Auflage in diesem Umfang liegt im öffentlichen Interesse"
      a.performanceIsInPublicInterest]

def ChargeCase.authorityMayDemand (c : ChargeCase) (p : DonorPerformance) (a : AuthorityReview) : Guard := .all [
  c.baseline authoritySource, p.proven c authoritySource, a.conditions c]

structure ExecutionValuationLink where
  reference : ChargeRef
  defect : DefectRef
  executionRecord : String
  performanceStateAt : Observation
  assessmentIssued : Observation
  valuesAndDefectApplyToThisExecution : Evidence := .unknown
  deriving Repr

structure Valuation where
  reference : ChargeRef
  defect : DefectRef
  observedAt : Observation
  actualGiftCents : Nat
  giftCentsWithoutThisDefect : Nat
  measuredAtLegallyRelevantDateAndComparableBasis : Evidence := .unknown
  differenceAttributableToThisDefect : Evidence := .unknown
  forExecution : Option ExecutionValuationLink := none
  deriving Repr

def Valuation.applies (v : Valuation) (d : DefectFile) (c : ChargeCase) (source : String) : Guard :=
  if v.reference != c.terms.ref || v.defect != d.ref then
    fact source "Bewertung genau der bezeichneten Zuwendung, der Auflage und des Mangels" .unknown
  else atSameTime v.observedAt d.materialAt source "Mangel und Wertverlust sind zum selben rechtlich maßgeblichen Stichtag zu bewerten"
    (.all [d.qualifies c.review source,
      v.observedAt.seen c.review.asOf "Die konkrete Zuwendung ist in Eurocent bewertet" [source],
      fact source "Rechtlich vergleichbare Wertansätze derselben Zuwendung zum maßgeblichen Stichtag"
        v.measuredAtLegallyRelevantDateAndComparableBasis,
      fact source "Die Wertdifferenz ist genau diesem Mangel zugeordnet" v.differenceAttributableToThisDefect])

inductive ExpenseKind where
  | requiredToPerform | causedByPerformance
  deriving BEq, Repr

structure ExpenseReview where
  reference : ChargeRef
  kind : ExpenseKind
  measuredAt : Observation
  euroCents : Nat
  measuredAndAttributedToThisScope : Evidence := .unknown
  executionRecord : String := ""
  deriving Repr

def ExpenseReview.applies (e : ExpenseReview) (c : ChargeCase) (kind : ExpenseKind)
    (source : String) (execution := "") : Guard :=
  if e.reference != c.terms.ref || e.kind != kind || (kind == .causedByPerformance && e.executionRecord != execution) then
    fact source "Aufwendungen sind hinsichtlich Art, Vollzug und Umfang der bezeichneten Auflage zuzuordnen" .unknown
  else .all [
    e.measuredAt.seen c.review.asOf
      (if kind == .requiredToPerform then "Rechtlich erforderliche Aufwendungen sind in Eurocent bewertet"
       else "Durch Vollziehung verursachte Aufwendungen sind in Eurocent festgestellt") [source],
    fact source "Aufwendungen sind genau diesem Umfang der Auflage und der bezeichneten Rechtsfrage rechtlich zugeordnet"
      e.measuredAndAttributedToThisScope]

/-- Difference between the actual deficit and the independently established
    deficit that would have existed without this same defect. -/
def attributableGap (expenses actualValue valueWithoutDefect : Nat) : Nat :=
  (expenses - actualValue) - (expenses - valueWithoutDefect)

theorem deficitCannotExceedUncoveredExpenses (expenses actualValue valueWithoutDefect : Nat) :
    attributableGap expenses actualValue valueWithoutDefect ≤ expenses - actualValue :=
  Nat.sub_le ..

theorem theCounterfactualUnrelatedShortfallStaysOutsideTheDefectAmount
    (expenses actualValue valueWithoutDefect : Nat)
    (actualBelowCounterfactual : actualValue ≤ valueWithoutDefect)
    (counterfactualBelowExpenses : valueWithoutDefect ≤ expenses) :
    attributableGap expenses actualValue valueWithoutDefect = valueWithoutDefect - actualValue := by
  unfold attributableGap
  omega

structure Shortfall where
  defect : DefectFile
  valuation : Valuation
  expense : ExpenseReview
  deriving Repr

def Shortfall.attributable (f : Shortfall) : Nat :=
  attributableGap f.expense.euroCents f.valuation.actualGiftCents f.valuation.giftCentsWithoutThisDefect

def Shortfall.proven (f : Shortfall) (c : ChargeCase) (kind : ExpenseKind)
    (source : String) (execution := "") : Guard :=
  let financialFacts := Guard.all [f.valuation.applies f.defect c source, f.expense.applies c kind source execution]
  if financialFacts.established then .all [financialFacts,
    .check s!"Mangelbedingter Teil des Fehlbetrags beträgt {f.attributable} Cent" (0 < f.attributable)]
  else financialFacts

structure Outstanding where
  reference : ChargeRef
  testedAt : Moment
  theSpecifiedPerformanceIsOutstanding : Evidence := .unknown
  deriving Repr

def Outstanding.applies (x : Outstanding) (c : ChargeCase) : Guard :=
  if x.reference != c.terms.ref || !sameTime x.testedAt c.review.asOf then
    fact refusalSource "Offener Vollzug gerade des geprüften Auflagenumfangs" .unknown
  else fact refusalSource "Die verlangte Auflage ist im beurteilten Umfang noch nicht vollzogen" x.theSpecifiedPerformanceIsOutstanding

structure SettlementReview where
  reference : ChargeRef
  defect : DefectRef
  through : Moment
  totalLegallyCreditedToThisDeficitCents : Nat
  complete : Evidence := .unknown
  deriving Repr

def SettlementReview.applies (s : SettlementReview) (f : Shortfall) (c : ChargeCase) : Guard :=
  if s.reference != c.terms.ref || s.defect != f.defect.ref || !sameTime s.through c.review.asOf then
    fact refusalSource "Bestand und zeitliche Zuordnung von Ausgleich gerade dieses Fehlbetrags" .unknown
  else match s.complete with
  | .yes => fact refusalSource s!"Vollständig geprüfter Ausgleich für diesen Fehlbetrag beträgt {s.totalLegallyCreditedToThisDeficitCents} Cent" .yes
  | .disputed => fact refusalSource "Vollständige Erhebung des anrechenbaren Ausgleichs ist streitig" .disputed
  | _ => fact refusalSource "Anrechenbarer Ausgleich für genau diesen Fehlbetrag ist vollständig zu erheben" .unknown

def ChargeCase.mayRefuse (c : ChargeCase) (f : Shortfall) (outstanding : Outstanding)
    (settlement : SettlementReview) : Guard :=
  let reconciled := Guard.all [f.proven c .requiredToPerform refusalSource, settlement.applies f c]
  .all [c.baseline refusalSource, outstanding.applies c,
    if reconciled.established then .all [reconciled,
      .check "Der auf den Mangel zurückgeführte Fehlbetrag ist noch nicht vollständig ausgeglichen"
        (settlement.totalLegallyCreditedToThisDeficitCents < f.attributable)]
    else reconciled]

structure Execution where
  reference : ChargeRef
  id : String
  byPerson : String
  effected : Observation
  theSpecifiedPerformanceWasCompleted : Evidence := .unknown
  deriving Repr

def Execution.proven (x : Execution) (c : ChargeCase) : Guard :=
  if x.reference != c.terms.ref then fact reimbursementSource "Tatsächlicher Vollzug gerade dieser Auflage" .unknown
  else .all [
    .check "Der tatsächliche Auflagenvollzug durch den bezeichneten Beschenkten ist identifiziert"
      (!x.id.isEmpty && x.byPerson == c.review.ref.donee),
    x.effected.seen c.review.asOf "Der Beschenkte hat die Auflage vollzogen" [reimbursementSource],
    fact reimbursementSource "Tatsächliche Vollziehung deckt diesen beurteilten Auflagenumfang" x.theSpecifiedPerformanceWasCompleted]

structure AwarenessAtExecution where
  executionId : String
  defect : DefectRef
  assessedAt : Observation
  knewTheSpecificDefect : Evidence := .unknown
  deriving Repr

def AwarenessAtExecution.withoutKnowledge (k : AwarenessAtExecution) (x : Execution)
    (f : Shortfall) : Guard :=
  if k.executionId != x.id || k.defect != f.defect.ref then
    fact reimbursementSource "Kenntnisbeleg muss gerade diesen Vollzug und diesen Mangel betreffen" .unknown
  else atSameTime k.assessedAt x.effected reimbursementSource "Kenntnis im Moment des Auflagenvollzugs"
    (.deny (fact reimbursementSource "Der Beschenkte kannte genau diesen Mangel beim Vollzug" k.knewTheSpecificDefect))

def ExecutionValuationLink.applies (link : ExecutionValuationLink) (f : Shortfall)
    (x : Execution) (c : ChargeCase) : Guard :=
  if link.reference != c.terms.ref || link.defect != f.defect.ref || link.executionRecord != x.id then
    fact reimbursementSource "Bewertungsbeleg zu genau diesem tatsächlich vollzogenen Auflagenumfang" .unknown
  else atSameTime link.performanceStateAt x.effected reimbursementSource "Bewerteter Sachzustand bei genau diesem Vollzug"
    (.all [link.assessmentIssued.seen c.review.asOf "Der auf diesen Sachzustand bezogene Bewertungsbeleg liegt vor" [reimbursementSource],
      compareEvents x.effected link.assessmentIssued Moment.noLaterThan reimbursementSource
        "Die gesonderte Zuordnung wurde beim oder nach dem geprüften Vollzug festgestellt",
      fact reimbursementSource "Mangel und Wertansätze beziehen sich rechtlich auf den Sachzustand bei diesem Vollzug"
        link.valuesAndDefectApplyToThisExecution])

def Shortfall.bindsExecution (f : Shortfall) (x : Execution) (c : ChargeCase) : Guard :=
  match f.valuation.forExecution with
  | some review => review.applies f x c
  | none => atSameTime f.defect.materialAt x.effected reimbursementSource
      "Mangel und Wertansatz sind für den Sachzustand beim Vollzug zu belegen" .top

def ChargeCase.reimbursement (c : ChargeCase) (f : Shortfall) (x : Execution) (k : AwarenessAtExecution) : Guard :=
  .all [c.baseline reimbursementSource, x.proven c, k.withoutKnowledge x f, f.bindsExecution x c,
    f.proven c .causedByPerformance reimbursementSource x.id]

private def branch (id text : String) (c : ChargeCase) (source : String) (g : Guard) : Branch String :=
  ⟨"charged-gift-" ++ id,[source],c.review.ref.transaction ++ " · " ++ c.terms.ref.charge ++ " · " ++ c.terms.ref.claimedScope,
    text,g,if g.established then c.review.asOf.tick? else none⟩

def donorRule (c : ChargeCase) (p : DonorPerformance) : Branch String :=
  branch "donor-may-demand-performance" "Der Schenker kann im bezeichneten Umfang die Vollziehung der Auflage verlangen."
    c enforcementSource (c.donorMayDemand p)

def authorityRule (c : ChargeCase) (p : DonorPerformance) (a : AuthorityReview) : Branch String :=
  branch "competent-authority-may-demand-performance"
    s!"Die zuständige Behörde {a.authority} kann nach dem Tod des Schenkers die Vollziehung der Auflage verlangen."
    c authoritySource (c.authorityMayDemand p a)

def refusalRule (c : ChargeCase) (f : Shortfall) (x : Outstanding) (s : SettlementReview) : Branch String :=
  branch "donee-may-refuse-until-settlement"
    s!"Der Beschenkte darf bis zum Ausgleich der verbleibenden mängelbedingten {f.attributable - s.totalLegallyCreditedToThisDeficitCents} Cent den bezeichneten Vollzug verweigern."
    c refusalSource (c.mayRefuse f x s)

def reimbursementRule (c : ChargeCase) (f : Shortfall) (x : Execution) (k : AwarenessAtExecution) : Branch String :=
  branch "donee-incurred-covered-excess-expenses"
    s!"Der Beschenkte kann für die Vollziehung im mängelbedingten Umfang von {f.attributable} Cent Ersatz vom Schenker verlangen."
    c reimbursementSource (c.reimbursement f x k)

namespace Examples

open GiftDefectLiability.Examples (day review freelyGiven legal physical)

def key : ChargeRef := ⟨review.ref,"Gerät öffentlich zugänglich machen","Wartungsaufwand für das bezeichnete Gerät"⟩
def charge : ChargeCase := ⟨review,freelyGiven,⟨key,.yes⟩,some ⟨review.ref,day 19,.absent⟩⟩
def performance : DonorPerformance := ⟨key,.occurred (day 8),.yes⟩
private def afterDeath : ChargeCase := {charge with donorStatus := some ⟨review.ref,day 19,.occurred (day 15)⟩}
private def futureDeath : ChargeCase := {charge with donorStatus := some ⟨review.ref,day 19,.occurred (day 20)⟩}
private def authority : AuthorityReview := ⟨key,day 19,"Kulturamt A",.yes,.yes⟩
private def outstanding : Outstanding := ⟨key,day 19,.yes⟩
private def noSettlement : SettlementReview := ⟨key,physical.ref,day 19,0,.yes⟩
private def unreviewedSettlement : SettlementReview :=
  { noSettlement with totalLegallyCreditedToThisDeficitCents := 50000, complete := .unknown }
private def valueOf (d : DefectFile) (actual withoutDefect : Nat) : Valuation :=
  ⟨key,d.ref,d.materialAt,actual,withoutDefect,.yes,.yes,none⟩
private def costToPerform : ExpenseReview := ⟨key,.requiredToPerform,.occurred (day 9),80000,.yes,""⟩
private def needed : Shortfall := ⟨physical,valueOf physical 42000 95000,costToPerform⟩
private def unverifiedValue : Valuation :=
  { valueOf physical 100000 120000 with measuredAtLegallyRelevantDateAndComparableBasis := .unknown }
private def executed : Execution := ⟨key,"Vollziehung F12",review.ref.donee,.occurred (day 12),.yes⟩
private def retroactiveAppraisal : ExecutionValuationLink :=
  ⟨key,physical.ref,executed.id,executed.effected,.occurred (day 14),.yes⟩
private def spent : Shortfall := ⟨physical,{valueOf physical 42000 95000 with forExecution := some retroactiveAppraisal},
  ⟨key,.causedByPerformance,.occurred (day 13),76000,.yes,executed.id⟩⟩
private def afterExecutionOnly : DefectFile := {physical with materialAt := .occurred (day 13)}
private def laterUnrelatedAssessment : Shortfall :=
  { spent with defect := afterExecutionOnly, valuation := valueOf afterExecutionOnly 42000 95000 }
private def unfamiliar : AwarenessAtExecution := ⟨executed.id,physical.ref,.occurred (day 12),.no⟩
private def titleExpense : Shortfall := { needed with defect := legal, valuation := valueOf legal 42000 69000 }
private def openGuard (g : Guard) : Bool := !g.established && !g.established false

set_option maxHeartbeats 8500000
set_option maxRecDepth 8192

theorem actualDonorPerformanceAndAuthoritiesWithPublicInterestAreSeparate :
    (donorRule charge performance).supported = true ∧
    (donorRule charge {performance with effected := .absent}).guard.established false = true ∧
    (donorRule afterDeath performance).guard.established false = true ∧
    (authorityRule afterDeath performance authority).supported = true ∧
    openGuard (authorityRule afterDeath performance {authority with isCompetentAuthorityForThisCharge := .unknown}).guard = true ∧
    (authorityRule futureDeath performance authority).guard.established false = true ∧
    (authorityRule afterDeath performance {authority with performanceIsInPublicInterest := .no}).guard.established false = true ∧
    (authorityRule afterDeath {performance with legallySufficientDonorPerformanceForThisScope := .no} authority).guard.established false = true := by decide

theorem defectShortfallRemainsScopedAndEndsWhenSettled :
    (refusalRule charge needed outstanding noSettlement).supported = true ∧
    needed.attributable = 38000 ∧
    (refusalRule charge needed outstanding {noSettlement with totalLegallyCreditedToThisDeficitCents := 37999}).supported = true ∧
    (refusalRule charge needed outstanding {noSettlement with totalLegallyCreditedToThisDeficitCents := 38000}).guard.established false = true ∧
    openGuard (refusalRule charge needed outstanding unreviewedSettlement).guard = true ∧
    openGuard (refusalRule charge needed outstanding {unreviewedSettlement with complete := .no}).guard = true ∧
    openGuard (refusalRule charge {needed with valuation := unverifiedValue} outstanding noSettlement).guard = true ∧
    (refusalRule charge titleExpense outstanding {noSettlement with defect := legal.ref}).supported = true ∧
    titleExpense.attributable = 27000 ∧
    (refusalRule charge {needed with valuation := valueOf physical 100000 120000} outstanding noSettlement).guard.established false = true := by decide

theorem reimbursementUsesActualExpensesAndKnowledgeWhenTheDoneePerformed :
    (reimbursementRule charge spent executed unfamiliar).supported = true ∧
    spent.attributable = 34000 ∧
    (reimbursementRule charge spent executed {unfamiliar with knewTheSpecificDefect := .yes}).guard.established false = true ∧
    openGuard (reimbursementRule charge spent executed {unfamiliar with knewTheSpecificDefect := .unknown}).guard = true ∧
    openGuard (reimbursementRule charge spent executed {unfamiliar with assessedAt := .occurred (day 13)}).guard = true ∧
    openGuard (reimbursementRule charge laterUnrelatedAssessment executed unfamiliar).guard = true ∧
    openGuard (reimbursementRule charge needed executed unfamiliar).guard = true ∧
    openGuard (reimbursementRule charge
      {spent with expense := {spent.expense with executionRecord := "Fremder Vollzug"}} executed unfamiliar).guard = true := by decide

private def demo (id description : String) (findings : List (Branch String)) : PackageCase :=
  ⟨"SA-" ++ id,description,findings,review.asOf.tick?,[],
    ["Die rechtlich bestimmten Beträge werden in Eurocent verglichen. Rechtsgrundlage und Auslegung bleiben in der für diesen Fall bezeichneten Auflagenprüfung."]⟩

def cases : List PackageCase := [
  demo "SCHENKER-LEISTET" "Der Schenker hat in dem für diesen Auflagenumfang rechtlich ausreichenden Umfang geleistet."
    [donorRule charge performance],
  demo "VOR-EIGENER-LEISTUNG" "Die verlangte Auflage liegt vor. Die eigene Leistung des Schenkers ist ausdrücklich ausgeschlossen."
    [donorRule charge {performance with effected := .absent}],
  demo "BEHOERDE-NACH-TOD" "Der Schenker hat geleistet und ist gestorben. Die konkret zuständige Behörde prüft eine Auflage im öffentlichen Interesse."
    [authorityRule afterDeath performance authority, donorRule afterDeath performance],
  demo "BEHOERDE-VOR-TOD" "Der Aktenzeitpunkt liegt vor dem bezeichneten Todesereignis."
    [authorityRule futureDeath performance authority],
  demo "BEHOERDE-ZUSTAENDIGKEIT-OFFEN" "Die zuständige Behörde ist für den rechtlich bezeichneten Aufgabenbereich des Vollzugs noch nicht belegt."
    [authorityRule afterDeath performance {authority with isCompetentAuthorityForThisCharge := .unknown}],
  demo "BEHOERDE-PRIVATZWECK" "Die Auflage dient nach Prüfung einem privaten Zweck ohne öffentliches Interesse."
    [authorityRule afterDeath performance {authority with performanceIsInPublicInterest := .no}],
  demo "SACHMANGEL-FEHLBETRAG" "Die mangelhafte Zuwendung deckt 420 Euro von 800 Euro notwendigen Aufwendungen. Der vollständig geprüfte Ausgleich beträgt null Euro."
    [refusalRule charge needed outstanding noSettlement],
  demo "AUSGLEICH-BIS-AUF-EINEN-CENT" "Von 380 Euro mängelbedingtem Fehlbetrag bleibt nach geprüftem Ausgleich genau ein Cent."
    [refusalRule charge needed outstanding {noSettlement with totalLegallyCreditedToThisDeficitCents := 37999}],
  demo "MANGEL-FEHLBETRAG-AUSGEGLICHEN" "Der mängelbedingte Fehlbetrag ist genau ausgeglichen."
    [refusalRule charge needed outstanding {noSettlement with totalLegallyCreditedToThisDeficitCents := 38000}],
  demo "AUSGLEICH-OFFEN" "500 Euro stehen in der Akte. Die rechtlich anrechenbare Deckung des festgestellten Fehlbetrags ist noch zu ermitteln."
    [refusalRule charge needed outstanding unreviewedSettlement],
  demo "AUSGLEICHSERHEBUNG-NACHWEISLICH-UNVOLLSTAENDIG" "Die Akte bestätigt, dass die Erhebung zu anrechenbaren Deckungsleistungen unvollständig ist."
    [refusalRule charge needed outstanding {unreviewedSettlement with complete := .no}],
  demo "RECHTSMANGEL-MIT-BESTEHENDER-DECKUNGSLUECKE" "Der Rechtsmangel senkt den Wert von 690 auf 420 Euro. Für die Vollziehung sind 800 Euro erforderlich."
    [refusalRule charge titleExpense outstanding {noSettlement with defect := legal.ref}],
  demo "KEIN-FEHLBETRAG" "Der festgestellte Gegenstandsmangel senkt den Wert, der die erforderlichen Aufwendungen weiterhin vollständig deckt."
    [refusalRule charge {needed with valuation := valueOf physical 100000 120000} outstanding noSettlement],
  demo "AUFWENDUNGEN-OHNE-KENNTNIS" "Der Beschenkte vollzog in Unkenntnis. Ein später erstelltes Gutachten bewertet den Sachzustand beim Vollzug. Die durch den Vollzug entstandenen Aufwendungen betragen 760 Euro."
    [reimbursementRule charge spent executed unfamiliar],
  demo "SPAETERER-MANGELBEFUND-OHNE-VOLLZUGSBEZUG" "Der Mangel und die Werte sind erst für einen späteren Sachzustand festgestellt. Die Zuordnung zum Vollzug ist offen."
    [reimbursementRule charge laterUnrelatedAssessment executed unfamiliar],
  demo "VOLLZUG-MIT-KENNTNIS" "Beim Vollzug kannte der Beschenkte den konkreten Mangel."
    [reimbursementRule charge spent executed {unfamiliar with knewTheSpecificDefect := .yes}],
  demo "KENNTNIS-ZUM-VOLLZUG-OFFEN" "Der Kenntnisbeleg betrifft nur den Folgetag. Der Kenntnisstand im Moment des Vollzugs ist offen."
    [reimbursementRule charge spent executed {unfamiliar with assessedAt := .occurred (day 13)}],
  demo "ERFORDERLICHE-AUFWENDUNGEN-ALLEIN" "Die Akte beziffert die nötigen Kosten. Welche durch den tatsächlichen Vollzug entstanden sind, ist offen."
    [reimbursementRule charge needed executed unfamiliar]
]

end Examples

def package : Package := ⟨"gifts-with-obligations","Schenkung unter Auflage nach §§ 525 und 526 BGB",Examples.cases⟩

end GermanLegalLean.BGB.GiftsWithObligations
