import GermanLegalLean.Statutes.StGB.Mitigation

namespace GermanLegalLean.StGB.Bribery

open BGB (Branch Package PackageCase)
open Mitigation (Range)

abbrev takeServiceSource := "stgb.331.1.1.official-takes-for-service"
abbrev takeJudgeSource := "stgb.331.2.1.judge-takes-for-judicial-act"
abbrev takeApprovalSource := "stgb.331.3.1.approval-excludes-punishment"
abbrev bribeOfficialSource := "stgb.332.1.1.official-takes-for-breach"
abbrev bribeOfficialMinorSource := "stgb.332.1.2.minor-case"
abbrev bribeJudgeSource := "stgb.332.2.1.judge-takes-for-breach"
abbrev bribeJudgeMinorSource := "stgb.332.2.2.minor-case"
abbrev readinessSource := "stgb.332.3.1.future-act-readiness"
abbrev readyBreachSource := "stgb.332.3.1.1.ready-to-breach-duty"
abbrev readyInfluenceSource := "stgb.332.3.1.2.ready-to-be-influenced"
abbrev giveServiceSource := "stgb.333.1.1.giving-for-service"
abbrev giveJudgeSource := "stgb.333.2.1.giving-to-judge"
abbrev giveApprovalSource := "stgb.333.3.1.approval-excludes-punishment"
abbrev briberyOfficialSource := "stgb.334.1.1.giving-for-breach"
abbrev briberyOfficialMinorSource := "stgb.334.1.2.minor-case"
abbrev briberyJudgeSource := "stgb.334.2.1.giving-to-judge-for-breach"
abbrev briberyJudgePastSource := "stgb.334.2.1.1.past-judicial-act"
abbrev briberyJudgeFutureSource := "stgb.334.2.1.2.future-judicial-act"
abbrev attemptToInduceSource := "stgb.334.3.1.future-act-attempt-to-induce"
abbrev inducedBreachSource := "stgb.334.3.1.1.induce-breach-of-duty"
abbrev inducedInfluenceSource := "stgb.334.3.1.2.induce-influence"
abbrev severeSource := "stgb.335.1.1.especially-severe-cases"
abbrev severeOfficialSource := "stgb.335.1.1.1.one-to-ten-years"
abbrev severeJudgeSource := "stgb.335.1.1.2.at-least-two-years"
abbrev ruleSource := "stgb.335.2.1.rule-examples"
abbrev largeSource := "stgb.335.2.1.1.large-scale-benefit"
abbrev continuedSource := "stgb.335.2.1.2.continued-acceptance"
abbrev commercialSource := "stgb.335.2.1.3.commercial-or-band"

def serviceRange : Range := { maxMonths := 36, fineMaxRates := some 360 }
def judgeServiceRange : Range := { maxMonths := 60, fineMaxRates := some 360 }
def breachRange : Range := { minMonths := 6, maxMonths := 60 }
def breachMinorRange : Range := { maxMonths := 36, fineMaxRates := some 360 }
def judgeBreachRange : Range := { minMonths := 12, maxMonths := 120 }
def judgeBreachMinorRange : Range := { minMonths := 6, maxMonths := 60 }
def giverBreachRange : Range := { minMonths := 3, maxMonths := 60 }
def giverBreachMinorRange : Range := { maxMonths := 24, fineMaxRates := some 360 }
def giverJudgePastRange : Range := { minMonths := 3, maxMonths := 60 }
def giverJudgeFutureRange : Range := { minMonths := 6, maxMonths := 60 }
def severeRange : Range := { minMonths := 12, maxMonths := 120 }
def severeJudgeRange : Range := { minMonths := 24 }

/-- Amtsträger- und Richtereigenschaft, Unrechtsvereinbarung und Genehmigung sind Eingaben (Status nach § 11 wird nicht hergeleitet).
    Bei Nehmern beschreiben `official`, `judge` den Täter, bei Gebern den Empfänger. -/
structure Dealing where
  actor : String
  intent : Evidence := .yes
  /-- §§ 331, 332: Fordern, Sichversprechenlassen oder Annehmen. -/
  takes : Evidence := .no
  /-- §§ 333, 334: Anbieten, Versprechen oder Gewähren. -/
  gives : Evidence := .no
  /-- Amtsträger, Europäischer Amtsträger oder für den öffentlichen Dienst besonders Verpflichteter. -/
  official : Evidence := .no
  /-- Soldat der Bundeswehr (nur als Empfänger nach §§ 333, 334). -/
  soldier : Evidence := .no
  /-- Richter, Mitglied eines Gerichts der Europäischen Union oder Schiedsrichter. -/
  judge : Evidence := .no
  /-- Vorteil für sich oder einen Dritten. -/
  benefit : Evidence := .yes
  /-- Der Vorteil gilt der Dienstausübung allgemein (§§ 331 Abs. 1, 333 Abs. 1). -/
  forService : Evidence := .no
  /-- Unrechtsvereinbarung: Vorteil als Gegenleistung für eine bestimmte Handlung. -/
  exchange : Evidence := .no
  /-- Diensthandlung (Abs. 1) beziehungsweise richterliche Handlung (Abs. 2). -/
  act : Evidence := .no
  judicialAct : Evidence := .no
  future : Evidence := .no
  /-- Die Handlung verletzt (oder würde) die Dienstpflichten. -/
  breach : Evidence := .no
  /-- § 332 Abs. 3: Bereitschaft zur Pflichtverletzung beziehungsweise zur Beeinflussung des Ermessens. -/
  readyToBreach : Evidence := .no
  discretion : Evidence := .no
  readyToBeInfluenced : Evidence := .no
  /-- § 334 Abs. 3: Versuch, den anderen zur Pflichtverletzung beziehungsweise Ermessensbeeinflussung zu bestimmen. -/
  triesToInduceBreach : Evidence := .no
  triesToInfluence : Evidence := .no
  /-- §§ 331 Abs. 3, 333 Abs. 3. -/
  demanded : Evidence := .no
  authorizedBefore : Evidence := .no
  reportedPromptly : Evidence := .no
  authorizedAfter : Evidence := .no
  /-- Minder schwerer Fall (§ 332 Abs. 1 Satz 2, Abs. 2 Satz 2, § 334 Abs. 1 Satz 2). -/
  minor : Evidence := .no
  /-- § 335 Abs. 2. -/
  largeScale : Evidence := .no
  continuedAcceptance : Evidence := .no
  commercial : Evidence := .no
  band : Evidence := .no
  ruleRebutted : Evidence := .no
  deriving Repr

def Dealing.benefitFact (d : Dealing) (s : String) : Guard := .fact "Vorteil für sich oder einen Dritten" d.benefit [s]

def Dealing.taker (d : Dealing) (s : String) (status : Guard) : Guard := .all [
  .fact "Vorsatz" d.intent [s], .fact "Fordern, Sichversprechenlassen oder Annehmen" d.takes [s], status, d.benefitFact s]

def Dealing.giver (d : Dealing) (s : String) (status : Guard) : Guard := .all [
  .fact "Vorsatz" d.intent [s], .fact "Anbieten, Versprechen oder Gewähren" d.gives [s], status, d.benefitFact s]

def Dealing.officialStatus (d : Dealing) (s : String) : Guard :=
  .fact "Amtsträger, Europäischer Amtsträger oder besonders Verpflichteter" d.official [s]

def Dealing.recipientStatus (d : Dealing) (s : String) : Guard := .any [
  .fact "Amtsträger, Europäischer Amtsträger oder besonders Verpflichteter" d.official [s],
  .fact "Soldat der Bundeswehr" d.soldier [s]]

def Dealing.judgeStatus (d : Dealing) (s : String) : Guard :=
  .fact "Richter, EU-Gerichtsmitglied oder Schiedsrichter" d.judge [s]

/-- Genehmigung der Annahme vor der Tat oder auf unverzügliche Anzeige. -/
def Dealing.approval (d : Dealing) (s : String) : Guard := .any [
  .fact "Die zuständige Behörde hat die Annahme vorher genehmigt" d.authorizedBefore [s],
  .all [.fact "Unverzügliche Anzeige bei der Behörde" d.reportedPromptly [s],
        .fact "Die Behörde genehmigt die Annahme" d.authorizedAfter [s]]]

/-- § 331 Abs. 3 gilt nur für einen nicht geforderten Vorteil. -/
def Dealing.approval331 (d : Dealing) : Guard := .all [
  .deny (.fact "Der Vorteil wurde vom Täter gefordert" d.demanded [takeApprovalSource]), d.approval takeApprovalSource]

def Dealing.approval333 (d : Dealing) : Guard := d.approval giveApprovalSource

def Dealing.serviceTake (d : Dealing) : Guard := .all [
  d.taker takeServiceSource (d.officialStatus takeServiceSource),
  .fact "Vorteil für die Dienstausübung" d.forService [takeServiceSource]]

def Dealing.abs331_1 (d : Dealing) : Guard := .all [d.serviceTake, .deny d.approval331]
def Dealing.approved331 (d : Dealing) : Guard := .all [d.serviceTake, d.approval331]

def Dealing.judgeTake (d : Dealing) : Guard := .all [
  d.taker takeJudgeSource (d.judgeStatus takeJudgeSource),
  .fact "Vorteil als Gegenleistung für eine richterliche Handlung" d.exchange [takeJudgeSource],
  .fact "Richterliche Handlung" d.judicialAct [takeJudgeSource]]

/-- Pflichtverletzung, bei künftiger Handlung auch schon die gezeigte Bereitschaft (§ 332 Abs. 3). -/
def Dealing.takerBreach (d : Dealing) : Guard := .any [
  .fact "Pflichtverletzung durch die Handlung" d.breach [bribeOfficialSource],
  .all [.fact "Gegenleistung für eine künftige Handlung" d.future [readinessSource],
        .any [.fact "Bereitschaft zur Pflichtverletzung (Nr. 1)" d.readyToBreach [readyBreachSource],
              .all [.fact "Die Handlung steht im Ermessen" d.discretion [readyInfluenceSource],
                    .fact "Bereitschaft, sich im Ermessen beeinflussen zu lassen (Nr. 2)" d.readyToBeInfluenced [readyInfluenceSource]]]]]

def Dealing.bribedOfficial (d : Dealing) : Guard := .all [
  d.taker bribeOfficialSource (d.officialStatus bribeOfficialSource),
  .fact "Vorteil als Gegenleistung für eine Diensthandlung" d.exchange [bribeOfficialSource],
  .fact "Diensthandlung" d.act [bribeOfficialSource], d.takerBreach]

def Dealing.bribedJudge (d : Dealing) : Guard := .all [
  d.taker bribeJudgeSource (d.judgeStatus bribeJudgeSource),
  .fact "Vorteil als Gegenleistung für eine richterliche Handlung" d.exchange [bribeJudgeSource],
  .fact "Richterliche Handlung" d.judicialAct [bribeJudgeSource], d.takerBreach]

def Dealing.minorFact (d : Dealing) (s : String) : Guard := .fact "Minder schwerer Fall" d.minor [s]

def Dealing.abs332_1 (d : Dealing) : Guard := .all [d.bribedOfficial, .deny (d.minorFact bribeOfficialMinorSource)]
def Dealing.abs332_1Minor (d : Dealing) : Guard := .all [d.bribedOfficial, d.minorFact bribeOfficialMinorSource]
def Dealing.abs332_2 (d : Dealing) : Guard := .all [d.bribedJudge, .deny (d.minorFact bribeJudgeMinorSource)]
def Dealing.abs332_2Minor (d : Dealing) : Guard := .all [d.bribedJudge, d.minorFact bribeJudgeMinorSource]

def Dealing.serviceGive (d : Dealing) : Guard := .all [
  d.giver giveServiceSource (d.recipientStatus giveServiceSource),
  .fact "Vorteil für die Dienstausübung" d.forService [giveServiceSource]]

def Dealing.abs333_1 (d : Dealing) : Guard := .all [d.serviceGive, .deny d.approval333]
def Dealing.approved333 (d : Dealing) : Guard := .all [d.serviceGive, d.approval333]

def Dealing.judgeGive (d : Dealing) : Guard := .all [
  d.giver giveJudgeSource (d.judgeStatus giveJudgeSource),
  .fact "Vorteil als Gegenleistung für eine richterliche Handlung" d.exchange [giveJudgeSource],
  .fact "Richterliche Handlung" d.judicialAct [giveJudgeSource]]

/-- Pflichtverletzung des Empfängers, bei künftiger Handlung schon der Versuch, ihn dazu zu bestimmen (§ 334 Abs. 3). -/
def Dealing.giverBreach (d : Dealing) : Guard := .any [
  .fact "Pflichtverletzung durch die Handlung" d.breach [briberyOfficialSource],
  .all [.fact "Gegenleistung für eine künftige Handlung" d.future [attemptToInduceSource],
        .any [.fact "Versuch, zur Pflichtverletzung zu bestimmen (Nr. 1)" d.triesToInduceBreach [inducedBreachSource],
              .all [.fact "Die Handlung steht im Ermessen" d.discretion [inducedInfluenceSource],
                    .fact "Versuch, zur Ermessensbeeinflussung zu bestimmen (Nr. 2)" d.triesToInfluence [inducedInfluenceSource]]]]]

def Dealing.briberyOfficial (d : Dealing) : Guard := .all [
  d.giver briberyOfficialSource (d.recipientStatus briberyOfficialSource),
  .fact "Vorteil als Gegenleistung für eine Diensthandlung" d.exchange [briberyOfficialSource],
  .fact "Diensthandlung" d.act [briberyOfficialSource], d.giverBreach]

def Dealing.abs334_1 (d : Dealing) : Guard := .all [d.briberyOfficial, .deny (d.minorFact briberyOfficialMinorSource)]
def Dealing.abs334_1Minor (d : Dealing) : Guard := .all [d.briberyOfficial, d.minorFact briberyOfficialMinorSource]

def Dealing.briberyJudge (d : Dealing) : Guard := .all [
  d.giver briberyJudgeSource (d.judgeStatus briberyJudgeSource),
  .fact "Vorteil als Gegenleistung für eine richterliche Handlung" d.exchange [briberyJudgeSource],
  .fact "Richterliche Handlung" d.judicialAct [briberyJudgeSource], d.giverBreach]

def Dealing.abs334_2Past (d : Dealing) : Guard := .all [
  d.briberyJudge, .deny (.fact "Künftige Handlung" d.future [briberyJudgePastSource])]
def Dealing.abs334_2Future (d : Dealing) : Guard := .all [
  d.briberyJudge, .fact "Künftige Handlung" d.future [briberyJudgeFutureSource]]

/-- § 335 Abs. 2: Regelbeispiele. -/
def Dealing.ruleExample (d : Dealing) : Guard := .any [
  .fact "Vorteil großen Ausmaßes" d.largeScale [largeSource],
  .fact "Fortgesetztes Annehmen eines für eine künftige Diensthandlung geforderten Vorteils" d.continuedAcceptance [continuedSource],
  .fact "Gewerbsmäßiges Handeln" d.commercial [commercialSource],
  .fact "Mitglied einer Bande zur fortgesetzten Begehung" d.band [commercialSource]]

def Dealing.regel (d : Dealing) : Guard := .all [
  d.ruleExample, .deny (.fact "Die Regelwirkung ist widerlegt" d.ruleRebutted [ruleSource])]

/-- Nr. 1: § 332 Abs. 1 Satz 1 und § 334 Abs. 1 Satz 1, Abs. 2, jeweils auch mit Abs. 3. -/
def Dealing.severeOfficial (d : Dealing) : Guard := .all [
  .any [d.abs332_1, d.abs334_1, d.briberyJudge], d.regel]

/-- Nr. 2: § 332 Abs. 2, auch mit Abs. 3. -/
def Dealing.severeJudge (d : Dealing) : Guard := .all [d.abs332_2, d.regel]

def Dealing.findings (d : Dealing) : List (Branch String) :=
  [⟨"stgb-331-1-service", [takeServiceSource, takeApprovalSource], d.actor,
     s!"Vorteilsannahme: {serviceRange.text}", d.abs331_1, none⟩,
   ⟨"stgb-331-2-judge", [takeJudgeSource], d.actor, s!"Vorteilsannahme durch Richter: {judgeServiceRange.text}", d.judgeTake, none⟩,
   ⟨"stgb-331-3-approved", [takeApprovalSource, takeServiceSource], d.actor,
     "Keine Strafbarkeit nach § 331 Abs. 1: Annahme genehmigt", d.approved331, none⟩,
   ⟨"stgb-332-1-official", [bribeOfficialSource, readinessSource, readyBreachSource, readyInfluenceSource], d.actor,
     s!"Bestechlichkeit: {breachRange.text}", d.abs332_1, none⟩,
   ⟨"stgb-332-1-minor", [bribeOfficialMinorSource, bribeOfficialSource, readinessSource, readyBreachSource, readyInfluenceSource], d.actor,
     s!"Bestechlichkeit, minder schwerer Fall: {breachMinorRange.text}", d.abs332_1Minor, none⟩,
   ⟨"stgb-332-2-judge", [bribeJudgeSource, readinessSource, readyBreachSource, readyInfluenceSource], d.actor,
     s!"Bestechlichkeit eines Richters: {judgeBreachRange.text}", d.abs332_2, none⟩,
   ⟨"stgb-332-2-minor", [bribeJudgeMinorSource, bribeJudgeSource, readinessSource, readyBreachSource, readyInfluenceSource], d.actor,
     s!"Bestechlichkeit eines Richters, minder schwerer Fall: {judgeBreachMinorRange.text}", d.abs332_2Minor, none⟩,
   ⟨"stgb-333-1-service", [giveServiceSource, giveApprovalSource], d.actor,
     s!"Vorteilsgewährung: {serviceRange.text}", d.abs333_1, none⟩,
   ⟨"stgb-333-2-judge", [giveJudgeSource], d.actor, s!"Vorteilsgewährung an Richter: {judgeServiceRange.text}", d.judgeGive, none⟩,
   ⟨"stgb-333-3-approved", [giveApprovalSource, giveServiceSource], d.actor,
     "Keine Strafbarkeit nach § 333 Abs. 1: Annahme genehmigt", d.approved333, none⟩,
   ⟨"stgb-334-1-official", [briberyOfficialSource, attemptToInduceSource, inducedBreachSource, inducedInfluenceSource], d.actor,
     s!"Bestechung: {giverBreachRange.text}", d.abs334_1, none⟩,
   ⟨"stgb-334-1-minor", [briberyOfficialMinorSource, briberyOfficialSource, attemptToInduceSource, inducedBreachSource, inducedInfluenceSource], d.actor,
     s!"Bestechung, minder schwerer Fall: {giverBreachMinorRange.text}", d.abs334_1Minor, none⟩,
   ⟨"stgb-334-2-judge-past", [briberyJudgeSource, briberyJudgePastSource, attemptToInduceSource, inducedBreachSource, inducedInfluenceSource], d.actor,
     s!"Bestechung eines Richters für eine vorgenommene Handlung: {giverJudgePastRange.text}", d.abs334_2Past, none⟩,
   ⟨"stgb-334-2-judge-future", [briberyJudgeSource, briberyJudgeFutureSource, attemptToInduceSource, inducedBreachSource, inducedInfluenceSource], d.actor,
     s!"Bestechung eines Richters für eine künftige Handlung: {giverJudgeFutureRange.text}", d.abs334_2Future, none⟩,
   ⟨"stgb-335-1-severe-official", [severeSource, severeOfficialSource, ruleSource, largeSource, continuedSource, commercialSource], d.actor,
     s!"Besonders schwerer Fall nach § 335 Abs. 1 Nr. 1: {severeRange.text}", d.severeOfficial, none⟩,
   ⟨"stgb-335-1-severe-judge", [severeSource, severeJudgeSource, ruleSource, largeSource, continuedSource, commercialSource], d.actor,
     s!"Besonders schwerer Fall nach § 335 Abs. 1 Nr. 2: {severeJudgeRange.text}", d.severeJudge, none⟩]

namespace Examples

def official : Dealing := { actor := "Amtsträger Berger", takes := .yes, official := .yes }
def judgeTaker : Dealing := { actor := "Richter Keller", takes := .yes, judge := .yes }
def giver : Dealing := { actor := "Unternehmer Lorenz", gives := .yes, official := .yes }
def judgeGiver : Dealing := { actor := "Unternehmer Lorenz", gives := .yes, judge := .yes }
def corrupt : Dealing := { official with exchange := .yes, act := .yes, breach := .yes }

theorem service_benefit_is_331_and_333_not_332_and_334 :
    ({ official with forService := .yes } : Dealing).abs331_1.established ∧
    ({ official with forService := .yes } : Dealing).abs332_1.established false ∧
    ({ giver with forService := .yes } : Dealing).abs333_1.established ∧
    ({ giver with forService := .yes } : Dealing).abs334_1.established false ∧
    ({ corrupt with forService := .yes } : Dealing).abs331_1.established ∧
    ({ corrupt with forService := .yes, breach := .no } : Dealing).abs332_1.established false ∧
    ({ official with forService := .yes, official := .no } : Dealing).abs331_1.established false ∧
    ({ official with forService := .yes, intent := .no } : Dealing).abs331_1.established false ∧
    serviceRange.maxMonths = 36 ∧ serviceRange.fineMaxRates = some 360 := by decide

theorem approval_excludes_331_and_333_but_not_for_demanded_benefits :
    ({ official with forService := .yes, authorizedBefore := .yes } : Dealing).abs331_1.established false ∧
    ({ official with forService := .yes, authorizedBefore := .yes } : Dealing).approved331.established ∧
    ({ official with forService := .yes, reportedPromptly := .yes, authorizedAfter := .yes } : Dealing).abs331_1.established false ∧
    ({ official with forService := .yes, reportedPromptly := .yes } : Dealing).abs331_1.established ∧
    ({ official with forService := .yes, authorizedAfter := .yes } : Dealing).abs331_1.established ∧
    ({ official with forService := .yes, demanded := .yes, authorizedBefore := .yes } : Dealing).abs331_1.established ∧
    ({ giver with forService := .yes, authorizedBefore := .yes } : Dealing).abs333_1.established false ∧
    ({ giver with forService := .yes, authorizedBefore := .yes } : Dealing).approved333.established ∧
    ({ giver with forService := .yes, reportedPromptly := .yes, authorizedAfter := .yes } : Dealing).abs333_1.established false ∧
    ({ giver with forService := .yes, reportedPromptly := .yes } : Dealing).abs333_1.established ∧
    ({ corrupt with authorizedBefore := .yes } : Dealing).abs332_1.established := by decide

theorem judges_are_covered_by_judicial_acts_and_stricter_ranges :
    ({ judgeTaker with exchange := .yes, judicialAct := .yes } : Dealing).judgeTake.established ∧
    ({ judgeTaker with exchange := .yes } : Dealing).judgeTake.established false ∧
    ({ judgeTaker with forService := .yes } : Dealing).judgeTake.established false ∧
    ({ judgeTaker with exchange := .yes, judicialAct := .yes, breach := .yes } : Dealing).abs332_2.established ∧
    ({ judgeTaker with exchange := .yes, judicialAct := .yes, breach := .yes } : Dealing).abs332_1.established false ∧
    ({ judgeTaker with exchange := .yes, judicialAct := .yes, breach := .yes, minor := .yes } : Dealing).abs332_2Minor.established ∧
    ({ judgeTaker with exchange := .yes, judicialAct := .yes, breach := .yes, minor := .yes } : Dealing).abs332_2.established false ∧
    ({ judgeGiver with exchange := .yes, judicialAct := .yes } : Dealing).judgeGive.established ∧
    ({ judgeGiver with exchange := .yes, judicialAct := .yes, breach := .yes } : Dealing).abs334_2Past.established ∧
    ({ judgeGiver with exchange := .yes, judicialAct := .yes, breach := .yes, future := .yes } : Dealing).abs334_2Future.established ∧
    ({ judgeGiver with exchange := .yes, judicialAct := .yes, breach := .yes, future := .yes } : Dealing).abs334_2Past.established false ∧
    judgeServiceRange.maxMonths = 60 ∧ judgeBreachRange.minMonths = 12 ∧ judgeBreachRange.maxMonths = 120 ∧
    giverJudgePastRange.minMonths = 3 ∧ giverJudgeFutureRange.minMonths = 6 := by decide

theorem future_acts_need_readiness_or_attempt_to_breach_or_influence_discretion :
    corrupt.abs332_1.established ∧
    ({ corrupt with breach := .no } : Dealing).abs332_1.established false ∧
    ({ corrupt with breach := .no, future := .yes, readyToBreach := .yes } : Dealing).abs332_1.established ∧
    ({ corrupt with breach := .no, future := .yes, discretion := .yes, readyToBeInfluenced := .yes } : Dealing).abs332_1.established ∧
    ({ corrupt with breach := .no, future := .yes, discretion := .yes } : Dealing).abs332_1.established false ∧
    ({ corrupt with breach := .no, discretion := .yes, readyToBeInfluenced := .yes } : Dealing).abs332_1.established false ∧
    ({ corrupt with breach := .no, future := .yes, readyToBeInfluenced := .yes } : Dealing).abs332_1.established false ∧
    ({ corrupt with exchange := .no } : Dealing).abs332_1.established false ∧
    ({ giver with exchange := .yes, act := .yes, breach := .yes } : Dealing).abs334_1.established ∧
    ({ giver with exchange := .yes, act := .yes, future := .yes, triesToInduceBreach := .yes } : Dealing).abs334_1.established ∧
    ({ giver with exchange := .yes, act := .yes, future := .yes, discretion := .yes, triesToInfluence := .yes } : Dealing).abs334_1.established ∧
    ({ giver with exchange := .yes, act := .yes, future := .yes } : Dealing).abs334_1.established false ∧
    ({ giver with exchange := .yes, act := .yes, breach := .yes, soldier := .yes, official := .no } : Dealing).abs334_1.established := by decide

theorem minor_cases_lower_the_range :
    ({ corrupt with minor := .yes } : Dealing).abs332_1Minor.established ∧
    ({ corrupt with minor := .yes } : Dealing).abs332_1.established false ∧
    corrupt.abs332_1Minor.established false ∧
    ({ giver with exchange := .yes, act := .yes, breach := .yes, minor := .yes } : Dealing).abs334_1Minor.established ∧
    ({ giver with exchange := .yes, act := .yes, breach := .yes, minor := .yes } : Dealing).abs334_1.established false ∧
    breachRange.minMonths = 6 ∧ breachRange.maxMonths = 60 ∧ breachMinorRange.maxMonths = 36 ∧
    giverBreachRange.minMonths = 3 ∧ giverBreachMinorRange.maxMonths = 24 := by decide

theorem rule_examples_raise_the_range_unless_rebutted :
    ({ corrupt with largeScale := .yes } : Dealing).severeOfficial.established ∧
    ({ corrupt with continuedAcceptance := .yes } : Dealing).severeOfficial.established ∧
    ({ corrupt with commercial := .yes } : Dealing).severeOfficial.established ∧
    ({ corrupt with band := .yes } : Dealing).severeOfficial.established ∧
    ({ corrupt with largeScale := .yes, ruleRebutted := .yes } : Dealing).severeOfficial.established false ∧
    corrupt.severeOfficial.established false ∧
    ({ corrupt with largeScale := .yes, minor := .yes } : Dealing).severeOfficial.established false ∧
    ({ giver with exchange := .yes, act := .yes, breach := .yes, largeScale := .yes } : Dealing).severeOfficial.established ∧
    ({ judgeTaker with exchange := .yes, judicialAct := .yes, breach := .yes, largeScale := .yes } : Dealing).severeJudge.established ∧
    ({ judgeTaker with exchange := .yes, judicialAct := .yes, breach := .yes, largeScale := .yes } : Dealing).severeOfficial.established false ∧
    ({ official with forService := .yes, largeScale := .yes } : Dealing).severeOfficial.established false ∧
    severeRange.minMonths = 12 ∧ severeRange.maxMonths = 120 ∧ severeJudgeRange.minMonths = 24 := by decide

private def demo (id description : String) (d : Dealing) : PackageCase :=
  ⟨"stgb-" ++ id, description, d.findings, none, [],
    ["Amtsträger- oder Richtereigenschaft, Unrechtsvereinbarung, Genehmigung und Regelwirkung sind festgestellt."]⟩

def cases : List PackageCase := [
  demo "331-1-service" "Der Amtsträger Berger lässt sich zu Weihnachten vom Bauunternehmer 500 Euro für seine allgemeine Amtsführung schenken."
    { official with forService := .yes },
  demo "331-1-lawful-act" "Der Amtsträger Berger nimmt 500 Euro für eine pflichtgemäße Baugenehmigung an; der Vorteil gilt der Handlung, aber nicht einer Pflichtverletzung."
    { official with forService := .yes, exchange := .yes, act := .yes },
  demo "331-1-private" "Der Angestellte eines Privatunternehmens nimmt 500 Euro an; er ist weder Amtsträger noch besonders Verpflichteter."
    { official with forService := .yes, official := .no },
  demo "331-3-approved-before" "Der Amtsträger Berger nimmt ein von der Behörde zuvor genehmigtes Geschenk an."
    { official with forService := .yes, authorizedBefore := .yes },
  demo "331-3-reported-approved" "Der Amtsträger Berger meldet das Geschenk sofort, und die Behörde genehmigt es."
    { official with forService := .yes, reportedPromptly := .yes, authorizedAfter := .yes },
  demo "331-3-reported-refused" "Der Amtsträger Berger meldet das Geschenk sofort, die Behörde lehnt die Genehmigung aber ab."
    { official with forService := .yes, reportedPromptly := .yes },
  demo "331-3-demanded" "Der Amtsträger Berger fordert das Geschenk; eine Genehmigung hilft nach § 331 Abs. 3 nicht, weil der Vorteil gefordert war."
    { official with forService := .yes, demanded := .yes, authorizedBefore := .yes },
  demo "331-2-judge" "Richter Keller nimmt nach einem Urteil Geld von einer Partei an, ohne dass eine Pflichtverletzung feststeht."
    { judgeTaker with exchange := .yes, judicialAct := .yes },
  demo "332-1-breach" "Der Amtsträger Berger nimmt 5.000 Euro dafür an, einen Bauantrag unter Verletzung seiner Dienstpflichten zu genehmigen."
    { official with exchange := .yes, act := .yes, breach := .yes },
  demo "332-1-minor" "Der Amtsträger Berger lässt sich für eine kleine pflichtwidrige Gebührenermäßigung 50 Euro geben."
    { official with exchange := .yes, act := .yes, breach := .yes, minor := .yes },
  demo "332-2-judge" "Richter Keller nimmt 20.000 Euro dafür an, ein Verfahren pflichtwidrig einzustellen."
    { judgeTaker with exchange := .yes, judicialAct := .yes, breach := .yes },
  demo "332-2-judge-minor" "Richter Keller nimmt 200 Euro dafür an, eine Terminierung geringfügig pflichtwidrig zu beschleunigen."
    { judgeTaker with exchange := .yes, judicialAct := .yes, breach := .yes, minor := .yes },
  demo "332-3-discretion" "Der Amtsträger Berger lässt sich Geld für eine künftige Ermessensentscheidung versprechen und zeigt, dass er sich davon leiten lässt."
    { official with exchange := .yes, act := .yes, future := .yes, discretion := .yes, readyToBeInfluenced := .yes },
  demo "332-3-discretion-unmoved" "Der Amtsträger Berger lässt sich Geld für eine künftige Ermessensentscheidung versprechen, lässt aber erkennen, dass er unbeeinflusst entscheidet."
    { official with exchange := .yes, act := .yes, future := .yes, discretion := .yes },
  demo "332-3-readiness" "Der Amtsträger Berger sagt eine künftige gebundene Entscheidung gegen Geld pflichtwidrig zu."
    { official with exchange := .yes, act := .yes, future := .yes, readyToBreach := .yes },
  demo "333-1-service" "Der Bauunternehmer Lorenz schenkt dem Amtsträger zu Weihnachten 500 Euro für die gute Zusammenarbeit."
    { giver with forService := .yes },
  demo "333-1-soldier" "Der Bauunternehmer Lorenz bietet einem Soldaten der Bundeswehr einen Gutschein für dessen Dienstausübung an."
    { giver with forService := .yes, official := .no, soldier := .yes },
  demo "333-3-approved" "Der Bauunternehmer Lorenz gewährt ein Geschenk, dessen Annahme die Behörde vorher genehmigt hat."
    { giver with forService := .yes, authorizedBefore := .yes },
  demo "333-2-judge" "Der Unternehmer Lorenz gibt dem Richter Geld für ein günstiges Urteil, das schon ergangen ist."
    { judgeGiver with exchange := .yes, judicialAct := .yes },
  demo "334-1-breach" "Der Bauunternehmer Lorenz zahlt dem Amtsträger 5.000 Euro für eine pflichtwidrige Genehmigung."
    { giver with exchange := .yes, act := .yes, breach := .yes },
  demo "334-1-minor" "Der Bauunternehmer Lorenz gibt dem Amtsträger 50 Euro für eine kleine pflichtwidrige Gebührenermäßigung."
    { giver with exchange := .yes, act := .yes, breach := .yes, minor := .yes },
  demo "334-2-judge-past" "Der Unternehmer Lorenz zahlt Richter Keller nach einem pflichtwidrig eingestellten Verfahren 20.000 Euro."
    { judgeGiver with exchange := .yes, judicialAct := .yes, breach := .yes },
  demo "334-2-judge-future" "Der Unternehmer Lorenz bietet Richter Keller Geld an, damit er ein künftiges Verfahren pflichtwidrig einstellt."
    { judgeGiver with exchange := .yes, judicialAct := .yes, breach := .yes, future := .yes },
  demo "334-3-attempt-to-induce" "Der Bauunternehmer Lorenz bietet für eine künftige Entscheidung Geld an und versucht, den Amtsträger zur Pflichtverletzung zu bestimmen."
    { giver with exchange := .yes, act := .yes, future := .yes, triesToInduceBreach := .yes },
  demo "334-3-no-attempt" "Der Bauunternehmer Lorenz bietet für eine künftige Entscheidung Geld an, ohne irgendeine Einflussnahme zu versuchen."
    { giver with exchange := .yes, act := .yes, future := .yes },
  demo "335-1-large-scale" "Der Amtsträger Berger nimmt für pflichtwidrige Vergaben 400.000 Euro an."
    { corrupt with largeScale := .yes },
  demo "335-1-rebutted" "Der Amtsträger Berger nimmt einen hohen Betrag an, doch die Tat wird durch besondere mildernde Umstände trotz Regelbeispiel als Normalfall gewertet."
    { corrupt with largeScale := .yes, ruleRebutted := .yes },
  demo "335-1-continued" "Der Amtsträger Berger lässt sich über Monate Raten für eine künftige pflichtwidrige Diensthandlung zahlen, die er gefordert hat."
    { corrupt with continuedAcceptance := .yes },
  demo "335-1-band" "Der Amtsträger Berger handelt als Mitglied einer Bande, die sich zur Bestechlichkeit verbunden hat."
    { corrupt with band := .yes },
  demo "335-1-commercial-giver" "Der Bauunternehmer Lorenz besticht gewerbsmäßig mehrere Amtsträger."
    { giver with exchange := .yes, act := .yes, breach := .yes, commercial := .yes },
  demo "335-1-judge" "Richter Keller nimmt 300.000 Euro für eine pflichtwidrige Entscheidung an."
    { judgeTaker with exchange := .yes, judicialAct := .yes, breach := .yes, largeScale := .yes }
]

end Examples

def package : Package := ⟨"bribery", "Vorteilsannahme, Bestechlichkeit, Vorteilsgewährung und Bestechung nach §§ 331 bis 335 StGB", Examples.cases⟩

end GermanLegalLean.StGB.Bribery
