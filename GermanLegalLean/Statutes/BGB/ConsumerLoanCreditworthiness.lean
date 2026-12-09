import GermanLegalLean.Statutes.BGB.ConsumerToleratedOverdraft
import GermanLegalLean.Statutes.BGB.ConsumerLoanForbearance

namespace GermanLegalLean.BGB.ConsumerLoanCreditworthiness

open AvoidanceGrounds (Moment Observation)
open ConsumerLoanPrecontractInformation (observedConclusion Communication)
open ConsumerLoanScope (Facts Assessment)
open LoanObligations (LoanRef)
open ConsumerToleratedOverdraft (Account)

abbrev reviewSource := "bgb.505a.1.1.thorough-creditworthiness-review-before-conclusion"
abbrev prognosisSource := "bgb.505a.1.2.conclude-only-if-contractual-performance-probable"
abbrev refusalNoticeSource := "bgb.505a.1.3.prompt-notice-of-refusal-to-conclude"
abbrev counsellingSource := "bgb.505a.1.3.refer-to-accessible-debt-counselling-when-appropriate"
abbrev increaseSource := "bgb.505a.2.repeat-review-on-updated-basis-after-significant-increase"
abbrev accountedIncreaseSource := "bgb.505a.2.exception-for-mortgage-increase-already-reviewed"
abbrev renewalSource := "bgb.505a.3.1.special-mortgage-renewal-only-reassess-under-subsection-2"
abbrev samePurposeSource := "bgb.505a.3.1.1.new-capital-right-for-same-purpose"
abbrev defaultAvoidanceSource := "bgb.505a.3.1.2.avoid-default-termination-or-enforcement"
abbrev knownInabilitySource := "bgb.505a.3.2.no-renewal-with-known-lasting-inability"
abbrev remediesSource := "bgb.505a.3.3.apply-section-505d-correspondingly"

private def fact (sr label : String) (e : Evidence) : Guard := .fact label e [sr]
private def mark (o : Observation) : Option Tick := o.when?.bind Moment.tick?
private def sameMoment (a b : Moment) : Bool := a.noLaterThan b && b.noLaterThan a

private def noEarlierThan (later earlier : Observation) (sr label : String) : Guard :=
  match later.when?, earlier.when? with
  | some l, some e => .check label (e.noLaterThan l)
  | _, _ => fact sr label .unknown

private def before (earlier later : Observation) (atSameMark : Evidence) (sr label : String) : Guard :=
  match earlier.when?, later.when? with
  | some e, some l =>
    if sameMoment e l then fact sr (label ++ " bei gleicher Zeitmarke") atSameMark
    else .check label (e.noLaterThan l)
  | _, _ => fact sr label .unknown

inductive ReviewTrigger where
  | contract
  | toleratedOverdraftFee (account : Account) (legallySameGeneralLoanUnderTheFeeAgreement : Evidence)
  deriving Repr

inductive RenewalKind where
  | newCapital (qualifiesAsNewCapitalUseRight : Evidence) (sameBorrowerPurpose : Evidence)
  | replacesOrSupplements (otherContractReallyReplacedOrSupplemented : Evidence)
      (avoidsTerminationForPaymentDefault : Evidence) (avoidsEnforcementAgainstBorrower : Evidence)
  | unknown | disputed
  deriving Repr

structure MortgageRenewal where
  loan : LoanRef
  previous : LoanRef
  forCase : String
  previousConcludedAt : Observation
  kind : RenewalKind
  deriving Repr

structure LoanCase where
  credit : Facts
  caseId : String
  trigger : ReviewTrigger := .contract
  renewal : Assessment MortgageRenewal := .unknown
  deriving Repr

def LoanCase.scope (c : LoanCase) (sr : String) : Guard := .all [
  c.credit.withinScope .bgb505aToE,
  fact sr "Konkreter Kreditvertrag oder beabsichtigter Vertrag und Rechtsprüfung sind bezeichnet"
    (if !c.caseId.isEmpty then .yes else .no),
  match c.trigger with
  | .contract => .top
  | .toleratedOverdraftFee a exact => .all [
      .check "Rechtsbezug der Entgeltakte reicht zum Bewertungszeitpunkt derselben Kreditprüfung"
        (a.asOf.noLaterThan c.credit.context.asOf),
      ({ facts := c.credit, account := a.account, exactlyToleratedCreditUnderThisFeeAgreement := exact } :
        ConsumerToleratedOverdraft.LoanLink).currentExcludedScope a]]

def LoanCase.operationalDeadline (c : LoanCase) : Observation :=
  match c.trigger with
  | .contract => observedConclusion c.credit.context
  | .toleratedOverdraftFee a _ => a.agreement

inductive Prognosis where
  | probableContractualPerformance | notProbable | unknown | disputed
  deriving Repr

structure ReviewRecord where
  loan : LoanRef
  forCase : String
  review : String
  completed : Observation
  legallyThoroughForTheSpecificLoan : Evidence := .unknown
  performancePrognosis : Prognosis := .unknown
  completedBeforeLegalTriggerAtSharedTime : Evidence := .unknown
  deriving Repr

def ReviewRecord.scope (r : ReviewRecord) (c : LoanCase) (sr : String) : Guard :=
  c.credit.context.sameLoan r.loan sr "Kreditwürdigkeitsakte" (
    if r.forCase != c.caseId then fact sr "Kreditwürdigkeitsakte für genau den beurteilten Kreditvorgang" .unknown
    else .all [
      c.scope sr,
      .check "Tatsächlich vorgenommene Prüfung ist mit eigener Identität bezeichnet" !r.review.isEmpty,
      r.completed.seen c.credit.context.asOf "Tatsächlich abgeschlossene Kreditwürdigkeitsprüfung" [sr],
      fact sr "Rechtlich erforderliche Prüfung war für die konkret bezeichneten Verpflichtungen eingehend"
        r.legallyThoroughForTheSpecificLoan])

def ReviewRecord.timely (r : ReviewRecord) (c : LoanCase) : Guard :=
  let sr := reviewSource
  .all [r.scope c sr,
    match c.trigger, c.credit.context.stage with
    | .contract, .proposed =>
      fact sr "Der bezeichnete Vertrag ist nach bezeugter Lage noch Gegenstand der Vorbereitung" .yes
    | _, _ => before r.completed c.operationalDeadline r.completedBeforeLegalTriggerAtSharedTime sr
        "Die tatsächliche Kreditwürdigkeitsprüfung erfolgte vor dem rechtlich maßgeblichen Abschluss"]

def ReviewRecord.probable (r : ReviewRecord) (c : LoanCase) : Guard := .all [
  r.timely c,
  fact prognosisSource "Aus der Prüfung ergibt sich die gesetzlich erforderliche Wahrscheinlichkeit vertragsgemäßer Erfüllung"
    (match r.performancePrognosis with
     | .probableContractualPerformance => .yes | .notProbable => .no | .unknown => .unknown | .disputed => .disputed)]

structure RefusalDecision where
  loan : LoanRef
  forCase : String
  decision : String
  occurred : Observation
  actuallyDecidedNotToConclude : Evidence := .unknown
  counsellingAppropriateForThisBorrower : Evidence := .unknown
  deriving Repr

def RefusalDecision.scope (r : RefusalDecision) (c : LoanCase) (sr : String) : Guard :=
  c.credit.context.sameLoan r.loan sr "Kreditentscheidung" (
    if r.forCase != c.caseId then fact sr "Ablehnung gerade des konkret geplanten Darlehensvertrags" .unknown
    else .all [
      c.scope sr,
      .check "Konkrete Entscheidung des Darlehensgebers ist bezeichnet" !r.decision.isEmpty,
      r.occurred.seen c.credit.context.asOf "Tatsächliche Entscheidung, den bezeichneten Vertrag nicht abzuschließen" [sr],
      (match c.credit.context.stage with
       | .concluded => before r.occurred (observedConclusion c.credit.context) .unknown sr
           "Eine vorangegangene Ablehnungsentscheidung ist dem später tatsächlich abgeschlossenen Vertrag zeitlich vorgelagert"
       | _ => .top),
      fact sr "Darlehensgeber entschied sich gegen diesen konkreten Vertrag" r.actuallyDecidedNotToConclude])

structure RefusalNotice where
  communication : ConsumerLoanPrecontractInformation.Communication
  forDecision : String
  explainsTheExactRefusal : Evidence := .unknown
  promptInLaw : Evidence := .unknown
  deriving Repr

def RefusalNotice.satisfies (n : RefusalNotice) (r : RefusalDecision) (c : LoanCase) : Guard :=
  let sr := refusalNoticeSource
  .all [r.scope c sr,
    if n.forDecision == r.decision then .top else fact sr "Mitteilung der konkret beurteilten Ablehnung" .unknown,
    n.communication.guard c.credit.context .lenderToBorrower sr,
    noEarlierThan n.communication.received r.occurred sr "Mitteilung folgte bei oder nach der entsprechenden Ablehnungsentscheidung",
    fact sr "Mitteilung erfasst den tatsächlich abgelehnten Abschluss in der erforderlich eindeutigen Weise"
      n.explainsTheExactRefusal,
    fact sr "Gerade diese Mitteilung der Ablehnung ist rechtlich unverzüglich erfolgt" n.promptInLaw]

structure AdviceReferral where
  communication : ConsumerLoanPrecontractInformation.Communication
  forDecision : String
  institution : String
  provider : ConsumerLoanForbearance.CounsellingProvider
  accessibleToThisBorrower : Evidence := .unknown
  sameDecisionAndRecommendation : Evidence := .unknown
  deriving Repr

def RefusalDecision.referralDue (r : RefusalDecision) (c : LoanCase) : Guard := .all [
  r.scope c counsellingSource, c.credit.general,
  fact counsellingSource "Für diesen Darlehensnehmer ist Verweisung an eine geeignete Beratungsstelle im Ablehnungsfall rechtlich angezeigt"
    r.counsellingAppropriateForThisBorrower]

def AdviceReferral.satisfies (a : AdviceReferral) (r : RefusalDecision) (c : LoanCase) : Guard :=
  let sr := counsellingSource
  .all [r.referralDue c,
    if a.forDecision == r.decision then .top else fact sr "Die Verweisung muss der konkreten Ablehnung zugeordnet werden" .unknown,
    .check "Bezeichneter qualifizierter Schuldnerberatungsdienst ist identifiziert" !a.institution.isEmpty,
    a.communication.guard c.credit.context .lenderToBorrower sr,
    noEarlierThan a.communication.received r.occurred sr "Verweisung ist bei oder nach Bezeichnung dieses Ablehnungsfalls erfolgt",
    a.provider.guard,
    fact sr "Verweisung betrifft gerade diesen Ablehnungsfall" a.sameDecisionAndRecommendation,
    fact sr "Diese Beratungsstelle ist für den konkreten Darlehensnehmer leicht zugänglich" a.accessibleToThisBorrower]

structure IncreaseRecord where
  loan : LoanRef
  forCase : String
  increase : String
  legallyRelevantIncreaseAt : Observation
  originalNetCent : Option Nat
  increasedNetCent : Option Nat
  netAmountsInSameCurrencyAndScope : Evidence := .unknown
  legallySignificantIncrease : Evidence := .unknown
  increaseAlreadyIncludedInInitialCreditReview : Evidence := .unknown
  deriving Repr

def IncreaseRecord.scope (i : IncreaseRecord) (c : LoanCase) : Guard :=
  c.credit.context.sameLoan i.loan increaseSource "Erhöhung des Nettodarlehensbetrags" (
    if i.forCase != c.caseId then fact increaseSource "Erhöhungsakte für genau dieses Darlehen" .unknown
    else .all [
      c.scope increaseSource,
      .check "Rechtlich beurteilte Erhöhung des Nettodarlehensbetrags ist bezeichnet" !i.increase.isEmpty,
      i.legallyRelevantIncreaseAt.seen c.credit.context.asOf "Zuordnungszeitpunkt der konkreten Erhöhung" [increaseSource],
      fact increaseSource "Ausgangs- und neuer Betrag sind rechtlich berechnete Nettodarlehensbeträge in derselben Einheit"
        i.netAmountsInSameCurrencyAndScope])

def IncreaseRecord.significant (i : IncreaseRecord) (c : LoanCase) : Guard :=
  let scope := i.scope c
  .all [scope, fact increaseSource "Die konkrete Erhöhung des Nettodarlehensbetrags ist im gesetzlichen Sinn deutlich"
      i.legallySignificantIncrease,
    if !scope.established then .top else
      match i.originalNetCent, i.increasedNetCent with
      | some old, some current => .check "Der bezeugte Nettodarlehensbetrag ist tatsächlich höher" (old < current)
      | _, _ => fact increaseSource "Vergleichbare rechtliche Nettobeträge sind noch offen" .unknown]

def IncreaseRecord.alreadyReviewed (i : IncreaseRecord) (c : LoanCase) : Guard := .all [
  i.scope c, c.credit.immovable,
  fact accountedIncreaseSource "Genau dieser Erhöhungsbetrag war bei der ursprünglichen Prüfung des Immobiliar-Verbraucherdarlehens bereits einbezogen"
    i.increaseAlreadyIncludedInInitialCreditReview]

structure IncreasedContract where
  record : IncreaseRecord
  closesAfterAlreadyConcludedLoan : Evidence := .unknown
  applicableAsFarAsSection497aThreeIsConcerned : Evidence := .unknown
  deriving Repr

def IncreasedContract.afterConclusion (a : IncreasedContract) (c : LoanCase) : Guard := .all [
  c.credit.context.formed,
  before (observedConclusion c.credit.context) a.record.legallyRelevantIncreaseAt a.closesAfterAlreadyConcludedLoan
    increaseSource "Erhöhung erfolgt nach dem feststehenden Abschluss desselben Verbraucherdarlehens"]

def IncreasedContract.duty (a : IncreasedContract) (c : LoanCase) : Guard := .all [
  a.record.significant c, a.afterConclusion c,
  .any [c.credit.immovable,
    fact increaseSource "Eine qualifizierte Ausnahme nach § 497a Abs. 3 ist für diese Erhöhung belegt ausgeschlossen"
      a.applicableAsFarAsSection497aThreeIsConcerned],
  .deny (a.record.alreadyReviewed c)]

structure UpdatedReview where
  assessment : ReviewRecord
  incorporatesUpdatedDataForIncrease : Evidence := .unknown
  forIncrease : String
  legallyTimelyForTheExactIncrease : Evidence := .unknown
  deriving Repr

def UpdatedReview.satisfies (u : UpdatedReview) (a : IncreasedContract) (c : LoanCase) : Guard :=
  .all [a.duty c, u.assessment.scope c increaseSource,
    if u.forIncrease == a.record.increase then .top else fact increaseSource "Aktualisierte Prüfung für die konkret bezeichnete Erhöhung" .unknown,
    noEarlierThan u.assessment.completed (observedConclusion c.credit.context) increaseSource
      "Die erneute Prüfung betrifft eine nach Abschluss des bezeichneten Darlehens aktualisierte Grundlage",
    noEarlierThan a.record.legallyRelevantIncreaseAt u.assessment.completed increaseSource
      "Die erneute Prüfung liegt spätestens bei der rechtlich beurteilten Erhöhung vor",
    fact increaseSource "Das neue Prüfungsergebnis beruht auf einer für diese konkrete Erhöhung aktualisierten Grundlage"
      u.incorporatesUpdatedDataForIncrease,
    fact increaseSource "Die erneute Prüfung erfolgte für diese konkrete Erhöhung rechtlich rechtzeitig"
      u.legallyTimelyForTheExactIncrease]

def MortgageRenewal.base (m : MortgageRenewal) (c : LoanCase) : Guard :=
  c.credit.context.sameLoan m.loan renewalSource "Fortsetzung des Immobiliar-Verbraucherdarlehens" (
    if m.forCase != c.caseId then fact renewalSource "Genau dieser Anschlussvertrag der bezeichneten Darlehensparteien" .unknown
    else .all [
      c.scope renewalSource, c.credit.immovable,
      .check "Ursprungsvertrag ist ein anderes konkret bezeichnetes Darlehen zwischen genau denselben Parteien"
        (!m.previous.loan.isEmpty && m.previous.loan != m.loan.loan &&
          m.previous.lender == m.loan.lender && m.previous.borrower == m.loan.borrower),
      m.previousConcludedAt.seen c.credit.context.asOf "Tatsächlicher Abschluss des bezeichneten früheren Darlehens" [renewalSource],
      before m.previousConcludedAt (.occurred c.credit.context.atTime) .unknown renewalSource
        "Ursprünglicher Darlehensvertrag liegt vor dem rechtlich bezeichneten neuen Bezug"])

def MortgageRenewal.samePurpose (m : MortgageRenewal) (c : LoanCase) : Guard := .all [
  m.base c, match m.kind with
  | .newCapital right purpose => .all [
      fact samePurposeSource "Neuer Vertrag räumt rechtlich ein neues Kapitalnutzungsrecht ein" right,
      fact samePurposeSource "Dasselbe Ziel des Darlehensnehmers wird wie im konkret vorangegangenen Vertrag verfolgt" purpose]
  | .replacesOrSupplements _ _ _ => .bottom
  | .unknown => fact samePurposeSource "Gesetzlich einschlägige Art des Anschlussdarlehens ist offen" .unknown
  | .disputed => fact samePurposeSource "Art des Anschlussdarlehens ist streitig" .disputed]

def MortgageRenewal.avoidsDefaultOrEnforcement (m : MortgageRenewal) (c : LoanCase) : Guard := .all [
  m.base c, match m.kind with
  | .replacesOrSupplements change defaultTermination enforcement => .all [
      fact defaultAvoidanceSource "Die konkret bezeichnete Vereinbarung ersetzt oder ergänzt genau das Ursprungsdarlehen" change,
      .any [fact defaultAvoidanceSource "Vereinbarung dient der Vermeidung der Kündigung wegen Zahlungsverzugs des Darlehensnehmers"
        defaultTermination,
        fact defaultAvoidanceSource "Vereinbarung dient der Vermeidung konkreter Zwangsvollstreckungsmaßnahmen gegen den Darlehensnehmer"
          enforcement]]
  | .newCapital _ _ => .bottom
  | .unknown => fact defaultAvoidanceSource "Rechtlich qualifizierter Ersatz oder Ergänzung zur Abwendung ist offen" .unknown
  | .disputed => fact defaultAvoidanceSource "Rechtlich qualifizierter Ersatz oder Ergänzung zur Abwendung ist streitig" .disputed]

def MortgageRenewal.qualified (m : MortgageRenewal) (c : LoanCase) : Guard :=
  .any [m.samePurpose c, m.avoidsDefaultOrEnforcement c]

def LoanCase.ordinaryInitialScope (c : LoanCase) : Guard := .all [
  c.scope reviewSource,
  .any [.deny c.credit.immovable,
    .deny (c.renewal.guard renewalSource "Qualifizierte Fortsetzung eines Immobiliar-Verbraucherdarlehens"
      (·.qualified c))]]

def MortgageRenewal.reassessmentCondition (m : MortgageRenewal) (c : LoanCase) (i : Assessment IncreaseRecord) : Guard :=
  i.guard increaseSource "Deutliche, noch nicht in der ursprünglichen Prüfung berücksichtigte Erhöhung im qualifizierten Anschlussdarlehen"
    (fun r => .all [r.significant c, .deny (r.alreadyReviewed c),
      before m.previousConcludedAt r.legallyRelevantIncreaseAt .unknown increaseSource
        "Erhöhungsprüfung gehört zum anschließenden, rechtlich genau bezeichneten Vorgang",
      noEarlierThan (.occurred c.credit.context.atTime) r.legallyRelevantIncreaseAt increaseSource
        "Die Erhöhung betrifft spätestens den konkret geprüften Anschluss; spätere Änderungen sind eigenständige Vorgänge"])

def MortgageRenewal.repeatRequired (m : MortgageRenewal) (c : LoanCase) (i : Assessment IncreaseRecord) : Guard :=
  .all [m.qualified c, m.reassessmentCondition c i]

structure InabilityKnowledge where
  loan : LoanRef
  forCase : String
  whenKnown : Observation
  borrowerDurablyUnableToPerformTheSpecificNewLoan : Evidence := .unknown
  actuallyKnownByLender : Evidence := .unknown
  knownBeforeTheConclusionAtSharedTick : Evidence := .unknown
  deriving Repr

def InabilityKnowledge.bars (k : InabilityKnowledge) (c : LoanCase) : Guard :=
  let sr := knownInabilitySource
  c.credit.context.sameLoan k.loan sr "Kenntnis über dauerhaft fehlende Leistungsfähigkeit" (
    if k.forCase != c.caseId then fact sr "Belegte Kenntnis für diesen Darlehensabschluss" .unknown
    else .all [
      k.whenKnown.seen c.credit.context.asOf "Tatsächliche Kenntnis des Darlehensgebers im bezeichneten Fall" [sr],
      (match c.credit.context.stage with
       | .proposed => .top
       | _ => before k.whenKnown (observedConclusion c.credit.context) k.knownBeforeTheConclusionAtSharedTick sr
           "Kenntnis war beim konkret beurteilten Abschluss bereits vorhanden"),
      fact sr "Darlehensnehmer kann seinen konkret aus dem neuen Darlehen folgenden Verpflichtungen dauerhaft nicht nachkommen"
        k.borrowerDurablyUnableToPerformTheSpecificNewLoan,
      fact sr "Diese dauerhafte Unfähigkeit ist dem Darlehensgeber bereits tatsächlich bekannt" k.actuallyKnownByLender])

def MortgageRenewal.conclusionBarred (m : MortgageRenewal) (c : LoanCase)
    (i : Assessment IncreaseRecord) (k : InabilityKnowledge) : Guard :=
  .all [m.qualified c, .deny (m.reassessmentCondition c i), k.bars c]

structure RenewalReview where
  assessment : ReviewRecord
  forIncrease : String
  reviewedUsingUpdatedData : Evidence := .unknown
  deriving Repr

def RenewalReview.satisfies (r : RenewalReview) (c : LoanCase) (i : Assessment IncreaseRecord) : Guard :=
  i.guard increaseSource "Beleg der konkret erneut zu prüfenden Erhöhung" (fun increase =>
    if increase.increase != r.forIncrease then fact increaseSource "Aktualisierte Kreditprüfung der konkret beurteilten Erhöhung" .unknown
    else .all [r.assessment.probable c,
      fact increaseSource "Erneute Kreditwürdigkeitsprüfung beruht auf für genau diese Erhöhung aktualisierten Angaben"
        r.reviewedUsingUpdatedData])

def MortgageRenewal.correspondingRemedy (m : MortgageRenewal) (c : LoanCase)
    (i : Assessment IncreaseRecord) (k : InabilityKnowledge) (r : Assessment RenewalReview) : Guard := .all [
  c.credit.context.formed, m.qualified c,
  .any [m.conclusionBarred c i k,
    .all [m.repeatRequired c i, .deny (r.guard reviewSource
      "Erforderliche aktuelle Wiederholungsprüfung und ausreichende Prognose sind für diesen Abschluss belegt"
      (·.satisfies c i))]]]

private def branch (id text : String) (c : LoanCase) (refs : List String) (path : Guard)
    (atTime : Option Tick := none) : Branch String :=
  ⟨"consumer-creditworthiness-" ++ id, refs, c.credit.context.subject, text, path,
    if path.established then atTime else none⟩

def initialDutyRule (c : LoanCase) : Branch String :=
  branch "review-due-before-contract" "Vor dem rechtlich maßgeblichen Abschluss ist eine eingehende Kreditwürdigkeitsprüfung geschuldet."
    c [reviewSource] c.ordinaryInitialScope (mark c.operationalDeadline)

def initialReviewRule (c : LoanCase) (r : ReviewRecord) : Branch String :=
  branch "completed-thorough-review-in-time" "Die eingehende Kreditwürdigkeitsprüfung für diesen Fall ist rechtlich rechtzeitig abgeschlossen."
    c [reviewSource] (.all [c.ordinaryInitialScope, r.timely c]) (mark r.completed)

def probabilityConditionRule (c : LoanCase) (r : ReviewRecord) : Branch String :=
  branch "probable-contractual-performance" "Die eingeholte rechtzeitig abgeschlossene Prüfung stützt die für einen Abschluss erforderliche Wahrscheinlichkeit der vertragsgemäßen Erfüllung."
    c [prognosisSource] (.all [c.ordinaryInitialScope, r.probable c]) (mark r.completed)

def refusedNoticeDutyRule (c : LoanCase) (r : RefusalDecision) : Branch String :=
  branch "prompt-notice-of-the-decision-required" "Die konkret bezeugte Ablehnungsentscheidung muss dem Darlehensnehmer unverzüglich mitgeteilt werden."
    c [refusalNoticeSource] (r.scope c refusalNoticeSource) (mark r.occurred)

def refusedNoticeRule (c : LoanCase) (r : RefusalDecision) (n : RefusalNotice) : Branch String :=
  branch "notice-of-decision-was-prompt" "Die bezeugte genaue Ablehnungsentscheidung wurde rechtzeitig mitgeteilt."
    c [refusalNoticeSource] (n.satisfies r c) (mark n.communication.received)

def adviceDutyRule (c : LoanCase) (r : RefusalDecision) : Branch String :=
  branch "appropriate-referral-to-counselling-required" "Die konkret angezeigte Verweisung an leicht zugängliche Schuldnerberatung ist für das beabsichtigte Allgemein-Verbraucherdarlehen geschuldet."
    c [counsellingSource] (r.referralDue c) (mark r.occurred)

def adviceReferralRule (c : LoanCase) (r : RefusalDecision) (a : AdviceReferral) : Branch String :=
  branch "accessible-referral-provided" "Der Darlehensnehmer wurde an eine für genau ihn leicht zugängliche qualifizierte Schuldnerberatung verwiesen."
    c [counsellingSource] (a.satisfies r c) (mark a.communication.received)

def increaseDutyRule (c : LoanCase) (a : IncreasedContract) : Branch String :=
  branch "updated-creditworthiness-review-required" "Die Kreditwürdigkeit ist auf aktualisierter Grundlage für die konkret deutliche Erhöhung neu zu prüfen."
    c [increaseSource] (a.duty c) (mark a.record.legallyRelevantIncreaseAt)

def alreadyIncludedRule (c : LoanCase) (a : IncreasedContract) : Branch String :=
  branch "this-mortgage-increase-already-reviewed" "Der Erhöhungsbetrag dieses Immobiliar-Verbraucherdarlehens war bereits in der ursprünglichen Prüfung einbezogen."
    c [accountedIncreaseSource] (.all [a.record.significant c, a.afterConclusion c, a.record.alreadyReviewed c])
    (mark a.record.legallyRelevantIncreaseAt)

def updatedReviewRule (c : LoanCase) (a : IncreasedContract) (u : UpdatedReview) : Branch String :=
  branch "updated-creditworthiness-review-provided" "Die konkret erforderliche erneute Prüfung wurde mit einer auf genau diese Erhöhung aktualisierten Grundlage erbracht."
    c [increaseSource] (u.satisfies a c) (mark u.assessment.completed)

def samePurposeRule (c : LoanCase) (m : MortgageRenewal) : Branch String :=
  branch "renewed-capital-for-same-purpose" "Das neue Kapitalnutzungsrecht entspricht dem gesetzlichen Anschlussfall für genau denselben Zweck und dieselben Parteien."
    c [samePurposeSource] (m.samePurpose c)

def avoidsDefaultRule (c : LoanCase) (m : MortgageRenewal) : Branch String :=
  branch "renewal-to-avoid-termination-or-enforcement" "Ersetzung oder Ergänzung dieses Darlehens dient rechtlich der Abwendung von Verzugs­kündigung oder Zwangsvollstreckung."
    c [defaultAvoidanceSource] (m.avoidsDefaultOrEnforcement c)

def renewalRepeatRule (c : LoanCase) (m : MortgageRenewal) (i : Assessment IncreaseRecord) : Branch String :=
  branch "renewal-reassessment-only-under-increase-conditions" "Für diese qualifizierte Fortsetzung ist eine erneute Prüfung nach Absatz 2 erforderlich."
    c [renewalSource] (m.repeatRequired c i)

def renewalPrognosisRule (c : LoanCase) (m : MortgageRenewal) (i : Assessment IncreaseRecord) (r : RenewalReview) : Branch String :=
  branch "updated-positive-prognosis-for-renewal"
    "Die für das konkret erhebliche Anschlussdarlehen erforderliche rechtzeitige erneute Prüfung mit aktualisierten Angaben stützt vertragsgemäße Erfüllung."
    c [renewalSource, prognosisSource] (.all [m.repeatRequired c i, r.satisfies c i]) (mark r.assessment.completed)

def knownInabilityRule (c : LoanCase) (m : MortgageRenewal) (i : Assessment IncreaseRecord) (k : InabilityKnowledge) : Branch String :=
  branch "known-lasting-inability-bars-renewal" "Absatz 3 Satz 2 verbietet den konkret beurteilten Neuabschluss wegen bereits bekannter dauerhafter Leistungsunfähigkeit."
    c [knownInabilitySource] (m.conclusionBarred c i k) (mark k.whenKnown)

def remediesCorrespondenceRule (c : LoanCase) (m : MortgageRenewal) (i : Assessment IncreaseRecord)
    (k : InabilityKnowledge) (r : Assessment RenewalReview) : Branch String :=
  branch "section-505d-corresponding-after-renewal-breach"
    "Beim konkret verwirklichten Verstoß ist § 505d entsprechend zu prüfen."
    c [remediesSource] (m.correspondingRemedy c i k r) (mark (observedConclusion c.credit.context))

namespace Examples

private def day (d : Std.Time.Day.Ordinal) : Moment := ⟨Std.Time.PlainDate.ofYearMonthDayClip 2026 12 d, 0⟩
private def t (d : Std.Time.Day.Ordinal) : Observation := .occurred (day d)
private def beforeReform : Moment := ⟨Std.Time.PlainDate.ofYearMonthDayClip 2026 11 19, 0⟩
private def ref : LoanRef := ⟨"Darlehen A19", "Bank Nord O-1", "Chris K"⟩
private def ctx : ConsumerLoanScope.Context :=
  ⟨ref, day 10, day 26, .concluded, .given .yes, .given .yes, .yes, .yes, .yes⟩
private def basic : Facts :=
  ⟨ctx, .yes, .absent .yes, .absent .yes, .absent .yes, .absent .yes, .absent .yes, .absent .yes,
    ⟨none, .yes⟩, .absent .yes⟩
private def ordinary : LoanCase := ⟨basic, "Kreditakte C19", .contract, .absent .yes⟩
private def proposal : LoanCase := { ordinary with credit := { basic with context := { ctx with stage := .proposed } } }
private def mortgage : LoanCase :=
  { ordinary with credit := { basic with security := .recorded ⟨ref, "Grundschuld A19", .groundLien, .yes⟩ } }
private def old : LoanCase := { ordinary with credit := { basic with context := { ctx with atTime := beforeReform } } }
private def fee : Account := {
  loan := ref, account := "Konto K-41", feeContract := "Entgelt K-41", opened := t 1, agreement := t 3, asOf := day 26,
  regime := .withoutGrantedOverdraft .yes, providerRole := .given .yes, holderRole := .given .yes,
  isCurrentAccount := .yes, knownFeeForAgreedToleranceOfThisOverdraft := .yes, otherApplicationOfCurrentLaw := .yes }
private def overdraft : LoanCase := { ordinary with trigger := .toleratedOverdraftFee fee .yes }
private def report : ReviewRecord :=
  ⟨ref, ordinary.caseId, "Vollständige Prüfung D5", t 8, .yes, .probableContractualPerformance, .unknown⟩
private def rejection : RefusalDecision := ⟨ref, proposal.caseId, "Ablehnung D99", t 4, .yes, .yes⟩
private def send (id : String) (d : Std.Time.Day.Ordinal) : ConsumerLoanPrecontractInformation.Communication :=
  ⟨ref, id, ref.lender, ref.borrower, t d, .yes⟩
private def notification : RefusalNotice := ⟨send "Unverzügliche Ablehnungsmitteilung" 5, rejection.decision, .yes, .yes⟩
private def referral : AdviceReferral :=
  ⟨send "Verweisung an Schuldnerberatung K6" 5, rejection.decision, "Gemeinnützige Schuldnerberatung K6",
    .qualifiedIndependent, .yes, .yes⟩
private def increase : IncreaseRecord :=
  ⟨ref, ordinary.caseId, "Nettobetragserhöhung V21", t 15, some 5000000, some 7000000, .yes, .yes, .no⟩
private def afterContract : IncreasedContract := ⟨increase, .unknown, .yes⟩
private def afterContractUpdated : UpdatedReview :=
  ⟨{ report with completed := t 14 }, .yes, increase.increase, .yes⟩
private def capital : MortgageRenewal :=
  ⟨ref, { ref with loan := "Ursprungsvertrag A18" }, mortgage.caseId, t 1, .newCapital .yes .yes⟩
private def avoidExecution : MortgageRenewal :=
  { capital with kind := .replacesOrSupplements .yes .no .yes }
private def renewal : LoanCase := { mortgage with renewal := .recorded capital }
private def increaseAtRenewal : IncreaseRecord := { increase with legallyRelevantIncreaseAt := t 10 }
private def inability : InabilityKnowledge := ⟨ref, renewal.caseId, t 9, .yes, .yes, .unknown⟩
private def newlyReviewed : RenewalReview := ⟨report, increase.increase, .yes⟩
private def isOpen (b : Branch String) : Bool := !b.supported && !(b.guard.established false)

set_option maxRecDepth 8192
set_option maxHeartbeats 9000000

theorem actualReviewTimeAndProbabilityAreNotAssumedFromClosing :
    (initialDutyRule ordinary).supported = true ∧
    (initialReviewRule ordinary report).supported = true ∧
    (probabilityConditionRule ordinary report).supported = true ∧
    (probabilityConditionRule ordinary { report with performancePrognosis := .notProbable }).guard.established false = true ∧
    isOpen (probabilityConditionRule ordinary { report with performancePrognosis := .unknown }) = true ∧
    (initialReviewRule ordinary { report with completed := t 11 }).guard.established false = true ∧
    isOpen (initialReviewRule ordinary { report with completed := t 10 }) = true ∧
    (initialReviewRule ordinary { report with completed := t 10, completedBeforeLegalTriggerAtSharedTime := .yes }).supported = true ∧
    (initialReviewRule proposal report).supported = true ∧
    (initialReviewRule old report).guard.established false = true ∧
    (initialReviewRule overdraft report).guard.established false = true ∧
    (initialReviewRule overdraft { report with completed := t 2 }).supported = true := by decide

theorem refusalNotificationAndAccessibleDebtCounsellingAreSeparate :
    (refusedNoticeDutyRule proposal rejection).supported = true ∧
    (refusedNoticeRule proposal rejection notification).supported = true ∧
    (refusedNoticeRule proposal rejection { notification with communication := send "Mitteilung vor der Ablehnung" 3 }).guard.established false = true ∧
    (adviceDutyRule proposal rejection).supported = true ∧
    (adviceReferralRule proposal rejection referral).supported = true ∧
    (adviceReferralRule proposal rejection { referral with provider := .lenderOrLoanBroker }).guard.established false = true ∧
    (adviceReferralRule proposal rejection { referral with accessibleToThisBorrower := .no }).guard.established false = true ∧
    isOpen (adviceDutyRule proposal { rejection with counsellingAppropriateForThisBorrower := .unknown }) = true ∧
    (adviceDutyRule mortgage rejection).guard.established false = true ∧
    (refusedNoticeDutyRule ordinary { rejection with occurred := t 11 }).guard.established false = true := by decide

theorem increasedContractAndMortgageOnlyExceptionHaveDistinctOperativeConditions :
    (increaseDutyRule ordinary afterContract).supported = true ∧
    (updatedReviewRule ordinary afterContract afterContractUpdated).supported = true ∧
    (increaseDutyRule ordinary { afterContract with
      record := { increase with increaseAlreadyIncludedInInitialCreditReview := .yes } }).supported = true ∧
    (increaseDutyRule mortgage { afterContract with
      record := { increase with increaseAlreadyIncludedInInitialCreditReview := .yes } }).guard.established false = true ∧
    (alreadyIncludedRule mortgage { afterContract with
      record := { increase with increaseAlreadyIncludedInInitialCreditReview := .yes } }).supported = true ∧
    (increaseDutyRule ordinary { afterContract with
      record := { increase with increasedNetCent := increase.originalNetCent } }).guard.established false = true ∧
    (increaseDutyRule ordinary { afterContract with
      record := { increase with legallyRelevantIncreaseAt := t 9 } }).guard.established false = true ∧
    (alreadyIncludedRule mortgage { afterContract with
      record := { increase with
        legallyRelevantIncreaseAt := t 9
        increaseAlreadyIncludedInInitialCreditReview := .yes } }).guard.established false = true ∧
    (updatedReviewRule ordinary afterContract { afterContractUpdated with
      assessment := { afterContractUpdated.assessment with completed := t 16 } }).guard.established false = true ∧
    isOpen (updatedReviewRule ordinary afterContract { afterContractUpdated with legallyTimelyForTheExactIncrease := .unknown }) = true := by decide

theorem renewalExcludesAutomaticReviewButRetainsSpecificProtectionAndCorrespondence :
    (samePurposeRule renewal capital).supported = true ∧
    (avoidsDefaultRule renewal avoidExecution).supported = true ∧
    (samePurposeRule renewal { capital with
      previous := { capital.previous with borrower := "Andere Person" } }).guard.established false = true ∧
    (initialDutyRule renewal).guard.established false = true ∧
    (renewalRepeatRule renewal capital (.absent .yes)).guard.established false = true ∧
    (renewalRepeatRule renewal capital (.recorded increaseAtRenewal)).supported = true ∧
    (renewalPrognosisRule renewal capital (.recorded increaseAtRenewal) newlyReviewed).supported = true ∧
    (knownInabilityRule renewal capital (.absent .yes) inability).supported = true ∧
    (renewalRepeatRule renewal capital (.recorded { increaseAtRenewal with
      legallyRelevantIncreaseAt := t 11 })).guard.established false = true ∧
    (knownInabilityRule renewal capital (.recorded { increaseAtRenewal with
      legallyRelevantIncreaseAt := t 11 }) inability).supported = true ∧
    (knownInabilityRule renewal capital (.absent .yes) { inability with whenKnown := t 11 }).guard.established false = true ∧
    isOpen (knownInabilityRule renewal capital .unknown inability) = true ∧
    (remediesCorrespondenceRule renewal capital (.absent .yes) inability (.absent .yes)).supported = true ∧
    (remediesCorrespondenceRule renewal capital (.recorded increaseAtRenewal) inability (.absent .yes)).supported = true ∧
    (remediesCorrespondenceRule renewal capital (.recorded increaseAtRenewal) inability (.recorded newlyReviewed)).guard.established false = true := by decide

private def demo (id text : String) (c : LoanCase) (findings : List (Branch String)) (issues : List String := []) : PackageCase :=
  ⟨"KW-" ++ id, text, findings, c.credit.context.evaluationMark, [], issues⟩

def package : Package := {
  id := "consumer-loan-creditworthiness"
  title := "Kreditwürdigkeitsprüfung und qualifizierter Anschluss (§ 505a BGB)"
  cases := [
    demo "EINGEHENDE-PRUEFUNG-VOR-VERTRAG" "Eingehende für genau dieses Darlehen zugeordnete Prüfung vor dem Vertragsschluss mit bezeugter Erfüllungswahrscheinlichkeit."
      ordinary [initialDutyRule ordinary, initialReviewRule ordinary report, probabilityConditionRule ordinary report],
    demo "PRUEFUNG-ERST-NACH-VERTRAG" "Der Darlehensgeber hat die Kreditwürdigkeit ausdrücklich erst nach dem tatsächlichen Vertragsschluss geprüft."
      ordinary [initialReviewRule ordinary { report with completed := t 11 }],
    demo "ERFUELLUNGSWAHRSCHEINLICHKEIT-OFFEN" "Ein tatsächlicher rechtzeitiger Prüfvorgang ist belegt. Das rechtliche Prognoseergebnis ist offen."
      ordinary [initialReviewRule ordinary report, probabilityConditionRule ordinary { report with performancePrognosis := .unknown }],
    demo "UNGUENSTIGE-PROGNOSE" "Die rechtzeitig eingeholte Beurteilung stellt ausdrücklich keine Wahrscheinlichkeit vertragsgemäßer Erfüllung fest."
      ordinary [probabilityConditionRule ordinary { report with performancePrognosis := .notProbable }],
    demo "GLEICHE-ZEITMARKE-OHNE-REIHENFOLGENACHWEIS" "Der feststehende Abschluss und die Prüfung sind mit derselben Marke erfasst. Ihre Reihenfolge ist nicht belegt."
      ordinary [initialReviewRule ordinary { report with completed := t 10 }],
    demo "ABWEICHENDE-ENTGELTABREDE-TATSAECHLICHER-ZEITANKER" "Die Prüfung war vor der Darlehensinanspruchnahme, die konkret vereinbarte Duldungsgebühr lag schon davor."
      overdraft [initialDutyRule overdraft, initialReviewRule overdraft report,
        initialReviewRule overdraft { report with completed := t 2 }],
    demo "ABLEHNUNG-MIT-SCHULDBERATUNG" "Der Darlehensgeber lehnt den genau bezeichneten Vertrag ab, teilt die Entscheidung unverzüglich mit und verweist an eine rechtlich geeignete leicht zugängliche Beratungsstelle."
      proposal [refusedNoticeDutyRule proposal rejection, refusedNoticeRule proposal rejection notification,
        adviceDutyRule proposal rejection, adviceReferralRule proposal rejection referral],
    demo "BERATUNG-NICHT-LEICHT-ZUGAENGLICH" "Die genannte Stelle besitzt rechtlich die erforderliche Qualifikation; ihre leichte Zugänglichkeit für diesen Verbraucher ist widerlegt."
      proposal [adviceDutyRule proposal rejection, adviceReferralRule proposal rejection { referral with accessibleToThisBorrower := .no }],
    demo "IMMOBILIAR-ABLEHNUNG-GESONDERT" "Ein abgelehntes Immobiliar-Verbraucherdarlehen wird in der bezeugten Verfahrenslage hinsichtlich der Mitteilung und der zusätzlichen Verweisung geprüft."
      { mortgage with credit := { mortgage.credit with context := { ctx with stage := .proposed } } }
      [refusedNoticeDutyRule { mortgage with credit := { mortgage.credit with context := { ctx with stage := .proposed } } } rejection,
        adviceDutyRule { mortgage with credit := { mortgage.credit with context := { ctx with stage := .proposed } } } rejection],
    demo "NETTODARLEHEN-DEUTLICH-ERHOEHT" "Der Nettodarlehensbetrag steigt nach bezeugtem Vertragsabschluss rechtlich deutlich. Die aktualisierte Prüfung ist für genau diesen Vorgang dokumentiert."
      ordinary [increaseDutyRule ordinary afterContract, updatedReviewRule ordinary afterContract afterContractUpdated],
    demo "IMMOBILIAR-ERHOEHUNG-SCHON-UNTERSUCHT" "Genau der Erhöhungsbetrag des Immobiliar-Verbraucherdarlehens war in der ursprünglichen Kreditwürdigkeitsprüfung enthalten."
      mortgage [alreadyIncludedRule mortgage { afterContract with
          record := { increase with increaseAlreadyIncludedInInitialCreditReview := .yes } },
        increaseDutyRule mortgage { afterContract with record := { increase with increaseAlreadyIncludedInInitialCreditReview := .yes } }],
    demo "ALLGEMEIN-ERHOEHUNG-SCHON-UNTERSUCHT" "Der gleiche Vorteil wird für die deutliche Erhöhung des Allgemein-Verbraucherdarlehens behauptet."
      ordinary [alreadyIncludedRule ordinary { afterContract with record := { increase with increaseAlreadyIncludedInInitialCreditReview := .yes } },
        increaseDutyRule ordinary { afterContract with record := { increase with increaseAlreadyIncludedInInitialCreditReview := .yes } }],
    demo "IMMOBILIAR-ANGEGEBENE-ERHOEHUNG-LIEGT-VOR-VERTRAG" "Die Ursprungsprüfung erfasste den Betrag. Die als nachträglich bezeichnete Erhöhung ist einen Tag vor dem Darlehensabschluss eingetragen."
      mortgage [alreadyIncludedRule mortgage { afterContract with record := { increase with
        legallyRelevantIncreaseAt := t 9
        increaseAlreadyIncludedInInitialCreditReview := .yes } }],
    demo "AKTUALISIERUNG-ERST-NACH-ERHOEHUNG" "Die Kreditprüfung ist als rechtzeitig bezeichnet, die tatsächliche Fertigstellung liegt aber nach der Erhöhung."
      ordinary [updatedReviewRule ordinary afterContract { afterContractUpdated with
        assessment := { afterContractUpdated.assessment with completed := t 16 } }],
    demo "ANSCHLUSSVERTRAG-GLEICHER-ZWECK-NEUES-KAPITAL" "Ein neuer Vertrag zwischen denselben Parteien räumt neues Kapital für denselben Zweck ein. Der konkret beurteilte Erhöhungsanlass ist vollständig verneint."
      renewal [samePurposeRule renewal capital, initialDutyRule renewal, renewalRepeatRule renewal capital (.absent .yes)],
    demo "ANSCHLUSS-ZUR-ABWENDUNG-DER-VOLLSTRECKUNG" "Der neue Vertrag ersetzt oder ergänzt den konkret zugeordneten ursprünglichen Vertrag zur Abwendung der bezeugten Vollstreckung."
      renewal [avoidsDefaultRule renewal avoidExecution,
        renewalRepeatRule renewal avoidExecution (.recorded increaseAtRenewal)],
    demo "ERNEUTE-PRUEFUNG-IM-QUALIFIZIERTEN-ANSCHLUSS" "Für den gesetzlich beschriebenen Anschluss liegt eine rechtlich deutliche, bisher nicht geprüfte Erhöhung vor. Die Prüfung wurde rechtzeitig aktualisiert und fällt bezeugt positiv aus."
      renewal [renewalRepeatRule renewal capital (.recorded increaseAtRenewal),
        renewalPrognosisRule renewal capital (.recorded increaseAtRenewal) newlyReviewed],
    demo "DAUERHAFTE-UNFAEHIGKEIT-BEREITS-BEKANNT" "Kein erneuter Prüfbedarf. Der Darlehensgeber wusste schon vor dem tatsächlichen Abschluss von der dauerhaften Leistungsunfähigkeit hinsichtlich der konkret bezeichneten Verpflichtungen."
      renewal [knownInabilityRule renewal capital (.absent .yes) inability,
        remediesCorrespondenceRule renewal capital (.absent .yes) inability (.absent .yes)],
    demo "SPAETERE-ERHOEHUNG-IST-KEIN-ANSCHLUSSANLASS" "Beim Neuabschluss ist die dauerhafte Leistungsunfähigkeit bereits bekannt. Eine spätere Erhöhung fällt nicht in die Prüfung bei diesem Neuabschluss."
      renewal [renewalRepeatRule renewal capital (.recorded { increaseAtRenewal with legallyRelevantIncreaseAt := t 11 }),
        knownInabilityRule renewal capital (.recorded { increaseAtRenewal with legallyRelevantIncreaseAt := t 11 }) inability],
    demo "KENNTNIS-ERST-NACH-ABSCHLUSS" "Die dauerhafte Unfähigkeit ist einzeln belegt. Die Kenntnis erlangte der Darlehensgeber erst nach dem neuen Vertragsschluss."
      renewal [knownInabilityRule renewal capital (.absent .yes) { inability with whenKnown := t 11 }],
    demo "ERNEUTE-PRUEFUNG-OBWOHL-ERFORDERLICH-AUSGEBLIEBEN" "Die Prüfung fehlt nach vollständiger Akte trotz bezeugten konkreten Prüfbedarfs. Der Anschlussvertrag wurde tatsächlich abgeschlossen."
      renewal [renewalRepeatRule renewal capital (.recorded increaseAtRenewal),
        remediesCorrespondenceRule renewal capital (.recorded increaseAtRenewal) inability (.absent .yes)],
    demo "VERTRAG-BESTAND-VOR-REFORM" "Der Vertrag bestand vor dem 20. November 2026. Die zeitliche Anwendung der hier erfassten Fassung wird getrennt ausgewiesen."
      old [initialDutyRule old, probabilityConditionRule old report]
      ["Art. 229 § 71 Abs. 2 übernimmt § 505a für diesen Altvertrag nicht. Die vorherige materielle Fassung ist gesondert zu prüfen."]]
}

end Examples

def package : Package := Examples.package

end GermanLegalLean.BGB.ConsumerLoanCreditworthiness
