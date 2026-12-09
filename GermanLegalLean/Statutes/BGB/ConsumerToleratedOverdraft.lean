import GermanLegalLean.Statutes.BGB.ConsumerLoanPrecontractInformation
import GermanLegalLean.Statutes.BGB.OverdraftCounselling

namespace GermanLegalLean.BGB.ConsumerToleratedOverdraft

open AvoidanceGrounds (Moment Observation)
open ConsumerLoanPrecontractInformation (Medium observedConclusion)
open ConsumerLoanScope (Assessment)
open LoanObligations (LoanRef)

abbrev contractSource := "bgb.505.1.1.account-contract-information-on-durable-medium"
abbrev periodicSource := "bgb.505.1.1.periodic-information-on-chosen-medium"
abbrev aboveFacilitySource := "bgb.505.1.2.corresponding-rules-above-agreed-overdraft-facility"
abbrev significantSource := "bgb.505.2.1.prompt-information-for-significant-overdraft-over-one-month"
abbrev adviceSource := "bgb.505.2.2.corresponding-selected-counselling-rules"
abbrev sanctionSource := "bgb.505.3.only-repayment-if-information-or-counselling-duties-breached"
abbrev exclusionSource := "bgb.505.4.1.exclusion-of-listed-general-loan-rules"
abbrev creditReviewSource := "bgb.505.4.2.creditworthiness-before-fee-agreement"
abbrev terminationSource := "bgb.505.5.corresponding-termination-protection"

private def fact (src label : String) (value : Evidence) : Guard := .fact label value [src]
private def mark (o : Observation) : Option Tick := o.when?.bind Moment.tick?
private def equivalentTime (l r : Moment) : Bool := l.noLaterThan r && r.noLaterThan l

private def afterOrAt (next first : Observation) (src label : String) : Guard :=
  match next.when?, first.when? with
  | some n, some f => .check label (f.noLaterThan n)
  | _, _ => fact src label .unknown

private def sameCase (expected given : LoanRef) (account matchedAccount source label : String) (g : Guard) : Guard :=
  if expected == given && account == matchedAccount then g
  else fact source (label ++ " für genau dieses Darlehen und laufende Konto ist offen") .unknown

inductive AccountRegime where
  | withoutGrantedOverdraft (noGrantedFacility : Evidence)
  | aboveGrantedOverdraft (facility : String) (beyondLegallyGrantedLimit : Evidence)
  | unknown | disputed
  deriving Repr

def AccountRegime.applies : AccountRegime → Guard
  | .withoutGrantedOverdraft noFacility =>
    fact contractSource "Zum Zeitpunkt der Entgeltvereinbarung besteht für dieses Konto keine eingeräumte Überziehungsmöglichkeit" noFacility
  | .aboveGrantedOverdraft facility aboveLimit => .all [
      .check "Die bestehende Überziehungsmöglichkeit ist identifiziert" !facility.isEmpty,
      fact aboveFacilitySource "Die Entgeltabrede betrifft die Duldung einer Überziehung jenseits der rechtlich eingeräumten Höhe" aboveLimit]
  | .unknown => fact contractSource "Rechtsverhältnis zur eingeräumten Überziehungsmöglichkeit ist offen" .unknown
  | .disputed => fact contractSource "Rechtsverhältnis zur eingeräumten Überziehungsmöglichkeit ist streitig" .disputed

inductive Part where
  | disclosure | consequences
  deriving BEq, Repr

structure Account where
  loan : LoanRef
  account : String
  feeContract : String
  opened : Observation
  agreement : Observation
  asOf : Moment
  regime : AccountRegime
  providerRole : ConsumerContractScope.RoleEvidence := .given .unknown
  holderRole : ConsumerContractScope.RoleEvidence := .given .unknown
  isCurrentAccount : Evidence := .unknown
  knownFeeForAgreedToleranceOfThisOverdraft : Evidence := .unknown
  otherApplicationOfCurrentLaw : Evidence := .unknown
  existingIndefiniteGeneralLoanUnderPriorLaw : Evidence := .unknown
  deriving Repr

def Account.subject (a : Account) : String := s!"Darlehen {a.loan.loan}, laufendes Konto {a.account}"

def Account.parties (a : Account) : Guard :=
  match a.agreement.when? >>= Moment.tick?, a.asOf.tick? with
  | some t, some asOf => .all [
    a.providerRole.guard a.loan.lender a.feeContract t asOf false,
    a.holderRole.guard a.loan.borrower a.feeContract t asOf true]
  | _, _ => fact contractSource "Rollen bei Abschluss genau dieser Entgeltvereinbarung" .unknown

def Account.basis (a : Account) : Guard := .all [
  .check "Konto, Entgeltvereinbarung, Darlehensbezug und beide Parteien sind konkret bezeichnet"
    (!a.account.isEmpty && !a.feeContract.isEmpty && !a.loan.loan.isEmpty &&
      !a.loan.lender.isEmpty && !a.loan.borrower.isEmpty && a.loan.lender != a.loan.borrower),
  a.agreement.seen a.asOf "Tatsächlicher Abschluss der konkreten Entgeltvereinbarung" [contractSource],
  a.opened.seen a.asOf "Rechtlich bezeichnete Kontoeröffnung" [contractSource],
  afterOrAt a.agreement a.opened contractSource "Entgelt wurde bei oder nach Eröffnung des laufenden Kontos vereinbart",
  a.parties,
  fact contractSource "Die Vereinbarung betrifft ein laufendes Konto und genau die angegebenen Parteien" a.isCurrentAccount,
  fact contractSource "Das Entgelt wurde im zugeordneten Vertrag gerade für die Duldung der bezeichneten Überziehung vereinbart"
    a.knownFeeForAgreedToleranceOfThisOverdraft,
  a.regime.applies]

def Account.version (a : Account) (part : Part) (whenChecked : Observation) (src : String) : Guard :=
  let reform := ConsumerLoanScope.reformCutoff
  .all [a.basis, whenChecked.seen a.asOf "Prüfzeitpunkt im laufenden Konto" [src],
    afterOrAt whenChecked a.agreement src "Beurteilung folgt frühestens der zugrunde liegenden Entgeltvereinbarung",
    fact src "Die im Übrigen einschlägige Fassung ist konkret belegt" a.otherApplicationOfCurrentLaw,
    match a.agreement.when?, whenChecked.when? with
    | some agreed, some t => .all [
        .check "Der konkret geprüfte Vorgang liegt ab dem 20. November 2026" (reform.noLaterThan t),
        if reform.noLaterThan agreed then .top
        else .all [
          .check "Art. 229 § 71 Abs. 2 EGBGB erfasst bei § 505 die Absätze 1 und 2" (part == .disclosure),
          fact src "Fortbestehendes unbefristetes Allgemein-Verbraucherdarlehen nach der bisherigen Rechtslage"
            a.existingIndefiniteGeneralLoanUnderPriorLaw]]
    | _, _ => fact src "Maßgeblicher Abschluss der Entgeltvereinbarung nach Art. 229 § 71 Abs. 1 Satz 3 EGBGB ist offen" .unknown]

def Account.currentView (a : Account) : Observation := .occurred a.asOf

structure RecurringContents where
  nominalInterestAndApplicationTerms : Evidence := .unknown
  appropriateIndexOrReferenceRateIfAny : Evidence := .unknown
  allCostsFromOverdraftAndAdjustmentConditions : Evidence := .unknown
  deriving Repr

def RecurringContents.guard (c : RecurringContents) (src : String) : Guard := .all [
  fact src "Sollzinssatz und Bedingungen für seine Anwendung sind nach Art. 247 § 17 Abs. 1 enthalten"
    c.nominalInterestAndApplicationTerms,
  fact src "Die gegebenenfalls vorhandenen Indizes und Referenzzinssätze sind zutreffend angegeben oder ihr Fehlen ist belegt"
    c.appropriateIndexOrReferenceRateIfAny,
  fact src "Sämtliche ab Überziehung anfallenden Kosten und ihre Anpassungsbedingungen sind aufgenommen"
    c.allCostsFromOverdraftAndAdjustmentConditions]

structure ContractTerms where
  loan : LoanRef
  account : String
  document : String
  medium : Medium
  info : RecurringContents
  identifiedOriginalContractForFee : Evidence := .unknown
  deriving Repr

def ContractTerms.present (c : ContractTerms) (a : Account) : Guard :=
  sameCase a.loan c.loan a.account c.account contractSource "Vertragsangaben" (
    if c.document != a.feeContract then fact contractSource "Tatsächliche Vertragsurkunde mit Entgeltvereinbarung" .unknown
    else if c.identifiedOriginalContractForFee != .yes then
      fact contractSource "Die für die Entgeltvereinbarung maßgebliche tatsächliche Vertragsurkunde ist nicht abschließend zugeordnet"
        (if c.identifiedOriginalContractForFee == .disputed then .disputed else .unknown)
    else .all [
      fact contractSource "Dies ist die für die Entgeltvereinbarung maßgebliche tatsächliche Vertragsurkunde"
        c.identifiedOriginalContractForFee,
      c.medium.durable contractSource, c.info.guard contractSource])

structure Delivery where
  loan : LoanRef
  account : String
  id : String
  creditor : String
  recipient : String
  received : Observation
  legallyReceivedByAccountHolder : Evidence := .unknown
  medium : Medium
  mediumNamedInAccountOpeningAgreement : Evidence := .unknown
  electedByAccountHolder : Evidence := .unknown
  deriving Repr

def Delivery.valid (d : Delivery) (a : Account) (src : String) : Guard :=
  sameCase a.loan d.loan a.account d.account src "Tatsächliche Mitteilung" (.all [
    .check "Genau die bezeichnete Mitteilung des Gläubigers ging an den zugeordneten Darlehensnehmer"
      (!d.id.isEmpty && d.creditor == a.loan.lender && d.recipient == a.loan.borrower),
    d.received.seen a.asOf "Zugang der Mitteilung über die konkret geduldete Überziehung" [src],
    afterOrAt d.received a.agreement src "Mitteilung folgt bei oder nach der maßgeblichen Entgeltvereinbarung",
    fact src "Mitteilung ist dem konkret bezeichneten Darlehensnehmer rechtlich zugegangen" d.legallyReceivedByAccountHolder,
    d.medium.durable src,
    (match d.medium with
     | .paper => .top
     | _ => fact src "Der tatsächlich benutzte andere dauerhafte Datenträger ist im Kontoeröffnungsvertrag benannt"
         d.mediumNamedInAccountOpeningAgreement),
    fact src "Der benutzte zulässige Datenträger entspricht der Wahl des Darlehensnehmers"
      d.electedByAccountHolder])

structure PeriodicReview where
  loan : LoanRef
  account : String
  interval : String
  assessment : Observation
  legallyRelevantRegularInterval : Evidence := .unknown
  deriving Repr

def PeriodicReview.duty (p : PeriodicReview) (a : Account) : Guard :=
  sameCase a.loan p.loan a.account p.account periodicSource "Unterrichtung im regelmäßigen Zeitabstand" (.all [
    a.version .disclosure p.assessment periodicSource,
    .check "Konkret geprüfter regelmäßiger Unterrichtungstermin ist bezeichnet" !p.interval.isEmpty,
    fact periodicSource "Konkret geprüfte Unterrichtung gehört zum nach den beurteilten Umständen regelmäßigen Zeitabstand"
      p.legallyRelevantRegularInterval])

structure PeriodicNotice where
  delivery : Delivery
  forInterval : String
  contents : RecurringContents
  timelyForThisRegularInterval : Evidence := .unknown
  deriving Repr

def PeriodicNotice.complies (n : PeriodicNotice) (a : Account) (p : PeriodicReview) : Guard :=
  if n.forInterval != p.interval then
    fact periodicSource "Mitteilungsbeleg für den geprüften regelmäßigen Unterrichtungstermin" .unknown
  else .all [n.delivery.valid a periodicSource, n.contents.guard periodicSource,
    afterOrAt p.assessment n.delivery.received periodicSource
      "Mitteilung lag am Ende des konkret geprüften Unterrichtungstermins vor",
    fact periodicSource "Mitteilung wurde für genau diesen regelmäßigen Zeitabstand rechtzeitig erteilt"
      n.timelyForThisRegularInterval]

structure OverdraftEpisode where
  loan : LoanRef
  account : String
  id : String
  began : Observation
  checkedAt : Observation
  actualCoveredOverdraft : Evidence := .unknown
  significantWithinThisEpisode : Evidence := .unknown
  continuousThroughAssessment : Evidence := .unknown
  legallyRegular : Evidence := .unknown
  deriving Repr

def OverdraftEpisode.scope (e : OverdraftEpisode) (a : Account) (src : String) : Guard :=
  sameCase a.loan e.loan a.account e.account src "Beurteilte Überziehung" (.all [
    a.version .disclosure e.checkedAt src,
    .check "Konkret beurteilte Überziehung ist mit eigener Kennung bezeichnet" !e.id.isEmpty,
    e.began.seen a.asOf "Tatsächlicher Beginn der bezeichneten Überziehung" [src],
    afterOrAt e.began a.agreement src "Überziehung gehört zeitlich zur qualifizierten Entgeltvereinbarung",
    afterOrAt e.checkedAt e.began src "Die beurteilte tatsächliche Überziehung liegt am Prüfzeitpunkt vor",
    fact src "Eine tatsächliche Überziehung im Anwendungsbereich der konkreten Entgeltabrede ist belegt"
      e.actualCoveredOverdraft])

def OverdraftEpisode.firstAfterMonth (e : OverdraftEpisode) : Option Moment := do
  let start ← e.began.when?
  let endDay ← (Deadlines.evaluate .statute (.period start.day .event (.months 1) .other)).firstAfter?
  return ⟨endDay, 0⟩

def OverdraftEpisode.significantDuty (e : OverdraftEpisode) (a : Account) : Guard := .all [
  e.scope a significantSource,
  fact significantSource "Die konkret beurteilte Überziehung ist erheblich" e.significantWithinThisEpisode,
  fact significantSource "Die erhebliche Überziehung bestand belegbar ununterbrochen über den geprüften Zeitraum"
    e.continuousThroughAssessment,
  match e.firstAfterMonth, e.checkedAt.when? with
  | some first, some now => .check "Am Prüfzeitpunkt dauert die Überziehung länger als einen Kalendermonat"
      (first.noLaterThan now)
  | _, _ => fact significantSource "Beginn und rechtlich maßgebliche Monatsgrenze der erheblichen Überziehung" .unknown]

def OverdraftEpisode.adviceTrigger (e : OverdraftEpisode) (a : Account) : Guard :=
  .all [e.scope a adviceSource,
    fact adviceSource "Für genau diese geduldete Überziehung ist der entsprechend zu beurteilende regelmäßige Verlauf festgestellt"
      e.legallyRegular]

structure EpisodeContents where
  actuallyOverdrawnAndItsAmount : Evidence := .unknown
  applicableNominalInterest : Evidence := .unknown
  possiblePenaltiesCostsAndDefaultInterest : Evidence := .unknown
  dueForRepayment : Evidence := .unknown
  deriving Repr

def EpisodeContents.guard (c : EpisodeContents) : Guard := .all [
  fact significantSource "Vorliegen und Betrag der Überziehung sind zutreffend mitgeteilt" c.actuallyOverdrawnAndItsAmount,
  fact significantSource "Sollzins ist rechtlich zutreffend mitgeteilt" c.applicableNominalInterest,
  fact significantSource "Etwaige Vertragsstrafen, Kosten und Verzugszinsen sind in der erforderlichen Weise mitgeteilt"
    c.possiblePenaltiesCostsAndDefaultInterest,
  fact significantSource "Der Rückzahlungstermin ist in der erforderlichen Weise mitgeteilt" c.dueForRepayment]

structure EpisodeNotice where
  delivery : Delivery
  forEpisode : String
  contents : EpisodeContents
  legallyPromptAfterThreshold : Evidence := .unknown
  deriving Repr

def EpisodeNotice.complies (n : EpisodeNotice) (e : OverdraftEpisode) (a : Account) : Guard :=
  if n.forEpisode != e.id then fact significantSource "Unterrichtung für die genau beurteilte erhebliche Überziehung" .unknown
  else .all [n.delivery.valid a significantSource, n.contents.guard,
    afterOrAt n.delivery.received e.began significantSource "Unterrichtung betrifft die bereits eingetretene konkrete Überziehung",
    match n.delivery.received.when?, e.firstAfterMonth with
    | some received, some triggered => .check "Unterrichtung ist am oder nach dem Auslösen der konkreten Monatsvoraussetzung zugegangen"
        (triggered.noLaterThan received)
    | _, _ => fact significantSource "Zugang und Auslösen der Monatsvoraussetzung sind zeitlich offen" .unknown,
    fact significantSource "Unterrichtung ist nach Eintritt der bezeugten Voraussetzungen rechtlich unverzüglich erfolgt"
      n.legallyPromptAfterThreshold]

/-- Aus § 504a Abs. 3 ist nur Satz 1 vom Verweis erfasst. -/
inductive CounsellingPart where
  | offer | acceptedCounselling | repeat | grantedFacilityOptOut
  deriving Repr

def CounsellingPart.withinCorrespondence : CounsellingPart → Bool
  | .offer | .acceptedCounselling | .repeat => true
  | .grantedFacilityOptOut => false

def CounsellingPart.label : CounsellingPart → String
  | .offer => "§ 504a Abs. 1 BGB"
  | .acceptedCounselling => "§ 504a Abs. 2 BGB"
  | .repeat => "§ 504a Abs. 3 Satz 1 BGB"
  | .grantedFacilityOptOut => "§ 504a Abs. 3 Satz 2 BGB"

structure CounsellingLink where
  loan : LoanRef
  account : String
  targetEpisode : String
  part : CounsellingPart
  appliedToTheExactFacts : Evidence := .unknown
  actualBreachEstablishedAfterCorrespondingReview : Evidence := .unknown
  deriving Repr

def CounsellingLink.eligible (c : CounsellingLink) (e : OverdraftEpisode) (a : Account) : Guard :=
  sameCase a.loan c.loan a.account c.account adviceSource "Nach § 504a entsprechend durchgeführte Beratung" (
    if c.targetEpisode != e.id then fact adviceSource "Beratungsakte für die konkret regelmäßige Überziehung" .unknown
    else .all [e.adviceTrigger a, .check "Nur Abs. 1, Abs. 2 und Abs. 3 Satz 1 sind vom konkreten Verweis erfasst"
        c.part.withinCorrespondence,
      fact adviceSource "Die entsprechende Beratung ist fachlich genau derselben Kontoüberziehung zugeordnet"
        c.appliedToTheExactFacts])

structure TerminationLink where
  loan : LoanRef
  account : String
  procedure : String
  legallyRelevantEndOrReduction : Observation
  correspondsToTheExactToleratedOverdraft : Evidence := .unknown
  deriving Repr

def TerminationLink.eligible (t : TerminationLink) (a : Account) : Guard :=
  sameCase a.loan t.loan a.account t.account terminationSource "Entsprechende Anwendung nach § 504 Abs. 2" (.all [
    a.version .consequences a.currentView terminationSource,
    .check "Beendigung oder Kürzung im bezeichneten Durchsetzungs- und Vertragsumfang ist konkret identifiziert"
      !t.procedure.isEmpty,
    fact terminationSource "Geprüft wird die rechtlich entsprechende Beendigung oder Kürzung genau dieser geduldeten Überziehung"
      t.correspondsToTheExactToleratedOverdraft,
    match t.legallyRelevantEndOrReduction.when? with
    | some ended => afterOrAt (.occurred ended) a.agreement terminationSource
        "Rechtlich bezeugtes Ende betrifft ein bereits begonnenes Überziehungsverhältnis"
    | none => fact terminationSource "Für die entsprechende Anwendung auf das konkrete Ende oder die Kürzung ist eine rechtliche Zeitmarke erforderlich"
        .unknown])

inductive BreachProof where
  | contractual (d : Assessment ContractTerms)
  | periodic (p : PeriodicReview) (n : Assessment PeriodicNotice) (completeReview : Evidence)
  | significant (e : OverdraftEpisode) (n : Assessment EpisodeNotice) (completeReview : Evidence)
  | counselling (e : OverdraftEpisode) (c : CounsellingLink)
  deriving Repr

def BreachProof.establishedViolation (b : BreachProof) (a : Account) : Guard :=
  match b with
  | .contractual d => .all [
      a.version .disclosure a.currentView contractSource,
      .deny (d.guard contractSource "Alle relevanten Vertragsangaben wurden geprüft" (·.present a))]
  | .periodic p n complete => .all [p.duty a,
      fact sanctionSource "Die Akte erfasst alle Unterrichtungen für genau diesen regelmäßigen Zeitabstand" complete,
      .deny (n.guard periodicSource "Eine einschlägige stichhaltige Unterrichtung für diesen regelmäßigen Termin ist belegt"
        (·.complies a p))]
  | .significant e n complete => .all [e.significantDuty a,
      fact sanctionSource "Die Akte erfasst alle einschlägigen Unterrichtungen zur konkret erheblichen Überziehung" complete,
      .deny (n.guard significantSource "Eine beachtliche Unterrichtung für diese erhebliche Überziehung ist belegt"
        (·.complies e a))]
  | .counselling e c => .all [c.eligible e a,
      fact sanctionSource "In genau diesem entsprechend geprüften Beratungszweig ist eine Pflichtverletzung belegt"
        c.actualBreachEstablishedAfterCorrespondingReview]

inductive AffectedRule where
  | bgb (p : Nat)
  | form492 (part : ConsumerLoanScope.FormPart)
  | section491a | section492a | section492b
  | egbgb247a (p : Nat)
  deriving Repr

def AffectedRule.isExcluded : AffectedRule → Bool
  | .section491a | .section492a | .section492b => true
  | .form492 .unsolicited | .form492 .apr => false
  | .form492 _ => true
  | .bgb p => p == 493 || p == 494 || p == 495 || (499 ≤ p && p ≤ 502) || p == 511
  | .egbgb247a p => p == 2 || p == 3

def AffectedRule.label : AffectedRule → String
  | .bgb p => s!"§ {p} BGB"
  | .form492 part => (ConsumerLoanScope.Provision.form part).label
  | .section491a => "§ 491a BGB" | .section492a => "§ 492a BGB" | .section492b => "§ 492b BGB"
  | .egbgb247a p => s!"Art. 247a § {p} EGBGB"

structure LoanLink where
  facts : ConsumerLoanScope.Facts
  account : String
  exactlyToleratedCreditUnderThisFeeAgreement : Evidence := .unknown
  deriving Repr

def LoanLink.currentExcludedScope (l : LoanLink) (a : Account) : Guard :=
  sameCase a.loan l.facts.context.reference a.account l.account exclusionSource "Allgemein-Verbraucherdarlehen zur geduldeten Überziehung" (.all [
    a.version .consequences a.currentView exclusionSource,
    l.facts.general, l.facts.context.formed,
    (observedConclusion l.facts.context).seen a.asOf "Abschluss des konkret zugeordneten Darlehens liegt zum Bewertungszeitpunkt vor" [exclusionSource],
    afterOrAt (observedConclusion l.facts.context) a.agreement exclusionSource
      "Der konkret beurteilte Abschluss erfolgte unter der bereits vereinbarten Entgeltabrede",
    fact exclusionSource "Genau dieses Allgemein-Verbraucherdarlehen kam unter den bezeichneten Voraussetzungen des Absatzes 1 zustande"
      l.exactlyToleratedCreditUnderThisFeeAgreement])

structure CreditworthinessEvent where
  loan : LoanRef
  account : String
  forFeeContract : String
  performed : Observation
  assessedForThisFeeAgreement : Evidence := .unknown
  performedBeforeAtSharedTime : Evidence := .unknown
  deriving Repr

def CreditworthinessEvent.timely (c : CreditworthinessEvent) (a : Account) : Guard :=
  sameCase a.loan c.loan a.account c.account creditReviewSource "Kreditwürdigkeitsprüfung" (
    if c.forFeeContract != a.feeContract then
      fact creditReviewSource "Kreditwürdigkeitsprüfung zur konkreten Entgeltvereinbarung" .unknown
    else .all [
      c.performed.seen a.asOf "Tatsächlich geprüfte Kreditwürdigkeit vor der Entgeltabrede" [creditReviewSource],
      fact creditReviewSource "Die konkret bezeugte Kreditwürdigkeitsprüfung trifft gerade diese Entgeltvereinbarung"
        c.assessedForThisFeeAgreement,
      match c.performed.when?, a.agreement.when? with
      | some checked, some agreed =>
        if equivalentTime checked agreed then
          fact creditReviewSource "Bei gleicher Zeitmarke ist die Kreditwürdigkeitsprüfung vor der Entgeltabrede erfolgt"
            c.performedBeforeAtSharedTime
        else .check "Kreditwürdigkeitsprüfung erfolgte vor der Entgeltvereinbarung" (checked.noLaterThan agreed)
      | _, _ => fact creditReviewSource "Reihenfolge zwischen Kreditwürdigkeitsprüfung und Entgeltvereinbarung" .unknown])

private def branch (id text : String) (a : Account) (sources : List String) (g : Guard)
    (atTime : Option Tick := none) : Branch String :=
  ⟨"tolerated-overdraft-" ++ id, sources, a.subject, text, g, if g.established then atTime else none⟩

def contractDutyRule (a : Account) : Branch String :=
  branch "contract-information-duty" "Die gesetzlich bestimmten Angaben müssen im konkreten Vertrag auf Papier oder einem anderen dauerhaften Datenträger enthalten sein."
    a [contractSource] (a.version .disclosure a.currentView contractSource)

def contractTermsRule (a : Account) (c : ContractTerms) : Branch String :=
  branch "terms-present-on-durable-medium" "Die gesetzlich bestimmten Angaben sind im bezeichneten Vertrag auf einem zulässigen dauerhaften Datenträger enthalten."
    a [contractSource] (.all [(contractDutyRule a).guard, c.present a])

def periodicDutyRule (a : Account) (p : PeriodicReview) : Branch String :=
  branch "regular-information-duty" "Die bezeugt regelmäßig erforderliche Unterrichtung ist auf Papier oder einem im Kontoeröffnungsvertrag benannten dauerhaften Datenträger nach Wahl des Darlehensnehmers zu leisten."
    a [periodicSource] (p.duty a) (mark p.assessment)

def periodicNoticeRule (a : Account) (p : PeriodicReview) (n : PeriodicNotice) : Branch String :=
  branch "regular-information-provided" "Die konkret vorgesehene Unterrichtung ist rechtlich zugeordnet, vollständig und rechtzeitig auf dem gewählten zulässigen Datenträger erteilt."
    a [periodicSource] (.all [p.duty a, n.complies a p]) (mark n.delivery.received)

def aboveFacilityRule (a : Account) : Branch String :=
  branch "respect-existing-facility-limit" "Absatz 1 gilt entsprechend für die konkret vereinbarte Duldung gegen Entgelt bei einer Überziehung über die eingeräumte Obergrenze hinaus."
    a [aboveFacilitySource] (.all [a.version .disclosure a.currentView aboveFacilitySource,
      match a.regime with | .withoutGrantedOverdraft _ => .bottom | _ => a.regime.applies])

def significantDutyRule (a : Account) (e : OverdraftEpisode) : Branch String :=
  branch "significant-over-one-calendar-month" "Die erhebliche Überziehung von mehr als einem Kalendermonat löst die Pflicht zur unverzüglichen Unterrichtung über die bezeichneten Angaben aus."
    a [significantSource] (e.significantDuty a) (mark e.checkedAt)

def significantNoticeRule (a : Account) (e : OverdraftEpisode) (n : EpisodeNotice) : Branch String :=
  branch "prompt-significant-overdraft-notice-provided" "Die vorgeschriebenen Angaben zur erheblichen Überziehung wurden rechtlich unverzüglich auf dem gewählten zulässigen Medium erteilt."
    a [significantSource] (.all [e.significantDuty a, n.complies e a]) (mark n.delivery.received)

def adviceCorrespondenceRule (a : Account) (e : OverdraftEpisode) (c : CounsellingLink) : Branch String :=
  branch ("corresponding-counselling-" ++ c.part.label)
    s!"{c.part.label} gilt für die konkret regelmäßig geduldete Überziehung entsprechend."
    a [adviceSource] (c.eligible e a) (mark e.checkedAt)

def chargeSanctionRule (a : Account) (b : BreachProof) : Branch String :=
  branch "costs-and-interest-barred-after-specific-breach"
    "Für die bezeichnete geduldete Überziehung darf der Darlehensgeber aufgrund des belegten Verstoßes neben der Rückzahlung keine Kosten oder Zinsen verlangen."
    a [sanctionSource] (.all [a.version .consequences a.currentView sanctionSource, b.establishedViolation a])

def statutoryExclusionRule (a : Account) (l : LoanLink) (target : AffectedRule) : Branch String :=
  branch ("excluded-provision-" ++ target.label)
    s!"{target.label} ist auf das konkret unter Absatz 1 zustande gekommene Allgemein-Verbraucherdarlehen ausgeschlossen."
    a [exclusionSource] (.all [l.currentExcludedScope a,
      .check "Der konkret ausgewählte Teil steht im ausdrücklichen gesetzlichen Ausschlusskatalog" target.isExcluded])

def creditworthinessTimeRule (a : Account) (l : LoanLink) : Branch String :=
  branch "creditworthiness-required-before-fee-agreement"
    "Die nach § 505a einschlägige Kreditwürdigkeitsprüfung muss vor Abschluss der konkreten Entgeltvereinbarung erfolgt sein."
    a [creditReviewSource] (l.currentExcludedScope a) (mark a.agreement)

def creditworthinessTimelyRule (a : Account) (l : LoanLink) (c : CreditworthinessEvent) : Branch String :=
  branch "creditworthiness-actually-before-agreement"
    "Die konkret zugeordnete Kreditwürdigkeitsprüfung erfolgte vor Abschluss der Entgeltvereinbarung."
    a [creditReviewSource] (.all [l.currentExcludedScope a, c.timely a]) (mark c.performed)

def terminationCorrespondenceRule (a : Account) (t : TerminationLink) : Branch String :=
  branch "corresponding-protection-for-this-termination-or-reduction"
    "Die rechtlich zugeordnete Beendigung oder Kürzung der konkret geduldeten Überziehung ist nach § 504 Abs. 2 entsprechend zu prüfen."
    a [terminationSource] (t.eligible a)

private def checkedEvidence (g : Guard) : Evidence :=
  if g.established then .yes else if g.established false then .no
  else if g.gaps.any (·.evidence == .disputed) then .disputed else .unknown

theorem checkedEvidenceAffirmsExactlyAProvenGuard (g : Guard) :
    checkedEvidence g = .yes ↔ g.established = true := by
  cases hp : g.established true <;> cases hn : g.established false <;>
    cases hd : g.gaps.any (·.evidence == .disputed) <;> simp [checkedEvidence, hp, hn, hd]

private def startsAtApplicable (a : Account) : Moment :=
  match a.agreement.when? with
  | some atTime => if ConsumerLoanScope.reformCutoff.noLaterThan atTime then atTime else ConsumerLoanScope.reformCutoff
  | none => ConsumerLoanScope.reformCutoff

private def forTermination (a : Account) (t : TerminationLink) : ConsumerOverdraft.Application :=
  .section505 {
    reference := ⟨a.loan, a.account⟩
    origin := a.agreement
    asOf := a.asOf
    equivalentApplicationFrom := startsAtApplicable a
    withinApplicableSection505 := checkedEvidence (a.version .consequences a.currentView terminationSource)
    legallyEligibleTermination := checkedEvidence (t.eligible a) }

private def sameTermination (a : Account) (t : TerminationLink) (f : ConsumerOverdraft.TerminationFacts) : Guard :=
  let cancel := f.cancellation
  if cancel.reference.loan != a.loan || cancel.reference.account != a.account || cancel.id != t.procedure then
    fact terminationSource "Kündigungs- oder Kürzungsakte ist für genau diesen §-505-Vorgang offen" .unknown
  else .all [t.eligible a,
    match t.legallyRelevantEndOrReduction.when? with
    | some valid =>
      if equivalentTime valid cancel.effectiveAt then .top
      else fact terminationSource "Beide Akten weisen für dieselbe Beendigung oder Kürzung verschiedene Wirkungszeiten auf" .disputed
    | none => fact terminationSource "Gemeinsame rechtlich zugeordnete Wirkungszeit bleibt offen" .unknown]

private def withTermination (a : Account) (t : TerminationLink)
    (f : ConsumerOverdraft.TerminationFacts) (k : ConsumerOverdraft.TerminationFacts → Guard) : Guard :=
  .all [sameTermination a t f, k { f with application := forTermination a t }]

def correspondingNoticeDutyRule (a : Account) (t : TerminationLink) (f : ConsumerOverdraft.TerminationFacts) : Branch String :=
  branch "individually-required-termination-notice"
    "Die Mitteilung über genau diese Beendigung oder Kürzung ist nach § 505 Abs. 5 und § 504 Abs. 2 Satz 1 erforderlich."
    a [terminationSource, ConsumerOverdraft.cancellationSource] (withTermination a t f (·.noticeDuty)) (mark f.cancellation.terminated)

def correspondingNoticeSatisfiedRule (a : Account) (t : TerminationLink) (f : ConsumerOverdraft.TerminationFacts) : Branch String :=
  branch "termination-notice-satisfied"
    "Die rechtlich geschuldete Mitteilung zur konkret geduldeten Überziehung erfüllt den anwendbaren Inhalt, Kommunikationsweg und Vorlauf."
    a [terminationSource, ConsumerOverdraft.cancellationSource] (withTermination a t f (·.noticeSatisfied))

def correspondingRepaymentOfferDutyRule (a : Account) (t : TerminationLink)
    (f : ConsumerOverdraft.TerminationFacts) : Branch String :=
  branch "individually-required-repayment-offer"
    "Für den konkret genutzten und von der Beendigung oder Kürzung erfassten Betrag ist nach § 505 Abs. 5 und § 504 Abs. 2 Satz 2 ein Ratenangebot erforderlich."
    a [terminationSource, ConsumerOverdraft.repaymentSource] (withTermination a t f (·.repaymentOfferDuty))

def correspondingRepaymentOfferSatisfiedRule (a : Account) (t : TerminationLink)
    (f : ConsumerOverdraft.TerminationFacts) : Branch String :=
  branch "corresponding-repayment-offer-satisfied"
    "Das bezeugte Angebot für den betroffenen Betrag erfüllt die Anforderungen an zwölf gleich hohe Monatsraten, Sollzins, Umfang und Zeitbindung."
    a [terminationSource, ConsumerOverdraft.repaymentSource] (withTermination a t f (·.repaymentOfferSatisfied))

private def withCounselling (a : Account) (e : OverdraftEpisode) (l : CounsellingLink)
    (f : OverdraftCounselling.CounsellingFacts) (k : OverdraftCounselling.CounsellingFacts → Guard) : Guard :=
  let sr := adviceSource
  let reference : ConsumerOverdraft.AccountRef := ⟨a.loan, a.account⟩
  if f.trigger.reference != reference || f.trigger.id != e.id then
    fact sr "Der Beratungsauslöser ist für genau die konkret beurteilte Überziehung offen" .unknown
  else match e.checkedAt.when? with
  | none => fact sr "Beratungsprüfung ist zeitlich demselben beurteilten Auslöser noch nicht zugeordnet" .unknown
  | some atTime =>
    if !equivalentTime atTime f.trigger.checkedAt then
      fact sr "Beide Akten bezeichnen für den konkreten Beratungsauslöser verschiedene Prüfzeitpunkte" .disputed
    else
      let qualification := e.adviceTrigger a
      let application : ConsumerOverdraft.Application := .section505 {
        reference := reference
        origin := a.agreement
        asOf := a.asOf
        equivalentApplicationFrom := startsAtApplicable a
        withinApplicableSection505 := checkedEvidence (a.version .disclosure e.checkedAt sr)
        legallyRegularOverrun := checkedEvidence qualification }
      let trigger := { f.trigger with basis := .section505 ⟨reference, atTime, checkedEvidence qualification⟩ }
      .all [l.eligible e a, k { f with application := application, trigger := trigger }]

def correspondingCounsellingDutyRule (a : Account) (e : OverdraftEpisode) (l : CounsellingLink)
    (f : OverdraftCounselling.CounsellingFacts) : Branch String :=
  branch ("corresponding-counselling-duty-" ++ l.part.label)
    s!"Die zum konkreten Beratungsauslöser zugeordnete Pflicht aus {l.part.label} folgt über § 505 Abs. 2 Satz 2."
    a [adviceSource] (withCounselling a e l f (fun target =>
      match l.part with
      | .offer => target.initialOfferDuty
      | .acceptedCounselling => target.counsellingDuty
      | .repeat => target.repeatDuty
      | .grantedFacilityOptOut => .bottom))
    (mark e.checkedAt)

def correspondingOfferFormRule (a : Account) (e : OverdraftEpisode) (l : CounsellingLink)
    (f : OverdraftCounselling.CounsellingFacts) : Branch String :=
  branch "corresponding-counselling-offer-form"
    "Das konkrete Beratungsangebot für die geduldete Überziehung erfolgte in Textform auf dem bezeugten üblichen Kommunikationsweg."
    a [adviceSource, OverdraftCounselling.offerFormSource]
    (withCounselling a e l f (·.offerFormSatisfied))

namespace Examples

private def nov (d : Std.Time.Day.Ordinal) : Moment := ⟨Std.Time.PlainDate.ofYearMonthDayClip 2026 11 d, 0⟩
private def dec (d : Std.Time.Day.Ordinal) : Moment := ⟨Std.Time.PlainDate.ofYearMonthDayClip 2026 12 d, 0⟩
private def jan (d : Std.Time.Day.Ordinal) : Moment := ⟨Std.Time.PlainDate.ofYearMonthDayClip 2027 1 d, 0⟩
private def loan : LoanRef := ⟨"Darlehen Konto D-52", "Bank D", "Rita T"⟩
private def account : Account := {
  loan := loan, account := "Konto 52", feeContract := "Entgeltvereinbarung D52",
  opened := .occurred (nov 1), agreement := .occurred (dec 2), asOf := jan 15,
  regime := .withoutGrantedOverdraft .yes, providerRole := .given .yes, holderRole := .given .yes,
  isCurrentAccount := .yes, knownFeeForAgreedToleranceOfThisOverdraft := .yes, otherApplicationOfCurrentLaw := .yes }
private def earlierAgreement : Account :=
  { account with agreement := .occurred (nov 19), existingIndefiniteGeneralLoanUnderPriorLaw := .yes }
private def atCutoff : Account := { account with agreement := .occurred (nov 20) }
private def above : Account := { account with regime := .aboveGrantedOverdraft "Eingeräumte Linie L52" .yes }
private def recurring : RecurringContents := ⟨.yes, .yes, .yes⟩
private def contractTerms : ContractTerms := ⟨loan, account.account, account.feeContract, .paper, recurring, .yes⟩
private def periodic : PeriodicReview := ⟨loan, account.account, "Regeltermin 20.12.", .occurred (dec 20), .yes⟩
private def send (id : String) (when : Moment) : Delivery :=
  ⟨loan, account.account, id, loan.lender, loan.borrower, .occurred when, .yes, .paper, .unknown, .yes⟩
private def regularNotice : PeriodicNotice := ⟨send "Regelmitteilung R52" (dec 19), periodic.interval, recurring, .yes⟩
private def durable : Form.DeclarationFacts :=
  { readable := .yes, declarantNamed := .yes, declarationOnMedium := .yes, personallyAddressed := .yes,
    sufficientlyAccessibleRetention := .yes, unchangedReproduction := .yes }
private def portal : PeriodicNotice :=
  { regularNotice with delivery := { regularNotice.delivery with
    medium := .other "Archiv für Konto 52" durable
    mediumNamedInAccountOpeningAgreement := .yes } }
private def significant : OverdraftEpisode :=
  ⟨loan, account.account, "Überziehung E52", .occurred (dec 5), .occurred (jan 6), .yes, .yes, .yes, .yes⟩
private def warning : EpisodeNotice :=
  ⟨send "Unverzüglicher Hinweis Ü52" (jan 6), significant.id, ⟨.yes, .yes, .yes, .yes⟩, .yes⟩
private def counsel : CounsellingLink := ⟨loan, account.account, significant.id, .offer, .yes, .no⟩
private def term : TerminationLink := ⟨loan, account.account, "Kürzungsvorgang D52", .occurred (jan 28), .yes⟩
private def ctx : ConsumerLoanScope.Context :=
  ⟨loan, dec 2, jan 15, .concluded, .given .yes, .given .yes, .yes, .yes, .yes⟩
private def scope : ConsumerLoanScope.Facts :=
  ⟨ctx, .yes, .absent .yes, .absent .yes, .absent .yes, .absent .yes, .absent .yes, .absent .yes,
    ⟨none, .yes⟩, .absent .yes⟩
private def link : LoanLink := ⟨scope, account.account, .yes⟩
private def assessment : CreditworthinessEvent := ⟨loan, account.account, account.feeContract, .occurred (dec 1), .yes, .unknown⟩
private def accountRef : ConsumerOverdraft.AccountRef := ⟨loan, account.account⟩
private def cancellation : ConsumerOverdraft.Cancellation :=
  ⟨accountRef, term.procedure, loan.lender, loan.borrower, .reduction 20000, .occurred (dec 18), jan 28, .yes, .yes⟩
private def cancellationNotice : ConsumerOverdraft.CancellationNotice :=
  ⟨accountRef, term.procedure, loan.borrower, loan.lender, .occurred (dec 20), .paper,
    .yes, .yes, .unknown, .yes, .noneRequired .yes, .unknown⟩
private def drawn : ConsumerOverdraft.DrawnAmount :=
  ⟨accountRef, term.procedure, .occurred (jan 4), 120000, 100000, "EUR-Cent", .yes, .yes, .unknown⟩
private def repayment : ConsumerOverdraft.RepaymentOffer :=
  ⟨accountRef, term.procedure, loan.lender, loan.borrower, .occurred (jan 7), 100000, "EUR-Cent",
    12, .yes, .yes, .yes, .unknown, .unknown, .unknown⟩
private def mappedTermination : ConsumerOverdraft.TerminationFacts :=
  ⟨forTermination account term, cancellation, .recorded cancellationNotice, .recorded drawn, .absent .yes,
    .recorded repayment, .absent .yes⟩
private def counsellingTrigger : OverdraftCounselling.TriggerRecord :=
  ⟨accountRef, significant.id, jan 6, .withoutQuarterlyClosing .yes, .unresolved⟩
private def counsellingOffer : OverdraftCounselling.AdviceOffer :=
  ⟨accountRef, significant.id, "Beratungsangebot A52", loan.lender, loan.borrower, .occurred (jan 7),
    durable, .yes, .yes, .unknown, .yes⟩
private def earlierOffer : OverdraftCounselling.EarlierOffer :=
  ⟨accountRef, { counsellingOffer with
    trigger := "Frühere Überziehung"
    offer := "Früheres Angebot"
    received := .occurred (dec 15) }, .yes, .yes⟩
private def optsOut : OverdraftCounselling.OptOut :=
  ⟨accountRef, loan.borrower, jan 15, .occurred (jan 2), .yes, .yes⟩
private def mappedAdvice : OverdraftCounselling.CounsellingFacts := {
  application := forTermination account term
  trigger := counsellingTrigger
  offer := .recorded counsellingOffer
  earlier := .absent .yes }
private def mappedRepeat : OverdraftCounselling.CounsellingFacts :=
  { mappedAdvice with
    earlier := .recorded earlierOffer
    optOut := .recorded optsOut
    renewedConditions := .yes }
private def openBranch (b : Branch String) : Bool := !b.supported && !(b.guard.established false)

set_option maxRecDepth 8192
set_option maxHeartbeats 6200000

theorem accountVariantsAndSelectedMediumRequireTheConcreteLegalEvidence :
    (contractTermsRule account contractTerms).supported = true ∧
    (contractTermsRule above contractTerms).supported = true ∧
    (aboveFacilityRule above).supported = true ∧
    (aboveFacilityRule account).guard.established false = true ∧
    (aboveFacilityRule { above with regime := .aboveGrantedOverdraft "Linie 52" .no }).guard.established false = true ∧
    openBranch (aboveFacilityRule { account with regime := .unknown }) = true ∧
    (periodicNoticeRule account periodic regularNotice).supported = true ∧
    (periodicNoticeRule account periodic portal).supported = true ∧
    (periodicNoticeRule account periodic
      { portal with delivery := { portal.delivery with mediumNamedInAccountOpeningAgreement := .no } }).guard.established false = true ∧
    (periodicNoticeRule account periodic
      { regularNotice with delivery := { regularNotice.delivery with electedByAccountHolder := .no } }).guard.established false = true ∧
    openBranch (periodicNoticeRule account periodic { regularNotice with forInterval := "Anderer Zeitraum" }) = true := by decide

theorem significantAndRegularOverdraftHaveDifferentTriggersAndCorrectSanctions :
    (significant.firstAfterMonth.bind Moment.tick?) = (jan 6).tick? ∧
    (significantDutyRule account { significant with checkedAt := .occurred (jan 5) }).guard.established false = true ∧
    (significantDutyRule account significant).supported = true ∧
    (significantNoticeRule account significant warning).supported = true ∧
    (significantNoticeRule account significant { warning with delivery := send "Hinweis vor Monatsablauf" (jan 5) }).guard.established false = true ∧
    (adviceCorrespondenceRule account { significant with significantWithinThisEpisode := .no } counsel).supported = true ∧
    (adviceCorrespondenceRule account significant { counsel with part := .repeat }).supported = true ∧
    (adviceCorrespondenceRule account significant { counsel with part := .grantedFacilityOptOut }).guard.established false = true ∧
    (chargeSanctionRule account (.significant significant (.absent .yes) .yes)).supported = true ∧
    openBranch (chargeSanctionRule account (.significant significant (.absent .yes) .unknown)) = true ∧
    (chargeSanctionRule account (.counselling significant
      { counsel with actualBreachEstablishedAfterCorrespondingReview := .yes })).supported = true := by decide

theorem legalVersionAnchorsTheFeeAgreementAndPreservesOnlyNamedRules :
    (contractDutyRule earlierAgreement).supported = true ∧
    (significantDutyRule earlierAgreement significant).supported = true ∧
    (chargeSanctionRule earlierAgreement (.contractual (.absent .yes))).guard.established false = true ∧
    (terminationCorrespondenceRule earlierAgreement term).guard.established false = true ∧
    (statutoryExclusionRule earlierAgreement link (.bgb 499)).guard.established false = true ∧
    (chargeSanctionRule atCutoff (.contractual (.absent .yes))).supported = true ∧
    (terminationCorrespondenceRule atCutoff term).supported = true ∧
    (statutoryExclusionRule atCutoff link (.bgb 499)).supported = true ∧
    (statutoryExclusionRule account link (.form492 .index)).supported = true ∧
    (statutoryExclusionRule account link (.form492 .unsolicited)).guard.established false = true ∧
    (statutoryExclusionRule account link (.egbgb247a 3)).supported = true ∧
    (statutoryExclusionRule account link (.bgb 498)).guard.established false = true ∧
    (creditworthinessTimelyRule account link assessment).supported = true ∧
    (creditworthinessTimelyRule account link { assessment with performed := .occurred (dec 3) }).guard.established false = true ∧
    openBranch (creditworthinessTimelyRule account link { assessment with performed := .occurred (dec 2) }) = true ∧
    (creditworthinessTimelyRule account link { assessment with
      performed := .occurred (dec 2)
      performedBeforeAtSharedTime := .yes }).supported = true := by decide

theorem correspondingRulesForExactAccountRetainDifferentTemporalAndMaterialLimits :
    (correspondingNoticeDutyRule account term mappedTermination).supported = true ∧
    (correspondingNoticeSatisfiedRule account term mappedTermination).supported = true ∧
    (correspondingRepaymentOfferDutyRule account term mappedTermination).supported = true ∧
    (correspondingRepaymentOfferSatisfiedRule account term mappedTermination).supported = true ∧
    openBranch (correspondingNoticeDutyRule account { term with procedure := "Andere Kündigung" } mappedTermination) = true ∧
    openBranch (correspondingNoticeDutyRule account { term with legallyRelevantEndOrReduction := .occurred (jan 29) } mappedTermination) = true ∧
    (correspondingNoticeDutyRule earlierAgreement term mappedTermination).guard.established false = true ∧
    (correspondingCounsellingDutyRule earlierAgreement significant counsel mappedAdvice).supported = true ∧
    (correspondingOfferFormRule account significant counsel mappedAdvice).supported = true ∧
    (correspondingCounsellingDutyRule account significant { counsel with part := .repeat } mappedRepeat).supported = true ∧
    (correspondingCounsellingDutyRule account significant { counsel with part := .grantedFacilityOptOut } mappedRepeat).guard.established false = true ∧
    openBranch (correspondingCounsellingDutyRule account significant counsel
      { mappedAdvice with trigger := { counsellingTrigger with id := "Andere Episode" } }) = true := by decide

private def demo (id description : String) (a : Account) (findings : List (Branch String))
    (issues : List String := []) : PackageCase :=
  ⟨"GUE-" ++ id, description, findings, a.asOf.tick?, [], issues⟩

def package : Package := {
  id := "consumer-tolerated-overdraft"
  title := "Geduldete Überziehung (§ 505 BGB)"
  cases := [
    demo "KONTO-OHNE-EINGERAEUMTE-LINIE" "Ein Entgelt für die Duldung einer Überziehung des laufenden Kontos ohne eingeräumte Überziehungsmöglichkeit ist vereinbart. Die Vertragsangaben sind auf Papier aufgezeichnet."
      account [contractDutyRule account, contractTermsRule account contractTerms, periodicDutyRule account periodic],
    demo "DULDUNG-UEBER-EINGERAEUMTE-GRENZE" "Für ein Konto mit Kreditlinie wurde ein Entgelt speziell für die Duldung oberhalb der konkreten Grenze vereinbart."
      above [aboveFacilityRule above, contractTermsRule above contractTerms, periodicDutyRule above periodic],
    let a := { above with regime := .aboveGrantedOverdraft "Linie 52" .no }
    demo "NUR-INANSPRUCHNAHME-INNERHALB-DER-LINIE" "Die betrachtete Nutzung hält sich nachweislich innerhalb der eingeräumten Kreditlinie."
      a [aboveFacilityRule a, contractDutyRule a],
    demo "GEWAEHLTES-VERTRAGLICHES-ARCHIV" "Die regelmäßige und vollständig qualifizierte Mitteilung ging im vom Darlehensnehmer gewählten, bei Kontoeröffnung benannten dauerhaften Archiv zu."
      account [periodicNoticeRule account periodic portal],
    demo "DAUERHAFTES-ARCHIV-ABER-NICHT-BENANNT" "Das Archiv ist dauerhaft und ausgewählt. Es wurde im Kontoeröffnungsvertrag nicht benannt."
      account [periodicNoticeRule account periodic { portal with delivery := { portal.delivery with mediumNamedInAccountOpeningAgreement := .no } }],
    demo "PAPIER-NICHT-GEWAEHLT" "Eine Mitteilung auf Papier ist zugegangen. Die Wahl des Verbrauchers fiel auf den vertraglich benannten anderen Träger."
      account [periodicNoticeRule account periodic { regularNotice with delivery := { regularNotice.delivery with electedByAccountHolder := .no } }],
    demo "ERHEBLICH-GENAU-BIS-MONATSGRENZE" "Erhebliche Duldung ist bis zum letzten Tag des rechtlich gerechneten ersten Monats belegt."
      account [significantDutyRule account { significant with checkedAt := .occurred (jan 5) }],
    demo "ERHEBLICH-UEBER-MONATSGRENZE-MIT-UNTERRICHTUNG" "Die erhebliche Überziehung besteht nach Ablauf eines Kalendermonats fort. Am ersten maßgeblichen Tag erfolgt die vollständige unverzügliche Mitteilung."
      account [significantDutyRule account significant, significantNoticeRule account significant warning],
    demo "UNTERRICHTUNG-VOR-QUALIFIZIERTEM-EREIGNIS" "Die ausgewiesene Mitteilung lag vor dem Auslösen der konkret beurteilten Dauerpflicht."
      account [significantNoticeRule account significant { warning with delivery := send "Vor Monatsende" (jan 5) }],
    demo "REGELMAESSIG-ABER-NICHT-ERHEBLICH" "Die Kontoüberziehung ist nach bezeugter Auslegung regelmäßig. Erheblichkeit für die gesonderte Monatsregel ist ausdrücklich verneint."
      account [significantDutyRule account { significant with significantWithinThisEpisode := .no },
        adviceCorrespondenceRule account { significant with significantWithinThisEpisode := .no } counsel],
    demo "BERATUNG-NUR-VOM-TATSAECHLICHEN-VERWEIS-ERFASSTE-TEILE" "Die Verweisung erfasst § 504a Abs. 3 Satz 1 zur Wiederholung. Für einen pauschal übernommenen Opt-out ist kein gesetzlicher Verweis gegeben."
      account [adviceCorrespondenceRule account significant { counsel with part := .repeat },
        adviceCorrespondenceRule account significant { counsel with part := .grantedFacilityOptOut }],
    demo "UNTERRICHTUNG-AUSGEBLIEBEN-KEINE-KOSTEN-ODER-ZINSEN" "In der vollständigen Zustellakte fehlt für die erhebliche Überziehung trotz fälliger Pflicht eine qualifizierte Mitteilung."
      account [significantDutyRule account significant, chargeSanctionRule account (.significant significant (.absent .yes) .yes)],
    demo "MITTEILUNGSAKTE-OFFEN" "Für die rechtlich feststehende erhebliche Überziehung liegt das ausgewertete Zustellverzeichnis nur unvollständig vor."
      account [chargeSanctionRule account (.significant significant (.absent .yes) .unknown)],
    demo "BERATUNGSVERLETZUNG-SACHLICH-ZUGEORDNET" "Für die regelmäßig geduldete Überziehung steht in der sachlich zugeordneten Prüfung eine Verletzung des gesetzlich entsprechend anwendbaren Beratungszweigs fest."
      account [adviceCorrespondenceRule account significant counsel, chargeSanctionRule account (.counselling significant
        { counsel with actualBreachEstablishedAfterCorrespondingReview := .yes })],
    demo "AUSSCHLUSSKATALOG-MIT-FORM-UND-AUSNAHMEN" "Der Katalog wird für § 492 Absatz 7 und Absatz 8, § 499, § 498 sowie Art. 247a § 3 am selben konkreten Allgemein-Verbraucherdarlehen verglichen."
      account [statutoryExclusionRule account link (.form492 .index), statutoryExclusionRule account link (.form492 .unsolicited),
        statutoryExclusionRule account link (.bgb 499), statutoryExclusionRule account link (.bgb 498),
        statutoryExclusionRule account link (.egbgb247a 3)],
    demo "KREDITWUERDIGKEIT-VOR-ENTGELTABREDE" "Die zugeordnete Kreditwürdigkeitsprüfung fand am Tag vor der Entgeltvereinbarung statt."
      account [creditworthinessTimeRule account link, creditworthinessTimelyRule account link assessment],
    demo "KREDITWUERDIGKEIT-ERST-SPAETER" "Die rechtlich zugeordnete Kreditwürdigkeitsprüfung erfolgte erst einen Tag nach der konkreten Entgeltvereinbarung."
      account [creditworthinessTimelyRule account link { assessment with performed := .occurred (dec 3) }],
    demo "KREDITWUERDIGKEIT-GLEICHE-ZEITMARKE-OFFEN" "Prüfung und Entgeltvereinbarung haben dieselbe grobe Zeitmarke. Für ihre Reihenfolge fehlt der rechtliche Beleg."
      account [creditworthinessTimelyRule account link { assessment with performed := .occurred (dec 2) }],
    demo "KUERZUNG-IM-GEDULDETEN-BEREICH" "Die konkrete Kürzung der geduldeten Überziehung ist rechtlich der Anwendung von § 504 Absatz 2 zugeordnet."
      account [terminationCorrespondenceRule account term],
    demo "DIREKTER-ANSCHLUSS-30-TAGE-UND-ZWOELF-RATEN"
      "Eine konkrete Teilkündigung der geduldeten Überziehung wird rechtlich zugeordnet. Nach beobachteter betroffener Nutzung folgen rechtzeitige Mitteilung und ein geeignetes Angebot in zwölf Monatsraten."
      account [correspondingNoticeDutyRule account term mappedTermination, correspondingNoticeSatisfiedRule account term mappedTermination,
        correspondingRepaymentOfferDutyRule account term mappedTermination, correspondingRepaymentOfferSatisfiedRule account term mappedTermination],
    demo "WIDERSPRUECHLICHE-KUERZUNGSMARKEN"
      "Beide Akten bezeichnen genau dieselbe Kürzung, nennen aber abweichende rechtliche Wirksamkeitszeitpunkte."
      account [correspondingNoticeDutyRule account { term with legallyRelevantEndOrReduction := .occurred (jan 29) } mappedTermination],
    demo "DIREKTER-BERATUNGSANSCHLUSS-UND-ALTFALL"
      "Für den unbefristeten Altvertrag führt festgestellte regelmäßige geduldete Überziehung zum bezeugten ersten Beratungstatbestand. Derselbe Altvertrag übernimmt die aktuelle Kündigungsverweisung nicht."
      earlierAgreement [correspondingCounsellingDutyRule earlierAgreement significant counsel mappedAdvice,
        correspondingOfferFormRule earlierAgreement significant counsel mappedAdvice,
        correspondingNoticeDutyRule earlierAgreement term mappedTermination],
    demo "WIEDERHOLUNG-TROTZ-FUER-GEWAEHRTE-LINIE-MODELLIERTER-ERKLAERUNG"
      "Bei erneut festgestellter geduldeter Überziehung ist das nicht angenommene frühere Angebot belegt. Die Erklärung zur Abwahl wird für die Prüfung der ausdrücklich nur in Satz 1 übernommenen Wiederholung nicht als Sperre behandelt."
      account [correspondingCounsellingDutyRule account significant { counsel with part := .repeat } mappedRepeat,
        correspondingCounsellingDutyRule account significant { counsel with part := .grantedFacilityOptOut } mappedRepeat],
    demo "ALTVEREINBARUNG-19-NOVEMBER" "Das Entgelt wurde am 19. November vereinbart. Die später ausgenutzte Überziehung fällt unter einen fortbestehenden unbefristeten Allgemein-Verbraucherdarlehensvertrag."
      earlierAgreement [contractDutyRule earlierAgreement, significantDutyRule earlierAgreement significant,
        chargeSanctionRule earlierAgreement (.contractual (.absent .yes)),
        statutoryExclusionRule earlierAgreement link (.bgb 499), terminationCorrespondenceRule earlierAgreement term]
      ["Die Übergangsregel übernimmt für den konkret bezeichneten Altvertrag Absatz 1 und 2. Die älteren Rechtsfolgen der Absätze 3 bis 5 sind gesondert anzuwenden."],
    demo "ENTGELTABREDE-GENAU-AM-STICHTAG" "Das Entgelt wird am 20. November vereinbart. Das Konto bestand vorher bereits. Die vollständig geprüfte Vertragsakte weist die Pflichtangaben ausdrücklich nicht auf."
      atCutoff [contractDutyRule atCutoff, chargeSanctionRule atCutoff (.contractual (.absent .yes)),
        statutoryExclusionRule atCutoff link (.bgb 499), terminationCorrespondenceRule atCutoff term]]
}

end Examples

def package : Package := Examples.package

end GermanLegalLean.BGB.ConsumerToleratedOverdraft
