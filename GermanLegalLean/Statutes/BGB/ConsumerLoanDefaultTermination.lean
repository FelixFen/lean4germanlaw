import GermanLegalLean.Statutes.BGB.ConsumerLoanFormAndContent
import GermanLegalLean.Statutes.BGB.ConsumerLoanForbearance

namespace GermanLegalLean.BGB.ConsumerLoanDefaultTermination

open AvoidanceGrounds (Moment Observation)
open ConsumerLoanPrecontractInformation (observedConclusion)
open ConsumerLoanFormAndContent (LaterNotice postContractMediumSatisfiedRule)
open ConsumerLoanScope (Facts Assessment)
open LoanObligations (LoanRef)

abbrev restrictionSource := "bgb.498.1.1.termination-restricted-for-instalment-loan"
abbrev successiveSource := "bgb.498.1.1.1a.default-on-two-consecutive-instalments"
abbrev thresholdSource := "bgb.498.1.1.1b.term-dependent-nominal-principal-threshold"
abbrev demandSource := "bgb.498.1.1.2.ineffective-two-week-demand-with-acceleration-warning"
abbrev conversationSource := "bgb.498.1.2.offer-discussion-by-deadline-setting"
abbrev forbearanceSource := "bgb.498.1.3.offer-owed-forbearance-by-deadline-setting"
abbrev mortgageSource := "bgb.498.2.mortgage-threshold-of-two-and-a-half-percent"

private def fact (src label : String) (e : Evidence) : Guard := .fact label e [src]

private def atOrAfter (later earlier : Observation) (src label : String) : Guard :=
  match later.when?, earlier.when? with
  | some after, some before => .check label (before.noLaterThan after)
  | _, _ => fact src label .unknown

private def mark (o : Observation) : Option Tick := o.when?.bind Moment.tick?

inductive AgreedDuration where
  | upToThreeYears | moreThanThreeYears | unknown | disputed
  deriving Repr

structure InstalmentPlan where
  loan : LoanRef
  planId : String
  legallyAgreedRepaymentInInstalments : Evidence := .unknown
  principalCent : Option Nat := none
  exactNominalPrincipalOfThisLoan : Evidence := .unknown
  duration : AgreedDuration := .unknown
  deriving Repr

def InstalmentPlan.scope (p : InstalmentPlan) (f : Facts) : Guard :=
  f.context.sameLoan p.loan restrictionSource "Teilzahlungsplan" (.all [
    .check "Teilzahlungsplan für das zugeordnete Darlehen ist bezeichnet" !p.planId.isEmpty,
    fact restrictionSource "Das konkrete Darlehen ist aufgrund einer bezeugten Regelung in Teilzahlungen zu tilgen"
      p.legallyAgreedRepaymentInInstalments])

def InstalmentPlan.requiredPerMille (p : InstalmentPlan) (mortgage : Bool) : Option Nat :=
  if mortgage then some 25
  else match p.duration with
    | .upToThreeYears => some 100
    | .moreThanThreeYears => some 50
    | .unknown | .disputed => none

def InstalmentPlan.durationGuard (p : InstalmentPlan) (mortgage : Bool) : Guard :=
  if mortgage then .top
  else fact thresholdSource "Rechtlich ermittelte Vertragslaufzeit erlaubt die Zuordnung bis zu drei Jahren oder darüber"
    (match p.duration with | .unknown => .unknown | .disputed => .disputed | _ => .yes)

structure InstalmentDefault where
  planId : String
  instalment : String
  index : Nat
  due : Observation
  unpaidCent : Nat
  isIdentifiedDueInstalment : Evidence := .unknown
  inPaymentDefaultAtAssessment : Evidence := .unknown
  deriving Repr

def InstalmentDefault.atTime (r : InstalmentDefault) (p : InstalmentPlan) (whenChecked : Observation) : Guard :=
  .all [
    .check "Rate mit fester Ordnungsnummer gehört zum konkret bezeichneten Plan" (r.planId == p.planId && !r.instalment.isEmpty),
    fact successiveSource "Dies ist die rechtlich geschuldete Teilzahlung an genau dieser Stelle des Plans" r.isIdentifiedDueInstalment,
    atOrAfter whenChecked r.due successiveSource "Rechtlich fällige Rate liegt zeitlich spätestens bei der Rückstandsprüfung",
    .check "Von der konkreten Rate ist mindestens ein Cent unbezahlt" (0 < r.unpaidCent),
    fact successiveSource "Mit genau dem offenen Teil dieser Rate befindet sich der Darlehensnehmer zum Prüftermin nach § 286 im Verzug"
      r.inPaymentDefaultAtAssessment]

structure Arrears where
  loan : LoanRef
  planId : String
  checkedAt : Observation
  first : InstalmentDefault
  next : InstalmentDefault
  totalCent : Option Nat := none
  amountActuallyInDefaultForThisLoanAtTime : Evidence := .unknown
  deriving Repr

def Arrears.scope (a : Arrears) (f : Facts) (p : InstalmentPlan) : Guard :=
  f.context.sameLoan a.loan restrictionSource "Rückstandsakte" (.all [p.scope f,
    .check "Rückstandsakte gehört zum einschlägigen Teilzahlungsplan" (a.planId == p.planId),
    a.checkedAt.seen f.context.asOf "Beide Raten und der Gesamtrückstand am beurteilten Zeitpunkt" [restrictionSource],
    atOrAfter a.checkedAt (observedConclusion f.context) restrictionSource "Beurteilung folgt dem Darlehensabschluss"])

def Arrears.twoConsecutive (a : Arrears) (f : Facts) (p : InstalmentPlan) : Guard :=
  .all [a.scope f p, a.first.atTime p a.checkedAt, a.next.atTime p a.checkedAt,
    .check "Zwei verschiedene Raten liegen im bestätigten Plan unmittelbar nacheinander"
      (a.first.instalment != a.next.instalment && a.first.index + 1 == a.next.index),
    atOrAfter a.next.due a.first.due successiveSource "Die Fälligkeiten folgen der bezeugten Reihenfolge des Plans"]

def Arrears.threshold (a : Arrears) (f : Facts) (p : InstalmentPlan) (mortgage : Bool) : Guard :=
  let src := if mortgage then mortgageSource else thresholdSource
  let category := if mortgage then f.immovable else f.general
  let amount := fact src "Bezifferter Betrag ist der rechtlich einschlägige Gesamtrückstand im Verzug für dieses Darlehen und den Prüftermin"
    a.amountActuallyInDefaultForThisLoanAtTime
  let principal := fact src "Bezugswert in Cent ist der genaue Nennbetrag dieses Darlehens" p.exactNominalPrincipalOfThisLoan
  .all [a.scope f p, category, p.durationGuard mortgage, amount, principal,
    match p.requiredPerMille mortgage, p.principalCent, a.totalCent with
    | some perMille, some loan, some total =>
      if amount.established && principal.established then .all [
        .check "Der bezeugte Nennbetrag ist positiv" (0 < loan),
        .check s!"Der rechtlich feststehende Rückstand {total} Cent erreicht mindestens {perMille} Promille von {loan} Cent"
          (perMille * loan ≤ 1000 * total)]
      else .top
    | _, _, _ => fact src "Konkret berechenbarer Rückstand, Nennbetrag und Schwellenregime" .unknown]

structure DeadlineDemand where
  notice : LaterNotice
  planId : String
  firstLate : Observation
  cutoffIsLegallyOfferedToBorrower : Evidence := .unknown
  performancePlace : Option String
  holidays : Deadlines.Holidays := []
  demandsLegallyOutstandingAmount : Evidence := .unknown
  expresslyClaimsWholeResidualDebtIfNotPaid : Evidence := .unknown
  furtherFormRequirementsMetForCourtExemption : Evidence := .unknown
  deriving Repr

def DeadlineDemand.communicated (w : DeadlineDemand) (f : Facts) (p : InstalmentPlan) : Guard :=
  .all [p.scope f,
    .check "Die qualifizierte Fristsetzung gehört zum konkreten Teilzahlungsplan und zur allgemeinen nachvertraglichen Medienregel"
      (w.planId == p.planId && match w.notice.kind with | .ordinary "§ 498 Abs. 1 S. 1 Nr. 2" => true | _ => false),
    .any [(postContractMediumSatisfiedRule f w.notice).guard, .all [
      f.hasCourtRecord,
      w.notice.communication.guard f.context .lenderToBorrower demandSource,
      atOrAfter w.notice.communication.received (observedConclusion f.context) demandSource
        "Fristsetzung ist dem zugeordneten Vertragsschluss zeitlich nachgeordnet",
      fact demandSource "Bei konkret belegter Ausnahme von § 492 sind etwaige weitere rechtlich einschlägige Formerfordernisse erfüllt"
        w.furtherFormRequirementsMetForCourtExemption]]]

def DeadlineDemand.minimumBoundary (w : DeadlineDemand) : Option Moment := do
  let receipt ← w.notice.communication.received.when?
  let firstLate ← (Deadlines.evaluate .statute
    (.period receipt.day .event (.weeks 2) (.performance w.performancePlace)) w.holidays).firstAfter?
  return ⟨firstLate, 0⟩

def DeadlineDemand.valid (w : DeadlineDemand) (f : Facts) (p : InstalmentPlan) : Guard :=
  .all [w.communicated f p,
    fact demandSource "Das Verlangen gilt genau dem bei Fristsetzung rechtlich rückständigen Betrag" w.demandsLegallyOutstandingAmount,
    fact demandSource "Die Erklärung kündigt bei nicht rechtzeitiger Zahlung ausdrücklich das Verlangen der gesamten Restschuld an"
      w.expresslyClaimsWholeResidualDebtIfNotPaid,
    fact demandSource "Das bezeugte Fristende ist verbindlich eingeräumt und gehört zu genau dieser Fristsetzung"
      w.cutoffIsLegallyOfferedToBorrower,
    match w.minimumBoundary, w.firstLate.when? with
    | some minimum, some late => .check s!"Eingeräumte Frist reicht bis mindestens {minimum.display}" (minimum.noLaterThan late)
    | _, _ => fact demandSource "Rechtliches Zweiwochenende oder tatsächlich eingeräumtes Ende muss festgestellt sein" .unknown]

structure PaymentHistory where
  loan : LoanRef
  warningId : String
  reviewedThrough : Observation
  completeForActualPaymentUnderThisDemand : Evidence := .unknown
  arrearsPaidWithinTheGrantedDeadline : Evidence := .unknown
  deriving Repr

def PaymentHistory.failed (h : PaymentHistory) (w : DeadlineDemand) (f : Facts)
    (p : InstalmentPlan) (atTime : Observation) : Guard :=
  f.context.sameLoan h.loan demandSource "Aktenbeleg zu Zahlungen nach der Fristsetzung" (.all [
    w.valid f p,
    .check "Zahlungsakte gehört genau zur beurteilten Fristsetzung" (h.warningId == w.notice.communication.id),
    h.reviewedThrough.seen f.context.asOf "Zahlungseingänge zum beurteilten Rückstand sind bis zu diesem Zeitpunkt geprüft" [demandSource],
    atOrAfter atTime w.firstLate demandSource "Die tatsächlich eingeräumte Frist ist zum Kündigungsprüftermin abgelaufen",
    atOrAfter h.reviewedThrough w.firstLate demandSource "Zahlungsakte umfasst die vollständige eingeräumte Frist",
    fact demandSource "Ob der konkrete Rückstand innerhalb dieser Frist vollständig bezahlt wurde, ist gesondert geprüft"
      h.completeForActualPaymentUnderThisDemand,
    .deny (fact demandSource "Der rückständige Betrag wurde innerhalb der eingeräumten Frist vollständig bezahlt"
      h.arrearsPaidWithinTheGrantedDeadline)])

structure Review where
  credit : Facts
  plan : InstalmentPlan
  arrears : Arrears
  demand : DeadlineDemand
  payments : PaymentHistory
  demandConcernsTheDefaultsUnderlyingThisReview : Evidence := .unknown
  deriving Repr

def Review.scope (r : Review) : Guard := .all [
  r.credit.context.formed, r.credit.anyConsumerLoan, .deny r.credit.preferentialImmovable, r.plan.scope r.credit]

def Review.qualifyingThreshold (r : Review) : Guard :=
  .any [r.arrears.threshold r.credit r.plan false, r.arrears.threshold r.credit r.plan true]

def Review.settledAmountsConsistent (r : Review) : Guard :=
  let a := r.arrears
  if a.amountActuallyInDefaultForThisLoanAtTime == .yes then
    match a.totalCent with
    | some n => if a.first.unpaidCent + a.next.unpaidCent ≤ n then .top
      else fact restrictionSource "Festgestellter Gesamtrückstand unterschreitet widersprüchlich die zwei darin enthaltenen Teilrückstände"
        .disputed
    | none => .top
  else .top

def Review.satisfiesStatutoryPreconditions (r : Review) : Guard := .all [
  r.scope, r.arrears.twoConsecutive r.credit r.plan, r.qualifyingThreshold, r.settledAmountsConsistent,
  fact restrictionSource "Die erfolglose Zahlungsfrist betrifft die für diese Kündigungsprüfung rechtlich maßgebliche Verzugslage"
    r.demandConcernsTheDefaultsUnderlyingThisReview,
  r.payments.failed r.demand r.credit r.plan r.arrears.checkedAt]

structure OfferFact where
  communication : ConsumerLoanPrecontractInformation.Communication
  forWarning : String
  appropriateForPurpose : Evidence := .unknown
  deriving Repr

def OfferFact.noLaterThanDemand (o : OfferFact) (r : Review) (src : String) : Guard :=
  .all [o.communication.guard r.credit.context .lenderToBorrower src,
    if o.forWarning == r.demand.notice.communication.id then .top
    else fact src "Angebot gehört zu der gerade einschlägigen Fristsetzung" .unknown,
    atOrAfter r.demand.notice.communication.received o.communication.received src
      "Das Angebot wurde spätestens mit der konkreten Fristsetzung unterbreitet",
    fact src "Inhalt erfüllt für diese Fristsetzung den konkret bezeichneten Zweck" o.appropriateForPurpose]

structure ForbearanceAtDemand where
  loan : LoanRef
  forWarning : String
  assessedAt : Observation
  qualifiesUnder497aTwoThroughFour : Evidence := .unknown
  deriving Repr

def ForbearanceAtDemand.owed (b : ForbearanceAtDemand) (r : Review) : Guard :=
  let src := forbearanceSource
  .all [r.scope, r.credit.general, r.demand.communicated r.credit r.plan,
    r.credit.context.sameLoan b.loan src "Rechtsbeurteilung zur Nachsicht" (
      if b.forWarning != r.demand.notice.communication.id then
        fact src "Nachsichtsprüfung für die konkret zugeordnete Fristsetzung" .unknown
      else match b.assessedAt.when?, r.demand.notice.communication.received.when? with
      | some a, some w => if a.noLaterThan w && w.noLaterThan a then
          fact src "Maßnahme ist in diesem Fall nach § 497a Abs. 2 bis 4 unter Berücksichtigung individueller Umstände und etwaiger Wiederholung geschuldet"
            b.qualifiesUnder497aTwoThroughFour
        else fact src "Nachsicht ist für den maßgeblichen Zeitpunkt der Fristsetzung noch offen" .unknown
      | _, _ => fact src "Zeitbezug der Nachsichtspflicht für diese Fristsetzung ist offen" .unknown)]

private def branch (id text : String) (r : Review) (refs : List String) (guard : Guard)
    (time : Option Tick := none) : Branch String :=
  ⟨"consumer-loan-default-termination-" ++ id, refs, r.credit.context.subject, text, guard,
    if guard.established then time else none⟩

def consecutiveArrearsRule (r : Review) : Branch String :=
  branch "two-consecutive-instalments" "Für zwei aufeinanderfolgende Teilzahlungen ist im ausgewiesenen Umfang Verzug belegt."
    r [successiveSource] (.all [r.scope, r.arrears.twoConsecutive r.credit r.plan]) (mark r.arrears.checkedAt)

def thresholdRule (r : Review) (mortgage : Bool) : Branch String :=
  branch (if mortgage then "mortgage-threshold" else "general-threshold")
    (if mortgage then "Der Rückstand erreicht die Schwelle von 2,5 Prozent des Nennbetrags des Immobiliar-Verbraucherdarlehens."
     else "Der Rückstand erreicht den für die bezeugte Laufzeit geltenden Anteil am rechtlich feststehenden Nennbetrag.")
    r [if mortgage then mortgageSource else thresholdSource]
    (.all [r.scope, r.arrears.threshold r.credit r.plan mortgage]) (mark r.arrears.checkedAt)

def failedDeadlineRule (r : Review) : Branch String :=
  branch "failed-qualified-demand" "Die mit dem Restschuldverlangen verbundene Zahlungsfrist lief bei vollständig geprüfter Akte erfolglos ab."
    r [demandSource] (.all [r.scope, r.payments.failed r.demand r.credit r.plan r.arrears.checkedAt]) (mark r.demand.firstLate)

def terminationPreconditionsRule (r : Review) : Branch String :=
  branch "lender-termination-preconditions" "Die in § 498 Abs. 1 Satz 1 und Abs. 2 bezeichneten Voraussetzungen für eine Verzugs­kündigung sind zum angegebenen Zeitpunkt erfüllt."
    r [restrictionSource] r.satisfiesStatutoryPreconditions (mark r.arrears.checkedAt)

def conversationDutyRule (r : Review) : Branch String :=
  branch "discussion-offer-due" "Der Darlehensgeber soll spätestens mit der Fristsetzung ein Gespräch über eine einverständliche Regelung anbieten."
    r [conversationSource] (.all [r.scope, r.demand.communicated r.credit r.plan]) (mark r.demand.notice.communication.received)

def conversationOfferedRule (r : Review) (o : Assessment OfferFact) : Branch String :=
  branch "discussion-offer-timely" "Das fallbezogene Gesprächsangebot wurde spätestens mit der Fristsetzung unterbreitet."
    r [conversationSource] (.all [(conversationDutyRule r).guard,
      o.guard conversationSource "Dem Darlehensnehmer wurde ein Gespräch über eine einverständliche Regelung angeboten"
        (·.noLaterThanDemand r conversationSource)]) (mark r.demand.notice.communication.received)

def forbearanceDutyRule (r : Review) (b : ForbearanceAtDemand) : Branch String :=
  branch "forbearance-offer-due" "Die nach § 497a Abs. 2 bis 4 im konkreten Fall geschuldete Nachsichtsmaßnahme ist spätestens mit der Fristsetzung anzubieten."
    r [forbearanceSource] (b.owed r) (mark r.demand.notice.communication.received)

def forbearanceOfferedRule (r : Review) (b : ForbearanceAtDemand) (o : Assessment OfferFact) : Branch String :=
  branch "forbearance-offer-timely" "Die konkret geschuldete Nachsichtsmaßnahme wurde spätestens mit der eigenen Fristsetzung angeboten."
    r [forbearanceSource] (.all [b.owed r,
      o.guard forbearanceSource "Die nach § 497a rechtlich geschuldete geeignete Maßnahme wurde dem Darlehensnehmer angeboten"
        (·.noLaterThanDemand r forbearanceSource)]) (mark r.demand.notice.communication.received)

structure ForbearanceModelAtDemand where
  facts : ConsumerLoanForbearance.Facts
  procedure : String
  warningId : String
  connectsThisWarningToThatProcedure : Evidence := .unknown
  deriving Repr

def ForbearanceModelAtDemand.scope (m : ForbearanceModelAtDemand) (r : Review) : Guard :=
  let c := r.credit.context
  let other := m.facts.loan.context
  let sr := forbearanceSource
  c.sameLoan other.reference sr "Anschlussakte aus § 497a" (
    if m.warningId != r.demand.notice.communication.id then
      fact sr "§ 497a-Anschluss für genau diese Fristsetzung ist offen" .unknown
    else
      let matchesConclusion := match (observedConclusion c).when?, (observedConclusion other).when? with
        | some x, some y =>
          if x.noLaterThan y && y.noLaterThan x then .top
          else fact sr "Darlehensakte und Nachsichtsakte bezeichnen widersprüchliche Abschlusszeiten für dasselbe Darlehen" .disputed
        | _, _ => fact sr "Identische rechtliche Abschlussmarke in beiden Akten ist offen" .unknown
      .all [r.scope, r.demand.communicated r.credit r.plan, matchesConclusion,
        .check "Konkrete Durchsetzungsakte der Nachsichtsprüfung ist bezeichnet" !m.procedure.isEmpty,
        fact sr "Das Durchsetzungsverfahren nach § 497a ist rechtlich genau dieser Fristsetzung zugeordnet"
          m.connectsThisWarningToThatProcedure])

def ForbearanceModelAtDemand.owed (m : ForbearanceModelAtDemand) (r : Review) : Guard :=
  .all [m.scope r,
    match r.demand.notice.communication.received.when? with
    | some t => m.facts.dutyForSection498 r.credit.context.reference m.procedure t
    | none => fact forbearanceSource "Rechtlich maßgebliche Fristsetzung ist zeitlich offen" .unknown]

def ForbearanceModelAtDemand.offered (m : ForbearanceModelAtDemand) (r : Review) : Guard :=
  .all [m.owed r,
    match r.demand.notice.communication.received.when? with
    | some t => m.facts.timelyOfferForSection498 r.credit.context.reference m.procedure t m.warningId
    | none => fact forbearanceSource "Rechtlich maßgebliche Fristsetzung ist zeitlich offen" .unknown]

def ForbearanceModelAtDemand.granted (m : ForbearanceModelAtDemand) (r : Review) : Guard :=
  let sr := ConsumerLoanForbearance.forbearanceSource
  .all [m.scope r,
    m.facts.enforcement.guard sr "Zugeordnete Einleitung der Zwangsvollstreckung" (fun e =>
      if m.procedure == e.procedure then .all [
        e.initiated.seen r.credit.context.asOf "Einleitung des zugeordneten Verfahrens lag bereits zum Prüfzeitpunkt der Fristsetzungsakte vor" [sr],
        m.facts.forbearanceProvided e]
      else fact sr "Ob zu gerade diesem Verfahren eine Nachsichtsmaßnahme gewährt wurde, ist offen" .unknown)]

def modelForbearanceDutyRule (r : Review) (m : ForbearanceModelAtDemand) : Branch String :=
  branch "duty-derived-under-section-497a" "Die für diese Fristsetzung nach § 497a Abs. 2 bis 4 ermittelte Nachsichtsmaßnahme ist spätestens mit der Fristsetzung anzubieten."
    r [forbearanceSource, ConsumerLoanForbearance.forbearanceSource, ConsumerLoanForbearance.repeatedSource]
    (m.owed r) (mark r.demand.notice.communication.received)

def modelForbearanceOfferedRule (r : Review) (m : ForbearanceModelAtDemand) : Branch String :=
  branch "qualified-offer-for-this-deadline-notice"
    "Die nach § 497a geprüfte konkrete Nachsichtsmaßnahme ist spätestens mit der genau zugeordneten Fristsetzung angeboten worden."
    r [forbearanceSource, ConsumerLoanForbearance.forbearanceSource]
    (m.offered r) (mark r.demand.notice.communication.received)

def modelForbearanceGrantedRule (r : Review) (m : ForbearanceModelAtDemand) : Branch String :=
  let providedAt := match m.facts.currentOffer with | .recorded o => mark o.provided | _ => none
  branch "adequate-forbearance-actually-granted"
    "Die Prüfung nach § 497a Abs. 2 belegt, dass für dieses Verfahren angemessene Nachsicht vor seiner tatsächlichen Einleitung gewährt wurde."
    r [ConsumerLoanForbearance.forbearanceSource, ConsumerLoanForbearance.tailoredSource] (m.granted r) providedAt

namespace Examples

private def date (month : Std.Time.Month.Ordinal) (day : Std.Time.Day.Ordinal) : Moment :=
  ⟨Std.Time.PlainDate.ofYearMonthDayClip 2027 month day, 0⟩

private def close : Moment := ⟨Std.Time.PlainDate.ofYearMonthDayClip 2026 12 1, 0⟩
private def oldClose : Moment := ⟨Std.Time.PlainDate.ofYearMonthDayClip 2026 11 19, 0⟩
private def observed (day : Std.Time.Day.Ordinal) : Observation := .occurred (date 3 day)
private def loan : LoanRef := ⟨"Darlehen V17", "Bank-N7", "Mina-E17"⟩
private def scope : ConsumerLoanScope.Context :=
  ⟨loan, close, date 3 26, .concluded, .given .yes, .given .yes, .yes, .yes, .yes⟩
private def standard : Facts :=
  ⟨scope, .yes, .absent .yes, .absent .yes, .absent .yes, .absent .yes, .absent .yes, .absent .yes,
    ⟨none, .yes⟩, .absent .yes⟩
private def mortgage : Facts :=
  { standard with security := .recorded ⟨loan, "Grundschuld A77", .groundLien, .yes⟩ }
private def old : Facts := { standard with context := { scope with atTime := oldClose } }
private def plan : InstalmentPlan := ⟨loan, "Teilzahlungsplan A1", .yes, some 1000000, .yes, .upToThreeYears⟩
private def first : InstalmentDefault :=
  ⟨plan.planId, "Februarrate", 2, .occurred (date 2 1), 10000, .yes, .yes⟩
private def next : InstalmentDefault := ⟨plan.planId, "Märzrate", 3, observed 1, 15000, .yes, .yes⟩
private def arrears : Arrears := ⟨loan, plan.planId, observed 19, first, next, some 100000, .yes⟩
private def send (id : String) (day : Std.Time.Day.Ordinal)
    (reference : LoanRef := loan) : ConsumerLoanPrecontractInformation.Communication :=
  ⟨reference, id, reference.lender, reference.borrower, observed day, .yes⟩
private def media : LaterNotice :=
  ⟨send "Zahlungsaufforderung 29" 2, .ordinary "§ 498 Abs. 1 S. 1 Nr. 2", .current, .paper, .unknown, .yes, .unknown⟩
private def workingDay : Deadlines.HolidayFact := ⟨(date 3 16).day, "Hamburg", .no⟩
private def demand : DeadlineDemand :=
  ⟨media, plan.planId, observed 17, .yes, some "Hamburg", [workingDay], .yes, .yes, .unknown⟩
private def payments : PaymentHistory :=
  ⟨loan, media.communication.id, observed 17, .yes, .no⟩
private def regular : Review := ⟨standard, plan, arrears, demand, payments, .yes⟩
private def courtRecorded : Review :=
  let courtFile : ConsumerLoanScope.CourtFile :=
    ⟨loan, "Gerichtliches Vergleichsprotokoll", .occurred close, .recordedProtocol .yes .yes, .yes, .yes, .yes⟩
  { regular with
    credit := { standard with court := ⟨some courtFile, .yes⟩ }
    demand := { demand with
      notice := { media with medium := .unknown }
      furtherFormRequirementsMetForCourtExemption := .yes } }
private def extended : Review :=
  { regular with
    plan := { plan with duration := .moreThanThreeYears }
    arrears := { arrears with totalCent := some 50000 } }
private def immovable : Review :=
  { regular with
    credit := mortgage
    arrears := { arrears with totalCent := some 25000 } }
private def offer (id : String) (day : Std.Time.Day.Ordinal) : OfferFact :=
  ⟨send id day, media.communication.id, .yes⟩
private def owed : ForbearanceAtDemand := ⟨loan, media.communication.id, observed 2, .yes⟩
private def enforcement : ConsumerLoanForbearance.Enforcement :=
  ⟨loan, "Zwangsvollstreckungsakte N-1", loan.lender, loan.borrower, ⟨date 3 1, date 3 26, .yes⟩, .yes, observed 24⟩
private def actuallyGranted : ConsumerLoanForbearance.Offer := {
  loan := loan
  procedure := enforcement.procedure
  id := "Nachsichtsmaßnahme N-1/B"
  measure := .changeTerms [.deferSomeInPeriod]
  issuer := loan.lender
  recipient := loan.borrower
  received := .absent
  addressesIndividualCircumstances := .yes
  appropriateScope := .yes
  adequateForbearanceActuallyProvided := .yes
  provided := observed 4 }
private def appliedForbearance : ConsumerLoanForbearance.Facts := {
  loan := standard
  enforcement := .recorded enforcement
  suitability := .recorded ⟨loan, enforcement.procedure, enforcement.period, .yes, .no⟩
  earlierOffers := ⟨[], some (date 3 26), .yes⟩
  currentOffer := .recorded actuallyGranted
  offerRecordCompleteForDeadline := .yes }
private def model : ForbearanceModelAtDemand :=
  ⟨appliedForbearance, enforcement.procedure, media.communication.id, .yes⟩
private def sameMarkOffer : ConsumerLoanForbearance.Offer :=
  { actuallyGranted with
    received := observed 2
    seriousAndAvailable := .yes
    noLaterAtSharedNoticeTime := .yes
    sharedDeadlineNotice := some media.communication.id }
private def offeredInTime : ForbearanceModelAtDemand :=
  { model with facts := { appliedForbearance with currentOffer := .recorded sameMarkOffer } }
private def otherWarning : Review :=
  { regular with demand := { demand with notice := { media with
    communication := { media.communication with id := "Zahlungsaufforderung 30" } } } }
private def checkedOtherWarning : ForbearanceModelAtDemand :=
  { offeredInTime with warningId := otherWarning.demand.notice.communication.id }
private def earlierView : Review :=
  { regular with credit := { standard with context := { scope with asOf := date 3 20 } } }
private def isOpen (b : Branch String) : Bool := !b.supported && !(b.guard.established false)

set_option maxHeartbeats 7000000 in
set_option maxRecDepth 8192 in
theorem twoPartialDefaultsAndApplicableThresholdsAreSeparatelyNecessary :
    (consecutiveArrearsRule regular).supported = true ∧
    (consecutiveArrearsRule { regular with arrears := { arrears with next := { next with index := 4 } } }).guard.established false = true ∧
    (consecutiveArrearsRule { regular with arrears := { arrears with next := { next with unpaidCent := 0 } } }).guard.established false = true ∧
    isOpen (consecutiveArrearsRule { regular with arrears := { arrears with next := { next with inPaymentDefaultAtAssessment := .unknown } } }) = true ∧
    (thresholdRule regular false).supported = true ∧
    (thresholdRule { regular with arrears := { arrears with totalCent := some 99999 } } false).guard.established false = true ∧
    (thresholdRule extended false).supported = true ∧
    (thresholdRule { extended with arrears := { extended.arrears with totalCent := some 49999 } } false).guard.established false = true ∧
    (thresholdRule immovable true).supported = true ∧
    (thresholdRule { immovable with arrears := { immovable.arrears with totalCent := some 24999 } } true).guard.established false = true ∧
    (thresholdRule immovable false).guard.established false = true ∧
    isOpen (thresholdRule { regular with plan := { plan with duration := .unknown } } false) = true := by decide

set_option maxHeartbeats 8400000 in
set_option maxRecDepth 8192 in
theorem qualifiedTwoWeekDemandRequiresCorrectDeclarationExpiryAndCompletePaymentEvidence :
    (demand.minimumBoundary.bind Moment.tick?) = (date 3 17).tick? ∧
    (failedDeadlineRule regular).eventAt = (date 3 17).tick? ∧
    (terminationPreconditionsRule regular).eventAt = (date 3 19).tick? ∧
    (terminationPreconditionsRule immovable).supported = true ∧
    (failedDeadlineRule { regular with demand := { demand with firstLate := observed 16 } }).guard.established false = true ∧
    (failedDeadlineRule { regular with arrears := { arrears with checkedAt := observed 16 } }).guard.established false = true ∧
    (failedDeadlineRule { regular with demand := { demand with expresslyClaimsWholeResidualDebtIfNotPaid := .no } }).guard.established false = true ∧
    (failedDeadlineRule { regular with payments := { payments with arrearsPaidWithinTheGrantedDeadline := .yes } }).guard.established false = true ∧
    isOpen (failedDeadlineRule { regular with payments := { payments with arrearsPaidWithinTheGrantedDeadline := .unknown } }) = true ∧
    isOpen (failedDeadlineRule { regular with demand := { demand with holidays := [] } }) = true ∧
    (failedDeadlineRule courtRecorded).supported = true ∧
    (failedDeadlineRule { regular with demandConcernsTheDefaultsUnderlyingThisReview := .no }).supported = true ∧
    (terminationPreconditionsRule { regular with demandConcernsTheDefaultsUnderlyingThisReview := .no }).guard.established false = true ∧
    (terminationPreconditionsRule { regular with credit := old }).guard.established false = true := by decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem discussionAndOwedForbearanceAreDifferentFromSectionOnePreconditions :
    (conversationDutyRule regular).supported = true ∧
    (conversationOfferedRule regular (.recorded (offer "Gespräch" 2))).supported = true ∧
    (conversationOfferedRule regular (.recorded (offer "Gespräch" 3))).guard.established false = true ∧
    (forbearanceDutyRule regular owed).supported = true ∧
    (forbearanceDutyRule immovable owed).guard.established false = true ∧
    (forbearanceOfferedRule regular owed (.recorded (offer "Angebot einer Stundung" 2))).supported = true ∧
    (forbearanceOfferedRule regular owed (.absent .yes)).guard.established false = true ∧
    isOpen (forbearanceOfferedRule regular { owed with qualifiesUnder497aTwoThroughFour := .unknown } (.recorded (offer "Angebot einer Stundung" 2))) = true ∧
    isOpen (forbearanceDutyRule regular { owed with assessedAt := observed 1 }) = true ∧
    isOpen (forbearanceOfferedRule regular owed
      (.recorded { offer "Angebot für anderen Vorgang" 2 with forWarning := "Andere Fristsetzung" })) = true ∧
    (terminationPreconditionsRule regular).supported = true := by decide

set_option maxHeartbeats 11000000 in
set_option maxRecDepth 8192 in
theorem section497aBridgeKeepsActualForbearanceAndSpecificDeadlineOfferSeparate :
    (modelForbearanceDutyRule regular model).supported = true ∧
    (modelForbearanceGrantedRule regular model).eventAt = (date 3 4).tick? ∧
    (modelForbearanceDutyRule earlierView model).supported = true ∧
    (modelForbearanceGrantedRule earlierView model).guard.established false = true ∧
    (modelForbearanceGrantedRule earlierView model).eventAt = none ∧
    (modelForbearanceOfferedRule regular model).guard.established false = true ∧
    (modelForbearanceOfferedRule regular offeredInTime).supported = true ∧
    isOpen (modelForbearanceOfferedRule otherWarning checkedOtherWarning) = true ∧
    isOpen (modelForbearanceDutyRule otherWarning offeredInTime) = true ∧
    (modelForbearanceOfferedRule otherWarning { checkedOtherWarning with
      facts := { appliedForbearance with currentOffer := .recorded { sameMarkOffer with received := observed 1 } }
    }).supported = true := by decide

private def demo (id description : String) (r : Review) (findings : List (Branch String))
    (issues : List String := []) : PackageCase :=
  ⟨"KV-" ++ id, description, findings, r.credit.context.evaluationMark, [], issues⟩

def package : Package := {
  id := "consumer-loan-default-termination"
  title := "Verzugskündigung bei Teilzahlungsdarlehen (§ 498 BGB)"
  cases := [
    demo "ZWEI-TEILRATEN-UND-GRENZE-GENAU-ZEHN" "Zwei aufeinanderfolgende Raten sind teilweise in Verzug. Die rechtlich maßgebliche Laufzeit beträgt genau drei Jahre, der Rückstand genau 10 Prozent des Nennbetrags."
      regular [consecutiveArrearsRule regular, thresholdRule regular false, failedDeadlineRule regular, terminationPreconditionsRule regular],
    let r := { regular with arrears := { arrears with next := { next with index := 4 } } }
    demo "ZWEI-OFFENE-ABER-KEINE-AUFEINANDERFOLGENDEN-RATEN" "Zwei Raten sind im Verzug. Der Teilzahlungsplan weist dazwischen eine andere Rate aus."
      r [consecutiveArrearsRule r, thresholdRule r false, terminationPreconditionsRule r],
    let r := { regular with arrears := { arrears with next := { next with inPaymentDefaultAtAssessment := .unknown } } }
    demo "RATE-OFFEN-ABER-VERZUG-NICHT-GEKLAERT" "Die Raten sind bestimmt und offen. Für eine Rate muss der rechtliche Verzug noch festgestellt werden."
      r [consecutiveArrearsRule r, terminationPreconditionsRule r],
    let r := { regular with arrears := { arrears with totalCent := some 99999 } }
    demo "EIN-CENT-UNTER-ZEHN-PROZENT" "Bei bezeugter Laufzeit bis zu drei Jahren fehlt ein Cent zur maßgeblichen Rückstandsgrenze."
      r [thresholdRule r false, terminationPreconditionsRule r],
    demo "LAUFZEIT-UEBER-DREI-JAHRE-GRENZE-FUENF" "Die bezeugte Laufzeit liegt über drei Jahren. Der beurteilte Rückstand entspricht genau fünf Prozent des Nennbetrags."
      extended [thresholdRule extended false, terminationPreconditionsRule extended],
    let r := { extended with arrears := { extended.arrears with totalCent := some 49999 } }
    demo "EIN-CENT-UNTER-FUENF-PROZENT" "Bei einer festgestellten Laufzeit über drei Jahren fehlt ein Cent zur maßgeblichen Rückstandsgrenze."
      r [thresholdRule r false, terminationPreconditionsRule r],
    demo "IMMOBILIAR-GRENZE-GENAU-ZWEIEINHALB" "Für das durch eine Grundschuld gesicherte Verbraucherdarlehen erreicht der Rückstand genau 2,5 Prozent des Nennbetrags."
      immovable [thresholdRule immovable true, thresholdRule immovable false, terminationPreconditionsRule immovable],
    let r := { immovable with arrears := { immovable.arrears with totalCent := some 24999 } }
    demo "EIN-CENT-UNTER-ZWEIEINHALB-PROZENT" "Beim Immobiliar-Verbraucherdarlehen liegt der Rückstand einen Cent unter der Sondergrenze von 2,5 Prozent."
      r [thresholdRule r true, terminationPreconditionsRule r],
    let r := { regular with plan := { plan with duration := .unknown } }
    demo "VERTRAGSLAUFZEIT-OFFEN" "Die genaue rechtliche Einordnung der Laufzeit ist offen. Rückstand und Nennbetrag sind belegt."
      r [thresholdRule r false, terminationPreconditionsRule r],
    let r := { regular with demand := { demand with firstLate := observed 16 } }
    demo "ZU-KURZE-NACHFRIST" "Die qualifizierte Erklärung sieht ein rechtlich maßgebliches Ende der Zahlungsfrist bereits einen Tag vor dem Ende der Zweiwochenfrist vor."
      r [failedDeadlineRule r, terminationPreconditionsRule r],
    let r := { regular with demand := { demand with expresslyClaimsWholeResidualDebtIfNotPaid := .no } }
    demo "FEHLENDES-RESTSCHULDVERLANGEN" "Die Fristsetzung enthält keine Erklärung, bei nicht rechtzeitiger Zahlung die gesamte Restschuld zu verlangen."
      r [failedDeadlineRule r, terminationPreconditionsRule r],
    let r := { regular with payments := { payments with arrearsPaidWithinTheGrantedDeadline := .yes } }
    demo "RUECKSTAND-RECHTZEITIG-BEZAHLT" "Die konkrete Zahlungsaufforderung wurde innerhalb der eingeräumten Frist erfüllt. Die Rechtsfolgen möglicherweise anderer neuer Ratenrückstände sind gesondert."
      r [failedDeadlineRule r, terminationPreconditionsRule r],
    let r := { regular with payments := { payments with arrearsPaidWithinTheGrantedDeadline := .unknown } }
    demo "ZAHLUNGSEINGANG-UNBEKANNT" "Die Frist ist abgelaufen. Die Erfüllung des Rückstands innerhalb der Frist ist streitfrei unbekannt."
      r [failedDeadlineRule r, terminationPreconditionsRule r],
    let r := { regular with demand := { demand with holidays := [] } }
    demo "FEIERTAGSKALENDER-FEHLT" "Für den maßgeblichen Leistungsort ist der Status des nominellen letzten Zahlungstags nicht belegt."
      r [failedDeadlineRule r, terminationPreconditionsRule r],
    let r := { regular with demandConcernsTheDefaultsUnderlyingThisReview := .no }
    demo "FRIST-BETRIFFT-ANDERE-RUECKSTAENDE" "Eine qualifizierte frühere Zahlungsfrist lief erfolglos ab. Sie betrifft nachweislich andere Rückstände als die hier beurteilte Kündigungslage."
      r [failedDeadlineRule r, terminationPreconditionsRule r],
    demo "GERICHTLICH-PROTOKOLLIERTES-DARLEHEN" "Ein qualifiziertes Protokoll belegt die Ausnahme von § 492. Die im konkreten Fall sonstigen Formerfordernisse der Fristsetzung sind gesondert als erfüllt belegt."
      courtRecorded [failedDeadlineRule courtRecorded, terminationPreconditionsRule courtRecorded],
    demo "GESPRACH-UND-NACHSICHT-GLEICHZEITIG" "Ein Gespräch und eine gesondert als geschuldet festgestellte Nachsichtsmaßnahme werden gleichzeitig mit qualifizierter Fristsetzung angeboten."
      regular [conversationDutyRule regular, conversationOfferedRule regular (.recorded (offer "Gespräch" 2)),
        forbearanceDutyRule regular owed, forbearanceOfferedRule regular owed (.recorded (offer "Nachsichtsmaßnahme" 2))],
    demo "GESPRACH-VERSPAETET-NACHSICHT-FEHLT" "Das Gespräch wird erst nach der Fristsetzung angeboten. Für die rechtlich geschuldete Nachsichtsmaßnahme ist das Ausbleiben belegt."
      regular [conversationOfferedRule regular (.recorded (offer "Gespräch" 3)),
        forbearanceDutyRule regular owed, forbearanceOfferedRule regular owed (.absent .yes), terminationPreconditionsRule regular]
      ["Eine eigenständige Folge der Verletzung von Absatz 1 Satz 2 oder 3 für die Wirksamkeit der Kündigung bleibt gesondert zu klären."],
    demo "NACHSICHTSPFLICHT-OFFEN" "Die Einordnung nach § 497a Abs. 2 bis 4 bleibt für genau diese Fristsetzung offen. Das mögliche Angebot ist als Ereignis beobachtet."
      regular [forbearanceDutyRule regular { owed with qualifiesUnder497aTwoThroughFour := .unknown },
        forbearanceOfferedRule regular { owed with qualifiesUnder497aTwoThroughFour := .unknown }
          (.recorded (offer "Mögliche Nachsichtsmaßnahme" 2))],
    demo "MODELL-NACHSICHT-GEWAEHRT-ANGEBOT-FEHLT"
      "Der konkrete Aufschub ist vor der Zwangsvollstreckung tatsächlich gewährt. Laut vollständiger Akte wurde anlässlich der qualifizierten Fristsetzung kein vorheriges Nachsichtsangebot unterbreitet."
      regular [modelForbearanceDutyRule regular model, modelForbearanceOfferedRule regular model,
        modelForbearanceGrantedRule regular model],
    demo "MODELL-NACH-SACHLICHEM-BEWERTUNGSHORIZONT"
      "Die vollständigere Nachsichtsakte erfasst eine spätere Zwangsvollstreckung. Zum früheren Bewertungszeitpunkt der Fristsetzungsakte wurde das Verfahren noch nicht eingeleitet."
      earlierView [modelForbearanceDutyRule earlierView model, modelForbearanceGrantedRule earlierView model],
    demo "MODELL-GLEICHE-MARKE-EXAKTE-FRISTSETZUNG"
      "Ein Angebot wird an der groben Zeitmarke der ersten Fristsetzung mit einem genau auf diese Fristsetzung bezogenen Reihenfolgebeleg ausgewiesen."
      regular [modelForbearanceDutyRule regular offeredInTime, modelForbearanceOfferedRule regular offeredInTime],
    demo "MODELL-GLEICHE-MARKE-ANDERE-FRISTSETZUNG"
      "Eine zweite Fristsetzung hat dieselbe grobe Zeitmarke und betrifft dieselbe Durchsetzung. Ihr genauer zeitlicher Bezug zum Angebot bleibt offen."
      otherWarning [modelForbearanceDutyRule otherWarning checkedOtherWarning,
        modelForbearanceOfferedRule otherWarning checkedOtherWarning],
    let r := { regular with credit := old }
    demo "VOR-REFORM-BESTEHENDES-DARLEHEN" "Das Darlehen bestand bereits vor dem 20. November 2026. Bewertet wird die Anwendbarkeit der ab diesem Datum geltenden Gesamtfassung."
      r [terminationPreconditionsRule r, forbearanceDutyRule r owed]
      ["Die ältere Fassung von § 498 wird gesondert zu prüfen sein."]]
}

end Examples

def package : Package := Examples.package

end GermanLegalLean.BGB.ConsumerLoanDefaultTermination
