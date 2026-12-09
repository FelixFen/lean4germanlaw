import GermanLegalLean.Statutes.BGB.ConsumerLoanScope

namespace GermanLegalLean.BGB.ConsumerLoanForbearance

open LoanObligations (LoanRef)
open AvoidanceGrounds (Moment Observation)
open ConsumerLoanScope (Assessment)

abbrev adviceSource := "bgb.497a.1.1.referral-to-accessible-debt-counselling"
abbrev forbearanceSource := "bgb.497a.2.1.appropriate-forbearance-before-enforcement"
abbrev tailoredSource := "bgb.497a.2.2.measures-account-for-individual-circumstances"
abbrev typesSource := "bgb.497a.2.3.refinancing-and-variation-of-terms"
abbrev reassessmentSource := "bgb.497a.3.1.section-505a-not-applicable"
abbrev repeatedSource := "bgb.497a.4.1.repeated-offer-only-in-justified-cases"

private def fact (source label : String) (value : Evidence) : Guard := .fact label value [source]

private def supportedLoan (f : ConsumerLoanScope.Facts) (atTime : Moment) (source : String) : Guard :=
  if !atTime.noLaterThan f.context.asOf then
    fact source "Die Darlehensakte reicht nicht bis zum beurteilten Zeitpunkt" .unknown
  else
    let conclusion := if f.context.relevantTimeEstablished == .yes then
      .check "Der bezeugte Vertragsschluss liegt spätestens am Zeitbezug der geprüften Folge"
        (f.context.atTime.noLaterThan atTime)
      else fact source "Für den zeitlichen Bezug fehlt der gesicherte Vertragsschluss"
        (if f.context.relevantTimeEstablished == .disputed then .disputed else .unknown)
    .all [f.context.formed, f.general, f.withinScope .bgb497a, conclusion]

/-- Die bezeugte Lage kann fortdauern. Die Grenze ist ein für diesen Sachverhalt
    ausdrücklich abgesicherter Zeitpunkt, keine Vermutung aus dem Alter der Akte. -/
structure ReviewPeriod where
  startsAt : Moment
  through : Moment
  holdsThroughout : Evidence := .unknown
  deriving Repr

def ReviewPeriod.covers (p : ReviewPeriod) (atTime : Moment) (source : String) : Guard :=
  if !p.startsAt.noLaterThan p.through then fact source "Die Zeitgrenzen der Beurteilung widersprechen sich" .disputed
  else if !(p.startsAt.noLaterThan atTime && atTime.noLaterThan p.through) then
    fact source "Für den maßgeblichen Zeitpunkt liegt kein zugeordneter Beurteilungsbefund vor" .unknown
  else fact source "Der Sachbefund deckt den genau geprüften Zeitpunkt ab" p.holdsThroughout

structure FinancialDifficulty where
  loan : LoanRef
  period : ReviewPeriod
  currentDifficultyFulfillingObligations : Evidence := .unknown
  deriving Repr

def FinancialDifficulty.check (d : FinancialDifficulty) (f : ConsumerLoanScope.Facts) (atTime : Moment) : Guard :=
  f.context.sameLoan d.loan adviceSource "Befund zu Erfüllungsschwierigkeiten" (.all [
    d.period.covers atTime adviceSource,
    fact adviceSource "Schwierigkeiten bei der Erfüllung finanzieller Verpflichtungen bestehen tatsächlich"
      d.currentDifficultyFulfillingObligations])

inductive CounsellingProvider where
  | qualifiedIndependent
  | lenderOrLoanBroker | loanBuyerOrServicer
  | lacksRequiredStatus | unresolved | disputed
  deriving Repr

def CounsellingProvider.guard : CounsellingProvider → Guard
  | .qualifiedIndependent => fact adviceSource "Qualifizierte unabhängige Schuldnerberatungsstelle nach §§ 1 und 2 SchuBerDG" .yes
  | .lenderOrLoanBroker => fact adviceSource "Beratung durch Kreditgeber oder -vermittler fällt nach SchuBerDG nicht darunter" .no
  | .loanBuyerOrServicer => fact adviceSource "Beratung durch Kreditkäufer oder -dienstleister fällt nach SchuBerDG nicht darunter" .no
  | .lacksRequiredStatus => fact adviceSource "Die konkrete Stelle besitzt die erforderliche rechtliche Stellung ausdrücklich nicht" .no
  | .unresolved => fact adviceSource "Rechtliche Stellung der konkreten Schuldnerberatungsstelle ist offen" .unknown
  | .disputed => fact adviceSource "Rechtliche Stellung der konkreten Schuldnerberatungsstelle ist widersprüchlich" .disputed

structure Referral where
  loan : LoanRef
  issuer : String
  recipient : String
  institution : String
  providerKind : CounsellingProvider
  received : Observation := .unknown
  thisReferralAddressesTheCurrentDifficulty : Evidence := .unknown
  readilyAccessibleForThisBorrower : Evidence := .unknown
  deriving Repr

def Referral.check (r : Referral) (f : ConsumerLoanScope.Facts) (d : FinancialDifficulty) : Guard :=
  let c := f.context
  c.sameLoan r.loan adviceSource "Tatsächliche Verweisung" (.all [
    .check "Genau dieser Darlehensgeber verweist genau diesen Darlehensnehmer an die bezeichnete Stelle"
      (r.issuer == c.reference.lender && r.recipient == c.reference.borrower && !r.institution.isEmpty),
    r.providerKind.guard,
    r.received.seen c.asOf "Konkrete Verweisung ist dem Darlehensnehmer tatsächlich erteilt" [adviceSource],
    match r.received.when? with
    | some received => .all [supportedLoan f received adviceSource, d.check f received]
    | none => fact adviceSource "Zeitbezug der konkreten Verweisung zur fortdauernden Schwierigkeit ist offen" .unknown,
    fact adviceSource "Verweisung betrifft diese Zahlungsschwierigkeiten des Darlehensnehmers"
      r.thisReferralAddressesTheCurrentDifficulty,
    fact adviceSource "Beratungsstelle ist für genau diesen Darlehensnehmer leicht zugänglich"
      r.readilyAccessibleForThisBorrower])

/-- Jeder angebotenen Maßnahme liegt ein konkret zugeordneter Vorschlag zugrunde.
    Die Liste im Gesetz ist beispielhaft. -/
inductive TermsAdjustment where
  | extension | loanType | deferAllInPeriod | deferSomeInPeriod | reduceBorrowingRate
  | paymentBreak | partialRepayment | currencyConversion | partialForgiveness | debtConsolidation
  | other (description : String)
  deriving Repr

def TermsAdjustment.number : TermsAdjustment → Option Nat
  | .extension => some 1 | .loanType => some 2
  | .deferAllInPeriod | .deferSomeInPeriod => some 3
  | .reduceBorrowingRate => some 4 | .paymentBreak => some 5 | .partialRepayment => some 6
  | .currencyConversion => some 7 | .partialForgiveness | .debtConsolidation => some 8
  | .other _ => none

inductive Measure where
  | refinanceFully | refinancePartially
  | changeTerms (details : List TermsAdjustment)
  | other (description : String)
  deriving Repr

def Measure.catalogueNumbers : Measure → List Nat
  | .changeTerms kinds => (kinds.filterMap TermsAdjustment.number).eraseDups
  | _ => []

def Measure.identified : Measure → Bool
  | .other description => !description.isEmpty
  | .changeTerms values => !values.isEmpty && values.all (fun value =>
      match value with | .other description => !description.isEmpty | _ => true)
  | _ => true

structure Enforcement where
  loan : LoanRef
  procedure : String
  creditor : String
  debtor : String
  period : ReviewPeriod
  enforcementOfOwnClaimFromThisLoan : Evidence := .unknown
  initiated : Observation := .unknown
  deriving Repr

def Enforcement.scope (e : Enforcement) (f : ConsumerLoanScope.Facts) (atTime : Moment) : Guard :=
  f.context.sameLoan e.loan forbearanceSource "Durchsetzungsverfahren" (.all [
    .check "Konkretes Durchsetzungsverfahren, Darlehensgeber und Darlehensnehmer sind identifiziert"
      (!e.procedure.isEmpty && e.creditor == f.context.reference.lender && e.debtor == f.context.reference.borrower),
    e.period.covers atTime forbearanceSource,
    fact forbearanceSource "Bezeichnete Zwangsvollstreckung dient der Durchsetzung eigener Ansprüche aus dem Darlehen"
      e.enforcementOfOwnClaimFromThisLoan])

structure SuitabilityReview where
  loan : LoanRef
  procedure : String
  period : ReviewPeriod
  forbearanceAppropriate : Evidence := .unknown
  justifiedRepeat : Evidence := .unknown
  deriving Repr

def SuitabilityReview.assess (a : SuitabilityReview) (e : Enforcement) (atTime : Moment)
    (source label : String) (value : Evidence) : Guard :=
  if a.loan != e.loan || a.procedure != e.procedure then
    fact source "Rechtliche Beurteilung betrifft ein anderes Darlehen oder Durchsetzungsverfahren" .unknown
  else .all [a.period.covers atTime source, fact source label value]

structure Offer where
  loan : LoanRef
  procedure : String
  id : String
  measure : Measure
  issuer : String
  recipient : String
  received : Observation := .unknown
  seriousAndAvailable : Evidence := .unknown
  addressesIndividualCircumstances : Evidence := .unknown
  appropriateScope : Evidence := .unknown
  noLaterAtSharedNoticeTime : Evidence := .unknown
  sharedDeadlineNotice : Option String := none
  adequateForbearanceActuallyProvided : Evidence := .unknown
  provided : Observation := .unknown
  providedBeforeEnforcementAtSharedTime : Evidence := .unknown
  deriving Repr

private def Offer.matches (o : Offer) (e : Enforcement) : Bool :=
  o.loan == e.loan && o.procedure == e.procedure

def Offer.measureScope (o : Offer) (e : Enforcement) : Guard :=
  if !o.matches e then fact forbearanceSource "Nachsichtsmaßnahme betrifft ein anderes Durchsetzungsverfahren oder Darlehen" .unknown
  else .all [
    .check "Die konkret beschriebene Maßnahme wird vom Gläubiger dem bezeichneten Darlehensnehmer zugeordnet"
      (!o.id.isEmpty && o.measure.identified && o.issuer == e.creditor && o.recipient == e.debtor),
    fact tailoredSource "Die konkrete Nachsicht berücksichtigt die Umstände dieses Darlehensnehmers" o.addressesIndividualCircumstances,
    fact forbearanceSource "Die konkrete Maßnahme ist im Verfahren ihrem Inhalt nach angemessen" o.appropriateScope]

def Offer.qualifies (o : Offer) (e : Enforcement) (throughTime : Moment) : Guard :=
  if !o.matches e then fact forbearanceSource "Nachsichtsangebot betrifft ein anderes Durchsetzungsverfahren oder Darlehen" .unknown
  else .all [o.measureScope e,
    o.received.seen throughTime "Nachsichtsmaßnahme wurde dem Darlehensnehmer tatsächlich angeboten" [forbearanceSource],
    fact forbearanceSource "Das konkrete auf Nachsicht gerichtete Angebot ist ernsthaft und durchführbar" o.seriousAndAvailable]

private def Offer.beforeEnforcement (o : Offer) (started : Moment) : Guard :=
  match o.provided with
  | .occurred provided =>
    if provided.tick? == started.tick? then
      fact forbearanceSource "Nachsicht wurde bei gleicher Marke nachweislich vor der tatsächlichen Einleitung gewährt"
        o.providedBeforeEnforcementAtSharedTime
      else .check "Nachsicht wurde vor Einleitung tatsächlich gewährt" (provided.noLaterThan started)
  | _ => fact forbearanceSource "Zeitlicher Vorrang der tatsächlichen Nachsicht bleibt offen" .unknown

private def Offer.byDeadlineNotice (o : Offer) (atTime : Moment) (warningId : String) : Guard :=
  match o.received with
  | .occurred received =>
    if received.tick? == atTime.tick? then
      if !warningId.isEmpty && o.sharedDeadlineNotice == some warningId then
        fact forbearanceSource "Das Angebot ist bei gleicher Zeitmarke spätestens mit der identifizierten Fristsetzung erteilt"
          o.noLaterAtSharedNoticeTime
      else fact forbearanceSource "Die Reihenfolge für genau diese gleichzeitig datierte Fristsetzung bleibt offen" .unknown
    else .check "Nachsichtsangebot ging vor der konkreten Fristsetzung zu" (received.noLaterThan atTime)
  | .absent => fact forbearanceSource "Kein Angebot bis zum maßgeblichen Zeitpunkt belegt" .no
  | .unknown => fact forbearanceSource "Zeiten des Angebots und der Fristsetzung sind nicht vergleichbar" .unknown
  | .disputed => fact forbearanceSource "Zeit des Nachsichtsangebots ist widersprüchlich belegt" .disputed

structure PriorOffers where
  records : List Offer := []
  completeThrough : Option Moment := none
  registerComplete : Evidence := .unknown
  deriving Repr

def PriorOffers.qualifyingBefore (p : PriorOffers) (e : Enforcement) (atTime : Moment) : Guard :=
  let relevant := p.records.filter (·.matches e)
  let candidates := relevant.map (fun o => .all [
    o.qualifies e atTime,
    match o.received.when? with
    | some earlier =>
      if earlier.tick? == atTime.tick? then
        fact repeatedSource "Reihenfolge der Angebote bei gleicher Zeitmarke bleibt offen" .unknown
      else .check "Das frühere Angebot wurde vor dem beurteilten Wiederholungsanlass erteilt"
        (earlier.noLaterThan atTime)
    | none => fact repeatedSource "Konkretes früheres Angebot ist zeitlich nicht bestimmt" .unknown])
  let coverage := match p.completeThrough with
    | some throughTime => atTime.noLaterThan throughTime
    | none => false
  .any (candidates ++
    [if coverage && p.registerComplete == .yes then .bottom
     else fact repeatedSource "Verzeichnis früherer beachtlicher Angebote reicht nicht vollständig bis zum Wiederholungsanlass"
       (if p.registerComplete == .disputed then .disputed else .unknown)])

structure TermsChange where
  loan : LoanRef
  procedure : String
  change : String
  changesConditionsUnderSubsection2 : Evidence := .unknown
  continuedSameContract : Evidence := .unknown
  changeEffective : Observation := .unknown
  distinctChangeOfConditions : Evidence := .unknown
  clearIncreaseOfTotalAmount : Evidence := .unknown
  deriving Repr

def TermsChange.excludesNewAssessment (t : TermsChange) (f : ConsumerLoanScope.Facts) (e : Enforcement) : Guard :=
  if t.loan != e.loan || t.procedure != e.procedure then
    fact reassessmentSource "Änderungsakte ist für ein anderes Darlehen oder Durchsetzungsverfahren bestimmt" .unknown
  else .all [
    .check "Konkreter Änderungsakt ist bezeichnet" !t.change.isEmpty,
    t.changeEffective.seen f.context.asOf "Bedingungen wurden tatsächlich geändert" [reassessmentSource],
    (match t.changeEffective.when? with
    | some atTime => .all [supportedLoan f atTime reassessmentSource, e.scope f atTime]
    | none => fact reassessmentSource "Wirkungszeit der Änderung für genau dieses Darlehen ist offen" .unknown),
    fact reassessmentSource "Genau vereinbarte Änderung dient als Nachsichtsmaßnahme gemäß Absatz 2 Satz 3"
      t.changesConditionsUnderSubsection2,
    fact reassessmentSource "Bedingungen des fortbestehenden Vertrags wurden geändert"
      t.distinctChangeOfConditions,
    fact reassessmentSource "Der bisherige Allgemein-Verbraucherdarlehensvertrag bleibt rechtlich bestehen"
      t.continuedSameContract,
    .deny (fact reassessmentSource "Der maßgebliche Gesamtbetrag wurde rechtlich deutlich erhöht"
      t.clearIncreaseOfTotalAmount)]

structure Facts where
  loan : ConsumerLoanScope.Facts
  difficulties : Assessment FinancialDifficulty := .unknown
  referral : Assessment Referral := .unknown
  enforcement : Assessment Enforcement := .unknown
  suitability : Assessment SuitabilityReview := .unknown
  earlierOffers : PriorOffers := {}
  currentOffer : Assessment Offer := .unknown
  termsChange : Assessment TermsChange := .unknown
  prospectiveReviewAt : Option Moment := none
  offerRecordCompleteForDeadline : Evidence := .unknown
  deriving Repr

def Facts.referralDuty (f : Facts) : Guard := .all [
  supportedLoan f.loan f.loan.context.asOf adviceSource,
  f.difficulties.guard adviceSource "Tatsächliche finanzielle Schwierigkeiten" (·.check f.loan f.loan.context.asOf)]

def Facts.referralComplied (f : Facts) : Guard :=
  f.difficulties.guard adviceSource "Verweisung ist mit einer konkreten Schwierigkeit verknüpft" (fun d =>
    f.referral.guard adviceSource "An leicht zugängliche Stelle wurde tatsächlich verwiesen" (·.check f.loan d))

def Facts.repeatJustifiedAt (f : Facts) (e : Enforcement) (atTime : Moment) : Guard :=
  f.suitability.guard repeatedSource "Für diese Wiederholungsentscheidung liegt eine Beurteilung vor"
    (fun a => a.assess e atTime repeatedSource "Begründeter Ausnahmefall für erneutes Anbieten" a.justifiedRepeat)

def Facts.forbearanceDutyAt (f : Facts) (e : Enforcement) (atTime : Moment) : Guard := .all [
  supportedLoan f.loan atTime forbearanceSource, e.scope f.loan atTime,
  (match e.initiated with
  | .occurred started => .check "Geprüfter Zeitpunkt liegt spätestens an der tatsächlichen Einleitung" (atTime.noLaterThan started)
  | _ => .top),
  f.suitability.guard forbearanceSource "Angemessenheitsprüfung für diese Durchsetzung" (fun a =>
    a.assess e atTime forbearanceSource "Nachsicht ist nach den Umständen der konkreten Durchsetzung angebracht"
      a.forbearanceAppropriate),
  .any [.deny (f.earlierOffers.qualifyingBefore e atTime), f.repeatJustifiedAt e atTime]]

def Facts.noRepeatedDutyAt (f : Facts) (e : Enforcement) (atTime : Moment) : Guard := .all [
  supportedLoan f.loan atTime repeatedSource, e.scope f.loan atTime,
  f.earlierOffers.qualifyingBefore e atTime, .deny (f.repeatJustifiedAt e atTime)]

def Facts.forbearanceProvided (f : Facts) (e : Enforcement) : Guard :=
  let asOf := f.loan.context.asOf
  .all [e.initiated.seen asOf "Zugeordnetes Durchsetzungsverfahren wurde tatsächlich eingeleitet" [forbearanceSource],
    match e.initiated.when? with
    | none => fact forbearanceSource "Für die Prüfung der historischen Einleitung fehlt ihre Zeitmarke" .unknown
    | some started =>
      f.currentOffer.guard forbearanceSource "Konkrete Nachsicht vor Einleitung" (fun o =>
        if !o.matches e then fact forbearanceSource "Tatsächliche Gewährung ist für das bezeichnete Verfahren offen" .unknown
        else .all [supportedLoan f.loan started forbearanceSource, e.scope f.loan started, o.measureScope e,
          o.provided.seen asOf "Spezifische Nachsichtsmaßnahme wurde nachweislich gewährt" [forbearanceSource],
          o.beforeEnforcement started,
          fact forbearanceSource "Tatsächlich gewährte Maßnahme entspricht dieser rechtlich angemessenen Nachsicht"
            o.adequateForbearanceActuallyProvided])]

/-- Der Aufrufer bindet die erwogene Rechtsdurchsetzung und die Fristsetzung
    des § 498 an dasselbe Darlehen, dieselben Parteien und dieselbe Verfahrensakte. -/
def Facts.dutyForSection498 (f : Facts) (loan : LoanRef) (procedure : String) (atTime : Moment) : Guard :=
  f.loan.context.sameLoan loan forbearanceSource "§ 498-Fristsetzung" (
    f.enforcement.guard forbearanceSource "Der § 498-Fristsetzung zugeordnetes Durchsetzungsverfahren" (fun e =>
      if e.procedure == procedure then f.forbearanceDutyAt e atTime
      else fact forbearanceSource "Die § 498-Fristsetzung benennt ein anderes Durchsetzungsverfahren" .unknown))

def Facts.timelyOfferForSection498 (f : Facts) (loan : LoanRef) (procedure : String) (atTime : Moment)
    (warningId : String := "") : Guard :=
  f.loan.context.sameLoan loan forbearanceSource "§ 498-Fristsetzung" (
    f.enforcement.guard forbearanceSource "Der § 498-Fristsetzung zugeordnetes Durchsetzungsverfahren" (fun e =>
      if e.procedure != procedure then fact forbearanceSource "Die § 498-Fristsetzung benennt ein anderes Durchsetzungsverfahren" .unknown
      else .all [supportedLoan f.loan atTime forbearanceSource, e.scope f.loan atTime,
        let offer := f.currentOffer.guard forbearanceSource "Vor oder mit der Fristsetzung tatsächlich übermitteltes Nachsichtsangebot"
          (fun o => if o.matches e then .all [o.qualifies e atTime, o.byDeadlineNotice atTime warningId]
            else fact forbearanceSource "Fristsetzungsangebot ist für das bezeichnete Verfahren offen" .unknown)
        if offer.established false && f.offerRecordCompleteForDeadline != .yes then
          fact forbearanceSource "Weitere geeignete Angebote in der für diese Fristsetzung unvollständigen Akte bleiben offen"
            (if f.offerRecordCompleteForDeadline == .disputed then .disputed else .unknown)
        else offer]))

def Facts.creditworthinessExcluded (f : Facts) : Guard :=
  f.enforcement.guard reassessmentSource "Der Nachsicht zugeordnete Durchsetzung" (fun e =>
    f.termsChange.guard reassessmentSource "Tatsächlich zugeordnete Vertragsänderung" (·.excludesNewAssessment f.loan e))

private def measureSource (n : Nat) : String := s!"bgb.497a.2.3.{n}.example-measure"

private def finding (f : Facts) (id : String) (sources : List String) (text : String)
    (guard : Guard) (whenEffective : Option Tick := none) : Branch String :=
  ⟨"consumer-loan-forbearance-" ++ id, sources, f.loan.context.subject, text, guard,
    if guard.established then whenEffective else none⟩

def Facts.offeredCandidate (f : Facts) (e : Enforcement) (n : Option Nat) : Guard :=
  let asOf := f.loan.context.asOf
  f.currentOffer.guard typesSource "Konkret geprüfte Kategorie der Nachsicht" (fun o => .all [
    supportedLoan f.loan asOf forbearanceSource, e.scope f.loan asOf, o.qualifies e asOf,
    match n with
    | none => .top
    | some number => .check "Bezeichnete Nachsichtsform stimmt mit dem gesetzlichen Beispiel überein"
      (o.measure.catalogueNumbers.contains number)])

def Facts.rules (f : Facts) : List (Branch String) :=
  let asOf := f.loan.context.asOf
  let dutyTime := f.prospectiveReviewAt.getD asOf
  let enforcement (source : String) (k : Enforcement → Guard) :=
    f.enforcement.guard source "Rechtlich zugeordnetes Durchsetzungsverfahren" k
  [finding f "referral-duty" [adviceSource] "Der Darlehensgeber muss an einen leicht zugänglichen Schuldnerberatungsdienst nach dem SchuBerDG verweisen."
      f.referralDuty asOf.tick?,
   finding f "referral-provided" [adviceSource] "Eine konkrete, für diesen Verbraucher leicht zugängliche gesetzliche Schuldnerberatung wurde bezeichnet."
      f.referralComplied,
   finding f "duty-before-enforcement" [forbearanceSource, repeatedSource]
      "Vor der konkret bezeichneten Zwangsvollstreckung ist angemessene Nachsicht geboten."
      (enforcement forbearanceSource (fun e => f.forbearanceDutyAt e dutyTime)) dutyTime.tick?,
   finding f "forbearance-provided" [forbearanceSource, tailoredSource]
      "Die angemessene einzelfallbezogene Nachsicht war für dieses Verfahren vor seiner tatsächlichen Einleitung gewährt."
      (enforcement forbearanceSource f.forbearanceProvided),
   finding f "concrete-measure" [typesSource, tailoredSource]
      "Eine konkret bezeichnete Nachsichtsform berücksichtigt die individuellen Umstände und ist rechtlich angemessen."
      (enforcement typesSource (fun e => f.offeredCandidate e none)),
   finding f "repeat-not-required" [repeatedSource]
      "Zu diesem Zeitbezug besteht für die konkrete Durchsetzung keine Pflicht, Nachsicht erneut anzubieten."
      (enforcement repeatedSource (fun e => f.noRepeatedDutyAt e dutyTime)),
   finding f "creditworthiness-exception" [reassessmentSource]
      "§ 505a findet auf diese Änderung des fortbestehenden Darlehens keine Anwendung."
      f.creditworthinessExcluded] ++
  (List.range 8).map (fun i =>
    let n := i + 1
    finding f s!"catalogue-example-{n}" [measureSource n, typesSource]
      s!"Die konkret angebotene Vertragsänderung umfasst die gesetzliche Nachsichtsform nach § 497a Abs. 2 S. 3 Nr. {n}."
      (enforcement typesSource (fun e => f.offeredCandidate e (some n))))

namespace Examples

def day (d : Std.Time.Day.Ordinal) : Moment :=
  ⟨Std.Time.PlainDate.ofYearMonthDayClip 2026 12 d, 0⟩

def loanRef : LoanRef := ⟨"Darlehen K27", "Bank Büro", "Mina"⟩

def loanContext : ConsumerLoanScope.Context :=
  ⟨loanRef, day 1, day 28, .concluded, .given .yes, .given .yes, .yes, .yes, .yes⟩

def loan : ConsumerLoanScope.Facts :=
  ⟨loanContext, .yes, .absent .yes, .absent .yes, .absent .yes, .absent .yes, .absent .yes, .absent .yes,
    ⟨none, .yes⟩, .absent .yes⟩

def reviewPeriod : ReviewPeriod := ⟨day 8, day 28, .yes⟩

def difficulty : FinancialDifficulty := ⟨loanRef, reviewPeriod, .yes⟩

def referral : Referral := ⟨loanRef, loanRef.lender, loanRef.borrower, "Schuldnerberatung Nord",
  .qualifiedIndependent, .occurred (day 9), .yes, .yes⟩

def enforcement : Enforcement := ⟨loanRef, "Zwangsvollstreckung Z1", loanRef.lender, loanRef.borrower,
  reviewPeriod, .yes, .occurred (day 24)⟩

def suitability : SuitabilityReview := ⟨loanRef, enforcement.procedure, reviewPeriod, .yes, .no⟩

def offer (measure : Measure := .changeTerms [.deferSomeInPeriod]) : Offer where
  loan := loanRef
  procedure := enforcement.procedure
  id := "Teilzahlungsangebot O1"
  measure := measure
  issuer := loanRef.lender
  recipient := loanRef.borrower
  received := .occurred (day 15)
  seriousAndAvailable := .yes
  addressesIndividualCircumstances := .yes
  appropriateScope := .yes
  adequateForbearanceActuallyProvided := .yes
  provided := .occurred (day 17)

def change : TermsChange := ⟨loanRef, enforcement.procedure, "Wirksame Änderung A1", .yes, .yes,
  .occurred (day 18), .yes, .no⟩

def base : Facts where
  loan := loan
  difficulties := .recorded difficulty
  referral := .recorded referral
  enforcement := .recorded enforcement
  suitability := .recorded suitability
  earlierOffers := ⟨[], some (day 22), .yes⟩
  currentOffer := .recorded (offer)
  termsChange := .recorded change
  prospectiveReviewAt := some (day 20)
  offerRecordCompleteForDeadline := .yes

def repeated (exception : Evidence) : Facts :=
  let reference := { suitability with justifiedRepeat := exception }
  let historical := { offer with id := "Historischer Vorschlag O0", received := .occurred (day 12) }
  { base with
    suitability := .recorded reference
    earlierOffers := ⟨[historical], some (day 22), .yes⟩ }

def openGuard (g : Guard) : Bool := !g.established && !(g.established false)

def offerAtNotice : Offer :=
  {offer with
    received := .occurred (day 20)
    noLaterAtSharedNoticeTime := .yes
    sharedDeadlineNotice := some "Fristsetzung A"}

def grantWithoutPriorOffer : Facts :=
  {base with currentOffer := .recorded {offer with received := .absent, seriousAndAvailable := .unknown}}

set_option maxRecDepth 8192
set_option maxHeartbeats 3200000

theorem referralDependsOnCurrentDifficultyAndAccessibleQualifiedProvider :
  base.referralDuty.established ∧ base.referralComplied.established ∧
  ({base with referral := .recorded {referral with providerKind := .lenderOrLoanBroker}}).referralComplied.established false ∧
  ({base with referral := .recorded {referral with providerKind := .loanBuyerOrServicer}}).referralComplied.established false ∧
  ({base with referral := .recorded {referral with readilyAccessibleForThisBorrower := .no}}).referralComplied.established false ∧
  openGuard ({base with difficulties := .recorded {difficulty with currentDifficultyFulfillingObligations := .unknown}}).referralDuty ∧
  ({base with difficulties := .recorded {difficulty with currentDifficultyFulfillingObligations := .no}}).referralDuty.established false := by decide

theorem timelyOfferAndActualForbearanceUseDifferentEvents :
  (base.dutyForSection498 loanRef enforcement.procedure (day 20)).established ∧
  (base.timelyOfferForSection498 loanRef enforcement.procedure (day 20)).established ∧
  (base.forbearanceProvided enforcement).established ∧
  (({base with currentOffer := .recorded {offer with provided := .occurred (day 25)}}).forbearanceProvided enforcement).established false ∧
  (({base with currentOffer := .recorded {offer with provided := .absent}}).forbearanceProvided enforcement).established false ∧
  (({base with currentOffer := .recorded {offer with provided := .absent}}).timelyOfferForSection498 loanRef enforcement.procedure (day 20)).established ∧
  (grantWithoutPriorOffer.forbearanceProvided enforcement).established ∧
  (grantWithoutPriorOffer.timelyOfferForSection498 loanRef enforcement.procedure (day 20)).established false ∧
  (({base with currentOffer := .recorded {offer with addressesIndividualCircumstances := .no}}).timelyOfferForSection498 loanRef enforcement.procedure (day 20)).established false ∧
  (base.dutyForSection498 loanRef enforcement.procedure (day 25)).established false ∧
  openGuard (base.dutyForSection498 loanRef "Fremdes Verfahren" (day 20)) := by decide

theorem delayedOrSharedDeadlineOffersNeedCorrectRecords :
  (({base with currentOffer := .recorded {offer with received := .occurred (day 21)}}).timelyOfferForSection498 loanRef enforcement.procedure (day 20)).established false ∧
  openGuard (({base with currentOffer := .recorded {offer with received := .occurred (day 21)}, offerRecordCompleteForDeadline := .unknown}).timelyOfferForSection498 loanRef enforcement.procedure (day 20)) ∧
  openGuard (({base with currentOffer := .recorded {offer with received := .occurred (day 20)}}).timelyOfferForSection498 loanRef enforcement.procedure (day 20)) ∧
  (({base with currentOffer := .recorded offerAtNotice}).timelyOfferForSection498 loanRef enforcement.procedure (day 20) "Fristsetzung A").established ∧
  openGuard (({base with currentOffer := .recorded offerAtNotice}).timelyOfferForSection498 loanRef enforcement.procedure (day 20) "Fristsetzung B") ∧
  (base.timelyOfferForSection498 loanRef enforcement.procedure (day 20) "Fristsetzung B").established ∧
  openGuard (base.timelyOfferForSection498 {loanRef with borrower := "Andere Person"} enforcement.procedure (day 20)) := by decide

theorem repeatedDutyDependsOnQualifiedEarlierMeasureAndJustifiedCase :
  ((repeated .no).noRepeatedDutyAt enforcement (day 20)).established ∧
  ((repeated .no).dutyForSection498 loanRef enforcement.procedure (day 20)).established false ∧
  ((repeated .yes).dutyForSection498 loanRef enforcement.procedure (day 20)).established ∧
  openGuard ((repeated .unknown).dutyForSection498 loanRef enforcement.procedure (day 20)) ∧
  openGuard (({base with earlierOffers := {}}).dutyForSection498 loanRef enforcement.procedure (day 20)) ∧
  (({base with earlierOffers := ⟨[{offer with received := .occurred (day 25)}], some (day 25), .yes⟩}).dutyForSection498 loanRef enforcement.procedure (day 20)).established := by decide

theorem creditworthinessExceptionUsesActualChangesToContinuingLoan :
  base.creditworthinessExcluded.established ∧
  ({base with termsChange := .recorded {change with clearIncreaseOfTotalAmount := .yes}}).creditworthinessExcluded.established false ∧
  ({base with termsChange := .recorded {change with continuedSameContract := .no}}).creditworthinessExcluded.established false ∧
  ({base with termsChange := .recorded {change with changeEffective := .absent}}).creditworthinessExcluded.established false ∧
  openGuard ({base with termsChange := .recorded {change with clearIncreaseOfTotalAmount := .unknown}}).creditworthinessExcluded ∧
  openGuard ({base with termsChange := .recorded {change with procedure := "Fremdes Verfahren"}}).creditworthinessExcluded := by decide

def statutoryExamples : List TermsAdjustment :=
  [.extension, .loanType, .deferAllInPeriod, .reduceBorrowingRate, .paymentBreak, .partialRepayment,
    .currencyConversion, .partialForgiveness]

private def withOffer (f : Facts) (o : Offer) : Facts := { f with currentOffer := .recorded o }

theorem catalogueIsConcreteAndNonExhaustive :
  (List.range 8).all (fun i =>
    ((withOffer base (offer (.changeTerms statutoryExamples))).offeredCandidate enforcement (some (i + 1))).established) ∧
  (({base with currentOffer := .recorded (offer (.changeTerms [.debtConsolidation]))}).offeredCandidate enforcement (some 8)).established ∧
  (({base with currentOffer := .recorded (offer (.other "Einzelfallbezogene organisatorische Nachsicht"))}).offeredCandidate enforcement none).established ∧
  (({base with currentOffer := .recorded (offer .refinancePartially)}).offeredCandidate enforcement (some 5)).established false ∧
  (({base with currentOffer := .recorded (offer .refinanceFully)}).offeredCandidate enforcement none).established := by decide

private def demo (id description : String) (facts : Facts) : PackageCase :=
  ⟨"forb-" ++ id, description, facts.rules, facts.loan.context.evaluationMark, [], []⟩

private def withChange (f : Facts) (t : TermsChange) : Facts := { f with termsChange := .recorded t }

def cases : List PackageCase := [
  demo "qualified-advice-and-forbearance" "Finanzielle Schwierigkeiten, Verweisung an zugängliche unabhängige Beratungsstelle, nachweislich geeinigte Teilstundung und anteilige Erfüllung folgen den ausdrücklich vorgegebenen Daten."
    base,
  demo "lender-own-advice" "Die tatsächlich bezeichnete Beratung wird vom Kreditgeber selbst angeboten."
    { base with referral := .recorded { referral with providerKind := .lenderOrLoanBroker } },
  demo "debt-servicer-advice" "Die tatsächlich bezeichnete Beratung stammt vom Kreditdienstleister."
    { base with referral := .recorded { referral with providerKind := .loanBuyerOrServicer } },
  demo "advice-not-accessible" "Eine eigenständige Beratungsstelle ist für Mina nachweislich nicht leicht zugänglich."
    { base with referral := .recorded { referral with readilyAccessibleForThisBorrower := .no } },
  demo "difficulty-only-expected" "Zahlungsschwierigkeiten werden lediglich erwartet. Gegenwärtige Erfüllungsschwierigkeiten sind für die hier geprüfte Grundlage verneint."
    { base with difficulties := .recorded { difficulty with currentDifficultyFulfillingObligations := .no } },
  demo "difficulty-open" "Für die finanziellen Schwierigkeiten ist weder Bestand noch Ausschluss bezeugt."
    { base with difficulties := .recorded { difficulty with currentDifficultyFulfillingObligations := .unknown } },
  demo "late-actual-forbearance" "Das Angebot wurde frühzeitig gemacht. Tatsächlich gewährte Nachsicht trat erst nach der Einleitung ein."
    (withOffer base { offer with provided := .occurred (day 25) }),
  demo "actual-measure-without-offer" "Der Darlehensgeber gewährte der Darlehensnehmerin bereits nachweislich angemessene einzelfallbezogene Nachsicht vor Einleitung. Ein vorheriges Nachsichtsangebot gab es nachweislich nicht."
    grantWithoutPriorOffer,
  demo "untailored-measure" "Eine abstrakte Zahlungsunterbrechung ging frühzeitig zu und berücksichtigt nachweislich die individuellen Fallumstände nicht."
    (withOffer base { offer with addressesIndividualCircumstances := .no }),
  demo "legally-open-appropriateness" "Von der angebotenen Maßnahme getrennt bleibt offen, ob in dieser konkreten Vollstreckung Nachsicht angebracht war."
    { base with suitability := .recorded { suitability with forbearanceAppropriate := .unknown } },
  demo "repeat-unnecessary" "Die Akte enthält ein früheres qualifiziertes Angebot und verneint den begründeten Wiederholungsfall."
    (repeated .no),
  demo "repeat-justified" "Die Fallakte weist einen begründeten erneuten Angebotsanlass trotz früheren Angebots aus."
    (repeated .yes),
  demo "repeat-justification-open" "Für ein früher einschlägiges Angebot ist ein weiterer begründeter Anlass offen."
    (repeated .unknown),
  demo "prior-record-open" "Eine geprüfte vollständige Liste früherer Angebote fehlt. Die behauptete erstmalige Pflicht bleibt offen."
    { base with earlierOffers := {} },
  demo "changed-continuing-loan" "Die Nachsichtsmaßnahme verändert einen fortbestehenden Vertrag ohne deutlich erhöhten Gesamtbetrag."
    base,
  demo "changed-no-longer-same-loan" "Der frühere Darlehensvertrag besteht nachweislich nicht fort. Eine beurteilte deutliche Erhöhung bleibt unerheblich für diese Sperre."
    (withChange base { change with continuedSameContract := .no }),
  demo "clearly-increased-total" "Derselbe Vertrag besteht fort und sein Gesamtbetrag wurde deutlich erhöht."
    (withChange base { change with clearIncreaseOfTotalAmount := .yes }),
  demo "amount-evaluation-open" "Ob der Gesamtbetrag bei der Vertragsänderung deutlich erhöht wurde, bleibt offen."
    (withChange base { change with clearIncreaseOfTotalAmount := .unknown }),
  demo "catalogue-all-eight" "Die Fallakte belegt Nachsicht mit konkret bezeichneten Formen aus allen acht gesetzlichen Nummern."
    (withOffer base (offer (.changeTerms statutoryExamples))),
  demo "partial-refinancing" "Das Darlehen wird rechtlich geprüft anteilig umgeschuldet."
    (withOffer base (offer .refinancePartially)),
  demo "other-appropriate-measure" "Die Akte kennzeichnet eine konkrete gesetzlich nicht eigens aufgezählte Nachsichtsmaßnahme als angemessen."
    (withOffer base (offer (.other "Verbindliche einzelfallbezogene Stundungsorganisation")))]

end Examples

def package : Package :=
  ⟨"consumer-loan-forbearance", "Schuldnerberatung und Nachsicht bei Allgemein-Verbraucherdarlehen (§ 497a BGB)", Examples.cases⟩

end GermanLegalLean.BGB.ConsumerLoanForbearance
