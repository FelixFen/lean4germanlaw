import GermanLegalLean.Statutes.BGB.MaintenanceAndModernisation
import GermanLegalLean.Statutes.BGB.AvoidanceGrounds
import GermanLegalLean.Statutes.BGB.Form

namespace GermanLegalLean.BGB.ModernisationNotice

open LeaseObligationsAndRentReduction (LeaseContext LeaseRef ProjectRef)
open MaintenanceAndModernisation (Modernisation issue)
open TenantImprovementsAndPenalty (contractAt leaseType observedEvent)
open AvoidanceGrounds (Moment Observation)
open PerformanceBreach (Occurrence)
open Obligations (Datum)
open Deadlines (Date dateText)

abbrev noticeSource := "bgb.555c.1.1.landlord-announces-to-tenant"
abbrev leadSource := "bgb.555c.1.1.minimum-three-month-lead-time"
abbrev formSource := "bgb.555c.1.1.notice-in-text-form"
abbrev contentSource := "bgb.555c.1.2.mandatory-notice-content"
abbrev natureSource := "bgb.555c.1.2.1.nature-of-the-work"
abbrev extentSource := "bgb.555c.1.2.1.material-features-of-expected-extent"
abbrev startSource := "bgb.555c.1.2.2.expected-start"
abbrev durationSource := "bgb.555c.1.2.2.expected-duration"
abbrev rentSource := "bgb.555c.1.2.3.expected-increase-under-559-or-559c"
abbrev runningSource := "bgb.555c.1.2.3.expected-future-operating-costs"
abbrev hardshipFormSource := "bgb.555c.2.1.hint-on-hardship-form"
abbrev hardshipTimeSource := "bgb.555c.2.1.hint-on-hardship-time-limit"
abbrev standardSource := "bgb.555c.3.1.general-standard-values-for-categories-one-or-two"
abbrev exceptionSource := "bgb.555c.4.1.conjunctive-minor-modernisation-exception"
abbrev protectionSource := "bgb.555c.5.1.adverse-agreement-ineffective"
abbrev simplifiedNoticeSource := "bgb.559c.5.1.announcement-rules-apply-to-the-simplified-route"
abbrev simplifiedDisclosureSource := "bgb.559c.5.1.1.disclose-the-simplified-route-in-the-notice"
abbrev simplifiedCostsSource := "bgb.559c.5.1.2.no-operating-cost-estimate-in-the-simplified-route"

private def premise (source label : String) (evidence : Evidence) : Guard := .fact label evidence [source]
private def gap (source label : String) : Guard := premise source label .unknown

inductive IncreaseRoute where
  | ordinary559 | simplified559c | neitherStatutoryRoute | unknown | disputed
  deriving Repr

def IncreaseRoute.ordinaryOrSimplified : IncreaseRoute → Guard
  | .ordinary559 | .simplified559c => premise rentSource "Der Vermieter beabsichtigt eine Erhöhung nach § 559 oder § 559c" .yes
  | .neitherStatutoryRoute => premise rentSource "Der Vermieter beabsichtigt eine Erhöhung nach § 559 oder § 559c" .no
  | .unknown => gap rentSource "Der Vermieter beabsichtigt eine Erhöhung nach § 559 oder § 559c"
  | .disputed => premise rentSource "Die Absicht einer Erhöhung nach § 559 oder § 559c ist streitig" .disputed

def IncreaseRoute.isSimplified : IncreaseRoute → Guard
  | .simplified559c => premise simplifiedDisclosureSource "Erhöhung im vereinfachten Verfahren nach § 559c ist beabsichtigt" .yes
  | .ordinary559 | .neitherStatutoryRoute => premise simplifiedDisclosureSource "Erhöhung im vereinfachten Verfahren nach § 559c ist beabsichtigt" .no
  | .unknown => gap simplifiedDisclosureSource "Ob das vereinfachte Verfahren nach § 559c beabsichtigt ist"
  | .disputed => premise simplifiedDisclosureSource "Die Wahl des vereinfachten Verfahrens ist streitig" .disputed

/-- The current plan and an actual commencement are distinct observations.
    An unconfirmed event supplies no date for the minimum period. -/
inductive Beginning where
  | projected (calendarDay : Datum Date) (notYetStarted : Evidence)
  | occurred (time : Moment)
  | unknown | disputed
  deriving Repr

structure LeadTime where
  firstPermittedStart : Date
  sources : List String
  deriving Repr

def earliestStart (receipt : Date) : Except Deadlines.InputIssue LeadTime := do
  let waiting ← Deadlines.periodEnd receipt .event (.months 3)
  return ⟨waiting.lastDay.addDays 1, waiting.sources⟩

private def withinLeadTime (delivery : Moment) (start : Date) : Guard :=
  match earliestStart delivery.day with
  | .ok earliest => .all [
      .assumed "Die Mindestvorlaufzeit beginnt mit Zugang. Der Arbeitsbeginn kann auf den ersten Tag nach Ablauf der vollen drei Monate fallen."
        true [leadSource, Deadlines.scopeSource],
      .atom ⟨s!"Zugangstag {dateText delivery.day}. Erster zulässiger Beginn nach der Wartezeit am {dateText earliest.firstPermittedStart}",
        .yes, .comparison, leadSource :: earliest.sources⟩,
      .check s!"Maßgeblicher Beginn {dateText start} liegt am oder nach diesem Kalendertag"
        ((compare earliest.firstPermittedStart start).isLE)]
  | .error _ => gap leadSource "Der Drei-Monats-Zeitraum lässt sich aus dem belegten Zugangstag bestimmen"

def Beginning.meetsLeadTime (beginning : Beginning) (receipt assessment : Moment) : Guard :=
  match beginning with
  | .projected date notYetStarted => .all [
      premise leadSource "Die Arbeiten haben zum Prüfzeitpunkt noch nicht begonnen" notYetStarted,
      date.checked "Aktuell vorgesehener Kalendertag des Beginns" [leadSource] fun start => .all [
        .check "Der geplante Beginn liegt am Prüfungstag oder später" (compare assessment.day start).isLE,
        withinLeadTime receipt start]]
  | .occurred date => .all [
      .check "Der tatsächliche Arbeitsbeginn ist bis zum Prüfzeitpunkt eingetreten" (date.noLaterThan assessment),
      withinLeadTime receipt date.day]
  | .unknown => gap leadSource "Der maßgebliche geplante oder tatsächliche Arbeitsbeginn ist belegt"
  | .disputed => premise leadSource "Der maßgebliche Arbeitsbeginn ist streitig" .disputed

structure Review where
  measure : Modernisation
  assessment : Moment
  beginning : Beginning := .unknown
  negligibleInterferenceWithThisProperty : Evidence := .unknown
  leadsOnlyToNegligibleRentIncrease : Evidence := .unknown
  increaseRoute : IncreaseRoute := .unknown
  institutionalTenancyUnder578III : Evidence := .unknown
  deriving Repr

def Review.inScope (r : Review) (lease : LeaseContext) : Guard := .all [r.measure.qualifies lease,
  match r.assessment.tick? with
  | some time => r.measure.ref.reviewWithinArchive lease time noticeSource
  | none => gap noticeSource "Ein dem Prüfzeitpunkt zuordenbarer Kalendertag ist festgestellt"]

def Review.minorTest (r : Review) : Guard := .all [
  premise exceptionSource "Die bestimmte Modernisierung wirkt sich nur unerheblich auf diese Mietsache aus"
    r.negligibleInterferenceWithThisProperty,
  premise exceptionSource "Die bestimmte Modernisierung führt nur zu einer unerheblichen Mieterhöhung"
    r.leadsOnlyToNegligibleRentIncrease]

def Review.minorException (r : Review) (lease : LeaseContext) : Guard :=
  .all [r.inScope lease, r.minorTest]

def Review.noticeDuty (r : Review) (lease : LeaseContext) : Guard :=
  .all [r.inScope lease, .deny r.minorTest]

def Review.rentRuleScope (r : Review) (lease : LeaseContext) : Guard := .any [
  leaseType lease .housingOnly rentSource,
  premise rentSource "Die Anmietung der Räume fällt unter die entsprechende Anwendung der §§ 558 bis 559d nach § 578 Abs. 3"
    r.institutionalTenancyUnder578III]

def Review.intendedIncrease (r : Review) (lease : LeaseContext) : Guard :=
  .all [r.rentRuleScope lease, r.increaseRoute.ordinaryOrSimplified]

def Review.intendedSimplifiedIncrease (r : Review) (lease : LeaseContext) : Guard :=
  .all [r.rentRuleScope lease, r.increaseRoute.isSimplified]

def Review.amountRequired (r : Review) (lease : LeaseContext) : Guard :=
  .all [r.noticeDuty lease, r.intendedIncrease lease]

def Review.simplifiedNotice (r : Review) (lease : LeaseContext) : Guard :=
  .all [r.noticeDuty lease, r.intendedSimplifiedIncrease lease]

def Review.operatingCostsRequired (r : Review) (lease : LeaseContext) : Guard :=
  .all [r.noticeDuty lease, .deny (r.intendedSimplifiedIncrease lease)]

def Review.standardValuesAllowed (r : Review) (lease : LeaseContext) : Guard :=
  .all [r.noticeDuty lease, .any [r.measure.category lease .finalEnergy,
                                r.measure.category lease .primaryEnergyOrClimate]]

open Guard in
theorem minorExceptionDisplacesNoticeDuty (r : Review) (lease : LeaseContext)
    (h : (r.minorException lease).established = true) :
    (r.noticeDuty lease).established false = true := by
  have minor : r.minorTest.established = true := by
    simp [Review.minorException, all, established] at h
    exact h.2
  simp [Review.noticeDuty, all, deny, established, minor]

open Guard in
theorem simplifiedProcedureDisplacesOperatingCostDisclosure (r : Review) (lease : LeaseContext)
    (h : (r.simplifiedNotice lease).established = true) :
    (r.operatingCostsRequired lease).established false = true := by
  have simplified : (r.intendedSimplifiedIncrease lease).established = true := by
    simp [Review.simplifiedNotice, all, established] at h
    exact h.2
  simp [Review.operatingCostsRequired, all, deny, established, simplified]

inductive DisclosedStart where
  | day (date : Date)
  | period (first last : Date)
  | otherDescription (wording : String)
  | missing | unknown | disputed
  deriving Repr

def DisclosedStart.stated : DisclosedStart → Guard
  | .day date => premise startSource s!"Das Dokument nennt {dateText date} als voraussichtlichen Beginn" .yes
  | .period first last => .all [
      premise startSource s!"Das Dokument gibt den Zeitraum vom {dateText first} bis zum {dateText last} an" .yes,
      .check "Der angegebene Zeitraum ist chronologisch geordnet" (compare first last).isLE]
  | .otherDescription wording => .all [
      premise startSource s!"Das Dokument beschreibt den voraussichtlichen Beginn durch {wording}" .yes,
      .check "Die sonstige Angabe zum Beginn hat einen konkret benannten Inhalt" !wording.isEmpty]
  | .missing => premise startSource "Das Dokument enthält eine Angabe zum voraussichtlichen Beginn" .no
  | .unknown => gap startSource "Im Dokument mitgeteilter voraussichtlicher Beginn"
  | .disputed => premise startSource "Die Angabe zum voraussichtlichen Beginn im Dokument ist streitig" .disputed

structure RequiredContent where
  natureOfThisWorkDescribed : Evidence := .unknown
  essentialExpectedExtentDescribed : Evidence := .unknown
  disclosedStart : DisclosedStart := .unknown
  prospectiveStartLegallyStated : Evidence := .unknown
  expectedDurationLegallyStated : Evidence := .unknown
  disclosedIncreaseInCents : Datum Nat := .unknown
  expectedIncreaseLegallyStated : Evidence := .unknown
  futureOperatingCostsLegallyDisclosed : Evidence := .unknown
  simplifiedProcedureDisclosed : Evidence := .unknown
  deriving Repr

def RequiredContent.nature (c : RequiredContent) : Guard :=
  premise natureSource "Das bestimmte Dokument beschreibt die Art der Modernisierungsmaßnahme" c.natureOfThisWorkDescribed

def RequiredContent.extent (c : RequiredContent) : Guard :=
  premise extentSource "Das bestimmte Dokument beschreibt den voraussichtlichen Umfang in wesentlichen Zügen" c.essentialExpectedExtentDescribed

def RequiredContent.start (c : RequiredContent) : Guard := .all [
  premise startSource "Der voraussichtliche Beginn des konkreten Vorhabens ist rechtlich ausreichend angegeben" c.prospectiveStartLegallyStated,
  c.disclosedStart.stated]

def RequiredContent.duration (c : RequiredContent) : Guard :=
  premise durationSource "Die voraussichtliche Dauer dieser Maßnahme ist im Dokument rechtlich ausreichend angegeben" c.expectedDurationLegallyStated

def RequiredContent.rentAmount (c : RequiredContent) : Guard := .all [
  premise rentSource "Der Betrag der erwarteten Mieterhöhung ist in dieser Ankündigung rechtlich ausreichend angegeben"
    c.expectedIncreaseLegallyStated,
  c.disclosedIncreaseInCents.checked "Im Dokument mitgeteilter erwarteter Erhöhungsbetrag" [rentSource] fun amount =>
    premise rentSource s!"Das Dokument nennt einen Erhöhungsbetrag von {amount} Cent" .yes]

def RequiredContent.operatingCosts (c : RequiredContent) : Guard :=
  premise runningSource "Die voraussichtlichen künftigen Betriebskosten sind im Dokument rechtlich ausreichend angegeben"
    c.futureOperatingCostsLegallyDisclosed

def RequiredContent.simplifiedUse (c : RequiredContent) : Guard :=
  premise simplifiedDisclosureSource "Das Dokument legt den Gebrauch des vereinfachten Verfahrens offen" c.simplifiedProcedureDisclosed

def RequiredContent.costsFit (c : RequiredContent) (r : Review) (lease : LeaseContext) : Guard := .all [
  .any [.deny (r.intendedIncrease lease), c.rentAmount],
  .any [r.intendedSimplifiedIncrease lease, c.operatingCosts],
  .any [.deny (r.intendedSimplifiedIncrease lease), c.simplifiedUse]]

structure HardshipHint where
  accuratelyStatesTextForm : Evidence := .unknown
  accuratelyStatesDeadline : Evidence := .unknown
  deriving Repr

def HardshipHint.form (h : HardshipHint) : Guard :=
  premise hardshipFormSource "Das Dokument weist auf die Textform des Härteeinwands nach § 555d Abs. 3 Satz 1 hin"
    h.accuratelyStatesTextForm

def HardshipHint.timeLimit (h : HardshipHint) : Guard :=
  premise hardshipTimeSource "Das Dokument weist auf den Ablauf des auf den Zugang folgenden Monats hin"
    h.accuratelyStatesDeadline

structure NoticeRef where
  project : ProjectRef
  document : String
  issuer : String
  addressee : String
  deriving BEq, Repr

structure Notice where
  ref : NoticeRef
  receipt : Observation := .unknown
  legallyReceivedAsThisDocument : Evidence := .unknown
  declaration : Form.DeclarationFacts := {}
  content : RequiredContent := {}
  hardship : HardshipHint := {}
  deriving Repr

def tenancyAtReceipt (lease : LeaseContext) (time : Tick) : Guard := .all [
  contractAt lease time noticeSource,
  match lease.period.legallyCoversThisExtent with
  | .yes => .all [
      (match lease.period.endsBefore with
       | some endTime => .check "Der Zugang liegt vor dem rechtlich festgestellten Mietende" (time < endTime)
       | none => .top),
      if time ≤ lease.period.observedThrough then .top else
        gap noticeSource "Die Mieterstellung ist bis zum rechtlich relevanten Zugang belegt"]
  | .disputed => premise noticeSource "Der für die Mieterstellung maßgebliche Vertragszeitraum ist streitig" .disputed
  | .no | .unknown => gap noticeSource "Die Mieterstellung beim Zugang ist durch einen rechtlich geklärten Vertragszeitraum belegt"]

def Notice.received (n : Notice) (r : Review) (lease : LeaseContext) : Guard := .all [
  .check "Vermieter, Mieter, Ankündigungsdokument und Modernisierung sind konkret zugeordnet"
    (n.ref.project == r.measure.ref.project && n.ref.issuer == lease.key.landlord &&
      n.ref.addressee == lease.key.tenant && !n.ref.document.isEmpty),
  n.receipt.seen r.assessment "Zugang der bezeichneten Ankündigung beim zugeordneten Mieter" [noticeSource],
  premise noticeSource "Der dokumentierte Vorgang weist den rechtlich relevanten Zugang gerade dieser Ankündigung nach"
    n.legallyReceivedAsThisDocument,
  match n.receipt with
  | .occurred time => match time.tick? with
    | some tick => tenancyAtReceipt lease tick
    | none => gap noticeSource "Zugangstag lässt sich zeitlich dem bezeichneten Mietverhältnis zuordnen"
  | _ => .top]

def Notice.receivedWhenRequired (n : Notice) (r : Review) (lease : LeaseContext) : Guard :=
  .all [r.noticeDuty lease, n.received r lease]

def Notice.calendarCompliance (n : Notice) (r : Review) (lease : LeaseContext) : Guard := .all [
  n.receivedWhenRequired r lease,
  match n.receipt with
  | .occurred time => r.beginning.meetsLeadTime time r.assessment
  | _ => gap leadSource "Für die Drei-Monats-Rechnung liegt ein tatsächlicher Zugangstag vor"]

def Notice.textFormCompliance (n : Notice) (r : Review) (lease : LeaseContext) : Guard := .all [
  n.receivedWhenRequired r lease, Form.textForm {declarations := .single n.declaration}]

def Notice.mandatoryContents (n : Notice) (r : Review) (lease : LeaseContext) : Guard := .all [
  n.receivedWhenRequired r lease, n.content.nature, n.content.extent, n.content.start, n.content.duration,
  n.content.costsFit r lease]

def Notice.complies (n : Notice) (r : Review) (lease : LeaseContext) : Guard := .all [
  n.calendarCompliance r lease, n.textFormCompliance r lease, n.mandatoryContents r lease]

/-- In a specified notice the rating evidence concerns the same identified
    value and feature. The permission says nothing about a specific rent amount. -/
structure StandardReference where
  document : NoticeRef
  rating : String
  featureOfTheWorks : String
  generallyRecognized : Evidence := .unknown
  referenceCoversThisFeature : Evidence := .unknown
  deriving Repr

def StandardReference.usable (v : StandardReference) (n : Notice) (r : Review) (lease : LeaseContext) : Guard := .all [
  r.standardValuesAllowed lease, n.received r lease,
  .check "Pauschalwert, Bauteilmerkmal oder sonstiger Bezug und bestimmtes Ankündigungsdokument sind konkret zugeordnet"
    (v.document == n.ref && !v.rating.isEmpty && !v.featureOfTheWorks.isEmpty),
  premise standardSource "Der bestimmte Pauschalwert ist allgemein anerkannt" v.generallyRecognized,
  premise standardSource "Der Wert ist in dieser Ankündigung gerade dem bezeichneten Merkmal zugeordnet" v.referenceCoversThisFeature]

inductive ProtectedTopic where
  | notice | contents | hardshipHint | useOfStandardValues | minorException | unrelated
  deriving BEq, Repr

structure Agreement where
  lease : LeaseRef
  id : String
  concluded : Occurrence
  legallyAgreed : Evidence := .unknown
  subject : ProtectedTopic
  deviatesToTenantDisadvantage : Evidence := .unknown
  deriving Repr

def Agreement.ineffective (a : Agreement) (lease : LeaseContext) (asOf : Tick) : Guard := .all [
  contractAt lease asOf protectionSource, leaseType lease .housingOnly protectionSource,
  .check "Vereinbarung und Mietverhältnis betreffen dieselben Vertragsparteien und dieselbe Sache"
    (a.lease == lease.key && !a.id.isEmpty),
  observedEvent a.concluded asOf protectionSource "Betroffene Vereinbarung ist abgeschlossen",
  premise protectionSource "Genau diese vertragliche Abrede wurde getroffen" a.legallyAgreed,
  .check "Abrede weicht von einem Regelungsgegenstand des § 555c ab" (a.subject != .unrelated),
  premise protectionSource "Abweichung gereicht dem Mieter rechtlich zum Nachteil" a.deviatesToTenantDisadvantage]

def Agreement.finding (a : Agreement) (lease : LeaseContext) (asOf : Tick) : Branch String :=
  issue "555c-adverse-agreement-is-ineffective" [protectionSource] (a.lease.subject ++ " · " ++ a.id)
    "Die dem Mieter nachteilige Abrede über diese Modernisierungsankündigung ist nach § 555c Abs. 5 unwirksam."
    (a.ineffective lease asOf) asOf

def Review.findings (r : Review) (lease : LeaseContext) (notice : Option Notice := none)
    (rating : Option StandardReference := none) : List (Branch String) :=
  let t := r.assessment.tick?.getD r.measure.ref.assessedAt
  let subject := r.measure.ref.subject
  let classify (i : String) (sources : List String) (label : String) (g : Guard) : Branch String :=
    issue i sources subject label g t
  let base : List (Branch String) := [
    classify "555c-landlord-must-announce-modernisation" [noticeSource]
      "Der Vermieter muss diese Modernisierungsmaßnahme gegenüber dem Mieter ankündigen." (r.noticeDuty lease),
    classify "555c-both-minor-effects-exclude-paragraphs-1-to-3" [exceptionSource]
      "Für diese geringfügige Modernisierung gelten die Ankündigungsregeln des § 555c Abs. 1 bis 3 nicht."
      (r.minorException lease),
    classify "555c-expected-increase-amount-is-required" [rentSource]
      "Die Modernisierungsankündigung muss den erwarteten Erhöhungsbetrag nennen." (r.amountRequired lease),
    classify "555c-operating-cost-estimate-is-required" [runningSource]
      "Die Modernisierungsankündigung muss Angaben zu künftig erwarteten Betriebskosten enthalten."
      (r.operatingCostsRequired lease),
    classify "559c-simplified-notice-may-omit-operating-cost-estimate" [simplifiedNoticeSource, simplifiedCostsSource]
      "Bei beabsichtigtem vereinfachtem Verfahren entfällt die Angabe der voraussichtlichen künftigen Betriebskosten."
      (r.simplifiedNotice lease),
    classify "559c-simplified-route-must-be-disclosed" [simplifiedDisclosureSource]
      "Der Vermieter muss angeben, dass er das vereinfachte Verfahren für diese Mieterhöhung nutzen will."
      (r.simplifiedNotice lease),
    classify "555c-hardship-hints-should-be-given" [hardshipFormSource, hardshipTimeSource]
      "Die erforderliche Ankündigung soll Hinweise auf Form und Frist des Härteeinwands geben."
      (r.noticeDuty lease),
    classify "555c-standard-values-permitted-in-notice" [standardSource]
      "Für diese Modernisierung nach § 555b Nr. 1 oder 2 sind allgemein anerkannte Pauschalwerte in der Ankündigung zulässig."
      (r.standardValuesAllowed lease)]
  match notice with
  | none => base
  | some n =>
    let doc (i : String) (sources : List String) (label : String) (g : Guard) : Branch String :=
      issue i sources (subject ++ " · " ++ n.ref.document) label g t
    let received := n.receivedWhenRequired r lease
    base ++ [
      doc "555c-lead-time-met" [leadSource] "Die Ankündigung geht mit der erforderlichen Drei-Monats-Vorlaufzeit zu."
        (n.calendarCompliance r lease),
      doc "555c-text-form-met" [formSource] "Die bezeichnete Ankündigung wahrt Textform nach § 126b."
        (n.textFormCompliance r lease),
      doc "555c-work-nature-described" [natureSource] "Die Ankündigung beschreibt die Art der Modernisierung."
        (.all [received, n.content.nature]),
      doc "555c-expected-scope-described" [extentSource] "Die Ankündigung gibt den voraussichtlichen Umfang in wesentlichen Zügen an."
        (.all [received, n.content.extent]),
      doc "555c-prospective-start-described" [startSource] "Die Ankündigung nennt den voraussichtlichen Beginn."
        (.all [received, n.content.start]),
      doc "555c-prospective-duration-described" [durationSource] "Die Ankündigung nennt die voraussichtliche Dauer."
        (.all [received, n.content.duration]),
      doc "555c-required-expected-increase-is-stated" [rentSource] "Das Dokument nennt den erforderlichen Betrag der erwarteten Mieterhöhung."
        (.all [received, r.amountRequired lease, n.content.rentAmount]),
      doc "555c-required-operating-cost-estimate-is-stated" [runningSource] "Das Dokument nennt die anzugebenden künftigen Betriebskosten."
        (.all [received, r.operatingCostsRequired lease, n.content.operatingCosts]),
      doc "559c-required-simplified-route-is-disclosed" [simplifiedDisclosureSource]
        "Das Dokument nennt das vom Vermieter beabsichtigte vereinfachte Verfahren."
        (.all [received, r.simplifiedNotice lease, n.content.simplifiedUse]),
      doc "555c-mandatory-content-present" [contentSource] "Das zugegangene Dokument enthält die gesetzlich erforderlichen Angaben."
        (n.mandatoryContents r lease),
      doc "555c-hardship-form-hint-present" [hardshipFormSource]
        "Die Ankündigung enthält den vorgesehenen Hinweis auf die Form des Härteeinwands." (.all [received, n.hardship.form]),
      doc "555c-hardship-time-limit-hint-present" [hardshipTimeSource]
        "Die Ankündigung enthält den vorgesehenen Hinweis auf die Frist des Härteeinwands." (.all [received, n.hardship.timeLimit]),
      doc "555c-form-time-and-content-met" [noticeSource, leadSource, formSource, contentSource]
        "Die erforderliche Ankündigung wahrt Vorlaufzeit, Textform und Mindestinhalt." (n.complies r lease)] ++
    (rating.map fun v => doc "555c-particular-standard-value-is-usable" [standardSource]
      "Dieser allgemein anerkannte Pauschalwert ist dem konkreten Ankündigungsmerkmal zugeordnet und verwendbar."
      (v.usable n r lease)).toList

namespace Examples

open Std.Time

private def day (year : Year.Offset) (month : Month.Ordinal) (date : Day.Ordinal) : Date :=
  PlainDate.ofYearMonthDayClip year month date

private def tick (date : Date) : Tick := (Moment.mk date 0).tick?.getD 0
private def key : LeaseRef := ⟨"Vertrag N555", "Wohnung W40", "Bo", "Toni"⟩
private def lease : LeaseContext :=
  let start := tick (day 2026 9 1)
  let horizon := tick (day 2027 9 1)
  ⟨key, ⟨"Mietvertrag wurde geschlossen", start, .yes⟩, ⟨start, none, horizon, .yes⟩,
   horizon, .residential, .yes, .yes, .yes⟩
private def business := {lease with kind := .nonResidentialRooms}
private def land := {lease with kind := .otherProperty}
private def ended := {lease with period := {lease.period with endsBefore := some (tick (day 2027 5 2))}}
private def beforePossession := {lease with period := {lease.period with beginsAt := tick (day 2027 2 1)}}
private def assessment : Moment := ⟨day 2027 2 3, 0⟩
private def work : ProjectRef := ⟨key, "Modernisierung Dachfenster"⟩
private def change : Modernisation := ⟨⟨work, assessment.tick?.getD 0⟩, .yes, .yes, .neither,
  .no, .no, .no, .no, ⟨.no, .no, .no, .no⟩, .no, "", .no, .no, .noMaintenance .yes, .no⟩
private def startDay := day 2027 5 1
private def receipt : Moment := ⟨day 2027 1 31, 40000⟩
private def review : Review := ⟨change, assessment, .projected (.found startDay) .yes, .no, .no, .ordinary559, .no⟩
private def ref : NoticeRef := ⟨work, "Brief Z333", key.landlord, key.tenant⟩
private def declaration : Form.DeclarationFacts := {
  readable := .yes
  declarantNamed := .yes
  declarationOnMedium := .yes
  personallyAddressed := .yes
  sufficientlyAccessibleRetention := .yes
  unchangedReproduction := .yes}
private def content : RequiredContent := ⟨.yes, .yes, .day startDay, .yes, .yes, .found 5200, .yes, .yes, .no⟩
private def notice : Notice := ⟨ref, .occurred receipt, .yes, declaration, content, ⟨.yes, .yes⟩⟩
private def actual (start : Moment) : Review :=
  let observed := (Moment.mk (day 2027 5 2) 8000)
  { review with
      assessment := observed
      beginning := .occurred start }
private def historical := actual ⟨startDay, 0⟩
private def late := {review with
  assessment := ⟨day 2027 7 3, 0⟩
  beginning := .projected (.found (day 2027 10 2)) .yes}
private def receivedAfterEnd := {notice with
  receipt := .occurred ⟨day 2027 7 1, 0⟩
  content := {content with disclosedStart := .day (day 2027 10 2)}}
private def simplified := {review with increaseRoute := .simplified559c}
private def simplifiedNotice := {notice with content := {content with
  simplifiedProcedureDisclosed := .yes
  futureOperatingCostsLegallyDisclosed := .no}}
private def minor := {review with negligibleInterferenceWithThisProperty := .yes, leadsOnlyToNegligibleRentIncrease := .yes}
private def rating : StandardReference := ⟨ref, "Beleg R4", "Energetische Qualität der Fenster", .yes, .yes⟩
private def climate := {review with measure := {change with
  sustainablySavesFinalEnergyForThisProperty := .no
  sustainablyProtectsClimate := .yes}}
private def heat := {review with measure := {change with
  sustainablySavesFinalEnergyForThisProperty := .no
  heating := .installed .yes}}
private def clause : Agreement := ⟨key, "Fristverkürzung K4", ⟨"Abrede getroffen", lease.formation.atTime, .yes⟩,
  .yes, .notice, .yes⟩

private def undecided (g : Guard) : Bool := !g.established && !g.established false

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

theorem leadTimeUsesCalendarMonthsAndSameReceipt :
    (notice.complies review lease).established &&
    (notice.calendarCompliance {review with beginning := .projected (.found (day 2027 4 30)) .yes} lease).established false &&
    (notice.calendarCompliance {review with beginning := .projected (.found (day 2027 5 1)) .yes} lease).established &&
    undecided (notice.calendarCompliance {review with beginning := .unknown} lease) &&
    undecided ({notice with receipt := .unknown}.calendarCompliance review lease) &&
    ({notice with ref := {ref with addressee := "Nicht der Mieter"}}.calendarCompliance review lease).established false &&
    ({notice with legallyReceivedAsThisDocument := .no}.calendarCompliance review lease).established false := by decide

theorem actualStartCanDisproveTimelyProjectedNotice :
    (notice.calendarCompliance review lease).established &&
    (notice.calendarCompliance (actual ⟨day 2027 4 29, 65000⟩) lease).established false &&
    (notice.calendarCompliance (actual ⟨startDay, 0⟩) lease).established := by decide

theorem historicalNoticeCanBeReviewedAfterTheTenancyEnds :
    let atTime := historical.assessment.tick?.getD 0
    (ended.period.contains atTime noticeSource "Mietzeit").established false &&
    (historical.measure.ref == review.measure.ref) &&
    (notice.complies historical ended).established &&
    undecided (notice.complies {historical with assessment := ⟨day 2027 10 1, 0⟩} ended) := by decide

theorem aNewNoticeRequiresTenancyAtReceipt :
    (beforePossession.period.contains (receipt.tick?.getD 0) noticeSource "Beginn der Überlassung").established false &&
    (notice.complies review beforePossession).established &&
    (receivedAfterEnd.complies late ended).established false &&
    undecided (notice.received review {lease with period := {lease.period with legallyCoversThisExtent := .unknown}}) := by decide

theorem formAndRequiredDescriptionsAreIndependentlyChecked :
    (notice.textFormCompliance review lease).established && (notice.mandatoryContents review lease).established &&
    ({notice with declaration := {declaration with sufficientlyAccessibleRetention := .no}}.textFormCompliance review lease).established false &&
    ({notice with content := {content with natureOfThisWorkDescribed := .no}}.mandatoryContents review lease).established false &&
    ({notice with content := {content with essentialExpectedExtentDescribed := .no}}.mandatoryContents review lease).established false &&
    ({notice with content := {content with prospectiveStartLegallyStated := .no}}.mandatoryContents review lease).established false &&
    ({notice with content := {content with disclosedStart := .period startDay (day 2027 5 7)}}.mandatoryContents review lease).established &&
    ({notice with content := {content with disclosedStart := .period (day 2027 5 7) startDay}}.mandatoryContents review lease).established false &&
    undecided ({notice with content := {content with expectedDurationLegallyStated := .unknown}}.mandatoryContents review lease) := by decide

theorem simplifiedIncreaseKeepsAmountAndChangesTwoRequirements :
    (review.operatingCostsRequired lease).established && (review.amountRequired lease).established &&
    (simplified.operatingCostsRequired lease).established false && (simplified.amountRequired lease).established &&
    (simplified.simplifiedNotice lease).established && (simplifiedNotice.mandatoryContents simplified lease).established &&
    ({simplifiedNotice with content := {simplifiedNotice.content with simplifiedProcedureDisclosed := .no}}.mandatoryContents simplified lease).established false &&
    ({simplifiedNotice with content := {simplifiedNotice.content with expectedIncreaseLegallyStated := .no}}.mandatoryContents simplified lease).established false &&
    ({notice with content := {content with expectedIncreaseLegallyStated := .no}}.mandatoryContents
      {review with increaseRoute := .neitherStatutoryRoute} lease).established &&
    undecided ({notice with content := {content with expectedIncreaseLegallyStated := .no}}.mandatoryContents
      {review with increaseRoute := .unknown} lease) &&
    (simplified.simplifiedNotice business).established false &&
    (simplified.operatingCostsRequired business).established &&
    ({simplified with institutionalTenancyUnder578III := .yes}.simplifiedNotice business).established &&
    undecided ({simplified with institutionalTenancyUnder578III := .unknown}.simplifiedNotice business) := by decide

theorem hardshipHintIsAssessedApartFromMandatoryContents :
    notice.hardship.form.established && notice.hardship.timeLimit.established &&
    let incompleteHint := {notice with hardship := ⟨.no, .yes⟩}
    incompleteHint.hardship.form.established false && incompleteHint.hardship.timeLimit.established &&
    (incompleteHint.complies review lease).established := by decide

theorem standardValuesNeedAnEligibleEnergyCategory :
    (rating.usable notice review lease).established && (rating.usable notice climate lease).established &&
    (rating.usable notice heat lease).established false &&
    ({rating with generallyRecognized := .no}.usable notice review lease).established false &&
    undecided ({rating with generallyRecognized := .unknown}.usable notice review lease) &&
    ({rating with document := {ref with document := "Anderer Brief"}}.usable notice review lease).established false := by decide

theorem bothSmallEffectsAreNecessaryAndScopeDependsOnProvision :
    (minor.minorException lease).established && (minor.noticeDuty lease).established false &&
    (minor.standardValuesAllowed lease).established false &&
    ({minor with leadsOnlyToNegligibleRentIncrease := .no}.noticeDuty lease).established &&
    undecided ({minor with leadsOnlyToNegligibleRentIncrease := .unknown}.noticeDuty lease) &&
    (notice.complies review business).established && (review.noticeDuty land).established false &&
    (clause.ineffective lease change.ref.assessedAt).established &&
    (clause.ineffective business change.ref.assessedAt).established false := by decide

private def caseOf (id description : String) (r : Review) (findings : List (Branch String)) : PackageCase :=
  { id, description, asOf := r.assessment.tick?, findings,
    issues := ["Geprüft sind § 555c und § 559c Abs. 5. Die Rechtsfolgen nach § 555d, ein Anspruch auf Mieterhöhung und eine mögliche entsprechende Anwendung nach § 559e werden hier nicht geprüft."] }
private def noticeCase (id description : String) (r : Review) (n : Notice) : PackageCase :=
  caseOf id description r (r.findings lease (some n))

def cases : List PackageCase := [
  caseOf "ANK-555C-REGULAER" "Der zugegangene Brief enthält alle Angaben. Der geplante Beginn am 1. Mai wahrt die ab dem 31. Januar berechnete Vorlaufzeit."
    review (review.findings lease (some notice) (some rating)),
  noticeCase "ANK-555C-EIN-TAG-ZU-FRUEH" "Beginn ist für den 30. April geplant. Der Zugang erfolgte am 31. Januar."
    {review with beginning := .projected (.found (day 2027 4 30)) .yes} notice,
  noticeCase "ANK-555C-TATSAECHLICH-FRUEHER" "Spätere Prüfung zeigt, dass die Arbeiten ungeachtet der Ankündigung am 29. April begonnen haben."
    (actual ⟨day 2027 4 29, 65000⟩) notice,
  caseOf "ANK-555C-NACH-MIETENDE" "Der Arbeitsbeginn am 1. Mai und der fristgerechte Zugang zur laufenden Mietzeit sind belegt. Die Prüfung findet nach Mietende statt."
    historical (historical.findings ended (some notice)),
  caseOf "ANK-555C-ERSTZUGANG-NACH-MIETENDE" "Eine erstmals nach dem festgestellten Mietende zugegangene Nachricht betrifft eine früher geplante Maßnahme."
    late (late.findings ended (some receivedAfterEnd)),
  caseOf "ANK-555C-VOR-UEBERLASSUNG" "Der Mietvertrag war beim Zugang der Ankündigung geschlossen. Die Überlassung erfolgt am Folgetag."
    review (review.findings beforePossession (some notice)),
  noticeCase "ANK-555C-ZUGANG-OFFEN" "Ob und wann die bestimmte Ankündigung rechtlich zugegangen ist, bleibt offen."
    review {notice with receipt := .unknown},
  noticeCase "ANK-555C-BEGINN-OFFEN" "Die Ankündigung ging zu. Der für die Frist maßgebliche Arbeitsbeginn ist offen."
    {review with beginning := .unknown} notice,
  noticeCase "ANK-555C-ZEITRAUM-IM-BRIEF" "Der Brief nennt als voraussichtlichen Beginn einen rechtlich ausreichend beschriebenen Zeitraum."
    review {notice with content := {content with disclosedStart := .period startDay (day 2027 5 7)}},
  noticeCase "ANK-555C-FORMFEHLER" "Das Medium liefert keine zweckangemessene Möglichkeit der Aufbewahrung oder Speicherung."
    review {notice with declaration := {declaration with sufficientlyAccessibleRetention := .no}},
  noticeCase "ANK-555C-UMFANG-FEHLT" "Der angekündigte Umfang fehlt in wesentlichen Zügen."
    review {notice with content := {content with essentialExpectedExtentDescribed := .no}},
  noticeCase "ANK-555C-KEINE-ERHOEHUNG" "Eine Erhöhung nach § 559 oder § 559c ist ausdrücklich nicht beabsichtigt. Angaben zu Betriebskosten liegen vor."
    {review with increaseRoute := .neitherStatutoryRoute} {notice with content := {content with expectedIncreaseLegallyStated := .no}},
  noticeCase "ANK-555C-ERHOEHUNGSABSICHT-OFFEN" "Die Erhöhungsabsicht nach § 559 oder § 559c ist offen. Ein erwarteter Erhöhungsbetrag fehlt."
    {review with increaseRoute := .unknown} {notice with content := {content with expectedIncreaseLegallyStated := .no}},
  noticeCase "ANK-559C-VEREINFACHT" "Der Brief legt das vereinfachte Verfahren und die Erhöhung offen. Eine Betriebskostenangabe fehlt."
    simplified simplifiedNotice,
  noticeCase "ANK-559C-VERFAHRENSHINWEIS-FEHLT" "Das vereinfachte Verfahren ist beabsichtigt. Im Brief fehlt die Angabe zum Verfahren."
    simplified {simplifiedNotice with content := {simplifiedNotice.content with simplifiedProcedureDisclosed := .no}},
  caseOf "ANK-559C-SONDERMIETE" "Die Anmietung fällt nach vorgegebener Prüfung unter § 578 Abs. 3. Der Brief nennt das vereinfachte Verfahren und die Erhöhung."
    simplified ({simplified with institutionalTenancyUnder578III := .yes}.findings business (some simplifiedNotice)),
  noticeCase "ANK-555C-HAERTEFORMHINWEIS-FEHLT" "Das Schreiben weist auf die Frist hin. Der vorgesehene Hinweis auf die Textform fehlt."
    review {notice with hardship := ⟨.no, .yes⟩},
  noticeCase "ANK-555C-KLIMASCHUTZ" "Die Maßnahme schützt das Klima nachhaltig. Eine energetische Modernisierung nach Nr. 1 ist widerlegt."
    climate notice,
  noticeCase "ANK-555C-NUR-HEIZUNG" "Die Anlage erfüllt Nr. 1a. Dass sie Nr. 1 oder 2 erfüllt, ist widerlegt."
    heat notice,
  noticeCase "ANK-555C-BEIDE-EINWIRKUNGEN-GERING" "Einwirkung auf die Mietsache und Mieterhöhung sind beide unerheblich."
    minor notice,
  noticeCase "ANK-555C-EINE-EINWIRKUNG-GERING" "Der Eingriff in die Mietsache ist unerheblich. Die Mieterhöhung ist erheblich."
    {minor with leadsOnlyToNegligibleRentIncrease := .no} notice,
  noticeCase "ANK-555C-MIETERHOEHUNG-OFFEN" "Der Eingriff ist gering. Die Unerheblichkeit der Mieterhöhung ist offen."
    {minor with leadsOnlyToNegligibleRentIncrease := .unknown} notice,
  caseOf "ANK-555C-ABREDE" "Eine Klausel verkürzt die Mindestvorlaufzeit bei Wohnraum zum Nachteil des Mieters."
    review [clause.finding lease change.ref.assessedAt],
  caseOf "ANK-555C-GEWERBE" "Im Gewerberaum gilt § 555c Abs. 1 bis 4 entsprechend. Die Schutzfolge des Abs. 5 wird gesondert geprüft."
    review (review.findings business (some notice) ++ [clause.finding business change.ref.assessedAt])]

end Examples

def package : Package where
  id := "modernisation-notice"
  title := "Modernisierungsankündigung, Vorlaufzeit und Ausnahmen (§ 555c, § 559c Abs. 5 BGB)"
  cases := Examples.cases

end GermanLegalLean.BGB.ModernisationNotice
