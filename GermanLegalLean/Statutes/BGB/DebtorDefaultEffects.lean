import GermanLegalLean.Statutes.BGB.PerformanceBreach
import GermanLegalLean.Statutes.BGB.Obligations

namespace GermanLegalLean.BGB.DebtorDefaultEffects

open PerformanceBreach (Occurrence Record)
open Std.Time

abbrev negligenceSource := "bgb.287.1.all-negligence"
abbrev fortuitySource := "bgb.287.2.fortuity"
abbrev inevitableSource := "bgb.287.2.same-loss-with-timely-performance"
abbrev interestSource := "bgb.288.1.1.interest-during-default"
abbrev ordinaryRateSource := "bgb.288.1.2.five-point-rate"
abbrev businessRateSource := "bgb.288.2.1.nine-point-rate"
abbrev higherRateSource := "bgb.288.3.1.higher-rate"
abbrev otherLossSource := "bgb.288.4.1.additional-default-loss"
abbrev flatSource := "bgb.288.5.1.flat-recovery-costs"
abbrev interimSource := "bgb.288.5.2.interim-instalments"
abbrev creditSource := "bgb.288.5.3.offset-recovery-cost-damages"
abbrev interestExclusionSource := "bgb.288.6.1.advance-interest-exclusion"
abbrev unfairLimitSource := "bgb.288.6.2.grossly-unfair-limits"
abbrev doubtSource := "bgb.288.6.3.exclusions-presumed-unfair"
abbrev consumerExceptionSource := "bgb.288.6.4.consumer-debtor-exception"
abbrev interestOnInterestSource := "bgb.289.1.no-interest-on-interest"
abbrev preservedLossSource := "bgb.289.2.delay-loss-remains"
abbrev valueSource := "bgb.290.1.full-value-interest"
abbrev reductionSource := "bgb.290.2.diminished-value-interest"
abbrev pendencySource := "bgb.291.1.money-pendency-interest"
abbrev laterDueSource := "bgb.291.1.later-maturity"
abbrev correspondingRateSource := "bgb.291.2.corresponding-interest-rules"
abbrev returnDamageSource := "bgb.292.1.1.specific-object-damages"
abbrev benefitSource := "bgb.292.1.1.creditor-favourable-rule"
abbrev returnUseSource := "bgb.292.2.1.uses"
abbrev returnExpenseSource := "bgb.292.2.1.expenses"

private def premise (label : String) (value : Evidence) (source : String) : Guard :=
  .fact label value [source]

private def finding (id : String) (sources : List String) (target outcome : String) (guard : Guard)
    (eventAt : Option Tick := none) : Branch String := ⟨id, sources, target, outcome, guard, eventAt⟩

structure ClaimKey where
  id : String
  creditor : String
  debtor : String
  deriving BEq, Repr

inductive Subject where
  | money | item (name : String) | other | unknown | disputed
  deriving BEq, Repr

def Subject.test (subject : Subject) (predicate : Subject → Bool) : Evidence :=
  match subject with
  | .unknown => .unknown | .disputed => .disputed
  | _ => if predicate subject then .yes else .no

inductive ConsumerStatus where
  | consumer | nonconsumer | unknown | disputed
  deriving Repr

def ConsumerStatus.isNot : ConsumerStatus → Evidence
  | .consumer => .no | .nonconsumer => .yes | .unknown => .unknown | .disputed => .disputed

structure Transaction where
  fromLegalTransaction : Evidence := .unknown
  creditorStatus : ConsumerStatus := .unknown
  debtorStatus : ConsumerStatus := .unknown
  furtherParticipants : List (String × ConsumerStatus) := []
  participantsComplete : Evidence := .unknown
  deriving Repr

structure Claim where
  key : ClaimKey
  subject : Subject
  aroseAt : Tick
  asOf : Tick
  applicableText : Evidence := .unknown
  legallyOwed : Evidence := .unknown
  interestClaim : Evidence := .unknown
  paymentForConsideration : Evidence := .unknown
  transaction : Transaction := {}
  deriving Repr

def Claim.identity (c : Claim) (source : String) : Guard := .all [
  premise "Zeitliche Anwendbarkeit der ausgewerteten BGB-Fassung" c.applicableText source,
  .check "Anspruch sowie voneinander verschiedene beteiligte Parteien sind konkret bezeichnet"
    (!c.key.id.isEmpty && !c.key.creditor.isEmpty && !c.key.debtor.isEmpty && c.key.creditor != c.key.debtor)]

def Claim.base (c : Claim) (time : Tick) (source : String) : Guard := .all [
  c.identity source,
  .check s!"Anspruch besteht frühestens t={c.aroseAt}, geprüft bei t={time} bis t={c.asOf}"
    (c.aroseAt ≤ time && time ≤ c.asOf),
  premise "Der konkrete Anspruch besteht im bezeichneten Umfang" c.legallyOwed source]

def Claim.money (c : Claim) (source : String) : Guard :=
  premise "Anspruch betrifft eine Geldschuld" (c.subject.test (· == .money)) source

def Claim.item (c : Claim) (name source : String) : Guard :=
  premise s!"Schuld betrifft gerade den bestimmten Gegenstand {name}"
    (c.subject.test fun subject => !name.isEmpty && subject == .item name) source

def Claim.debtorIsNotConsumer (c : Claim) (source : String) : Guard :=
  premise s!"Schuldner {c.key.debtor} handelt für das betreffende Geschäft nicht als Verbraucher"
    c.transaction.debtorStatus.isNot source

def Claim.specialMargin (c : Claim) : Guard :=
  let names := c.transaction.furtherParticipants.map Prod.fst
  let valid := names.all (fun name => !name.isEmpty && name != c.key.creditor && name != c.key.debtor) &&
    names.eraseDups.length == names.length
  let additional := if valid then Guard.all (c.transaction.furtherParticipants.map (fun (party, status) =>
    premise s!"Weitere Partei {party} ist dabei kein Verbraucher" status.isNot businessRateSource))
    else premise "Weitere Beteiligte sind unbenannt oder mehrfach in der Parteienakte erfasst"
      .disputed businessRateSource
  .all [
    premise "Entgeltforderung" c.paymentForConsideration businessRateSource,
    premise "Entgeltforderung beruht auf dem bezeichneten Rechtsgeschäft"
      c.transaction.fromLegalTransaction businessRateSource,
    premise s!"Gläubiger {c.key.creditor} ist dabei kein Verbraucher"
      c.transaction.creditorStatus.isNot businessRateSource,
    c.debtorIsNotConsumer businessRateSource,
    premise "Liste sämtlicher weiterer Beteiligter ist vollständig"
      (match c.transaction.participantsComplete with | .no => .unknown | other => other) businessRateSource,
    additional]

/-- Die §286-Akte muss eine Momentaufnahme für diese Schuld und diese Zeit sein.
    Eine andere Akte ersetzt weder einen positiven noch einen negativen Verzugsbefund. -/
def Claim.defaultAt (c : Claim) (input : Option PerformanceBreach.Facts) (time : Tick)
    (source : String) : Guard :=
  let missing := premise "Zu diesem Zeitpunkt einschlägige, zugeordnete § 286-Akte" .unknown source
  match input with
  | none => missing
  | some review =>
    if !(review.obligation == c.key.id && review.creditor == c.key.creditor &&
        review.debtor == c.key.debtor && review.asOf == time) then missing
    else if review.aroseAt != c.aroseAt then
      premise "Widersprüchliche Entstehungszeit der bezeichneten Schuld in der § 286-Akte" .disputed source
    else .all [c.base time source, .any (PerformanceBreach.triggers.map (fun path => review.defaultBy path time))]

structure Event where
  claim : ClaimKey
  occurrence : Occurrence
  concernsThisIssue : Evidence := .unknown
  deriving Repr

def Event.bound (e : Event) (c : Claim) (through : Tick) (label source : String) : Guard := .all [
  .check s!"{label}: bezeichneter Vorgang, zugeordnet zu Anspruch, Gläubiger und Schuldner"
    (!e.occurrence.name.isEmpty && e.claim == c.key),
  e.occurrence.observed through label [source],
  premise s!"{label}: sachlicher Bezug zum bezeichneten Vorgang" e.concernsThisIssue source]

structure FaultFacts where
  claim : Claim
  defaultReview : Option PerformanceBreach.Facts := none
  event : Event
  negligent : Evidence := .unknown
  fortuity : Evidence := .unknown
  lossDueToPerformance : Evidence := .unknown
  lossAt : Option Tick := none
  sameLossIfTimely : Evidence := .unknown
  deriving Repr

def faultRules (f : FaultFacts) : List (Branch String) :=
  let time := f.event.occurrence.atTime
  let sourceScope (source : String) := Guard.all [
    f.event.bound f.claim f.claim.asOf "Verhalten oder Zufallsereignis" source,
    f.claim.defaultAt f.defaultReview time source]
  let fortuity := Guard.all [sourceScope fortuitySource,
    premise "Für den Leistungsbezug haftungsrelevanter Zufall" f.fortuity fortuitySource,
    premise "Der bezeichnete Schaden beruht auf dem leistungsbezogenen Zufall"
      f.lossDueToPerformance fortuitySource,
    match f.lossAt with
    | none => premise "Zeitpunkt des behaupteten Zufallsschadens" .unknown fortuitySource
    | some loss => .check "Schaden bis zum Bezugspunkt folgt auf den Zufall oder fällt mit ihm zusammen"
        (time ≤ loss && loss ≤ f.claim.asOf)]
  let same := premise "Gerade dieser Schaden wäre auch bei rechtzeitiger Leistung eingetreten"
    f.sameLossIfTimely inevitableSource
  [finding "default-all-negligence" [negligenceSource] f.claim.key.id
      "Während dieses Schuldnerverzugs hat der Schuldner jede Fahrlässigkeit zu vertreten."
      (sourceScope negligenceSource) (some time),
   finding "default-negligence-responsibility" [negligenceSource] f.claim.key.id
      "Die für diesen Vorgang festgestellte Fahrlässigkeit ist zu vertreten."
      (.all [sourceScope negligenceSource, premise "Fahrlässigkeit festgestellt" f.negligent negligenceSource]) (some time),
   finding "default-fortuitous-loss-liability" [fortuitySource, inevitableSource] f.claim.key.id
      "Die Verzugsverantwortung erfasst den belegten leistungsbezogenen Zufallsschaden."
      (.all [fortuity, .deny same]) f.lossAt,
   finding "default-identical-loss-exception" [inevitableSource] f.claim.key.id
      "Die Zufallshaftung ist für den auch bei rechtzeitiger Leistung eintretenden Schaden ausgeschlossen."
      (.all [fortuity, same]) f.lossAt]

/-- Die Tatsachenakte bindet einen Stichtag auf der abstrakten Fallzeitachse an einen
    Kalendertag. Fortschreibung und amtlicher veröffentlichter Wert sind getrennte Belege. -/
structure BasisReview where
  atTime : Tick
  day : Deadlines.Date
  representsThisInterestDay : Evidence := .unknown
  basis : Obligations.BasisFacts
  deriving Repr

def BasisReview.periodGuard (r : BasisReview) (atTime : Tick) : Guard :=
  let next : Obligations.HalfYear := match r.basis.period.term with
    | .first => ⟨r.basis.period.year, .second⟩
    | .second => ⟨r.basis.period.year + 1, .first⟩
  .all [
    .check s!"Stichtagsakte bezieht sich auf t={atTime}" (r.atTime == atTime),
    premise s!"{Deadlines.dateText r.day} ist der rechtlich zugeordnete Stichtag auf der Fallzeitachse"
      r.representsThisInterestDay Obligations.baseChangeSource,
    .check "Stichtag liegt im geprüften Halbjahr und spätestens am Belegstand"
      ((compare r.basis.period.start r.day).isLE && compare r.day next.start == .lt &&
        (compare r.day r.basis.asOf).isLE)]

def BasisReview.calculated (r : BasisReview) : Option Int :=
  if (Obligations.basisChangeRule r.basis).supported then
    match r.basis.previous.value?, r.basis.reference.value? with
    | some previous, some reference => some <|
        Obligations.adjustBasis previous.basisPoints previous.referenceAtLastChange reference.basisPoints
    | _, _ => none
  else none

def BasisReview.publicationGuard (r : BasisReview) (publication : Obligations.BasisPublication) : Guard :=
  .all [
    premise "Tatsächliche Bekanntmachung der Deutschen Bundesbank"
      publication.genuineBundesbankPublication Obligations.publicationSource,
    premise "Bekanntmachung im Bundesanzeiger" publication.inBundesanzeiger Obligations.publicationSource,
    premise "Der veröffentlichte Wert gilt gerade für dieses Halbjahr"
      publication.appliesToThisHalfYear Obligations.publicationSource,
    .check "Bekanntmachung liegt ab Halbjahresbeginn bis zum Belegstand vor"
      ((compare r.basis.period.start publication.day).isLE && (compare publication.day r.basis.asOf).isLE)]

def BasisReview.published (r : BasisReview) : Option Int :=
  r.basis.publication.value?.bind (fun publication =>
    if (r.publicationGuard publication).established then some publication.basisPoints else none)

def BasisReview.value (input : Option BasisReview) (atTime : Tick) : Obligations.Datum Int :=
  match input with
  | none => .unknown
  | some r =>
    if !(r.periodGuard atTime).established then .unknown
    else match r.calculated, r.published with
      | some computed, some published => if computed == published then .found computed else .disputed
      | some computed, none => .found computed
      | none, some published => .found published
      | none, none => .unknown

def BasisReview.explain (input : Option BasisReview) (atTime : Tick) : Guard :=
  match input with
  | none => premise "Basiszinssatz für das zugeordnete Halbjahr" .unknown Obligations.baseChangeSource
  | some r =>
    if !(r.periodGuard atTime).established then
      premise "Basiszinsakte für den rechtlich zugeordneten Stichtag" .unknown Obligations.baseChangeSource
    else match BasisReview.value input atTime with
      | .disputed => premise "Fortgeschriebener und bekanntgemachter Basiszinssatz widersprechen sich"
          .disputed Obligations.baseChangeSource
      | .unknown => premise "Für das Halbjahr ist weder eine nachvollziehbare Fortschreibung noch eine einschlägige amtliche Zahl belegt"
          .unknown Obligations.baseChangeSource
      | .found _ => .all [r.periodGuard atTime,
          .any [(Obligations.basisChangeRule r.basis).guard,
            r.basis.publication.checked "Amtliche Halbjahresbekanntmachung" [Obligations.publicationSource]
              r.publicationGuard]]

inductive PendencyRoute where
  | initialService | laterOralClaim | laterWrittenService | filingOnly | unknown | disputed
  deriving Repr

def PendencyRoute.qualifies : PendencyRoute → Evidence
  | .initialService | .laterOralClaim | .laterWrittenService => .yes
  | .filingOnly => .no | .unknown => .unknown | .disputed => .disputed

structure Proceeding where
  event : Event
  docket : String
  route : PendencyRoute
  effectiveForThisClaim : Evidence := .unknown
  /-- Fortbestand der Anknüpfungswirkung zum Bewertungszeitpunkt, z.B. keine
      bereits festgestellte Rückwirkung einer Klagerücknahme. -/
  continuesAtAssessment : Evidence := .unknown
  deriving Repr

def Proceeding.require (record : Record Proceeding) (c : Claim) (source : String)
    (ordered : Tick → Guard) : Guard :=
  record.guard "Rechtshängigkeit des konkret bezeichneten Anspruchs bis zur Bewertung" [source] fun p =>
    .all [p.event.bound c c.asOf "Verfahrensereignis" source,
      .check "Gerichtliche Sache ist bezeichnet" !p.docket.isEmpty,
      premise s!"Bezeichneter Prozessweg {repr p.route} trägt einen Rechtshängigkeitszeitpunkt"
        p.route.qualifies source,
      premise "Rechtshängigkeit in diesem Verfahren und Umfang verfahrensrechtlich festgestellt"
        p.effectiveForThisClaim source,
      premise "Die rechtliche Anknüpfung gilt bis zum Bewertungszeitpunkt fort"
        p.continuesAtAssessment source,
      ordered p.event.occurrence.atTime]

def Proceeding.anchor (record : Record Proceeding) (c : Claim) (source : String) : Guard :=
  Proceeding.require record c source (fun _ => .top)

structure Maturity where
  atTime : Option Tick := none
  legallyDetermined : Evidence := .unknown
  deriving Repr

def Maturity.guard (m : Maturity) (c : Claim) : Guard := .all [
  premise "Fälligkeit derselben Schuld ist rechtlich bestimmt" m.legallyDetermined laterDueSource,
  match m.atTime with
  | none => premise "Eintrittszeitpunkt der Fälligkeit" .unknown laterDueSource
  | some due => .check s!"Fälligkeit t={due} ab Entstehung t={c.aroseAt} bis t={c.asOf}"
      (c.aroseAt ≤ due && due ≤ c.asOf)]

structure OtherInterest where
  legalGround : String
  claim : ClaimKey
  annualPoints : Option Int := none
  legallyOwed : Evidence := .unknown
  higherThanStatutory : Evidence := .unknown
  deriving Repr

structure FurtherLoss where
  loss : Event
  defaultReview : Option PerformanceBreach.Facts := none
  causedByDelay : Evidence := .unknown
  separatelyClaimable : Evidence := .unknown
  deriving Repr

structure InterestFacts where
  claim : Claim
  defaultReview : Option PerformanceBreach.Facts := none
  proceeding : Record Proceeding := {}
  maturity : Maturity := {}
  basis : Option BasisReview := none
  higher : Option OtherInterest := none
  furtherLoss : Option FurtherLoss := none
  deriving Repr

def InterestFacts.processStart (f : InterestFacts) : Option Tick :=
  if (Proceeding.anchor f.proceeding f.claim pendencySource).established &&
      (f.maturity.guard f.claim).established then
    f.proceeding.selected.bind fun p => f.maturity.atTime.map (max p.event.occurrence.atTime)
  else none

private def rateRules (f : InterestFacts) (origin : String) (common : Guard)
    (additionalSources : List String) : List (Branch String) :=
  let now := f.claim.asOf
  let special := f.claim.specialMargin
  let baseline := (BasisReview.value f.basis now).value?
  let rates := [("ordinary", 500, Guard.deny special, ordinaryRateSource),
    ("without-consumer", 900, special, businessRateSource)]
  let amounts := rates.flatMap fun (id, margin, requirement, source) =>
    let applicable := Guard.all [common, requirement]
    let asText := match baseline with
      | none => "Aufgelöster Basiszinssatz für den Stichtag zuzüglich des gesetzlichen Zuschlags."
      | some rate => s!"Gesetzlicher Jahreszinssatz am Stichtag t={now}: {rate + margin} Basispunkte."
    [finding (origin ++ "-margin-" ++ id) (source :: additionalSources) f.claim.key.id
        s!"Gesetzlicher Jahreszinssatz: Basiszinssatz plus {margin} Basispunkte im geprüften Zweig."
        applicable (some now),
     finding (origin ++ "-rate-" ++ id)
        ([source, Obligations.baseChangeSource, Obligations.baseReferenceSource,
          Obligations.publicationSource] ++ additionalSources) f.claim.key.id
        asText (.all [applicable, BasisReview.explain f.basis now]) (some now)]
  let higher := match f.higher with
    | none => ("Weitere Zinsgrundlage und Vergleich mit gesetzlichem Satz",
        premise "Anderer Rechtsgrund für höhere Zinsen" .unknown higherRateSource)
    | some review =>
        let comparison : Guard := match baseline, review.annualPoints with
          | some base, some points =>
            if special.established then
              .check "Anderer Satz ist höher als gesetzlicher Satz (Basis plus 900 Basispunkte)" (base + 900 < points)
            else if special.established false then
              .check "Anderer Satz ist höher als gesetzlicher Satz (Basis plus 500 Basispunkte)" (base + 500 < points)
            else if base + 900 < points then .top
            else if points ≤ base + 500 then .bottom
            else premise "Vergleich bei offenem gesetzlichem Zuschlag" review.higherThanStatutory higherRateSource
          | _, _ => premise "Anderer Rechtsgrund trägt höhere Zinsen als den gesetzlichen Satz"
              review.higherThanStatutory higherRateSource
        (s!"Höhere Zinsen aus dem gesonderten Rechtsgrund {review.legalGround}.", .all [
          .check "Zinsgrundlage erfasst denselben Anspruch und ist bezeichnet"
            (review.claim == f.claim.key && !review.legalGround.isEmpty),
          premise "Diese alternative Zinsgrundlage besteht" review.legallyOwed higherRateSource,
          comparison])
  amounts ++ [finding (origin ++ "-higher-interest-ground") (higherRateSource :: additionalSources)
    f.claim.key.id higher.1 (.all [common, higher.2]) (some now)]

def defaultInterestRules (f : InterestFacts) : List (Branch String) :=
  let c := f.claim
  let time := c.asOf
  let moneyInDefault := Guard.all [c.defaultAt f.defaultReview time interestSource, c.money interestSource]
  let interestPrincipal := premise "Die Geldschuld besteht selbst in Zinsen"
    c.interestClaim interestOnInterestSource
  let common := Guard.all [moneyInDefault, .deny interestPrincipal]
  let loss (source : String) := match f.furtherLoss with
    | none => premise "Konkreter weiterer Verzögerungsschaden" .unknown source
    | some damage => .all [
        damage.loss.bound c time "Zusätzlicher Verzögerungsschaden" source,
        c.defaultAt damage.defaultReview damage.loss.occurrence.atTime source,
        premise "Der zusätzliche Schaden ist kausal aus diesem Verzug entstanden" damage.causedByDelay source,
        premise "Der weitere Schaden ist nach eigener Prüfung ersatzfähig" damage.separatelyClaimable source]
  [finding "money-debt-bears-default-interest" [interestSource, interestOnInterestSource] c.key.id
      "Diese Geldschuld ist zum geprüften Zeitpunkt wegen Schuldnerverzugs zu verzinsen." common (some time),
   finding "no-default-interest-on-interest" [interestOnInterestSource] c.key.id
      "Auf die Zinsen selbst fallen keine Verzugszinsen an." (.all [moneyInDefault, interestPrincipal]) (some time),
   finding "further-default-loss-remains-claimable" [otherLossSource] c.key.id
      "Ein gesondert ersatzfähiger weiterer Verzugsschaden bleibt neben Verzugszinsen geltend machbar."
      (.all [c.money otherLossSource, .deny interestPrincipal, loss otherLossSource]) (f.furtherLoss.map (·.loss.occurrence.atTime)),
   finding "further-loss-despite-interest-block" [preservedLossSource] c.key.id
      "Das Zinseszinsverbot lässt den konkret begründeten Ersatzanspruch wegen Verzugs unberührt."
      (.all [c.money preservedLossSource, interestPrincipal, loss preservedLossSource])
      (f.furtherLoss.map (·.loss.occurrence.atTime))] ++
   rateRules f "default-interest" common [interestSource]

def processInterestRules (f : InterestFacts) : List (Branch String) :=
  let c := f.claim
  let time := c.asOf
  let pendency := Proceeding.anchor f.proceeding c pendencySource
  let anchor := Guard.all [c.base time pendencySource, c.money pendencySource, pendency, f.maturity.guard c]
  let interestPrincipal := premise "Die rechtshängige Geldschuld besteht selbst in Zinsen"
    c.interestClaim interestOnInterestSource
  let common := Guard.all [anchor, .deny interestPrincipal]
  let start := f.processStart
  let later := match f.proceeding.selected, f.maturity.atTime with
    | some proceeding, some due => .check "Rechtlich bestimmte Fälligkeit folgt auf die Rechtshängigkeit"
        (proceeding.event.occurrence.atTime < due)
    | _, _ => premise "Reihenfolge der Fälligkeit und der Rechtshängigkeit" .unknown laterDueSource
  [finding "money-debt-bears-pendency-interest" [pendencySource, laterDueSource, correspondingRateSource] c.key.id
      "Prozesszinsen entstehen ab Rechtshängigkeit oder späterer Fälligkeit. Diese Grundlage benötigt keinen Schuldnerverzug."
      common start,
   finding "later-maturity-sets-process-interest-start" [laterDueSource] c.key.id
      "Die spätere Fälligkeit bestimmt den Beginn der Prozesszinsen." (.all [common, later]) start,
   finding "no-process-interest-on-interest" [correspondingRateSource, interestOnInterestSource] c.key.id
      "Auf die rechtshängigen Zinsen selbst fallen keine Prozesszinsen an."
      (.all [anchor, interestPrincipal]) start] ++
   rateRules f "process-interest" common [correspondingRateSource]

inductive PaymentSchedule where
  | whole | advance | instalment | unknown | disputed
  deriving Repr

def PaymentSchedule.interim : PaymentSchedule → Evidence
  | .advance | .instalment => .yes | .whole => .no | .unknown => .unknown | .disputed => .disputed

structure RecoveryCosts where
  loss : Event
  legalPursuit : Evidence := .unknown
  compensationOwed : Evidence := .unknown
  cents : Option Nat := none
  quantified : Evidence := .unknown
  deriving Repr

structure FlatFacts where
  claim : Claim
  defaultAt : Option Tick := none
  defaultReview : Option PerformanceBreach.Facts := none
  payment : PaymentSchedule := .unknown
  costs : Option RecoveryCosts := none
  deriving Repr

def recoveryFlatCents : Nat := 4000

def effectiveCreditCents (owedCostCents : Nat) : Nat := min recoveryFlatCents owedCostCents

theorem creditDoesNotExceedFlatOrCost (owedCostCents : Nat) :
    effectiveCreditCents owedCostCents ≤ recoveryFlatCents ∧
      effectiveCreditCents owedCostCents ≤ owedCostCents :=
  ⟨Nat.min_le_left _ _, Nat.min_le_right _ _⟩

def flatRules (f : FlatFacts) : List (Branch String) :=
  let c := f.claim
  let time := f.defaultAt.getD c.asOf
  let allowed := Guard.all [c.defaultAt f.defaultReview time flatSource, c.money flatSource,
    premise "Gerade diese Geldschuld ist eine Entgeltforderung" c.paymentForConsideration flatSource,
    c.debtorIsNotConsumer flatSource]
  let creditGuard := match f.costs with
    | none => premise "Geschuldeter und bezifferter Rechtsverfolgungskostenersatz" .unknown creditSource
    | some loss => .all [loss.loss.bound c c.asOf "Rechtsverfolgungskosten" creditSource,
        premise "Der ersatzfähige Schaden besteht im bezeichneten Teil aus Rechtsverfolgungskosten"
          loss.legalPursuit creditSource,
        premise "Der bezeichnete Schadensersatzbetrag ist geschuldet" loss.compensationOwed creditSource,
        premise "Anrechenbarer Rechtsverfolgungskostenanteil ist rechtlich beziffert" loss.quantified creditSource,
        match loss.cents with
        | none => premise "Anrechenbarer Centbetrag" .unknown creditSource
        | some cents => .check "Positiver Anteil geschuldeter Rechtsverfolgungskosten" (0 < cents)]
  let credit := match f.costs.bind (·.cents) with
    | none => "Anrechnung bis zur Höhe des geschuldeten Rechtsverfolgungskostenanteils."
    | some cents => s!"{effectiveCreditCents cents} Cent werden auf den geschuldeten Rechtsverfolgungskostenschaden angerechnet."
  [finding "late-remuneration-flat-recovery-costs" [flatSource] c.key.id
      s!"Der Gläubiger kann {recoveryFlatCents} Cent Pauschale verlangen." allowed (some time),
   finding "flat-including-interim-or-instalment" [interimSource] c.key.id
      "Die Pauschale umfasst auch die konkret bezeichnete Abschlags- oder Ratenzahlung."
      (.all [allowed, premise "Abschlags- oder sonstige Ratenzahlung" f.payment.interim interimSource]) (some time),
   finding "flat-offset-only-proven-recovery-costs" [creditSource] c.key.id
      credit (.all [allowed, creditGuard]) (f.costs.map (fun costs => max time costs.loss.occurrence.atTime))]

inductive ClauseTarget where
  | lateInterest | statutoryFlat | legalPursuitCosts
  deriving BEq, Repr

inductive ClauseOperation where
  | exclusion | limitation
  deriving BEq, Repr

structure AgreementFacts where
  claim : Claim
  assent : Event
  clause : String
  target : ClauseTarget
  operation : ClauseOperation
  concludedInAdvance : Evidence := .unknown
  grosslyUnfair : Evidence := .unknown
  actualLegalDoubt : Evidence := .unknown
  deriving Repr

def agreementRules (f : AgreementFacts) : List (Branch String) :=
  let c := f.claim
  let time := f.assent.occurrence.atTime
  let contract := Guard.all [c.identity interestExclusionSource,
    f.assent.bound c c.asOf "Zustandekommen der inhaltlich bezeichneten Klausel" interestExclusionSource,
    .check "Klausel ist konkret bezeichnet" !f.clause.isEmpty,
    premise "Klausel ist rechtlich eine im Voraus getroffene Vereinbarung für diese Forderung"
      f.concludedInAdvance interestExclusionSource,
    premise "Die betroffene Forderung ist eine Entgeltforderung" c.paymentForConsideration interestExclusionSource]
  let nonconsumer := c.debtorIsNotConsumer consumerExceptionSource
  let absolute := f.target == .lateInterest && f.operation == .exclusion
  let presumption := Guard.all [
    .check "Klausel schließt Pauschale oder Rechtsverfolgungskosten aus"
      (f.target != .lateInterest && f.operation == .exclusion),
    .check "Unbilligkeit steht weder fest noch ist sie belegt widerlegt; erfolgte Belege widersprechen sich nicht"
      (f.grosslyUnfair == .unknown),
    premise "Für die ausgeschlossene Leistung ist ein rechtlich festgestellter Zweifelsfall gegeben"
      f.actualLegalDoubt doubtSource]
  let unfair := premise "Klausel ist im Hinblick auf die Belange des Gläubigers grob unbillig"
    f.grosslyUnfair unfairLimitSource
  [finding "advance-exclusion-of-default-interest-invalid" [interestExclusionSource] f.clause
      "Die Klausel schließt Verzugszinsen im Voraus aus und ist insoweit unwirksam."
      (.all [contract, nonconsumer, .check "Vollständiger Ausschluss von Verzugszinsen" absolute]) (some time),
   finding "gross-unfair-advance-limitation-invalid" [unfairLimitSource, doubtSource] f.clause
      "Die Vorausvereinbarung ist im geprüften Umfang wegen grober Unbilligkeit unwirksam."
      (.all [contract, nonconsumer, .check "Eingriff fällt in den Katalog des Satzes 2" (!absolute),
        .any [unfair, presumption]]) (some time),
   finding "cost-exclusion-unfair-in-established-doubt" [doubtSource] f.clause
      "Im rechtlich festgestellten Zweifelsfall greift die Einordnung als grob unbillig."
      (.all [contract, nonconsumer, presumption]) (some time),
   finding "consumer-debtor-excluded-from-section-288-6" [consumerExceptionSource] f.clause
      "Gegen diesen Verbraucherschuldner finden § 288 Abs. 6 Sätze 1 bis 3 keine Anwendung."
      (.all [contract, .deny nonconsumer]) (some time)]

inductive FailureKind where
  | destruction | inabilityToReturn | deterioration | other | unknown | disputed
  deriving BEq, Repr

def FailureKind.test (kind : FailureKind) (predicate : FailureKind → Bool) : Evidence :=
  match kind with
  | .unknown => .unknown | .disputed => .disputed
  | _ => if predicate kind then .yes else .no

structure ValueFacts where
  claim : Claim
  defaultReview : Option PerformanceBreach.Facts := none
  item : String
  failure : Event
  kind : FailureKind
  replacementOwed : Evidence := .unknown
  basisForValuation : Option Tick := none
  valuationTimeLegallyDetermined : Evidence := .unknown
  cents : Option Nat := none
  amountDetermined : Evidence := .unknown
  deriving Repr

def valuationRules (f : ValueFacts) : List (Branch String) :=
  let c := f.claim
  let context (source : String) := Guard.all [
    f.failure.bound c c.asOf "Untergang, Verschlechterung oder Eintritt des Hindernisgrundes" source,
    c.item f.item source, c.defaultAt f.defaultReview f.failure.occurrence.atTime source,
    premise "Gerade der zu verzinsende Wertersatz oder die Wertminderung wird rechtlich geschuldet"
      f.replacementOwed source,
    premise "Zeitpunkt, welcher der Bestimmung des Werts zugrunde liegt, ist rechtlich bestimmt"
      f.valuationTimeLegallyDetermined source,
    match f.basisForValuation with
    | none => premise "Bezugszeitpunkt der Wertermittlung" .unknown source
    | some valuation => .check "Der maßgebliche Bewertungsstichtag liegt bis zur Auswertung" (valuation ≤ c.asOf)]
  let full := Guard.all [context valueSource,
    premise "Untergang oder während des Verzugs eingetretener anderer Grund der Nichtherausgabe"
      (f.kind.test fun kind => kind == .destruction || kind == .inabilityToReturn) valueSource]
  let diminished := Guard.all [context reductionSource,
    premise "Der bezeichnete Gegenstand verschlechterte sich während des Verzugs"
      (f.kind.test (· == .deterioration)) reductionSource]
  let amount := match f.cents with
    | none => premise "Bezifferte Bemessungsgrundlage der Zinsen" .unknown valueSource
    | some cents => .all [.check s!"Zinsgrundlage {cents} Cent ist positiv" (0 < cents),
        premise "Diese konkrete Höhe entspricht dem geschuldeten Ersatz" f.amountDetermined valueSource]
  [finding "interest-on-full-replacement-value" [valueSource] f.item
      "Der zu ersetzende Wert ist ab dem dafür rechtlich maßgeblichen Bewertungsstichtag zu verzinsen."
      full f.basisForValuation,
   finding "interest-on-value-reduction" [reductionSource] f.item
      "Die zu ersetzende Wertminderung ist ab dem dafür rechtlich maßgeblichen Bewertungsstichtag zu verzinsen."
      diminished f.basisForValuation,
   finding "interest-basis-valuation-amount" [valueSource, reductionSource] f.item
      "Der bezifferte geschuldete Ersatzbetrag ist die Bemessungsgrundlage dieser Zinsen."
      (.all [.any [full, diminished], amount]) f.basisForValuation]

inductive ReturnIssueKind where
  | damages (failure : FailureKind) (fault : Evidence) (damageAt : Option Tick) (causalLoss : Evidence)
  | actualUse (drawn : Evidence)
  | omittedUse (properManagementWouldYield : Evidence) (culpablyOmitted : Evidence)
  | expense (necessary : Evidence) (goaClaim : Evidence)
  deriving Repr

def ReturnIssueKind.source : ReturnIssueKind → String
  | .damages .. => returnDamageSource
  | .actualUse .. | .omittedUse .. => returnUseSource
  | .expense .. => returnExpenseSource

structure ReturnIssue where
  id : String
  item : String
  occurrence : Event
  kind : ReturnIssueKind
  deriving Repr

structure FavorableGround where
  issue : String
  effect : String
  claim : ClaimKey
  established : Evidence := .unknown
  betterForCreditorInThisPart : Evidence := .unknown
  deriving Repr

def FavorableGround.review (ground : FavorableGround) (issue : ReturnIssue) (c : Claim)
    (route : String) : Guard := .all [
  .check s!"Günstigere Regel aus {route} betrifft dieselbe Schuld, denselben Prüfausschnitt und eine bestimmte Folge"
    (ground.claim == c.key && ground.issue == issue.id && !ground.effect.isEmpty),
  premise s!"Der gesonderte Rechtsgrund aus {route} ist für diese Folge festgestellt" ground.established benefitSource,
  premise s!"{route} ist für den Gläubiger in gerade diesem Umfang günstiger"
    ground.betterForCreditorInThisPart benefitSource]

structure ReturnFacts where
  claim : Claim
  proceeding : Record Proceeding := {}
  defaultReview : Option PerformanceBreach.Facts := none
  issue : ReturnIssue
  specificallyOwed : Evidence := .unknown
  favourableContract : Record FavorableGround := {}
  favourableDefault : Record FavorableGround := {}
  deriving Repr

def pendencyReturnRules (f : ReturnFacts) : List (Branch String) :=
  let c := f.claim
  let issue := f.issue
  let source := issue.kind.source
  let time := issue.occurrence.occurrence.atTime
  let scope := Guard.all [c.base time source, c.item issue.item source,
    .check "Rechtsfrage zu diesem Gegenstand ist selbständig bezeichnet" !issue.id.isEmpty,
    issue.occurrence.bound c c.asOf "Schadensursache, Nutzung oder Verwendung" source,
    premise "Gerade dieser konkrete Gegenstand wird herauszugeben geschuldet" f.specificallyOwed source]
  let inPendency (strict : Bool) := Proceeding.require f.proceeding c source (fun start =>
    .check s!"Vorgang t={time} {if strict then "nach" else "ab"} Rechtshängigkeit t={start}"
      (if strict then start < time else start ≤ time))
  let contract := f.favourableContract.guard "Günstigere Folge aus dem Schuldverhältnis" [benefitSource] (fun g =>
    g.review issue c "Schuldverhältnis")
  let default := f.favourableDefault.guard "Günstigere Folge aus Schuldnerverzug" [benefitSource] (fun g => .all [
    g.review issue c "Schuldnerverzug",
    c.defaultAt f.defaultReview time benefitSource])
  let exception := Guard.any [contract, default]
  let details := match issue.kind with
    | .damages cause fault occurred causal =>
      ("Der Schuldner hat den konkret ursächlichen Schaden zu ersetzen.", false, Guard.all [
        premise "Verschlechterung, Untergang oder anderweitige Unmöglichkeit der Herausgabe"
          (cause.test (· != .other)) source,
        premise "Schuldner verschuldete gerade den bezeichneten Vorgang" fault source,
        premise "Vorgang hat den ersatzfähigen Schaden verursacht" causal source,
        match occurred with
        | none => premise "Schadenseintritt bis zum Bezugspunkt" .unknown source
        | some damaged => .check "Ersatzfähiger Schaden ist frühestens beim ursächlichen Vorgang entstanden"
            (time ≤ damaged && damaged ≤ c.asOf)])
    | .actualUse drawn =>
      ("Tatsächlich nach Rechtshängigkeit gezogene Nutzungen sind an den Gläubiger herauszugeben.", true,
        premise "Diese Nutzung ist tatsächlich gezogen worden" drawn source)
    | .omittedUse yields fault =>
      ("Der Schuldner hat im geprüften Umfang schuldhaft nicht gezogene Nutzungen zu ersetzen.", true, Guard.all [
        premise "Nutzungen wären bei ordnungsmäßiger Wirtschaft erzielbar" yields source,
        premise "Gerade die unterbliebene Nutzung ist dem Schuldner zur Last zu legen" fault source])
    | .expense necessary goa =>
      ("Der Schuldner kann für die notwendige Verwendung Ersatz nach entsprechend geprüfter Geschäftsführung ohne Auftrag beanspruchen.", true, Guard.all [
        premise "Notwendige Verwendung an diesem Gegenstand" necessary source,
        premise "Geprüfte Regeln der Geschäftsführung ohne Auftrag gewähren diesen Ersatz" goa source])
  let analog := Guard.all [scope, inPendency details.2.1, details.2.2]
  let applicable := Guard.all [analog, .deny exception]
  let alternative (route : String) (guard : Guard) (record : Record FavorableGround) :=
    let summary := record.selected.map (·.effect) |>.getD "Günstigere Folge im geprüften Teilumfang."
    finding s!"return-creditor-favourable-{route}" [source, benefitSource] issue.id
      summary (.all [scope, inPendency false, guard]) (some time)
  let expenseOutside := match issue.kind with
    | .expense necessary _ =>
      [finding "return-nonnecessary-expense-after-pendency-excluded" [returnExpenseSource] issue.id
        "Für die ab Rechtshängigkeit ausgeführte andere Verwendung begründet der entsprechende § 996 keinen Ersatz."
        (.all [scope, inPendency false, .deny (premise "Notwendige Verwendung an diesem Gegenstand"
          necessary returnExpenseSource)]) (some time)]
    | _ => []
  [finding "return-analogous-owner-possessor-candidate" [source] issue.id details.1 analog (some time),
   finding "return-analogous-owner-possessor-effective" [source, benefitSource] issue.id details.1 applicable (some time),
   finding "return-analogous-owner-possessor-displaced" [source, benefitSource] issue.id
      "Die entsprechende Regel wird im belegten Umfang durch eine für den Gläubiger günstigere Folge verdrängt."
      (.all [analog, exception]) (some time),
   alternative "contract" contract f.favourableContract,
   alternative "default" default f.favourableDefault] ++ expenseOutside

namespace Examples

open PerformanceBreach.Examples (absentRecord recorded occurred)

private def recordEvent (c : Claim) (name : String) (time : Tick) : Event :=
  ⟨c.key, occurred name time, .yes⟩

private def money : Claim := {
  key := ⟨"Forderung A", "Gläubiger G", "Schuldner S"⟩
  subject := .money
  aroseAt := 2
  asOf := 50
  applicableText := .yes
  legallyOwed := .yes
  interestClaim := .no
  paymentForConsideration := .yes
  transaction := {
    fromLegalTransaction := .yes
    creditorStatus := .nonconsumer
    debtorStatus := .nonconsumer
    participantsComplete := .yes } }

private def thing : Claim := {
  money with
  key := ⟨"Herausgabe V", "Gläubiger G", "Schuldner S"⟩
  subject := .item "Vase V"
  interestClaim := .no
  paymentForConsideration := .no }

private def withConsumer : Claim := {
  money with transaction := { money.transaction with creditorStatus := .consumer } }

private def defaultReview (c : Claim) (time : Tick) : PerformanceBreach.Facts := {
  PerformanceBreach.Examples.standard with
  obligation := c.key.id
  creditor := c.key.creditor
  debtor := c.key.debtor
  aroseAt := c.aroseAt
  asOf := time
  delay := { PerformanceBreach.Examples.noDelayTrigger with reminder := recorded (occurred "Mahnung" 20) } }

private def faulty : FaultFacts := {
  claim := thing
  defaultReview := some (defaultReview thing 30)
  event := recordEvent thing "Verschuldetes Verhalten bei t30" 30
  negligent := .yes }

private def fortuitous : FaultFacts := {
  faulty with
  event := recordEvent thing "Leistungsbezogener Zufall bei t30" 30
  negligent := .no
  fortuity := .yes
  lossDueToPerformance := .yes
  lossAt := some 32
  sameLossIfTimely := .no }

private def day (year : Year.Offset) (month : Month.Ordinal) (dayOfMonth : Day.Ordinal) : Deadlines.Date :=
  PlainDate.ofYearMonthDayClip year month dayOfMonth

private def basisReview : BasisReview := {
  atTime := 50
  day := day 2026 9 2
  representsThisInterestDay := .yes
  basis := {
    period := ⟨2026, .second⟩
    asOf := day 2026 9 15
    previous := .found ⟨day 2026 1 1, -25, 300, .yes⟩
    reference := .found ⟨day 2026 6 29, 250, .yes, .yes⟩ } }

private def conflictingBasis : BasisReview := {
  basisReview with basis := { basisReview.basis with
    publication := .found ⟨day 2026 7 3, 10, .yes, .yes, .yes, .yes⟩ } }

private def laterPublication : BasisReview := {
  basisReview with basis := { basisReview.basis with
    previous := .unknown
    reference := .unknown
    publication := .found ⟨day 2026 7 3, -75, .yes, .yes, .yes, .no⟩ } }

private def monetary : InterestFacts := {
  claim := money
  defaultReview := some (defaultReview money money.asOf)
  basis := some basisReview }

private def otherGround : OtherInterest := ⟨"Gesondert wirksam vereinbarte Zinsen", money.key, some 1000, .yes, .yes⟩

private def pastLoss : FurtherLoss := {
  loss := recordEvent money "Abgrenzbarer Verzugsschaden" 35
  defaultReview := some (defaultReview money 35)
  causedByDelay := .yes
  separatelyClaimable := .yes }

private def hearing (c : Claim) (time : Tick) : Proceeding :=
  ⟨recordEvent c "Rechtlich einschlägiger Verfahrensvorgang" time, "Gerichtsakte A", .laterOralClaim, .yes, .yes⟩

private def process : InterestFacts := {
  claim := money
  proceeding := recorded (hearing money 30)
  maturity := ⟨some 40, .yes⟩
  basis := some basisReview }

private def flat : FlatFacts := {
  claim := withConsumer
  defaultAt := some 30
  defaultReview := some (defaultReview withConsumer 30)
  payment := .instalment
  costs := some ⟨recordEvent withConsumer "Anwaltliche Mahnkosten" 44, .yes, .yes, some 3000, .yes⟩ }

private def clause : AgreementFacts := {
  claim := money
  assent := recordEvent money "Belegte Vertragsabrede" 2
  clause := "Klausel K"
  target := .lateInterest
  operation := .exclusion
  concludedInAdvance := .yes }

private def flatClause : AgreementFacts := {
  clause with target := .statutoryFlat, actualLegalDoubt := .yes }

private def fullValue : ValueFacts := {
  claim := thing
  defaultReview := some (defaultReview thing 30)
  item := "Vase V"
  failure := recordEvent thing "Vase geht bei t30 unter" 30
  kind := .destruction
  replacementOwed := .yes
  basisForValuation := some 25
  valuationTimeLegallyDetermined := .yes
  cents := some 25000
  amountDetermined := .yes }

private def diminishedValue : ValueFacts := {
  fullValue with
  failure := recordEvent thing "Nachgewiesene Verschlechterung bei t30" 30
  kind := .deterioration
  basisForValuation := some 35 }

private def damage : ReturnFacts := {
  claim := thing
  proceeding := recorded (hearing thing 30)
  defaultReview := some (defaultReview thing 35)
  issue := ⟨"Schadensersatz wegen Verlusts der Vase", "Vase V", recordEvent thing "Verlust" 35,
    .damages .destruction .yes (some 36) .yes⟩
  specificallyOwed := .yes
  favourableContract := absentRecord
  favourableDefault := absentRecord }

private def simplyUsed : ReturnFacts := {
  damage with issue := ⟨"Tatsächlich gezogener Mieterlös", "Vase V", recordEvent thing "Nutzung" 32, .actualUse .yes⟩ }

private def omittedUse : ReturnFacts := {
  damage with issue := ⟨"Unterbliebene Nutzung", "Vase V", recordEvent thing "Nichtziehung" 35, .omittedUse .yes .yes⟩ }

private def necessaryExpense : ReturnFacts := {
  damage with issue := ⟨"Notwendige Ausbesserung der Vase", "Vase V", recordEvent thing "Ausbesserung" 34, .expense .yes .yes⟩ }

private def better : FavorableGround :=
  ⟨damage.issue.id, "Umfangreicherer Anspruch aus der geprüften gesetzlichen Schuldnerverantwortung", thing.key, .yes, .yes⟩

def status (rules : List (Branch String)) (id : String) : Option Evidence :=
  (rules.find? (·.id == id)).map fun branch =>
    if branch.supported then .yes else if branch.guard.established false then .no else .unknown

def startAt (rules : List (Branch String)) (id : String) : Option Tick :=
  (rules.find? (fun branch => branch.id == id && branch.supported)).bind (·.eventAt)

set_option maxHeartbeats 3200000

theorem negligenceUsesTheSameTimeAndDuty :
    status (faultRules faulty) "default-negligence-responsibility" = some .yes ∧
    status (faultRules { faulty with
      defaultReview := some (defaultReview thing 18)
      event := recordEvent thing "Verhalten vor Mahnung" 18 }) "default-all-negligence" = some .no ∧
    status (faultRules { faulty with defaultReview := some (defaultReview money 30) })
      "default-all-negligence" = some .unknown := by decide

theorem fortuityDependsOnTheActualCounterfactual :
    status (faultRules fortuitous) "default-fortuitous-loss-liability" = some .yes ∧
    status (faultRules { fortuitous with sameLossIfTimely := .yes }) "default-fortuitous-loss-liability" = some .no ∧
    status (faultRules { fortuitous with sameLossIfTimely := .yes }) "default-identical-loss-exception" = some .yes ∧
    status (faultRules { fortuitous with sameLossIfTimely := .unknown }) "default-fortuitous-loss-liability" = some .unknown := by decide

theorem marginsDependOnRemunerationAndAllParties :
    status (defaultInterestRules monetary) "default-interest-margin-without-consumer" = some .yes ∧
    status (defaultInterestRules monetary) "default-interest-margin-ordinary" = some .no ∧
    status (defaultInterestRules { monetary with claim := withConsumer }) "default-interest-margin-ordinary" = some .yes ∧
    status (defaultInterestRules { monetary with claim := { money with paymentForConsideration := .no } })
      "default-interest-margin-ordinary" = some .yes ∧
    status (defaultInterestRules { monetary with claim := { money with transaction := {
      money.transaction with participantsComplete := .no } } }) "default-interest-margin-ordinary" = some .unknown ∧
    status (defaultInterestRules { monetary with claim := { money with transaction := {
      money.transaction with participantsComplete := .no, furtherParticipants := [("D", .consumer)] } } })
      "default-interest-margin-ordinary" = some .yes := by decide

theorem basisRequiresTheMatchingPeriodAndNoDisagreement :
    (BasisReview.value (some basisReview) 50).value? = some (-75) ∧
    status (defaultInterestRules monetary) "default-interest-rate-without-consumer" = some .yes ∧
    status (defaultInterestRules { monetary with basis := some conflictingBasis })
      "default-interest-rate-without-consumer" = some .unknown ∧
    status (defaultInterestRules { monetary with basis := some { basisReview with day := day 2027 1 1 } })
      "default-interest-margin-without-consumer" = some .yes ∧
    status (defaultInterestRules { monetary with basis := some { basisReview with day := day 2027 1 1 } })
      "default-interest-rate-without-consumer" = some .unknown ∧
    (BasisReview.value (some laterPublication) 50).value? = some (-75) := by decide

theorem higherInterestAndFurtherDamageHaveIndependentRequirements :
    status (defaultInterestRules { monetary with higher := some otherGround })
      "default-interest-higher-interest-ground" = some .yes ∧
    status (defaultInterestRules { monetary with higher := some { otherGround with annualPoints := some 800 } })
      "default-interest-higher-interest-ground" = some .no ∧
    status (defaultInterestRules { monetary with defaultReview := none, furtherLoss := some pastLoss })
      "further-default-loss-remains-claimable" = some .yes ∧
    status (defaultInterestRules { monetary with furtherLoss := some { pastLoss with causedByDelay := .unknown } })
      "further-default-loss-remains-claimable" = some .unknown := by decide

theorem noInterestOnInterestDoesNotRemoveOtherLoss :
    status (defaultInterestRules { monetary with claim := { money with interestClaim := .yes }, furtherLoss := some pastLoss })
      "money-debt-bears-default-interest" = some .no ∧
    status (defaultInterestRules { monetary with claim := { money with interestClaim := .yes }, furtherLoss := some pastLoss })
      "no-default-interest-on-interest" = some .yes ∧
    status (defaultInterestRules { monetary with claim := { money with interestClaim := .yes }, furtherLoss := some pastLoss })
      "further-loss-despite-interest-block" = some .yes ∧
    status (processInterestRules { process with claim := { money with interestClaim := .yes } })
      "no-process-interest-on-interest" = some .yes := by decide

theorem recoveryFlatKeepsPartiesInstalmentsAndCostsSeparate :
    startAt (flatRules flat) "late-remuneration-flat-recovery-costs" = some 30 ∧
    status (flatRules flat) "flat-including-interim-or-instalment" = some .yes ∧
    status (flatRules flat) "flat-offset-only-proven-recovery-costs" = some .yes ∧
    status (flatRules { flat with costs := some ⟨recordEvent withConsumer "Anderer Schaden" 44,
      .no, .yes, some 3000, .yes⟩ }) "flat-offset-only-proven-recovery-costs" = some .no ∧
    status (flatRules { flat with claim := { withConsumer with transaction := {
      withConsumer.transaction with debtorStatus := .consumer } } }) "late-remuneration-flat-recovery-costs" = some .no ∧
    effectiveCreditCents 2700 = 2700 ∧ effectiveCreditCents 5500 = 4000 := by decide

theorem advanceAgreementUsesItsOperationAndEstablishedDoubt :
    status (agreementRules clause) "advance-exclusion-of-default-interest-invalid" = some .yes ∧
    status (agreementRules { clause with claim := { money with aroseAt := 60, legallyOwed := .no } })
      "advance-exclusion-of-default-interest-invalid" = some .yes ∧
    status (agreementRules { clause with concludedInAdvance := .no }) "advance-exclusion-of-default-interest-invalid" = some .no ∧
    status (agreementRules { clause with operation := .limitation, grosslyUnfair := .no })
      "gross-unfair-advance-limitation-invalid" = some .no ∧
    status (agreementRules flatClause) "cost-exclusion-unfair-in-established-doubt" = some .yes ∧
    status (agreementRules flatClause) "gross-unfair-advance-limitation-invalid" = some .yes ∧
    status (agreementRules { flatClause with actualLegalDoubt := .unknown })
      "cost-exclusion-unfair-in-established-doubt" = some .unknown ∧
    status (agreementRules { flatClause with grosslyUnfair := .no })
      "gross-unfair-advance-limitation-invalid" = some .no ∧
    status (agreementRules { flatClause with claim := { money with transaction := {
      money.transaction with debtorStatus := .consumer } } }) "consumer-debtor-excluded-from-section-288-6" = some .yes := by decide

theorem valuationStartIsTheValueBasis :
    startAt (valuationRules fullValue) "interest-on-full-replacement-value" = some 25 ∧
    startAt (valuationRules diminishedValue) "interest-on-value-reduction" = some 35 ∧
    startAt (valuationRules { fullValue with kind := .inabilityToReturn }) "interest-on-full-replacement-value" = some 25 ∧
    status (valuationRules { fullValue with defaultReview := some (defaultReview thing 29) })
      "interest-on-full-replacement-value" = some .unknown ∧
    status (valuationRules { fullValue with basisForValuation := none })
      "interest-on-full-replacement-value" = some .unknown := by decide

theorem processInterestUsesTheLaterLegalAnchor :
    startAt (processInterestRules process) "money-debt-bears-pendency-interest" = some 40 ∧
    startAt (processInterestRules { process with maturity := ⟨some 20, .yes⟩ })
      "money-debt-bears-pendency-interest" = some 30 ∧
    status (processInterestRules { process with maturity := ⟨some 55, .yes⟩ })
      "money-debt-bears-pendency-interest" = some .no ∧
    status (processInterestRules { process with proceeding := recorded { hearing money 30 with route := .filingOnly } })
      "money-debt-bears-pendency-interest" = some .no ∧
    status (processInterestRules { process with proceeding := recorded (hearing thing 30) })
      "money-debt-bears-pendency-interest" = some .no ∧
    status (processInterestRules { process with proceeding := { selected := some (hearing thing 30) } })
      "money-debt-bears-pendency-interest" = some .unknown := by decide

theorem returnDamagesKeepAnalogAndFavourableGroundsSeparate :
    status (pendencyReturnRules damage) "return-analogous-owner-possessor-effective" = some .yes ∧
    status (pendencyReturnRules { damage with favourableDefault := recorded better })
      "return-creditor-favourable-default" = some .yes ∧
    status (pendencyReturnRules { damage with favourableDefault := recorded better })
      "return-analogous-owner-possessor-candidate" = some .yes ∧
    status (pendencyReturnRules { damage with favourableDefault := recorded better })
      "return-analogous-owner-possessor-displaced" = some .yes ∧
    status (pendencyReturnRules { damage with favourableContract := recorded { better with issue := "Andere Sache" } })
      "return-analogous-owner-possessor-effective" = some .yes ∧
    status (pendencyReturnRules { damage with favourableDefault := {} })
      "return-analogous-owner-possessor-effective" = some .unknown := by decide

theorem useAndExpenseHaveTheirOwnThresholds :
    status (pendencyReturnRules simplyUsed) "return-analogous-owner-possessor-effective" = some .yes ∧
    status (pendencyReturnRules { simplyUsed with issue := { simplyUsed.issue with
      occurrence := recordEvent thing "Nutzung genau beim Beginn" 30 } })
      "return-analogous-owner-possessor-candidate" = some .no ∧
    status (pendencyReturnRules omittedUse) "return-analogous-owner-possessor-effective" = some .yes ∧
    status (pendencyReturnRules { omittedUse with issue := { omittedUse.issue with kind := .omittedUse .yes .no } })
      "return-analogous-owner-possessor-candidate" = some .no ∧
    status (pendencyReturnRules necessaryExpense) "return-analogous-owner-possessor-effective" = some .yes ∧
    status (pendencyReturnRules { necessaryExpense with issue := { necessaryExpense.issue with kind := .expense .yes .unknown } })
      "return-analogous-owner-possessor-candidate" = some .unknown ∧
    status (pendencyReturnRules { necessaryExpense with issue := { necessaryExpense.issue with kind := .expense .no .unknown } })
      "return-nonnecessary-expense-after-pendency-excluded" = some .yes := by decide

private def demo (id description : String) (c : Claim) (rules : List (Branch String))
    (issues : List String := []) : PackageCase :=
  ⟨"dde-" ++ id, description, rules, some c.asOf, [], issues⟩

private def faultCase (id description : String) (f : FaultFacts) : PackageCase :=
  demo id description f.claim (faultRules f)

private def interestCase (id description : String) (f : InterestFacts) : PackageCase :=
  demo id description f.claim (defaultInterestRules f ++ processInterestRules f)

private def agreementCase (id description : String) (f : AgreementFacts) : PackageCase :=
  demo id description f.claim (agreementRules f)

private def valueCase (id description : String) (f : ValueFacts) : PackageCase :=
  demo id description f.claim (valuationRules f)

private def returnCase (id description : String) (f : ReturnFacts) : PackageCase :=
  demo id description f.claim (pendencyReturnRules f)
    ["Ansprüche aus einer titulierten oder wirksamen Verpflichtung zur Herausgabe eines bestimmten Gegenstands. Eigentum und dingliche Ansprüche werden eigenständig geprüft."]

def cases : List PackageCase := [
  faultCase "fault-negligence" "Belegte einfache Fahrlässigkeit während des auf dieselbe Schuld bezogenen Verzugs bei t30." faulty,
  faultCase "fault-before-default" "Vor der allein einschlägigen Mahnung liegt ausdrücklich kein Schuldnerverzug vor." { faulty with
    defaultReview := some (defaultReview thing 18)
    event := recordEvent thing "Verhalten vor Mahnung" 18 },
  faultCase "fault-other-claim" "Die gelesene § 286-Akte gehört zu einer anderen konkreten Schuld." {
    faulty with defaultReview := some (defaultReview money 30) },
  faultCase "fortuity" "Ein leistungsbezogener Zufall bei t30 verursacht einen bei rechtzeitiger Leistung vermiedenen Schaden bei t32." fortuitous,
  faultCase "fortuity-same-loss" "Gerade dieser Schaden wäre auch bei rechtzeitiger Leistung eingetreten."
    { fortuitous with sameLossIfTimely := .yes },
  faultCase "fortuity-open" "Der Vergleich mit der hypothetisch rechtzeitigen Leistung bleibt offen."
    { fortuitous with sameLossIfTimely := .unknown },
  interestCase "interest-business" "Entgeltforderung im vollständigen Verbraucherausschluss. Der Basiszins ist synthetisch und wird nach § 247 fortgeschrieben."
    monetary,
  interestCase "interest-consumer-creditor" "Der Gläubiger ist bei diesem Geschäft Verbraucher. Die Zinsakte belegt Verzug des nicht als Verbraucher handelnden Schuldners."
    { monetary with claim := withConsumer },
  interestCase "interest-not-remuneration" "Trotz vollständiger Teilnehmerakte betrifft die Forderung kein Entgelt."
    { monetary with claim := { money with paymentForConsideration := .no } },
  interestCase "interest-participant-open" "Die Akte lässt weitere Verbraucher offen. Die Zinsberechtigung bleibt prüfbar, der exakte gesetzliche Zuschlag offen."
    { monetary with claim := { money with transaction := { money.transaction with participantsComplete := .no } } },
  interestCase "interest-disputed-basis" "Ein synthetischer § 247-Fortschreibungswert und die als amtlich bestätigte Angabe widersprechen sich."
    { monetary with basis := some conflictingBasis },
  interestCase "interest-published-basis" "Der für das Halbjahr bestätigte synthetische, verspätet bekanntgemachte Wert belegt den Betrag."
    { monetary with basis := some laterPublication },
  interestCase "interest-higher" "Ein eigener wirksamer Zinsgrund trägt einen bezifferten Satz über dem gesetzlichen Satz."
    { monetary with higher := some otherGround },
  interestCase "interest-higher-counter" "Die gesondert bezeichnete Zinsgrundlage liegt unter dem gesetzlichen Satz."
    { monetary with higher := some { otherGround with annualPoints := some 800 } },
  interestCase "interest-other-damage" "Die gesonderte Schadensakte belegt Verzug bei t35 und einen kausalen Schaden. Der heutige Verzug ist offen."
    { monetary with defaultReview := none, furtherLoss := some pastLoss },
  interestCase "interest-on-interest" "Konkret rechtshängige Geldschuld und Verzugsakte betreffen ausschließlich Zinsen. Zusätzlicher Verzögerungsschaden bei t35 ist gesondert belegt."
    { process with
      claim := { money with interestClaim := .yes }
      defaultReview := monetary.defaultReview
      furtherLoss := some pastLoss },
  demo "flat-instalment" "Eine Rate ist bei t30 im Verzug. Der Gläubiger ist Verbraucher, der Schuldner im Geschäft kein Verbraucher. Rechtsverfolgungskosten fallen erst bei t44 an."
    flat.claim (flatRules flat),
  demo "flat-consumer-debtor" "Der Schuldner ist Verbraucher. Der Verzugsbeleg allein genügt für die Pauschale nicht." flat.claim
    (flatRules { flat with claim := { withConsumer with transaction := { withConsumer.transaction with debtorStatus := .consumer } } }),
  demo "flat-offset-different-loss" "Der gesondert geschuldete Schaden ist kein Rechtsverfolgungsschaden." flat.claim
    (flatRules { flat with costs := some ⟨recordEvent withConsumer "Andere Verzögerungskosten" 44, .no, .yes, some 3000, .yes⟩ }),
  agreementCase "clause-excludes-interest" "Eine Vorausvereinbarung schließt die Verzugszinsen aus. Der Schuldner ist kein Verbraucher." clause,
  agreementCase "clause-future-payment" "Die Klausel schließt Zinsen für eine bezeichnete zukünftige Entgeltforderung aus. Die Forderung ist noch nicht entstanden."
    { clause with claim := { money with aroseAt := 60, legallyOwed := .no } },
  agreementCase "clause-limits-interest" "Eine bezifferte Begrenzung ist nach geprüften Gläubigerbelangen grob unbillig."
    { clause with operation := .limitation, grosslyUnfair := .yes },
  agreementCase "clause-excludes-flat" "Die Pauschale ist ausgeschlossen. Ein rechtlich beurteilter Zweifelsfall trägt die Unbilligkeit." flatClause,
  agreementCase "clause-doubt-unresolved" "Nur die Aktenlage zu den Belangen ist offen. Rechtlich festgestellter Zweifel liegt als Prämisse nicht vor."
    { flatClause with actualLegalDoubt := .no },
  agreementCase "clause-consumer-debtor" "Gegen den Verbraucher greift die Sonderregel für diese im Voraus vereinbarte Klausel nicht."
    { clause with claim := { money with transaction := { money.transaction with debtorStatus := .consumer } } },
  valueCase "value-destruction" "Die Vase geht während des Verzugs bei t30 unter. Rechtlich festgestellter Wertermittlungsstichtag ist t25." fullValue,
  valueCase "value-impossibility" "Die Herausgabe scheitert an einem anderen bei t30 eingetretenen und belegten Grund."
    { fullValue with kind := .inabilityToReturn },
  valueCase "value-deterioration" "Die Vase verschlechtert sich bei t30. Maßgeblicher Stichtag der geschuldeten Wertminderung ist t35." diminishedValue,
  valueCase "value-date-unknown" "Der maßgebliche Bewertungsstichtag ist unbekannt. Die Zeit des Untergangs wird nicht ersatzweise verwendet."
    { fullValue with basisForValuation := none },
  interestCase "process-later-due" "Rechtshängigkeit infolge wirksamer mündlicher Einführung bei t30 und Fälligkeit bei t40. Für t50 ist kein Verzug vorgegeben." process,
  interestCase "process-early-due" "Rechtshängigkeit bei t30. Die Geldschuld ist seit t20 fällig."
    { process with maturity := ⟨some 20, .yes⟩ },
  interestCase "process-filing-only" "Prozessakte belegt nur Einreichung, die keine Rechtshängigkeit begründet."
    { process with proceeding := recorded { hearing money 30 with route := .filingOnly } },
  interestCase "process-other-claim" "Rechtshängigkeit ist für einen anderen Anspruch belegt. Die dazugehörige Prozessakte für diese Geldschuld ist geschlossen."
    { process with proceeding := recorded (hearing thing 30) },
  interestCase "process-other-claim-open" "Rechtshängigkeit ist für einen anderen Anspruch belegt. Für den geprüften Anspruch ist die Prozessakte offen."
    { process with proceeding := { selected := some (hearing thing 30) } },
  returnCase "return-damage" "Ein Verschuldensschaden nach Rechtshängigkeit der Pflicht zur Herausgabe der Vase erfüllt die geprüften entsprechenden Voraussetzungen." damage,
  returnCase "return-contract-better" "Ein eigener Rechtsgrund aus dem Schuldverhältnis trägt eine günstigere Folge in diesem Teilumfang."
    { damage with favourableContract := recorded { better with effect := "Weitergehender vertraglicher Ersatz" } },
  returnCase "return-default-better" "Belegter Schuldnerverzug und günstigerer Rechtsgrund im selben Bereich verdrängen die entsprechende Eigentümer-Besitzer-Regel."
    { damage with favourableDefault := recorded better },
  returnCase "return-favourable-open" "Die entsprechende Eigentümer-Besitzer-Regel ist gestützt, die mögliche Verdrängung durch Schuldnerverzug ist offen."
    { damage with favourableDefault := {} },
  returnCase "return-drawn" "Tatsächlich gezogener und der Sache zugeordneter Nutzen nach Rechtshängigkeit." simplyUsed,
  returnCase "return-omitted" "Schuldhaft entgangene Nutzung nach Rechtshängigkeit bei nachgewiesener Erzielbarkeit." omittedUse,
  returnCase "return-expense" "Notwendige Ausbesserung nach Rechtshängigkeit und bejahte entsprechende Geschäftsführung ohne Auftrag." necessaryExpense,
  returnCase "return-expense-nonnecessary" "Die nach Rechtshängigkeit ausgeführte Verwendung war ausdrücklich nicht notwendig."
    { necessaryExpense with issue := { necessaryExpense.issue with kind := .expense .no .unknown } },
  returnCase "return-expense-goa-open" "Die notwendige Verwendung ist belegt, die GoA-Ersatzvoraussetzungen bleiben offen."
    { necessaryExpense with issue := { necessaryExpense.issue with kind := .expense .yes .unknown } }]

end Examples

def package : Package :=
  ⟨"debtor-default-effects", "Schuldnerverzug, Zinsen und Rechtshängigkeit nach §§ 287–292 BGB", Examples.cases⟩

end GermanLegalLean.BGB.DebtorDefaultEffects
