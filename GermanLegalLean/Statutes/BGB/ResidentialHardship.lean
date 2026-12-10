import GermanLegalLean.Statutes.BGB.ResidentialTerminationGrounds

namespace GermanLegalLean.BGB.ResidentialHardship

open AvoidanceGrounds (Moment Observation)
open Deadlines (Date)
open LeaseObligationsAndRentReduction (LeaseRef)
open LeaseNoticeEvidence (Access)
open ResidentialTerminationForm (ObjectionWarning fact gap emit)
open ResidentialNoticePeriods (Timing AdverseClause)
open ResidentialTerminationGrounds (Ground)
open PerformanceBreach (Occurrence Record)
open Std.Time

abbrev hardshipSource := "bgb.574.1.1.unjustified-hardship-entitles-tenant-to-object-and-demand-continuation"
abbrev immediateSource := "bgb.574.1.2.immediate-termination-ground-excludes-hardship-objection"
abbrev replacementSource := "bgb.574.2.1.no-reasonably-attainable-adequate-replacement-dwelling"
abbrev weighingSource := "bgb.574.3.1.landlord-weighing-limited-to-admissibly-stated-reasons"
abbrev hardshipProtectionSource := "bgb.574.4.1.adverse-departure-invalid"

abbrev durationSource := "bgb.574a.1.1.continuation-for-reasonable-duration"
abbrev changesSource := "bgb.574a.1.2.reasonable-terms-modified-where-existing-terms-intolerable"
abbrev judgmentSource := "bgb.574a.2.1.disagreement-resolved-by-judgment-on-continuation-duration-and-terms"
abbrev indefiniteSource := "bgb.574a.2.2.indefinite-judgment-for-uncertain-end-of-hardship"
abbrev continuationProtectionSource := "bgb.574a.3.1.adverse-departure-invalid"

abbrev textSource := "bgb.574b.1.1.tenant-objection-requires-text-form"
abbrev explanationSource := "bgb.574b.1.2.tenant-should-promptly-explain-upon-landlords-request"
abbrev deadlineSource := "bgb.574b.2.1.landlord-may-refuse-if-objection-late"
abbrev hearingSource := "bgb.574b.2.2.missing-timely-warning-allows-objection-at-first-hearing"
abbrev objectionProtectionSource := "bgb.574b.3.1.adverse-departure-invalid"

abbrev fixedFurtherSource := "bgb.574c.1.1.further-fixed-continuation-requires-material-change-or-failed-expectation"
abbrev indefiniteFurtherSource := "bgb.574c.2.1.objection-after-indefinite-court-continuation"
abbrev changesFurtherSource := "bgb.574c.2.2.material-change-returns-to-section-574-hardship"
abbrev trivialSource := "bgb.574c.2.2.trivial-changes-disregarded"
abbrev furtherProtectionSource := "bgb.574c.3.1.adverse-departure-invalid"

structure NoticeRef where
  lease : LeaseRef
  formed : Tick
  notice : String
  deriving Repr, BEq

def NoticeRef.of (t : Timing) : NoticeRef := ⟨t.lease.key,t.lease.formation.atTime,t.notice.made.name⟩

structure Context where
  timing : Timing
  legallyRelevantLandlordTermination : Evidence := .unknown
  importantGroundAuthorizesImmediateTermination : Evidence := .unknown
  deriving Repr

def Context.ref (c : Context) : NoticeRef := NoticeRef.of c.timing

def Context.scope (c : Context) (source : String) : Guard :=
  c.timing.byReceipt source fun _ => .all [
    c.timing.scope.withinForProvision .hardshipObjection,
    .check "Widerspruch bezieht sich auf die Kündigung des Wohnraumvermieters"
      (c.timing.notice.partyGivingNotice == c.timing.lease.key.landlord),
    fact source "Die Kündigung ist für die konkret geprüfte Fortsetzung des Wohnraummietverhältnisses rechtlich maßgeblich"
      c.legallyRelevantLandlordTermination]

def Context.immediateBar (c : Context) : Guard := .all [
  c.scope immediateSource,
  fact immediateSource "Gerade für diesen Vermieter liegt ein zur außerordentlichen fristlosen Kündigung berechtigender Grund vor"
    c.importantGroundAuthorizesImmediateTermination]

inductive AffectedRole where
  | tenant | family (confirmedFamilyStatus : Evidence) | household (confirmedHouseholdStatus : Evidence)
  | other | unknown | disputed
  deriving Repr

inductive HardshipFacts where
  | individual (description : String) (terminationWouldCauseHardship : Evidence)
  | replacementHousing (reasonableAdequateHousingNotAttainable : Evidence)
  | unknown | disputed
  deriving Repr

structure Hardship where
  ref : NoticeRef
  person : String
  relation : AffectedRole
  circumstances : HardshipFacts
  deriving Repr

def Hardship.applies (h : Hardship) (c : Context) (source : String) : Guard := .all [
  .check "Die konkret betroffene Person und ihre Härte sind derselben Kündigung zugeordnet"
    (h.ref == c.ref && !h.person.isEmpty),
  (match h.relation with
   | .tenant => .check "Die Härte trifft den Mieter selbst" (h.person == c.timing.lease.key.tenant)
   | .family e => fact source "Die betroffene Person gehört rechtlich zur Familie des Mieters" e
   | .household e => fact source "Die betroffene Person gehört rechtlich zum Haushalt des Mieters" e
   | .other => .bottom
   | .unknown => gap source "Rechtlich erfasste Beziehung zum Mieter"
   | .disputed => fact source "Erfasste Beziehung zum Mieter ist streitig" .disputed),
  match h.circumstances with
  | .individual label e => .all [.check "Konkrete persönliche Auswirkung der Beendigung ist bezeichnet" !label.isEmpty,
      fact source "Die Beendigung des Mietverhältnisses würde für diese Person eine Härte bedeuten" e]
  | .replacementHousing e => fact replacementSource "Angemessener Ersatzwohnraum ist zu zumutbaren Bedingungen nicht beschaffbar" e
  | .unknown => gap source "Belegte Auswirkungen der Beendigung für diese Person"
  | .disputed => fact source "Auswirkungen der Beendigung sind streitig" .disputed]

def Hardship.replacement (h : Hardship) (c : Context) : Guard := .all [
  c.scope replacementSource,
  match h.circumstances with
  | .replacementHousing _ => h.applies c replacementSource
  | .individual .. => .bottom
  | .unknown => gap replacementSource "Gesetzlich erfasster Mangel an Ersatzwohnraum"
  | .disputed => fact replacementSource "Ersatzwohnraum ist streitig" .disputed]

structure Weighing where
  ref : NoticeRef
  landlordGroundsConsidered : List Ground
  interestsWereLawfullyIncludedAndWeighed : Evidence := .unknown
  hardshipCannotBeJustifiedAfterWeighing : Evidence := .unknown
  deriving Repr

def Weighing.considersOnlyEligibleGrounds (w : Weighing) (c : Context) : Guard :=
  c.timing.byReceipt weighingSource fun access => .all [
    .check "Abwägung betrifft dieselbe Kündigung" (w.ref == c.ref),
    fact weighingSource "Alle berücksichtigten berechtigten Interessen sind der gesetzlichen Abwägung zugeordnet"
      w.interestsWereLawfullyIncludedAndWeighed,
    match access.tick? with
    | some when => .all (w.landlordGroundsConsidered.map fun k =>
        .any [k.stated c.timing,k.subsequentlyUsable c.timing when])
    | none => gap weighingSource "Maßgeblicher Kündigungszugang für nachträglich entstandene Gründe"]

structure Review where
  context : Context
  hardship : Hardship
  weighing : Weighing
  deriving Repr

def Review.mayDemand (r : Review) : Guard := .all [
  r.context.scope hardshipSource,.deny r.context.immediateBar,
  r.hardship.applies r.context hardshipSource,r.weighing.considersOnlyEligibleGrounds r.context,
  fact hardshipSource "Die konkrete Härte ist auch unter Berücksichtigung der berechtigten Vermieterinteressen nicht zu rechtfertigen"
    r.weighing.hardshipCannotBeJustifiedAfterWeighing]

inductive ObjectionPresentation where
  | text (form : Form.DeclarationFacts)
  | inCourtRecord (acceptedAsLegallySufficientForm : Evidence)
  | outside | unknown | disputed
  deriving Repr

structure Objection where
  ref : NoticeRef
  made : Occurrence
  submittedBy : String
  toLandlord : String
  access : Option Access
  reached : Observation
  presentation : ObjectionPresentation
  legallyObjectsToThisTermination : Evidence := .unknown
  deriving Repr

private def accessIssueTime (proof : Access) : Tick :=
  match proof with
  | .fromReceipt e => e.madeAt
  | .assessed e => e.stamp.madeAt

private def Objection.relates (o : Objection) (c : Context) : Guard :=
  .check "Widerspruchsakte, Mieter und Vermieter sind genau dieser Kündigung zugeordnet"
    (o.ref == c.ref && o.submittedBy == c.timing.lease.key.tenant && o.toLandlord == c.timing.lease.key.landlord)

def Objection.describes (o : Objection) (c : Context) (source : String) : Guard := .all [
  c.scope source,o.relates c,
  .check "Die bezeichnete Einwendung folgt auf die Abgabe der Kündigung"
    (!o.made.name.isEmpty && c.timing.notice.made.atTime ≤ o.made.atTime),
  o.made.observed c.timing.asOf "Der konkret zugeordnete Widerspruch ist erklärt" [source],
  fact source "Der Inhalt ist ein Widerspruch gerade gegen diese Vermieterkündigung" o.legallyObjectsToThisTermination]

def Objection.textForm (o : Objection) : Guard :=
  match o.presentation with
  | .text contents => Form.textForm {declarations := .single contents}
  | .outside | .inCourtRecord _ => .bottom
  | .unknown => gap textSource "Textform der Mietereinwendung ist festgestellt"
  | .disputed => fact textSource "Textform der Mietereinwendung ist streitig" .disputed

def Objection.withAccess (o : Objection) (c : Context) (source : String) (check : Moment → Guard) : Guard :=
  match o.reached,o.access with
  | .occurred when,some stamp =>
    let (legal, date) := Access.recorded o.access o.made.name o.toLandlord c.timing.asOf source
    .all [legal,match date,when.tick? with
      | some a,some b =>
        if a == b && accessIssueTime stamp == o.made.atTime then .all [o.describes c source,check when]
        else fact source "Abgabe- oder Empfangszeit des bezeichneten Widerspruchs widerspricht dem Zugangsbeleg" .disputed
      | _,_ => gap source "Abgabe und Zugang der genau bezeichneten Erklärung sind abgestimmt"]
  | .absent,none => fact source "Der bezeichnete Widerspruch ist dem Vermieter zugegangen" .no
  | .absent,some _ => fact source "Ausgeschlossener Zugang und gleichzeitiger Zugangsbeleg sind widersprüchlich" .disputed
  | .disputed,_ => fact source "Zugang des zugeordneten Widerspruchs ist streitig" .disputed
  | _,_ => gap source "Tatsächlicher Zugang des genau bezeichneten Widerspruchs"

def objectionLastDay (leaseLastDay : Date) : Date :=
  ((leaseLastDay.addDays 1).addMonthsClip (-(Month.Offset.ofNat 2))).addDays (-1)

private def beforeJudgment (atTime : Tick) (decision : Option Tick) : Guard :=
  match decision with
  | none => .top
  | some decided =>
    if atTime == decided then gap judgmentSource "Zeitliche Reihenfolge von Urteil und maßgeblichem Vorgang"
    else .check "Der maßgebliche Vorgang liegt vor dem Urteil" (atTime < decided)

def Objection.withinOrdinaryWindow (o : Objection) (c : Context) (decision : Option Tick := none) : Guard := .all [
  o.textForm,
  o.withAccess c deadlineSource fun reached => .all [
    c.timing.calendar.byDay (objectionLastDay c.timing.lastDay) reached deadlineSource,
    match reached.tick? with
    | some receipt => beforeJudgment receipt decision
    | none => gap judgmentSource "Zeitpunkt des Zugangs vor einem möglichen Urteil"]]

structure FirstHearing where
  ref : NoticeRef
  caseId : String
  first : Occurrence
  endedAt : Tick
  isLegallyFirstHearingInThisEvictionCase : Evidence := .unknown
  submittingDuringHearingIsEstablished : Evidence := .unknown
  deriving Repr

def FirstHearing.held (h : FirstHearing) (c : Context) : Guard := .all [
  .check "Der tatsächlich abgehaltene Termin ist dem Räumungsstreit aus genau dieser Kündigung zugeordnet"
    (h.ref == c.ref && !h.caseId.isEmpty && !h.first.name.isEmpty && h.first.atTime < h.endedAt),
  c.timing.byReceipt hearingSource fun reached =>
    match reached.tick? with
    | some receipt => .check "Der Termin folgt auf den Zugang dieser Kündigung" (receipt < h.first.atTime)
    | none => gap hearingSource "Belegter Kündigungszugang vor dem ersten Termin",
  h.first.observed c.timing.asOf "Erster Termin im Räumungsrechtsstreit hat stattgefunden" [hearingSource],
  fact hearingSource "Der Termin ist der rechtlich maßgebliche erste Termin des konkreten Räumungsrechtsstreits"
    h.isLegallyFirstHearingInThisEvictionCase]

structure Procedure where
  objection : Objection
  warnings : Record ObjectionWarning := {}
  firstHearing : Option FirstHearing := none
  deriving Repr

def Procedure.warningGivenTimely (p : Procedure) (c : Context) : Guard :=
  p.warnings.guard "Rechtzeitiger vollständiger Hinweis auf Möglichkeit, Form und Frist" [hearingSource] fun w =>
    let t := c.timing
    let forWarning := {t.scope with atTime := t.notice.made.atTime}
    w.timelyAndComplete t.notice forWarning t.asOf .yes

def Procedure.atFirstHearing (p : Procedure) (c : Context) (decision : Option Tick := none) : Guard := .all [
  .deny (p.warningGivenTimely c),
  match p.firstHearing with
  | some h => .all [h.held c,
      .any [
        .all [p.objection.textForm,
          p.objection.withAccess c hearingSource fun reached =>
            match reached.tick? with
            | some receipt => .all [
                .check "Die Textformerklärung ist bis zum Ende des ersten Termins zugegangen" (receipt < h.endedAt),
                beforeJudgment receipt decision]
            | none => gap hearingSource "Zugangszeit im Verhältnis zum ersten Termin"],
        .all [p.objection.describes c hearingSource,
          match p.objection.presentation with
          | .inCourtRecord legal =>
            fact hearingSource "Die in den Verfahrensakten belegte Erklärung wahrt die rechtlich erforderliche Form" legal
          | _ => p.objection.textForm,
          .check "Die Abgabe der konkreten Einwendung liegt innerhalb des ersten Termins"
            (h.first.atTime ≤ p.objection.made.atTime && p.objection.made.atTime < h.endedAt),
          fact hearingSource "Der Widerspruch ist gerade im Termin gegenüber dem Vermieter erklärt"
            h.submittingDuringHearingIsEstablished,
          beforeJudgment p.objection.made.atTime decision]]]
  | none => gap hearingSource "Nachgewiesener erster Termin des Räumungsrechtsstreits"]

def Procedure.timely (p : Procedure) (c : Context) (decision : Option Tick := none) : Guard :=
  .any [p.objection.withinOrdinaryWindow c decision,p.atFirstHearing c decision]

private def momentOfTick (atTime : Tick) : Moment :=
  ⟨PlainDate.ofDaysSinceUNIXEpoch (Day.Offset.ofNat (atTime / 86400)),
    ⟨atTime % 86400,Nat.mod_lt _ (by decide)⟩⟩

def Procedure.rejectionAvailable (p : Procedure) (c : Context) : Guard := .all [
    c.scope deadlineSource,p.objection.relates c,
    .deny (c.timing.calendar.byDay (objectionLastDay c.timing.lastDay) (momentOfTick c.timing.asOf) deadlineSource),
    .deny (p.objection.withinOrdinaryWindow c),
    .any [p.warningGivenTimely c,
      match p.firstHearing with
      | some h => .all [h.held c,
          .check "Der erste Räumungstermin ist bei der Prüfung beendet" (h.endedAt ≤ c.timing.asOf),
          .deny (p.atFirstHearing c)]
      | none => gap deadlineSource "Rechtzeitiger Hinweis oder Ablauf der besonderen Erklärungsmöglichkeit"]]

structure ExplanationRequest where
  ref : NoticeRef
  objection : String
  requested : Occurrence
  addressedByLandlordAndLegallyReceived : Evidence := .unknown
  deriving Repr

def ExplanationRequest.duty (q : ExplanationRequest) (o : Objection) (c : Context) : Guard := .all [
  o.describes c explanationSource,
  .check "Das Auskunftsverlangen betrifft gerade diesen Widerspruch des Mieters"
    (q.ref == c.ref && q.objection == o.made.name && o.made.atTime ≤ q.requested.atTime && !q.requested.name.isEmpty),
  q.requested.observed c.timing.asOf "Das konkret zugeordnete Auskunftsverlangen ist erklärt" [explanationSource],
  fact explanationSource "Der Vermieter hat die Auskunft verlangt und sein Verlangen ist dem Mieter wirksam zugegangen"
    q.addressedByLandlordAndLegallyReceived]

inductive ContinuationDuration where
  | limited (lastDay : Date) | indefinite | unknown | disputed
  deriving Repr

inductive ContinuationTerms where
  | unchanged
  | modified (specificTerms : String) (newTermsLegallyReasonable : Evidence)
  | unknown | disputed
  deriving Repr

structure Continuation where
  ref : NoticeRef
  requestedDuration : ContinuationDuration
  requestedTerms : ContinuationTerms
  durationReasonableConsideringAllFacts : Evidence := .unknown
  unchangedTermsIntolerableForLandlord : Evidence := .unknown
  deriving Repr

def Continuation.termsAllowed (d : Continuation) : Guard :=
  match d.requestedTerms with
  | .unchanged => .deny (fact changesSource "Fortsetzung zu unveränderten Bedingungen ist dem Vermieter unzumutbar"
      d.unchangedTermsIntolerableForLandlord)
  | .modified desc reasonable => .all [
      .check "Änderung der Vertragsbedingungen ist konkret bezeichnet" !desc.isEmpty,
      fact changesSource "Fortsetzung zu unveränderten Bedingungen ist dem Vermieter unzumutbar"
        d.unchangedTermsIntolerableForLandlord,
      fact changesSource "Die bezeichneten geänderten Bedingungen sind angemessen" reasonable]
  | .unknown => gap changesSource "Fortsetzung zu bisherigen oder angemessen geänderten Vertragsbedingungen"
  | .disputed => fact changesSource "Rechtlich angemessene Fortsetzungsbedingungen sind streitig" .disputed

def Continuation.demand (d : Continuation) (r : Review) (p : Procedure) (decision : Option Tick := none) : Guard := .all [
  r.mayDemand,p.timely r.context decision,
  .check "Fortsetzung wird für das mit genau dieser Kündigung angegriffene Mietverhältnis verlangt"
    (d.ref == r.context.ref),
  fact durationSource "Die konkret verlangte Fortsetzungsdauer ist unter Berücksichtigung aller Umstände angemessen"
    d.durationReasonableConsideringAllFacts,
  (match d.requestedDuration with
   | .limited last => .check "Verlangte Dauer reicht über den von der Kündigung bezeichneten Endtag hinaus"
       ((compare r.context.timing.lastDay last).isLT)
   | .indefinite => .top
   | .unknown => gap durationSource "Konkret verlangte Dauer der Fortsetzung"
   | .disputed => fact durationSource "Konkret verlangte Fortsetzungsdauer ist streitig" .disputed),
  d.termsAllowed]

structure Judgment where
  continuation : Continuation
  decided : Occurrence
  settlementNotReached : Evidence := .unknown
  determinesContinuationDurationAndConditions : Evidence := .unknown
  endOfHardshipUncertain : Evidence := .unknown
  deriving Repr

def Judgment.applies (j : Judgment) (r : Review) (p : Procedure) : Guard := .all [
  j.continuation.demand r p (some j.decided.atTime),
  beforeJudgment p.objection.made.atTime (some j.decided.atTime),
  .check "Das Gerichtsurteil legt die Fortsetzung in diesem konkreten Verfahren fest" !j.decided.name.isEmpty,
  j.decided.observed r.context.timing.asOf "Gerichtliche Entscheidung über Fortsetzung und Bedingungen ist ergangen" [judgmentSource],
  r.context.timing.byReceipt judgmentSource fun reached =>
    match reached.tick? with
    | some receipt => beforeJudgment receipt (some j.decided.atTime)
    | none => gap judgmentSource "Zeitliche Reihenfolge von Kündigungszugang und Urteil",
  fact judgmentSource "Eine Einigung über die Fortsetzung ist nicht zustande gekommen" j.settlementNotReached,
  fact judgmentSource "Das Urteil bestimmt Fortsetzung, Dauer und Bedingungen gerade dieser Miete"
    j.determinesContinuationDurationAndConditions,
  match j.continuation.requestedDuration with
  | .indefinite => fact indefiniteSource "Der Zeitpunkt des voraussichtlichen Wegfalls der Härte bleibt ungewiss" j.endOfHardshipUncertain
  | _ => .top]

inductive ContinuationOrigin where
  | agreement | judgment
  deriving Repr, BEq

structure PriorContinuation where
  original : NoticeRef
  instrument : Occurrence
  origin : ContinuationOrigin
  duration : ContinuationDuration
  legallyContinuedOnGrounds574Through574b : Evidence := .unknown
  deriving Repr

def PriorContinuation.bound (prior : PriorContinuation) (c : Context) (source : String) : Guard := .all [
  c.timing.lease.contract c.timing.scope.atTime source,
  .check "Die frühere Fortsetzung betrifft genau dieses Wohnraummietverhältnis"
    (prior.original.lease == c.ref.lease && prior.original.formed == c.ref.formed &&
      !prior.original.notice.isEmpty && !prior.instrument.name.isEmpty),
  prior.instrument.observed c.timing.asOf "Ein früherer Fortsetzungstitel ist nachgewiesen" [source],
  fact source "Mietverhältnis wurde seinerzeit wirksam nach §§ 574 bis 574b fortgesetzt"
    prior.legallyContinuedOnGrounds574Through574b]

structure ChangedCircumstances where
  original : NoticeRef
  instrument : String
  basis : String
  considered : Occurrence
  materiallyChangedCircumstances : Evidence := .unknown
  expectedDeterminingCircumstanceFailedToOccur : Evidence := .unknown
  minorChangesOnly : Evidence := .unknown
  deriving Repr

def ChangedCircumstances.bound (x : ChangedCircumstances) (prior : PriorContinuation)
    (c : Context) (source : String) : Guard := .all [
  prior.bound c source,
  .check "Änderung betrifft Umstände, die für diese frühere Fortsetzung maßgeblich waren"
    (x.original == prior.original && x.instrument == prior.instrument.name &&
      !x.basis.isEmpty && !x.considered.name.isEmpty && prior.instrument.atTime ≤ x.considered.atTime),
  x.considered.observed c.timing.asOf "Die maßgeblichen späteren Umstände sind geprüft" [source]]

def ChangedCircumstances.furtherFixed (x : ChangedCircumstances) (prior : PriorContinuation) (c : Context) : Guard := .all [
  x.bound prior c fixedFurtherSource,
  (match prior.duration with
   | .limited _ => .top
   | .indefinite => .bottom
   | .unknown => gap fixedFurtherSource "Befristete frühere Fortsetzung"
   | .disputed => fact fixedFurtherSource "Befristung der früheren Fortsetzung ist streitig" .disputed),
  .any [
    fact fixedFurtherSource "Eine wesentliche Änderung der maßgeblichen Umstände rechtfertigt weitere Fortsetzung"
      x.materiallyChangedCircumstances,
    fact fixedFurtherSource "Ein für die vereinbarte oder bestimmte Dauer maßgebliches erwartetes Ereignis ist ausgeblieben"
      x.expectedDeterminingCircumstanceFailedToOccur]]

def ChangedCircumstances.indefiniteBase (x : ChangedCircumstances) (prior : PriorContinuation) (c : Context) : Guard := .all [
  c.scope indefiniteFurtherSource,x.bound prior c indefiniteFurtherSource,
  .check "Der frühere Fortsetzungstitel ist ein Urteil und die Kündigung betrifft dieses fortgesetzte Mietverhältnis"
    (prior.origin == .judgment && prior.original.notice != c.ref.notice && prior.instrument.atTime < c.timing.notice.made.atTime),
  match prior.duration with
  | .indefinite => .top | .limited _ => .bottom
  | .unknown => gap indefiniteFurtherSource "Urteil mit Fortsetzung auf unbestimmte Zeit"
  | .disputed => fact indefiniteFurtherSource "Unbestimmte Dauer des Fortsetzungsurteils ist streitig" .disputed]

def ChangedCircumstances.indefinitePersists (x : ChangedCircumstances) (prior : PriorContinuation) (c : Context) : Guard :=
  .all [x.indefiniteBase prior c,.deny c.immediateBar,.deny (fact changesFurtherSource "Die für die unbefristete Fortsetzung maßgeblichen Umstände änderten sich wesentlich"
    x.materiallyChangedCircumstances)]

def ChangedCircumstances.mustReassessUnder574 (x : ChangedCircumstances) (prior : PriorContinuation) (c : Context) : Guard :=
  .all [x.indefiniteBase prior c,fact changesFurtherSource "Die maßgeblichen Umstände änderten sich wesentlich"
    x.materiallyChangedCircumstances]

def ChangedCircumstances.minorDoesNotAlter (x : ChangedCircumstances) (prior : PriorContinuation) (c : Context) : Guard :=
  .all [x.indefinitePersists prior c,fact trivialSource "Die festgestellten Änderungen sind rechtlich unerheblich" x.minorChangesOnly]

def protection (a : AdverseClause) (c : Context) (source : String) : Branch String :=
  emit ("hardship-adverse-" ++ source) [source] c.timing.lease.key.subject
    "Die vom konkret geprüften Härteschutz zum Nachteil des Mieters abweichende Vereinbarung ist unwirksam."
    (.all [c.timing.scope.withinForProvision .hardshipObjection,a.ineffective c.timing.lease c.timing.asOf source])


def Review.findings (r : Review) : List (Branch String) :=
  let subject := r.context.timing.lease.key.subject
  [emit "574-demand-continuation-after-balancing" [hardshipSource] subject
    "Der Mieter kann wegen der festgestellten Härte widersprechen und Fortsetzung verlangen." r.mayDemand,
   emit "574-immediate-ground-excludes-objection" [immediateSource] subject
    "Der Vermieter ist zur fristlosen Kündigung berechtigt. Damit ist dieses Widerspruchsrecht ausgeschlossen."
    r.context.immediateBar,
   emit "574-no-adequate-replacement-housing" [replacementSource] subject
    "Angemessener Ersatzwohnraum ist zu zumutbaren Bedingungen nicht beschaffbar."
    (r.hardship.replacement r.context),
   emit "574-relevant-grounds-only-in-balancing" [weighingSource] subject
    "Die Abwägung verwendet Vermietergründe aus dem Kündigungsschreiben oder zulässig nachträglich entstandene Gründe."
    (r.weighing.considersOnlyEligibleGrounds r.context)]

def Procedure.findings (p : Procedure) (c : Context) (explanation : Option ExplanationRequest := none) :
    List (Branch String) :=
  let subject := c.timing.lease.key.subject
  [emit "574b-text-objection" [textSource] subject
    "Der bezeichnete Widerspruch ist in Textform erklärt." (.all [p.objection.describes c textSource,p.objection.textForm]),
   emit "574b-late-objection-may-be-rejected" [deadlineSource] subject
    "Mangels rechtzeitig erklärten Widerspruchs kann der Vermieter die Fortsetzung ablehnen." (p.rejectionAvailable c),
   emit "574b-first-hearing-admits-objection" [hearingSource] subject
    "Mangels rechtzeitigen Hinweises ist der Widerspruch noch bis zum Ende des ersten Termins zulässig." (p.atFirstHearing c)] ++
  explanation.toList.map fun q => emit "574b-prompt-reasons-on-request" [explanationSource] subject
    "Nach Zugang dieses Verlangens soll der Mieter unverzüglich über die Gründe des Widerspruchs Auskunft erteilen."
    (q.duty p.objection c)

def Continuation.findings (d : Continuation) (r : Review) (p : Procedure) (judgment : Option Judgment := none) :
    List (Branch String) :=
  let subject := r.context.timing.lease.key.subject
  [emit "574a-reasonable-continuation-duration" [durationSource] subject
    "Die Fortsetzung kann für den nach allen Umständen angemessenen Zeitraum verlangt werden." (d.demand r p),
   emit "574a-continuation-on-reasonably-changed-terms" [changesSource] subject
    "Wegen der Unzumutbarkeit bisheriger Bedingungen kann die Fortsetzung zu den konkret angemessen geänderten Bedingungen verlangt werden."
    (.all [d.demand r p,match d.requestedTerms with | .modified .. => .top | _ => .bottom])] ++
  judgment.toList.flatMap fun j => [
    emit "574a-court-determines-continuation-on-disagreement" [judgmentSource] subject
      "Bei fehlender Einigung bestimmt das Urteil die Fortsetzung, deren Dauer und die Bedingungen." (j.applies r p),
    emit "574a-court-orders-indefinite-continuation" [indefiniteSource] subject
      "Bei ungewissem Wegfall der Härte kann das Gericht Fortsetzung auf unbestimmte Zeit bestimmen."
      (.all [j.applies r p,match j.continuation.requestedDuration with | .indefinite => .top | _ => .bottom])]

def ChangedCircumstances.findings (x : ChangedCircumstances) (prior : PriorContinuation)
    (c : Context) : List (Branch String) :=
  let subject := c.timing.lease.key.subject
  [emit "574c-further-after-limited-continuation" [fixedFurtherSource] subject
    "Die wesentliche Änderung oder das Ausbleiben des maßgeblichen Ereignisses trägt die weitere Fortsetzung."
    (x.furtherFixed prior c),
   emit "574c-indefinite-continuation-persists" [indefiniteFurtherSource] subject
    "Nach der erneuten Kündigung kann die unbefristete Fortsetzung beansprucht werden."
    (x.indefinitePersists prior c),
   emit "574c-material-change-needs-new-hardship-review" [changesFurtherSource] subject
    "Die wesentliche Änderung verweist für das weitere Fortsetzungsverlangen auf § 574 BGB."
    (x.mustReassessUnder574 prior c),
   emit "574c-minor-change-disregarded" [trivialSource] subject
    "Die festgestellte unerhebliche Änderung bleibt für die weitere unbefristete Fortsetzung außer Betracht."
    (x.minorDoesNotAlter prior c)]

namespace Examples

open LeaseObligationsAndRentReduction (LeaseContext)
open ResidentialNoticePeriods (Calendar)

private def moment (y : Year.Offset) (m : Month.Ordinal) (d : Day.Ordinal) (seconds : Fin 86400 := 0) : Moment :=
  ⟨PlainDate.ofYearMonthDayClip y m d,seconds⟩
private def tick (t : Moment) : Tick := t.tick?.getD 0
private def asOf := tick (moment 2031 5 5)
private def formed := tick (moment 2026 3 1)
private def key : LeaseRef := ⟨"Mietvertrag V84","Damm 18, Wohnung 14","Helga Geis","Mina Sato"⟩
private def lease : LeaseContext :=
  ⟨key,⟨"Vertrag V84",formed,.yes⟩,⟨formed,none,asOf,.yes⟩,asOf,.residential,.yes,.yes,.yes⟩
private def noticeSent := tick (moment 2030 10 1)
private def assertedEnd := (moment 2030 12 31).day
private def reached := moment 2030 10 4
private def calendar : Calendar := ⟨"Bremen",.yes,[],.originalDay .yes⟩
private def access (id recipient : String) (made received : Tick) : Access :=
  .assessed ⟨id,recipient,⟨made,received,.yes,.yes⟩,.yes⟩
private def context : Context :=
  let id := "Kündigung V84-K1"
  ⟨⟨⟨lease,tick reached,⟨none,.yes⟩,⟨none,.yes⟩,⟨none,.yes⟩,⟨none,.yes⟩⟩,
      ⟨key,formed,⟨id,noticeSent,.yes⟩,key.landlord,key.tenant,.yes,.yes,{}⟩,
      asOf,.occurred reached,some (access id key.tenant noticeSent (tick reached)),assertedEnd,calendar⟩,.yes,.no⟩
private def landlordGround : Ground :=
  ⟨⟨key,formed,context.ref.notice,"Bedarf E12"⟩,⟨"Eigennutzung konkretisiert",tick (moment 2030 9 8),.yes⟩,
    .personalNeed ⟨key.landlord,key.thing,.landlordHimself,.yes⟩,.inOriginalNotice .yes⟩
private def hardship : Hardship := ⟨context.ref,key.tenant,.tenant,.replacementHousing .yes⟩
private def reviewed : Review := ⟨context,hardship,⟨context.ref,[landlordGround],.yes,.yes⟩⟩
private def text : Form.DeclarationFacts := {
  readable := .yes, declarantNamed := .yes, declarationOnMedium := .yes,
  personallyAddressed := .yes, sufficientlyAccessibleRetention := .yes, unchangedReproduction := .yes}
private def withObjection (receipt : Moment) : Objection :=
  let id := "Widerspruch O91"
  let day := tick receipt
  ⟨context.ref,⟨id,day - 1,.yes⟩,key.tenant,key.landlord,some (access id key.landlord (day - 1) day),
    .occurred receipt,.text text,.yes⟩
private def regular : Procedure := ⟨withObjection (moment 2030 10 31 86399),⟨none,.yes⟩,none⟩
private def called : FirstHearing := ⟨context.ref,"Räumung V84-R8",
  ⟨"Erster Termin abgehalten",tick (moment 2031 2 10 32400),.yes⟩,tick (moment 2031 2 10 36000),.yes,.yes⟩
private def inCourt : Procedure :=
  let objection : Objection := ⟨context.ref,⟨"Im Termin protokollierter Widerspruch",tick (moment 2031 2 10 33000),.yes⟩,
    key.tenant,key.landlord,none,.unknown,.inCourtRecord .yes,.yes⟩
  ⟨objection,⟨none,.yes⟩,some called⟩
private def warning : ObjectionWarning :=
  let id := "Vollständiger Widerspruchshinweis Q3"
  let issued := tick (moment 2030 10 3)
  let received := tick (moment 2030 10 4)
  ⟨key,formed,context.ref.notice,⟨id,issued,.yes⟩,some (access id key.tenant issued received),
    .yes,.yes,.yes,.yes,some (tick (moment 2030 10 15)),.yes⟩
private def late : Procedure := ⟨withObjection (moment 2030 11 1),⟨some warning,.yes⟩,none⟩
private def beforeHearing : Procedure := ⟨withObjection (moment 2030 12 15),⟨none,.yes⟩,some called⟩
private def noObjection : Procedure := {late with objection := {late.objection with reached := .absent,access := none}}
private def objectionUnknown : Procedure := {noObjection with objection := {noObjection.objection with reached := .unknown}}
private def query : ExplanationRequest :=
  ⟨context.ref,regular.objection.made.name,⟨"Gründe nach Antrag des Vermieters erbeten",tick (moment 2030 11 4),.yes⟩,.yes⟩
private def extension : Continuation :=
  ⟨context.ref,.limited (moment 2031 6 30).day,.unchanged,.yes,.no⟩
private def changedTerms : Continuation := {extension with
  requestedTerms := .modified "Angepasste Miethöhe ab Fortsetzung" .yes
  unchangedTermsIntolerableForLandlord := .yes}
private def court : Judgment :=
  ⟨{extension with requestedDuration := .indefinite},⟨"Urteil zur Fortsetzung V84",tick (moment 2031 3 10),.yes⟩,.yes,.yes,.yes⟩
private def courtBeforeObjection : Judgment := {court with decided := {court.decided with atTime := tick (moment 2030 10 20)}}
private def prior : PriorContinuation :=
  ⟨{context.ref with notice := "Vorausgegangene Kündigung V83"},
    ⟨"Vergleich über Fortsetzung V83",tick (moment 2029 12 5),.yes⟩,.agreement,.limited (moment 2030 12 31).day,.yes⟩
private def previousJudgment : PriorContinuation :=
  {prior with origin := .judgment,duration := .indefinite}
private def change : ChangedCircumstances :=
  ⟨prior.original,prior.instrument.name,"Damals erwartete Aufnahme in die andere Wohnung",
    ⟨"Neue Ersatzwohnungsakte geprüft",tick (moment 2030 12 12),.yes⟩,.no,.yes,.yes⟩
private def adverse : AdverseClause :=
  ⟨key,formed,⟨"Ausschluss Härteschutz V84",formed,.yes⟩,.yes,.yes⟩

set_option maxHeartbeats 26000000
set_option maxRecDepth 16000

theorem hardship_and_permissible_landlord_reasons_control_balancing :
    let barred := {reviewed with context := {context with importantGroundAuthorizesImmediateTermination := .yes}}
    let lateGround : Occurrence := ⟨"Früherer Grund erst nach Zugang eingeführt",tick (moment 2030 11 15),.yes⟩
    let impermissible := {landlordGround with disclosure := .sinceArising lateGround .yes}
    reviewed.mayDemand.established ∧ (hardship.replacement context).established ∧ barred.mayDemand.established false ∧
    ({reviewed with weighing := {reviewed.weighing with landlordGroundsConsidered := [impermissible]}}.mayDemand).established false := by decide

theorem ordinary_deadline_and_first_hearing_route_depend_on_timely_warning :
    objectionLastDay assertedEnd = (moment 2030 10 31).day ∧
    (regular.timely context).established ∧ (late.rejectionAvailable context).established ∧
    (inCourt.atFirstHearing context).established ∧
    ({inCourt with warnings := ⟨some warning,.yes⟩}.atFirstHearing context).established false ∧
    (beforeHearing.timely context).established ∧ (beforeHearing.rejectionAvailable context).established false ∧
    (noObjection.rejectionAvailable context).established ∧
    (objectionUnknown.rejectionAvailable context).established = false ∧
    (objectionUnknown.rejectionAvailable context).established false = false ∧
    (query.duty regular.objection context).established := by decide

theorem continuation_changes_terms_only_if_necessary_and_judgment_requires_no_agreement :
    (extension.demand reviewed regular).established ∧
    (changedTerms.demand reviewed regular).established ∧
    ({extension with unchangedTermsIntolerableForLandlord := .yes}.demand reviewed regular).established false ∧
    (court.applies reviewed regular).established ∧
    (courtBeforeObjection.applies reviewed regular).established false ∧
    ({court with decided := {court.decided with atTime := tick (moment 2030 10 2)}}.applies reviewed regular).established false ∧
    ({court with settlementNotReached := .no}.applies reviewed regular).established false ∧
    ({court with endOfHardshipUncertain := .no}.applies reviewed regular).established false := by decide

theorem further_continuation_differs_for_previous_fixed_or_indefinite_title :
    (change.furtherFixed prior context).established ∧
    ({change with expectedDeterminingCircumstanceFailedToOccur := .no}.furtherFixed prior context).established false ∧
    (change.minorDoesNotAlter previousJudgment context).established ∧
    ({change with materiallyChangedCircumstances := .yes}.mustReassessUnder574 previousJudgment context).established := by decide

private def demo (id text : String) (results : List (Branch String)) : PackageCase :=
  ⟨"RHS-" ++ id,text,results,some asOf,[],[]⟩

def cases : List PackageCase := [
  demo "574-ERSATZWOHNRAUM-FEHLT" "Angemessener Ersatzwohnraum ist trotz der maßgeblichen Umstände nicht zu beschaffen. Die rechtliche Abwägung fällt zugunsten der Mieterin aus."
    (reviewed.findings ++ [protection adverse context hardshipProtectionSource]),
  demo "574-FRISTLOSES-KUENDIGUNGSRECHT" "Die Kündigung hat einen festgestellten Grund, der den Vermieter zur fristlosen Kündigung berechtigt."
    ({reviewed with context := {context with importantGroundAuthorizesImmediateTermination := .yes}}.findings),
  demo "574A-ANGEMESSENE-FORTSETZUNG" "Die Mieterin verlangt nach rechtzeitigem Widerspruch Fortsetzung für den angemessenen Zeitraum."
    (extension.findings reviewed regular none ++ [protection adverse context continuationProtectionSource]),
  demo "574A-GEAENDERTE-BEDINGUNGEN" "Für den Vermieter sind die bisherigen Bedingungen unzumutbar. Die konkret geänderten Bedingungen sind angemessen."
    (changedTerms.findings reviewed regular),
  demo "574A-UNBEFRISTETES-URTEIL" "Die Parteien erzielen keine Einigung. Das Gericht bestimmt bei ungewissem Ende der Härte die unbefristete Fortsetzung."
    (court.continuation.findings reviewed regular (some court)),
  demo "574A-URTEIL-VOR-WIDERSPRUCH" "Das als Fortsetzungsurteil vorgelegte Urteil datiert vor dem Zugang des dazu angegebenen Widerspruchs."
    (courtBeforeObjection.continuation.findings reviewed regular (some courtBeforeObjection)),
  demo "574B-TEXTFORM-UND-AUSKUNFT" "Der Widerspruch ist in Textform und noch am letzten Tag zugegangen. Der Vermieter verlangt Auskunft über seine Gründe."
    (regular.findings context (some query) ++ [protection adverse context objectionProtectionSource]),
  demo "574B-VERSPAETET-NACH-HINWEIS" "Trotz des rechtzeitigen Hinweises geht der Widerspruch erst nach Fristablauf zu."
    (late.findings context),
  demo "574B-ERSTER-TERMIN-OHNE-HINWEIS" "Ein rechtzeitiger Hinweis ist ausgeschlossen. Die Mieterin widerspricht im ersten Räumungstermin in rechtlich ausreichender Form."
    (inCourt.findings context),
  demo "574B-TEXTFORM-NACH-FRIST-VOR-TERMIN" "Ohne rechtzeitigen Hinweis geht der Widerspruch in Textform nach Ablauf der regulären Frist und vor dem belegten ersten Räumungstermin zu."
    (beforeHearing.findings context),
  demo "574B-HINWEIS-UND-KEIN-WIDERSPRUCH" "Der Hinweis war rechtzeitig und vollständig. Nach Ablauf der Frist ist das Ausbleiben des Widerspruchs ausdrücklich belegt."
    (noObjection.findings context),
  demo "574B-HINWEIS-UND-UNGEKLAERTER-ZUGANG" "Der Hinweis war rechtzeitig und vollständig. Die Akte lässt den Zugang des Widerspruchs offen."
    (objectionUnknown.findings context),
  demo "574C-ERWARTETES-EREIGNIS-AUSGEBLIEBEN" "Der frühere Vergleich setzte die Miete auf bestimmte Zeit fort. Das für die Dauer ausschlaggebende Ereignis ist ausgeblieben."
    (change.findings prior context ++ [protection adverse context furtherProtectionSource]),
  demo "574C-UNERHEBLICHE-AENDERUNG" "Die Fortsetzung war im Urteil unbefristet bestimmt. Die danach festgestellte Änderung ist unerheblich."
    (change.findings previousJudgment context),
  demo "574C-WESENTLICHE-AENDERUNG" "Die für das frühere unbefristete Urteil bestimmenden Umstände ändern sich wesentlich."
    ({change with materiallyChangedCircumstances := .yes,minorChangesOnly := .no}.findings previousJudgment context)]

end Examples

def package : Package :=
  ⟨"residential-hardship","Härtewiderspruch und Fortsetzung des Wohnraummietverhältnisses (§§ 574–574c BGB)",Examples.cases⟩

end GermanLegalLean.BGB.ResidentialHardship
