import GermanLegalLean.Statutes.BGB.LeaseEnforcementAndDuration
import GermanLegalLean.Statutes.BGB.LeaseUseExpensesAndThirdParty
import GermanLegalLean.Statutes.BGB.SetOff

namespace GermanLegalLean.BGB.LeaseExtraordinaryTermination

open LeaseObligationsAndRentReduction (LeaseRef LeaseContext DefectRef)
open LeaseEnforcementAndDuration (LeaseParty)
open LeaseDefectRemediesAndNotice (ClauseRelianceReview TenantKnowledgeReview)
open LeaseUseExpensesAndThirdParty (ActualThirdUse PermitDossier)
open PerformanceBreach (Occurrence Record)
open Obligations (Datum)

abbrev immediateSource := "bgb.543.1.1.party-may-terminate-immediately-for-important-ground"
abbrev weighingSource := "bgb.543.1.2.unreasonableness-after-circumstances-fault-and-balancing"
abbrev exampleGroundSource := "bgb.543.2.1.statutorily-specified-important-grounds"
abbrev notGrantedSource := "bgb.543.2.1.1.agreed-use-not-granted-on-time"
abbrev withdrawnSource := "bgb.543.2.1.1.agreed-use-later-withdrawn"
abbrev hazardSource := "bgb.543.2.1.2.serious-hazard-due-to-tenants-neglect"
abbrev thirdUseSource := "bgb.543.2.1.2.serious-rights-violation-due-to-unauthorised-transfer"
abbrev arrearsTwoSource := "bgb.543.2.1.3.a.arrears-on-two-consecutive-due-dates"
abbrev arrearsSpanSource := "bgb.543.2.1.3.b.at-least-two-months-rent-across-more-than-two-dates"
abbrev prepaidSource := "bgb.543.2.2.prior-satisfaction-precludes-termination-for-arrears"
abbrev setOffSource := "bgb.543.2.3.prompt-setoff-neutralises-termination-for-arrears"
abbrev deadlineSource := "bgb.543.3.1.unsuccessful-reasonable-cure-period"
abbrev warningSource := "bgb.543.3.1.unsuccessful-warning"
abbrev futileSource := "bgb.543.3.2.1.cure-or-warning-obviously-futile"
abbrev interestsSource := "bgb.543.3.2.2.special-circumstances-justify-immediate-termination"
abbrev rentExceptionSource := "bgb.543.3.2.3.no-prior-cure-requirement-for-qualifying-arrears"
abbrev knowledgeSource := "bgb.543.4.1.corresponding-application-of-536b"
abbrev concealmentSource := "bgb.543.4.1.corresponding-application-of-536d"
abbrev proofOfUseSource := "bgb.543.4.2.landlord-must-prove-timely-grant-of-use-if-disputed"
abbrev proofOfCureSource := "bgb.543.4.2.landlord-must-prove-timely-cure-if-disputed"

private def fact (src label : String) (e : Evidence) : Guard := .fact label e [src]
private def gap (src label : String) : Guard := fact src label .unknown
private def emit (id : String) (sources : List String) (subject outcome : String) (guard : Guard)
    (effect : Option Tick := none) : Branch String :=
  ⟨"543-" ++ id,sources,subject,outcome,guard,if guard.established then effect else none⟩

structure GroundRef where
  lease : LeaseRef
  leaseFormedAt : Tick
  id : String
  extent : String
  decisionAt : Tick
  deriving BEq, Repr

def GroundRef.applies (r : GroundRef) (l : LeaseContext) (time : Tick) (src : String) : Guard := .all [
  l.contract time src,
  .check "Kündigungsgrund ist diesem Mietvertrag, dem Vertragsschluss und dem konkret bezeichneten Umfang zugeordnet"
    (r.lease == l.key && r.leaseFormedAt == l.formation.atTime && r.decisionAt ≤ time &&
      !r.id.isEmpty && !r.extent.isEmpty)]

def otherParty : LeaseParty → LeaseParty
  | .landlord => .tenant
  | .tenant => .landlord

structure TerminationContext where
  lease : LeaseContext
  reason : GroundRef
  party : LeaseParty
  decisionAt : Tick
  asOf : Tick
  leaseLegallyTerminableAtDecision : Evidence := .unknown
  deriving Repr

def TerminationContext.inScope (c : TerminationContext) (src : String) : Guard := .all [
  c.reason.applies c.lease c.decisionAt src,
  .check "Prüfung des wichtigen Grunds ist auf den konkreten Erklärungszeitpunkt bezogen und liegt in der bezeichneten Fallakte"
    (c.reason.decisionAt == c.decisionAt && c.decisionAt ≤ c.asOf && c.asOf ≤ c.lease.asOf),
  fact src "Dieses Mietverhältnis besteht am maßgeblichen Erklärungszeitpunkt und unterliegt hier dem gesetzlichen Kündigungsrecht"
    c.leaseLegallyTerminableAtDecision]

def TerminationContext.subject (c : TerminationContext) : String :=
  c.lease.key.subject ++ " · " ++ c.party.identify c.lease ++ " · " ++ c.reason.extent

structure GeneralCause where
  ref : GroundRef
  affectedParty : LeaseParty
  arose : Occurrence
  faultAndOtherRelevantCircumstancesConsidered : Evidence := .unknown
  respectiveInterestsWeighed : Evidence := .unknown
  cannotReasonablyContinueUntilOrdinaryEnd : Evidence := .unknown
  isContractualBreach : Evidence := .unknown
  deriving Repr

def GeneralCause.qualifies (g : GeneralCause) (c : TerminationContext) : Guard := .all [
  c.inScope weighingSource,
  .check "Grund, betroffene kündigende Partei und maßgebliche Zeit der Interessenabwägung sind demselben Fall zugeordnet"
    (g.ref == c.reason && g.affectedParty == c.party && !g.arose.name.isEmpty &&
      c.lease.formation.atTime ≤ g.arose.atTime),
  g.arose.observed c.decisionAt "Der konkret bezeichnete Anlass liegt vor" [weighingSource],
  fact weighingSource "Verschulden beider Vertragsparteien und alle weiteren relevanten Einzelfallumstände wurden rechtlich berücksichtigt"
    g.faultAndOtherRelevantCircumstancesConsidered,
  fact weighingSource "Die Interessen der betroffenen Vertragsparteien wurden im konkreten Fall abgewogen" g.respectiveInterestsWeighed,
  fact weighingSource "Fortsetzung gerade dieses Mietverhältnisses bis zum Ablauf der Kündigungsfrist oder zur sonstigen Beendigung ist unzumutbar"
    g.cannotReasonablyContinueUntilOrdinaryEnd]

inductive UseInterference where
  | neverGrantedInTime (statutoryDue : Datum Tick) (dueTimeLegallyDetermined : Evidence)
  | laterTaken (priorHandover : Occurrence) (theyCouldThenExerciseAgreedUse : Evidence)
  deriving Repr

structure UseLoss where
  ref : GroundRef
  situation : UseInterference
  loss : Occurrence
  allOrPartOfAgreedUseActuallyMissing : Evidence := .unknown
  remainsQualifiedAtNotice : Evidence := .unknown
  analogousDefect : Option DefectRef := none
  handoverPrecededLossAtSameTick : Evidence := .unknown
  deriving Repr

def UseLoss.source (g : UseLoss) : String := match g.situation with
  | .neverGrantedInTime .. => notGrantedSource
  | .laterTaken .. => withdrawnSource

def UseLoss.qualifies (g : UseLoss) (c : TerminationContext) : Guard :=
  let src := g.source
  .all [c.inScope src,
    .check "Entgangener Gebrauch betrifft den konkreten Mietvertrag und das Kündigungsrecht des Mieters"
      (g.ref == c.reason && c.party == .tenant && !g.loss.name.isEmpty && c.lease.formation.atTime ≤ g.loss.atTime),
    g.loss.observed c.decisionAt "Ausbleiben oder Entzug des konkret geschuldeten Gebrauchs" [src],
    fact src "Der konkret rechtsgeschäftlich geschuldete Gebrauch ist im bezeichneten ganzen oder teilweisen Umfang entgangen"
      g.allOrPartOfAgreedUseActuallyMissing,
    fact src "Die konkret eingeordnete Störung trägt nach ihrem zeitlichen und sachlichen Fortbestand den Kündigungsgrund bei Erklärung"
      g.remainsQualifiedAtNotice,
    match g.situation with
    | .neverGrantedInTime due verified => .all [
      fact src "Rechtlich maßgeblicher Zeitpunkt für die Gewährung dieses Gebrauchs ist bestimmt" verified,
      due.checked "Rechtlich bestimmter Zeitpunkt der geschuldeten Gebrauchsgewährung" [src] fun t =>
        .check "Der schuldrechtlich bestimmte Gewährungszeitpunkt ist bei ausgebliebenem Gebrauch bereits erreicht"
          (c.lease.formation.atTime ≤ t && t ≤ g.loss.atTime)]
    | .laterTaken grant effective => .all [
      .check "Tatsächliche Gewährung desselben Gebrauchs ist nach Vertragsschluss und mit eigenem Ereignis bezeichnet"
        (c.lease.formation.atTime ≤ grant.atTime && !grant.name.isEmpty && grant.name != g.loss.name),
      AssignmentDebtorProtection.precedes grant.atTime g.loss.atTime g.handoverPrecededLossAtSameTick
        "Gewährung des konkret geschuldeten Gebrauchs ist vor seinem Entzug erfolgt" src,
      grant.observed g.loss.atTime "Frühere tatsächliche Gewährung des später entzogenen Gebrauchs" [src],
      fact src "Die zuvor konkret gewährte Nutzung war gerade der vertraglich geschuldete und später entzogene Gebrauch"
        effective]]

structure CareFailure where
  ref : GroundRef
  conduct : Occurrence
  tenantOwedCareAndNeglectedIt : Evidence := .unknown
  therebySeriouslyEndangeredThisThing : Evidence := .unknown
  infringesLandlordRightsSubstantially : Evidence := .unknown
  remainsQualifiedAtNotice : Evidence := .unknown
  deriving Repr

def CareFailure.qualifies (g : CareFailure) (c : TerminationContext) : Guard := .all [
  c.inScope hazardSource,c.lease.during g.conduct.atTime hazardSource,
  .check "Gefährdung derselben Mietsache wird gegen den Mieter vom Kündigungsberechtigten beurteilt"
    (g.ref == c.reason && c.party == .landlord && !g.conduct.name.isEmpty),
  g.conduct.observed c.decisionAt "Konkretes Verhalten, aus dem die Gefährdung hervorging" [hazardSource],
  fact hazardSource "Der Mieter hat die konkret geschuldete Sorgfalt gegenüber dieser Mietsache vernachlässigt"
    g.tenantOwedCareAndNeglectedIt,
  fact hazardSource "Gerade diese Vernachlässigung gefährdet die Mietsache rechtlich erheblich" g.therebySeriouslyEndangeredThisThing,
  fact hazardSource "Der Mieter verletzt dadurch die Rechte des Vermieters in erheblichem Maße"
    g.infringesLandlordRightsSubstantially,
  fact hazardSource "Der konkret beurteilte wichtige Grund trägt unter Berücksichtigung späterer Ereignisse noch am Kündigungszeitpunkt"
    g.remainsQualifiedAtNotice]

structure UnauthorisedUse where
  ref : GroundRef
  received : ActualThirdUse
  permits : PermitDossier
  infringingUse : Occurrence
  noSeparateLegalGroundForThisTransfer : Evidence := .unknown
  infringesLandlordRightsSubstantially : Evidence := .unknown
  remainsQualifiedAtNotice : Evidence := .unknown
  deriving Repr

def UnauthorisedUse.qualifies (r : UnauthorisedUse) (c : TerminationContext) : Guard := .all [
  c.inScope thirdUseSource,
  .check "Drittüberlassung und Nutzung betreffen denselben wichtigen Kündigungsgrund für den Vermieter"
    (r.ref == c.reason && c.party == .landlord && !r.infringingUse.name.isEmpty &&
      r.received.plan.ref.grantedExtent == r.ref.extent),
  r.infringingUse.observed c.decisionAt "Tatsächliche Nutzung durch den Dritten in dem bezeichneten Umfang" [thirdUseSource],
  r.received.inEffect c.lease r.infringingUse.atTime,
  .deny (r.permits.permission r.received.plan c.lease r.infringingUse.atTime),
  fact thirdUseSource "Für diese Überlassung ist auch keine sonstige gesetzliche oder vertragliche Befugnis festgestellt"
    r.noSeparateLegalGroundForThisTransfer,
  fact thirdUseSource "Gerade diese unbefugte Überlassung verletzt Vermieterrechte in erheblichem Maße"
    r.infringesLandlordRightsSubstantially,
  fact thirdUseSource "Der beurteilte wichtige Grund durch die Drittüberlassung trägt am Kündigungszeitpunkt noch"
    r.remainsQualifiedAtNotice]

inductive RentDefaultFinding where
  | assessed (defaultInTheOutstandingAmount : Evidence)
  | fromGeneralDefault (calculation : PerformanceBreach.Facts) (sameScopeOfRent : Evidence)
  deriving Repr

structure RentPeriod where
  ref : GroundRef
  claim : String
  scheduleIndex : Nat
  wasDueAt : Tick
  assessedAt : Tick
  overdueBalance : Datum Nat := .unknown
  unit : String
  verifiedRentAmountAfterDeductions : Evidence := .unknown
  wholePaymentStillInDefault : Evidence := .unknown
  defaultFinding : RentDefaultFinding := .assessed .unknown
  deriving Repr

def RentPeriod.inDocket (p : RentPeriod) (c : TerminationContext) (asOf : Tick) (unit src : String) : Guard :=
  .all [c.inScope src,
    .check "Mietzinsforderung, rechtlich einschlägiger Zahlungstermin, Betragseinheit und Rückstandsstichtag sind derselben Akte zugeordnet"
      (p.ref == c.reason && c.party == .landlord && !p.claim.isEmpty && p.scheduleIndex > 0 &&
        c.lease.formation.atTime ≤ p.wasDueAt && p.wasDueAt ≤ asOf && asOf ≤ c.decisionAt &&
        p.assessedAt == asOf && !p.unit.isEmpty && p.unit == unit)]

def RentPeriod.overdue (p : RentPeriod) (c : TerminationContext) (asOf : Tick) (unit src : String) : Guard := .all [
  p.inDocket c asOf unit src,
  fact src "Nach Minderungen, Anrechnungen und Befriedigungen ist der Betrag für diese Mietzinsforderung rechtlich bestimmt"
    p.verifiedRentAmountAfterDeductions,
  p.overdueBalance.checked "Konkreter Rückstand aus dieser Mietzinsforderung" [src] fun amount =>
    .check "Der rechtlich bestimmte Restbetrag ist positiv" (amount > 0),
  match p.defaultFinding with
  | .assessed verified => fact src "Mieter ist mit dieser Mietzinsforderung im bezeichneten Umfang im Verzug" verified
  | .fromGeneralDefault f same => .all [
    .check "Die Auswertung nach § 286 betrifft denselben Mietzins, Parteien und Fälligkeitszeitpunkt"
      (f.obligation == p.claim && f.creditor == c.lease.key.landlord && f.debtor == c.lease.key.tenant &&
        f.due.fromTime == some p.wasDueAt && p.assessedAt ≤ f.asOf && f.asOf ≤ c.asOf),
    fact src "Verzugsfeststellung gemäß § 286 betrifft gerade den bezeichneten offenen Betrag" same,
    .any (PerformanceBreach.triggers.map (f.defaultBy · asOf))]]

inductive TwoDateThreshold where
  | assessed (combinedPartNotImmaterial : Evidence)
  | residential (oneMonth : Datum Nat) (strictThresholdAppliesHere : Evidence)
  | unknown | disputed
  deriving Repr

structure ConsecutiveArrears where
  observed : Tick
  earlier : RentPeriod
  later : RentPeriod
  amountUnit : String
  legallyConsecutiveDatesOnThisSchedule : Evidence := .unknown
  threshold : TwoDateThreshold := .unknown
  stillQualifiesForTermination : Evidence := .unknown
  deriving Repr

def ConsecutiveArrears.significantPart (a : ConsecutiveArrears) : Guard :=
  match a.threshold with
  | .assessed significant => fact arrearsTwoSource "Der Rückstand aus genau beiden Zahlungsterminen überschreitet in der Fallbeurteilung die Erheblichkeitsschwelle" significant
  | .residential monthly statutory => .all [
    fact arrearsTwoSource "Für diesen Mietvertrag greift der rechtlich geprüfte Schwellenwert über einer Monatsmiete nach § 569 Absatz 3 Nummer 1"
      statutory,
    monthly.checked "Maßgebliche Monatsmiete für die Schwellenprüfung, in derselben Einheit wie der Rückstand" [arrearsTwoSource] fun one =>
      .all [.check "Der rechtlich bestimmte Monatsbetrag ist positiv" (0 < one),
        a.earlier.overdueBalance.checked "Früherer Rückstand ist beziffert" [arrearsTwoSource] fun first =>
          a.later.overdueBalance.checked "Späterer Rückstand ist beziffert" [arrearsTwoSource] fun second =>
            .check "Die Summe des Rückstands übersteigt eine Monatsmiete" (one < first + second)]]
  | .unknown => gap arrearsTwoSource "Rechtlich einschlägige Erheblichkeitsschwelle für Teilrückstand aus zwei aufeinander folgenden Zahlungsterminen"
  | .disputed => fact arrearsTwoSource "Der Bewertungsmaßstab für den Teilrückstand ist streitig" .disputed

def ConsecutiveArrears.qualifies (a : ConsecutiveArrears) (c : TerminationContext) : Guard := .all [
  a.earlier.overdue c a.observed a.amountUnit arrearsTwoSource,a.later.overdue c a.observed a.amountUnit arrearsTwoSource,
  .check "Zwei verschiedene Mietforderungen haben aufeinander folgende gesetzlich eingeordnete Zahlungstermine"
    (a.earlier.claim != a.later.claim && a.earlier.wasDueAt < a.later.wasDueAt && a.earlier.scheduleIndex + 1 == a.later.scheduleIndex),
  fact arrearsTwoSource "Folge dieser beiden für die Mietverpflichtung maßgeblichen Zahlungstermine ist rechtlich festgestellt"
    a.legallyConsecutiveDatesOnThisSchedule,
  .any [.all [fact arrearsTwoSource "Am ersten Zahlungstermin ist die ganze Zahlung rückständig" a.earlier.wholePaymentStillInDefault,
    fact arrearsTwoSource "Am zweiten Zahlungstermin ist die ganze Zahlung rückständig" a.later.wholePaymentStillInDefault],a.significantPart],
  fact arrearsTwoSource "Der konkret festgestellte Verzug trägt, vorbehaltlich vollständiger Befriedigung, den Grund bei der Kündigung"
    a.stillQualifiesForTermination]

structure ArrearsOverSpan where
  observed : Tick
  first : RentPeriod
  between : List RentPeriod := []
  last : RentPeriod
  amountUnit : String
  basisOfOneMonthlyRent : Datum Nat := .unknown
  legallyComparativeMonthlyRent : Evidence := .unknown
  intervalMatchesActualDueSchedule : Evidence := .unknown
  closesAllAmountsWithinThisSpan : Evidence := .unknown
  noRepeatedMonetaryPortion : Evidence := .unknown
  stillQualifiesForTermination : Evidence := .unknown
  deriving Repr

def ArrearsOverSpan.entries (a : ArrearsOverSpan) : List RentPeriod := a.first :: a.between ++ [a.last]

def ArrearsOverSpan.knownSum (a : ArrearsOverSpan) (c : TerminationContext) : Nat :=
  (a.entries.filterMap fun p =>
    if (p.overdue c a.observed a.amountUnit arrearsSpanSource).established then p.overdueBalance.value? else none).sum

def ArrearsOverSpan.exhausted (a : ArrearsOverSpan) (c : TerminationContext) : Bool :=
  a.closesAllAmountsWithinThisSpan == .yes && a.entries.all fun p =>
    let g := p.overdue c a.observed a.amountUnit arrearsSpanSource
    g.established false || (g.established && p.overdueBalance.value?.isSome)

def ArrearsOverSpan.qualifies (a : ArrearsOverSpan) (c : TerminationContext) : Guard :=
  let source := arrearsSpanSource
  let claims := a.entries.map (·.claim)
  let indices := a.entries.map (·.scheduleIndex)
  let dueTimes := a.entries.map (·.wasDueAt)
  .all ([a.first.overdue c a.observed a.amountUnit source,a.last.overdue c a.observed a.amountUnit source,
    .check "Der Rückstandszeitraum erstreckt sich vom ersten bis zum letzten Termin über mehr als zwei Zahlungstermine"
      (a.first.scheduleIndex + 1 < a.last.scheduleIndex && a.first.wasDueAt < a.last.wasDueAt),
    fact source "Rechtliche Zuordnung der dazwischen liegenden Zahlungstermine ist aus dem konkreten Mietzahlungsplan belegt" a.intervalMatchesActualDueSchedule,
    (if claims.eraseDups.length == claims.length && indices.eraseDups.length == indices.length && dueTimes.eraseDups.length == dueTimes.length then .top
     else fact source "Mindestens eine Forderung oder derselbe Zahlungstermin wurde mehrfach als Rückstand erfasst" .disputed),
    fact source "Geldbeträge verschiedener Zahlungstermine werden in dieser Rechnung überschneidungsfrei erfasst" a.noRepeatedMonetaryPortion,
    fact source "Eine Monatsmiete als gesetzliche Vergleichsgröße ist für diesen Mietvertrag in derselben Einheit rechtlich bestimmt"
      a.legallyComparativeMonthlyRent,
    a.basisOfOneMonthlyRent.checked "Belegte Monatsmiete als Vergleichsgröße" [source] fun month =>
      .all [.check "Monatsmiete als Vergleichsgröße ist positiv" (0 < month),
        if 2 * month ≤ a.knownSum c then .top
        else if a.exhausted c then .check "Der vollständig bekannte Rückstand erreicht zwei Monatsmieten" false
        else gap source "Weitere rechtlich festgestellte Rückstandsanteile können den Betrag von zwei Monatsmieten erreichen"],
    fact source "Der konkret festgestellte Verzug trägt, vorbehaltlich vollständiger Befriedigung, den Grund bei der Kündigung"
      a.stillQualifiesForTermination] ++
    a.between.map fun p => .all [p.inDocket c a.observed a.amountUnit source,
      .check "Erfasster mittlerer Zahlungstermin liegt innerhalb des rechtlich bezeichneten Zeitraums"
        (a.first.scheduleIndex < p.scheduleIndex && p.scheduleIndex < a.last.scheduleIndex &&
          a.first.wasDueAt < p.wasDueAt && p.wasDueAt < a.last.wasDueAt)])

inductive Cause where
  | general (finding : GeneralCause)
  | lossOfUse (finding : UseLoss)
  | lackOfCare (finding : CareFailure)
  | unauthorisedUse (finding : UnauthorisedUse)
  | consecutiveArrears (finding : ConsecutiveArrears)
  | arrearsOverSpan (finding : ArrearsOverSpan)
  deriving Repr

def Cause.source : Cause → String
  | .general _ => weighingSource
  | .lossOfUse f => f.source
  | .lackOfCare _ => hazardSource
  | .unauthorisedUse _ => thirdUseSource
  | .consecutiveArrears _ => arrearsTwoSource
  | .arrearsOverSpan _ => arrearsSpanSource

def Cause.sources (g : Cause) : List String := match g with
  | .general .. => [g.source]
  | _ => [g.source,exampleGroundSource]

def Cause.qualifies (g : Cause) (c : TerminationContext) : Guard := match g with
  | .general f => f.qualifies c
  | .lossOfUse f => f.qualifies c
  | .lackOfCare f => f.qualifies c
  | .unauthorisedUse f => f.qualifies c
  | .consecutiveArrears f => f.qualifies c
  | .arrearsOverSpan f => f.qualifies c

def Cause.atTime : Cause → Tick
  | .general f => f.arose.atTime
  | .lossOfUse f => f.loss.atTime
  | .lackOfCare f => f.conduct.atTime
  | .unauthorisedUse f => f.infringingUse.atTime
  | .consecutiveArrears f => f.later.wasDueAt
  | .arrearsOverSpan f => f.last.wasDueAt

def Cause.contractual : Cause → Evidence
  | .general f => f.isContractualBreach
  | _ => .yes

def Cause.isRentArrears : Cause → Bool
  | .consecutiveArrears .. | .arrearsOverSpan .. => true
  | _ => false

def Cause.isLossOfUse : Cause → Bool
  | .lossOfUse .. => true
  | _ => false

structure CureDeadline where
  ref : GroundRef
  deliveredBy : LeaseParty
  deliveredTo : String
  delivered : Occurrence
  legalCutoff : Datum Tick := .unknown
  suitableAndReasonableForThisBreach : Evidence := .unknown
  remedyFailed : Occurrence
  noSufficientRemedyByTheCutoff : Evidence := .unknown
  requestFollowedGroundAtSameTick : Evidence := .unknown
  deriving Repr

def CureDeadline.unsuccessful (d : CureDeadline) (c : TerminationContext) (cause : Cause) : Guard := .all [
  .check "Die rechtswirksam bestimmte Abhilfefrist betrifft diese Pflichtverletzung und die Parteien"
    (d.ref == c.reason && d.deliveredBy == c.party && d.deliveredTo == (otherParty c.party).identify c.lease &&
      !d.delivered.name.isEmpty && !d.remedyFailed.name.isEmpty),
  d.delivered.observed c.decisionAt "Rechtlich wirksame Aufforderung zur Abhilfe ist zugegangen" [deadlineSource],
  AssignmentDebtorProtection.precedes cause.atTime d.delivered.atTime d.requestFollowedGroundAtSameTick
    "Abhilfemaßnahme betrifft den bereits aufgetretenen wichtigen Grund" deadlineSource,
  fact deadlineSource "Die konkret mitgeteilte Frist ist für die Abhilfe des geprüften Grunds rechtlich angemessen"
    d.suitableAndReasonableForThisBreach,
  d.legalCutoff.checked "Erstes rechtlich bestimmtes Zeitintervall nach Ablauf der angemessenen Abhilfefrist" [deadlineSource] fun t =>
    .check "Die Frist gewährt tatsächlich Gelegenheit zur Abhilfe und ist beim nachgewiesenen Scheitern bereits abgelaufen"
      (d.delivered.atTime < t && t ≤ d.remedyFailed.atTime),
  d.remedyFailed.observed c.decisionAt "Erfolgloser Ablauf zur Abhilfe gesetzter Frist" [deadlineSource],
  fact deadlineSource "Der konkret geprüfte Grund blieb bis zum Ablauf ohne rechtlich hinreichende Abhilfe"
    d.noSufficientRemedyByTheCutoff]

structure CureWarning where
  ref : GroundRef
  deliveredBy : LeaseParty
  deliveredTo : String
  delivered : Occurrence
  appropriateForThisBreach : Evidence := .unknown
  failed : Occurrence
  continuedOrDidNotEffectivelyCorrect : Evidence := .unknown
  warningFollowedGroundAtSameTick : Evidence := .unknown
  failureFollowedWarningAtSameTick : Evidence := .unknown
  deriving Repr

def CureWarning.unsuccessful (w : CureWarning) (c : TerminationContext) (cause : Cause) : Guard := .all [
  .check "Die Abmahnung betrifft die genaue Pflichtverletzung und die Parteien dieses Mietvertrags"
    (w.ref == c.reason && w.deliveredBy == c.party && w.deliveredTo == (otherParty c.party).identify c.lease &&
      !w.delivered.name.isEmpty && !w.failed.name.isEmpty),
  w.delivered.observed c.decisionAt "Rechtlich einschlägige Abmahnung ist der anderen Partei zugegangen" [warningSource],
  fact warningSource "Die Abmahnung betraf den Grund in dem hier rechtlich maßgeblichen Umfang" w.appropriateForThisBreach,
  AssignmentDebtorProtection.precedes cause.atTime w.delivered.atTime w.warningFollowedGroundAtSameTick
    "Der konkret abgemahnte Grund ist bereits aufgetreten" warningSource,
  AssignmentDebtorProtection.precedes w.delivered.atTime w.failed.atTime w.failureFollowedWarningAtSameTick
    "Das Scheitern der Abmahnung folgt auf ihren Zugang" warningSource,
  w.failed.observed c.decisionAt "Die einschlägige Abmahnung ist tatsächlich ohne hinreichenden Erfolg geblieben" [warningSource],
  fact warningSource "Der konkrete vertragswidrige Zustand oder Gebrauch wurde trotz Abmahnung rechtlich nicht wirksam abgestellt"
    w.continuedOrDidNotEffectivelyCorrect]

structure CureRecord where
  ref : GroundRef
  assessedAt : Tick
  deadline : Record CureDeadline := {}
  warning : Record CureWarning := {}
  obviousFutilityOfApplicableCureOrWarning : Evidence := .unknown
  specialReasonsForImmediateTermination : Evidence := .unknown
  balanceJustifiesProceedingWithoutPriorStep : Evidence := .unknown
  deriving Repr

def CureRecord.applies (p : CureRecord) (c : TerminationContext) (source : String) : Guard :=
  if p.ref == c.reason && p.assessedAt == c.decisionAt then .top
  else gap source "Abhilfebefund oder gesetzliche Ausnahme betrifft dieselbe Pflichtverletzung und denselben Erklärungszeitpunkt"

def CureRecord.deadlineFailed (p : CureRecord) (c : TerminationContext) (g : Cause) : Guard := .all [
  p.applies c deadlineSource,
  p.deadline.guard "Erfolglose angemessene Abhilfefrist" [deadlineSource] (·.unsuccessful c g)]

def CureRecord.warningFailed (p : CureRecord) (c : TerminationContext) (g : Cause) : Guard := .all [
  p.applies c warningSource,
  p.warning.guard "Erfolglose einschlägige Abmahnung" [warningSource] (·.unsuccessful c g)]

def CureRecord.futile (p : CureRecord) (c : TerminationContext) : Guard := .all [
  p.applies c futileSource,
  fact futileSource "Frist oder Abmahnung verspricht im konkret einschlägigen Verfahren offensichtlich keinen Erfolg"
    p.obviousFutilityOfApplicableCureOrWarning]

def CureRecord.special (p : CureRecord) (c : TerminationContext) : Guard := .all [
  p.applies c interestsSource,
  fact interestsSource "Besondere Gründe für die sofortige Kündigung liegen für diese Pflichtverletzung vor"
    p.specialReasonsForImmediateTermination,
  fact interestsSource "Nach Abwägung der Interessen beider Parteien ist hier eine sofortige Kündigung ohne vorherige Abhilfe gerechtfertigt"
    p.balanceJustifiesProceedingWithoutPriorStep]

def Cause.rentDisplacesCure (g : Cause) (c : TerminationContext) : Guard :=
  if g.isRentArrears then g.qualifies c else .bottom

def CureRecord.sufficient (p : CureRecord) (c : TerminationContext) (g : Cause) : Guard :=
  .any [.deny (fact deadlineSource "Der beurteilte wichtige Grund besteht in einer Pflichtverletzung dieses Mietvertrags" g.contractual),
    p.deadlineFailed c g,p.warningFailed c g,p.futile c,p.special c,g.rentDisplacesCure c]

structure RentSatisfaction where
  ref : GroundRef
  performance : Occurrence
  satisfiedLandlord : String
  paidClaims : List String
  beforeDecisionAtSameTick : Evidence := .unknown
  fullySatisfiesThisRentGround : Evidence := .unknown
  deriving Repr

def Cause.knownArrearsClaims (g : Cause) (c : TerminationContext) : List String :=
  match g with
  | .consecutiveArrears f => [f.earlier.claim,f.later.claim]
  | .arrearsOverSpan f =>
    (f.entries.filter fun p => (p.overdue c f.observed f.amountUnit arrearsSpanSource).established).map (·.claim)
  | _ => []

def Cause.rentPeriodFor (g : Cause) (claim : String) : Option RentPeriod :=
  let periods := match g with
    | .consecutiveArrears f => [f.earlier,f.later]
    | .arrearsOverSpan f => f.entries
    | _ => []
  periods.find? (·.claim == claim)

def RentSatisfaction.beforeNotice (p : RentSatisfaction) (c : TerminationContext) (g : Cause) : Guard := .all [
  .check "Befriedigung des Gläubigers betrifft den konkreten Mieter, seinen Rückstand und denselben Kündigungsgrund"
    (p.ref == c.reason && p.satisfiedLandlord == c.lease.key.landlord && g.isRentArrears &&
      !p.performance.name.isEmpty && c.lease.formation.atTime ≤ p.performance.atTime &&
      (g.knownArrearsClaims c).all (p.paidClaims.contains ·)),
  p.performance.observed c.decisionAt "Tatsächliche rechtlich wirksame Befriedigung des Vermieters" [prepaidSource],
  AssignmentDebtorProtection.precedes p.performance.atTime c.decisionAt p.beforeDecisionAtSameTick
    "Befriedigung des Vermieters ist bereits vor Wirksamwerden der Kündigung erfolgt" prepaidSource,
  fact prepaidSource "Der rechtlich beurteilte Vorgang befriedigt den Vermieter für diesen gesamten kündigungsrelevanten Rückstand"
    p.fullySatisfiesThisRentGround]

def Cause.closedBalances (g : Cause) (c : TerminationContext) : Guard :=
  match g with
  | .consecutiveArrears f => f.qualifies c
  | .arrearsOverSpan f => .all [f.qualifies c,
      if f.exhausted c then .top else gap setOffSource "Vollständige tatsächliche Aufrechnungsdeckung setzt eine vollständige Anspruchs- und Rückstandsliste voraus"]
  | _ => .bottom

inductive SetoffBasis where
  | assessed (alreadyAbleToDischargeEntireGround legallyEffective : Evidence)
  | fromSetOff (evidence : List SetOff.Facts)
  deriving Repr

structure SubsequentSetoff where
  ref : GroundRef
  declare : Occurrence
  received : Occurrence
  byTenant : String
  toLandlord : String
  claims : List String
  immediatelyAfterNoticeLegallyAssessed : Evidence := .unknown
  followedNoticeAtSameTick : Evidence := .unknown
  basis : SetoffBasis := .assessed .unknown .unknown
  deriving Repr

def SubsequentSetoff.fullDischargeFrom (s : SubsequentSetoff) (c : TerminationContext) (g : Cause)
  (record : SetOff.Facts) : Guard :=
  let passive := record.current.claims.passive
  let active := record.current.claims.active
  .all [
    .check "Aufrechnungsposition betrifft denselben Mietrückstand, dieselben Parteien und den maßgeblichen Kommunikationszeitpunkt"
      ((g.knownArrearsClaims c).contains passive.obligation && passive.creditor == c.lease.key.landlord &&
        passive.debtor == c.lease.key.tenant && active.creditor == c.lease.key.tenant &&
        active.debtor == c.lease.key.landlord && record.current.atTime == s.received.atTime && record.asOf ≤ c.asOf),
    (match record.notice with
    | some notice => .check "Die tatsächlich ausgeübte Aufrechnung ist dieser Abgabe und diesem Empfang zugeordnet"
        (notice.declared.name == s.declare.name && notice.declared.atTime == s.declare.atTime &&
          notice.operativeAt.name == s.received.name && notice.operativeAt.atTime == s.received.atTime)
    | none => gap setOffSource "Konkrete Aufrechnungserklärung im fachlich geprüften Anschluss zur Mietforderung"),
    record.extinction,
    (match record.discharge?, g.rentPeriodFor passive.obligation with
    | some d, some period => .all [
      .check s!"Die Mietforderung erlischt vollständig und die Deckung bestand bei t={d.deemedAt} schon vor oder bei der Kündigung"
        (d.passiveRemainderAtNotice == 0 && d.deemedAt ≤ c.decisionAt),
      period.overdueBalance.checked "Zum Kündigungsrückstand gehörender Betrag derselben Hauptforderung" [setOffSource] fun amount =>
        .check "Die Deckung erreicht den rechtlich bestimmten Rückstand in der belegten Währung"
          (d.unit == period.unit && amount ≤ d.units)]
    | _, _ => gap setOffSource "Vollständige Deckung und zurückbezogener Zeitpunkt des Erlöschens")]

def SubsequentSetoff.neutralises (s : SubsequentSetoff) (c : TerminationContext) (g : Cause) : Guard := .all [
  g.qualifies c,
  .check "Aufrechnung ist der Kündigung aus diesem Mietrückstand und denselben Parteien zugeordnet"
    (g.isRentArrears && s.ref == c.reason && s.byTenant == c.lease.key.tenant && s.toLandlord == c.lease.key.landlord &&
      (g.knownArrearsClaims c).all (s.claims.contains ·) && !s.declare.name.isEmpty && !s.received.name.isEmpty &&
      s.declare.atTime ≤ s.received.atTime),
  s.declare.observed c.asOf "Tatsächliche Aufrechnungserklärung des Mieters" [setOffSource],
  s.received.observed c.asOf "Die Aufrechnungserklärung ist dem Vermieter zugegangen" [setOffSource],
  AssignmentDebtorProtection.precedes c.decisionAt s.declare.atTime s.followedNoticeAtSameTick
    "Aufrechnung wurde nach der Kündigung erklärt" setOffSource,
  fact setOffSource "Der Mieter hat nach Wirksamwerden der Kündigung im rechtlich bestimmten Sinn unverzüglich aufgerechnet"
    s.immediatelyAfterNoticeLegallyAssessed,
  match s.basis with
  | .assessed able effective => .all [
    fact setOffSource "Durch Aufrechnung konnte sich der Mieter zum Kündigungszeitpunkt vom gesamten einschlägigen Mietrückstand befreien" able,
    fact setOffSource "Die Erklärung hat auf diesen Mietrückstand in rechtlich wirksamer Weise aufgerechnet" effective]
  | .fromSetOff shown =>
    let debts := shown.map (·.current.claims.passive.obligation)
    let credits := shown.map (·.current.claims.active.obligation)
    .all (g.closedBalances c :: .check "Die Akte legt für jede konkret rückständige Mietforderung genau eine vollständige Deckung vor"
      (debts.length == (g.knownArrearsClaims c).length && debts.eraseDups.length == debts.length &&
        (g.knownArrearsClaims c).all (debts.contains ·)) ::
      (if credits.eraseDups.length == credits.length then .top else
        gap setOffSource "Die Verteilung derselben Gegenforderung auf mehrere Mietforderungen ist nach § 396 gesondert zu prüfen") ::
      shown.map (s.fullDischargeFrom c g))]

inductive TenantKnowledgeBasis where
  | assessed (correspondingBarrierApplies : Evidence)
  | fromSection536b (review : TenantKnowledgeReview)
  deriving Repr

inductive TenantRestrictionBasis where
  | assessed (mayInvokeRestriction fraudPreventsReliance : Evidence)
  | fromSection536d (review : ClauseRelianceReview) (wouldOtherwiseBlockThisTermination : Evidence)
  deriving Repr

structure LossRightsReview where
  ref : GroundRef
  atTime : Tick
  knowledge : TenantKnowledgeBasis := .assessed .unknown
  restriction : TenantRestrictionBasis := .assessed .unknown .unknown
  deriving Repr

def LossRightsReview.mapped (r : LossRightsReview) (c : TerminationContext) (g : UseLoss) (source : String) : Guard :=
  if r.ref == c.reason && g.ref == c.reason && r.atTime == c.decisionAt && c.party == .tenant then .top
  else gap source "Entsprechende Anwendung ist auf genau diesen Mietgebrauch, Vertrag und Kündigungszeitpunkt zu beziehen"

def LossRightsReview.knowledgeBlocks (r : LossRightsReview) (c : TerminationContext) (g : UseLoss) : Guard := .all [
  r.mapped c g knowledgeSource,
  match r.knowledge with
  | .assessed barrier => fact knowledgeSource "Die Rechtsprüfung der Kenntnis oder Annahme nach entsprechend angewandtem § 536b sperrt dieses Kündigungsrecht" barrier
  | .fromSection536b review =>
    if review.matter.lease.key == c.lease.key && review.matter.lease.formation.atTime == c.lease.formation.atTime &&
        review.assessedAt == c.decisionAt && some review.matter.defect.ref == g.analogousDefect then review.bars
    else gap knowledgeSource "Übertragener § 536b-Befund muss genau den analog erfassten Mangel, denselben Vertrag und den Kündigungszeitpunkt betreffen"]

def LossRightsReview.clauseScope (r : LossRightsReview) (c : TerminationContext) (g : UseLoss)
    (review : ClauseRelianceReview) : Guard := .all [
  r.mapped c g concealmentSource,
  (if review.subject.lease.key == c.lease.key && review.subject.lease.formation.atTime == c.lease.formation.atTime &&
      c.decisionAt ≤ review.asOf && review.asOf ≤ c.asOf && some review.subject.defect.ref == g.analogousDefect then .top
   else gap concealmentSource "Berufung auf die Einschränkung und Arglistbefund müssen die einschlägige Klauselfassung und diesen Fall der Gebrauchsvereitelung betreffen"),
  review.clause.applies review.subject.lease review.subject.defect c.decisionAt concealmentSource,
  .check "Die beurteilte Berufung auf die konkrete Klausel stammt vom Vermieter"
    (review.raisedBy == c.lease.key.landlord && !review.reliedOn.name.isEmpty),
  review.reliedOn.observed review.asOf "Einrede aus der betroffenen Klausel ist am ausgewiesenen späteren Prüfstand tatsächlich erhoben" [concealmentSource]]

def LossRightsReview.fraudBarsReliance (r : LossRightsReview) (c : TerminationContext) (g : UseLoss) : Guard := .all [
  r.mapped c g concealmentSource,
  match r.restriction with
  | .assessed _ fraud => fact concealmentSource "Arglistiges Verschweigen sperrt die Berufung auf die konkrete Beschränkung im analog geprüften Kündigungsfall" fraud
  | .fromSection536d review _ => .all [r.clauseScope c g review,review.barred]]

def LossRightsReview.agreementBlocks (r : LossRightsReview) (c : TerminationContext) (g : UseLoss) : Guard := .all [
  r.mapped c g concealmentSource,
  match r.restriction with
  | .assessed mayInvoke fraud =>
    if mayInvoke == .yes && fraud == .yes then
      fact concealmentSource "Für die genaue Klausel liegen zugleich Sperre wegen Arglist und wirksame Berufung als Eingabebefunde vor" .disputed
    else .all [fact concealmentSource "Eine rechtlich beachtliche Vertragsbestimmung sperrt diese konkrete Kündigung"
      mayInvoke,.deny (r.fraudBarsReliance c g)]
  | .fromSection536d review otherwise => .all [r.clauseScope c g review,
      fact concealmentSource "Die konkret anwendbare und sonst wirksame Klausel würde gerade dieses Kündigungsrecht ausschließen" otherwise,
      .deny (r.fraudBarsReliance c g)]]

inductive BurdenQuestion where
  | timelyGrant | timelyCure
  deriving BEq, Repr

def BurdenQuestion.source : BurdenQuestion → String
  | .timelyGrant => proofOfUseSource
  | .timelyCure => proofOfCureSource

structure TrialDispute where
  ref : GroundRef
  question : BurdenQuestion
  proceeding : String
  assessedAt : Tick
  issueIsDisputedInThisProceeding : Evidence := .unknown
  factRelatesToLegallyRelevantPerformanceOrCure : Evidence := .unknown
  deriving Repr

def TrialDispute.landlordBurden (r : TrialDispute) (c : TerminationContext) : Guard :=
  let src := r.question.source
  .all [c.reason.applies c.lease c.asOf src,
    .check "Streitfrage und Verfahren betreffen genau den zugeordneten Mietvertrag und Kündigungsgrund"
      (r.ref == c.reason && r.assessedAt == c.asOf && !r.proceeding.isEmpty),
    fact src "Die genau bezeichnete Tatsache ist im geprüften Verfahren streitig" r.issueIsDisputedInThisProceeding,
    fact src (match r.question with
      | .timelyGrant => "Streit betrifft die Rechtzeitigkeit der Gewährung des genau bezeichneten geschuldeten Gebrauchs"
      | .timelyCure => "Streit betrifft die Abhilfe vor Ablauf der dazu rechtlich maßgeblichen Frist")
      r.factRelatesToLegallyRelevantPerformanceOrCure]

def trialBurdenRule (r : TrialDispute) (c : TerminationContext) : Branch String :=
  let (id,text) := match r.question with
   | .timelyGrant => ("landlord-bears-proof-burden-of-timely-grant","Den Vermieter trifft die Beweislast für die streitige rechtzeitige Gewährung des genau bezeichneten Gebrauchs.")
   | .timelyCure => ("landlord-bears-proof-burden-of-timely-cure","Den Vermieter trifft die Beweislast dafür, dass er vor Ablauf der maßgeblichen Frist abgeholfen hat.")
  emit id [r.question.source] (c.subject ++ " · " ++ r.proceeding) text (r.landlordBurden c) (some c.asOf)

structure ImmediateNotice where
  ref : GroundRef
  byParty : LeaseParty
  addressedTo : String
  sent : Occurrence
  received : Occurrence
  effectivelyDeclaresImmediateTerminationForThisGround : Evidence := .unknown
  legalAccessAndFormEstablished : Evidence := .unknown
  otherApplicableTerminationRequirementsCleared : Evidence := .unknown
  deriving Repr

def ImmediateNotice.effectivelyDeclared (n : ImmediateNotice) (c : TerminationContext) : Guard := .all [
  .check "Kündigungserklärung, Adressat, Grund und Wirksamkeitszeitpunkt betreffen denselben Vertrag"
    (n.ref == c.reason && n.byParty == c.party && n.addressedTo == (otherParty c.party).identify c.lease &&
      !n.sent.name.isEmpty && !n.received.name.isEmpty && c.lease.formation.atTime ≤ n.sent.atTime &&
      n.sent.atTime ≤ n.received.atTime && n.received.atTime == c.decisionAt),
  n.sent.observed c.asOf "Tatsächliche Abgabe der konkret zugeordneten Kündigungserklärung" [immediateSource],
  n.received.observed c.asOf "Tatsächlicher Zugang der Kündigungserklärung" [immediateSource],
  fact immediateSource "Die Erklärung spricht die fristlose Kündigung wegen des konkret geprüften Grunds wirksam aus"
    n.effectivelyDeclaresImmediateTerminationForThisGround,
  fact immediateSource "Rechtlich einschlägige Form und Zugang der Kündigung sind für genau diese Erklärung belegt"
    n.legalAccessAndFormEstablished,
  fact immediateSource "Weitere für diese Kündigung bei Wirksamwerden einschlägige gesetzliche Voraussetzungen sind gesondert erfüllt"
    n.otherApplicableTerminationRequirementsCleared]

structure Facts where
  context : TerminationContext
  ground : Cause
  cure : CureRecord
  tenantRights : Option LossRightsReview := none
  previousSatisfaction : Record RentSatisfaction := {}
  declaration : Record ImmediateNotice := {}
  subsequentSetoff : Record SubsequentSetoff := {}
  continuedEffectBeyondOtherProvisions : Evidence := .unknown
  trial : List TrialDispute := []
  deriving Repr

def Facts.priorSatisfaction (f : Facts) : Guard :=
  if f.ground.isRentArrears then f.previousSatisfaction.guard "Vermieter ist vor der Kündigung wegen dieses Rückstands vollständig befriedigt"
    [prepaidSource] (·.beforeNotice f.context f.ground)
  else .bottom

def Facts.tenantRightsPermit (f : Facts) : Guard :=
  match f.ground with
  | .lossOfUse g =>
    match f.tenantRights with
    | some r => .all [.deny (r.knowledgeBlocks f.context g),.deny (r.agreementBlocks f.context g)]
    | none => gap knowledgeSource "Kenntnis, Annahme und einschlägige Vertragsbestimmungen für das Recht nach § 543 Absatz 2 Nummer 1"
  | _ => .top

def Facts.mayTerminate (f : Facts) : Guard := .all [
  f.ground.qualifies f.context,
  f.cure.sufficient f.context f.ground,
  f.tenantRightsPermit,
  .deny f.priorSatisfaction]

def Facts.initialEffect (f : Facts) : Guard := .all [f.mayTerminate,
  f.declaration.guard "Wirksame und zugegangene fristlose Kündigungserklärung" [immediateSource] (·.effectivelyDeclared f.context)]

def Facts.setoffUndoesEffect (f : Facts) : Guard :=
  if f.ground.isRentArrears then .all [f.initialEffect,
    f.subsequentSetoff.guard "Wirksame unverzügliche Aufrechnung gerade gegen die kündigungsrelevante Mietschuld" [setOffSource]
      (·.neutralises f.context f.ground)]
  else .bottom

def Facts.stillEffective (f : Facts) : Guard := .all [
  f.initialEffect,.deny f.setoffUndoesEffect,
  fact immediateSource "Die Kündigung besteht am Prüfzeitpunkt nach gesonderter Prüfung weiterer einschlägiger Vorschriften fort"
    f.continuedEffectBeyondOtherProvisions]

def Facts.tenantRightsFindings (f : Facts) : List (Branch String) :=
  match f.ground with
  | .lossOfUse g =>
    let c := f.context
    let scope := g.qualifies c
    let knowledgeCheck := match f.tenantRights with
      | some r => r.knowledgeBlocks c g
      | none => gap knowledgeSource "Entsprechende Kenntnis- und Annahmeprüfung nach § 536b"
    let fraudCheck := match f.tenantRights with
      | some r => r.fraudBarsReliance c g
      | none => gap concealmentSource "Entsprechende Prüfung des arglistigen Verschweigens und der Berufung auf die konkrete Klausel"
    let relianceTime := f.tenantRights.map fun review => match review.restriction with
      | .fromSection536d related _ => related.reliedOn.atTime
      | .assessed .. => c.decisionAt
    [emit "536b-corresponding-knowledge-bar" [knowledgeSource,g.source] c.subject
       "Kenntnis oder Annahme sperrt nach entsprechender Anwendung von § 536b in diesem Fall das Kündigungsrecht des Mieters."
       (.all [scope,knowledgeCheck]) (some c.decisionAt),
     emit "536d-corresponding-fraud-protection" [concealmentSource,g.source] c.subject
       "Der Vermieter kann sich wegen des arglistigen Verschweigens auf die konkret geprüfte Einschränkung des Kündigungsrechts nicht berufen."
       (.all [scope,fraudCheck]) relianceTime]
  | _ => []

def Facts.findings (f : Facts) : List (Branch String) :=
  let c := f.context
  let src := f.ground.source
  let establishedGround := f.ground.qualifies c
  let breach := Guard.all [establishedGround,
    fact deadlineSource "Der wichtige Grund besteht aus einer zugeordneten Pflichtverletzung" f.ground.contractual]
  let arrears := if f.ground.isRentArrears then
    [emit "arrears-no-prior-cure" [rentExceptionSource,src] c.subject
       "Für den geprüften Zahlungsverzugstatbestand sind Abhilfefrist und Abmahnung entbehrlich."
       (f.ground.rentDisplacesCure c) (some c.decisionAt),
     emit "prior-satisfaction-precludes-arrears-termination" [prepaidSource,src] c.subject
       "Die festgestellte vorherige vollständige Befriedigung des Vermieters schließt die Kündigung wegen dieses Rückstands aus."
       (.all [establishedGround,f.priorSatisfaction]) (some c.decisionAt),
     emit "subsequent-setoff-neutralises-arrears-termination" [setOffSource,src] c.subject
       "Die Kündigung wegen des Rückstands wird aufgrund der nachgewiesenen unverzüglichen Aufrechnung unwirksam."
       f.setoffUndoesEffect (f.subsequentSetoff.selected.map (·.received.atTime))]
    else []
  [emit "particular-important-ground" f.ground.sources c.subject
     "Der konkret ausgewiesene Tatbestand eines wichtigen Kündigungsgrundes ist erfüllt."
     establishedGround (some f.ground.atTime),
   emit "reasonable-deadline-without-cure" [deadlineSource,src] c.subject
     "Die für die konkret geprüfte Pflichtverletzung angemessene Abhilfefrist ist erfolglos abgelaufen."
     (.all [breach,f.cure.deadlineFailed c f.ground]) (f.cure.deadline.selected.map (·.remedyFailed.atTime)),
   emit "appropriate-warning-without-cure" [warningSource,src] c.subject
     "Die einschlägige Abmahnung ist wegen der konkret geprüften Pflichtverletzung ohne ausreichenden Erfolg geblieben."
     (.all [breach,f.cure.warningFailed c f.ground]) (f.cure.warning.selected.map (·.failed.atTime)),
   emit "obviously-futile-remedy-or-warning" [futileSource,src] c.subject
     "Im geprüften Pflichtverletzungsfall sind Frist oder Abmahnung wegen offensichtlicher Erfolglosigkeit entbehrlich."
     (.all [breach,f.cure.futile c]) (some c.decisionAt),
   emit "special-circumstances-make-prior-cure-unnecessary" [interestsSource,src] c.subject
     "Die sofortige Kündigung ohne vorherige Abhilfefrist oder Abmahnung ist wegen besonderer Gründe und Interessenabwägung rechtlich gerechtfertigt."
     (.all [breach,f.cure.special c]) (some c.decisionAt),
   emit "party-may-terminate-without-notice" [immediateSource,src] c.subject
     "Das Recht zur außerordentlichen fristlosen Kündigung trägt für den konkret geprüften Erklärungszeitpunkt."
     f.mayTerminate (some c.decisionAt),
   emit "immediate-termination-initially-takes-effect" [immediateSource,src] c.subject
     "Die rechtlich beurteilte Kündigung ist bei Zugang aus dem konkret geprüften Grund zunächst wirksam."
     f.initialEffect (some c.decisionAt),
   emit "immediate-termination-effective-at-assessment" [immediateSource,src] c.subject
     "Die Kündigung bleibt zum Prüfzeitpunkt als wirksam gestützt."
     f.stillEffective (some c.asOf)] ++ arrears ++ f.tenantRightsFindings ++ f.trial.map (trialBurdenRule · c)

theorem effectiveSetoffPrecludesCurrentEffectInThisAssessment (f : Facts)
    (later : f.setoffUndoesEffect.established = true) : f.stillEffective.established false = true := by
  simp [Facts.stillEffective,Guard.all,Guard.deny,Guard.established,later]

namespace Examples

open LeaseObligationsAndRentReduction (Defect LeaseDefectClause LeaseKind)
open LeaseDefectRemediesAndNotice (DisclosureContext FraudFinding Matter)
open LeaseUseExpensesAndThirdParty (Permit ThirdUsePlan)

private def ev (label : String) (when : Tick) : Occurrence := ⟨label,when,.yes⟩
private def key : LeaseRef := ⟨"Mietvertrag R","Atelier und Lagerraum","Vermieter Oskar","Mieterin Janne"⟩
private def lease : LeaseContext := ⟨key,ev "Mietvertrag wirksam geschlossen" 10,⟨15,some 100,100,.yes⟩,100,
  .nonResidentialRooms,.yes,.yes,.yes⟩
private def subject (id extent : String) : GroundRef := ⟨key,10,id,extent,60⟩
private def choose (party : LeaseParty) (subject : GroundRef) : TerminationContext := ⟨lease,subject,party,60,72,.yes⟩
private def noSteps (c : TerminationContext) : CureRecord := ⟨c.reason,c.decisionAt,⟨none,.yes⟩,⟨none,.yes⟩,.no,.no,.no⟩
private def declaration (c : TerminationContext) : ImmediateNotice :=
  ⟨c.reason,c.party,(otherParty c.party).identify c.lease,ev "Erklärung abgegeben" 59,ev "Kündigung zugegangen" 60,.yes,.yes,.yes⟩
private def document (c : TerminationContext) (cause : Cause) : Facts where
  context := c
  ground := cause
  cure := noSteps c
  declaration := ⟨some (declaration c),.yes⟩
  previousSatisfaction := ⟨none,.yes⟩
  subsequentSetoff := ⟨none,.yes⟩
  continuedEffectBeyondOtherProvisions := .yes

private def background : TerminationContext := choose .tenant (subject "Einzelfall G" "Fortsetzung des Mietverhältnisses")
private def general : GeneralCause :=
  ⟨background.reason,.tenant,ev "Einzelfallumstand rechtlich festgestellt" 25,.yes,.yes,.yes,.no⟩
private def generalCase := document background (.general general)

private def missing : TerminationContext := choose .tenant (subject "Nie gewährter Gebrauch M" "Gebrauch des Lagerraums")
private def obstacle : Defect := ⟨⟨key,"Gebrauchsversagung beim Lagerraum M"⟩,.duringTenancy (ev "Lager nicht geöffnet" 25),.yes⟩
private def obstacleMatter : Matter := ⟨missing.lease,obstacle,"Gebrauch des Mietlagers gewähren"⟩
private def delaysAccess : UseLoss := ⟨missing.reason,.neverGrantedInTime (.found 24) .yes,ev "Lagerraum nicht überlassen" 25,
  .yes,.yes,some obstacle.ref,.unknown⟩
private def properDeadline (c : TerminationContext) : CureDeadline :=
  ⟨c.reason,c.party,(otherParty c.party).identify c.lease,ev "Rechtlich wirksame Abhilfefrist gesetzt" 40,.found 50,.yes,
    ev "Nach Fristablauf fehlt hinreichende Abhilfe" 51,.yes,.unknown⟩
private def properWarning (c : TerminationContext) : CureWarning :=
  ⟨c.reason,c.party,(otherParty c.party).identify c.lease,ev "Details der einschlägigen Abmahnung zugegangen" 40,.yes,
    ev "Vertragsverletzung setzt sich nach Abmahnung fort" 52,.yes,.unknown,.unknown⟩
private def regularLossRights (c : TerminationContext) : LossRightsReview :=
  ⟨c.reason,c.decisionAt,.assessed .no,.assessed .no .no⟩
private def currentM (c : TerminationContext) : TrialDispute :=
  ⟨c.reason,.timelyGrant,"Verfahren zu diesem Mietvertrag",c.asOf,.yes,.yes⟩
private def useLossCase (c : TerminationContext) (g : UseLoss) : Facts := { document c (.lossOfUse g) with
  cure := {(noSteps c) with deadline := ⟨some (properDeadline c),.yes⟩}
  tenantRights := some (regularLossRights c) }
private def lateUse := useLossCase missing delaysAccess
private def withdrawn : TerminationContext := choose .tenant (subject "Gebrauch später entzogen N" "Gebrauch der Werkstatt")
private def withdrawal : UseLoss := ⟨withdrawn.reason,.laterTaken (ev "Vertragsgemäßer Gebrauch anfangs gewährt" 18) .yes,
  ev "Werkstattzugang später entzogen" 32,.yes,.yes,none,.unknown⟩
private def sameTickWithdrawal : UseLoss := {withdrawal with situation := .laterTaken (ev "Gewährung im selben Tick" 32) .yes}
private def tenantKnowledge : TenantKnowledgeReview :=
  ⟨obstacleMatter,60,some ⟨obstacle.ref,key.tenant,10,.yes,.no⟩,none,⟨none,.yes⟩⟩
private def knowsLeaseLoss : LossRightsReview := {regularLossRights missing with knowledge := .fromSection536b tenantKnowledge}
private def restrictionClause : LeaseDefectClause := ⟨⟨key,"Einschränkung der Kündigung","Vereinbarung X"⟩,obstacle.ref,
  ev "Einschränkung bei Abschluss vereinbart" 10,⟨10,some 100,100,.yes⟩,.yes,.yes,.no⟩
private def concealmentReview : ClauseRelianceReview := ⟨obstacleMatter,restrictionClause,key.landlord,
  ev "Oskar beruft sich auf die Klausel" 58,
  some ⟨obstacle.ref,key.landlord,ev "Arglistiges Verschweigen bei Klauselvereinbarung" 10,
    .whenAgreeingClause restrictionClause.ref,.yes⟩,60⟩
private def lossWithFraud : LossRightsReview := {regularLossRights missing with restriction := .fromSection536d concealmentReview .yes}
private def lateConcealmentReview : ClauseRelianceReview := {concealmentReview with
  reliedOn := ev "Oskar beruft sich nach Zugang der Kündigung auf die Klausel" 68, asOf := 72}
private def laterFraudDefense : LossRightsReview := {lossWithFraud with restriction := .fromSection536d lateConcealmentReview .yes}

private def care : TerminationContext := choose .landlord (subject "Gefahr D" "Geräte in Westräumen")
private def dangers : CareFailure := ⟨care.reason,ev "Mieterin vernichtet notwendige Absturzsicherung" 28,.yes,.yes,.yes,.yes⟩
private def careCase : Facts := {document care (.lackOfCare dangers) with
  cure := {noSteps care with warning := ⟨some (properWarning care),.yes⟩} }
private def third : TerminationContext := choose .landlord (subject "Drittüberlassung U" "Werkstatt während Gasdruckprüfung")
private def thirdPlan : ThirdUsePlan := ⟨⟨key,"Überlassung TT","Ute",third.reason.extent⟩,key.tenant,.yes,.yes⟩
private def thirdActual : ActualThirdUse := ⟨thirdPlan,ev "Mieterin hat Ute diesen Gebrauch überlassen" 24,⟨24,some 90,90,.yes⟩,.yes⟩
private def thirdPermit : Permit := ⟨thirdPlan.ref,key.landlord,ev "Vermieter erlaubt den genau bezeichneten Gebrauch" 22,
  ⟨22,some 90,90,.yes⟩,.yes⟩
private def disruptive : UnauthorisedUse := ⟨third.reason,thirdActual,⟨thirdPlan.ref,70,[],.yes⟩,
  ev "Dritte nutzt Werkstatt genau im betroffenen Umfang" 34,.yes,.yes,.yes⟩
private def thirdCase : Facts := {document third (.unauthorisedUse disruptive) with
  cure := {noSteps third with obviousFutilityOfApplicableCureOrWarning := .yes} }

private def rentCase : TerminationContext := choose .landlord (subject "Rückstand unbezahlter Mieten" "Mietzins Hauptforderung")
private def installment (c : TerminationContext) (label : String) (ord due amount : Nat)
    (full : Evidence := .no) : RentPeriod :=
  ⟨c.reason,label,ord,due,55,.found amount,"EUR",.yes,full,.assessed .yes⟩
private def january : RentPeriod := installment rentCase "Miete Januar" 1 20 800
private def february : RentPeriod := installment rentCase "Miete Februar" 2 30 200
private def march : RentPeriod := installment rentCase "Miete März" 3 40 700
private def thresholdPair : ConsecutiveArrears := ⟨55,january,february,"EUR",.yes,.residential (.found 1000) .yes,.yes⟩
private def housingRent : TerminationContext := {rentCase with lease := {rentCase.lease with kind := .residential}}
private def sufficientPair : ConsecutiveArrears := {thresholdPair with later := {february with overdueBalance := .found 201}}
private def wholePair : ConsecutiveArrears := ⟨55,{january with overdueBalance := .found 1000,wholePaymentStillInDefault := .yes},
  {february with overdueBalance := .found 1000,wholePaymentStillInDefault := .yes},"EUR",.yes,.unknown,.yes⟩
private def span : ArrearsOverSpan := ⟨55,{january with overdueBalance := .found 1000},
  [{february with overdueBalance := .found 300}],march,"EUR",.found 1000,.yes,.yes,.yes,.yes,.yes⟩
private def missingMiddle : ArrearsOverSpan := {span with between := [{february with defaultFinding := .assessed .unknown}]}
private def rentDefaulted : Facts := document rentCase (.consecutiveArrears wholePair)
private def payment : RentSatisfaction := ⟨rentCase.reason,ev "Rückstand vollständig bezahlt" 57,key.landlord,
  [january.claim,february.claim],.unknown,.yes⟩
private def offset : SubsequentSetoff := ⟨rentCase.reason,ev "Aufrechnung erklärt" 61,ev "Aufrechnung zugegangen" 62,key.tenant,key.landlord,
  [january.claim,february.claim],.yes,.unknown,.assessed .yes .yes⟩
private def rentWithOffset : Facts := {rentDefaulted with subsequentSetoff := ⟨some offset,.yes⟩}
private def position (c : SetOff.Claims) (when : Tick) : SetOff.Position :=
  ⟨c,when,.yes,.yes,.yes,.yes,.yes,.no,.no,.yes⟩
private def credited (p : RentPeriod) (separateName : String) (firstDate : Tick := 53) : SetOff.Facts :=
  let claims : SetOff.Claims := ⟨⟨separateName,"EURO-Schuld A","Gegenanspruch im geprüften Umfang",key.landlord,key.tenant⟩,
    ⟨p.claim,"EURO-Mietschuld","Mietzins für genau einen Zahlungstermin",key.tenant,key.landlord⟩⟩
  { id := "Verknüpfte Aufrechnung", description := "Aufrechnung für genau diese Mietzinsforderung"
    current := position claims 62, asOf := 72, pinnedApplies := .yes
    notice := some ⟨claims,separateName,key.tenant,key.landlord,offset.declare,offset.received,.yes,.yes,.unconditionalWithoutTime .yes⟩
    first := some ⟨position claims firstDate,.yes⟩
    amounts := some ⟨claims,62,"EUR",.found 1000,.found 1000,.yes,.yes⟩ }
private def offsetFromRules : SubsequentSetoff := {offset with
  basis := .fromSetOff [credited wholePair.earlier "Gegenanspruch A",credited wholePair.later "Gegenanspruch B"]}

private def rentPositionFromSection286 (p : RentPeriod) : PerformanceBreach.Facts where
  asOf := rentCase.asOf
  obligation := p.claim
  creditor := key.landlord
  debtor := key.tenant
  aroseAt := 10
  textApplicable := .yes
  ordinaryRegime := .yes
  obligationExists := .yes
  dutyExists := .yes
  due := ⟨some p.wasDueAt,.yes,.yes⟩
  performance := {fromTime := p.wasDueAt,state := .omitted,outstandingForDefault := .yes}
  impediment := ⟨none,.yes⟩
  delay := {attributableNonperformance := .yes,calendarDue := ⟨some ⟨some p.wasDueAt,.yes⟩,.yes⟩,deviation := ⟨none,.yes⟩}

private def rentViaDefault : ConsecutiveArrears := {wholePair with
  earlier := {wholePair.earlier with defaultFinding := .fromGeneralDefault (rentPositionFromSection286 wholePair.earlier) .yes}
  later := {wholePair.later with defaultFinding := .fromGeneralDefault (rentPositionFromSection286 wholePair.later) .yes} }

private def openGuard (g : Guard) : Bool := !g.established && !g.established false

theorem generalGroundRequiresBalancingButNoCureForNonBreach :
    generalCase.mayTerminate.established = true ∧ generalCase.initialEffect.established = true ∧
    openGuard (({generalCase with ground := .general {general with respectiveInterestsWeighed := .unknown}} : Facts).mayTerminate) = true ∧
    (({generalCase with ground := .general {general with cannotReasonablyContinueUntilOrdinaryEnd := .no}} : Facts).mayTerminate).established false = true ∧
    (({generalCase with ground := .general {general with isContractualBreach := .yes}} : Facts).mayTerminate).established false = true ∧
    (general.qualifies {background with decisionAt := 61}).established false = true := by decide

theorem withholdingAndWithdrawalHaveDifferentHistoricalPrerequisites :
    lateUse.initialEffect.established = true ∧
    (withdrawal.qualifies withdrawn).established = true ∧
    (({delaysAccess with situation := .neverGrantedInTime (.found 34) .yes} : UseLoss).qualifies missing).established false = true ∧
    (({withdrawal with situation := .laterTaken (ev "Grant after use was lost" 33) .yes} : UseLoss).qualifies withdrawn).established false = true ∧
    openGuard (sameTickWithdrawal.qualifies withdrawn) = true ∧
    (({sameTickWithdrawal with handoverPrecededLossAtSameTick := .yes} : UseLoss).qualifies withdrawn).established = true ∧
    (delaysAccess.qualifies {missing with party := .landlord}).established false = true := by decide

theorem correspondingTenantProtectionUsesTheSameGround :
    (knowsLeaseLoss.knowledgeBlocks missing delaysAccess).established = true ∧
    (({lateUse with tenantRights := some knowsLeaseLoss} : Facts).mayTerminate).established false = true ∧
    openGuard (knowsLeaseLoss.knowledgeBlocks missing {delaysAccess with analogousDefect := none}) = true ∧
    (lossWithFraud.fraudBarsReliance missing delaysAccess).established = true ∧
    (lossWithFraud.agreementBlocks missing delaysAccess).established false = true ∧
    (laterFraudDefense.fraudBarsReliance missing delaysAccess).established = true ∧
    openGuard (laterFraudDefense.fraudBarsReliance {missing with asOf := 65} delaysAccess) = true ∧
    ({lateUse with tenantRights := some lossWithFraud} : Facts).mayTerminate.established = true := by decide

theorem significantRightsInterferenceIsNecessaryEvenForUnpermittedUse :
    (disruptive.qualifies third).established = true ∧
    (({disruptive with permits := {disruptive.permits with approvals := [thirdPermit]}} : UnauthorisedUse).qualifies third).established false = true ∧
    (({disruptive with infringesLandlordRightsSubstantially := .no} : UnauthorisedUse).qualifies third).established false = true ∧
    openGuard (({disruptive with permits := {disruptive.permits with completeForThisLeaseAndUsage := .unknown}} : UnauthorisedUse).qualifies third) = true ∧
    (({dangers with therebySeriouslyEndangeredThisThing := .no} : CareFailure).qualifies care).established false = true := by decide

theorem cureProcedureSeparatesDeadlinesWarningsAndTheirExceptions :
    (lateUse.cure.deadlineFailed missing lateUse.ground).established = true ∧
    (careCase.cure.warningFailed care careCase.ground).established = true ∧
    (thirdCase.cure.futile third).established = true ∧
    (thirdCase.cure.warningFailed third thirdCase.ground).established false = true ∧
    (({properDeadline missing with delivered := ev "Fristsetzung vor Eintritt des Grunds" 22} : CureDeadline).unsuccessful missing lateUse.ground).established false = true ∧
    (({noSteps missing with specialReasonsForImmediateTermination := .yes,balanceJustifiesProceedingWithoutPriorStep := .yes} : CureRecord).special missing).established = true ∧
    openGuard (({noSteps missing with specialReasonsForImmediateTermination := .yes,balanceJustifiesProceedingWithoutPriorStep := .unknown} : CureRecord).sufficient missing lateUse.ground) = true := by decide

theorem monetaryThresholdsUseDistinctDatesAndOnlySupportedBalances :
    (thresholdPair.qualifies housingRent).established false = true ∧
    (sufficientPair.qualifies housingRent).established = true ∧
    (wholePair.qualifies rentCase).established = true ∧
    (span.qualifies rentCase).established = true ∧
    openGuard (missingMiddle.qualifies rentCase) = true ∧
    (({missingMiddle with last := {march with overdueBalance := .found 1000}} : ArrearsOverSpan).qualifies rentCase).established = true ∧
    (({span with last := {span.last with scheduleIndex := 2}} : ArrearsOverSpan).qualifies rentCase).established false = true := by decide

theorem section286ProofMustApplyToThisRentPosition :
    let earlierProof := rentPositionFromSection286 rentViaDefault.earlier
    let wrongPeriod := {rentViaDefault.later with defaultFinding := .fromGeneralDefault earlierProof .yes}
    (rentViaDefault.qualifies rentCase).established = true ∧
    (({rentViaDefault with later := wrongPeriod} : ConsecutiveArrears).qualifies rentCase).established false = true := by decide

theorem priorPaymentAndLaterOffsetHaveDifferentEffects :
    (rentDefaulted.ground.rentDisplacesCure rentCase).established = true ∧
    rentDefaulted.initialEffect.established = true ∧ rentDefaulted.stillEffective.established = true ∧
    (({rentDefaulted with previousSatisfaction := ⟨some payment,.yes⟩} : Facts).mayTerminate).established false = true ∧
    ({rentDefaulted with previousSatisfaction := ⟨some {payment with performance := ev "Zahlung nach Wirksamwerden" 61},.yes⟩} : Facts).initialEffect.established = true ∧
    rentWithOffset.initialEffect.established = true ∧ rentWithOffset.setoffUndoesEffect.established = true ∧ rentWithOffset.stillEffective.established false = true ∧
    (({rentWithOffset with subsequentSetoff := ⟨some {offset with immediatelyAfterNoticeLegallyAssessed := .no},.yes⟩} : Facts).stillEffective).established = true := by decide

theorem generalSetOffBridgeBindsRentPartiesCurrencyAndEarlierPosition :
    (offsetFromRules.neutralises rentCase rentDefaulted.ground).established = true ∧
    (({offset with basis := .fromSetOff [credited wholePair.earlier "Gegenanspruch A" 61,credited wholePair.later "Gegenanspruch B"]} : SubsequentSetoff).neutralises rentCase rentDefaulted.ground).established false = true ∧
    (let a := credited wholePair.earlier "Gegenanspruch A"
     let foreign := {a with amounts := a.amounts.map fun t => {t with unit := "USD"}}
     (({offset with basis := .fromSetOff [foreign,credited wholePair.later "Gegenanspruch B"]} : SubsequentSetoff).neutralises rentCase rentDefaulted.ground).established false = true) ∧
    (let a := credited wholePair.earlier "Gegenanspruch A"
     let smaller := {a with amounts := a.amounts.map fun t => {t with passive := .found 999}}
     (({offset with basis := .fromSetOff [smaller,credited wholePair.later "Gegenanspruch B"]} : SubsequentSetoff).neutralises rentCase rentDefaulted.ground).established false = true) ∧
    openGuard (({offset with basis := .fromSetOff [credited wholePair.earlier "Dieselbe Gegenforderung",credited wholePair.later "Dieselbe Gegenforderung"]} : SubsequentSetoff).neutralises rentCase rentDefaulted.ground) = true := by decide

theorem disputedPerformanceMovesOnlyItsProceduralBurden :
    ((currentM missing).landlordBurden missing).established = true ∧
    (({currentM missing with question := .timelyCure} : TrialDispute).landlordBurden missing).established = true ∧
    (({currentM missing with issueIsDisputedInThisProceeding := .no} : TrialDispute).landlordBurden missing).established false = true ∧
    ((currentM missing).landlordBurden withdrawn).established false = true := by decide

private def demo (id description : String) (f : Facts) (issues : List String := []) : PackageCase :=
  ⟨"LT-" ++ id,description,f.findings,some f.context.asOf,[],issues⟩

def cases : List PackageCase := [
  demo "WICHTIGER-GRUND-EINZELFALL" "Der rechtlich beurteilte Einzelfallgrund trägt nach Würdigung der Umstände, beiderseitigem Verschulden und Interessenabwägung die sofortige Kündigung. Eine vertragliche Pflichtverletzung ist ausdrücklich ausgeschlossen." generalCase,
  demo "WICHTIGER-GRUND-ABWAEGUNG-OFFEN" "Der Anlass liegt vor. Die rechtlich erforderliche beiderseitige Interessenabwägung ist noch offen." {generalCase with ground := .general {general with respectiveInterestsWeighed := .unknown}},
  demo "WICHTIGER-GRUND-GEGENPARTEI" "Einen nach Interessen und Einzelfallumständen positiv eingeordneten Grund macht hier der Vermieter geltend." (
    let c := {background with party := LeaseParty.landlord}
    document c (.general {general with affectedParty := .landlord})),
  demo "GEBRAUCH-NICHT-RECHTZEITIG" "Der rechtlich geschuldete Lagerraum war zum geprüften Termin nicht zugänglich. Eine angemessene Abhilfefrist lief ohne ausreichende Abhilfe ab." lateUse,
  demo "GEBRAUCH-SCHULDRECHTLICH-NOCH-NICHT-FAELLIG" "Der konkret geschuldete Zeitpunkt zur Gebrauchsgewährung liegt erst nach dem als Verletzung behaupteten Ereignis." {lateUse with ground := .lossOfUse {delaysAccess with situation := .neverGrantedInTime (.found 34) .yes}},
  demo "GEBRAUCH-SPAETER-ENTZOGEN" "Die Mieterin konnte die Werkstatt zunächst bestimmungsgemäß nutzen. Der spätere Entzug bleibt trotz einschlägiger Abhilfefrist ohne Abhilfe." (useLossCase withdrawn withdrawal),
  demo "GEBRAUCH-ENTZUG-GLEICHER-TICK" "Gewährung und möglicher Entzug sind im selben Tick dokumentiert. Ihre tatsächliche Reihenfolge bleibt offen." (useLossCase withdrawn sameTickWithdrawal),
  demo "GEBRAUCH-ABHILFE-VERFRUEHT" "Die behauptete Abhilfefrist war vor dem konkret bezeichneten wichtigen Grund in Gang gesetzt worden." {lateUse with cure := {lateUse.cure with deadline :=
    ⟨some {properDeadline missing with delivered := ev "Abhilfe gefordert vor Eintritt des konkret bezeichneten Grunds" 22},.yes⟩}},
  demo "GEBRAUCH-KENNTNIS-536B" "Die für genau diesen entgangenen Gebrauch entsprechend verwendete § 536b-Akte belegt die einschlägige Kenntnis der Mieterin bei Vertragsschluss." {lateUse with tenantRights := some knowsLeaseLoss},
  demo "GEBRAUCH-ARGLIST-536D" "Der Vermieter beruft sich auf eine Einschränkung für den genau zugeordneten entgangenen Gebrauch. Die verbundene § 536d-Prüfung belegt sein arglistiges Verschweigen gerade bei Vereinbarung der identifizierten Klausel." {lateUse with tenantRights := some lossWithFraud},
  demo "GEBRAUCH-ARGLIST-SPAETERE-BERUFUNG" "Der Vermieter beruft sich nach Zugang der Kündigung auf die bei ihrem Zugang geltende Beschränkung. Die Arglistprüfung ist erst in der späteren Akte zu dieser Berufung verbunden." {lateUse with tenantRights := some laterFraudDefense},
  demo "GEBRAUCH-FREMDE-KENNTNIS" "Die vorhandene Kenntnisakte bezieht sich auf einen anderen Mangel. Ihre entsprechende Anwendbarkeit für den hier geprüften entgangenen Gebrauch bleibt unbelegt." (
    let otherDefect := {obstacle with ref := {obstacle.ref with id := "Fremder Heizungsmangel"}}
    let otherMatter := {obstacleMatter with defect := otherDefect}
    let otherKnowledge := {
      tenantKnowledge with
      matter := otherMatter
      atConclusion := some ⟨otherDefect.ref,key.tenant,10,.yes,.no⟩
    }
    {lateUse with tenantRights := some {knowsLeaseLoss with knowledge := .fromSection536b otherKnowledge}}),
  demo "GEBRAUCH-PROZESSUAL-STREITIG" "Im konkret bezeichneten Verfahren sind rechtzeitige Gebrauchsgewährung und Abhilfe vor dem Fristablauf streitig. Die Beweislastbefunde sind von den materiellen Tatbeständen getrennt." {lateUse with trial := [currentM missing,{currentM missing with question := .timelyCure}]}
    ["Die Verteilung der Beweislast entscheidet die materielle Tatsachenfrage weder positiv noch negativ."],
  demo "SORGFAHR-GEFAEHRDUNG-ABMAHNUNG" "Die Mieterin hat notwendige Sorgfalt gegenüber der Mietsache vernachlässigt. Erhebliche Gefährdung und erhebliche Rechtsbeeinträchtigung sind belegt. Die einschlägige Abmahnung blieb erfolglos." careCase,
  demo "SORGFAHR-ERHEBLICHKEIT-FEHLT" "Der Sorgfaltsverstoß führte ausdrücklich zu keiner erheblichen Gefährdung der Mietsache." {careCase with ground := .lackOfCare {dangers with therebySeriouslyEndangeredThisThing := .no}},
  demo "DRITTGEBRAUCH-UNBEFUGT-AUSSICHTSLOS" "Die tatsächlich belegte Überlassung an Ute ist unbefugt und verletzt die Vermieterrechte erheblich. Ein Abhilfeversuch ist im konkret geprüften Pfad offensichtlich aussichtslos." thirdCase,
  demo "DRITTGEBRAUCH-ERLAUBT" "Die konkrete Überlassung ist vom Vermieter im einschlägigen Umfang nachweislich erlaubt." {thirdCase with ground := .unauthorisedUse {disruptive with permits := {disruptive.permits with approvals := [thirdPermit]}}},
  demo "DRITTGEBRAUCH-ERHEBLICHKEIT-FEHLT" "Die konkrete Nutzung ist nach dem Erlaubnisbefund unbefugt. Ihre erhebliche Beeinträchtigung von Vermieterrechten ist ausdrücklich ausgeschlossen." {thirdCase with
    ground := .unauthorisedUse {disruptive with infringesLandlordRightsSubstantially := .no}},
  demo "DRITTGEBRAUCH-ERLAUBNIS-OFFEN" "Die tatsächliche Drittüberlassung und der erhebliche Eingriff sind festgestellt. Die unvollständige Beweisakte lässt die einschlägige Erlaubnis offen." {thirdCase with
    ground := .unauthorisedUse {disruptive with permits := {disruptive.permits with completeForThisLeaseAndUsage := .unknown}}},
  demo "ABHILFE-BESONDERE-GRUENDE" "Für den entgangenen Gebrauch sind keine Abhilfefrist und keine Abmahnung belegt. Besondere Gründe und eine positive Abwägung für das sofortige Vorgehen wurden rechtlich festgestellt." {lateUse with
    cure := {noSteps missing with specialReasonsForImmediateTermination := .yes,balanceJustifiesProceedingWithoutPriorStep := .yes}},
  demo "ABHILFE-BESONDERE-GRUENDE-OFFEN" "Besondere Gründe sind vorgebracht. Die eigenständige Interessenabwägung für ein sofortiges Vorgehen ohne Abhilfe bleibt offen." {lateUse with
    cure := {noSteps missing with specialReasonsForImmediateTermination := .yes,balanceJustifiesProceedingWithoutPriorStep := .unknown}},
  demo "RUECKSTAND-ZWEI-TERMINE-VOLL" "Zwei aufeinander folgende volle Mietzahlungen sind rückständig und jeweils rechtlich im Verzug. Der Vermieter ist vor der Kündigung nicht befriedigt worden." rentDefaulted,
  demo "RUECKSTAND-VERZUG-AUS-PARAGRAPH-286" "Die beiden tatsächlichen Mietzinsrückstände sind jeweils anhand der identisch zugeordneten, kalendermäßig bestimmten Leistungszeit und der bestehenden Nichtleistung nach § 286 im Verzug." (document rentCase (.consecutiveArrears rentViaDefault)),
  demo "RUECKSTAND-EINE-MONATSMIETE-GENAU" "Für zwei aufeinander folgende Termine ist die Wohnraum-Schwelle nach § 569 Absatz 3 Nummer 1 einschlägig. Der Teilrückstand entspricht genau einer Monatsmiete." (document housingRent (.consecutiveArrears thresholdPair)),
  demo "RUECKSTAND-MEHR-ALS-EINE-MONATSMIETE" "Die Wohnraum-Schwelle ist einschlägig. Der verifizierte Teilrückstand aus zwei aufeinander folgenden Terminen übersteigt eine Monatsmiete um einen Euro." (document housingRent (.consecutiveArrears sufficientPair)),
  demo "RUECKSTAND-DREI-TERMINE-GENAU-ZWEI-MONATE" "Die einschlägigen rechtlich im Verzug befindlichen Mietrückstände reichen über mehr als zwei Zahlungstermine. Ihre Summe erreicht genau zwei Monatsmieten." (document rentCase (.arrearsOverSpan span)),
  demo "RUECKSTAND-MITTELTERMIN-OFFEN" "Ob mit dem erfassten mittleren Betrag Verzug besteht, bleibt offen. Ausschließlich die übrigen belegten Beträge reichen zur Schwelle noch nicht aus." (document rentCase (.arrearsOverSpan missingMiddle)),
  demo "RUECKSTAND-BELEGTE-UNTERGRENZE-REICHT" "Die Beträge zweier auseinander liegender Termine erreichen die gesetzliche Untergrenze bereits. Der Verzug mit dem zusätzlich bezeichneten mittleren Betrag bleibt offen." (
    document rentCase (.arrearsOverSpan {missingMiddle with last := {march with overdueBalance := .found 1000}})),
  demo "RUECKSTAND-FRUEHER-VOLL-BEFRIEDIGT" "Der ganze kündigungsrelevante Rückstand ist vor Zugang der Kündigung rechtlich wirksam und vollständig ausgeglichen worden." {rentDefaulted with previousSatisfaction := ⟨some payment,.yes⟩},
  demo "RUECKSTAND-BEFRIEDIGUNG-ERST-NACHHER" "Die Zahlung erfolgt erst nach Zugang der Kündigung. § 543 Absatz 2 Satz 2 wird auf den früheren Erklärungszeitpunkt bezogen." {rentDefaulted with
    previousSatisfaction := ⟨some {payment with performance := ev "Vollständig gezahlt erst nach Zugang" 61},.yes⟩}
    ["Ein möglicher späterer Wegfall aus anderen gesetzlichen Gründen ist eine eigenständige Prüfung."],
  demo "RUECKSTAND-UNVERZUEGLICHE-AUFRECHNUNG" "Die Mieterin war bereits bei Kündigung in der Lage, die ganze betreffende Mietschuld aufzurechnen. Die wirksame Erklärung nach Zugang erfüllt die einschlägig beurteilte Unverzüglichkeit." rentWithOffset,
  demo "RUECKSTAND-AUFRECHNUNG-MIT-QUELLVERBUND" "Die beiden konkret bezeichneten Mietrückstände können vollständig mit zwei verschiedenen Gegenansprüchen verrechnet werden. Die §§ 387–389-Akten belegen die konkrete Erklärung und Deckung bereits bei der Kündigung." {rentWithOffset with
    subsequentSetoff := ⟨some offsetFromRules,.yes⟩},
  demo "RUECKSTAND-AUFRECHNUNG-NICHT-UNVERZUEGLICH" "Die Aufrechnungserklärung folgt der Kündigung. Die rechtlich maßgebliche Unverzüglichkeit ist ausdrücklich verneint." {rentWithOffset with
    subsequentSetoff := ⟨some {offset with immediatelyAfterNoticeLegallyAssessed := .no},.yes⟩},
  demo "RUECKSTAND-AUFRECHNUNGSPAAR-NICHT-GEDECKT" "Nur eine teilweise Aufrechnung oder eine fremde Forderung würde den geprüften Rückstand nicht nach der konkreten § 543-Schnittstelle vollständig begleichen." {rentDefaulted with
    subsequentSetoff := ⟨some {offsetFromRules with claims := [january.claim]},.yes⟩},
  demo "KUENDIGUNG-ZUGANG-NOCH-OFFEN" "Der materielle Kündigungsgrund ist belegt. Ob die Kündigungserklärung wirksam zugegangen ist, bleibt in der Fallakte offen." {generalCase with declaration := {}} ]

end Examples

def package : Package where
  id := "lease-extraordinary-termination"
  title := "Außerordentliche fristlose Kündigung des Mietverhältnisses"
  cases := Examples.cases

end GermanLegalLean.BGB.LeaseExtraordinaryTermination
