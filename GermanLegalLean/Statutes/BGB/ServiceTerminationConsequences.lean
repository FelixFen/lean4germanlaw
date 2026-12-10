import GermanLegalLean.Statutes.BGB.ExtraordinaryServiceTermination

namespace GermanLegalLean.BGB.ServiceTerminationConsequences

open AvoidanceGrounds (Moment Observation)
open ServiceContracts (ServiceRef)
open ServiceContractDuration (Review dates earlier fact gap)
open ExtraordinaryServiceTermination (ForCause HighTrustService TerminationReview TerminationKey)
open Obligations (Datum)

abbrev partialSource := "bgb.628.1.1.proportionate-fee-for-prior-services"
abbrev lossOfInterestSource := "bgb.628.1.2.no-fee-for-prior-services-that-lose-interest-through-termination"
abbrev restitutionSource := "bgb.628.1.3.recover-prepayment-under-section-346"
abbrev enrichmentSource := "bgb.628.1.3.recover-prepayment-under-enrichment-without-responsibility"
abbrev damagesSource := "bgb.628.2.1.damage-caused-by-breach-inducing-termination"
abbrev jobSearchSource := "bgb.629.1.time-for-job-search-on-request"
abbrev basicCertificateSource := "bgb.630.1.basic-service-certificate-with-duration"
abbrev qualifiedCertificateSource := "bgb.630.2.extend-certificate-to-performance-and-conduct-on-request"
abbrev electronicCertificateSource := "bgb.630.3.electronic-certificate-with-provider-consent"
abbrev tradeActSource := "bgb.630.4.employee-certificate-governed-by-section-109-gewo"

inductive SpecificallyEnded where
  | important (derived : ForCause)
  | trust (derived : HighTrustService)
  deriving Repr

def SpecificallyEnded.review : SpecificallyEnded → TerminationReview
  | .important x => x.review
  | .trust x => x.review

def SpecificallyEnded.derived : SpecificallyEnded → Guard
  | .important x => x.effect
  | .trust x => x.exercised

structure EndingFacts where
  route : SpecificallyEnded
  effectiveEnd : Observation
  endBelongsToThisProvenUnilateralTermination : Evidence := .unknown
  deriving Repr

def EndingFacts.ref (e : EndingFacts) : ServiceRef :=
  e.route.review.relationship.agreement.ref

def EndingFacts.confirmed (e : EndingFacts) (source : String) : Guard :=
  let r := e.route.review
  .all [e.route.derived,
    e.effectiveEnd.seen r.relationship.agreement.asOf "Tatsächliches rechtliches Ende des gekündigten Dienstverhältnisses" [source],
    dates (.occurred r.received) e.effectiveEnd Moment.noLaterThan source
      "Das festgestellte Ende liegt beim oder nach dem rechtlich maßgeblichen Kündigungszugang",
    fact source "Das Ende beruht auf der konkret nachgewiesenen Kündigung nach § 626 oder § 627"
      e.endBelongsToThisProvenUnilateralTermination]

structure PerformancePeriod where
  key : TerminationKey
  began : Observation
  servicesLegallyIdentified : Evidence := .unknown
  deriving Repr

def PerformancePeriod.started (w : PerformancePeriod) (e : EndingFacts) (source : String) : Guard :=
  let r := e.route.review
  if w.key != r.key then gap source "Dienstbeginn ist demselben Dienstvertrag und Kündigungsvorgang zugeordnet"
  else .all [e.confirmed source,
    w.began.seen r.relationship.agreement.asOf "Erbringung der vertraglichen Dienstleistungen wurde aufgenommen" [source],
    dates r.relationship.agreement.concluded w.began Moment.noLaterThan source "Dienstbeginn liegt seit Vertragsschluss",
    dates w.began (.occurred r.received) earlier source "Bei der konkreten Kündigung war die Dienstleistung schon begonnen",
    fact source "Beginn der konkreten versprochenen Dienste ist rechtlich bestimmt" w.servicesLegallyIdentified]

structure PartFee where
  period : PerformancePeriod
  amountCents : Datum Nat := .unknown
  valueIsProportionateToTheServicesActuallyRendered : Evidence := .unknown
  deriving Repr

def PartFee.calculatedBasis (p : PartFee) (e : EndingFacts) : Guard :=
  .all [p.period.started e partialSource,
    fact partialSource "Ein Teilbetrag ist nach dem Umfang der tatsächlich erbrachten früheren Leistungen bestimmt"
      p.valueIsProportionateToTheServicesActuallyRendered,
    p.amountCents.checked "Ausgangswert der bisherigen Dienste in Cent" [partialSource] (fun _ => .top)]

structure TerminationProvocation where
  key : TerminationKey
  conductOfOtherPartyInducedSpecificTermination : Evidence := .unknown
  describingTheIdentifiedConduct : String
  actualConductWasContractuallyWrongful : Evidence := .unknown
  deriving Repr

def TerminationProvocation.induced (p : TerminationProvocation) (e : EndingFacts) (source : String) : Guard :=
  if p.key != e.route.review.key then gap source "Vertragswidriges Verhalten und Kündigung sind einander zugeordnet"
  else .all [
    fact source "Verhalten der jeweils anderen Partei hat gerade diese Kündigung veranlasst"
      p.conductOfOtherPartyInducedSpecificTermination,
    if p.describingTheIdentifiedConduct.isEmpty then
      gap source "Das möglicherweise vertragswidrige Verhalten ist konkret beschrieben"
    else fact source s!"Dieses Verhalten ({p.describingTheIdentifiedConduct}) war vertragswidrig"
      p.actualConductWasContractuallyWrongful]

structure InterestLoss where
  key : TerminationKey
  previousServiceNoLongerOfInterestBecauseOfEnding : Evidence := .unknown
  amountCents : Datum Nat := .unknown
  exactPartOfFeeAttributableToTheInterestLost : Evidence := .unknown
  deriving Repr

def InterestLoss.reduces (loss : InterestLoss) (p : TerminationProvocation) (e : EndingFacts)
    (performance : PerformancePeriod) : Guard :=
  let source := lossOfInterestSource
  let r := e.route.review
  if loss.key != r.key then gap source "Interessenwegfall betrifft die Dienste aus demselben Vertrag und Kündigungsvorgang"
  else .all [performance.started e source,
    fact source "Bisher erbrachte Dienste haben für den anderen Teil infolge gerade dieser Kündigung kein Interesse mehr"
      loss.previousServiceNoLongerOfInterestBecauseOfEnding,
    if r.notice.sender == e.ref.provider then .deny (p.induced e source) else p.induced e source]

def PartFee.remaining (fee : PartFee) (loss : InterestLoss) (p : TerminationProvocation)
    (e : EndingFacts) : Option Nat := do
  if !(fee.calculatedBasis e).established then none else do
    let baseline ← fee.amountCents.value?
    let reduction := loss.reduces p e fee.period
    if reduction.established false then some baseline
    else if reduction.established && loss.exactPartOfFeeAttributableToTheInterestLost == .yes then do
      let amount ← loss.amountCents.value?
      if amount ≤ baseline then some (baseline - amount) else none
    else none

structure AdvanceFee where
  key : TerminationKey
  paid : Observation
  payer : String
  receiver : String
  paidAheadForALaterPeriod : Evidence := .unknown
  refundExtentForServicesAfterTerminationEstablished : Evidence := .unknown
  providerResponsibleForTheTerminationCause : Evidence := .unknown
  deriving Repr

def AdvanceFee.restitutionBasis (f : AdvanceFee) (e : EndingFacts) (work : PerformancePeriod)
    (source : String) : Guard :=
  let r := e.route.review
  if f.key != r.key || f.payer != e.ref.recipient || f.receiver != e.ref.provider then
    gap source "Vorauszahlung gehört zur konkreten Kündigung und zu den bezeichneten Leistungsparteien"
  else .all [work.started e source,
    f.paid.seen r.relationship.agreement.asOf "Die Vergütung für später geschuldete Dienste war tatsächlich vorausgezahlt" [source],
    dates f.paid e.effectiveEnd Moment.noLaterThan source "Vorauszahlung erfolgte vor oder bei dem festgestellten Ende",
    fact source "Vorauszahlung ist rechtlich für eine spätere Dienstzeit abgegrenzt" f.paidAheadForALaterPeriod,
    fact source "Der zurückzugewährende Teil betrifft tatsächlich nicht mehr zu leistende Dienste"
      f.refundExtentForServicesAfterTerminationEstablished]

def AdvanceFee.bySection346 (f : AdvanceFee) (e : EndingFacts) (work : PerformancePeriod) : Guard :=
  .all [f.restitutionBasis e work restitutionSource,
    fact restitutionSource "Der Dienstverpflichtete hat den die konkrete Kündigung auslösenden Umstand zu vertreten"
      f.providerResponsibleForTheTerminationCause]

def AdvanceFee.byEnrichment (f : AdvanceFee) (e : EndingFacts) (work : PerformancePeriod) : Guard :=
  .all [f.restitutionBasis e work enrichmentSource,
    .deny (fact enrichmentSource "Der Dienstverpflichtete hat den die konkrete Kündigung auslösenden Umstand zu vertreten"
      f.providerResponsibleForTheTerminationCause)]

structure EndingDamage where
  key : TerminationKey
  allegedDebtor : String
  injuredParty : String
  impairment : Observation
  lossCausedByTerminationItself : Evidence := .unknown
  deriving Repr

def EndingDamage.recoverable (d : EndingDamage) (p : TerminationProvocation) (e : EndingFacts) : Guard :=
  let r := e.route.review
  if d.key != r.key || d.allegedDebtor != r.notice.recipient || d.injuredParty != r.notice.sender then
    gap damagesSource "Schaden betrifft den Kündigenden und die konkret andere Partei"
  else .all [e.confirmed damagesSource,p.induced e damagesSource,
    d.impairment.seen r.relationship.agreement.asOf "Rechtlich zugeordnete Schadensfolge der Vertragsbeendigung ist aufgetreten" [damagesSource],
    dates (.occurred r.received) d.impairment Moment.noLaterThan damagesSource
      "Der geltend gemachte Aufhebungsschaden ist seit der Kündigung eingetreten",
    fact damagesSource "Gerade die Aufhebung des Dienstverhältnisses hat den bezeichneten Schaden verursacht"
      d.lossCausedByTerminationItself]

structure SearchRequest where
  key : TerminationKey
  id : String
  provider : String
  addressee : String
  received : Observation
  requestedFrom : Moment
  requestedUntil : Moment
  refersToSeekingAnotherServiceRelation : Evidence := .unknown
  amountOfTimeIsReasonableInThisCase : Evidence := .unknown
  longTermRelationshipEstablished : Evidence := .unknown
  deriving Repr

inductive SearchLimit where
  | extraordinary (ending : EndingFacts)
  | otherEffectiveNotice (notice : TerminationKey) (legalEnd : Datum Moment) (established : Evidence)
  deriving Repr

def SearchLimit.duringService (limit : SearchLimit) (q : SearchRequest) (r : TerminationReview) : Guard :=
  let source := jobSearchSource
  let checkEnd (ending : Observation) : Guard := .all [
    dates (.occurred r.received) ending Moment.noLaterThan source
      "Der festgestellte Endzeitpunkt gehört zur schon zugegangenen Kündigung",
    dates (.occurred q.requestedUntil) ending Moment.noLaterThan source
      "Der gesamte beanspruchte Zeitraum liegt vor dem Ende des Dienstverhältnisses"]
  match limit with
  | .extraordinary e =>
    if e.route.review.key != r.key then gap source "Das Ende ist derselben Kündigung zugeordnet"
    else .all [
      e.route.derived,
      .check "Die Kündigungsprüfung ist zum Bewertungszeitpunkt verfügbar"
        (e.route.review.relationship.agreement.asOf.noLaterThan r.relationship.agreement.asOf),
      .check "Die zugrunde gelegten Zugangszeitpunkte stimmen überein"
        (r.received.tick? == e.route.review.received.tick?),
      fact source "Das festgestellte Ende beruht auf der bezeichneten Kündigung"
        e.endBelongsToThisProvenUnilateralTermination,
      checkEnd e.effectiveEnd]
  | .otherEffectiveNotice notice legalEnd confirmed =>
    if notice != r.key then gap source "Der externe Befund betrifft dieselbe Kündigung"
    else .all [fact source "Die andere Kündigungsgrundlage und das rechtlich bestimmte Ende sind belegt" confirmed,
      match legalEnd with
      | .found ending => checkEnd (.occurred ending)
      | .unknown => gap source "Das rechtlich bestimmte Ende ist kalendarisch bekannt"
      | .disputed => fact source "Das rechtlich bestimmte Ende ist streitig" .disputed]

def SearchRequest.timeOwed (q : SearchRequest) (r : TerminationReview) (limit : SearchLimit) : Guard :=
  if q.key != r.key || q.provider != r.relationship.agreement.ref.provider ||
      q.addressee != r.relationship.agreement.ref.recipient then
    gap jobSearchSource "Aufsuchen einer neuen Stelle ist für dasselbe gekündigte Dienstverhältnis beantragt"
  else .all [r.inScope jobSearchSource,
    .check "Das konkrete Verlangen der dienstverpflichteten Partei ist bezeichnet" !q.id.isEmpty,
    q.received.seen r.relationship.agreement.asOf "Verlangen ist der dienstberechtigten Partei zugegangen" [jobSearchSource],
    dates (.occurred r.received) q.received Moment.noLaterThan jobSearchSource
      "Das Verlangen liegt seit wirksamer Kündigung des Dienstverhältnisses vor",
    dates q.received (.occurred q.requestedFrom) Moment.noLaterThan jobSearchSource
      "Der Zeitraum der Stellensuche beginnt nach dem zugeordneten Verlangen",
    .check "Die verlangte Stellensuchzeit hat eine positive Dauer" (earlier q.requestedFrom q.requestedUntil),
    fact jobSearchSource "Das Dienstverhältnis ist rechtlich als dauerndes Verhältnis eingeordnet" q.longTermRelationshipEstablished,
    limit.duringService q r,
    fact jobSearchSource "Die konkrete Zeit wird zur Suche nach einem neuen Dienstverhältnis beansprucht"
      q.refersToSeekingAnotherServiceRelation,
    fact jobSearchSource "Die in diesem Fall beanspruchte Zeit ist angemessen" q.amountOfTimeIsReasonableInThisCase]

structure CertificateReview where
  ref : ServiceRef
  context : Review
  endOfThisRelationship : Observation
  legallyEnded : Evidence := .unknown
  wasLongTerm : Evidence := .unknown
  deriving Repr

def CertificateReview.ended (x : CertificateReview) (source : String) : Guard :=
  x.context.agreement.inCase x.ref source (.all [
    x.endOfThisRelationship.seen x.context.agreement.asOf "Dieses konkrete Dienstverhältnis ist beendet" [source],
    dates x.context.agreement.concluded x.endOfThisRelationship Moment.noLaterThan source
      "Das nachgewiesene Ende gehört zum wirksam begonnenen Dienstverhältnis",
    fact source "Der konkrete Vorgang beendet dieses Dienstverhältnis" x.legallyEnded])

def CertificateReview.civilScope (x : CertificateReview) (source : String) : Guard :=
  .all [x.ended source,x.context.otherService source,
    fact source "Das konkret beendete Dienstverhältnis ist ein dauerndes Verhältnis" x.wasLongTerm]

def CertificateReview.employeeRegime (x : CertificateReview) : Guard :=
  .all [x.ended tradeActSource,x.context.employment tradeActSource]

structure CertificateDemand where
  ref : ServiceRef
  id : String
  requestedBy : String
  receivedBy : String
  received : Observation
  legallyRequestsACertificate : Evidence := .unknown
  requestsCoverageOfPerformanceAndConduct : Evidence := .unknown
  consentToElectronicIssue : Evidence := .unknown
  deriving Repr

def CertificateDemand.qualifies (d : CertificateDemand) (x : CertificateReview) (source : String) : Guard :=
  if d.ref != x.ref || d.requestedBy != x.ref.provider || d.receivedBy != x.ref.recipient then
    gap source "Zeugnisverlangen betrifft gerade die bezeichnete Person und dieses Dienstverhältnis"
  else .all [x.civilScope source,
    .check "Das Verlangen nach Zeugnis ist konkret bezeichnet" !d.id.isEmpty,
    d.received.seen x.context.agreement.asOf "Das konkret bezeichnete Zeugnisverlangen ist zugegangen" [source],
    fact source "Es liegt ein Verlangen nach einem Zeugnis für genau dieses Dienstverhältnis vor"
      d.legallyRequestsACertificate]

def CertificateDemand.basicOwed (d : CertificateDemand) (x : CertificateReview) : Guard :=
  d.qualifies x basicCertificateSource

def CertificateDemand.qualifiedOwed (d : CertificateDemand) (x : CertificateReview) : Guard :=
  .all [d.qualifies x qualifiedCertificateSource,
    fact qualifiedCertificateSource "Die dienstverpflichtete Person verlangt auch Angaben zu Leistung und Führung"
      d.requestsCoverageOfPerformanceAndConduct]

def CertificateDemand.electronicAllowed (d : CertificateDemand) (x : CertificateReview) : Guard :=
  .all [d.qualifies x electronicCertificateSource,
    fact electronicCertificateSource "Die dienstverpflichtete Person hat zur elektronischen Erteilung dieses Zeugnisses eingewilligt"
      d.consentToElectronicIssue]

structure CertificateIssued where
  ref : ServiceRef
  demandId : String
  id : String
  byPerson : String
  toPerson : String
  received : Observation
  coversRelationshipAndActualDuration : Evidence := .unknown
  coversPerformanceAndConduct : Evidence := .unknown
  electronic : Bool
  form : Form.Facts := {}
  deriving Repr

def CertificateIssued.complies (f : CertificateIssued) (d : CertificateDemand) (x : CertificateReview) : Guard :=
  let s := if f.electronic then electronicCertificateSource else basicCertificateSource
  if f.demandId != d.id || f.ref != x.ref || f.byPerson != x.ref.recipient || f.toPerson != x.ref.provider then
    gap s "Erteiltes Zeugnis ist diesem Verlangen und den dort bezeichneten Parteien zugeordnet"
  else .all [d.qualifies x s,
    .check "Zeugnisdokument ist identifiziert und hat erklärungsbezogenen Formbefund" (!f.id.isEmpty && !f.form.declarations.isContract),
    f.received.seen x.context.agreement.asOf "Das konkret bezeichnete Zeugnis ist erteilt" [s],
    dates d.received f.received Moment.noLaterThan s "Das Zeugnis ist dem konkret bezeichneten Verlangen nachgefolgt",
    fact s "Zeugnis benennt das Dienstverhältnis und seine konkrete Dauer" f.coversRelationshipAndActualDuration,
    .any [.deny (fact qualifiedCertificateSource "Leistung und Führung werden verlangt"
        d.requestsCoverageOfPerformanceAndConduct),
      fact qualifiedCertificateSource "Zeugnis umfasst die verlangten Angaben zu Leistung und Führung"
        f.coversPerformanceAndConduct],
    if f.electronic then .all [d.electronicAllowed x,Form.electronicForm f.form] else Form.writtenForm {
      f.form with electronicReplacementExcluded := .yes}]

end GermanLegalLean.BGB.ServiceTerminationConsequences
