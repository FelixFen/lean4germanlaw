import GermanLegalLean.Statutes.BGB.PaymentFrameworkChange

namespace GermanLegalLean.BGB.PaymentFrameworkExit

open PaidBusinessManagement (fact gap chronology)
open PaymentServiceAgreements (DatedEvent ordered)
open PaymentFrameworkProtection (Application)
open PaymentFrameworkChange (Offer SilenceAgreement SpecialCancellation sameMoment)
open PaymentServiceScope (Reference)
open PaymentInformationRoles (Presentation)
open AvoidanceGrounds (Moment)
open Obligations (Datum)
open PerformanceBreach (Occurrence)

abbrev userSource := "bgb.675h.1.1.user-may-terminate-even-fixed-term"
abbrev capSource := "bgb.675h.1.2.agreed-user-period-over-one-month-ineffective"
abbrev providerSource := "bgb.675h.2.1.provider-termination-only-indefinite-and-agreed"
abbrev minimumSource := "bgb.675h.2.2.provider-notice-period-at-least-two-months"
abbrev formSource := "bgb.675h.2.3.provider-termination-uses-article-248-form"
abbrev apportionSource := "bgb.675h.3.1.regular-charges-only-proportionate-through-contract-end"
abbrev refundSource := "bgb.675h.3.2.refund-proportionate-prepayment-for-later-time"
abbrev noFeeSource := "bgb.675h.4.1.no-fee-agreement-for-termination"

inductive Duration where
  | months (count : Nat)
  | independentlyComparedWithOneCalendarMonth (notLonger : Evidence)
  | unknown | disputed
  deriving Repr

def Duration.withinUserCap (d : Duration) : Guard :=
  match d with
  | .months count => .check "Für den Nutzer ist höchstens ein Kalendermonat vereinbart" (count ≤ 1)
  | .independentlyComparedWithOneCalendarMonth notLonger =>
    fact capSource "Konkrete rechtlich beurteilte Vertragsfrist überschreitet einen Kalendermonat nicht" notLonger
  | .unknown => gap capSource "Vereinbarte Dauer und Zuordnung zur gesetzlichen Monatsgrenze"
  | .disputed => fact capSource "Dauer oder Verhältnis zur Monatsgrenze sind streitig" .disputed

structure UserPeriod where
  scope : Reference
  clause : String
  agreed : Occurrence
  duration : Duration
  agreedForThisUsersOrdinaryTermination : Evidence := .unknown
  deriving Repr

def UserPeriod.bound (p : UserPeriod) (c : PaymentServiceAgreements.Context) : Guard := .all [
  c.framework capSource,
  .check "Nutzerkündigungsfrist betrifft den bestimmten Zahlungsdiensterahmen" (p.scope == c.scope && !p.clause.isEmpty),
  p.agreed.observed c.contract.asOf "Konkrete Kündigungsfrist wurde tatsächlich vereinbart" [capSource],
  chronology capSource [c.contract.concluded,p.agreed],
  fact capSource "Die Abrede ist genau der ordentlichen Nutzerkündigung dieses Rahmenvertrags zugeordnet"
    p.agreedForThisUsersOrdinaryTermination]

def UserPeriod.ineffective (p : UserPeriod) (c : PaymentServiceAgreements.Context) (law : Application) : Guard := .all [
  p.bound c,
  law.inStatutoryForm c ⟨'h',1,2⟩ p.clause p.agreed.atTime,
  .deny p.duration.withinUserCap]

inductive FixedTerm where
  | forAnIndefiniteTerm | fixed | unknown | disputed
  deriving Repr

def FixedTerm.indefinite (d : FixedTerm) : Guard :=
  fact providerSource "Zahlungsdiensterahmenvertrag wurde unbefristet geschlossen"
    (match d with | .forAnIndefiniteTerm => .yes | .fixed => .no | .unknown => .unknown | .disputed => .disputed)

structure ProviderAuthority where
  scope : Reference
  duration : FixedTerm
  consent : Occurrence
  contractIncludesProviderOrdinaryTerminationPower : Evidence := .unknown
  deriving Repr

def ProviderAuthority.allowed (a : ProviderAuthority) (c : PaymentServiceAgreements.Context) (notice : String)
    (atTime : Tick) (law : Application) : Guard := .all [
  c.framework providerSource,
  .check "Ordentliches Anbieterkündigungsrecht gehört genau zu diesem Rahmenvertrag" (a.scope == c.scope),
  law.inStatutoryForm c ⟨'h',2,1⟩ notice atTime,
  a.duration.indefinite,
  a.consent.observed atTime "Anbieterkündigungsrecht wurde bis zur Kündigung konkret vereinbart" [providerSource],
  chronology providerSource [c.contract.concluded,a.consent],
  fact providerSource "Das Recht des Dienstleisters zur ordentlichen Kündigung ist für diesen Rahmen vereinbart"
    a.contractIncludesProviderOrdinaryTerminationPower]

inductive Actor where
  | user | provider
  deriving BEq, Repr

structure Exit where
  scope : Reference
  id : String
  who : Actor
  sender : String
  receiver : String
  delivered : DatedEvent
  contractualEnd : Datum Moment
  otherRequirementsOfThisDeclarationLegallySet : Evidence := .unknown
  afterFrameworkAtSharedMark : Evidence := .unknown
  deriving Repr

def Exit.identified (e : Exit) (c : PaymentServiceAgreements.Context) (source : String) : Guard := .all [
  c.framework source,
  .check "Kündigung bezeichnet denselben Vertrag und die genau zugeordneten Parteien"
    (e.scope == c.scope && !e.id.isEmpty &&
      if e.who == .user then e.sender == c.scope.user && e.receiver == c.scope.serviceProvider
      else e.sender == c.scope.serviceProvider && e.receiver == c.scope.user),
  e.delivered.observed c.contract.asOf "Die konkrete Kündigung ist dem einschlägigen Empfänger zugegangen" source,
  ordered c.contract.concluded e.delivered.event e.afterFrameworkAtSharedMark
    "Erklärung kündigt das bei Zugang bereits bestehende Rahmenvertragsverhältnis" source,
  fact source "Weitere Erklärungsvoraussetzungen und gesetzlicher Zugang sind für genau diese Kündigung geprüft"
    e.otherRequirementsOfThisDeclarationLegallySet,
  e.delivered.localTime.checked "Kalenderzeit der Kündigung" [source] fun reached =>
    e.contractualEnd.checked "Rechtlich bezeichneter Beendigungszeitpunkt dieser Kündigung" [source] fun finish =>
      .check "Beendigungszeitpunkt liegt nicht vor dem Zugang der Kündigung" (reached.noLaterThan finish)]

structure CalendarNoticePeriod where
  scope : Reference
  exitId : String
  clause : String
  exactAnchor : String
  anchorTime : Tick
  earliestLegalEnd : Datum Moment
  periodLegallyDeterminedForThisExactNotice : Evidence := .unknown
  deriving Repr

def CalendarNoticePeriod.permits (p : CalendarNoticePeriod) (e : Exit) (clause source : String) : Guard :=
  if p.scope != e.scope || p.exitId != e.id || p.clause != clause || p.exactAnchor != e.delivered.event.name then
    gap source "Gesetzlich bestimmte Frist bildet genau den Zugang dieser Kündigung ab"
  else .all [
    (if p.anchorTime == e.delivered.event.atTime then .top
     else fact source "Derselben Zugangskennung sind widersprechende Zeiten zugeordnet" .disputed),
    fact source "Die für diese Kündigung maßgebliche Kalenderfrist ist rechtlich bestimmt"
      p.periodLegallyDeterminedForThisExactNotice,
    p.earliestLegalEnd.checked "Frühester zulässiger Beendigungszeitpunkt dieser Kündigung" [source] fun earliest =>
      e.contractualEnd.checked "Rechtlich angesetztes Vertragsende" [source] fun ends =>
        .check "Beendigung wahrt die für genau diese Kündigung maßgebliche Frist" (earliest.noLaterThan ends)]

/-- Die Mindestfrist endet mit Ablauf des zutreffenden Kalendertags. Im Tickmodell
    entspricht der Beginn des Folgetags dem Ende dieses Kalendertages. -/
def Exit.notEarlierThanCalendarMonths (e : Exit) (count : Nat) (source : String) : Guard :=
  e.delivered.localTime.checked "Maßgeblicher rechtlicher Zugang der Kündigung" [source] fun received =>
    e.contractualEnd.checked "Rechtliche Beendigung der Kündigung in örtlicher Kalenderzeit" [source] fun ends =>
      if count == 0 then .check "Ohne Frist gilt frühestens der Zugang der Erklärung" (received.noLaterThan ends)
      else match Deadlines.periodEnd received.day .event (.months count) with
        | .error _ => gap source "Der anhand des tatsächlichen Zugangs bestimmte Ablauf der gesetzlichen Monatsfrist"
        | .ok last =>
          let earliest : Moment := ⟨last.lastDay.addDays 1,0⟩
          .all [
            .fact s!"Mindestzeit endet mit Ablauf des {Deadlines.dateText last.lastDay}" .yes (source :: last.sources),
            .check "Rechtliche Beendigung wahrt die Mindestfrist in Kalendermonaten" (earliest.noLaterThan ends)]

inductive UserTerms where
  | noAgreedPeriod (reviewedComplete : Evidence)
  | agreed (period : UserPeriod) (howThisTermWasObserved : CalendarNoticePeriod)
      (noAlternativePeriodAfterInvalidation : Evidence)
  | unknown | disputed
  deriving Repr

def UserTerms.satisfied (terms : UserTerms) (e : Exit) (c : PaymentServiceAgreements.Context)
    (lawCap : Application) : Guard :=
  match terms with
  | .noAgreedPeriod completeness => fact userSource "Gerade für diesen Vertrag ist positiv festgestellt, dass keine Nutzerkündigungsfrist vereinbart wurde" completeness
  | .agreed p calendar afterInvalidation => .all [p.bound c,
      chronology userSource [c.contract.concluded,p.agreed,e.delivered.event],
      .check "Für diese Kündigung beurteilte Vertragsfrist war schon bei Zugang vereinbart"
        (p.agreed.atTime ≤ e.delivered.event.atTime),
      .any [
        .all [.any [p.duration.withinUserCap,lawCap.provenDeparture c ⟨'h',1,2⟩ p.clause p.agreed.atTime],
          match p.duration with
          | .months count => e.notEarlierThanCalendarMonths count userSource
          | _ => calendar.permits e p.clause userSource],
        .all [p.ineffective c lawCap,
          fact userSource "Nach Wegfall der zu langen Abrede gilt im konkreten Fall keine andere wirksame Frist"
            afterInvalidation]]]
  | .unknown => gap userSource "Wirksam vereinbarte Kündigungsfrist des Nutzers oder belegtes Fehlen einer Abrede"
  | .disputed => fact userSource "Kündigungsfrist des konkret kündigenden Nutzers ist streitig" .disputed

def Exit.byUser (e : Exit) (c : PaymentServiceAgreements.Context) (terms : UserTerms)
    (law lawCap : Application) : Guard := .all [
  e.identified c userSource,
  .check "Zahlungsdienstnutzer kündigt" (e.who == .user),
  law.inStatutoryForm c ⟨'h',1,1⟩ e.id e.delivered.event.atTime,
  terms.satisfied e c lawCap]

def Exit.byProvider (e : Exit) (c : PaymentServiceAgreements.Context) (authority : ProviderAuthority)
    (form : Presentation) (law lawMinimum lawForm : Application) : Guard := .all [
  e.identified c providerSource,
  .check "Erklärung stammt vom Zahlungsdienstleister" (e.who == .provider),
  authority.allowed c e.id e.delivered.event.atTime law,
  chronology providerSource [c.contract.concluded,authority.consent,e.delivered.event],
  lawMinimum.inStatutoryForm c ⟨'h',2,2⟩ e.id e.delivered.event.atTime,
  e.notEarlierThanCalendarMonths 2 minimumSource,
  lawForm.inStatutoryForm c ⟨'h',2,3⟩ e.id e.delivered.event.atTime,
  form.generalForm formSource,
  form.medium.durableOrPaper formSource]

inductive ExitBasis where
  | user (terms : UserTerms) (law lawCap : Application)
  | provider (authority : ProviderAuthority) (form : Presentation)
      (law lawMinimum lawForm : Application)
  | changeResponse (offer : Offer) (agreement : SilenceAgreement) (cancellation : SpecialCancellation) (law : Application)
  | otherLegalTermination (scope : Reference) (exit : String) (legalGround : String)
      (exactTerminationHasBeenEstablished : Evidence)
  deriving Repr

def ExitBasis.operates (b : ExitBasis) (e : Exit) (c : PaymentServiceAgreements.Context) : Guard :=
  match b with
  | .user terms law cap => e.byUser c terms law cap
  | .provider authority form law minimum formLaw => e.byProvider c authority form law minimum formLaw
  | .changeResponse offer agreement cancellation law => .all [
    e.identified c apportionSource,
    .check "Kündigung nutzt genau das dem Dienstleister zugegangene Kündigungsereignis aus § 675g Abs. 2"
      (e.who == .user && e.scope == cancellation.scope && e.delivered.event.name == cancellation.reached.event.name &&
        e.delivered.event.atTime == cancellation.reached.event.atTime),
    cancellation.immediatelyEndsFramework offer agreement c law,
    e.delivered.localTime.checked "Rechtswirksamer Zugang der besonderen Kündigung" [apportionSource] fun received =>
      e.contractualEnd.checked "Vertragsende durch die fristlose Sonderkündigung" [apportionSource] fun ends =>
        .check "Sofortige Beendigung ist zeitgleich mit dem rechtlich maßgeblichen Zugang" (sameMoment received ends)]
  | .otherLegalTermination scope exit legalGround establishedForThisExactCase => .all [
    e.identified c apportionSource,
    .check "Eigenständig geprüfte Kündigung betrifft exakt den bezeichneten Rahmen und Kündigungsvorgang"
      (scope == e.scope && exit == e.id && !legalGround.isEmpty),
    fact apportionSource "Rechtswirksamkeit dieser Kündigung und ihr rechtlicher Endzeitpunkt sind separat festgestellt"
      establishedForThisExactCase]

def Exit.alreadyEnded (e : Exit) (b : ExitBasis) (c : PaymentServiceAgreements.Context) : Guard := .all [
  b.operates e c,
  e.contractualEnd.checked "Tatsächlich rechtlich bestimmtes Ende aus genau dieser Kündigung" [apportionSource] fun ended =>
    .check "Beendigungszeitpunkt ist zum Bewertungszeitpunkt erreicht" (ended.noLaterThan c.evaluated)]

inductive Allocation where
  | exactPerEqualTick (equalTimeUnitsAreLegallyRequiredForThisCharge : Evidence)
  | legallyAssigned (forTimeBeforeEndCents : Nat) (legalAllocationIncludesApplicableRounding : Evidence)
  | unknown | disputed
  deriving Repr

structure RegularCharge where
  scope : Reference
  exitId : String
  id : String
  wholePeriodCents : Datum Nat
  periodBegins : Datum Moment
  periodEnds : Datum Moment
  paidRegularlyUnderThisAgreement : Evidence := .unknown
  servesThisContractDuringTheWholePeriod : Evidence := .unknown
  split : Allocation
  deriving Repr

def RegularCharge.bound (p : RegularCharge) (e : Exit) (c : PaymentServiceAgreements.Context) (b : ExitBasis)
    : Guard := .all [
  e.alreadyEnded b c,
  .check "Regelmäßig erhobenes Entgelt ist genau dem Rahmen und seinem festgestellten Ende zugeordnet"
    (p.scope == e.scope && p.exitId == e.id && !p.id.isEmpty),
  fact apportionSource "Entgelt wird gerade für die bezeichnete Leistung regelmäßig erhoben" p.paidRegularlyUnderThisAgreement,
  fact apportionSource "Abrechnungszeitraum und voller Betrag gehören zu genau diesem regelmäßigen Entgelt"
    p.servesThisContractDuringTheWholePeriod]

def RegularCharge.allocable (p : RegularCharge) (e : Exit) : Datum (Nat × Nat) :=
  match p.wholePeriodCents,p.periodBegins,p.periodEnds,e.contractualEnd with
  | .disputed,_,_,_ | _,.disputed,_,_ | _,_,.disputed,_ | _,_,_,.disputed => .disputed
  | .found cents,.found start,.found finish,.found ended =>
    match start.tick?,finish.tick?,ended.tick? with
    | some startTick,some finishTick,some exitTick =>
      if finishTick ≤ startTick then .disputed
      else if exitTick ≤ startTick then .found (0,cents)
      else if finishTick ≤ exitTick then .found (cents,0)
      else match p.split with
        | .exactPerEqualTick .yes =>
          let duration := finishTick - startTick
          let product := cents * (exitTick - startTick)
          if product % duration == 0 then .found (product / duration, cents - product / duration)
          else .unknown
        | .legallyAssigned amount .yes =>
          if amount ≤ cents then .found (amount,cents - amount) else .disputed
        | .exactPerEqualTick .disputed | .legallyAssigned _ .disputed | .disputed => .disputed
        | _ => .unknown
    | _,_,_ => .unknown
  | _,_,_,_ => .unknown

def RegularCharge.beforeEnd (p : RegularCharge) (e : Exit) (c : PaymentServiceAgreements.Context)
    (b : ExitBasis) (law : Application) : Guard × Option Nat :=
  let g := .all [p.bound e c b,law.inStatutoryForm c ⟨'h',3,1⟩ p.id e.delivered.event.atTime,
    (p.allocable e).checked "Rechtlich bestimmter Anteil bis zum tatsächlich feststehenden Vertragsende" [apportionSource]
      (fun (beforeEnd, later) =>
        fact apportionSource s!"Berechneter Entgeltanteil bis zum Ende beträgt {beforeEnd} Cent, der zeitlich spätere Anteil {later} Cent" .yes)]
  (g,if g.established then (p.allocable e).value?.map Prod.fst else none)

inductive PrepaymentCoverage where
  | allRegularCharges (paidCents : Datum Nat)
  | partiallyAssigned (paidCents : Datum Nat) (postTerminationPortionCents : Datum Nat)
      (exactlyAllocatedToPostTerminationPeriod : Evidence)
  | unknown | disputed
  deriving Repr

structure Prepayment where
  scope : Reference
  regularCharge : String
  paid : DatedEvent
  paidToThisProviderForThisRegularCharge : Evidence := .unknown
  mustBeConsideredAdvancePayment : Evidence := .unknown
  coverage : PrepaymentCoverage
  beforeEndAtSharedMark : Evidence := .unknown
  deriving Repr

private def Prepayment.refundable (p : Prepayment) (d : RegularCharge) (e : Exit) : Datum Nat :=
  match p.coverage,d.wholePeriodCents,d.allocable e with
  | .disputed,_,_ | _,.disputed,_ | _,_,.disputed => .disputed
  | .allRegularCharges (.found paid),.found full,.found (_, afterEnd) =>
    if paid == full then .found afterEnd else .disputed
  | .partiallyAssigned (.found paid) (.found refund) .yes,.found full,.found (_, afterEnd) =>
    if refund ≤ paid && paid ≤ full && refund ≤ afterEnd && paid - refund ≤ full - afterEnd then
      .found refund else .disputed
  | .allRegularCharges .disputed,_,_ | .partiallyAssigned .disputed _ _,_,_
  | .partiallyAssigned _ .disputed _,_,_ | .partiallyAssigned _ _ .disputed,_,_ => .disputed
  | _,_,_ => .unknown

def Prepayment.refundAfterEnd (p : Prepayment) (d : RegularCharge) (e : Exit) (c : PaymentServiceAgreements.Context)
    (b : ExitBasis) (refundLaw : Application) : Guard × Option Nat :=
  let possible := p.refundable d e
  let g := .all [
    d.bound e c b,
    refundLaw.inStatutoryForm c ⟨'h',3,2⟩ d.id e.delivered.event.atTime,
    .check "Vorauszahlung deckt genau dieses regelmäßige Entgelt" (p.scope == d.scope && p.regularCharge == d.id),
    p.paid.observed c.contract.asOf "Vorauszahlung für das konkret bezeichnete Entgelt ist geleistet" refundSource,
    (if p.paid.event.name == e.delivered.event.name && p.paid.event.atTime != e.delivered.event.atTime then
      fact refundSource "Für dieselbe Ereigniskennung der Zahlung und des Kündigungszugangs sind widersprüchliche Zeiten belegt" .disputed
    else .top),
    fact refundSource "Gezahlter Betrag steht genau diesem Dienstleister und dem konkreten Entgeltzeitraum zu"
      p.paidToThisProviderForThisRegularCharge,
    fact refundSource "Konkrete Leistung ist rechtlich Vorauszahlung auf diesen Zeitraum" p.mustBeConsideredAdvancePayment,
    p.paid.localTime.checked "Zeitpunkt der konkreten Vorauszahlung" [refundSource] fun paid =>
      e.contractualEnd.checked "Rechtliches Vertragsende" [refundSource] fun ended =>
        if sameMoment paid ended then
          fact refundSource "Bei gleicher Marke ist die Leistung vor der Beendigung des Vertrags belegt" p.beforeEndAtSharedMark
        else .check "Vorauszahlung ist vor Beendigung erfolgt" (paid.noLaterThan ended),
    possible.checked "Nach Beendigung rechtlich noch unverbrauchter vorausgezahlter Entgeltanteil" [refundSource] fun cents =>
      .check s!"Für die Zeit nach dem Vertragsende sind {cents} Cent positiv vorausgezahlt" (0 < cents)]
  (g,if g.established then possible.value? else none)

structure ExitFee where
  scope : Reference
  id : String
  offeredOrAgreed : Occurrence
  partiesAreProviderAndUser : Evidence := .unknown
  feeChargedForTerminationAsSuch : Evidence := .unknown
  deriving Repr

def ExitFee.prohibited (a : ExitFee) (c : PaymentServiceAgreements.Context) (law : Application) : Guard := .all [
  c.framework noFeeSource,
  .check "Gebührenklausel ist genau diesem Zahlungsdiensterahmen zugeordnet" (a.scope == c.scope && !a.id.isEmpty),
  law.inStatutoryForm c ⟨'h',4,1⟩ a.id a.offeredOrAgreed.atTime,
  a.offeredOrAgreed.observed c.contract.asOf "Vorgesehene oder vereinbarte Kündigungsgebühr ist konkret belegt" [noFeeSource],
  fact noFeeSource "Anbieter soll die Kündigungsgebühr mit dem eigenen Zahlungsdienstnutzer vereinbaren"
    a.partiesAreProviderAndUser,
  fact noFeeSource "Gebühr gilt für die Kündigung des Zahlungsdiensterahmens als solche"
    a.feeChargedForTerminationAsSuch]

end GermanLegalLean.BGB.PaymentFrameworkExit
