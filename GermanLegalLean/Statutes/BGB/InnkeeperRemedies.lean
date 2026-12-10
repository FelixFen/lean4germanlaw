import GermanLegalLean.Statutes.BGB.InnkeeperLiability

namespace GermanLegalLean.BGB.InnkeeperRemedies

open InnkeeperLiability
open CustodyAgreements (sameEvent followsOrCoincides)
open PaidBusinessManagement (fact gap chronology)
open PerformanceBreach (Occurrence)
open Obligations (Datum)

abbrev generalCapSource := "bgb.702.1.1.one-hundred-times-daily-price-between-600-and-3500-euro"
abbrev valueCapSource := "bgb.702.1.1.800-euro-upper-limit-for-money-securities-and-precious-items"
abbrev faultSource := "bgb.702.2.1.1.unlimited-liability-for-fault-of-innkeeper-or-staff"
abbrev acceptedSource := "bgb.702.2.1.2.unlimited-liability-for-actually-accepted-safekeeping"
abbrev refusalSource := "bgb.702.2.1.2.unlimited-liability-after-unlawfully-refused-safekeeping"
abbrev acceptanceDutySource := "bgb.702.3.1.duty-to-take-money-securities-and-valuables-for-safekeeping"
abbrev acceptanceExceptionSource := "bgb.702.3.1.excessive-value-extent-or-danger-excuses-safekeeping"
abbrev packagingSource := "bgb.702.3.2.innkeeper-can-require-closed-or-sealed-container"
abbrev forfeitureSource := "bgb.703.0.1.lapse-without-prompt-notice-after-real-knowledge"
abbrev noLapseCustodySource := "bgb.703.0.2.no-lapse-when-innkeeper-accepted-property-for-safekeeping"
abbrev noLapseFaultSource := "bgb.703.0.2.no-lapse-when-innkeeper-or-staff-was-at-fault"

structure DailyPrice where
  stay : StayRef
  atAssessment : Occurrence
  actualDailyPriceCents : Datum Nat
  isLegallyApplicableDailyAccommodationRate : Evidence := .unknown
  deriving Repr

def DailyPrice.withAmount (r : DailyPrice) (s : Stay) (next : Nat → Guard) : Guard := .all [
  s.bound generalCapSource,
  .check "Tagespreis ist dem Betrieb und genau diesem aufgenommenen Gast zugeordnet" (r.stay == s.ref && !r.atAssessment.name.isEmpty),
  r.atAssessment.observed s.asOf "Konkrete Beurteilung des hier maßgeblichen Beherbergungspreises ist belegt" [generalCapSource],
  fact generalCapSource "Tatsächlich und rechtlich maßgeblicher Beherbergungspreis für einen Tag, in Euro bewertet" r.isLegallyApplicableDailyAccommodationRate,
  r.actualDailyPriceCents.checked "Beherbergungspreis für einen Tag in Euro-Cent" [generalCapSource] next]

def Property.upperCap (p : Property) (next : Nat → Guard) : Guard :=
  match p.kind with
  | .money | .securities | .precious => .all [
    fact valueCapSource "Einordnung als Geld, Wertpapier oder Kostbarkeit ist für die konkrete Sache bestätigt" p.kindActuallyAssignedToItem,
    next 80000]
  | .ordinary | .otherValuable => .all [
    fact generalCapSource "Die genau bezeichnete Sache ist außerhalb der Sondergruppe des Höchstbetrags von 800 Euro eingeordnet" p.kindActuallyAssignedToItem,
    next 350000]
  | .vehicle | .livingAnimal => .bottom
  | .unknown => gap generalCapSource "Rechtliche Einordnung des Gegenstands für die konkrete Haftungshöchstgrenze"
  | .disputed => fact generalCapSource "Einordnung des Gegenstands für die Haftungshöchstgrenze ist streitig" .disputed

def statutoryCap (p : Property) (s : Stay) (daily : DailyPrice) (next : Nat → Guard) : Guard := .all [
  p.bound s generalCapSource,
  Property.upperCap p fun upper => daily.withAmount s fun price => next (min upper (max 60000 (100 * price)))]

structure InnkeeperFault where
  ref : PropertyRef
  lossId : String
  responsible : String
  wasInnkeeperOrActualStaff : Evidence := .unknown
  concretelyCausedThisEventByFault : Evidence := .unknown
  deriving Repr

def InnkeeperFault.unlimited (f : InnkeeperFault) (s : Stay) (d : Damage) : Guard :=
  if f.ref != d.ref || f.ref.stay != s.ref || f.lossId != d.lossId then gap faultSource "Verschulden ist genau diesem Verlust und tatsächlich beteiligten Betrieb zuzuordnen"
  else .all [
    .check "Konkrete verantwortliche Person ist bezeichnet" !f.responsible.isEmpty,
    (if f.responsible == s.ref.innkeeper then .top else
      fact faultSource "Andere Person zählt hinsichtlich der schadensursächlichen Tätigkeit tatsächlich zu den Leuten des bezeichneten Gastwirts"
        f.wasInnkeeperOrActualStaff),
    fact faultSource "Der Verlust oder Schaden ist durch ein rechtlich erhebliches Verschulden genau dieser Person verursacht"
      f.concretelyCausedThisEventByFault]

structure SafeReceipt where
  ref : PropertyRef
  received : Occurrence
  tookCustody : UndertakingActor
  speciallyUndertookThisSafekeeping : Evidence := .unknown
  afterBringingAtSharedMark : Evidence := .unknown
  beforeDamageAtSharedMark : Evidence := .unknown
  deriving Repr

def SafeReceipt.beforeDamage (a : SafeReceipt) (s : Stay) (b : Bringing) (d : Damage) (source : String) : Guard :=
  if a.ref != d.ref || a.ref != b.ref then gap source "Aufbewahrungsakte betrifft einen anderen Gegenstand oder Aufenthalt"
  else .all [
    .check "Tatsächliche Übernahme zur besonderen Aufbewahrung ist einem Ereignis zugeordnet" !a.received.name.isEmpty,
    a.received.observed s.asOf "Das konkret eingebrachte Gut ist tatsächlich zur Aufbewahrung angenommen worden" [source],
    chronology source [s.admitted,b.occurred,a.received,d.occurred],
    followsOrCoincides source "Besondere Aufbewahrung gehört zur tatsächlichen Einbringung dieser Sache"
      b.occurred a.received a.afterBringingAtSharedMark,
    PaidBusinessManagement.ordered source "Besondere Obhut bestand schon vor dem konkret geltend gemachten Schaden"
      a.received d.occurred a.beforeDamageAtSharedMark,
    a.tookCustody.qualifies s source,
    fact source "Der tatsächliche Annahmevorgang begründete die konkrete Aufbewahrung durch den Gastwirt" a.speciallyUndertookThisSafekeeping]

structure OfferForSafekeeping where
  ref : PropertyRef
  point : Occurrence
  offeringGuest : String
  dangerouslyValuable : Evidence := .unknown
  overlargeGivenRankAndSize : Evidence := .unknown
  excessiveValueGivenRankAndSize : Evidence := .unknown
  saidToBeSuitableForActualAcceptance : Evidence := .unknown
  guestRelationshipCoversThisOfferAtItsTime : Evidence := .unknown
  deriving Repr

def OfferForSafekeeping.bound (o : OfferForSafekeeping) (p : Property) (s : Stay) : Guard := .all [
  s.bound acceptanceDutySource,p.bound s acceptanceDutySource,
  .check "Konkretes Angebot zur Aufbewahrung stammt von diesem tatsächlich aufgenommenen Gast und betrifft den genau bezeichneten Gegenstand"
    (o.ref == p.ref && o.offeringGuest == s.ref.guest && !o.point.name.isEmpty),
  o.point.observed s.asOf "Gast bot genau diese Wertsache tatsächlich zur Aufbewahrung an" [acceptanceDutySource],
  chronology acceptanceDutySource [s.admitted,o.point],
  fact acceptanceDutySource "Das konkrete Aufbewahrungsangebot fällt zeitlich unter das gesetzlich erfasste Gastverhältnis"
    o.guestRelationshipCoversThisOfferAtItsTime,
  fact acceptanceDutySource "Die konkrete Sache ist dem Gastwirt bei dieser Beherbergung mit dem Inhalt eines Aufbewahrungsbegehrens wirksam angeboten"
    o.saidToBeSuitableForActualAcceptance]

def OfferForSafekeeping.excepted (o : OfferForSafekeeping) (p : Property) (s : Stay) : Guard := .all [
  o.bound p s,
  .any [fact acceptanceExceptionSource "Genau die angebotene Sache ist gefährlich" o.dangerouslyValuable,
    fact acceptanceExceptionSource "Angebotene Sache ist hinsichtlich Größe und Rang genau dieser Gastwirtschaft von übermäßigem Umfang"
      o.overlargeGivenRankAndSize,
    fact acceptanceExceptionSource "Angebotene Sache ist hinsichtlich Größe und Rang genau dieser Gastwirtschaft von übermäßigem Wert"
      o.excessiveValueGivenRankAndSize]]

def OfferForSafekeeping.acceptanceOwed (o : OfferForSafekeeping) (p : Property) (s : Stay) : Guard := .all [
  o.bound p s,
  (match p.kind with
  | .money | .securities | .precious | .otherValuable => .top
  | .unknown => gap acceptanceDutySource "Einordnung als Geld, Wertpapier, Kostbarkeit oder andere Wertsache"
  | .disputed => fact acceptanceDutySource "Eigenschaft als bei Aufbewahrungsangebot einschlägige Wertsache streitig" .disputed
  | _ => .bottom),
  .deny (o.excepted p s)]

def OfferForSafekeeping.mayRequireSealedContainer (o : OfferForSafekeeping) (p : Property) (s : Stay) : Guard := .all [
  o.acceptanceOwed p s,
  fact packagingSource "Gastwirt darf die Übergabe in einem verschlossenen oder versiegelten Behältnis verlangen" .yes]

inductive ContainerReview where
  | noRequirement (affirmativelyReviewed : Evidence)
  | required (exactlyThisRequirement : Occurrence) (requestedOfGuestBeforeOffer : Evidence)
      (sealedOrClosedContainerUsed : Evidence) (beforeOfferAtSharedMark : Evidence)
  | unknown | disputed
  deriving Repr

def ContainerReview.satisfied (r : ContainerReview) (o : OfferForSafekeeping) (s : Stay) : Guard :=
  match r with
  | .noRequirement valid => fact packagingSource "Gastwirt hat für dieses konkrete Angebot kein bestimmtes Behältnis verlangt" valid
  | .required asked valid used shared => .all [
    asked.observed s.asOf "Konkrete und wirksame Anforderung an das angebotene Behältnis ist belegt" [packagingSource],
    chronology packagingSource [s.admitted,asked,o.point],
    PaidBusinessManagement.ordered packagingSource "Die Anforderung galt bereits, als die konkrete Sache zur Aufbewahrung angeboten wurde"
      asked o.point shared,
    fact packagingSource "Gastwirt hatte vor diesem Angebot rechtlich wirksam ein konkretes verschlossenes oder versiegeltes Behältnis verlangt" valid,
    fact packagingSource "Die zur Aufbewahrung angebotene Sache war tatsächlich in dem verlangten verschlossenen oder versiegelten Behältnis" used]
  | .unknown => gap packagingSource "Anforderung eines Behältnisses und tatsächliche Einhaltung bei genau diesem Angebot"
  | .disputed => fact packagingSource "Behälteranforderung oder Einhaltung ist streitig" .disputed

structure Refusal where
  offer : OfferForSafekeeping
  rejected : Occurrence
  whoRefused : UndertakingActor
  container : ContainerReview
  declinedExactlyThisTendedItem : Evidence := .unknown
  afterOfferAtSharedMark : Evidence := .unknown
  beforeDamageAtSharedMark : Evidence := .unknown
  deriving Repr

def Refusal.unlawfullyRefused (r : Refusal) (p : Property) (s : Stay) (b : Bringing) (d : Damage) : Guard := .all [
  r.offer.acceptanceOwed p s,r.container.satisfied r.offer s,
  .check "Ablehnung und konkreter Schaden betreffen denselben angebotenen Gegenstand"
    (r.offer.ref == d.ref && d.ref == b.ref && !r.rejected.name.isEmpty),
  r.rejected.observed s.asOf "Tatsächliche Ablehnung des Aufbewahrungsangebots ist belegt" [refusalSource],
  chronology refusalSource [s.admitted,b.occurred,r.offer.point,r.rejected,d.occurred],
  PaidBusinessManagement.ordered refusalSource "Ablehnung folgte genau diesem tatsächlichen Aufbewahrungsangebot"
    r.offer.point r.rejected r.afterOfferAtSharedMark,
  PaidBusinessManagement.ordered refusalSource "Ablehnung ist dem konkreten späteren Schaden zeitlich zuzuordnen"
    r.rejected d.occurred r.beforeDamageAtSharedMark,
  r.whoRefused.qualifies s refusalSource,
  fact refusalSource "Tatsächliche Ablehnung betraf genau das rechtlich maßgebliche Angebot zur Aufbewahrung der konkret eingebrachten Sache"
    r.declinedExactlyThisTendedItem]

structure SpecialGrounds where
  attributableFault : Datum (Option InnkeeperFault)
  actuallyTakenForSafekeeping : Datum (Option SafeReceipt)
  refusals : Datum (Option Refusal)
  deriving Repr

def SpecialGrounds.fault (e : SpecialGrounds) (s : Stay) (d : Damage) : Guard :=
  e.attributableFault.checked "Rechtlich festgestelltes kausales Verschulden des Gastwirts oder seiner Leute an demselben Schaden" [faultSource] fun
    | none => .bottom
    | some known => known.unlimited s d

def SpecialGrounds.accepted (e : SpecialGrounds) (s : Stay) (b : Bringing) (d : Damage) : Guard :=
  e.actuallyTakenForSafekeeping.checked "Tatsächlich wirksame Übernahme genau dieser eingebrachten Sache zur besonderen Aufbewahrung" [acceptedSource] fun
    | none => .bottom
    | some a => a.beforeDamage s b d acceptedSource

def SpecialGrounds.refused (e : SpecialGrounds) (p : Property) (s : Stay) (b : Bringing) (d : Damage) : Guard :=
  e.refusals.checked "Rechtlich relevante Ablehnung des einschlägigen Aufbewahrungsangebots" [refusalSource] fun
    | none => .bottom
    | some r => r.unlawfullyRefused p s b d

def SpecialGrounds.custodyEvents (e : SpecialGrounds) (d : Damage) : List Occurrence :=
  match e.actuallyTakenForSafekeeping with
  | .found (some a) => if a.ref == d.ref then [a.received] else []
  | _ => []

def SpecialGrounds.unlimited (e : SpecialGrounds) (p : Property) (s : Stay) (b : Bringing) (d : Damage) : Guard :=
  let refusals := match e.refusals with
    | .found (some r) => if r.offer.ref == d.ref then [r.offer.point,r.rejected] else []
    | _ => []
  let coherent := chronology generalCapSource (d.occurred :: (b.relatedEvents s ++ e.custodyEvents d ++ refusals))
  if !coherent.established then coherent else .any [e.fault s d,e.accepted s b d,e.refused p s b d]

def amountOwed (d : Damage) (p : Property) (s : Stay) (b : Bringing) (causes : ExcludedCauses) (vehicles : VehicleReview)
    (exceptions : SpecialGrounds) (daily : DailyPrice) (next : Nat → Guard) : Guard := .all [
  d.entitlement p s b causes vehicles,
  d.cents.checked "Der dem aufgenommenen Gast entstandene konkret nachgewiesene Schaden in Euro-Cent" [generalCapSource] fun amount => .all [
    .check "Zu ersetzender Schaden ist positiv beziffert" (0 < amount),
    let unbounded := exceptions.unlimited p s b d
    if unbounded.established then .all [unbounded,next amount]
    else if amount ≤ 60000 then .all [fact generalCapSource "Der Schaden liegt innerhalb der gesetzlichen Mindesthöhe der Haftungsgrenze" .yes,next amount]
    else if unbounded.established false then statutoryCap p s daily fun limit => next (min amount limit)
    else
      let belowLimit := statutoryCap p s daily fun limit => .check "Konkreter Schaden unterschreitet auch die maßgebliche Haftungshöchstgrenze" (amount ≤ limit)
      if belowLimit.established then .all [belowLimit,next amount] else unbounded]]

structure Knowledge where
  ref : PropertyRef
  lossId : String
  guest : String
  learned : Occurrence
  reallyKnewOfPreciselyThisDamage : Evidence := .unknown
  afterDamageAtSharedMark : Evidence := .unknown
  deriving Repr

def Knowledge.bound (k : Knowledge) (s : Stay) (d : Damage) : Guard := .all [
  .check "Der tatsächliche Gast erfuhr von genau dem betreffenden Verlust, der Zerstörung oder der Beschädigung"
    (k.ref == d.ref && k.ref.stay == s.ref && k.lossId == d.lossId && k.guest == s.ref.guest && !k.learned.name.isEmpty),
  k.learned.observed s.asOf "Kenntnis des Gastes vom konkreten Verlust oder Schaden ist tatsächlich erwiesen" [forfeitureSource],
  chronology forfeitureSource [s.admitted,d.occurred,k.learned],
  followsOrCoincides forfeitureSource "Kenntnis betrifft den tatsächlich bereits eingetretenen konkreten Schaden"
    d.occurred k.learned k.afterDamageAtSharedMark,
  fact forfeitureSource "Der konkret betroffene Gast hat die maßgebliche tatsächliche Kenntnis erlangt" k.reallyKnewOfPreciselyThisDamage]

structure Report where
  ref : PropertyRef
  lossId : String
  fromGuest : String
  toInnkeeper : String
  reached : Occurrence
  legallyReachedPreciselyThisInnkeeper : Evidence := .unknown
  clearlyComplainedOfPreciselyThisLoss : Evidence := .unknown
  promptlyAfterActualKnowledge : Evidence := .unknown
  afterKnowledgeAtSharedMark : Evidence := .unknown
  deriving Repr

def Report.bound (r : Report) (k : Knowledge) (s : Stay) (d : Damage) : Guard := .all [
  k.bound s d,
  .check "Anzeige an den rechtlich zuständigen Gastwirt ist vom konkreten Gast über genau diesen Schaden erstattet"
    (r.ref == d.ref && r.lossId == d.lossId && r.fromGuest == s.ref.guest && r.toInnkeeper == s.ref.innkeeper && !r.reached.name.isEmpty),
  r.reached.observed s.asOf "Genau diese Schadensanzeige ist rechtlich nachweisbar zugegangen" [forfeitureSource],
  chronology forfeitureSource [s.admitted,d.occurred,k.learned,r.reached],
  followsOrCoincides forfeitureSource "Anzeige über den konkreten Schaden folgt der tatsächlichen Kenntnis"
    k.learned r.reached r.afterKnowledgeAtSharedMark,
  fact forfeitureSource "Schadensanzeige ging dem wirklichen Gastwirt rechtlich zu" r.legallyReachedPreciselyThisInnkeeper,
  fact forfeitureSource "Inhalt der konkret zugegangenen Mitteilung betrifft gerade denselben erlittenen Verlust oder Schaden"
    r.clearlyComplainedOfPreciselyThisLoss]

inductive NoticeReview where
  | reported (notice : Report) (allReportsRelevantToPromptnessVerified : Evidence)
  | noneByPromptTime (legallyTooLateToGivePromptNoticeNow : Evidence) (completeRelevantFile : Evidence)
  | unknown | disputed
  deriving Repr

private def fullyReviewed (known : Evidence) : Guard :=
  if known == .no then gap forfeitureSource "Die Akte ist nicht vollständig. Das Vorliegen einer anderen rechtzeitigen Anzeige bleibt zu prüfen."
  else fact forfeitureSource "Nach vollständig geprüfter Akte ging keine andere einschlägige unverzügliche Anzeige zu" known

def NoticeReview.missed (v : NoticeReview) (k : Knowledge) (s : Stay) (d : Damage) : Guard := .all [
  k.bound s d,
  match v with
  | .reported report complete =>
    let bound := report.bound k s d
    if bound.established then .all [bound,
      .deny (fact forfeitureSource "Die tatsächliche Anzeige war unter den Umständen unverzüglich" report.promptlyAfterActualKnowledge),
      fullyReviewed complete]
    else if bound.established false then gap forfeitureSource "Eine ungeeignete Einzelanzeige schließt eine andere rechtzeitige einschlägige Anzeige nicht aus"
    else bound
  | .noneByPromptTime expired complete => .all [
    fact forfeitureSource "Die rechtlich erforderliche unverzügliche Anzeige ist beim Bewertungszeitpunkt nicht mehr möglich" expired,
    fullyReviewed complete]
  | .unknown => gap forfeitureSource "Tatsächliche Anzeige und Rechtzeitigkeit für den bekannten konkreten Schaden"
  | .disputed => fact forfeitureSource "Rechtzeitige Anzeige des konkret bekannten Schadens ist streitig" .disputed]

def SpecialGrounds.noLapseDespiteMissingNotice (e : SpecialGrounds) (s : Stay) (b : Bringing) (d : Damage) : Guard := .any [
  .all [e.accepted s b d,fact noLapseCustodySource "Tatsächliche Übernahme zur Aufbewahrung erhält die Forderung unabhängig von der Anzeige" .yes],
  .all [e.fault s d,fact noLapseFaultSource "Konkretes Verschulden des Gastwirts oder seiner Leute erhält die Forderung unabhängig von der Anzeige" .yes]]

def claimForfeited (d : Damage) (p : Property) (s : Stay) (b : Bringing) (causes : ExcludedCauses) (vehicles : VehicleReview)
    (grounds : SpecialGrounds) (known : Knowledge) (notice : NoticeReview) : Guard :=
  let noLapse := grounds.noLapseDespiteMissingNotice s b d
  if noLapse.established then .all [d.entitlement p s b causes vehicles,.deny noLapse]
  else
    let reported := match notice with
      | .reported report _ => if report.ref == d.ref && report.lossId == d.lossId then [report.reached] else []
      | _ => []
    let aware := if known.ref == d.ref && known.lossId == d.lossId then [known.learned] else []
    let coherent := chronology forfeitureSource (d.occurred :: (b.relatedEvents s ++ grounds.custodyEvents d ++ aware ++ reported))
    if !coherent.established then coherent else .all [d.entitlement p s b causes vehicles,notice.missed known s d,.deny noLapse]

def recoverableAmount (d : Damage) (p : Property) (s : Stay) (b : Bringing) (causes : ExcludedCauses) (vehicles : VehicleReview)
    (grounds : SpecialGrounds) (daily : DailyPrice) (known : Knowledge) (notice : NoticeReview) (next : Nat → Guard) : Guard := .all [
  amountOwed d p s b causes vehicles grounds daily next,
  .deny (claimForfeited d p s b causes vehicles grounds known notice)]

end GermanLegalLean.BGB.InnkeeperRemedies
