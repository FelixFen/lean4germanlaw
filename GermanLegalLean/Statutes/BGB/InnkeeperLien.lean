import GermanLegalLean.Statutes.BGB.InnkeeperLiability
import GermanLegalLean.Statutes.BGB.ModernisationFollowUp

namespace GermanLegalLean.BGB.InnkeeperLien

open InnkeeperLiability
open CustodyAgreements (followsOrCoincides sameEvent)
open PaidBusinessManagement (fact gap chronology)
open PerformanceBreach (Occurrence)
open ModernisationFollowUp (CalendarPolicy DeadlineWindow)
open AvoidanceGrounds (Moment)
open Deadlines (Date)
open Obligations (Datum)

abbrev lienSource := "bgb.704.0.1.innkeepers-lien-for-accommodation-and-covered-guest-services"
abbrev seizureSource := "bgb.704.0.2.unattachable-property-remains-outside-lien"
abbrev removalSource := "bgb.704.0.2.removal-extinguishes-unless-unaware-or-valid-objection"
abbrev objectionSource := "bgb.704.0.2.no-objection-to-ordinary-removal-or-obviously-sufficient-remaining-security"
abbrev stopSource := "bgb.704.0.2.may-stop-removal-without-court-when-entitled-to-object"
abbrev possessSource := "bgb.704.0.2.may-take-possession-of-lien-property-on-guests-final-departure"
abbrev recoverSource := "bgb.704.0.2.claim-return-after-removal-and-possession-after-guests-final-departure"
abbrev lapseSource := "bgb.704.0.2.lien-expires-one-month-after-knowledge-absent-timely-court-claim"
abbrev adequateSecuritySource := "bgb.704.0.2.adequate-security-averts-enforcement"
abbrev releaseItemSource := "bgb.704.0.2.security-for-value-releases-individual-item"
abbrev otherCreditorSource := "bgb.704.0.2.limits-lodging-lien-for-older-periods-against-another-levying-creditor"

inductive ClaimKind where
  | accommodation
  | otherNeeds (serviceSuppliedForThisGuestsNeeds : Evidence)
  | disbursement (wasForAccommodationOrRelevantSupplies : Evidence)
  | unrelated | unknown | disputed
  deriving Repr

structure SecuredClaim where
  stay : StayRef
  id : String
  creditor : String
  debtor : String
  kind : ClaimKind
  attributableAndStillOutstandingAtAssessment : Evidence := .unknown
  deriving Repr

def SecuredClaim.bound (c : SecuredClaim) (s : Stay) : Guard := .all [
  .check "Sicherungsforderung ist dem konkreten Gast, Gastwirt und Aufenthalt zugeordnet"
    (c.stay == s.ref && !c.id.isEmpty && c.creditor == s.ref.innkeeper && c.debtor == s.ref.guest),
  fact lienSource "Genau diese Forderung ist in dem bezeichneten Aufenthalt entstanden und im Bewertungszeitpunkt noch offen"
    c.attributableAndStillOutstandingAtAssessment,
  match c.kind with
  | .accommodation => .top
  | .otherNeeds supplied => fact lienSource "Leistung wurde dem konkret untergebrachten Gast zur Befriedigung seiner Bedürfnisse tatsächlich gewährt" supplied
  | .disbursement covered => fact lienSource "Auslage gehört genau zu einer durch das Gastwirtpfandrecht gesicherten Beherbergungs- oder sonstigen Leistung" covered
  | .unrelated => .bottom
  | .unknown => gap lienSource "Zuordnung zu einer geschützten Forderung aus Beherbergung, Leistungen oder konkreten Auslagen"
  | .disputed => fact lienSource "Rechtliche Einordnung dieser konkreten Schuld für das Gastwirtpfandrecht ist streitig" .disputed]

inductive Seizability where
  | general (legallyAttachableForThisClaim : Evidence)
  | weddingRing (specificallyProvenExemption : Evidence)
  | unknown | disputed
  deriving Repr

def Seizability.allowed (a : Seizability) : Guard :=
  match a with
  | .general established => fact seizureSource "Die tatsächlich eingebrachte Sache gehört nicht zu den rechtlich unpfändbaren Gegenständen" established
  | .weddingRing proven =>
    if proven == .yes then .deny (fact seizureSource "Die konkrete Sache ist ein im Anwendungsbereich des § 811 Abs. 1 Nr. 7 ZPO unpfändbarer Trauring" proven)
    else if proven == .disputed then fact seizureSource "Unpfändbarkeit des bezeichneten Traurings streitig" proven
    else gap seizureSource "Unpfändbarkeit oder andere Pfändungseigenschaft des konkret bezeichneten Rings"
  | .unknown => gap seizureSource "Pfändbarkeit dieser eingebrachten Sache"
  | .disputed => fact seizureSource "Rechtliche Pfändbarkeit dieser eingebrachten Sache ist streitig" .disputed

structure Lien where
  stay : Stay
  property : Property
  brought : Bringing
  debt : SecuredClaim
  belongedToGuestAtRelevantTime : Evidence := .unknown
  seizability : Seizability
  deriving Repr

private def Lien.coversItemAndDebt (p : Lien) : Guard := .all [
  p.brought.introduced p.property p.stay,p.debt.bound p.stay,
  fact lienSource "Die konkret eingebrachte Sache gehörte im für die Pfandentstehung maßgeblichen Zeitpunkt dem aufgenommenen Gast"
    p.belongedToGuestAtRelevantTime]

def Lien.arose (p : Lien) : Guard := .all [p.coversItemAndDebt,p.seizability.allowed]

def Lien.excludedByExemption (p : Lien) : Guard := .all [p.coversItemAndDebt,.deny p.seizability.allowed]

structure Removal where
  ref : PropertyRef
  dueToClaim : String
  id : String
  departureAction : Occurrence
  actuallyRemovedFromTheProtectedPremises : Evidence := .unknown
  afterBringingAtSharedMark : Evidence := .unknown
  usualInTheCircumstances : Evidence := .unknown
  remainingItemsObviouslySuffice : Evidence := .unknown
  innkeeperKnewAtActualRemoval : Evidence := .unknown
  validObjectionWasActuallyMadeBeforeRemoval : Evidence := .unknown
  deriving Repr

def Removal.assigned (r : Removal) (p : Lien) (source : String) : Guard := .all [
  p.arose,
  .check "Entfernungsakte gehört genau zu dieser eingebrachten Sache, Forderung und Gastwirtschaft"
    (r.ref == p.property.ref && r.dueToClaim == p.debt.id && !r.id.isEmpty && !r.departureAction.name.isEmpty),
  r.departureAction.observed p.stay.asOf "Konkret geprüfter Entfernungsvorgang oder tatsächlich belegte Planung seiner Vornahme" [source],
  chronology source (r.departureAction :: p.brought.relatedEvents p.stay),
  followsOrCoincides source "Relevante Entfernung folgt der tatsächlichen Einbringung in diese Gastwirtschaft"
    p.brought.occurred r.departureAction r.afterBringingAtSharedMark]

def Removal.taken (r : Removal) (p : Lien) : Guard := .all [
  r.assigned p removalSource,
  fact removalSource "Konkret bezeichnete Sache wurde tatsächlich aus dem für das Pfandrecht maßgeblichen Bereich entfernt"
    r.actuallyRemovedFromTheProtectedPremises]

def Removal.mayObject (r : Removal) (p : Lien) : Guard := .all [
  r.assigned p objectionSource,
  .deny (.any [
    fact objectionSource "Entfernung entspricht konkret den gewöhnlichen Lebensverhältnissen" r.usualInTheCircumstances,
    fact objectionSource "Die zurückbleibenden Sachen sind als Sicherheit für den Gastwirt offensichtlich ausreichend"
      r.remainingItemsObviouslySuffice])]

def Removal.unaware (r : Removal) : Guard :=
  .deny (fact removalSource "Gastwirt hatte zur Zeit der tatsächlichen Entfernung Kenntnis von genau diesem Vorgang" r.innkeeperKnewAtActualRemoval)

def Removal.effectiveOpposition (r : Removal) (p : Lien) : Guard := .all [
  r.mayObject p,fact removalSource "Gastwirt hat der konkret bevorstehenden Entfernung tatsächlich und rechtlich wirksam widersprochen"
    r.validObjectionWasActuallyMadeBeforeRemoval]

def Removal.preserves (r : Removal) (p : Lien) : Guard := .all [r.taken p,.any [r.unaware,r.effectiveOpposition p]]

def Removal.extinguishes (r : Removal) (p : Lien) : Guard := .all [r.taken p,.deny (.any [r.unaware,r.effectiveOpposition p])]

structure Security where
  ref : PropertyRef
  claim : String
  provided : Occurrence
  forThisInnkeepersLien : Evidence := .unknown
  adequateForConcreteClaim : Evidence := .unknown
  effectiveProvidedCents : Datum Nat
  legallyConfirmedItemValueCents : Datum Nat
  deriving Repr

def Security.bound (g : Security) (p : Lien) (source : String) : Guard := .all [
  p.arose,
  .check "Sicherheitsleistung betrifft genau dieselbe Sache, Sicherungsforderung und den tatsächlichen Pfandgläubiger"
    (g.ref == p.property.ref && g.claim == p.debt.id && !g.provided.name.isEmpty),
  g.provided.observed p.stay.asOf "Konkrete Sicherheit ist tatsächlich geleistet worden" [source],
  chronology source (g.provided :: p.brought.relatedEvents p.stay),
  fact source "Sicherheit ist rechtlich wirksam für die genau bezeichnete Position dieses Gastwirtpfandrechts gestellt"
    g.forThisInnkeepersLien]

def Security.averts (g : Security) (p : Lien) : Guard := .all [
  g.bound p adequateSecuritySource,
  fact adequateSecuritySource "Gestellte Sicherheit deckt die tatsächlich zu sichernde Forderung rechtlich ausreichend" g.adequateForConcreteClaim]

def Security.releasesItem (g : Security) (p : Lien) : Guard := .all [
  g.bound p releaseItemSource,
  g.legallyConfirmedItemValueCents.checked "Rechtlich bestätigter Wert der genau bezeichneten eingebrachten Sache in Euro-Cent" [releaseItemSource] fun value =>
    g.effectiveProvidedCents.checked "Höhe der tatsächlich wirksam gestellten Sicherheit in Euro-Cent" [releaseItemSource] fun amount =>
      .check "Leistung deckt den rechtlich ermittelten Wert der konkreten Sache" (0 < value && value ≤ amount)]

inductive SecurityReview where
  | noSecurity (affirmativelyAbsent : Evidence)
  | given (details : Security) (effectiveAtTheActAtSharedMark : Evidence := .unknown)
  | unknown | disputed
  deriving Repr

def SecurityReview.doesNotBar (r : SecurityReview) (p : Lien) : Guard :=
  match r with
  | .noSecurity known =>
    if known == .no then gap adequateSecuritySource "Ob eine konkrete wirksame Sicherung die beanspruchte Geltendmachung abwendet"
    else fact adequateSecuritySource "Eine die konkrete Ausübung oder das Pfandrecht beseitigende Sicherheit ist nach vollständig geprüfter Akte nicht gestellt" known
  | .given g _ =>
    if g.ref != p.property.ref || g.claim != p.debt.id then gap adequateSecuritySource "Sicherungsakte gehört nicht zu genau diesem Gastwirtspfandrecht"
    else .deny (.any [g.averts p,g.releasesItem p])
  | .unknown => gap adequateSecuritySource "Sicherheit für die konkrete Sache oder tatsächlich gesicherte Forderung"
  | .disputed => fact adequateSecuritySource "Abwendung oder Freigabe durch die geltend gemachte Sicherheit ist streitig" .disputed

def SecurityReview.doesNotBarAt (r : SecurityReview) (p : Lien) (event : Occurrence) : Guard :=
  match r with
  | .given g shared =>
    if g.ref != p.property.ref || g.claim != p.debt.id then gap adequateSecuritySource "Sicherungsakte gehört nicht zu genau dieser Pfandposition"
    else
      let coherent := chronology adequateSecuritySource [g.provided,event]
      if !coherent.established then coherent
      else if g.provided.atTime > event.atTime then
        fact adequateSecuritySource "Die vorgelegte wirksame Sicherheit wurde erst nach dem konkret geprüften Vorgang geleistet" .yes
      else if g.provided.atTime == event.atTime then
        if shared == .yes then r.doesNotBar p
        else if shared == .no then fact adequateSecuritySource "Die Sicherheit wirkte beim maßgeblichen Schritt der gemeinsamen Zeitmarke noch nicht" .yes
        else fact adequateSecuritySource "Rechtliche Reihenfolge von Sicherung und konkret beanspruchter Maßnahme bei gleicher Marke"
          shared
      else r.doesNotBar p
  | _ => r.doesNotBar p

def Removal.mayPreventWithoutCourt (r : Removal) (p : Lien) (security : SecurityReview) : Guard := .all [
  r.assigned p stopSource,r.mayObject p,security.doesNotBarAt p r.departureAction]

def Lien.finalDepartureBefore (p : Lien) (act : Occurrence) (shared : Evidence) (source : String) : Guard :=
  p.stay.withEnd source fun
    | none => .check "Der konkrete Gast ist noch nicht endgültig ausgezogen" false
    | some endOfStay => .all [chronology source [p.brought.occurred,endOfStay,act],
      followsOrCoincides source "Besitzbezogener Vorgang gehört zum tatsächlich beendeten Aufenthalt"
        endOfStay act shared]

def Removal.mayTakePossessionOnDeparture (r : Removal) (p : Lien) (security : SecurityReview)
    (sameRelevantDeparture : Evidence) (departureAtSharedMark : Evidence) : Guard := .all [
  r.assigned p possessSource,security.doesNotBarAt p r.departureAction,
  p.finalDepartureBefore r.departureAction departureAtSharedMark possessSource,
  fact possessSource "Konkrete Besitznahme erfolgt beim rechtlich einschlägigen endgültigen Auszug dieses Gastes"
    sameRelevantDeparture]

structure DatedMark where
  event : Occurrence
  localTime : Datum Moment
  deriving Repr

def DatedMark.bound (d : DatedMark) (p : Lien) (source : String) : Guard := .all [
  .check "Exaktes Ereignis zur kalendarischen Bewertung ist bezeichnet" !d.event.name.isEmpty,
  d.event.observed p.stay.asOf "Das bezeichnete lokale Ereignis ist tatsächlich nachgewiesen" [source],
  d.localTime.checked "Tatsächlich zugeordnete kalendarische Zeit" [source] fun localTime =>
    match localTime.tick? with
    | some tick => .check "Kalenderzeit stimmt mit dem tatsächlichen Ereignis überein" (tick == d.event.atTime)
    | none => gap source "Belegte Zeitmarke außerhalb der abgebildeten Kalenderspanne"]

structure CourtClaim where
  ref : PropertyRef
  assertedForRemoval : String
  securedDebt : String
  applicant : String
  courtFile : String
  asserted : DatedMark
  legallyAssertedClaimForSameThingBeforeCourt : Evidence := .unknown
  afterRemovalAtSharedMark : Evidence := .unknown
  deriving Repr

def CourtClaim.bound (a : CourtClaim) (p : Lien) (r : Removal) : Guard :=
  if a.ref != p.property.ref || a.assertedForRemoval != r.id || a.securedDebt != p.debt.id || a.applicant != p.stay.ref.innkeeper then
    gap lapseSource "Gerichtsakte gehört zum Anspruch auf dieselbe entfernte Sache zwischen den konkret beteiligten Personen"
  else .all [
    .check "Tatsächliche gerichtliche Geltendmachung ist einer Verfahrenskennung zugewiesen" !a.courtFile.isEmpty,
    a.asserted.bound p lapseSource,
    chronology lapseSource [r.departureAction,a.asserted.event],
    PaidBusinessManagement.ordered lapseSource "Gerichtsakt beansprucht Rückführung oder Besitz nach der konkret erfolgten Entfernung"
      r.departureAction a.asserted.event a.afterRemovalAtSharedMark,
    fact lapseSource "Die konkrete Maßnahme stellt die gerichtliche Geltendmachung gerade dieses Anspruchs dar"
      a.legallyAssertedClaimForSameThingBeforeCourt]

structure RecoveryWindow where
  ref : PropertyRef
  removal : String
  firstKnowledge : DatedMark
  thisIsFirstLegallyRelevantKnowledgeOfThisRemoval : Evidence := .unknown
  coexistenceAtSharedMark : Evidence := .unknown
  calendricalPolicy : CalendarPolicy
  asserted : Datum (Option CourtClaim)
  allClaimsWithinWindowReviewed : Evidence := .unknown
  assessed : Moment
  legalRemovalTime : Datum Moment := .unknown
  deriving Repr

def RecoveryWindow.withDeadline (w : RecoveryWindow) (r : Removal) (p : Lien) (next : DeadlineWindow → Guard) : Guard := .all [
  .check "Kenntnisbeleg und kalendarische Prüfung betreffen dieselbe Entfernung, Sache und Datenakte"
    (w.ref == p.property.ref && w.removal == r.id && w.assessed.tick? == some p.stay.asOf),
  w.firstKnowledge.bound p lapseSource,
  chronology lapseSource [p.brought.occurred,r.departureAction,w.firstKnowledge.event],
  followsOrCoincides lapseSource "Festgestellte Kenntnis betrifft gerade die konkrete bereits erfolgte Entfernung"
    r.departureAction w.firstKnowledge.event w.coexistenceAtSharedMark,
  (if (r.innkeeperKnewAtActualRemoval == .no &&
        (w.firstKnowledge.event.atTime < r.departureAction.atTime || sameEvent w.firstKnowledge.event r.departureAction ||
          (w.firstKnowledge.event.atTime == r.departureAction.atTime && w.coexistenceAtSharedMark == .no))) ||
      (r.innkeeperKnewAtActualRemoval == .yes && w.firstKnowledge.event.atTime != r.departureAction.atTime) then
    fact lapseSource "Positive Zeitangaben in Entfernungs- und Kenntnisakten widersprechen sich" .disputed else .top),
  fact lapseSource "Erstmalige rechtlich erhebliche Kenntnis genau dieser Entfernung ist für den Gastwirt festgestellt"
    w.thisIsFirstLegallyRelevantKnowledgeOfThisRemoval,
  w.firstKnowledge.localTime.checked "Datum der erstmaligen tatsächlichen Kenntnis von der konkreten Entfernung" [lapseSource] fun knowledge =>
    match Deadlines.periodEnd knowledge.day .event (.months 1) with
    | .ok raw => next ⟨raw,w.calendricalPolicy⟩
    | .error _ => gap lapseSource "Kalendarisch bestimmtes Fristende einen Monat nach konkreter Kenntnis"]

private def RecoveryWindow.courtPreserved (w : RecoveryWindow) (r : Removal) (p : Lien) (deadline : DeadlineWindow) : Guard :=
  let reviewed :=
    if w.allClaimsWithinWindowReviewed == .no then gap lapseSource "Eine ausdrücklich unvollständige Gerichtsakte erlaubt keine abschließende Fristaussage"
    else fact lapseSource "Gerichtsakte bezüglich dieses Anspruchs und Fristablaufs ist vollständig geprüft" w.allClaimsWithinWindowReviewed
  w.asserted.checked "Gerichtliche Geltendmachung des konkret betroffenen Herausgabe- oder Besitzanspruchs" [lapseSource] fun
    | none => .deny reviewed
    | some a =>
      let due := .all [a.bound p r,chronology lapseSource [r.departureAction,w.firstKnowledge.event,a.asserted.event],
        a.asserted.localTime.checked "Tatsächliche Zeit der maßgeblichen gerichtlichen Geltendmachung" [lapseSource] fun actual => deadline.timely actual lapseSource]
      if due.established false then
        if reviewed.established then due else reviewed
      else due

def RecoveryWindow.lapsed (w : RecoveryWindow) (r : Removal) (p : Lien) : Guard := .all [
  r.preserves p,
  (match w.legalRemovalTime with
  | .found removed =>
    let earliest := (Deadlines.periodEnd removed.day .event (.months 1)).toOption
    if w.ref == p.property.ref && w.removal == r.id && removed.tick? == some r.departureAction.atTime &&
       w.assessed.tick? == some p.stay.asOf && earliest.any (fun raw => compare w.assessed.day raw.lastDay != .gt) then
      .check "Der gesetzliche Monat kann seit der exakt belegten Entfernung noch nicht abgelaufen sein" false
    else w.withDeadline r p fun deadline => .all [deadline.elapsed w.assessed lapseSource,.deny (w.courtPreserved r p deadline)]
  | _ => w.withDeadline r p fun deadline => .all [deadline.elapsed w.assessed lapseSource,.deny (w.courtPreserved r p deadline)])]

def RecoveryWindow.preservedByCourt (w : RecoveryWindow) (r : Removal) (p : Lien) : Guard := .all [
  r.preserves p,w.withDeadline r p (w.courtPreserved r p)]

def RecoveryWindow.mayRecover (w : RecoveryWindow) (r : Removal) (p : Lien) (security : SecurityReview) : Guard := .all [
  r.preserves p,security.doesNotBar p,.deny (w.lapsed r p),
  fact recoverSource "Gastwirt darf Herausgabe zum Zweck der Rückführung an den konkret betroffenen Ort verlangen" .yes]

structure PossessionDemand where
  ref : PropertyRef
  removal : String
  securedDebt : String
  partyDemanding : String
  againstParty : String
  assertedAt : Occurrence
  directedAtCurrentPossessorOfThisItem : Evidence := .unknown
  contentEstablishesPreciselyThisClaim : Evidence := .unknown
  afterRemovalAtSharedMark : Evidence := .unknown
  afterDepartureAtSharedMark : Evidence := .unknown
  deriving Repr

def RecoveryWindow.mayDemandPossession (w : RecoveryWindow) (r : Removal) (p : Lien) (security : SecurityReview)
    (demand : PossessionDemand) : Guard := .all [
  w.mayRecover r p security,
  .check "Besitzverlangen stammt vom konkreten Gastwirt und ist gerade der benannten Entfernung und Sache zugeordnet"
    (demand.ref == p.property.ref && demand.removal == r.id && demand.securedDebt == p.debt.id &&
      demand.partyDemanding == p.stay.ref.innkeeper && !demand.againstParty.isEmpty && demand.againstParty != demand.partyDemanding),
  demand.assertedAt.observed p.stay.asOf "Genau dieses konkrete Besitzverlangen ist tatsächlich erklärt" [recoverSource],
  chronology recoverSource [p.brought.occurred,r.departureAction,demand.assertedAt],
  PaidBusinessManagement.ordered recoverSource "Konkretes Besitzverlangen wurde erst nach der betroffenen Entfernung erklärt"
    r.departureAction demand.assertedAt demand.afterRemovalAtSharedMark,
  p.finalDepartureBefore demand.assertedAt demand.afterDepartureAtSharedMark recoverSource,
  fact recoverSource "Verlangen richtet sich gegen den tatsächlichen Verpflichteten als konkreten Besitzer dieser Sache" demand.directedAtCurrentPossessorOfThisItem,
  fact recoverSource "Geltend gemacht ist gerade der konkrete gesetzliche Besitzanspruch" demand.contentEstablishesPreciselyThisClaim,
  fact recoverSource "Nach endgültigem Auszug umfasst der Anspruch auch die Überlassung des Besitzes" .yes]

structure CreditorLevy where
  ref : PropertyRef
  otherCreditor : String
  enforcementFile : String
  levied : DatedMark
  legallyLeviedForThisCreditor : Evidence := .unknown
  lienStillBurdenedThisItemAtLevy : Evidence := .unknown
  afterBringingAtSharedMark : Evidence := .unknown
  deriving Repr

structure ClaimTimeSlice where
  claim : String
  fromDay : Date
  untilExclusive : Date
  partClearlyAttributableToThisPeriod : Evidence := .unknown
  legallyInAnnualBarScope : Evidence := .unknown
  deriving Repr

def CreditorLevy.blocksThisEarlierPart (l : CreditorLevy) (p : Lien) (q : ClaimTimeSlice) : Guard := .all [
  p.arose,
  .check "Drittpfändung erfasst genau dieselbe Sache, den anderen Gläubiger und die bezeichnete Forderungsposition"
    (l.ref == p.property.ref && q.claim == p.debt.id && !l.otherCreditor.isEmpty && l.otherCreditor != p.stay.ref.innkeeper &&
      l.otherCreditor != p.stay.ref.guest && !l.enforcementFile.isEmpty),
  l.levied.bound p otherCreditorSource,
  chronology otherCreditorSource (l.levied.event :: p.brought.relatedEvents p.stay),
  followsOrCoincides otherCreditorSource "Drittpfändung betrifft die bereits diesem Gastwirtspfandrecht unterworfene Sache"
    p.brought.occurred l.levied.event l.afterBringingAtSharedMark,
  fact otherCreditorSource "Drittpfändung ist rechtlich wirksam für den genau bestimmten anderen Gläubiger erfolgt" l.legallyLeviedForThisCreditor,
  fact otherCreditorSource "Die konkret gepfändete Sache unterlag dem Gastwirtspfandrecht tatsächlich zur Pfändungszeit" l.lienStillBurdenedThisItemAtLevy,
  fact otherCreditorSource "Die konkret zugeordnete Beherbergungsforderung oder entsprechend zu beurteilende Position fällt in den gesetzlich vergleichbaren Bereich"
    q.legallyInAnnualBarScope,
  fact otherCreditorSource "Geprüfter Anspruchsteil gehört genau zu der tatsächlich geltend gemachten Leistungszeit" q.partClearlyAttributableToThisPeriod,
  .check "Rechtlich zugeordneter Abschnitt der Forderung hat eine positive Dauer" (compare q.fromDay q.untilExclusive == .lt),
  l.levied.localTime.checked "Tag unmittelbar maßgeblicher konkreter Pfändung" [otherCreditorSource] fun whenLevied =>
    let boundary := whenLevied.day.subYearsClip 1
    if compare q.untilExclusive boundary != .gt then
      fact otherCreditorSource "Älterer Forderungsteil kann gegenüber genau diesem pfändenden Gläubiger nicht mit Gastwirtpfandrecht geltend gemacht werden" .yes
    else if compare q.fromDay boundary != .lt then
      .check "Der konkrete Forderungsabschnitt liegt nicht vor der relativen Jahresgrenze" false
    else gap otherCreditorSource "Vor und nach der relativen Jahresgrenze liegende Forderungsteile müssen konkret getrennt zugeordnet werden"]

end GermanLegalLean.BGB.InnkeeperLien
