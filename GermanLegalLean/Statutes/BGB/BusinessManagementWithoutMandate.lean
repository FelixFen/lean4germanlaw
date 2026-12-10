import GermanLegalLean.Statutes.BGB.PaidBusinessManagement
import GermanLegalLean.Statutes.BGB.Capacity

namespace GermanLegalLean.BGB.BusinessManagementWithoutMandate

open PaidBusinessManagement (fact gap chronology)
open PerformanceBreach (Occurrence)
open Obligations (Datum)

abbrev managementSource := "bgb.677.0.1.conduct-for-true-principal-under-interest-and-actual-or-presumed-will"
abbrev takeoverLiabilitySource := "bgb.678.0.1.damage-from-takeover-against-recognizable-will"
abbrev publicDutySource := "bgb.679.0.1.disregard-opposition-to-timely-duty-in-public-interest"
abbrev maintenanceSource := "bgb.679.0.1.disregard-opposition-to-timely-statutory-maintenance"
abbrev emergencySource := "bgb.680.0.1.imminent-danger-purpose-limits-responsibility-to-intent-and-gross-negligence"
abbrev incapacitySource := "bgb.682.0.1.incapable-or-limited-manager-responsibility-only-in-tort-and-enrichment"
abbrev appropriationSource := "bgb.687.2.1.principal-can-assert-designated-claims-in-knowing-appropriation"

structure Ref where
  operation : String
  principal : String
  manager : String
  subject : String
  deriving BEq, Repr

def Ref.identified (r : Ref) : Guard := .check "Das Geschäft sowie der tatsächlich betroffene Geschäftsherr und der Geschäftsführer sind bezeichnet"
  (!r.operation.isEmpty && !r.subject.isEmpty && !r.principal.isEmpty && !r.manager.isEmpty && r.principal != r.manager)

structure Point where
  ref : Ref
  event : Occurrence
  deriving Repr

def sameEvent (left right : Occurrence) : Bool := left.name == right.name && left.atTime == right.atTime

def earlierOrSame (source label : String) (before after : Occurrence) (atSharedMark : Evidence) : Guard :=
  if before.name == after.name then
    if sameEvent before after then .top else fact source "Die identische Ereigniskennung ist zu verschiedenen Zeiten bestätigt" .disputed
  else PaidBusinessManagement.ordered source label before after atSharedMark

def Point.bound (p : Point) (r : Ref) (asOf : Tick) (source label : String) : Guard := .all [
  .check "Feststellung gehört genau zu der bezeichneten Geschäftsführung" (p.ref == r && !p.event.name.isEmpty),
  p.event.observed asOf label [source]]

inductive BusinessRelation where
  | objectivelyForeign (assignedToActualPrincipal : Evidence)
  | alsoForeign (includesActualPrincipalsAffair : Evidence)
  | neutralButTreatedForAnother (legalCharacterizationAsForeign : Evidence)
  | entirelyOwn (verified : Evidence)
  | unknown | disputed
  deriving Repr

def BusinessRelation.foreign (b : BusinessRelation) (source : String) : Guard :=
  match b with
  | .objectivelyForeign established => fact source "Das konkret besorgte Geschäft fällt in den rechtlichen oder tatsächlichen Bereich des bezeichneten Geschäftsherrn" established
  | .alsoForeign established => fact source "Das Geschäft betrifft trotz eigenen Interesses auch eine konkret zugeordnete Angelegenheit des bezeichneten Geschäftsherrn" established
  | .neutralButTreatedForAnother established => fact source "Das neutrale Geschäft ist nach gesonderter rechtlicher Beurteilung diesem fremden Aufgabenbereich zugeordnet" established
  | .entirelyOwn known =>
    if known == .yes then .deny (fact source "Die Angelegenheit ist nachweislich ausschließlich eine eigene" known)
    else if known == .disputed then fact source "Eigennatur der Angelegenheit streitig" known
    else gap source "Ob die behandelte Angelegenheit rechtlich dem bezeichneten Geschäftsherrn zugeordnet ist"
  | .unknown => gap source "Fremdheit des konkret übernommenen Geschäfts"
  | .disputed => fact source "Rechtliche Zuordnung der Geschäftsangelegenheit ist streitig" .disputed

structure AuthorityReview where
  mandateAbsent : Evidence := .unknown
  otherAuthorityAbsent : Evidence := .unknown
  deriving Repr

def AuthorityReview.absent (a : AuthorityReview) (source : String) : Guard := .all [
  fact source "Der konkret betroffene Geschäftsherr erteilte keinen das Geschäft tragenden Auftrag" a.mandateAbsent,
  fact source "Eine sonstige gegenüber dem Geschäftsherrn bestehende Befugnis fehlt für genau diese Tätigkeit" a.otherAuthorityAbsent]

inductive Intention where
  | forAnother (assumedPrincipal : Datum String) (foreignPurposeEstablished : Evidence)
  | believedEntirelyOwn (affirmativelyBelieved : Evidence)
  | treatedAsOwn (knowinglyLackedAuthority : Evidence)
  | unknown | disputed
  deriving Repr

structure Management where
  ref : Ref
  undertook : Occurrence
  asOf : Tick
  relation : BusinessRelation
  authority : AuthorityReview
  intention : Intention
  pinnedCivilLawApplies : Evidence := .unknown
  deriving Repr

def Management.actualForeignBusiness (m : Management) (source : String) : Guard := .all [
  m.ref.identified,
  ({ref := m.ref,event := m.undertook} : Point).bound m.ref m.asOf source "Konkrete Geschäftsübernahme ist tatsächlich erfolgt",
  fact source "Das gepinnte deutsche Zivilrecht ist für diese Geschäftsführung zeitlich und sachlich anwendbar" m.pinnedCivilLawApplies,
  m.relation.foreign source]

def Management.physical (m : Management) (source : String) : Guard := .all [
  m.actualForeignBusiness source,m.authority.absent source]

def Management.foreignPurpose (m : Management) (believed : Datum String) (established : Evidence) (source : String) : Guard :=
  match believed with
  | .found named =>
    if named == m.ref.manager && established == .yes then
      fact source "Behaupteter Wille zur Fremdgeschäftsführung widerspricht der positiv bezeichneten eigenen Person als Ziel" .disputed
    else .all [.check "Bezeichnete angenommene Person hat eine identifizierte Rolle" !named.isEmpty,
      fact source "Das Geschäft wurde mit rechtlich erheblichem Fremdgeschäftsführungswillen besorgt" established]
  | .unknown => fact source "Fremdgeschäftsführungswille ist unabhängig von der konkreten fremden Identität beurteilbar" established
  | .disputed => fact source "Tatsächlich gemeinte Person und Zuordnung des Geschäfts sind streitig" .disputed

def Management.genuine (m : Management) (source : String) : Guard := .all [m.physical source,
  match m.intention with
  | .forAnother believed known => m.foreignPurpose believed known source
  | .believedEntirelyOwn known =>
    if known == .yes then .deny (fact source "Der Geschäftsführer hielt das Fremdgeschäft tatsächlich für sein eigenes" known)
    else if known == .disputed then fact source "Irrtum über die Fremdheit des Geschäfts streitig" known
    else gap source "Fremdgeschäftsführungswille in genau dieser Sache"
  | .treatedAsOwn _ => .check "Das fremde Geschäft wurde gerade als eigenes behandelt" false
  | .unknown => gap source "Fremdgeschäftsführungswille im konkreten Geschäft"
  | .disputed => fact source "Ob der Geschäftsführer die Angelegenheit für einen anderen besorgt hat, ist streitig" .disputed]

def Management.knowingAppropriation (m : Management) : Guard := .all [m.physical appropriationSource,
  match m.relation with
  | .neutralButTreatedForAnother _ => gap appropriationSource "Rechtliche Fremdheit des für § 687 Abs. 2 behaupteten neutralen Geschäfts unabhängig von einer fremdnützigen Behandlungsabsicht"
  | _ => .top,
  match m.intention with
  | .treatedAsOwn known => fact appropriationSource "Geschäftsführer behandelt dieses Fremdgeschäft als sein eigenes und weiß, dass ihm dafür das Recht fehlt" known
  | .believedEntirelyOwn known =>
    if known == .yes then .deny (fact appropriationSource "Gutgläubiger Irrtum über die Zuordnung des Geschäfts ist bestätigt" known)
    else if known == .disputed then fact appropriationSource "Kenntnis der fehlenden Befugnis ist streitig" known
    else gap appropriationSource "Subjektive Einstellung zum Fremdgeschäft ist nicht vollständig festgestellt"
  | .forAnother believed verified =>
    let purpose := m.foreignPurpose believed verified appropriationSource
    if purpose.established then .deny purpose
    else if !purpose.established false then purpose
    else gap appropriationSource "Konkrete Behandlung als eigenes Geschäft und fehlende Befugnis sind gesondert zu prüfen"
  | .unknown => gap appropriationSource "Wissentliche unberechtigte Behandlung des Fremdgeschäfts als eigenes Geschäft"
  | .disputed => fact appropriationSource "Kenntnis der fehlenden Befugnis beim konkreten Geschäft streitig" .disputed]

inductive PrincipalClaim where
  | guidance677 | takeover678 | ancillary681 | restricted682
  deriving BEq, Repr

inductive Route where
  | genuine
  | appropriation (claim : PrincipalClaim)
  deriving Repr

def Route.applies (r : Route) (m : Management) (claim : PrincipalClaim) (source : String) : Guard :=
  match r with
  | .genuine => m.genuine source
  | .appropriation elected => .all [m.knowingAppropriation,
    .check "Nur die in § 687 Abs. 2 Satz 1 bezeichnete Anspruchsgrundlage wird von dieser Geltendmachungsroute umfasst" (elected == claim)]

def Management.guidanceOwed (m : Management) (r : Route) : Guard := r.applies m .guidance677 managementSource

inductive WillMode where
  | actual (appliesAtThisMoment : Evidence)
  | presumed (noDeterminateActualWillAtThisMoment : Evidence) (inferenceOnTheseCircumstances : Evidence)
  | unknown | disputed
  deriving Repr

inductive Attitude where | agrees | opposes | unknown | disputed
  deriving BEq, Repr

structure WillReview where
  ref : Ref
  owner : String
  relatesTo : String
  appliesAt : Tick
  mode : WillMode
  attitude : Attitude
  deriving Repr

def WillReview.says (w : WillReview) (m : Management) (point : Occurrence) (about : String) (desired : Attitude) (source : String) : Guard :=
  if w.ref != m.ref || w.owner != m.ref.principal || w.relatesTo != about || w.appliesAt != point.atTime then
    gap source "Wirklicher oder mutmaßlicher Wille des tatsächlichen Geschäftsherrn für genau diese Entscheidung und Zeit"
  else
    let establishedMode := match w.mode with
    | .actual verified => fact source "Geprüfter wirklicher Wille des Geschäftsherrn ist für diese Entscheidung und Zeit feststellbar" verified
    | .presumed noActual inferred => .all [
      fact source "Ein bestimmter wirklicher Wille des Geschäftsherrn zu genau diesem Vorgang ist nicht feststellbar" noActual,
      fact source "Aus den konkreten Umständen folgt dieser mutmaßliche Wille" inferred]
    | .unknown => gap source "Zeitbezogene Bestimmung des wirklichen oder mutmaßlichen Willens"
    | .disputed => fact source "Bestimmung des Geschäftsherrnwillens ist streitig" .disputed
    if establishedMode.established false then gap source "Wirklicher oder mutmaßlicher Wille ist in dieser Akte noch nicht zuverlässig bestimmt"
    else if !establishedMode.established then establishedMode
    else .all [establishedMode,fact source "Der einschlägige Wille hat den in dieser Regel abgefragten konkreten Inhalt" (match w.attitude with
      | .agrees | .opposes => if w.attitude == desired then .yes else .no
      | .unknown => .unknown | .disputed => .disputed)]

def WillReview.favorsTakeover (w : WillReview) (m : Management) (source : String) : Guard :=
  w.says m m.undertook m.ref.subject .agrees source

def WillReview.opposesTakeover (w : WillReview) (m : Management) (source : String) : Guard :=
  w.says m m.undertook m.ref.subject .opposes source

structure CourseOfConduct where
  ref : Ref
  contemplatedStep : String
  requiredAt : Occurrence
  interestsMakeThisStepNecessary : Evidence := .unknown
  afterTakeoverAtSharedMark : Evidence := .unknown
  deriving Repr

private def CourseOfConduct.required (a : CourseOfConduct) (m : Management) (r : Route) (w : WillReview) (oppositionDisregarded : Guard) : Guard := .all [
  r.applies m .guidance677 managementSource,
  .check "Konkret erforderliche Art oder Maßnahme der Geschäftsführung ist bezeichnet" (!a.contemplatedStep.isEmpty && a.ref == m.ref),
  ({ref := a.ref,event := a.requiredAt} : Point).bound m.ref m.asOf managementSource
    "Beurteilungspunkt der konkreten Geschäftsführung ist belegt",
  chronology managementSource [m.undertook,a.requiredAt],
  earlierOrSame managementSource "Konkrete Art der Durchführung betrifft dieses bereits übernommene Geschäft"
    m.undertook a.requiredAt a.afterTakeoverAtSharedMark,
  fact managementSource "Konkretes Interesse des Geschäftsherrn erfordert die bezeichnete Maßnahme" a.interestsMakeThisStepNecessary,
  .any [w.says m a.requiredAt a.contemplatedStep .agrees managementSource,oppositionDisregarded]]

inductive DutyKind where
  | publicInterest (publicInterestInFulfillingThisDuty : Evidence)
  | statutoryMaintenance (dutyIsStatutoryMaintenance : Evidence)
  deriving Repr

structure TimelyDuty where
  ref : Ref
  owner : String
  legalObligation : String
  forThisStep : String
  assessedAt : Tick
  kind : DutyKind
  boundToThisOwnerAndObligation : Evidence := .unknown
  withoutManagementWouldNotBePerformedInTime : Evidence := .unknown
  deriving Repr

def TimelyDuty.source (d : TimelyDuty) : String :=
  match d.kind with | .publicInterest _ => publicDutySource | .statutoryMaintenance _ => maintenanceSource

def TimelyDuty.applies (d : TimelyDuty) (m : Management) (event : Occurrence) (step : String) : Guard :=
  let source := d.source
  if d.ref != m.ref || d.owner != m.ref.principal || d.forThisStep != step || d.assessedAt != event.atTime then
    gap source "Pflicht und zeitlicher Gegenvergleich müssen dem genau betroffenen Geschäft des tatsächlichen Geschäftsherrn zugeordnet sein"
  else .all [
    .check "Bestehende Verpflichtung des Geschäftsherrn ist bezeichnet" !d.legalObligation.isEmpty,
    fact source "Der tatsächliche Geschäftsherr ist Schuldner gerade dieser konkreten und rechtlich bestehenden Verpflichtung" d.boundToThisOwnerAndObligation,
    fact source "Ohne diese Geschäftsführung würde die Pflicht zum rechtlich maßgeblichen Zeitpunkt nicht rechtzeitig erfüllt"
      d.withoutManagementWouldNotBePerformedInTime,
    match d.kind with
    | .publicInterest applicable => fact source "An der rechtzeitigen Erfüllung gerade dieser konkreten Pflicht besteht ein rechtlich einschlägiges öffentliches Interesse" applicable
    | .statutoryMaintenance applicable => fact source "Die rechtzeitig wahrzunehmende Pflicht ist eine gesetzliche Unterhaltspflicht" applicable]

inductive PriorityReview where
  | noRelevantDuty (confirmed : Evidence)
  | duty (record : TimelyDuty)
  | unknown | disputed
  deriving Repr

def PriorityReview.disregards (p : PriorityReview) (m : Management) (event : Occurrence) (step : String) : Guard :=
  match p with
  | .duty d => d.applies m event step
  | .noRelevantDuty checked =>
    if checked == .yes then .deny (fact publicDutySource "Keine für diese Entscheidung relevante öffentliche oder gesetzliche Unterhaltspflicht nach vollständig geprüftem Sachverhalt" checked)
    else if checked == .disputed then fact publicDutySource "Vorliegen einer einschlägigen Verpflichtung ist streitig" checked
    else gap publicDutySource "Rechtlich notwendiger Einschluss oder Ausschluss einer in § 679 bezeichneten Verpflichtung"
  | .unknown => gap publicDutySource "Unbeachtlichkeit des entgegenstehenden Willens nach § 679 ist für diesen konkreten Schritt noch nicht beurteilt"
  | .disputed => fact publicDutySource "Priorität einer einschlägigen Verpflichtung ist streitig" .disputed

def CourseOfConduct.owed (a : CourseOfConduct) (m : Management) (r : Route) (w : WillReview) (p : PriorityReview) : Guard :=
  a.required m r w (p.disregards m a.requiredAt a.contemplatedStep)

structure CapacityAt where
  person : String
  assessedAt : Tick
  facts : PersonFacts
  findingsBelongToThisPersonAndMoment : Evidence := .unknown
  deriving Repr

def CapacityAt.restricted (a : CapacityAt) (m : Management) (event : Occurrence) (source : String) : Guard :=
  if a.person != m.ref.manager || a.assessedAt != event.atTime then
    gap source "Rechtliche Geschäftsfähigkeit gerade des Geschäftsführers zum Zeitpunkt der konkret geprüften Handlung"
  else .all [fact source "Alters- und Zustandsfeststellungen betreffen genau diese Person und Zeit" a.findingsBelongToThisPersonAndMoment,
    .any [a.facts.incapable event.atTime,a.facts.limited event.atTime]]

def CapacityAt.ordinaryResponsibility (a : CapacityAt) (m : Management) (event : Occurrence) : Guard :=
  if a.person != m.ref.manager || a.assessedAt != event.atTime then
    gap incapacitySource "Geschäftsfähigkeit des bezeichneten Geschäftsführers und nicht einer anderen Person"
  else .all [fact incapacitySource "Alters- und Zustandsmerkmale sind dieser Person und Zeit zugeordnet" a.findingsBelongToThisPersonAndMoment,
    .deny (.any [a.facts.incapable event.atTime,a.facts.limited event.atTime])]

structure Rescue where
  ref : Ref
  affectedParty : String
  act : Occurrence
  threatenedDanger : String
  objectivelyThreatenedUrgentDanger : Evidence := .unknown
  purposeWasToAvertThisUrgentDanger : Evidence := .unknown
  afterTakeoverAtSharedMark : Evidence := .unknown
  deriving Repr

private def Rescue.qualifiesInBusiness (p : Rescue) (m : Management) (event : Occurrence) : Guard :=
  if p.ref != m.ref || p.affectedParty != m.ref.principal || !sameEvent p.act event then
    gap emergencySource "Die konkrete Gefahr und Abwendungsabsicht müssen der betroffenen Person und Handlung zugeordnet sein"
  else .all [
    m.physical emergencySource,
    .check "Die von der Abwehr betroffene dringende Gefahr ist genau bezeichnet" !p.threatenedDanger.isEmpty,
    p.act.observed m.asOf "Die auf konkrete Gefahrenabwehr gerichtete Handlung ist nachgewiesen" [emergencySource],
    chronology emergencySource [m.undertook,p.act],
    earlierOrSame emergencySource "Die konkret geprüfte Abwehrhandlung gehört in die Zeit der übernommenen fremden Geschäftsführung"
      m.undertook p.act p.afterTakeoverAtSharedMark,
    fact emergencySource "Dem Geschäftsherrn drohte bei dieser Handlung tatsächlich die konkret bezeichnete dringende Gefahr" p.objectivelyThreatenedUrgentDanger,
    fact emergencySource "Geschäftsführung verfolgte den Zweck, gerade diese Gefahr für den Geschäftsherrn abzuwenden" p.purposeWasToAvertThisUrgentDanger]

structure Fault where
  actor : String
  event : Occurrence
  intentional : Evidence := .unknown
  grosslyNegligent : Evidence := .unknown
  deriving Repr

def Rescue.privilege (p : Rescue) (m : Management) (event : Occurrence) : Guard := .all [
  m.genuine emergencySource,p.qualifiesInBusiness m event]

private def Rescue.seriousFault (p : Rescue) (m : Management) (event : Occurrence) (fault : Fault) : Guard := .all [
  p.qualifiesInBusiness m event,
  .check "Vorsatz oder grobe Fahrlässigkeit betrifft genau die geprüfte Person und Abwehrhandlung"
    (fault.actor == m.ref.manager && sameEvent fault.event event),
  .any [fact emergencySource "Vorsatz bei der konkreten Handlung ist festgestellt" fault.intentional,
    fact emergencySource "Grobe Fahrlässigkeit bei der konkreten Handlung ist festgestellt" fault.grosslyNegligent]]

def Rescue.answersForConduct (p : Rescue) (m : Management) (event : Occurrence) (fault : Fault) : Guard := .all [
  p.privilege m event,p.seriousFault m event fault]

inductive TakeoverRescueReview where
  | noEmergencyRestriction (caseSpecificReview : Evidence)
  | restrictedToSeriousFault (rescue : Rescue) (fault : Fault) (alsoAppliesToSection678InThisAssessment : Evidence)
  | unknown | disputed
  deriving Repr

def TakeoverRescueReview.permitsLiability (r : TakeoverRescueReview) (m : Management) : Guard :=
  match r with
  | .noEmergencyRestriction known => fact emergencySource "§ 680 beschränkt die konkret geprüfte Übernahmehaftung nach gesonderter Beurteilung nicht" known
  | .restrictedToSeriousFault rescue fault interpretation => .all [
    fact emergencySource "Anwendung des Gefahrenprivilegs auf genau diese Übernahmehaftung ist ausdrücklich rechtlich zugeordnet" interpretation,
    rescue.seriousFault m m.undertook fault]
  | .unknown => gap emergencySource "Anwendbarkeit des § 680 auf die konkrete Übernahmehaftung"
  | .disputed => fact emergencySource "Anwendung des Gefahrenprivilegs auf die Übernahmehaftung ist streitig" .disputed

structure TakeoverDamage where
  ref : Ref
  sufferedBy : String
  lossId : String
  damage : Occurrence
  cents : Datum Nat
  shouldHaveRecognizedOpposingWill : Evidence := .unknown
  causalDamageFromThisManagement : Evidence := .unknown
  afterTakeoverAtSharedMark : Evidence := .unknown
  deriving Repr

def TakeoverDamage.entitlement (d : TakeoverDamage) (m : Management) (r : Route) (w : WillReview) (p : PriorityReview)
    (capacity : CapacityAt) (emergency : TakeoverRescueReview) : Guard := .all [
  r.applies m .takeover678 takeoverLiabilitySource,
  w.opposesTakeover m takeoverLiabilitySource,
  .deny (p.disregards m m.undertook m.ref.subject),
  capacity.ordinaryResponsibility m m.undertook,emergency.permitsLiability m,
  .check "Schadensposition ist dem tatsächlichen Geschäftsherrn und der konkret geprüften Geschäftsübernahme zugeordnet"
    (d.ref == m.ref && d.sufferedBy == m.ref.principal && !d.lossId.isEmpty),
  fact takeoverLiabilitySource "Geschäftsführer musste den Widerspruch zum rechtlich einschlägigen Willen bei der Übernahme erkennen"
    d.shouldHaveRecognizedOpposingWill,
  ({ref := d.ref,event := d.damage} : Point).bound m.ref m.asOf takeoverLiabilitySource "Geschäftsherr erlitt den konkret bezeichneten Schaden",
  chronology takeoverLiabilitySource [m.undertook,d.damage],
  earlierOrSame takeoverLiabilitySource "Der konkrete Schaden entstand infolge der Geschäftsführung" m.undertook d.damage d.afterTakeoverAtSharedMark,
  fact takeoverLiabilitySource "Bezeichneter Schaden ist kausal aus genau dieser Geschäftsführung entstanden" d.causalDamageFromThisManagement]

def TakeoverDamage.owed (d : TakeoverDamage) (m : Management) (r : Route) (w : WillReview) (p : PriorityReview)
    (capacity : CapacityAt) (emergency : TakeoverRescueReview) (next : Nat → Guard) : Guard := .all [
  d.entitlement m r w p capacity emergency,
  d.cents.checked "Tatsächlicher und rechtlich zurechenbarer Euro-Schaden" [takeoverLiabilitySource] fun amount =>
    .all [.check "Schaden ist positiv beziffert" (0 < amount),next amount]]

end GermanLegalLean.BGB.BusinessManagementWithoutMandate
