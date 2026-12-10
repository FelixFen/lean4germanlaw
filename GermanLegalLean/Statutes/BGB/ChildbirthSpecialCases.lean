import GermanLegalLean.Statutes.BGB.ChildbirthMaintenance

namespace GermanLegalLean.BGB.ChildbirthSpecialCases

open ChildbirthMaintenance (BirthContext BirthKind BirthPurpose ChildbirthGround)
open MaintenanceOutsideMarriage (FamilyKey)
open MaintenanceWaiverAndDeath (FuneralGap)
open MaintenancePerformance (DatedClaimEvent atOrBefore)
open RelativeSupport (AtClaim Review)
open FamilySupport (fact gap)
open Obligations (Datum)

abbrev maternalDeathSource := "bgb.1615m.0.1.mothers-death-due-to-pregnancy-or-childbirth"
abbrev funeralGapSource := "bgb.1615m.0.1.father-bears-maternal-funeral-costs-unobtainable-from-heir"
abbrev earlierDeathSource := "bgb.1615n.0.1.claims-can-exist-after-father-dies-before-birth"
abbrev stillbirthSource := "bgb.1615n.0.1.claims-can-exist-in-case-of-stillbirth"
abbrev miscarriageSource := "bgb.1615n.0.2.special-claims-apply-accordingly-in-case-of-miscarriage"

inductive MaternalDeathCause where
  | pregnancy | delivery
  deriving BEq, Repr

structure EarlierDeliveryPhase where
  family : FamilyKey
  sameDelivery : String
  phase : DatedClaimEvent
  medicallyPartOfThisDeliveryAndCausalForThisDeath : Evidence := .unknown
  beforeDeathAtSharedMarker : Evidence := .unknown
  deriving Repr

structure MaternalDeath where
  context : AtClaim
  family : FamilyKey
  identifiesWhoDied : String
  actual : DatedClaimEvent
  cause : MaternalDeathCause
  deathActuallyCausedByThisPregnancyOrDelivery : Evidence := .unknown
  legalPregnancyAndCausalConnectionAtThisDate : Evidence := .unknown
  deliveryBeforeDeathAtSharedMarker : Evidence := .unknown
  earlierDeliveryPhase : Datum (Option EarlierDeliveryPhase) := .unknown
  deriving Repr

private def MaternalDeath.deliveryTiming (m : MaternalDeath) (r : Review) (d : DatedClaimEvent) : Guard :=
  let s := maternalDeathSource
  let bound := d.bound r s "Tatsächlicher Geburtsvorgang, der als Entbindung die geprüfte Todesursache ist"
  if !bound.established then bound
  else if d.event.name == m.actual.event.name then
    if d.event.atTime == m.actual.event.atTime && d.date == m.actual.date then .top
    else fact s "Tod und Entbindung werden unter derselben Ereigniskennung mit widersprüchlicher Beobachtungszeit geführt" .disputed
  else if atOrBefore d.date m.actual.date && d.event.atTime ≤ m.actual.event.atTime then
    if d.date == m.actual.date && d.event.atTime == m.actual.event.atTime then
      fact s "Die in der gleichen Zeitmarke erfasste Entbindung ging dem konkret ursächlichen Tod voraus"
        m.deliveryBeforeDeathAtSharedMarker
    else .top
  else m.earlierDeliveryPhase.checked "Gesondert geprüfter vor dem Tod eingetretener Teil des Entbindungsgeschehens" [s] fun
    | none => .check "Die konkret als ursächlich bezeichnete Entbindung oder ihr rechtlich zurechenbarer Teil liegt spätestens beim Todesereignis" false
    | some a =>
      if a.family != m.family || a.sameDelivery != d.event.name then
        gap s "Der geprüfte medizinische Teilvorgang gehört zur selben hier als ursächlich erfassten Entbindung"
      else .all [a.phase.bound r s "Früherer konkret belegter Teil dieses Entbindungsgeschehens",
        .check "Frühere Phase ist ein eigener, konkret unterscheidbarer Vorgang"
          (a.phase.event.name != d.event.name && a.phase.event.name != m.actual.event.name),
        .check "Die medizinisch zugeordnete Phase liegt in der zeitlichen Reihenfolge vor dem Todesereignis"
          (atOrBefore a.phase.date m.actual.date && a.phase.event.atTime ≤ m.actual.event.atTime),
        (if a.phase.date == m.actual.date && a.phase.event.atTime == m.actual.event.atTime then
          fact s "Die frühere eindeutig zugeordnete Phase war bei gleicher Marke tatsächlich schon vor dem Tod eingetreten" a.beforeDeathAtSharedMarker
        else .top),
        fact s "Die konkret festgestellte frühere Phase dieser Entbindung verursachte den tatsächlichen Tod der Mutter"
          a.medicallyPartOfThisDeliveryAndCausalForThisDeath]

def MaternalDeath.qualifies (m : MaternalDeath) (c : BirthContext) (r : Review) : Guard :=
  if !m.context.matches r || m.family != c.scope.family then
    gap maternalDeathSource "Todesfall, Schwangerschaft und Beerdigung betreffen genau diese Mutter und diesen Anspruch"
  else .all [
    c.bound r maternalDeathSource,
    .check "Die konkret verstorbene Person ist die bezeichnete Mutter und der beurteilte Schuldner ihr anderer Elternteil"
      (m.identifiesWhoDied == c.scope.family.mother && r.key.debtor == c.scope.family.father),
    m.actual.bound r maternalDeathSource "Tod der genau bezeichneten Mutter ist tatsächlich eingetreten",
    fact maternalDeathSource "Gerade die konkrete Schwangerschaft oder Entbindung ist rechtlich ursächlich für den Tod dieser Mutter"
      m.deathActuallyCausedByThisPregnancyOrDelivery,
    fact maternalDeathSource "Zeit, Ursache und bei diesem Todesfall konkret einschlägige Schwangerschaft oder Entbindung sind rechtlich miteinander verbunden"
      m.legalPregnancyAndCausalConnectionAtThisDate,
    if m.cause == .pregnancy then .top else
      match c.birth with
      | .occurred d _ _ | .miscarriage d _ _ => .all [
        c.withReferenceDay r .burial maternalDeathSource (fun _ => .top),m.deliveryTiming r d]
      | .anticipated .. | .unknown => gap maternalDeathSource "Die ursächliche Entbindung oder ihr tatsächlicher Verlauf ist für den erfassten Todesfall belegt"
      | .disputed => fact maternalDeathSource "Tatsächliches als ursächlich geprüftes Entbindungsereignis ist streitig" .disputed]

structure MaternalFuneralCosts where
  death : MaternalDeath
  costs : FuneralGap
  claimantLegallyEntitledToRecoverTheseUnobtainableCosts : Evidence := .unknown
  deriving Repr

def MaternalFuneralCosts.withDebt (q : MaternalFuneralCosts) (c : BirthContext) (r : Review) (next : Nat → Guard) : Guard :=
  .all [q.death.qualifies c r,
    fact funeralGapSource "Die konkret bezeichnete Person kann diese Bestattungskosten nach der rechtlich geprüften Anspruchslage verlangen"
      q.claimantLegallyEntitledToRecoverTheseUnobtainableCosts,
    q.costs.withUnobtainable r c.scope.family.mother funeralGapSource fun residual => .all [
      .check "Ein positiver Teil der konkret geschuldeten Bestattungskosten ist vom zuständigen Erben nicht zu erlangen" (residual > 0),
      next residual]]

inductive SpecificClaim where
  | childbirth (g : ChildbirthGround)
  | maternalFuneral (q : MaternalFuneralCosts)
  deriving Repr

def SpecificClaim.qualified (q : SpecificClaim) (c : BirthContext) (r : Review) : Guard :=
  match q with
  | .childbirth g => g.qualifies c r
  | .maternalFuneral a => a.withDebt c r (fun _ => .top)

def SpecificClaim.purpose : SpecificClaim → BirthPurpose
  | .maternalFuneral _ => .burial
  | .childbirth .basic => .normalPeriod
  | .childbirth (.medical _) => .specialCosts
  | .childbirth (.health ..) => .healthExtension
  | .childbirth (.mothersCare ..) | .childbirth (.fathersCare ..) => .childCare

structure Father'sDeathBeforeBirth where
  context : AtClaim
  family : FamilyKey
  father : String
  death : DatedClaimEvent
  legalFatherRelationAndActualDeath : Evidence := .unknown
  beforeBirthAtSharedMarker : Evidence := .unknown
  knownChildNotYetBornAtDeathsPreciselyProven : Evidence := .unknown
  deriving Repr

def Father'sDeathBeforeBirth.withClaim (d : Father'sDeathBeforeBirth) (q : SpecificClaim) (c : BirthContext) (r : Review) : Guard :=
  if !d.context.matches r || d.family != c.scope.family then
    gap earlierDeathSource "Der zugeordnete Todesfall vor der Geburt betrifft genau dieses Kind und den geprüften Anspruch"
  else .all [
    c.bound r earlierDeathSource,
    .check "Tatsächlich verstorben ist der konkret für die erfassten Folgen rechtlich zugeordnete Vater des Kindes"
      (d.father == c.scope.family.father),
    d.death.bound r earlierDeathSource "Der mit der Schwangerschaft konkret verknüpfte Tod des Vaters ist eingetreten",
    fact earlierDeathSource "Die rechtlich festgestellte Vaterschaft und der Todesfall betreffen dieselbe Person"
      d.legalFatherRelationAndActualDeath,
    (match c.birth with
    | .occurred birth _ tied => .all [
      birth.bound r earlierDeathSource "Die Geburt dieses Kindes ist als eigener Vorgang tatsächlich datiert",
      fact earlierDeathSource "Die nach dem Todesfall geprüfte Geburt ist der Familie konkret zugeordnet" tied,
      (if birth.event.name == d.death.event.name then
        fact earlierDeathSource "Tod des Vaters und Geburt sind mit derselben tatsächlichen Ereigniskennung belegt" .disputed
      else .all [
        .check "Der Todesfall des Vaters liegt kalendarisch vor oder am Tag der konkret geprüften Geburt"
          (atOrBefore d.death.date birth.date),
        if d.death.event.atTime == birth.event.atTime then
          fact earlierDeathSource "Bei gemeinsamer Auflösungsmarke war der Vater tatsächlich schon vor der Geburt verstorben" d.beforeBirthAtSharedMarker
        else .check "Der Todesfall des Vaters liegt tatsächlich vor der Geburt in der belegten Ereignisfolge"
          (d.death.event.atTime < birth.event.atTime)])]
    | .anticipated _ tied => .all [
      fact earlierDeathSource "Noch andauernde Schwangerschaft und der tatsächlich erwartete Termin sind konkret zugeordnet" tied,
      fact earlierDeathSource "Für genau dieses Kind ist das tatsächliche Ausbleiben der Geburt bis zum Tod des Vaters festgestellt"
        d.knownChildNotYetBornAtDeathsPreciselyProven]
    | .miscarriage .. => gap earlierDeathSource "Ansprüche im konkreten Zusammenhang einer Fehlgeburt folgen ihrer rechtlich zugeordneten sinngemäßen Prüfung"
    | .unknown => gap earlierDeathSource "Tatsächlicher Geburtszeitpunkt oder das Fehlen der Geburt beim Tod des Vaters"
    | .disputed => fact earlierDeathSource "Tatsächlicher Geburtszeitpunkt im Verhältnis zum Tod des Vaters ist streitig" .disputed),
    q.qualified c r]

def BirthContext.stillbornClaim (c : BirthContext) (q : SpecificClaim) (r : Review) : Guard := .all [
  c.bound r stillbirthSource,
  (match c.birth with
   | .occurred birth kind belongs => .all [
     birth.bound r stillbirthSource "Der konkret bezeichnete Geburtsvorgang hat tatsächlich stattgefunden",
     fact stillbirthSource "Der rechtlich als Totgeburt geprüfte Vorgang ist genau diesem Kind und dieser Mutter zugeordnet" belongs,
     .check "Das konkret bezeichnete Kind wurde im beurteilten Vorgang tot geboren" (kind == .stillborn)]
   | .anticipated .. | .unknown => gap stillbirthSource "Tatsächlich und rechtlich belegte Totgeburt des bezeichneten Kindes"
   | .miscarriage .. => .check "Der konkret beurteilte Vorgang ist eine Totgeburt im Sinne der ersten gesetzlichen Alternative" false
   | .disputed => fact stillbirthSource "Der tatsächliche Geburtsausgang ist streitig" .disputed),
  q.qualified c r]

def BirthContext.miscarriageClaim (c : BirthContext) (q : SpecificClaim) (r : Review) : Guard :=
  let s := miscarriageSource
  let physical := match c.birth with
    | .miscarriage .. => c.withReferenceDay r q.purpose s (fun _ => .top)
    | .occurred .. => .check "Der genau beurteilte Vorgang ist als Fehlgeburt erfasst" false
    | .anticipated .. | .unknown => gap s "Tatsächlich eingetretener und rechtlich zugeordneter Fehlgeburtsfall"
    | .disputed => fact s "Tatsache oder rechtliche Einordnung der konkreten Fehlgeburt ist streitig" .disputed
  if !physical.established then physical
  else .all [physical,q.qualified c r]

end GermanLegalLean.BGB.ChildbirthSpecialCases
