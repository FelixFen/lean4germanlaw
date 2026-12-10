import GermanLegalLean.Statutes.BGB.LeaseReturnAndSettlement
import GermanLegalLean.Statutes.BGB.LeaseNoticeEvidence

namespace GermanLegalLean.BGB.ResidentialLeaseReturnLimits

open AvoidanceGrounds (Moment)
open LeaseObligationsAndRentReduction (LeaseRef LeaseContext Handover)
open LeaseTermEndAndRenewal (LeaseEnding CivilOccurrence)
open LeaseReturnAndSettlement (ReturnRef ReturnReview ReturnRecord CompensationReview FurtherLoss)
open PerformanceBreach (Occurrence Record)
open Obligations (Datum)

abbrev retentionSource := "bgb.570.1.no-right-of-retention-against-landlords-return-claim"
abbrev attributableSource := "bgb.571.1.1.further-loss-only-for-tenant-attributable-nonreturn"
abbrev equitySource := "bgb.571.1.2.further-compensation-only-to-the-extent-equitable"
abbrev tenantNoticeSource := "bgb.571.1.3.special-limit-does-not-apply-after-tenant-termination"
abbrev evictionPeriodSource := "bgb.571.2.1.no-further-loss-during-judicial-eviction-period"
abbrev adverseSource := "bgb.571.3.1.agreement-adverse-to-tenant-is-ineffective"
abbrev rescissionSource := "bgb.572.1.1.landlord-cannot-rely-on-post-handover-agreed-rescission"
abbrev conditionSource := "bgb.572.2.1.landlord-cannot-rely-on-adverse-resolutory-condition"

private def fact (src label : String) (value : Evidence) : Guard := .fact label value [src]
private def gap (src label : String) : Guard := fact src label .unknown
private def emit (id : String) (sources : List String) (subject outcome : String) (g : Guard)
    (time : Option Tick := none) : Branch String :=
  ⟨id,sources,subject,outcome,g,if g.established then time else none⟩

structure RetentionReview where
  claim : ReturnRef
  counterclaim : String
  assertedBy : String
  opposedTo : String
  assertion : Occurrence
  isRightOfRetentionAgainstThisReturnClaim : Evidence := .unknown
  deriving Repr

def RetentionReview.excluded (a : RetentionReview) (r : ReturnReview) (returns : ReturnRecord) : Guard := .all [
  r.applies retentionSource,r.lease.residential retentionSource,
  .check "Zurückbehaltungsrecht richtet sich gegen den zugeordneten Vermieterrückgabeanspruch"
    (a.claim == r.ref && a.assertedBy == r.lease.key.tenant && a.opposedTo == r.lease.key.landlord &&
      !a.counterclaim.isEmpty && !a.assertion.name.isEmpty && r.ending.exclusiveEnd.event.atTime ≤ a.assertion.atTime),
  a.assertion.observed r.asOf "Der Mieter hat das konkret erfasste Zurückbehaltungsrecht geltend gemacht" [retentionSource],
  .deny (returns.returnedBy r a.assertion.atTime retentionSource),
  fact retentionSource "Die Einrede ist ein Zurückbehaltungsrecht gegenüber diesem Anspruch auf Rückgabe"
    a.isRightOfRetentionAgainstThisReturnClaim]

def RetentionReview.finding (a : RetentionReview) (r : ReturnReview) (returns : ReturnRecord) : Branch String :=
  emit "570-retention-excluded" [retentionSource] r.subject
    "Der Mieter kann gegen den konkret geprüften Rückgabeanspruch kein Zurückbehaltungsrecht geltend machen."
    (a.excluded r returns) (some a.assertion.atTime)

structure DamagePeriod where
  firstIncluded : Tick
  firstOutside : Tick
  deriving Repr

inductive EvictionPeriodBasis where
  | section721 | section794a | other | unknown | disputed
  deriving Repr

structure JudicialEvictionPeriod where
  ref : ReturnRef
  proceeding : String
  courtOrder : Occurrence
  basis : EvictionPeriodBasis := .unknown
  firstExcluded : CivilOccurrence
  courtOrderAppliesToThisPeriod : Evidence := .unknown
  deriving Repr

def JudicialEvictionPeriod.covers (e : JudicialEvictionPeriod) (r : ReturnReview) (loss : DamagePeriod) : Guard :=
  let leaseEnd := r.ending.exclusiveEnd.event.atTime
  let final := e.firstExcluded.event.atTime
  .all [r.applies evictionPeriodSource,r.lease.residential evictionPeriodSource,
    .check "Gerichtliche Räumungsfrist und Schadenszeitraum sind dieser Rückgabe zugeordnet"
      (e.ref == r.ref && !e.proceeding.isEmpty && !e.courtOrder.name.isEmpty &&
        leaseEnd ≤ loss.firstIncluded && loss.firstIncluded < loss.firstOutside),
    e.courtOrder.observed r.asOf "Gerichtliche Räumungsfrist ist für diesen Mieter gewährt" [evictionPeriodSource],
    fact evictionPeriodSource "Der gerichtliche Beschluss erfasst diese Mietpartei und diesen Ablauf der Räumungsfrist"
      e.courtOrderAppliesToThisPeriod,
    (match e.basis with
     | .section721 | .section794a => .top
     | .other => .bottom
     | .unknown => gap evictionPeriodSource "Rechtlich einschlägige Räumungsfrist nach § 721 oder § 794a ZPO"
     | .disputed => fact evictionPeriodSource "Rechtliche Grundlage der Räumungsfrist ist streitig" .disputed),
    match e.firstExcluded.event.established with
    | .yes =>
      if e.firstExcluded.event.name.isEmpty || e.firstExcluded.civil.tick? != some final || final ≤ leaseEnd then
        gap evictionPeriodSource "Kalendarisch bestimmter Ablauf der gewährten Räumungsfrist nach Mietende"
      else if loss.firstOutside ≤ final then .top
      else if final ≤ loss.firstIncluded then .bottom
      else gap evictionPeriodSource "Aufteilung des geltend gemachten Schadens vor und nach Ablauf der Räumungsfrist"
    | .disputed => fact evictionPeriodSource "Ablauf der gewährten Räumungsfrist ist streitig" .disputed
    | _ => gap evictionPeriodSource "Nachweis zum Ablauf der gewährten Räumungsfrist"]

structure ResidentialDamage where
  loss : FurtherLoss
  lossPeriod : DamagePeriod
  claimedCents : Datum Nat := .unknown
  tenantResponsibleForNonreturn : Evidence := .unknown
  equityAllowsCents : Datum Nat := .unknown
  causedByTenantTerminationOfThisLease : Evidence := .unknown
  legalAttributionToEntireDamagePeriod : Evidence := .unknown
  evictionPeriod : Record JudicialEvictionPeriod := {}
  deriving Repr

def ResidentialDamage.attributed (d : ResidentialDamage) (r : ReturnReview) (c : CompensationReview) : Guard := .all [
  r.lease.residential attributableSource,c.entitled r,
  .check "Der abgegrenzte Zeitraum und die zusätzliche Schadensposition sind derselben Vorenthaltung zugeordnet"
    (d.loss.ref == r.ref && !d.loss.claim.isEmpty && !d.loss.appeared.name.isEmpty &&
      c.withholding.period.beginsAt ≤ d.lossPeriod.firstIncluded && d.lossPeriod.firstIncluded < d.lossPeriod.firstOutside &&
      c.withholding.queriedAt == d.lossPeriod.firstOutside - 1 &&
      d.lossPeriod.firstIncluded ≤ d.loss.appeared.atTime),
  d.loss.appeared.observed r.asOf "Konkreter weiterer Schaden ist tatsächlich entstanden" [attributableSource],
  fact attributableSource "Die bezeichnete Vorenthaltung verursacht diese zusätzliche Schadensposition"
    d.loss.legallyAdditionalDamageFromWithholding,
  fact attributableSource "Der Schaden wird rechtlich dem vollständig bezeichneten Mietausfallzeitraum zugerechnet"
    d.legalAttributionToEntireDamagePeriod,
  d.loss.independentBasis r]

def ResidentialDamage.tenantNoticeException (d : ResidentialDamage) : Guard :=
  fact tenantNoticeSource "Das konkret festgestellte Mietende beruht auf einer Kündigung des Mieters"
    d.causedByTenantTerminationOfThisLease

def ResidentialDamage.attributableToTenant (d : ResidentialDamage) : Guard :=
  fact attributableSource "Die Umstände der unterbliebenen Rückgabe sind bei diesem weiteren Schaden vom Mieter zu vertreten"
    d.tenantResponsibleForNonreturn

def ResidentialDamage.withinEquity (d : ResidentialDamage) : Guard :=
  d.claimedCents.checked "Konkret verlangter weiterer Schaden in Cent" [equitySource] fun claimed =>
    d.equityAllowsCents.checked "Rechtlich nach Billigkeit ersatzfähiger Betrag" [equitySource] fun allowed =>
      .check "Der konkret verlangte Teilbetrag liegt im billigerweise zu ersetzenden Umfang"
        (0 < claimed && claimed ≤ allowed)

def ResidentialDamage.protectedByEvictionPeriod (d : ResidentialDamage) (r : ReturnReview) : Guard :=
  d.evictionPeriod.guard "Gerichtliche Räumungsfrist schützt den bezeichneten Schadenszeitraum" [evictionPeriodSource]
    (·.covers r d.lossPeriod)

def ResidentialDamage.recoverable (d : ResidentialDamage) (r : ReturnReview) (c : CompensationReview) : Guard := .all [
  d.attributed r c,
  d.claimedCents.checked "Bezifferter weiterer Schaden" [equitySource]
    (fun cents => .check "Geltend gemachte Schadensposition ist positiv" (0 < cents)),
  .any [d.tenantNoticeException,.all [d.attributableToTenant,d.withinEquity]],
  .deny (d.protectedByEvictionPeriod r)]

def ResidentialDamage.findings (d : ResidentialDamage) (r : ReturnReview) (c : CompensationReview) : List (Branch String) :=
  let subject := r.subject ++ " · " ++ d.loss.claim
  [emit "571-recoverable-further-loss" [attributableSource,equitySource] subject
     "Der konkret verlangte weitere Schaden ist im gesetzlich zulässigen Umfang ersatzfähig."
     (d.recoverable r c) (some d.loss.appeared.atTime),
   emit "571-tenant-termination-exception" [tenantNoticeSource] subject
     "Wegen der wirksamen Mieterkündigung greift für den erfassten Schaden die besondere Begrenzung des Absatzes 1 nicht."
     (.all [d.attributed r c,d.tenantNoticeException]),
   emit "571-further-loss-excluded-during-eviction-period" [evictionPeriodSource] subject
     "Für den erfassten Zeitraum bis zum Ablauf der gerichtlich gewährten Räumungsfrist muss der Mieter den weiteren Schaden nicht ersetzen."
     (.all [d.attributed r c,d.protectedByEvictionPeriod r])]

structure Clause where
  lease : LeaseRef
  formationAt : Tick
  agreement : Occurrence
  legallyAppliesToThisLease : Evidence := .unknown
  deriving Repr

def Clause.bound (c : Clause) (l : LeaseContext) (asOf : Tick) (src : String) : Guard := .all [
  l.contract asOf src,l.residential src,
  .check "Die tatsächlich getroffene Abrede ist genau diesem Wohnraummietvertrag zugeordnet"
    (c.lease == l.key && c.formationAt == l.formation.atTime && !c.agreement.name.isEmpty),
  c.agreement.observed asOf "Die konkret bezeichnete Vertragsabrede ist getroffen" [src],
  fact src "Die bezeichnete Abrede ist diesem Mietverhältnis rechtlich zugeordnet" c.legallyAppliesToThisLease]

structure DamagesClause where
  clause : Clause
  adverseDepartureFrom571 : Evidence := .unknown
  deriving Repr

def DamagesClause.ineffective (d : DamagesClause) (l : LeaseContext) (asOf : Tick) : Guard := .all [
  d.clause.bound l asOf adverseSource,
  fact adverseSource "Die Vereinbarung weicht von § 571 zum Nachteil des Mieters ab" d.adverseDepartureFrom571]

def DamagesClause.finding (d : DamagesClause) (l : LeaseContext) (asOf : Tick) : Branch String :=
  emit "571-adverse-deviation-ineffective" [adverseSource] l.key.subject
    "Die für den Mieter nachteilige Abweichung von § 571 ist unwirksam." (d.ineffective l asOf)
    (some d.clause.agreement.atTime)

structure RescissionReview where
  clause : Clause
  handover : Handover
  raisedBy : String
  reliance : Occurrence
  agreedRightAfterHandover : Evidence := .unknown
  deriving Repr

def RescissionReview.barred (f : RescissionReview) (l : LeaseContext) (asOf : Tick) : Guard := .all [
  f.clause.bound l asOf rescissionSource,
  .check "Der Vermieter beruft sich auf diese bezeichnete Rücktrittsabrede"
    (f.raisedBy == l.key.landlord && !f.reliance.name.isEmpty && f.clause.agreement.atTime ≤ f.reliance.atTime),
  f.reliance.observed asOf "Vermieter beruft sich tatsächlich auf vertraglichen Rücktritt" [rescissionSource],
  f.handover.qualified l f.reliance.atTime rescissionSource,
  (if f.handover.event.atTime == f.reliance.atTime then
    gap rescissionSource "Reihenfolge von Überlassung und Vermieterberufung bei gleicher Zeitmarke"
   else .check "Die tatsächliche Überlassung ging der Berufung auf das Rücktrittsrecht voraus"
    (f.handover.event.atTime < f.reliance.atTime)),
  fact rescissionSource "Die Vertragsklausel soll dem Vermieter den Rücktritt nach Überlassung des Wohnraums erlauben"
    f.agreedRightAfterHandover]

def RescissionReview.finding (f : RescissionReview) (l : LeaseContext) (asOf : Tick) : Branch String :=
  emit "572-agreed-rescission-barred-after-handover" [rescissionSource] l.key.subject
    "Der Vermieter kann sich nach Überlassung des Wohnraums auf das vereinbarte Rücktrittsrecht nicht berufen."
    (f.barred l asOf) (some f.reliance.atTime)

structure ResolutoryReview where
  clause : Clause
  raisedBy : String
  reliance : Occurrence
  legallyAResolutoryConditionOfLease : Evidence := .unknown
  adverseToTenant : Evidence := .unknown
  deriving Repr

def ResolutoryReview.barred (f : ResolutoryReview) (l : LeaseContext) (asOf : Tick) : Guard := .all [
  f.clause.bound l asOf conditionSource,
  .check "Der Vermieter beruft sich auf diese bezeichnete Vertragsbedingung"
    (f.raisedBy == l.key.landlord && !f.reliance.name.isEmpty && f.clause.agreement.atTime ≤ f.reliance.atTime),
  f.reliance.observed asOf "Vermieter beruft sich tatsächlich auf die auflösende Bedingung" [conditionSource],
  fact conditionSource "Rechtlich liegt eine auflösende Bedingung dieses Mietverhältnisses vor" f.legallyAResolutoryConditionOfLease,
  fact conditionSource "Die auflösende Bedingung gereicht dem Mieter zum Nachteil" f.adverseToTenant]

def ResolutoryReview.finding (f : ResolutoryReview) (l : LeaseContext) (asOf : Tick) : Branch String :=
  emit "572-adverse-resolutory-condition-reliance-barred" [conditionSource] l.key.subject
    "Der Vermieter kann sich auf die zum Nachteil des Mieters vereinbarte auflösende Bedingung nicht berufen."
    (f.barred l asOf) (some f.reliance.atTime)

namespace Examples

open Std.Time

private def civil (month : Month.Ordinal) (day : Day.Ordinal) : Moment := ⟨PlainDate.ofYearMonthDayClip 2027 month day,0⟩
private def date (month : Month.Ordinal) (day : Day.Ordinal) : Tick := (civil month day).tick?.getD 0
private def evt (id : String) (month : Month.Ordinal) (day : Day.Ordinal) : Occurrence := ⟨id,date month day,.yes⟩
private def asOf := date 10 10
private def lease : LeaseContext := ⟨⟨"Wohnmiete 8","Wohnung VI, Neugasse 15","Nuray Güven","Kurt Löwe"⟩,
  evt "Vertrag U42" 1 2,⟨date 1 5,some (date 5 1),asOf,.yes⟩,asOf,.residential,.yes,.yes,.yes⟩
private def ended : LeaseEnding := ⟨⟨lease.key,lease.formation.atTime,"Mietende V1"⟩,
  ⟨evt "Ende nach Kündigung" 5 1,civil 5 1⟩,"Wirksame Beendigung",.yes,.yes⟩
private def r : ReturnReview := ⟨lease,ended,⟨ended.ref,"Rückgabe R7","Gesamte Wohnung VI"⟩,asOf,.yes⟩
private def anyReturn : ReturnRecord := ⟨r.ref,asOf,⟨none,.yes⟩⟩
private def retain : RetentionReview :=
  ⟨r.ref,"Kautionsrückzahlungsforderung",lease.key.tenant,lease.key.landlord,evt "Zurückbehaltungsrecht geltend gemacht" 5 10,.yes⟩
private def comp : CompensationReview := ⟨anyReturn,
  ⟨r.ref,⟨date 5 1,none,asOf,.yes⟩,date 5 22 - 1,.yes,.yes,.yes⟩,none,none⟩
private def damage : ResidentialDamage := ⟨⟨r.ref,"Zusätzliche Umzugskosten",evt "Mehraufwand eingetreten" 5 20,.yes,.unknown,.assessed .yes⟩,
  ⟨date 5 1,date 5 22⟩,.found 34000,.yes,.found 34000,.no,.yes,⟨none,.yes⟩⟩
private def stay : JudicialEvictionPeriod := ⟨r.ref,"Räumung 72 C 13/27",evt "Gerichtlicher Räumungsbeschluss" 6 1,
  .section721,⟨evt "Erster Tag nach der Räumungszeit" 8 1,civil 8 1⟩,.yes⟩
private def accommodated : ResidentialDamage := {damage with evictionPeriod := ⟨some stay,.yes⟩}
private def unfair : ResidentialDamage := {damage with equityAllowsCents := .found 33000}
private def endedByTenant : ResidentialDamage := {unfair with causedByTenantTerminationOfThisLease := .yes}
private def someClause : Clause := ⟨lease.key,lease.formation.atTime,evt "Mietvertragsabrede" 1 2,.yes⟩
private def adverse : DamagesClause := ⟨someClause,.yes⟩
private def handing : Handover := ⟨lease.key,lease.key.thing,evt "Übergabe der Wohnung" 1 5,.yes⟩
private def reliance : RescissionReview :=
  ⟨someClause,handing,lease.key.landlord,evt "Vermieter beruft sich auf Rücktritt" 1 9,.yes⟩
private def resolution : ResolutoryReview :=
  ⟨someClause,lease.key.landlord,evt "Vermieter beruft sich auf Bedingung" 1 4,.yes,.yes⟩
private def openBy (g : Guard) : Bool := !g.established && !g.established false

set_option maxHeartbeats 16000000
set_option maxRecDepth 8192

theorem retention_is_limited_to_an_outstanding_landlord_return_claim :
    let alreadyReturned : ReturnRecord := {anyReturn with actions := ⟨some ⟨r.ref,lease.key.tenant,lease.key.landlord,
      evt "Wohnung übergeben" 5 5,.yes,.yes,.yes⟩,.yes⟩}
    (retain.excluded r anyReturn).established = true ∧
    (retain.excluded r alreadyReturned).established false = true ∧
    ({retain with opposedTo := "Anderer Anspruchsteller"}.excluded r anyReturn).established false = true := by decide

theorem additional_damage_is_limited_to_equitable_and_attributable_loss_unless_tenant_terminated :
    (damage.recoverable r comp).established = true ∧
    (unfair.recoverable r comp).established false = true ∧
    ({damage with tenantResponsibleForNonreturn := .no}.recoverable r comp).established false = true ∧
    (endedByTenant.recoverable r comp).established = true ∧ (adverse.ineffective lease asOf).established = true := by decide

theorem judicial_eviction_period_excludes_further_loss_within_its_exact_span :
    let spanning := {accommodated with lossPeriod := ⟨date 7 27,date 8 5⟩}
    let otherStay := {accommodated with evictionPeriod := ⟨some {stay with basis := .other},.yes⟩}
    let later := {accommodated with lossPeriod := ⟨date 8 1,date 8 19⟩}
    let unchecked := {accommodated with evictionPeriod := ⟨some {stay with firstExcluded :=
        {stay.firstExcluded with event := {stay.firstExcluded.event with established := .no}}},.yes⟩}
    (accommodated.protectedByEvictionPeriod r).established = true ∧
    (accommodated.recoverable r comp).established false = true ∧
    (otherStay.recoverable r comp).established = true ∧
    openBy (spanning.protectedByEvictionPeriod r) = true ∧
    (later.protectedByEvictionPeriod r).established false = true ∧
    openBy (unchecked.protectedByEvictionPeriod r) = true ∧
    openBy (unchecked.recoverable r comp) = true := by decide

theorem reliance_on_rescission_after_handover_differs_from_adverse_resolutory_conditions :
    (reliance.barred lease asOf).established = true ∧
    ({reliance with reliance := evt "Erklärung vor der Übergabe" 1 4}.barred lease asOf).established false = true ∧
    openBy ({reliance with reliance := evt "Gleiche Zeitmarke" 1 5}.barred lease asOf) = true ∧
    (resolution.barred lease asOf).established = true ∧
    ({resolution with adverseToTenant := .no}.barred lease asOf).established false = true ∧
    ({resolution with legallyAResolutoryConditionOfLease := .no}.barred lease asOf).established false = true := by decide

private def demo (id desc : String) (rows : List (Branch String)) : PackageCase :=
  ⟨"RLR-" ++ id,desc,rows,some asOf,[],[]⟩

def cases : List PackageCase := [
  demo "KAUTION-GEGEN-RUECKGABE" "Der Mieter möchte wegen der Kaution die Rückgabe der noch nicht übergebenen Wohnung zurückhalten." [retain.finding r anyReturn],
  demo "WEITERER-ZURECHENBARER-SCHADEN" "Der Mieter hat die Vorenthaltung zu vertreten und der geltend gemachte Schaden ist nach Billigkeit vollständig ersatzfähig."
    (damage.findings r comp),
  demo "BILLIGKEIT-BEGRENZT-DEN-SCHADEN" "Billigkeit trägt nur einen Teil des verlangten weiteren Schadens."
    (unfair.findings r comp),
  demo "MIETER-HAT-GEKUENDIGT" "Der Mieter beendete den Mietvertrag durch eigene Kündigung. Die gesonderte Schadensgrundlage ist belegt."
    (endedByTenant.findings r comp),
  demo "GERICHTLICHE-RAEUMUNGSFRIST" "Die für den Mieter gewährte Räumungsfrist erfasst den gesamten Schadenszeitraum nach dem Mietende."
    (accommodated.findings r comp),
  demo "ABREDE-ZUM-NACHTEIL" "Eine Vertragsabrede belastet den Mieter abweichend von § 571 mit einem weitergehenden Schadensersatz."
    [adverse.finding lease asOf],
  demo "RUECKTRITT-NACH-UEBERLASSUNG" "Der Vermieter beruft sich nach der Wohnungsübergabe auf das vereinbarte Rücktrittsrecht."
    [reliance.finding lease asOf],
  demo "AUFLOESENDE-BEDINGUNG-ZUM-NACHTEIL" "Der Vermieter beruft sich auf die Auflösung des Mietvertrags nach einer den Mieter belastenden Bedingung."
    [resolution.finding lease asOf]
]

end Examples

def package : Package :=
  ⟨"residential-lease-return-limits","Zurückbehaltungsrecht, weiterer Schaden und besondere Beendigungsklauseln (§§ 570–572 BGB)",Examples.cases⟩

end GermanLegalLean.BGB.ResidentialLeaseReturnLimits
