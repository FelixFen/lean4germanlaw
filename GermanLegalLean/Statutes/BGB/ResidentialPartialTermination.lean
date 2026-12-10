import GermanLegalLean.Statutes.BGB.ResidentialNoticePeriods

namespace GermanLegalLean.BGB.ResidentialPartialTermination

open AvoidanceGrounds (Moment)
open Deadlines (Date)
open LeaseObligationsAndRentReduction (LeaseRef)
open Obligations (Datum)
open PerformanceBreach (Occurrence)
open ResidentialNoticePeriods (Timing AdverseClause)
open ResidentialTerminationForm (fact gap emit)

abbrev restrictedPartSource := "bgb.573b.1.1.partial-termination-only-for-nonresidential-ancillary-space"
abbrev constructionSource := "bgb.573b.1.1.1.create-residential-space-for-letting"
abbrev additionSource := "bgb.573b.1.1.2.equip-new-and-existing-residential-space"
abbrev deadlineSource := "bgb.573b.2.1.third-working-day-to-close-of-second-following-month"
abbrev extensionSource := "bgb.573b.3.1.corresponding-extension-for-delayed-building-work"
abbrev reductionSource := "bgb.573b.4.1.tenant-may-demand-reasonable-rent-reduction"
abbrev protectionSource := "bgb.573b.5.1.adverse-departure-is-ineffective"

structure PartRef where
  lease : LeaseRef
  formationAt : Tick
  part : String
  notice : String
  project : String
  deriving Repr, BEq

inductive PartKind where
  | ancillarySpace (notIntendedForDwelling : Evidence)
  | pieceOfLand (legallyEligibleLandPortion : Evidence)
  | dwelling | other | unknown | disputed
  deriving Repr

inductive Purpose where
  | createsRentalHousing (concreteConstructionForLetting : Evidence)
  | equipsNewAndExistingHousing (concreteAllocationToNewAndExistingHomes : Evidence)
  | other | unknown | disputed
  deriving Repr

structure Review where
  timing : Timing
  ref : PartRef
  kind : PartKind
  planned : Purpose
  partIncludedInThisLease : Evidence := .unknown
  noticeLimitedToThisPart : Evidence := .unknown
  hasIndefiniteTenancy : Evidence := .unknown
  deriving Repr

def Review.subject (r : Review) : String := r.ref.lease.subject ++ " · " ++ r.ref.part

def Review.partOnly (r : Review) : Guard :=
  r.timing.byReceipt restrictedPartSource fun _ => .all [
    r.timing.scope.withinForProvision .partialTermination,
    .check "Der Vermieter bezeichnet den ausgegliederten Mietteil in der genau zugeordneten Kündigung"
      (r.timing.notice.partyGivingNotice == r.timing.lease.key.landlord && r.ref.lease == r.timing.lease.key &&
        r.ref.formationAt == r.timing.lease.formation.atTime && r.ref.notice == r.timing.notice.made.name &&
        !r.ref.part.isEmpty && !r.ref.project.isEmpty),
    fact restrictedPartSource "Dieser Raum oder Grundstücksteil gehört zum konkreten Mietvertrag" r.partIncludedInThisLease,
    fact restrictedPartSource "Die Kündigung beschränkt sich auf den konkret bezeichneten Teil" r.noticeLimitedToThisPart,
    fact restrictedPartSource "Die Teilkündigung betrifft ein Mietverhältnis auf unbestimmte Zeit" r.hasIndefiniteTenancy,
    match r.kind with
    | .ancillarySpace notResidential => fact restrictedPartSource
        "Es handelt sich um einen nicht zum Wohnen bestimmten Nebenraum" notResidential
    | .pieceOfLand permitted => fact restrictedPartSource
        "Gegenstand ist ein gesetzlich einschlägiger Grundstücksteil" permitted
    | .dwelling | .other => .bottom
    | .unknown => gap restrictedPartSource "Der Teil ist nicht zum Wohnen bestimmter Nebenraum oder ein erfasster Grundstücksteil"
    | .disputed => fact restrictedPartSource "Gesetzlich erfasster Gegenstand der Teilkündigung ist streitig" .disputed]

def Review.buildsRentalHousing (r : Review) : Guard := .all [
  r.partOnly,
  match r.planned with
  | .createsRentalHousing intent => fact constructionSource
      "Vermieter will den bezeichneten Teil verwenden, um Wohnraum zum Zwecke der Vermietung zu schaffen" intent
  | .equipsNewAndExistingHousing _ | .other => .bottom
  | .unknown => gap constructionSource "Vorhaben zur Schaffung vermieteten Wohnraums"
  | .disputed => fact constructionSource "Bauvorhaben zur Schaffung vermieteten Wohnraums ist streitig" .disputed]

def Review.equipsHousing (r : Review) : Guard := .all [
  r.partOnly,
  match r.planned with
  | .equipsNewAndExistingHousing intent => fact additionSource
      "Vermieter will neu zu schaffenden und vorhandenen Wohnraum mit bezeichneten Nebenräumen oder Grundstücksteilen ausstatten" intent
  | .createsRentalHousing _ | .other => .bottom
  | .unknown => gap additionSource "Vorhaben zur Ausstattung des neu zu schaffenden und des vorhandenen Wohnraums"
  | .disputed => fact additionSource "Bauvorhaben zur Ausstattung des Wohnraums ist streitig" .disputed]

def Review.byDeadline (r : Review) : Guard :=
  r.timing.byReceipt deadlineSource (r.timing.monthlyWith 0 deadlineSource)

def Review.qualifies (r : Review) : Guard := .all [
  .any [r.buildsRentalHousing,r.equipsHousing],
  r.timing.notice.meetsWrittenForm r.timing.lease r.timing.asOf,
  r.byDeadline]

structure Delay where
  ref : PartRef
  originallyPlannedStart : Date
  deferredStart : Date
  established : Occurrence
  delayOfThisConstructionEstablished : Evidence := .unknown
  deriving Repr

def Delay.days (d : Delay) : Nat :=
  (d.deferredStart.toDaysSinceUNIXEpoch.val - d.originallyPlannedStart.toDaysSinceUNIXEpoch.val).toNat

def Delay.entitlesToExtension (d : Delay) (r : Review) : Guard := .all [
  r.qualifies,
  .check "Verzögerung betrifft dasselbe Bauvorhaben und dieselbe Teilkündigung"
    (d.ref == r.ref && !d.established.name.isEmpty && 0 < d.days),
  d.established.observed r.timing.asOf "Die Verschiebung des Baubeginns ist für dieses Vorhaben festgestellt" [extensionSource],
  fact extensionSource "Der nach hinten verschobene Baubeginn ist für dieses Vorhaben rechtlich maßgeblich"
    d.delayOfThisConstructionEstablished]

def Delay.extensionDays (d : Delay) (r : Review) : Option Nat :=
  if (d.entitlesToExtension r).established then some d.days else none

structure Reduction where
  ref : PartRef
  previousMonthlyRentCents : Datum Nat := .unknown
  reducedMonthlyRentCents : Datum Nat := .unknown
  amountReasonableForPartRemoved : Evidence := .unknown
  deriving Repr

def Review.mayDemandReasonableReduction (r : Review) : Guard := r.qualifies

def Reduction.entitlesToReduction (d : Reduction) (r : Review) : Guard := .all [
  r.mayDemandReasonableReduction,
  .check "Abzug bei der Miete gehört zu genau dem ausgegliederten Teil" (d.ref == r.ref)]

def Reduction.quantifies (d : Reduction) (r : Review) : Guard := .all [
  d.entitlesToReduction r,
  d.previousMonthlyRentCents.checked "Bisherige Monatsmiete in Cent" [reductionSource] fun previous =>
    d.reducedMonthlyRentCents.checked "Geminderte Monatsmiete in Cent" [reductionSource] fun reduced =>
      .check "Die bezifferte Miete sinkt durch die zugeordnete Teilkündigung" (reduced < previous),
  fact reductionSource "Der neue Betrag ist eine angemessene Herabsetzung der konkreten Miete"
    d.amountReasonableForPartRemoved]

def Reduction.newRent (d : Reduction) (r : Review) : Option Nat :=
  if (d.quantifies r).established then d.reducedMonthlyRentCents.value? else none

def Review.findings (r : Review) (delay : Option Delay := none) (reduction : Option Reduction := none)
    (clause : Option AdverseClause := none) : List (Branch String) :=
  [emit "573b-part-only" [restrictedPartSource] r.subject
    "Der Vermieter beschränkt die Teilkündigung auf den konkret erfassten Nebenraum oder Grundstücksteil" r.partOnly,
   emit "573b-construction-for-letting" [constructionSource] r.subject
    "Mit dem erfassten Mietteil soll Wohnraum zum Zwecke der Vermietung geschaffen werden." r.buildsRentalHousing,
   emit "573b-equipping-new-and-existing-housing" [additionSource] r.subject
    "Der erfasste Mietteil soll den neu zu schaffenden und den vorhandenen Wohnraum ausstatten." r.equipsHousing,
   emit "573b-timely-third-working-day" [deadlineSource] r.subject
    "Die Teilkündigung wahrt die gesetzliche Zugangsfrist zum vorgesehenen Monatsablauf." r.byDeadline,
   emit "573b-claim-for-reasonable-reduction" [reductionSource] r.subject
    (match reduction.bind (·.newRent r) with
     | some cents => s!"Der Mieter kann eine Herabsetzung der monatlichen Miete auf {cents} Cent verlangen."
     | none => "Der Mieter kann wegen der Teilkündigung eine angemessene Mietsenkung verlangen.")
    r.mayDemandReasonableReduction] ++
  delay.toList.map (fun d => emit "573b-claim-for-construction-delay-extension" [extensionSource] r.subject
    s!"Der Mieter kann wegen der Verschiebung des Baubeginns eine Verlängerung um {d.days} Tage verlangen."
    (d.entitlesToExtension r)) ++
  clause.toList.map (fun c => emit "573b-adverse-departure-invalid" [protectionSource] r.subject
    "Die zum Nachteil des Mieters von § 573b BGB abweichende Vereinbarung ist unwirksam."
    (.all [r.timing.scope.withinForProvision .partialTermination,c.ineffective r.timing.lease r.timing.asOf protectionSource]))

namespace Examples

open Std.Time
open LeaseObligationsAndRentReduction (LeaseContext)
open ResidentialNoticePeriods (Calendar)

private def moment (year : Year.Offset) (m : Month.Ordinal) (d : Day.Ordinal) : Moment :=
  ⟨PlainDate.ofYearMonthDayClip year m d,0⟩
private def tick (m : Moment) : Tick := m.tick?.getD 0
private def asOf := tick (moment 2031 5 1)
private def formed := tick (moment 2026 1 5)
private def key : LeaseRef := ⟨"Miete P81","Eichenring 14, Wohnung 12","Ingrid Nass","Lior Akay"⟩
private def lease : LeaseContext :=
  ⟨key,⟨"Vertrag P81 geschlossen",formed,.yes⟩,⟨formed,none,asOf,.yes⟩,asOf,.residential,.yes,.yes,.yes⟩
private def calendar : Calendar :=
  ⟨"Berlin",.yes,[
    ⟨(moment 2030 10 1).day,"Berlin",.no⟩,⟨(moment 2030 10 2).day,"Berlin",.no⟩,
    ⟨(moment 2030 10 3).day,"Berlin",.yes⟩,⟨(moment 2030 10 4).day,"Berlin",.no⟩],.originalDay .yes⟩
private def signed : Form.Facts := {declarations := .single {actualDocument := .yes,handwrittenNameSignature := .yes}}
private def timing (receipt : Moment) : Timing :=
  let arrived := tick receipt
  let id := "Teilkündigung T82"
  let issued := arrived - 86400
  ⟨⟨lease,arrived,⟨none,.yes⟩,⟨none,.yes⟩,⟨none,.yes⟩,⟨none,.yes⟩⟩,
    ⟨key,formed,⟨id,issued,.yes⟩,key.landlord,key.tenant,.yes,.yes,signed⟩,asOf,.occurred receipt,
    some (.assessed ⟨id,key.tenant,⟨issued,arrived,.yes,.yes⟩,.yes⟩),(moment 2030 12 31).day,calendar⟩
private def onTime := timing (moment 2030 10 4)
private def ref : PartRef := ⟨key,formed,"Lagerraum B8",onTime.notice.made.name,"Mietwohnungsbau H8"⟩
private def build : Review := ⟨onTime,ref,.ancillarySpace .yes,.createsRentalHousing .yes,.yes,.yes,.yes⟩
private def equipment : Review := {build with kind := .pieceOfLand .yes,planned := .equipsNewAndExistingHousing .yes}
private def late : Review := {build with timing := timing (moment 2030 10 5)}
private def delay : Delay :=
  ⟨ref,(moment 2031 1 15).day,(moment 2031 2 10).day,⟨"Verschobener Baubeginn festgestellt",tick (moment 2031 1 20),.yes⟩,.yes⟩
private def charge : Reduction := ⟨ref,.found 103200,.found 97400,.yes⟩
private def adverse : AdverseClause := ⟨key,formed,⟨"Senkung ausgeschlossen",formed,.yes⟩,.yes,.yes⟩

theorem partial_notice_needs_a_distinct_eligible_part_purpose_and_date :
    build.buildsRentalHousing.established ∧ equipment.equipsHousing.established ∧
    build.qualifies.established ∧ equipment.qualifies.established ∧ late.byDeadline.established false ∧
    ({build with noticeLimitedToThisPart := .no}.qualifies).established false ∧
    ({build with kind := .dwelling}.qualifies).established false ∧
    ({build with hasIndefiniteTenancy := .no}.qualifies).established false := by decide

theorem delay_and_rent_reduction_follow_the_exact_partial_notice :
    delay.extensionDays build = some 26 ∧ delay.extensionDays late = none ∧
    charge.newRent build = some 97400 ∧ charge.newRent late = none ∧
    ({charge with reducedMonthlyRentCents := .unknown}.entitlesToReduction build).established ∧
    ({charge with amountReasonableForPartRemoved := .no}.newRent build) = none ∧
    (build.findings (some delay) (some charge) (some adverse)).countP (·.supported) = 6 := by decide

private def demo (id description : String) (results : List (Branch String)) : PackageCase :=
  ⟨"RPT-573B-" ++ id,description,results,some asOf,[],[]⟩

def cases : List PackageCase := [
  demo "NEBENRAUM-FUER-MIETWOHNUNGSBAU" "Der bezeichnete Nebenraum wird für ein konkretes Mietwohnungsbauvorhaben fristgerecht gekündigt."
    build.findings,
  demo "GRUNDSTUECKSTEIL-ZUR-AUSSTATTUNG" "Ein Grundstücksteil soll dem neu zu schaffenden und dem vorhandenen Wohnraum als Ausstattung dienen."
    equipment.findings,
  demo "WOHNUNG-GANZ" "Die Erklärung richtet sich gegen den Wohnraum selbst."
    ({build with kind := .dwelling}.findings),
  demo "SPAETER-ZUGANG" "Die Teilkündigung geht nach Ablauf des maßgeblichen dritten Werktags zu."
    late.findings,
  demo "BAUBEGINN-VERZOEGERUNG" "Der rechtlich maßgebliche geplante Baubeginn verschiebt sich um 26 Tage."
    (build.findings (some delay)),
  demo "MIETSENKUNG" "Aufgrund der wirksamen Teilkündigung ist der bezeichnete niedrigere Mietbetrag als angemessen festgestellt."
    (build.findings none (some charge)),
  demo "NACHTEILIGE-ABWEICHUNG" "Eine vereinbarte Klausel schließt die gesetzliche Mietsenkung zum Nachteil des Mieters aus."
    (build.findings none none (some adverse))]

end Examples

def package : Package :=
  ⟨"residential-partial-termination","Teilkündigung von Nebenräumen und Grundstücksteilen (§ 573b BGB)",Examples.cases⟩

end GermanLegalLean.BGB.ResidentialPartialTermination
