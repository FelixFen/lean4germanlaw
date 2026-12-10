import GermanLegalLean.Statutes.BGB.LeaseContractForm
import GermanLegalLean.Statutes.BGB.ResidentialFixedTerm

namespace GermanLegalLean.BGB.OtherPropertyLeases

open AvoidanceGrounds (Moment)
open Deadlines (Date)
open LeaseContractForm (LeaseOriginReview LeaseFormReview)
open LeaseObligationsAndRentReduction (LeaseRef LeaseContext)
open LeaseTermEndAndRenewal (startOfDayTick)
open PerformanceBreach (Occurrence Record)
open ResidentialFixedTerm (Message)
open ResidentialTerminationForm (fact gap emit)
open TenantConversionProtection (AccommodationScope)
open Std.Time

abbrev parcelSource := "bgb.578.1.1.parcel-lease-corresponding-provisions"
abbrev formSource := "bgb.578.1.2.long-lease-without-text-form-is-indefinite"
abbrev otherSpaceSource := "bgb.578.2.1.additional-rules-for-nonresidential-rooms"
abbrev heatSource := "bgb.578.2.2.corresponding-heat-supply-rules"
abbrev heatDepartureSource := "bgb.578.2.2.agreed-departure-from-heat-supply-rules-allowed"
abbrev humanUseSource := "bgb.578.2.3.health-hazard-rule-for-rooms-intended-for-human-occupancy"
abbrev institutionSource := "bgb.578.3.1.additional-rules-for-qualifying-urgent-housing-letting"
abbrev publicDutySource := "bgb.578.3.2.fixed-term-for-public-duties-after-expiry"

structure Subparagraph where
  number : Nat
  letter : Option Char := none
  deriving BEq, Repr

instance (n : Nat) : OfNat Subparagraph n := ⟨⟨n,none⟩⟩
instance : Coe Nat Subparagraph := ⟨fun n => ⟨n,none⟩⟩

structure Citation where
  paragraph : String
  subparagraph : Option Subparagraph := none
  deriving BEq, Repr

private structure Extension where
  paragraph : String
  entireProvision : Bool
  includedSubparagraphs : List Subparagraph
  deriving Repr

private def Extension.matches (e : Extension) (c : Citation) : Bool :=
  e.paragraph == c.paragraph && match c.subparagraph with
  | none => e.entireProvision
  | some p => e.includedSubparagraphs.contains p

private def common : List Extension :=
  [⟨"554",true,[1,2]⟩,⟨"562",true,[1,2]⟩,⟨"562a",true,[]⟩,⟨"562b",true,[1,2]⟩,
   ⟨"562c",true,[]⟩,⟨"562d",true,[]⟩,⟨"566",true,[1,2]⟩,⟨"566a",true,[]⟩,
   ⟨"566b",true,[1,2]⟩,⟨"566c",true,[]⟩,⟨"566d",true,[]⟩,⟨"566e",true,[1,2]⟩,
   ⟨"567",true,[]⟩,⟨"567a",true,[]⟩,⟨"567b",true,[]⟩,⟨"570",true,[]⟩]

private def rooms : List Extension :=
  [⟨"552",false,[1]⟩,⟨"555a",false,[1,2,3]⟩,⟨"555b",true,[]⟩,⟨"555c",false,[1,2,3,4]⟩,
   ⟨"555d",false,[1,2,3,4,5,6]⟩,⟨"555e",false,[1,2]⟩,⟨"555f",true,[]⟩,⟨"569",false,[2]⟩]

private def provider : List Extension :=
  [⟨"557",true,[1,2,3,4]⟩,⟨"557a",false,[1,2,3,5]⟩,⟨"557b",false,[1,2,3,5]⟩,
   ⟨"558",true,[1,2,3,4,5,6]⟩,⟨"558a",true,[1,2,3,4,5]⟩,⟨"558b",true,[1,2,3,4]⟩,
   ⟨"558c",true,[1,2,3,4,5]⟩,⟨"558d",true,[1,2,3]⟩,⟨"558e",true,[]⟩,
   ⟨"559",true,[1,2,3,⟨3,some 'a'⟩,4,5,6]⟩,⟨"559a",true,[1,2,3,4,5]⟩,
   ⟨"559b",true,[1,2,3]⟩,⟨"559c",true,[1,2,3,4,5]⟩,⟨"559d",true,[]⟩,
   ⟨"561",true,[1,2]⟩,⟨"568",false,[1]⟩,⟨"569",false,[3,4,5]⟩,
   ⟨"573",true,[1,2,3,4]⟩,⟨"573a",true,[1,2,3,4]⟩,⟨"573b",true,[1,2,3,4,5]⟩,
   ⟨"573c",true,[1,2,3,4]⟩,⟨"573d",true,[1,2,3]⟩,⟨"575",true,[1,2,3,4]⟩,
   ⟨"575a",false,[1,3,4]⟩,⟨"577",true,[1,2,3,4,5]⟩,⟨"577a",true,[1,⟨1,some 'a'⟩,2,⟨2,some 'a'⟩,3]⟩]

inductive ObjectFacts where
  | parcel (isLeasedLand : Evidence)
  | nonResidentialRooms (intendedForHumanOccupancy : Evidence)
  | providerRooms (uses : AccommodationScope) (origin : LeaseOriginReview) (intendedForHumanOccupancy : Evidence)
  | other | unknown | disputed
  deriving Repr

structure Review where
  lease : LeaseContext
  atTime : Tick
  facts : ObjectFacts
  deriving Repr

def Review.scope (r : Review) (source : String) : Guard := r.lease.contract r.atTime source

def Review.kind (r : Review) (kind : LeaseObligationsAndRentReduction.LeaseKind) (source : String) : Guard :=
  match r.lease.kind with
  | .unresolved => gap source "Rechtlich festgestellte Art des Mietobjekts"
  | .disputed => fact source "Art des Mietobjekts ist streitig" .disputed
  | asserted => .all [.check "Die gesetzliche Objektgruppe passt zum Mietvertrag" (asserted == kind),
      fact source "Die rechtlich einschlägige Objektgruppe ist für diesen Vertrag bestimmt" r.lease.identifiedKind]

private def providerBeginning : Tick :=
  (startOfDayTick (PlainDate.ofYearMonthDayClip 2019 1 1)).getD 0

def Review.providerCondition (r : Review) : Guard := .all [
  r.scope institutionSource,
  match r.facts with
  | .providerRooms p origin _ => .all [
      p.correspondingApplication r.lease institutionSource,
      .check "Der Entstehungsbeleg ist genau dem Trägermietvertrag zugeordnet"
        (origin.lease == r.lease.key && !origin.arose.name.isEmpty),
      origin.arose.observed r.atTime "Rechtlicher Entstehungszeitpunkt dieses Trägermietverhältnisses" [institutionSource],
      fact institutionSource "Der ausgewiesene Zeitpunkt ist der für Art. 229 § 49 Abs. 3 EGBGB rechtliche Entstehungszeitpunkt"
        origin.legalOriginOfThisTenancy,
      .check "Der Trägermietvertrag ist frühestens am 1. Januar 2019 entstanden" (providerBeginning ≤ origin.arose.atTime)]
  | .unknown => gap institutionSource "Öffentlicher oder anerkannter privater Träger mit erfasstem Anmietungszweck"
  | .disputed => fact institutionSource "Trägerstellung oder Zweck der Raumanmietung ist streitig" .disputed
  | _ => .bottom]

def Review.parcel (r : Review) : Guard := .all [
  r.scope parcelSource,match r.facts with
  | .parcel legal => .all [r.kind .otherProperty parcelSource,fact parcelSource "Mietgegenstand ist das bestimmte Grundstück" legal]
  | .unknown => gap parcelSource "Mietgrundstück als Rechtsgegenstand"
  | .disputed => fact parcelSource "Mietgrundstück als Rechtsgegenstand ist streitig" .disputed
  | _ => .bottom]

def Review.room (r : Review) : Guard := .all [
  r.scope otherSpaceSource,match r.facts with
  | .nonResidentialRooms _ => r.kind .nonResidentialRooms otherSpaceSource
  | .providerRooms .. => .any [r.kind .nonResidentialRooms otherSpaceSource,r.providerCondition]
  | .unknown => gap otherSpaceSource "Nichtwohnraum oder eine durch § 578 Abs. 3 erfasste Anmietung von Räumen"
  | .disputed => fact otherSpaceSource "Einschlägige nicht unmittelbar wohnraummietrechtliche Raummiete ist streitig" .disputed
  | _ => .bottom]

def Review.humanOccupancy (r : Review) : Guard := .all [
  r.room,
  match r.facts with
  | .nonResidentialRooms e | .providerRooms _ _ e =>
    fact humanUseSource "Diese Räume sind rechtlich zum Aufenthalt von Menschen bestimmt" e
  | .unknown => gap humanUseSource "Zum menschlichen Aufenthalt bestimmbare Nutzungsart dieser Räume"
  | .disputed => fact humanUseSource "Nutzungsbestimmung für menschlichen Aufenthalt ist streitig" .disputed
  | _ => .bottom]

def Review.commonApplies (r : Review) (c : Citation) : Guard := .all [
  .check "Genannte Vorschrift ist von § 578 Abs. 1 Satz 1 erfasst" (common.any (·.matches c)),
  .any [r.parcel,r.room]]

def Review.roomApplies (r : Review) (c : Citation) : Guard := .all [
  .check "Genannte Vorschrift ist von § 578 Abs. 2 Satz 1 erfasst" (rooms.any (·.matches c)),r.room]

def Review.providerApplies (r : Review) (c : Citation) : Guard := .all [
  .check "Genannte Vorschrift ist von der zusätzlichen Verweisung des § 578 Abs. 3 Satz 1 erfasst" (provider.any (·.matches c)),
  r.providerCondition]

def Review.formReference (r : Review) (c : Citation) : Guard := .all [
  .check "§ 550 ist ohne Absatzgliederung mit der besonderen Formregel verwiesen" (c == ⟨"550",none⟩),
  .any [r.parcel,r.room]]

def Review.applies (r : Review) (c : Citation) : Guard := .any [
  r.commonApplies c,r.roomApplies c,r.providerApplies c,
  .all [.check "Gefahr für Menschen im Sinne von § 569 Abs. 1 ist besonders verwiesen"
      (c == ⟨"569",some 1⟩),r.humanOccupancy],
  .all [.check "Gewerbliche Wärmelieferung nach § 556c Abs. 1 und 2 ist besonders verwiesen"
      (c.paragraph == "556c" && c.subparagraph.any ([1,2] : List Subparagraph).contains),r.room],
  r.formReference c]

def Review.textFormApplies (r : Review) (f : LeaseFormReview) : Guard := .all [
  .any [r.parcel,r.room],
  .check "Formgutachten betrifft denselben Vertrag im selben rechtlich maßgeblichen Zeitpunkt"
    (f.regime.lease.key == r.lease.key && f.regime.lease.formation.atTime == r.lease.formation.atTime &&
      f.regime.lease.kind == r.lease.kind && f.regime.legallyRelevantAt == r.atTime),
  f.regime.requiredText,f.duration.exceedsOneYear f.regime]

def Review.indefiniteForMissingText (r : Review) (f : LeaseFormReview) : Guard := .all [
  r.textFormApplies f,.deny (f.file.holdsAs f.regime .text)]

structure HeatAgreement where
  lease : LeaseRef
  formed : Tick
  instrument : Occurrence
  refersToHeatConversionRules : Evidence := .unknown
  termsAgreedAndOtherwiseValid : Evidence := .unknown
  deriving Repr

def HeatAgreement.validDeparture (h : HeatAgreement) (r : Review) : Guard := .all [
  r.room,
  .check "Geprüfte Wärmelieferungsabrede ist genau diesem Raumvertrag zugeordnet"
    (h.lease == r.lease.key && h.formed == r.lease.formation.atTime && !h.instrument.name.isEmpty &&
      r.lease.formation.atTime ≤ h.instrument.atTime),
  h.instrument.observed r.atTime "Abrede zur Abweichung von den Wärmelieferungsregeln" [heatDepartureSource],
  fact heatDepartureSource "Die Abrede betrifft die entsprechend anwendbaren Wärmelieferungsregeln" h.refersToHeatConversionRules,
  fact heatDepartureSource "Die Parteien haben diese Abweichung im Übrigen wirksam vereinbart" h.termsAgreedAndOtherwiseValid]

inductive DutyBasis where
  | assignedByLaw (legalDuty : Evidence)
  | delegated (delegatedToThisLandlord : Evidence)
  | privateActivity | unknown | disputed
  deriving Repr

structure PublicTaskTerm where
  lease : LeaseRef
  formed : Tick
  task : String
  principal : String
  basis : DutyBasis
  endDay : Date
  fixedAtConclusion : Evidence := .unknown
  landlordIntendsThisUseAfterTerm : Evidence := .unknown
  notification : Message
  writing : Form.Facts
  specifiesThisReasonAtConclusion : Evidence := .unknown
  deriving Repr

private def PublicTaskTerm.formationEndAgrees (t : PublicTaskTerm) (r : Review) : Guard :=
  match r.lease.period.endsBefore,startOfDayTick (t.endDay.addDays 1) with
  | some stated,some exclusiveEnd =>
    if r.atTime == t.formed && r.lease.period.legallyCoversThisExtent == .yes && stated != exclusiveEnd then
      fact publicDutySource "Zwei festgestellte Endzeitpunkte bei Abschluss desselben Vertrags widersprechen sich" .disputed
    else .top
  | _,_ => .top

def PublicTaskTerm.permitted (t : PublicTaskTerm) (r : Review) : Guard := .all [
  r.providerCondition,
  .check "Geprüfte öffentliche Aufgabe, Vermieter, Mietvertrag und Befristungsabrede sind genau zugeordnet"
    (t.lease == r.lease.key && t.formed == r.lease.formation.atTime && t.principal == r.lease.key.landlord &&
      !t.task.isEmpty && (startOfDayTick (t.endDay.addDays 1)).any
        (fun ends => t.formed < ends && r.lease.period.beginsAt < ends)),
  fact publicDutySource "Bei Vertragsschluss wurde der konkret geprüfte Ablauf vereinbart" t.fixedAtConclusion,
  t.formationEndAgrees r,
  (match t.basis with
   | .assignedByLaw e => fact publicDutySource "Die bezeichnete öffentliche Aufgabe obliegt dem Vermieter" e
   | .delegated e => fact publicDutySource "Die bezeichnete öffentliche Aufgabe ist diesem Vermieter wirksam übertragen" e
   | .privateActivity => .bottom
   | .unknown => gap publicDutySource "Öffentliche Aufgabe des Vermieters oder wirksame Übertragung"
   | .disputed => fact publicDutySource "Zuordnung der öffentlichen Aufgabe ist streitig" .disputed),
  fact publicDutySource "Der Vermieter will diese Räume nach Ablauf gerade für diese öffentliche Aufgabe nutzen"
    t.landlordIntendsThisUseAfterTerm,
  Form.writtenForm t.writing,
  t.notification.delivered r.lease.key r.lease.formation.atTime r.atTime r.lease.key.landlord r.lease.key.tenant
    publicDutySource fun _ access => .check "Der Befristungsgrund wurde bis zum Vertragsschluss schriftlich mitgeteilt" (access ≤ t.formed),
  fact publicDutySource "Schriftliche Mitteilung bei Vertragsschluss benennt gerade diesen Befristungssachverhalt"
    t.specifiesThisReasonAtConclusion]

private def cite (c : Citation) : String :=
  "§ " ++ c.paragraph ++ match c.subparagraph with
  | some p => s!" Abs. {p.number}" ++ (p.letter.map String.singleton).getD ""
  | none => ""

def Review.findings (r : Review) (c : Citation) (f : Option LeaseFormReview := none)
    (heat : Option HeatAgreement := none) (task : Option PublicTaskTerm := none) : List (Branch String) :=
  let subject := r.lease.key.subject
  [emit "578-parcel-general-reference" [parcelSource] subject
    s!"{cite c} gilt für diesen Fall aufgrund der allgemeinen Verweisung entsprechend." (r.commonApplies c),
   emit "578-nonresidential-room-reference" [otherSpaceSource] subject
    s!"{cite c} gilt für die erfassten Räume aufgrund der erweiterten Verweisung entsprechend." (r.roomApplies c),
   emit "578-heat-supply-rules-correspond" [heatSource] subject
    "§ 556c Abs. 1 und 2 BGB und die Wärmelieferverordnung sind entsprechend anwendbar." r.room,
   emit "578-health-hazard-rule-for-occupiable-room" [humanUseSource] subject
    "§ 569 Abs. 1 BGB ist bei der festgestellten Raumnutzung entsprechend anwendbar." r.humanOccupancy,
   emit "578-further-provider-reference" [institutionSource] subject
    s!"{cite c} gilt aufgrund der zusätzlichen Verweisung für diesen Trägermietvertrag entsprechend." (r.providerApplies c)] ++
  (if c.paragraph == "550" then
    [emit "578-form-reference" [formSource] subject
      s!"{cite c} ist mit der in § 578 festgelegten Formregel entsprechend anwendbar." (r.formReference c)]
   else []) ++
  f.toList.flatMap (fun f => [
    emit "578-text-form-for-more-than-one-year" [formSource] subject
      "Für die auf länger als ein Jahr fest vereinbarte Miete ist in dieser Rechtslage Textform maßgeblich."
      (r.textFormApplies f),
    emit "578-indefinite-due-to-missing-text-form" [formSource] subject
      "Der ohne erforderliche Textform geschlossene Mietvertrag gilt als auf unbestimmte Zeit abgeschlossen."
      (r.indefiniteForMissingText f)]) ++
  heat.toList.map (fun agreement => emit "578-heat-supply-departure-valid" [heatDepartureSource] subject
    "Die konkrete abweichende Vereinbarung zur gewerblichen Wärmelieferung ist zulässig." (agreement.validDeparture r)) ++
  task.toList.map fun t => emit "578-public-task-fixed-term-permitted" [publicDutySource] subject
    "Der konkret mitgeteilte Bedarf für die bezeichnete öffentliche Aufgabe kann eine Befristung tragen."
    (t.permitted r)

namespace Examples

open LeaseContractForm (Linkage)
open LeaseObligationsAndRentReduction (LeaseKind)

private def date (y : Year.Offset) (m : Month.Ordinal) (d : Day.Ordinal) (sec : Fin 86400 := 0) : Moment :=
  ⟨PlainDate.ofYearMonthDayClip y m d,sec⟩
private def tick (m : Moment) : Tick := m.tick?.getD 0
private def reviewed := tick (date 2028 6 1)
private def formed := date 2026 1 7 32400
private def key : LeaseRef := ⟨"Miete H28","Hafenstraße 21, Liegenschaft A","Stadt Bremen","Zuflucht e.V."⟩

private def lease (kind : LeaseKind) (made : Moment := formed) : LeaseContext :=
  ⟨key,⟨"Vertrag H28 geschlossen",tick made,.yes⟩,⟨tick made,none,reviewed,.yes⟩,reviewed,kind,.yes,.yes,.yes⟩

private def parcel : Review := ⟨lease .otherProperty,reviewed,.parcel .yes⟩
private def room : Review := ⟨lease .nonResidentialRooms,reviewed,.nonResidentialRooms .yes⟩
private def storageRoom : Review := {room with facts := .nonResidentialRooms .no}
private def providerReview (l : LeaseContext) : Review :=
  let evidence : AccommodationScope := ⟨l.key,.recognizedPrivateWelfareProvider,.yes,.yes⟩
  ⟨l,reviewed,.providerRooms evidence ⟨l.key,l.formation,.yes⟩ .yes⟩
private def newProvider := providerReview (lease .nonResidentialRooms (date 2019 1 1))
private def oldProvider := providerReview (lease .nonResidentialRooms (date 2018 12 31 86399))

private def noTextForm (r : Review) (route : Linkage) : LeaseFormReview :=
  ⟨⟨r.lease,r.atTime,.yes,route,none,none⟩,
   ⟨r.lease.key,r.atTime,.found ⟨(date 2026 1 7).day,(date 2029 1 7).day⟩,.yes⟩,
   .noCompliantDocumentation r.lease.key r.atTime .yes .yes⟩
private def twoDeclarations : Form.DeclarationFacts := {
  readable := .yes, declarantNamed := .yes, declarationOnMedium := .yes,
  personallyAddressed := .yes, sufficientlyAccessibleRetention := .yes, unchangedReproduction := .yes}
private def inTextForm : LeaseFormReview :=
  {noTextForm parcel (.parcel .yes) with
    file := .checkedContract key reviewed {declarations := .bilateral twoDeclarations twoDeclarations} .yes}
private def oneYearOnly : LeaseFormReview :=
  let file := noTextForm parcel (.parcel .yes)
  {file with duration := {file.duration with term := .found ⟨(date 2026 1 7).day,(date 2027 1 7).day⟩}}

private def heating : HeatAgreement :=
  ⟨key,room.lease.formation.atTime,⟨"Wärmelieferabrede W28",tick (date 2026 2 8),.yes⟩,.yes,.yes⟩
private def offerTask (r : Review) : PublicTaskTerm :=
  let name := "Schriftliche Zweckangabe H28"
  let agreement := r.lease.formation.atTime
  let noticeDay : Moment := ⟨(date 2019 1 1).day,0⟩
  ⟨key,agreement,"Kommunale Unterbringung nach Katastrophen",key.landlord,.delegated .yes,(date 2031 12 31).day,
    .yes,.yes,⟨key,agreement,⟨name,agreement - 3600,.yes⟩,key.landlord,key.tenant,.occurred noticeDay,
      some (.assessed ⟨name,key.tenant,⟨agreement - 3600,agreement,.yes,.yes⟩,.yes⟩)⟩,
    {declarations := .single {actualDocument := .yes,handwrittenNameSignature := .yes}},.yes⟩
private def conflictingEndAtFormation : Review := {newProvider with
  atTime := newProvider.lease.formation.atTime
  lease := {newProvider.lease with
    period := {newProvider.lease.period with endsBefore := some (tick (date 2032 3 1))}}}

set_option maxHeartbeats 18000000
set_option maxRecDepth 12000

theorem corresponding_references_distinguish_parcel_rooms_and_cited_subsections :
    (parcel.applies ⟨"562",none⟩).established ∧
    (parcel.applies ⟨"554",some 1⟩).established ∧
    (parcel.applies ⟨"554",some 99⟩).established false ∧
    (parcel.applies ⟨"550",some 99⟩).established false ∧
    (parcel.applies ⟨"555a",some 1⟩).established false ∧
    (room.applies ⟨"555a",some 1⟩).established ∧
    (room.applies ⟨"555a",some 4⟩).established false ∧
    (room.applies ⟨"569",some 1⟩).established ∧
    (storageRoom.applies ⟨"569",some 1⟩).established false ∧
    (storageRoom.applies ⟨"569",some 2⟩).established := by decide

theorem long_lease_requires_text_and_lack_of_proof_leaves_duration_open :
    (parcel.applies ⟨"550",none⟩).established ∧
    (parcel.textFormApplies (noTextForm parcel (.parcel .yes))).established ∧
    (parcel.indefiniteForMissingText (noTextForm parcel (.parcel .yes))).established ∧
    (parcel.indefiniteForMissingText inTextForm).established false ∧
    (parcel.indefiniteForMissingText oneYearOnly).established false ∧
    (parcel.indefiniteForMissingText {inTextForm with file := .unresolved}).established = false ∧
    (parcel.indefiniteForMissingText {inTextForm with file := .unresolved}).established false = false ∧
    (parcel.indefiniteForMissingText (noTextForm room (.nonResidentialRooms .yes))).established false := by decide

theorem heat_rules_and_departures_depend_on_the_particular_room_lease :
    (room.applies ⟨"556c",some 1⟩).established ∧
    (room.applies ⟨"556c",some 2⟩).established ∧
    (room.applies ⟨"556c",some 3⟩).established false ∧
    (heating.validDeparture room).established ∧
    (heating.validDeparture parcel).established false ∧
    ({heating with lease := {key with contract := "Fremdakte"}}.validDeparture room).established false := by decide

theorem eligible_provider_requires_exact_temporal_scope_and_a_stated_public_duty :
    (newProvider.applies ⟨"577",none⟩).established ∧
    (newProvider.applies ⟨"577",some 5⟩).established ∧
    (newProvider.applies ⟨"577",some 99⟩).established false ∧
    (newProvider.applies ⟨"577a",some ⟨1,some 'a'⟩⟩).established ∧
    (newProvider.applies ⟨"577a",some ⟨1,some 'b'⟩⟩).established false ∧
    (oldProvider.applies ⟨"577",none⟩).established false ∧
    (room.applies ⟨"577",none⟩).established false ∧
    (newProvider.applies ⟨"575a",some 2⟩).established false ∧
    (newProvider.applies ⟨"575a",some 3⟩).established ∧
    ((offerTask newProvider).permitted newProvider).established ∧
    ((offerTask conflictingEndAtFormation).permitted conflictingEndAtFormation).established = false ∧
    ((offerTask conflictingEndAtFormation).permitted conflictingEndAtFormation).established false = false ∧
    ({offerTask newProvider with basis := .privateActivity}.permitted newProvider).established false ∧
    ({offerTask newProvider with specifiesThisReasonAtConclusion := .no}.permitted newProvider).established false := by decide

private def demo (id text : String) (results : List (Branch String)) (atTime : Tick := reviewed) : PackageCase :=
  ⟨"OPL-" ++ id,text,results,some atTime,[],[]⟩

def cases : List PackageCase := [
  demo "578-GRUNDSTUECK-PFANDRECHT" "Vermietet ist ausschließlich ein unbebautes Grundstück. Geprüft ist die Verweisung auf das Vermieterpfandrecht."
    (parcel.findings ⟨"562",none⟩),
  demo "578-GRUNDSTUECK-554-ABSATZ-99" "Für das unbebaute Mietgrundstück wird nach einer Verweisung auf § 554 Absatz 99 gefragt."
    (parcel.findings ⟨"554",some 99⟩),
  demo "578-GRUNDSTUECK-550-ABSATZ-99" "Für das Mietgrundstück wird nach einer Verweisung auf § 550 Absatz 99 gefragt."
    (parcel.findings ⟨"550",some 99⟩),
  demo "578-GRUNDSTUECK-KEINE-RAUMVERWEISUNG" "Vermietet ist ausschließlich ein unbebautes Grundstück. Eine Verweisung für sonstige Räume soll herangezogen werden."
    (parcel.findings ⟨"555a",some 1⟩),
  demo "578-GRUNDSTUECK-TEXTFORM-FEHLT" "Für das Grundstück wurde eine feste Dreijahresmiete vereinbart. Die erforderliche Textform fehlt nach der geprüften Akte."
    (parcel.findings ⟨"550",none⟩ (some (noTextForm parcel (.parcel .yes)))),
  demo "578-GRUNDSTUECK-TEXTFORM-BELEGT" "Beide Parteien gaben lesbare, dauerhaft gespeicherte Erklärungen zum selben Dreijahresvertrag ab."
    (parcel.findings ⟨"550",none⟩ (some inTextForm)),
  demo "578-GRUNDSTUECK-TEXTFORM-OFFEN" "Die Parteien haben eine Dreijahresmiete vereinbart. Ob Textform eingehalten ist, bleibt in der Akte offen."
    (parcel.findings ⟨"550",none⟩ (some {inTextForm with file := .unresolved})),
  demo "578-GRUNDSTUECK-GENAU-EIN-JAHR" "Die Mietdauer beträgt genau ein Jahr. In dieser Akte liegt keine Textform vor."
    (parcel.findings ⟨"550",none⟩ (some oneYearOnly)),
  demo "578-RAUM-ERHALTUNG-ABS1" "Für den als Büro vermieteten Raum wird die entsprechende Anwendung des § 555a Abs. 1 geprüft."
    (room.findings ⟨"555a",some 1⟩),
  demo "578-RAUM-ERHALTUNG-ABS4" "Für denselben Büroraum wird die entsprechende Anwendung des § 555a Abs. 4 geprüft."
    (room.findings ⟨"555a",some 4⟩),
  demo "578-RAUM-ZUM-MENSCHENAUFENTHALT" "Der Büroraum ist zum Aufenthalt von Menschen bestimmt."
    (room.findings ⟨"569",some 1⟩),
  demo "578-LAGERRAUM-OHNE-MENSCHENAUFENTHALT" "Der Lagerraum ist nach geprüfter Nutzungsbestimmung nicht zum Aufenthalt von Menschen bestimmt."
    (storageRoom.findings ⟨"569",some 1⟩),
  demo "578-RAUM-WAERMELIEFERUNG-ABREDE" "Vermieterin und Mieter haben im Raumvertrag eine konkret bezeichnete abweichende Regel zur Wärmelieferung wirksam vereinbart."
    (room.findings ⟨"556c",some 1⟩ none (some heating)),
  demo "578-TRAEGER-SEIT-2019" "Der anerkannte Wohlfahrtsträger mietete Räume ab dem 1. Januar 2019 zur Unterbringung von Menschen mit dringendem Wohnungsbedarf."
    (newProvider.findings ⟨"577",none⟩),
  demo "578-TRAEGER-577-ABSATZ-99" "Für den erfassten Trägervertrag wird nach einer Verweisung auf § 577 Absatz 99 gefragt."
    (newProvider.findings ⟨"577",some 99⟩),
  demo "578-TRAEGER-577A-ABSATZ-1A" "Für den erfassten Trägervertrag wird der tatsächlich vorhandene § 577a Absatz 1a geprüft."
    (newProvider.findings ⟨"577a",some ⟨1,some 'a'⟩⟩),
  demo "578-TRAEGER-ALTVERTRAG" "Das inhaltlich vergleichbare Trägermietverhältnis entstand noch am 31. Dezember 2018."
    (oldProvider.findings ⟨"577",none⟩),
  demo "578-TRAEGER-OEFFENTLICHE-AUFGABE" "Die Vermieterin will die Räume nach dem Ablauf für die ihr übertragene öffentliche Aufgabe nutzen. Sie hat denselben Befristungsgrund bei Vertragsschluss schriftlich mitgeteilt."
    (newProvider.findings ⟨"575",none⟩ none none (some (offerTask newProvider))),
  demo "578-TRAEGER-WIDERSPRECHENDE-ENDTERMINE" "Im Zeitpunkt desselben Vertragsschlusses sind zwei unvereinbare Vertragsenden für die geprüfte Trägermiete angegeben."
    (conflictingEndAtFormation.findings ⟨"575",none⟩ none none (some (offerTask conflictingEndAtFormation)))
    conflictingEndAtFormation.atTime,
  demo "578-TRAEGER-PRIVATNUTZUNG" "Als einziger Befristungsgrund wird im geprüften Zweig eine Folgeverwendung für eine private Tätigkeit angegeben."
    (newProvider.findings ⟨"575",none⟩ none none (some {offerTask newProvider with basis := .privateActivity}))]

end Examples

def package : Package :=
  ⟨"other-property-leases","Grundstücke, sonstige Räume und Trägermietverträge (§ 578 BGB)",Examples.cases⟩

end GermanLegalLean.BGB.OtherPropertyLeases
