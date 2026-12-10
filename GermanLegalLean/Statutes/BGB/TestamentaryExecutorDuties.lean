import GermanLegalLean.Statutes.BGB.EstatePartition
import GermanLegalLean.Statutes.BGB.TestamentaryExecutorAssumption

namespace GermanLegalLean.BGB.TestamentaryExecutorDuties

open EstatePartition (Demand Scope)
open InheritanceAcceptance (Observed)
open TestamentaryExecutorAppointment (Acceptance)
open TestamentaryExecutorAssumption (AppointmentRef)

abbrev implementSource := "bgb.2203.1.executor-must-implement-testamentary-dispositions"
abbrev partitionSource := "bgb.2204.1.1.partition-among-coheirs-under-statutory-rules"
abbrev hearingSource := "bgb.2204.2.1.hear-heirs-on-partition-plan-before-implementation"
abbrev manageSource := "bgb.2205.1.executor-must-administer-estate"
abbrev possessionSource := "bgb.2205.2.entitled-to-take-possession-of-estate"
abbrev disposalSource := "bgb.2205.2.entitled-to-dispose-of-estate-assets"
abbrev giftSource := "bgb.2205.3.gratuitous-disposition-requires-moral-duty-or-propriety"

private def fact (label : String) (value : Evidence) (refs : List String) : Guard := .fact label value refs
private def gap (label : String) (refs : List String) : Guard := fact label .unknown refs

private def emit (id subject outcome : String) (refs : List String) (test : Guard)
    (time : Option Tick := none) : Branch String :=
  ⟨id,refs,subject,outcome,test,if test.established then time else none⟩

structure OfficeState where
  context : TestamentaryExecutorAppointment.Context
  accepted : Acceptance
  atTime : Tick
  stillHoldsThisOfficeAtTime : Evidence := .unknown
  deriving Repr

def OfficeState.ref (o : OfficeState) : AppointmentRef :=
  ⟨o.context.key,o.accepted.person,o.accepted.appointment⟩

def OfficeState.operative (o : OfficeState) (refs : List String) : Guard := .all [
  o.context.bound refs,
  .check "Eine vom Erblasser verschiedene Person hat die konkrete Ernennung angenommen"
    (!o.accepted.person.isEmpty && o.accepted.person != o.context.will.testator),
  .check "Der maßgebliche Amtsstand liegt bis zum Bewertungszeitpunkt" (o.atTime ≤ o.context.asOf),
  o.accepted.established o.context o.accepted.person refs,
  o.accepted.accepted.byTime "Die wirksame Amtsannahme liegt am maßgeblichen Zeitpunkt bereits vor" o.atTime refs,
  fact "Gerade dieses Amt besteht für diese Person am geprüften Zeitpunkt" o.stillHoldsThisOfficeAtTime refs]

structure LastDisposition where
  office : AppointmentRef
  instrument : String
  clause : String
  legallyOperativeInThisEstate : Evidence := .unknown
  assignedToThisExecutorsImplementation : Evidence := .unknown
  deriving Repr

def LastDisposition.duty (d : LastDisposition) (o : OfficeState) : Guard :=
  let refs := [implementSource]
  if d.office != o.ref then gap "Die umzusetzende Verfügung ist der konkret geprüften Testamentsvollstreckung zugeordnet" refs
  else .all [o.operative refs,
    .check "Verfügung und das sie enthaltende Instrument sind bestimmt" (!d.instrument.isEmpty && !d.clause.isEmpty),
    fact "Die konkrete letztwillige Verfügung ist für den Nachlass rechtlich wirksam"
      d.legallyOperativeInThisEstate refs,
    fact "Die Ausführung gerade dieser Verfügung fällt nach der Anordnung in dieses Amt"
      d.assignedToThisExecutorsImplementation refs]

def LastDisposition.finding (d : LastDisposition) (o : OfficeState) : Branch String :=
  emit "2203-executor-must-implement-the-disposition" d.clause
    "Der Testamentsvollstrecker hat die zugeordnete letztwillige Verfügung auszuführen."
    [implementSource] (d.duty o) (some o.atTime)

structure PartitionTask where
  office : AppointmentRef
  partitionReview : Demand
  partitionAssignedInThisScope : Evidence := .unknown
  deriving Repr

def PartitionTask.duty (p : PartitionTask) (o : OfficeState) : Guard :=
  let refs := [partitionSource]
  let m := p.partitionReview.matter
  let e := m.context
  let c := o.context
  if p.office != o.ref || e.id != c.will.review.caseId || e.decedent != c.will.testator ||
      e.estate != c.estate || e.fallAt != c.fall then
    gap "Auseinandersetzung und Amtsstellung betreffen denselben Erbfall und Nachlass" refs
  else .all [o.operative refs,m.live o.atTime refs,
    fact "Gerade diese Auseinandersetzung fällt im bezeichneten Umfang in das Amt"
      p.partitionAssignedInThisScope refs]

def PartitionTask.currentlyUnimpeded (p : PartitionTask) (o : OfficeState) : Guard :=
  let d := p.partitionReview
  let m := d.matter
  let t := o.atTime
  .all [
    .deny (d.uncertainShares.someGround (·.applies m t) t "Aufschub wegen unbestimmter Erbteile ist geprüft"
      [partitionSource,"bgb.2043.1.1.uncertain-shares-pending-birth","bgb.2043.2.1.uncertain-shares-pending-other-decisions"]),
    .deny (d.restrictions.someGround (·.impedes m t d.importantGround) t "Geltende Teilungsbindungen sind geprüft"
      [partitionSource,"bgb.2044.1.1.testamentary-restriction"]),
    .deny (d.creditorPostponements.someGround (·.applies m t) t "Wirksame Aufschubverlangen wegen Gläubigerverfahren sind geprüft"
      [partitionSource,"bgb.2045.1.creditor-process-postponement"])]

inductive HearingAuthority where
  | incumbent (heldThisOfficeAtHearing : Evidence)
  | otherwiseAuthorized (actor : String) (legallyAttributableToThisPlanAndOffice : Evidence)
  | unknown | disputed
  deriving Repr

def HearingAuthority.applies (a : HearingAuthority) (o : OfficeState) (heardAt : Tick) : Guard :=
  let refs := [hearingSource]
  match a with
  | .incumbent held => .all [
    o.accepted.accepted.byTime "Die Amtsannahme lag im Zeitpunkt der Anhörung bereits vor" heardAt refs,
    fact "Die Anhörung nahm der zu diesem Zeitpunkt amtierende Testamentsvollstrecker vor" held refs]
  | .otherwiseAuthorized actor attributable => .all [
    .check "Die anhörende Person mit anderer rechtlicher Befugnis ist bestimmt"
      (!actor.isEmpty && actor != o.context.will.testator),
    fact "Die Handlung dieser Person war im Zeitpunkt der Anhörung für dieselbe Planfassung rechtlich zurechenbar"
      attributable refs]
  | .unknown => gap "Befugnis der Person zur Anhörung über diese Planfassung im Zeitpunkt der Handlung" refs
  | .disputed => fact "Befugnis zur Anhörung in diesem Zeitpunkt ist streitig" .disputed refs

structure PlanHearing where
  office : AppointmentRef
  plan : String
  revision : String
  member : String
  record : String
  heard : Observed := {}
  legallyHeardOnThisPlan : Evidence := .unknown
  authority : HearingAuthority := .unknown
  deriving Repr

structure PartitionPlan where
  task : PartitionTask
  id : String
  revision : String
  contentRecorded : Observed := {}
  conformsToSubstantivePartitionRules : Evidence := .unknown
  hearings : List PlanHearing := []
  hearingHistoryComplete : Evidence := .unknown
  deriving Repr

def PartitionPlan.identified (p : PartitionPlan) (o : OfficeState) : Guard :=
  let refs := [partitionSource,hearingSource]
  .all [p.task.duty o,
    .check "Gerade der konkret vorgesehene Teilungsplan und seine Fassung sind bezeichnet"
      (!p.id.isEmpty && !p.revision.isEmpty),
    p.contentRecorded.byTime "Der Inhalt der geprüften Planfassung steht für die Anhörung fest" o.atTime refs]

private def incompatible (a b : Evidence) : Bool :=
  a == .disputed || b == .disputed || (a == .yes && b == .no) || (a == .no && b == .yes)

def PlanHearing.conflictsWith (h k : PlanHearing) : Bool :=
  let authorityConflict := match h.authority,k.authority with
    | .incumbent a,.incumbent b => incompatible a b
    | .otherwiseAuthorized actor a,.otherwiseAuthorized other b => actor == other && incompatible a b
    | _,_ => false
  !h.record.isEmpty && h.record == k.record && h.office == k.office &&
    h.plan == k.plan && h.revision == k.revision && h.member == k.member &&
    (authorityConflict || incompatible h.heard.occurred k.heard.occurred ||
      incompatible h.legallyHeardOnThisPlan k.legallyHeardOnThisPlan ||
      (h.heard.occurred == .yes && k.heard.occurred == .yes && h.heard.time.isSome &&
        k.heard.time.isSome && h.heard.time != k.heard.time))

def PlanHearing.verifiedBefore (h : PlanHearing) (p : PartitionPlan) (o : OfficeState) : Guard :=
  let refs := [hearingSource]
  let community := p.task.partitionReview.matter.community
  .all [.check "Anhörung ist der konkreten Person, diesem Amt und derselben Planfassung zugeordnet"
      (h.office == o.ref && h.plan == p.id && h.revision == p.revision && !h.member.isEmpty && !h.record.isEmpty),
    (match h.heard.time,p.contentRecorded.time with
     | some atHearing,some start => .all [
       .check "Erben wurden über einen bereits feststehenden Planinhalt angehört" (start ≤ atHearing),
       if atHearing == o.atTime then gap "Reihenfolge zwischen Anhörung und Vollzug bei gleicher Zeitmarke" refs
       else .check "Anhörung liegt vor der vorgesehenen Ausführung" (atHearing < o.atTime),
       h.authority.applies o atHearing,
       community.memberAt h.member atHearing refs]
     | _,_ => gap "Zeitliche Einordnung der Anhörung über diese Planfassung" refs),
    (if p.hearings.any (h.conflictsWith ·) then
      fact "Die Einträge zu derselben Anhörung widersprechen einander" .disputed refs
     else .all [
       h.heard.byTime "Anhörung für diesen Miterben ist belegt" o.atTime refs,
       fact "Der Miterbe wurde zu genau dieser Fassung rechtlich hinreichend gehört"
         h.legallyHeardOnThisPlan refs])]

def PartitionPlan.heirsIdentified (p : PartitionPlan) (o : OfficeState) : Guard :=
  let refs := [hearingSource]
  let community := p.task.partitionReview.matter.community
  .all [community.membersKnownAt o.atTime refs,
    if community.members.any (fun m => m.person.isEmpty && m.evidenceAt o.atTime != .no) then
      gap "Die Identität jedes möglichen aktuellen Miterben ist für die Anhörung geklärt" refs
    else .top]

def PartitionPlan.heardAllBefore (p : PartitionPlan) (o : OfficeState) : Guard :=
  let refs := [hearingSource]
  let community := p.task.partitionReview.matter.community
  let known := p.heirsIdentified o
  .all [p.identified o,known,
    if known.established then .all ((community.currentMembers o.atTime).map fun person =>
      let forPerson := p.hearings.filter (fun h =>
        h.office == o.ref && h.plan == p.id && h.revision == p.revision && h.member == person)
      let missing := match p.hearingHistoryComplete with
        | .yes => .bottom
        | .disputed => fact "Vollständigkeit der für diese Person erfassten Anhörungen ist streitig" .disputed refs
        | _ => gap "Weitere Anhörungen dieser Person über genau diese Planfassung sind geprüft" refs
      .any (forPerson.map (·.verifiedBefore p o) ++ [missing]))
    else .top]

def PartitionPlan.ready (p : PartitionPlan) (o : OfficeState) : Guard := .all [
  p.heardAllBefore o,p.task.currentlyUnimpeded o,
  fact "Der konkrete Auseinandersetzungsplan genügt den einschlägigen Regeln der §§ 2042 bis 2057a"
    p.conformsToSubstantivePartitionRules [partitionSource]]

def PartitionPlan.findings (p : PartitionPlan) (o : OfficeState) : List (Branch String) :=
  [emit "2204-executor-must-procure-partition" o.context.estate
    "Der Testamentsvollstrecker hat die zugeordnete Auseinandersetzung zwischen den Miterben nach den gesetzlichen Teilungsregeln zu bewirken."
    [partitionSource] (p.task.duty o) (some o.atTime),
   emit "2204-executor-must-hear-the-heirs-on-the-plan" p.id
    "Vor der Ausführung des konkret bezeichneten Auseinandersetzungsplans sind die Erben zu hören."
    [hearingSource] (p.identified o),
   emit "2204-all-heirs-heard-before-plan-implementation" p.id
    "Für alle Erben ist die vorherige Anhörung zu der für die Ausführung vorgesehenen Planfassung belegt."
    [hearingSource] (p.heardAllBefore o),
   emit "2204-partition-plan-ready-for-implementation" p.id
    "Für die vorgesehene Ausführung sind Anhörung, Teilungsreife und Übereinstimmung mit den gesetzlichen Teilungsregeln festgestellt."
    [partitionSource,hearingSource] (p.ready o) (some o.atTime)]

structure Administration where
  office : AppointmentRef
  scope : Scope
  managementAssignedInThisScope : Evidence := .unknown
  deriving Repr

def Administration.duty (a : Administration) (o : OfficeState) : Guard :=
  let refs := [manageSource]
  if a.office != o.ref then gap "Verwaltung ist der konkret geprüften Testamentsvollstreckung zugeordnet" refs
  else .all [o.operative refs,
    .check "Verwalteter Nachlassumfang ist bezeichnet" !a.scope.subject.isEmpty,
    fact "Das Amt umfasst die Nachlassverwaltung im bezeichneten Umfang" a.managementAssignedInThisScope refs]

structure EstateAsset where
  office : AppointmentRef
  id : String
  belongsToEstateAtReviewedTime : Evidence := .unknown
  canBeTakenIntoPossession : Evidence := .unknown
  deriving Repr

def EstateAsset.within (v : EstateAsset) (a : Administration) (o : OfficeState) (source : String) : Guard :=
  if v.office != o.ref then gap "Nachlassgegenstand ist genau dieser Amtsstellung zugeordnet" [source]
  else .all [a.duty o,
    .check "Der konkrete Nachlassgegenstand liegt im übertragenen Verwaltungsumfang"
      (!v.id.isEmpty && a.scope.overlaps (.asset v.id)),
    fact "Der bezeichnete Gegenstand gehört zum Nachlass im Zeitpunkt der Handlung"
      v.belongsToEstateAtReviewedTime [source]]

def EstateAsset.mayPossess (v : EstateAsset) (a : Administration) (o : OfficeState) : Guard := .all [
  v.within a o possessionSource,
  fact "Der konkret bezeichnete Gegenstand ist einer Inbesitznahme zugänglich"
    v.canBeTakenIntoPossession [possessionSource]]

inductive DispositionBasis where
  | forValue
  | gratuitous (followsMoralDuty : Evidence) (requiredByPropriety : Evidence)
  | unknown | disputed
  deriving Repr

def DispositionBasis.allows (b : DispositionBasis) : Guard :=
  let refs := [giftSource]
  match b with
  | .forValue => fact "Die Verfügung ist rechtlich als entgeltlich geprüft" .yes refs
  | .gratuitous moral custom => .any [
    fact "Die konkrete unentgeltliche Verfügung entspricht im geprüften Umfang einer sittlichen Pflicht" moral refs,
    fact "Die konkrete unentgeltliche Verfügung entspricht im geprüften Umfang einer auf den Anstand zu nehmenden Rücksicht" custom refs]
  | .unknown => gap "Entgeltlichkeit und gesetzliche Voraussetzungen einer unentgeltlichen Verfügung sind geprüft" refs
  | .disputed => fact "Einordnung der Verfügung und Anwendbarkeit der gesetzlichen Ausnahme sind streitig" .disputed refs

structure AssetDisposition where
  asset : EstateAsset
  id : String
  basis : DispositionBasis := .unknown
  restrictedByTestament : Evidence := .unknown
  deriving Repr

def AssetDisposition.authorized (d : AssetDisposition) (a : Administration) (o : OfficeState) : Guard := .all [
  .check "Die konkrete Verfügung über den bezeichneten Nachlassgegenstand ist bestimmt" !d.id.isEmpty,
  d.asset.within a o disposalSource,
  .deny (fact "Nach dem Willen des Erblassers soll die Befugnis zur konkreten Verfügung nicht zustehen (§ 2208 Abs. 1)"
    d.restrictedByTestament [disposalSource]),
  d.basis.allows]

def Administration.findings (a : Administration) (o : OfficeState) (d : AssetDisposition) : List (Branch String) :=
  [emit "2205-executor-must-administer-estate" a.scope.subject
    "Der Testamentsvollstrecker hat den Nachlass im geprüften Umfang zu verwalten."
    [manageSource] (a.duty o) (some o.atTime),
   emit "2205-executor-may-take-possession" d.asset.id
    "Der Testamentsvollstrecker darf den bezeichneten Nachlassgegenstand in Besitz nehmen."
    [possessionSource] (d.asset.mayPossess a o) (some o.atTime),
   emit "2205-executor-has-disposition-authority" d.id
    "Der Testamentsvollstrecker ist zur bezeichneten Verfügung über den Nachlassgegenstand befugt."
    [disposalSource,giftSource] (d.authorized a o) (some o.atTime)]

namespace Examples

private def office (id : String) : OfficeState :=
  let c : TestamentaryExecutorAppointment.Context :=
    ⟨⟨⟨id,"",92,.yes⟩,"Testament W47","Farid",Observed.at 9⟩,
      "Nachlass N61","Vollstreckungsanordnung",27,Observed.at 27,.yes,"Nachlassgericht Saar",.yes⟩
  ⟨c,⟨c.key,"Luan","Ernennung L47",Observed.at 35,.yes⟩,70,.yes⟩

private def lastClause (o : OfficeState) : LastDisposition :=
  ⟨o.ref,"Testament W47","Vermächtnis des Familienarchivs",.yes,.yes⟩

private def member (name : String) : EstateCommunity.Member :=
  ⟨name,.yes,27,92,.yes,.unknown,some ⟨1,2⟩,.yes⟩

private def partition (o : OfficeState) : PartitionTask :=
  let c := o.context
  let e : EstateInterimAdministration.Estate :=
    ⟨c.will.review.caseId,"",c.will.testator,c.estate,c.fall,c.asOf,.yes,.yes⟩
  let community : EstateCommunity.Community :=
    ⟨e,[member "Mehmet",member "Mavi"],.yes,.yes,.undividedThrough c.asOf .yes⟩
  let d : Demand := ⟨⟨community,.entireEstate,"Mehmet",.yes,.yes⟩,
    ⟨[],some 92,.yes⟩,⟨[],some 92,.yes⟩,⟨[],some 92,.yes⟩,.no⟩
  ⟨o.ref,d,.yes⟩

private def heard (o : OfficeState) (person : String) (atTime : Tick) : PlanHearing :=
  ⟨o.ref,"Teilungsplan P53","Fassung 2",person,s!"Protokoll {person} bei {atTime}",Observed.at atTime,.yes,.incumbent .yes⟩

private def proposed (o : OfficeState) : PartitionPlan :=
  ⟨partition o,"Teilungsplan P53","Fassung 2",Observed.at 49,.yes,
    [heard o "Mehmet" 60,heard o "Mavi" 63],.yes⟩

private def pendingBirth (o : OfficeState) : EstatePartition.PendingShares :=
  ⟨"Erbanteile wegen erwarteter Geburt",o.context.estate,.entireEstate,.expectedBirth,
    Observed.at 46,.yes,.pendingThrough o.context.asOf .yes⟩

private def withPendingBirth (o : OfficeState) (p : PartitionPlan) : PartitionPlan :=
  let review := p.task.partitionReview
  let matter := review.matter
  { p with task := { p.task with partitionReview := { review with
      matter := {matter with community := {matter.community with rosterCompleteForFall := .unknown}}
      uncertainShares := ⟨[pendingBirth o],some o.context.asOf,.yes⟩ }}}

private def administration (o : OfficeState) : Administration := ⟨o.ref,.entireEstate,.yes⟩

private def disposal (o : OfficeState) (b : DispositionBasis := .forValue) : AssetDisposition :=
  ⟨⟨o.ref,"Werkzeugschrank G55",.yes,.yes⟩,"Übereignung V77",b,.no⟩

private def openQuestion (g : Guard) : Bool := !g.established && !g.established false

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem an_operative_office_must_execute_the_valid_assigned_disposition :
    let o := office "performance"
    let d := lastClause o
    let self := {o with accepted := {o.accepted with person := o.context.will.testator}}
    (d.duty o).established &&
    (d.duty {o with atTime := 34}).established false &&
    (d.duty {o with stillHoldsThisOfficeAtTime := .no}).established false &&
    ({d with assignedToThisExecutorsImplementation := .no}.duty o).established false &&
    ({d with legallyOperativeInThisEstate := .no}.duty o).established false &&
    ((lastClause self).duty self).established false &&
    ((administration self).duty self).established false &&
    ((disposal self).authorized (administration self) self).established false &&
    openQuestion (d.duty (office "another estate")) := by decide

theorem an_estate_partition_duty_can_exist_while_actual_partition_is_statutorily_delayed :
    let o := office "partition"
    let p := proposed o
    let pending := withPendingBirth o p
    let noDesk := {p with task := {p.task with partitionAssignedInThisScope := .no}}
    let wrongSubstance := {p with conformsToSubstantivePartitionRules := .no}
    (p.task.duty o).established &&
    (p.ready o).established &&
    (pending.task.duty o).established &&
    (pending.ready o).established false &&
    (noDesk.task.duty o).established false &&
    (wrongSubstance.task.duty o).established &&
    (wrongSubstance.ready o).established false := by decide

theorem each_current_heir_must_be_heard_before_execution_about_the_same_version :
    let o := office "hearing"
    let p := proposed o
    let first := heard o "Mehmet" 60
    let second := heard o "Mavi" 63
    let previous := {p with revision := "Fassung 3"}
    let late := {p with hearings := [first,heard o "Mavi" 71]}
    let sameTime := {p with hearings := [first,heard o "Mavi" 70]}
    let repeated := {p with hearings := [first,second,heard o "Mavi" 66]}
    let disputed := {second with legallyHeardOnThisPlan := .no}
    let inconsistent := {p with hearings := [first,second,disputed]}
    (p.heardAllBefore o).established &&
    (previous.heardAllBefore o).established false &&
    (late.heardAllBefore o).established false &&
    openQuestion (sameTime.heardAllBefore o) &&
    (repeated.heardAllBefore o).established &&
    openQuestion (inconsistent.heardAllBefore o) &&
    openQuestion ({p with hearings := [first],hearingHistoryComplete := .unknown}.heardAllBefore o) := by decide

theorem a_hearing_requires_an_exercised_office_or_separate_authority_at_that_time :
    let o := office "hearing-authority"
    let p := proposed o
    let first := heard o "Mehmet" 31
    let second := heard o "Mavi" 33
    let early := {p with contentRecorded := Observed.at 30,hearings := [first,second]}
    let attributable := {early with hearings := early.hearings.map fun (h : PlanHearing) =>
      {h with authority := .otherwiseAuthorized "Lale" .yes}}
    let unclear := {early with hearings := early.hearings.map fun (h : PlanHearing) =>
      {h with authority := .otherwiseAuthorized "Lale" .unknown}}
    (p.heardAllBefore o).established &&
    (early.heardAllBefore o).established false &&
    (early.ready o).established false &&
    (attributable.heardAllBefore o).established &&
    (attributable.ready o).established &&
    openQuestion (unclear.heardAllBefore o) := by decide

theorem an_unidentified_current_coheir_leaves_the_required_hearings_unresolved :
    let o := office "unidentified"
    let p := proposed o
    let members := p.task.partitionReview.matter.community.members
    let unidentified := {p with task.partitionReview.matter.community.members := members ++ [member ""]}
    let screenedOut := {p with task.partitionReview.matter.community.members := members ++
      [{member "" with heirAtFall := .no,memberDuringWindow := .no}]}
    (unidentified.task.duty o).established &&
    openQuestion (unidentified.heardAllBefore o) &&
    openQuestion (unidentified.ready o) &&
    (screenedOut.heardAllBefore o).established := by decide

theorem the_administration_and_asset_powers_are_scoped_and_gratuitous_disposal_needs_a_proved_exception :
    let o := office "administer"
    let a := administration o
    let d := disposal o
    let limited := {a with scope := .asset "Bücherregal X33"}
    let specific := {a with scope := .asset d.asset.id}
    let reserved := {d with restrictedByTestament := .yes}
    let unknownRestriction := {d with restrictedByTestament := .unknown}
    let seized := {d.asset with canBeTakenIntoPossession := .no}
    (a.duty o).established &&
    (d.asset.mayPossess a o).established &&
    (seized.mayPossess a o).established false &&
    (d.authorized a o).established &&
    (d.authorized limited o).established false &&
    (d.asset.mayPossess limited o).established false &&
    (specific.duty o).established &&
    (d.asset.mayPossess specific o).established &&
    (reserved.authorized specific o).established false &&
    openQuestion (unknownRestriction.authorized specific o) &&
    ((disposal o (.gratuitous .yes .no)).authorized a o).established &&
    ((disposal o (.gratuitous .no .yes)).authorized a o).established &&
    ((disposal o (.gratuitous .no .no)).authorized a o).established false &&
    openQuestion ((disposal o (.gratuitous .unknown .no)).authorized a o) := by decide

private def showCase (o : OfficeState) (description : String) (findings : List (Branch String)) : PackageCase :=
  ({o.context.will.review with description} : TestamentaryDesignations.Evaluation).toCase findings
    ["Amtsstand, Nachlassumfang und Inhalt der konkret geprüften Handlung sind zum maßgeblichen Zeitpunkt festgestellt."]

private def planCase (o : OfficeState) (description : String) (p : PartitionPlan) : PackageCase :=
  showCase o description (p.findings o)

private def assetCase (o : OfficeState) (description : String) (a : Administration)
    (d : AssetDisposition) : PackageCase := showCase o description (a.findings o d)

def cases : List PackageCase := [
  (let o := office "TV2203-vermaechtnis-im-testamentsvollstreckeramt"
   showCase o "Zum übernommenen Amt gehört die Ausführung des wirksamen Vermächtnisses des Familienarchivs."
     [(lastClause o).finding o]),
  (let o := office "TV2203-verfuegung-ausserhalb-des-amts"
   let d := {lastClause o with assignedToThisExecutorsImplementation := .no}
   showCase o "Das Testament weist die konkrete Verfügung nachweislich außerhalb dieses Testamentsvollstreckeramts zu."
     [d.finding o]),
  (let o := office "TV2203-angebliche-amtsannahme-durch-den-erblasser"
   let self := {o with accepted := {o.accepted with person := o.context.will.testator}}
   showCase self "Die nach dem Erbfall dokumentierte angebliche Amtsannahme nennt den bereits verstorbenen Erblasser selbst."
     [(lastClause self).finding self]),
  (let o := office "TV2204-auseinandersetzung-nach-anhoerung"
   planCase o "Für die Auseinandersetzung der Erbengemeinschaft sind alle Miterben zur vorgesehenen Planfassung gehört."
     (proposed o)),
  (let o := office "TV2204-unbestimmte-erbteile-hindern-vollzug"
   planCase o "Vor der Ausführung des Plans sind Erbteile wegen der erwarteten Geburt eines möglichen Miterben unbestimmt."
     (withPendingBirth o (proposed o))),
  (let o := office "TV2204-anhoerung-nur-zur-alten-planfassung"
   let p := {proposed o with revision := "Fassung 3"}
   planCase o "Die geprüften Anhörungen betrafen eine frühere Fassung des nun vorgesehenen Plans." p),
  (let o := office "TV2204-anhoerung-erst-nach-vorgesehenem-vollzug"
   let p := {proposed o with hearings := [heard o "Mehmet" 60,heard o "Mavi" 71]}
   planCase o "Die einzige erfasste Anhörung eines Miterben liegt nach dem für die Ausführung geprüften Zeitpunkt." p),
  (let o := office "TV2204-anhoerung-vor-amtsannahme"
   let p := {proposed o with
     contentRecorded := Observed.at 30
     hearings := [heard o "Mehmet" 31,heard o "Mavi" 33]}
   planCase o "Die Anhörungen werden dem Testamentsvollstrecker zugeschrieben. Beide fanden vor seiner Amtsannahme statt." p),
  (let o := office "TV2204-fruehere-anhoerung-rechtlich-zurechenbar"
   let first := {heard o "Mehmet" 31 with authority := .otherwiseAuthorized "Lale" .yes}
   let second := {heard o "Mavi" 33 with authority := .otherwiseAuthorized "Lale" .yes}
   let p := {proposed o with contentRecorded := Observed.at 30,hearings := [first,second]}
   planCase o "Die Anhörungen durch eine andere Person sind bereits vor der Amtsannahme für genau diese Planfassung rechtlich zurechenbar." p),
  (let o := office "TV2204-weiterer-miterbe-noch-unbenannt"
   let p := proposed o
   let members := p.task.partitionReview.matter.community.members
   let unresolved := {p with task.partitionReview.matter.community.members := members ++ [member ""]}
   planCase o "Für einen weiteren festgestellten Miterben fehlt die persönliche Bezeichnung. Die zwei bereits identifizierten Miterben sind gehört." unresolved),
  (let o := office "TV2205-verwaltung-besitz-und-entgeltliche-verfuegung"
   assetCase o "Das Amt erfasst die Verwaltung des Nachlasses. Der Werkzeugschrank kann in Besitz genommen und entgeltlich übereignet werden."
     (administration o) (disposal o)),
  (let o := office "TV2205-gegenstand-ausserhalb-der-verwaltung"
   let a := {administration o with scope := .asset "Bücherregal X33"}
   assetCase o "Die Verwaltungsanordnung erfasst das benannte Bücherregal. Geprüft ist eine Handlung am Werkzeugschrank."
     a (disposal o)),
  (let o := office "TV2205-verwaltung-bei-ausgeschlossener-verfuegungsbefugnis"
   let d := {disposal o with restrictedByTestament := .yes}
   let a := {administration o with scope := .asset d.asset.id}
   assetCase o "Verwaltung und Besitz des Werkzeugschranks sind übertragen. Die konkret geprüfte Übereignung ist nach dem Erblasserwillen ausgeschlossen." a d),
  (let o := office "TV2205-unentgeltlich-aus-sittlicher-pflicht"
   assetCase o "Die unentgeltliche Übereignung entspricht im geprüften Umfang einer sittlichen Pflicht."
     (administration o) (disposal o (.gratuitous .yes .no))),
  (let o := office "TV2205-unentgeltlich-aus-anstand"
   assetCase o "Die unentgeltliche Übereignung entspricht im geprüften Umfang einer auf den Anstand zu nehmenden Rücksicht."
     (administration o) (disposal o (.gratuitous .no .yes))),
  (let o := office "TV2205-unentgeltlich-ohne-ausnahmegrund"
   assetCase o "Die unentgeltliche Übereignung erfüllt nach geprüfter Sachlage keinen der gesetzlichen Ausnahmegründe."
     (administration o) (disposal o (.gratuitous .no .no)))]

end Examples

def package : Package :=
  ⟨"testamentary-executor-duties","Ausführung, Auseinandersetzung und Verwaltung durch den Testamentsvollstrecker (§§ 2203–2205 BGB)",
    Examples.cases⟩

end GermanLegalLean.BGB.TestamentaryExecutorDuties
