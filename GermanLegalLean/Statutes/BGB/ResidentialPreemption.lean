import GermanLegalLean.Statutes.BGB.ResidentialFixedTerm
import GermanLegalLean.Statutes.BGB.ResidentialLeaseSuccession
import GermanLegalLean.Statutes.BGB.ContractualPreemption
import GermanLegalLean.Statutes.BGB.LeaseContractForm

namespace GermanLegalLean.BGB.ResidentialPreemption

open AvoidanceGrounds (Moment)
open ContractualPreemption (SaleMode)
open LeaseContractForm (LeaseOriginReview)
open LeaseObligationsAndRentReduction (LeaseRef LeaseContext Handover)
open PerformanceBreach (Occurrence Record)
open PurchaseDefectRemediesAndLimitation (DatedOccurrence)
open ResidentialFixedTerm (Message)
open ResidentialLeaseSuccession (SuccessorFile)
open ResidentialNoticePeriods (AdverseClause Calendar)
open ResidentialTerminationForm (fact gap emit)
open TenantConversionProtection (AccommodationScope)
open Std.Time

abbrev preemptionSource := "bgb.577.1.1.tenant-may-preempt-qualifying-third-party-sale-after-handover"
abbrev familySource := "bgb.577.1.2.sales-to-landlords-family-or-household-excluded"
abbrev otherLawSource := "bgb.577.1.3.general-preemption-rules-applied-subject-to-special-rules"
abbrev noticeSource := "bgb.577.2.1.purchase-content-and-preemption-advice-combined"
abbrev declarationSource := "bgb.577.3.1.written-declaration-to-seller"
abbrev successionSource := "bgb.577.4.1.passes-to-entrants-under-section-563"
abbrev protectionSource := "bgb.577.5.1.adverse-departure-invalid"

private def strictBefore (first second : Tick) (source label : String) : Guard :=
  if first == second then gap source (label ++ " · Reihenfolge bei gleicher Zeitmarke")
  else .check label (first < second)

private def distinctEvents (a b : Occurrence) (through : Tick) (source label : String) : Guard :=
  if a.established == .yes && b.established == .yes && a.atTime ≤ through && b.atTime ≤ through &&
      !a.name.isEmpty && a.name == b.name then
    fact source (label ++ " sind unter derselben Ereigniskennung erfasst") .disputed
  else .top

structure SaleRef where
  lease : LeaseRef
  formed : Tick
  purchase : String
  unit : String
  deriving Repr, BEq

inductive Conversion where
  | completed (becameCondominium : DatedOccurrence) (coversSameUnit : Evidence)
  | contractuallyPlanned (sellerUndertookToEstablishUnit : Evidence) (futureDwellingIdentifiable : Evidence)
  | none | unknown | disputed
  deriving Repr

structure ThirdPurchase where
  ref : SaleRef
  buyer : String
  concluded : DatedOccurrence
  conversion : Conversion
  mode : SaleMode
  relevantThirdPurchaseLegallyEstablished : Evidence := .unknown
  buyerIsLandlordsFamily : Evidence := .unknown
  buyerIsLandlordsHouseholdMember : Evidence := .unknown
  deriving Repr

structure Review where
  scope : ResidentialLeaseScope.Review
  asOf : Tick
  delivery : Handover
  purchase : ThirdPurchase
  institutionalLease : Record AccommodationScope := {}
  institutionalOrigin : Option LeaseOriginReview := none
  deriving Repr

def Review.lease (r : Review) : LeaseContext := r.scope.lease

private def institutionalCutoff : Tick :=
  (⟨PlainDate.ofYearMonthDayClip 2019 1 1,0⟩ : Moment).tick?.getD 0

def Review.inScope (r : Review) (source : String) : Guard := .all [
  r.lease.contract r.scope.atTime source,
  .any [r.scope.withinForProvision .preemption,
    r.institutionalLease.guard "Entsprechende Anwendung auf den konkret bezeichneten Trägermietvertrag" [source]
      (fun i => .all [i.correspondingApplication r.lease source,
        match r.institutionalOrigin with
        | some o => .all [
            .check "Entstehungszeit des Trägermietverhältnisses ist für diesen Vertrag belegt"
              (o.lease == r.lease.key && !o.arose.name.isEmpty && institutionalCutoff ≤ o.arose.atTime),
            o.arose.observed r.scope.atTime "Rechtlich zugeordnete Entstehung des Trägermietverhältnisses" [source],
            fact source "Entstehung dieses Mietverhältnisses ist für Art. 229 § 49 Abs. 3 EGBGB festgelegt"
              o.legalOriginOfThisTenancy]
        | none => gap source "Rechtliche Entstehung des Trägermietvertrags für Art. 229 § 49 Abs. 3 EGBGB"])]]

def Review.purchased (r : Review) : Guard :=
  let p := r.purchase
  let purchaseAt := p.concluded.occurrence.atTime
  .all [r.inScope preemptionSource,r.lease.during purchaseAt preemptionSource,
    .check "Verkauf ist bei seinem Abschluss genau dieser vermieteten Wohnung und einem Drittkäufer zugeordnet"
      (r.scope.atTime == purchaseAt && p.ref.lease == r.lease.key && p.ref.formed == r.lease.formation.atTime &&
       !p.ref.purchase.isEmpty && !p.ref.unit.isEmpty && !p.buyer.isEmpty &&
       p.buyer != r.lease.key.landlord && p.buyer != r.lease.key.tenant),
    p.concluded.scope r.asOf "Wirksamer schuldrechtlicher Kaufvertrag über die bezeichnete Wohnung" preemptionSource,
    fact preemptionSource "Dieser Kaufvertrag ist rechtlich der maßgebliche Verkauf der Wohnung durch ihren Vermieter an den Dritten"
      p.relevantThirdPurchaseLegallyEstablished,
    r.delivery.qualified r.lease r.asOf preemptionSource,
    distinctEvents r.delivery.event p.concluded.occurrence r.asOf preemptionSource "Wohnungsüberlassung und Drittkauf",
    strictBefore r.delivery.event.atTime purchaseAt preemptionSource "Überlassung an den Mieter erfolgte vor dem Drittkauf",
    match p.conversion with
    | .completed established qualified => .all [
        established.scope r.asOf "Begründung des genau zugeordneten Wohnungseigentums" preemptionSource,
        distinctEvents established.occurrence p.concluded.occurrence r.asOf preemptionSource
          "Begründung des Wohnungseigentums und späterer Drittkauf",
        distinctEvents r.delivery.event established.occurrence r.asOf preemptionSource
          "Wohnungsüberlassung und spätere Begründung des Wohnungseigentums",
        fact preemptionSource "Das begründete Wohnungseigentum erfasst genau die vermieteten und verkauften Räume" qualified,
        strictBefore r.delivery.event.atTime established.occurrence.atTime preemptionSource
          "Wohnungseigentum wurde nach Überlassung an den Mieter begründet",
        strictBefore established.occurrence.atTime purchaseAt preemptionSource
          "Die Begründung des Wohnungseigentums ging dem Drittkauf voraus"]
    | .contractuallyPlanned obligation identifiable => .all [
        fact preemptionSource "Der Verkäufer hat sich zur Begründung des Wohnungseigentums an den Räumen verpflichtet" obligation,
        fact preemptionSource "Die künftig zu begründende und verkaufte Wohneinheit ist vertraglich bestimmt oder bestimmbar" identifiable]
    | .none => .bottom
    | .unknown => gap preemptionSource "Rechtlich maßgebliche Begründung oder geplante Begründung des Wohnungseigentums"
    | .disputed => fact preemptionSource "Begründung oder geplante Begründung des Wohnungseigentums ist streitig" .disputed]

def Review.relatedBuyer (r : Review) : Guard := .all [
  r.purchased,
  .any [fact familySource "Der Drittkäufer gehört bei Verkauf zur Familie des Vermieters" r.purchase.buyerIsLandlordsFamily,
    fact familySource "Der Drittkäufer gehört bei Verkauf zum Haushalt des Vermieters" r.purchase.buyerIsLandlordsHouseholdMember]]

def Review.appliesGeneralRules (r : Review) : Guard := .all [
  r.purchased,.deny r.relatedBuyer]

def Review.right (r : Review) : Guard := .all [
  r.appliesGeneralRules,
  match r.purchase.mode with
  | .ordinary => .top
  | .compulsoryExecution | .insolvencyEstate =>
    fact ContractualPreemption.processSource "Kauf liegt außerhalb des gesetzlichen Ausschlusstatbestands des § 471 BGB" .no
  | .unknown => gap ContractualPreemption.processSource "Einordnung des Kaufs außerhalb der Ausnahmen des § 471 BGB"
  | .disputed => fact ContractualPreemption.processSource "Einordnung des Kaufvorgangs nach § 471 BGB ist streitig" .disputed]

inductive HolderBasis where
  | original (heldAtSpecificTime : Evidence)
  | entered (file : SuccessorFile)
  | other | unknown | disputed
  deriving Repr

structure Holder where
  sale : SaleRef
  person : String
  assessedAt : Moment
  basis : HolderBasis
  deriving Repr

def Holder.eligible (h : Holder) (r : Review) (source : String) : Guard := .all [
  r.right,
  .check "Berechtigung betrifft den namentlich bestimmten Inhaber desselben Vorkaufsrechts"
    (h.sale == r.purchase.ref && !h.person.isEmpty && h.person != r.purchase.buyer && h.person != r.lease.key.landlord),
  match h.assessedAt.tick? with
  | none => gap source "Zeitpunkt der Stellung als Berechtigter"
  | some t => .all [
      .check "Berechtigung wird nach Entstehung des Vorkaufsrechts und im belegten Zeitraum geprüft"
        (r.purchase.concluded.occurrence.atTime ≤ t && t ≤ r.asOf),
      match h.basis with
      | .original held => .all [
          .check "Der ursprüngliche Mieter ist der konkret geprüfte Berechtigte" (h.person == r.lease.key.tenant),
          fact source "Der ursprüngliche Mieter ist zum maßgeblichen Zeitpunkt weiterhin Inhaber" held]
      | .entered f => .all [
          .check "Der Eintritt betrifft denselben verstorbenen Mieter und dasselbe Mietverhältnis"
            (f.death.lease.key == r.lease.key && f.death.lease.formation.atTime == r.lease.formation.atTime),
          match f.death.death.when?.bind Moment.tick? with
          | some death => .all [
              strictBefore r.purchase.concluded.occurrence.atTime death successionSource
                "Das kraft Verkaufs bestehende Vorkaufsrecht war vor dem Tod des Mieters entstanden",
              (f.atMoment h.assessedAt).enters h.person]
          | none => gap successionSource "Maßgeblicher Tod des ursprünglichen Mieters"]
      | .other => .bottom
      | .unknown => gap source "Berechtigte Stellung des Antragstellers"
      | .disputed => fact source "Berechtigte Stellung des Antragstellers ist streitig" .disputed]]

def Holder.succeeds (h : Holder) (r : Review) : Guard := .all [
  h.eligible r successionSource,
  match h.basis with | .entered _ => .top | _ => .bottom]

structure Notification where
  sale : SaleRef
  communication : Message
  holder : Holder
  fullContent : Evidence := .unknown
  combinedAdviceAboutRight : Evidence := .unknown
  deriving Repr

def Notification.complete (n : Notification) (r : Review) (through : Tick) : Guard :=
  let m := n.communication
  .all [r.right,
    .check "Mitteilung stammt vom Verkäufer oder dem konkreten Dritten und betrifft genau diesen Verkauf"
      (n.sale == r.purchase.ref && (m.issuer == r.lease.key.landlord || m.issuer == r.purchase.buyer)),
    m.delivered r.lease.key r.lease.formation.atTime r.asOf m.issuer n.holder.person noticeSource fun _ atTime =>
      .all [strictBefore r.purchase.concluded.occurrence.atTime atTime noticeSource "Mitteilung folgt dem Drittkauf",
        .check "Fristprüfung berücksichtigt nur den Zugang bis zum konkreten Prüfzeitpunkt"
          (atTime ≤ through && n.holder.assessedAt.tick? == some atTime),
        n.holder.eligible r noticeSource],
    fact noticeSource "Die konkret zugegangene Mitteilung gibt den erforderlichen Inhalt des Kaufvertrags vollständig wieder" n.fullContent,
    fact noticeSource "Mit der Mitteilung ist eine Unterrichtung über das konkrete gesetzliche Vorkaufsrecht verbunden"
      n.combinedAdviceAboutRight]

structure NoticeHistory where
  entries : List Notification := []
  reviewedThrough : Tick
  historyComplete : Evidence := .unknown
  calendar : Calendar
  qualifyingPeriod : Deadlines.Span := .months 2
  periodLegalForThisRight : Evidence := .unknown
  deriving Repr

private def NoticeHistory.afterPeriod (h : NoticeHistory) (first when : Moment) (duration : Deadlines.Span) : Guard :=
  match (Deadlines.periodEnd first.day .event duration).toOption with
  | some due => .deny (h.calendar.byDay due.lastDay when ContractualPreemption.periodLandSource)
  | none => gap declarationSource "Ermitteltes kalendarisches Ende der Ausübungsfrist"

private def NoticeHistory.applicablePeriodExpired (h : NoticeHistory) (first when : Moment) : Guard :=
  let legalSource := ContractualPreemption.periodLandSource
  let statutory := h.afterPeriod first when (.months 2)
  let agreed := h.afterPeriod first when h.qualifyingPeriod
  let binding := fact legalSource "Die bestimmte Ausübungsdauer gilt rechtlich für dieses Mietervorkaufsrecht"
    h.periodLegalForThisRight
  match h.periodLegalForThisRight with
  | .yes => .all [binding,agreed]
  | .no => .all [.deny binding,statutory]
  | .disputed => fact legalSource "Maßgebliche Ausübungsdauer ist streitig" .disputed
  | .unknown =>
    if statutory.established && agreed.established then .all [statutory,agreed]
    else if statutory.established false && agreed.established false then .any [statutory,agreed]
    else gap legalSource "Rechtliche Maßgeblichkeit der bestimmten Ausübungsfrist"

def NoticeHistory.expired (h : NoticeHistory) (r : Review) (when : Moment) : Guard :=
  match when.tick? with
  | none => gap declarationSource "Tatsächlicher Zugang der untersuchten Ausübungserklärung"
  | some access =>
    let more := if access ≤ h.reviewedThrough && h.historyComplete == .yes then .bottom
      else gap declarationSource "Frühere wirksame Mitteilungen sind für diese Ausübung vollständig erfasst"
    .any (h.entries.map (fun n => .all [
      n.complete r access,
      match n.communication.received.when? with
      | some first => h.applicablePeriodExpired first when
      | none => gap declarationSource "Zeitpunkt des vollständigen Mitteilungsempfangs"]) ++ [more])

structure Exercise where
  sale : SaleRef
  statement : Message
  holder : Holder
  noticeHistory : NoticeHistory
  form : Form.Facts
  validExerciseOfEntireRight : Evidence := .unknown
  otherGeneralRequirementsSatisfied : Evidence := .unknown
  deriving Repr

private def Exercise.distinctDeclarations (x : Exercise) (r : Review) : Guard :=
  .all (x.noticeHistory.entries.map fun n =>
    if n.sale == r.purchase.ref && n.communication.lease == r.lease.key &&
        n.communication.formed == r.lease.formation.atTime then
      distinctEvents n.communication.made x.statement.made r.asOf declarationSource
        "Mitteilung des Drittkaufs und Ausübungserklärung des Berechtigten"
    else .top)

def Exercise.writtenToSeller (x : Exercise) (r : Review) : Guard := .all [
  .check "Die schriftliche Ausübung gehört genau zu demselben Drittkauf und ist als einseitige Erklärung erfasst"
    (x.sale == r.purchase.ref && !x.form.declarations.isContract),
  Form.writtenForm x.form,
  x.distinctDeclarations r,
  x.statement.delivered r.lease.key r.lease.formation.atTime r.asOf x.holder.person r.lease.key.landlord
    declarationSource fun _ atTime => .all [
      strictBefore r.purchase.concluded.occurrence.atTime atTime declarationSource "Ausübung folgt dem Abschluss des Drittkaufs",
      .check "Ausübungsberechtigung ist genau im Zeitpunkt dieses Zugangs geprüft" (x.holder.assessedAt.tick? == some atTime),
      x.holder.eligible r declarationSource],
  fact declarationSource "Inhaltlich eindeutige Ausübung betrifft das gesamte dem erklärenden Berechtigten zustehende Recht"
    x.validExerciseOfEntireRight]

def Exercise.effective (x : Exercise) (r : Review) : Guard := .all [
  x.writtenToSeller r,
  (match x.statement.received.when? with
   | some reached => .deny (x.noticeHistory.expired r reached)
   | none => gap declarationSource "Tatsächlicher Erklärungszugang für die Ausübungsfrist"),
  fact otherLawSource "Die im Fall ergänzend einschlägigen Vorkaufsvorschriften sind für die Wirksamkeit geprüft"
    x.otherGeneralRequirementsSatisfied]

def Review.adverseInvalid (r : Review) (a : AdverseClause) : Guard := .all [
  r.inScope protectionSource,r.lease.contract r.asOf protectionSource,
  .check "Die benachteiligende Vereinbarung gehört zum genau bezeichneten Mietvertrag"
    (a.lease == r.lease.key && a.formationAt == r.lease.formation.atTime && !a.agreement.name.isEmpty),
  a.agreement.observed r.asOf "Die zugeordnete Vereinbarung ist getroffen" [protectionSource],
  fact protectionSource "Der konkret bezeichnete Klauselinhalt ist rechtlich vereinbart" a.legallyAgreed,
  fact protectionSource "Die Abweichung vom Vorkaufsschutz benachteiligt diesen Mieter" a.deviationHarmsTenant]

def Review.findings (r : Review) (c : Option AdverseClause := none) : List (Branch String) :=
  let subject := r.lease.key.subject
  [emit "577-right-on-third-party-sale-after-conversion" [preemptionSource] subject
    "Der rechtlich maßgebliche Verkauf eröffnet ein Vorkaufsrecht für den Mieter." r.right,
   emit "577-no-right-on-family-or-household-sale" [familySource] subject
    "Der Verkauf an einen erfassten Familien- oder Haushaltsangehörigen schließt das Mietervorkaufsrecht aus." r.relatedBuyer,
   emit "577-general-rules-apply-in-addition" [otherLawSource] subject
    "Für das Mietervorkaufsrecht sind die gesetzlichen Vorkaufsvorschriften ergänzend anzuwenden." r.appliesGeneralRules] ++
  c.toList.map fun a => emit "577-adverse-agreement-invalid" [protectionSource] subject
    "Die zum Nachteil des Mieters von § 577 BGB abweichende Vereinbarung ist unwirksam."
    (r.adverseInvalid a)

def Review.notificationFinding (r : Review) (n : Notification) : Branch String :=
  emit "577-purchase-terms-and-advice-combined" [noticeSource] r.lease.key.subject
    "Die Mitteilung des Vertragsinhalts ist mit der Belehrung über genau dieses Vorkaufsrecht verbunden."
    (n.complete r r.asOf)

def Review.successionFinding (r : Review) (h : Holder) : Branch String :=
  emit "577-right-passes-to-entering-tenant" [successionSource] r.lease.key.subject
    "Das beim Tod bestehende Vorkaufsrecht ist auf die in dasselbe Mietverhältnis eingetretene Person übergegangen."
    (h.succeeds r)

def Review.exerciseFindings (r : Review) (x : Exercise) : List (Branch String) :=
  [emit "577-written-exercise-reaches-seller" [declarationSource] r.lease.key.subject
    "Die Ausübungserklärung des Berechtigten ist dem Verkäufer schriftlich zugegangen." (x.writtenToSeller r),
   emit "577-exercised-right-gives-corresponding-purchase" [otherLawSource] r.lease.key.subject
    "Durch wirksame Ausübung kommt ein Kauf mit dem Verkäufer zu den gesetzlich erfassten Bedingungen des Drittkaufs zustande."
    (x.effective r)]

namespace Examples

open ResidentialLeaseSuccession (Candidate DeathReview)

private def day (y : Year.Offset) (m : Month.Ordinal) (d : Day.Ordinal) (seconds : Fin 86400 := 0) : Moment :=
  ⟨PlainDate.ofYearMonthDayClip y m d,seconds⟩
private def tick (p : Moment) : Tick := p.tick?.getD 0
private def dated (name : String) (p : Moment) : DatedOccurrence := ⟨⟨name,tick p,.yes⟩,p,.yes⟩
private def asOf := tick (day 2031 7 9)
private def key : LeaseRef := ⟨"Mietvertrag R162","Torgasse 37, Wohnung 7","Silke Wenzel","Yunus Saad"⟩
private def formed := tick (day 2027 6 15)
private def lease : LeaseContext :=
  ⟨key,⟨"Vertrag R162",formed,.yes⟩,⟨formed,none,asOf,.yes⟩,asOf,.residential,.yes,.yes,.yes⟩
private def buyer := "Jan Kohler"
private def ref : SaleRef := ⟨key,formed,"Kaufvertrag UR R-412","Einheit R7 der Teilungserklärung"⟩
private def concluded := dated "Abschluss des notariellen Drittkaufs UR R-412" (day 2031 3 5)
private def delivered : Handover :=
  ⟨key,key.thing,⟨"Tatsächliche Wohnungsübergabe R162",tick (day 2027 7 1),.yes⟩,.yes⟩
private def converted := dated "Begründung von Wohnungseigentum R7" (day 2031 2 15)
private def original : Review :=
  ⟨⟨lease,concluded.occurrence.atTime,⟨none,.yes⟩,⟨none,.yes⟩,⟨none,.yes⟩,⟨none,.yes⟩⟩,asOf,delivered,
    ⟨ref,buyer,concluded,.completed converted .yes,.ordinary,.yes,.no,.no⟩,⟨none,.yes⟩,none⟩
private def planned : Review := {original with purchase.conversion := .contractuallyPlanned .yes .yes}
private def related : Review := {original with purchase.buyerIsLandlordsFamily := .yes}
private def holder (p : Moment) : Holder := ⟨ref,key.tenant,p,.original .yes⟩
private def written : Form.Facts := {declarations := .single {actualDocument := .yes,handwrittenNameSignature := .yes}}
private def unsigned : Form.Facts :=
  {declarations := .single {
    actualDocument := .yes
    handwrittenNameSignature := .no
    certifiedPaperMark := .no
    actualElectronicDocument := .no}}
private def message (id sender recipient : String) (reached : Moment) : Message :=
  let arrived := tick reached
  let issued := arrived - 3600
  ⟨key,formed,⟨id,issued,.yes⟩,sender,recipient,.occurred reached,
    some (.assessed ⟨id,recipient,⟨issued,arrived,.yes,.yes⟩,.yes⟩)⟩
private def notified : Notification :=
  let reached := day 2031 3 12
  ⟨ref,message "Mitteilung N29" buyer key.tenant reached,holder reached,.yes,.yes⟩
private def cal : Calendar := ⟨"Bremen",.yes,[],.originalDay .yes⟩
private def history : NoticeHistory := ⟨[notified],asOf,.yes,cal,.months 2,.yes⟩
private def exercise (p : Moment) : Exercise :=
  ⟨ref,message "Schriftliche Vorkaufserklärung V52" key.tenant key.landlord p,holder p,history,written,.yes,.yes⟩
private def death : DeathReview := ⟨lease,day 2031 6 30,"Todesfall D7",.occurred (day 2031 4 2),.yes,.yes,.yes⟩
private def entrant : Candidate :=
  ⟨key,death.id,"Ilyas Saad",.child,.yes,.yes,.yes,
    ⟨⟨key,death.id,"Ilyas Saad",.occurred (day 2031 4 3),.yes⟩,.unadjusted .yes,.notApplicable .yes,none,.yes⟩,.yes⟩
private def entry : SuccessorFile := ⟨death,[entrant],[],.yes,.yes⟩
private def successor (p : Moment) : Holder := ⟨ref,entrant.person,p,.entered entry⟩
private def successorExercise (p : Moment) : Exercise :=
  {exercise p with
    holder := successor p
    statement := message "Erklärung durch Eingetretenen S52" entrant.person key.landlord p}
private def adverse : AdverseClause := ⟨key,formed,⟨"Ausschluss Mietervorkauf V23",formed,.yes⟩,.yes,.yes⟩
private def conflictingConversion : Review :=
  let deed := {converted with occurrence := {converted.occurrence with name := concluded.occurrence.name}}
  {original with purchase.conversion := .completed deed .yes}
private def conflictingExercise : Exercise :=
  let received := day 2031 5 11
  {exercise received with statement := message notified.communication.made.name key.tenant key.landlord received}
private def invalidPeriodExercise (received : Moment) : Exercise :=
  {exercise received with noticeHistory := {history with qualifyingPeriod := .days 10,periodLegalForThisRight := .no}}
private def unsettledPeriodExercise (received : Moment) (duration : Deadlines.Span) : Exercise :=
  {exercise received with noticeHistory := {history with qualifyingPeriod := duration,periodLegalForThisRight := .unknown}}
private def institutional : Review :=
  {original with
    scope := {original.scope with lease := {lease with kind := .nonResidentialRooms}}
    institutionalLease := ⟨some ⟨key,.recognizedPrivateWelfareProvider,.yes,.yes⟩,.yes⟩
    institutionalOrigin := some ⟨key,lease.formation,.yes⟩}

set_option maxHeartbeats 27000000
set_option maxRecDepth 18000

theorem conversion_and_third_party_sale_require_the_lease_and_strict_order :
    original.right.established ∧ planned.right.established ∧
    ({planned with purchase.conversion := .contractuallyPlanned .no .yes}.right).established false ∧
    ({original with purchase.conversion := .completed (dated "Frühere Umwandlung" (day 2027 6 23)) .yes}.right).established false ∧
    ({original with purchase.buyer := key.tenant}.right).established false ∧
    ({original with purchase.mode := .compulsoryExecution}.right).established false ∧
    related.relatedBuyer.established ∧ related.right.established false := by decide

theorem statutory_notice_and_written_exercise_bind_sale_holder_actual_recipient_and_deadline :
    (notified.complete original asOf).established ∧
    ({notified with combinedAdviceAboutRight := .no}.complete original asOf).established false ∧
    ((exercise (day 2031 5 12 86399)).effective original).established ∧
    ((exercise (day 2031 5 13)).effective original).established false ∧
    ({exercise (day 2031 5 12) with form := unsigned}.effective original).established = false ∧
    ({exercise (day 2031 5 12) with statement := message "Erklärung an Drittkäufer" key.tenant buyer (day 2031 5 12)}.writtenToSeller
      original).established false := by decide

theorem accrued_right_passes_with_exact_section_563_entry_and_keeps_valid_prior_notification :
    ((successor (day 2031 5 1)).succeeds original).established ∧
    ((successor (day 2031 3 29)).succeeds original).established false ∧
    (({successor (day 2031 5 1) with person := "Bloßer Erbe"}.succeeds original).established false) ∧
    ((successorExercise (day 2031 5 12)).effective original).established ∧
    ((successorExercise (day 2031 5 13)).effective original).established false := by decide

theorem invalid_alternative_period_restores_statutory_period_only_after_complete_notice :
    ((invalidPeriodExercise (day 2031 5 12 86399)).effective original).established ∧
    ((invalidPeriodExercise (day 2031 6 1)).effective original).established false ∧
    (let late := invalidPeriodExercise (day 2031 6 1)
     {late with noticeHistory := {late.noticeHistory with entries := [{notified with combinedAdviceAboutRight := .no}]}}.effective
       original).established := by decide

theorem uncertain_period_only_opens_outcomes_that_depend_on_its_duration :
    ((unsettledPeriodExercise (day 2031 6 1) (.months 2)).effective original).established false ∧
    ((unsettledPeriodExercise (day 2031 6 1) (.days 10)).effective original).established false ∧
    ((unsettledPeriodExercise (day 2031 3 14) (.days 10)).effective original).established ∧
    ((unsettledPeriodExercise (day 2031 6 1) (.months 4)).effective original).established = false ∧
    ((unsettledPeriodExercise (day 2031 6 1) (.months 4)).effective original).established false = false := by decide

theorem repeated_event_identity_keeps_the_conflicting_transaction_open :
    conflictingConversion.right.established = false ∧ conflictingConversion.right.established false = false ∧
    (conflictingExercise.effective original).established = false ∧
    (conflictingExercise.effective original).established false = false := by decide

theorem corresponding_preemption_protection_applies_to_an_in_scope_institutional_lease :
    institutional.right.established ∧ (institutional.adverseInvalid adverse).established ∧
    (institutional.adverseInvalid {adverse with deviationHarmsTenant := .no}).established false ∧
    ({institutional with institutionalLease := ⟨none,.yes⟩}.adverseInvalid adverse).established false := by decide

private def demo (id description : String) (results : List (Branch String)) : PackageCase :=
  ⟨"RVP-" ++ id,description,results,some asOf,[],[]⟩

def cases : List PackageCase := [
  demo "DRITTKAUF-NACH-UMWANDLUNG" "Nach der tatsächlichen Wohnraumüberlassung wird Wohnungseigentum an der bezeichneten Einheit begründet. Die Vermieterin verkauft die Wohnung an einen Dritten."
    (original.findings (some adverse)),
  demo "UMWANDLUNG-UND-DRITTKAUF-GLEICHE-KENNUNG" "Zwei zeitlich und rechtlich verschiedene Vorgänge sind in der Kaufakte mit derselben Kennung belegt."
    conflictingConversion.findings,
  demo "TRAEGERMIETE-NACHTEILIGE-KLAUSEL" "Der anerkannte Wohlfahrtsträger mietet die Einheit zur Unterbringung von Personen mit dringendem Wohnungsbedarf. Die Vermieterin hat eine benachteiligende Abweichung vom Vorkaufsschutz vereinbart."
    (institutional.findings (some adverse)),
  demo "VERKAEUFER-VERPFLICHTET-SICH-ZUR-TEILUNG" "Die Vermieterin verpflichtet sich im Kaufvertrag gegenüber dem Dritten zur Begründung des Wohnungseigentums an der bestimmbaren Mietwohnung."
    planned.findings,
  demo "VERKAUF-AN-FAMILIENANGEHOERIGEN" "Die Käuferin gehört bei Abschluss zum rechtlich erfassten Familienkreis der Vermieterin."
    related.findings,
  demo "MITTEILUNG-MIT-VORKAUFSBELEHRUNG" "Der Drittkäufer übermittelt den vollständigen Kaufvertragsinhalt zusammen mit dem Hinweis auf das Mietervorkaufsrecht."
    [original.notificationFinding notified],
  demo "MITTEILUNG-OHNE-VORKAUFSBELEHRUNG" "Der Vertragstext geht zu, ohne dass zugleich über das konkrete Vorkaufsrecht unterrichtet wird."
    [original.notificationFinding {notified with combinedAdviceAboutRight := .no}],
  demo "SCHRIFTLICHE-AUSUEBUNG-AM-LETZTEN-TAG" "Der Mieter erklärt den Vorkauf schriftlich gegenüber der Vermieterin. Die Erklärung geht am letzten Tag der gesetzlichen Ausübungsfrist zu."
    (original.exerciseFindings (exercise (day 2031 5 12 86399))),
  demo "UNWIRKSAME-ZEHNTAGESFRIST-UND-VERSPAETUNG" "Die vereinbarte Zehntagesfrist ist unwirksam. Nach vollständiger Mitteilung im März geht die Erklärung auch nach der gesetzlichen Zweimonatsfrist zu."
    (original.exerciseFindings (invalidPeriodExercise (day 2031 6 1))),
  demo "UNGEKLAERTE-ZEHNTAGESFRIST-UND-VERSPAETUNG" "Die Geltung der bestimmten Zehntagesfrist ist ungeklärt. Der Zugang der Erklärung liegt nach beiden in Betracht kommenden Fristenden."
    (original.exerciseFindings (unsettledPeriodExercise (day 2031 6 1) (.days 10))),
  demo "UNGEKLAERTE-VIERMONATSFRIST-UND-AUSUEBUNG" "Die Erklärung geht nach der gesetzlichen Frist zu. Bei Geltung der bestimmten Viermonatsfrist wäre sie rechtzeitig."
    (original.exerciseFindings (unsettledPeriodExercise (day 2031 6 1) (.months 4))),
  demo "MITTEILUNG-UND-AUSUEBUNG-GLEICHE-KENNUNG" "Die Mitteilung des Drittkäufers und die spätere Erklärung des Mieters tragen in der Akte dieselbe Kennung."
    (original.exerciseFindings conflictingExercise),
  demo "SPAETERE-AUSUEBUNG-DURCH-EINGETRETENEN" "Der Sohn ist in das Mietverhältnis eingetreten. Seine schriftliche Ausübung erreicht die Vermieterin nach Ablauf der durch die frühere Mitteilung begonnenen Frist."
    ([original.successionFinding (successor (day 2031 5 13))] ++ original.exerciseFindings (successorExercise (day 2031 5 13)))]

end Examples

def package : Package :=
  ⟨"residential-preemption","Gesetzliches Vorkaufsrecht des Wohnraummieters (§ 577 BGB)",Examples.cases⟩

end GermanLegalLean.BGB.ResidentialPreemption
