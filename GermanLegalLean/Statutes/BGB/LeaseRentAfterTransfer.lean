import GermanLegalLean.Statutes.BGB.ResidentialLeaseTransfer

namespace GermanLegalLean.BGB.LeaseRentAfterTransfer

open AvoidanceGrounds (Moment)
open Deadlines (Date)
open LeaseTermEndAndRenewal (CivilOccurrence)
open Obligations (Datum)
open PerformanceBreach (Occurrence)
open ResidentialLeaseTransfer (ChangeRef Review)

abbrev dispositionSource := "bgb.566b.1.1.prior-rent-disposition-binds-for-transfer-month"
abbrev dispositionNextSource := "bgb.566b.1.2.prior-rent-disposition-binds-for-next-month-after-fifteenth"
abbrev dispositionKnowledgeSource := "bgb.566b.2.1.acquirer-bound-for-later-rent-if-aware-at-transfer"
abbrev transactionSource := "bgb.566c.1.tenant-transaction-counts-through-month-of-knowledge"
abbrev transactionNextSource := "bgb.566c.2.next-month-protected-with-knowledge-after-fifteenth"
abbrev transactionBarSource := "bgb.566c.3.transaction-after-transfer-and-with-knowledge-ineffective"
abbrev setoffSource := "bgb.566d.1.tenant-may-set-off-against-acquirer-with-qualifying-payment-position"
abbrev setoffAcquisitionSource := "bgb.566d.2.counterclaim-acquired-after-knowledge-bars-setoff"
abbrev setoffMaturitySource := "bgb.566d.2.counterclaim-due-after-both-knowledge-and-rent-bars-setoff"

private def fact (source label : String) (value : Evidence) : Guard := .fact label value [source]
private def gap (source label : String) : Guard := fact source label .unknown

private def finding (id source subject outcome : String) (g : Guard) (when : Option Tick := none) : Branch String :=
  ⟨id,[source],subject,outcome,g,if g.established then when else none⟩

private def afterFifteenth (day : Date) : Bool := 15 < day.day.val

def monthBeginning (day : Date) : Date := Std.Time.PlainDate.ofYearMonthDayClip day.year day.month 1

def followingMonth (day : Date) : Date := monthBeginning (day.addMonthsClip 1)

def monthProtectedThrough (day : Date) : Date :=
  if afterFifteenth day then followingMonth day else monthBeginning day

private def byDate (a b : Date) : Bool := (compare a b).isLE
private def beforeDate (a b : Date) : Bool := (compare a b).isLT

structure RentPortion where
  change : ChangeRef
  claim : String
  payableForMonth : Date
  dueAt : Datum Tick := .unknown
  fallsWithinTheAcquirersEntitlement : Evidence := .unknown
  deriving Repr

def RentPortion.bound (v : RentPortion) (r : Review) (source : String) : Guard :=
  let acquisition := r.acquisition.transferred.civil.day
  .all [
    r.enters,
    .check "Die Mietforderung und ihr Kalenderabschnitt betreffen den konkreten Eigentumswechsel"
      (v.change == r.acquisition.change && !v.claim.isEmpty && v.payableForMonth.day.val == 1 &&
        byDate (monthBeginning acquisition) v.payableForMonth && r.ownership.beginsAt == v.change.atTime),
    (match (Moment.mk v.payableForMonth 0).tick? with
     | some start => .check "Der geprüfte Mietmonat beginnt vor dem festgestellten Ende dieser Eigentumszeit"
         (r.ownership.endsBefore.all (start < ·))
     | none => gap source "Der betroffene Mietmonat ist zeitlich zugeordnet"),
    fact source "Der geprüfte Teil der Miete entfällt auf die Berechtigung des Erwerbers"
      v.fallsWithinTheAcquirersEntitlement]

structure PriorDisposition where
  rent : RentPortion
  id : String
  disposingLandlord : String
  made : Occurrence
  legallyDisposesOfThisRent : Evidence := .unknown
  deriving Repr

def PriorDisposition.beforeTransfer (d : PriorDisposition) (r : Review) (source : String) : Guard := .all [
  d.rent.bound r source,
  .check "Vorausverfügung ist konkret bezeichnet und betrifft die vorherige Vermieterstellung"
    (d.disposingLandlord == d.rent.change.previousLease.landlord && !d.id.isEmpty && !d.made.name.isEmpty),
  d.made.observed r.tenancy.asOf "Der bisherige Vermieter hat die Verfügung vorgenommen" [source],
  .check "Die Verfügung liegt vor dem rechtlichen Übergang des Eigentums" (d.made.atTime < d.rent.change.atTime),
  fact source "Der Vermieter hat rechtlich gerade über diesen Teil der Miete verfügt" d.legallyDisposesOfThisRent]

def PriorDisposition.sameMonth (d : PriorDisposition) (r : Review) : Guard := .all [
  d.beforeTransfer r dispositionSource,
  .check "Mietzeitabschnitt gehört zum Kalendermonat des Eigentumsübergangs"
    (d.rent.payableForMonth == monthBeginning r.acquisition.transferred.civil.day)]

def PriorDisposition.nextMonth (d : PriorDisposition) (r : Review) : Guard :=
  let day := r.acquisition.transferred.civil.day
  .all [d.beforeTransfer r dispositionNextSource,
    .check "Eigentumsübergang nach dem 15. und Miete für den folgenden Kalendermonat"
      (afterFifteenth day && d.rent.payableForMonth == followingMonth day)]

structure DispositionKnowledge where
  change : ChangeRef
  disposition : String
  awareBuyer : String
  verifiedAt : Tick
  actualKnowledge : Evidence := .unknown
  deriving Repr

def PriorDisposition.laterWithKnowledge (d : PriorDisposition) (r : Review) (k : DispositionKnowledge) : Guard :=
  let day := r.acquisition.transferred.civil.day
  .all [
    d.beforeTransfer r dispositionKnowledgeSource,
    .check "Der Mietmonat liegt jenseits der gesetzlich geschützten Zeit"
      (beforeDate (monthProtectedThrough day) d.rent.payableForMonth),
    if k.change == d.rent.change && k.disposition == d.id && k.awareBuyer == d.rent.change.acquirer &&
        k.verifiedAt == d.rent.change.atTime then
      fact dispositionKnowledgeSource "Der Erwerber kannte diese Verfügung zum maßgeblichen Zeitpunkt" k.actualKnowledge
    else gap dispositionKnowledgeSource "Bekanntheit genau dieser Verfügung beim Erwerber im Zeitpunkt des Eigentumsübergangs"]

def PriorDisposition.findings (d : PriorDisposition) (r : Review) (k : Option DispositionKnowledge := none) :
    List (Branch String) :=
  [finding "residential-lease-prior-disposition-transfer-month" dispositionSource d.id
    "Die Verfügung des bisherigen Vermieters ist für den laufenden Monat des Eigentumsübergangs wirksam." (d.sameMonth r),
   finding "residential-lease-prior-disposition-next-month" dispositionNextSource d.id
    "Nach dem Eigentumsübergang ab dem 16. ist die Verfügung auch für den folgenden Monat wirksam." (d.nextMonth r)] ++
   k.toList.map fun knowledge => finding "residential-lease-prior-disposition-known-for-later-month" dispositionKnowledgeSource d.id
    "Der Erwerber muss die ihm beim Übergang bekannte Verfügung für den angegebenen späteren Mietmonat gegen sich gelten lassen."
    (d.laterWithKnowledge r knowledge)

inductive KnowledgeRecord where
  | learned (when : CivilOccurrence) (firstActualKnowledge : Evidence)
  | absentThrough (when : Moment) (completeForThisKnowledge : Evidence)
  | unknown | disputed
  deriving Repr

structure TenantKnowledge where
  change : ChangeRef
  awareTenant : String
  record : KnowledgeRecord
  deriving Repr

def TenantKnowledge.matches (k : TenantKnowledge) (r : Review) : Bool :=
  k.change == r.acquisition.change && k.awareTenant == k.change.previousLease.tenant

private def TenantKnowledge.actualMoment? (k : TenantKnowledge) (r : Review) : Option Moment :=
  match k.record with
  | .learned observed .yes =>
    if k.matches r && k.change.atTime ≤ observed.event.atTime &&
        (observed.verifiedThrough r.tenancy.asOf transactionSource "Erste tatsächliche Kenntnis vom Eigentumsübergang").established
    then some observed.civil else none
  | _ => none

private def TenantKnowledge.noKnowledgeThrough? (k : TenantKnowledge) (r : Review) : Option Moment :=
  match k.record with
  | .absentThrough reviewed .yes =>
    if k.matches r && reviewed.tick?.any (· ≤ r.tenancy.asOf) then some reviewed else none
  | _ => none

def TenantKnowledge.byTime (k : TenantKnowledge) (r : Review) (time : Tick) (source : String) : Guard :=
  let transferred := r.acquisition.change.atTime
  if time < transferred then
    .check "Vor dem tatsächlichen Eigentumsübergang liegt keine Kenntnis dieses Übergangs vor" false
  else if r.tenancy.asOf < time then
    gap source "Tatsächliche Kenntnis bis zum maßgeblichen Zeitpunkt"
  else match k.actualMoment? r with
    | some known => .all [
        fact source s!"Die erste tatsächliche Kenntnis ist am {known.display} belegt" .yes,
        match known.tick? with
        | some t => if t == time then
            gap source "Reihenfolge der Kenntniserlangung und des zweiten Ereignisses an derselben Zeitmarke"
          else .check "Erste tatsächliche Kenntnis des Mieters lag vor dem maßgeblichen Ereignis" (t < time)
        | none => gap source "Die erste tatsächliche Kenntnis ist zeitlich eingeordnet"]
    | none =>
      match k.noKnowledgeThrough? r |>.bind Moment.tick? with
      | some horizon =>
        if time ≤ horizon then .check "Fehlende Kenntnis bis zum maßgeblichen Zeitpunkt ist belegt" false
        else gap source "Der Kenntnisverlauf ist bis zum maßgeblichen Zeitpunkt festgestellt"
      | none => fact source "Tatsächlicher Kenntniszeitpunkt des betroffenen Mieters für diesen Übergang"
          (match k.record with | .disputed => .disputed | _ => .unknown)

private def TenantKnowledge.earliestDay (k : TenantKnowledge) (r : Review) : Date :=
  let day := r.acquisition.transferred.civil.day
  match k.noKnowledgeThrough? r with
  | some reviewed => if beforeDate day reviewed.day then reviewed.day else day
  | none => day

def TenantKnowledge.throughKnowledgeMonth (k : TenantKnowledge) (r : Review) (rent : RentPortion) : Guard :=
  match k.actualMoment? r with
  | some known => .all [fact transactionSource s!"Die erste tatsächliche Kenntnis ist am {known.display} belegt" .yes,
      .check "Die Miete entfällt spätestens auf den Monat der ersten Kenntnis"
        (byDate rent.payableForMonth (monthBeginning known.day))]
  | none =>
    if byDate rent.payableForMonth (monthBeginning (k.earliestDay r)) then
      .check "Der Mietmonat liegt spätestens im frühestmöglichen Kenntnismonat" true
    else gap transactionSource "Monat der tatsächlichen Kenntniserlangung für den geprüften Mietabschnitt"

def TenantKnowledge.followingKnowledgeMonth (k : TenantKnowledge) (r : Review) (rent : RentPortion) : Guard :=
  match k.actualMoment? r with
  | some known => .all [fact transactionNextSource s!"Die erste tatsächliche Kenntnis ist am {known.display} belegt" .yes,
      .check "Erste Kenntnis liegt nach dem 15. und die Miete betrifft den folgenden Monat"
        (afterFifteenth known.day && rent.payableForMonth == followingMonth known.day)]
  | none => gap transactionNextSource "Erste tatsächliche Kenntnis nach dem 15. des bestimmten Monats"

def TenantKnowledge.monthProtected (k : TenantKnowledge) (r : Review) (rent : RentPortion) : Guard :=
  match k.actualMoment? r with
  | some _ => .any [k.throughKnowledgeMonth r rent,k.followingKnowledgeMonth r rent]
  | none =>
    if byDate rent.payableForMonth (monthProtectedThrough (k.earliestDay r)) then
      .check "Der Mietmonat wäre bereits bei frühestmöglicher Kenntnis im gesetzlichen Monatsschutz" true
    else gap transactionSource "Der geprüfte Mietabschnitt liegt in der vom Kenntniszeitpunkt abhängigen Schutzzeit"

def knowinglyAfterTransfer (r : Review) (k : TenantKnowledge) (time : Tick) : Guard := .all [
  (if r.acquisition.change.atTime == time then gap transactionBarSource
    "Reihenfolge von Eigentumsübergang und Rechtsgeschäft an derselben Zeitmarke"
   else .check "Das Rechtsgeschäft liegt nach dem tatsächlichen Eigentumsübergang" (r.acquisition.change.atTime < time)),
  k.byTime r time transactionBarSource]

def possiblePayment (r : Review) (k : TenantKnowledge) (rent : RentPortion) (time : Tick) : Guard := .all [
  rent.bound r transactionSource,
  .check "Der rechtlich maßgebliche Zahlungspunkt ist bis zur Bewertung eingetreten" (time ≤ r.tenancy.asOf),
  .deny (knowinglyAfterTransfer r k time),
  k.monthProtected r rent]

structure RentTransaction where
  rent : RentPortion
  id : String
  tenant : String
  counterpart : String
  tookPlace : Occurrence
  transactionOverThisRentBetweenTheseParties : Evidence := .unknown
  deriving Repr

def RentTransaction.bound (a : RentTransaction) (r : Review) (source : String) : Guard := .all [
  a.rent.bound r source,
  .check "Rechtsgeschäft über die Miete ist dem Mieter und dem bisherigen Vermieter zugeordnet"
    (a.tenant == a.rent.change.previousLease.tenant && a.counterpart == a.rent.change.previousLease.landlord &&
      !a.id.isEmpty && !a.tookPlace.name.isEmpty),
  a.tookPlace.observed r.tenancy.asOf "Das Rechtsgeschäft wurde vorgenommen" [source],
  fact source "Prüfgegenstand ist das Rechtsgeschäft dieser Beteiligten über gerade die Mietforderung"
    a.transactionOverThisRentBetweenTheseParties]

def RentTransaction.ordinary (a : RentTransaction) (r : Review) (k : TenantKnowledge) : Guard := .all [
  a.bound r transactionSource,
  .deny (knowinglyAfterTransfer r k a.tookPlace.atTime),
  k.throughKnowledgeMonth r a.rent]

def RentTransaction.extension (a : RentTransaction) (r : Review) (k : TenantKnowledge) : Guard := .all [
  a.bound r transactionNextSource,
  .deny (knowinglyAfterTransfer r k a.tookPlace.atTime),
  k.followingKnowledgeMonth r a.rent]

def RentTransaction.excluded (a : RentTransaction) (r : Review) (k : TenantKnowledge) : Guard :=
  .all [a.bound r transactionBarSource,knowinglyAfterTransfer r k a.tookPlace.atTime]

def RentTransaction.effective (a : RentTransaction) (r : Review) (k : TenantKnowledge) : Guard :=
  .all [a.bound r transactionSource,possiblePayment r k a.rent a.tookPlace.atTime]

def RentTransaction.findings (a : RentTransaction) (r : Review) (k : TenantKnowledge) : List (Branch String) :=
  [finding "residential-lease-rent-transaction-through-knowledge-month" transactionSource a.id
    "Das Geschäft über diese Miete ist dem Erwerber im gesetzlich maßgeblichen Monatsrahmen gegenüber wirksam."
    (a.ordinary r k) (some a.tookPlace.atTime),
   finding "residential-lease-rent-transaction-next-month" transactionNextSource a.id
    "Erste Kenntnis nach dem 15. lässt das Rechtsgeschäft auch für den nächsten Mietmonat wirken."
    (a.extension r k) (some a.tookPlace.atTime),
   finding "residential-lease-rent-transaction-invalid-after-knowledge" transactionBarSource a.id
    "Das nach dem Eigentumsübergang in Kenntnis dieses Übergangs vorgenommene Rechtsgeschäft ist dem Erwerber gegenüber unwirksam."
    (a.excluded r k) (some a.tookPlace.atTime)]

structure Counterclaim where
  rent : RentPortion
  id : String
  claimant : String
  debtor : String
  acquired : Occurrence
  dueAt : Datum Tick := .unknown
  legallyExistingCounterclaim : Evidence := .unknown
  deriving Repr

structure SetoffReview where
  counterclaim : Counterclaim
  paymentAssessmentAt : Tick
  correctPaymentComparisonAtThisTime : Evidence := .unknown
  otherRequirementsForSetoffSatisfied : Evidence := .unknown
  deriving Repr

def SetoffReview.scope (s : SetoffReview) (r : Review) (source : String) : Guard :=
  let c := s.counterclaim
  .all [
    c.rent.bound r source,
    .check "Die Gegenforderung des Mieters richtet sich gegen den bisherigen Vermieter"
      (c.claimant == c.rent.change.previousLease.tenant && c.debtor == c.rent.change.previousLease.landlord &&
        !c.id.isEmpty && c.id != c.rent.claim && !c.acquired.name.isEmpty),
    c.acquired.observed r.tenancy.asOf "Der Mieter hat gerade diese Gegenforderung erworben" [source],
    fact source "Die konkrete Gegenforderung besteht im geprüften Umfang" c.legallyExistingCounterclaim]

def SetoffReview.afterKnowledgeAcquisition (s : SetoffReview) (r : Review) (k : TenantKnowledge) : Guard :=
  .all [s.scope r setoffAcquisitionSource,k.byTime r s.counterclaim.acquired.atTime setoffAcquisitionSource]

def SetoffReview.lateMaturity (s : SetoffReview) (r : Review) (k : TenantKnowledge) : Guard := .all [
  s.scope r setoffMaturitySource,
  s.counterclaim.dueAt.checked "Rechtlich festgestellte Fälligkeit der Gegenforderung" [setoffMaturitySource] fun due =>
    s.counterclaim.rent.dueAt.checked "Rechtlich festgestellte Fälligkeit dieser Miete" [setoffMaturitySource] fun rentDue =>
      .all [k.byTime r due setoffMaturitySource,
        .check "Die Gegenforderung wird später fällig als gerade diese Miete" (rentDue < due)]]

def SetoffReview.permitted (s : SetoffReview) (r : Review) (k : TenantKnowledge) : Guard := .all [
  s.scope r setoffSource,
  fact setoffSource "Die Prüfung einer Zahlung an den früheren Vermieter verwendet den rechtlich einschlägigen Vergleichszeitpunkt"
    s.correctPaymentComparisonAtThisTime,
  possiblePayment r k s.counterclaim.rent s.paymentAssessmentAt,
  fact setoffSource "Die übrigen gesetzlichen Aufrechnungsvoraussetzungen sind für dieses Forderungspaar festgestellt"
    s.otherRequirementsForSetoffSatisfied,
  .deny (.any [s.afterKnowledgeAcquisition r k,s.lateMaturity r k])]

def SetoffReview.findings (s : SetoffReview) (r : Review) (k : TenantKnowledge) : List (Branch String) :=
  let subject := s.counterclaim.rent.claim ++ " · " ++ s.counterclaim.id
  [finding "residential-lease-setoff-despite-change-of-landlord" setoffSource subject
    "Der Mieter kann mit der bezeichneten Gegenforderung gegen diese Mietforderung des Erwerbers aufrechnen."
    (s.permitted r k),
   finding "residential-lease-setoff-barred-by-late-acquisition-of-counterclaim" setoffAcquisitionSource subject
    "Der Erwerb der Gegenforderung nach tatsächlicher Kenntnis vom Eigentumsübergang schließt die Aufrechnung aus."
    (s.afterKnowledgeAcquisition r k),
   finding "residential-lease-setoff-barred-by-late-maturity-of-counterclaim" setoffMaturitySource subject
    "Die Fälligkeit der Gegenforderung nach Kenntnis und nach Fälligkeit der Miete schließt die Aufrechnung aus."
    (s.lateMaturity r k)]

namespace Examples

private def moment (m : Std.Time.Month.Ordinal) (d : Std.Time.Day.Ordinal) : Moment :=
  ⟨Std.Time.PlainDate.ofYearMonthDayClip 2029 m d,0⟩
private def mark (m : Std.Time.Month.Ordinal) (d : Std.Time.Day.Ordinal) : Tick := (moment m d).tick?.getD 0
private def asOf := mark 10 15
private def key : LeaseObligationsAndRentReduction.LeaseRef :=
  ⟨"Wohnung W52","Bachweg 5, Wohnung 3","Anna Heller","Tamar Berg"⟩
private def lease : LeaseObligationsAndRentReduction.LeaseContext :=
  ⟨key,⟨"Wohnraummietvertrag W52",mark 2 1,.yes⟩,⟨mark 2 1,none,asOf,.yes⟩,asOf,.residential,.yes,.yes,.yes⟩
private def ownershipChange (d : Std.Time.Day.Ordinal) : Review :=
  let c : ChangeRef := ⟨key,"May Dorn","Eigentumsübergang E7",mark 4 d⟩
  ⟨⟨lease,⟨key,key.thing,⟨"Überlassung",mark 2 1,.yes⟩,.yes⟩,asOf⟩,
    ⟨c,"Flurstück 4",⟨⟨c.id,c.atTime,.yes⟩,moment 4 d⟩,.yes,.assessed .yes⟩,
    ⟨c.atTime,none,asOf,.yes⟩⟩
private def r := ownershipChange 16
private def c := r.acquisition.change
private def rent (review : Review) (m : Std.Time.Month.Ordinal) : RentPortion :=
  ⟨review.acquisition.change,"Miete W52", (moment m 1).day,.found (mark m 4),.yes⟩
private def disp (review : Review) (m : Std.Time.Month.Ordinal) : PriorDisposition :=
  ⟨rent review m,"Vorausabtretung V17",key.landlord,⟨"Miete vorausabgetreten",mark 3 20,.yes⟩,.yes⟩
private def knewDisposition : DispositionKnowledge := ⟨c,"Vorausabtretung V17",c.acquirer,c.atTime,.yes⟩
private def knowledge (review : Review) (d : Std.Time.Day.Ordinal) : TenantKnowledge :=
  ⟨review.acquisition.change,key.tenant,.learned ⟨⟨"Kenntnis des Eigentumsübergangs",mark 4 d,.yes⟩,moment 4 d⟩ .yes⟩
private def timelyTransaction (review : Review) (m : Std.Time.Month.Ordinal) : RentTransaction :=
  ⟨rent review m,"Vorauszahlung P19",key.tenant,key.landlord,⟨"Vorauszahlung geleistet",mark 4 12,.yes⟩,.yes⟩
private def counterclaim : Counterclaim :=
  ⟨rent r 5,"Gegenforderung E16",key.tenant,key.landlord,⟨"Gegenforderung erworben",mark 4 14,.yes⟩,.found (mark 4 17),.yes⟩
private def setoff : SetoffReview := ⟨counterclaim,mark 4 17,.yes,.yes⟩
private def laterAcquisition : SetoffReview :=
  {setoff with counterclaim := {counterclaim with acquired := ⟨"Später erworben",mark 4 20,.yes⟩,dueAt := .found (mark 4 21)}}
private def laterMaturity : SetoffReview := {setoff with counterclaim := {counterclaim with dueAt := .found (mark 5 7)}}
private def lateTransaction : RentTransaction :=
  {timelyTransaction r 5 with tookPlace := ⟨"In Kenntnis an bisherigen Vermieter gezahlt",mark 4 20,.yes⟩}

theorem disposition_boundary_is_transfer_day_and_late_month_requires_actual_knowledge :
    let laterProof := (disp r 6).laterWithKnowledge r {knewDisposition with verifiedAt := mark 4 17}
    ((disp r 4).sameMonth r).established ∧
    ((disp r 5).nextMonth r).established ∧
    ((disp (ownershipChange 15) 5).nextMonth (ownershipChange 15)).established false ∧
    ((disp r 6).laterWithKnowledge r knewDisposition).established ∧
    !laterProof.established ∧ !laterProof.established false := by decide

theorem tenant_payment_uses_knowledge_month_unless_already_known_when_paid :
    let fifteenth := ownershipChange 15
    let beforeLearning := {lateTransaction with tookPlace := ⟨"Zahlung vor Kenntnis",mark 4 17,.yes⟩}
    let pendingKnowledge := {knowledge r 18 with record := .unknown}
    ((timelyTransaction r 4).ordinary r (knowledge r 18)).established ∧
    ((timelyTransaction r 5).extension r (knowledge r 18)).established ∧
    ((timelyTransaction fifteenth 5).extension fifteenth (knowledge fifteenth 15)).established false ∧
    (beforeLearning.effective r (knowledge r 18)).established ∧
    ((timelyTransaction r 5).effective r pendingKnowledge).established ∧
    !((timelyTransaction r 5).ordinary r pendingKnowledge).established ∧
    (lateTransaction.excluded r (knowledge r 18)).established ∧
    (lateTransaction.extension r (knowledge r 18)).established false := by decide

theorem actual_payment_not_required_and_setoff_exclusions_are_independent :
    (setoff.permitted r (knowledge r 18)).established ∧
    (laterAcquisition.afterKnowledgeAcquisition r (knowledge r 18)).established ∧
    (laterAcquisition.lateMaturity r (knowledge r 18)).established false ∧
    (laterAcquisition.permitted r (knowledge r 18)).established false ∧
    (laterMaturity.lateMaturity r (knowledge r 18)).established ∧
    (laterMaturity.afterKnowledgeAcquisition r (knowledge r 18)).established false ∧
    (laterMaturity.permitted r (knowledge r 18)).established false := by decide

theorem shared_event_markers_leave_knowledge_order_open :
    let sameTitle := {timelyTransaction r 4 with tookPlace := ⟨"Zahlung an der Zeitmarke des Erwerbs",mark 4 16,.yes⟩}
    let sameKnowledge := {setoff with counterclaim := {counterclaim with acquired := ⟨"Abtretung an der Zeitmarke der Kenntnis",mark 4 18,.yes⟩}}
    let payment := sameTitle.effective r (knowledge r 16)
    let offset := sameKnowledge.permitted r (knowledge r 18)
    !payment.established ∧ !payment.established false ∧ !offset.established ∧ !offset.established false := by decide

private def demo (id description : String) (results : List (Branch String)) : PackageCase :=
  ⟨"LRT-" ++ id,description,results,some asOf,[],[]⟩

def cases : List PackageCase := [
  demo "566B-LAUFENDER-MONAT" "Die vorherige Mietabtretung betrifft April. Das Eigentum geht am 16. April über."
    ((disp r 4).findings r),
  demo "566B-FOLGEMONAT-NACH-FUENFZEHNTEM" "Die vorherige Verfügung betrifft Mai. Das Eigentum geht am 16. April über."
    ((disp r 5).findings r),
  demo "566B-KEIN-FOLGEMONAT-AM-FUENFZEHNTEN" "Die vorherige Verfügung betrifft Mai. Das Eigentum geht am 15. April über."
    ((disp (ownershipChange 15) 5).findings (ownershipChange 15)),
  demo "566B-KENNTNIS-BEI-UEBERGANG" "Die Erwerberin kennt bei Eigentumsübergang am 16. April die Vorausverfügung über die Juni-Miete."
    ((disp r 6).findings r (some knewDisposition)),
  demo "566B-SPAETERER-KENNTNISBEFUND" "Die Kenntnis am Tag nach dem Übergang ist belegt. Die Kenntnis beim Übergang selbst bleibt offen."
    ((disp r 6).findings r (some {knewDisposition with verifiedAt := mark 4 17})),
  demo "566C-MIETE-FUER-KENNTNISMONAT" "Der Mieter entrichtet die April-Miete vor dem Eigentumsübergang und erfährt im April vom vollzogenen Übergang."
    ((timelyTransaction r 4).findings r (knowledge r 18)),
  demo "566C-FOLGEMONAT-BEI-SPAETER-KENNTNIS" "Der Mieter entrichtet die Miete für Mai im Voraus. Am 18. April erfährt er vom Übergang."
    ((timelyTransaction r 5).findings r (knowledge r 18)),
  demo "566C-ZAHLUNG-NACH-KENNTNIS" "Der Mieter zahlt trotz bereits erlangter Kenntnis am 20. April weiterhin an den alten Vermieter."
    (lateTransaction.findings r (knowledge r 18)),
  demo "566D-AUFRECHNUNG-MOEGLICH" "Die Gegenforderung wurde vor Kenntnis erworben und rechtzeitig fällig. Eine Zahlung an den bisherigen Vermieter wäre im geprüften Umfang wirksam."
    (setoff.findings r (knowledge r 18)),
  demo "566D-GEGENFORDERUNG-NACH-KENNTNIS-ERWORBEN" "Der Mieter hat die Gegenforderung nach Kenntnis vom Eigentumsübergang erworben."
    (laterAcquisition.findings r (knowledge r 18)),
  demo "566D-GEGENFORDERUNG-NACH-KENNTNIS-UND-MIETE-FAELLIG" "Die frühere Gegenforderung wird erst nach Kenntnis und nach der betreffenden Miete fällig."
    (laterMaturity.findings r (knowledge r 18))]

end Examples

def package : Package :=
  ⟨"lease-rent-after-transfer","Mietforderungen beim Eigentumswechsel (§§ 566b–566d BGB)",Examples.cases⟩

end GermanLegalLean.BGB.LeaseRentAfterTransfer
