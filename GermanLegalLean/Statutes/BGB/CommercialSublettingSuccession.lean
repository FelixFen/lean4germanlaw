import GermanLegalLean.Statutes.BGB.LeaseTermEndAndRenewal

namespace GermanLegalLean.BGB.CommercialSublettingSuccession

open AvoidanceGrounds (Moment)
open LeaseObligationsAndRentReduction (LeaseContext LeaseRef)
open LeaseTermEndAndRenewal (CivilOccurrence LeaseEnding)
open PerformanceBreach (Occurrence)

abbrev endEntrySource := "bgb.565.1.1.main-landlord-enters-on-end-of-commercial-head-lease"
abbrev relettingSource := "bgb.565.1.2.new-commercial-head-tenant-enters-residential-lease"
abbrev correspondingSource := "bgb.565.2.1.corresponding-application-of-566a-through-566e"
abbrev protectionSource := "bgb.565.3.1.departure-adverse-to-residential-subtenant-ineffective"

private def fact (src label : String) (value : Evidence) : Guard := .fact label value [src]
private def missing (src label : String) : Guard := fact src label .unknown

private def finding (id source subject description : String) (guard : Guard)
    (atTime : Option Tick := none) : Branch String :=
  ⟨id,[source],subject,description,guard,if guard.established then atTime else none⟩

structure OnwardLetting where
  primaryLease : LeaseContext
  selectedDwelling : String
  dwellingWithinPrimaryLease : Evidence := .unknown
  agreementCallsForCommercialOnwardLettingForHousing : Evidence := .unknown
  deriving Repr

def OnwardLetting.qualifies (letting : OnwardLetting) (dwelling : String) (atTime : Tick) (src : String) : Guard := .all [
  letting.primaryLease.contract atTime src,
  .check "Der Vertrag ist für die konkret betroffene Wohnung geprüft"
    (letting.selectedDwelling == dwelling && !dwelling.isEmpty),
  fact src "Diese Wohnung ist vom Hauptmietvertrag erfasst" letting.dwellingWithinPrimaryLease,
  fact src "Der Hauptmietvertrag sieht für diese Wohnung die gewerbliche Weitervermietung zu Wohnzwecken vor"
    letting.agreementCallsForCommercialOnwardLettingForHousing]

structure Review where
  original : OnwardLetting
  residentialLease : LeaseContext
  headLeaseEnding : Option LeaseEnding := none
  asOf : Tick
  deriving Repr

def Review.commercialResidentialScope (r : Review) (atTime : Tick) (src : String) : Guard :=
  let head := r.original.primaryLease.key
  let sub := r.residentialLease.key
  .all [
    .check "Zeitpunkt liegt im Prüfstand der Akte" (atTime ≤ r.asOf),
    r.original.qualifies sub.thing atTime src,
    r.residentialLease.contract atTime src,
    r.residentialLease.residential src,
    .check "Der ursprüngliche Hauptmieter vermietet aufgrund eines eigenen Mietverhältnisses an die dritte Person"
      (sub.landlord == head.tenant && sub.tenant != head.landlord && head.contract != sub.contract)]

def Review.atHeadLeaseEnd (r : Review) : Guard :=
  match r.headLeaseEnding with
  | none => missing endEntrySource "Rechtlich eingetretene Beendigung des konkreten Hauptmietverhältnisses"
  | some ending =>
    let when := ending.exclusiveEnd.event.atTime
    .all [
      r.commercialResidentialScope when endEntrySource,
      ending.final r.original.primaryLease r.asOf endEntrySource,
      r.residentialLease.period.contains when endEntrySource "Fortbestehendes Mietverhältnis mit dem wohnenden Dritten"]

structure Succession where
  before : LeaseRef
  after : LeaseRef
  atTime : Tick
  deriving Repr, BEq

def Review.firstSuccession (r : Review) : Option Succession := do
  let ending ← r.headLeaseEnding
  if !(r.atHeadLeaseEnd.established) then none else
    let before := r.residentialLease.key
    some ⟨before,{before with landlord := r.original.primaryLease.key.landlord},ending.exclusiveEnd.event.atTime⟩

structure Reletting where
  originalHead : LeaseRef
  continuedResidentialLease : LeaseRef
  onward : OnwardLetting
  substitutionTakesEffect : Occurrence
  legalSubstitutionAtThisTime : Evidence := .unknown
  deriving Repr

def Reletting.enters (next : Reletting) (r : Review) : Guard :=
  let when := next.substitutionTakesEffect.atTime
  let head := r.original.primaryLease.key
  let sub := r.residentialLease.key
  let newHead := next.onward.primaryLease.key
  .all [
    r.atHeadLeaseEnd,
    .check "Weitere Vermietung betrifft genau die erfassten Verträge und den Hauptvermieter"
      (next.originalHead == head && next.continuedResidentialLease == sub && newHead.landlord == head.landlord),
    .check "Erneute Hauptvermietung ist ein eigenständiger Vertrag mit einem Hauptmieter und der Wohnraummieter bleibt Dritter"
      (newHead.contract != head.contract && newHead.contract != sub.contract && newHead.tenant != sub.tenant),
    next.onward.qualifies sub.thing when relettingSource,
    next.onward.primaryLease.period.contains when relettingSource "Beim weiteren Eintritt laufende erneute Hauptmiete",
    r.residentialLease.during when relettingSource,
    .check "Die zugeordnete gesetzliche Eintrittszeitmarke ist bestimmt" !next.substitutionTakesEffect.name.isEmpty,
    next.substitutionTakesEffect.observed r.asOf "Der rechtlich maßgebliche Zeitpunkt des weiteren Eintritts ist eingetreten"
      [relettingSource],
    (match r.headLeaseEnding with
     | some ending => .check "Der weitere Eintritt liegt ab dem rechtlichen Ende des ursprünglichen Hauptmietverhältnisses"
         (ending.exclusiveEnd.event.atTime ≤ when)
     | none => missing relettingSource "Zuordnung zum ursprünglichen Wechsel der Vermieterstellung"),
    fact relettingSource "Der neue Hauptmietvertrag führt für dieses fortbestehende Mietverhältnis zu diesem Zeitpunkt zum Eintritt"
      next.legalSubstitutionAtThisTime]

def Reletting.secondSuccession (next : Reletting) (r : Review) : Option Succession := do
  let first ← r.firstSuccession
  if !(next.enters r).established then none else
    some ⟨first.after,{first.after with landlord := next.onward.primaryLease.key.tenant},next.substitutionTakesEffect.atTime⟩

inductive CorrespondingProvision where
  | security | priorRentDisposition | rentTransaction | setoff | notification
  deriving Repr, BEq

def CorrespondingProvision.section : CorrespondingProvision → String
  | .security => "566a"
  | .priorRentDisposition => "566b"
  | .rentTransaction => "566c"
  | .setoff => "566d"
  | .notification => "566e"

def Review.correspondence (r : Review) (provision : CorrespondingProvision) : Branch String :=
  let number := provision.section
  finding ("commercial-subletting-corresponding-" ++ number) correspondingSource r.residentialLease.key.subject
    s!"§ {number} BGB ist auf den erfassten Sachverhalt entsprechend anzuwenden. Die Einzelvoraussetzungen dieses Paragraphen werden gesondert geprüft."
    (r.commercialResidentialScope r.asOf correspondingSource)

structure ClauseReview where
  originalHead : LeaseRef
  affectedResidentialLease : LeaseRef
  clause : Occurrence
  agreementAboutThisStatutoryPosition : Evidence := .unknown
  deviatesFromStatutoryProtection : Evidence := .unknown
  adverseToTheResidentialTenant : Evidence := .unknown
  deriving Repr

def ClauseReview.ineffective (c : ClauseReview) (r : Review) : Guard := .all [
  r.commercialResidentialScope r.asOf protectionSource,
  .check "Die Vereinbarung ist der gewerblichen Weitervermietung und dem geschützten Mietverhältnis zugeordnet"
    (c.originalHead == r.original.primaryLease.key && c.affectedResidentialLease == r.residentialLease.key &&
      !c.clause.name.isEmpty),
  c.clause.observed r.asOf "Die konkrete Vereinbarung wurde getroffen" [protectionSource],
  fact protectionSource "Die Vereinbarung regelt die konkrete Rechtsstellung nach § 565 BGB"
    c.agreementAboutThisStatutoryPosition,
  fact protectionSource "Die Vereinbarung weicht von § 565 BGB ab" c.deviatesFromStatutoryProtection,
  fact protectionSource "Die Abweichung benachteiligt gerade den wohnenden Dritten" c.adverseToTheResidentialTenant]

def Review.findings (r : Review) (next : Option Reletting := none) (clause : Option ClauseReview := none) :
    List (Branch String) :=
  let subject := r.residentialLease.key.subject
  let first := finding "commercial-subletting-main-landlord-enters" endEntrySource subject
    s!"{r.original.primaryLease.key.landlord} tritt beim Ende der Hauptmiete in die Rechte und Pflichten des Wohnraummietvertrags ein."
    r.atHeadLeaseEnd (r.firstSuccession.map (·.atTime))
  [first] ++
  next.toList.map (fun n => finding "commercial-subletting-new-head-tenant-enters" relettingSource subject
    s!"{n.onward.primaryLease.key.tenant} tritt bei der erneuten gewerblichen Weitervermietung anstelle der bisherigen Vertragspartei in die Rechte und Pflichten ein."
    (n.enters r) ((n.secondSuccession r).map (·.atTime))) ++
  ([.security,.priorRentDisposition,.rentTransaction,.setoff,.notification] : List CorrespondingProvision).map
    r.correspondence ++
  clause.toList.map (fun c => finding "commercial-subletting-adverse-departure-ineffective" protectionSource subject
    "Die bezeichnete zum Nachteil des Wohnraummieters von § 565 BGB abweichende Vereinbarung ist unwirksam."
    (c.ineffective r))

namespace Examples

private def day (month : Std.Time.Month.Ordinal) (n : Std.Time.Day.Ordinal) : Moment :=
  ⟨Std.Time.PlainDate.ofYearMonthDayClip 2026 month n,0⟩
private def mark (m : Moment) : Tick := m.tick?.getD 0
private def asOf := mark (day 11 6)
private def endDay := day 9 1
private def endMark := mark endDay

private def signed (key : LeaseRef) (kind : LeaseObligationsAndRentReduction.LeaseKind) (start : Tick)
    (ending : Option Tick := none) : LeaseContext :=
  ⟨key,⟨"Vertrag " ++ key.contract,start,.yes⟩,⟨start,ending,asOf,.yes⟩,asOf,kind,.yes,.yes,.yes⟩

private def head := signed ⟨"H-18","Haus 72","Eda Schenk","Liv Wohndienste"⟩
  .nonResidentialRooms (mark (day 1 2)) (some endMark)
private def residence := signed ⟨"W-39","Haus 72 Wohnung 14","Liv Wohndienste","Derya Ott"⟩
  .residential (mark (day 2 1))
private def ending : LeaseEnding :=
  ⟨⟨head.key,head.formation.atTime,"H-18 endet"⟩,⟨⟨"Hauptmietende",endMark,.yes⟩,endDay⟩,
    "wirksamer Aufhebungsvertrag",.yes,.yes⟩
private def review : Review := ⟨⟨head,residence.key.thing,.yes,.yes⟩,residence,some ending,asOf⟩
private def nextHead : LeaseContext :=
  let lease := signed ⟨"H-45","Haus 72","Eda Schenk","Anda Wohnservice"⟩ .nonResidentialRooms (mark (day 8 10))
  {lease with period := {lease.period with beginsAt := endMark}}
private def next : Reletting :=
  ⟨head.key,residence.key,⟨nextHead,residence.key.thing,.yes,.yes⟩,
    ⟨"Wirksamwerden der erneuten Hauptvermietung",mark (day 9 10),.yes⟩,.yes⟩
private def endedReletting : Reletting :=
  let endedHead := {nextHead with period := {nextHead.period with endsBefore := some (mark (day 9 6))}}
  {next with onward := {next.onward with primaryLease := endedHead}}
private def clause : ClauseReview :=
  ⟨head.key,residence.key,⟨"Ausschluss des Eintritts gegenüber Derya Ott",mark (day 3 2),.yes⟩,.yes,.yes,.yes⟩

theorem head_lease_end_replaces_landlord_and_preserves_the_residential_tenant :
    let privateLetting := {review with original := {review.original with agreementCallsForCommercialOnwardLettingForHousing := .no}}
    let expiredResidence := {review with residentialLease := {residence with
      period := {residence.period with endsBefore := some endMark}}}
    (review.firstSuccession.map (fun s => (s.after.landlord,s.after.tenant,s.atTime))) ==
      some ("Eda Schenk","Derya Ott",endMark) ∧
    ({review with asOf := endMark - 1}.atHeadLeaseEnd.established false) ∧
    privateLetting.atHeadLeaseEnd.established false ∧ expiredResidence.atHeadLeaseEnd.established false := by decide

theorem renewal_can_be_signed_before_the_end_and_switches_the_right_party :
    let startsLater := {nextHead with period := {nextHead.period with beginsAt := mark (day 9 11)}}
    let futureLetting := {next with onward := {next.onward with primaryLease := startsLater}}
    (next.secondSuccession review |>.map (fun s => (s.before.landlord,s.after.landlord,s.after.tenant))) ==
      some ("Eda Schenk","Anda Wohnservice","Derya Ott") ∧
    ({next with onward := {next.onward with selectedDwelling := "Haus 72 Wohnung 15"}}.enters review).established false ∧
    ({next with substitutionTakesEffect := ⟨"Vorzeitige Behauptung",endMark - 1,.yes⟩}.enters review).established false ∧
    (endedReletting.enters review).established false ∧ (endedReletting.secondSuccession review).isNone ∧
    (futureLetting.enters review).established false := by decide

theorem correspondence_and_tenant_protection_do_not_require_an_ended_lease :
    let continuing := {review with headLeaseEnding := none}
    ([.security,.priorRentDisposition,.rentTransaction,.setoff,.notification] : List CorrespondingProvision).all
      (fun provision => (continuing.correspondence provision).supported) ∧
    (clause.ineffective continuing).established ∧
    ({clause with adverseToTheResidentialTenant := .no}.ineffective continuing).established false := by decide

private def demo (id context : String) (r : Review) (n : Option Reletting := none)
    (c : Option ClauseReview := none) : PackageCase :=
  ⟨"CSS-" ++ id,context,r.findings n c,some r.asOf,[],[]⟩

def cases : List PackageCase := [
  demo "565-HAUPTMIETE-ENDET" "Die gewerbliche Hauptmiete endet. Die Nutzerin bleibt Mieterin ihrer Wohnung." review,
  demo "565-HAUPTMIETE-LAEUFT" "Die Beendigung der Hauptmiete ist für den nächsten Tag festgestellt."
    {review with asOf := endMark - 1},
  demo "565-NUR-PRIVATE-UNTERVERMIETUNG" "Der Hauptmietvertrag sieht keine gewerbliche Weitervermietung vor."
    {review with original := {review.original with agreementCallsForCommercialOnwardLettingForHousing := .no}},
  demo "565-WOHNRAUMMIETE-BEREITS-BEENDET" "Die Wohnraummiete ist zum Zeitpunkt der endgültigen Beendigung der Hauptmiete bereits beendet."
    {review with residentialLease := {residence with period := {residence.period with endsBefore := some (endMark - 86400)}}},
  demo "565-ERNEUTE-HAUPTVERMIETUNG" "Die Hauptvermieterin hat den weiteren Hauptmietvertrag vor dem Ende der alten Hauptmiete geschlossen. Der festgestellte Eintritt tritt später ein."
    review (some next),
  demo "565-ERNEUTE-HAUPTMIETE-SCHON-BEENDET" "Die erneute Hauptmiete ist vor dem angegebenen Eintrittszeitpunkt endgültig beendet."
    review (some endedReletting),
  demo "565-FREMDE-WOHNUNG" "Die weitere Hauptvermietung ist für Wohnung 15 geprüft. Derya Ott mietet Wohnung 14."
    review (some {next with onward := {next.onward with selectedDwelling := "Haus 72 Wohnung 15"}}),
  demo "565-ENTSPRECHENDE-ANWENDUNG-UND-KLAUSEL" "Die Rechtslage zu §§ 566a bis 566e und die nachteilige Eintrittsausschlussklausel werden im erfassten Wohnraummietverhältnis geprüft."
    {review with headLeaseEnding := none} none (some clause)]

end Examples

def package : Package :=
  ⟨"commercial-subletting-succession","Gewerbliche Weitervermietung und Eintritt in das Wohnraummietverhältnis (§ 565 BGB)",Examples.cases⟩

end GermanLegalLean.BGB.CommercialSublettingSuccession
