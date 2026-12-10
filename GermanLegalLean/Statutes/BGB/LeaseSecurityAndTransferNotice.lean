import GermanLegalLean.Statutes.BGB.ResidentialLeaseTransfer

namespace GermanLegalLean.BGB.LeaseSecurityAndTransferNotice

open AvoidanceGrounds (Moment)
open LeaseObligationsAndRentReduction (LeaseContext LeaseRef)
open LeaseTermEndAndRenewal (LeaseEnding)
open PerformanceBreach (Occurrence Record)
open ResidentialLeaseTransfer (ChangeRef Review Tenancy)

abbrev securitySource := "bgb.566a.1.acquirer-takes-rights-and-duties-from-security-provided"
abbrev returnSource := "bgb.566a.2.transferor-still-owes-return-if-unobtainable-from-acquirer"
abbrev announcementSource := "bgb.566e.1.1.transferor-bound-by-notice-in-respect-of-rent"
abbrev consentSource := "bgb.566e.2.1.notice-withdrawal-requires-designated-owners-consent"

private def fact (source label : String) (value : Evidence) : Guard := .fact label value [source]
private def gap (source label : String) : Guard := fact source label .unknown

private def finding (id source subject outcome : String) (g : Guard) (when : Option Tick := none) : Branch String :=
  ⟨id,[source],subject,outcome,g,if g.established then when else none⟩

structure Security where
  change : ChangeRef
  id : String
  given : Occurrence
  forThisTenantsObligations : Evidence := .unknown
  actuallyProvidedToPreviousLandlord : Evidence := .unknown
  deriving Repr

def Security.passes (s : Security) (r : Review) : Guard := .all [
  r.enters,
  .check "Sicherheit, Mietverhältnis und beteiligte Personen sind demselben Eigentumsübergang zugeordnet"
    (s.change == r.acquisition.change && !s.id.isEmpty && !s.given.name.isEmpty),
  s.given.observed r.tenancy.asOf "Der Mieter hat diese Sicherheit geleistet" [securitySource],
  .check "Die Sicherheit wurde dem bisherigen Vermieter vor dem Wechsel geleistet" (s.given.atTime < s.change.atTime),
  fact securitySource "Sie sichert die Pflichten des Mieters gerade aus diesem Wohnraummietverhältnis" s.forThisTenantsObligations,
  fact securitySource "Die konkrete Sicherheit ist dem bisherigen Vermieter tatsächlich geleistet worden" s.actuallyProvidedToPreviousLandlord]

structure ReturnReview where
  change : ChangeRef
  security : String
  endOfLease : LeaseEnding
  tenantCanRecoverFromAcquirer : Evidence := .unknown
  repaymentNowLegallyRequired : Evidence := .unknown
  deriving Repr

def ReturnReview.secondaryDuty (v : ReturnReview) (s : Security) (r : Review) : Guard :=
  let continuingLease := {r.tenancy.lease with key := s.change.followingLease}
  .all [
    s.passes r,
    .check "Rückgewähr betrifft gerade die eingetretene Sicherheit und dasselbe Mietverhältnis"
      (v.change == s.change && v.security == s.id && s.change.atTime < v.endOfLease.exclusiveEnd.event.atTime),
    v.endOfLease.final continuingLease r.tenancy.asOf returnSource,
    .deny (fact returnSource "Der Mieter kann die betreffende Sicherheit vom Erwerber erlangen" v.tenantCanRecoverFromAcquirer),
    fact returnSource "Die Rückgewährpflicht ist für dieselbe Sicherheit dem Grunde und Umfang nach rechtlich festgestellt"
      v.repaymentNowLegallyRequired]

def Security.findings (s : Security) (r : Review) (returnReview : Option ReturnReview := none) :
    List (Branch String) :=
  [finding "residential-lease-security-passes-to-acquirer" securitySource s.id
    s!"{s.change.acquirer} tritt in die durch die geleistete Mietsicherheit begründeten Rechte und Pflichten ein."
    (s.passes r) (some s.change.atTime)] ++
  returnReview.toList.map fun v => finding "residential-lease-transferor-secondary-security-return-duty" returnSource s.id
    s!"{s.change.previousLease.landlord} bleibt dem Mieter zur Rückgewähr der bezeichneten Sicherheit verpflichtet."
    (v.secondaryDuty s r)

structure Announcement where
  lease : LeaseRef
  id : String
  landlord : String
  addressedTenant : String
  designatedNewOwner : String
  sent : Occurrence
  arrived : Occurrence
  declaresThisDwellingTransferred : Evidence := .unknown
  legallyCommunicated : Evidence := .unknown
  deriving Repr

def Announcement.binds (n : Announcement) (t : Tenancy) : Guard := .all [
  t.contract n.arrived.atTime announcementSource,
  .check "Der Vermieter teilt gerade dem zugeordneten Wohnungsmieter die Übertragung an den benannten Dritten mit"
    (n.lease == t.lease.key && n.landlord == n.lease.landlord && n.addressedTenant == n.lease.tenant &&
      n.designatedNewOwner != n.landlord && n.designatedNewOwner != n.addressedTenant && !n.designatedNewOwner.isEmpty &&
      !n.id.isEmpty && !n.sent.name.isEmpty && !n.arrived.name.isEmpty),
  n.sent.observed t.asOf "Der Vermieter hat die Mitteilung abgegeben" [announcementSource],
  n.arrived.observed t.asOf "Die Mitteilung erreichte den Mieter" [announcementSource],
  .check "Abgabe und Empfang bilden eine zusammenhängende Mitteilung" (n.sent.atTime ≤ n.arrived.atTime),
  fact announcementSource "In der Mitteilung wird die Übertragung des Eigentums an genau diesem Wohnraum auf den benannten Dritten erklärt"
    n.declaresThisDwellingTransferred,
  fact announcementSource "Für gerade diese Mitteilung ist der rechtlich maßgebliche Empfang durch den Mieter festgestellt"
    n.legallyCommunicated]

structure WithdrawalConsent where
  announcement : String
  withdrawal : String
  consenting : String
  consent : Occurrence
  legallyCoversThisWithdrawal : Evidence := .unknown
  deriving Repr

structure Withdrawal where
  lease : LeaseRef
  announcement : String
  id : String
  landlord : String
  tenant : String
  arrived : Occurrence
  legallyCommunicatedThisWithdrawal : Evidence := .unknown
  consent : Record WithdrawalConsent := {}
  deriving Repr

def Withdrawal.consented (w : Withdrawal) (n : Announcement) (t : Tenancy) : Guard :=
  w.consent.guard "Zustimmung der in der Mitteilung als neuer Eigentümer bezeichneten Person" [consentSource] fun c => .all [
    .check "Zustimmung betrifft diese Mitteilung und ihre konkrete Rücknahme, erklärt durch den bezeichneten Dritten"
      (c.announcement == n.id && c.withdrawal == w.id && c.consenting == n.designatedNewOwner && !c.consent.name.isEmpty),
    c.consent.observed t.asOf "Die konkret bezeichnete Zustimmung wurde erklärt" [consentSource],
    fact consentSource "Die Zustimmung deckt die bezeichnete Rücknahme rechtlich ab" c.legallyCoversThisWithdrawal]

def Withdrawal.effective (w : Withdrawal) (n : Announcement) (t : Tenancy) : Guard := .all [
  n.binds t,
  .check "Rücknahme ist der ursprünglichen Mitteilung und denselben Mietparteien zugeordnet"
    (w.lease == n.lease && w.announcement == n.id && w.landlord == n.landlord && w.tenant == n.addressedTenant &&
      !w.id.isEmpty && !w.arrived.name.isEmpty),
  w.arrived.observed t.asOf "Die Rücknahme ist dem Mieter mitgeteilt" [consentSource],
  .check "Rücknahme ist ab dem Empfang der ursprünglichen Mitteilung zugegangen" (n.arrived.atTime ≤ w.arrived.atTime),
  fact consentSource "Die Erklärung nimmt gerade die bezeichnete Mitteilung rechtlich zurück" w.legallyCommunicatedThisWithdrawal,
  w.consented n t]

def Announcement.continuesToBind (n : Announcement) (t : Tenancy) (withdrawals : Record Withdrawal) : Guard :=
  .all [n.binds t, .deny (withdrawals.guard "Wirksame Rücknahme der konkreten Mitteilung" [consentSource]
    (fun w => w.effective n t))]

def Announcement.findings (n : Announcement) (t : Tenancy) (withdrawals : Record Withdrawal := {}) :
    List (Branch String) :=
  let subject := n.lease.subject ++ " · " ++ n.id
  [finding "residential-lease-transfer-notice-binds-for-rent-claim" announcementSource subject
    s!"{n.landlord} muss {n.addressedTenant} gegenüber für die Mietforderung die mitgeteilte Übertragung auf {n.designatedNewOwner} gegen sich gelten lassen."
    (n.binds t) (some n.arrived.atTime),
   finding "residential-lease-transfer-notice-still-binds" announcementSource subject
    "Die Mitteilung bleibt dem Mieter gegenüber in Ansehung der Mietforderung bindend."
    (n.continuesToBind t withdrawals)] ++
  withdrawals.selected.toList.map fun w => finding "residential-lease-transfer-notice-valid-withdrawal" consentSource subject
    "Die Mitteilung ist mit rechtlich einschlägiger Zustimmung der ursprünglich als Erwerber bezeichneten Person zurückgenommen."
    (w.effective n t)

namespace Examples

private def moment (m : Std.Time.Month.Ordinal) (d : Std.Time.Day.Ordinal) : Moment :=
  ⟨Std.Time.PlainDate.ofYearMonthDayClip 2029 m d,0⟩
private def mark (m : Std.Time.Month.Ordinal) (d : Std.Time.Day.Ordinal) : Tick := (moment m d).tick?.getD 0
private def asOf := mark 12 12
private def key : LeaseRef := ⟨"Wohnung W40","Saalgasse 6, Wohnung 12","Jan Blum","Kaya Pohl"⟩
private def lease : LeaseContext :=
  ⟨key,⟨"Wohnraummietvertrag",mark 1 5,.yes⟩,⟨mark 1 8,some (mark 10 1),asOf,.yes⟩,asOf,.residential,.yes,.yes,.yes⟩
private def tenancy : Tenancy := ⟨lease,⟨key,key.thing,⟨"Wohnung übergeben",mark 1 8,.yes⟩,.yes⟩,asOf⟩
private def c : ChangeRef := ⟨key,"Uwe Seidel","Eigentumsumschreibung D-9",mark 5 14⟩
private def r : Review := ⟨tenancy,
  ⟨c,"Flurstück 62/19",⟨⟨c.id,c.atTime,.yes⟩,moment 5 14⟩,.yes,.assessed .yes⟩,⟨c.atTime,none,asOf,.yes⟩⟩
private def security : Security := ⟨c,"Sicherheit für W40",⟨"Kautionsleistung vereinbart und erbracht",mark 1 8,.yes⟩,.yes,.yes⟩
private def ending : LeaseEnding := ⟨⟨c.followingLease,lease.formation.atTime,"W40 endet"⟩,
  ⟨⟨"Rechtliches Mietzeitende",mark 10 1,.yes⟩,moment 10 1⟩,"Wirksame Beendigungsvereinbarung",.yes,.yes⟩
private def refund : ReturnReview := ⟨c,security.id,ending,.no,.yes⟩
private def announced : Announcement := ⟨key,"Schreiben V7",key.landlord,key.tenant,c.acquirer,
  ⟨"Mitteilung abgesendet",mark 5 15,.yes⟩,⟨"Mitteilung empfangen",mark 5 16,.yes⟩,.yes,.yes⟩
private def consent : WithdrawalConsent :=
  ⟨announced.id,"Rücknahme X27",announced.designatedNewOwner,⟨"Zustimmung von Uwe Seidel",mark 6 2,.yes⟩,.yes⟩
private def withdrawn : Withdrawal := ⟨key,announced.id,consent.withdrawal,key.landlord,key.tenant,
  ⟨"Rechtlich zugegangene Rücknahme",mark 6 3,.yes⟩,.yes,⟨some consent,.yes⟩⟩

theorem provided_security_passes_and_secondary_return_requires_failed_recovery :
    let continuing := {refund with endOfLease := {ending with definitiveAfterConsideringContinuation := .no}}
    (security.passes r).established ∧
    (refund.secondaryDuty security r).established ∧
    ({refund with tenantCanRecoverFromAcquirer := .yes}.secondaryDuty security r).established false ∧
    (continuing.secondaryDuty security r).established false := by decide

theorem notice_of_ownership_binds_even_if_the_transfer_is_disproved :
    let unsupportedTransfer := {r with acquisition := {r.acquisition with proof := .assessed .no}}
    unsupportedTransfer.enters.established false ∧ (announced.binds unsupportedTransfer.tenancy).established ∧
    ({announced with legallyCommunicated := .no}.binds tenancy).established false := by decide

theorem withdrawal_needs_consent_of_the_designated_person_for_this_notice :
    let other := {withdrawn with consent := ⟨some {consent with consenting := "Andere Person"},.yes⟩}
    let noneDeclared := {withdrawn with consent := ⟨none,.yes⟩}
    (withdrawn.effective announced tenancy).established ∧
    (announced.continuesToBind tenancy ⟨some withdrawn,.yes⟩).established false ∧
    (other.effective announced tenancy).established false ∧
    (announced.continuesToBind tenancy ⟨some noneDeclared,.yes⟩).established := by decide

private def demo (id summary : String) (results : List (Branch String)) : PackageCase :=
  ⟨"LST-" ++ id,summary,results,some asOf,[],[]⟩

def cases : List PackageCase := [
  demo "566A-GELEISTETE-SICHERHEIT" "Der Mieter hat die Mietsicherheit an den bisherigen Vermieter geleistet. Der Käufer ist dinglich in die Vermieterstellung eingetreten."
    (security.findings r),
  demo "566A-RUECKGEWAEHR-VOM-ERWERBER-NICHT-ERLANGBAR" "Die Wohnraummiete ist endgültig beendet. Die rechtlich geschuldete Rückgewähr kann der Mieter vom Erwerber nicht erlangen."
    (security.findings r (some refund)),
  demo "566A-RUECKGEWAEHR-ERLANGBAR" "Die Wohnraummiete ist beendet und der Mieter kann die betreffende Sicherheit vom Erwerber erlangen."
    (security.findings r (some {refund with tenantCanRecoverFromAcquirer := .yes})),
  demo "566E-MITGETEILTER-WECHSEL-AUSGEBLIEBEN" "Der Vermieter teilt den benannten Wechsel der Mieterin rechtlich wirksam mit. Eine tatsächliche Eigentumsübertragung ist ausgeblieben."
    (announced.findings tenancy ⟨none,.yes⟩),
  demo "566E-KEINE-ZUSTIMMUNG" "Der frühere Vermieter erklärt die Rücknahme ohne die erforderliche Zustimmung der in der Mitteilung benannten Person."
    (announced.findings tenancy ⟨some {withdrawn with consent := ⟨none,.yes⟩},.yes⟩),
  demo "566E-ZUSTIMMUNG-ZUR-RUECKNAHME" "Die in der Mitteilung benannte Person hat der konkreten Rücknahme zugestimmt."
    (announced.findings tenancy ⟨some withdrawn,.yes⟩)]

end Examples

def package : Package :=
  ⟨"lease-security-and-transfer-notice","Mietsicherheit und Mitteilung beim Vermieterwechsel (§§ 566a, 566e BGB)",Examples.cases⟩

end GermanLegalLean.BGB.LeaseSecurityAndTransferNotice
