import GermanLegalLean.Statutes.HGB.UnauthorisedFirmUse
import GermanLegalLean.Statutes.HGB.CompanyRegisterCases

namespace GermanLegalLean.HGB.UnauthorisedFirmUse

namespace Examples

def misuse : Use :=
  ⟨CompanyRegister.Examples.review,"Unternehmer A","Kern Anlagenbau e.K.","Amtsgericht Leipzig",
    .occurred ⟨date("2026-03-01"),0⟩,.yes,.no⟩
def later : Use := { misuse with usedAt := .occurred ⟨date("2026-03-10"),0⟩ }
def brandOnly : Use := { misuse with usedAsBusinessFirm := .no }
def legitimate : Use := { misuse with entitledUnderFirmLaw := .yes }
def entitlementOpen : Use := { misuse with entitledUnderFirmLaw := .disputed }
def noUse : Use := { misuse with usedAt := .absent }

def order : ProhibitionOrder :=
  ⟨misuse.competentCourt,misuse.user,misuse.designation,.occurred ⟨date("2026-03-07"),0⟩,⟨date("2026-03-20"),0⟩,.yes,.yes⟩

def penalty : PenaltyReview := ⟨order,.noneFiled,later⟩
def wrongCourt : PenaltyReview := { penalty with order := { order with court := "Amtsgericht Dresden" } }
def unserved : PenaltyReview := { penalty with order := { order with notified := .absent } }
def noThreat : PenaltyReview := { penalty with order := { order with effectiveOrderWithThreat := .no } }
def pending : PenaltyReview := { penalty with objection := .pending }
def rejected : PenaltyReview := { penalty with objection := .rejectedFinally (.occurred ⟨date("2026-03-29"),0⟩) }
def rejectionNotFinal : PenaltyReview := { penalty with objection := .rejectedFinally .absent }
def earlier : PenaltyReview := { penalty with laterUse := misuse }
def differentPerson : PenaltyReview := { penalty with laterUse := { later with user := "Unternehmer B" } }
def differentName : PenaltyReview := { penalty with laterUse := { later with designation := "Andere Firma" } }
def laterLawful : PenaltyReview := { penalty with laterUse := { later with entitledUnderFirmLaw := .yes } }
def deadlineOpen : PenaltyReview := { penalty with order := { order with deadline := ⟨date("2027-01-01"),0⟩ } }

def claimant : PrivateClaim := ⟨"Geschäftsinhaber B",.yes,.yes,.yes,.no⟩
def noImpact : PrivateClaim := { claimant with impairedByThisUse := .no }
def publicInterestOnly : PrivateClaim := { claimant with claimantRightOrDirectLegalInterest := .no }
def noRecurrence : PrivateClaim := { claimant with furtherMisuseThreatened := .no, independentDamagesEstablished := .yes }
def damagesOpen : PrivateClaim := { claimant with independentDamagesEstablished := .unknown }

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

theorem register_court_may_proceed_against_firm_use_without_entitlement :
    (order.mayProceed misuse).established ∧ (order.mayProceed brandOnly).established false ∧
    (order.mayProceed legitimate).established false ∧ (order.mayProceed noUse).established false ∧
    !(entitlementOpen.unlawful publicSource).established ∧ !(entitlementOpen.unlawful publicSource).established false := by decide

theorem penalty_requires_effective_notice_resolution_of_objection_and_later_misuse :
    (penalty.mayImpose misuse).established ∧ (rejected.mayImpose misuse).established ∧
    (wrongCourt.mayImpose misuse).established false ∧ (unserved.mayImpose misuse).established false ∧
    (noThreat.mayImpose misuse).established false ∧ (pending.mayImpose misuse).established false ∧
    (deadlineOpen.mayImpose misuse).established false ∧ (earlier.mayImpose misuse).established false ∧
    (differentPerson.mayImpose misuse).established false ∧ (laterLawful.mayImpose misuse).established false := by decide

theorem civil_claim_needs_direct_impact_and_is_independent_of_register_enforcement :
    (claimant.cessation misuse).established ∧ (noImpact.cessation misuse).established false ∧
    (publicInterestOnly.cessation misuse).established false ∧ (noRecurrence.cessation misuse).established false ∧
    (claimant.cessation legitimate).established false ∧ (noThreat.mayImpose misuse).established false := by decide

theorem independent_damages_can_remain_without_a_cessation_claim :
    (noRecurrence.damagesPreserved misuse).established ∧ (noRecurrence.cessation misuse).established false ∧
    (claimant.damagesPreserved misuse).established false ∧
    !((damagesOpen.damagesPreserved misuse).established || (damagesOpen.damagesPreserved misuse).established false) := by decide

private def row (id details : String) (u : Use := misuse) (p : PenaltyReview := penalty)
    (c : PrivateClaim := claimant) : BGB.PackageCase :=
  let a := u.assessment
  ⟨"hgb-unauthorised-firm-use-" ++ id,details,[
    a.finding publicSource [publicSource] "Das Registergericht muss dem unbefugten Firmengebrauch entgegentreten" (p.order.mayProceed u),
    a.finding (publicSource ++ ".penalty") [publicSource] "Das Registergericht darf Ordnungsgeld festsetzen" (p.mayImpose u),
    a.finding privateSource [privateSource] "Die konkret beeinträchtigte Person kann privatrechtlich Unterlassung verlangen" (c.cessation u),
    a.finding damagesSource [damagesSource] "Ein anderweitig begründeter Schadensersatzanspruch bleibt bestehen" (c.damagesPreserved u)],
    a.asOf.tick?,[],[]⟩

def cases : List BGB.PackageCase := [
  row "continued-misuse" "Der unbefugte Gebrauch derselben Firma dauert nach Bekanntmachung des Unterlassungsbeschlusses fort.",
  row "only-product-brand" "Die Bezeichnung dient nur als Warenkennzeichen." (u := brandOnly),
  row "lawful-firm" "Die verwendete Firma steht ihrem Inhaber nach den Firmenvorschriften zu." (u := legitimate),
  row "entitlement-open" "Das Recht zur Führung der benutzten Firma ist streitig." (u := entitlementOpen),
  row "never-used" "Die Bezeichnung ist bislang nicht als Firma verwendet worden." (u := noUse),
  row "incorrect-court" "Ein unzuständiges Gericht will Ordnungsgeld festsetzen." (p := wrongCourt),
  row "order-not-notified" "Der Unterlassungsbeschluss wurde dem Betroffenen noch nicht bekanntgemacht." (p := unserved),
  row "no-penalty-threat" "Der Beschluss enthält keine wirksame Ordnungsgeldandrohung." (p := noThreat),
  row "objection-pending" "Der Einspruch gegen den Beschluss ist noch anhängig." (p := pending),
  row "objection-rejected-finally" "Der erhobene Einspruch wurde rechtskräftig verworfen." (p := rejected),
  row "rejection-not-final" "Die Verwerfung des Einspruchs ist noch nicht rechtskräftig." (p := rejectionNotFinal),
  row "earlier-use-only" "Der dokumentierte Firmengebrauch liegt vor der Bekanntmachung des Beschlusses." (p := earlier),
  row "other-user" "Nach dem Beschluss nutzt eine andere Person die Bezeichnung." (p := differentPerson),
  row "other-firm" "Nach dem Beschluss wird nur eine andere Firmenbezeichnung gebraucht." (p := differentName),
  row "later-use-lawful" "Der spätere Firmengebrauch ist rechtlich erlaubt." (p := laterLawful),
  row "deadline-open" "Die bestimmte Einspruchsfrist läuft noch." (p := deadlineOpen),
  row "direct-legal-interest" "Das klagende Unternehmen hat ein unmittelbar betroffenes rechtliches Interesse wirtschaftlicher Art.",
  row "no-direct-impairment" "Der unbefugte Gebrauch beeinträchtigt die klagende Person nicht unmittelbar." (c := noImpact),
  row "public-interest-only" "Die Anregung betrifft ausschließlich das allgemeine öffentliche Interesse." (c := publicInterestOnly),
  row "damages-without-recurrence" "Ein Anspruch aus einer anderen Vorschrift ist begründet, ein weiterer unbefugter Gebrauch droht nicht." (c := noRecurrence),
  row "damages-open" "Die Grundlage eines selbständigen Schadensersatzanspruchs ist noch offen." (c := damagesOpen)
]

end Examples

def package : BGB.Package :=
  ⟨"unauthorised-firm-use","Registerverfahren und privatrechtliche Ansprüche bei unbefugtem Firmengebrauch nach § 37 HGB",Examples.cases⟩

end GermanLegalLean.HGB.UnauthorisedFirmUse
