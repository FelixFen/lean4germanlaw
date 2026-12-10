import GermanLegalLean.Statutes.BGB.PostDivorcePerformance

namespace GermanLegalLean.BGB.PostDivorcePerformanceCases

open PostDivorcePerformance
open PostDivorceCare (ClaimKey Review)
open PostDivorceNeed (AmountContext)
open MarriageImpediments (Key)

private def spouses : Key := ⟨"Ehe D79","Bahar Rolf","David Finck"⟩
private def court : DivorceRequirements.Case := ⟨spouses,"Scheidung A15","Familiengericht",110,860,.no,.yes⟩
private def parties : ClaimKey := ⟨spouses,court.proceeding,spouses.first,spouses.second,"Monatsunterhalt R3"⟩
private def petition : DivorceRequirements.Petition :=
  ⟨spouses,court.proceeding,"Scheidungsantrag K4",spouses.first,.known 212,.yes,.yes⟩
private def ruling : DivorceRequirements.Decision :=
  ⟨spouses,court.proceeding,court.familyCourt,petition.petition,"Scheidung P9",.known 300,.known 350,.yes,.unknown,.unknown⟩
private def assessed : Review := ⟨parties,court,petition,ruling,620,.yes⟩
private def context : AmountContext := ⟨parties,620⟩
private def month : MaintenanceMonth := ⟨context,"Kalendermonat D2",590,650,445,.yes,.yes,some 40000,.yes⟩
private def withoutCalendar : MaintenanceMonth := {month with month := "",calendarDatesLegallyIdentified := .unknown}
private def firstMonth : MaintenanceMonth := {month with entitlementBeganAt := 610}
private def death : ClaimEnding := ⟨parties,parties.creditor,.known 645,.death .yes,.unknown,.unknown⟩
private def newMarriage : ClaimEnding := {death with kind := .remarriage ⟨"Neue Ehe P79",parties.creditor,"Hai Berg"⟩ .yes}
private def abroadPartnership : ClaimEnding := {death with
  kind := .registeredPartnership "Hai Berg" "Wirksam begründete Lebenspartnerschaft K61" .yes}
private def otherMonth : ClaimEnding := {death with occurrence := .known 650}
private def atFirstMoment := {death with occurrence := .known 590}
private def withFirstMomentOrder := {atFirstMoment with monthlyEntitlementAccruedBeforeEndingWithinSameTick := .yes}
private def amountUnclear : MaintenanceMonth := {month with settledMonthlyCents := none,monthlyAmountLegallyEstablished := .unknown}
private def noPayment := {month with monthlyPaymentOwedBeforeAnyEndingEvent := .no}
private def futureStart := {month with entitlementBeganAt := 625}
private def settlement : CapitalSettlement := ⟨context,.known 615,.yes,.no,some 560000,.yes⟩
private def noCapitalDemand : CapitalSettlement := {settlement with demand := ⟨.no,none⟩}
private def burdens : CapitalSettlement := {settlement with wouldUnfairlyBurdenThisDebtor := .yes}
private def missingAmount : CapitalSettlement := {settlement with amountCents := none}
private def security : SecurityDemand :=
  ⟨context,.known 615,.yes,.yes,.no,some 420000,.uniformMonthly context 40000 .yes,.no,
    some ⟨context,"Rechtlich bestätigte fallbezogene Sicherungsart P8",.outsideEnumeratedTypesOf232,.yes,.yes⟩⟩
private def larger : SecurityDemand := {security with requestedCents := some 560000}
private def justifiedExcess : SecurityDemand := {larger with greaterSecurityAppropriateInThisExceptionalCase := .yes}
private def justifiedExcessUnknownAnnual : SecurityDemand := {justifiedExcess with annual := .unknown}
private def inconsistentAnnual : SecurityDemand := {security with annual := .uniformMonthly context 60000 .yes}
private def safePayment : SecurityDemand := {security with reasonExistsToAssumeSupportEndangered := .no}
private def harshSecurity : SecurityDemand := {security with providingSecurityWouldUnfairlyBurdenDebtor := .yes}
private def noDangerAssessment : SecurityDemand := {security with reasonExistsToAssumeSupportEndangered := .unknown}
private def unknown232 : SecurityDemand := {security with
  method := some ⟨context,"Rechtlich wirksame konkrete Sicherheit R4",.unknown,.yes,.yes⟩}
private def openGuard (g : Guard) : Bool := !g.established && !g.established false
private def disputed (g : Guard) : Bool := g.gaps.any (·.evidence == .disputed)

set_option maxRecDepth 40000
set_option maxHeartbeats 235000000

theorem monthly_due_form_and_full_amount_follow_only_the_specified_ending_in_that_month :
    (month.qualifies assessed annuitySource).established ∧ month.advanceDate = 590 ∧ firstMonth.advanceDate = 610 ∧
    month.fullMonthAmount death assessed = some 40000 ∧ month.fullMonthAmount newMarriage assessed = some 40000 ∧
    (month.fullMonth otherMonth assessed).established false ∧ (month.fullMonth abroadPartnership assessed).established false ∧
    openGuard (month.fullMonth atFirstMoment assessed) ∧ (month.fullMonth withFirstMomentOrder assessed).established ∧
    (amountUnclear.fullMonth death assessed).established ∧ amountUnclear.fullMonthAmount death assessed = none ∧
    (withoutCalendar.running assessed annuitySource).established ∧ openGuard (withoutCalendar.qualifies assessed advanceSource) ∧
    (noPayment.fullMonth death assessed).established false ∧ disputed (futureStart.qualifies assessed advanceSource) :=
  by decide

theorem capital_settlement_has_a_separate_serious_reason_and_no_unfair_burden :
    (noCapitalDemand.permission withoutCalendar assessed).established ∧ (noCapitalDemand.claim month assessed).established false ∧
    (settlement.claim month assessed).established ∧ (settlement.measured month assessed).established ∧
    (burdens.claim month assessed).established false ∧ (missingAmount.claim month assessed).established ∧
    openGuard (missingAmount.measured month assessed) :=
  by decide

theorem security_can_be_excused_independently_of_amount_and_method :
    (security.owed withoutCalendar assessed).established ∧ (security.owed month assessed).established ∧ (safePayment.excused month assessed).established ∧
    (safePayment.owed month assessed).established false ∧ (harshSecurity.excused month assessed).established ∧
    (harshSecurity.owed month assessed).established false ∧ openGuard (noDangerAssessment.owed month assessed) ∧
    (security.kind month assessed).established ∧ (unknown232.kind month assessed).established :=
  by decide

theorem annual_amount_is_debt_specific_and_exception_can_support_excess :
    (security.annual.calculate month assessed).2 = 480000 ∧
    (security.cap month assessed).established ∧ (larger.cap month assessed).established false ∧
    (justifiedExcess.cap month assessed).established ∧ (justifiedExcessUnknownAnnual.cap month assessed).established ∧
    disputed (inconsistentAnnual.cap month assessed) ∧
    (inconsistentAnnual.cap month assessed).established = false ∧
    ({inconsistentAnnual with greaterSecurityAppropriateInThisExceptionalCase := .yes}.cap month assessed).established ∧
    (inconsistentAnnual.rules month assessed).any (fun row => row.id ==
      "post-divorce-separately-assessed-ordinary-annual-security-reference" && disputed row.guard) :=
  by decide

private def demo (name story : String) (results : List (Branch String)) : PackageCase :=
  ⟨"RENTE-" ++ name,story,results,some 620,[],[]⟩

def cases : List PackageCase := [
  demo "MONATLICHE-RENTE-UND-GANZER-MONAT-BEI-ERLOESCHEN" "Im konkreten Kalendermonat sind 40.000 Cent Geldrente im Voraus geschuldet. Tod oder Wiederheirat im Monat bewahren den vollen Monatsbetrag. Ein Ereignis bei Beginn des Folgemonats und eine ungeklärte Reihenfolge an der ersten Zeitmarke führen zu anderen Befunden."
    (month.rules assessed (some death) ++ month.rules assessed (some newMarriage) ++
      month.rules assessed (some otherMonth) ++ month.rules assessed (some atFirstMoment) ++
      month.rules assessed (some withFirstMomentOrder) ++ withoutCalendar.rules assessed ++ amountUnclear.rules assessed (some death)),
  demo "ABFINDUNG-GRUND-BELASTUNG-UND-HOEHE" "Ein konkret wichtiger Grund und eine nicht unbillig belastende Kapitalabfindung ermöglichen das Begehren statt der Rente. Bei unbilliger Belastung ist die begehrte Kapitalform ausgeschlossen. Eine unbezifferte Höhe kann bei belegtem Anspruchsgrund offenbleiben."
    (noCapitalDemand.rules withoutCalendar assessed ++ settlement.rules month assessed ++ burdens.rules month assessed ++ missingAmount.rules month assessed),
  demo "SICHERHEIT-GEFAEHRDUNG-JAHRESBETRAG-UND-ART" "Bei wirksamem Verlangen, rechtlich begründeter Gefährdung und zumutbarer Belastung ist Sicherheit geschuldet. Zwölf gleich hohe Monatsraten ergeben 480.000 Cent als Regelgrenze. Eine höhere Sicherheit erfordert besondere Umstände. Die konkrete geeignete Sicherungsart kann außerhalb der Aufzählung des § 232 liegen."
    ([security,larger,justifiedExcess,justifiedExcessUnknownAnnual,inconsistentAnnual,safePayment,harshSecurity,noDangerAssessment,unknown232].flatMap
      (·.rules month assessed))]

def package : Package := ⟨"post-divorce-performance","Geldrente, Kapitalabfindung und Sicherheit nach §§ 1585–1585a BGB",cases⟩

end GermanLegalLean.BGB.PostDivorcePerformanceCases
