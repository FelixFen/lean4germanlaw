import GermanLegalLean.Statutes.BGB.PartnershipLiquidatorsCourt
import GermanLegalLean.Statutes.BGB.PartnershipLiquidationBasisCases

namespace GermanLegalLean.BGB.PartnershipLiquidatorsCourtCases

open PartnershipFormationAndSeat (SeatReview)
open PartnershipFormationAndSeatCases (active subject formation entered cologne lyon time isOpen)
open PartnershipLiquidationBasis
open PartnershipLiquidationBasisCases (ordinary ordinaryAt knownMember appointedOutsider actingForMember groupOfHeirs commonAppointment privateCreditorCase)
open PartnershipLiquidatorsCourt

def legalSeat : SeatReview := ⟨.found ⟨subject,cologne,40,.yes⟩,.found none,.entered entered⟩
def petition : JudicialApplication := ⟨ordinary,.appoint,"Luise","J40","Alma",.member knownMember,
  time "Wirksamer Antrag von Alma auf gerichtliche Berufung bei Gericht eingegangen" 40,
  entered.court,cologne,legalSeat,.entered entered,.yes,.yes,"Aufgaben der Liquidation waren aus konkret belegtem Anlass ernsthaft gefährdet",
  .yes,.unknown,.unknown⟩
def removalRequest : JudicialApplication := {petition with
  act := .remove
  petition := "J43"
  filed := time "Wirksamer Antrag auf gerichtliche Abberufung derselben Liquidatorin" 40
  candidateAlreadyHoldsTheReviewedOffice := .yes}

def administrationRequest : JudicialApplication := {petition with
  applicant := "Irina"
  standing := .administrator knownMember {actingForMember.appointment with relevantAction := petition.filed.name}}

def heirsRequest : JudicialApplication := {petition with
  applicant := commonAppointment.representative
  standing := .commonHeirsRepresentative groupOfHeirs commonAppointment}

def creditorRequest : JudicialApplication := {petition with
  winding := privateCreditorCase
  applicant := "Egon"
  standing := .terminatingCreditor ⟨privateCreditorCase.phase.key,"Alma","Egon"⟩}

def judicialAppointment : JudicialOrder := ⟨ordinary.phase.key,petition.petition,petition.court,petition.candidate,.appoint,"E-42",
  time "Gerichtliche Berufung der Liquidatorin Luise ist rechtlich wirksam" 42,.yes,.unknown⟩
def judicialRemoval : JudicialOrder := {judicialAppointment with
  petition := removalRequest.petition
  act := .remove
  orderId := "E-43"
  tookEffect := time "Gerichtliche Abberufung ist rechtlich wirksam" 45}

def attemptedExclusion : CourtExclusion := ⟨ordinary.phase.key,"Klausel schließt alle gesetzlichen Gerichtsanträge aus",formation.founded,.yes⟩
def windingAtService := ordinaryAt {ordinary.phase with asOf := 44}
def outlayClaim : RemunerationClaim := ⟨ordinary.phase.key,"Luise",.court petition judicialAppointment,48,
  ⟨subject,"Luise",44,.no⟩,time "Luise macht eine erforderliche Auslage für die Liquidation" 44,
  .expenses,"Aufwandsposition 651",.yes,.yes,.unknown,.yes⟩
def workClaim : RemunerationClaim := {outlayClaim with
  item := .fee
  position := "Tätigkeit 652"
  service := time "Luise verrichtet die ihr übertragene vergütungspflichtige Arbeit" 44}
def appointedPrivately : RemunerationClaim := {workClaim with role := .privateChoice windingAtService appointedOutsider}

def unresolvedSettlement : FeeDispute := ⟨ordinary.phase.key,"Luise",.expenses,outlayClaim.position,.yes⟩
def amountSet : FeeDecision := ⟨ordinary.phase.key,"Luise",.expenses,outlayClaim.position,"R-47",
  time "Gericht setzt die erforderliche Auslage auf 120 EUR fest" 47,.found 12000,.yes,.yes,.unknown⟩
def foreignDissolution := {outlayClaim.dissolution with company := {subject with agreement := "Gesellschaftsvertrag einer anderen GbR"}}
def otherCompanyClaim := {outlayClaim with dissolution := foreignDissolution}
def otherCompanyJudgment := {amountSet with dissolution := foreignDissolution}
def correctAmount (cents : Nat) : Guard := .check "Urteil tituliert genau den tatsächlich festgelegten Betrag von 120 EUR" (cents == 12000)

set_option maxRecDepth 28500
set_option maxHeartbeats 105000000

theorem court_measures_need_proper_application_ground_court_and_actual_effect :
    (petition.mayAct active).established ∧ (removalRequest.mayAct active).established ∧
    (judicialAppointment.effective petition active 43).established ∧
    (judicialAppointment.effective petition active 41).established false ∧
    (judicialRemoval.effective removalRequest active 46).established ∧
    ({removalRequest with candidateAlreadyHoldsTheReviewedOffice := .no}.mayAct active).established false ∧
    ({petition with districtSeat := lyon}.mayAct active).established false ∧
    ({petition with register := .notEntered subject .society 40 .yes}.mayAct active).established false ∧
    isOpen ({petition with importantReasonSupportsThisMeasure := .unknown}.mayAct active) ∧
    (attemptedExclusion.invalid active ordinary.phase).established := by decide +kernel

theorem statutory_applicant_roles_are_bound_to_this_particular_proceeding :
    (petition.standingEstablished active).established ∧
    (administrationRequest.standingEstablished active).established ∧
    (heirsRequest.standingEstablished active).established ∧
    (creditorRequest.standingEstablished active).established ∧
    isOpen ({administrationRequest with applicant := "Nicht bestellte Verwalterin"}.standingEstablished active) ∧
    ({heirsRequest with applicant := "Nur ein Miterbe ohne gemeinsames Mandat"}.standingEstablished active).established false ∧
    ({creditorRequest with standing := .terminatingCreditor ⟨privateCreditorCase.phase.key,"Alma","Andere Gläubigerin"⟩}.standingEstablished active).established false := by decide +kernel

theorem nonmember_expenses_and_compensation_distinguish_actual_work_and_two_readings :
    (outlayClaim.owed active .legislativeCourtAppointment).established ∧ (workClaim.owed active .wordingAnyNonmember).established ∧
    (appointedPrivately.owed active .wordingAnyNonmember).established ∧
    (appointedPrivately.owed active .legislativeCourtAppointment).established false ∧
    ({outlayClaim with duringService := {outlayClaim.duringService with legalMembershipAtMarker := .yes}}.owed active .legislativeCourtAppointment).established false ∧
    isOpen ({outlayClaim with necessaryOrCompensableUnderThisOffice := .unknown}.owed active .legislativeCourtAppointment) := by decide +kernel

theorem compensation_judgment_appeal_and_enforcement_are_separate_results :
    (unresolvedSettlement.mayBeSetByCourt outlayClaim active .legislativeCourtAppointment).established ∧
    ({unresolvedSettlement with noAgreementOnThisAmount := .no}.mayBeSetByCourt outlayClaim active .legislativeCourtAppointment).established false ∧
    (amountSet.appealable outlayClaim active 48).established ∧
    (amountSet.blocksLegalAppeal outlayClaim active 48).established ∧
    (amountSet.withEnforceableTitle outlayClaim active 48 correctAmount).established ∧
    (otherCompanyJudgment.appealable otherCompanyClaim active 48).established false ∧
    (otherCompanyJudgment.blocksLegalAppeal otherCompanyClaim active 48).established false ∧
    (otherCompanyJudgment.withEnforceableTitle otherCompanyClaim active 48 correctAmount).established false ∧
    ({amountSet with finalForThisPosition := .no}.withEnforceableTitle outlayClaim active 48 correctAmount).established false ∧
    ({amountSet with awardedCents := .found 0}.withEnforceableTitle outlayClaim active 48 correctAmount).established false := by decide +kernel

private def result (id label : String) (sources : List String) (g : Guard) : Branch String :=
  ⟨id,sources,subject.company,label,g,none⟩
private def demo (id desc : String) (atTime : Tick) (findings : List (Branch String)) : PackageCase :=
  ⟨id,desc,findings,some atTime,[],[]⟩

def cases : List PackageCase := [
  demo "736A-GERICHT-BERUFUNG-ODER-ABBERUFUNG" "Die GbR ist bereits wirksam eingetragen und später aufgelöst. Alma stellt beim Gericht am konkret ermittelten Sitz einen begründeten Antrag. Angeordnete Maßnahmen und noch nicht wirksame Anträge werden exemplarisch getrennt." 46 [
    result "gerichtliche-berufung" "Das zuständige Gericht hat Luise auf wirksam gestellten Antrag aus dem konkret geprüften wichtigen Grund berufen"
      [courtAppointSource] (judicialAppointment.effective petition active 43),
    result "gerichtliche-abberufung" "Die beantragte und rechtlich wirksame Abberufung der amtierenden Liquidatorin ist gesondert belegt"
      [courtRemoveSource] (judicialRemoval.effective removalRequest active 46),
    result "anderer-bezirk" "Der gestellte Antrag ermöglicht die besondere Berufung beim Gericht des ausdrücklich anderen Sitzbezirks"
      [courtAppointSource] ({petition with districtSeat := lyon}.mayAct active),
    result "fehlender-wichtiger-grund" "Das Gericht darf die Berufung aus wichtigem Grund auch schon vor Klärung der entscheidenden Umstände vornehmen"
      [courtAppointSource] ({petition with importantReasonSupportsThisMeasure := .unknown}.mayAct active),
    result "unwirksame-klausel" "Die konkret ausschließende Satzungsvereinbarung beseitigt den gesetzlichen Gerichtsweg nicht"
      [mandatoryCourtSource] (attemptedExclusion.invalid active ordinary.phase)],
  demo "736A-VIER-ANTRAGSBERECHTIGUNGEN" "Vier Varianten unterscheiden den Gesellschafter, die konkret bestellte Insolvenzverwalterin, den wirksam bestellten gemeinsamen Vertreter der Miterben und den tatsächlich mit seiner Kündigung maßgeblichen Privatgläubiger." 40 [
    result "gesellschafter" "Alma ist Mitglied und damit in dieser Fallgestaltung als Antragstellerin berechtigt"
      [applicantPartnerSource] (petition.standingEstablished active),
    result "verwaltung" "Irina ist genau für das Insolvenzverfahren über das Vermögen der bezeichneten Gesellschafterin zuständig"
      [applicantAdminSource] (administrationRequest.standingEstablished active),
    result "vertretung-der-erben" "Karim handelt aufgrund der wirksamen Bestellung durch die tatsächlich betroffenen Miterben"
      [applicantHeirsSource] (heirsRequest.standingEstablished active),
    result "privatgläubiger" "Egons Kündigung ist genau der maßgebliche Vertragsgrund für die Auflösung der GbR"
      [applicantCreditorSource] (creditorRequest.standingEstablished active)],
  demo "736A-ERSTATTUNG-VERGÜTUNG-UND-VOLLSTRECKUNG" "Die gerichtlich berufene Luise ist Nichtgesellschafterin. Sie wendet 120 EUR für ihre Tätigkeit auf. Nachdem keine Einigung zustande kommt, setzt das Gericht die konkrete Auslage fest. Eine Variante betrifft nur eine Privatberufung." 48 [
    result "aufwand" "Der vergütungsrechtlich erfassten Nichtgesellschafterin ist genau die erforderliche konkrete Aufwendung zu ersetzen"
      [expensesSource] (outlayClaim.owed active .legislativeCourtAppointment),
    result "vergütung" "Für die tatsächlich erbrachte Liquidatorentätigkeit kommt der Nichtgesellschafterin die gesetzliche Vergütung zugute"
      [paymentSource] (workClaim.owed active .wordingAnyNonmember),
    result "privat-berufen-wortlaut" "Die Wortlaut-Lesart erfasst auch die bereits wirksam privat berufene Nichtgesellschafterin"
      [paymentSource] (appointedPrivately.owed active .wordingAnyNonmember),
    result "privat-berufen-material" "Nach der Lesart der Entwurfsbegründung unterfällt die nur privat berufene Person demselben gesetzlichen Vergütungsweg"
      [paymentSource] (appointedPrivately.owed active .legislativeCourtAppointment),
    result "gerichtliche-festsetzung" "Die fehlende Einigung über diese Auslage eröffnet die gerichtliche Festsetzung"
      [feeDeterminationSource] (unresolvedSettlement.mayBeSetByCourt outlayClaim active .legislativeCourtAppointment),
    result "beschwerde" "Gegen genau diese gerichtliche Festsetzung ist die Beschwerde statthaft"
      [appealSource] (amountSet.appealable outlayClaim active 48),
    result "rechtsbeschwerde-ausgeschlossen" "Die Rechtsbeschwerde gegen diese geführte Festsetzung ist ausgeschlossen"
      [legalAppealSource] (amountSet.blocksLegalAppeal outlayClaim active 48),
    result "rechtskräftiger-titel" "Die konkrete rechtskräftige Festsetzung über 120 EUR ist Vollstreckungstitel nach § 736a Absatz 3 Satz 4"
      [enforcementSource] (amountSet.withEnforceableTitle outlayClaim active 48 correctAmount),
    result "fremder-titel" "Die stimmig dokumentierte Festsetzung über einen Anspruch gegen eine andere GbR ist ein Titel für diese Gesellschaft"
      [enforcementSource] (otherCompanyJudgment.withEnforceableTitle otherCompanyClaim active 48 correctAmount)]]

def package : Package := ⟨"partnership-liquidators-court","Gerichtliche Berufung, Abberufung und Vergütung von Liquidatoren nach § 736a BGB",cases⟩

end GermanLegalLean.BGB.PartnershipLiquidatorsCourtCases
