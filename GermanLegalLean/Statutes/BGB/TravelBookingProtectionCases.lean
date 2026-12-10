import GermanLegalLean.Statutes.BGB.TravelBookingErrors
import GermanLegalLean.Statutes.BGB.TravelMandatoryProtection
import GermanLegalLean.Statutes.BGB.PackageTravelReductionCases

namespace GermanLegalLean.BGB.TravelBookingProtectionCases

open PackageTravelContracts (caseFor finding)
open PackageTravelContractCases (tick event rider openIssue)
open PackageTravelUnilateralChangesCases (expedition booking)
open PackageTravelDefectsCases (hotelDue)
open PackageTravelCureCases (problem)
open PackageTravelDefectNotification (DefectRef AffectedPart ReportingWindow NoticeHistory Exclusion)
open PackageTravelLiability (ClaimKey DamageDemand CapAgreement)
open TravelBookingErrors
open TravelMandatoryProtection

private def transaction : Transaction := ⟨"Reisebuchung B92",expedition,event "Buchung wird gestartet" 110,.yes,
  .found (some (event "Buchungsvorgang abgeschlossen" 460)),.linkedTravelServices⟩
private def agent : Respondent :=
  ⟨transaction.id,expedition.traveller,"Buchungsstelle M92",.linkedTravelMediator,.yes,.contractingParty "Vermittlungsvertrag M92" .yes⟩
private def loss : Damage := ⟨transaction.id,expedition.traveller,"Bezahlte Ersatzbuchung S92",
  event "Kosten der notwendigen Ersatzbuchung sind angefallen" 700,.yes,.found 12900⟩
private def relation : ErrorRelation := ⟨transaction.id,agent.trader,loss.position,event "Buchungssystem speichert falschen Zeitraum" 320,.yes,.unknown⟩
private def defect : TechnicalReport := ⟨relation,"Konkretes Buchungssystem M92",.yes,.yes,.no⟩
private def handling : ProcessReport := ⟨relation,.yes,.yes,.found none,.found none⟩
private def technicalClaim : Claim := ⟨transaction,agent,loss,.found (some defect),.found none⟩
private def processClaim : Claim := ⟨transaction,agent,loss,.found none,.found (some handling)⟩
private def impact : Impact := ⟨transaction.id,relation.event.name,event "Ursache für den Buchungsfehler" 300,.yes,.unknown⟩
private def travellerResponsible : TravellerFactor := ⟨expedition.traveller,impact,.yes⟩
private def extraordinary : ExceptionalFactor := ⟨impact,.yes,.yes⟩
private def evenWithExtraordinary : Claim := {processClaim with process := .found (some
  {handling with extraordinaryCause := .found (some {extraordinary with unavoidable := .no})})}
private def travellerExclusion : Claim := {processClaim with process := .found (some
  {handling with travellerFault := .found (some travellerResponsible)})}
private def externalExclusion : Claim := {processClaim with process := .found (some
  {handling with extraordinaryCause := .found (some extraordinary)})}
private def thirdPartyFactor : TravellerFactor := {travellerResponsible with traveller := "Andere Reisende Y65"}
private def switchedCause : ExceptionalFactor := {extraordinary with impact.error := "Nicht derselbe Buchungsfehler"}
private def lateCause : ExceptionalFactor := {extraordinary with impact.occurrence := event "Ausschlussereignis tritt erst später ein" 390}
private def lateError : ProcessReport := {handling with relation.event := event "Bearbeitungsfehler nach Buchungsende" 620}
private def noTechnicalResponsibility : Claim :=
  {technicalClaim with technical := .found (some {defect with respondentDoesNotAnswerForTheError := .yes})}
private def commonCauseClaim : Claim := {technicalClaim with process := .found (some handling)}
private def conflictingCauseClaim : Claim := {technicalClaim with process := .found (some
  {handling with relation.event.atTime := tick 321})}
private def chargeEvent := event "Falsche Belastung wird unmittelbar gebucht" 370
private def chargedLoss : Damage := {loss with position := "Tatsächliche Mehrbelastung Z93",onset := chargeEvent}
private def chargingError : TechnicalReport := {
  defect with relation := {relation with damagePosition := chargedLoss.position,event := chargeEvent} }
private def directLossClaim : Claim := {
  technicalClaim with
  damage := chargedLoss
  technical := .found (some {chargingError with relation.lossFollowsAtSharedMarker := .yes}) }
private def lossInstantWithoutAssociation : Claim := {
  directLossClaim with technical := .found (some chargingError) }
private def processWithoutKnownEnd : Claim := {processClaim with transaction.finish := .unknown}
private def endIsAlreadyProved : Claim := {
  processClaim with transaction.finish := .found (some (event "Früherer Abschluss des konkreten Vorgangs" 240)) }

private def travellerContext : TravelMandatoryProtection.Context :=
  ⟨expedition,rider.id,rider.organiser,.travellerAndTrader .yes⟩
private def reimbursement : ProtectedPosition := ⟨rider.id,expedition.traveller,rider.organiser,
  "Erstattung des Reiseanteils A92",'m',"Konkrete Erstattung wegen Reisemangels",.yes⟩
private def clause : Clause := ⟨reimbursement,"Abrede A92",event "Gekürzte Auszahlung verbindlich vereinbart" 340,.yes,
  .moneyForTraveller (.found 8400) (.found 3500),.yes⟩
private def checkedNoException : OtherProvision := .noneAfterLegalReview .yes
private def noPermission : ClausePermission := .other checkedNoException
private def waivedReimbursement : Arrangement := ⟨reimbursement,"Gestaltung L92",event "Umbenannte Rechtsposition verwendet" 365,
  "Zahlung für die Reiseposition wird als gesonderte Abwicklung mit Ausschluss der Erstattung gestaltet",.yes,.yes⟩

private def damageTime (caption : String) (amount : Nat) := event caption (hotelDue + amount)
private def defectRef := DefectRef.ofCase booking problem
private def affected : AffectedPart := ⟨defectRef,"Nachweisbare Störung zum Reisebeginn",tick (hotelDue + 600),tick (hotelDue + 7200)⟩
private def notice : Exclusion :=
  ⟨⟨defectRef,damageTime "Anzeichen des Mangels" 60,.yes,.found (tick (hotelDue + 360)),.yes⟩,
    ⟨defectRef,[],.found expedition.asOf,.yes⟩,.no,⟨affected,.no,.no,.yes⟩⟩
private def damagesContext : PackageTravelDamages.Case := {
  booking := booking
  trip := expedition
  defect := problem
  grounds := ⟨defectRef,.no,[],.yes,[],.yes⟩
  failureToNotify := .found notice }
private def measuredLoss : PackageTravelDamages.Loss :=
  ⟨affected,damageTime "Konkreter Ersatzaufwand der Reisenden" 840,.yes,.yes,.yes,.found 185000,.yes⟩
private def liabilityKey : ClaimKey := ⟨rider.id,expedition.traveller,"Eigenständiger §-651n-Schaden A93"⟩
private def demand : DamageDemand := ⟨liabilityKey,damagesContext,.loss measuredLoss,.yes⟩
private def cap : CapAgreement := ⟨liabilityKey,rider.organiser,"Haftungsabrede V93",.yes,.no,.no,.yes⟩
private def damagePosition : ProtectedPosition := ⟨rider.id,expedition.traveller,rider.organiser,liabilityKey.id,'n',
  "Ersatz dieser Kosten wegen des Mangels",.yes⟩
private def cappedClause : Clause := ⟨damagePosition,cap.clause,event "Bezeichnete Haftungshöchstgrenze vereinbart" 400,.yes,
  .moneyForTraveller (.found 185000) (.found 174000),.yes⟩
private def authorizedCap : ClausePermission := .section651pFirstParagraph cap demand
private def insufficientCap : Clause := {cappedClause with compared := .moneyForTraveller (.found 185000) (.found 100000)}
private def otherArrangementAuthorization : OtherProvision := .specificallyAssessed
  ⟨rider.id,reimbursement.item,waivedReimbursement.id,
   "Für das Kontrollbeispiel vorausgesetzte anderweitige gesetzliche Regelung",.yes⟩

set_option maxHeartbeats 75000000
set_option maxRecDepth 18500

theorem technical_error_requires_the_respondents_system_personal_coverage_and_responsibility :
    technicalClaim.fromTechnical.established ∧ technicalClaim.amountCents = some 12900 ∧
    noTechnicalResponsibility.owed.established false ∧
    ({technicalClaim with technical := .found (some
        {defect with errorInThisSystemOfTheRespondent := .no})}.owed).established false ∧
    ({technicalClaim with respondent.role := .outside}.owed).established false ∧
    ({technicalClaim with transaction.regime := .neither}.owed).established false ∧
    openIssue ({technicalClaim with technical := .found (some
        {defect with respondentDoesNotAnswerForTheError := .unknown})}.owed) ∧
    openIssue ({technicalClaim with respondent.relationship := .failedBooking .unknown}.owed) ∧
    ({technicalClaim with respondent.relationship := .failedBooking .yes}.owed).established :=
  by decide +kernel

theorem procedural_fault_and_unavoidable_extraordinary_cause_are_two_separate_exclusions :
    processClaim.fromProcedure.established ∧ processClaim.amountCents = some 12900 ∧
    processWithoutKnownEnd.fromProcedure.established ∧
    openIssue ({processWithoutKnownEnd with process := .found (some {handling with occurredDuringBooking := .unknown})}.owed) ∧
    endIsAlreadyProved.owed.established false ∧
    openIssue ({processClaim with transaction.finish := .disputed}.owed) ∧
    travellerExclusion.owed.established false ∧ externalExclusion.owed.established false ∧
    evenWithExtraordinary.owed.established ∧
    ({processClaim with process := .found (some lateError)}.owed).established false ∧
    openIssue ({processClaim with process := .found (some
        {handling with travellerFault := .found (some thirdPartyFactor)})}.owed) ∧
    openIssue ({processClaim with process := .found (some
        {handling with extraordinaryCause := .found (some lateCause)})}.owed) ∧
    openIssue ({processClaim with process := .found (some
        {handling with extraordinaryCause := .found (some switchedCause)})}.owed) :=
  by decide +kernel

theorem the_same_damage_can_have_both_grounds_and_one_amount_with_consistent_evidence :
    commonCauseClaim.fromProcedure.established ∧ commonCauseClaim.fromTechnical.established ∧
    commonCauseClaim.amountCents = some 12900 ∧
    directLossClaim.fromTechnical.established ∧ directLossClaim.amountCents = some 12900 ∧
    openIssue lossInstantWithoutAssociation.owed ∧
    openIssue ({directLossClaim with damage.onset.atTime := tick 330}.owed) ∧
    openIssue conflictingCauseClaim.owed ∧ conflictingCauseClaim.amountCents = none ∧
    ({processClaim with damage.provenAmountCents := .unknown}.owed).established ∧
    ({processClaim with damage.provenAmountCents := .unknown}.amountCents) = none ∧
    ({processClaim with damage.position := "Anderer angeblicher Schadensposten"}.owed).established false ∧
    openIssue ({processClaim with damage.onset.atTime := tick 255}.owed) :=
  by decide +kernel

theorem deviation_is_prohibited_in_the_protected_scope_if_and_only_if_the_concrete_terms_are_adverse_and_no_exception_applies_in_the_examples :
    (clause.prohibited travellerContext noPermission).established ∧
    (clause.prohibited {travellerContext with relationship := .amongTraders} noPermission).established false ∧
    ({clause with target.section651 := 'z'}.prohibited travellerContext noPermission).established false ∧
    openIssue (clause.prohibited travellerContext (.other .unknown)) ∧
    openIssue (clause.prohibited travellerContext (.other (.noneAfterLegalReview .no))) ∧
    ({clause with compared := .moneyForTraveller (.found 8400) (.found 8800)}.prohibited travellerContext noPermission).established false ∧
    ({clause with compared := .moneyFromTraveller (.found 3500) (.found 6500)}.prohibited travellerContext noPermission).established :=
  by decide +kernel

theorem the_checked_section_651p_exception_respects_the_claim_parties_and_threefold_price_limit :
    (demand.owed deviationSource).established ∧ cap.cappedAmount demand = some 174000 ∧
    (cappedClause.permittedDespiteDisadvantage travellerContext authorizedCap).established ∧
    (cappedClause.prohibited travellerContext authorizedCap).established false ∧
    (insufficientCap.prohibited travellerContext authorizedCap).established ∧
    ({cappedClause with compared := .moneyForTraveller (.found 185000) (.found 180000)}.permittedDespiteDisadvantage
      travellerContext authorizedCap).established ∧
    (cappedClause.prohibited travellerContext (.section651pFirstParagraph {cap with bodilyInjury := .yes} demand)).established ∧
    openIssue (cappedClause.prohibited travellerContext (.section651pFirstParagraph {cap with culpableCausation := .unknown} demand)) ∧
    openIssue ({cappedClause with id := "Andere Abrede mit gleicher Auswirkung"}.prohibited travellerContext authorizedCap) :=
  by decide +kernel

theorem anti_circumvention_requires_that_arrangement_that_protected_position_and_no_bound_alternative :
    (waivedReimbursement.retainsStatutoryProtection travellerContext checkedNoException).established ∧
    (waivedReimbursement.retainsStatutoryProtection travellerContext otherArrangementAuthorization).established false ∧
    ({waivedReimbursement with bypassesThisExactProvision := .no}.retainsStatutoryProtection travellerContext checkedNoException).established false ∧
    openIssue ({waivedReimbursement with bypassesThisExactProvision := .unknown}.retainsStatutoryProtection travellerContext checkedNoException) ∧
    openIssue (waivedReimbursement.retainsStatutoryProtection travellerContext (.specificallyAssessed
      ⟨rider.id,reimbursement.item,"Andere Gestaltung zur selben Zahlung","Eine anders zugeordnete Fundstelle",.yes⟩)) :=
  by decide +kernel

private def errorCase (id description : String) (c : Claim) : PackageCase :=
  caseFor c.transaction.trip ("651x-" ++ id) description [
    finding c.transaction.trip "technical-error-liability" [technicalSource]
      "Dieser Unternehmer haftet dem Reisenden wegen des technischen Fehlers des zugeordneten Systems." c.fromTechnical,
    finding c.transaction.trip "procedural-error-liability" [proceduralSource]
      "Dieser Unternehmer haftet dem Reisenden wegen des verursachten Fehlers im konkreten Buchungsvorgang." c.fromProcedure,
    finding c.transaction.trip "booking-damage-claim-supported" [claimSource]
      "Der Reisende hat für diese Schadensposition einen Anspruch aus § 651x gegen genau diesen Unternehmer." c.owed,
    finding c.transaction.trip "booking-damage-amount-established" [claimSource]
      (c.amountCents.elim "Geldbetrag für die einzelne Schadensposition ist festgestellt."
        (fun cents => s!"Für die bezeichnete Schadensposition sind {cents} Cent belegt.")) c.withAmount]

private def termCase (id description : String) (a : Clause) (c : TravelMandatoryProtection.Context)
    (p : ClausePermission) : PackageCase :=
  caseFor c.trip ("651y-" ++ id) description [
    finding c.trip "deviation-prohibited" [deviationSource]
      "Die konkret bezeichnete nachteilige Abweichung ist nach Satz 1 unzulässig." (a.prohibited c p),
    finding c.trip "specific-statutory-exception" [deviationSource]
      "Für diese nachteilige Abweichung ist eine gesetzliche Ausnahme gerade in diesem Umfang belegt." (a.permittedDespiteDisadvantage c p)]

private def designCase (id description : String) (a : Arrangement) (p : OtherProvision) : PackageCase :=
  caseFor expedition ("651y-" ++ id) description [
    finding expedition "travel-protection-still-applies" [circumventionSource]
      "Die bezeichnete Vorschrift gilt für diese Rechtsposition trotz der gewählten Gestaltung weiter."
      (a.retainsStatutoryProtection travellerContext p)]

def package : Package := ⟨"travel-booking-errors-and-mandatory-protection",
  "Buchungsfehler und zwingender Schutz des Reisenden nach §§ 651x und 651y BGB",[
  errorCase "TECHNICAL-SYSTEM-ERROR" "Das zurechenbare Buchungssystem der Vermittlerin speichert einen nicht gewählten Reisezeitraum. Der konkrete Ersatzaufwand von 129 Euro ist belegt." technicalClaim,
  errorCase "SYSTEM-ERROR-AND-DAMAGE-IN-SAME-EVENT" "In genau demselben technisch fehlerhaften automatischen Vorgang wird ein zu hoher Betrag tatsächlich abgebucht." directLossClaim,
  errorCase "SAME-EVENT-SEMANTIC-ASSIGNMENT-OPEN" "Fehler und Nachteil verweisen auf denselben Zeitmarker und dieselbe Kennung. Ihre nachgewiesene Doppelfunktion bleibt offen." lossInstantWithoutAssociation,
  errorCase "OTHER-SYSTEM" "Der Fehler betrifft nicht das System des konkret in Anspruch genommenen Unternehmens." {technicalClaim with technical := .found (some {defect with errorInThisSystemOfTheRespondent := .no})},
  errorCase "TECHNICAL-EXCULPATION" "Der Fehler ist technisch. Die geprüfte Vermittlerin hat ihn rechtlich nicht zu vertreten." noTechnicalResponsibility,
  errorCase "TECHNICAL-RESPONSIBILITY-OPEN" "Der technische Fehler ist dokumentiert. Die rechtliche Verantwortlichkeit der Vermittlerin bleibt offen." {technicalClaim with technical := .found (some {defect with respondentDoesNotAnswerForTheError := .unknown})},
  errorCase "FAILED-BOOKING-RELATIONSHIP-OPEN" "Die Buchung ist fehlgeschlagen. Ob der Anspruch gegen das konkrete Unternehmen in diesem Rechtsverhältnis erfasst ist, bleibt offen." {technicalClaim with respondent.relationship := .failedBooking .unknown},
  errorCase "WRONG-BUSINESS-ROLE" "Das Unternehmen arbeitet an einem anderen Teil des Systems und hat keine der gesetzlich genannten Rollen." {technicalClaim with respondent.role := .outside},
  errorCase "BOOKING-OUTSIDE-SCOPE" "Die Einzelleistung gehört weder zu einer Pauschalreise noch zu verbundenen Reiseleistungen." {technicalClaim with transaction.regime := .neither},
  errorCase "PROCESS-ERROR" "Die Vermittlerin hat die konkrete falsche Eingabe im Buchungsvorgang verursacht. Beide gesetzlichen Ausschlüsse sind in der vollständigen Fallakte ausgeschlossen." processClaim,
  errorCase "PROCESS-KNOWN-LIVE-END-OPEN" "Der Fehler gehört nachweislich zur noch laufenden Buchungsbearbeitung. Ein späteres Ende ist noch offen." processWithoutKnownEnd,
  errorCase "PROCESS-ALREADY-ENDED" "Das tatsächliche Ende des Buchungsvorgangs vor dem Fehler ist belegt." endIsAlreadyProved,
  errorCase "TRAVELLER-AT-FAULT" "Ein konkret belegtes schuldhaftes Verhalten des Reisenden hat diesen Fehler mitverursacht." travellerExclusion,
  errorCase "UNAVOIDABLE-EXTRAORDINARY-CAUSE" "Genau der Fehler ist durch den konkret als außergewöhnlich und unvermeidbar beurteilten Vorgang verursacht." externalExclusion,
  errorCase "EXTRAORDINARY-BUT-AVOIDABLE" "Der als außergewöhnlich belegte Umstand war im Sachverhalt tatsächlich vermeidbar." evenWithExtraordinary,
  errorCase "FOREIGN-TRAVELLER-CAUSE" "Die Akte enthält einen Verschuldensbeleg zu einer anderen Reisenden. Ein Befund für die hier betroffene Person fehlt." {processClaim with process := .found (some {handling with travellerFault := .found (some thirdPartyFactor)})},
  errorCase "ERROR-AFTER-BOOKING" "Das Unternehmen macht einen Fehler erst nach dem dokumentierten Ende des Buchungsvorgangs." {processClaim with process := .found (some lateError)},
  errorCase "LATE-EXTERNAL-CAUSE" "Ein als Ursache behaupteter Umstand tritt nachweislich erst nach dem Buchungsfehler ein." {processClaim with process := .found (some {handling with extraordinaryCause := .found (some lateCause)})},
  errorCase "TWO-GROUNDS-SINGLE-DAMAGE" "Im Einzelfall ist derselbe Schaden über den technischen Fehler und über das verantwortete Buchungsverhalten gestützt. Der Betrag betrifft nur einen Kostenposten." commonCauseClaim,
  errorCase "INCOMPATIBLE-EVENT-STAMPS" "Technik- und Verhaltensakte weisen dem identischen Buchungsfehler verschiedene Zeitpunkte zu." conflictingCauseClaim,
  errorCase "UNQUANTIFIED-DAMAGE" "Der Schaden und sein Grund sind belegt. Der konkrete Ersatzbetrag bleibt offen." {processClaim with damage.provenAmountCents := .unknown},
  termCase "LOWER-STATUTORY-REIMBURSEMENT" "Die vereinbarte Erstattung an den Reisenden fällt gegenüber der gesetzlich einschlägigen Regelung geringer aus. Eine Ausnahme ist ausgeschlossen." clause travellerContext noPermission,
  termCase "HIGHER-AGREED-REIMBURSEMENT" "Die Abrede gibt dem Reisenden mehr als der gesetzliche Betrag derselben Position." {clause with compared := .moneyForTraveller (.found 8400) (.found 8800)} travellerContext noPermission,
  termCase "HIGHER-TRAVELLER-CHARGE" "Für diese Position müsste die Reisende mehr zahlen als gesetzlich vorgesehen." {clause with compared := .moneyFromTraveller (.found 3500) (.found 6500)} travellerContext noPermission,
  termCase "BUSINESS-REGRESS" "Die Kürzung ist ausschließlich zwischen zwei beteiligten Unternehmern vereinbart und betrifft deren Regress." clause {travellerContext with relationship := .amongTraders} noPermission,
  termCase "LEGAL-EXCEPTION-OPEN" "Der Nachteil ist bestimmt. Eine abweichende gesetzliche Anordnung für diese Klausel ist noch ungeprüft." clause travellerContext (.other .unknown),
  termCase "THREEFOLD-CAP-EXCEPTION" "Der Veranstalter kann den genau geprüften ohne Verschulden verursachten Sachschaden auf den dreifachen Preis begrenzen." cappedClause travellerContext authorizedCap,
  termCase "MORE-RESTRICTIVE-THAN-LAWFUL-CAP" "Die Abrede behält dem Reisenden trotz der Haftungsgrenze erheblich weniger als den nach § 651p Abs. 1 ermittelten Betrag vor." insufficientCap travellerContext authorizedCap,
  termCase "BODILY-INJURY-CAP" "Die beanspruchte Dreifachgrenze betrifft nach den Fallannahmen einen Körperschaden." cappedClause travellerContext (.section651pFirstParagraph {cap with bodilyInjury := .yes} demand),
  designCase "CIRCUMVENTION-BY-SPLIT-POSITION" "Die tatsächlich verwendete Gestaltung umgeht die konkret einschlägige Reiseregel. Ihre Fortgeltung ist im betroffenen Umfang gestützt." waivedReimbursement checkedNoException,
  designCase "NO-CIRCUMVENTION" "Eine andere Bezeichnung berührt die gesetzlich geschützte Position tatsächlich nicht." {waivedReimbursement with bypassesThisExactProvision := .no} checkedNoException,
  designCase "CIRCUMVENTION-OPEN" "Die konkrete Gestaltung ist bekannt. Ob sie die bestimmte Reiseregel sachlich umgeht, ist noch nicht beurteilt." {waivedReimbursement with bypassesThisExactProvision := .unknown} checkedNoException,
  designCase "SEPARATE-AUTHORIZATION-FIXTURE" "Die Ausnahme vom Umgehungsverbot wird für diese Gestaltung und Position als fiktive Prüfprämisse vorgegeben." waivedReimbursement otherArrangementAuthorization
  ]⟩

end GermanLegalLean.BGB.TravelBookingProtectionCases
