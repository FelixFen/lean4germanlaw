import GermanLegalLean.Statutes.BGB.PackageTravelSecurityEnforcement
import GermanLegalLean.Statutes.BGB.PackageTravelUnilateralChangesCases

namespace GermanLegalLean.BGB.PackageTravelInsolvencyCases

open Std.Internal (mkRat)
open PackageTravelContracts (caseFor finding)
open PackageTravelContractCases (tick event rider standard limits openIssue)
open PackageTravelUnilateralChangesCases (day expedition booking)
open PackageTravelInsolvency
open PackageTravelSecurityEnforcement
open AvoidanceGrounds (Moment)

private def current : PackageTravelInsolvency.Context := ⟨booking,expedition,.unknown⟩
private def exposure : Exposure := ⟨rider.id,.yes⟩
private def coveringReturn : ReturnProtection := ⟨rider.id,expedition.traveller,"Ursprünglich gebuchte Beförderung",.yes⟩
private def onset := 36 * day
private def insolvency : Insolvency := ⟨rider.id,rider.organiser,event "Festgestellte Insolvenz I1" onset,.unableToPay,.yes⟩
private def price : PaidPrice := ⟨rider.id,expedition.traveller,"Betroffener Preisanteil H9",event "Reiseentgelt gezahlt" 580,.found 11000,.yes⟩
private def serviceLost : LostService :=
  ⟨rider.id,price.portion,"In der Insolvenz ausgefallener Aufenthalt",event "Leistung ist ausgefallen" (onset + 340),.yes⟩
private def cancellationBeforeInsolvency : LostService := {serviceLost with
  failure := event "Reise mangels Teilnehmerzahl vor der Insolvenz rechtmäßig abgesagt" (onset - 200)}
private def additionalPayment : ProviderPayment := ⟨rider.id,price.portion,"Vor Ort erbrachte Beherbergung","Hotelier H9",expedition.traveller,
  event "Unterkunft wurde überlassen" (onset - 300),event "Unbezahlter Hotelier fordert die Reisende auf" (onset + 200),
  event "Reisende bezahlt die bezeichnete Aufforderung" (onset + 330),.unknown,.yes,.yes,.yes,.found 8040⟩
private def renderedOnlyAfterPayment : ProviderPayment := {additionalPayment with
  renderedService := event "Noch nicht erbrachte Leistung" (onset + 500)}
private def refundFromLoss : Refund := ⟨"Erstattung ausgefallene Leistung R95",price,.failedService serviceLost,.found 11000,.yes⟩
private def refundAfterPriorCancellation : Refund := {refundFromLoss with basis := .failedService cancellationBeforeInsolvency}
private def refundFromPayment : Refund :=
  ⟨"Erstattung Zahlung an Leistungserbringer R96",price,.compliedWithProvider additionalPayment,.found 8040,.yes⟩
private def priorTurnover : Turnover := ⟨rider.organiser,event "Ende des vorangegangenen Geschäftsjahrs" 0,
  .found (tick 1),.found (tick (300 * day)),.found (threeMillionEuroCents - 1),.yes,.yes⟩
private def fund : ProtectionAgreement := ⟨rider.id,rider.organiser,"Befugter Reisesicherungsfonds","Absicherung A7",
  .fund .yes,event "Absicherung tritt in Kraft" 120,.found none,.unknown,.yes,.yes⟩
private def insurer : ProtectionAgreement := {fund with provider := "Befugte Versicherung",providerKind := .insurance .yes}
private def bankPromise : ProtectionAgreement := {fund with provider := "Befugte Bank",providerKind := .bank .yes}
private def ownRisk : RiskResponsibility := ⟨rider.id,insurer.provider,insurer.id,insolvency.event.name,.yes⟩
private def demand : RefundDemand := ⟨rider.id,refundFromLoss.id,expedition.traveller,insurer.provider,
  event "Erstattung trifft als Verlangen beim Absicherer ein" (onset + 840),.yes,.yes,.unknown,.unknown⟩
private def cap : PrivateCap := ⟨rider.id,insurer.id,insurer.provider,insolvency.event.name,
  "Vereinbarung über eine Million Euro pro genau dieser Insolvenz",.yes,priorTurnover,.yes,
  .found insolvency.event.atTime,priorTurnover⟩
private def distribution : Distribution := ⟨rider.id,insolvency.event.name,insurer.id,refundFromLoss.id,.found 200_000_000,.yes⟩
private def named : NamedUnderwriter := ⟨rider.id,insurer.provider,insurer.id,rider.concluded.name,.yes⟩
private def need : ProtectionNeed := .paidPrice exposure
private def direct : DirectClaim := ⟨rider.id,insurer.id,insurer.provider,expedition.traveller,"Unmittelbarer Anspruch D5",.yes,.yes⟩
private def covered : Certificate := {
  contract := rider.id
  right := direct.id
  protection := insurer.id
  underwriter := insurer.provider
  issuer := insurer.provider
  issued := event "Sicherungsschein erstellt" 200
  sent := event "Sicherungsschein richtig übermittelt" 220
  recipient := expedition.traveller
  transmitsThisCertificateInTextForm := .yes
  correctlyCompletedInComplianceWithAnnex18 := .yes
  canBeDistinguishedFromOtherText := .yes
  attachment := .electronicallyLinked "Konkrete elektronische Bestätigung R4"
  attachesToTheCorrectContractCopy := .yes
  term := .fixed (tick 210) (tick (41 * day)) (.found (tick (41 * day))) .yes
  deliveryRole := .broker "Befugter Reisevermittler" .yes}
private def objection : DefenceKind := .contractObjection "Interne Einwendung aus der Absicherung" .yes (.outsideStatutoryCap .yes)
private def capDefence : DefenceKind := .contractObjection cap.term .yes (.invokesSpecificLimit cap ownRisk insolvency)
private def futureCover : ProtectionAgreement := {insurer with
  operativeFrom := ⟨"Absicherung wird erst nach der Bewertung wirksam",expedition.asOf + 1,.yes⟩}
private def demandBeforeLoss : RefundDemand := {demand with
  reached := event "Erstattungsverlangen geht vor dem leistungsbezogenen Ausfall ein" (onset + 200)}
private def demandAtLoss : RefundDemand := {demand with
  reached := event "Erstattungsverlangen und Ausfall teilen eine Zeitmarke" (onset + 340)}
private def beginsReimbursement : Satisfaction := ⟨rider.id,insurer.id,insurer.provider,expedition.traveller,"Bestehender Anspruch gegen Veranstalter",
  event "Zahlung durch Versicherung an den Reisenden" (onset + 1200),.unknown,.yes,.yes,.found 3000,.found 11000⟩
private def terminatedAfter : ProtectionAgreement := {insurer with ended := .found (some (event "Absicherung endet später" (onset - 20)))}
private def terminatedBefore : ProtectionAgreement := {insurer with ended := .found (some (event "Absicherung endet vor Vertragsschluss" 180))}
private def endedAtConclusion : ProtectionAgreement := {insurer with ended := .found (some (event "Absicherung endet in gleicher Zeitmarke" 210))}
private def periodDate (d : Moment) : Tick := d.tick?.getD 0
private def effective : Moment := ⟨date("2021-11-01"),0⟩
private def oldDate : Moment := ⟨date("2021-10-31"),0⟩
private def oldContext : PackageTravelInsolvency.Context := {current with
  booking := ⟨.ordinary {rider with concluded.atTime := periodDate oldDate} standard limits,{}⟩}
private def firstDateContext : PackageTravelInsolvency.Context := {current with
  booking := ⟨.ordinary {rider with concluded.atTime := periodDate effective} standard limits,{}⟩}

set_option maxRecDepth 4800
set_option maxHeartbeats 70000000

theorem statutory_inability_opening_and_dismissal_are_separate_insolvency_triggers :
    (insolvency.recognised current).established ∧
    ({insolvency with kind := .proceedingOpened}.recognised current).established ∧
    ({insolvency with kind := .dismissedForInsufficientAssets}.recognised current).established ∧
    ({insolvency with kind := .applicationOnly}.recognised current).established false ∧
    ({insolvency with organiser := "Insolvente Person aus einem anderen Vertrag"}.recognised current).established false ∧
    openIssue ({insolvency with kind := .unknown}.recognised current) := by decide

theorem separate_protection_for_refunds_and_contractually_included_return :
    (exposure.mustProtect current).established ∧ (coveringReturn.mustSecure current).established ∧
    (placesDoNotChangeDuty current).established ∧
    ({coveringReturn with transportIsInThisContract := .no}.mustSecure current).established false ∧
    refundFromLoss.amount insolvency current = some 11000 ∧ refundFromPayment.amount insolvency current = some 8040 ∧
    refundAfterPriorCancellation.amount insolvency current = some 11000 ∧
    ({refundFromPayment with legallyCoveredShareCents := .found 11000}.due insolvency current).gaps.any
      (fun issue : Premise => issue.evidence == Evidence.disputed) ∧
    ({refundFromPayment with basis := .compliedWithProvider {additionalPayment with providerLegallyUnpaidForThisExactService := .no}}.due insolvency current).established false ∧
    ({refundFromPayment with basis := .compliedWithProvider renderedOnlyAfterPayment}.due insolvency current).established false ∧
    openIssue ({refundFromPayment with basis := .compliedWithProvider {additionalPayment with payment.established := .unknown}}.due insolvency current) ∧
    ({refundFromLoss with legallyCoveredShareCents := .found 11001}.due insolvency current).gaps.any
      (fun issue : Premise => issue.evidence == Evidence.disputed) := by decide

theorem current_rule_is_not_applied_to_pre_transition_contract_and_date_in_scope_is_explicit :
    (current.current fundSource).established ∧ (oldContext.current fundSource).established false ∧
    openIssue (firstDateContext.current fundSource) ∧
    ({firstDateContext with commencement := .statutoryDate .yes}.current fundSource).established := by decide

theorem authorised_fund_is_independent_of_turnover_while_both_private_alternatives_require_strict_threshold :
    (fund.satisfiesDomesticAt current rider.concluded.atTime {priorTurnover with netCoveredTurnoverCents := .found 2000000000}).established ∧
    (insurer.satisfiesDomesticAt current rider.concluded.atTime priorTurnover).established ∧
    (bankPromise.satisfiesDomesticAt current rider.concluded.atTime priorTurnover).established ∧
    (insurer.satisfiesDomesticAt current rider.concluded.atTime {priorTurnover with netCoveredTurnoverCents := .found tenMillionEuroCents}).established false ∧
    (bankPromise.satisfiesDomesticAt current rider.concluded.atTime {priorTurnover with followingFrom := .found (tick 500)}).established false ∧
    openIssue (bankPromise.satisfiesDomesticAt current rider.concluded.atTime {priorTurnover with netCoveredTurnoverCents := .unknown}) := by decide

theorem continuation_offer_is_separate_from_prompt_refund_to_the_correct_demand :
    (ownRisk.canOfferContinuation insurer insolvency current).established ∧
    (demand.promptlyOwed refundFromLoss ownRisk insurer insolvency current).established ∧
    (ownRisk.canOfferContinuation futureCover insolvency current).established false ∧
    (demand.promptlyOwed refundFromLoss ownRisk futureCover insolvency current).established false ∧
    (demandBeforeLoss.promptlyOwed refundFromLoss ownRisk insurer insolvency current).established false ∧
    openIssue (demandAtLoss.promptlyOwed refundFromLoss ownRisk insurer insolvency current) ∧
    ({demandAtLoss with protectionAndRefundAlreadyEstablishedAtSameTime := .yes}.promptlyOwed
      refundFromLoss ownRisk insurer insolvency current).established ∧
    ({demand with recipient := fund.provider}.promptlyOwed refundFromLoss ownRisk insurer insolvency current).established false ∧
    openIssue ({demand with reached.established := .unknown}.promptlyOwed refundFromLoss ownRisk insurer insolvency current) := by decide

theorem sub_three_million_private_agreement_and_exact_common_insolvency_total_control_proration :
    (cap.available ownRisk insurer insolvency current).established ∧
    distribution.reducedClaim refundFromLoss cap ownRisk insurer insolvency current = some (mkRat 5500 1) ∧
    ({cap with qualifyingForSpecificInsolvencyCap.netCoveredTurnoverCents := .found threeMillionEuroCents}.available
      ownRisk insurer insolvency current).established false ∧
    ({distribution with sumOverAllCoveredClaimsCents := .found oneMillionEuroCents}.mustReduce refundFromLoss cap ownRisk insurer insolvency current).established false ∧
    ({distribution with insolvency := "Andere Insolvenz"}.mustReduce refundFromLoss cap ownRisk insurer insolvency current).established false ∧
    openIssue ({distribution with claimTotalCompleteForSameInsolvencyAndAgreedLimit := .unknown}.mustReduce
      refundFromLoss cap ownRisk insurer insolvency current) := by decide

theorem insurance_certificate_proves_but_does_not_create_a_direct_right :
    (direct.established need insurer current).established ∧
    (covered.provesDirectClaim direct need insurer current).established ∧
    ({covered with attachment := .unattached}.provesDirectClaim direct need insurer current).established false ∧
    ({covered with term := .fixed (tick 210) (tick (39 * day)) (.found (tick (41 * day))) .yes}.provesDirectClaim
      direct need insurer current).established false ∧
    ({covered with sent := event "Vor Abschluss übermittelt" 202}.provesDirectClaim direct need insurer current).established false ∧
    openIssue (covered.provesDirectClaim {direct with legallyEffectiveDirectClaimWasEstablished := .unknown} need insurer current) := by decide

theorem before_after_and_unproved_equal_time_end_keep_different_defence_results_and_assignment_is_partial :
    (objection.barred named insurer current).established ∧
    (capDefence.barred named insurer current).established false ∧
    openIssue ((DefenceKind.contractObjection cap.term .yes .unknown).barred named insurer current) ∧
    ((DefenceKind.ending .unknown).barred named terminatedAfter current).established ∧
    ((DefenceKind.ending .unknown).barred named terminatedBefore current).established false ∧
    openIssue ((DefenceKind.ending .unknown).barred named endedAtConclusion current) ∧
    ((DefenceKind.ending .yes).barred named endedAtConclusion current).established ∧
    beginsReimbursement.amountAssigned objection named insurer current = some 3000 ∧
    ({beginsReimbursement with received := event "Zahlung vor Vertragsschluss" 150}.transfer objection named insurer current).established false ∧
    ({beginsReimbursement with beneficiary := "Dritter ohne Forderungsrecht"}.transfer objection named insurer current).established false := by decide

private def protectionCase (id description : String) (f : Refund) (i : Insolvency) (rt : ReturnProtection := coveringReturn) : PackageCase :=
  caseFor expedition id description [
    finding expedition "protect-paid-price-in-this-trip" [refundSource] "Für das bewertete Preisrisiko ist Insolvenzabsicherung geschuldet."
      (exposure.mustProtect current),
    finding expedition "secure-agreed-return-and-accommodation" [returnSource]
      "Absicherung umfasst die vereinbarte Rückbeförderung und Beherbergung bis zu ihr, soweit Beförderung Vertragsinhalt ist."
      (rt.mustSecure current),
    finding expedition "recognised-insolvency-event" [equivalentSource] "Der festgestellte Insolvenztatbestand ist gesetzlich erfasst." (i.recognised current),
    finding expedition "refund-exact-covered-payment" [refundSource,(match f.basis with | .failedService _ => cancelledSource | .compliedWithProvider _ => vendorSource)]
      ((f.amount i current).elim "Der im konkreten Insolvenzfall versicherte Anteil ist zu erstatten."
        (fun amount => s!"Der im konkreten Insolvenzfall gedeckte Anteil beträgt {amount} Cent.")) (f.due i current)]

private def methodCase (id description : String) (p : ProtectionAgreement) (v : Turnover)
    (c : PackageTravelInsolvency.Context := current) : PackageCase := caseFor expedition id description [
  finding expedition "current-insolvency-reform-applies" [fundSource] "Die ab November 2021 geltende Neuregelung ist für den Vertrag maßgeblich." (c.current fundSource),
  finding expedition "selected-instrument-satisfies-domestic-security" [match p.providerKind with
    | .fund _ => fundSource | .insurance _ => insuranceSource | .bank _ => bankSource,smallOrganiserSource]
    "Die konkret belegte Absicherung ist in dieser Fallkonstellation ein gesetzlich zugelassenes Sicherungsmittel."
    (p.satisfiesDomesticAt c rider.concluded.atTime v),
  finding expedition "foreign-external-locations-do-not-narrow-the-insolvency-duty" [placesSource]
    "Wohnsitz, Abreise und Abschluss können an unterschiedlichen Orten liegen. Die Sicherungspflicht bleibt bei Anwendbarkeit des BGB bestehen."
    (placesDoNotChangeDuty c)]

private def insurerCase (id description : String) (a : PrivateCap) (s : Distribution) (d : RefundDemand := demand) : PackageCase :=
  caseFor expedition id description [
    finding expedition "covered-underwriter-may-offer-continuation" [continuationSource]
      "Dieser Absicherer darf dem Reisenden die Fortsetzung der Pauschalreise anbieten." (ownRisk.canOfferContinuation insurer insolvency current),
    finding expedition "demand-triggers-prompt-refund" [promptRefundSource]
      "Der Absicherer hat den bestätigten, bei ihm geltend gemachten Erstattungsanspruch unverzüglich zu erfüllen."
      (d.promptlyOwed refundFromLoss ownRisk insurer insolvency current),
    finding expedition "separate-per-insolvency-cap-available" [limitSource]
      "Versicherer kann die Einstandspflicht für diese konkrete Insolvenz aufgrund der bestätigten Vereinbarung begrenzen."
      (a.available ownRisk insurer insolvency current),
    finding expedition "proportional-reduction-under-exhausted-cap" [proportionalSource]
      ((s.reducedClaim refundFromLoss a ownRisk insurer insolvency current).elim "Der Einzelanspruch unterliegt verhältnismäßiger Kürzung."
        (fun portion => s!"Der Einzelanspruch beträgt nach verhältnismäßiger Kürzung {portion} Cent."))
      (s.mustReduce refundFromLoss a ownRisk insurer insolvency current)]

private def proofCase (id description : String) (z : Certificate) (p : ProtectionAgreement)
    (d : DefenceKind) (s : Satisfaction := beginsReimbursement) : PackageCase := caseFor expedition id description [
  finding expedition "organiser-owes-direct-claim" [directSource]
    "Der Veranstalter muss dem Reisenden einen unmittelbaren Anspruch gegen den Absicherer verschaffen."
    (need.necessitatesDirectClaim current),
  finding expedition "underwriter-certificate-proves-this-direct-claim" [certificateSource]
    "Der belegt ausgestellte und übermittelte Sicherungsschein weist den unmittelbaren Anspruch nach." (z.provesDirectClaim direct need p current),
  finding expedition "protected-from-the-examined-defence" [match d with
    | .contractObjection .. => objectionsSource | .ending _ => endingSource]
    "Der im Vertrag bezeichnete Absicherer kann sich dem Reisenden gegenüber nicht auf diese Einwendung berufen."
    (d.barred named p current),
  finding expedition "subrogation-only-as-satisfied" [subrogationSource]
    ((s.amountAssigned d named p current).elim "Anspruch geht nur im Umfang der Befriedigung über."
      (fun amount => s!"Der Anspruch gegen den Veranstalter geht für die nachgewiesenen {amount} Cent auf den Absicherer über."))
    (s.transfer d named p current)]

def cases : List PackageCase := [
  protectionCase "651r-LEISTUNG-FAELLT-AUS" "Der bestätigte Reiseleistungsausfall beruht auf Zahlungsunfähigkeit des Veranstalters. Bezahlte 110 Euro sind dem Ausfall zugeordnet."
    refundFromLoss insolvency,
  protectionCase "651r-ABSAGE-VOR-INSOLVENZ" "Der Veranstalter sagte die Reise vor der Insolvenz rechtmäßig mangels Teilnehmerzahl ab. Der geleistete Preis ist im Insolvenzfall in dieser Höhe gedeckt."
    refundAfterPriorCancellation insolvency,
  protectionCase "651r-UNBEZAHLTER-HOTELIER" "Der Reisende hat im eröffneten Insolvenzverfahren auf die qualifizierte Zahlungsaufforderung des unbezahlten Hoteliers geleistet."
    refundFromPayment {insolvency with kind := .proceedingOpened},
  protectionCase "651r-NACHZAHLUNG-BETRAG-WIDERSPRUCH" "Bei 80,40 Euro erneuter Zahlung an den Leistungserbringer werden widersprüchlich volle 110 Euro auf diesen Zweig gebucht."
    {refundFromPayment with legallyCoveredShareCents := .found 11000} insolvency,
  protectionCase "651r-ABWEISUNG-MANGELS-MASSE" "Abweisung des Insolvenzantrags mangels Masse steht der Zahlungsunfähigkeit gleich."
    refundFromLoss {insolvency with kind := .dismissedForInsufficientAssets},
  protectionCase "651r-BLOSSER-ANTRAG" "Einen Antrag gab es. Zahlungsunfähigkeit und gleichstehende Ereignisse sind für diesen Befund ausdrücklich ausgeschlossen."
    refundFromLoss {insolvency with kind := .applicationOnly},
  protectionCase "651r-KEINE-BEFOERDERUNG" "Zahlungsschutz kann bestehen. Für diese Person ist keine Beförderung im Vertrag vereinbart."
    refundFromLoss insolvency {coveringReturn with transportIsInThisContract := .no},
  methodCase "651r-ERLAUBTER-FONDS" "Der zugelassene Reisesicherungsfonds übernimmt die Deckung auch bei einem großen Reiseveranstalter." fund priorTurnover,
  methodCase "651r-KLEINER-VERANSTALTER-VERSICHERUNG" "Für das Folgegeschäftsjahr ist der Nettoumsatz unter zehn Millionen Euro bestätigt. Der Veranstalter ist wirksam versichert."
    insurer priorTurnover,
  methodCase "651r-KLEINER-VERANSTALTER-BANK" "Bei geringem maßgeblichem Umsatz hat das befugte Kreditinstitut ein wirksames Zahlungsversprechen abgegeben."
    bankPromise priorTurnover,
  methodCase "651r-ZEHN-MILLIONEN-GRENZE" "Bei genau zehn Millionen Euro Vorjahresumsatz genügt die inländische Versicherung als Ausnahme nicht."
    insurer {priorTurnover with netCoveredTurnoverCents := .found tenMillionEuroCents},
  methodCase "651r-GESCHAEFTSJAHR-OFFEN" "Die qualifizierte Bank steht fest. Die gesetzlich erfasste Umsatzhöhe ist offen."
    bankPromise {priorTurnover with netCoveredTurnoverCents := .unknown},
  methodCase "651r-ALTVERTRAG-AUSSERHALB" "Ein Abschluss vor dem 1. November 2021 fällt unter den gesonderten alten Regelungsstand."
    fund priorTurnover oldContext,
  insurerCase "651r-FORTSETZUNG-ERSTATTUNG-QUOTE" "Absicherer darf Fortsetzung anbieten. Es bestehen ein konkretes Erstattungsverlangen und bestätigte Ansprüche über zwei Millionen bei Deckel von einer Million."
    cap distribution,
  insurerCase "651r-DREI-MILLIONEN-GRENZE" "Der für den Einzelinsolvenzdeckel maßgebliche Umsatz liegt bei genau drei Millionen Euro."
    {cap with qualifyingForSpecificInsolvencyCap.netCoveredTurnoverCents := .found threeMillionEuroCents} distribution,
  insurerCase "651r-GESAMTFORDERUNGEN-OFFEN" "Die qualifizierte Absicherung ist bestätigt. Umfang aller Ansprüche und Zugang des Erstattungsverlangens sind unbekannt."
    cap {distribution with claimTotalCompleteForSameInsolvencyAndAgreedLimit := .unknown} {demand with reached.established := .unknown},
  insurerCase "651r-FORDERUNG-VOR-LEISTUNGSAUSFALL" "Ein Erstattungsverlangen geht ein, bevor feststeht, dass und in welcher Höhe der konkrete Leistungsausfall einen Anspruch auslöst."
    cap distribution demandBeforeLoss,
  proofCase "651r-SCHEIN-EINWENDUNG-UEBERGANG" "Bestätigter direkter Anspruch und Sicherungsschein. Der Absicherer ist an seine Vertragsbenennung gebunden und hat 30 Euro geleistet."
    covered insurer objection,
  proofCase "651r-BERECHTIGTER-EINZELINSOLVENZDECKEL" "Die geltend gemachte Einschränkung ist die konkret gültige gesetzliche Millionengrenze für dieselbe Insolvenz."
    covered insurer capDefence,
  proofCase "651r-BEENDIGUNG-NACH-BUCHUNG" "Die bei Buchung bestehende Deckung endete später. Die spätere Beendigung kann der Absicherer dem Reisenden nicht entgegenhalten."
    covered terminatedAfter (.ending .unknown),
  proofCase "651r-BEENDIGUNG-VOR-BUCHUNG" "Die ursprüngliche Absicherung endete vor Buchung. Der spezifische Ausschluss einer Berufung auf spätere Beendigung ist nicht erwiesen."
    covered terminatedBefore (.ending .unknown),
  proofCase "651r-SCHEIN-OHNE-ZUORDNUNG" "Ein unmittelbarer Anspruch kann bestehen. Der Sicherungsschein ist mit keiner Bestätigung oder Vertragsabschrift verbunden."
    {covered with attachment := .unattached} insurer objection]

def package : Package := ⟨"package-travel-insolvency","Insolvenzsicherung und Sicherungsschein nach § 651r BGB",cases⟩

end GermanLegalLean.BGB.PackageTravelInsolvencyCases
