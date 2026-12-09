import GermanLegalLean.Statutes.BGB.LeaseOperatingStatements

namespace GermanLegalLean.BGB.LeaseOperatingCostExamples

open LeaseOperatingCosts
open LeaseOperatingStatements
open LeaseObligationsAndRentReduction (LeaseRef LeaseContext)
open LeaseTermEndAndRenewal (CivilOccurrence startOfDayTick)
open AvoidanceGrounds (Moment)
open PerformanceBreach (Occurrence)

private def day (year : Std.Time.Year.Offset) (month : Std.Time.Month.Ordinal) (date : Std.Time.Day.Ordinal) : Deadlines.Date :=
  Std.Time.PlainDate.ofYearMonthDayClip year month date

private def start (date : Deadlines.Date) : Tick := (startOfDayTick date).getD 0
private def event (name : String) (date : Deadlines.Date) : Occurrence := ⟨name,start date,.yes⟩
private def dated (name : String) (date : Deadlines.Date) : CivilOccurrence := ⟨event name date, (⟨date,0⟩ : Moment)⟩

private def key : LeaseRef := ⟨"Wohnraummietvertrag E8","Wohnung am Wiesengrund","Vermieterin Bela","Mieter Dana"⟩
private def formation := day 2025 1 1
private def accountStart := day 2025 1 1
private def accountEnd := day 2025 12 31
private def asOfDate := day 2027 2 5
private def assessment := start asOfDate
private def lease : LeaseContext :=
  ⟨key,event "Belegter Vertragsschluss" formation,⟨start formation,none,assessment,.yes⟩,assessment,.residential,.yes,.yes,.yes⟩

private def waterBillId : CostRef := ⟨key,"Monatlich berechnete Trinkwasserlieferung"⟩
private def water : OperatingCostReview :=
  ⟨waterBillId,assessment,.intendedUse key.landlord "Wasserversorgung dieser Mietsache" .yes,.yes,.yes⟩
private def waterCatalogue : CatalogueReview := ⟨waterBillId, assessment, .betrKV20031125, .listed 2 .yes⟩
private def chargeWater : AllocationAgreement := ⟨waterBillId,assessment,"Vertraglich bezeichnete Betriebskostenposition",.yes⟩

private def advances : BillingAgreement :=
  ⟨key,"Bezeichnete Betriebskostenvorauszahlungen",start formation,.advance,.yes,.yes,.found 7000,.yes⟩
private def flat : BillingAgreement := { advances with mode := .flatRate }
private def accountRef : AccountingRef := ⟨key,advances.id,"Abrechnungsperiode 2025"⟩
private def account : AccountingPeriod := ⟨accountRef,accountStart,accountEnd,.yes,.yes⟩

private def calendar : AccountingCalendar := ⟨"Potsdam",.yes,[⟨day 2026 12 31,"Potsdam",.no⟩,⟨day 2027 1 15,"Potsdam",.no⟩]⟩
private def weekendCalendar : AccountingCalendar :=
  ⟨"Potsdam",.yes,[⟨day 2024 1 1,"Potsdam",.yes⟩,⟨day 2024 1 2,"Potsdam",.no⟩]⟩

private def demandKey : ChargeDemandRef := ⟨accountRef,"Zusätzlicher Betriebskostensaldo dieser Periode"⟩
private def firstBill : BillDelivery :=
  ⟨accountRef,"Rechnung B1",key.landlord,key.tenant,dated "Rechnung geht Dana zu" (day 2026 1 15),.yes,
    [⟨demandKey,.found 8400,.yes⟩],.yes⟩
private def dayBeforeCutoff : BillDelivery :=
  { firstBill with delivered := dated "Abrechnung am letzten Tag des gesetzlichen Zeitraums" (day 2026 12 31) }
private def lateBill : BillDelivery :=
  { firstBill with delivered := dated "Abrechnung erst am Folgetag zugegangen" (day 2027 1 1) }
private def contradictoryAmounts : BillDelivery :=
  { firstBill with statedAdditionalClaims := [⟨demandKey,.found 8400,.yes⟩,⟨demandKey,.found 9400,.yes⟩] }
private def separateStatement : BillDelivery :=
  { dayBeforeCutoff with id := "Andere Abrechnung B2", statedAdditionalClaims := [⟨demandKey,.found 9400,.yes⟩] }
private def contraryReceipt : BillDelivery :=
  { firstBill with delivered := dated firstBill.delivered.event.name (day 2027 1 1) }

private def accountWith (receipts : List BillDelivery) (complete : Evidence := .yes) : OperatingAccounts :=
  ⟨lease,advances,account,calendar,assessment,⟨accountRef,assessment,receipts,complete⟩⟩
private def billed := accountWith [firstBill]

private def newDemand : AdditionalClaim :=
  ⟨demandKey,event "Vermieterin verlangt zusätzlichen Saldo" (day 2027 1 28),key.landlord,.found 11800,.yes,.yes⟩

private def objection (sentOn : Deadlines.Date) (responsibility : Evidence) : TenantObjection :=
  ⟨accountRef,firstBill.id,"Einwendung E5",key.tenant,key.landlord,dated "Einwendung geht der Vermieterin zu" sentOn,.yes,responsibility⟩
private def lastTimelyObjection := objection (day 2027 1 15) .yes
private def nextDayObjection := objection (day 2027 1 16) .yes
private def excusedObjection := objection (day 2027 1 16) .no

private def inspection : InspectionRequest :=
  ⟨accountRef,firstBill.id,key.tenant,key.landlord,event "Dana verlangt Einsicht in die Rechnungen" (day 2027 1 21),
    assessment,.yes,.yes⟩

private def opticAgreement := event "Rechtlich einschlägige Glasfaservereinbarung" (day 2025 7 11)
private def fiberId : FiberRef := ⟨⟨key,"Bereitstellungsentgelt G80"⟩,"Glasfaserausbau im Haus 8",key.thing⟩

private def fiber (cents : Nat) : FiberReview := ⟨fiberId,assessment,opticAgreement,.found cents,.yes,.yes,.yes⟩
private def offer (id provider : String) (onDay : Deadlines.Date) (relative : Evidence := .unknown) : FiberOffer :=
  ⟨fiberId,id,provider,event "Angebot geht der Vermieterin zu" onDay,opticAgreement.name,relative,.yes⟩
private def firstOffer := offer "Angebot A" "Unternehmen A" (day 2025 7 3)
private def secondOffer := offer "Angebot B" "Unternehmen B" (day 2025 7 4)
private def thirdOffer := offer "Angebot C" "Unternehmen C" (day 2025 7 8)
private def lateOffer := offer "Angebot C" "Unternehmen C" (day 2025 7 11) .no
private def conflictingOffer := { firstOffer with obtained := {firstOffer.obtained with atTime := start (day 2025 7 12)} }

private def offers (items : List FiberOffer) (possible : Nat) : FiberOfferReview :=
  ⟨fiberId,opticAgreement.name,assessment,items,.found possible,some firstOffer.id,.yes,.yes⟩

private def adverse : TenantDeparture :=
  ⟨key,"Einseitige Vertragsklausel zur Abrechnung oder Vorauszahlung",assessment,.advanceAmount,.yes,.yes⟩

private def supports (branches : List (Branch String)) (id : String) : Bool :=
  ((branches.find? (·.id == "556-" ++ id)).map (·.supported)).getD false
private def refutes (branches : List (Branch String)) (id : String) : Bool :=
  ((branches.find? (·.id == "556-" ++ id)).map (·.guard.established false)).getD false
private def unresolved (branches : List (Branch String)) (id : String) : Bool :=
  (branches.find? (·.id == "556-" ++ id)).isSome && !supports branches id && !refutes branches id

set_option maxRecDepth 8192
set_option maxHeartbeats 2600000

theorem recurringCostCatalogueAndPrivateAgreementAreSeparateRequirements :
    let rule := "operating-cost-allocation-agreement-covers-this-item"
    let definitions := "item-meets-operating-cost-definition"
    let allocated := operatingCostRules water lease chargeWater waterCatalogue
    let noAgreement := operatingCostRules water lease {chargeWater with legalAgreementToChargeThisCost := .no} waterCatalogue
    let capitalRepair := operatingCostRules {water with legallyRecurring := .no} lease chargeWater
      {waterCatalogue with placement := .maintenanceOrRepair .yes}
    let wrongItem := operatingCostRules water lease chargeWater {waterCatalogue with cost := { waterBillId with id := "Andere Position" }}
    supports allocated rule = true ∧ supports noAgreement definitions = true ∧ refutes noAgreement rule = true ∧
    refutes capitalRepair definitions = true ∧ refutes capitalRepair rule = true ∧ unresolved wrongItem rule = true := by decide

theorem onlyTheIdentifiedRegulationContinuesAndOnlyFederalGovernmentHasTheDelegatedPower :
    (continuedCatalogueRule .betrKV20031125).supported = true ∧
    (continuedCatalogueRule .differentRegulation).guard.established false = true ∧
    (delegationRule .federalGovernment .listOfOperatingCosts).supported = true ∧
    (delegationRule .landGovernment .listOfOperatingCosts).guard.established false = true ∧
    (delegationRule .federalGovernment .other).guard.established false = true := by decide

theorem rateTypeAndAmountHaveSeparateChecksWithTheAnnualDutyForAdvances :
    let flatAccount : OperatingAccounts := {billed with agreement := flat}
    let otherLaw := ({advances with permittedUnderOtherProvisions := .no} : BillingAgreement).findings lease assessment
    let expensive := ({advances with advanceLegallyReasonable := .no} : BillingAgreement).findings lease assessment
    supports (flat.findings lease assessment) "flat-rate-or-advance-may-be-agreed" = true ∧
    refutes otherLaw "flat-rate-or-advance-may-be-agreed" = true ∧
    supports (advances.findings lease assessment) "agreed-advance-meets-reasonableness-requirement" = true ∧
    supports expensive "agreed-advance-is-not-permitted-in-this-amount" = true ∧
    supports billed.findings "advance-payments-must-be-accounted-for-annually" = true ∧
    supports billed.findings "annual-accounting-must-observe-economic-efficiency" = true ∧
    supports billed.findings "landlord-owes-no-partial-billing-of-those-advances" = true ∧
    refutes flatAccount.findings "advance-payments-must-be-accounted-for-annually" = true := by decide

theorem accountingDeadlineIsCalendarBasedAndMovesPastSundayAndHoliday :
    calendar.firstLateDay accountEnd = some (start (day 2027 1 1)) ∧
    weekendCalendar.firstLateDay (day 2022 12 31) = some (start (day 2024 1 3)) ∧
    ({weekendCalendar with holidays := []} : AccountingCalendar).firstLateDay (day 2022 12 31) = none ∧
    supports (accountWith [dayBeforeCutoff]).findings "annual-accounting-was-notified-in-time" = true ∧
    supports (accountWith [lateBill]).findings "annual-accounting-was-not-notified-in-time" = true ∧
    unresolved (accountWith [] .unknown).findings "annual-accounting-was-not-notified-in-time" = true := by decide

theorem latenessExcludesOnlyTheNewAmountAndRecognizesAnIndividualExcuse :
    let excluded := "late-additional-claim-by-landlord-is-excluded"
    let excuse := "unattributable-delay-saves-additional-landlord-claim-from-this-exclusion"
    let oldCovered : AdditionalClaim := {newDemand with requestedCents := .found 8400}
    let withoutFault : AdditionalClaim := {newDemand with landlordResponsibleForDelay := .no}
    let notSettled : AdditionalClaim := {newDemand with landlordResponsibleForDelay := .unknown}
    newDemand.newAmount billed = some 3400 ∧
    supports (newDemand.findings billed) excluded = true ∧
    refutes (oldCovered.findings billed) excluded = true ∧
    supports (withoutFault.findings billed) excuse = true ∧
    unresolved (notSettled.findings billed) excluded = true ∧
    unresolved (newDemand.findings (accountWith [] .unknown)) excluded = true := by decide

theorem inconsistentEvidenceForTheSameBillItemDoesNotChangeTheChargeByListOrder :
    let rule := "late-additional-claim-by-landlord-is-excluded"
    let doubtful := accountWith [contradictoryAmounts]
    let reversed := accountWith [{contradictoryAmounts with statedAdditionalClaims := contradictoryAmounts.statedAdditionalClaims.reverse}]
    let differentStatement := accountWith [firstBill,separateStatement]
    let repeatedStatement := accountWith [firstBill,{separateStatement with id := firstBill.id}]
    let receiptDisagreement := accountWith [firstBill,contraryReceipt]
    newDemand.newAmount doubtful = none ∧ newDemand.newAmount reversed = none ∧
    unresolved (newDemand.findings doubtful) rule = true ∧
    (newDemand.late doubtful).gaps.any (·.evidence == .disputed) = true ∧
    newDemand.newAmount differentStatement = some 2400 ∧
    newDemand.newAmount repeatedStatement = none ∧
    unresolved receiptDisagreement.findings "annual-accounting-was-notified-in-time" = true := by decide

theorem tenantDeadlineUsesReceiptAndPracticalInspectionIsNotInferred :
    let prompt := "tenant-objection-communicated-before-own-deadline"
    let exclusion := "late-tenant-objection-is-excluded"
    let exception := "unattributable-delay-saves-objection-from-this-exclusion"
    let inspect := "landlord-owes-inspection-of-underlying-records"
    let electronic := "landlord-may-make-underlying-records-available-electronically"
    let noRequest : InspectionRequest := {inspection with made := ⟨"Keine Einsicht verlangt",0,.no⟩}
    calendar.firstLateDay (day 2026 1 15) = some (start (day 2027 1 16)) ∧
    supports (lastTimelyObjection.findings billed firstBill calendar) prompt = true ∧
    supports (nextDayObjection.findings billed firstBill calendar) exclusion = true ∧
    supports (excusedObjection.findings billed firstBill calendar) exception = true ∧
    unresolved (lastTimelyObjection.findings billed {firstBill with id := "Fremde Abrechnung"} calendar) prompt = true ∧
    supports (inspection.findings lease account firstBill) inspect = true ∧
    supports (inspection.findings lease account firstBill) electronic = true ∧
    refutes (noRequest.findings lease account firstBill) inspect = true := by decide

theorem fiberThresholdAndFeasiblePriorOffersAreCheckedByAmountAndTime :
    let allowed := "fibre-additional-conditions-for-charging-are-met"
    let required := "fibre-project-is-expensive-and-offer-rules-apply"
    let incomplete := "fibre-expensive-project-fails-offer-requirements"
    let exact := (fiber 30000).findings lease none
    let above := fiber 30001
    let allOffers := offers [firstOffer,secondOffer,thirdOffer] 3
    let onlyTwoPossible := offers [firstOffer,secondOffer] 2
    let obtainedLate := offers [firstOffer,secondOffer,lateOffer] 3
    let duplicated := offers [firstOffer,secondOffer,secondOffer] 3
    let contradictory := offers [firstOffer,secondOffer,thirdOffer] 2
    let disputedQuote := offers [conflictingOffer,firstOffer,secondOffer,thirdOffer] 3
    let disputedQuoteReverse := offers [firstOffer,secondOffer,thirdOffer,conflictingOffer] 3
    supports exact allowed = true ∧ refutes exact required = true ∧
    supports (above.findings lease none) required = true ∧ unresolved (above.findings lease none) allowed = true ∧
    supports (above.findings lease (some allOffers)) allowed = true ∧
    supports (above.findings lease (some onlyTwoPossible)) allowed = true ∧
    supports (above.findings lease (some obtainedLate)) incomplete = true ∧
    supports (above.findings lease (some duplicated)) incomplete = true ∧
    unresolved (above.findings lease (some contradictory)) allowed = true ∧
    ((contradictory.comparison above).gaps.any (·.evidence == .disputed)) = true ∧
    unresolved (above.findings lease (some disputedQuote)) allowed = true ∧
    unresolved (above.findings lease (some disputedQuoteReverse)) allowed = true ∧
    ((disputedQuote.comparison above).gaps.any (·.evidence == .disputed)) = true ∧
    supports (({above with economicallyImplemented := .no} : FiberReview).findings lease (some allOffers))
      "fibre-tenant-may-not-be-charged-for-uneconomical-implementation" = true := by decide

theorem tenantProtectionSelectsTheListedPartsOfSection556 :
    (adverse.ineffectiveness lease assessment).supported = true ∧
    (({adverse with scope := .fiberCharge} : TenantDeparture).ineffectiveness lease assessment).supported = true ∧
    (({adverse with scope := .other} : TenantDeparture).ineffectiveness lease assessment).guard.established false = true ∧
    (({adverse with disadvantageousToTheTenant := .no} : TenantDeparture).ineffectiveness lease assessment).guard.established false = true := by decide

private def demo (id description : String) (rows : List (Branch String)) : PackageCase :=
  ⟨"LC-" ++ id,description,rows,some assessment,[],[]⟩

def cases : List PackageCase := [
  demo "WASSER-UMGELEGT" "Wasserlieferung wird der Eigentümerin laufend aus bestimmungsmäßigem Gebrauch berechnet. Der Mieter trägt diese nach § 2 Nr. 2 BetrKV geprüfte Position aufgrund der konkret bezeichneten Vereinbarung." (operatingCostRules water lease chargeWater waterCatalogue),
  demo "WASSER-OHNE-ABREDE" "Dieselben laufenden Wasserkosten sind belegt. Ihre Belastung auf den Mieter wurde nach der Fallakte ausdrücklich nicht vereinbart." (operatingCostRules water lease {chargeWater with legalAgreementToChargeThisCost := .no} waterCatalogue),
  demo "REPARATUR-NICHT-UMLAGEFAEHIG" "Die zur Beseitigung eines Bauschadens verlangten Kosten entstehen einmalig. Sie sind als Instandsetzung nach § 1 Abs. 2 Nr. 2 BetrKV eingeordnet." (operatingCostRules {water with legallyRecurring := .no} lease chargeWater {waterCatalogue with placement := .maintenanceOrRepair .yes}),
  demo "FORTGELTENDE-BETRKV" "Geprüft ist die bezeichnete Betriebskostenverordnung vom 25. November 2003." [continuedCatalogueRule .betrKV20031125],
  demo "ANDERE-VERORDNUNG" "Geprüft ist eine hypothetische andere Verordnung über Aufstellung derselben Kosten. Ihre Fortgeltung kann auf einer eigenständigen Grundlage beruhen." [continuedCatalogueRule .differentRegulation],
  demo "VERORDNUNG-BUNDESREGIERUNG" "Die Bundesregierung erlässt hypothetisch Vorschriften über die Aufstellung der Betriebskosten. Geprüft sind Gesetzesermächtigung, Organ, sachlicher Rahmen und die Zustimmungsregel dieses Satzes." [delegationRule .federalGovernment .listOfOperatingCosts],
  demo "VERORDNUNG-LANDESREGIERUNG" "Eine Landesregierung beruft sich hypothetisch für dieselbe Aufstellung auf § 556 Abs. 1 Satz 4. Das dort ermächtigte Organ ist die Bundesregierung." [delegationRule .landGovernment .listOfOperatingCosts],
  demo "PAUSCHALE" "Die Parteien wählen eine rechtlich zugelassene Betriebskostenpauschale. Für diese Pauschale liefert § 556 Abs. 3 keine jährliche Vorauszahlungsabrechnung." (flat.findings lease assessment ++ ({billed with agreement := flat} : OperatingAccounts).findings),
  demo "VORAUSZAHLUNG-ANGEMESSEN" "Eine Vorauszahlung über 70 EUR ist ausdrücklich als angemessen festgestellt. Für diese Vorauszahlungen ist eine wirtschaftliche Jahresabrechnung erforderlich." (advances.findings lease assessment ++ billed.findings),
  demo "VORAUSZAHLUNG-UNANGEMESSEN" "Die vereinbarte Höhe von 70 EUR ist im konkret geänderten Sachverhalt ausdrücklich unangemessen." (({advances with advanceLegallyReasonable := .no} : BillingAgreement).findings lease assessment),
  demo "ANDERE-VORSCHRIFT-SPERRT" "Der bezeichnete Modus ist nach der einschlägigen anderen Vorschrift in diesem Fall gesperrt." (({advances with permittedUnderOtherProvisions := .no} : BillingAgreement).findings lease assessment),
  demo "WIRTSCHAFTLICHKEIT-OFFEN" "Die wirtschaftliche Führung der Betriebskostenabrechnung ist noch nicht geprüft. Die Abrechnungspflicht und das Wirtschaftlichkeitsgebot ergeben sich unabhängig." ({billed with period := {account with economicalAccounting := .unknown}} : OperatingAccounts).findings,
  demo "MITTEILUNG-LETZTER-TAG" "Die für 2025 geschuldete Abrechnung geht am 31. Dezember 2026 zu. Dieser Tag ist am maßgeblichen Ort ein Werktag und gehört zur gesetzlichen Frist." (accountWith [dayBeforeCutoff]).findings,
  demo "MITTEILUNG-EINEN-TAG-SPAETER" "Die für 2025 geschuldete Abrechnung geht am 1. Januar 2027 zu. Die Akte zum fristgerechten Zugang ist vollständig." (accountWith [lateBill]).findings,
  demo "MITTEILUNGSAKTE-OFFEN" "Für die Fristakte 2025 fehlen noch die Erhebungen zum Zugang einschlägiger Abrechnungen." (accountWith [] .unknown).findings,
  demo "MITTEILUNG-WIDERSPRUECHLICHER-ZUGANG" "Für den gleichen konkret bezeichneten Zugang derselben Abrechnung stehen ein rechtzeitiges und ein verspätetes Datum in der Akte." (accountWith [firstBill,contraryReceipt]).findings,
  demo "MEHRBETRAG-NACH-FRISTENDE" "Die Abrechnung vom 15. Januar 2026 umfasst für diesen Saldo 84 EUR. Nach Fristablauf werden 118 EUR geltend gemacht. Die Vermieterin hat die spätere Geltendmachung zu vertreten." (newDemand.findings billed),
  demo "MEHRBETRAG-OHNE-VERTRETENMUESSEN" "Nach fristgerechter Abrechnung von 84 EUR entsteht dieselbe verspätete Mehrforderung von 34 EUR. Die Vermieterin hat die verspätete Geltendmachung ausdrücklich nicht zu vertreten." (({newDemand with landlordResponsibleForDelay := .no} : AdditionalClaim).findings billed),
  demo "MEHRBETRAG-VERTRETENMUESSEN-OFFEN" "Die Zuordnung der Verzögerung bei 34 EUR Mehrbetrag ist rechtlich noch offen." (({newDemand with landlordResponsibleForDelay := .unknown} : AdditionalClaim).findings billed),
  demo "UNVERAENDERTE-SCHULD" "Der auch jetzt verlangte Betrag von 84 EUR war rechtzeitig in der formell ausreichenden ursprünglichen Abrechnung enthalten." (({newDemand with requestedCents := .found 8400} : AdditionalClaim).findings billed),
  demo "WIDERSPRUECHLICHER-FORDERUNGSTEIL" "Für denselben Teil derselben Abrechnung gibt die Akte gleichzeitig 84 und 94 EUR als rechtzeitig abgerechneten Betrag an. Die Höhe der nach Fristablauf geltend gemachten Differenz ist offen." (newDemand.findings (accountWith [contradictoryAmounts])),
  demo "WEITERE-FRISTGERECHTE-ABRECHNUNG" "Zwei getrennte fristgerechte Abrechnungen dokumentieren im selben Forderungsteil kumulativ enthaltene Beträge von 84 beziehungsweise 94 EUR. Nach Fristablauf werden 118 EUR verlangt." (newDemand.findings (accountWith [firstBill,separateStatement])),
  demo "EINWENDUNG-LETZTER-TAG" "Die Abrechnung ist am 15. Januar 2026 zugegangen. Der Mieter teilt die Einwendung am 15. Januar 2027 am letzten Tag seiner eigenen Frist mit." (lastTimelyObjection.findings billed firstBill calendar),
  demo "EINWENDUNG-EINEN-TAG-SPAETER" "Die Einwendung geht am 16. Januar 2027 zu. Der Mieter hat die Verspätung zu vertreten." (nextDayObjection.findings billed firstBill calendar),
  demo "EINWENDUNG-OHNE-VERTRETENMUESSEN" "Die Einwendung geht am 16. Januar 2027 zu. Der Mieter hat die Verspätung nach der rechtlichen Feststellung nicht zu vertreten." (excusedObjection.findings billed firstBill calendar),
  demo "BELEGE-VERLANGT" "Dana verlangt Einsicht in die der konkreten Abrechnung zugrunde liegenden Belege. Die Vermieterin kann für diese Belege eine geeignete elektronische Bereitstellung wählen." (inspection.findings lease account firstBill),
  demo "BELEGE-KEIN-VERLANGEN" "Die Belege zum Abrechnungszeitraum sind identifiziert. Der Mieter hat nach ausdrücklichem Befund keine Einsicht verlangt." (({inspection with made := ⟨"Keine Einsicht verlangt",0,.no⟩} : InspectionRequest).findings lease account firstBill),
  demo "GLASFASER-GENAU-300" "Rechtlich ermittelte Gesamtkosten je Wohneinheit 300 EUR. Die Maßnahme ist wirtschaftlich umgesetzt. Die Gesamtkosten entsprechen genau dem Grenzbetrag für die Abgrenzung aufwändiger Maßnahmen." ((fiber 30000).findings lease none),
  demo "GLASFASER-300-UND-EIN-CENT" "Rechtlich ermittelte Gesamtkosten je Wohneinheit 300,01 EUR. Drei geeignete Angebote wurden vor der Vereinbarung eingeholt und das wirtschaftlichste wurde ausgewählt." ((fiber 30001).findings lease (some (offers [firstOffer,secondOffer,thirdOffer] 3))),
  demo "GLASFASER-NUR-ZWEI-MOEGLICH" "Bei 300,01 EUR Gesamtkosten je Wohneinheit waren nach rechtlicher Prüfung nur zwei Angebote möglich. Beide wurden vor der Vereinbarung eingeholt und das wirtschaftlichste wurde ausgewählt." ((fiber 30001).findings lease (some (offers [firstOffer,secondOffer] 2))),
  demo "GLASFASER-DRITTES-ANGEBOT-ZU-SPAET" "Das dritte mögliche Angebot ist nachweislich erst nach der Vereinbarung eingegangen. Der Zeitpunkt fällt auf denselben erfassten Kalendertag." ((fiber 30001).findings lease (some (offers [firstOffer,secondOffer,lateOffer] 3))),
  demo "GLASFASER-ANGEBOTE-OFFEN" "Bei Gesamtkosten von 300,01 EUR je Wohneinheit ist die Vergleichsakte noch nicht vorhanden." ((fiber 30001).findings lease none),
  demo "GLASFASER-ANGEBOTE-WIDERSPRUCH" "Die Akte weist drei rechtlich einschlägige Angebote vor Vereinbarung nach. Zugleich soll nur bei zwei Angeboten eine rechtliche Möglichkeit bestanden haben." ((fiber 30001).findings lease (some (offers [firstOffer,secondOffer,thirdOffer] 2))),
  demo "GLASFASER-EIN-ANGEBOT-WIDERSPRUCH" "Zwei Zeugnisse verorten den Eingang desselben ausgewählten Angebots desselben Anbieters jeweils vor und nach der vertraglichen Vereinbarung. Die zeitliche Eignung des Angebots bleibt offen." ((fiber 30001).findings lease (some (offers [firstOffer,secondOffer,thirdOffer,conflictingOffer] 3))),
  demo "GLASFASER-UNWIRTSCHAFTLICH" "Vollständige vorherige Angebotsprüfung und wirtschaftlichste Auswahl sind dokumentiert. Die Umsetzung selbst ist nach getrennter Einzelfallbewertung dennoch unwirtschaftlich." (({fiber 30001 with economicallyImplemented := .no} : FiberReview).findings lease (some (offers [firstOffer,secondOffer,thirdOffer] 3))),
  demo "NACHTEILIGE-VORAUSZAHLUNGSKLAUSEL" "Die vereinbarte Klausel weicht von Absatz 2 Satz 2 zum Nachteil des Mieters ab." [adverse.ineffectiveness lease assessment],
  demo "ABREDE-AUSSERHALB-AUFZAEHLUNG" "Der Regelungsgegenstand dieser Klausel fällt außerhalb der Aufzählung in § 556 Abs. 5. Ihre Wirksamkeit kann sich nach weiteren gesetzlichen Vorschriften richten." [({adverse with scope := .other} : TenantDeparture).ineffectiveness lease assessment]
]

def package : Package := ⟨"lease-operating-costs", "Betriebskosten, Abrechnung und Glasfaserbereitstellungsentgelt § 556 BGB", cases⟩

end GermanLegalLean.BGB.LeaseOperatingCostExamples
