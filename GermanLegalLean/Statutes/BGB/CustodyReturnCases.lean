import GermanLegalLean.Statutes.BGB.IrregularCustody
import GermanLegalLean.Statutes.BGB.CustodyAgreementsCases

namespace GermanLegalLean.BGB.CustodyReturnCases

open CustodyAgreements CustodyReturn CustodyRemuneration IrregularCustody
open CustodyAgreementsCases (box c depot happened amountIs openResult overdueFee dog dogDeposit dogWith dogSafekeeping dogContract reviewed)

def asksForReturn : Demand := ⟨box,.depositorReturns,box.depositor,box.keeper,happened "Hinterlegerin verlangt Rückgabe" 20,
  happened "Rückforderung geht dem Verwahrer zu" 25,.yes,.yes,.unknown,.unknown,.unknown,.yes,.yes⟩
def asksForRetaking : Demand := ⟨box,.keeperRequestsRetaking,box.keeper,box.depositor,happened "Verwahrer erklärt Rücknahmeverlangen" 21,
  happened "Hinterlegerin erhält konkretes Rücknahmeverlangen" 24,.yes,.yes,.unknown,.unknown,.unknown,.yes,.yes⟩
def repeatRequest := {asksForReturn with
  made := happened "Rückforderung wiederholt" 29
  reached := happened "Erneute Aufforderung geht zu" 32
  firstEffectiveDemandForThisSameDuty := .no}
def period : FixedPeriod := ⟨box,happened "Bestimmte Verwahrungsdauer verbindlich verabredet" 11,.found 55,.yes,.unknown⟩
def important : ImportantReason := ⟨box,asksForRetaking.reached.name,.yes,.yes⟩
def reasonAbsent := {important with legallyImportantAtActualDemand := .no}
def lawfulPlace : ReturnPlace := ⟨box,happened "Konkrete Rückgabepflicht fällig" 25,"Vereinbartes Lager L-3",.yes⟩
def returnedThere : ReturnPerformance := ⟨⟨box,happened "Konkrete Übergabe der zurückgegebenen Sache" 28⟩,.yes,lawfulPlace.lawfulCustodyLocation,.yes,.unknown⟩

def moneyRef := {box with object := "Körperlicher EUR-Bestand"}
def cashContract := {c with ref := moneyRef, objectKind := .cash "EUR" .yes}
def moneyDeposit := {depot with ref := moneyRef}
def appropriationEvent := happened "Tatsächliche Aneignung des überlassenen Geldes" 36
def ownUse : MoneyUse := ⟨⟨⟨moneyRef,appropriationEvent⟩,.yes,.unknown,.unknown⟩,moneyRef.object,box.keeper,.found 2600,.yes⟩
def terms : Terms := ⟨moneyRef,happened "Wirksame konkrete Verbrauchsgestattung" 20,.yes,.no,.yes,.unknown⟩
def permission : ConsumptionPermission := ⟨terms,.yes,.found (some ⟨moneyRef,appropriationEvent⟩),.yes,.unknown⟩
def title : TitleTransfer := ⟨{terms with agreed := moneyDeposit.handover},moneyDeposit.handover,.yes,.yes,.unknown⟩
def fromTitle : Transition := .transferOwnership title
def fromAppropriation : Transition := .appropriationAfterPermission permission
def onlyPermission : Transition := .appropriationAfterPermission {permission with took := .found none}
def noTransition : Transition := .noSuchTransition .yes
def foreignLoan : Transition := .transferOwnership {title with terms := {title.terms with ref := {moneyRef with contract := "Ausdrücklich fremder Vertrag"}}}
def aliasUse := {ownUse with point := {ownUse.point with action := ⟨moneyRef,happened appropriationEvent.name 39⟩}}
def timeStillCustody : ReturnArrangement := .custodyRulesInResidualDoubt .yes
def alternatePlace : ReturnArrangement := .differentRule moneyRef .place (happened "Statt Lager vereinbaren Parteien besonderen Rückgabeort" 41) .yes .unknown
def actualReview : Point := ⟨moneyRef,happened "Rückgabe wird zur eigenen Zeit geprüft" 44⟩
def aliasReview : Point := ⟨moneyRef,happened appropriationEvent.name 44⟩

def paperRef := {box with object := "Körperliche vertretbare Urkunden derselben Wertpapierart"}
def securityContract := {c with ref := paperRef,objectKind := .securities .yes}
def papers := {depot with ref := paperRef}
def paperTerms := {terms with ref := paperRef}
def paperPermission := {permission with terms := paperTerms,took := .found (some ⟨paperRef,appropriationEvent⟩)}
def paperTitle := {title with terms := {paperTerms with agreed := papers.handover},transferred := papers.handover}
def explicitPaperTitle : Transition := .transferOwnership {paperTitle with terms := {paperTitle.terms with expresslyAgreed := .yes}}
def explicitPaperAppropriation : Transition := .appropriationAfterPermission {paperPermission with terms := {paperPermission.terms with expresslyAgreed := .yes}}

def fixedFee : Fee := ⟨box,"Pauschale F3",.implied overdueFee,.fixedTotal (.found 3700)⟩
def periodicFee : Fee := ⟨box,"Abschnittssatz W3",.express (happened "Wöchentliche Vergütung rechtlich vereinbart" 11) .yes .unknown,.perPeriod .yes⟩
def standardEnd : Ending := ⟨⟨box,happened "Tatsächliche Beendigung der Aufbewahrung" 58⟩,fixedFee.feeId,.yes,.unknown,.unknown⟩
def earlyEnd := {standardEnd with atEnd := ⟨box,happened "Belegte vorzeitige Beendigung" 41⟩}
def ratio : PerformedShare := ⟨box,fixedFee.feeId,earlyEnd.atEnd.event,.found 3700,.found 2200,.yes,.unknown⟩
def alternateFee : DifferentEarlyTerms := ⟨box,fixedFee.feeId,happened "Eigenständige Vergütung bei vorzeitigem Ende" 13,.found 3500,.yes,.unknown⟩
def slice : ChargePeriod := ⟨box,periodicFee.feeId,"Erster vollständig abgelaufener Abschnitt",12,.found 24,.yes,.found 650⟩

def tickIs (expected observed : Tick) : Guard := .check "Tag oder konkreter Zeitpunkt stimmt für diese einzeln bezeichnete Position" (expected == observed)

set_option maxRecDepth 27000
set_option maxHeartbeats 100000000

theorem demands_and_limitation_attach_to_receipt_and_the_actual_first_serving_demand :
    (asksForReturn.returnOwed c depot).established ∧
    (asksForReturn.withReturnLimitationStart c depot (tickIs 25)).established ∧
    (asksForReturn.withReturnLimitationStart c depot (tickIs 20)).established false ∧
    (repeatRequest.returnOwed c depot).established ∧
    (repeatRequest.withReturnLimitationStart c depot (tickIs 32)).established false ∧
    (asksForRetaking.retakingWithoutPeriod c depot .yes).established ∧
    (asksForRetaking.earlyRetaking c depot period important).established ∧
    (asksForRetaking.withRetakeLimitationStart c depot (.fixed period) reasonAbsent (tickIs 24)).established false ∧
    (asksForRetaking.withRetakeLimitationStart c depot (.fixed period) important (tickIs 24)).established ∧
    openResult (asksForRetaking.retakingOwed c depot (.fixed {period with agreed := happened asksForRetaking.reached.name 13}) important) := by decide +kernel

theorem physical_location_and_own_use_of_money_are_checked_for_the_precise_contract :
    (returnedThere.atOwedPlace lawfulPlace c depot).established ∧
    (lawfulPlace.noStatutoryDeliveryDuty c depot).established ∧
    ({returnedThere with location := "Privater Wohnort der Hinterlegerin"}.atOwedPlace lawfulPlace c depot).established false ∧
    (ownUse.withInterestStart cashContract moneyDeposit (tickIs 36)).established ∧
    (ownUse.withInterestBase cashContract moneyDeposit (amountIs 2600)).established ∧
    ({ownUse with cashObject := "Andere Geldbestände"}.interestOwed cashContract moneyDeposit).established false ∧
    (ordinaryUseInterest ownUse onlyPermission cashContract moneyDeposit).established ∧
    (ordinaryUseInterest ownUse fromAppropriation cashContract moneyDeposit).established false ∧
    openResult (ordinaryUseInterest ownUse foreignLoan cashContract moneyDeposit) ∧
    openResult (ordinaryUseInterest aliasUse fromAppropriation cashContract moneyDeposit) := by decide +kernel

theorem usual_periodic_and_early_fees_follow_their_own_legal_trigger :
    (standardEnd.ordinaryFixedFeeDue c depot fixedFee (.fixed period) (amountIs 3700)).established ∧
    (slice.due c depot periodicFee ⟨box,happened "Letzter Tag des Abschnitts und Ende der Verwahrung" 24⟩ (amountIs 650)).established ∧
    (slice.due c depot periodicFee ⟨box,happened "Vortag des nicht beendeten Abschnitts" 23⟩ (amountIs 650)).established false ∧
    (earlyEnd.ordinaryFixedFeeDue c depot fixedFee (.fixed period) (amountIs 3700)).established false ∧
    (earlyEnd.earlyFee c depot fixedFee period (.statutory .yes) ratio (amountIs 2200)).established ∧
    openResult (earlyEnd.earlyFee c depot fixedFee period (.statutory .yes)
      {ratio with termination := {ratio.termination with established := .no}} (amountIs 2200)) ∧
    (earlyEnd.earlyFee c depot fixedFee period (.statutory .yes) {ratio with correspondingPartCents := .found 3900} (amountIs 3900)).established false ∧
    (earlyEnd.earlyFee c depot fixedFee period (.contract alternateFee) ratio (amountIs 3500)).established := by decide +kernel

theorem ownership_transfer_and_actual_appropriation_set_different_phase_boundaries :
    (fromTitle.moneyLoanAt cashContract moneyDeposit 12).established ∧
    (fromTitle.commodityLoanAt cashContract moneyDeposit 12).established false ∧
    (fromAppropriation.moneyLoanAt cashContract moneyDeposit 35).established false ∧
    (fromAppropriation.moneyLoanAt cashContract moneyDeposit 36).established ∧
    (onlyPermission.moneyLoanAt cashContract moneyDeposit 36).established false ∧
    ((Transition.transferOwnership paperTitle).commodityLoanAt securityContract papers 40).established false ∧
    ((Transition.appropriationAfterPermission paperPermission).commodityLoanAt securityContract papers 40).established false ∧
    (explicitPaperTitle.commodityLoanAt securityContract papers 40).established := by decide +kernel

theorem time_and_place_retain_separate_custody_rules_in_legal_doubt :
    (timeStillCustody.usesCustodyLaw fromAppropriation cashContract moneyDeposit .moneyLoan .time actualReview).established ∧
    (timeStillCustody.usesCustodyLaw fromAppropriation cashContract moneyDeposit .moneyLoan .place actualReview).established ∧
    (alternatePlace.usesCustodyLaw fromAppropriation cashContract moneyDeposit .moneyLoan .place actualReview).established false ∧
    openResult (alternatePlace.usesCustodyLaw fromAppropriation cashContract moneyDeposit .moneyLoan .time actualReview) ∧
    openResult (timeStillCustody.usesCustodyLaw fromAppropriation cashContract moneyDeposit .moneyLoan .place aliasReview) := by decide +kernel

private def result (id label : String) (sources : List String) (g : Guard) : Branch String := ⟨id,sources,box.contract,label,g,none⟩
private def demo (id desc : String) (findings : List (Branch String)) : PackageCase := ⟨id,desc,findings,some c.asOf,[],[]⟩

def dogReturn : Demand := {asksForReturn with ref := dog}
def dogReturnRule := reviewed dog .demandReturn
def dogLimitationRule := reviewed dog .returnLimitation
def dogReturnContract := dogWith [dogSafekeeping,dogReturnRule,dogLimitationRule]
def dogMoneyUse := {ownUse with point := {ownUse.point with action := ⟨dog,ownUse.point.action.event⟩},cashObject := dog.object}

def livestock : Ref := ⟨"BESTAND-1","Tara Hinterlegerin","Fina Verwahrerin","Tiere derselben bezeichneten Art und Verkehrsklasse"⟩
def livestockDeposit := {depot with
  ref := livestock
  handedBy := livestock.depositor
  receivedBy := livestock.keeper
  handover := happened "Der einzeln zugeordnete Bestand wird tatsächlich übergeben" 12}
def livestockDuty := reviewed livestock .safekeeping
def livestockFungibility := reviewed livestock .fungibility
def livestockTitleRule := reviewed livestock .ownershipTransferLoan
def livestockWith (reviews : List AnimalRuleReview) : Contract := {c with
  ref := livestock
  concluded := happened "Hinterlegungsvereinbarung zum bezeichneten Tierbestand" 10
  objectKind := .animal ⟨.yes,.yes,reviews⟩}
def livestockContract := livestockWith [livestockDuty,livestockFungibility,livestockTitleRule]
def livestockTerms : Terms := ⟨livestock,livestockDeposit.handover,.yes,.yes,.yes,.unknown⟩
def livestockTransfer : TitleTransfer := ⟨livestockTerms,livestockDeposit.handover,.yes,.yes,.unknown⟩
def livestockLoan : Transition := .transferOwnership livestockTransfer
def nonfungibleLivestockLoan : Transition :=
  .transferOwnership {livestockTransfer with terms := {livestockTerms with assetLegallyFungible := .no}}

theorem animal_return_and_the_start_of_limitation_need_separate_actual_findings:
    (dogReturn.returnOwed dogReturnContract dogDeposit).established ∧
    (dogReturn.withReturnLimitationStart dogReturnContract dogDeposit (tickIs 25)).established ∧
    openResult (dogReturn.returnOwed dogContract dogDeposit) ∧
    openResult (dogReturn.withReturnLimitationStart (dogWith [dogSafekeeping,dogReturnRule]) dogDeposit (tickIs 25)) ∧
    (dogMoneyUse.interestOwed dogReturnContract dogDeposit).established false := by decide +kernel

theorem an_animal_batch_does_not_become_a_commodity_loan_without_an_individual_fungibility_finding:
    (livestockLoan.commodityLoanAt livestockContract livestockDeposit 12).established ∧
    (livestockLoan.moneyLoanAt livestockContract livestockDeposit 12).established false ∧
    (nonfungibleLivestockLoan.commodityLoanAt livestockContract livestockDeposit 12).established false ∧
    openResult (livestockLoan.commodityLoanAt (livestockWith [livestockDuty,livestockTitleRule]) livestockDeposit 12) ∧
    openResult (livestockLoan.commodityLoanAt (livestockWith [livestockDuty,livestockFungibility]) livestockDeposit 12) := by decide +kernel

private def animalResult (r : Ref) (id label : String) (sources : List String) (g : Guard) : Branch String :=
  ⟨id,sources,r.object,label,g,none⟩

def cases : List PackageCase := [
  demo "695-696-VERLANGEN-UND-VERJÄHRUNGSBEGINN" "Beide Personen verlangen die Rückabwicklung der tatsächlich hinterlegten Sache. Das erste wirksame Verlangen und die jeweilige Vertragsdauer werden getrennt ausgewertet." [
    result "rückgabe" "Hinterleger kann die tatsächlich hinterlegte Sache auch vor Ende einer festgelegten Zeit zurückfordern" [depositorDemandSource] (asksForReturn.returnOwed c depot),
    result "zugang" "Die Verjährung der Rückgabe beginnt beim tatsächlichen wirksamen Zugang" [depositorClockSource] (asksForReturn.withReturnLimitationStart c depot (tickIs 25)),
    result "erneut" "Die Verjährung derselben noch offenen Rückgabepflicht beginnt erneut mit der Wiederholung" [depositorClockSource]
      (repeatRequest.withReturnLimitationStart c depot (tickIs 32)),
    result "jederzeit" "Der Verwahrer darf bei unbestimmter Vertragszeit jederzeit Rücknahme verlangen" [indefiniteCustodySource] (asksForRetaking.retakingWithoutPeriod c depot .yes),
    result "vorzeitig" "Wichtiger Grund trägt vorzeitiges Rücknahmeverlangen trotz bestimmter Vertragszeit" [earlyRetakingSource] (asksForRetaking.earlyRetaking c depot period important),
    result "frist-rücknahme" "Die Verjährung der Rücknahme knüpft an das erste tatsächlich wirksame Verlangen an" [keeperClockSource]
      (asksForRetaking.withRetakeLimitationStart c depot (.fixed period) important (tickIs 24))],
  demo "697-698-AUFBEWAHRUNGSORT-UND-GELDVERWENDUNG" "Eine Sache soll am geschuldeten Aufbewahrungsort zurückgegeben werden. In der separaten Geldvariante verwendet der Verwahrer einen konkret bezeichneten Teilbetrag im eigenen Interesse." [
    result "aufbewahrungsort" "Die wirkliche Rückgabe erfolgt am rechtlich geschuldeten Ort" [placeSource] (returnedThere.atOwedPlace lawfulPlace c depot),
    result "kein-bringen" "Die gesetzliche Ausgangsregel erfordert kein Bringen zum Wohnort des Hinterlegers" [deliverySource] (lawfulPlace.noStatutoryDeliveryDuty c depot),
    result "zinsen" "Ab eigener Verwendung genau des hinterlegten Geldes beginnt die Verzinsung" [ownMoneySource] (ownUse.withInterestStart cashContract moneyDeposit (tickIs 36)),
    result "fremde-umwandlungsakte" "Ein ausdrücklich fremder Umwandlungsbeleg entscheidet, ob diese Verwendung noch unter § 698 fällt" [ownMoneySource]
      (ordinaryUseInterest ownUse foreignLoan cashContract moneyDeposit)],
  demo "699-FÄLLIGKEIT-UND-ANTEIL" "Die Vertragsvergütung bemisst sich in Rechtsvarianten nach Gesamtbetrag, Zeitabschnitten oder einer ausdrücklichen Abrede zu vorzeitiger Beendigung." [
    result "schluss" "Mit tatsächlicher Beendigung nach Ablauf der regulären Zeit ist die Gesamtvergütung fällig" [endSource]
      (standardEnd.ordinaryFixedFeeDue c depot fixedFee (.fixed period) (amountIs 3700)),
    result "abschnitt" "Der konkret vollständig abgelaufene Zeittarif von 6,50 Euro ist fällig" [periodsSource]
      (slice.due c depot periodicFee ⟨box,happened "Abschnitt und Verwahrung tatsächlich beendet" 24⟩ (amountIs 650)),
    result "teil" "Vorzeitiges Ende lässt den konkret festgestellten Teil in Höhe von 22 Euro fällig werden" [earlySource]
      (earlyEnd.earlyFee c depot fixedFee period (.statutory .yes) ratio (amountIs 2200)),
    result "abweichung" "Wirksam vereinbarte abweichende Vergütung beträgt 35 Euro" [exceptionSource]
      (earlyEnd.earlyFee c depot fixedFee period (.contract alternateFee) ratio (amountIs 3500))],
  demo "700-VERWAHRUNG-UND-DARLEHENSREGIME" "Wechsel zum Darlehensrecht bei festgestellter Art des Bestands. Eigentumsübergang und spätere tatsächlich vollzogene Aneignung werden getrennt geprüft." [
    result "geldeigentum" "Eigentumsübertragung mit begründeter Rückgewährpflicht trägt ab Übergabe die Gelddarlehensregeln" [titleMoneySource]
      (fromTitle.moneyLoanAt cashContract moneyDeposit 12),
    result "sacheigentum" "Bei konkret übertragener fungibler Sachposition gelten die Sachdarlehensregeln" [titleGoodsSource,securitiesSource]
      (explicitPaperTitle.commodityLoanAt securityContract papers 40),
    result "geld-angeeignet" "Nach tatsächlicher Aneignung des wirksam zum Verbrauch überlassenen Geldes gilt das Gelddarlehensrecht" [takeMoneySource]
      (fromAppropriation.moneyLoanAt cashContract moneyDeposit 36),
    result "sache-angeeignet" "Nach tatsächlicher Aneignung des wirksam zum Verbrauch überlassenen anderen Bestands gilt das Sachdarlehensrecht" [takeGoodsSource,securitiesSource]
      (explicitPaperAppropriation.commodityLoanAt securityContract papers 40),
    result "gestattung-allein" "Bloße Gestattung zum Verbrauch ändert für sich das anwendbare Regime" [takeMoneySource]
      (onlyPermission.moneyLoanAt cashContract moneyDeposit 36),
    result "zeitnach-verwahrung" "Für die Rückgabezeit verbleibt es im rechtlich belegten Zweifelsfall bei den Vorschriften des Verwahrungsvertrags" [custodyReturnTimeSource]
      (timeStillCustody.usesCustodyLaw fromAppropriation cashContract moneyDeposit .moneyLoan .time actualReview),
    result "ortnach-verwahrung" "Das gleiche gesetzliche Zweifelprinzip gilt eigenständig für den Rückgabeort" [custodyReturnPlaceSource]
      (timeStillCustody.usesCustodyLaw fromAppropriation cashContract moneyDeposit .moneyLoan .place actualReview)],
  demo "695-698-TIERVERWAHRUNG-RÜCKGABE" "Die wirksame Rückforderung eines tatsächlich in der Pension abgegebenen Tiers geht bei Zeitmarke 25 zu. Aufbewahrung, Rückforderung und Verjährungsbeginn haben je einen eigenen Befund zur Anwendbarkeit auf diese Verwahrung." [
    animalResult dog "rückgabe" "Der Verwahrer muss das konkret bezeichnete Tier zurückgeben"
      [depositorDemandSource,Objects.analogousSource] (dogReturn.returnOwed dogReturnContract dogDeposit),
    animalResult dog "verjährungsbeginn" "Die Verjährung des Rückgabeanspruchs beginnt mit dem tatsächlich wirksamen ersten Zugang bei Zeitmarke 25"
      [depositorClockSource,Objects.analogousSource] (dogReturn.withReturnLimitationStart dogReturnContract dogDeposit (tickIs 25)),
    animalResult dog "kein-übergang-der-regel" "Die Rückforderung trägt den Beginn auch ohne Prüfung entgegenstehender Regeln für diese Fristfrage"
      [depositorClockSource,Objects.analogousSource]
      (dogReturn.withReturnLimitationStart (dogWith [dogSafekeeping,dogReturnRule]) dogDeposit (tickIs 25)),
    animalResult dog "tiergegenstand-kein-geld" "Die Aufbewahrung und Verwendung des Tiers löst Verzinsung als hinterlegtes Geld aus"
      [ownMoneySource,Objects.animalSource] (dogMoneyUse.interestOwed dogReturnContract dogDeposit)],
  demo "700-TIERBESTAND-UND-VERTRETBARKEIT" "In einem synthetischen Lagergeschäft ist für den bezeichneten Tierbestand die Vertretbarkeit nach der Verkehrspraxis individuell rechtlich festgestellt. Der Besitz- und Eigentumsübergang und die Ersatzpflicht bei genau dieser Hinterlegung sind gesondert belegt." [
    animalResult livestock "sachdarlehen" "Die Vorschriften über das Sachdarlehen gelten für das belegte Geschäft über den vertretbaren Tierbestand"
      [titleGoodsSource,Objects.analogousSource,Objects.fungibleSource] (livestockLoan.commodityLoanAt livestockContract livestockDeposit 12),
    animalResult livestock "keine-vertretbarkeit" "Die Verweisung gilt auch bei ausdrücklich verneinter Vertretbarkeit des Bestands"
      [titleGoodsSource,Objects.analogousSource,Objects.fungibleSource]
      (nonfungibleLivestockLoan.commodityLoanAt livestockContract livestockDeposit 12),
    animalResult livestock "anwendungsbereich-offen" "Die Aufbewahrung und Vertretbarkeit entscheiden schon ohne eigene § 700-Prüfung über das Sachdarlehen"
      [titleGoodsSource,Objects.analogousSource,Objects.fungibleSource]
      (livestockLoan.commodityLoanAt (livestockWith [livestockDuty,livestockFungibility]) livestockDeposit 12)]]

def package : Package := ⟨"custody-return-and-fees","Rückgabe, Vergütung und unregelmäßige Verwahrung nach §§ 695–700 BGB",cases⟩

end GermanLegalLean.BGB.CustodyReturnCases
