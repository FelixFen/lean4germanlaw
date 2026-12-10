import GermanLegalLean.Statutes.BGB.PaymentServiceAgreements

namespace GermanLegalLean.BGB.PaymentServiceAgreementsCases

open PaymentServiceAgreements
open PaymentServiceScope (Reference Contract PaymentTerms)
open PaymentInformationTerritory (TimeRegime)
open AvoidanceGrounds (Moment)
open PerformanceBreach (Occurrence)

def date (year : Int) (month : Std.Time.Month.Ordinal) (day : Std.Time.Day.Ordinal)
    (second : Fin 86400 := 0) : Moment :=
  ⟨Std.Time.PlainDate.ofYearMonthDayClip year month day,second⟩

def dateEvent (name : String) (time : Moment) : DatedEvent :=
  ⟨⟨name,time.tick?.getD 0,.yes⟩,.found time⟩

def asOf : Moment := date 2026 12 10 36000
def conclusion := dateEvent "R22-Vertragsschluss" (date 2026 7 1 36000)
def scope : Reference := ⟨"R22","K-101","Z-203","Überweisungen und Kontoführung R22"⟩
def account : Account := ⟨scope,"Konto P-331",["K-101","K-102"],.yes⟩
def contract : Contract :=
  ⟨scope,conclusion.event,asOf.tick?.getD 0,.yes,.yes,.yes,
    .paymentService ⟨scope,.paymentWithoutCredit,.yes,.yes,.no⟩⟩
def frameworkTerms : FrameworkTerms := ⟨.yes,.found (some account),.partOf "Girovertrag G-670" .yes⟩
def framework : PaymentServiceAgreements.Context :=
  ⟨contract,.payer,.framework frameworkTerms,asOf,.directlyAssigned .yes,.yes,.yes⟩
def single : PaymentServiceAgreements.Context :=
  {framework with agreement := .single "Einzelüberweisung U-102" .yes}
def pendingSingle : PaymentServiceAgreements.Context := {single with
  contract := {single.contract with conclusionLegallyEstablished := .no}}
def oldFramework : PaymentServiceAgreements.Context := {framework with
  contract := {contract with concluded := (dateEvent "R22-Altvertrag" (date 2017 10 20)).event}
  temporal := .underArticle229Section45 (.found (date 2017 10 20)) .yes .entireRelationship}
def oldBeforeReform : PaymentServiceAgreements.Context := {oldFramework with
  contract := {oldFramework.contract with asOf := (date 2018 1 12).tick?.getD 0}
  evaluated := date 2018 1 12}

private def access : Access := ⟨account,"Einzelne Kontoinformationsanfrage", "A-49",.accountInformation,.yes,.yes,.yes⟩
private def offline : Access := {access with onlineActuallyAccessibleToTheUser := .no}
private def blockedUse : ProviderCondition := ⟨scope,account.id,access.externalProvider,access.requestedService,.yes,.yes⟩

private def transaction : Transaction := ⟨"Einzelüberweisung U-102",scope.user,"P-301",.transmits,.yes,.unknown,.yes⟩
private def notExecuted : Transaction := {transaction with aboutMoney := .no,movementOccurred := .no}
private def newOrder : Order := ⟨scope,"Auftrag Z-55",transaction.id,scope.user,scope.serviceProvider,
  (dateEvent "Überweisungsauftrag" (date 2026 7 1 35000)).event,.throughPayee transaction.payee,.yes,.yes⟩

private def feeAgreement := dateEvent "A-25 Entgelt für Überweisungsdienst" (date 2026 7 1 36100)
private def mainFee : Fee := ⟨scope,"Überweisungsdienst",feeAgreement.event,.mainService,.found 175,.unknown,.yes,.yes,.unknown⟩
private def refusalAssessment : AncillaryAssessment := ⟨scope,"Rechtmäßig abgelehnter Zahlungsauftrag",.lawfulRejection,
  (dateEvent "Wirksame Ablehnung" (date 2026 10 5 36000)).event,.yes,.unknown⟩
private def incidental : Fee := ⟨scope,refusalAssessment.item,feeAgreement.event,
  .ancillary (.specificallyAssessed refusalAssessment),.found 55,.found 60,.yes,.yes,.yes⟩
private def outsideProvision : Fee := {incidental with
  basis := .ancillary (.excludedPurportedReference (.businessManagement .securitiesOrders) "Abs. 2")}
private def terminationFee : Fee := {incidental with
  basis := .ancillary (.excludedPurportedReference (.payment675 'h') "Abs. 4")}
private def circularFee : Fee := {incidental with
  basis := .ancillary (.excludedPurportedReference (.payment675 'f') "Abs. 5 Satz 2")}
private def matchingReplacement : AncillaryAssessment := {refusalAssessment with
  statute := .replacementOfInstrument
  directReplacementCosts := .found 54}
private def impossibleReplacementFee : Fee := {incidental with basis := .ancillary (.specificallyAssessed matchingReplacement)}
private def contradictoryDate : Fee := {mainFee with agreement := {conclusion.event with atTime := feeAgreement.event.atTime}}
private def disputedReviewTime : AncillaryAssessment := {refusalAssessment with
  trigger := {refusalAssessment.trigger with name := conclusion.event.name}}
private def disputedTrigger : Fee := {incidental with basis := .ancillary (.specificallyAssessed disputedReviewTime)}
private def simultaneousTrigger : Fee := {incidental with
  basis := .ancillary (.specificallyAssessed {refusalAssessment with trigger := feeAgreement.event})}

private def payeeFramework : PaymentServiceAgreements.Context := {framework with role := .payee}
private def bannedDiscount : IncentiveExclusion := ⟨scope,"Klausel Nr. 17","P-914","Vertraglich zugelassenes Instrument C-20",
  .reduction,.yes,.yes,.yes⟩

def unsettled (g : Guard) : Bool := !(g.established || g.established false)

set_option maxRecDepth 18000
set_option maxHeartbeats 48000000

theorem single_and_framework_duties_distinguish_payment_once_and_account_holders :
    (single.mustExecuteSingle transaction.id).established ∧
    (single.mustExecuteSingle "Andere Überweisung").established false ∧
    (single.mustExecuteFramework).established false ∧
    (framework.mustExecuteFramework).established ∧
    (framework.mustMaintainAccount account.id).established ∧
    (({framework with agreement := .framework {frameworkTerms with
      account := .found (some {account with namedHolders := ["Andere Person"]})}} :
        PaymentServiceAgreements.Context).mustMaintainAccount account.id).established false ∧
    (framework.connectedFramework "Girovertrag G-670").established ∧
    (framework.connectedFramework "Unverbundener Kredit").established false := by decide +kernel

theorem right_with_online_access_and_exception_for_an_offline_account_depend_on_the_same_scope :
    (access.available framework).established ∧
    (blockedUse.prohibited access framework).established ∧
    (({blockedUse with account := "Fremdes Konto"} : ProviderCondition).prohibited access framework).established false ∧
    (offline.blockedByOfflineAccount framework).established ∧
    (offline.available framework).established false ∧
    unsettled (({access with onlineActuallyAccessibleToTheUser := .unknown} : Access).available framework) ∧
    (access.providerBearsOfflineExceptionProof framework).established := by decide +kernel

theorem only_special_rights_extend_to_the_confirmed_old_relationship_from_the_cutoff :
    (oldFramework.mustExecuteFramework).established false ∧
    (access.available oldFramework).established ∧
    (access.available oldBeforeReform).established false := by decide +kernel

theorem mere_underlying_relation_is_irrelevant_to_payment_and_order_may_precede_acceptance :
    transaction.qualifies.established ∧
    (({transaction with underlyingRelation := .disputed} : Transaction).qualifies).established ∧
    notExecuted.qualifies.established false ∧
    (newOrder.qualifies transaction pendingSingle).established ∧
    (newOrder.qualifies notExecuted pendingSingle).established ∧
    (newOrder.qualifies {notExecuted with aboutMoney := .unknown,movementOccurred := .unknown} pendingSingle).established ∧
    (({newOrder with route := .direct scope.serviceProvider} : Order).qualifies transaction single).established ∧
    (({newOrder with route := .throughInitiation "Initiator I-91" .yes} : Order).qualifies transaction single).established ∧
    (({newOrder with route := .throughPayee "Fremder Zahlungsempfänger"} : Order).qualifies transaction single).established false ∧
    (({newOrder with issuer := "Händler statt Zahler"} : Order).qualifies transaction single).established false := by decide +kernel

theorem separately_agreed_fees_need_scope_and_ancillary_expense_review :
    (mainFee.amountOwed framework).2 = some 175 ∧
    (incidental.amountOwed framework).2 = some 55 ∧
    (({incidental with basis := .ancillary .disallowed} : Fee).ancillaryDuty framework).established false ∧
    (outsideProvision.ancillaryDuty framework).established false ∧
    (terminationFee.ancillaryDuty framework).established false ∧
    (circularFee.ancillaryDuty framework).established false ∧
    (impossibleReplacementFee.ancillaryDuty framework).established false ∧
    (({impossibleReplacementFee with amountCents := .found 54} : Fee).ancillaryDuty framework).established ∧
    (({incidental with reasonableAndOrientedToActualCosts := .no} : Fee).ancillaryDuty framework).established false ∧
    unsettled (({incidental with actualCostsCents := .unknown} : Fee).ancillaryDuty framework) := by decide +kernel

theorem exact_prices_and_dates_can_refute_or_leave_open_a_payment_duty :
    ({mainFee with amountCents := .found 0}.mainDuty framework).established false ∧
    ({mainFee with amountCents := .unknown}.mainDuty framework).established ∧
    ({mainFee with amountCents := .unknown}.amountOwed framework).2 = none ∧
    unsettled (contradictoryDate.mainDuty framework) ∧
    (contradictoryDate.amountOwed framework).2 = none ∧
    unsettled (disputedTrigger.ancillaryDuty framework) ∧
    (disputedTrigger.amountOwed framework).2 = none ∧
    (simultaneousTrigger.amountOwed framework).2 = some 55 ∧
    ({mainFee with agreement := conclusion.event}.amountOwed framework).2 = some 175 := by decide +kernel

theorem reductions_and_other_incentives_apply_to_the_payee_and_selected_instrument :
    (bannedDiscount.prohibited payeeFramework).established ∧
    (({bannedDiscount with incentive := .otherBenefit} : IncentiveExclusion).prohibited payeeFramework).established ∧
    (bannedDiscount.prohibited framework).established false ∧
    (({bannedDiscount with incentive := .surcharge} : IncentiveExclusion).prohibited payeeFramework).established false := by decide +kernel

private def branch (id : String) (sources : List String) (item result : String) (g : Guard) :
    Branch String := ⟨id,sources,item,result,g,none⟩
private def exampleCase (id summary : String) (findings : List (Branch String)) : PackageCase :=
  ⟨id,summary,findings,asOf.tick?,[],[]⟩

def cases : List PackageCase := [
  exampleCase "675f-EINZELZAHLUNG" "Der Zahlungsdienstleister hat gegenüber dem Zahler nur die Überweisung U-102 übernommen." [
    branch "zahlungspflicht" [singleSource,userSource] transaction.id "Die Ausführung der vereinbarten Einzelüberweisung ist geschuldet" (single.mustExecuteSingle transaction.id),
    branch "fremde-zahlung" [singleSource] "Fremdüberweisung" "Derselbe Vertrag verpflichtet zur Ausführung einer anderen Überweisung" (single.mustExecuteSingle "Andere Überweisung")],
  exampleCase "675f-RAHMEN-UND-GEMEINSAMES-KONTO" "Der Rahmen für wiederholte Überweisungen ist Bestandteil eines Girovertrags und umfasst das Konto zweier gemeinsamer Kontoinhaber." [
    branch "ausfuehrung" [frameworkSource] scope.contract "Der Rahmen verpflichtet zur Ausführung einzelner und wiederholter Zahlungen" framework.mustExecuteFramework,
    branch "konto" [accountSource] account.id "Führung des auf den Nutzer und eine weitere Person lautenden Zahlungsverkehrskontos ist geschuldet" (framework.mustMaintainAccount account.id),
    branch "bestandteil" [connectedSource] "Girovertrag G-670" "Der Zahlungsrahmen kann als abgegrenzter Vertragsbestandteil bestehen" (framework.connectedFramework "Girovertrag G-670"),
    branch "anderer-vertrag" [connectedSource] "Fremder Kredit" "Der Zahlungsrahmen ist Bestandteil des unverbundenen Kredits" (framework.connectedFramework "Unverbundener Kredit")],
  exampleCase "675f-KONTOZUGANG-DRITTDIENST" "Ein für den Nutzer online erreichbares Konto wird zur Kontoauskunft verwendet. Der Kontoführer verlangt einen Vertrag mit dem fremden Dienst." [
    branch "zugang" [outsideServiceSource,onlineSource] account.id "Nutzung des Kontoauskunftsdienstes ist zulässig" (access.available framework),
    branch "bedingung" [noProviderContractSource] account.id "Bedingung eines besonderen Vertrags zwischen Kontoführer und Auskunftsdienst ist verboten" (blockedUse.prohibited access framework),
    branch "offline" [onlineSource] account.id "Das nachweislich nicht online erreichbare Konto fällt unter die Ausnahme" (offline.blockedByOfflineAccount framework),
    branch "offen" [outsideServiceSource,onlineSource] account.id "Nutzung bei unbekanntem tatsächlichem Onlinezugang ist rechtlich gestützt"
      (({access with onlineActuallyAccessibleToTheUser := .unknown} : Access).available framework)],
  exampleCase "675f-ALTVERTRAG-ZUGANG-AB-2018" "Auf einen älteren Vertrag wird die Sonderregel zum Onlinekontozugang ab dem 13. Januar 2018 angewandt." [
    branch "allgemeine-fassung" [frameworkSource] scope.contract "Das ganze ältere Vertragsverhältnis ist allein wegen § 675f Abs. 3 auf den neuen Stand umgestellt" oldFramework.mustExecuteFramework,
    branch "neue-zugangsregel" [outsideServiceSource,onlineSource] account.id "Der konkret festgestellte Altvertrag trägt nach Stichtag das Zugangsrecht" (access.available oldFramework),
    branch "vor-stichtag" [outsideServiceSource] account.id "Vor dem Stichtag wird das Recht aus der neuen Regel gestützt" (access.available oldBeforeReform)],
  exampleCase "675f-ZAHLUNGSVORGANG-UND-AUFTRAG" "Der Rechtsgrund der Geldübermittlung ist offen. Der Zahler erteilt eine Weisung über den Zahlungsempfänger." [
    branch "vorgang" [paymentSource] transaction.id "Der Geldfluss erfüllt den Begriff des Zahlungsvorgangs trotz offenem Grundgeschäft" transaction.qualifies,
    branch "auftrag" [orderSource] newOrder.id "Die Weisung des Zahlers an seinen Zahlungsdienstleister ist ein Zahlungsauftrag" (newOrder.qualifies transaction pendingSingle),
    branch "kein-geldfluss" [paymentSource] notExecuted.id "Die abgelehnte Überweisung ist bereits als Geldfluss bewirkt" notExecuted.qualifies,
    branch "auftrag-ohne-vollzug" [orderSource] newOrder.id "Die konkrete Weisung ist auch ohne tatsächliche Ausführung ein Zahlungsauftrag"
      (newOrder.qualifies notExecuted pendingSingle),
    branch "fremder-absender" [orderSource] newOrder.id "Eine bloße Weisung des Händlers ohne Weisung des Zahlers ist derselbe Zahlungsauftrag"
      (({newOrder with issuer := "Anderer Händler"} : Order).qualifies transaction single)],
  exampleCase "675f-ENTGELT-UND-NEBENKOSTEN" "Zwei belegte Entgelte betreffen eine Hauptleistung und eine gesondert gesetzlich geprüfte, zulässige Nebenleistung." [
    branch "hauptentgelt" [feesSource] mainFee.item "Das wirksam vereinbarte Hauptleistungsentgelt ist geschuldet" (mainFee.amountOwed framework).1,
    branch "nebenentgelt" [ancillarySource,costsSource] incidental.item "Der ausdrücklich zugelassene und angemessen vereinbarte Nebenaufwand ist geschuldet"
      (incidental.amountOwed framework).1,
    branch "ohne-zulassung" [ancillarySource] incidental.item "Vereinbarung allein reicht für das Nebenentgelt"
      (({incidental with basis := .ancillary .disallowed} : Fee).ancillaryDuty framework),
    branch "kosten-offen" [costsSource] incidental.item "Bei offenen tatsächlichen Kosten ist dieselbe Gebühr geschuldet"
      (({incidental with actualCostsCents := .unknown} : Fee).ancillaryDuty framework)],
  exampleCase "675f-ENTGELT-GRENZEN" "Die Akte setzt für denselben Vertragsschluss zwei Zeitmarken an. Als vermeintlicher Gebührenrechtsgrund werden ein Verbot, die allgemeine Zulassungsschwelle und eine begrenzte Ersatzbefugnis verglichen." [
    branch "datumswiderspruch" [feesSource] mainFee.item "Ein belegter Entgeltanspruch besteht trotz widersprüchlicher Einträge zum selben Vertragsereignis"
      (contradictoryDate.amountOwed framework).1,
    branch "ausloesungswiderspruch" [ancillarySource] incidental.item "Eine gesonderte Auslösung der Gebühr mit widersprüchlicher Zeit für den Vertragsschluss trägt den Betrag"
      (disputedTrigger.amountOwed framework).1,
    branch "null-entgelt" [feesSource] mainFee.item "Bei ausdrücklich unentgeltlicher Hauptleistung besteht dennoch eine Pflicht zur Entrichtung eines Entgelts"
      ({mainFee with amountCents := .found 0}.mainDuty framework),
    branch "kuendigungsentgelt" [ancillarySource] terminationFee.item "§ 675h Abs. 4 trägt als gesetzliche Erlaubnis ein Entgelt für die Kündigung"
      (terminationFee.ancillaryDuty framework),
    branch "eigenzitat" [ancillarySource] circularFee.item "Die Verweisung auf eine eigenständige Zulassung erlaubt sich selbst das Entgelt"
      (circularFee.ancillaryDuty framework),
    branch "ersatz-obergrenze" [ancillarySource,costsSource] impossibleReplacementFee.item "Für Instrumentenersatz steht ein über den zugeordneten unmittelbaren Ersatzkosten liegender Betrag zu"
      (impossibleReplacementFee.ancillaryDuty framework)],
  exampleCase "675f-ANREIZ-DES-EMPFAENGERS" "Ein Vertrag soll dem Zahlungsempfänger Rabatt oder eine Sachprämie für die Zahlung mit Instrument C-20 verbieten." [
    branch "rabatt" [incentiveSource] bannedDiscount.clause "Der Ausschluss des Rabatts ist für diesen Rahmenvertrag untersagt" (bannedDiscount.prohibited payeeFramework),
    branch "sachpraemie" [incentiveSource] bannedDiscount.clause "Auch der Ausschluss des anderen Anreizes ist untersagt"
      (({bannedDiscount with incentive := .otherBenefit} : IncentiveExclusion).prohibited payeeFramework),
    branch "zuschlag" [incentiveSource] bannedDiscount.clause "Diese Regel erfasst auch den Ausschluss eines Zuschlags"
      (({bannedDiscount with incentive := .surcharge} : IncentiveExclusion).prohibited payeeFramework)]]

def package : Package := ⟨"payment-service-agreements","Zahlungsdiensteverträge, Drittzugang und Entgelte nach § 675f BGB",cases⟩

end GermanLegalLean.BGB.PaymentServiceAgreementsCases
