import GermanLegalLean.Statutes.BGB.PackageTravelReplacementServices
import GermanLegalLean.Statutes.BGB.PackageTravelDefectsCases

namespace GermanLegalLean.BGB.PackageTravelCureCases

open PackageTravelContracts (caseFor finding)
open PackageTravelContractCases (tick event rider openIssue)
open PackageTravelUnilateralChangesCases (expedition booking delivery)
open PackageTravelDefectsCases (hotelDue inaccessible)
open PackageTravelCure
open PackageTravelReplacementServices

def problem : DefectCase := ⟨"Reisemangel M3",inaccessible⟩
def asked : Nat := hotelDue + 300
def endOfPeriod : Nat := hotelDue + 1200
def selfHelpTime : Nat := hotelDue + 1800
def ordinaryRequest : CureRequest := ⟨
  ⟨delivery "Aufforderung mit Abhilfefrist A4" expedition.traveller rider.organiser (asked - 30) asked,.unknown⟩,
  problem.id,.yes⟩
def mediatorRequest : CureRequest := {ordinaryRequest with
  notice := ⟨delivery "Aufforderung an Vermittler A5" expedition.traveller "Reisevermittler V5" (asked - 30) asked,.yes⟩}
def fixedPeriod : CureDeadline :=
  ⟨rider.id,problem.id,ordinaryRequest.notice,.yes,.found (tick endOfPeriod),.yes⟩
def noGrounds : RefusalGrounds :=
  ⟨rider.id,problem.id,.found (tick hotelDue),.found expedition.asOf,.yes,.no,.no,.yes,.yes⟩
def impossible : RefusalGrounds := {noGrounds with cureImpossible := .yes}
def tooExpensive : RefusalGrounds := {noGrounds with assessedDisproportionateCost := .yes}
def unassessedExpense : RefusalGrounds := {tooExpensive with assessmentConsidersValueOfTheAffectedService := .unknown}
def stillMissing : RemainingDefect := ⟨rider.id,problem.id,tick selfHelpTime,.yes⟩
def travellerMeasure : SelfCure := ⟨"Ersatzweise Hilfeleistung X2",.expired ordinaryRequest fixedPeriod,stillMissing,
  .found (event "Ersatzweise Hilfeleistung X2" selfHelpTime),.yes⟩
def warranted : Expense := ⟨rider.id,problem.id,travellerMeasure.id,"Hilfsaufwand H1",.found 5500,.found 4200,.yes⟩
def refuseNow : RefusalNotice := ⟨
  delivery "Ablehnung der Abhilfe" rider.organiser expedition.traveller (asked + 200) (asked + 220),problem.id,.yes⟩
def immediate : SelfCure :=
  {travellerMeasure with route := .immediate (.found ordinaryRequest) .yes}
def thoughRefused : SelfCure :=
  {travellerMeasure with route := .refused ordinaryRequest refuseNow}

def replacements : ReplacementDuty := ⟨problem,impossible,.yes⟩
def alternateOffer : AlternativeOffer := ⟨
  delivery "Reiseleistung ersatzweise angeboten L4" rider.organiser expedition.traveller
    (hotelDue + 1500) (hotelDue + 1560),problem.id,["Bezeichnete Ersatzunterkunft"],.yes,.yes⟩
def lesser : ServiceComparison := ⟨rider.id,alternateOffer.declaration.issued.name,.found .inferior,.yes⟩
def sameQuality : ServiceComparison := {lesser with quality := .found .equivalent}
def insufficient : PriceRelief := .offered alternateOffer.declaration.issued.name (.found 2500) .no
def appropriate : PriceRelief := .offered alternateOffer.declaration.issued.name (.found 5800) .yes
def reject : DeclinesReplacement := ⟨
  ⟨delivery "Ablehnung konkreter Ersatzleistung" expedition.traveller rider.organiser
    (hotelDue + 1800) (hotelDue + 1860),.unknown⟩,
  alternateOffer.declaration.issued.name,.yes,.unknown⟩
def cannotOffer : AlternativesUnavailable := ⟨rider.id,problem.id,.found (tick (hotelDue + 1600)),.yes⟩
def taken : ReplacementUse := .accepted alternateOffer.declaration.issued.name
  ⟨delivery "Annahme der anderen Unterbringung" expedition.traveller rider.organiser
    (hotelDue + 1600) (hotelDue + 1630),.unknown⟩ .yes .unknown
def performed : ReplacementUse := .provided rider.id alternateOffer.declaration.issued.name
  (event "Die bezeichnete alternative Unterkunft ist verschafft" (hotelDue + 1900)) .yes
def notTaken : ReplacementUse := .declined alternateOffer.declaration.issued.name .yes

set_option maxRecDepth 4096
set_option maxHeartbeats 60000000

theorem provisos_for_refusal_distinguish_assessed_costs_impossibility_and_unrelated_evidence :
    (ordinaryRequest.cureOwed problem noGrounds booking expedition).established ∧
    (mediatorRequest.cureOwed problem noGrounds booking expedition).established ∧
    openIssue ({mediatorRequest with notice.receiptByMediatorEstablishedUnder651vFour := .unknown}.cureOwed
      problem noGrounds booking expedition) ∧
    (ordinaryRequest.mayRefuse problem impossible booking expedition).established ∧
    (ordinaryRequest.mayRefuse problem tooExpensive booking expedition).established ∧
    (ordinaryRequest.cureOwed problem tooExpensive booking expedition).established false ∧
    openIssue (ordinaryRequest.mayRefuse problem unassessedExpense booking expedition) ∧
    openIssue (ordinaryRequest.cureOwed problem {noGrounds with defect := "Fremder Mangel"} booking expedition) :=
  by decide

theorem expired_time_wrongful_refusal_or_urgency_can_have_different_paths_to_self_help :
    (travellerMeasure.lawfullyCarriedOut problem noGrounds booking expedition).established ∧
    (travellerMeasure.lawfullyCarriedOut problem impossible booking expedition).established false ∧
    (thoughRefused.lawfullyCarriedOut problem noGrounds booking expedition).established ∧
    (thoughRefused.lawfullyCarriedOut problem impossible booking expedition).established false ∧
    (immediate.lawfullyCarriedOut problem noGrounds booking expedition).established ∧
    openIssue ({immediate with route := .immediate .unknown .yes}.lawfullyCarriedOut problem noGrounds booking expedition) ∧
    (travellerMeasure.availableAt problem noGrounds booking expedition (tick endOfPeriod)).established false ∧
    ({travellerMeasure with unresolved.notCuredByTheOrganiserThroughThatTime := .no}.lawfullyCarriedOut
      problem noGrounds booking expedition).established false ∧
    openIssue (travellerMeasure.lawfullyCarriedOut problem
      {noGrounds with proofAppliesFrom := .found (tick (selfHelpTime + 10))} booking expedition) := by decide

theorem recoverable_expenses_depend_on_actual_and_necessary_outlay :
    warranted.maximumCents travellerMeasure problem noGrounds booking expedition = some 4200 ∧
    ({warranted with actualCents := .found 3800}.maximumCents travellerMeasure problem noGrounds booking expedition) = some 3800 ∧
    ({warranted with incurredForThatAction := .no}.recoverable travellerMeasure problem noGrounds booking expedition).established false ∧
    ({warranted with fromAction := "Fremde Maßnahme"}.recoverable travellerMeasure problem noGrounds booking expedition).established false ∧
    openIssue ({warranted with necessaryCents := .unknown}.recoverable travellerMeasure problem noGrounds booking expedition) :=
  by decide

theorem substantial_defect_and_proved_right_to_refuse_control_replacement_proposal :
    (replacements.owed booking expedition).established ∧
    (alternateOffer.complies booking expedition replacements).established ∧
    ({replacements with refusal := noGrounds}.owed booking expedition).established false ∧
    ({replacements with substantialPartOfPackageAffected := .no}.owed booking expedition).established false ∧
    (lesser.reducedPriceOfferRequired alternateOffer replacements booking expedition).established ∧
    (sameQuality.reducedPriceOfferRequired alternateOffer replacements booking expedition).established false ∧
    openIssue ({lesser with quality := .unknown}.reducedPriceOfferRequired alternateOffer replacements booking expedition) :=
  by decide

theorem an_inferior_optional_replacement_requires_a_price_offer_but_no_decrease_for_an_effectively_declined_option :
    (lesser.reducedPriceOfferRequired alternateOffer replacements booking expedition).established ∧
    (lesser.decreaseOwed alternateOffer taken replacements booking expedition).established ∧
    (lesser.decreaseOwed alternateOffer performed replacements booking expedition).established ∧
    (lesser.decreaseOwed alternateOffer notTaken replacements booking expedition).established false ∧
    (sameQuality.decreaseOwed alternateOffer taken replacements booking expedition).established false ∧
    openIssue (lesser.decreaseOwed alternateOffer .unknown replacements booking expedition) :=
  by decide

theorem unjustified_or_unavailable_alternatives_trigger_distinct_routes_to_closeout :
    (lesser.mayDecline alternateOffer insufficient replacements booking expedition).established ∧
    (lesser.mayDecline alternateOffer appropriate replacements booking expedition).established false ∧
    ({sameQuality with comparableToContractedServices := .no}.mayDecline
      alternateOffer .unknown replacements booking expedition).established ∧
    (reject.operative alternateOffer lesser insufficient replacements booking expedition).established ∧
    ((FollowOnRoute.entitledRefusal reject alternateOffer lesser insufficient).section651lTwoAndThree
      replacements booking expedition).established ∧
    ((FollowOnRoute.impossibleOffer cannotOffer).section651lTwoAndThree replacements booking expedition).established ∧
    ((FollowOnRoute.impossibleOffer {cannotOffer with legallyUnableToOfferAlternatives := .no}).section651lTwoAndThree
      replacements booking expedition).established false ∧
    openIssue (lesser.mayDecline alternateOffer .unknown replacements booking expedition) := by decide

private def cureCase (id description : String) (request : CureRequest) (g : RefusalGrounds) : PackageCase :=
  caseFor expedition id description [
    finding expedition "organiser-must-cure-this-defect" [cureSource]
      "Der Veranstalter muss den konkret beanstandeten Reisemangel beseitigen."
      (request.cureOwed problem g booking expedition),
    finding expedition "organiser-may-refuse-on-a-specific-exception" [restrictedRefusalSource,impossibleSource,disproportionateSource]
      "Für die konkret verlangte Abhilfe besteht ein festgestellter Verweigerungsgrund."
      (request.mayRefuse problem g booking expedition)]

private def selfCase (id description : String) (s : SelfCure) (g : RefusalGrounds) (e : Expense := warranted) : PackageCase :=
  caseFor expedition id description [
    finding expedition "remedy-by-traveller-lawful" [selfCureSource,noPeriodSource]
      "Die vorgenommenen eigenen Maßnahmen sind bei abgelaufener angemessener Frist oder einem gesetzlichen Grund ohne Frist zulässig."
      (s.lawfullyCarriedOut problem g booking expedition),
    finding expedition "necessary-actual-expense-recoverable" [selfCureSource]
      ((e.maximumCents s problem g booking expedition).elim "Ersatz ist nur in der tatsächlich entstandenen und erforderlichen Höhe begründet."
        (fun cents => s!"Die konkret ersatzfähigen Aufwendungen betragen {cents} Cent."))
      (e.recoverable s problem g booking expedition)]

private def altCase (id description : String) (d : ReplacementDuty) (q : ServiceComparison)
    (p : PriceRelief) (route : FollowOnRoute) (applied : ReplacementUse := .unknown) : PackageCase :=
  caseFor expedition id description [
    finding expedition "organiser-must-offer-appropriate-replacement-services" [alternativeSource]
      "Der Veranstalter muss zum Ausgleich des erheblichen betroffenen Teilumfangs angemessene andere Reiseleistungen anbieten."
      (d.owed booking expedition),
    finding expedition "offered-inferior-alternative-requires-proposed-decrease" [reductionSource]
      "Mit dieser minderwertigen Ersatzleistung muss die angemessene Preisherabsetzung gewählt werden können."
      (q.reducedPriceOfferRequired alternateOffer d booking expedition),
    finding expedition "effective-inferior-replacement-requires-price-decrease" [reductionSource]
      "Für die wirksam gewählte oder tatsächlich erbrachte minderwertige Ersatzleistung ist die Preisherabsetzung geschuldet."
      (q.decreaseOwed alternateOffer applied d booking expedition),
    finding expedition "traveller-may-decline-this-replacement" [declineSource]
      "Fehlende Vergleichbarkeit oder nicht angemessene Herabsetzung geben ein Recht zur Ablehnung dieser Ersatzleistung."
      (q.mayDecline alternateOffer p d booking expedition),
    finding expedition "relevant-termination-effects-apply-without-giving-notice" [closeoutSource]
      "Die Rechtsfolgen nach § 651l Abs. 2 und 3 sind durch die bezeichnete Ersatzleistungsfolge eröffnet."
      (route.section651lTwoAndThree d booking expedition)]

def cases : List PackageCase := [
  cureCase "651k-ABHILFE-NACH-VERLANGEN" "Der Veranstalter erhält ein konkretes Abhilfeverlangen und hat keinen gesetzlichen Verweigerungsgrund."
    ordinaryRequest noGrounds,
  cureCase "651k-ABHILFEVERLANGEN-BEIM-VERMITTLER" "Die Erklärung wird einem für diese Reise empfangsberechtigten Vermittler zugerechnet."
    mediatorRequest noGrounds,
  cureCase "651k-VERWEIGERUNG-UNMOEGLICH" "Im maßgeblichen Zeitraum ist die Beseitigung des konkreten Mangels unmöglich."
    ordinaryRequest impossible,
  cureCase "651k-VERWEIGERUNG-UNVERHAELTNISMAESSIG" "Ausmaß und Wert werden für sämtliche Abhilfemöglichkeiten geprüft. Die Abhilfe wäre unverhältnismäßig teuer."
    ordinaryRequest tooExpensive,
  cureCase "651k-VERWEIGERUNG-WERT-OFFEN" "Der vertragliche Wert des betroffenen Reiseanteils wurde in der Prüfung nicht festgelegt."
    ordinaryRequest unassessedExpense,
  selfCase "651k-SELBSTABHILFE-NACH-FRISTABLAUF" "Die bestimmte angemessene Frist verstreicht ohne Beseitigung. Erforderlich waren 42 Euro."
    travellerMeasure noGrounds,
  selfCase "651k-UNZULAESSIG-WEGEN-GERECHTFERTIGTER-VERWEIGERUNG" "Trotz verstrichener Frist kann der Veranstalter die Abhilfe aus gesetzlichen Gründen verweigern."
    travellerMeasure impossible,
  selfCase "651k-SELBSTABHILFE-NACH-UNBERECHTIGTER-VERWEIGERUNG" "Nach dem konkreten Verlangen weigert sich der Veranstalter ohne gesetzlichen Verweigerungsgrund."
    thoughRefused noGrounds,
  selfCase "651k-SOFORTIGE-ABHILFE-NOTWENDIG" "Ein bekanntes Abhilfeverlangen genügt wegen des sofortigen Handlungsbedarfs ohne Fristsetzung."
    immediate noGrounds,
  selfCase "651k-SOFORTIGE-ABHILFE-VERLANGEN-OFFEN" "Sofortmaßnahmen sind notwendig. Ein Abhilfeverlangen ist im Fall nicht belegt."
    {immediate with route := .immediate .unknown .yes} noGrounds,
  selfCase "651k-AUFWAND-ERFORDERLICHE-HOEHE-OFFEN" "Die Selbstabhilfe ist zulässig. Der rechtlich notwendige Teil der Position bleibt offen."
    travellerMeasure noGrounds {warranted with necessaryCents := .unknown},
  altCase "651k-ERSATZLEISTUNG-MINDERWERTIG-ABGELEHNT" "Der Veranstalter darf die unmittelbare Beseitigung verweigern. Reisender lehnt den minderwertigen Ersatz wegen zu geringer Preisreduzierung ab."
    replacements lesser insufficient (.entitledRefusal reject alternateOffer lesser insufficient) notTaken,
  altCase "651k-ANGEMESSENE-PREISERMAESSIGUNG" "Die Reisende nimmt die minderwertige Ersatzleistung an. Die Preisermäßigung wird unter den geprüften Voraussetzungen geschuldet."
    replacements lesser appropriate .unknown taken,
  altCase "651k-ERSATZLEISTUNG-OHNE-BELEG-DER-ANNAHME" "Das minderwertige Ersatzangebot braucht eine angebotene Preisherabsetzung. Ob die Ersatzleistung wirksam gewählt oder erbracht wird, bleibt offen."
    replacements lesser appropriate .unknown,
  altCase "651k-ERSATZLEISTUNG-NICHT-VERGLEICHBAR" "Eine gleichwertige Gesamtbeurteilung lässt die fehlende Vergleichbarkeit der angebotenen Einzelleistungen unberührt."
    replacements {sameQuality with comparableToContractedServices := .no} .unknown
    (.entitledRefusal reject alternateOffer {sameQuality with comparableToContractedServices := .no} .unknown),
  altCase "651k-ERSATZLEISTUNG-UNMOEGLICH" "Der Veranstalter kann die Mangelbeseitigung verweigern und keine Ersatzleistungen anbieten."
    replacements lesser .unknown (.impossibleOffer cannotOffer),
  altCase "651k-ERSATZLEISTUNG-TEILUMFANG-OFFEN" "Ob der Mangel einen erheblichen Teil der ursprünglich geschuldeten Leistungen betrifft, ist offen."
    {replacements with substantialPartOfPackageAffected := .unknown} lesser insufficient .unknown]

end GermanLegalLean.BGB.PackageTravelCureCases
