import GermanLegalLean.Statutes.BGB.CommunityDivisionMethod

namespace GermanLegalLean.BGB.CommunityDivisionMethodCases

open FamilySupport MarriageContracts MarriageContractCare MarriageContractEffects
open CommunityAssetHoldings CommunityAssetAdministration CommunityLiquidation
open CommunityLiquidationAssets CommunityLiquidationBalances CommunityDivisionMethod
open MarriageImpediments (Key)

private def spouses : Key := ⟨"Ehe Z74","Hanna Fuchs","Kai Bender"⟩
private def couple : Couple := ⟨spouses,150,730,.yes,.yes,.no⟩
private def contract : MarriageContracts.Contract :=
  ⟨spouses,"Ehevertrag T9",.known 150,730,.existing couple,.yes,.yes⟩
private def terms : Terms := ⟨contract.id,"Gütergemeinschaft H9",.yes,[.chooseCommunity],.yes⟩
private def record : JointRecording := ⟨contract.id,"Termin X7","Notarin D2","Urkunde H49",
  ⟨spouses.first,spouses.first,"Termin X7",.known 150,.yes⟩,⟨spouses.second,spouses.second,"Termin X7",.known 150,.yes⟩,.yes⟩
private def participates (person : String) : SpouseParticipation :=
  ⟨person,person,.personally,⟨some 44,.no,.no,.no,.no,.no⟩,.noneApplicable .yes⟩
private def agreement : OperativeAgreement := ⟨contract,terms,.jointNotarial record,participates spouses.first,participates spouses.second,
  .noRestrictiveReferrals .yes,.known 190,.yes,.yes,.yes⟩
private def former : Community := ⟨agreement,350,.yes⟩
private def remaining : UndividedPool := ⟨former,.known 410,.yes,.yes,none⟩
private def settlement : SettlementContext := ⟨⟨agreement,640,.no⟩,remaining,.formerSpouses .yes⟩
private def payments : SettlementPlan := ⟨settlement,.paymentOfPoolLiabilities,.noDeparture .yes⟩
private def distribution : SettlementPlan := ⟨settlement,.divisionOfSurplus,.noDeparture .yes⟩
private def form : SettlementPlan := ⟨settlement,.formOfPartition,.noDeparture .yes⟩
private def cleanLedger : LiabilityAccount := ⟨payments,[],.yes,.yes⟩
private def surplus : SurplusReview := ⟨distribution,cleanLedger,20000,.noneOwed .yes,.noneOwed .yes,.yes⟩
private def remainder : DivisionObject := ⟨form,.statutory surplus,"Satz technischer Werkzeuge",.movable,.yes⟩
private def method : MethodReview := ⟨remainder,spouses.first,.yes,.yes,.no,.unknown,none,none⟩
private def sale : MethodReview := {method with equalKindPartsInCorrespondingSharesWithoutLoss := .no}
private def onlyInternal : MethodReview := {sale with dispositionToThirdPartyForbidden := .yes}
private def plot : MethodReview := {sale with object.item := "Flurstück 6",object.kind := .property}
private def uncertainNature : MethodReview := {sale with equalKindPartsInCorrespondingSharesWithoutLoss := .unknown}
private def claim : MethodReview := {sale with
  object.item := "Darlehensforderung N3"
  object.kind := .receivable
  receivableMayPresentlyBeCollected := .yes}
private def initial : SaleAttempt := ⟨remainder.item,.known 515,.yes,.failed,.yes⟩
private def second : SaleAttempt := ⟨remainder.item,.known 590,.yes,.failed,.yes⟩
private def repeated : MethodReview :=
  {sale with firstSale := some initial,repetition := some ⟨spouses.first,.known 550,second,.yes,.yes⟩}
private def repeatedSuccessfully : MethodReview :=
  {repeated with repetition := some ⟨spouses.first,.known 550,{second with outcome := .succeeded},.yes,.yes⟩}
private def newlyCollectible : MethodReview := {claim with
  firstSale := some {initial with object := claim.object.item}
  repetition := some ⟨spouses.first,.known 550,{second with object := claim.object.item},.yes,.yes⟩}
private def costsAfterCompletedDivision : MethodReview := {newlyCollectible with
  object.plan.context.undivided.unpartitionedPoolStillExists := .no
  object.stillAssignedToThisSurplus := .no}
private def purportedAttemptAfterDivision : MethodReview := {repeated with
  repetition := some ⟨spouses.first,.known 550,{second with surplusStillUndividedAtAttempt := .no},.yes,.yes⟩}
private def differentPortions : SettlementAgreement :=
  ⟨"Verteilungsvereinbarung A74",contract.id,.known 560,[.divisionOfSurplus],.yes,.yes⟩
private def alternateDistribution : MethodReview := {method with
  object.surplus := .agreed { distribution with alternatives := .identified differentPortions .yes } .yes}
private def differentProcedure : SettlementAgreement := {differentPortions with areas := [.formOfPartition]}
private def alternateMethod : MethodReview := {method with object.plan.alternatives := .identified differentProcedure .yes}
private def onlyForDifferentObject : MethodReview := {method with
  object.plan.alternatives := .limitedTo differentProcedure [.divisionObject "Einzelne Werkzeugmaschine A"] .yes}
private def onlyForThisObject : MethodReview := {method with
  object.plan.alternatives := .limitedTo differentProcedure [.divisionObject remainder.item] .yes}

private def exclusive : TakeoverReview := ⟨{remainder with item := "Nur persönlich benutztes Arbeitsgerät N5"},spouses.first,
  .personalUse .yes,10500,.yes,700,.known 670,.yes⟩
private def ownContribution : TakeoverReview :=
  {exclusive with
    object.item := "Der Ehefrau vor Beginn gehörender Tisch"
    basis := .contributed spouses.first .yes
    exercise := {}
    legallyCompletedThisTakeover := .unknown
    legallyRelevantValueAscertained := .unknown}
private def acquiredVia (route : PrivilegedOrigin) : TakeoverReview :=
  {ownContribution with
    object.item := "Gegenstand begünstigten Erwerbs"
    basis := .acquired spouses.first route (.known 340) .yes}

private def status (branches : List (Branch String)) (id : String) : Guard :=
  (branches.find? (fun b => b.id == id)).map (·.guard) |>.getD .bottom
private def supported (branches : List (Branch String)) (id : String) : Bool := (status branches id).established
private def refuted (branches : List (Branch String)) (id : String) : Bool := (status branches id).established false
private def openGuard (g : Guard) : Bool := !g.established && !g.established false

set_option maxRecDepth 43000
set_option maxHeartbeats 90000000

theorem division_of_verified_surplus_in_kind_displaces_sale_but_not_the_lot_rule :
    surplus.shareDetermined.established ∧
    supported method.rules "teilung-in-natur-bei-wertgleicher-zerlegbarkeit" ∧
    supported method.rules "gleiche-teile-werden-durch-das-los-zugeteilt" ∧
    refuted method.rules "pfandverkaufsverfahren-zur-teilung" ∧
    openGuard (status uncertainNature.rules "pfandverkaufsverfahren-zur-teilung") ∧
    refuted ({method with partsOfEqualValueAndKind := .no}.rules) "gleiche-teile-werden-durch-das-los-zugeteilt" ∧
    supported alternateDistribution.rules "teilung-in-natur-bei-wertgleicher-zerlegbarkeit" ∧
    supported onlyForDifferentObject.rules "teilung-in-natur-bei-wertgleicher-zerlegbarkeit" ∧
    refuted onlyForThisObject.rules "teilung-in-natur-bei-wertgleicher-zerlegbarkeit" ∧
    refuted alternateMethod.rules "teilung-in-natur-bei-wertgleicher-zerlegbarkeit" := by
  decide

theorem sale_mode_and_collection_follow_object_type_and_legal_restrictions :
    supported sale.rules "pfandverkaufsverfahren-zur-teilung" ∧
    supported plot.rules "grundstueck-durch-zwangsversteigerung-verwerten" ∧
    refuted plot.rules "pfandverkaufsverfahren-zur-teilung" ∧
    supported onlyInternal.rules "versteigerung-unter-den-beteiligten-der-auseinandersetzung" ∧
    refuted onlyInternal.rules "pfandverkaufsverfahren-zur-teilung" ∧
    supported claim.rules "einziehbare-forderung-darf-nicht-verkauft-werden" ∧
    supported claim.rules "einziehbare-forderung-gemeinschaftlich-einziehen" ∧
    refuted claim.rules "pfandverkaufsverfahren-zur-teilung" ∧
    supported ({claim with receivableMayPresentlyBeCollected := .no}.rules) "pfandverkaufsverfahren-zur-teilung" ∧
    openGuard (status ({claim with receivableMayPresentlyBeCollected := .unknown}.rules) "pfandverkaufsverfahren-zur-teilung") := by
  decide

theorem failed_repeat_costs_bind_the_request_to_the_participant_and_the_order_of_events :
    repeated.repetitionAllowed.established ∧ repeated.repeatSaleCosts.established ∧
    repeatedSuccessfully.repetitionAllowed.established ∧ repeatedSuccessfully.repeatSaleCosts.established false ∧
    ({repeated with repetition := some ⟨"Unbeteiligte Person",.known 550,second,.yes,.no⟩}.repeatSaleCosts).established false ∧
    ({repeated with repetition := some ⟨spouses.first,.known 595,second,.yes,.yes⟩}.repeatSaleCosts).established false ∧
    (newlyCollectible.repetitionAllowed).established false ∧ newlyCollectible.repeatSaleCosts.established ∧
    (newlyCollectible.rules.find? (fun b => b.id == "kosten-erfolgloser-wiederholung-traegt-antragsteller")).any
      (fun b => b.eventAt == some 590) = true ∧
    costsAfterCompletedDivision.repeatSaleCosts.established ∧
    costsAfterCompletedDivision.repetitionAllowed.established false ∧
    purportedAttemptAfterDivision.repeatSaleCosts.established false ∧
    openGuard ({repeated with firstSale := none}.repetitionAllowed) := by
  decide

theorem exclusive_personal_use_and_completion_are_independent_of_valuation_and_timed :
    exclusive.mayTakeAgainstValue.established ∧ exclusive.owesValue.established ∧
    ({exclusive with basis := .personalUse .no}.mayTakeAgainstValue).established false ∧
    ({exclusive with object.kind := .receivable}.mayTakeAgainstValue).established false ∧
    ({exclusive with assessment := 660}.owesValue).established false ∧
    ({exclusive with exercise := .known 620}.owesValue).established false ∧
    ({exclusive with legallyRelevantValueAscertained := .unknown}.mayTakeAgainstValue).established ∧
    openGuard ({exclusive with legallyRelevantValueAscertained := .unknown}.owesValue) := by
  decide

theorem contributed_item_belongs_to_the_entitlement_of_its_own_contributor :
    ownContribution.mayTakeAgainstValue.established ∧ openGuard ownContribution.owesValue ∧
    ({ownContribution with spouse := spouses.second}.mayTakeAgainstValue).established false ∧
    openGuard ({ownContribution with object.stillAssignedToThisSurplus := .unknown}.mayTakeAgainstValue) := by
  decide

theorem privileged_acquisitions_are_checked_within_the_concrete_community_period :
    ([.inheritance,.legacy,.futureInheritance,.gift,.endowment] : List PrivilegedOrigin).all
      (fun origin => (acquiredVia origin).mayTakeAgainstValue.established) = true ∧
    ({acquiredVia .gift with basis := .acquired spouses.first .gift (.known 430) .yes}.mayTakeAgainstValue).established false ∧
    ({acquiredVia .gift with basis := .acquired spouses.first .gift (.known 180) .yes}.mayTakeAgainstValue).established false ∧
    openGuard ({acquiredVia .gift with basis := .acquired spouses.first .gift (.known 410) .yes}.mayTakeAgainstValue) := by
  decide

private def demo (id story : String) (branches : List (Branch String)) (time : Tick := 640) : PackageCase :=
  ⟨"TEM-" ++ id,story,branches,some time,[],[]⟩

def cases : List PackageCase := [
  demo "TEILUNG-IN-NATUR-UND-LOS" "Werkzeuge aus einem bestätigten Überschuss können in zwei gleichartige und gleichwertige Teile ohne Wertverlust geteilt werden."
    method.rules,
  demo "NATURALTEILBARKEIT-OFFEN" "Ob sich die Werkzeuge ohne Wertminderung in gleichartige Teile zerlegen lassen, steht noch nicht fest."
    uncertainNature.rules,
  demo "PFANDVERKAUFSWEG" "Der bewegliche Gegenstand kann nicht wertwahrend in Natur geteilt werden. Ein Verkauf an Dritte ist zulässig."
    sale.rules,
  demo "GRUNDSTUECK-ZWANGSVERSTEIGERUNG" "Das Grundstück kann nicht in gleichartige, den Anteilen entsprechende Stücke geteilt werden."
    plot.rules,
  demo "VERSTEIGERUNG-NUR-INTERN" "Eine Veräußerung an Dritte ist für den konkreten Gegenstand unstatthaft."
    onlyInternal.rules,
  demo "EINZIEHBARE-FORDERUNG" "Die aus der Gesamtgutsmasse stammende Forderung ist bereits gemeinschaftlich einziehbar."
    claim.rules,
  demo "NOCH-NICHT-EINZIEHBARE-FORDERUNG" "Die aus der Gesamtgutsmasse stammende Forderung ist bestätigt noch nicht einziehbar."
    ({claim with receivableMayPresentlyBeCollected := .no}).rules,
  demo "EINZIEHBARKEIT-OFFEN" "Die Forderung steht fest. Die für Einziehung und Verkauf maßgebliche Einziehbarkeit ist noch nicht beurteilt."
    ({claim with receivableMayPresentlyBeCollected := .unknown}).rules,
  demo "ERNEUTER-VERKAUFSVERSUCH-FEHLGESCHLAGEN" "Der erste Verkaufsversuch scheiterte an Tag 515. Hanna beantragte die Wiederholung an Tag 550. Auch dieser Versuch blieb an Tag 590 erfolglos."
    repeated.rules,
  demo "ERNEUTER-VERKAUFSVERSUCH-ERFOLGREICH" "Der auf Hannas Verlangen zunächst zulässige zweite Versuch war erfolgreich."
    repeatedSuccessfully.rules,
  demo "HEUTE-EINZIEHBAR-FRUEHERE-WIEDERHOLUNGSKOSTEN" "Die Forderung war beim ersten und zweiten rechtmäßigen Verkaufsversuch noch nicht einziehbar. Beide Versuche scheiterten. Am heutigen Stichtag kann die Forderung eingezogen werden."
    newlyCollectible.rules,
  demo "SPAETER-GETEILT-FRUEHERE-WIEDERHOLUNGSKOSTEN" "Die Teilung ist inzwischen abgeschlossen. Beide rechtmäßigen Verkaufsversuche gehörten noch zum damaligen ungeteilten Bestand. Die frühere Kostenentstehung bleibt mit Tag 590 feststellbar."
    costsAfterCompletedDivision.rules,
  demo "ABWEICHENDE-VERTEILUNG-GESETZLICHER-TEILUNGSWEG" "Die wirksame Vereinbarung regelt abweichende Anteile, lässt den gesetzlichen Verwertungs- und Teilungsweg aber bestehen."
    alternateDistribution.rules,
  demo "TEILUNGSWEG-ABWEICHEND-VEREINBART" "Die wirksame Vereinbarung regelt gerade den konkreten Teilungsweg abweichend."
    alternateMethod.rules,
  demo "TEILABREDE-BEI-ANDEREM-GEGENSTAND" "Eine wirksame abweichende Vereinbarung nennt genau eine Werkzeugmaschine. Für die übrigen Werkzeuge gilt nach vollständig geprüfter Vereinbarung das Verfahren des § 1477."
    onlyForDifferentObject.rules,
  demo "ARBEITSGERAET-PERSOENLICH-UEBERNOMMEN" "Hanna benutzt dieses Arbeitsgerät ausschließlich persönlich. Die Übernahme an Tag 670 und der maßgebliche Wert von 105 Euro sind bestätigt."
    exclusive.rules 700,
  demo "PERSOENLICHE-UEBERNAHME-WERT-OFFEN" "Hannas ausschließlich persönlich benutztes Arbeitsgerät liegt im Überschuss. Sein für den Wertersatz maßgeblicher Wert steht noch nicht fest."
    ({exclusive with legallyRelevantValueAscertained := .unknown}).rules 700,
  demo "FORDERUNG-KEINE-SACHE-ZUM-PERSOENLICHEN-GEBRAUCH" "Hanna bezeichnet eine Forderung als ausschließlich für sich bestimmt."
    ({exclusive with object.item := "Forderung N4",object.kind := .receivable}).rules 700,
  demo "EIGENEN-TISCH-EINGEBRACHT" "Hanna hat den Tisch eingebracht. Sie kommt als Berechtigte für die Übernahme in Betracht. Ein Vollzug ist noch nicht belegt."
    ownContribution.rules,
  demo "ANDERER-EHEGATTE-HAT-GEGENSTAND-EINGEBRACHT" "Kai möchte den Tisch aufgrund Einbringung übernehmen. Die festgestellte Einbringung erfolgte durch Hanna."
    ({ownContribution with spouse := spouses.second}).rules,
  demo "UEBERNAHME-NACH-ERBFOLGE" "Hanna hat den noch vorhandenen Gegenstand während der Gütergemeinschaft im Erbgang erworben."
    (acquiredVia .inheritance).rules,
  demo "UEBERNAHME-NACH-VERMAECHTNIS" "Hanna hat den Gegenstand während der Gütergemeinschaft aufgrund Vermächtnisses erworben."
    (acquiredVia .legacy).rules,
  demo "UEBERNAHME-MIT-RUECKSICHT-AUF-KUENFTIGES-ERBRECHT" "Hanna hat den noch vorhandenen Gegenstand im Vorgriff auf ihr künftiges Erbrecht erworben."
    (acquiredVia .futureInheritance).rules,
  demo "UEBERNAHME-NACH-SCHENKUNG" "Die Schenkung an Hanna erfolgte während der Gütergemeinschaft. Der geschenkte Gegenstand ist noch Teil der zu teilenden Masse."
    (acquiredVia .gift).rules,
  demo "UEBERNAHME-NACH-AUSSTATTUNG" "Die zugeordnete Ausstattung hat Hanna während der Gütergemeinschaft erhalten."
    (acquiredVia .endowment).rules,
  demo "SCHENKUNG-ERST-NACH-BEENDIGUNG" "Das Geschenk fiel Hanna an Tag 430 zu. Die Gütergemeinschaft war zu diesem Zeitpunkt bereits seit Tag 410 beendet."
    ({acquiredVia .gift with basis := .acquired spouses.first .gift (.known 430) .yes}).rules]

def package : Package :=
  ⟨"community-division-method","Teilungsweg und Übernahme einzelner Gegenstände (§ 1477 BGB)",cases⟩

end GermanLegalLean.BGB.CommunityDivisionMethodCases
