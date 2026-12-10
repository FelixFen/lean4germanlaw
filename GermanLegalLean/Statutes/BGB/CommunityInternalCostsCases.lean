import GermanLegalLean.Statutes.BGB.CommunityInternalCosts

namespace GermanLegalLean.BGB.CommunityInternalCostsCases

open FamilySupport MarriageContracts MarriageContractCare MarriageContractEffects
open CommunityAssetHoldings CommunitySoleManagement CommunityDebtLiability CommunityInternalDebts CommunityInternalCosts
open MarriageImpediments (Key)

private def spouses : Key := ⟨"Ehe IG19","Franziska Mahler","Oskar Jasmin"⟩
private def couple : Couple := ⟨spouses,200,660,.yes,.yes,.no⟩
private def contract : MarriageContracts.Contract :=
  ⟨spouses,"Ehevertrag J29",.known 200,660,.existing couple,.yes,.yes⟩
private def terms : Terms := ⟨contract.id,"Gütergemeinschaft L8",.yes,[.chooseCommunity],.yes⟩
private def record : JointRecording := ⟨contract.id,"Termin W8","Notarin T78","Urkunde D49",
  ⟨spouses.first,spouses.first,"Termin W8",.known 200,.yes⟩,⟨spouses.second,spouses.second,"Termin W8",.known 200,.yes⟩,.yes⟩
private def participates (person : String) : SpouseParticipation :=
  ⟨person,person,.personally,⟨some 53,.no,.no,.no,.no,.no⟩,.noneApplicable .yes⟩
private def agreement : OperativeAgreement := ⟨contract,terms,.jointNotarial record,participates spouses.first,
  participates spouses.second,.noRestrictiveReferrals .yes,.known 220,.yes,.yes,.yes⟩
private def manager (t : Tick) : SoleManagement :=
  ⟨⟨agreement,t,.yes⟩,.sole spouses.first "Verwaltung A27" .yes,spouses.first,spouses.second⟩
private def outsider := "Dritte Person P33"
private def debt (id : String) : Debt := ⟨manager 400,id,spouses.second,outsider,.yes⟩
private def tort : Tort := ⟨"Verhalten T42",spouses.second,.known 260,.yes,.unknown⟩
private def tortPool : PoolDebtReview := ⟨debt "Deliktsverbindlichkeit U37",.other "Schadensersatz aus unerlaubter Handlung" .yes⟩
private def tortReview : InternalDebtReview := ⟨tortPool,.direct (.tort tort .yes),.ruledOut .yes,.ruledOut .yes⟩
private def criminal : CriminalProceeding :=
  ⟨"Strafakte R42",spouses.second,.known 350,tort,.yes,.yes⟩
private def criminalReview : InternalDebtReview := ⟨
  ⟨debt "Verbindlichkeit aus Strafverfahren H14",.other "Gesetzliche Verpflichtung aus dem Strafverfahren" .yes⟩,
  .direct (.prosecution criminal),.ruledOut .yes,.ruledOut .yes⟩

private def separate : Classification := ⟨(manager 400).community,
  ⟨spouses,contract.id,"Recht B60",spouses.second,"Nicht übertragbares Recht der Eheperson",
    .later (.known 300) .yes,.yes,.no,.yes⟩,[],.yes⟩
private def relatedPool : PoolDebtReview := ⟨debt "Verbindlichkeit S44 aus frühem Rechtsverhältnis",
  .other "Altverbindlichkeit außerhalb der zeitgebundenen Haftungsbeschränkung" .yes⟩
private def relation : PrivateRelationship :=
  ⟨contract.id,separate.asset.id,separate,.known 300,.known 210,.yes,.yes⟩
private def privateReview : InternalDebtReview := ⟨relatedPool,.direct (.privateProperty relation),.ruledOut .yes,.ruledOut .yes⟩
private def usuallyPaid : SpecialCharges := ⟨separate,separate.asset.id,relatedPool.debt.debt,.yes,.yes⟩
private def incomeFinanced : InternalDebtReview := {privateReview with charge := .linked usuallyPaid}
private def businessTime : Tick := 345
private def incurredDuring : PrivateRelationship := {relation with debtIncurred := .known businessTime}
private def privateDuring : InternalDebtReview := {privateReview with ground := .direct (.privateProperty incurredDuring)}
private def enterprise (d : Debt) (time : Tick) (cause : PoolBusinessCause) : PoolBusinessDebt :=
  ⟨d.debt,"Unternehmen für Rechnung des Gesamtguts B63",contract.id,time,cause,.yes,.yes⟩
private def businessDriven : InternalDebtReview :=
  {privateDuring with business := .linked (enterprise relatedPool.debt businessTime .operation)}
private def businessLate : InternalDebtReview :=
  {privateDuring with business := .linked (enterprise relatedPool.debt 400 .operation)}
private def rightLinked : InternalDebtReview :=
  {privateDuring with business := .linked (enterprise relatedPool.debt businessTime (.right separate.asset.id))}
private def possessionLinked : InternalDebtReview :=
  {privateDuring with business := .linked (enterprise relatedPool.debt businessTime (.possession separate.asset.id))}
private def impossiblePrivateStart : PrivateRelationship :=
  {relation with classifiedAsPrivateSince := .known 245,debtIncurred := .known 275}

private def civilCosts : LitigationCost := ⟨"Aktenzeichen G6",.known 385,.yes,.no⟩
private def litigationDebt : PoolDebtReview := ⟨debt "Teil-Kostenpflicht R55",.costs civilCosts⟩
private def connected : LitigatedGround :=
  ⟨civilCosts.docket,{tortPool.debt with independentlyEstablishedDebtAgainstExactlyThisSpouse := .unknown},
    .tort tort .yes,.yes,.yes,.yes⟩
private def litigated : InternalDebtReview := ⟨litigationDebt,.litigation connected,.ruledOut .yes,.ruledOut .yes⟩
private def deniedUnderlying : LitigatedGround := {connected with
  underlying.independentlyEstablishedDebtAgainstExactlyThisSpouse := .no
  remainsCoveredWithoutEstablishedUnderlyingDebt := .unknown}

private def costBasis : CostBasis := ⟨litigationDebt.debt,civilCosts.docket,"Bezeichneter Kostenanteil X6",
  .againstThird spouses.second outsider,.known 385,.known 365,.sole (manager 365),.yes⟩
private def disputeWithinMarriage : CostBasis := {costBasis with
  parties := .betweenSpouses spouses.first spouses.second
  debt.creditor := spouses.first}
private def costAllocation : GeneralCostAllocation := ⟨costBasis.docket,costBasis.portion,spouses.second,.yes⟩
private def defaultReview : CostReview := ⟨costBasis,.neither .yes,.noneFound .yes,.no,.no⟩
private def relevantJudgment : CostReview := {defaultReview with judgmentBindsPool := .yes}
private def justifiedPersonal : CostReview := {defaultReview with
  matter := .personal costBasis.docket .yes
  expenditureJustified := .yes}
private def justifiedDebt : CostReview := {defaultReview with
  matter := .debtOfPool costBasis.docket tortPool .yes
  expenditureJustified := .yes}
private def preservesExisting : CostReview := {relevantJudgment with preserved := .under1441 litigated}
private def costFromBusiness : InternalDebtReview := {litigated with
  business := .linked (enterprise litigationDebt.debt 385 .operation)}
private def restoresGeneral : CostReview := {relevantJudgment with preserved := .under1441 costFromBusiness}
private def irrelevantCost : InternalDebtReview :=
  {litigated with ground := .litigation {connected with docket := "Rechtsstreit D42"}}

private def row (findings : List (Branch String)) (id : String) : Bool :=
  findings.any (fun finding => finding.id == id && finding.supported)
private def openGuard (g : Guard) : Bool := !g.established && !g.established false

set_option maxRecDepth 32500
set_option maxHeartbeats 50000000

theorem tort_and_prosecution_require_a_post_entry_act_and_bound_proceeding :
    tortReview.individuallyAssigned.established ∧ criminalReview.individuallyAssigned.established ∧
    ({tortReview with ground := .direct (.tort {tort with committed := .known 210} .yes)}.individuallyAssigned).established false ∧
    openGuard ({tortReview with ground := .direct (.tort {tort with committed := .known 220} .yes)}.individuallyAssigned) ∧
    ({criminalReview with ground := .direct (.prosecution {criminal with preciselyForThatAct := .no})}.individuallyAssigned).established false := by decide

theorem linked_private_property_debt_can_predate_community_and_private_classification :
    privateReview.individuallyAssigned.established ∧
    (relation.beforeChange relatedPool.debt).established ∧
    ( {relation with debtIncurred := .known 275}.beforeChange relatedPool.debt ).established ∧
    openGuard (impossiblePrivateStart.beforeChange relatedPool.debt) ∧
    openGuard ({privateReview with ground := .direct (.privateProperty impossiblePrivateStart)}.individuallyAssigned) ∧
    openGuard ({privateReview with ground := .direct (.privateProperty {relation with property := "Unzugeordnetes Recht"})}.individuallyAssigned) ∧
    ({privateReview with pool.debt.independentlyEstablishedDebtAgainstExactlyThisSpouse := .no}.individuallyAssigned).established false := by decide

theorem debt_costs_depend_on_litigated_issue_separately_from_merits_and_underlying_debt :
    litigated.individuallyAssigned.established ∧
    ({litigated with ground := .litigation {connected with exactLitigatedConnection := .no}}.individuallyAssigned).established false ∧
    ( {litigated with ground := .litigation {connected with underlying.debtor := spouses.first}}.individuallyAssigned ).established false ∧
    openGuard ({litigated with ground := .litigation deniedUnderlying}.individuallyAssigned) ∧
    ({litigated with ground := .litigation {deniedUnderlying with remainsCoveredWithoutEstablishedUnderlyingDebt := .no}}.individuallyAssigned).established false ∧
    ({litigated with ground := .litigation {deniedUnderlying with remainsCoveredWithoutEstablishedUnderlyingDebt := .yes}}.individuallyAssigned).established ∧
    row litigated.rules "gesamtgutsverbindlichkeit-traegt-ehegatte-im-innenverhaeltnis" := by decide

theorem income_and_pool_business_exceptions_displace_only_the_specified_grounds :
    incomeFinanced.incomeException.established ∧ incomeFinanced.individuallyAssigned.established false ∧
    businessDriven.businessException.established ∧ businessDriven.individuallyAssigned.established false ∧
    rightLinked.businessException.established ∧ possessionLinked.businessException.established ∧
    openGuard businessLate.businessException ∧ openGuard businessLate.individuallyAssigned ∧
    openGuard ({privateReview with business := .unknown}.individuallyAssigned) ∧
    ({tortReview with business := .linked (enterprise tortPool.debt 260 .operation)}.individuallyAssigned).established ∧
    ({tortReview with business := .linked (enterprise tortPool.debt 260 .operation)}.businessException).established false := by decide

theorem costs_between_spouses_follow_the_precise_general_cost_order :
    (costAllocation.assigned disputeWithinMarriage).established ∧
    (costAllocation.assigned costBasis).established false ∧
    ({costAllocation with generalRulesAssignThisPortion := .no}.assigned disputeWithinMarriage).established false ∧
    openGuard ({costAllocation with portion := "Unzutreffender Anteil"}.assigned disputeWithinMarriage) := by decide

theorem third_party_cost_allocation_checks_real_cost_justification_and_judgment_effect :
    defaultReview.spouseBears.established ∧ defaultReview.poolBears.established false ∧
    relevantJudgment.poolBears.established ∧ relevantJudgment.spouseBears.established false ∧
    justifiedPersonal.poolBears.established ∧ justifiedDebt.poolBears.established ∧
    ({justifiedPersonal with expenditureJustified := .no}.spouseBears).established ∧
    openGuard ({justifiedPersonal with expenditureJustified := .unknown}.poolBears) ∧
    openGuard ({relevantJudgment with basis.managementWhileProceeding := .unknown}.poolBears) := by decide

theorem statutory_preservation_and_its_exception_affect_the_competing_cost_allocations :
    preservesExisting.unaffected.established ∧ preservesExisting.spouseBears.established ∧
    preservesExisting.poolBears.established false ∧
    restoresGeneral.unaffected.established false ∧ restoresGeneral.poolBears.established ∧
    openGuard ({relevantJudgment with preserved := .unknown}.poolBears) ∧
    openGuard ({relevantJudgment with preserved := .under1441 irrelevantCost}.poolBears) := by decide

private def demo (id description : String) (rules : List (Branch String)) : PackageCase :=
  ⟨"IK-" ++ id,description,rules,some contract.asOf,[],[]⟩

def cases : List PackageCase := [
  demo "EIGENE-UNERLAUBTE-HANDLUNG-NACH-EINTRITT" "Die Verbindlichkeit geht auf eine dem Ehegatten zugeordnete unerlaubte Handlung nach Beginn der Gütergemeinschaft zurück."
    tortReview.rules,
  demo "HANDLUNG-VOR-BEGINN" "Die eigene unerlaubte Handlung lag vor Beginn der Gütergemeinschaft."
    ({tortReview with ground := .direct (.tort {tort with committed := .known 210} .yes)}.rules),
  demo "KOSTEN-AUS-STRAFVERFAHREN-WEGEN-DIESER-HANDLUNG" "Das gegen den Ehegatten geführte Strafverfahren betrifft genau die festgestellte unerlaubte Handlung und ist Ursprung der Gesamtgutsverbindlichkeit."
    criminalReview.rules,
  demo "ALTVERBINDLICHKEIT-ZUM-SPAETEREN-SONDERGUT" "Die Verbindlichkeit entstand vor der Gütergemeinschaft. Das zugeordnete Recht wurde später Sondergut. Die Beziehung der Verbindlichkeit zu diesem Recht ist belegt."
    privateReview.rules,
  demo "SONDERGUTSSTATUS-VOR-RECHTSERWERB-BEHAUPTET" "Die eingegebene Zuordnung des Rechts zum Sondergut liegt vor seinem dokumentierten Erwerb. Die Zeitfolge ist für diesen Befund nicht schlüssig."
    ({privateReview with ground := .direct (.privateProperty impossiblePrivateStart)}.rules),
  demo "EINKUNFTSFINANZIERTE-SONDERGUTSLAST" "Die Verbindlichkeit gehört zu den Lasten des Sonderguts, die gewöhnlich aus dessen Einkünften bezahlt werden."
    incomeFinanced.rules,
  demo "ENTSTEHUNG-DURCH-BETRIEB-FUER-RECHNUNG-DES-GESAMTGUTS" "Die Verbindlichkeit entstand durch den Betrieb für Rechnung des Gesamtguts."
    businessDriven.rules,
  demo "BETRIEBSBEZUG-ERST-AM-SPAETEREN-PRUEFZEITPUNKT-BELEGT" "Die Rechnung des Gesamtguts ist für den Betrieb am heutigen Prüfzeitpunkt belegt. Ob sie bei Entstehung der Verbindlichkeit vorlag, ist ungeklärt."
    businessLate.rules,
  demo "ENTSTEHUNG-DURCH-RECHT-DES-GESAMTGUTSUNTERNEHMENS" "Die Verbindlichkeit entstand aus dem Recht, das zum für Rechnung des Gesamtguts geführten Erwerbsgeschäft gehört."
    rightLinked.rules,
  demo "ENTSTEHUNG-DURCH-BESITZ-DES-GESAMTGUTSUNTERNEHMENS" "Die Verbindlichkeit entstand aufgrund des Besitzes der zu diesem Betrieb gehörenden Sache."
    possessionLinked.rules,
  demo "PROZESSKOSTEN-ZUR-DELIKTISCHEN-FORDERUNG" "Die festgestellten Kosten entstanden im Rechtsstreit um eine Verbindlichkeit aus der unerlaubten Handlung. Über den geltend gemachten Anspruch ist noch offen, ob er besteht."
    litigated.rules,
  demo "PROZESSKOSTEN-BEI-WIDERLEGTER-GRUNDFORDERUNG" "Die geltend gemachte Grundforderung ist widerlegt. Ob der Rechtsstreit dennoch unter § 1441 Nr. 3 fällt, bedarf einer eigenen Beurteilung."
    ({litigated with ground := .litigation deniedUnderlying}.rules),
  demo "VERTEILUNG-NACH-ALLGEMEINEM-KOSTENRECHT" "Die Ehegatten haben miteinander prozessiert. Das allgemeine Kostenrecht weist dem bezeichneten Ehegatten diesen Kostenanteil zu."
    [costAllocation.rule disputeWithinMarriage],
  demo "NICHTVERWALTENDER-EHEGATTE-TRAEGT-DRITTKOSTEN" "Der nicht verwaltende Ehegatte führt einen Rechtsstreit mit einem Dritten. Die besonderen Ausnahmegründe greifen nach Prüfung nicht."
    defaultReview.rules,
  demo "GESAMTGUT-TRAEGT-KOSTEN-NACH-WIRKSAMEM-URTEIL" "Das Urteil wirkt gegenüber dem Gesamtgut. Die geprüften Kosten fallen im Innenverhältnis dem Gesamtgut zur Last."
    relevantJudgment.rules,
  demo "GEBOTENE-KOSTEN-PERSOENLICHER-ANGELEGENHEIT" "Die persönlich zugeordnete Angelegenheit des nicht verwaltenden Ehegatten machte die bezeichneten Aufwendungen notwendig."
    justifiedPersonal.rules,
  demo "GEBOTENE-KOSTEN-GESAMTGUTSVERBINDLICHKEIT" "Streitgegenstand ist eine Gesamtgutsverbindlichkeit des nicht verwaltenden Ehegatten. Die Aufwendungen sind nach den Umständen geboten."
    justifiedDebt.rules,
  demo "GEBOTENHEIT-DER-KOSTEN-OFFEN" "Der Streit betrifft eine persönliche Angelegenheit. Ob die konkret zugeordneten Kosten den Umständen nach geboten waren, ist ungeklärt."
    ({justifiedPersonal with expenditureJustified := .unknown}.rules),
  demo "SPEZIELLE-INNENZUORDNUNG-TROTZ-URTEILS" "Das Urteil wirkt gegenüber dem Gesamtgut. Die konkrete Innenzuordnung für die Prozesskosten über eine deliktische Verbindlichkeit bleibt wirksam."
    preservesExisting.rules,
  demo "BETRIEBLICHE-AUSNAHME-WIRKT-AUCH-BEI-PROZESSKOSTEN" "Die grundsätzlich zugeordnete speziellere Innenlast wird durch die Betriebsausnahme verdrängt. Für die Kosten wird der gesetzliche Grund des dem Gesamtgut gegenüber wirksamen Urteils geprüft."
    restoresGeneral.rules]

def package : Package :=
  ⟨"community-internal-costs","Innenzuordnung von Gesamtgutsverbindlichkeiten und Prozesskosten (§§ 1441–1443 BGB)",cases⟩

end GermanLegalLean.BGB.CommunityInternalCostsCases
