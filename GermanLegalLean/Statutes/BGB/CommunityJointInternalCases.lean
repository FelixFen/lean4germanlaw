import GermanLegalLean.Statutes.BGB.CommunityJointLitigationCosts

namespace GermanLegalLean.BGB.CommunityJointInternalCases

open FamilySupport MarriageContracts MarriageContractCare MarriageContractEffects
open CommunityAssetHoldings CommunityJointManagement CommunityJointLiability
open CommunityJointInternalDebts CommunityJointLitigationCosts
open CommunityInternalDebts (Tort CriminalProceeding PrivateRelationship SpecialCharges PoolBusinessDebt)
open CommunityInternalCosts (GeneralCostAllocation)
open MarriageImpediments (Key)

private def spouses : Key := ⟨"Ehe C24","Anne Özdemir","Luis Weber"⟩
private def couple : Couple := ⟨spouses,150,720,.yes,.yes,.no⟩
private def contract : MarriageContracts.Contract :=
  ⟨spouses,"Ehevertrag Y55",.known 150,720,.existing couple,.yes,.yes⟩
private def terms : Terms := ⟨contract.id,"Gütergemeinschaft Z2",.yes,[.chooseCommunity],.yes⟩
private def record : JointRecording := ⟨contract.id,"Termin Q9","Notarin H43","Urkunde M24",
  ⟨spouses.first,spouses.first,"Termin Q9",.known 150,.yes⟩,⟨spouses.second,spouses.second,"Termin Q9",.known 150,.yes⟩,.yes⟩
private def participates (person : String) : SpouseParticipation :=
  ⟨person,person,.personally,⟨some 40,.no,.no,.no,.no,.no⟩,.noneApplicable .yes⟩
private def agreement : OperativeAgreement := ⟨contract,terms,.jointNotarial record,participates spouses.first,participates spouses.second,
  .noRestrictiveReferrals .yes,.known 190,.yes,.yes,.yes⟩
private def jointAt (date : Tick) : JointManagement := ⟨⟨agreement,date,.yes⟩,.joint "Gemeinsame Verwaltung L7" .yes⟩
private def debt (id : String) : Debt := ⟨jointAt 530,id,spouses.second,"Drittgläubigerin M20",.yes⟩
private def tort : Tort := ⟨"Verkehrsunfall T11",spouses.second,.known 330,.yes,.unknown⟩
private def tortPool : PoolReview := ⟨debt "Schadensersatz P18",.single (.other "Deliktsverbindlichkeit" .yes)⟩
private def individualTort : InternalDebtReview := ⟨tortPool,.direct (.tort tort .yes),.ruledOut .yes,.ruledOut .yes⟩
private def crime : CriminalProceeding := ⟨"Strafsache Z9",spouses.second,.known 347,tort,.yes,.yes⟩
private def individualCrime : InternalDebtReview :=
  ⟨⟨debt "Schuld aus Strafsache F22",.single (.other "Kosten des Strafverfahrens Z9" .yes)⟩,
    .direct (.prosecution crime),.ruledOut .yes,.ruledOut .yes⟩

private def property : Classification := ⟨(jointAt 530).community,
  ⟨spouses,contract.id,"Sonderrechtsposition H7",spouses.second,"Gesondert zugeordnetes nicht übertragbares Recht",
    .later (.known 315) .yes,.yes,.no,.yes⟩,[],.yes⟩
private def related : PrivateRelationship :=
  ⟨contract.id,property.asset.id,property,.known 350,.known 184,.yes,.yes⟩
private def privatePool : PoolReview :=
  ⟨debt "Verbindlichkeit aus Sondergutsbeziehung L3",.single (.other "Geprüftes Rechtsverhältnis vor Zuordnung" .yes)⟩
private def relatedDebt : InternalDebtReview := ⟨privatePool,.direct (.privateProperty related),.ruledOut .yes,.ruledOut .yes⟩
private def sourceExpenditure : SpecialCharges :=
  ⟨property,property.asset.id,privatePool.debt.id,.yes,.yes⟩
private def charged : InternalDebtReview := {relatedDebt with charge := .linked sourceExpenditure}
private def poolTrade : PoolBusinessDebt :=
  ⟨privatePool.debt.id,"Betrieb für Rechnung des Gesamtguts A58",contract.id,360,.operation,.yes,.yes⟩
private def linkedTrade (trade : PoolBusinessDebt) : InternalDebtReview :=
  {relatedDebt with ground := .direct (.privateProperty {related with debtIncurred := .known 360}),business := .linked trade}
private def individuallyAssignedTrial : LitigationCost := ⟨"Verfahren Y28",.known 470,.yes,.no⟩
private def trialDebt : PoolReview := ⟨debt "Kosten der Prozesshandlung F7",.single (.litigation individuallyAssignedTrial)⟩
private def trialGround : LitigatedGround := ⟨individuallyAssignedTrial.docket,"Kostenanteil R13",tortPool.debt,
  .tort tort .yes,.yes,.yes,.no⟩
private def internalTrial : InternalDebtReview := ⟨trialDebt,.litigation trialGround,.ruledOut .yes,.ruledOut .yes⟩
private def alteredTrialCharge : SpecialCharges := {sourceExpenditure with debt := trialDebt.debt.id}

private def basis : CostBasis := ⟨trialDebt.debt,individuallyAssignedTrial.docket,trialGround.portion,
  .againstThird spouses.second "Prozessgegner Z31",.known 470,.known 460,.jointlyAdministered (jointAt 460),.yes⟩
private def ordinary : CostsReview := ⟨basis,.neither .yes,.noneFound .yes,.examined basis.docket 530 .no,.no⟩
private def reversed : CostsReview := {ordinary with
  basis.debt.debtor := spouses.first
  basis.parties := .againstThird spouses.first "Prozessgegner Z31"}
private def between : CostBasis := {basis with parties := .betweenSpouses spouses.first spouses.second}
private def ordinaryAssessment : GeneralCostAllocation := ⟨basis.docket,basis.portion,spouses.first,.yes⟩
private def operativeJudgment : CostsReview := {ordinary with judgment := .examined basis.docket 530 .yes}
private def justifiedPersonal : CostsReview := {ordinary with
  matter := .personal basis.docket spouses.second .yes
  expenditureJustified := .yes}
private def justifiedPoolDebt : CostsReview := {ordinary with
  matter := .debtOfPool basis.docket tortPool .yes
  expenditureJustified := .yes}
private def withPreserved : CostsReview := {operativeJudgment with preserved := .accordingTo1463 internalTrial}
private def withPreservedButExcepted : CostsReview := {operativeJudgment with
  preserved := .accordingTo1463 {internalTrial with charge := .linked alteredTrialCharge}}

private def withForeignCreditor : CostsReview := {withPreserved with
  preserved := .accordingTo1463 {internalTrial with pool.debt.creditor := "Andere Kostengläubigerin"}}

private def formerPersonal : PersonalReview := ⟨tortPool,spouses.first,610,
  .ended contract.id (.known 570) .yes .yes,individualTort.burdenAtEnd 570 .yes⟩
private def openGuard (g : Guard) : Bool := !g.established && !g.established false
private def supported (findings : List (Branch String)) (id : String) : Bool :=
  findings.any (fun finding => finding.id == id && finding.supported)

set_option maxRecDepth 36000
set_option maxHeartbeats 60000000

theorem tort_and_linked_criminal_costs_target_the_person_whose_post_entry_act_caused_the_debt :
    individualTort.individuallyAssigned.established ∧ individualCrime.individuallyAssigned.established ∧
    ({individualTort with ground := .direct (.tort {tort with committed := .known 180} .yes)}.individuallyAssigned).established false ∧
    openGuard ({individualTort with ground := .direct (.tort {tort with committed := .known 190} .yes)}.individuallyAssigned) ∧
    ({individualCrime with ground := .direct (.prosecution {crime with preciselyForThatAct := .no})}.individuallyAssigned).established false ∧
    ({individualTort with business := .linked poolTrade}.individuallyAssigned).established :=
  by decide

theorem a_linked_private_relationship_can_create_an_individual_debt_before_private_classification :
    relatedDebt.individuallyAssigned.established ∧
    supported relatedDebt.rules "innenzuordnung-erfasst-auch-aeltere-verbindlichkeit-zu-vorbehalts-oder-sondergut" ∧
    ({relatedDebt with ground := .direct (.privateProperty {related with liabilityFromRelationToThisProperty := .no})}.individuallyAssigned).established false := by decide

theorem direct_origin_and_corresponding_litigation_costs_keep_their_causal_bindings :
    internalTrial.individuallyAssigned.established ∧
    ({internalTrial with ground := .litigation {trialGround with exactLitigatedConnection := .no}}.individuallyAssigned).established false ∧
    openGuard ({internalTrial with ground := .litigation {trialGround with docket := "Fremder Rechtsstreit"}}.individuallyAssigned) ∧
    ({internalTrial with ground := .litigation {trialGround with underlying.claimAgainstThisSpouse := .no}}.individuallyAssigned).established false ∧
    ({internalTrial with ground := .litigation {trialGround with
      underlying.claimAgainstThisSpouse := .no,coversLitigatedClaimWithoutEstablishedDebt := .yes}}.individuallyAssigned).established :=
  by decide

theorem exceptions_remove_only_their_linked_internal_allocations_with_a_bound_business_origin_time :
    charged.incomeException.established ∧ charged.individuallyAssigned.established false ∧
    (linkedTrade poolTrade).businessException.established ∧ (linkedTrade poolTrade).individuallyAssigned.established false ∧
    (linkedTrade {poolTrade with ground := .right "Rechtsposition des Betriebs K38"}).businessException.established ∧
    (linkedTrade {poolTrade with ground := .possession "Werkzeug des Betriebs T76"}).businessException.established ∧
    openGuard (linkedTrade {poolTrade with atTime := 530}).individuallyAssigned ∧
    ({internalTrial with charge := .linked alteredTrialCharge}.incomeException).established ∧
    formerPersonal.discharged.established :=
  by decide

theorem spouses_are_symmetric_for_third_party_costs_and_their_own_case_uses_general_rules :
    (between.allocationByGeneralRules ordinaryAssessment).established ∧
    openGuard (between.allocationByGeneralRules {ordinaryAssessment with portion := "Fremder Kostenanteil"}) ∧
    ordinary.spouseBears.established ∧ reversed.spouseBears.established ∧
    ordinary.poolBears.established false ∧
    ({ordinary with basis.parties := .againstThird spouses.first "Prozessgegner Z31"}.spouseBears).established false :=
  by decide

theorem judgment_personal_matter_and_pool_debt_are_distinct_internal_cost_routes :
    operativeJudgment.poolBears.established ∧ justifiedPersonal.poolBears.established ∧ justifiedPoolDebt.poolBears.established ∧
    ({justifiedPersonal with expenditureJustified := .no}.spouseBears).established ∧
    openGuard ({justifiedPersonal with expenditureJustified := .unknown}.poolBears) ∧
    openGuard ({operativeJudgment with preserved := .unknown}.poolBears) ∧
    openGuard ({operativeJudgment with judgment := .examined basis.docket 565 .yes}.poolBears) ∧
    trialDebt.recoverable.established ∧ ordinary.spouseBears.established :=
  by decide

theorem special_internal_allocation_and_its_exception_are_preserved_for_the_exact_cost_portion :
    withPreserved.spouseBears.established ∧ withPreserved.poolBears.established false ∧
    withPreservedButExcepted.poolBears.established ∧
    openGuard ({withPreserved with basis.portion := "Fremde Kosten"}.poolBears) ∧
    openGuard withForeignCreditor.poolBears ∧ openGuard withForeignCreditor.spouseBears ∧
    openGuard ({withPreserved with basis.incurred := .known 475}.poolBears) :=
  by decide

private def internalCase (id story : String) (review : InternalDebtReview) : PackageCase :=
  ⟨"GAI-" ++ id,story,review.rules,some review.pool.debt.management.community.reviewedAt,[],[]⟩
private def costsCase (id story : String) (review : CostsReview) : PackageCase :=
  ⟨"GAI-" ++ id,story,review.rules,some review.basis.debt.management.community.reviewedAt,[],[]⟩

def cases : List PackageCase := [
  internalCase "EIGENE-UNERLAUBTE-HANDLUNG" "Der Ehegatte beging die konkret zugeordnete unerlaubte Handlung nach Beginn der Gütergemeinschaft." individualTort,
  internalCase "HANDLUNG-VOR-EINTRITT" "Die zugeordnete unerlaubte Handlung wurde vor Beginn der konkret bezeichneten Gütergemeinschaft begangen."
    {individualTort with ground := .direct (.tort {tort with committed := .known 180} .yes)},
  internalCase "STRAFVERFAHREN-WEGEN-DERSELBEN-HANDLUNG" "Die Schuld stammt aus dem Strafverfahren gegen denselben Ehegatten wegen genau dieser nach Eintritt begangenen Handlung." individualCrime,
  internalCase "STRAFVERFAHREN-WEGEN-ANDERER-HANDLUNG" "Die Ermittlung betrifft eine andere Handlung. Die konkret geprüfte Verknüpfung zur nach Eintritt begangenen unerlaubten Handlung ist ausgeschlossen."
    {individualCrime with ground := .direct (.prosecution {crime with preciselyForThatAct := .no})},
  internalCase "VOR-BEGINN-UND-VOR-PRIVATER-ZUORDNUNG-ENTSTANDEN" "Die belegte Schuld stammt aus einem Rechtsverhältnis zum konkret zugeordneten Sondergut und entstand vor Beginn der Gütergemeinschaft."
    relatedDebt,
  internalCase "SONDERGUTSLAST-AUS-EINKUENFTEN" "Die konkrete Last des Sonderguts wird üblicherweise aus dessen Einkünften beglichen." charged,
  internalCase "BETRIEB-FUER-RECHNUNG-DES-GESAMTGUTS" "Der zugeordnete Betrieb wurde bei Entstehung der Verbindlichkeit auf Rechnung des Gesamtguts geführt." (linkedTrade poolTrade),
  internalCase "RECHT-DES-BETRIEBS" "Die Verbindlichkeit entstand infolge des konkret zugeordneten Rechts des Betriebs für Rechnung des Gesamtguts."
    (linkedTrade {poolTrade with ground := .right "Rechtsposition des Betriebs K38"}),
  internalCase "BESITZ-DER-BETRIEBSSACHE" "Die Verbindlichkeit entstand infolge des Besitzes einer konkret zugeordneten Sache des Betriebs für Rechnung des Gesamtguts."
    (linkedTrade {poolTrade with ground := .possession "Werkzeug des Betriebs T76"}),
  internalCase "BETRIEBSZEITPUNKT-FUER-SCHULD-OFFEN" "Die Führung des Betriebs für Rechnung des Gesamtguts ist für einen späteren Zeitpunkt belegt. Die Zuordnung bei Entstehung dieser Schuld ist noch offen."
    (linkedTrade {poolTrade with atTime := 530}),
  internalCase "PROZESSKOSTEN-AUS-STREIT-UEBER-DELIKT" "Die Kosten betreffen genau den Rechtsstreit über die konkret zugeordnete Verbindlichkeit aus einer unerlaubten Handlung." internalTrial,
  internalCase "PROZESSKOSTEN-ZUGEHOERIGKEIT-WIDERLEGT" "Die Kosten stammen aus dem bezeichneten Rechtsstreit. Er betrifft nachweislich keine der konkret behaupteten Verbindlichkeiten nach § 1463 Nummer 1 oder 2."
    {internalTrial with ground := .litigation {trialGround with exactLitigatedConnection := .no}},
  ⟨"GAI-KOSTEN-ZWISCHEN-EHEGATTEN","Im Rechtsstreit der Ehegatten untereinander ordnen die allgemeinen Kostenvorschriften den konkret zugeordneten Kostenanteil einem Ehegatten zu.",
    [between.byGeneralRules ordinaryAssessment],some between.debt.management.community.reviewedAt,[],[]⟩,
  costsCase "DRITTPROZESS-REGELLAST" "Der Ehegatte führt den konkreten Rechtsstreit gegen einen Dritten. Ein Ausnahmegrund zur Kostentragung ist geprüft und ausgeschlossen." ordinary,
  costsCase "DRITTPROZESS-ANDERER-EHEGATTE" "Die Rolle des prozessführenden Ehegatten ist vertauscht. Für diesen Ehegatten sind Umfang und Zuordnung der konkret geprüften Kosten belegt." reversed,
  costsCase "WIRKSAMES-URTEIL-TRAEGT-INNENHAFTUNG-DER-MASSE" "Das Urteil ist gegenüber dem Gesamtgut wirksam. Die geprüften Kosten fallen im Innenverhältnis der Masse zur Last." operativeJudgment,
  costsCase "URTEILSWIRKUNG-NUR-FUER-SPAETERE-ZEIT" "Die Wirkung des Urteils gegenüber dem Gesamtgut ist für einen späteren Zeitpunkt belegt. Für den konkreten Bewertungszeitpunkt bleibt sie offen."
    {operativeJudgment with judgment := .examined basis.docket 565 .yes},
  costsCase "GEBOTENE-KOSTEN-PERSOENLICHER-ANGELEGENHEIT" "Der Streit betrifft eine persönliche Angelegenheit des prozessführenden Ehegatten. Der konkrete Kostenanteil war den Umständen nach geboten." justifiedPersonal,
  costsCase "GEBOTENE-KOSTEN-UEBER-GESAMTGUTSVERBINDLICHKEIT" "Der Streit betraf die nachgewiesene konkrete Gesamtgutsverbindlichkeit. Die bezeichneten Prozesskosten waren den Umständen nach geboten." justifiedPoolDebt,
  costsCase "GEBOTENHEIT-DER-AUFWENDUNG-OFFEN" "Die persönliche Angelegenheit ist belegt. Ob die konkret geltend gemachten Kosten den Umständen nach geboten waren, steht noch offen."
    {justifiedPersonal with expenditureJustified := .unknown},
  costsCase "SONDERZUORDNUNG-DER-PROZESSKOSTEN-BLEIBT" "Das Urteil wirkt gegenüber der Masse. § 1463 Nummer 3 weist die Kosten im Innenverhältnis weiterhin dem prozessführenden Ehegatten zu." withPreserved,
  costsCase "AUSNAHME-ZUR-FORTGELTENDEN-SONDERZUORDNUNG" "Das Urteil ist gegenüber der Masse wirksam. Nach § 1464 ergibt sich für den geprüften Kostenanteil eine Ausnahme zur besonderen Innenzuordnung." withPreservedButExcepted,
  costsCase "SONDERZUORDNUNG-GILT-FUER-ANDEREN-KOSTENANTEIL" "Es liegt nur eine Prüfung zu einem anderen Kostenanteil desselben Prozesses vor."
    {withPreserved with basis.portion := "Anderer Kostenanteil"},
  costsCase "SONDERZUORDNUNG-GILT-FUER-ANDEREN-KOSTENGLAEUBIGER" "Die vorliegende Sonderzuordnung betrifft eine Kostenschuld gegenüber einer anderen Gläubigerin desselben Verfahrens." withForeignCreditor]

def package : Package :=
  ⟨"community-joint-internal","Innenzuordnung von Gesamtgutsverbindlichkeiten und Prozesskosten bei gemeinschaftlicher Verwaltung (§§ 1463–1465 BGB)",cases⟩

end GermanLegalLean.BGB.CommunityJointInternalCases
