import GermanLegalLean.Statutes.BGB.FamilySupport

namespace GermanLegalLean.BGB.FamilySupportCases

open FamilySupport
open MarriageImpediments (Key)

private def spouses : Key := ⟨"Ehe E74","Cem Wenger","Lea Jacob"⟩
private def together : Couple := ⟨spouses,140,190,.yes,.yes,.no⟩
private def apart : Couple := {together with liveApart := .yes}
private def care : MaritalStandard :=
  ⟨spouses,"Verpflichtung V9 aus ehelicher Beistandsbeziehung",spouses.first,spouses.second,140,.yes,.yes⟩

private def housekeeping : Housekeeping :=
  ⟨spouses,spouses.first,"Wohnung Mühle",140,.yes,.yes,.no⟩

private def house : FamilyNeed := ⟨spouses,"Mietanteil und Betriebskosten",140,.household "Wohnung Mühle",.yes⟩
private def spouse : FamilyNeed := ⟨spouses,"Notwendiger persönlicher Bedarf",140,.spouse spouses.second,.yes⟩
private def child : FamilyNeed := ⟨spouses,"Verpflegung des gemeinschaftlichen Kindes",140,.child "Lina" .yes,.yes⟩

private def mode : PerformanceMode :=
  ⟨spouses,spouses.second,"Fortlaufende gemeinsame Bestreitung der Haushaltskosten",140,.yes⟩

private def familyBudget : AdvancePeriod :=
  ⟨spouses,spouses.second,spouses.first,"Lebenshaltung für Zeitraum F15",140,150,160,.yes,.yes,.noFullDischarge .yes⟩

private def costs : CostsAdvance :=
  ⟨spouses,spouses.first,spouses.second,"Rechtsstreit L38","Angemessene Kostenposition K5",140,
    .personalLitigation .yes,.yes,.yes,.noFullDischarge .yes⟩

private def defense : CostsAdvance :=
  {costs with proceeding := "Strafverfahren S11",kind := .criminalDefense .yes}

private def extra : ExcessContribution :=
  ⟨spouses,spouses.second,spouses.first,"Beitrag U17",.known 138,.yes,.yes,.doubtAfterReview,
    some {together with atTime := 138}⟩

private def documentedPerformance (subject debtor creditor : String) : Settlement :=
  let key : CreditorDefault.Performance := ⟨subject,subject,subject,debtor,creditor⟩
  .direct ⟨⟨key,⟨"Entstehung der zugeordneten Verpflichtung",135,.yes⟩,together.asOf,.yes,.yes⟩,
    ⟨"Angewiesene vollständige Leistung",key,subject,debtor,creditor,⟨"Leistung bewirkt",138,.yes⟩,.yes,.yes,.yes⟩,
    .debtor,.yes⟩ .yes

private def paidBudget : AdvancePeriod := {familyBudget with
  settlement := documentedPerformance familyBudget.budget familyBudget.fromSpouse familyBudget.forSpouse}

private def paidCosts : CostsAdvance := {costs with
  settlement := documentedPerformance costs.costsExtent costs.otherSpouse costs.seeker}

private def openGuard (g : Guard) : Bool := !g.established && !g.established false

set_option maxRecDepth 8000

theorem spouse_specific_own_care_standard_is_limited_to_marital_obligations :
    (care.ownCare together).established ∧
    (care.grossNegligenceNotExcused together).established ∧
    ({care with grossNegligence := .no}.ownCare together).established ∧
    ({care with grossNegligence := .no}.grossNegligenceNotExcused together).established false ∧
    ({care with dutyArisesFromThisMarriage := .no}.ownCare together).established false ∧
    openGuard ({care with dutyArisesFromThisMarriage := .unknown}.ownCare together) := by decide

theorem housekeeping_only_covers_actual_regular_contribution_by_work :
    together.supportDuty.supported ∧ apart.supportDuty.guard.established false ∧
    (housekeeping.fulfilsWorkContribution together).established ∧
    ({housekeeping with actuallyManagingHousehold := .no}.fulfilsWorkContribution together).established false ∧
    ({housekeeping with managementEntrustedToThisSpouse := .no}.fulfilsWorkContribution together).established false ∧
    ({housekeeping with circumstancesRequireOtherWorkContribution := .yes}.fulfilsWorkContribution together).established false ∧
    openGuard ({housekeeping with circumstancesRequireOtherWorkContribution := .unknown}.fulfilsWorkContribution together) := by decide

theorem necessary_family_needs_are_limited_to_the_household_and_eligible_people :
    (house.included together).established ∧ (spouse.included together).established ∧ (child.included together).established ∧
    ({house with necessaryInLightOfSpousesCircumstances := .no}.included together).established false ∧
    ({spouse with kind := .spouse "Nichtbeteiligter"}.included together).established false ∧
    ({child with kind := .child "Lina" .no}.included together).established false ∧
    openGuard ({child with kind := .child "Lina" .unknown}.included together) := by decide

theorem manner_of_support_and_advance_budget_have_independent_prerequisites :
    (mode.owed together).established ∧ (familyBudget.owed together).established ∧
    ({mode with situationRequiresThisWayOfProvidingSupport := .no}.owed together).established false ∧
    ({familyBudget with startOfPeriod := 137}.owed together).established false ∧
    openGuard ({familyBudget with periodAppropriateInTheseCircumstances := .unknown}.owed together) ∧
    ({familyBudget with fundsNecessaryForFamilySupport := .no}.owed together).established false := by decide

theorem the_referenced_rules_are_activated_within_the_family_support_context :
    (SupportReference.past.rule together).supported ∧
    (SupportReference.waiver.rule together).supported ∧
    (SupportReference.expiry.rule together).supported ∧
    (SupportReference.past.rule apart).guard.established false ∧
    openGuard (SupportReference.expiry.rule {together with liveApart := .unknown}).guard := by decide

theorem civil_litigation_and_criminal_defense_have_their_own_scope_and_shared_cost_gates :
    (costs.rule together).supported ∧ (defense.rule together).supported ∧
    ({costs with kind := .personalLitigation .no}.rule together).guard.established false ∧
    ({defense with kind := .criminalDefense .no}.rule together).guard.established false ∧
    ({costs with seekerUnableToBearCosts := .no}.rule together).guard.established false ∧
    ({defense with equitableToAdvanceCostsInThisExtent := .no}.rule together).guard.established false ∧
    openGuard ({costs with equitableToAdvanceCostsInThisExtent := .unknown}.rule together).guard := by decide

theorem greater_contribution_and_doubt_are_needed_for_the_recourse_presumption :
    (extra.rule together).supported ∧
    (extra.rule apart).supported ∧
    (extra.rule {apart with marriageExistsAtThisTime := .no}).supported ∧
    openGuard ({extra with circumstancesAtContribution := none}.rule apart).guard ∧
    ({extra with circumstancesAtContribution := some {apart with atTime := 138}}.rule together).guard.established false ∧
    ({extra with contributionActuallyGreaterThanOwed := .no}.rule together).guard.established false ∧
    ({extra with renderedAt := .known 145}.rule together).guard.established false ∧
    ({extra with intent := .intended}.rule together).guard.established false ∧
    openGuard ({extra with intent := .unknown}.rule together).guard := by decide

theorem conflicting_marital_status_at_the_contribution_time_remains_disputed :
    let atContributionApart := {apart with atTime := 138}
    let atContributionDivorced := {together with atTime := 138,marriageExistsAtThisTime := .no}
    let apartConflict := (extra.rule atContributionApart).guard
    let existenceConflict := (extra.rule atContributionDivorced).guard
    openGuard apartConflict ∧ apartConflict.premises.any (·.evidence == .disputed) ∧
    openGuard existenceConflict ∧ existenceConflict.premises.any (·.evidence == .disputed) ∧
    (extra.rule apart).supported := by decide

theorem full_performance_only_extinguishes_the_identified_advance :
    (paidBudget.owed together).established ∧
    (paidBudget.rule together).guard.established false ∧
    (paidBudget.dischargeRule together).supported ∧ (paidBudget.dischargeRule together).eventAt == some 138 ∧
    (paidCosts.merits together).established ∧
    (paidCosts.rule together).guard.established false ∧
    (paidCosts.dischargeRule together).supported ∧
    openGuard ({familyBudget with settlement := paidCosts.settlement}.rule together).guard ∧
    openGuard ({costs with settlement := .unknown}.rule together).guard := by decide

private def demo (id description : String) (rows : List (Branch String)) : PackageCase :=
  ⟨"FS-" ++ id,description,rows,some together.asOf,[],[]⟩

def cases : List PackageCase := [
  demo "MARITAL-CARE-WITH-GROSS-NEGLIGENCE" "Der Ehegatte erfüllt eine Pflicht aus dem ehelichen Verhältnis. Grobe Fahrlässigkeit bei der Erfüllung ist belegt."
    (care.rules together),
  demo "NONMARITAL-DUTY" "Die geprüfte Pflicht folgt aus einem selbständigen Rechtsverhältnis und nicht aus der Ehe."
    ({care with dutyArisesFromThisMarriage := .no}.rules together),
  demo "WORK-CONTRIBUTION-BY-MANAGING-HOUSEHOLD" "Ein Ehegatte leitet tatsächlich den Haushalt, der ihm überlassen wurde. Besondere Umstände sind ausgeschlossen."
    [together.supportDuty,housekeeping.rule together],
  demo "NO-ENTRUSTED-HOUSEHOLD-LEADERSHIP" "Es ist belegt, dass dem Ehegatten die Haushaltsführung nicht überlassen wurde."
    [together.supportDuty,{housekeeping with managementEntrustedToThisSpouse := .no}.rule together],
  demo "DEVIATION-FROM-REGULAR-WORK-CONTRIBUTION" "Es ist rechtsbezogen festgestellt, dass besondere Umstände die Beurteilung des Arbeitsbeitrags verändern."
    [{housekeeping with circumstancesRequireOtherWorkContribution := .yes}.rule together],
  demo "REQUIRED-HOUSEHOLD-PERSONAL-AND-CHILD-NEEDS" "Bedarf für Haushalt, Ehegatte und unterhaltsberechtigtes gemeinschaftliches Kind ist als nach den Eheverhältnissen erforderlich festgestellt."
    [house.rule together,spouse.rule together,child.rule together],
  demo "HOUSEHOLD-EXPENSE-NOT-NECESSARY" "Die zusätzlichen Haushaltskosten sind im geprüften Umfang nach den Verhältnissen der Ehegatten nicht erforderlich."
    [{house with necessaryInLightOfSpousesCircumstances := .no}.rule together],
  demo "PERSON-NOT-A-SPOUSE" "Der persönliche Bedarf ist einer Person außerhalb des Eheverhältnisses zugeordnet."
    [{spouse with kind := .spouse "Nichtbeteiligter"}.rule together],
  demo "CHILD-ENTITLEMENT-OPEN" "Die Unterhaltsberechtigung des genannten Kindes bleibt offen."
    [{child with kind := .child "Lina" .unknown}.rule together],
  demo "MANNER-AND-ADVANCE-FUNDS" "Die gebotene Art der Unterhaltsleistung und ein angemessener zukünftiger Zeitraum sind getrennt festgestellt."
    [mode.rule together,familyBudget.rule together],
  demo "MANNER-AND-BUDGET-EXCLUDED" "Die Lebensgemeinschaft gebietet diese Art der Leistung nicht. Der unterstützte Zeitraum hat bereits begonnen."
    [{mode with situationRequiresThisWayOfProvidingSupport := .no}.rule together,
     {familyBudget with startOfPeriod := 137}.rule together],
  demo "FAMILY-SUPPORT-REFERENCE-RULES" "Die Familie lebt zusammen. Geprüft werden die Verweisungen zu Vergangenheit, Vorausleistung, Verzicht und Erlöschen."
    [SupportReference.past.rule together,SupportReference.waiver.rule together,SupportReference.expiry.rule together],
  demo "FAMILY-SUPPORT-WHILE-LIVING-APART" "Die Ehegatten leben rechtlich getrennt. Familienunterhalt aus diesem Paket und seine Verweise werden für diese Angelegenheit geprüft."
    [apart.supportDuty,SupportReference.past.rule apart,SupportReference.waiver.rule apart,SupportReference.expiry.rule apart],
  demo "COST-ADVANCES" "Ein persönlicher Rechtsstreit und die Verteidigung im gegen den Ehegatten gerichteten Strafverfahren werden in getrennten Anträgen eingeordnet."
    [costs.rule together,defense.rule together],
  demo "COST-ADVANCES-EXCLUDED" "Der Rechtsstreit ist keine persönliche Angelegenheit. Für das Strafverfahren ist der geltend gemachte Umfang unbillig."
    [{costs with kind := .personalLitigation .no}.rule together,
     {defense with equitableToAdvanceCostsInThisExtent := .no}.rule together],
  demo "FAMILY-BUDGET-AND-COSTS-ALREADY-PAID" "Beide zugeordneten Vorschüsse sind vor dem Stichtag vollständig an den jeweiligen Gläubiger geleistet worden."
    [paidBudget.rule together,paidBudget.dischargeRule together,paidCosts.rule together,paidCosts.dischargeRule together],
  demo "PAYMENT-ALLOCATION-OPEN" "Die bezeichneten Voraussetzungen der Familienmittel sind belegt. Der Zahlungsbeleg erfasst eine andere Verpflichtung."
    [{familyBudget with settlement := paidCosts.settlement}.rule together],
  demo "EXCESS-CONTRIBUTION-DOUBT" "Der Ehegatte leistet mehr als geschuldet. Die Absicht, Ersatz zu verlangen, bleibt nach Auswertung der Umstände zweifelhaft."
    [extra.rule together],
  demo "EXCESS-CONTRIBUTION-EXPLICIT-INTENT" "Der Ehegatte hat ausdrücklich und nachweislich Ersatz verlangt."
    [{extra with intent := .intended}.rule together],
  demo "EARLIER-FAMILY-CONTRIBUTION-AFTER-LATER-SEPARATION" "Die Ehegatten leben bei der Prüfung getrennt. Die Zusatzleistung stammt nachweislich aus der früheren bestehenden Familiengemeinschaft."
    [extra.rule apart],
  demo "CONTRADICTORY-FAMILY-STATUS-AT-CONTRIBUTION" "Für dieselbe Ehe und den tatsächlichen Leistungstag sind Familiengemeinschaft und Getrenntleben zugleich positiv belegt."
    [extra.rule {apart with atTime := 138}],
  demo "EXCESS-CONTRIBUTION-UNKNOWN-RECORD" "Zur Absicht liegen keine beurteilbaren Feststellungen vor."
    [{extra with intent := .unknown}.rule together]]

def package : Package :=
  ⟨"family-support","Sorgfaltsmaßstab und Familienunterhalt (§§ 1359–1360b BGB)",cases⟩

end GermanLegalLean.BGB.FamilySupportCases
