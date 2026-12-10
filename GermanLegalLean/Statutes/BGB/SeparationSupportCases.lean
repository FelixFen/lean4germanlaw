import GermanLegalLean.Statutes.BGB.SeparationSupport

namespace GermanLegalLean.BGB.SeparationSupportCases

open FamilySupport SeparationSupport
open MarriageImpediments (Key)

private def spouses : Key := ⟨"Ehe G62","Eva Scholz","Johann Ehle"⟩
private def separated : Couple := ⟨spouses,200,270,.yes,.yes,.yes⟩
private def together : Couple := {separated with liveApart := .no}

private def request : SupportClaim :=
  ⟨spouses,"Trennungsunterhalt T11",spouses.first,spouses.second,200,"Geprüfter monatlicher Bedarf",.yes⟩

private def extra : InjuryExpense :=
  ⟨spouses,request.request,request.entitled,"Schadensbedingte Hilfe H5",some 46000,.yes,.yes⟩

private def divorce : DivorceProceeding := ⟨spouses,"Verfahren D9",.yes,.known 197,.yes⟩
private def age : InsuranceExpense :=
  ⟨spouses,request.request,"Versicherung A16",.oldAge,request.entitled,200,.yes⟩

private def capacity : InsuranceExpense := {age with policy := "Versicherung V21",kind := .reducedEarningCapacity}
private def employment : EmploymentReview :=
  ⟨spouses,request.request,request.entitled,200,.yes,.yes,.yes,.yes⟩

private def hardship : HardshipReview :=
  ⟨spouses,request.request,200,"Zeitabschnitt B7",.lastingPartnership,.yes,.yes,.limitDuration,.yes⟩

private def period : SupportMonth :=
  ⟨spouses,request.request,"Monat B20",200,235,some 89000,.yes,.yes,some 200,some 197,.yes,.noFullDischarge .yes⟩

private def death : DeathDuringMonth := ⟨spouses,request.request,request.entitled,period.label,.known 210,.yes⟩

private def advance : CostsAdvance :=
  ⟨spouses,request.entitled,request.obligated,"Unterhaltsverfahren V5","Kosten K11",200,
    .personalLitigation .yes,.yes,.yes,.noFullDischarge .yes⟩

private def documentedPerformance (subject : String) : Settlement :=
  let key : CreditorDefault.Performance := ⟨subject,subject,subject,request.obligated,request.entitled⟩
  .direct ⟨⟨key,⟨"Entstehung im zugeordneten Umfang",188,.yes⟩,separated.asOf,.yes,.yes⟩,
    ⟨"Vollständige Zahlung Z199",key,subject,request.obligated,request.entitled,
      ⟨"Leistung an den Unterhaltsberechtigten bewirkt",199,.yes⟩,.yes,.yes,.yes⟩,.debtor,.yes⟩ .yes

private def paidCosts : CostsAdvance := {advance with settlement := documentedPerformance advance.costsExtent}
private def paidMonth : SupportMonth := {period with
  entitlementBeganAt := some 188,legallyRelevantSeparationBeganAt := some 185,
  settlement := documentedPerformance (request.request ++ " · " ++ period.label)}

private def openGuard (g : Guard) : Bool := !g.established && !g.established false

set_option maxRecDepth 10000

theorem baseline_uses_the_specific_affairs_of_both_spouses_and_separation :
    (request.baseline separated).established ∧
    (request.baseline together).established false ∧
    ({request with appropriateInLightOfLifeEmploymentAndAssets := .no}.baseline separated).established false ∧
    openGuard ({request with appropriateInLightOfLifeEmploymentAndAssets := .unknown}.baseline separated) := by decide

theorem injury_expense_presumption_uses_the_matching_social_benefits :
    (extra.presumption request separated).established ∧
    extra.minimumCents request separated = some 46000 ∧
    ({extra with claimedSocialBenefitCents := none}.presumption request separated).established ∧
    ({extra with expenseFromBodilyOrHealthInjury := .no}.presumption request separated).established false ∧
    ({extra with socialBenefitUsedForThisExpense := .no}.presumption request separated).established false ∧
    openGuard ({extra with socialBenefitUsedForThisExpense := .unknown}.presumption request separated) := by decide

theorem appropriate_insurance_expenses_are_admitted_from_actual_divorce_pendency :
    (age.included request separated divorce).established ∧
    (capacity.included request separated divorce).established ∧
    (age.included request separated {divorce with becamePending := .known 200}).established ∧
    (age.included request separated {divorce with becamePending := .known 204}).established false ∧
    (capacity.included request separated {divorce with stillPendingAtReview := .no}).established false ∧
    openGuard (age.included request separated {divorce with becamePending := {}}) ∧
    ({capacity with forTheEntitledSpouse := request.obligated}.included request separated divorce).established false := by decide

theorem work_expectation_uses_both_factors_for_the_nonworking_entitled_spouse :
    (employment.mayReferToOwnEarnings request separated).established ∧
    ({employment with spouseNotEmployed := .no}.mayReferToOwnEarnings request separated).established false ∧
    ({employment with personalCircumstancesSupportExpectation := .no}.mayReferToOwnEarnings request separated).established false ∧
    ({employment with spousesEconomicCircumstancesSupportExpectation := .no}.mayReferToOwnEarnings request separated).established false ∧
    openGuard ({employment with priorWorkAndMarriageDurationConsidered := .unknown}.mayReferToOwnEarnings request separated) := by decide

theorem incorporated_range_ignores_short_marriage_and_needs_gross_unfairness :
    (hardship.rule request separated).supported ∧
    ({hardship with effect := .refuse}.rule request separated).supported ∧
    ({hardship with effect := .reduce}.rule request separated).supported ∧
    ({hardship with ground := .shortMarriage}.rule request separated).guard.established false ∧
    ({hardship with ground := .longGrossBreachOfFamilySupport}.rule request separated).supported ∧
    ({hardship with grossUnfairnessWhileProtectingRelevantChildInterests := .no}.rule request separated).guard.established false ∧
    openGuard ({hardship with effectAppropriateForExtent := .unknown}.rule request separated).guard := by decide

theorem ongoing_money_annuity_and_advance_payment_depend_on_the_current_month :
    (period.rules request separated).all (·.supported) ∧
    ({period with currentlyOwedOngoingSupport := .no}.rules request separated).all
      (fun row => row.guard.established false) ∧
    ({period with begins := 202}.rules request separated).all (fun row => row.guard.established false) := by decide

theorem payment_of_the_first_month_dates_from_creation_and_zero_cannot_be_due :
    let firstMonth := {period with begins := 189}
    let advanceId := "separation-support-annuity-is-paid-monthly-in-advance"
    (firstMonth.rules request separated).any (fun row => row.id == advanceId && row.supported && row.eventAt == some 200) ∧
    ({firstMonth with entitlementBeganAt := none}.rules request separated).any
      (fun row => row.id == advanceId && row.eventAt.isNone && openGuard row.guard) ∧
    ({firstMonth with entitlementBeganAt := some 190}.rules request separated).any
      (fun row => row.id == advanceId && row.eventAt.isNone && row.guard.established false) ∧
    ({period with fullAmountCents := some 0}.rules request separated).all (fun row => row.guard.established false) ∧
    (death.fullAmountOwed {period with fullAmountCents := some 0} request separated).established false := by decide

theorem death_in_the_month_keeps_the_full_amount_only_for_the_named_beneficiary_and_period :
    let incompatible := ({death with death := .known 194}.fullAmountOwed {period with begins := 189} request separated)
    (death.fullAmountOwed period request separated).established ∧
    ({death with death := .known 235}.fullAmountOwed period request separated).established false ∧
    ({death with deceased := request.obligated}.fullAmountOwed period request separated).established false ∧
    ({death with underlyingSupportOwedForThatMonth := .no}.fullAmountOwed period request separated).established false ∧
    incompatible.established false ∧ incompatible.premises.any (·.evidence == .disputed) ∧
    openGuard ({death with death := {}}.fullAmountOwed period request separated) := by decide

theorem corresponding_family_rules_apply_in_separation_and_cost_advances_keep_their_prerequisites :
    (request.referenceRules separated).all (·.supported) ∧
    (request.referenceRules together).all (fun row => row.guard.established false) ∧
    (correspondingCostAdvance advance request separated).supported ∧
    (correspondingCostAdvance {advance with seekerUnableToBearCosts := .no} request separated).guard.established false ∧
    (correspondingCostAdvance advance request together).guard.established false := by decide

theorem payment_for_the_same_separation_support_position_is_required_for_discharge :
    (correspondingCostAdvance paidCosts request separated).guard.established false ∧
    (correspondingCostDischarge paidCosts request separated).supported ∧
    (paidMonth.dischargeRule request separated).supported ∧
    (death.fullAmountOwed paidMonth request separated).established false ∧
    openGuard (correspondingCostAdvance {advance with settlement := paidMonth.settlement} request separated).guard := by decide

theorem only_an_identified_payment_can_conflict_with_the_start_of_this_claim :
    let foreign := {period with settlement := paidCosts.settlement}
    let sameButEarly := {period with settlement := paidMonth.settlement}
    let unrelated := foreign.settled request separated monthlyAdvanceSource
    let contrary := sameButEarly.settled request separated monthlyAdvanceSource
    openGuard unrelated ∧ !(unrelated.premises.any (·.evidence == .disputed)) ∧
    openGuard contrary ∧ contrary.premises.any (·.evidence == .disputed) ∧
    (paidMonth.settled request separated monthlyAdvanceSource).established := by decide

private def demo (id description : String) (rows : List (Branch String)) : PackageCase :=
  ⟨"SS-" ++ id,description,rows,some separated.asOf,[],[]⟩

def cases : List PackageCase := [
  demo "SEPARATION-SUPPORT" "Die Ehegatten leben getrennt. Die Lebensverhältnisse und ihre Erwerbs- und Vermögensverhältnisse tragen den geprüften Bedarf."
    [request.baselineRule separated],
  demo "TOGETHER-NO-SEPARATION-SUPPORT" "Die Ehegatten leben rechtlich nicht getrennt."
    ([request.baselineRule together] ++ request.referenceRules together),
  demo "CLAIM-EXTENT-OPEN" "Die dem Umfang zugrunde liegende Angemessenheitsprüfung fehlt."
    [{request with appropriateInLightOfLifeEmploymentAndAssets := .unknown}.baselineRule separated],
  demo "HEALTH-INJURY-SOCIAL-BENEFITS" "Für schadensbedingte Aufwendungen werden konkret zugeordnete Sozialleistungen von 460 Euro in Anspruch genommen."
    [extra.rule request separated],
  demo "HEALTH-INJURY-UNRELATED-BENEFITS" "Es ist festgestellt, dass für diesen Schaden keine Sozialleistungen in Anspruch genommen wurden."
    [{extra with socialBenefitUsedForThisExpense := .no}.rule request separated],
  demo "INSURANCE-AT-PENDENCY" "Die Versicherungen für das Alter und für verminderte Erwerbsfähigkeit betreffen dieselbe berechtigte Person in einem bereits rechtshängigen Scheidungsverfahren."
    [age.rule request separated divorce,capacity.rule request separated divorce],
  demo "INSURANCE-BEFORE-PENDENCY" "Der Zeitpunkt der Versicherungsaufwendungen liegt vor Eintritt der Rechtshängigkeit des Scheidungsverfahrens."
    [age.rule request separated {divorce with becamePending := .known 204},
     capacity.rule request separated {divorce with becamePending := .known 204}],
  demo "PENDENCY-OPEN" "Ein Nachweis über den Eintritt der Rechtshängigkeit fehlt."
    [age.rule request separated {divorce with becamePending := {}}],
  demo "NONWORKING-SPOUSE-REASONABLE-TO-WORK" "Die unterhaltsberechtigte Person arbeitet nicht. Nach den persönlichen und wirtschaftlichen Verhältnissen kann die bezeichnete Arbeit erwartet werden."
    [employment.rule request separated],
  demo "NONWORKING-SPOUSE-PERSONAL-CIRCUMSTANCES" "Trotz sonst einschlägiger Eingaben sprechen die persönlichen Umstände gegen die Erwartbarkeit der Arbeit."
    [{employment with personalCircumstancesSupportExpectation := .no}.rule request separated],
  demo "UNDER-1579-APPLICABLE-GROUND" "Bei den Würdigungen ist grobe Unbilligkeit wegen einer verfestigten Lebensgemeinschaft für den konkreten Zeitraum festgestellt."
    [hardship.rule request separated,{hardship with effect := .refuse}.rule request separated,
     {hardship with effect := .reduce}.rule request separated],
  demo "SHORT-MARRIAGE-NOT-INCORPORATED" "Die geltend gemachte kurze Ehedauer fällt unter die vom Wortlaut nicht erfasste Nummer 1."
    [{hardship with ground := .shortMarriage}.rule request separated],
  demo "MONTHLY-ADVANCE-IN-CASH" "Laufender Unterhalt ist für den rechtlich bezeichneten Monat zu gewähren."
    (period.rules request separated),
  demo "FIRST-MONTH-SUPPORT-BEGINS-LATER" "Der Monat hat bereits begonnen. Der erst später entstandene Trennungsunterhaltsanspruch wird ab seiner rechtlichen Entstehung geprüft."
    ({period with begins := 189}.rules request separated),
  demo "ZERO-AMOUNT-DOES-NOT-SUPPORT-PAYMENT" "Der geprüfte Monatsbetrag ist null. Der positive Befund einer Rentenschuld steht damit in Konflikt."
    ({period with fullAmountCents := some 0}.rules request separated),
  demo "DEATH-IN-MONTH-OF-PAYMENT" "Die unterhaltsberechtigte Person stirbt am dokumentierten Zeitpunkt innerhalb des betroffenen Monats."
    [death.rule period request separated],
  demo "DEATH-OF-DIFFERENT-PERSON-OR-NEXT-MONTH" "Ein Todesfall betrifft den anderen Ehegatten. Alternativ wird ein Todesfall am Beginn des Folgemonats geprüft."
    [{death with deceased := request.obligated}.rule period request separated,
     {death with death := .known 235}.rule period request separated],
  demo "DEATH-CONFLICTS-WITH-LATER-EXISTING-MARRIAGE" "Der Tod ist vor dem Stichtag dokumentiert, an dem der Bestand genau dieser Ehe positiv festgestellt wurde."
    [{death with death := .known 194}.rule {period with begins := 189} request separated],
  demo "CORRESPONDING-FAMILY-AND-DISCLOSURE-RULES" "Die Verweisungen zu Familienunterhalt, Kostenvorschuss, Zuvielleistung und Auskunft werden im Trennungsunterhaltsverhältnis zugeordnet."
    (request.referenceRules separated ++ [correspondingCostAdvance advance request separated]),
  demo "COST-ADVANCE-OWN-RESOURCES-AVAILABLE" "Der Ehegatte kann die Kosten der persönlichen Angelegenheit selbst tragen."
    [correspondingCostAdvance {advance with seekerUnableToBearCosts := .no} request separated],
  demo "MONTHLY-AND-COST-PAYMENTS" "Die vollständige Auszahlung wurde für den Monatsunterhalt und den zugeordneten Kostenvorschuss jeweils vor dem Bewertungszeitpunkt bewirkt."
    (paidMonth.rules request separated ++ [paidMonth.dischargeRule request separated,
      correspondingCostAdvance paidCosts request separated,correspondingCostDischarge paidCosts request separated]),
  demo "FOREIGN-PAYMENT-BEFORE-START-IS-UNASSIGNED" "Der vor der Anspruchsentstehung liegende Zahlungsbeleg betrifft einen anderen Vorschuss. Die Zahlung des Monatsunterhalts bleibt ungeklärt."
    ({period with settlement := paidCosts.settlement}.rules request separated),
  demo "SAME-PAYMENT-BEFORE-START-IS-DISPUTED" "Der Beleg ordnet eine vollständige Erfüllung demselben Monatsanspruch zu. Der dokumentierte Zahlungstag liegt vor seiner rechtlich festgestellten Entstehung."
    ({period with settlement := paidMonth.settlement}.rules request separated)]

def package : Package := ⟨"separation-support","Unterhalt bei Getrenntleben (§ 1361 BGB)",cases⟩

end GermanLegalLean.BGB.SeparationSupportCases
