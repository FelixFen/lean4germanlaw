import GermanLegalLean.Statutes.BGB.SeparationSupport
import GermanLegalLean.Statutes.BGB.PerformanceAndSubstitution

namespace GermanLegalLean.BGB.IndependentFamilySupportRevision

open FamilySupport SeparationSupport
open MarriageImpediments (Key)
open PerformanceAndSubstitution (Fulfilment)

private def marriage : Key := ⟨"Ehe L25","Mira Berg","Farid Jann"⟩
private def family : Couple := ⟨marriage,142,390,.yes,.yes,.no⟩
private def apart : Couple := ⟨marriage,240,390,.yes,.yes,.yes⟩

private def care : MaritalStandard :=
  ⟨marriage,"Eheliche Sorgepflicht bei konkreter Unterstützungsleistung",marriage.first,marriage.second,142,.yes,.yes⟩

private def houseManagement : Housekeeping :=
  ⟨marriage,marriage.first,"Familienwohnung L",142,.yes,.yes,.no⟩

private def costsForHousehold : FamilyNeed :=
  ⟨marriage,"Laufende Kosten für die Heizung",142,.household "Familienwohnung L",.yes⟩

private def forChild : FamilyNeed :=
  ⟨marriage,"Lernmittel",142, .child "Levi Jann" .yes,.yes⟩

private def budget : AdvancePeriod :=
  ⟨marriage,marriage.second,marriage.first,"Vorschuss Haushaltsbedarf B5",142,172,198,.yes,.yes,.noFullDischarge .yes⟩

private def excess : ExcessContribution :=
  ⟨marriage,marriage.second,marriage.first,"Zugeordneter überobligatorischer Beitrag für die gemeinsame Wohnung",
    .known 137,.yes,.yes,.doubtAfterReview,some {family with atTime := 137}⟩

private def caseCosts : CostsAdvance :=
  ⟨marriage,marriage.first,marriage.second,"Persönlicher Rechtsstreit P7","Vorschuss für Kostenstelle K2",
    142,.personalLitigation .yes,.yes,.yes,.noFullDischarge .yes⟩

private def claim : SupportClaim :=
  ⟨marriage,"Trennungsunterhalt T48",marriage.first,marriage.second,240,"Rechtlich geprüfter monatlicher Bedarf",.yes⟩

private def monthly (start : Tick := 240) : SupportMonth :=
  ⟨marriage,claim.request,"Kalendermonat 4",start,270,some 40000,.yes,.yes,some 240,some 231,.yes,.noFullDischarge .yes⟩

private def insuranceExpense : InsuranceExpense :=
  ⟨marriage,claim.request,"Altersvorsorgevertrag T",.oldAge,claim.entitled,240,.yes⟩

private def proceeding : DivorceProceeding :=
  ⟨marriage,"Rechtshängiges Scheidungsverfahren R8",.yes,.known 236,.yes⟩

private def injury : InjuryExpense :=
  ⟨marriage,claim.request,claim.entitled,"Kosten nach genau diesem Beinbruch",some 7300,.yes,.yes⟩

private def employment : EmploymentReview :=
  ⟨marriage,claim.request,claim.entitled,240,.yes,.yes,.yes,.yes⟩

private def restriction : HardshipReview :=
  ⟨marriage,claim.request,240,claim.extent,.lastingPartnership,.yes,.yes,.reduce,.yes⟩

private def deaths : DeathDuringMonth :=
  ⟨marriage,claim.request,claim.entitled,(monthly 240).label,.known 249,.yes⟩

private def paid (subject payer payee : String) (created performed : Tick) : Fulfilment :=
  let key : CreditorDefault.Performance := ⟨subject,subject,subject,payer,payee⟩
  ⟨⟨key,⟨"Entstehung derselben Verpflichtung",created,.yes⟩,390,.yes,.yes⟩,
    ⟨"Vollständige Leistung für " ++ subject,key,subject,payer,payee,
      ⟨"Vollständige tatsächliche Leistung",performed,.yes⟩,.yes,.yes,.yes⟩,
    .debtor,.yes⟩

private def refuted (g : Guard) : Bool := g.established false
private def opened (g : Guard) : Bool := !g.established && !g.established false

theorem eigene_sorgfalt_und_grobe_fahrlaessigkeit_sind_getrennt :
    (care.ownCare family).established ∧
    (care.grossNegligenceNotExcused family).established ∧
    refuted ({care with grossNegligence := .no}.grossNegligenceNotExcused family) ∧
    refuted ({care with dutyArisesFromThisMarriage := .no}.ownCare family) ∧
    refuted ({care with counterpart := "Dritter"}.ownCare family) := by decide +kernel

theorem arbeitsbeitrag_bedarf_und_geeigneter_zeitraum :
    family.supportDuty.supported ∧
    (houseManagement.fulfilsWorkContribution family).established ∧
    refuted ({houseManagement with actuallyManagingHousehold := .no}.fulfilsWorkContribution family) ∧
    refuted ({houseManagement with circumstancesRequireOtherWorkContribution := .yes}.fulfilsWorkContribution family) ∧
    (costsForHousehold.included family).established ∧
    (forChild.included family).established ∧
    refuted ({forChild with kind := .child "Levi Jann" .no}.included family) ∧
    (budget.owed family).established ∧
    refuted ({budget with startOfPeriod := 141}.owed family) ∧
    opened ({budget with periodAppropriateInTheseCircumstances := .unknown}.owed family) := by decide +kernel

theorem im_zweifel_kommt_es_auf_die_tatsaechlich_bewirkte_mehrleistung_an :
    (excess.rule family).supported ∧
    refuted ({excess with renderedAt := .known 155}.rule family).guard ∧
    refuted ({excess with contributionActuallyGreaterThanOwed := .no}.rule family).guard ∧
    refuted ({excess with intent := .intended}.rule family).guard ∧
    opened ({excess with intent := .unknown}.rule family).guard := by decide +kernel

theorem spaetere_trennung_aendert_die_vermutung_fuer_bewiesenen_frueheren_familienunterhalt_nicht :
    (excess.rule family).supported ∧ (excess.rule apart).supported ∧
    opened ({excess with circumstancesAtContribution := none}.rule apart).guard ∧
    refuted ({excess with circumstancesAtContribution := some {family with atTime := 125}}.rule apart).guard ∧
    refuted ({excess with circumstancesAtContribution := some {family with atTime := 137,liveApart := .yes}}.rule apart).guard :=
  by decide +kernel

theorem voller_familienvorschuss_ist_nur_fuer_den_belegten_anspruch_zur_bewertung_erfuellt :
    let delivery := paid budget.budget budget.fromSpouse budget.forSpouse 120 136
    let complete := {budget with settlement := .direct delivery .yes}
    let other := {budget with settlement := .direct (paid "Anderer Aufwand" budget.fromSpouse budget.forSpouse 120 136) .yes}
    let after := {budget with settlement := .direct (paid budget.budget budget.fromSpouse budget.forSpouse 120 158) .yes}
    let missingExtent := {budget with settlement := .direct delivery .unknown}
    let wrongPayer := {budget with settlement := .direct (paid budget.budget "Andere Person" budget.forSpouse 120 136) .yes}
    delivery.directRule.supported ∧
    (complete.dischargeRule family).supported ∧ (complete.dischargeRule family).eventAt = some 136 ∧
    refuted (complete.rule family).guard ∧
    opened (other.rule family).guard ∧ opened (other.dischargeRule family).guard ∧
    (after.rule family).supported ∧ refuted (after.dischargeRule family).guard ∧
    opened (missingExtent.rule family).guard ∧ opened (wrongPayer.dischargeRule family).guard := by decide +kernel

theorem vorschuss_fuer_persoenliches_verfahren_und_strafverteidigung :
    (caseCosts.rule family).supported ∧
    ({caseCosts with proceeding := "Strafverfahren S76",kind := .criminalDefense .yes}.rule family).supported ∧
    refuted ({caseCosts with kind := .personalLitigation .no}.rule family).guard ∧
    refuted ({caseCosts with kind := .criminalDefense .no}.rule family).guard ∧
    refuted ({caseCosts with seekerUnableToBearCosts := .no}.rule family).guard ∧
    opened ({caseCosts with equitableToAdvanceCostsInThisExtent := .unknown}.rule family).guard := by decide +kernel

theorem kostenvorschuss_ist_vom_laufenden_zahlungsanspruch_unabhaengig :
    let differentClaim := {claim with appropriateInLightOfLifeEmploymentAndAssets := .no}
    let separatedCosts := {caseCosts with atTime := 240}
    refuted (differentClaim.baseline apart) ∧ (correspondingCostAdvance separatedCosts differentClaim apart).supported ∧
    refuted (correspondingCostAdvance {separatedCosts with kind := .criminalDefense .no} differentClaim apart).guard := by decide +kernel

theorem der_kostenvorschuss_erlischt_in_beiden_ehephasen_durch_vollstaendige_zahlung :
    let during := {caseCosts with settlement := .direct (paid caseCosts.costsExtent caseCosts.otherSpouse caseCosts.seeker 124 130) .yes}
    let later := {caseCosts with
      atTime := 240
      settlement := .direct (paid caseCosts.costsExtent caseCosts.otherSpouse caseCosts.seeker 224 233) .yes}
    let future := {later with settlement := .direct (paid caseCosts.costsExtent caseCosts.otherSpouse caseCosts.seeker 224 250) .yes}
    let other := {later with settlement := .direct (paid "Kostenstelle eines anderen Rechtsstreits" caseCosts.otherSpouse caseCosts.seeker 224 233) .yes}
    (during.dischargeRule family).supported ∧ refuted (during.rule family).guard ∧
    (correspondingCostDischarge later claim apart).supported ∧ (correspondingCostDischarge later claim apart).eventAt = some 233 ∧
    refuted (correspondingCostAdvance later claim apart).guard ∧
    (correspondingCostAdvance future claim apart).supported ∧ refuted (correspondingCostDischarge future claim apart).guard ∧
    opened (correspondingCostAdvance other claim apart).guard := by decide +kernel

theorem eintritt_der_rechtshaengigkeit_und_schadensvermutung_gebunden :
    (insuranceExpense.included claim apart proceeding).established ∧
    ({insuranceExpense with kind := .reducedEarningCapacity}.included claim apart {proceeding with becamePending := .known 240}).established ∧
    refuted (insuranceExpense.included claim apart {proceeding with becamePending := .known 243}) ∧
    opened (insuranceExpense.included claim apart {proceeding with becamePending := {}}) ∧
    refuted ({insuranceExpense with forTheEntitledSpouse := claim.obligated}.included claim apart proceeding) ∧
    injury.minimumCents claim apart = some 7300 ∧
    ({injury with claimedSocialBenefitCents := none}.presumption claim apart).established ∧
    refuted ({injury with socialBenefitUsedForThisExpense := .no}.presumption claim apart) := by decide +kernel

theorem eigenerwerb_und_grobe_unbilligkeit_bleiben_konkret :
    (employment.mayReferToOwnEarnings claim apart).established ∧
    opened ({employment with spousesEconomicCircumstancesSupportExpectation := .unknown}.mayReferToOwnEarnings claim apart) ∧
    refuted ({employment with spouseNotEmployed := .no}.mayReferToOwnEarnings claim apart) ∧
    (restriction.rule claim apart).supported ∧
    refuted ({restriction with ground := .shortMarriage}.rule claim apart).guard ∧
    refuted ({restriction with grossUnfairnessWhileProtectingRelevantChildInterests := .no}.rule claim apart).guard ∧
    opened ({restriction with effectAppropriateForExtent := .unknown}.rule claim apart).guard := by decide +kernel

private def paymentRule (m : SupportMonth) (a : SupportClaim := claim) (c : Couple := apart) : Branch String :=
  ((m.rules a c).find? (fun row => row.id == "separation-support-annuity-is-paid-monthly-in-advance")).getD
    ⟨"",[],"","",.bottom,none⟩

theorem laufender_unterhalt_wird_nicht_vor_der_trennung_faellig :
    let beginning := {family with atTime := 210}
    let earlierClaim := {claim with atTime := 210}
    let m := monthly 210
    let wronglyDated := {m with entitlementBeganAt := some 210}
    let unclearStart := {m with legalStartOfThisEntitlementEstablished := .unknown}
    refuted (earlierClaim.baseline beginning) ∧
    (claim.baseline apart).established ∧
    (paymentRule m).supported ∧ (paymentRule m).eventAt = some 240 ∧
    refuted (paymentRule wronglyDated).guard ∧ opened (paymentRule unclearStart).guard := by decide +kernel

theorem beglichene_monatsrente_bleibt_auf_genau_diesen_monat_und_bewertungszeitpunkt_bezogen :
    let laterClaim := {claim with atTime := 260}
    let laterReview := {apart with atTime := 260}
    let m := monthly 240
    let delivery := paid (claim.request ++ " · " ++ m.label) claim.obligated claim.entitled 240 248
    let paidMonth := {m with settlement := .direct delivery .yes}
    let wrongMonth := {paidMonth with label := "Anderer Monat"}
    (paidMonth.dischargeRule laterClaim laterReview).supported ∧ (paidMonth.dischargeRule laterClaim laterReview).eventAt = some 248 ∧
    refuted (paymentRule paidMonth laterClaim laterReview).guard ∧
    (paymentRule paidMonth).supported ∧ refuted (paidMonth.dischargeRule claim apart).guard ∧
    opened (wrongMonth.dischargeRule laterClaim laterReview).guard ∧
    opened (paymentRule wrongMonth laterClaim laterReview).guard := by decide +kernel

theorem volle_rente_gilt_im_rechtlich_zugeordneten_todesmonat :
    (deaths.fullAmountOwed (monthly 240) claim apart).established ∧
    refuted ({deaths with deceased := claim.obligated}.fullAmountOwed (monthly 240) claim apart) ∧
    refuted ({deaths with death := .known 270}.fullAmountOwed (monthly 240) claim apart) ∧
    refuted ({deaths with underlyingSupportOwedForThatMonth := .no}.fullAmountOwed (monthly 240) claim apart) ∧
    opened ({deaths with death := {}}.fullAmountOwed (monthly 240) claim apart) := by decide +kernel

theorem tod_vor_dem_stichtag_der_bestehenden_ehe_traegt_keine_volle_monatsrente :
    let earlierDeath := {deaths with death := .known 229}
    let period := monthly 210
    apart.marriageExistsAtThisTime = .yes ∧ earlierDeath.death.time = some 229 ∧ 229 < apart.atTime ∧
    refuted (earlierDeath.fullAmountOwed period claim apart) := by decide +kernel

theorem aus_bekanntem_nullbetrag_folgt_keine_geschuldete_rente :
    let nothing := {monthly 240 with fullAmountCents := some 0}
    ((nothing.rules claim apart).all (fun row => refuted row.guard)) ∧
    refuted (deaths.fullAmountOwed nothing claim apart) := by decide +kernel

theorem vor_entstehung_gebuchter_zahlungsvorgang_belegt_keine_erfuellung :
    let m := monthly 240
    let prior := paid (claim.request ++ " · " ++ m.label) claim.obligated claim.entitled 224 235
    let uncertain := {m with settlement := .direct prior .yes}
    let discharged := uncertain.dischargeRule claim apart
    opened discharged.guard ∧ discharged.guard.gaps.any (·.evidence == .disputed) ∧
    opened (paymentRule uncertain).guard := by decide +kernel

theorem eine_fremdzahlung_vor_entstehung_bleibt_ohne_zeitwiderspruch_offen :
    let m := monthly 240
    let prior := paid "Eigenstaendiger Unterhalt fuer einen anderen Monat" claim.obligated claim.entitled 224 235
    let unknown := {m with settlement := .direct prior .yes}
    let settled := (unknown.dischargeRule claim apart).guard
    prior.matter.key.subject ≠ (claim.request ++ " · " ++ m.label) ∧
    opened settled ∧ !(settled.gaps.any (·.evidence == .disputed)) := by decide +kernel

theorem gleichzeitige_widerspruechliche_familienbefunde_lassen_die_vermutung_offen :
    let contemporaneous := {excess with
      renderedAt := .known 240
      circumstancesAtContribution := some {family with atTime := 240}}
    refuted (apart.familyCommunity contributionPresumptionSource) ∧
    let marriageConflict := {family with atTime := 240,liveApart := .no,marriageExistsAtThisTime := .no}
    let currentTogether := {family with atTime := 240}
    let excessWithDisputedMarriage := {contemporaneous with circumstancesAtContribution := some marriageConflict}
    let disputedMarriage := (excessWithDisputedMarriage.rule currentTogether).guard
    opened (contemporaneous.rule apart).guard ∧
    (contemporaneous.rule apart).guard.gaps.any (·.evidence == .disputed) ∧
    opened disputedMarriage ∧ disputedMarriage.gaps.any (·.evidence == .disputed) ∧
    (contemporaneous.rule currentTogether).supported := by decide +kernel

theorem bekannte_zeit_und_betragswidersprueche_erscheinen_nicht_als_offene_eingabe :
    let overlyEarly := {deaths with death := .known 229}
    let deathResult := overlyEarly.fullAmountOwed (monthly 210) claim apart
    let zero := {monthly 240 with fullAmountCents := some 0}
    let zeroResult := zero.bound claim apart cashRentSource
    refuted deathResult ∧ deathResult.premises.any (·.evidence == .disputed) ∧
    !(deathResult.gaps.any (·.evidence == .disputed)) ∧
    refuted zeroResult ∧ zeroResult.premises.any (·.evidence == .disputed) ∧
    !(zeroResult.gaps.any (·.evidence == .disputed)) := by decide +kernel

#print axioms bekannte_zeit_und_betragswidersprueche_erscheinen_nicht_als_offene_eingabe

#print axioms eigene_sorgfalt_und_grobe_fahrlaessigkeit_sind_getrennt
#print axioms arbeitsbeitrag_bedarf_und_geeigneter_zeitraum
#print axioms im_zweifel_kommt_es_auf_die_tatsaechlich_bewirkte_mehrleistung_an
#print axioms spaetere_trennung_aendert_die_vermutung_fuer_bewiesenen_frueheren_familienunterhalt_nicht
#print axioms voller_familienvorschuss_ist_nur_fuer_den_belegten_anspruch_zur_bewertung_erfuellt
#print axioms vorschuss_fuer_persoenliches_verfahren_und_strafverteidigung
#print axioms kostenvorschuss_ist_vom_laufenden_zahlungsanspruch_unabhaengig
#print axioms der_kostenvorschuss_erlischt_in_beiden_ehephasen_durch_vollstaendige_zahlung
#print axioms eintritt_der_rechtshaengigkeit_und_schadensvermutung_gebunden
#print axioms eigenerwerb_und_grobe_unbilligkeit_bleiben_konkret
#print axioms laufender_unterhalt_wird_nicht_vor_der_trennung_faellig
#print axioms volle_rente_gilt_im_rechtlich_zugeordneten_todesmonat
#print axioms tod_vor_dem_stichtag_der_bestehenden_ehe_traegt_keine_volle_monatsrente
#print axioms aus_bekanntem_nullbetrag_folgt_keine_geschuldete_rente

#print axioms beglichene_monatsrente_bleibt_auf_genau_diesen_monat_und_bewertungszeitpunkt_bezogen
#print axioms vor_entstehung_gebuchter_zahlungsvorgang_belegt_keine_erfuellung
#print axioms eine_fremdzahlung_vor_entstehung_bleibt_ohne_zeitwiderspruch_offen
#print axioms gleichzeitige_widerspruechliche_familienbefunde_lassen_die_vermutung_offen

end GermanLegalLean.BGB.IndependentFamilySupportRevision
