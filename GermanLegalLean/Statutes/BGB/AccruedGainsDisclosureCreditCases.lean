import GermanLegalLean.Statutes.BGB.AccruedGainsDisclosure
import GermanLegalLean.Statutes.BGB.AccruedGainsCredit

namespace GermanLegalLean.BGB.AccruedGainsDisclosureCreditCases

open FamilySupport MaritalPropertyAdministration AccruedGainsValuation AccruedGainsAccounting
open AccruedGainsDisclosure AccruedGainsClaim AccruedGainsCredit
open MarriageImpediments (Key)
open Std.Internal (mkRat)

private def key : Key := ⟨"Ehe D18","Wiebke Storm","Thomas Weinert"⟩
private def relation : Couple := ⟨key,130,500,.yes,.yes,.no⟩
private def regime : Regime := ⟨relation,100,130,.noEffectiveDifferentAgreement .yes⟩
private def ending : EndOfRegime := ⟨key,"Ende D49",.known 420,.yes⟩
private def schedule (person : String) : Schedule :=
  ⟨⟨key,person,"Vergleichseuro"⟩,regime,ending,100,.yes,.termination .yes⟩
private def pendingGains (person : String) : Schedule := {schedule person with
  termination.ended := ⟨.no,none⟩
  termination.endsThisCommunityOfAccruedGains := .no
  cutoff := .unknown}

private def separation : SeparationFacts := ⟨key,.known 240,.yes,.yes,.yes⟩
private def filed : Application := ⟨key,"Familiensache K83",key.second,.divorce,.known 210,.yes⟩
private def separated : DisclosureReview :=
  ⟨pendingGains key.first,"Auskunft A17",key.second,key.first,.separation,.noneApplicable .yes,separation⟩
private def financial : DisclosureReview := {separated with
  subject := .calculation "Zwei Bestandslisten und zugehörige Verbindlichkeiten" .yes
  applications := .recorded filed .yes}
private def evidenceRequest : EvidenceRequest :=
  ⟨separated.caseId,key.second,key.first,"Kontoauszüge und Darlehensvertrag",.known 275,.yes⟩
private def participation : InventoryRights := ⟨separated.caseId,"Verzeichnis V82",.yes,.liability "Darlehen 71",.yes,
  .notary,"Notar Martins",.yes⟩

private def money (t n : Tick) : Amount := ⟨t,"Vergleichseuro",some n,.yes⟩

private def filedBalance (s : Schedule) (record : String) (date value : Tick) : Ledger :=
  ⟨s.scope,record,[⟨s.scope,record,.asset (.ordinary (money date value)),.yes⟩],.yes⟩

private def account (person : String) (opening closing : Tick) : GainFile :=
  let s := schedule person
  ⟨s,filedBalance s "Anfang" 100 opening,[],.yes,filedBalance s "Schluss" 420 closing,[],.yes,none⟩
private def debtAccount : GainFile := {account key.first 0 50 with
  opening.positions := [⟨(schedule key.first).scope,"Anfangsdarlehen",.debt (money 100 1000),.yes⟩]}
private def allocationBase : ClaimReview :=
  ⟨"Zahlungsanspruch P41",account key.first 1000 2500,account key.second 1000 1300,
    .terminationWhileBothLiving ⟨ending,.yes⟩,.clearCasesOnly⟩

private def gift : AdvanceTransfer :=
  ⟨key,allocationBase.id,"Zuwendung R24",key.first,key.second,.known 260,"Betrag für eine Ersatzbeschaffung",
    money 260 100,.yes,.express .yes⟩

private def doubtful (standard : Nat) : AdvanceTransfer := {gift with
  designation := .doubtful .yes ⟨some standard,"Vergleichseuro",.yes⟩}
private def credits (transfers : List AdvanceTransfer) : CreditCalculation := ⟨allocationBase,transfers,.yes⟩

private def openGuard (g : Guard) : Bool := !g.established && !g.established false

set_option maxRecDepth 26000
set_option maxHeartbeats 29000000

theorem separation_alone_supports_only_the_disclosure_as_of_the_separation :
    separated.underFirstParagraph.established false ∧
    separated.underSecondParagraph.established ∧ separated.canRequest.established ∧
    (separated.assistanceBase).supported ∧
    ({financial with applications := .noneApplicable .yes}.canRequest).established false ∧
    ({separated with separation.livingApartAtReview := .no}.canRequest).established false := by decide

theorem each_qualifying_application_and_actual_termination_is_a_distinct_disclosure_trigger :
    financial.underFirstParagraph.established ∧
    {financial with applications := .recorded {filed with kind := .annulment} .yes}.underFirstParagraph.established ∧
    {financial with applications := .recorded {filed with kind := .earlySettlementUponEarlyTermination} .yes}.underFirstParagraph.established ∧
    {financial with applications := .recorded {filed with kind := .earlyTermination} .yes}.underFirstParagraph.established ∧
    {financial with schedule := schedule key.first,applications := .noneApplicable .yes}.underFirstParagraph.established ∧
    openGuard {financial with applications := .recorded {filed with applicant := "Dritte Person"} .unknown}.underFirstParagraph ∧
    {financial with applications := .recorded {filed with filed := .known 520} .yes}.underFirstParagraph.established false := by decide

theorem evidence_inventory_participation_valuation_and_official_recording_stay_separate :
    (evidenceRequest.rule separated).supported ∧
    ({evidenceRequest with recipient := "Dritter"}.rule separated).guard.established false ∧
    (participation.bound separated participationSource).established ∧
    (participation.valuation separated).established ∧
    (participation.official separated).established ∧
    ({participation with officeCompetent := .no}.official separated).established false ∧
    ({participation with officeCompetent := .no}.bound separated participationSource).established := by decide

theorem after_divorce_the_separation_route_is_distinct_from_the_termination_route :
    let ended := {separated with schedule := {schedule key.first with cutoff := .divorceProceeding 404 .yes}}
    let accurate := {ended with separation.marriageLegallyExistsAtReview := .no}
    ended.underFirstParagraph.established ∧
    openGuard ended.underSecondParagraph ∧
    ended.underSecondParagraph.gaps.any (·.evidence == .disputed) ∧
    accurate.underSecondParagraph.established false ∧
    accurate.canRequest.established := by decide

theorem dates_before_marriage_and_later_triggers_do_not_support_the_dated_request :
    let early := {evidenceRequest with made := .known 205}
    let beforeMarriage := {separated with separation.separation := .known 90}
    let earlyFiling := {financial with applications := .recorded {filed with filed := .known 80} .yes}
    let lateFiling := {separated with applications := .recorded {filed with filed := .known 300} .yes}
    earlyFiling.canRequest.established false ∧ beforeMarriage.canRequest.established false ∧
    financial.canRequest.established ∧ (early.rule financial).guard.established false ∧
    (evidenceRequest.rule lateFiling).supported := by decide

theorem expressed_allocation_and_the_presumption_for_above_custom_usual_gifts_differ :
    (gift.allocated allocationBase).established ∧
    (gift.presumed allocationBase).established false ∧
    ((doubtful 50).presumed allocationBase).established ∧
    ((doubtful 100).presumed allocationBase).established false ∧
    ({gift with designation := .express .no}.allocated allocationBase).established false ∧
    openGuard ({gift with designation := .unknown}.allocated allocationBase) := by decide

theorem valuation_uses_transfer_date_and_an_earlier_credit_changes_the_donor_gain_then_remainder :
    (allocationBase.payable) = some (mkRat 600 1) ∧
    (gift.creditAmount allocationBase) = some 100 ∧
    ({gift with atTransferValue := money 420 100}.creditAmount allocationBase) = none ∧
    (credits [gift]).donorsGain = some 1600 ∧
    (credits [gift]).nominalAfterDonorAdjustment = some (mkRat 650 1) ∧
    (credits [gift]).remaining = some (mkRat 550 1) := by decide

theorem only_the_reviewed_transfer_and_claim_can_enter_the_exact_credit_calculation :
    let unrelated := {gift with claim := "Andere Forderung"}
    (unrelated.allocated allocationBase).established false ∧
    (credits [unrelated,gift]).remaining = some (mkRat 550 1) ∧
    (credits [gift,gift]).remaining = none ∧
    {credits [gift] with relevantTransfersCompletelyReviewed := .unknown}.remaining = none ∧
    (credits [{gift with atTransferValue := money 260 1500}]).remaining = some 0 := by decide

theorem a_simultaneously_binding_ceiling_is_reported_separately_from_the_calculated_credit :
    let special := {credits [gift] with underlying.debtor := debtAccount}
    special.credits = some 100 ∧
    special.underlying.ceiling = some 50 ∧
    special.nominalAfterDonorAdjustment = some (mkRat 425 1) ∧
    special.remaining = none := by decide

private def sameGiftLoss : LossReview :=
  ⟨allocationBase.debtor.schedule.scope,gift.id,260,260,.yes,⟨.no,.unknown,.unknown,.no,.yes,.unknown,.unknown⟩,
    money 260 100,.yes,some ⟨allocationBase.debtor.schedule.scope,ending.docket,420,40,.yes⟩⟩

private def doubleAdjustment : CreditCalculation :=
  {credits [gift] with underlying.debtor.loss := [sameGiftLoss]}

theorem after_termination_a_payment_cannot_be_an_advance_or_reopen_the_gain :
    let late := {gift with transfer := .known 430,atTransferValue := money 430 100}
    (late.allocated allocationBase).established false ∧
    (credits [late]).donorsGain = some 1500 ∧
    (credits [late]).remaining = some (mkRat 600 1) := by decide

theorem a_gift_and_the_same_attributed_loss_are_not_added_twice :
    doubleAdjustment.underlying.addedBack = some 100 ∧
    (gift.allocated doubleAdjustment.underlying).established ∧
    doubleAdjustment.credits = some 100 ∧ openGuard doubleAdjustment.distinctAdjustments ∧
    doubleAdjustment.donorsGain = none ∧ doubleAdjustment.remaining = none := by decide

private def demo (id description : String) (rows : List (Branch String)) : PackageCase :=
  ⟨"ZAU-" ++ id,description,rows,some relation.asOf,[],[]⟩

def cases : List PackageCase := [
  demo "TRENNUNG-OHNE-SCHEIDUNGSANTRAG" "Das Getrenntleben bei fortbestehender Ehe ist belegt. Ein Beendigungsverfahren ist nach abgeschlossener Prüfung ausgeschlossen."
    (separated.rules ++ [separated.assistanceBase]),
  demo "AUSKUNFT-ZUM-GUETERSTANDSENDE" "Der Güterstand ist wirksam beendet. Für die bezeichneten Positionen sind die Auskunft und der Zeitpunkt gesondert zugeordnet."
    ({financial with schedule := schedule key.first,applications := .noneApplicable .yes}.rules),
  demo "AUSKUNFT-ANTRAG" "Die auf den Vermögensbereich bezogene Auskunft wird nach einem wirksam gestellten Scheidungsantrag verlangt."
    (financial.rules),
  demo "AUSKUNFT-TRENNUNG-UND-AUFHEBUNGSANTRAG" "Ein wirksam gestellter Antrag auf Eheaufhebung trägt zusätzlich die Auskunft über den Trennungsbestand."
    ({separated with applications := .recorded {filed with kind := .annulment} .yes}.rules),
  demo "AUSKUNFT-BELEGANFORDERUNG" "Die Auskunft ist zugeordnet. Belege über bezeichnete Sachverhalte wurden beim richtigen Adressaten verlangt."
    ([evidenceRequest.rule separated,separated.assistanceBase] ++ participation.rules separated),
  demo "AUSKUNFT-BELEGANFORDERUNG-ANDERE-AKTE" "Die vorgelegte Anforderung betrifft eine andere Auskunft."
    [{evidenceRequest with disclosure := "Andere Auskunft"}.rule separated],
  demo "AUSKUNFT-BELEGANFORDERUNG-ZU-FRUEH" "Der Auskunftsanspruch über die Berechnungspositionen ist am späteren Prüftag belegt. Die bezeichneten Belege wurden vor dem eröffneten Antragsweg angefordert."
    (financial.rules ++ [{evidenceRequest with made := .known 205}.rule financial]),
  demo "WERTE-UND-ANGEMESSENE-AUFNAHME" "Eine Verbindlichkeit ist zu bewerten, der Berechtigte verlangt Teilnahme und Aufnahme durch einen zuständigen Notar."
    (participation.rules financial),
  demo "ANRECHNUNG-AUSDRUECKLICH-BESTIMMT" "Die Zuwendung ist ausdrücklich für diese Forderung zur Anrechnung bestimmt. Dem Zugewinn des zuwendenden Ehegatten werden 100 Vergleichseuro hinzugefügt."
    (credits [gift]).rules,
  demo "ANRECHNUNG-VERMUTUNG-UEBER-UEBLICHEN-WERT" "Die Bestimmung ist zweifelhaft. Nach den konkreten Lebensverhältnissen übersteigt der Wert ein übliches Gelegenheitsgeschenk."
    (credits [doubtful 50]).rules,
  demo "ANRECHNUNG-KEIN-UEBERSCHREITEN" "Der bekannte Betrag der zugewendeten Position entspricht dem Wert üblicher Gelegenheitsgeschenke."
    (credits [doubtful 100]).rules,
  demo "ANRECHNUNG-ZUWENDUNGSSTICHTAG-VERFEHLT" "Die Zuwendung wurde ausdrücklich zur Anrechnung bestimmt. Die vorgelegte Bewertung gilt für einen anderen Zeitpunkt."
    (credits [{gift with atTransferValue := money 420 100}]).rules,
  demo "ANRECHNUNG-ZAHLUNG-NACH-GUETERSTANDSENDE" "Der als Zuwendung bezeichnete Zahlungsvorgang ist erst nach dem Güterstandsende bewirkt."
    (credits [{gift with transfer := .known 430,atTransferValue := money 430 100}]).rules,
  demo "ANRECHNUNG-UND-DIESELBE-VERMOEGENSMINDERUNG" "Dieselbe Zuwendung ist zugleich als hinzugerechnete Vermögensminderung erfasst. Die Behandlung der Überschneidung bleibt offen."
    doubleAdjustment.rules,
  demo "ANRECHNUNG-UND-BINDENDE-OBERGRENZE" "Zuwendung und Betragsgrenze sind unabhängig berechnet. Das Zusammenwirken lässt in diesem Berechnungsprofil die Restforderung offen."
    ({credits [gift] with underlying.debtor := debtAccount}.rules)]

def package : Package :=
  ⟨"accrued-gains-disclosure-credit","Auskunft und Anrechnung beim Zugewinnausgleich (§§ 1379–1380 BGB)",cases⟩

end GermanLegalLean.BGB.AccruedGainsDisclosureCreditCases
