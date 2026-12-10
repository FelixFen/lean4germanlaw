import GermanLegalLean.Statutes.BGB.PostDivorceDisclosure

namespace GermanLegalLean.Verification.IndependentPostDivorceDisclosure

open GermanLegalLean.BGB

open PostDivorceCare
open MarriageImpediments (Key)

private def family : Key := ⟨"Ehe HW19", "Geschiedene Eheperson Beate Arndt", "Geschiedene Eheperson Tobias Umland"⟩
private def caseRecord : DivorceRequirements.Case := ⟨family,"Scheidungssache D71","Zuständiges Familiengericht",190,700,.unknown,.yes⟩
private def petition : DivorceRequirements.Petition := ⟨family,caseRecord.proceeding,"Antrag A38",family.first,.known 330,.yes,.yes⟩
private def ruling : DivorceRequirements.Decision := ⟨family,caseRecord.proceeding,caseRecord.familyCourt,petition.petition,
  "Scheidungsbeschluss GD7",.known 425,.known 470,.yes,.unknown,.unknown⟩
private def claim : ClaimKey := ⟨family,caseRecord.proceeding,family.first,family.second,"Exakt bezeichneter ungedeckter Teil U31"⟩
private def at530 : Review := ⟨claim,caseRecord,petition,ruling,530,.yes⟩
open PostDivorceDisclosure
open AccountingAndSwornStatements (Inventory DocumentEvent AffidavitRef CareReview AffidavitCase Demand CourtAmendmentOrder AmendmentCase ProtocolRecord SwornAct TakingCost CostCase)

private def inquiry : Inquiry := ⟨claim,family.first,family.second,.income,"Gebundener Einkommenszeitraum S36"⟩
private def requested : Receipt := ⟨inquiry,"Tatsächlich zugegangenes Verlangen A19",.known 520,.yes,.unknown⟩
private def disclosure : Disclosure := ⟨inquiry,requested,.yes,.firstRequest .yes⟩
private def before : PriorDisclosure := ⟨inquiry,"Früher vollständig erteilter Datenstand",.known 486,.yes,528,.yes,.unknown,[],.yes⟩
private def renewed := {disclosure with history := .repeat before}
private def morePay : MaterialDevelopment := ⟨inquiry,"Rechtlich wesentlich höheres Arbeitseinkommen",.substantiallyHigherEarnings,511,.yes,.unknown⟩
private def moreAssets : MaterialDevelopment := ⟨inquiry,"Speziell bezeichneter neuer Vermögenserwerb",.furtherAssetsAcquired,514,.yes,.unknown⟩
private def openIssue (v : Guard) : Bool := !v.established && !v.established false
private def disputed (v : Guard) : Bool := v.premises.any (·.evidence == Evidence.disputed)
private def otherDirection : Inquiry := {inquiry with requesting := family.second, responding := family.first, topic := .assets}
private def otherReceipt := {requested with inquiry := otherDirection, received := .known 505}
private def otherDiscovery := {disclosure with inquiry := otherDirection, demand := otherReceipt}

theorem reciprocal_purpose_and_actual_reception_are_independent_from_assumed_support_entitlement :
    (disclosure.owed at530).established ∧ (otherDiscovery.owed at530).established ∧
    (disclosure.owed {at530 with notAbleToSupportSelfInThisPortion := .unknown}).established ∧
    ({disclosure with purposeRelevantToAscertainSupportClaimOrObligation := .no}.owed at530).established false ∧
    openIssue ({disclosure with demand := otherReceipt}.owed at530) ∧
    ({disclosure with demand.received := .known 459}.owed at530).established false ∧
    openIssue ({disclosure with demand.received := .known 470}.owed at530) ∧
    ({disclosure with demand.received := .known 470, demand.followsDivorceFinalityWithinSameTick := .yes}.owed at530).established := by decide

theorem the_two_year_disclosure_gate_uses_actual_receipt_and_disjunctive_material_change :
    (renewed.owed at530).established false ∧
    ({renewed with demand.received := .known 528}.owed at530).established ∧
    openIssue ({renewed with history := .repeat {before with expirationDateLegallyCalculated := .unknown}}.owed at530) ∧
    disputed ({renewed with history := .repeat {before with supplied := .known 521}}.owed at530) ∧
    ({renewed with history := .repeat {before with credibleDevelopments := [morePay]}}.owed at530).established ∧
    ({renewed with history := .repeat {before with credibleDevelopments := [moreAssets]}}.owed at530).established := by decide

private def singleRefutedPay := {morePay with developmentCrediblyEstablished := .no}
private def isolatedNegative := {renewed with history := .repeat {before with credibleDevelopments := [singleRefutedPay], absenceOfAnyLegallySufficientCredibleDevelopmentEstablished := .unknown}}
private def absentEvidenceAlone := {renewed with history := .repeat {before with absenceOfAnyLegallySufficientCredibleDevelopmentEstablished := .unknown}}

theorem a_disproved_change_does_not_rule_out_independent_disclosure_grounds :
    openIssue (absentEvidenceAlone.owed at530) ∧
    (singleRefutedPay.supportsEarlierRepetition inquiry 486 520).established false ∧
    openIssue (isolatedNegative.owed at530) ∧
    ({renewed with history := .repeat {before with credibleDevelopments := [singleRefutedPay]}}.owed at530).established false ∧
    disputed ({renewed with history := .repeat {before with credibleDevelopments := [morePay,singleRefutedPay]}}.owed at530) ∧
    ({renewed with history := .repeat {before with credibleDevelopments := [morePay,singleRefutedPay,moreAssets]}}.owed at530).established := by decide

private def employerProof : VoucherDemand := ⟨{requested with act := "Gesondertes Verlangen nach konkreten Arbeitsnachweisen"},
  .employerCertificate "Arbeitgeberstelle G12" .yes,.asPartOfCurrentDisclosure⟩
private def stillDueVoucher := {employerProof with basis := .stillDueUnderIdentifiedEarlierRequest "Frühere gebundene Auskunft" .yes}

private def timedAct (name : String) (stamp : Tick) : PerformanceBreach.Occurrence := ⟨name,stamp,.yes⟩
private def doc : DocumentEvent := ⟨otherDiscovery.key,"Verzeichnis genau der konkret zugeordneten Werte",family.first,family.second,
  timedAct "Vorgelegtes Bestandsverzeichnis" 510,.yes,.yes,.no,.no⟩
private def inventoryList : Inventory := ⟨otherDiscovery.key,530,.yes,.yes,.no,.yes,⟨some doc,.yes⟩⟩
private def oathRef : AffidavitRef := ⟨otherDiscovery.key,.inventory,doc.document⟩
private def oathRequest : Demand := ⟨oathRef,family.second,family.first,timedAct "Konkretes Verlangen nach Bestandsversicherung" 516,.yes⟩
private def affidavit : AffidavitCase := ⟨oathRef,530,.inventory inventoryList,⟨some (⟨oathRef,.inventory,.yes⟩ : CareReview),.yes⟩,.no,⟨some oathRequest,.yes⟩⟩
private def court := "Zuständiges Gericht G42"
private def courtOrder : CourtAmendmentOrder := ⟨oathRef,"Konkrete zulässige Anpassung des Versicherungsinhalts",court,timedAct "Ergangener Änderungsbeschluss" 522,.yes⟩
private def amendment : AmendmentCase := ⟨affidavit,court,courtOrder.candidate,.yes,.yes,⟨some courtOrder,.yes⟩⟩
private def protocol : ProtocolRecord := ⟨oathRef,"Tatsächlich abgegebene Bestandsversicherung",court,timedAct "Protokoll genau dieser Erklärung" 526,.inProtocol .yes⟩
private def swear : SwornAct := ⟨oathRef,protocol.statement,family.first,court,timedAct "Tatsächlich abgegebene Erklärung" 525,.yes,.yes,protocol⟩
private def expenses : TakingCost := ⟨oathRef,swear.statement,court,timedAct "Kosten fallen an" 528,.yes,some 1450⟩
private def explicitCost : CostCase := ⟨affidavit,⟨some swear,.yes⟩,⟨some expenses,.yes⟩⟩
private def inventory : InventoryReview := ⟨inventoryList,some affidavit,some amendment,some explicitCost,.unknown⟩

theorem vouchers_and_inventory_affidavit_effects_follow_their_bound_events :
    (employerProof.owed disclosure at530).established ∧
    (employerProof.owed renewed at530).established false ∧
    (stillDueVoucher.owed renewed at530).established ∧
    (inventory.qualified otherDiscovery at530).established ∧
    (inventory.owesOath otherDiscovery at530).established ∧
    (inventory.courtPower otherDiscovery at530).established ∧
    (inventory.appliedAmendment otherDiscovery at530).established ∧
    (inventory.accruedCosts otherDiscovery at530).established ∧
    ({inventory with affidavit := some {affidavit with matterOfMinorImportance := .yes}}.owesOath otherDiscovery at530).established false ∧
    openIssue ({inventory with takingCosts := none}.accruedCosts otherDiscovery at530) ∧
    ({inventory with takingCosts := some {explicitCost with fees.selected := some {expenses with responsibleAuthority := "Fremder Kostenträger"}}}.accruedCosts otherDiscovery at530).established false := by decide

#print axioms vouchers_and_inventory_affidavit_effects_follow_their_bound_events
#print axioms reciprocal_purpose_and_actual_reception_are_independent_from_assumed_support_entitlement
#print axioms the_two_year_disclosure_gate_uses_actual_receipt_and_disjunctive_material_change
#print axioms a_disproved_change_does_not_rule_out_independent_disclosure_grounds

end GermanLegalLean.Verification.IndependentPostDivorceDisclosure
