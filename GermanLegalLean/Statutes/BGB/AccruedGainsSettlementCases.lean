import GermanLegalLean.Statutes.BGB.AccruedGainsInventory
import GermanLegalLean.Statutes.BGB.AccruedGainsClaim

namespace GermanLegalLean.BGB.AccruedGainsSettlementCases

open FamilySupport MaritalPropertyAdministration AccruedGainsValuation AccruedGainsAccounting
open AccruedGainsInventory AccruedGainsClaim AccruedGainsAtTermination
open MarriageImpediments (Key)
open Std.Internal (mkRat)

private def key : Key := ⟨"Ehe U91","Nadja Sohn","Justus Bahr"⟩
private def couple : Couple := ⟨key,130,500,.yes,.yes,.no⟩
private def regime : Regime := ⟨couple,100,130,.noEffectiveDifferentAgreement .yes⟩
private def ending : EndOfRegime := ⟨key,"Aufhebung Z9",.known 420,.yes⟩
private def schedule (person : String) : Schedule :=
  ⟨⟨key,person,"Vergleichseuro"⟩,regime,ending,100,.yes,.termination .yes⟩

private def payer := schedule key.first
private def counterpart := schedule key.second
private def money (t n : Nat) : Amount := ⟨t,"Vergleichseuro",some n,.yes⟩

private def positions (s : Schedule) (t savings loans : Nat) : List Position := [
  ⟨s.scope,"Bargeldbestand",.asset (.ordinary (money t savings)),.yes⟩,
  ⟨s.scope,"Kreditschuld",.debt (money t loans),.yes⟩]

private def file (s : Schedule) (starts startsDebt finishes finishesDebt : Nat) : GainFile :=
  let below := s.closingAt.getD 420
  ⟨s,⟨s.scope,"Anfangsbestand",positions s 100 starts startsDebt,.yes⟩,[],.yes,
    ⟨s.scope,"Endbestand",positions s below finishes finishesDebt,.yes⟩,[],.yes,none⟩

private def solvent := file payer 1000 0 2401 0
private def weaker := file counterpart 1000 0 1400 0
private def illiquid := file payer 0 1000 50 40
private def indebted := file payer 0 1000 50 100
private def age : TenYearsReview := ⟨payer.scope,ending.docket,420,220,.yes⟩
private def depleted : LossReview :=
  ⟨payer.scope,"Weggabe G9",390,390,.yes,⟨.yes,.no,.no,.no,.no,.no,.no⟩,money 390 100,.yes,some age⟩

private def claim (debit credit : GainFile) : ClaimReview :=
  ⟨"Ausgleich A8",debit,credit,.terminationWhileBothLiving ⟨ending,.yes⟩,.clearCasesOnly⟩

private def jointTarget : InventorySubject := ⟨payer.scope,"Verzeichnis V8","Gesamtes Anfangsvermögen",.yes,.yes⟩
private def joint : JointInventory := ⟨jointTarget,.known 200,.yes,.yes⟩
private def partialTarget := {jointTarget with id := "Teil T1",extent := "Immobilien",coversEntireInitialInventory := .no}
private def remainder := {jointTarget with id := "Teil T2",extent := "Verbleibende Anfangsschulden",coversEntireInitialInventory := .no}
private def partialList := {joint with subject := partialTarget}

private def party : InventoryParty := ⟨jointTarget,key.second,key.first⟩
private def prepared : InventoryExecution := ⟨jointTarget,.known 200,some "21. März",.yes,.yes,.yes⟩
private def request : ServiceRequest :=
  ⟨party,"Antrag V12",.known 195,.officialRecording .notary "Notarin Wenzel" .yes,.yes⟩
private def expert : ExpertReview := ⟨party,.liability "Darlehensschuld D43",.yes⟩

private def agreement : DissolutionAgreement :=
  ⟨key,"Scheidungsfolgenregelung S21","Ehesache J15",.known 260,.known 220,.yes,.yes,.yes,
    .judicialSettlement "Scheidungsfolgenregelung S21" "Ehesache J15" .yes .yes⟩
private def early : AdvanceDisposition :=
  ⟨key,key.first,"Abtretungsverpflichtung X9",.known 240,.yes,none,.yes⟩

private def supports (rows : List (Branch String)) (id : String) (positive := true) : Bool :=
  rows.any (fun row => row.id == id && row.guard.established positive)
private def openGuard (g : Guard) : Bool := !g.established && !g.established false
private def openRow (rows : List (Branch String)) (id : String) : Bool :=
  rows.any (fun row => row.id == id && openGuard row.guard)

set_option maxRecDepth 25000
set_option maxHeartbeats 25000000

theorem a_jointly_determined_inventory_is_presumed_correct_between_only_those_spouses :
    (joint.presumedCorrect payer key).established ∧
    (joint.presumedCorrect payer {key with second := "Dritte Person"}).established false ∧
    openGuard ({joint with sharedDeterminationOfTheValue := .unknown}.presumedCorrect payer key) ∧
    ({joint with sharedIdentificationOfTheComposition := .no}.presumedCorrect payer key).established false := by decide

theorem both_spouses_can_demand_cooperation_and_the_initiating_party_bears_expenses :
    (party.cooperation payer).supported ∧
    ({party with claimant := key.first,other := key.second}.cooperation payer).supported ∧
    ({party with other := party.claimant}.cooperation payer).guard.established false ∧
    (prepared.executed payer).established ∧
    ({prepared with signedBySecondSpouse := .no}.executed payer).established false ∧
    (request.permitted payer).established ∧
    (request.requested payer).established ∧
    ({request with madeAt := .known 95}.requested payer).established false ∧
    ({request with service := .officialRecording .authority "Andere Stelle" .no}.permitted payer).established false ∧
    ({request with requestedInThisMatter := .no}.requested payer).established false ∧
    (expert.rule payer).supported ∧
    ({expert with target := .asset "Werkzeugbestand"}.rule payer).supported := by decide

theorem a_missing_or_partial_inventory_affects_only_the_scope_actually_unrecorded :
    let missing := InventoryAvailability.noMatchingRecord .yes
    supports (missing.presumptionRules jointTarget solvent) "endvermoegen-als-zugewinn-vermutet" ∧
    supports (missing.presumptionRules jointTarget solvent) "ende-als-vermutungsbezogener-betrag" ∧
    ((InventoryAvailability.documented joint .yes).absent jointTarget payer).established false := by decide

theorem partial_inventory_does_not_prove_globally_missing_positions_or_amounts :
    let partialAbsence := InventoryAvailability.remainingUnrecordedExtent partialList .yes
    let listed := InventoryAvailability.documented partialList .no
    supports (partialAbsence.presumptionRules remainder solvent) "endvermoegen-als-zugewinn-vermutet" ∧
    openRow (partialAbsence.presumptionRules remainder solvent) "ende-als-vermutungsbezogener-betrag" ∧
    openGuard (partialAbsence.absent jointTarget payer) ∧
    (partialAbsence.absent jointTarget payer).gaps.any (·.evidence == .disputed) ∧
    partialAbsence.presumptionAmount jointTarget solvent = none ∧
    openGuard (listed.absent remainder payer) ∧
    openGuard (InventoryAvailability.unknown.absent jointTarget payer) := by decide

theorem the_full_presumption_uses_ending_assets_after_qualified_additions :
    let missing := InventoryAvailability.noMatchingRecord .yes
    let adjusted := {illiquid with loss := [depleted]}
    missing.presumptionAmount jointTarget adjusted = some 110 ∧
    missing.presumptionAmount jointTarget {adjusted with lossFileComplete := .unknown} = none ∧
    missing.presumptionAmount jointTarget weaker = none ∧
    supports (missing.presumptionRules jointTarget {adjusted with lossFileComplete := .unknown})
      "endvermoegen-als-zugewinn-vermutet" := by decide

theorem half_the_exact_surplus_requires_comparable_accounts_for_different_spouses :
    (claim solvent weaker).nominal = some (mkRat 1001 2) ∧
    (claim solvent weaker).payable = some (mkRat 1001 2) ∧
    (claim weaker solvent).basis.established false ∧
    (claim solvent solvent).nominal = none ∧
    (claim solvent {weaker with schedule.scope.comparisonUnit := "Abweichende Einheit"}).nominal = none := by decide

theorem the_cap_uses_available_net_assets_plus_each_qualified_addition :
    (claim illiquid weaker).nominal = some (mkRat 305 1) ∧
    (claim illiquid weaker).ceiling = some 10 ∧
    (claim illiquid weaker).payable = some (mkRat 10 1) ∧
    (claim {illiquid with loss := [depleted]} weaker).ceiling = some 110 ∧
    (claim {illiquid with loss := [depleted]} weaker).payable = some (mkRat 110 1) ∧
    (claim indebted weaker).payable = some 0 ∧
    (claim indebted weaker).payableGuard.established false := by decide

theorem mixed_debt_and_addition_can_be_compared_under_separate_explicit_profiles :
    let unsettled := claim {indebted with loss := [depleted]} weaker
    openGuard unsettled.ceilingBasis ∧ unsettled.ceiling = none ∧
    {unsettled with ceilingProfile := .nonnegativeBase .yes}.ceiling = some 100 ∧
    {unsettled with ceilingProfile := .signedAddition .yes}.ceiling = some 50 := by decide

private def valuationDebtor := file {payer with cutoff := .divorceProceeding 404 .yes} 1000 0 2401 0
private def valuationCreditor := file {counterpart with cutoff := .divorceProceeding 404 .yes} 1000 0 1400 0

theorem computation_and_right_of_transfer_can_have_different_effective_dates :
    let q := claim valuationDebtor valuationCreditor
    (q.rules.any fun row => row.id == "haelfte-des-zugewinnueberschusses" && row.eventAt == some 404 && row.supported) ∧
    (q.rules.any fun row => row.id == "ausgleichsforderung-vererblich" && row.eventAt == some 420 && row.supported) ∧
    (q.rules.any fun row => row.id == "ausgleichsforderung-uebertragbar" && row.eventAt == some 420 && row.supported) ∧
    (claim {solvent with schedule.regime.marriage.asOf := 400} {weaker with schedule.regime.marriage.asOf := 400}).payable = none := by decide

theorem qualifying_judicial_protocol_can_replace_notarial_form_for_the_exact_agreement :
    (agreement.applies payer).established ∧ agreement.form.established ∧ agreement.protocol.established ∧
    {agreement with record := .judicialSettlement "Andere Abrede" "Ehesache J15" .yes .yes}.protocol.established false ∧
    openGuard {agreement with record := .judicialSettlement "Andere Abrede" "Ehesache J15" .yes .yes}.form ∧
    {agreement with record := .noRequiredForm .yes}.form.established false ∧
    {agreement with record := .notarized agreement.id .yes}.form.established ∧
    ({agreement with proceedingStillPendingForAgreement := .no}.applies payer).established false ∧
    ({agreement with agreementAt := .known 99,proceedingPendingFrom := .known 94}.applies payer).established false ∧
    ({agreement with agreementAt := .known 210}.applies payer).established false := by decide

theorem outside_the_specified_dissolution_agreement_a_prior_obligation_is_prohibited :
    let reserved := {early with
      instrument := agreement.id
      attemptedAt := agreement.agreementAt
      reservedDissolutionAgreement := some agreement}
    (early.prohibited payer).established ∧
    ({early with attemptedAt := .known 420}.prohibited payer).established false ∧
    (reserved.prohibited payer).established false ∧
    openGuard ({reserved with instrument := "Fremde Abrede"}.prohibited payer) ∧
    openGuard ({early with expresslyNoQualifyingDissolutionAgreement := .unknown}.prohibited payer) := by decide

private def demo (id description : String) (rows : List (Branch String)) : PackageCase :=
  ⟨"ZA-" ++ id,description,rows,some couple.asOf,[],[]⟩

def cases : List PackageCase := [
  demo "GEMEINSAMES-VERZEICHNIS" "Beide Ehegatten haben für dieselbe abgegrenzte Liste Wert und Bestand gemeinsam festgestellt."
    [joint.rule payer key,{joint with sharedIdentificationOfTheComposition := .no}.rule payer key],
  demo "MITWIRKUNG-KOSTENVORSCHUSS-UND-SACHVERSTAENDIGE" "Die Ehegatten können jeweils Mitwirkung verlangen. Der antragstellende Ehegatte trägt die Kosten der beantragten Aufnahme und einer eigenen Sachverständigenbewertung."
    ([party.cooperation payer,{party with claimant := key.first,other := key.second}.cooperation payer,prepared.rule payer,expert.rule payer] ++
      request.rules payer),
  demo "BEGLAUBIGUNG-ERST-BEI-VERLANGEN-KOSTEN" "Die öffentliche Beglaubigung kann verlangt werden. Ein konkretes Verlangen ist ausdrücklich verneint."
    ({request with service := .certifySignatures,requestedInThisMatter := .no}.rules payer),
  demo "VERLANGEN-VOR-DIESER-EHESCHLIESSUNG" "Die datierte Anforderung einer Beglaubigung fiel vor die Eheschließung der beiden Beteiligten."
    ({request with service := .certifySignatures,madeAt := .known 95}.rules payer),
  demo "KEIN-VERZEICHNIS-NACHGEWIESEN" "Eine für den gesamten Anfangsbestand maßgebliche Liste fehlt nach vollständiger Sachprüfung."
    ((InventoryAvailability.noMatchingRecord .yes).presumptionRules jointTarget solvent),
  demo "TEILVERZEICHNIS-BETRAG-OFFEN" "Für das Vermögen liegt ein Teilverzeichnis vor. Ein separates Verzeichnis für die restlichen bekannten Anfangsschulden ist ausdrücklich ausgeschlossen."
    ((InventoryAvailability.remainingUnrecordedExtent partialList .yes).presumptionRules remainder solvent),
  demo "TEILVERZEICHNIS-UND-WIDERSPRUCH-ZUM-GESAMTFEHLBESTAND" "Ein vorhandenes Teilverzeichnis wird neben der Behauptung geprüft, im gesamten Umfang sei eine Aufnahme unterblieben."
    ((InventoryAvailability.remainingUnrecordedExtent partialList .yes).presumptionRules jointTarget solvent),
  demo "VERMUTUNGSBETRAG-NACH-HINZURECHNUNG" "Das Verzeichnis fehlt. Der Saldo zum Endstichtag beträgt 10. Eine geprüfte Vermögensminderung erhöht die gesetzliche Vermutungsbasis um 100."
    ((InventoryAvailability.noMatchingRecord .yes).presumptionRules jointTarget {illiquid with loss := [depleted]}),
  demo "VERZEICHNIS-UNGEKLAERT" "Ob das Verzeichnis angelegt wurde, ist offen."
    (InventoryAvailability.unknown.presumptionRules jointTarget solvent),
  demo "HALBER-UEBERSCHUSS" "Die Zugewinne betragen 1401 und 400. Die Hälfte der Differenz wird exakt als 1001/2 Vergleichseuro berechnet."
    (claim solvent weaker).rules,
  demo "OBERGRENZE-NETTOBESTAND" "Der Zugewinnüberschuss führt vor Begrenzung zu 305 Vergleichseuro. Der tatsächliche Netto-Endbestand begrenzt den Anspruch auf 10."
    (claim illiquid weaker).rules,
  demo "OBERGRENZE-MIT-HINZURECHNUNG" "Das tatsächlich vorhandene Nettovermögen beträgt 10. Eine bezifferte Vermögensminderung erhöht die Obergrenze um 100."
    (claim {illiquid with loss := [depleted]} weaker).rules,
  demo "UEBERSCHULDUNG-UND-HINZURECHNUNG-OFFEN" "Es liegt ein negativer Netto-Endbestand und eine gesetzliche Hinzurechnung vor. Der Umgang mit der Obergrenze in dieser Kombination bleibt offen."
    (claim {indebted with loss := [depleted]} weaker).rules,
  demo "RECHTSSCHEIDUNG-RECHNUNG-UND-ENTSTEHUNG" "Die Berechnung knüpft an die Rechtshängigkeit an. Die übertragbare und vererbliche Forderung entsteht später beim Güterstandsende."
    (claim valuationDebtor valuationCreditor).rules,
  demo "BEURKUNDUNGSERSETZENDES-PROTOKOLL" "Der konkrete Vergleich in Ehesachen wurde protokolliert."
    (agreement.rules payer),
  demo "FREMDES-PROTOKOLL" "Ein gerichtliches Protokoll liegt vor und bezeichnet eine andere Abrede."
    ({agreement with record := .judicialSettlement "Andere Abrede" "Ehesache J15" .yes .yes}.rules payer),
  demo "VEREINBARUNG-VOR-DIESER-EHESCHLIESSUNG" "Protokoll und Verfahren datieren vor dem Beginn der bezeichneten Ehe."
    ({agreement with agreementAt := .known 99,proceedingPendingFrom := .known 94}.rules payer),
  demo "DISPOSITION-VOR-GUETERSTANDSENDE" "Eine Verpflichtung zur Verfügung über die Forderung wird vor Beendigung des Güterstands versucht. Die spezielle Auflösungsvereinbarung ist ausgeschlossen."
    [early.rule payer],
  demo "DISPOSITION-IM-AUFLOESUNGSVERFAHREN" "Die konkret zugeordnete Vereinbarung regelt den Zugewinnausgleich während eines Auflösungsverfahrens für den Auflösungsfall."
    (agreement.rules payer ++ [{early with
      instrument := agreement.id
      attemptedAt := agreement.agreementAt
      reservedDissolutionAgreement := some agreement}.rule payer])]

def package : Package :=
  ⟨"accrued-gains-settlement","Verzeichnis und Ausgleichsforderung (§§ 1377–1378 BGB)",cases⟩

end GermanLegalLean.BGB.AccruedGainsSettlementCases
