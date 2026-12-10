import GermanLegalLean.Statutes.BGB.PartnershipLiquidationAccounting
import GermanLegalLean.Statutes.BGB.PartnershipLiquidatorAuthorityCases

namespace GermanLegalLean.BGB.PartnershipLiquidationAccountingCases

open PartnershipFormationAndSeatCases (active subject entered time isOpen)
open PartnershipLiquidationBasis (ChapterReview)
open PartnershipLiquidationBasisCases (ordinary defaultRule privateCreditorCase knownMember actingForMember)
open PartnershipLiquidatorAuthorityCases (majorityActRoster)
open PartnershipLiquidationOperations PartnershipLiquidationAccounting
open Std.Internal (Rat mkRat)

def instruction : Instruction := ⟨ordinary.phase.key,"I-37","Geschäftlich gebotene Sicherung während der Abwicklung",time "Bindende Weisung beschlossen" 37,
  "Luise",time "Weisung Luise tatsächlich mitgeteilt" 39,.unanimous .yes,.yes,.unknown,.unknown,.yes⟩
def otherRoster := {majorityActRoster with dissolution := privateCreditorCase.phase.key}
def instructionClause : ChapterReview := .statutory privateCreditorCase.phase.key .instructions 40 .yes
def approval : ApprovalPosition := ⟨subject,privateCreditorCase.phase.key,instruction.id,
  .terminatingCreditor ⟨privateCreditorCase.phase.key,"Alma","Egon"⟩,"Egon",.found (some (time "Der kündigende Privatgläubiger stimmt genau dieser Weisung zu" 38)),
  .yes,.yes,.unknown,.unknown,.unknown⟩
def majorityInstruction : Instruction := {instruction with
  dissolution := privateCreditorCase.phase.key
  adoption := .majority .yes .yes [approval] .yes}

def administratorApproval (atTime : Tick) : ApprovalPosition :=
  let consent := time "Irina stimmt der tatsächlich geprüften Mehrheitsweisung zu" atTime
  let atDecision := {actingForMember.appointment with relevantAction := instruction.decided.name,assessedAt := instruction.decided.atTime}
  let atConsent := {actingForMember.appointment with relevantAction := consent.name,assessedAt := consent.atTime}
  ⟨subject,ordinary.phase.key,instruction.id,.administrator {knownMember with assessedAt := 37} atDecision,"Irina",.found (some consent),
    .yes,.yes,.unknown,.unknown,.found atConsent⟩

def stage := SettlementStage.ofLiquidation ordinary active

def pending : PendingTask := ⟨stage,"V-1","Abwicklung altes Kundenbaugeschäft",.endPendingBusiness,time "Tatsächlich laufender Auftrag vor seiner Beendigung erfasst" 24,.yes,.yes⟩
def receivable : PendingTask := {pending with id := "V-2", matter := "Forderung auf den Lohn der Gesellschaft",kind := .collectReceivable}
def otherProperty : PendingTask := {pending with id := "V-3",matter := "verwertbare Maschine der Gesellschaft",kind := .sellRemainingAsset}
def additionalTransport : LinkedNewBusiness := ⟨stage,pending.id,"Neuer Transportauftrag zur Beendigung des Kundenauftrags",
  time "Rechtlich geprüfter Transportauftrag für den bestehenden Kundenauftrag" 28,.yes,.unknown⟩
def signedAndMarked : Signature := ⟨ordinary.phase.key,"Luise",time "Luise unterzeichnet im Namen der Gesellschaft" 40,
  .entered entered,.yes,.found (some "in Liquidation"),.yes⟩

def debtA : CreditorPosition := ⟨stage,"D-1","Ost GmbH",time "Offene fällige Forderung iHv 1.800 EUR bestätigt" 32,.satisfy,.found 180000,.yes,.yes⟩
def debtB : CreditorPosition := ⟨stage,"D-2","West GmbH",time "Streitige noch nicht fällige Forderung mit Sicherungsbetrag 1.200 EUR" 33,
  .holdNotDueAndDisputed,.found 120000,.yes,.yes⟩
def machineContribution : ContributionPosition := ⟨stage,"BE-1","Béa",time "Einbringung der Maschine tatsächlich vollzogen" 18,
  .asset (.found 40000),.found 0,.yes,.yes⟩
def cashContribution : ContributionPosition := ⟨stage,"BE-2","Caro",time "Geldbeitrag tatsächlich geleistet" 19,
  .cash (.found 100000),.found 0,.yes,.yes⟩
def serviceContribution := {machineContribution with position := "BE-3",value := .services (.found none),given := time "Dienst als Beitrag erbracht" 23}
def useContribution := {machineContribution with position := "BE-4",value := .useOfObject (.found none),given := time "Nutzung als Beitrag tatsächlich gewährt" 24}
def creditorsMet : CreditorStageClosed := ⟨stage,time "Die vorrangigen Gläubiger sind bezahlt oder geschützt" 34,.yes,.yes⟩
def balanceAfterAll : Ledger := ⟨stage,"Schlussrechnung 6",.found 500000,[debtA,debtB],[machineContribution,cashContribution,serviceContribution,useContribution],.yes,.yes⟩
def canDistribute : DistributionReady := ⟨stage,balanceAfterAll.id,time "Belegte Rückerstattung der Beiträge nach der Gläubigerstufe" 37,.yes,.yes⟩
def weightsForSurplus : AllocationWeights := ⟨stage,balanceAfterAll.id,[⟨"Alma",3⟩,⟨"Béa",1⟩,⟨"Caro",0⟩],.yes,.yes⟩
def shortfall : Ledger := {balanceAfterAll with id := "Schlussrechnung mit Fehlbetrag 7",remainingPoolBeforeListedAllocations := .found 340000}
def weightsForShortfall : AllocationWeights := ⟨stage,shortfall.id,[⟨"Alma",50⟩,⟨"Béa",30⟩,⟨"Caro",20⟩],.yes,.yes⟩
def unpaid : UncollectibleShare := ⟨stage,shortfall.id,"Alma",time "Uneinbringlicher Teil gerade der auf Alma entfallenden Haftung bekannt geworden" 39,
  .found 0,.found 50000,.yes⟩
def partiallyCollected : UncollectibleShare := {unpaid with alreadyCollected := .found 20000,additionallyUncollectible := .found 30000}
def fractionalSurplus : Ledger := {balanceAfterAll with remainingPoolBeforeListedAllocations := .found 440001}
def threeEqualShares : AllocationWeights := {weightsForSurplus with shares := [⟨"Alma",1⟩,⟨"Béa",1⟩,⟨"Caro",1⟩]}

def exactNat (expected actual : Nat) : Guard := .check s!"Berechneter ganzzahliger Betrag ist genau {expected} Cent" (actual == expected)
def exactRatio (expected actual : Rat) : Guard := .check s!"Berechneter rechnerischer Anteil ist genau {expected} Cent" (actual == expected)
def exactAdjustment (expectedBase expectedHigher initial extra : Rat) : Guard := .all [exactRatio expectedBase initial,exactRatio expectedHigher (initial + extra)]

set_option maxRecDepth 33000
set_option maxHeartbeats 130000000

theorem distinct_liquidation_steps_need_their_actual_subject_and_approval :
    (instruction.mustFollow active ordinary majorityActRoster (defaultRule .instructions)).established ∧
    (instruction.wasCommunicated active ordinary majorityActRoster (defaultRule .instructions)).established ∧
    (majorityInstruction.mustFollow active privateCreditorCase otherRoster instructionClause).established ∧
    ({majorityInstruction with adoption := .majority .yes .yes [{approval with assent := .found none}] .yes}.mustFollow
      active privateCreditorCase otherRoster instructionClause).established false ∧
    isOpen ({majorityInstruction with adoption := .majority .yes .yes [approval] .unknown}.mustFollow
      active privateCreditorCase otherRoster instructionClause) ∧
    ({instruction with adoption := .majority .yes .yes [administratorApproval 38] .yes}.mustFollow
      active ordinary majorityActRoster (defaultRule .instructions)).established ∧
    ({instruction with adoption := .majority .yes .yes [administratorApproval 29] .yes}.mustFollow
      active ordinary majorityActRoster (defaultRule .instructions)).established false ∧
    (pending.owed active ordinary majorityActRoster (defaultRule .operationalDuties)).established ∧
    (receivable.owed active ordinary majorityActRoster (defaultRule .operationalDuties)).established ∧
    (otherProperty.owed active ordinary majorityActRoster (defaultRule .operationalDuties)).established ∧
    (additionalTransport.allowed pending active ordinary majorityActRoster (defaultRule .operationalDuties)).established ∧
    (additionalTransport.allowed receivable active ordinary majorityActRoster (defaultRule .operationalDuties)).established false ∧
    (signedAndMarked.mustMark active ordinary majorityActRoster).established ∧
    (signedAndMarked.marksLiquidation active ordinary majorityActRoster).established ∧
    ({signedAndMarked with actualSuffix := .found none}.marksLiquidation active ordinary majorityActRoster).established false := by decide +kernel

theorem priority_in_kind_restitution_and_default_exclusions_are_distinct :
    (debtA.ordinaryPriority active ordinary (defaultRule .creditorSatisfaction) .satisfy (exactNat 180000)).established ∧
    (debtB.ordinaryPriority active ordinary (defaultRule .creditorSatisfaction) .holdNotDue (exactNat 120000)).established ∧
    (debtB.ordinaryPriority active ordinary (defaultRule .creditorSatisfaction) .holdDisputed (exactNat 120000)).established ∧
    (debtB.ordinaryPriority active ordinary (defaultRule .creditorSatisfaction) .satisfy (exactNat 120000)).established false ∧
    (machineContribution.ordinaryReimbursement creditorsMet active ordinary (defaultRule .reimbursement) (exactNat 40000)).established ∧
    (machineContribution.ordinaryReimbursement {creditorsMet with actualTrackAllCreditorsSatisfiedOrReserved := .no}
      active ordinary (defaultRule .reimbursement) (exactNat 40000)).established false ∧
    (serviceContribution.noRefundByDefault active stage).established ∧
    (useContribution.noRefundByDefault active stage).established ∧
    ({serviceContribution with value := .services (.found (some 20000))}.ordinaryReimbursement
      creditorsMet active ordinary (defaultRule .reimbursement) (exactNat 20000)).established := by decide +kernel

theorem surplus_after_prior_performance_is_a_precise_ratio_and_needs_complete_balances :
    (balanceAfterAll.withSurplus active stage (exactNat 60000)).established ∧
    (balanceAfterAll.ordinarySurplus canDistribute weightsForSurplus active ordinary (defaultRule .surplus) "Alma" (exactRatio 45000)).established ∧
    (balanceAfterAll.ordinarySurplus canDistribute weightsForSurplus active ordinary (defaultRule .surplus) "Béa" (exactRatio 15000)).established ∧
    (balanceAfterAll.ordinarySurplus {canDistribute with contributionsWereActuallyPaidBackWhenDue := .no} weightsForSurplus
      active ordinary (defaultRule .surplus) "Béa" (exactRatio 15000)).established false ∧
    isOpen ({balanceAfterAll with allRelevantPositionsIncluded := .unknown}.ordinarySurplus canDistribute weightsForSurplus
      active ordinary (defaultRule .surplus) "Alma" (exactRatio 45000)) ∧
    (fractionalSurplus.ordinarySurplus canDistribute threeEqualShares active ordinary (defaultRule .surplus)
      "Alma" (exactRatio (mkRat 1 3))).established := by decide +kernel

theorem defaulted_share_falls_only_on_other_partners_and_counts_previous_payments :
    (shortfall.withDeficit active stage (exactNat 100000)).established ∧
    (shortfall.ordinaryDeficit weightsForShortfall active ordinary (defaultRule .deficit) "Alma" (exactRatio 50000)).established ∧
    (shortfall.ordinaryDeficitReallocated unpaid weightsForShortfall active ordinary (defaultRule .deficit)
      "Béa" (exactAdjustment 30000 60000)).established ∧
    (shortfall.ordinaryDeficitReallocated unpaid weightsForShortfall active ordinary (defaultRule .deficit)
      "Caro" (exactAdjustment 20000 40000)).established ∧
    (shortfall.ordinaryDeficitReallocated partiallyCollected weightsForShortfall active ordinary (defaultRule .deficit)
      "Béa" (exactAdjustment 30000 48000)).established ∧
    (shortfall.ordinaryDeficitReallocated partiallyCollected weightsForShortfall active ordinary (defaultRule .deficit)
      "Caro" (exactAdjustment 20000 32000)).established ∧
    (shortfall.ordinaryDeficitReallocated {unpaid with alreadyCollected := .found 20000} weightsForShortfall active ordinary (defaultRule .deficit)
      "Béa" (exactAdjustment 30000 60000)).established false := by decide +kernel

private def result (id label : String) (sources : List String) (g : Guard) : Branch String :=
  ⟨id,sources,subject.company,label,g,none⟩
private def demo (id desc : String) (findings : List (Branch String)) : PackageCase := ⟨id,desc,findings,some 40,[],[]⟩

def cases : List PackageCase := [
  demo "736D-WEISUNG-AUFGABEN-UND-ZEICHNUNG" "Die rechtmäßig handelnde Liquidatorin erhält eine bindende Weisung. Eine andere Variante prüft die zusätzlich eingeholte Zustimmung des kündigenden Privatgläubigers. Die laufenden Abwicklungsaufgaben und die tatsächlich geleistete Unterschrift sind einzeln bezeichnet." [
    result "bindung" "Die wirksam beschlossene Weisung verpflichtet die konkret zuständige Liquidatorin" [instructionSource]
      (instruction.mustFollow active ordinary majorityActRoster (defaultRule .instructions)),
    result "mehrheit-und-zustimmung" "Die erforderliche Mehrheit und die Zustimmung des konkreten privaten Kündigungsgläubigers tragen die Mehrheitsweisung"
      [majorityInstructionSource] (majorityInstruction.mustFollow active privateCreditorCase otherRoster instructionClause),
    result "beteiligtenliste-offen" "Die beschlossene Mehrheitsweisung bindet bereits bei noch ungeklärter Vollständigkeit des zustimmungsberechtigten Kreises"
      [majorityInstructionSource] ({majorityInstruction with adoption := .majority .yes .yes [approval] .unknown}.mustFollow
        active privateCreditorCase otherRoster instructionClause),
    result "laufendes-geschäft" "Der belegte laufende Auftrag muss im gesetzlichen Abwicklungsweg beendet werden"
      [finishTransactionsSource] (pending.owed active ordinary majorityActRoster (defaultRule .operationalDuties)),
    result "forderungseinzug" "Die vorhandene und rechtlich erfasste Forderung der Gesellschaft ist einzuziehen"
      [collectClaimsSource] (receivable.owed active ordinary majorityActRoster (defaultRule .operationalDuties)),
    result "übriges-vermögen" "Die konkret zugeordnete übrige Maschine ist in Geld umzusetzen"
      [realizeOtherAssetsSource] (otherProperty.owed active ordinary majorityActRoster (defaultRule .operationalDuties)),
    result "neues-geschäft" "Der neue Transportauftrag ist zur Abwicklung des bestehenden Geschäfts rechtlich getragen"
      [newBusinessSource] (additionalTransport.allowed pending active ordinary majorityActRoster (defaultRule .operationalDuties)),
    result "zeichnungszusatz" "Die konkret für die eingetragene GbR leistende Liquidatorin fügt den ausgewiesenen Liquidationszusatz an"
      [signatureSource] (signedAndMarked.marksLiquidation active ordinary majorityActRoster)],
  demo "736D-VORRANG-RÜCKERSTATTUNG-UND-ÜBERSCHUSS" "Von den angesetzten 5.000 EUR gehen 1.800 EUR auf eine fällige Schuld und 1.200 EUR auf eine zurückzustellende Forderung, die zugleich streitig und noch nicht fällig ist. Nach den tatsächlich zurückgewährten Beiträgen von 1.400 EUR bleiben 600 EUR zur Verteilung. Ein Dienst- und ein Nutzungsbeitrag haben keine besondere Wertabrede." [
    result "gläubiger-zuerst" "Die fällige Verbindlichkeit über 1.800 EUR hat bei der Befriedigung Vorrang" [creditorPrioritySource]
      (debtA.ordinaryPriority active ordinary (defaultRule .creditorSatisfaction) .satisfy (exactNat 180000)),
    result "noch-nicht-fällig" "Für die noch nicht fällige Verbindlichkeit sind 1.200 EUR zurückzubehalten" [reserveNotDueSource]
      (debtB.ordinaryPriority active ordinary (defaultRule .creditorSatisfaction) .holdNotDue (exactNat 120000)),
    result "streitige-schuld" "Dasselbe Guthaben über 1.200 EUR bleibt wegen der streitigen Schuld vorbehalten und wird nur einmal abgezogen"
      [reserveDisputedSource] (debtB.ordinaryPriority active ordinary (defaultRule .creditorSatisfaction) .holdDisputed (exactNat 120000)),
    result "bareinlage" "Nach rechtlich abgedeckten vorrangigen Positionen sind 1.000 EUR aus der konkret geleisteten Bareinlage zurückzuerstatten"
      [reimbursementSource] (cashContribution.ordinaryReimbursement creditorsMet active ordinary (defaultRule .reimbursement) (exactNat 100000)),
    result "sacheinlage" "Béas Maschine zählt mit dem Wert von 400 EUR im tatsächlichen Einbringungszeitpunkt"
      [inKindValueSource] (machineContribution.ordinaryReimbursement creditorsMet active ordinary (defaultRule .reimbursement) (exactNat 40000)),
    result "dienst-im-zweifel" "Bei vollständiger Klärung ohne Wertabrede kann aus diesem Dienstbeitrag im Zweifel keine Rückerstattung beansprucht werden"
      [servicesSource] (serviceContribution.noRefundByDefault active stage),
    result "nutzung-im-zweifel" "Bei vollständiger Klärung ohne Wertabrede kann aus diesem Nutzungsbeitrag im Zweifel keine Rückerstattung beansprucht werden"
      [loanOfUseSource] (useContribution.noRefundByDefault active stage),
    result "überschuss" "Von den tatsächlich verbleibenden 600 EUR erhält Alma nach dem erfassten Verteilungsverhältnis 450 EUR"
      [surplusSource] (balanceAfterAll.ordinarySurplus canDistribute weightsForSurplus active ordinary (defaultRule .surplus) "Alma" (exactRatio 45000)),
    result "vollständigkeit-der-rechnung-offen" "Almas Anteil am Überschuss beträgt sicher 450 EUR, obwohl die Vollständigkeit der Schlussrechnung noch offen ist"
      [surplusSource] ({balanceAfterAll with allRelevantPositionsIncluded := .unknown}.ordinarySurplus canDistribute
        weightsForSurplus active ordinary (defaultRule .surplus) "Alma" (exactRatio 45000)),
    result "vor-rückerstattung" "Almas Anteil am Überschuss ist bereits vor tatsächlicher Rückerstattung der konkret vorgehenden Beiträge zu verteilen"
      [surplusSource] (balanceAfterAll.ordinarySurplus {canDistribute with contributionsWereActuallyPaidBackWhenDue := .no}
        weightsForSurplus active ordinary (defaultRule .surplus) "Alma" (exactRatio 45000))],
  demo "737-FEHLBETRAG-UND-TEILAUSFALL" "Die Mittel reichen in der vollständigen Schlussrechnung um 1.000 EUR nicht aus. Alma, Béa und Caro haften zuerst im Verhältnis 50:30:20. Von Almas 500 EUR ist in der Grundvariante gar nichts zu erlangen. Die andere Variante berücksichtigt tatsächlich gezahlte 200 EUR." [
    result "anfangsanteil" "Auf Alma entfallen nach dem erfassten Verhältnis 500 EUR des konkret ermittelten Fehlbetrags"
      [deficitSource] (shortfall.ordinaryDeficit weightsForShortfall active ordinary (defaultRule .deficit) "Alma" (exactRatio 50000)),
    result "vollständiger-ausfall" "Beim nachgewiesenen vollen Ausfall zahlt Béa zu ihrem ursprünglichen Anteil weitere 300 EUR und insgesamt 600 EUR"
      [uncoveredSource] (shortfall.ordinaryDeficitReallocated unpaid weightsForShortfall active ordinary (defaultRule .deficit) "Béa" (exactAdjustment 30000 60000)),
    result "teilzahlung" "Bei bereits gezahlten 200 EUR werden nur die übrigen 300 EUR verteilt. Béa trägt dadurch insgesamt 480 EUR"
      [uncoveredSource] (shortfall.ordinaryDeficitReallocated partiallyCollected weightsForShortfall active ordinary (defaultRule .deficit) "Béa" (exactAdjustment 30000 48000)),
    result "doppelt-gezählt" "Trotz bereits tatsächlich gezahlter 200 EUR dürfen weitere 500 EUR auf die anderen umgelegt werden"
      [uncoveredSource] (shortfall.ordinaryDeficitReallocated {unpaid with alreadyCollected := .found 20000}
        weightsForShortfall active ordinary (defaultRule .deficit) "Béa" (exactAdjustment 30000 60000))]]

def package : Package := ⟨"partnership-liquidation-accounting","Aufgaben, Schlussrechnung und Fehlbetrag nach §§ 736d–737 BGB",cases⟩

end GermanLegalLean.BGB.PartnershipLiquidationAccountingCases
