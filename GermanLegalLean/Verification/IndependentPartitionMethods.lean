import GermanLegalLean.Statutes.BGB.FractionalPartitionDistribution

namespace GermanLegalLean.Verification.IndependentPartitionMethods

open GermanLegalLean.BGB
open FractionalCommunity FractionalPartitionDemand FractionalPartitionDistribution
open Obligations (Datum)
open Std.Internal (Rat mkRat)

private def alina := "Alina Richter"
private def bilal := "Bilal Becker"
private def fourModules : CommunityKey := ⟨"Miteigentum G 402", "Einheit 402 mit vier Modulen A1, A2, B1 und B2"⟩
private def printingPress : CommunityKey := ⟨"Miteigentum S 81", "Einzige vollständige Druckmaschine S 81"⟩
private def parcel : CommunityKey := ⟨"Miteigentum T 23", "Flurstück T 23"⟩

private def group (key := fourModules) (atTime : Tick := 27) : Community :=
  ⟨key, atTime, [alina, bilal], .jointlyHeldRight .yes, .yes⟩

private def regimeFor (c : Community) (issue : CommunityIssue := .dissolution) : StatutoryReview :=
  ⟨c.key, c.asOf, issue, .no, ""⟩

private def halves (c : Community) : ShareReview :=
  ⟨c.key, c.asOf, .specified [⟨alina, mkRat 1 2⟩, ⟨bilal, mkRat 1 2⟩] .yes .yes⟩

private def openQuestion (g : Guard) : Bool := !g.established && !g.established false

private def unsuitable : NaturalPlan :=
  ⟨fourModules, 27, "A-Paar gegen B-Paar", [⟨"A1 und A2", alina, 2, 10000⟩, ⟨"B1 und B2", bilal, 2, 10000⟩],
    .found 20000, "EUR", .yes, .no, .yes⟩

private def suitable : NaturalPlan := { unsuitable with
  planId := "Jedes Paket enthält ein Modul A und ein Modul B"
  portions := [⟨"A1 und B1", alina, 2, 10000⟩, ⟨"A2 und B2", bilal, 2, 10000⟩]
  partsAreOfTheSameKind := .yes
}

private def assessedOutOfProportion : NaturalPlan := { suitable with
  planId := "Ausdrücklich gleichartige Pakete mit gleichem Stückmaß, aber verschiedenen vor Teilung ermittelten Werten"
  portions := [⟨"A1 und B1", alina, 2, 1000⟩, ⟨"A2 und B2", bilal, 2, 19000⟩]
}

private def fairDraw : EqualPortions := ⟨fourModules, suitable.planId, "A1 und B1", "A2 und B2", 27, .yes⟩
private def proposedSale (c : Community) (kind : SaleAssetKind := .otherThing) : PartitionSale :=
  ⟨c.key, c.key.subject, c.asOf, kind, .yes, .yes, .yes, none⟩

private def feasibility (p : NaturalPlan) : Guard := p.feasible group (regimeFor group) (regimeFor group .shareSize) (halves group)

private def naturalAt (c : Community) (r : NaturalReview) : Guard :=
  r.canDivide c (regimeFor c) (regimeFor c .shareSize) (halves c)

private def eligible (c : Community) (s : PartitionSale) (kind : SaleProcedure) (r : NaturalReview) : Guard :=
  s.eligibleProcedure kind r c (regimeFor c) (regimeFor c .shareSize) (halves c)

theorem failed_one_of_two_plans_does_not_establish_the_sale_route :
    (feasibility unsuitable).established false ∧
    openQuestion (naturalAt group (.plan unsuitable)) ∧
    openQuestion (eligible group (proposedSale group) .pledgeProcedure (.plan unsuitable)) ∧
    (naturalAt group (.plan suitable)).established ∧
    (eligible group (proposedSale group) .pledgeProcedure (.plan suitable)).established false ∧
    (fairDraw.requiresDraw suitable group (regimeFor group) (regimeFor group .shareSize) (halves group)).established := by decide

private def onlyPress : Community := group printingPress
private def onlyLand : Community := group parcel
private def pressExclusion : NaturalImpossibility :=
  ⟨printingPress, 27, "Alle Teile und geprüften Aufteilungen der einzelnen Maschine verlieren ihren gemeinschaftlichen Wert", .yes⟩

private def landExclusion : NaturalImpossibility :=
  ⟨parcel, 27, "Vollständige Prüfung der tatsächlich und rechtlich möglichen Aufteilungen dieses Flurstücks", .yes⟩

theorem confirmed_exclusion_opens_the_right_specific_sale_route :
    (naturalAt onlyPress (.impossibility pressExclusion)).established false ∧
    (eligible onlyPress (proposedSale onlyPress) .pledgeProcedure (.impossibility pressExclusion)).established ∧
    (eligible onlyPress (proposedSale onlyPress) .compulsoryAuction (.impossibility pressExclusion)).established false ∧
    (eligible onlyLand (proposedSale onlyLand .land) .compulsoryAuction (.impossibility landExclusion)).established ∧
    (eligible onlyLand (proposedSale onlyLand .land) .pledgeProcedure (.impossibility landExclusion)).established false ∧
    openQuestion (eligible onlyPress (proposedSale onlyPress) .pledgeProcedure
      (.impossibility {pressExclusion with concludedNoEligibleDivision := .no})) := by decide

theorem the_inter_participant_route_needs_positive_knowledge_of_the_legal_bar :
    (eligible onlyPress {proposedSale onlyPress with saleToThirdPartyPermitted := .no} .participantAuction
      (.impossibility pressExclusion)).established ∧
    (eligible onlyPress {proposedSale onlyPress with saleToThirdPartyPermitted := .no} .pledgeProcedure
      (.impossibility pressExclusion)).established false ∧
    openQuestion (eligible onlyPress {proposedSale onlyPress with saleToThirdPartyPermitted := .unknown} .participantAuction
      (.impossibility pressExclusion)) ∧
    (eligible onlyPress (proposedSale onlyPress) .participantAuction (.impossibility pressExclusion)).established false := by decide

private def firstFailure : SaleAttempt :=
  ⟨printingPress, printingPress.subject, .pledgeProcedure, ⟨"Durchgeführter 1. Verkauf ohne Gebot", 12, .yes⟩, .yes, .no⟩

private def laterFailure : SaleAttempt := { firstFailure with
  completion := ⟨"Durchgeführter erneuter Verkauf ohne Gebot", 24, .yes⟩
}

private def request : PerformanceBreach.Occurrence := ⟨"Bilals tatsächliches Wiederholungsverlangen", 17, .yes⟩

private def costReview : RepeatFailure :=
  ⟨firstFailure, laterFailure, bilal, request, group printingPress 17, .yes, .unknown, .unknown, .found 5400, .yes, "EUR"⟩

private def ownDemand : MemberDemand := ⟨printingPress, 27, alina, "Verlangen nach Wiederholung des Verkaufs", .unknown⟩
private def basisFor (c : Community) (sale : PartitionSale) (natural : NaturalReview) : SaleBasis :=
  ⟨sale,natural,c,regimeFor c,regimeFor c .shareSize,halves c⟩
private def pressBasis : SaleBasis := basisFor onlyPress (proposedSale onlyPress) (.impossibility pressExclusion)
private def atSecondFailure := group printingPress 24
private def afterDissolution := {onlyPress with title := .jointlyHeldRight .no}

theorem retry_and_its_costs_have_independent_prerequisites :
    (firstFailure.mayDemandRepeat ownDemand onlyPress (regimeFor onlyPress) pressBasis .pledgeProcedure).established ∧
    openQuestion ({firstFailure with succeeded := .unknown}.mayDemandRepeat ownDemand onlyPress (regimeFor onlyPress)
      pressBasis .pledgeProcedure) ∧
    (costReview.costDuty atSecondFailure (regimeFor atSecondFailure)).established ∧
    (costReview.costAmount atSecondFailure (regimeFor atSecondFailure)
      (fun cents => .check "Genau der angegebene Betrag" (cents == 5400))).established ∧
    (afterDissolution.formed retryCostsSource).established false ∧
    (costReview.costDuty atSecondFailure (regimeFor atSecondFailure)).established ∧
    ({costReview with repeated.succeeded := .yes}.costDuty atSecondFailure (regimeFor atSecondFailure)).established false ∧
    ({costReview with repeated.completion.atTime := 15}.costDuty (group printingPress 15)
      (regimeFor (group printingPress 15))).established false := by decide

private def paymentRight : CommunityKey := ⟨"Gemeinschaft G30", "Einzeln bestimmte gemeinschaftliche Forderung H30"⟩
private def paymentCommunity : Community := group paymentRight
private def claimDemand : MemberDemand := {ownDemand with key := paymentRight}
private def claimFirstFailure : SaleAttempt := {firstFailure with
  key := paymentRight
  asset := paymentRight.subject
  completion.name := "Berücksichtigungsfähiger misslungener Forderungsverkauf vor ihrer Einziehbarkeit"
}
private def claimBasis (collectible : Evidence) : SaleBasis := basisFor paymentCommunity
  {proposedSale paymentCommunity .claim with
   collectibility := some ⟨paymentRight,paymentRight.subject,27,.yes,collectible⟩}
  (.impossibility ⟨paymentRight,27,"Bestätigte Gesamtschau ohne rechtlich zulässige Naturalteilung",.yes⟩)

theorem meanwhile_collectible_claim_blocks_repeat_sale_but_enables_joint_collection :
    (claimFirstFailure.mayDemandRepeat claimDemand paymentCommunity (regimeFor paymentCommunity)
      (claimBasis .no) .pledgeProcedure).established ∧
    (claimFirstFailure.mayDemandRepeat claimDemand paymentCommunity (regimeFor paymentCommunity)
      (claimBasis .yes) .pledgeProcedure).established false ∧
    openQuestion (claimFirstFailure.mayDemandRepeat claimDemand paymentCommunity (regimeFor paymentCommunity)
      (claimBasis .unknown) .pledgeProcedure) ∧
    (CollectionReview.mayDemandJointCollection ⟨paymentRight,paymentRight.subject,27,.yes,.yes⟩
      claimDemand paymentCommunity (regimeFor paymentCommunity)).established := by decide

theorem collection_and_sale_require_a_finding_for_the_exact_common_claim :
    ((claimBasis .no).permits .pledgeProcedure).established ∧
    ((claimBasis .yes).permits .pledgeProcedure).established false ∧
    openQuestion ((claimBasis .unknown).permits .pledgeProcedure) ∧
    openQuestion (SaleBasis.permits
      {claimBasis .no with sale.collectibility := some ⟨paymentRight,"Andere gemeinsame Forderung H31",27,.yes,.no⟩} .pledgeProcedure) ∧
    (CollectionReview.mayDemandJointCollection ⟨paymentRight,paymentRight.subject,27,.yes,.no⟩
      claimDemand paymentCommunity (regimeFor paymentCommunity)).established false := by decide

private def longStandingCommunity := group printingPress 36500
private def demandAfterLongPeriod : MemberDemand := ⟨printingPress,36500,alina,"Konkretes gegenwärtiges Aufhebungsverlangen",.no⟩
private def temporaryExclusion : PartitionTerm := ⟨printingPress,"Rechtlich operative befristete Vereinbarung",
  ⟨"Rechtlich bestätigter Vertrag der Teilhaberinnen und Teilhaber",100,.yes⟩,.fixedExclusion (.found 40000),.yes,.yes,.no⟩
private def exclusions : PartitionRecords := ⟨[temporaryExclusion],[],.yes,.yes⟩

theorem a_long_standing_partition_claim_is_not_limited_and_the_existing_waiting_term_is_separate :
    (partitionClaimNoLimitation demandAfterLongPeriod longStandingCommunity (regimeFor longStandingCommunity)).established ∧
    (demandAfterLongPeriod.mayDemand longStandingCommunity (regimeFor longStandingCommunity) exclusions).established false ∧
    (partitionClaimNoLimitation {demandAfterLongPeriod with participant := "Feststehend nicht beteiligte Person"}
      longStandingCommunity (regimeFor longStandingCommunity)).established false := by decide

private def distributionCommunity := group printingPress 40
private def realizedAuction : SaleResult := ⟨printingPress.subject,printingPress,
  ⟨"Rechtlich abgeschlossener Pfandverkauf der Maschine",35,.yes⟩,.pledgeProcedure,42,.found 40,.yes,.found 40200,"EUR"⟩
private def receives (sale : SaleResult) (member : String) (amount : Rat) : Guard :=
  sale.memberProceeds pressBasis distributionCommunity (halves distributionCommunity) (regimeFor distributionCommunity .shareSize) member
    (fun received => .check "Bestimmter rechtlich zugeordneter Nettoerlösanteil" (received == amount))

theorem an_actual_completed_sale_distributes_exactly_its_net_proceeds_to_current_coowners :
    (receives realizedAuction alina 20100).established ∧
    (receives realizedAuction bilal 20100).established ∧
    (receives {realizedAuction with legallyCompletedPartitionSale := .no} alina 20100).established false ∧
    openQuestion (receives {realizedAuction with distributableNet := .unknown} alina 20100) ∧
    (receives {realizedAuction with asset := "Gegenstand eines anderen Pfandverkaufs"} alina 20100).established false ∧
    (receives {realizedAuction with legalShareDate := .found 37} alina 20100).established false := by decide

theorem equal_piece_counts_and_preserved_total_do_not_cure_a_disproportionate_value_allocation :
    (feasibility assessedOutOfProportion).established false ∧
    openQuestion (naturalAt group (.plan assessedOutOfProportion)) ∧
    openQuestion (eligible group (proposedSale group) .pledgeProcedure (.plan assessedOutOfProportion)) := by decide

theorem exclusion_evidence_is_bound_to_the_same_community_and_reference_date :
    (eligible onlyPress (proposedSale onlyPress) .pledgeProcedure (.impossibility pressExclusion)).established ∧
    openQuestion (eligible (group printingPress 30) (proposedSale (group printingPress 30)) .pledgeProcedure
      (.impossibility pressExclusion)) ∧
    openQuestion (eligible group (proposedSale group) .pledgeProcedure (.impossibility pressExclusion)) := by decide

#print axioms failed_one_of_two_plans_does_not_establish_the_sale_route
#print axioms confirmed_exclusion_opens_the_right_specific_sale_route
#print axioms the_inter_participant_route_needs_positive_knowledge_of_the_legal_bar
#print axioms retry_and_its_costs_have_independent_prerequisites
#print axioms meanwhile_collectible_claim_blocks_repeat_sale_but_enables_joint_collection
#print axioms collection_and_sale_require_a_finding_for_the_exact_common_claim
#print axioms a_long_standing_partition_claim_is_not_limited_and_the_existing_waiting_term_is_separate
#print axioms an_actual_completed_sale_distributes_exactly_its_net_proceeds_to_current_coowners
#print axioms equal_piece_counts_and_preserved_total_do_not_cure_a_disproportionate_value_allocation
#print axioms exclusion_evidence_is_bound_to_the_same_community_and_reference_date

end GermanLegalLean.Verification.IndependentPartitionMethods
