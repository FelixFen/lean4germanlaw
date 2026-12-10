import GermanLegalLean.Statutes.BGB.FractionalCommunityTransactions

namespace GermanLegalLean.Verification.IndependentFractionalTransactions

open GermanLegalLean.BGB

open FractionalCommunity FractionalCommunityManagement FractionalCommunityTransactions
open OwnershipProtectionAndCoownership
open Obligations (Datum)
open PerformanceBreach (Occurrence)
open Std.Internal (Rat mkRat)

private def right : CommunityKey := ⟨"Gemeinschaftliches Eigentumsrecht P47", "Grundbuchblatt im konkreten Grundstück X22"⟩
private def a := "Teilhaberin Amelie Faust"
private def b := "Teilhaber Johann Berning"
private def c := "Teilhaberin Mahin Großmann"
private def replacement := "Besonders nachfolgende Erwerberin Yvonne Ali"
private def roster : Community := ⟨right,800,[a,b,c],.jointlyHeldRight .yes,.yes⟩
private def applicable (kind : CommunityIssue) : StatutoryReview := ⟨right,800,kind,.no,""⟩
private def proportions (p q r : Nat) : ShareReview :=
  ⟨right,800,.specified [⟨a,mkRat p 100⟩,⟨b,mkRat q 100⟩,⟨c,mkRat r 100⟩] .yes .yes⟩
private def decision : ManagementMeasure := ⟨right,"Einzelner Beschlussantrag B15",800,a,"Konkret geeignete Verwendung"⟩
private def administration : AdministrationReview := ⟨decision,.yes,.no,[],.yes⟩
private def ballot (person : String) (support : Evidence) : Ballot :=
  ⟨right,decision.question,person,⟨"Konkret identifizierte Stimme von " ++ person,796,.yes⟩,.yes,support⟩
private def vote : MajorityReview := ⟨administration,[ballot a .yes,ballot b .no,ballot c .no],.yes⟩
private def approvalsIssuedByHeads : MajorityReview := {vote with ballots := [ballot a .no,ballot b .yes,ballot c .yes]}
private def boundAt (v : MajorityReview) (persons := roster) (ratios := proportions 70 20 10) : Guard :=
  v.authorizedDecision persons (applicable .management) (applicable .shareSize) ratios
private def openIssue (g : Guard) : Bool := !g.established && !g.established false
private def disputed (g : Guard) : Bool := g.premises.any (·.evidence == Evidence.disputed)
private def hasRatio (d : Datum Rat) (c : Rat) : Bool := match d with | .found n => n == c | _ => false
private def noRatio (d : Datum Rat) : Bool := match d with | .unknown => true | _ => false

private def controversialVote := {(ballot a .yes) with isOperativeBallot := .no}
private def contestedCount := {vote with ballots := vote.ballots ++ [controversialVote]}
private def twoDistinctDatedSources := {vote with ballots := vote.ballots ++ [{(ballot a .yes) with cast.atTime := 801}]}
private def futureObservation := {vote with ballots := [{(ballot a .yes) with cast.atTime := 810},ballot b .no,ballot c .no]}

theorem voting_uses_shares_and_consolidates_the_operative_status_of_the_same_ballot :
    (boundAt vote).established ∧
    (boundAt approvalsIssuedByHeads).established false ∧
    (boundAt vote roster (proportions 50 30 20)).established false ∧
    openIssue (boundAt contestedCount) ∧ disputed (boundAt contestedCount) ∧
    disputed (boundAt twoDistinctDatedSources) ∧
    (boundAt futureObservation).established false ∧
    (boundAt {vote with administration.properlySuitedToTheCommonObject := .no}).established false := by decide

private def knownPartialRoster := {roster with members := [a,b], rosterComplete := .unknown}
private def guardedRatios : ShareReview := ⟨right,800,.specified [⟨a,mkRat 7 10⟩,⟨b,mkRat 2 10⟩] .yes .unknown⟩
private def impactOf (person : String) : BenefitImpairment := ⟨right,decision.question,person,800,.yes,.no⟩
private def impairmentCandidate := {vote with administration.impairments := [impactOf c]}
private def clearImpairment := {vote with administration.impairments := [impactOf b]}
private def thirdConsentOnly := {vote with administration.impairments := [impactOf b,{impactOf c with individuallyConsentedToThisImpairment := .yes}]}
private def withActualConsent := {vote with administration.impairments := [{impactOf b with individuallyConsentedToThisImpairment := .yes}]}
private def request : EquitableRequest := ⟨administration,.no,.no,.yes⟩

theorem individual_consents_and_unknown_roster_positions_are_independent_of_the_share_majority :
    (boundAt vote knownPartialRoster guardedRatios).established ∧
    openIssue (boundAt impairmentCandidate knownPartialRoster guardedRatios) ∧
    (boundAt clearImpairment).established false ∧
    (boundAt thirdConsentOnly).established false ∧
    (boundAt withActualConsent).established ∧
    (boundAt {withActualConsent with administration.substantiallyChangesTheObject := .yes}).established false ∧
    (request.claim roster (applicable .management)).established ∧
    openIssue ({request with existingAgreementGovernsThisQuestion := .unknown}.claim roster (applicable .management)) ∧
    ({request with existingMajorityDecisionGovernsThisQuestion := .yes}.claim roster (applicable .management)).established false := by decide

private def parcel : Possession.Thing := ⟨right.subject,.land⟩
private def representedShare := "Besonders übergegangener Bruchteil Stall S8"
private def older : FractionalOwnership := ⟨parcel,[⟨representedShare,a,.yes⟩,⟨"Andere Quote B19",b,.yes⟩,⟨"Andere Quote C86",c,.yes⟩],760,.yes,.yes⟩
private def later : FractionalOwnership := ⟨parcel,[⟨representedShare,replacement,.yes⟩,⟨"Andere Quote B19",b,.yes⟩,⟨"Andere Quote C86",c,.yes⟩],800,.yes,.yes⟩
private def beforeSale : Community := ⟨right,760,[a,b,c],.coownership older,.yes⟩
private def afterSale : Community := ⟨right,800,[replacement,b,c],.coownership later,.yes⟩
private def act : Occurrence := ⟨"Wirklich eingetretener Austausch des Anteils",780,.yes⟩
private def actualAgreement : Occurrence := ⟨"Ein konkreter Vertragsakt zu beiden Grundstücksklauseln",740,.yes⟩
private def actualTitle : ShareSuccession := ⟨older,800,parcel.id,representedShare,a,replacement,act,.particular,.yes⟩
private def validEntry : ShareRegistryEntry := ⟨⟨"Tatsächlich eingetragene Anteilsbelastung E68",768,.yes⟩,parcel.id,representedShare,
  .shareBurden actualAgreement.name,.yes⟩
private def landTerm : CoownerTerm := ⟨actualTitle,actualAgreement,parcel.id,representedShare,.administrationOrUse,.yes,.yes,.unlimited,⟨some validEntry,.yes⟩⟩
private def validTransition : ManagementSuccession := ⟨beforeSale,afterSale,a,replacement,representedShare,act,.particular,.yes,
  actualAgreement,right,.yes,.yes,.unlimited,.coownedLand landTerm⟩
private def otherClause := {validTransition with estateConnection := .coownedLand {landTerm with kind := .exclusionPermanently}}
private def noEntry := {validTransition with estateConnection := .coownedLand {landTerm with registry := ⟨none,.yes⟩}}
private def oldRegime := {(applicable .succession) with atTime := 760}
private def succession (file : ManagementSuccession) (direction : EffectDirection) : Guard :=
  file.effect oldRegime (applicable .succession) direction

theorem parcel_management_clauses_bind_the_actual_successor_only_with_the_right_adverse_entry :
    (succession validTransition .againstSuccessor).established ∧
    (succession validTransition .forSuccessor).established ∧
    (succession otherClause .againstSuccessor).established false ∧
    (succession noEntry .againstSuccessor).established false ∧
    (succession noEntry .forSuccessor).established ∧
    (succession otherClause .forSuccessor).established ∧
    (succession {validTransition with estateConnection := .unknown} .forSuccessor).established ∧
    openIssue (succession {validTransition with estateConnection := .unknown} .againstSuccessor) ∧
    (succession {validTransition with kind := .universal} .againstSuccessor).established false ∧
    (succession {validTransition with successor := "Anderer Erwerber"} .againstSuccessor).established false := by decide

private def disposePart : ShareDisposition := ⟨right,800,a,"Tatsächlich nur den eigenen Anteil bezeichnende Verfügung",representedShare,.yes⟩
private def allJoin (party : String) (effect : Evidence) : DispositionParticipation := ⟨right,"Verfügung Gesamtobjekt N91",party,800,effect⟩
private def disposeWhole : WholeDisposition := ⟨right,"Verfügung Gesamtobjekt N91",800,[allJoin a .yes,allJoin b .yes,allJoin c .yes]⟩
private def amountDue : CommunityCharge := ⟨right,"Nachgewiesene Erhaltungskosten K31",805,⟨"Entstehung dieser Ausgabe",800,.yes⟩,
  .found 800,.preservation,.yes,.yes,.found 10000,"EUR"⟩

theorem disposing_of_one_share_and_cost_shares_do_not_confer_disposition_over_the_whole :
    (disposePart.authority roster (applicable .disposal)).established ∧
    (disposeWhole.authority roster (applicable .disposal)).established ∧
    ({disposeWhole with participants := [allJoin a .yes,allJoin b .yes,allJoin c .no]}.authority roster (applicable .disposal)).established false ∧
    openIssue ({disposeWhole with participants := [allJoin a .yes,allJoin b .yes]}.authority roster (applicable .disposal)) ∧
    hasRatio (amountDue.contribution roster (applicable .expenses) (applicable .shareSize) (proportions 70 20 10) a) (mkRat 7000 1) ∧
    hasRatio (amountDue.contribution roster (applicable .expenses) (applicable .shareSize) (proportions 70 20 10) b) (mkRat 2000 1) ∧
    hasRatio (amountDue.contribution roster (applicable .expenses) (applicable .shareSize) (proportions 70 20 10) c) (mkRat 1000 1) ∧
    ({amountDue with kind := .solelyPersonal}.participantObligation roster (applicable .expenses) a).established false ∧
    ({amountDue with total := .unknown}.participantObligation roster (applicable .expenses) a).established ∧
    noRatio ({amountDue with total := .unknown}.contribution roster (applicable .expenses) (applicable .shareSize) (proportions 70 20 10) a) := by decide

#print axioms voting_uses_shares_and_consolidates_the_operative_status_of_the_same_ballot
#print axioms individual_consents_and_unknown_roster_positions_are_independent_of_the_share_majority
#print axioms parcel_management_clauses_bind_the_actual_successor_only_with_the_right_adverse_entry
#print axioms disposing_of_one_share_and_cost_shares_do_not_confer_disposition_over_the_whole

end GermanLegalLean.Verification.IndependentFractionalTransactions
