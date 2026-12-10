import GermanLegalLean.Statutes.BGB.RelativePriority

namespace GermanLegalLean.BGB.RelativePriorityCases

open RelativePriority RelativeSupport
open KinshipAndParentage (Ancestry KinshipFacts)
open Std.Internal (mkRat)

private def original : RelativeSupport.Key := ⟨"Akte N15","Nina Frey","Leila Frey","Unterhalt KU13"⟩
private def assessment : Review := ⟨original,470,720,.yes⟩

private def claimFor (debtor : String) (ancestry : Ancestry) (age : Nat := 30) : FamilyClaim :=
  let key : RelativeSupport.Key := {original with debtor}
  let r : Review := {assessment with key}
  let measured := fun n : Nat => (⟨r.context,n,.yes⟩ : Measured)
  let k : Kinship := ⟨r.context,{
    first := key.creditor
    second := debtor
    straightPath := ancestry
    noStraightLine := .no
    mediatingPathVerified := .yes}⟩
  let a : AgeEvidence := ⟨r.context,age,.yes,.unknown,.unknown,.unknown⟩
  let n : NeedReview := ⟨r.context,measured 100000,measured 20000,measured 0,measured 0,some a,.unknown,.unknown⟩
  ⟨r,k,n⟩

private def primary : FamilyClaim := claimFor original.debtor ⟨original.creditor,[⟨original.debtor,.yes⟩]⟩
private def parentChild : FamilyClaim := claimFor original.debtor ⟨original.creditor,[⟨original.debtor,.yes⟩]⟩ 17
private def secondParent : FamilyClaim :=
  claimFor "Klaus Frey" ⟨original.creditor,[⟨"Klaus Frey",.yes⟩]⟩ 17
private def grandfather : FamilyClaim :=
  claimFor "Moritz Frey" ⟨original.creditor,[⟨"Leila Frey",.yes⟩,⟨"Moritz Frey",.yes⟩]⟩
private def son : FamilyClaim := claimFor "Tom Frey" ⟨"Tom Frey",[⟨original.creditor,.yes⟩]⟩
private def parents : Pair := ⟨parentChild,secondParent,.yes⟩
private def differentLines : Pair := ⟨son,primary,.yes⟩
private def consecutive : Pair := ⟨primary,grandfather,.yes⟩
private def otherDate := {consecutive with second := {grandfather with review := {grandfather.review with claimedAt := 471}}}
private def allocation : Allocation :=
  ⟨⟨parentChild.review.context,140000,.yes⟩,⟨secondParent.review.context,260000,.yes⟩,
    ⟨parentChild.review.context,80000,.yes⟩,.yes,.yes⟩
private def care : CaringParent := ⟨parentChild.review.context,.yes,.no⟩
private def ownMeans : CapacityReview :=
  ⟨assessment.context,⟨assessment.context,150000,.yes⟩,⟨assessment.context,110000,.yes⟩,
    ⟨assessment.context,10000,.yes⟩,.unknown⟩
private def strict : EnhancedParentalReview := ⟨assessment.context,.no,.no,none⟩
private def gapFromCapacity : Absent1603Portion := .ordinaryDeficit ownMeans strict
private def nextRelative : FurtherLiability := ⟨consecutive,.yes,.yes⟩
private def potentialEnhanced : FurtherLiability := {nextRelative with relativeOrder := {consecutive with first := parentChild}}
private def missingCapacity : FurtherLiability := {nextRelative with successorHasOwnStatutoryCapacityForPositiveIdentifiedPortion := .unknown}
private def primaryClaim : OriginalClaim := ⟨assessment.context,.yes,some ⟨assessment.context,80000,.yes⟩⟩
private def veryDifficult : PursuitObstacle := ⟨assessment.context,.no,.yes,some primaryClaim⟩
private def blocked : PursuitObstacle := ⟨assessment.context,.yes,.unknown,some primaryClaim⟩
private def noObstacle : PursuitObstacle := ⟨assessment.context,.no,.no,some primaryClaim⟩
private def preciselyMeasuredWithoutRepeatedExistenceStatement : PursuitObstacle := {blocked with
  originalClaim := some {primaryClaim with positiveSubstantiveClaimOutstandingInThisSubstitution := .unknown}}
private def noPrimaryClaim : PursuitObstacle := {blocked with
  originalClaim := some {primaryClaim with positiveSubstantiveClaimOutstandingInThisSubstitution := .no,amountStillOwed := none}}
private def smallPrimaryClaim : PursuitObstacle := {blocked with
  originalClaim := some {primaryClaim with amountStillOwed := some ⟨assessment.context,18000,.yes⟩}}
private def unmeasuredPrimaryClaim : PursuitObstacle := {blocked with
  originalClaim := some {primaryClaim with amountStillOwed := none}}
private def paid : Payment :=
  ⟨assessment.context,"Ersatz P29",grandfather.review.key.debtor,.known 560,.yes,.yes,some ⟨assessment.context,22001,.yes⟩⟩
private def otherRelative : Payment := {paid with person := "Ida Frey"}
private def nonliableCollateral : KinshipFacts := {
  first := otherRelative.person
  second := assessment.key.creditor
  sideFirstPath := ⟨otherRelative.person,[⟨"Klaus Frey",.yes⟩]⟩
  sideSecondPath := ⟨assessment.key.creditor,[⟨"Klaus Frey",.yes⟩]⟩
  noStraightLine := .yes }
private def spousePayment : Payment := {paid with person := "Ehefrau Jo Frey"}
private def certifiedSpouse : Performer := .spouseOfOtherParent "Klaus Frey" ⟨"Ehe C72","Klaus Frey",spousePayment.person⟩ .yes
private def presumedFatherPayment : Payment := {paid with person := "Ludwig Frey"}
private def demand : Assertion :=
  ⟨assessment.context,paid.reference,paid.person,.known 590,.unknown,.no⟩
private def disadvantage : Assertion := {demand with causesDisadvantageToTheOriginalRecipient := .yes}
private def openTest (g : Guard) : Bool := !g.established && !g.established false
private def disputed (g : Guard) : Bool := g.gaps.any (·.evidence == .disputed)

set_option maxRecDepth 50000
set_option maxHeartbeats 280000000

theorem descending_and_ascending_order_and_the_direction_of_degree_work_on_actual_kinship :
    differentLines.firstDescendant.established ∧ differentLines.firstPrecedes.established ∧
    ({differentLines with first := primary,second := son}.firstPrecedes).established false ∧
    consecutive.firstCloser.established ∧ (consecutive.firstDescendant).established false ∧
    ({consecutive with first := grandfather,second := primary}.firstCloser).established false ∧
    parents.equalDegree.established ∧ openTest otherDate.firstPrecedes :=
  by decide

theorem equally_near_relatives_share_paid_amounts_and_caring_parent_fulfils_in_the_regular_case :
    (allocation.amounts parents).2 = some (mkRat 28000 1,mkRat 52000 1) ∧
    (allocation.amounts consecutive).2 = none ∧
    (care.performs parentChild).established ∧ (care.performs primary).established false ∧
    ({care with atypicalFactsRequireSeparateMonetaryContribution := .yes}.performs parentChild).established false ∧
    openTest ({care with actualCareAndEducationOfThisMinorInTheDemandedPeriod := .unknown}.performs parentChild) :=
  by decide

theorem next_relative_ground_depends_on_the_1603_scope_or_the_legally_obstructed_domestic_claim :
    (nextRelative.onCapacity gapFromCapacity).established ∧ (gapFromCapacity.shortage nextRelative).2 = some 50000 ∧
    (potentialEnhanced.onCapacity gapFromCapacity).established false ∧
    openTest (missingCapacity.onCapacity gapFromCapacity) ∧
    (nextRelative.onObstacle blocked).established ∧ (nextRelative.onObstacle veryDifficult).established ∧
    (nextRelative.onObstacle noObstacle).established false ∧ (nextRelative.onObstacle noPrimaryClaim).established false ∧
    openTest (nextRelative.onObstacle {blocked with originalClaim := none}) :=
  by decide

theorem substitute_relatives_and_two_other_legally_distinct_third_party_roles_transfer_actual_payment :
    paid.transferredCents primary blocked (.nextRelative nextRelative) = some 22001 ∧
    (paid.transfers primary noObstacle (.nextRelative nextRelative)).established false ∧
    ({paid with positivePerformanceEstablished := .unknown}.transferredCents primary
      preciselyMeasuredWithoutRepeatedExistenceStatement (.nextRelative nextRelative)) = some 22001 ∧
    disputed ({paid with positivePerformanceEstablished := .no}.transfers primary blocked (.nextRelative nextRelative)) ∧
    (paid.transfers primary noPrimaryClaim (.nextRelative nextRelative)).established false ∧
    paid.transferredCents primary smallPrimaryClaim (.nextRelative nextRelative) = some 18000 ∧
    (paid.transfers primary unmeasuredPrimaryClaim (.nextRelative nextRelative)).established ∧
    paid.transferredCents primary unmeasuredPrimaryClaim (.nextRelative nextRelative) = none ∧
    (otherRelative.transfers parentChild veryDifficult (.voluntaryRelative nonliableCollateral .yes)).established ∧
    (otherRelative.transfers parentChild veryDifficult (.voluntaryRelative nonliableCollateral .no)).established false ∧
    (spousePayment.transfers parentChild blocked certifiedSpouse).established ∧
    (presumedFatherPayment.transfers parentChild blocked (.thirdPersonAsFather .yes)).established ∧
    (presumedFatherPayment.transfers parentChild blocked (.thirdPersonAsFather .no)).established false ∧
    openTest (presumedFatherPayment.transfers parentChild blocked (.thirdPersonAsFather .unknown)) :=
  by decide

theorem unknown_amount_or_subsequent_disadvantage_does_not_erase_a_valid_transfer :
    ({paid with amountPaid := none}.transfers primary blocked (.nextRelative nextRelative)).established ∧
    {paid with amountPaid := none}.transferredCents primary blocked (.nextRelative nextRelative) = none ∧
    disputed ({paid with amountPaid := some ⟨assessment.context,0,.yes⟩}.transfers primary blocked (.nextRelative nextRelative)) ∧
    (demand.allowed paid primary).established ∧ (disadvantage.allowed paid primary).established false ∧
    openTest ({demand with assertedAt := .known 560}.allowed paid primary) ∧
    (paid.transfers primary blocked (.nextRelative nextRelative)).established :=
  by decide

private def demo (name story : String) (results : List (Branch String)) : PackageCase :=
  ⟨"VERWANDTENRANG-" ++ name,story,results,some 720,[],[]⟩

def cases : List PackageCase := [
  demo "GERADE-LINIEN-GRADE-ANTEILE-UND-BETREUUNG"
    "Abkömmlinge haften vor der aufsteigenden Linie. In derselben Richtung geht ein näherer Grad vor. Zwei gleich nahe Eltern tragen den rechtlich bewerteten Bedarfsteil entsprechend 28.000 und 52.000 Cent. Tatsächliche Pflege eines Minderjährigen erfüllt die gewöhnliche Beitragspflicht im dafür belegten Regelfall."
    (differentLines.rules ++ consecutive.rules ++ ({consecutive with first := grandfather,second := primary}.rules) ++
      parents.rules (some allocation) (some care) ++
      parents.rules (some allocation) (some {care with atypicalFactsRequireSeparateMonetaryContribution := .yes})),
  demo "NACHRANG-UND-RECHTSVERFOLGUNG"
    "Im konkreten Fall beträgt der Bedarf 80.000 Cent und die gewöhnliche Leistungsfähigkeit 30.000 Cent. Der abgegrenzte Anspruchsteil von 50.000 Cent kann den Nächsten treffen. Bei einschlägiger gesteigerter Pflicht oder offenem eigenem Haftungsgrund wird neu geprüft."
    (nextRelative.rules gapFromCapacity blocked ++ nextRelative.rules gapFromCapacity noObstacle ++
      potentialEnhanced.rules gapFromCapacity veryDifficult ++ missingCapacity.rules gapFromCapacity blocked),
  demo "ERSATZZAHLUNG-UND-BENACHTEILIGUNGSVERBOT"
    "Der nachgeordnete Verwandte, ein nicht pflichtiger Verwandter, der Ehegatte des anderen Elternteils und der als Vater tatsächlich leistende Dritte werden über getrennte Tatbestände geprüft. Bereits erfolgter Übergang und nachteilige Geltendmachung bleiben getrennt."
    (paid.rules primary blocked (.nextRelative nextRelative) (some demand) ++
      paid.rules primary blocked (.nextRelative nextRelative) (some disadvantage) ++
      paid.rules primary smallPrimaryClaim (.nextRelative nextRelative) ++
      paid.rules primary unmeasuredPrimaryClaim (.nextRelative nextRelative) ++
      paid.rules primary noPrimaryClaim (.nextRelative nextRelative) ++
      {paid with amountPaid := none}.rules primary blocked (.nextRelative nextRelative) ++
      otherRelative.rules parentChild veryDifficult (.voluntaryRelative nonliableCollateral .yes) ++
      otherRelative.rules parentChild veryDifficult (.voluntaryRelative nonliableCollateral .no) ++
      spousePayment.rules parentChild blocked certifiedSpouse ++
      presumedFatherPayment.rules parentChild blocked (.thirdPersonAsFather .yes) ++
      presumedFatherPayment.rules parentChild noObstacle (.thirdPersonAsFather .yes))]

def package : Package := ⟨"relative-priority","Haftungsrang und Ersatzhaftung unter Verwandten nach §§ 1606–1607 BGB",cases⟩

end GermanLegalLean.BGB.RelativePriorityCases
