import GermanLegalLean.Statutes.BGB.PostDivorceThirdParties

namespace GermanLegalLean.BGB.PostDivorceThirdPartiesCases

open PostDivorceThirdParties
open PostDivorceCare (ClaimKey Review)
open PostDivorceNeed (AmountContext)
open PostDivorceCapacity (MeansReview CapacityAmounts EquitablePortion)
open MarriageImpediments (Key)

private def original : Key := ⟨"Ehe A9","Jens Kopp","Anisa Stahl"⟩
private def court : DivorceRequirements.Case := ⟨original,"Scheidung L62","Familiengericht",100,820,.no,.yes⟩
private def parties : ClaimKey := ⟨original,court.proceeding,original.first,original.second,"Nachehelicher Unterhalt Teil K8"⟩
private def petition : DivorceRequirements.Petition :=
  ⟨original,court.proceeding,"Antrag P6",original.second,.known 213,.yes,.yes⟩
private def ruling : DivorceRequirements.Decision :=
  ⟨original,court.proceeding,court.familyCourt,petition.petition,"Scheidungsbeschluss A4",.known 300,.known 350,.yes,.unknown,.unknown⟩
private def assessed : Review := ⟨parties,court,petition,ruling,620,.yes⟩
private def context : AmountContext := ⟨parties,620⟩

private def second : Key := ⟨"Neue Ehe G8",parties.debtor,"Tom Lauer"⟩
private def community : RemarriageCommunity :=
  ⟨parties,second,second.second,.known 410,"Gütergemeinschaft V55",620,.yes,.yes,.unknown⟩
private def property : SharedEstateAssessment := ⟨context,community.sameCommunity,220000,.yes⟩
private def foreignProperty := {property with community := "Fremde Gesamtgutsmasse R41"}
private def approachingMarriage := {community with wedding := .known 650}
private def noSeparateMarriage := {community with newMarriage := original,newlyMarriedTo := original.first}
private def sameTick := {community with wedding := .known 350}
private def bothNeeds : NeedOnBothSides :=
  ⟨context,community.sameCommunity,"Kind des neuen Ehegatten M18",second.second,.descendant 1,.yes,.yes,.yes,.yes⟩
private def welfareNotProved := {bothNeeds with otherRelativeActuallyNeedsSupportUnderApplicableLaw := .unknown}

private def relative : QualifyingRelative :=
  ⟨context,"Kind der berechtigten Person T7",.descendant 1,.yes,.yes⟩
private def priorities : PriorityReview := ⟨context,relative,.yes,.given ⟨context,120000,65000,.yes⟩,.unknown,.unknown⟩
private def fullyAble := {priorities with priority := .given ⟨context,120000,120000,.yes⟩}
private def unable := {priorities with priority := .given ⟨context,120000,0,.yes⟩}
private def qualitative : PriorityReview := {priorities with
  priority := .unknown
  formerSpouseCapableForPositivePortion := .yes
  formerSpouseIncapableForPositivePortion := .yes}
private def contraryAdequacy : PriorityReview := {fullyAble with formerSpouseIncapableForPositivePortion := .yes}
private def wrongRelative := {priorities with relative.verifiedRelativeOfTheMaintenanceCreditor := .no}
private def otherAmount : CapacityAmounts :=
  ⟨context,parties.debtor,120000,120000,90000,20000,.yes,.yes,.yes,.yes,.yes⟩
private def assessedCapacity : MeansReview := ⟨context,.yes,some otherAmount,[],.yes,.yes,.unknown⟩
private def fairAmount : EquitablePortion := ⟨context,.yes,.yes,.yes,some 65000,.yes⟩
private def fromCalculatedCapacity : PriorityReview := {priorities with priority := .fromEquitablePayment assessedCapacity fairAmount}

private def blocked : ReplacementReview :=
  ⟨context,parties.debtor,relative.person,.known 520,.excluded .yes,.yes⟩
private def hindered := {blocked with obstacle := .substantiallyHindered .yes}
private def noBarrier := {blocked with obstacle := .noneEstablished}
private def paid : RelativePayment :=
  ⟨context,relative.person,parties.creditor,parties.debtor,.known 575,some 45000,.unknown,.yes,.yes,.unknown⟩
private def lateObstacle := {blocked with firstRelevantAt := .known 585}
private def tooMuch := {paid with creditedToTheConcreteSubstituteClaimCents := some 85000}
private def unmeasuredPayment : RelativePayment := {paid with
  creditedToTheConcreteSubstituteClaimCents := none
  positiveQualifiedPerformanceIndependentlyEstablished := .yes
  amountLegallyAttributedToThisSpecificObligation := .unknown}
private def canAssert : SubsequentAssertion :=
  ⟨context,relative.person,parties.debtor,620,.known 608,.no,.unknown⟩
private def cannotAssert := {canAssert with harmsTheOriginalMaintenanceCreditor := .yes}
private def onPaymentMark := {canAssert with assertingThisTransferredClaim := .known 575}
private def openGuard (g : Guard) : Bool := !g.established && !g.established false
private def disputed (g : Guard) : Bool := g.gaps.any (·.evidence == .disputed)

set_option maxRecDepth 41000
set_option maxHeartbeats 280000000

theorem a_real_new_guetercommunity_qualifies_the_whole_bound_pool :
    (community.applies assessed).established ∧ property.includedCents community assessed = some 220000 ∧
    openGuard (foreignProperty.usable community assessed) ∧ (approachingMarriage.applies assessed).established false ∧
    (noSeparateMarriage.applies assessed).established false ∧ openGuard (sameTick.applies assessed) ∧
    (({sameTick with formerDivorcePrecedesNewWeddingWithinSameTick := .yes} : RemarriageCommunity).applies assessed).established ∧
    (bothNeeds.qualified community assessed).established ∧ openGuard (welfareNotProved.qualified community assessed) :=
  by decide

theorem both_priority_directions_and_the_actual_capacity_calculation_remain_distinct :
    priorities.paidPortions assessed = some (65000,55000) ∧
    fromCalculatedCapacity.paidPortions assessed = some (65000,55000) ∧
    (priorities.formerGoesFirstForSome assessed).established ∧ (priorities.relativeGoesFirstForSome assessed).established ∧
    (fullyAble.relativeGoesFirstForSome assessed).established false ∧ (unable.formerGoesFirstForSome assessed).established false ∧
    (qualitative.formerGoesFirstForSome assessed).established ∧ (qualitative.relativeGoesFirstForSome assessed).established ∧
    qualitative.paidPortions assessed = none ∧ disputed (contraryAdequacy.relativeGoesFirstForSome assessed) ∧
    (wrongRelative.relativeGoesFirstForSome assessed).established false :=
  by decide

theorem procedural_substitution_and_actual_payment_and_detriment_have_different_effects :
    (blocked.owed priorities assessed).established ∧ (hindered.owed priorities assessed).established ∧
    (noBarrier.owed priorities assessed).established false ∧
    paid.passedCents blocked priorities assessed = some 45000 ∧
    (paid.transfers lateObstacle priorities assessed).established false ∧
    disputed (tooMuch.measuredTransfer blocked priorities assessed) ∧
    (unmeasuredPayment.transfers blocked qualitative assessed).established ∧
    unmeasuredPayment.passedCents blocked qualitative assessed = none ∧
    (canAssert.allowed paid blocked priorities assessed).established ∧
    (cannotAssert.allowed paid blocked priorities assessed).established false ∧
    openGuard (onPaymentMark.allowed paid blocked priorities assessed) :=
  by decide

private def demo (name story : String) (results : List (Branch String)) : PackageCase :=
  ⟨"DRITT-" ++ name,story,results,some 620,[],[]⟩

def cases : List PackageCase := [
  demo "NEUE-GUETERGEMEINSCHAFT-GESAMTGUT-UND-BEIDE-SEITEN" "Bei späterer wirksamer Wiederheirat und nachgewiesener Gütergemeinschaft zählt im geprüften Unterhaltsverhältnis das ganze rechtlich bestimmte Gesamtgut von 220.000 Cent. Ein paralleler Unterhaltsbedarf auf Seiten des neuen Ehegatten wird nach der entsprechenden Regel sachlich zugeordnet. Fremdes Vermögen, spätere Wiederheirat und ungeprüfte Gleichmarke sind eigene Sachlagen."
    (community.rules assessed (some property) ++ community.rules assessed (some foreignProperty) ++
      approachingMarriage.rules assessed ++ sameTick.rules assessed ++ [bothNeeds.rule community assessed,welfareNotProved.rule community assessed]),
  demo "VORRANG-NACH-GEDECKTEM-TEIL" "Bei 120.000 Cent und für die frühere Eheperson zuständig bewerteten 65.000 Cent haftet sie nur im gedeckten Teil zuerst. Der Verwandte hat im unbezahlbaren Teil von 55.000 Cent Vorrang. Derselbe Befund ist aus der tatsächlichen §1581-Prüfung reproduziert. Voll und teilweise fehlende Leistungsfähigkeit bleiben unterscheidbar."
    (priorities.rules assessed ++ fromCalculatedCapacity.rules assessed ++ fullyAble.rules assessed ++ unable.rules assessed ++ wrongRelative.rules assessed ++ qualitative.rules assessed ++ contraryAdequacy.rules assessed),
  demo "ERSATZHAFTUNG-UEBERGANG-UND-BENACHTEILIGUNG" "Die konkret ausgeschlossene oder erheblich erschwerte inländische Rechtsverfolgung führt zur Ersatzhaftung im einschlägigen Teil. 45.000 Cent tatsächlich bewirkter Ersatzunterhalt lösen Übergang in dieser Höhe aus. Spätere Geltendmachung zum Nachteil der unterhaltsberechtigten Person ist gesondert gesperrt."
    (blocked.rules priorities assessed (some paid) (some canAssert) ++ hindered.rules priorities assessed ++
      noBarrier.rules priorities assessed ++ blocked.rules priorities assessed (some paid) (some cannotAssert) ++
      blocked.rules priorities assessed (some tooMuch) ++ lateObstacle.rules priorities assessed (some paid) ++
      blocked.rules qualitative assessed (some unmeasuredPayment))]

def package : Package := ⟨"post-divorce-third-parties","Wiederheirat, Gesamtgut und Haftung Dritter nach §§ 1583–1584 BGB",cases⟩

end GermanLegalLean.BGB.PostDivorceThirdPartiesCases
