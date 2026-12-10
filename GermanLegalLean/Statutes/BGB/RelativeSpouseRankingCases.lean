import GermanLegalLean.Statutes.BGB.RelativeSpouseRanking

namespace GermanLegalLean.BGB.RelativeSpouseRankingCases

open RelativeSpouseRanking RelativeSupport
open RelativePriority (FamilyClaim OriginalClaim PursuitObstacle Payment Assertion)
open PostDivorceRanking (Rank Relation LongMarriage CaregivingParent)
open KinshipAndParentage (KinshipFacts)

private def relativeKey : RelativeSupport.Key := ⟨"Anspruch U74","Denise Paul","Tobias Paul","Unterhalt für April V63"⟩
private def relativeReview : Review := ⟨relativeKey,490,830,.yes⟩
private def spouseReview : Review := {{relativeReview with key := {relativeKey with debtor := "Fiona Gerst"}} with claimedAt := 490}
private def measured (r : Review) (n : Nat) : Measured := ⟨r.context,n,.yes⟩
private def rline : KinshipFacts := {
  first := relativeKey.creditor
  second := relativeKey.debtor
  straightPath := ⟨relativeKey.debtor,[⟨relativeKey.creditor,.yes⟩]⟩
  noStraightLine := .no
  mediatingPathVerified := .yes }
private def relative : FamilyClaim := ⟨relativeReview,⟨relativeReview.context,rline⟩,
  ⟨relativeReview.context,measured relativeReview 100000,measured relativeReview 10000,measured relativeReview 0,
    measured relativeReview 0,none,.unknown,.unknown⟩⟩
private def spouse : PresentUnion :=
  ⟨spouseReview,.marriage,⟨"Ehe EA592",spouseReview.key.creditor,spouseReview.key.debtor⟩,.known 330,.yes⟩
private def capacity : CapacityReview := ⟨spouseReview.context,measured spouseReview 200000,measured spouseReview 100000,
  measured spouseReview 40000,.unknown⟩
private def priority : RelativeSpouseRanking.SpousePriority := ⟨spouse,relative,capacity,.unknown,.unknown,.yes,.yes,.yes⟩
private def partner : RelativeSpouseRanking.SpousePriority := {priority with spousal := {spouse with kind := .registeredPartnership}}
private def former : RelativeSpouseRanking.SpousePriority := {priority with
  spousal := {spouse with legallyQualifiedAndStillExistsAtTheClaimedTime := .no}}
private def qualified : OriginalClaim := ⟨spouseReview.context,.yes,some (measured spouseReview 60000)⟩
private def hindered : PursuitObstacle := ⟨spouseReview.context,.no,.yes,some qualified⟩
private def lackOriginal : PursuitObstacle := {hindered with
  originalClaim := some {qualified with positiveSubstantiveClaimOutstandingInThisSubstitution := .no,amountStillOwed := none}}
private def payment : Payment := ⟨spouseReview.context,"Zahlung U1",relativeKey.debtor,.known 560,.yes,.yes,
  some (measured spouseReview 70000)⟩
private def goodAssertion : Assertion := ⟨spouseReview.context,payment.reference,payment.person,.known 590,.unknown,.no⟩
private def hurts := {goodAssertion with causesDisadvantageToTheOriginalRecipient := .yes}

private def rankContext : Review := ⟨⟨"Rangakte F17","Bezeichneter erster Berechtigter","Holger Presch","Konkurrierender Unterhalt"⟩,600,740,.yes⟩
private def candidate (person : String) (facts : Relation) : Candidate :=
  ⟨⟨{rankContext.key with creditor := person},rankContext.claimedAt⟩,facts,.yes⟩
private def age17 := candidate "Erststufe A" (.child .yes ⟨17,.yes,.unknown,.unknown,.unknown⟩)
private def age20 := candidate "Erststufe B" (.child .yes ⟨20,.yes,.yes,.yes,.yes⟩)
private def age21 := candidate "Vierte Stufe" (.child .yes ⟨21,.yes,.yes,.yes,.yes⟩)
private def long : LongMarriage := ⟨"Ehe U39",.yes,.yes,.yes⟩
private def lastSpouse := candidate "Zweite Stufe Ehe" (.spouse ⟨long.marriage,true,.yes,[],.yes,long⟩)
private def care : CaregivingParent := ⟨"Kind K7",.yes,.no,.yes⟩
private def caretaker := candidate "Zweite Stufe Eltern" (.parentCare care)
private def ordinarySpouse := candidate "Dritte Stufe" (.spouse ⟨long.marriage,false,.yes,[],.yes,{long with durationLegallyLong := .no}⟩)
private def grandchild := candidate "Fünfte Stufe" (.furtherDescendant 2 .yes)
private def parent := candidate "Sechste Stufe" (.ascendant 1 .yes)
private def grandparent := candidate "Siebte Stufe näher" (.ascendant 2 .yes)
private def farther := candidate "Siebte Stufe ferner" (.ascendant 3 .yes)
private def candidates := [age17,age20,lastSpouse,caretaker,ordinarySpouse,age21,grandchild,parent,grandparent,farther]
private def shortage : RankingAmounts := ⟨measured rankContext 235000,measured rankContext 115000⟩
private def order : Ranking := ⟨rankContext.context,candidates,.yes,.unknown,some shortage⟩
private def sufficient : Ranking := {order with amounts := some {shortage with availableForThisComparableGroup := measured rankContext 235000}}
private def disputedOne : Ranking := {order with
  candidates := candidates ++ [{age17 with concreteStatutorySupportRightForThisCreditorAndPart := .no}]}
private def disputedRelation : Ranking := {order with
  candidates := candidates ++ [{grandparent with relation := .disputed}]}
private def disputedEntitlement : Ranking := {order with
  candidates := candidates ++ [{grandparent with concreteStatutorySupportRightForThisCreditorAndPart := .disputed}]}
private def sameOnly : Ranking := {order with candidates := [age17,age17]}
private def dataWrongTime : Ranking := {order with candidates := [age17,{age20 with claim.atTime := 599}]}
private def openTest (g : Guard) : Bool := !g.established && !g.established false
private def disputed (g : Guard) : Bool := g.gaps.any (·.evidence == .disputed)

set_option maxRecDepth 50000
set_option maxHeartbeats 300000000

theorem current_spouse_and_registered_partner_are_first_only_for_their_legally_available_portion :
    priority.amounts = some (60000,30000) ∧
    (priority.somePortion true).established ∧ priority.relativeFirst.established ∧
    (partner.somePortion true).established ∧ partner.relativeFirst.established ∧
    (former.somePortion true).established false ∧
    ({priority with spouseOrPartnerHasAnOrdinaryStatutoryDutyForThisNeedPart := .no}.somePortion true).established false ∧
    openTest ({priority with spouseOrPartnerHasAnOrdinaryStatutoryDutyForThisNeedPart := .unknown}.somePortion true) ∧
    disputed ({priority with confirmsSomeSpousalCapacityForThisShare := .no}.somePortion true) :=
  by decide

theorem corresponding_replacement_and_transfer_depend_on_the_bound_positive_original_claim :
    (priority.replacement hindered).established ∧ (priority.replacement lackOriginal).established false ∧
    (priority.transfers hindered payment).established ∧ priority.transferCents hindered payment = some 60000 ∧
    ({partner with confirmsSomeSpousalCapacityForThisShare := .yes}.transfers hindered payment).established ∧
    (goodAssertion.allowedAt payment spouseReview detrimentSource).established ∧
    (hurts.allowedAt payment spouseReview detrimentSource).established false :=
  by decide

theorem statutory_ranking_all_seven_groups_without_requiring_a_divorced_target :
    (order.applies rankContext).established ∧
    (order.rankFor rankContext age17.claim.key.creditor).2 = some .priorityChild ∧
    (order.rankFor rankContext age20.claim.key.creditor).2 = some .priorityChild ∧
    (order.rankFor rankContext lastSpouse.claim.key.creditor).2 = some .caregiverOrLongMarriage ∧
    (order.rankFor rankContext caretaker.claim.key.creditor).2 = some .caregiverOrLongMarriage ∧
    (order.rankFor rankContext ordinarySpouse.claim.key.creditor).2 = some .otherSpouse ∧
    (order.rankFor rankContext age21.claim.key.creditor).2 = some .otherChild ∧
    (order.rankFor rankContext grandchild.claim.key.creditor).2 = some .descendant ∧
    (order.rankFor rankContext parent.claim.key.creditor).2 = some .parent ∧
    (order.rankFor rankContext grandparent.claim.key.creditor).2 = some (.ascendant 2) ∧
    (order.precedes rankContext grandparent.claim.key.creditor farther.claim.key.creditor).established ∧
    (order.precedes rankContext age17.claim.key.creditor age20.claim.key.creditor).established false :=
  by decide

theorem actual_there_are_multiple_different_creditors_and_joint_insufficiency_are_independent :
    (sufficient.applies rankContext).established false ∧ (sameOnly.applies rankContext).established false ∧
    (dataWrongTime.applies rankContext).established false ∧
    (disputedOne.applies rankContext).established ∧ disputed (disputedOne.rankFor rankContext age17.claim.key.creditor).1 ∧
    (disputedRelation.applies rankContext).established ∧ disputed (disputedRelation.rankFor rankContext grandparent.claim.key.creditor).1 ∧
    (disputedRelation.rankFor rankContext parent.claim.key.creditor).2 = some .parent ∧
    (disputedEntitlement.applies rankContext).established ∧
    disputed (disputedEntitlement.rankFor rankContext grandparent.claim.key.creditor).1 ∧
    (disputedEntitlement.rankFor rankContext parent.claim.key.creditor).2 = some .parent ∧
    openTest ({order with amounts := none}.applies rankContext) :=
  by decide

private def demo (name story : String) (results : List (Branch String)) : PackageCase :=
  ⟨"GESETZLICHER-UNTERHALTSRANG-" ++ name,story,results,some 830,[],[]⟩

def cases : List PackageCase := [
  demo "EHE-ODER-LEBENSPARTNERSCHAFT-UND-TEILFAEHIGKEIT"
    "Der Bedarf von 90.000 Cent wird nach angemessenem Eigenunterhalt im Umfang von 60.000 Cent vorrangig vom aktuellen Ehegatten oder Lebenspartner getragen. Bei 30.000 Cent unzureichender Leistungsfähigkeit tritt die Verwandtschaft vor. Eine eindeutig beendete Ehe ist ein Gegenfall."
    (priority.rules ++ partner.rules ++ former.rules ++ {priority with confirmsSomeSpousalCapacityForThisShare := .no}.rules),
  demo "ERSATZFUER-BEHINDERTE-RECHTSVERFOLGUNG"
    "Ein direkter Anspruch gegen den Ehegatten ist im Inland erheblich erschwert. Eine bestätigte Ersatzleistung von 70.000 Cent führt bei 60.000 Cent bestehender ursprünglicher Pflicht zu einem Übergang von höchstens 60.000 Cent. Eine zum Nachteil der berechtigten Person ausgeübte Geltendmachung ist gesondert ausgeschlossen."
    (priority.rules (some hindered) (some payment) (some goodAssertion) ++
      priority.rules (some hindered) (some payment) (some hurts) ++ partner.rules (some hindered) (some payment) ++ priority.rules (some lackOriginal) (some payment)),
  demo "SIEBEN-RANGSTUFEN-BEI-MANGEL"
    "Bei 235.000 Cent rechtlich zugeordnetem Unterhalt und 115.000 Cent verfügbaren Mitteln werden sieben gesetzliche Rangstufen geprüft. Die Gleichstellung unter 21 Jahren und der Vorrang näherer Verwandter innerhalb der siebten Stufe ergeben sich aus eigenen Befunden."
    (order.rules rankContext (some (grandparent.claim.key.creditor,farther.claim.key.creditor)) ++
      order.rules rankContext (some (age17.claim.key.creditor,age20.claim.key.creditor))),
  demo "GEGENBELEGE-VOLLE-DECKUNG-UND-GLEICHE-PERSON"
    "Volle Leistungsfähigkeit lässt die Mangelrangfolge nicht eingreifen. Doppelte Zeilen einer Person und fremde Zeitpunkte werden nicht als mehrere Personen gezählt. Ein streitiger Einzelanspruch verdrängt die beiden unabhängigen Ränge anderer Berechtigter nicht."
    ([sufficient,sameOnly,dataWrongTime,disputedOne,disputedRelation,disputedEntitlement].flatMap (·.rules rankContext))]

def package : Package := ⟨"relative-spouse-ranking","Ehepartner- und Berechtigtenrang nach §§ 1608–1609 BGB",cases⟩

end GermanLegalLean.BGB.RelativeSpouseRankingCases
