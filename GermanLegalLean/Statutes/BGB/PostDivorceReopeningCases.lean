import GermanLegalLean.Statutes.BGB.PostDivorceReopening

namespace GermanLegalLean.BGB.PostDivorceReopeningCases

open PostDivorceReopening
open PostDivorceCare (ClaimKey Review ChildCareReview CareFacts)
open MarriageImpediments (Key)

private def spouses : Key := ⟨"Frühere Beziehung W13","Johanna Moro","Markus Wert"⟩
private def later : Key := ⟨"Spätere Beziehung K15",spouses.first,"Vanessa Rudi"⟩
private def court : DivorceRequirements.Case := ⟨spouses,"Akte W13","Familiengericht",130,730,.no,.yes⟩
private def petition : DivorceRequirements.Petition :=
  ⟨spouses,court.proceeding,"Antrag SD17",spouses.first,.known 215,.yes,.yes⟩
private def ruling : DivorceRequirements.Decision :=
  ⟨spouses,court.proceeding,court.familyCourt,petition.petition,"Ausspruch W13",.known 277,.known 350,.yes,.unknown,.unknown⟩
private def claim : ClaimKey := ⟨spouses,court.proceeding,spouses.first,spouses.second,"Pflegebedarf PW15"⟩
private def review : Review := ⟨claim,court,petition,ruling,640,.yes⟩
private def first : UnionRecord := ⟨.marriage,spouses,.known 130,.known 350,.yes,.yes,.unknown,.judicial "Ausspruch W13"⟩
private def second : UnionRecord := ⟨.marriage,later,.known 430,.known 580,.yes,.yes,.unknown,.judicial "Ausspruch VK15"⟩
private def context : PostDivorceReopening.Context := ⟨claim,first,second,640,.yes,.unknown,.unknown⟩
private def careFacts : CareFacts := ⟨⟨claim,"Noura",.known 272,.yes⟩,640,.yes,.no,.yes⟩
private def care : ChildCareReview := ⟨careFacts,⟨"Noura",claim,272,710,.yes⟩,none,none⟩
private def ordinary : CareProof := .accordingTo1570 review care
private def wrongChild : CareProof := .accordingTo1570 review
  {care with facts := {careFacts with child := {careFacts.child with legallyCommonChild := .no}}}
private def foreignClaim := {claim with portion := "Anderer Teil C4"}
private def alternateDates : PostDivorceReopening.Context := {context with previous := {first with ending := .known 360}}
private def stillMarried := {context with newUnion := {second with ending := ⟨.no,none⟩}}
private def deathOfNewSpouse := {context with newUnion := {second with ground := .death later.second}}
private def deathOfClaimant := {context with newUnion := {second with ground := .death claim.creditor}}
private def noEndAssessment := {context with newUnion := {second with legalEffectOfEndingThisUnion := .unknown}}
private def equalEnding := {context with newUnion := {second with ending := .known 640}}
private def mixed : PostDivorceReopening.Context := {context with newUnion := {second with kind := .registeredPartnership}}
private def formerPartners : PostDivorceReopening.Context := {mixed with previous := {first with kind := .registeredPartnership}}
private def earlierPartnershipEndedByDeath := {formerPartners with
  previous := {formerPartners.previous with ground := .death claim.debtor}}
private def samePayorLater := {later with second := spouses.second}
private def remarriageSamePayor := {context with newUnion := {second with parties := samePayorLater}}
private def analog : PartnershipCare :=
  ⟨claim,640,"Noura",.known 272,.yes,.yes,.no,.yes,.initial 710 .yes⟩
private def analogExtended := {analog with period := .extension .yes .yes}
private def analogOpen := {analog with ownMeansAreInsufficientInThisPortionBecauseOfCare := .unknown}
private def senior : Priority :=
  ⟨claim.creditor,⟨later,"Akte VK15",claim.creditor,later.second,claim.portion⟩,640,.yes⟩
private def stillSamePayor := {senior with laterKey := {senior.laterKey with marriage := samePayorLater,debtor := spouses.second}}
private def wrongPayor := {senior with laterKey := {senior.laterKey with debtor := "Anderer benannter Partner"}}
private def openTest (g : Guard) : Bool := !g.established && !g.established false
private def disputed (g : Guard) : Bool := g.gaps.any (·.evidence == .disputed)

set_option maxRecDepth 40000
set_option maxHeartbeats 235000000

theorem revival_uses_actual_1570_childcare_after_the_two_legally_ordered_terminations :
    (context.revives ordinary).established ∧ (mixed.revives ordinary).established ∧
    (deathOfNewSpouse.revives ordinary).established ∧ (deathOfClaimant.revives ordinary).established false ∧
    (context.revives wrongChild).established false ∧ (stillMarried.revives ordinary).established false ∧
    openTest (noEndAssessment.revives ordinary) ∧ disputed (alternateDates.revives ordinary) ∧
    openTest (equalEnding.revives ordinary) ∧
    ({equalEnding with assessmentIsAfterNewEndingWithinSameTick := .yes}.revives ordinary).established :=
  by decide

theorem the_earlier_partnership_has_an_independently_bound_analogous_childcare_route :
    (formerPartners.revives (.analogousForFormerPartner analog)).established ∧
    (formerPartners.revives (.analogousForFormerPartner analogExtended)).established ∧
    openTest (formerPartners.revives (.analogousForFormerPartner analogOpen)) ∧
    openTest (formerPartners.revives ordinary) ∧
    (earlierPartnershipEndedByDeath.revives (.analogousForFormerPartner analog)).established false ∧
    openTest (formerPartners.revives (.analogousForFormerPartner {analog with context := foreignClaim})) :=
  by decide

theorem later_separately_owed_maintenance_takes_priority_in_two_marriages_and_corresponding_partnership :
    (senior.prefersLater context ordinary).established ∧ Priority.rankSource context = spousesSource ∧
    openTest (senior.prefersLater deathOfNewSpouse ordinary) ∧
    (senior.prefersLater mixed ordinary).established ∧ Priority.rankSource mixed = partnersSource ∧
    (senior.prefersLater formerPartners (.analogousForFormerPartner analog)).established ∧
    (wrongPayor.prefersLater context ordinary).established false ∧
    (remarriageSamePayor.revives ordinary).established ∧
    (stillSamePayor.prefersLater remarriageSamePayor ordinary).established false ∧
    ({senior with independentlyEstablishedComparableLaterMaintenanceForThisPortion := .no}.prefersLater context ordinary).established false ∧
    openTest ({senior with independentlyEstablishedComparableLaterMaintenanceForThisPortion := .unknown}.prefersLater context ordinary) :=
  by decide

private def demo (name story : String) (results : List (Branch String)) : PackageCase :=
  ⟨"WIEDERAUFLEBEN-" ++ name,story,results,some 640,[],[]⟩

def cases : List PackageCase := [
  demo "WIRKSAME-AUFLOESUNG-UND-KONKRETE-BETREUUNG"
    "Die frühere Ehe ist rechtskräftig geschieden. Eine spätere Ehe oder Lebenspartnerschaft wird rechtlich aufgelöst. Tatsächliche Pflege eines Kindes aus der früheren Ehe trägt den §-1570-Weg, solange die konkrete Betreuung den ungedeckten Teil begründet."
    ([context,mixed,deathOfNewSpouse,deathOfClaimant,stillMarried,noEndAssessment,alternateDates,equalEnding,{equalEnding with assessmentIsAfterNewEndingWithinSameTick := .yes}].flatMap
      (·.rules ordinary) ++ context.rules wrongChild),
  demo "FRUEHERE-LEBENSPARTNERSCHAFT-GRUNDZEIT-UND-VERLAENGERUNG"
    "Ein rechtlich aus der früheren Lebenspartnerschaft stammendes Kind kann einen entsprechenden Betreuungsunterhalt begründen. Gegenfälle sind die fremde Unterhaltsakte und eine ungeklärte betreuungsbedingte Deckungslücke."
    ([analog,analogOpen,analogExtended,{analog with context := foreignClaim}].flatMap
      (fun evidence => formerPartners.rules (.analogousForFormerPartner evidence)) ++
      earlierPartnershipEndedByDeath.rules (.analogousForFormerPartner analog)),
  demo "HAFTUNGSVORRANG-SPAETER-AUFGELOESTE-VERBINDUNG"
    "Ein derselben berechtigten Person im selben Umfang geschuldeter Unterhalt aus der später aufgelösten Ehe oder Lebenspartnerschaft geht der früheren Pflicht vor. Fehlender oder ungeklärter späterer Unterhalt und fremde Schuldner werden eigens geprüft."
    (context.rules ordinary (some senior) ++ deathOfNewSpouse.rules ordinary (some senior) ++ mixed.rules ordinary (some senior) ++
      formerPartners.rules (.analogousForFormerPartner analog) (some senior) ++
      remarriageSamePayor.rules ordinary (some stillSamePayor) ++ context.rules ordinary (some wrongPayor) ++
      context.rules ordinary (some {senior with independentlyEstablishedComparableLaterMaintenanceForThisPortion := .no}) ++
      context.rules ordinary (some {senior with independentlyEstablishedComparableLaterMaintenanceForThisPortion := .unknown}))]

def package : Package := ⟨"post-divorce-reopening","Wiederaufleben und Vorrang nach § 1586a BGB",cases⟩

end GermanLegalLean.BGB.PostDivorceReopeningCases
