import GermanLegalLean.Statutes.BGB.PostDivorceEstate

namespace GermanLegalLean.BGB.PostDivorceEstateCases

open PostDivorceEstate
open PostDivorceCare (ClaimKey Review)
open MarriageImpediments (Key)
open Std.Internal (mkRat)

private def spouses : Key := ⟨"Frühere Ehe SH761","Ruth Sen","Kenan Groß"⟩
private def court : DivorceRequirements.Case := ⟨spouses,"Akte S773","Familiengericht",140,680,.no,.yes⟩
private def petition : DivorceRequirements.Petition := ⟨spouses,court.proceeding,"Antrag Y5",spouses.first,.known 193,.yes,.yes⟩
private def ruling : DivorceRequirements.Decision :=
  ⟨spouses,court.proceeding,court.familyCourt,petition.petition,"Ausspruch Y5",.known 265,.known 325,.yes,.unknown,.unknown⟩
private def claim : ClaimKey := ⟨spouses,court.proceeding,spouses.first,spouses.second,"Nachehelicher Anspruch M82"⟩
private def assessed : Review := ⟨claim,court,petition,ruling,600,.yes⟩
private def estate : IntestateSuccession.Context :=
  ⟨"Erbfall Z76","Tod des konkret Verpflichteten",spouses.second,"Nachlass L71",560,610,.yes,.yes,.no⟩
private def estateKey := CompulsoryShareBasics.estateKey estate
private def heir : CompulsoryShareBasics.LiableHeir := ⟨estateKey,"Erbe Kurt Groß",.yes⟩
private def passed : EstateReview := ⟨claim,estate,heir,.yes,.unknown,.unknown⟩
private def tentative := {passed with heir := {heir with inheritsThisEstateAtTheRelevantTime := .unknown}}
private def unrelatedHeir := {passed with heir := {heir with estate := {estateKey with caseId := "Fremder Erbfall T27"}}}
private def assumedSpouse : IntestateSuccession.Spouse := {
  id := spouses.first
  existingMarriageAtFall := .yes
  divorceRequirements := .no
  decedentEntitledToAnnulment := .no
  separationOfProperty := .yes
  adjustmentUnder1371 := .finalSpouseShare (mkRat 1 2) }
private def living (name : String) : IntestateSuccession.Person := ⟨name,{atFall := .living}⟩
private def children : IntestateSuccession.Family := {
  people := [living spouses.first,living "Omid Groß",living "Ayla Groß"]
  legalRelationshipsReviewed := .yes
  descendants := ⟨[.line "Omid Groß" .yes .yes [],.line "Ayla Groß" .yes .yes []],.yes⟩
  parents := {noEligibleSecondOrder := .yes}
  grandparents := {noEligibleThirdOrder := .yes,noLivingGrandparent := .yes} }
private def family : IntestateSuccession.Facts := ⟨estate,children,some assumedSpouse,.yes,[],[]⟩
private def hypothetical : HypotheticalFamily := ⟨claim,family,.yes,.yes,.no,.no⟩
private def alternateRegime : HypotheticalFamily := {hypothetical with
  family := {family with spouse := some {assumedSpouse with separationOfProperty := .no,adjustmentUnder1371 := .noneEstablished}}}
private def alienSpouse : HypotheticalFamily := {hypothetical with
  family := {family with spouse := some {assumedSpouse with id := "Tatsächlich andere Ehefrau"}}}
private def valuation : CompulsoryShareBasics.Valuation := ⟨⟨estateKey,spouses.first⟩,560,12000000,"EUR",.yes⟩
private def ceiling : CeilingAssessment := .derived hypothetical valuation .yes
private def ordinary : CeilingAssessment := .derived alternateRegime valuation .yes
private def incomplete : CeilingAssessment := .derived hypothetical valuation .unknown
private def emptyEstate : CeilingAssessment :=
  .derived hypothetical {valuation with netMinorCurrencyUnits := 0} .yes
private def waived : CeilingAssessment :=
  .derived {hypothetical with possibleWaiverAppliesInThisHypothesis := .yes} valuation .unknown
private def lowIndependent : CeilingAssessment := .independentlyReviewed ⟨claim,estateKey,mkRat 700000 1,.yes,.yes⟩
private def balance : BalanceEvidence := ⟨claim,estateKey,600,3000000,250000,.yes⟩
private def earlierZeroAmount : PriorCapacityResult := ⟨claim,555,0,.yes⟩
private def noProperAccrual : EstateReview := {passed with underlyingSupportGroundExistedImmediatelyBeforeDeath := .no}
private def ownLimit (e : EstateReview) : Guard := e.noPersonalCapacityLimitation assessed
private def openTest (g : Guard) : Bool := !g.established && !g.established false
private def disputed (g : Guard) : Bool := g.gaps.any (·.evidence == .disputed)

set_option maxRecDepth 55000
set_option maxHeartbeats 290000000

theorem the_existing_duty_transfers_to_the_actually_bound_heir_without_the_personal_1581_limit :
    (passed.passes assessed).established ∧ (ownLimit passed).established ∧ (earlierZeroAmount.applies passed assessed).established ∧
    (noProperAccrual.passes assessed).established false ∧ openTest (tentative.passes assessed) ∧
    openTest (unrelatedHeir.passes assessed) ∧ (passed.passes {assessed with claimedAt := 550}).established false ∧
    openTest (passed.passes {assessed with claimedAt := 560}) ∧
    ({passed with consequenceUnderReviewFollowsDeathWithinSameTick := .yes}.passes {assessed with claimedAt := 560}).established ∧
    passed.limit assessed .unknown = none :=
  by decide

theorem fictitious_spousal_compulsory_share_is_half_the_ordinary_legal_share_without_property_effects :
    passed.limit assessed ceiling = some (mkRat 1500000 1) ∧
    passed.limit assessed ceiling = passed.limit assessed ordinary ∧
    passed.limit assessed incomplete = none ∧
    passed.limit assessed (.derived alienSpouse valuation .yes) = none ∧
    passed.limit assessed emptyEstate = some (mkRat 0 1) ∧ passed.limit assessed waived = some (mkRat 0 1) ∧
    passed.limit assessed lowIndependent = some (mkRat 700000 1) :=
  by decide

theorem a_statutory_ceiling_is_shared_by_all_already_passed_payments_of_this_obligation :
    (balance.remainingSubjectToTheCap passed assessed ceiling).2 = some (mkRat 1250000 1) ∧
    ({balance with outstandingCents := 500000}.remainingSubjectToTheCap passed assessed ceiling).2 = some (mkRat 500000 1) ∧
    ({balance with totalAmountAlreadyAppliedAgainstThisCeilingCents := 1500000}.remainingSubjectToTheCap passed assessed ceiling).2 =
      some (mkRat 0 1) ∧
    disputed ({balance with totalAmountAlreadyAppliedAgainstThisCeilingCents := 1550000}.remainingSubjectToTheCap passed assessed ceiling).1 ∧
    ({balance with bothAmountsLegallyDeterminedForThisClaimAndAggregateEstateCap := .unknown}.remainingSubjectToTheCap passed assessed ceiling).2 = none :=
  by decide

private def demo (name story : String) (results : List (Branch String)) : PackageCase :=
  ⟨"NACHLASS-UNTERHALT-" ++ name,story,results,some 680,[],[]⟩

def cases : List PackageCase := [
  demo "TOD-DES-VERPFLICHTETEN-UND-ERBE"
    "Der bis zum Tod geschuldete nacheheliche Unterhalt wird eine Verbindlichkeit des konkret zugeordneten Nachlasses. Die früheren persönlichen Leistungsgrenzen nach § 1581 fallen weg. Eine fremde oder ungeklärte Erbenakte trägt den Übergang nicht."
    (passed.rules assessed .unknown none (some earlierZeroAmount) ++ tentative.rules assessed .unknown ++
      unrelatedHeir.rules assessed .unknown ++ noProperAccrual.rules assessed .unknown),
  demo "FIKTIVER-PFLICHTTEIL-GUETERSTANDSNEUTRAL"
    "Bei einem hypothetisch fortbestehenden Eheverhältnis mit zwei Kindern und 120.000 Euro relevantem Nettonachlass ergibt der gesetzliche Grundanteil von 1/4 einen fiktiven Pflichtteil von 15.000 Euro. Sonderanteile aus Gütertrennung oder Zugewinn verändern diesen Betrag nicht."
    ([ceiling,ordinary,incomplete,.derived alienSpouse valuation .yes,emptyEstate,waived,lowIndependent].flatMap
      (passed.rules assessed ·)),
  demo "RESTBETRAG-UND-BEREITS-AUSGESCHOEPFTE-HAFTUNG"
    "Auf die Höchstgrenze von 15.000 Euro sind bereits 2.500 Euro angerechnet. Ein großer Restanspruch kann deshalb bis 12.500 Euro berücksichtigt werden. Ein kleiner Rest bleibt kleiner. Voll ausgeschöpfte Haftung und fehlender Betragsbeleg liefern getrennte Befunde."
    ([balance,{balance with outstandingCents := 500000},
      {balance with totalAmountAlreadyAppliedAgainstThisCeilingCents := 1500000},
      {balance with totalAmountAlreadyAppliedAgainstThisCeilingCents := 1550000},
      {balance with bothAmountsLegallyDeterminedForThisClaimAndAggregateEstateCap := .unknown}].flatMap
        (fun amount => passed.rules assessed ceiling (some amount)))]

def package : Package := ⟨"post-divorce-estate","Unterhaltsschuld und Haftungsgrenze des Erben nach § 1586b BGB",cases⟩

end GermanLegalLean.BGB.PostDivorceEstateCases
