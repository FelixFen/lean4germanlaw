import GermanLegalLean.Statutes.BGB.RelativeSupport

namespace GermanLegalLean.BGB.RelativeSupportCases

open RelativeSupport

private def key : RelativeSupport.Key := ⟨"Unterhaltssache G918","Tarek Linn","Hanna Linn","Grundbedarf Q372"⟩
private def assessed : Review := ⟨key,440,500,.yes⟩
private def lineage : Kinship :=
  ⟨assessed.context,{
    first := key.creditor
    second := key.debtor
    straightPath := ⟨key.creditor,[⟨key.debtor,.yes⟩]⟩,noStraightLine := .no,mediatingPathVerified := .yes}⟩
private def collateral : Kinship := {lineage with family := {lineage.family with
  straightPath := {}
  sideFirstPath := ⟨key.creditor,[⟨"Gemeinsame Mutter Q19",.yes⟩]⟩
  sideSecondPath := ⟨key.debtor,[⟨"Gemeinsame Mutter Q19",.yes⟩]⟩
  noStraightLine := .yes}}
private def unknownKinship : Kinship := {lineage with family := {lineage.family with
  straightPath := {}
  noStraightLine := .unknown}}
private def conflictingKinship := {lineage with family := {lineage.family with noStraightLine := .yes}}
private def grandmother : Kinship := {lineage with family := {lineage.family with
  straightPath := ⟨key.creditor,[⟨"Elternteil X91",.yes⟩,⟨key.debtor,.yes⟩]⟩}}
private def childPayor : Kinship := {lineage with family := {lineage.family with
  straightPath := ⟨key.debtor,[⟨key.creditor,.yes⟩]⟩}}
private def funds (n : Nat) : Measured := ⟨assessed.context,n,.yes⟩
private def age : AgeEvidence := ⟨assessed.context,16,.yes,.unknown,.unknown,.unknown⟩
private def adult : AgeEvidence := ⟨assessed.context,19,.yes,.yes,.yes,.yes⟩
private def age21 : AgeEvidence := {adult with completedYears := 21}
private def minorNeed : NeedReview := ⟨assessed.context,funds 100000,funds 10000,funds 20000,funds 0,some age,.unknown,.unknown⟩
private def valuablePrincipal : NeedReview := {minorNeed with otherwiseUsableResourcesIncludingCapital := funds 90000}
private def adultNeed : NeedReview := {minorNeed with age := some adult}
private def adultCapital : NeedReview := {valuablePrincipal with age := some adult}
private def uncertainCapital : NeedReview := {minorNeed with
  otherwiseUsableResourcesIncludingCapital := {funds 0 with correctlyAssessedForThisPart := .unknown}
  age := none}
private def qualitativeNeed : NeedReview := {uncertainCapital with
  cannotMaintainSelfWithAllUsableResources := .yes}
private def incomeAlreadySufficient : NeedReview := {minorNeed with
  earningsFromLabor := funds 80000
  incomeFromAssets := funds 30000
  otherwiseUsableResourcesIncludingCapital := {funds 0 with correctlyAssessedForThisPart := .unknown}}
private def falseDeficitAssertion := {incomeAlreadySufficient with cannotMaintainSelfWithAllUsableResources := .yes}
private def competingInfo : NeedReview := {minorNeed with minorChildInsufficientLaborAndAssetIncome := .no}
private def ordinaryCapacity : CapacityReview := ⟨assessed.context,funds 160000,funds 100000,funds 20000,.unknown⟩
private def fullyCapable : CapacityReview := {ordinaryCapacity with usableNetMeansOfTheDebtor := funds 200000}
private def notCapableAtAll : CapacityReview := {ordinaryCapacity with usableNetMeansOfTheDebtor := funds 70000}
private def conflictingCapacity : CapacityReview := {fullyCapable with
  cannotMeetTheEntireNeedWithoutRiskToOwnAdequateMaintenance := .yes}
private def enhanced : EnhancedParentalReview := ⟨assessed.context,.no,.no,some (funds 155000)⟩
private def otherRelative : EnhancedParentalReview := {enhanced with otherRelativeLegallyObligatedForThisPortion := .yes}
private def canUseCapital : EnhancedParentalReview := {enhanced with maintenanceOfThisChildCanBeProvidedFromItsPrincipal := .yes}
private def pendingRelative : EnhancedParentalReview := {enhanced with otherRelativeLegallyObligatedForThisPortion := .unknown}
private def openTest (g : Guard) : Bool := !g.established && !g.established false
private def disputed (g : Guard) : Bool := g.gaps.any (·.evidence == .disputed)

set_option maxRecDepth 45000
set_option maxHeartbeats 250000000

theorem only_lineal_kinship_carries_the_1601_relationship_in_either_direction :
    (lineage.lineal assessed).established ∧ lineage.direction assessed = some .debtorIsAncestor ∧
    (childPayor.lineal assessed).established ∧ childPayor.direction assessed = some .debtorIsDescendant ∧
    (collateral.lineal assessed).established false ∧ openTest (unknownKinship.lineal assessed) ∧
    disputed (conflictingKinship.lineal assessed) ∧ grandmother.degree assessed = some 2 ∧
    (grandmother.parentDebtor assessed minorSource).established false :=
  by decide

theorem a_minors_protected_principal_does_not_count_against_genuine_child_need_from_a_parent :
    (valuablePrincipal.ordinary assessed).established false ∧ (valuablePrincipal.protectedMinor lineage assessed).established ∧
    valuablePrincipal.shortfall lineage assessed = some 70000 ∧
    (adultCapital.needy lineage assessed).established false ∧ adultCapital.shortfall lineage assessed = some 0 ∧
    (valuablePrincipal.needy grandmother assessed).established false ∧
    (qualitativeNeed.needy lineage assessed).established ∧ qualitativeNeed.shortfall lineage assessed = none ∧
    disputed (competingInfo.protectedMinor lineage assessed) ∧
    (incomeAlreadySufficient.needy lineage assessed).established false ∧
    incomeAlreadySufficient.shortfall lineage assessed = some 0 ∧
    disputed (falseDeficitAssertion.needy lineage assessed) ∧ falseDeficitAssertion.shortfall lineage assessed = none :=
  by decide

theorem ordinary_capacity_keeps_a_legal_reserve_and_calculates_only_the_payable_portion :
    ordinaryCapacity.ordinaryPayable minorNeed lineage assessed = some 40000 ∧
    (ordinaryCapacity.insufficient minorNeed lineage assessed).established ∧
    notCapableAtAll.ordinaryPayable minorNeed lineage assessed = some 0 ∧
    (fullyCapable.insufficient minorNeed lineage assessed).established false ∧
    fullyCapable.ordinaryPayable minorNeed lineage assessed = some 70000 ∧
    disputed (conflictingCapacity.insufficient minorNeed lineage assessed) :=
  by decide

theorem the_enhanced_parental_duty_uses_actual_qualification_and_both_independent_exceptions :
    (enhanced.owesEqualUse ordinaryCapacity minorNeed lineage assessed).established ∧
    enhanced.pool ordinaryCapacity minorNeed lineage assessed = some 155000 ∧
    (enhanced.owesEqualUse ordinaryCapacity adultNeed lineage assessed).established ∧
    (enhanced.owesEqualUse ordinaryCapacity {adultNeed with age := some age21} lineage assessed).established false ∧
    (enhanced.owesEqualUse ordinaryCapacity {adultNeed with age := some {adult with attendingGeneralSchoolEducation := .no}} lineage assessed).established false ∧
    (otherRelative.owesEqualUse ordinaryCapacity minorNeed lineage assessed).established false ∧
    (canUseCapital.owesEqualUse ordinaryCapacity valuablePrincipal lineage assessed).established false ∧
    (valuablePrincipal.needy lineage assessed).established ∧
    openTest (pendingRelative.owesEqualUse ordinaryCapacity minorNeed lineage assessed) :=
  by decide

private def demo (name story : String) (results : List (Branch String)) : PackageCase :=
  ⟨"VERWANDTENUNTERHALT-" ++ name,story,results,some 500,[],[]⟩

def cases : List PackageCase := [
  demo "GERADE-LINIE-UND-FRAGLICHE-ZUORDNUNG"
    "Ein rechtlich nachgewiesener geradliniger Abstammungsweg trägt die Unterhaltsbeziehung in beide Richtungen. Geschwister sind Seitenverwandte. Ein unbekannter oder gleichzeitig positiv und negativ festgestellter geradliniger Weg bleibt eigenständig sichtbar."
    ([lineage,childPayor,collateral,unknownKinship,conflictingKinship,grandmother].flatMap
      (fun relations => rules relations minorNeed ordinaryCapacity enhanced assessed)),
  demo "MINDERJAEHRIGER-BEDARF-OHNE-VERBRAUCH-DES-STAMMS"
    "Der Bedarf von 100.000 Cent wird aus Arbeit und Vermögenserträgen nur zu 30.000 Cent gedeckt. Ein Kind behält im Verhältnis zu seinen Eltern den sonst verwertbaren Vermögensstamm bei dieser Bedürftigkeitsprüfung. Die gesteigerte Haftung der Eltern kann durch ausreichenden Vermögensstamm trotzdem ausgeschlossen sein."
    ([minorNeed,valuablePrincipal,adultCapital,qualitativeNeed,competingInfo,incomeAlreadySufficient,falseDeficitAssertion].flatMap
      (fun need => rules lineage need ordinaryCapacity canUseCapital assessed)),
  demo "ZAHLBETRAG-AUS-EIGENBEDARF-UND-VERPFLICHTUNGEN"
    "160.000 Cent verfügbare Mittel abzüglich 100.000 Cent angemessenen eigenen Unterhalts und 20.000 Cent sonstiger Verpflichtungen lassen 40.000 Cent gewöhnliche Leistungsfähigkeit. Volle Leistungsfähigkeit, Nullbetrag und widersprechende Beurteilung werden getrennt behandelt."
    ([ordinaryCapacity,fullyCapable,notCapableAtAll,conflictingCapacity].flatMap
      (fun means => rules lineage minorNeed means enhanced assessed)),
  demo "GESTEIGERTE-PFLICHT-POSITIVE-UND-NEGATIVE-AUSNAHMEN"
    "Minderjähriges Kind und geeignetes 19-jähriges unverheiratetes Schulkind können die gesteigerte Pflicht auslösen. Bei 21 Jahren, fehlender allgemeiner Schulausbildung, anderem Pflichtigen, genügend eigenem Vermögensstamm oder offener anderweitiger Unterhaltspflicht ergeben sich eigenständige Befunde."
    (rules lineage adultNeed ordinaryCapacity enhanced assessed ++
      rules lineage {adultNeed with age := some age21} ordinaryCapacity enhanced assessed ++
      rules lineage {adultNeed with age := some {adult with attendingGeneralSchoolEducation := .no}} ordinaryCapacity enhanced assessed ++
      [enhanced,otherRelative,pendingRelative].flatMap (fun item => rules lineage minorNeed ordinaryCapacity item assessed) ++
      rules lineage valuablePrincipal ordinaryCapacity canUseCapital assessed)]

def package : Package := ⟨"relative-support","Unterhaltsgrund, Bedürftigkeit und Leistungsfähigkeit nach §§ 1601–1603 BGB",cases⟩

end GermanLegalLean.BGB.RelativeSupportCases
