import GermanLegalLean.Statutes.BGB.AccruedGainsAtTermination

namespace GermanLegalLean.BGB.AccruedGainsAtTerminationCases

open FamilySupport MaritalPropertyAdministration AccruedGainsAtTermination
open MarriageImpediments (Key)
open Std.Internal (mkRat)

private def spouses : Key := ⟨"Ehe E84","Jana Hass","Mert Kayser"⟩
private def couple : Couple := ⟨spouses,120,260,.yes,.yes,.no⟩
private def regime : Regime := ⟨couple,100,120,.noEffectiveDifferentAgreement .yes⟩
private def endRegime : EndOfRegime := ⟨spouses,"Ende Z15",.known 160,.yes⟩
private def probate : IntestateSuccession.Context :=
  ⟨"Nachlassprüfung R1","Erbfall der Ehe E84",spouses.first,"Nachlass N22",160,260,.yes,.yes,.yes⟩
private def death : DeathContext := ⟨regime,endRegime,probate,spouses.first,spouses.second,.yes,.yes⟩

private def living (person : String) : IntestateSuccession.Person := ⟨person,{atFall := .living}⟩
private def deceased (person : String) : IntestateSuccession.Person := ⟨person,{atFall := .predeceased}⟩
private def stem (name : String) (children : List IntestateSuccession.Tree := []) : IntestateSuccession.Tree :=
  .line name .yes .yes children

private def surviving : IntestateSuccession.Spouse :=
  {id := spouses.second,existingMarriageAtFall := .yes,divorceRequirements := .no,decedentEntitledToAnnulment := .no,
    separationOfProperty := .no}

private def absentFamily : IntestateSuccession.Family := {
  people := [living spouses.second],
  legalRelationshipsReviewed := .yes,
  descendants := {rootsClosed := .yes},
  parents := {noEligibleSecondOrder := .yes},
  grandparents := {noEligibleThirdOrder := .yes,noLivingGrandparent := .yes}
}

private def withChild : IntestateSuccession.Family :=
  {absentFamily with
    people := [living spouses.second,living "Sara"],
    descendants := ⟨[stem "Sara"],.yes⟩}

private def withParent : IntestateSuccession.Family :=
  {absentFamily with
    people := [living spouses.second,living "Wilhelm",deceased "Maria"],
    parents := {pair := some (stem "Wilhelm",stem "Maria"),legalParentRolesComplete := .yes}}

private def mixedGrandparentFamily : IntestateSuccession.Family :=
  {absentFamily with
    people := [living spouses.second,living "Alma",deceased "Berna",deceased "Clemens",deceased "Dora",
      living "Ulla",living "Vera",living "Willi"],
    grandparents := {
      pairs := some ((stem "Alma",stem "Berna" [stem "Ulla"]),(stem "Clemens" [stem "Vera"],stem "Dora" [stem "Willi"])),
      legalPairRolesComplete := .yes}}

private def heirReview (family : IntestateSuccession.Family) : LegalShareReview :=
  ⟨{context := probate,family,spouse := some surviving,spouseHistoryClosed := .yes},
    spouses,probate.estate,.yes,.no⟩

private def childCase := heirReview withChild
private def parentCase := heirReview withParent
private def soleCase := heirReview absentFamily
private def mixedCase := heirReview mixedGrandparentFamily

private def secondOrderAdoptionFamily : IntestateSuccession.Family := {absentFamily with
  people := [living spouses.second,deceased "Sebastian",deceased "Marlene",living "Ruben"],
  parents := {pair := some (stem "Sebastian" [stem "Ruben"],stem "Marlene"),legalParentRolesComplete := .yes}}

private def excludedSecondOrder : LegalShareReview := {heirReview secondOrderAdoptionFamily with
  caseData.adoptions := [⟨"Ruben",spouses.first,[],.yes,.yes⟩]}

private def neither : NoInheritanceAndNoLegacy := ⟨spouses,probate.estate,spouses.second,.no,.no⟩
private def renounced : RenunciationReview :=
  ⟨spouses,probate.estate,spouses.second,.known 179,.yes,.absent .yes⟩
private def waiver : WaiverAgreement :=
  ⟨spouses,"Notarieller Pflichtteilsverzicht P11",spouses.second,spouses.first,.compulsoryShare,.known 110,.yes⟩

private def training : EducationSupport :=
  ⟨spouses,probate.estate,"Sara","Geprüfter Teil der Ausbildungskosten",.yes,.yes,.yes,.yes,.yes⟩

private def anotherChild := {withChild with
  people := withChild.people ++ [deceased "Moritz"],
  descendants.roots := withChild.descendants.roots ++ [stem "Moritz"]}
private def contradictedEligibility := {training with recipient := "Moritz"}

private def conceivedChild : IntestateSuccession.Family := {absentFamily with
  people := [living spouses.second,⟨"Sara",⟨.notYetBorn,some 150,.yes,some 185,.yes⟩⟩],
  descendants := ⟨[stem "Sara"],.yes⟩}

private def contractEnds : OtherTermination := ⟨endRegime,.yes⟩
private def openGuard (g : Guard) : Bool := !g.established && !g.established false

set_option maxRecDepth 18000
set_option maxHeartbeats 19000000

theorem statutory_inheritance_adjustment_is_by_a_quarter_in_ordinary_coheir_cases :
    childCase.finalQuota death = some (mkRat 1 2) ∧
    parentCase.finalQuota death = some (mkRat 3 4) ∧
    (childCase.increasedByAdditionalQuarter death).established ∧
    (parentCase.increasedByAdditionalQuarter death).established ∧
    {childCase with actualGainsRealized := .yes}.finalQuota death = childCase.finalQuota death ∧
    {parentCase with actualGainsRealized := .unknown}.finalQuota death = parentCase.finalQuota death ∧
    childCase.finalQuota {death with endWasByDeathOfThisSpouse := .no} = none := by decide

theorem sole_spouse_and_mixed_grandparent_succession_have_different_quota_treatment :
    soleCase.finalQuota death = some 1 ∧
    (soleCase.increasedByAdditionalQuarter death).established false ∧
    mixedCase.baseQuota death = some (mkRat 7 8) ∧
    (mixedCase.statutoryRoute death quarterSource).established ∧
    openGuard (mixedCase.increasedByAdditionalQuarter death) ∧
    mixedCase.finalQuota death = none := by decide

theorem an_unrelated_estate_or_contradictory_property_regime_cannot_raise_the_share :
    let disputed := {childCase with caseData.spouse := some {surviving with separationOfProperty := .yes}}
    let g := disputed.statutoryRoute death quarterSource
    {childCase with caseData.context.estate := "anderer Nachlass"}.finalQuota death = none ∧
    disputed.finalQuota death = none ∧ openGuard g ∧ g.premises.any (·.evidence == .disputed) := by decide

theorem an_adoption_exclusion_inside_a_selected_stem_prevents_the_unresolved_quota :
    (heirReview secondOrderAdoptionFamily).finalQuota death = some (mkRat 3 4) ∧
    excludedSecondOrder.baseQuota death = none ∧
    excludedSecondOrder.finalQuota death = none ∧
    openGuard (excludedSecondOrder.increasedByAdditionalQuarter death) := by decide

theorem surviving_spouse_needs_neither_inheritance_nor_legacy_for_the_small_route :
    (neither.monetaryRoute death).established ∧
    ({neither with heir := .yes}.monetaryRoute death).established false ∧
    ({neither with legacy := .yes}.monetaryRoute death).established false ∧
    openGuard ({neither with legacy := .unknown}.monetaryRoute death) ∧
    (neither.compulsoryRule death (.survivingSpouse .yes)).supported ∧
    (neither.compulsoryRule death (.other "Lea" .yes)).supported ∧
    (neither.compulsoryRule death (.other "Lea" .no)).guard.established false := by decide

theorem renunciation_does_not_override_contractual_waiver_and_temporal_scope :
    (renounced.compulsoryRoute death neither).established ∧
    ({renounced with renunciation := .known 155}.compulsoryRoute death neither).established false ∧
    ({renounced with waiver := .established waiver .yes}.compulsoryRoute death neither).established false ∧
    ({renounced with waiver := .established {waiver with kind := .statutoryInheritance} .yes}.compulsoryRoute death
      neither).established false ∧
    openGuard ({renounced with waiver := .unknown}.compulsoryRoute death neither) := by decide

theorem renunciation_cannot_add_an_equalization_path_if_the_same_estate_still_gives_a_legacy :
    (renounced.compulsoryRoute death neither).established ∧
    (renounced.compulsoryRoute death {neither with legacy := .yes}).established false ∧
    (renounced.compulsoryRoute death {neither with heir := .yes}).established false ∧
    openGuard (renounced.compulsoryRoute death {neither with legacy := .unknown}) := by decide

theorem appropriate_education_from_the_additional_quarter_requires_the_right_descendant_and_extent :
    (training.owed death childCase).established ∧
    ({training with descendantFromOutsideThisMarriage := .no}.owed death childCase).established false ∧
    ({training with recipientNeedsMeansInThisExtent := .no}.owed death childCase).established false ∧
    ({training with costsWithinTheAdditionalQuarterStillAvailable := .no}.owed death childCase).established false ∧
    (training.owed death soleCase).established false := by decide

theorem education_requires_compatible_inheritance_capacity_at_the_same_death :
    let disputed := contradictedEligibility.owed death (heirReview anotherChild)
    (heirReview anotherChild).finalQuota death = some (mkRat 1 2) ∧
    (training.owed death (heirReview anotherChild)).established ∧
    openGuard disputed ∧ disputed.gaps.any (·.evidence == .disputed) ∧
    (training.owed death (heirReview conceivedChild)).established := by decide

theorem termination_other_than_death_activates_the_separate_equalization_path :
    (contractEnds.equalization regime).established ∧
    ({contractEnds with endedForReasonOtherThanDeath := .no}.equalization regime).established false ∧
    ({contractEnds with endOfRegime.ended := .known 261}.equalization regime).established false := by decide

private def demo (id description : String) (rows : List (Branch String)) (extra : List Premise := []) : PackageCase :=
  ⟨"GA-" ++ id,description,rows,some couple.asOf,extra,[]⟩

def cases : List PackageCase := [
  demo "QUARTER-INCREASE-WITH-DESCENDANT" "Der überlebende Ehegatte erbt neben einem Abkömmling der ersten Ordnung. Die gesetzliche Quote erhöht sich ohne tatsächlichen Zugewinn von einem Viertel auf die Hälfte."
    (childCase.rules death) [⟨"Für diesen Fall ist kein tatsächlicher Zugewinn belegt",.yes,.casePremise,[gainIndependenceSource]⟩],
  demo "QUARTER-INCREASE-WITH-SECOND-ORDER" "Neben dem Ehegatten erbt ein Elternteil. Die Ausgangsquote beträgt die Hälfte."
    (parentCase.rules death),
  demo "SOLE-SPOUSE-RECEIVES-WHOLE-ESTATE" "Der Ehegatte ist gesetzlicher Alleinerbe. Er erhält die vollständige Erbschaft."
    (soleCase.rules death),
  demo "MIXED-GRANDPARENT-QUOTA-OPEN" "Ein Großelternteil lebt, Abkömmlinge der übrigen drei Großeltern sind erbberechtigt. Die gesetzliche Ausgangsquote ist ermittelt. Ihre Kombination mit § 1371 bleibt gesondert zu prüfen."
    (mixedCase.rules death),
  demo "ZWEITORDNUNG-ADOPTIONSAUSSCHLUSS-OFFEN" "Der gewählte Stamm in der zweiten Ordnung führt eine Person auf, für die ein gesetzlicher Adoptionsausschluss festgestellt ist. Die Gesamtquote hängt von der bereinigten Stammzuordnung ab."
    (excludedSecondOrder.rules death),
  demo "INCONSISTENT-MATRIMONIAL-REGIME" "Im Erbfolgemodul ist Gütertrennung angegeben. Für denselben Erbfall ist Zugewinngemeinschaft als maßgeblicher Güterstand festgestellt."
    ({childCase with caseData.spouse := some {surviving with separationOfProperty := .yes}}.rules death),
  demo "VORHANDENES-VERMAECHTNIS" "Der Ehegatte erbt nicht. Ihm steht aber ein Vermächtnis zu."
    [{neither with legacy := .yes}.rule death],
  demo "GELDAUSGLEICH-UND-NICHT-ERHOEHTE-PFLICHTTEILSGRUNDLAGE" "Der Ehegatte hat weder Erbenstellung noch Vermächtnis. Die entsprechende Pflichtteilsgrundlage wird für zwei Personen geprüft."
    [neither.rule death,neither.compulsoryRule death (.survivingSpouse .yes),neither.compulsoryRule death (.other "Lea" .yes)],
  demo "AUSSCHLAGUNG-OHNE-VERZICHT" "Der überlebende Ehegatte schlägt frist- und formwirksam aus. Ein vertraglicher Verzicht ist ausgeschlossen."
    (renounced.rules death neither),
  demo "AUSSCHLAGUNG-MIT-VERZICHT" "Es liegt ein früherer wirksamer Pflichtteilsverzicht für diesen Erbfall vor."
    ({renounced with waiver := .established waiver .yes}.rules death neither),
  demo "AUSSCHLAGUNG-MIT-VERBLEIBENDEM-VERMAECHTNIS" "Trotz wirksamer Ausschlagung steht dem Überlebenden weiterhin ein Vermächtnis aus demselben Nachlass zu."
    (renounced.rules death {neither with legacy := .yes}),
  demo "AUSBILDUNGSAUFWAND-AUS-ZUSAETZLICHEM-VIERTEL" "Die erbberechtigte Abkömmlingin stammt aus einer anderen Beziehung des Verstorbenen und benötigt Mittel für eine angemessene Ausbildung."
    [training.rule death childCase],
  demo "AUSBILDUNGSAUFWAND-AUS-DIESER-EHE" "Der konkret bezeichnete Abkömmling stammt aus der durch den Tod aufgelösten Ehe."
    [{training with descendantFromOutsideThisMarriage := .no}.rule death childCase],
  demo "AUSBILDUNGSANSPRUCH-BEI-WIDERSPRUCH-ZUR-ERBFAEHIGKEIT" "Für einen Abkömmling wird trotz Belegs seines Todes vor dem Erbfall Erbberechtigung behauptet. Die Quote der anderen Erben ist unabhängig berechnet."
    [contradictedEligibility.rule death (heirReview anotherChild)],
  demo "AUSBILDUNGSANSPRUCH-ERBFAEHIGKEIT-DURCH-GEBURTSFIKTION" "Der zum Erbfall bereits gezeugte Abkömmling wird später lebend geboren. Die Erbfähigkeit folgt aus § 1923 Absatz 2."
    [training.rule death (heirReview conceivedChild)],
  demo "BEENDIGUNG-OHNE-TOD" "Der gesetzliche Güterstand ist zu Lebzeiten durch einen wirksamen Ehevertrag beendet worden."
    [contractEnds.rule regime],
  demo "BEENDIGUNG-DURCH-TOD" "Die Beendigung beruht auf dem Tod eines Ehegatten. Der Anwendungsbereich des § 1372 ist widerlegt."
    [{contractEnds with endedForReasonOtherThanDeath := .no}.rule regime]]

def package : Package :=
  ⟨"accrued-gains-at-termination","Zugewinnausgleich beim Tod und in anderen Beendigungsfällen (§§ 1371–1372 BGB)",cases⟩

end GermanLegalLean.BGB.AccruedGainsAtTerminationCases
