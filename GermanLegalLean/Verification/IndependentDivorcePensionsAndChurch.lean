import GermanLegalLean.Statutes.BGB.DivorcePensionsAndChurch

namespace GermanLegalLean.Verification.IndependentDivorcePensionsAndChurch

open GermanLegalLean.BGB

open MarriageImpediments (Key)

private def family : Key := ⟨"Ehe HW19", "Geschiedene Eheperson Beate Arndt", "Geschiedene Eheperson Tobias Umland"⟩
private def caseRecord : DivorceRequirements.Case := ⟨family,"Scheidungssache D71","Zuständiges Familiengericht",190,700,.unknown,.yes⟩
private def petition : DivorceRequirements.Petition := ⟨family,caseRecord.proceeding,"Antrag A38",family.first,.known 330,.yes,.yes⟩
private def ruling : DivorceRequirements.Decision := ⟨family,caseRecord.proceeding,caseRecord.familyCourt,petition.petition,
  "Scheidungsbeschluss GD7",.known 425,.known 470,.yes,.unknown,.unknown⟩


open DivorcePensionsAndChurch
open Std.Internal (mkRat)

private def ambiguous (g : Guard) : Bool := !g.established && !g.established false
private def r : PensionsContext := ⟨caseRecord,petition,ruling⟩
private def firstKey : PensionKey := ⟨family,caseRecord.proceeding,family.first,family.second,"Nachweisbar seit dem Berufsstart erworbenes Anrecht R9"⟩
private def secondKey := {firstKey with holder := family.second, otherSpouse := family.first, right := "Ein anderes real erfasstes Anrecht Z33"}
private def domestic : Right :=
  ⟨firstKey,.statutoryPension,.domestic "Genau bezeichnete Trägerin TG16",.temporalConditionOpen .minimumInsuredPeriod .yes,.pension,.yes,.yes⟩
private def foreign := {domestic with provider := .foreign "Système de retraite R18" "Konkret beteiligter ausländischer Rechtsraum"}
private def uncertainInstitution := {domestic with provider := .unknown}
private def p : PensionPeriod := ⟨firstKey,petition.petition,.known 352,180,336,.yes,.yes,.yes,.unknown⟩
private def longPeriod := {p with atMostThreeYearsAccordingToLaw := .no}
private def motion : Request := ⟨firstKey.requestKey,"Tatsächlich rechtzeitig gestellter Antrag auf Versorgungsausgleich V49",family.second,.known 375,.yes⟩
private def sourced : RequestRecord := ⟨firstKey.requestKey,[motion],.yes⟩
private def absent : RequestRecord := ⟨firstKey.requestKey,[],.yes⟩
private def noException : OrdinaryDivision := ⟨firstKey,.no,.no,.no⟩
private def v : MaritalValue := ⟨firstKey,⟨petition.petition,352,180,336⟩,mkRat 57 4,"dieselben konkret belegten Versorgungspunkte",.yes⟩
private def division : Assessment := ⟨domestic,p,sourced,noException,some v⟩
private def fromAbroad := {division with right := foreign}

theorem the_foreign_right_can_be_in_scope_without_immediate_division_and_the_domestic_half_is_exact :
    domestic.eligible.established ∧ (division.referred r).established ∧ (division.regularlyAtDivorce r).established ∧
    division.regularHalf r = some (mkRat 57 8) ∧ (fromAbroad.referred r).established ∧
    (fromAbroad.regularlyAtDivorce r).established false ∧ (fromAbroad.deferred r).established ∧ fromAbroad.regularHalf r = none ∧
    ({division with right.payment := .capitalOccupational}.referred r).established ∧
    ({division with right.payment := .capitalOther}.referred r).established false :=
  by decide

private def anotherPension : Right := {domestic with key := secondKey}
private def secondPeriod := {p with key := secondKey}
private def notNormallyDivided := {noException with lackOfAdjustmentMaturityForOtherSection19Ground := .yes}
private def absentKnownTime := {p with petitionProperlyServed := .known 310}
private def secondAttempt := {division with period := secondPeriod, right := anotherPension, value := none}

private def conflictMotion := {motion with effectiveForThisDivorceAndPensionEqualization := .no}
private def separatelyRecordedMotion := {motion with record := "Unabhängiger zweiter bestätigter Antrag Q3", applicant := family.first}
private def contested : RequestRecord := {sourced with requests := [motion,conflictMotion]}
private def independentlySourced : RequestRecord := {contested with requests := contested.requests ++ [separatelyRecordedMotion]}
private def wrongMonth := {division with value := some {v with period.calendarEnd := 337}}
private def unidentified := {division with right := uncertainInstitution}

theorem the_divorce_request_applies_to_two_rights_without_merging_trust_or_valuation_scope :
    (p.qualifies domestic r sourced).established ∧ (p.qualifies domestic r absent).established false ∧
    (longPeriod.qualifies domestic r absent).established ∧ anotherPension.eligible.established ∧
    (secondAttempt.referred r).established ∧ (unidentified.referred r).established ∧
    ambiguous (unidentified.regularlyAtDivorce r) ∧ unidentified.regularHalf r = none ∧
    ambiguous (p.qualifies domestic r contested) ∧ (p.qualifies domestic r independentlySourced).established ∧
    (wrongMonth.regularlyAtDivorce r).established ∧ wrongMonth.regularHalf r = none ∧
    ambiguous (absentKnownTime.related domestic r) ∧
    (notNormallyDivided.available domestic).established false := by decide

private def church : EcclesiasticalDuty := ⟨family,"Konkrete Maßnahme des zivilrechtlichen Scheidungsabschnitts P08",.pensionEqualization,495,
  "Geprüfte religiöse Gemeinschaft im Beispieldossier", "Eigenständig qualifizierte kirchliche Eheverpflichtung W12",.yes,.yes⟩

theorem ecclesiastical_obligation_and_civil_section_scope_both_need_their_own_evidence :
    (church.unaffectedBy caseRecord).established ∧
    ({church with civilIssue := .outsideThisSection}.unaffectedBy caseRecord).established false ∧
    ({church with obligationExistsForThisMarriageUnderEcclesiasticalRules := .no}.unaffectedBy caseRecord).established false ∧
    ambiguous ({church with obligationExistsForThisMarriageUnderEcclesiasticalRules := .unknown}.unaffectedBy caseRecord) ∧
    ambiguous ({church with marriage.marriage := "Nicht die betrachtete Ehe"}.unaffectedBy caseRecord) := by decide

#print axioms the_foreign_right_can_be_in_scope_without_immediate_division_and_the_domestic_half_is_exact
#print axioms the_divorce_request_applies_to_two_rights_without_merging_trust_or_valuation_scope
#print axioms ecclesiastical_obligation_and_civil_section_scope_both_need_their_own_evidence

end GermanLegalLean.Verification.IndependentDivorcePensionsAndChurch
