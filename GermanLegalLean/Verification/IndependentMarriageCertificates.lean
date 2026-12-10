import GermanLegalLean.Statutes.BGB.MarriageEligibilityCertificates

namespace GermanLegalLean.BGB.IndependentMarriageCertificates

open Std.Time
open Deadlines (Date)
open MarriageImpediments (Case Key)
open MarriageEligibilityCertificates

set_option maxHeartbeats 14000000
set_option maxRecDepth 12000

private def d (y : Year.Offset) (m : Month.Ordinal) (n : Day.Ordinal) : Date :=
  PlainDate.ofYearMonthDayClip y m n

private def concerning : Case := ⟨⟨"Eheschließung E-63","Nesrin","Leon"⟩,130,500,.yes,.yes⟩
private def openQuestion (g : Guard) : Bool := !g.established && !g.established false
private def review : Review :=
  ⟨concerning,concerning.key.first,d 2029 2 28,.yes,.yes,.no,.no⟩

private def doc (issuer : DocumentIssuer) : Certificate :=
  ⟨concerning.key,review.person,"Ehefähigkeitszeugnis Z31","Heimatstaat H",.yes,issuer,.yes,
    d 2028 8 31,.yes,.yes,.noShorterDuration .yes⟩
private def domesticDoc := doc (.internalAuthority .yes)
private def application (s : ResidenceStatus) : WaiverFile :=
  ⟨concerning.key,review.person,"Standesamt West","OLG-Bezirk Nord","OLG-Bezirk Nord","Präsident Döll",.yes,.yes,s⟩
private def waiver : WaiverDecision :=
  ⟨application (.citizen "Heimatstaat H" .no .no),"Entscheidung B7",d 2028 8 31,.yes,.yes⟩

theorem certificate_rule_follows_foreign_law_for_this_party_and_preserves_statutory_exceptions :
    let planned := {review with marriage := {concerning with asOf := 112}}
    let fallback := {planned with germanLawAppliesUnderEgbgbArticle13Section2ToThisRequirement := .yes}
    let renewal := {planned with exemptForRenewalUnderSection1305 := .yes}
    let otherwise := {planned with foreignLawGovernsMarriageRequirementsForThisPerson := .no}
    planned.requirement.established &&
    fallback.requirement.established false &&
    renewal.requirement.established false &&
    otherwise.requirement.established false &&
    openQuestion ({planned with germanLawAppliesUnderEgbgbArticle13Section2ToThisRequirement := .disputed}.requirement) &&
    ({planned with person := "Dritte Person"}.requirement).established false :=
  by decide

theorem the_three_certificate_paths_require_the_particular_document_and_its_substance :
    let consularDocument := doc (.europeanPublicDocument .yes)
    let treatyDocument := doc (.treatyAuthority .yes)
    (domesticDoc.present review).established &&
    (consularDocument.present review).established &&
    (treatyDocument.present review).established &&
    ((doc (.europeanPublicDocument .no)).present review).established false &&
    ((doc (.treatyAuthority .no)).present review).established false &&
    (({consularDocument with attestsNoImpedimentForThisMarriage := .no}).present review).established false &&
    (({treatyDocument with who := concerning.key.second}).present review).established false &&
    (({domesticDoc with presentByWedding := .no}).present review).established false :=
  by decide

theorem certificate_date_limits_distinguish_issue_a_shorter_duration_and_the_ordinary_six_months :
    let expired := {review with weddingDate := d 2029 3 1}
    let future := {review with weddingDate := d 2028 8 30}
    let shorter := {domesticDoc with shorterDuration := .writtenBoundary (d 2029 2 20) .yes}
    let longer := {domesticDoc with shorterDuration := .writtenBoundary (d 2029 3 20) .yes}
    (domesticDoc.stillInForce review).established &&
    (domesticDoc.stillInForce expired).established false &&
    (domesticDoc.stillInForce future).established false &&
    (shorter.stillInForce {review with weddingDate := d 2029 2 19}).established &&
    (shorter.stillInForce {review with weddingDate := d 2029 2 20}).established false &&
    (longer.stillInForce expired).established false &&
    openQuestion (({domesticDoc with issueDateEstablished := .unknown}).stillInForce expired) :=
  by decide

theorem waiver_is_by_the_president_for_the_registered_district_on_a_regular_or_exceptional_ground :
    let extraordinary := {waiver with application := application (.citizen "Heimatstaat H" .yes .yes)}
    let noException := {waiver with application := application (.citizen "Heimatstaat H" .yes .no)}
    let stateless := {waiver with application := application (.stateless .yes)}
    let locallyResident := {waiver with application := application (.stateless .no)}
    let foreignDistrict := {waiver with application.appellateDistrict := "OLG Süd"}
    (waiver.inForce review).established &&
    (extraordinary.inForce review).established &&
    (stateless.inForce review).established &&
    (noException.inForce review).established false &&
    (locallyResident.inForce review).established false &&
    (foreignDistrict.inForce review).established false &&
    (({waiver with effectiveForThisWedding := .no}).inForce review).established false &&
    (waiver.inForce {review with weddingDate := d 2029 3 1}).established false :=
  by decide

#print axioms certificate_rule_follows_foreign_law_for_this_party_and_preserves_statutory_exceptions
#print axioms the_three_certificate_paths_require_the_particular_document_and_its_substance
#print axioms certificate_date_limits_distinguish_issue_a_shorter_duration_and_the_ordinary_six_months
#print axioms waiver_is_by_the_president_for_the_registered_district_on_a_regular_or_exceptional_ground

end GermanLegalLean.BGB.IndependentMarriageCertificates
