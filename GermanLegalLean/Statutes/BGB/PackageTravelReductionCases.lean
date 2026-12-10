import GermanLegalLean.Statutes.BGB.PackageTravelReduction
import GermanLegalLean.Statutes.BGB.PackageTravelCureCases
import GermanLegalLean.Statutes.BGB.PackageTravelChangeOffersCases

namespace GermanLegalLean.BGB.PackageTravelReductionCases

open Std.Internal (mkRat)
open PackageTravelContracts (caseFor finding)
open PackageTravelContractCases (tick rider openIssue)
open PackageTravelUnilateralChangesCases (day expedition booking schedule)
open PackageTravelDefectsCases (hotelDue)
open PackageTravelCureCases (problem lesser alternateOffer replacements)
open PackageTravelDefectNotification (DefectRef)
open PackageTravelChangeOffersCases (withReplacement replacementAccepted comparison alternative)
open PackageTravelReduction

def defectPeriod : AffectedPeriod := ⟨rider.id,"Mangelphase während des ersten Unterkunftstags",problem,
  .found (tick hotelDue),.found (tick (36 * day)),.found (tick (hotelDue + 500)),.yes⟩

def values : ValueComparison := {
  contract := rider.id
  scope := defectPeriod.id
  originalConclusionEvent := rider.concluded.name
  originalConclusionTime := .found rider.concluded.atTime
  agreedPriceForThisScopeCents := .found 10000
  withoutDefectValue := .found 30000
  actualValue := .found 20000
  comparedAtOriginalConclusionAndForSameScope := .yes
  pricePreciselyAllocatedToThisScopeAndDuration := .yes
  valuation := .directlyDetermined .yes}

def estimates : ValueComparison := {values with valuation := .estimated .yes .yes}
def assessedNotice : NoticeReview := ⟨defectPeriod.id,DefectRef.ofCase booking problem,defectPeriod.begins,defectPeriod.exclusiveEnd,.no⟩
def excessiveValues : ValueComparison := {values with agreedPriceForThisScopeCents := .found 70000}
def foreignServiceReview : NoticeReview := {assessedNotice with defect.service := "Andere Leistung beim gleichen Reisevertrag"}
def payment : PaymentReview := ⟨rider.id,defectPeriod.id,.found 8700,.yes⟩
def dedicatedBenefit : ActualUses := ⟨rider.id,defectPeriod.id,"Belegte Nutzung aus dem Mehrbetrag",.yes⟩
def missed : MissedUses := ⟨rider.id,defectPeriod.id,"Nicht gezogene Nutzung aus dem Mehrbetrag",.yes,.yes,
  .properManagement .yes,.found 150⟩

def valuesForAgreedChange : ValueComparison := {values with
  scope := comparison.proposal
  offeredReplacementValued := some alternative.packageId}
def valuesForCureOffer : ValueComparison := {values with scope := alternateOffer.declaration.issued.name}

set_option maxRecDepth 4096
set_option maxHeartbeats 46000000

theorem the_defect_period_and_values_at_formation_determine_the_exact_reduced_price :
    (defectPeriod.established booking expedition).established ∧
    (defectPeriod.priceReduced values booking expedition).established ∧
    values.exactAdjustedCents defectPeriod.id booking expedition = some (mkRat 20000 3) ∧
    (defectPeriod.priceReduced {values with actualValue := .found 30000} booking expedition).established false ∧
    ({values with actualValue := .found 32000}.exactAdjustedCents defectPeriod.id booking expedition) = some (cents 10000) ∧
    openIssue (defectPeriod.priceReduced {values with actualValue := .unknown} booking expedition) ∧
    openIssue (defectPeriod.priceReduced {values with originalConclusionTime := .found (tick 240)} booking expedition) ∧
    ({defectPeriod with exclusiveEnd := .found (tick hotelDue)}.established booking expedition).established false :=
  by decide

theorem a_necessary_legally_assessed_estimate_can_supply_the_same_valuation :
    (defectPeriod.priceReduced estimates booking expedition).established ∧
    estimates.exactAdjustedCents defectPeriod.id booking expedition = some (mkRat 20000 3) ∧
    openIssue (defectPeriod.priceReduced {estimates with valuation := .estimated .yes .unknown} booking expedition) ∧
    (defectPeriod.priceReduced {estimates with valuation := .estimated .no .yes} booking expedition).established false := by decide

theorem valuation_cannot_be_based_on_a_portion_exceeding_the_confirmed_total :
    booking.priceValue = some 58000 ∧
    (defectPeriod.established booking expedition).established ∧
    (excessiveValues.verified defectPeriod.id booking expedition).gaps.any (·.evidence == .disputed) ∧
    excessiveValues.exactAdjustedCents defectPeriod.id booking expedition = none ∧
    payment.refund defectPeriod excessiveValues assessedNotice booking expedition = none := by decide

theorem an_unsatisfied_notice_condition_can_bar_invocation_without_changing_the_value_comparison :
    (defectPeriod.priceReduced values booking expedition).established ∧
    (defectPeriod.usableReduction values assessedNotice booking expedition).established ∧
    (defectPeriod.usableReduction values {assessedNotice with rightsExcludedUnder651oForThisExtent := .yes}
      booking expedition).established false ∧
    openIssue (defectPeriod.usableReduction values {assessedNotice with rightsExcludedUnder651oForThisExtent := .unknown}
      booking expedition) ∧
    openIssue (defectPeriod.usableReduction values {assessedNotice with begins := .found (tick (hotelDue + 1))}
      booking expedition) ∧
    openIssue (defectPeriod.usableReduction values foreignServiceReview
      booking expedition) ∧
    openIssue (defectPeriod.usableReduction values {assessedNotice with defect.issue := "Anderer Bewertungsaspekt"}
      booking expedition) := by decide

theorem refund_is_the_positive_excess_and_use_claims_are_separate :
    payment.refund defectPeriod values assessedNotice booking expedition = some (mkRat 6100 3) ∧
    ({payment with totalPaidOnThisPortion := .found 6000}.excessOwed
      defectPeriod values assessedNotice booking expedition).established false ∧
    openIssue ({payment with totalPaidOnThisPortion := .unknown}.excessOwed
      defectPeriod values assessedNotice booking expedition) ∧
    (dedicatedBenefit.toSurrender payment defectPeriod values assessedNotice booking expedition).established ∧
    ({dedicatedBenefit with obtainedByTheOrganiserFromThisOverpayment := .no}.toSurrender
      payment defectPeriod values assessedNotice booking expedition).established false ∧
    (missed.compensationOwed payment defectPeriod values assessedNotice booking expedition).established ∧
    (missed.valued payment defectPeriod values assessedNotice booking expedition).established ∧
    ({missed with legallyPossibleToObtain := .no}.compensationOwed
      payment defectPeriod values assessedNotice booking expedition).established false ∧
    openIssue ({missed with care := .unknown}.compensationOwed
      payment defectPeriod values assessedNotice booking expedition) := by decide

theorem analogous_valuation_is_bound_to_the_specific_accepted_or_proposed_service :
    valuesForAgreedChange.forNewPackage comparison replacementAccepted withReplacement booking schedule expedition
      = some (mkRat 20000 3) ∧
    ({valuesForAgreedChange with offeredReplacementValued := some "Andere Ersatzreise"}.forNewPackage
      comparison replacementAccepted withReplacement booking schedule expedition) = none ∧
    valuesForCureOffer.forReplacementServices lesser alternateOffer replacements booking expedition
      = some (mkRat 20000 3) ∧
    ({valuesForCureOffer with scope := "Ein anderes Angebot"}.forReplacementServices
      lesser alternateOffer replacements booking expedition) = none := by decide

private def legalCase (id description : String) (p : AffectedPeriod) (v : ValueComparison) (n : NoticeReview)
    (e : PaymentReview := payment) (u : ActualUses := dedicatedBenefit) (m : MissedUses := missed) :
    PackageCase := caseFor expedition id description [
  finding expedition "proven-duration-of-this-defect" [reductionSource]
    "Der konkrete Reisemangel und die Zeitspanne seiner rechtlichen Relevanz sind bestimmt." (p.established booking expedition),
  finding expedition "comparable-values-at-formation" [comparisonSource,estimateSource]
    "Mangelfreier und wirklicher Wert sind für denselben Umfang beim Vertragsschluss ermittelt oder rechtlich tragfähig geschätzt."
    (v.verified p.id booking expedition),
  finding expedition "positive-price-reduction-from-this-period" [reductionSource,comparisonSource]
    ((v.exactAdjustedCents p.id booking expedition).elim "Die gesetzliche Preisminderung wird für den belegten Zeitraum bestimmt."
      (fun amount => s!"Der berechnete Preis für diese Position beträgt genau {amount} Cent."))
    (p.priceReduced v booking expedition),
  finding expedition "reduction-may-be-asserted" [reductionSource,refundSource]
    "Die Minderung kann im bezeichneten Umfang nach der konkreten Anzeigeprüfung geltend gemacht werden."
    (p.usableReduction v n booking expedition),
  finding expedition "actual-overpayment-must-be-refunded" [refundSource]
    ((e.refund p v n booking expedition).elim "Ein auf die Preisposition gezahlter und geschuldeter Mehrbetrag ist zu erstatten."
      (fun amount => s!"Der exakt berechnete Erstattungsbetrag beträgt {amount} Cent."))
    (e.excessOwed p v n booking expedition),
  finding expedition "actual-uses-recovered-with-the-overpayment" [useSource]
    "Die nachweislich aus dem Mehrbetrag gezogene Nutzung ist herauszugeben."
    (u.toSurrender e p v n booking expedition),
  finding expedition "compensation-for-culpably-unused-benefits" [missedUseSource]
    "Für eine mögliche pflichtwidrig unterlassene Nutzung des Mehrbetrags steht der geprüfte Wertersatz fest."
    (m.valued e p v n booking expedition)]

def cases : List PackageCase := [
  legalCase "651m-EXAKTE-ANTEILIGE-MINDERUNG" "Der erste Unterkunftstag ist mangelhaft. Der bestätigte Preis und der Wertvergleich liefern die Reduktion ohne Rundung."
    defectPeriod values assessedNotice,
  legalCase "651m-ERFORDERLICHE-WERTSCHAETZUNG" "Eine Schätzung war erforderlich und ihr Ergebnis ist rechtlich tragfähig belegt."
    defectPeriod estimates assessedNotice,
  legalCase "651m-WIDERSPRUCH-PREISANTEIL-GESAMTPREIS" "Der genannte Anteil von 700 Euro überschreitet den bestätigten Gesamtpreis von 580 Euro. Die Minderung bleibt unbeziffert."
    defectPeriod excessiveValues assessedNotice,
  legalCase "651m-SCHAETZGRUNDLAGE-OFFEN" "Die rechtliche Tragfähigkeit der erforderlichen Schätzung ist nicht geklärt."
    defectPeriod {estimates with valuation := .estimated .yes .unknown} assessedNotice,
  legalCase "651m-MANGELZEITRAUM-OFFEN" "Bewertungszahlen sind belegt. Das Ende des betroffenen Zeitraums ist offen."
    {defectPeriod with exclusiveEnd := .unknown} values assessedNotice,
  legalCase "651m-GELTENDMACHUNG-AUSGESCHLOSSEN" "Der bezifferte Wertvergleich steht fest. § 651o schließt die Geltendmachung für denselben Zeitraum aus."
    defectPeriod values {assessedNotice with rightsExcludedUnder651oForThisExtent := .yes},
  legalCase "651m-ANZEIGEPRUEFUNG-ANDERER-ZEITRAUM" "Die Kennung ist gleich, die bestätigte Anzeigeprüfung betrifft aber eine abweichende Phase."
    defectPeriod values {assessedNotice with begins := .found (tick (hotelDue + 1))},
  legalCase "651m-ANZEIGEPRUEFUNG-ANDERE-LEISTUNG" "Mangelkennung und Zeitgrenzen sind gleich. Die Anzeigeprüfung betrifft eine andere Leistung desselben Vertrags."
    defectPeriod values foreignServiceReview,
  legalCase "651m-KEIN-GEZAHLTER-MEHRBETRAG" "Der rechtlich geminderte Preis liegt über der auf den Anteil tatsächlich geleisteten Zahlung."
    defectPeriod values assessedNotice {payment with totalPaidOnThisPortion := .found 6000},
  legalCase "651m-KEINE-MOEGLICHKEIT-DER-NUTZUNG" "Überzahlung und gezogene Nutzung sind belegt. Eine weitere behauptete Nutzung war nicht erzielbar."
    defectPeriod values assessedNotice payment dedicatedBenefit {missed with legallyPossibleToObtain := .no},
  legalCase "651m-NUTZUNGSSORGFALT-OFFEN" "Maßstab für die Verantwortlichkeit wegen unterlassener Nutzung bleibt offen."
    defectPeriod values assessedNotice payment dedicatedBenefit {missed with care := .unknown}]

def package : Package := ⟨"package-travel-reduction","Preisminderung bei Reisemängeln nach § 651m BGB",cases⟩

end GermanLegalLean.BGB.PackageTravelReductionCases
