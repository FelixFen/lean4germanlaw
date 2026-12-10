import GermanLegalLean.Statutes.BGB.PackageTravelChangeOffers
import GermanLegalLean.Statutes.BGB.PackageTravelUnilateralChangesCases

namespace GermanLegalLean.BGB.PackageTravelChangeOffersCases

open PackageTravelContracts (caseFor finding)
open PackageTravelContractCases (tick event rider openIssue)
open PackageTravelUnilateralChangesCases (day expedition booking schedule delivery notice increase larger largerNotice)
open PackageTravelUnilateralChanges (PriceNotice eightPercentSource)
open PackageTravelRescission (RefundAccount RefundPayment)
open PackageTravelChangeOffers

def interval : ResponsePeriod := ⟨.yes,.yes,.yes,.found (tick (12 * day))⟩
def proposed : Offer := ⟨.price larger,notice "Preisangebot A7" (6 * day) (7 * day),interval,.found none,.yes,.yes⟩
def properlyInformed : OfferInformation := ⟨event "Veranstalter kennt den Grund" (5 * day),
  .yes,.yes,.yes,.yes,.found 4641,.yes,.yes,.yes,.yes⟩
def flawedInfo : OfferInformation := {properlyInformed with statesFictionAfterSilence := .no}
def greaterThanWithExactDate : Offer := {proposed with
  notice := notice "Preisangebot am Zwanzigtage-Stichtag" (14 * day) (15 * day)
  interval.last := .found (tick (17 * day))}
def slight : Offer := {proposed with change := .price increase}

def significant : OtherChange := ⟨rider.id,event "Hotel schließt erst nach Vertragsschluss" 250,
  .essential .accommodation "Vertraglich zugesagte zentrale Unterkunft" .yes,.yes,.unknown⟩
def special : OtherChange :=
  {significant with ground := .particularRequest "Veranstalter übernimmt Vorgabe zum geeigneten Zimmer" .yes .yes}
def nonBindingRequest : OtherChange :=
  {special with ground := .particularRequest "Nur unverbindliche Anfrage" .no .yes}
def circumstancesBeforeConclusion : OtherChange :=
  {significant with changedCircumstances := event "Vor Vertragsschluss bereits geschlossen" 180}
def otherOffer : Offer :=
  {proposed with change := .other significant,notice := notice "Geänderte Unterbringung" (6 * day) (7 * day)}
def otherAtStart : Offer := {otherOffer with
  notice := notice "Angebot rechtlich bei Beginn der Reise" (34 * day) (35 * day)
  interval.last := .found (tick (36 * day))}
def alternative : ReplacementTrip := ⟨"Ersatzreise Stockholm E8",.yes,.yes,.found 57000⟩
def withReplacement : Offer := {otherOffer with optionalReplacement := .found (some alternative)}

def responds (o : Offer) (id : String) (kind : ReplyKind) (made received : Nat) : Reply :=
  ⟨o.notice.declaration.issued.name,delivery id expedition.traveller rider.organiser made received,kind,.unknown,.yes⟩
def accepts : Reply := responds proposed "Annahme der Erhöhung" .acceptsChange (10 * day) (11 * day)
def declaresExit : Reply := responds proposed "Rücktritt zur Auswahl A7" .declaresWithdrawal (10 * day) (11 * day)
def laterAcceptance : Reply := responds proposed "Annahme im Anschluss an den Rücktritt" .acceptsChange
  (11 * day + 60) (11 * day + 120)
def laterWithdrawal : Reply := responds proposed "Rücktritt im Anschluss an die Annahme" .declaresWithdrawal
  (11 * day + 60) (11 * day + 120)
def lateExit : Reply := responds proposed "Verspätete Antwort V31" .declaresWithdrawal (12 * day + 1) (12 * day + 2)
def choosesReplacement : Reply :=
  responds withReplacement "Ersatzreise gewählt" (.acceptsReplacement alternative.packageId) (10 * day) (11 * day)
def closed : ReplyFile := ⟨[],.yes,.unknown⟩
def only (r : Reply) : ReplyFile := {closed with recorded := [r]}
def successiveChoices : ReplyFile := {closed with recorded := [laterAcceptance,declaresExit]}
def acceptanceBeforeWithdrawal : ReplyFile := {closed with recorded := [laterWithdrawal,accepts]}
def choicesAtEqualTime : ReplyFile := {closed with recorded := [accepts,declaresExit]}
def closedAtFirstChoice : ReplyFile := {closed with
  recorded := [accepts]
  allOperativeNoticesThroughDeadlineIncluded := .unknown
  confirmedCompleteThrough := .found (tick (11 * day))}
def completeAtDeadline : ReplyFile := {closed with
  allOperativeNoticesThroughDeadlineIncluded := .unknown
  confirmedCompleteThrough := .found (tick (12 * day))}
def sameMarkAnswer : Reply := {
  (responds proposed "Abgabe bei Angebotszugang" .acceptsChange (7 * day) (7 * day + 20)) with
  afterTheOfferAtEqualMark := .yes}
def replacementAccepted : Acceptance := .express choosesReplacement (only choosesReplacement)
def refundAccount : RefundAccount := ⟨rider.id,declaresExit.statement.issued.name,.found 58000,.yes⟩
def repayment : RefundPayment := ⟨rider.id,refundAccount.withdrawal,expedition.traveller,
  event "Preis rechtzeitig erstattet" (12 * day),.found 58000,.found (tick (25 * day)),.yes,.yes,.unknown⟩
def comparison : QualityComparison := ⟨rider.id,withReplacement.notice.declaration.issued.name,
  .replacement alternative.packageId,.found .inferior,.found 48000,.found 38000,.yes⟩
def equivalent : QualityComparison := {comparison with quality := .found .equivalent}

set_option maxRecDepth 4096
set_option maxHeartbeats 36000000

theorem high_increase_is_barred_unilaterally_but_may_be_offered_by_the_shared_cutoff :
    (unilateralIncreaseBarred larger booking expedition).established ∧
    (largerNotice.effective larger booking schedule expedition).established false ∧
    (proposed.underlyingOffer booking schedule expedition).established ∧
    (greaterThanWithExactDate.underlyingOffer booking schedule expedition).established ∧
    ({greaterThanWithExactDate with notice := notice "Ein Moment nach Erhöhungsstichtag" (14 * day) (15 * day + 1)
     }.underlyingOffer booking schedule expedition).established false ∧
    (slight.underlyingOffer booking schedule expedition).established false := by decide

theorem other_ground_can_be_the_essential_element_or_contractual_request_at_its_own_start_boundary :
    (otherOffer.underlyingOffer booking schedule expedition).established ∧
    ({otherOffer with change := .other special}.underlyingOffer booking schedule expedition).established ∧
    ({otherOffer with change := .other nonBindingRequest}.underlyingOffer booking schedule expedition).established false ∧
    ({otherOffer with change := .other circumstancesBeforeConclusion}.underlyingOffer
      booking schedule expedition).established false ∧
    (otherAtStart.underlyingOffer booking schedule expedition).established ∧
    ({otherAtStart with notice := notice "Erst nach Reisebeginn" (34 * day) (35 * day + 1)
     }.underlyingOffer booking schedule expedition).established false := by decide

theorem statutory_information_distinguishes_full_document_calculation_and_replacement_data :
    (proposed.informationOwed booking expedition).established ∧
    (proposed.informationProvided properlyInformed booking expedition).established ∧
    (proposed.informationProvided {properlyInformed with communicatedIncreaseCents := .found 4640} booking expedition).established false ∧
    (proposed.informationProvided {properlyInformed with informedPromptlyAfterKnowledge := .no} booking expedition).established false ∧
    (withReplacement.informationProvided properlyInformed booking expedition).established ∧
    (withReplacement.informationProvided {properlyInformed with describesReplacementAndItsPrice := .no} booking expedition).established false ∧
    (otherOffer.informationProvided {properlyInformed with statesPriceConsequencesOfOtherChange := .no} booking expedition).established false := by decide

theorem after_expiry_only_the_changed_contract_is_deemed_accepted_in_a_closed_unanswered_case :
    (proposed.silenceAccepted properlyInformed closed booking schedule expedition).established ∧
    (proposed.silenceAccepted properlyInformed closed booking schedule
      {expedition with asOf := tick (12 * day)}).established false ∧
    (proposed.silenceAccepted properlyInformed {closed with recorded := [lateExit]} booking schedule expedition).established ∧
    (proposed.silenceAccepted properlyInformed {closed with recorded := [declaresExit]} booking schedule expedition).established false ∧
    openIssue (proposed.silenceAccepted properlyInformed {closed with allOperativeNoticesThroughDeadlineIncluded := .unknown}
      booking schedule expedition) ∧
    ((Acceptance.legalFiction properlyInformed closed).confirms (.replacement alternative.packageId)
      withReplacement booking schedule expedition).established false := by decide

theorem notice_defect_has_an_explicit_open_result_and_opposing_counterfactual_profiles :
    (proposed.informationProvided flawedInfo booking expedition).established false ∧
    openIssue (proposed.silenceAccepted flawedInfo closed booking schedule expedition) ∧
    (proposed.silenceAccepted flawedInfo closed booking schedule expedition .compliantNoticeRequired).established false ∧
    (proposed.silenceAccepted flawedInfo closed booking schedule expedition .otherwiseEffectiveOfferSuffices).established := by decide

theorem withdrawal_express_choice_and_refund_have_distinct_consequences :
    (accepts.acceptsChange proposed booking schedule expedition (only accepts)).established ∧
    (declaresExit.withdraws proposed booking schedule expedition (only declaresExit)).established ∧
    (lateExit.withdraws proposed booking schedule expedition (only lateExit)).established false ∧
    ((responds proposed "Früheres Schreiben" .declaresWithdrawal (6 * day) (8 * day)).timely
      proposed booking schedule expedition).established false ∧
    (declaresExit.organiserLosesPrice proposed booking schedule expedition (only declaresExit)).established ∧
    (declaresExit.noCompensationForThisWithdrawal proposed booking schedule expedition (only declaresExit)).established ∧
    (declaresExit.damagesRightsPreserved proposed booking schedule expedition (only declaresExit)).established ∧
    (declaresExit.refundTimely repayment refundAccount proposed booking schedule expedition (only declaresExit)).established ∧
    (accepts.refundOwed refundAccount proposed booking schedule expedition (only accepts)).established false := by decide

theorem a_later_acceptance_cannot_revive_the_same_offer_after_a_supported_withdrawal :
    (laterAcceptance.timely proposed booking schedule expedition).established ∧
    (declaresExit.withdraws proposed booking schedule expedition successiveChoices).established ∧
    (laterAcceptance.acceptsChange proposed booking schedule expedition successiveChoices).established false ∧
    (declaresExit.organiserLosesPrice proposed booking schedule expedition successiveChoices).established ∧
    (accepts.acceptsChange proposed booking schedule expedition acceptanceBeforeWithdrawal).established ∧
    (laterWithdrawal.withdraws proposed booking schedule expedition acceptanceBeforeWithdrawal).established false ∧
    openIssue (declaresExit.withdraws proposed booking schedule expedition choicesAtEqualTime) ∧
    openIssue (accepts.acceptsChange proposed booking schedule expedition choicesAtEqualTime) ∧
    (accepts.acceptsChange proposed booking schedule {expedition with asOf := tick (11 * day)} closedAtFirstChoice).established :=
  by decide

theorem file_support_requires_consistent_response_evidence_and_silence_accepts_confirmed_coverage :
    openIssue (accepts.acceptsChange proposed booking schedule expedition
      (only {accepts with operativeAsResponseToThisOffer := .no})) ∧
    openIssue (sameMarkAnswer.acceptsChange proposed booking schedule expedition
      (only {sameMarkAnswer with afterTheOfferAtEqualMark := .no})) ∧
    (sameMarkAnswer.acceptsChange proposed booking schedule expedition (only sameMarkAnswer)).established ∧
    (proposed.silenceAccepted properlyInformed completeAtDeadline booking schedule expedition).established ∧
    openIssue (proposed.silenceAccepted properlyInformed
      {completeAtDeadline with confirmedCompleteThrough := .found (tick (12 * day - 1))} booking schedule expedition) :=
  by decide

theorem replacement_and_remedy_references_require_the_same_accepted_option_and_separate_comparison :
    (withReplacement.optionalTrip booking schedule expedition alternative.packageId).established ∧
    (choosesReplacement.acceptsReplacement withReplacement booking schedule expedition (only choosesReplacement)).established ∧
    (comparison.reductionUnder651m replacementAccepted withReplacement booking schedule expedition).established ∧
    (equivalent.reductionUnder651m replacementAccepted withReplacement booking schedule expedition).established false ∧
    (equivalent.excessReimbursementRule replacementAccepted withReplacement booking schedule expedition).established ∧
    equivalent.savingsCents replacementAccepted withReplacement booking schedule expedition = some 10000 ∧
    ({equivalent with acceptedTravelCost := .found 48000}.excessReimbursementRule replacementAccepted
      withReplacement booking schedule expedition).established false ∧
    ({equivalent with comparisonFor := .changedTravel}.excessReimbursementRule replacementAccepted
      withReplacement booking schedule expedition).established false ∧
    openIssue ({equivalent with quality := .unknown}.excessReimbursementRule replacementAccepted
      withReplacement booking schedule expedition) := by decide

private def offerCase (id description : String) (o : Offer) (i : OfferInformation := properlyInformed) : PackageCase :=
  caseFor expedition id description [
    finding expedition "unilateral-price-increase-barred" [eightPercentSource]
      "Die vorbehaltene Erhöhung über acht Prozent kann nicht einseitig vorgenommen werden."
      (match o.change with
       | .price amount => unilateralIncreaseBarred amount booking expedition
       | .other _ => .check "Einseitige Erhöhung des Reisepreises ist Gegenstand dieser Änderung" false),
    finding expedition "organiser-may-offer-this-change" [choiceSource,otherSource,latestSource]
      "Nach dem einschlägigen Grund und den getrennten Fristen kann der Veranstalter diese Änderung anbieten."
      (o.underlyingOffer booking schedule expedition),
    finding expedition "alternative-package-offered-as-option" [replacementSource]
      "Im Änderungsangebot ist die bezeichnete andere Pauschalreise zusätzlich wählbar."
      (o.optionalTrip booking schedule expedition alternative.packageId),
    finding expedition "organiser-owes-article-250-information" [informationSource]
      "Der Veranstalter schuldet zu der beabsichtigten Änderung die gesetzlichen Angaben." (o.informationOwed booking expedition),
    finding expedition "information-according-to-article-250-ten-fulfilled" [informationSource]
      "Der Veranstalter erfüllt die Pflicht zu unverzüglicher, klarer, verständlicher und hervorgehobener Information auf dauerhaftem Datenträger."
      (o.informationProvided i booking expedition)]

def openSilence : ReplyFile := {closed with allOperativeNoticesThroughDeadlineIncluded := .unknown}
private def silenceCase (id description : String) (i : OfferInformation) (f : ReplyFile)
    (profile : DeficientNoticeReading := .openLegalEffect) : PackageCase :=
  caseFor expedition id description [
    finding expedition "timely-reply-carried-in-file" [defaultSource]
      "Eine berücksichtigungsfähige fristgerechte Erklärung des Reisenden liegt vor."
      (f.hasTimelyResponse proposed booking schedule expedition),
    finding expedition "silence-deems-change-offer-accepted" [defaultSource]
      "Nach Fristablauf und Auswertung der Antwortakte gilt das Änderungsangebot als angenommen."
      (proposed.silenceAccepted i f booking schedule expedition profile)]

private def selectionCase (id description : String) (r : Reply) (f : ReplyFile := only r) : PackageCase :=
  caseFor expedition id description [
    finding expedition "traveller-accepted-amendment-explicitly" [acceptSource]
      "Die Reisende hat die konkrete Vertragsänderung fristgerecht angenommen." (r.acceptsChange proposed booking schedule expedition f),
    finding expedition "traveller-withdrew-instead-of-accepting" [withdrawSource]
      "Die Reisende hat anstelle der Annahme wirksam den Rücktritt erklärt." (r.withdraws proposed booking schedule expedition f),
    finding expedition "price-forfeiture-under-cross-reference" [effectsSource]
      "Durch den Rücktritt entfällt die Forderung auf den vereinbarten Reisepreis." (r.organiserLosesPrice proposed booking schedule expedition f),
    finding expedition "no-compensation-for-this-withdrawal" [withdrawSource,effectsSource]
      "Dieser Rücktritt im Änderungsverfahren löst keine Rücktrittsentschädigung aus."
      (r.noCompensationForThisWithdrawal proposed booking schedule expedition f),
    finding expedition "timely-refund-after-reply-withdrawal" [effectsSource]
      "Geschuldeter Reisepreis wurde unverzüglich und innerhalb der Vierzehntagesgrenze erstattet."
      (r.refundTimely repayment refundAccount proposed booking schedule expedition f),
    finding expedition "existing-damages-rights-remain-undisturbed" [damagesSource]
      "Ein sonst bestehender Schadensersatz- oder Aufwendungsersatzanspruch bleibt unberührt."
      (r.damagesRightsPreserved proposed booking schedule expedition f)]

private def remediesCase (id description : String) (q : QualityComparison) : PackageCase :=
  caseFor expedition id description [
    finding expedition "replacement-option-accepted" [replacementSource]
      "Die Reisende hat die konkret angebotene Ersatzreise angenommen."
      (choosesReplacement.acceptsReplacement withReplacement booking schedule expedition (only choosesReplacement)),
    finding expedition "section-651m-applies-to-inferior-package" [lowerQualitySource]
      "Bei geringerer Qualität der angenommenen Reise findet § 651m entsprechende Anwendung."
      (q.reductionUnder651m replacementAccepted withReplacement booking schedule expedition),
    finding expedition "section-651m-two-applies-to-equivalent-lower-cost-package" [sameQualitySource]
      ((q.savingsCents replacementAccepted withReplacement booking schedule expedition).elim
        "Bei gleichwertiger Beschaffenheit sind bezifferte Minderkosten nach § 651m Abs. 2 zu berücksichtigen."
        (fun cents => s!"§ 651m Abs. 2 gilt entsprechend für den Kostenvorteil von {cents} Cent."))
      (q.excessReimbursementRule replacementAccepted withReplacement booking schedule expedition)]

def cases : List PackageCase := [
  offerCase "651g-ANGEBOT-STATT-EINSEITIGER-ERHOEHUNG" "Eine vorbehaltene Mehrforderung über acht Prozent wird ausdrücklich zur Wahl gestellt." proposed,
  offerCase "651g-ANGEBOT-PREIS-GENAU-AM-STICHTAG" "Das Angebot erreicht den Reisenden an der für eine Preiserhöhung maßgeblichen Zwanzigtagesgrenze."
    greaterThanWithExactDate,
  offerCase "651g-AENDERUNG-WESENTLICHE-UNTERKUNFT" "Die vereinbarte wesentliche Unterkunft ist erst nach dem Abschluss nicht mehr verfügbar."
    otherOffer,
  offerCase "651g-ABWEICHENDE-VERTRAGLICHE-VORGABE" "Das Angebot ist erforderlich, weil die übernommene besondere Vorgabe nicht mehr erfüllt werden kann."
    {otherOffer with change := .other special},
  offerCase "651g-SONSTIGES-ANGEBOT-BEI-REISEBEGINN" "Eine sonstige Änderung wird genau zu Reisebeginn angeboten." otherAtStart,
  offerCase "651g-ZUSAETZLICHE-ERSATZREISE" "Der Veranstalter erläutert das Änderungsangebot und bietet alternativ eine andere Pauschalreise zu beziffertem Preis an."
    withReplacement,
  offerCase "651g-PREISBERECHNUNG-FEHLT" "Das Angebot ist zugestellt. Der Veranstalter nennt seine dafür erforderliche Berechnung nicht."
    proposed {properlyInformed with statesPriceIncreaseCalculation := .no},
  silenceCase "651g-FIKTION-OHNE-ANTWORT" "Die vollständige Antwortakte bestätigt Schweigen bis zum Ablauf der rechtlich bestimmten Frist."
    properlyInformed closed,
  silenceCase "651g-FIKTION-AKTE-VOLLSTAENDIG-BIS-FRISTENDE" "Die Vollständigkeit der Antwortakte ist durch eine ausdrückliche Zeitgrenze bestätigt, welche das Fristende umfasst."
    properlyInformed completeAtDeadline,
  silenceCase "651g-FIKTION-ANTWORTAKTE-OFFEN" "Für die Annahmefiktion fehlt eine vollständige Antwortakte." properlyInformed openSilence,
  silenceCase "651g-RECHTSFOLGE-MANGELHAFTER-INFO-OFFEN" "Der Veranstalter informiert nicht über die Annahmefiktion. Die Wirkung auf das Schweigen bleibt offen."
    flawedInfo closed,
  silenceCase "651g-PROFIL-VOLLSTAENDIGE-INFORMATION" "Vergleichsprofil für dieselbe Akte. Vollständige Information ist Voraussetzung der Annahme durch Schweigen."
    flawedInfo closed .compliantNoticeRequired,
  silenceCase "651g-PROFIL-WIRKSAMES-ANGEBOT-GENUEGT" "Fiktives Vergleichsprofil für dieselbe Akte. Die vollständige Information ist zur Annahme durch Schweigen entbehrlich."
    flawedInfo closed .otherwiseEffectiveOfferSuffices,
  silenceCase "651g-FIKTION-KEINE-RECHTZEITIGE-ANTWORT" "Eine empfangene Antwort ging erst nach Ablauf der Reaktionsfrist zu."
    properlyInformed {closed with recorded := [lateExit]},
  selectionCase "651g-AUSDRUECKLICHE-ANNAHME" "Der Reisende erklärt die ausdrückliche Annahme innerhalb der angemessenen Frist." accepts,
  selectionCase "651g-RECHTZEITIGER-RUECKTRITT" "Der Reisende erklärt fristgerecht den Rücktritt. Die Reisepreisforderung entfällt und die Zahlung wird zurückerstattet." declaresExit,
  selectionCase "651g-RUECKTRITT-ERST-NACH-FRIST" "Der erklärte Rücktritt erreicht den Veranstalter erst nach der bestätigten Frist." lateExit,
  selectionCase "651g-ANNAHME-NACH-ZUGEORDNETEM-RUECKTRITT" "Die spätere Annahme bleibt innerhalb der Frist. Der frühere Rücktritt hat dasselbe Angebot aber bereits erledigt."
    laterAcceptance successiveChoices,
  selectionCase "651g-ZWEI-ERKLAERUNGEN-GLEICHE-ZUGANGSMARKE" "Annahme und Rücktritt kommen mit derselben Zeitmarke an. Die Reihenfolge ist nicht geklärt."
    declaresExit choicesAtEqualTime,
  selectionCase "651g-AKTENBEFUND-WIDERSPRICHT-DER-ANFRAGE" "Die in der Anfrage bejahte Zuordnung derselben Antwort ist in der Akte ausdrücklich verneint."
    accepts (only {accepts with operativeAsResponseToThisOffer := .no}),
  remediesCase "651g-ERSATZREISE-QUALITATIV-GERINGER" "Die ausdrücklich angenommene Ersatzreise ist von geringerer Beschaffenheit." comparison,
  remediesCase "651g-ERSATZREISE-GLEICHWERTIG-ABER-BILLIGER" "Die angenommene Ersatzreise ist gleichwertig und verschafft dem Veranstalter einen Kostenvorteil von 100 Euro." equivalent,
  remediesCase "651g-ERSATZREISE-ERMITTLUNG-OFFEN" "Ob die angenommene Ersatzreise gleichwertig oder minderwertig ist, bleibt offen."
    {comparison with quality := .unknown}]

def package : Package := ⟨"package-travel-change-offers","Änderungsangebote und Ersatzreisen nach § 651g BGB",cases⟩

end GermanLegalLean.BGB.PackageTravelChangeOffersCases
