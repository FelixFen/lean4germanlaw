import GermanLegalLean.Statutes.BGB.NonFinancialWithdrawalCompensation
import GermanLegalLean.Statutes.BGB.Package

namespace GermanLegalLean.BGB.NonFinancialWithdrawalCompensationCases

open NonFinancialWithdrawalCompensation
open AvoidanceGrounds (Moment)
open PerformanceBreach (Occurrence)
open ConsumerWithdrawalBasics (Notice)
open WithdrawalCompensationBasis (PreciseCents)
open Std.Time

private def day (n : Day.Ordinal) : Moment := ⟨PlainDate.ofYearMonthDayClip 2032 4 n,0⟩
private def tick (n : Day.Ordinal) : Tick := (day n).tick?.getD 0
private def occurred (name : String) (d : Day.Ordinal) : Occurrence := ⟨name,tick d,.yes⟩
private def contract : ConsumerContractScope.Contract :=
  ⟨"A17","Lou Schneider","Werkstatt W",tick 5,.yes,.yes,.given .yes,.given .yes,.yes⟩
private def original := occurred "Bestellung A17" 5
private def withdrawn := occurred "Erklärung des Widerrufs A17" 12
private def remote : ConsumerContractScope.SalesHistory := {
  faceAtConclusion := ⟨none,.yes⟩,
  distanceAtConclusion := ⟨some ⟨original,.business,.email,.yes⟩,.yes⟩,
  consumerOffer := ⟨none,.yes⟩, precedingApproach := ⟨none,.yes⟩, trip := ⟨none,.yes⟩,
  negotiationsExhaustive := .yes, organisedDistanceSalesOrService := .yes }
private def atHome : ConsumerContractScope.SalesHistory := {remote with
  faceAtConclusion := ⟨some ⟨original,.business,ConsumerContractScope.Examples.street,.yes⟩,.yes⟩,
  distanceAtConclusion := ⟨none,.yes⟩, organisedDistanceSalesOrService := .no}
private def sent : Notice := {
  contract := contract.id, sourceDeclaration := original.name, made := withdrawn,
  consumer := contract.customer, business := contract.business, clearlyWithdrawsThisDeclaration := .yes,
  delivery := some (.assessed ⟨withdrawn.name,contract.business,⟨withdrawn.atTime,tick 13,.yes,.yes⟩,.yes⟩),
  dispatch := some ⟨withdrawn.name,contract.customer,contract.business,occurred "Widerruf versandt" 12⟩ }

private def web : NonFinancialWithdrawalCompensation.Case := {
  context := {
    withdrawal := ⟨contract,tick 25,original,.yes⟩, sales := remote,
    exercise := .fromSection355
      (.separatelyAssessed ⟨contract.id,contract.customer,contract.business,"§ 312g Abs. 1 BGB",tick 25,.yes⟩)
      sent ⟨contract.id,.separatelyAssessed "§ 356 BGB" (tick 20 - 1) .yes⟩
  }, route := .direct .outside .yes }

private def docs : Instruction :=
  ⟨web.context.ref,"Informationsblatt A17",occurred "Informationsblatt an Lou" 4,.yes,.yes,.yes,.unknown⟩
private def article : GoodsLoss := {
  contract := web.context.ref, item := "Kaffeemühle M17",
  received := occurred "Mühle empfangen" 7, handling := occurred "Handhabung der Mühle" 8,
  handlingOfThisItemByConsumer := .yes, handlingExceededNecessaryInspection := .yes,
  marketValueLostBecauseOfThisHandling := .yes, instruction := docs,
  baselineCents := .found 16000, valueAfterHandlingCents := .found 13500, bothAmountsIsolateThisLoss := .yes }

private def serviceName := "Online-Sprachunterricht A17"
private def course : RenderedService := {
  delivery := ⟨web.context.ref,serviceName,occurred "Beginn Sprachunterricht" 7,occurred "Letzte Stunde" 11,.yes,.unknown⟩,
  kind := .service .yes,
  request := {
    contract := web.context.ref, subject := serviceName, declared := occurred "Lous vorzeitiger Leistungswunsch" 6,
    correctPartiesAndContent := .yes, medium := {
      declarationOnMedium := .yes, personallyAddressed := .yes, sufficientlyAccessibleRetention := .yes,
      unchangedReproduction := .yes
    }
  }, instruction := docs, transmittedOnThisMedium := .yes }

private def value : Appraisal :=
  ⟨⟨web.context.ref,serviceName,.found 2,.found 10,.yes⟩,.found 60000,.no,.found 9000,.yes⟩
private def fractional : Appraisal := {value with
  share.performedUnits := .found 1
  share.contractedUnits := .found 3
  agreedTotalCents := .found 10000}

private def utility (name : String) (kind : SupplyType) : RenderedService := {course with
  delivery := ⟨web.context.ref,name,occurred (name ++ " begonnen") 7,occurred (name ++ " zuletzt geliefert") 11,.yes,.unknown⟩
  kind := kind
  request := {course.request with subject := name, declared := occurred ("Verlangen zur Lieferung: " ++ name) 6}}
private def doorstep : NonFinancialWithdrawalCompensation.Case := {web with context.sales := atHome}
private def digital : NonphysicalContent := ⟨web.context.ref,"Download D17",.yes⟩
private def allowedCorrespondence : NonFinancialWithdrawalCompensation.Case :=
  {web with route := .section357bParagraph2Sentence2 .yes}

private def inconsistentExercise : NonFinancialWithdrawalCompensation.Case := {web with
  context.exercise := .externallyAssessed ⟨web.context.ref,original.name,withdrawn,"§ 312g BGB extern geprüft",.yes,.found (tick 11)⟩}
private def lateAdvice : Instruction := {docs with delivered := occurred "Erste zugeordnete Information nach Widerruf" 15}
private def cutoff : RenderedService := {course with delivery.lastRendered := occurred "Letzte Stunde bei gleicher Zeitmarke" 13}

private def openG (g : Guard) : Bool := !g.established && !g.established false
private def disputed (g : Guard) : Bool := g.gaps.any (·.evidence == .disputed)

set_option maxRecDepth 16000
set_option maxHeartbeats 20000000

theorem goods_compensation_requires_extra_handling_causation_and_article_246a_advice :
    (article.owed web).established ∧
    (article.amount web).2 = some (PreciseCents.ofNat 2500) ∧
    ({article with handlingExceededNecessaryInspection := .no}.owed web).established false ∧
    ({article with marketValueLostBecauseOfThisHandling := .no}.owed web).established false ∧
    ({article with instruction.withdrawalRequiredByArticle246a := .no}.owed web).established false ∧
    openG ({article with instruction.withdrawalRequiredByArticle246a := .unknown}.owed web) ∧
    disputed ({article with valueAfterHandlingCents := .found 16000}.excessHandling web) ∧
    disputed ({article with valueAfterHandlingCents := .found 16000}.owed web) ∧
    disputed ({article with instruction := lateAdvice}.owed web) ∧
    ({article with valueAfterHandlingCents := .found 16000}.amount web).2 = none := by decide +kernel

theorem compensated_services_need_timely_actual_delivery_explicit_request_and_full_advice :
    (course.owed web).established ∧
    ({course with kind := .service .no}.owed web).established false ∧
    ({course with request.correctPartiesAndContent := .no}.owed web).established false ∧
    ({course with instruction.compensationRequiredByArticle246a := .no}.owed web).established false ∧
    ({course with delivery.lastRendered := occurred "Leistung erst nach wirksamem Widerruf" 14}.owed web).established false ∧
    ({course with request.declared := occurred "Verlangen nach Leistungsbeginn" 8}.owed web).established false ∧
    disputed ({course with instruction := lateAdvice}.owed web) ∧
    openG ({course with request.declared := occurred "Verlangen und Beginn am selben Tick" 7}.owed web) := by decide +kernel

theorem medium_for_the_actual_request_matters_off_premises_and_utility_classes_differ :
    (course.outsideDurableRequest doorstep).established ∧
    (course.owed doorstep).established ∧
    ({course with request.medium.unchangedReproduction := .no}.owed doorstep).established false ∧
    ({course with request.medium.unchangedReproduction := .no, transmittedOnThisMedium := .no}.owed web).established ∧
    openG ({course with transmittedOnThisMedium := .unknown}.owed doorstep) ∧
    (SupplyType.qualifies (.publicUtility .water .no .yes)).established ∧
    (SupplyType.qualifies (.publicUtility .gas .yes .yes)).established false ∧
    (SupplyType.qualifies .districtHeating).established := by decide +kernel

theorem exact_proportional_amount_or_market_value_with_same_performance :
    (value.agreed course web).2 = some (PreciseCents.ofNat 12000) ∧
    (fractional.agreed course web).2 = some ⟨10000,3⟩ ∧
    ({value with share.performedUnits := .found 11}.agreed course web).2 = none ∧
    ({value with totalIsDisproportionatelyHigh := .yes}.agreed course web).1.established false ∧
    ({value with totalIsDisproportionatelyHigh := .yes}.market course web).2 = some (PreciseCents.ofNat 9000) ∧
    openG ({value with totalIsDisproportionatelyHigh := .unknown}.market course web).1 ∧
    ({value with totalIsDisproportionatelyHigh := .yes, share.subject := "Anderer Kurs"}.market course web).2 = none :=
  by decide +kernel

theorem no_compensation_for_the_identified_nonphysical_digital_content :
    (digital.noCompensation web).established ∧
    ({digital with provisionOfDigitalContentWithoutPhysicalMedium := .no}.noCompensation web).established false ∧
    openG ({digital with provisionOfDigitalContentWithoutPhysicalMedium := .unknown}.noCompensation web) ∧
    (article.owed allowedCorrespondence).established ∧
    (digital.noCompensation allowedCorrespondence).established false ∧
    disputed (digital.noCompensation inconsistentExercise) ∧
    disputed (article.owed inconsistentExercise) := by decide +kernel

theorem a_shared_marker_needs_temporal_order_and_zero_is_not_excessively_high :
    openG (cutoff.owed web) ∧
    ({cutoff with delivery.renderedByEffectiveWithdrawalAtSharedTick := .yes}.owed web).established ∧
    ({cutoff with delivery.renderedByEffectiveWithdrawalAtSharedTick := .no}.owed web).established false ∧
    disputed ({course with request.declared := course.delivery.started, request.earlierAtSharedTick := .yes}.owed web) ∧
    disputed ({value with agreedTotalCents := .found 0, totalIsDisproportionatelyHigh := .yes}.market course web).1 :=
  by decide +kernel

private def branch (c : NonFinancialWithdrawalCompensation.Case) (id source effect : String)
    (g : Guard) (amount : Option PreciseCents := none) : Branch String :=
  ⟨id,[source],c.context.ref.contract,effect ++ (match amount with
    | some a => " Betrag " ++ a.text ++ "."
    | none => ""),g,none⟩

private def goodsCase (id label : String) (c : NonFinancialWithdrawalCompensation.Case) (g : GoodsLoss) : PackageCase :=
  let (valuation,cents) := g.amount c
  ⟨"357a-" ++ id,label,[
    branch c "excess-handling-causes-loss" beyondInspectionSource
      "Für genau diese Ware ist durch den über die notwendige Prüfung hinausgehenden Umgang Wertverlust entstanden."
      (g.excessHandling c),
    branch c "withdrawal-information" goodsAdviceSource "Passende Unterrichtung über das Widerrufsrecht ist belegt."
      (g.instruction.withdrawalAdvice c goodsAdviceSource),
    branch c "loss-compensation" lossSource "Der Verbraucher schuldet Wertersatz für den konkreten Wertverlust der Ware."
      (g.owed c),
    branch c "verified-loss-amount" lossSource "Der konkret verursachte Wertverlust ist aus vergleichbaren Werten bestimmt."
      valuation cents
  ],some c.context.withdrawal.asOf,[],[]⟩

private def serviceCase (id label : String) (c : NonFinancialWithdrawalCompensation.Case)
    (w : RenderedService) (a : Appraisal) : PackageCase :=
  let (agreed,agreedAmount) := a.agreed w c
  let (market,marketAmount) := a.market w c
  ⟨"357a-" ++ id,label,[
    branch c "explicit-early-request" requestSource
      "Verbraucher hat vor der tatsächlichen Leistung ihren Beginn vor Ablauf der Frist ausdrücklich verlangt." (w.earlyRequest c),
    branch c "off-premises-durable-request" outsideMediumSource
      "Bei Abschluss außerhalb von Geschäftsräumen ist das konkrete Verlangen auf einem dauerhaften Datenträger übermittelt."
      (w.outsideDurableRequest c),
    branch c "service-advice" serviceAdviceSource "Die einschlägigen Angaben zu Widerruf und Wertersatz sind ordnungsgemäß erteilt."
      (w.instruction.serviceAdvice c),
    branch c "service-compensation" suppliedSource "Wertersatz ist für die bis zum maßgeblichen Widerruf erbrachte qualifizierte Leistung geschuldet."
      (w.owed c),
    branch c "contract-price" agreedSource "Wertersatz wird anteilig aus dem vereinbarten Gesamtpreis bestimmt."
      agreed agreedAmount,
    branch c "market-value" marketSource "Bei unverhältnismäßigem Preis bestimmt der festgestellte Marktwert der erbrachten Teilleistung den Betrag."
      market marketAmount
  ],some c.context.withdrawal.asOf,[],[]⟩

private def digitalCase (id label : String) (c : NonFinancialWithdrawalCompensation.Case) (d : NonphysicalContent) :
    PackageCase := ⟨"357a-" ++ id,label,[
  branch c "no-digital-compensation" digitalSource "Für die Bereitstellung nicht körperlich gelieferter digitaler Inhalte ist kein Wertersatz geschuldet."
    (d.noCompensation c)],some c.context.withdrawal.asOf,[],[]⟩

def package : Package := ⟨"nonfinancial-withdrawal-compensation",
  "Wertersatz bei Widerruf außerhalb der Finanzdienstleistungen nach § 357a BGB",[
  goodsCase "HANDLING-LOSS" "Die zugeordnete Handhabung der Kaffeemühle war zur erforderlichen Prüfung nicht nötig und verringerte ihren Wert um 25 Euro."
    web article,
  goodsCase "NECESSARY-INSPECTION" "Der konkrete Umgang war zur Prüfung der Ware notwendig."
    web {article with handlingExceededNecessaryInspection := .no},
  goodsCase "LOSS-NOT-CAUSED-BY-HANDLING" "Es liegt Wertverlust vor, aber er ist nachweislich nicht auf den betrachteten Umgang zurückzuführen."
    web {article with marketValueLostBecauseOfThisHandling := .no},
  goodsCase "NO-GOODS-ADVICE" "Der Verbraucher erhielt die nach Art. 246a erforderliche Unterrichtung nachweislich nicht."
    web {article with instruction.withdrawalRequiredByArticle246a := .no},
  goodsCase "GOODS-ADVICE-OPEN" "Ob die übermittelte Erklärung die vorgeschriebene Unterrichtung enthält, bleibt offen."
    web {article with instruction.withdrawalRequiredByArticle246a := .unknown},
  goodsCase "NO-LOSS-IN-ISOLATED-VALUES" "Die nachweislich vergleichbaren Werte sind identisch. Das widerspricht dem gleichzeitig als verursacht eingetragenen Wertverlust."
    web {article with valueAfterHandlingCents := .found 16000},
  goodsCase "GOODS-ADVICE-TOO-LATE" "Die erstmals nach dem Widerruf bereitgestellte Unterrichtung ist zugleich fälschlich als rechtzeitig bestätigt."
    web {article with instruction := lateAdvice},
  serviceCase "COURSE-PRICE" "Von zehn gleich zu bewertenden Stunden eines Online-Sprachkurses für 600 Euro sind zwei nach ausdrücklichem Verlangen und vor dem Widerruf geleistet."
    web course value,
  serviceCase "MARKET-VALUE" "Der betrachtete Gesamtpreis ist nach belegter Bewertung unverhältnismäßig. Der Marktwert zweier geleisteter Stunden beträgt 90 Euro."
    web course {value with totalIsDisproportionatelyHigh := .yes},
  serviceCase "PROPORTION-OPEN" "Die Kriterien zur vergleichbaren Bemessung des tatsächlich erbrachten Dienstleistungsanteils sind offen."
    web course {value with share.unitsApplicableToExactlyThisAgreementAndPerformance := .unknown},
  serviceCase "TOO-LATE-REQUEST" "Die Kundin hat den Frühbeginn erst nach der Aufnahme der Dienstleistung verlangt."
    web {course with request.declared := occurred "Verlangen nach Leistungsbeginn" 8} value,
  serviceCase "ALIASED-REQUEST-AND-BEGINNING" "Die frühere Bitte und der spätere Leistungsbeginn verwenden dieselbe positiv belegte Ereigniskennung und Zeitmarke."
    web {course with request.declared := course.delivery.started, request.earlierAtSharedTick := .yes} value,
  serviceCase "CUTOFF-ORDER-OPEN" "Die zuletzt berücksichtigte Unterrichtseinheit und der wirksame Widerruf liegen auf derselben Zeitmarke. Ihre genaue Reihenfolge ist offen."
    web cutoff value,
  serviceCase "ZERO-PRICE-AND-EXCESS" "Ein mit null Cent bezifferter Gesamtpreis ist zugleich als unverhältnismäßig hoch belegt."
    web course {value with agreedTotalCents := .found 0, totalIsDisproportionatelyHigh := .yes},
  serviceCase "SERVICE-ADVICE-MISSING" "Es fehlen nachweislich die vorgeschriebenen Erläuterungen zur Wertersatzpflicht."
    web {course with instruction.compensationRequiredByArticle246a := .no} value,
  serviceCase "OFF-PREMISES-DURABLE" "Der außerhalb von Geschäftsräumen geschlossene Dienstleistungsvertrag hat ein tatsächlich dauerhaft übermitteltes Verlangen."
    doorstep course value,
  serviceCase "OFF-PREMISES-EPHEMERAL" "Das außerhalb von Geschäftsräumen verlangte frühe Tätigwerden wird nur flüchtig angezeigt."
    doorstep {course with request.medium.unchangedReproduction := .no} value,
  serviceCase "OFF-PREMISES-DELIVERY-OPEN" "Die Datei wäre dauerhaft nutzbar. Ob der Verbraucher auf ihr tatsächlich sein Verlangen übermittelt hat, bleibt offen."
    doorstep {course with transmittedOnThisMedium := .unknown} value,
  serviceCase "UNLIMITED-WATER" "Die im widerrufenen Versorgungsvertrag erbrachte Leistung betrifft Wasser in nicht bestimmter Menge. Ein vergleichbarer Leistungsanteil ist noch nicht ermittelt."
    web (utility "Wasserversorgung A17" (.publicUtility .water .no .yes))
    {value with share := ⟨web.context.ref,"Wasserversorgung A17",.unknown,.unknown,.unknown⟩},
  serviceCase "DETERMINED-AND-LIMITED-GAS" "Die Versorgung mit Gas ist nachweislich mengenmäßig bestimmt und im Volumen begrenzt."
    web (utility "Gasversorgung A17" (.publicUtility .gas .yes .yes))
    {value with share := ⟨web.context.ref,"Gasversorgung A17",.unknown,.unknown,.unknown⟩},
  digitalCase "NONPHYSICAL-DOWNLOAD" "Ein ausschließlich zum Herunterladen bereitgestellter digitaler Inhalt ist Gegenstand des wirksam widerrufenen Vertrags."
    web digital,
  digitalCase "PHYSICAL-DIGITAL-MEDIUM" "Das Produkt wurde auf einem körperlichen Datenträger geliefert."
    web {digital with provisionOfDigitalContentWithoutPhysicalMedium := .no},
  digitalCase "IMPOSSIBLE-WITHDRAWAL-EFFECT" "Der als wirksam bestätigte Widerruf hat einen positiv vermerkten Wirkungsbeginn vor seiner tatsächlichen Abgabe."
    inconsistentExercise digital,
  digitalCase "CORRESPONDENCE-NOT-TO-PARAGRAPH-3" "Die besondere Verweisung erfasst § 357a Abs. 1 und 2. Die Fallakte weist keine entsprechende Anwendung von Absatz 3 aus."
    allowedCorrespondence digital
]⟩

end GermanLegalLean.BGB.NonFinancialWithdrawalCompensationCases
