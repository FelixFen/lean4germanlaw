import GermanLegalLean.Statutes.BGB.ConstructionWithdrawalValue
import GermanLegalLean.Statutes.BGB.ConsumerConstructionCases

namespace GermanLegalLean.BGB.ConstructionWithdrawalConsequenceCases

open Std.Time
open AvoidanceGrounds (Moment)
open ConstructionWithdrawalClock
open ConstructionWithdrawalValue
open ConsumerConstructionWithdrawal (NoticeFile)
open ConsumerConstructionCases (inText)

private def date (year : Int) (month : Month.Ordinal) (day : Day.Ordinal) : Moment :=
  WorkContracts.Examples.day year month day

private def tick (stamp : Moment) : Tick := stamp.tick?.getD 0
private def closing := date 2032 2 29
private def lastAssessment := date 2033 3 22
private def noticeDate := date 2032 3 3
private def consumer := "Ada Metz"
private def builder := "Bauwerk Förde KG"
private def contract := "Bauvertrag FY2"
private def project : ConsumerConstructionContracts.Context :=
  ⟨⟨contract,consumer,builder,tick closing,.yes,.yes,.given .yes,.given .yes,.yes⟩,
    tick lastAssessment,⟨"Wohnhaus FY2",.main .buildingOrStructure,.yes⟩,"Bau des Wohnhauses FY2",
    .newBuilding .yes,.yes,.workOnly⟩
private def scope : Scope := ⟨project,⟨contract,builder,consumer,.conclusion (tick closing),.no⟩,closing,.unknown⟩

private def delivered (atTime : Moment) : DatedNotice :=
  let name := "Gesetzliche Belehrung FY2-W"
  let time := tick atTime
  let document : NoticeFile :=
    ⟨contract,name,builder,consumer,some (.assessed ⟨name,consumer,⟨time,time,.yes,.yes⟩,.yes⟩),inText,.model ⟨.yes,.yes⟩⟩
  ⟨document,atTime,.yes⟩

private def ordinary : Clock := ⟨scope,.firstProper (delivered noticeDate),.calendarEnd .yes,.calendarEnd .yes⟩
private def noInstruction : Clock := {ordinary with history := .noneThrough contract lastAssessment .yes}
private def workingDayEnd : Clock := {
  ordinary with
  history := .firstProper (delivered (date 2032 2 25))
  regularTreatment := .workingDay "Hafenstadt" [⟨(date 2032 3 15).day,"Hafenstadt",.no⟩] .yes }
private def openIssue (finding : Guard) : Bool := !(finding.established || finding.established false)

private def exercised : Exercise :=
  ⟨contract,consumer,builder,⟨"Wirksamer Widerruf FY2-W10",tick (date 2032 3 10),.yes⟩,.constructionRight scope,.yes⟩
private def supplied : RenderedWork :=
  ⟨contract,"Eingelassene Versorgungsschächte FY2-T",⟨"Einbau FY2-P9",tick (date 2032 3 9),.yes⟩,.yes,.unknown,.yes⟩
private def valuation : Appraisal := ⟨contract,supplied.portion,.found 325000,.yes,.no,.found 273000,.yes⟩

set_option maxRecDepth 8000
set_option maxHeartbeats 16000000

theorem the_regular_clock_starts_at_the_later_of_formation_and_proper_receipt :
    (ordinary.history.periodStarts scope).1.established ∧
    ordinary.regularEnd.2 = some (date 2032 3 17).day ∧
    ({ordinary with history := .firstProper (delivered (date 2032 2 25))}.regularEnd).2 = some (date 2032 3 14).day ∧
    workingDayEnd.regularEnd.2 = some (date 2032 3 15).day ∧
    (ordinary.dispatchTimelyAfterConclusion (date 2032 3 17)).established ∧
    (ordinary.dispatchTimelyAfterConclusion (date 2032 3 18)).established false ∧
    ({ordinary with regularTreatment := .unknown}.dispatchTimelyAfterConclusion (date 2032 3 17)).established ∧
    ({ordinary with history := .unknown,longStopTreatment := .unknown}.dispatchTimelyAfterConclusion (date 2032 3 2)).established :=
  by decide

theorem incomplete_or_unrelated_notice_does_not_prove_an_expired_regular_period :
    let notice := delivered noticeDate
    let defective := {ordinary with history := .firstProper {notice with notice.communicationForm.readable := .no}}
    openIssue (defective.dispatchTimelyAfterConclusion (date 2032 6 1)) ∧
    openIssue ({ordinary with history := .noneThrough "Anderer Vertrag" lastAssessment .yes}.dispatchTimelyAfterConclusion (date 2032 6 1)) ∧
    openIssue ({ordinary with history := .noneThrough contract lastAssessment .no}.dispatchTimelyAfterConclusion (date 2032 6 1)) ∧
    openIssue ({ordinary with history := .firstProper {notice with received := date 2032 3 4}}.dispatchTimelyAfterConclusion (date 2032 6 1)) :=
  by decide

theorem the_absolute_limit_persists_without_notice_and_uses_the_conclusion_calendar :
    noInstruction.longStop.2 = some (date 2033 3 14).day ∧
    noInstruction.regularEnd.2 = none ∧
    (noInstruction.dispatchTimelyAfterConclusion (date 2033 3 14)).established ∧
    (noInstruction.dispatchTimelyAfterConclusion (date 2033 3 15)).established false ∧
    ({ordinary with history := .unknown}.expiredAtLongStop (date 2033 3 15)).established ∧
    (ordinary.expiredAtLongStop (date 2033 3 14)).established false ∧
    openIssue ({ordinary with scope.construction.contract.otherwiseEffective := .no}.expiredAtLongStop (date 2033 3 15)) ∧
    openIssue ({ordinary with scope.concluded := date 2033 2 28}.expiredAtLongStop (date 2033 3 15)) ∧
    openIssue ({ordinary with longStopTreatment := .unknown}.expiredAtLongStop (date 2033 3 15)) :=
  by decide

theorem value_is_owed_only_for_the_part_rendered_by_withdrawal_and_inherently_nonreturnable :
    (supplied.owedValue exercised project).established ∧
    ({supplied with performance.atTime := tick (date 2032 3 11)}.owedValue exercised project).established false ∧
    ({supplied with returnExcludedByNature := .no}.owedValue exercised project).established false ∧
    openIssue ({supplied with returnExcludedByNature := .unknown}.owedValue exercised project) ∧
    openIssue (supplied.owedValue exercised {project with landComponent := .ownershipTransfer .yes}) ∧
    openIssue ({supplied with performance.name := exercised.event.name}.owedValue exercised project) ∧
    (supplied.owedValue {exercised with legallyEffectiveExerciseAtThisTime := .no} project).established false ∧
    openIssue ({supplied with performance.atTime := exercised.event.atTime}.owedValue exercised project) :=
  by decide

theorem the_agreed_amount_or_the_market_value_is_selected_for_the_same_part :
    valuation.amount supplied exercised project = some (.agreed 325000) ∧
    ({valuation with disproportionatelyHigh := .yes}.amount supplied exercised project) = some (.market 273000) ∧
    ({valuation with disproportionatelyHigh := .unknown}.amount supplied exercised project) = none ∧
    ({valuation with disproportionatelyHigh := .yes,portion := "Anderer Bauabschnitt"}.amount supplied exercised project) = none ∧
    ({valuation with disproportionatelyHigh := .yes,marketCents := .unknown}.amount supplied exercised project) = none ∧
    (supplied.owedValue exercised project).established :=
  by decide

private def casePrefix := "construction-withdrawal-effect-"

private def action (id source subject text : String) (g : Guard) (time : Option Tick := none) : Branch String :=
  ⟨casePrefix ++ id,[source],subject,text,g,time⟩

private def demo (id description : String) (branches : List (Branch String)) : PackageCase :=
  ⟨casePrefix ++ id,description,branches,some project.asOf,[],[]⟩

private def clockCase (id description : String) (clock : Clock) (checked : Moment) : PackageCase :=
  let (started,first) := clock.history.periodStarts clock.scope
  let (latest,endDate) := clock.longStop
  demo id description [
    action "period-started" noticeSource contract
      (first.elim "Der Beginn der regulären Widerrufsfrist hängt von der rechtlich einschlägigen Belehrung ab."
        (fun atTime => s!"Die maßgebliche reguläre Frist knüpft an den {Deadlines.dateText atTime.day} an.")) started
      (first.bind Moment.tick?),
    action "long-stop" expirySource contract
      (endDate.elim "Die äußerste Fristgrenze ist rechtlich zu bestimmen."
        (fun day => s!"Die äußerste Fristgrenze endet mit dem {Deadlines.dateText day}.")) latest,
    action "timely-dispatch" noticeSource contract "Die Absendung am bezeichneten Tag liegt innerhalb der maßgeblichen Widerrufsfrist."
      (clock.dispatchTimelyAfterConclusion checked) checked.tick?,
    action "expired-at-long-stop" expirySource contract "Der bezeichnete Tag liegt nach der äußersten Fristgrenze."
      (clock.expiredAtLongStop checked) checked.tick?]

private def valueCase (id description : String) (work : RenderedWork) (w : Exercise) (a : Appraisal)
    (c : ConsumerConstructionContracts.Context := project) : PackageCase :=
  let amount := a.amount work w c
  let agreed := match amount with
    | some (.agreed cents) => s!"Die zugeordnete vereinbarte Vergütung ergibt {cents} Cent Wertersatz."
    | _ => "Die vereinbarte Vergütung ist die anzuwendende Berechnungsgrundlage."
  let market := match amount with
    | some (.market cents) => s!"Der zugeordnete Marktwert ergibt {cents} Cent Wertersatz."
    | _ => "Wegen unverhältnismäßig hoher Vergütung ist der zugeordnete Marktwert maßgeblich."
  demo id description [
    action "value-owed" obligationSource work.portion "Für diese bis zum Widerruf erbrachte Leistung ist Wertersatz geschuldet."
      (work.owedValue w c) (some w.event.atTime),
    action "agreed-valuation" priceSource work.portion agreed (a.onAgreedAmount work w c),
    action "market-valuation" marketSource work.portion market (a.onMarketValue work w c)]

def package : Package := ⟨"construction-withdrawal-effect","Widerrufsfrist und Wertersatz beim Verbraucherbauvertrag nach §§ 356e und 357e BGB",[
  clockCase "notice-after-conclusion" "Der Vertrag wurde am 29. Februar geschlossen. Die erste ordnungsgemäße Belehrung geht am 3. März zu. Die Absendung erfolgt an der regulären Tagesgrenze."
    ordinary (date 2032 3 17),
  clockCase "notice-before-conclusion" "Die formgerechte Belehrung geht vier Tage vor dem Vertragsschluss zu. Die Absendung erfolgt am vierzehnten Kalendertag nach dem Abschluss."
    {ordinary with history := .firstProper (delivered (date 2032 2 25))} (date 2032 3 14),
  clockCase "next-working-day" "Die Fristberechnung endet regulär an einem Sonntag. Im Fall ist § 193 einschlägig und für den folgenden Montag ist ein Feiertag am maßgeblichen Ort ausgeschlossen."
    workingDayEnd (date 2032 3 15),
  clockCase "one-day-late" "Der Vertrag wurde nachweislich ordnungsgemäß belehrt. Die Absendung liegt am ersten Tag nach Ablauf der regulären Frist."
    ordinary (date 2032 3 18),
  clockCase "no-instruction-at-limit" "Die vollständige Belehrungsakte schließt einen früheren ordnungsgemäßen Hinweis aus. Der Vertrag wurde am Schalttag geschlossen."
    noInstruction (date 2033 3 14),
  clockCase "no-instruction-past-limit" "Trotz ausbleibender ordnungsgemäßer Belehrung liegt die Absendung nach der äußersten Fristgrenze."
    noInstruction (date 2033 3 15),
  clockCase "notice-history-unknown" "Über die erste ordnungsgemäße Belehrung gibt es keine ausreichende Akte. Der bezeichnete Tag liegt schon nach dem äußersten Fristende."
    {ordinary with history := .unknown} (date 2033 3 15),
  clockCase "invalid-notice-later-dispatch" "Die einzige beigefügte Beschreibung des Belehrungsvorgangs enthält ein nachweislich unlesbares Formular. Eine abschließende Akte aller späteren Belehrungen fehlt."
    {ordinary with history := .firstProper {(delivered noticeDate) with notice.communicationForm.readable := .no}} (date 2032 6 1),
  clockCase "outside-boundary-unclear" "Das Fristkalenderergebnis ist für den bezeichneten Verbraucherbauvertrag rechtlich noch nicht als äußerste Grenze geklärt."
    {ordinary with longStopTreatment := .unknown} (date 2033 3 15),
  clockCase "safe-earliest-window" "Die Absendung folgt wenige Tage nach Vertragsschluss. Belehrungshistorie und ein möglicher späterer Werktag sind ungeklärt."
    {ordinary with history := .unknown,longStopTreatment := .unknown} (date 2032 3 2),
  clockCase "otherwise-ineffective" "Der Vertrag wurde geschlossen. Seine anderweitige Unwirksamkeit ist festgestellt. Die Ausübbarkeit eines Widerrufsrechts trotz dieser Feststellung ist ungeklärt."
    {ordinary with scope.construction.contract.otherwiseEffective := .no} (date 2033 3 15),
  clockCase "contradictory-closing" "Die Vertragsakte weist den 29. Februar 2032 als Vertragsschluss aus. Der zugeordnete Kalenderbeleg nennt für denselben Abschluss den 28. Februar 2033."
    {ordinary with scope.concluded := date 2033 2 28} (date 2033 3 15),
  valueCase "agreed-compensation" "Die eingebauten Versorgungsschächte können ihrer Natur nach nicht zurückgegeben werden. Sie waren vor dem wirksamen Widerruf bereits eingebaut."
    supplied exercised valuation,
  valueCase "market-compensation" "Die Vergütung für den betreffenden, vor Widerruf erfolgten Einbau ist nachweislich unverhältnismäßig hoch. Ein zugeordneter Marktwert liegt vor."
    supplied exercised {valuation with disproportionatelyHigh := .yes},
  valueCase "pricing-open" "Der Einbau war vor dem wirksamen Widerruf abgeschlossen. Der Marktvergleich und die Unverhältnismäßigkeit der vereinbarten Vergütung sind noch nicht beurteilt."
    supplied exercised {valuation with disproportionatelyHigh := .unknown,marketCents := .unknown},
  valueCase "can-return" "Die bis zum Widerruf gelieferte Baueinheit ist nachweislich in ihrer ursprünglichen Form herausnehmbar und rückgabefähig."
    {supplied with returnExcludedByNature := .no} exercised valuation,
  valueCase "late-performance" "Die bezeichnete Leistung wird erst nach dem wirksamen Widerruf eingebaut."
    {supplied with performance.atTime := tick (date 2032 3 11)} exercised valuation,
  valueCase "same-time" "Einbau und wirksam gewordener Widerruf tragen dieselbe Zeitmarke. Die Reihenfolge ist ungeklärt."
    {supplied with performance.atTime := exercised.event.atTime} exercised valuation,
  valueCase "same-event-id" "Einbau und Widerruf haben nach den positiven Belegen verschiedene Tage, aber dieselbe Ereigniskennung."
    {supplied with performance.name := exercised.event.name} exercised valuation,
  valueCase "contradictory-development-role" "Zwei einander zugeordnete Akten zu demselben Bauvertrag bejahen und verneinen die zugleich geschuldete Grundstücksübertragung."
    supplied exercised valuation {project with landComponent := .ownershipTransfer .yes},
  valueCase "withdrawal-open" "Für das Modell ist ungeklärt, ob und wann der behauptete Widerruf wirksam geworden ist."
    supplied {exercised with legallyEffectiveExerciseAtThisTime := .unknown} valuation
]⟩

end GermanLegalLean.BGB.ConstructionWithdrawalConsequenceCases
