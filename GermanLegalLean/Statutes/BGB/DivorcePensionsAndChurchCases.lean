import GermanLegalLean.Statutes.BGB.DivorcePensionsAndChurch

namespace GermanLegalLean.BGB.DivorcePensionsAndChurchCases

open DivorcePensionsAndChurch
open MarriageImpediments (Key)
open Std.Internal (mkRat)

private def spouses : Key := ⟨"Ehe VP28","Sigrid Lux","Isaac Brenner"⟩
private def court : DivorceRequirements.Case :=
  ⟨spouses,"Akte EG50","Familiengericht",80,680,.no,.yes⟩
private def petition : DivorceRequirements.Petition :=
  ⟨spouses,court.proceeding,"Antrag F33",spouses.first,.known 215,.yes,.yes⟩
private def decision : DivorceRequirements.Decision :=
  ⟨spouses,court.proceeding,court.familyCourt,petition.petition,"Scheidung E33",.known 320,.known 420,.yes,.unknown,.unknown⟩
private def procedure : PensionsContext := ⟨court,petition,decision⟩
private def key : PensionKey := ⟨spouses,court.proceeding,spouses.first,spouses.second,"Versorgungsanrecht DS5"⟩
private def right : Right :=
  ⟨key,.statutoryPension,.domestic "Gesetzlicher Träger X",.expectation .yes,.pension,.yes,.yes⟩
private def window : PensionPeriod := ⟨key,petition.petition,.known 245,71,234,.yes,.no,.yes,.unknown⟩
private def noExceptions : OrdinaryDivision := ⟨key,.no,.no,.no⟩
private def value : MaritalValue := ⟨key,⟨petition.petition,245,71,234⟩,mkRat 335 2,"Entgeltpunkte",.yes⟩
private def absent : RequestRecord := ⟨key.requestKey,[],.yes⟩
private def ordinary : Assessment := ⟨right,window,absent,noExceptions,some value⟩
private def short : Assessment := {ordinary with period := {window with atMostThreeYearsAccordingToLaw := .yes}}
private def actualRequest : Request := ⟨key.requestKey,"Antrag VA 77",spouses.second,.known 252,.yes⟩
private def secondKey : PensionKey := {key with right := "Zweites Anrecht T8"}
private def secondRight : Assessment := {short with
  right := {right with key := secondKey}
  period := {short.period with key := secondKey}
  requests := ⟨key.requestKey,[actualRequest],.unknown⟩
  ordinary := {noExceptions with key := secondKey}
  value := none}
private def secondRequestConflict : Assessment := {secondRight with
  requests := ⟨key.requestKey,[actualRequest,{actualRequest with request := .known 255}],.yes⟩}
private def openProvider : Assessment := {ordinary with right := {right with provider := .unknown}}
private def wrongValuationPeriod : Assessment := {ordinary with
  value := some {value with period := {value.period with calendarEnd := 231}}}
private def waiting : Assessment := {ordinary with right := {right with stage := .temporalConditionOpen .waitingPeriod .yes}}
private def foreign : Assessment := {ordinary with right := {right with provider := .foreign "Träger F3" "Staat J"}}
private def civilService : Assessment := {ordinary with right := {right with scheme := .civilService}}
private def professional : Assessment := {ordinary with right := {right with scheme := .professional}}
private def occupationalCapital : Assessment := {ordinary with right := {right with scheme := .occupational,payment := .capitalOccupational}}
private def certifiedCapital : Assessment :=
  {ordinary with right := {right with scheme := .privateOldAgeOrInvalidity,payment := .capitalCertifiedPrivate}}
private def otherCapital : Assessment := {ordinary with right := {right with scheme := .other,payment := .capitalOther}}
private def agreedException : Assessment :=
  {ordinary with ordinary := {noExceptions with anEffectiveAgreementDisplacesOrdinaryDivisionOfThisRight := .yes}}
private def insignificant : Assessment :=
  {ordinary with ordinary := {noExceptions with courtHasLegallyDeclinedDivisionOfThisRightUnderSection18 := .yes}}
private def complexMaturity : Assessment :=
  {ordinary with ordinary := {noExceptions with lackOfAdjustmentMaturityForOtherSection19Ground := .unknown}}
private def church : EcclesiasticalDuty :=
  ⟨spouses,"Unterhaltsbeschluss und Scheidungsfolgenprüfung",.spousalMaintenance,510,"Bezeichnete kirchliche Gemeinschaft A",
      "Konkret separat beurteilte kirchliche Ehepflicht EV56",.yes,.yes⟩
private def openTest (g : Guard) : Bool := !g.established && !g.established false

set_option maxRecDepth 50000
set_option maxHeartbeats 250000000

theorem the_pension_scope_accepts_all_named_schemes_and_temporal_expectancy_without_accepting_unqualified_capital :
    ([ordinary,civilService,professional,occupationalCapital,certifiedCapital,waiting].all (fun a => (a.referred procedure).established)) ∧
    (otherCapital.referred procedure).established false ∧ (openProvider.referred procedure).established ∧
    openTest (openProvider.regularlyAtDivorce procedure) ∧
    openTest ({ordinary with right := {right with stage := .unknown}}.referred procedure) ∧
    ({ordinary with right := {right with legallySecuresOldAgeOrInvalidity := .no}}.referred procedure).established false :=
  by decide

theorem marital_calendar_and_a_short_marriage_use_separate_bound_legal_dates_and_requests :
    (ordinary.referred procedure).established ∧ (short.referred procedure).established false ∧
    (secondRight.referred procedure).established ∧
    (secondRequestConflict.referred procedure).gaps.any (·.evidence == .disputed) ∧
    ({short with requests := ⟨key.requestKey,[actualRequest],.unknown⟩}.referred procedure).established ∧
    openTest ({short with requests := ⟨key.requestKey,[{actualRequest with effectiveForThisDivorceAndPensionEqualization := .no}],.unknown⟩}.referred procedure) ∧
    openTest ({window with application := "Fremder Antrag"}.related right procedure) ∧
    openTest ({ordinary with period := {window with petitionProperlyServed := .known 215,marriagePeriodEnds := 209}}.referred procedure) :=
  by decide

theorem foreign_right_is_referred_but_not_currently_divided_and_half_calculation_is_scoped :
    (foreign.referred procedure).established ∧ (foreign.deferred procedure).established ∧
    (foreign.regularlyAtDivorce procedure).established false ∧ foreign.regularHalf procedure = none ∧
    ordinary.regularHalf procedure = some (mkRat 335 4) ∧
    (wrongValuationPeriod.regularlyAtDivorce procedure).established ∧ wrongValuationPeriod.regularHalf procedure = none ∧
    (agreedException.referred procedure).established ∧ (agreedException.regularlyAtDivorce procedure).established false ∧
    (insignificant.regularlyAtDivorce procedure).established false ∧
    openTest (complexMaturity.regularlyAtDivorce procedure) :=
  by decide

theorem the_identified_ecclesiastical_obligation_is_unaffected_by_the_bound_civil_divorce_rule :
    (church.unaffectedBy court).established ∧
    ({church with civilIssue := .pensionEqualization}.unaffectedBy court).established ∧
    ({church with civilIssue := .outsideThisSection}.unaffectedBy court).established false ∧
    ({church with obligationExistsForThisMarriageUnderEcclesiasticalRules := .no}.unaffectedBy court).established false ∧
    openTest ({church with obligationExistsForThisMarriageUnderEcclesiasticalRules := .unknown}.unaffectedBy court) ∧
    (church.unaffectedBy {court with pinnedRulesApply := .no}).established false :=
  by decide

private def demo (name story : String) (results : List (Branch String)) : PackageCase :=
  ⟨"SCHEIDUNGSFOLGEN-" ++ name,story,results,some 680,[],[]⟩

def cases : List PackageCase := [
  demo "VERSORGUNGSARTEN-VERSORGUNGSZWECK-UND-WARTEZEIT"
    "Gesetzliche Rentenversicherung, Beamtenversorgung, berufsständische Versorgung, betriebliche Altersvorsorge und zertifizierte private Altersvorsorge werden geprüft. Eine bestätigte Anwartschaft kann bei offener Wartezeit schon bestehen. Eine sonstige reine Kapitalposition erfüllt die Prüfung nicht."
    ([ordinary,civilService,professional,occupationalCapital,certifiedCapital,waiting,openProvider,otherCapital].flatMap (·.rules procedure)),
  demo "EHEZEIT-DREI-JAHRE-ANTRAG"
    "Eheschließung und Zustellung bestimmen die rechtliche Ehezeit. Bei rechtlich höchstens drei Jahren kommt es auf einen tauglichen Antrag eines Ehegatten an. Fehlende oder nicht vollständig geprüfte Antragsakten führen zu getrennten Befunden."
    ([ordinary,short,secondRight,secondRequestConflict,{short with requests := ⟨key.requestKey,[actualRequest],.unknown⟩},
      {short with requests := ⟨key.requestKey,[],.unknown⟩},
      {ordinary with period := {window with petitionProperlyServed := .known 215,marriagePeriodEnds := 209}}].flatMap (·.rules procedure)),
  demo "AUSLAND-REIFE-HAELFTE-UND-ABWEICHUNGEN"
    "Eine zugeordnete ausländische Anwartschaft fällt in den Anwendungsbereich, ist aber beim Scheidungswertausgleich noch nicht ausgleichsreif. Für das taugliche inländische Anrecht berechnet Lean 83,75 Entgeltpunkte als Hälfte des Ehezeitanteils. Wirksame Abrede, Geringfügigkeitsentscheidung und offene Reife bleiben gesonderte Eingaben."
    ([ordinary,foreign,wrongValuationPeriod,agreedException,insignificant,complexMaturity].flatMap (·.rules procedure)),
  demo "KIRCHLICHE-EHEPFLICHT-UND-ZIVILER-ABSCHNITT"
    "Eine vorausgesetzte kirchliche Verpflichtung in Ansehung der Ehe wird durch den geprüften zivilen Scheidungsabschnitt nicht berührt. Eine andere zivile Regel, fehlendes kirchliches Merkmal und offener Bestand haben gesonderte Befunde."
    ([church,{church with civilIssue := .pensionEqualization},{church with civilIssue := .outsideThisSection},
      {church with obligationExistsForThisMarriageUnderEcclesiasticalRules := .no},
      {church with obligationExistsForThisMarriageUnderEcclesiasticalRules := .unknown}].map (·.rule court))]

def package : Package := ⟨"divorce-pensions-and-church","Versorgungsausgleich und kirchliche Ehepflichten nach §§ 1587–1588 BGB",cases⟩

end GermanLegalLean.BGB.DivorcePensionsAndChurchCases
