import GermanLegalLean.Statutes.BGB.Package

namespace GermanLegalLean.UWG.GeneralClauseAndBreach

open BGB (Branch Package PackageCase)

abbrev unfairActsSource := "uwg.3.1.unfair-acts-inadmissible"
abbrev consumerUnfairSource := "uwg.3.2.consumer-act-unfair-if-care-and-influence"
abbrev annexSource := "uwg.3.3.annex-acts-always-inadmissible"
abbrev averageConsumerSource := "uwg.3.4.average-consumer-standpoint"
abbrev rechtsbruchSource := "uwg.3a.1.breach-of-market-law-is-unfair"

structure Act where
  subject : String
  unfairAct : Evidence := .unknown
  directedAtOrReachingConsumers : Evidence := .unknown
  breachesEntrepreneurialCare : Evidence := .unknown
  capableOfSubstantiallyInfluencingConsumer : Evidence := .unknown
  listedInAnnex : Evidence := .unknown
  assessedFromAverageConsumer : Evidence := .unknown
  breachesStatute : Evidence := .unknown
  statuteRegulatesMarketBehaviour : Evidence := .unknown
  capableOfNoticeablyHarmingInterests : Evidence := .unknown
  deriving Repr

def Act.inadmissible (act : Act) : Guard :=
  .fact "Die geschäftliche Handlung ist unlauter" act.unfairAct [unfairActsSource]

def Act.consumerUnfair (act : Act) : Guard := .all [
  .fact "Die geschäftliche Handlung richtet sich an Verbraucher oder erreicht diese"
    act.directedAtOrReachingConsumers [consumerUnfairSource],
  .fact "Die geschäftliche Handlung entspricht nicht der unternehmerischen Sorgfalt"
    act.breachesEntrepreneurialCare [consumerUnfairSource],
  .fact "Die Handlung ist geeignet, das wirtschaftliche Verhalten des Verbrauchers wesentlich zu beeinflussen"
    act.capableOfSubstantiallyInfluencingConsumer [consumerUnfairSource]]

def Act.annexAlways (act : Act) : Guard := .all [
  .fact "Die geschäftliche Handlung richtet sich an Verbraucher oder erreicht diese"
    act.directedAtOrReachingConsumers [annexSource],
  .fact "Die geschäftliche Handlung ist im Anhang aufgeführt"
    act.listedInAnnex [annexSource]]

def Act.averageConsumer (act : Act) : Guard :=
  .fact "Die Beurteilung erfolgt aus der Sicht des durchschnittlichen Verbrauchers oder eines durchschnittlichen Mitglieds der angesprochenen Gruppe"
    act.assessedFromAverageConsumer [averageConsumerSource]

def Act.rechtsbruch (act : Act) : Guard := .all [
  .fact "Die Handlung verstößt gegen eine gesetzliche Vorschrift"
    act.breachesStatute [rechtsbruchSource],
  .fact "Die Vorschrift ist auch dazu bestimmt, im Interesse der Marktteilnehmer das Marktverhalten zu regeln"
    act.statuteRegulatesMarketBehaviour [rechtsbruchSource],
  .fact "Der Verstoß ist geeignet, die Interessen von Verbrauchern, sonstigen Marktteilnehmern oder Mitbewerbern spürbar zu beeinträchtigen"
    act.capableOfNoticeablyHarmingInterests [rechtsbruchSource]]

def inadmissibleRule (act : Act) : Branch String :=
  ⟨"uwg-3-inadmissible", [unfairActsSource], act.subject,
    "Unlautere geschäftliche Handlung ist unzulässig (§ 3 Abs. 1).", act.inadmissible, none⟩

def consumerUnfairRule (act : Act) : Branch String :=
  ⟨"uwg-3-consumer-unfair", [consumerUnfairSource], act.subject,
    "Geschäftliche Handlung ist unlauter (§ 3 Abs. 2).", act.consumerUnfair, none⟩

def annexAlwaysRule (act : Act) : Branch String :=
  ⟨"uwg-3-annex-always", [annexSource], act.subject,
    "Im Anhang aufgeführte geschäftliche Handlung ist stets unzulässig (§ 3 Abs. 3).", act.annexAlways, none⟩

def averageConsumerRule (act : Act) : Branch String :=
  ⟨"uwg-3-average-consumer", [averageConsumerSource], act.subject,
    "Beurteilung aus der Sicht des durchschnittlichen Verbrauchers oder eines durchschnittlichen Mitglieds der angesprochenen Gruppe (§ 3 Abs. 4 Satz 1).",
    act.averageConsumer, none⟩

def rechtsbruchRule (act : Act) : Branch String :=
  ⟨"uwg-3a-rechtsbruch", [rechtsbruchSource], act.subject,
    "Unlauterer Rechtsbruch (§ 3a).", act.rechtsbruch, none⟩

def Act.findings (act : Act) : List (Branch String) :=
  [inadmissibleRule act, consumerUnfairRule act, annexAlwaysRule act,
    averageConsumerRule act, rechtsbruchRule act]

namespace Examples

private def base : Act := { subject := "Geschäftliche Handlung H" }

private def unfairAct : Act := { base with unfairAct := .yes }

private def notUnfairAct : Act := { base with unfairAct := .no }

private def consumerUnfairAct : Act := {
  base with
  directedAtOrReachingConsumers := .yes
  breachesEntrepreneurialCare := .yes
  capableOfSubstantiallyInfluencingConsumer := .yes }

private def careCompliantAct : Act :=
  { consumerUnfairAct with breachesEntrepreneurialCare := .no }

private def influenceOpenAct : Act :=
  { consumerUnfairAct with capableOfSubstantiallyInfluencingConsumer := .unknown }

private def annexAct : Act := {
  base with
  directedAtOrReachingConsumers := .yes
  listedInAnnex := .yes }

private def annexNotListedAct : Act := {
  base with
  directedAtOrReachingConsumers := .yes
  listedInAnnex := .no }

private def averageAct : Act := { base with assessedFromAverageConsumer := .yes }

private def averageNoAct : Act := { base with assessedFromAverageConsumer := .no }

private def rechtsbruchAct : Act := {
  base with
  breachesStatute := .yes
  statuteRegulatesMarketBehaviour := .yes
  capableOfNoticeablyHarmingInterests := .yes }

private def rechtsbruchHarmOpenAct : Act :=
  { rechtsbruchAct with capableOfNoticeablyHarmingInterests := .unknown }

private def rechtsbruchNoHarmAct : Act :=
  { rechtsbruchAct with capableOfNoticeablyHarmingInterests := .no }

private def openBranch (branch : Branch String) : Bool :=
  !branch.supported && !branch.guard.established false

theorem inadmissibleCases :
    (inadmissibleRule unfairAct).supported = true ∧
    (inadmissibleRule notUnfairAct).supported = false ∧
    openBranch (inadmissibleRule base) = true := by decide

theorem consumerUnfairCases :
    (consumerUnfairRule consumerUnfairAct).supported = true ∧
    (consumerUnfairRule careCompliantAct).supported = false ∧
    openBranch (consumerUnfairRule influenceOpenAct) = true := by decide

theorem annexCases :
    (annexAlwaysRule annexAct).supported = true ∧
    (annexAlwaysRule annexNotListedAct).supported = false ∧
    openBranch (annexAlwaysRule { base with directedAtOrReachingConsumers := .yes }) = true := by decide

theorem averageConsumerCases :
    (averageConsumerRule averageAct).supported = true ∧
    (averageConsumerRule averageNoAct).supported = false ∧
    openBranch (averageConsumerRule base) = true := by decide

theorem rechtsbruchCases :
    (rechtsbruchRule rechtsbruchAct).supported = true ∧
    (rechtsbruchRule rechtsbruchNoHarmAct).supported = false ∧
    openBranch (rechtsbruchRule rechtsbruchHarmOpenAct) = true := by decide

theorem rechtsbruchRequiresAllThreePremises :
    (rechtsbruchRule rechtsbruchAct).supported = true ∧
    (rechtsbruchRule { rechtsbruchAct with breachesStatute := .no }).supported = false ∧
    (rechtsbruchRule { rechtsbruchAct with statuteRegulatesMarketBehaviour := .no }).supported = false ∧
    (rechtsbruchRule rechtsbruchNoHarmAct).supported = false ∧
    (rechtsbruchRule rechtsbruchHarmOpenAct).supported = false := by decide

private def demo (id description : String) (act : Act) : PackageCase :=
  ⟨"uwg-" ++ id, description, act.findings, none, [],
    ["Die Merkmale der Handlung H sind als Evidence-Prämissen festgestellt; Eignung und Spürbarkeit werden nicht berechnet."]⟩

def cases : List PackageCase := [
  demo "3-inadmissible" "Die geschäftliche Handlung H ist unlauter." unfairAct,
  demo "3-not-unfair" "Die geschäftliche Handlung H ist nicht unlauter." notUnfairAct,
  demo "3-consumer-unfair" "Die Handlung richtet sich an Verbraucher, entspricht nicht der unternehmerischen Sorgfalt und ist geeignet, deren wirtschaftliches Verhalten wesentlich zu beeinflussen." consumerUnfairAct,
  demo "3-consumer-care-compliant" "Die Handlung entspricht der unternehmerischen Sorgfalt." careCompliantAct,
  demo "3-consumer-influence-open" "Ob die Handlung geeignet ist, das wirtschaftliche Verhalten der Verbraucher wesentlich zu beeinflussen, ist ungeklärt." influenceOpenAct,
  demo "3-annex-always" "Die Handlung richtet sich an Verbraucher und ist im Anhang aufgeführt." annexAct,
  demo "3-annex-not-listed" "Die Handlung ist nicht im Anhang aufgeführt." annexNotListedAct,
  demo "3-average-consumer" "Die Beurteilung erfolgt aus der Sicht des durchschnittlichen Verbrauchers." averageAct,
  demo "3-average-consumer-no" "Die Beurteilung erfolgt nicht aus der Sicht des durchschnittlichen Verbrauchers." averageNoAct,
  demo "3a-rechtsbruch" "Die Handlung verstößt gegen eine Marktverhaltensregel und ist geeignet, Interessen spürbar zu beeinträchtigen." rechtsbruchAct,
  demo "3a-rechtsbruch-harm-open" "Ob der Verstoß geeignet ist, Interessen spürbar zu beeinträchtigen, ist ungeklärt." rechtsbruchHarmOpenAct,
  demo "3a-rechtsbruch-no-harm" "Der Verstoß ist nicht geeignet, Interessen spürbar zu beeinträchtigen." rechtsbruchNoHarmAct
]

end Examples

def package : Package := ⟨"general-clause-and-breach", "Generalklausel und Rechtsbruch nach §§ 3, 3a UWG", Examples.cases⟩

end GermanLegalLean.UWG.GeneralClauseAndBreach
