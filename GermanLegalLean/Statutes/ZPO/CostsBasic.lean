import GermanLegalLean.Statutes.BGB.Package

namespace GermanLegalLean.ZPO.CostsBasic

open BGB (Branch Package PackageCase)

abbrev loserSource := "zpo.91.1.1.losing-party-bears-necessary-costs"
abbrev lawyerFeesSource := "zpo.91.2.1.winning-partys-statutory-lawyer-fees-reimbursable"
abbrev settledSource := "zpo.91a.1.1.costs-after-main-matter-settled-declared"
abbrev deemedSource := "zpo.91a.1.2.deemed-settlement-if-no-contradiction-within-two-weeks"
abbrev partialSource := "zpo.92.1.1.costs-split-if-each-party-partly-prevails"
abbrev halfCourtSource := "zpo.92.1.2.court-costs-halved-if-costs-set-off"
abbrev ackSource := "zpo.93.1.claimant-bears-costs-on-immediate-acknowledgement"
abbrev attackSource := "zpo.96.1.costs-of-unsuccessful-means-on-asserting-party"
abbrev appealSource := "zpo.97.1.1.unsuccessful-appeal-costs-on-appellant"
abbrev settlementSource := "zpo.98.1.settlement-costs-deemed-set-off-absent-other-agreement"
abbrev titleSource := "zpo.103.1.1.reimbursement-only-on-enforceable-title"
abbrev applicationSource := "zpo.103.2.1.fixation-application-at-first-instance-court"

def twoWeekNotfrist (start : Tick) : Tick := start + 14

structure CostCase where
  person : String
  partyLostMain : Evidence := .unknown
  costsNecessary : Evidence := .unknown
  winnerLawyerFees : Evidence := .unknown
  mainMatterSettledDeclared : Evidence := .unknown
  settlementServedTick : Tick := 0
  contradictionTick : Option Tick := none
  defendantNotifiedOfDeemedConsent : Evidence := .unknown
  bothPartlyPrevail : Evidence := .unknown
  costsSetOff : Evidence := .unknown
  defendantGaveCauseForSuit : Evidence := .unknown
  immediateAcknowledgement : Evidence := .unknown
  unsuccessfulMeansAsserted : Evidence := .unknown
  appealUnsuccessful : Evidence := .unknown
  settlementConcluded : Evidence := .unknown
  settlementOtherAgreement : Evidence := .unknown
  enforceableTitlePresent : Evidence := .unknown
  fixationApplicationAtFirstInstance : Evidence := .unknown
  deriving Repr

def CostCase.contradictionTimely (c : CostCase) : Bool :=
  c.contradictionTick.elim false (fun t => t ≤ twoWeekNotfrist c.settlementServedTick)

def CostCase.loserBears (c : CostCase) : Guard := .all [
  .check "Die unterliegende Partei ist bezeichnet" !c.person.isEmpty,
  .fact "Die Partei ist in der Hauptsache unterlegen" c.partyLostMain [loserSource],
  .fact "Die Kosten waren zur zweckentsprechenden Rechtsverfolgung oder Rechtsverteidigung notwendig"
    c.costsNecessary [loserSource]]

def CostCase.lawyerFees (c : CostCase) : Guard := .all [
  .fact "Gesetzliche Gebühren und Auslagen des Rechtsanwalts der obsiegenden Partei sind geltend gemacht"
    c.winnerLawyerFees [lawyerFeesSource]]

def CostCase.settledCosts (c : CostCase) : Guard := .all [
  .fact "Die Parteien haben den Rechtsstreit in der Hauptsache für erledigt erklärt" c.mainMatterSettledDeclared [settledSource]]

def CostCase.deemedSettledCosts (c : CostCase) : Guard := .all [
  .fact "Die Parteien haben den Rechtsstreit in der Hauptsache für erledigt erklärt" c.mainMatterSettledDeclared [settledSource],
  .fact "Der Beklagte ist zuvor auf die Folge des Schweigens hingewiesen worden" c.defendantNotifiedOfDeemedConsent [deemedSource],
  .check "Der Beklagte widerspricht nicht innerhalb der Notfrist von zwei Wochen seit Zustellung" !c.contradictionTimely]

def CostCase.splitCosts (c : CostCase) : Guard := .all [
  .fact "Jede Partei obsiegt teils und unterliegt teils" c.bothPartlyPrevail [partialSource]]

def CostCase.halfCourtCosts (c : CostCase) : Guard := .all [
  .fact "Jede Partei obsiegt teils und unterliegt teils" c.bothPartlyPrevail [partialSource],
  .fact "Die Kosten sind gegeneinander aufgehoben" c.costsSetOff [halfCourtSource]]

def CostCase.immediateAckCosts (c : CostCase) : Guard := .all [
  .deny (.fact "Der Beklagte hat durch sein Verhalten zur Erhebung der Klage Veranlassung gegeben" c.defendantGaveCauseForSuit [ackSource]),
  .fact "Der Beklagte erkennt den Anspruch sofort an" c.immediateAcknowledgement [ackSource]]

def CostCase.unsuccessfulMeansCosts (c : CostCase) : Guard := .all [
  .fact "Ein Angriffs- oder Verteidigungsmittel ist ohne Erfolg geblieben" c.unsuccessfulMeansAsserted [attackSource]]

def CostCase.appealCosts (c : CostCase) : Guard := .all [
  .fact "Ein Rechtsmittel ist ohne Erfolg eingelegt worden" c.appealUnsuccessful [appealSource]]

def CostCase.settlementCostsSetOff (c : CostCase) : Guard := .all [
  .fact "Ein Vergleich ist abgeschlossen worden" c.settlementConcluded [settlementSource],
  .deny (.fact "Die Parteien haben über die Vergleichskosten ein anderes vereinbart" c.settlementOtherAgreement [settlementSource])]

def CostCase.fixationTitle (c : CostCase) : Guard := .all [
  .fact "Ein zur Zwangsvollstreckung geeigneter Titel liegt vor" c.enforceableTitlePresent [titleSource]]

def CostCase.fixationApplication (c : CostCase) : Guard := .all [
  .fact "Der Antrag auf Festsetzung ist bei dem Gericht des ersten Rechtszuges angebracht" c.fixationApplicationAtFirstInstance [applicationSource]]

def CostCase.findings (c : CostCase) : List (Branch String) := [
  ⟨"loser-bears", [loserSource], c.person, "Die unterliegende Partei trägt die notwendigen Kosten des Rechtsstreits", c.loserBears, none⟩,
  ⟨"lawyer-fees", [lawyerFeesSource], c.person, "Gesetzliche Gebühren und Auslagen des Anwalts der obsiegenden Partei sind zu erstatten", c.lawyerFees, none⟩,
  ⟨"settled-costs", [settledSource], c.person, "Kostenentscheidung nach billigem Ermessen durch Beschluss", c.settledCosts, none⟩,
  ⟨"deemed-settled-costs", [settledSource, deemedSource], c.person, "Gleiche Kostenentscheidung ohne fristgerechten Widerspruch des Beklagten", c.deemedSettledCosts, none⟩,
  ⟨"split-costs", [partialSource], c.person, "Kosten sind gegeneinander aufzuheben oder verhältnismäßig zu teilen", c.splitCosts, none⟩,
  ⟨"half-court-costs", [partialSource, halfCourtSource], c.person, "Gerichtskosten fallen jeder Partei zur Hälfte zur Last", c.halfCourtCosts, none⟩,
  ⟨"immediate-ack-costs", [ackSource], c.person, "Die Prozesskosten fallen dem Kläger zur Last", c.immediateAckCosts, none⟩,
  ⟨"unsuccessful-means-costs", [attackSource], c.person, "Kosten des erfolglosen Mittels werden der Partei auferlegt", c.unsuccessfulMeansCosts, none⟩,
  ⟨"appeal-costs", [appealSource], c.person, "Kosten des erfolglosen Rechtsmittels fallen der einlegenden Partei zur Last", c.appealCosts, none⟩,
  ⟨"settlement-costs", [settlementSource], c.person, "Vergleichskosten gelten als gegeneinander aufgehoben", c.settlementCostsSetOff, none⟩,
  ⟨"fixation-title", [titleSource], c.person, "Erstattungsanspruch nur aufgrund eines geeigneten Titels", c.fixationTitle, none⟩,
  ⟨"fixation-application", [applicationSource], c.person, "Festsetzungsantrag beim Gericht des ersten Rechtszuges", c.fixationApplication, none⟩]

namespace Examples

def loserCase : CostCase := { person := "Anna Unterlegen", partyLostMain := .yes, costsNecessary := .yes, winnerLawyerFees := .yes }
def settledCase : CostCase := { loserCase with person := "Ben Erledigt", mainMatterSettledDeclared := .yes, settlementServedTick := 10, defendantNotifiedOfDeemedConsent := .yes }
def settledLateContradiction : CostCase := { settledCase with person := "Clara Spät", contradictionTick := some 30 }
def settledTimelyContradiction : CostCase := { settledCase with person := "Dora Zeitnah", contradictionTick := some 20 }
def partialCase : CostCase := { loserCase with person := "Egon Teilweise", bothPartlyPrevail := .yes, costsSetOff := .yes }
def ackCase : CostCase := { loserCase with person := "Fritz Anerkenner", defendantGaveCauseForSuit := .no, immediateAcknowledgement := .yes }
def meansCase : CostCase := { loserCase with person := "Greta Erfolglos", unsuccessfulMeansAsserted := .yes, appealUnsuccessful := .yes }
def settlementCase : CostCase := { loserCase with person := "Hans Vergleich", settlementConcluded := .yes, settlementOtherAgreement := .no }
def fixationCase : CostCase := { loserCase with person := "Ida Festsetzung", enforceableTitlePresent := .yes, fixationApplicationAtFirstInstance := .yes }

theorem basicCostsChecked :
    loserCase.loserBears.established ∧ loserCase.lawyerFees.established ∧
    partialCase.splitCosts.established ∧ partialCase.halfCourtCosts.established ∧
    ackCase.immediateAckCosts.established ∧ meansCase.unsuccessfulMeansCosts.established ∧
    meansCase.appealCosts.established := by decide

theorem settledAndSettlementCostsChecked :
    settledCase.settledCosts.established ∧ settledCase.deemedSettledCosts.established ∧
    settledLateContradiction.deemedSettledCosts.established ∧
    settledTimelyContradiction.deemedSettledCosts.established = false ∧
    settlementCase.settlementCostsSetOff.established ∧ twoWeekNotfrist 10 = 24 := by decide

theorem fixationChecked :
    fixationCase.fixationTitle.established ∧ fixationCase.fixationApplication.established ∧
    ({ fixationCase with enforceableTitlePresent := .no } : CostCase).fixationTitle.established = false := by decide

private def demo (id description : String) (c : CostCase) : PackageCase :=
  ⟨"zpo-" ++ id, description, c.findings, none, [], ["Obsiegen, Unterliegen und Kostenansätze sind als Prämissen festgestellt."]⟩

def cases : List PackageCase := [
  demo "costs-loser" "Unterliegende Partei mit notwendigen Kosten und Anwaltsgebühren." loserCase,
  demo "costs-settled" "Erledigungserklärung ohne Widerspruch innerhalb der Notfrist." settledCase,
  demo "costs-settled-late" "Widerspruch erst nach Ablauf der zweiwöchigen Notfrist." settledLateContradiction,
  demo "costs-settled-timely" "Fristgerechter Widerspruch gegen die Erledigungserklärung." settledTimelyContradiction,
  demo "costs-partial" "Teilweises Obsiegen und Unterliegen beider Seiten." partialCase,
  demo "costs-ack" "Sofortiges Anerkenntnis ohne Veranlassung zur Klage." ackCase,
  demo "costs-means-appeal" "Erfolgloses Verteidigungsmittel und erfolgloses Rechtsmittel." meansCase,
  demo "costs-settlement" "Abgeschlossener Vergleich ohne abweichende Kostenvereinbarung." settlementCase,
  demo "costs-fixation" "Geeigneter Titel und Antrag beim erstinstanzlichen Gericht." fixationCase
]

end Examples

def package : Package := ⟨"costs-basic",
  "Grundsätze der Prozesskosten und Kostenfestsetzung (§§ 91–103 ZPO)", Examples.cases⟩

end GermanLegalLean.ZPO.CostsBasic
