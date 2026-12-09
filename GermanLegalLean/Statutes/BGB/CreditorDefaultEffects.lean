import GermanLegalLean.Statutes.BGB.CreditorDefault

namespace GermanLegalLean.BGB.CreditorDefaultEffects

open CreditorDefault (Facts PerformanceEvent)
open PerformanceBreach (Record)

abbrev faultSource := "bgb.300.1.1.intent-and-gross-negligence"
abbrev riskSource := "bgb.300.2.1.risk-of-generic-thing"
abbrev interestsSource := "bgb.301.1.no-interest-during-default"
abbrev actualUseSource := "bgb.302.1.actual-uses"
abbrev abandonSource := "bgb.303.1.possession-may-be-given-up"
abbrev warningSource := "bgb.303.2.advance-warning"
abbrev warningExceptionSource := "bgb.303.2.warning-impracticable"
abbrev tenderExpenseSource := "bgb.304.1.additional-costs-of-failed-offer"
abbrev custodyExpenseSource := "bgb.304.1.additional-storage-and-preservation-costs"

private def premise (label : String) (value : Evidence) (source : String) : Guard := .fact label value [source]
private def branch (id : String) (sources : List String) (subject outcome : String) (guard : Guard)
    (eventAt : Option Tick := none) : Branch String := ⟨id, sources, subject, outcome, guard, eventAt⟩

inductive FaultDegree where
  | intent | grossNegligence | ordinaryNegligence | noFault | unknown | disputed
  deriving Repr

def FaultDegree.responsibilityThreshold : FaultDegree → Evidence
  | .intent | .grossNegligence => .yes
  | .ordinaryNegligence | .noFault => .no
  | .unknown => .unknown | .disputed => .disputed

structure FaultFacts where
  defaultCase : Facts
  conduct : PerformanceEvent
  degree : FaultDegree := .unknown
  deriving Repr

def faultRules (f : FaultFacts) : List (Branch String) :=
  let debtor := f.defaultCase
  let time := f.conduct.event.atTime
  let scope := Guard.all [debtor.activeGuard time,
    f.conduct.bound debtor.key debtor.asOf "Verhalten betrifft die Verantwortung des bezeichneten Schuldners" faultSource]
  let threshold := premise "Vorsatz oder grobe Fahrlässigkeit dieses Verhaltens ist rechtlich festgestellt"
    f.degree.responsibilityThreshold faultSource
  [branch "debtor-responsibility-is-limited-during-default" [faultSource] debtor.key.item
    "Während dieses Annahmeverzugs hat der Schuldner nur Vorsatz und grobe Fahrlässigkeit zu vertreten."
    scope (some time),
   branch "conduct-meets-the-limited-responsibility-threshold" [faultSource] debtor.key.item
    "Das Verhalten erreicht den eingeschränkten Verschuldensmaßstab. Weitere Haftungsvoraussetzungen werden eigenständig geprüft."
    (.all [scope, threshold]) (some time),
   branch "conduct-does-not-meet-the-limited-responsibility-threshold" [faultSource] debtor.key.item
    "Das festgestellte Verhalten erreicht den eingeschränkten Verschuldensmaßstab nicht."
    (.all [scope, .deny threshold]) (some time)]

structure GenericRiskFacts where
  defaultCase : Facts
  owedOnlyByKind : Evidence := .unknown
  offeredSpecificThingAssignedToRisk : Evidence := .unknown
  deriving Repr

def genericRiskRule (f : GenericRiskFacts) : Branch String :=
  let debtor := f.defaultCase
  branch "generic-thing-risk-passes-with-nonacceptance-default" [riskSource] debtor.key.subject
    "Die Gefahr für die bezeichnete aus der Gattung angebotene Sache geht beim Eintritt dieses Annahmeverzugs auf den Gläubiger über."
    (.all [debtor.nonacceptanceDefault,
      premise "Nur der Gattung nach bestimmte Sache ist geschuldet" f.owedOnlyByKind riskSource,
      premise "Die tatsächlich angebotene Sache ist die konkrete Sache der geprüften Gefahr"
        f.offeredSpecificThingAssignedToRisk riskSource]) (some debtor.time)

structure InterestFacts where
  defaultCase : Facts
  interestAt : PerformanceEvent
  interestBearingMonetaryDebt : Evidence := .unknown
  deriving Repr

def interestRule (f : InterestFacts) : Branch String :=
  let debtor := f.defaultCase
  let time := f.interestAt.event.atTime
  branch "interest-not-payable-for-period-in-default" [interestsSource] debtor.key.item
    "Für die geprüfte Zeit während des Annahmeverzugs sind die zugeordneten Zinsen aus dieser Geldschuld nicht zu entrichten."
    (.all [debtor.activeGuard time,
      f.interestAt.bound debtor.key debtor.asOf "Zinsfrage ist genau derselben verzinslichen Geldschuld und Zeit zugeordnet" interestsSource,
      premise "Es handelt sich um eine verzinsliche Geldschuld" f.interestBearingMonetaryDebt interestsSource]) (some time)

structure UseFacts where
  defaultCase : Facts
  usesAt : PerformanceEvent
  use : String
  owesSurrenderOrValue : Evidence := .unknown
  actuallyUsed : Evidence := .unknown
  deriving Repr

def useRules (f : UseFacts) : List (Branch String) :=
  let debtor := f.defaultCase
  let time := f.usesAt.event.atTime
  let scope := Guard.all [debtor.activeGuard time,
    f.usesAt.bound debtor.key debtor.asOf "Nutzungsfrage betrifft genau den Gegenstand und diese Zeit" actualUseSource,
    .check "Bezeichnete Nutzung ist eigenständig bestimmt" !f.use.isEmpty,
    premise "Für diese Nutzung besteht grundsätzlich eine Pflicht zur Herausgabe oder zum Ersatz"
      f.owesSurrenderOrValue actualUseSource]
  let drawn := premise "Nutzung wurde vom Schuldner während der Verzugsperiode tatsächlich gezogen" f.actuallyUsed actualUseSource
  [branch "use-duty-restricted-to-actually-drawn-uses" [actualUseSource] debtor.key.subject
    "Die Nutzungspflicht ist während des Annahmeverzugs auf tatsächlich gezogene Nutzungen beschränkt." scope (some time),
   branch "actually-drawn-use-remains-within-duty" [actualUseSource] f.use
    "Diese tatsächlich gezogene Nutzung fällt unter die in diesem Umfang fortbestehende Nutzungspflicht."
    (.all [scope, drawn]) (some time),
   branch "not-drawn-use-outside-restricted-duty" [actualUseSource] f.use
    "Die nicht gezogene Nutzung fällt für diese Zeit aus dem Anwendungsbereich der eingeschränkten Nutzungspflicht."
    (.all [scope, .deny drawn]) (some time)]

inductive ReturnObject where
  | land | registeredShip | registeredShipUnderConstruction | outside | unknown | disputed
  deriving Repr

def ReturnObject.allowed : ReturnObject → Evidence
  | .land | .registeredShip | .registeredShipUnderConstruction => .yes
  | .outside => .no | .unknown => .unknown | .disputed => .disputed

structure AbandonPossession where
  defaultCase : Facts
  abandonAt : Tick
  objectKind : ReturnObject
  owesSurrender : Evidence := .unknown
  possessedBefore : Evidence := .unknown
  warning : Record PerformanceEvent := {}
  warningImpracticable : Evidence := .unknown
  actualAbandonment : Record PerformanceEvent := {}
  deriving Repr

def possessionRules (f : AbandonPossession) : List (Branch String) :=
  let debtor := f.defaultCase
  let scope := Guard.all [debtor.activeGuard f.abandonAt,
    .check "Aufgabezeit folgt auf den Eintritt des Annahmeverzugs" (debtor.time < f.abandonAt),
    premise "Bezeichnetes Objekt ist ein Grundstück oder ein eingetragenes Schiff oder Schiffsbauwerk"
      f.objectKind.allowed abandonSource,
    premise "Schuldner ist zur Herausgabe gerade dieses Gegenstands verpflichtet" f.owesSurrender abandonSource,
    premise "Schuldner hat vor dem geprüften Vorgang den Besitz am Gegenstand inne" f.possessedBefore abandonSource]
  let failure := premise "Vorherige Androhung an den Gläubiger ist untunlich" f.warningImpracticable warningExceptionSource
  let warning := f.warning.guard "Rechtlich einschlägige vorherige Androhung der Besitzaufgabe" [warningSource] fun event =>
    .all [event.bound debtor.key f.abandonAt "Zugeordnete Androhung ist dem Gläubiger rechtserheblich zugegangen" warningSource,
      .check "Androhung geht der Besitzaufgabe tatsächlich voraus" (event.event.atTime < f.abandonAt)]
  let mayAbandon := Guard.all [scope, .any [warning, failure]]
  [branch "possession-abandonment-requires-prior-warning" [warningSource] debtor.key.subject
    "Die Besitzaufgabe ist dem Gläubiger für diesen Gegenstand vorher anzudrohen."
    (.all [scope, .deny failure]) (some f.abandonAt),
   branch "impracticable-warning-dispenses-with-notice" [warningExceptionSource] debtor.key.subject
    "Eine vorherige Androhung ist in diesem Fall untunlich und deshalb entbehrlich."
    (.all [scope, failure]) (some f.abandonAt),
   branch "debtor-may-give-up-possession" [abandonSource, warningSource, warningExceptionSource] debtor.key.subject
    "Für den bezeichneten Zeitpunkt besteht die Befugnis zur Besitzaufgabe."
    mayAbandon (some f.abandonAt),
   branch "debtor-lawfully-gave-up-possession" [abandonSource] debtor.key.subject
    "Die tatsächliche Besitzaufgabe ist zu diesem Zeitpunkt von der Befugnis getragen."
    (.all [mayAbandon, f.actualAbandonment.guard "Tatsächliche Besitzaufgabe" [abandonSource] fun event => .all [
      event.bound debtor.key debtor.asOf "Besitz am bezeichneten Gegenstand wurde tatsächlich aufgegeben" abandonSource,
      .check "Besitzaufgabe fällt in den geprüften Zeitpunkt" (event.event.atTime == f.abandonAt)]]) (some f.abandonAt)]

inductive ExpenseKind where
  | failedOffer | storage | preservation | outside | unknown | disputed
  deriving Repr

structure ExtraExpense where
  defaultCase : Facts
  expense : PerformanceEvent
  kind : ExpenseKind
  cents : Nat
  requiredExtraExpense : Evidence := .unknown
  arisesFromTheIdentifiedEvent : Evidence := .unknown
  deriving Repr

def expenseRules (f : ExtraExpense) : List (Branch String) :=
  let debtor := f.defaultCase
  let time := f.expense.event.atTime
  let source := match f.kind with | .failedOffer => tenderExpenseSource | _ => custodyExpenseSource
  let basis := match f.kind with
    | .failedOffer => .all [debtor.entryGuard, debtor.offered,
        premise "Das bezeichnete Angebot war im Zusammenhang mit dem festgestellten Annahmeverzug erfolglos"
          f.arisesFromTheIdentifiedEvent tenderExpenseSource]
    | .storage | .preservation => .all [debtor.activeGuard time,
        premise "Aufwendung ist durch Aufbewahrung oder Erhaltung des geschuldeten Gegenstands während des Verzugs veranlasst"
          f.arisesFromTheIdentifiedEvent custodyExpenseSource]
    | .outside => .bottom
    | .unknown => premise "Gesetzlich erfasste Art der Mehraufwendung ist ungeklärt" .unknown custodyExpenseSource
    | .disputed => premise "Art der Mehraufwendung ist streitig" .disputed custodyExpenseSource
  [branch "debtor-claims-necessary-additional-expense" [source] debtor.key.subject
    s!"Der Schuldner kann Ersatz der zugeordneten notwendigen Mehraufwendung in Höhe von {f.cents} Cent verlangen."
    (.all [basis, f.expense.bound debtor.key debtor.asOf "Mehraufwendung ist tatsächlich bei dieser Leistung angefallen" source,
      premise "Aufwendung ist erforderlich und übersteigt den ohnehin zu tragenden Aufwand" f.requiredExtraExpense source,
      .check "Geltend gemachter Mehrbetrag ist beziffert und positiv" (0 < f.cents)]) (some (max debtor.time time))]

namespace Examples


private def work (item subject : String) : CreditorDefault.Performance := ⟨"Schuldverhältnis H", item, subject, "Schuldner D", "Gläubiger G"⟩
private def event (performance : CreditorDefault.Performance) (label : String) (time : Tick) (proof : Evidence := .yes) : PerformanceEvent :=
  ⟨performance, ⟨label,time,.yes⟩, proof⟩
private def only (value : α) : Record α := ⟨some value, .yes⟩
private def absent : Record α := ⟨none,.yes⟩

private def active (performance : CreditorDefault.Performance) : Facts := {
  key := performance, time := 30, asOf := 60, obligationExamined := .yes,
  actualOffer := only (event performance "Gehöriges Angebot" 30),
  verbalOffer := absent, priorRefusal := absent,
  cooperation := { actionNeededForThisPerformance := .no, timing := .notFixed, invoked := absent },
  ability := some ⟨performance,30,.yes⟩, acceptance := .notAccepted, tenderTime := .fixedTimeReached,
  temporaryPrevention := .no, announced := absent, ended := only (event performance "Verzug beendet" 55) }

private def goods := work "Sachleistung L" "Sache S"
private def money := work "Zahlungsleistung M" "Geldschuld X"
private def estate := work "Herausgabe des Grundstücks" "Grundstück P"
private def fault : FaultFacts := ⟨active goods, event goods "Pflichtwidriges Verhalten" 40, .grossNegligence⟩
private def interest : InterestFacts := ⟨active money, event money "Zinszeitraum bei t40" 40, .yes⟩
private def uses : UseFacts := ⟨active estate, event estate "Nutzung bei t40" 40, "Nutzung U", .yes, .yes⟩
private def risk : GenericRiskFacts := ⟨active goods, .yes, .yes⟩
private def exchange : Facts := { active goods with
  acceptance := .readyToAccept
  counterperformance := some ⟨"Gegenleistung K", .yes, .yes, .no⟩ }

private def independentCooperation : Facts := { active goods with
  tenderTime := .permittedEarlyTender
  temporaryPrevention := .yes
  cooperation := {
    action := "Vorausgesetzte Mitwirkung"
    actionNeededForThisPerformance := .yes
    timing := .fixedByCalendar 30
    performed := absent
    invoked := absent } }

private def property : AbandonPossession := {
  defaultCase := active estate, abandonAt := 45, objectKind := .land,
  owesSurrender := .yes, possessedBefore := .yes,
  warning := only (event estate "Androhung der Besitzaufgabe" 40), warningImpracticable := .no,
  actualAbandonment := absent }

private def giveUpNow : AbandonPossession := { property with
  actualAbandonment := only (event estate "Tatsächliche Besitzaufgabe" 45) }

private def unnecessaryWarning : AbandonPossession := { giveUpNow with
  warning := absent
  warningImpracticable := .yes }

private def extraTenderCost : ExtraExpense := ⟨active goods, event goods "Erforderliche Transportaufwendung" 28,
  .failedOffer, 500, .yes, .yes⟩
private def extraCustodyCost : ExtraExpense := { extraTenderCost with
  expense := event goods "Erforderliche zusätzliche Aufbewahrung" 43
  kind := .storage }
private def extraPreservationCost : ExtraExpense := { extraCustodyCost with
  expense := event goods "Erforderliche zusätzliche Erhaltung" 43
  kind := .preservation }

private def result (rules : List (Branch String)) (id : String) : Option Evidence :=
  (rules.find? (·.id == id)).map fun item =>
    if item.supported then .yes else if item.guard.established false then .no else .unknown

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

theorem limitedFaultOnlyDuringTheProvenEpisode :
    result (faultRules fault) "conduct-meets-the-limited-responsibility-threshold" = some .yes ∧
    result (faultRules { fault with degree := .ordinaryNegligence })
      "conduct-meets-the-limited-responsibility-threshold" = some .no ∧
    result (faultRules { fault with degree := .ordinaryNegligence })
      "conduct-does-not-meet-the-limited-responsibility-threshold" = some .yes ∧
    result (faultRules { fault with degree := .unknown })
      "debtor-responsibility-is-limited-during-default" = some .yes ∧
    result (faultRules { fault with conduct := event goods "Verhalten nach dem Verzug" 56 })
      "debtor-responsibility-is-limited-during-default" = some .no := by decide

theorem riskRequiresThisGenericThingAndNonacceptance :
    (genericRiskRule risk).supported = true ∧
    (genericRiskRule risk).eventAt = some 30 ∧
    (genericRiskRule { risk with owedOnlyByKind := .no }).guard.established false = true ∧
    (genericRiskRule { risk with offeredSpecificThingAssignedToRisk := .unknown }).supported = false ∧
    exchange.entryRule.supported = true ∧
    (genericRiskRule { risk with defaultCase := exchange }).guard.established false = true ∧
    independentCooperation.entryRule.supported = true ∧
    (genericRiskRule { risk with defaultCase := independentCooperation }).guard.established false = true := by decide

theorem moneyAndUsesRequireTheirOwnFactsAndTime :
    (interestRule interest).supported = true ∧
    (interestRule { interest with interestBearingMonetaryDebt := .no }).guard.established false = true ∧
    (interestRule { interest with interestAt := event money "Zinsen vor Annahmeverzug" 29 }).guard.established false = true ∧
    result (useRules uses) "actually-drawn-use-remains-within-duty" = some .yes ∧
    result (useRules { uses with actuallyUsed := .no }) "not-drawn-use-outside-restricted-duty" = some .yes ∧
    result (useRules { uses with owesSurrenderOrValue := .no }) "actually-drawn-use-remains-within-duty" = some .no := by decide

theorem possessionAuthorityRequiresEarlierWarningOrProvenException :
    result (possessionRules property) "debtor-may-give-up-possession" = some .yes ∧
    result (possessionRules property) "debtor-lawfully-gave-up-possession" = some .no ∧
    result (possessionRules giveUpNow) "debtor-lawfully-gave-up-possession" = some .yes ∧
    result (possessionRules { giveUpNow with warning := only (event estate "Erst gleichzeitige Androhung" 45) })
      "debtor-may-give-up-possession" = some .no ∧
    result (possessionRules unnecessaryWarning) "debtor-lawfully-gave-up-possession" = some .yes ∧
    result (possessionRules { giveUpNow with objectKind := .outside }) "debtor-may-give-up-possession" = some .no := by decide

theorem expensesDifferInTheirRelationToTheDefault :
    result (expenseRules extraTenderCost) "debtor-claims-necessary-additional-expense" = some .yes ∧
    ((expenseRules extraTenderCost).head?.bind (·.eventAt)) = some 30 ∧
    result (expenseRules extraCustodyCost) "debtor-claims-necessary-additional-expense" = some .yes ∧
    result (expenseRules extraPreservationCost) "debtor-claims-necessary-additional-expense" = some .yes ∧
    result (expenseRules { extraTenderCost with kind := .storage }) "debtor-claims-necessary-additional-expense" = some .no ∧
    result (expenseRules { extraTenderCost with requiredExtraExpense := .no }) "debtor-claims-necessary-additional-expense" = some .no ∧
    result (expenseRules { extraCustodyCost with expense := event goods "Aufbewahrungsaufwand nach Ende" 57 })
      "debtor-claims-necessary-additional-expense" = some .no := by decide

private def demo (id description : String) (rules : List (Branch String)) : PackageCase :=
  ⟨id, description, rules, some 60, [], []⟩

def cases : List PackageCase := [
  demo "cde-gross-fault" "Das Verhalten während des Annahmeverzugs ist als grob fahrlässig belegt." (faultRules fault),
  demo "cde-ordinary-fault" "Während des Verzugs liegt lediglich einfache Fahrlässigkeit vor."
    (faultRules { fault with degree := .ordinaryNegligence }),
  demo "cde-fault-after-default" "Das geprüfte Verhalten liegt nach belegtem Ende des Annahmeverzugs."
    (faultRules { fault with conduct := event goods "Späteres Verhalten" 56 }),
  demo "cde-risk-generic" "Annahmeverzug tritt durch Nichtannahme der bezeichneten aus der Gattung angebotenen Sache ein."
    [genericRiskRule risk],
  demo "cde-risk-counter" "Annahmeverzug tritt wegen fehlender Gegenleistung trotz Annahmebereitschaft ein."
    [genericRiskRule { risk with defaultCase := exchange }],
  demo "cde-risk-independent-cooperation" "Ein Gläubiger versäumt die Mitwirkung. Das frühe Angebot ohne Vorankündigung trägt wegen vorübergehender Verhinderung den Nichtannahmepfad nicht."
    [independentCooperation.entryRule, genericRiskRule { risk with defaultCase := independentCooperation }],
  demo "cde-risk-object-open" "Ob die angebotene Sache der konkret durch Gefahr betroffenen Sache entspricht, ist offen."
    [genericRiskRule { risk with offeredSpecificThingAssignedToRisk := .unknown }],
  demo "cde-interest" "Zinsfrage aus einer verzinslichen Geldschuld für Zeit während des Annahmeverzugs." [interestRule interest],
  demo "cde-interest-before-default" "Zinsfrage aus einer verzinslichen Geldschuld für Zeit unmittelbar vor Annahmeverzug."
    [interestRule { interest with interestAt := event money "Zinszeit vor dem Verzug" 29 }],
  demo "cde-use-drawn" "Die herauszugebende Nutzung wurde im maßgeblichen Verzugszeitraum tatsächlich gezogen."
    (useRules uses),
  demo "cde-use-not-drawn" "Die Nutzung wurde während des maßgeblichen Zeitraums ausdrücklich nicht gezogen."
    (useRules { uses with actuallyUsed := .no }),
  demo "cde-possession-warning" "Die Herausgabe des Grundstücks ist geschuldet. Der Schuldner droht die Besitzaufgabe vorher an."
    (possessionRules property),
  demo "cde-possession-late-warning" "Die Androhung erfolgt erst zur geprüften Aufgabezeit. Eine Ausnahme ist ausdrücklich ausgeschlossen."
    (possessionRules { giveUpNow with warning := only (event estate "Zeitgleiche Androhung" 45) }),
  demo "cde-possession-impracticable-warning" "Die einschlägige Androhung ist untunlich. Der Schuldner gibt den Besitz am Grundstück auf."
    (possessionRules unnecessaryWarning),
  demo "cde-possession-actual" "Auch nach wirksamer Androhung ist die Besitzaufgabe als Ereignis gesondert belegt."
    (possessionRules giveUpNow),
  demo "cde-expense-offer" "Vorgelagerte Aufwendung für das konkret zugeordnete erfolglose Angebot."
    (expenseRules extraTenderCost),
  demo "cde-expense-storage" "Erforderlicher zusätzlicher Aufbewahrungsaufwand für den geschuldeten Gegenstand im Annahmeverzug."
    (expenseRules extraCustodyCost),
  demo "cde-expense-preservation" "Erforderlicher zusätzlicher Erhaltungsaufwand für den geschuldeten Gegenstand im Annahmeverzug."
    (expenseRules extraPreservationCost),
  demo "cde-expense-ordinary" "Die behauptete Aufwendung gehört zu den ohnehin zu tragenden Kosten."
    (expenseRules { extraCustodyCost with requiredExtraExpense := .no })]

end Examples

def package : Package := ⟨"creditor-default-effects", "Folgen des Annahmeverzugs (§§ 300–304 BGB)", Examples.cases⟩

end GermanLegalLean.BGB.CreditorDefaultEffects
