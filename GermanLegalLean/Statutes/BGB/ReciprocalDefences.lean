import GermanLegalLean.Statutes.BGB.PerformanceBreach

namespace GermanLegalLean.BGB.ReciprocalDefences

open PerformanceBreach (Occurrence Record LastAllowed)

abbrev reciprocalSource := "bgb.320.1.1.reciprocal-defence"
abbrev concurrentSource := "bgb.320.1.1.prior-performance-exception"
abbrev recipientsSource := "bgb.320.1.2.multiple-recipients"
abbrev securitySource := "bgb.320.1.3.no-273-security"
abbrev goodFaithSource := "bgb.320.2.1.partial-performance-good-faith"
abbrev insecuritySource := "bgb.321.1.1.insecurity-defence"
abbrev inKindSource := "bgb.321.1.2.counterperformance-cures-risk"
abbrev collateralSource := "bgb.321.1.2.security-cures-risk"
abbrev settingSource := "bgb.321.2.1.deadline-with-debtor-choice"
abbrev rescissionSource := "bgb.321.2.2.rescission-after-deadline"
abbrev analogousSource := "bgb.321.2.3.analogous-323"
abbrev concurrentActionSource := "bgb.322.1.1.concurrent-judgment"
abbrev priorActionSource := "bgb.322.2.1.action-after-receipt"
abbrev enforcementSource := "bgb.322.3.1.enforcement-reference"

private def fact (source label : String) (value : Evidence) : Guard := .fact label value [source]
private def named (source label id : String) : Guard :=
  if id.isEmpty then fact source label .unknown else fact source (label ++ " · " ++ id) .yes

inductive Order where
  | together | examinedPartyFirst | counterpartyFirst | unknown | disputed
  deriving Repr

def Order.firstByExamined : Order → Evidence
  | .examinedPartyFirst => .yes | .together | .counterpartyFirst => .no
  | .unknown => .unknown | .disputed => .disputed

def Order.firstByCounterparty : Order → Evidence
  | .counterpartyFirst => .yes | .together | .examinedPartyFirst => .no
  | .unknown => .unknown | .disputed => .disputed

structure Context where
  contract : String
  debtor : String
  other : String
  own : String
  counterperformance : String
  formed : Occurrence
  asOf : Tick
  reciprocal : Evidence := .unknown
  mutualExchangeForTheseObligations : Evidence := .unknown
  textApplicable : Evidence := .unknown
  legalScope : Evidence := .unknown
  order : Order := .unknown
  deriving Repr

def Context.validAt (context : Context) (time : Tick) (source : String) : Guard := .all [
  named source "Betroffener Vertrag" context.contract,
  named source "Vertragsteil, dessen Leistung im Prüfungsumfang steht" context.debtor,
  named source "Anderer Vertragsteil" context.other,
  named source "Leistungspflicht des geprüften Teils" context.own,
  named source "Genau zugehörige Gegenleistungspflicht" context.counterperformance,
  .check "Die Vertragsparteien und Leistungspflichten sind jeweils verschieden"
    (context.debtor != context.other && context.own != context.counterperformance),
  .check "Bewerteter Vorgang liegt bis zum Bewertungszeitpunkt" (time ≤ context.asOf),
  context.formed.observed time "Gegenseitiger Vertrag geschlossen" [source],
  fact source "Gegenseitiger Vertrag zwischen den bezeichneten Seiten" context.reciprocal,
  fact source "Die beiden konkreten Pflichten stehen im Gegenseitigkeitsverhältnis"
    context.mutualExchangeForTheseObligations,
  fact source "Gepinnter Wortlaut ist auf die Beziehung zeitlich anwendbar" context.textApplicable,
  fact source "Wirksame vertragliche Bindung und Fehlen vorrangiger Sonderregel im geprüften Umfang" context.legalScope]

def Context.preperformanceOfExamined (context : Context) (source : String) : Guard :=
  fact source "Der geprüfte Schuldner muss im maßgeblichen Verhältnis vorleisten" context.order.firstByExamined

def Context.preperformanceOfOther (context : Context) (source : String) : Guard :=
  fact source "Der andere Teil muss zuerst die bezeichnete Gegenleistung bewirken" context.order.firstByCounterparty

/-- Zeitlich zugeordnete Feststellung einer fortwirkenden Lage. Eine Erhebung bis zu einer
    Zeitmarke enthält keine Aussage zur späteren Fortdauer, sofern sie nicht gesondert beurteilt ist. -/
structure ObservedPeriod where
  start : Occurrence
  knownThrough : Option Tick := none
  continuousThrough : Evidence := .unknown
  continuingAfter : Evidence := .unknown
  deriving Repr

def ObservedPeriod.atTime (period : ObservedPeriod) (time : Tick) (label source : String) : Guard := .all [
  period.start.observed time (label ++ " seit maßgeblichem Ereignis") [source],
  match period.knownThrough with
  | none => fact source (label ++ " zum geprüften Zeitpunkt") .unknown
  | some last => .all [.check (label ++ " mit konsistentem Beobachtungszeitraum") (period.start.atTime ≤ last),
    if time ≤ last then fact source (label ++ " im beobachteten Zeitraum fortbestehend") period.continuousThrough
    else fact source (label ++ " über den beobachteten Zeitraum hinaus fortbestehend") period.continuingAfter]]

inductive Satisfaction where
  | onlyPart | complete | unknown | disputed
  deriving Repr, BEq

def Satisfaction.matches (actual expected : Satisfaction) : Evidence := match actual with
  | .unknown => .unknown | .disputed => .disputed
  | _ => if actual == expected then .yes else .no

structure CounterEvent where
  event : Occurrence
  contract : String
  performance : String
  legallyOperativeExtent : Satisfaction := .unknown
  deriving Repr

def CounterEvent.qualifies (act : CounterEvent) (context : Context) (extent : Satisfaction)
    (time : Tick) (source : String) : Guard := .all [
  .check "Bewirkung ist genau dieser Gegenleistung aus diesem Vertrag zugeordnet"
    (act.contract == context.contract && act.performance == context.counterperformance),
  act.event.observed time "Gegenleistung zum geprüften Stichtag bewirkt" [source],
  .check "Die Bewirkung ist dem bestehenden Vertrag zeitlich zugeordnet" (context.formed.atTime ≤ act.event.atTime),
  fact source (if extent == .complete then "Gegenleistung im ganzen vertraglich geschuldeten Umfang bewirkt"
    else "Gegenleistung nur in einem Teil des vertraglich geschuldeten Umfangs bewirkt")
    (act.legallyOperativeExtent.matches extent)]

structure CounterHistory where
  effects : List CounterEvent := []
  completeDossier : Evidence := .unknown
  deriving Repr

def CounterHistory.shows (history : CounterHistory) (context : Context) (extent : Satisfaction)
    (time : Tick) (source : String) : Guard := .any [
  .any (history.effects.map (·.qualifies context extent time source)),
  fact source "Weitere einschlägige Bewirkung aus dem zugeordneten Bestand" (absentEvidence history.completeDossier)]

def CounterHistory.onlyPart (history : CounterHistory) (context : Context) (time : Tick) (source : String) : Guard :=
  .all [history.shows context .onlyPart time source, .deny (history.shows context .complete time source)]

structure SecurityEvent where
  event : Occurrence
  contract : String
  protectedClaim : String
  actuallyFurnished : Evidence := .unknown
  adequateAndOperative : Evidence := .unknown
  deriving Repr

def SecurityEvent.qualifies (security : SecurityEvent) (context : Context) (time : Tick) : Guard := .all [
  .check "Sicherheit dient gerade dem gefährdeten Gegenleistungsanspruch"
    (security.contract == context.contract && security.protectedClaim == context.counterperformance),
  security.event.observed time "Sicherheit am bezeichneten Zeitpunkt" [collateralSource],
  .check "Sicherheit ist bei oder nach Begründung der untersuchten Verpflichtung geleistet"
    (context.formed.atTime ≤ security.event.atTime),
  fact collateralSource "Sicherheit ist tatsächlich geleistet" security.actuallyFurnished,
  fact collateralSource "Sicherheit ist für diese konkrete Gegenleistung in rechtlich ausreichendem Umfang wirksam"
    security.adequateAndOperative]

structure RefusalPortion where
  id : String := ""
  toWhom : String := ""
  owedRecipients : List String := []
  recipientCircleComplete : Evidence := .unknown
  owedInThisScope : Evidence := .unknown
  otherClaimDueAndEnforceable : Evidence := .unknown
  inBadFaithIfWithheldAfterPartPerformance : Evidence := .unknown
  deriving Repr

def RefusalPortion.qualifies (portion : RefusalPortion) (context : Context) : Guard := .all [
  named reciprocalSource "Genau bezeichneter Umfang der geprüften Einrede" portion.id,
  named reciprocalSource "Empfänger dieses Leistungsteils" portion.toWhom,
  if portion.owedRecipients.contains portion.toWhom then .top else
    fact reciprocalSource "Empfänger ist als Gläubiger dieses Teils rechtlich festgestellt"
      (absentEvidence portion.recipientCircleComplete),
  fact reciprocalSource "Leistung ist diesem Empfänger gerade in diesem Umfang geschuldet" portion.owedInThisScope,
  fact reciprocalSource ("Gerade die verlangte Gegenleistung für " ++ context.own ++ " ist fällig und durchsetzbar")
    portion.otherClaimDueAndEnforceable]

def RefusalPortion.several (portion : RefusalPortion) : Guard :=
  if 1 < (portion.owedRecipients.filter (!·.isEmpty)).eraseDups.length then
    .check "Leistung ist mehreren verschiedenen Empfängern geschuldet" true
  else fact recipientsSource "Mindestens zwei verschiedene Leistungsempfänger sind zugeordnet"
    (absentEvidence portion.recipientCircleComplete)

def RefusalPortion.unfair (portion : RefusalPortion) : Guard := fact goodFaithSource
  "Verweigerung im bezeichneten Umfang widerspricht bei Teilbewirkung Treu und Glauben nach Würdigung aller Umstände, insbesondere relativer Geringfügigkeit"
  portion.inBadFaithIfWithheldAfterPartPerformance

structure FinancialDanger where
  contract : String
  threatenedClaim : String
  whenRecognizable : ObservedPeriod
  causedByOtherInability : Evidence := .unknown
  stillEndangersThisClaimAbsentFulfilmentOrSecurity : Evidence := .unknown
  deriving Repr

def FinancialDanger.qualifies (danger : FinancialDanger) (context : Context) (time : Tick) : Guard := .all [
  .check "Erkennbare Gefährdung betrifft genau den Gegenleistungsanspruch aus diesem Vertrag"
    (danger.contract == context.contract && danger.threatenedClaim == context.counterperformance),
  .check "Gefährdung wurde nach Vertragsschluss erkennbar" (context.formed.atTime < danger.whenRecognizable.start.atTime),
  danger.whenRecognizable.atTime time "Erkennbare Gefährdung ohne Bewirkung oder Sicherheitsleistung" insecuritySource,
  fact insecuritySource "Mangelnde Leistungsfähigkeit des anderen Teils verursachte die Anspruchsgefährdung"
    danger.causedByOtherInability,
  fact insecuritySource "Es ist gerade die Erfüllung dieses Gegenleistungsanspruchs gefährdet, wenn kein erfüllender oder sichernder Vorgang eingreift"
    danger.stillEndangersThisClaimAbsentFulfilmentOrSecurity]

structure SafetyDemand where
  id : String
  contract : String
  counterperformance : String
  issuer : String
  recipient : String
  delivered : Occurrence
  otherwiseEffective : Evidence := .unknown
  appropriate : Evidence := .unknown
  offersOwnPerformanceInExchange : Evidence := .unknown
  otherCanChoosePerformance : Evidence := .unknown
  otherCanChooseSecurity : Evidence := .unknown
  last : LastAllowed := {}
  deriving Repr

def SafetyDemand.qualifies (demand : SafetyDemand) (context : Context) : Guard := .all [
  named settingSource "Erklärung zur Fristsetzung" demand.id,
  .check "Fristsetzung für die bezeichnete Gegenleistung gegenüber dem dafür zuständigen anderen Teil"
    (demand.contract == context.contract && demand.counterperformance == context.counterperformance &&
      demand.issuer == context.debtor && demand.recipient == context.other),
  demand.delivered.observed context.asOf "Fristsetzung ist dem anderen Teil rechtlich zugegangen" [settingSource],
  fact settingSource "Fristsetzende Erklärung ist im Übrigen wirksam" demand.otherwiseEffective,
  fact settingSource "Die bestimmte Frist ist unter den Einzelfallumständen rechtlich angemessen" demand.appropriate,
  fact settingSource "Frist wahrt das Angebot der eigenen Leistung Zug um Zug" demand.offersOwnPerformanceInExchange,
  fact settingSource "Anderer Teil kann nach eigener Wahl die Gegenleistung bewirken" demand.otherCanChoosePerformance,
  fact settingSource "Anderer Teil hat alternativ die Wahl, wirksame Sicherheit zu leisten" demand.otherCanChooseSecurity]

inductive AnalogousGround where
  | refusal | essentialTime | specialCircumstances | warningInstead | anticipated
  deriving Repr, BEq

def AnalogousGround.citation : AnalogousGround → String
  | .refusal => "§ 323 Abs. 2 Nr. 1" | .essentialTime => "§ 323 Abs. 2 Nr. 2"
  | .specialCircumstances => "§ 323 Abs. 2 Nr. 3" | .warningInstead => "§ 323 Abs. 3"
  | .anticipated => "§ 323 Abs. 4"

def AnalogousGround.id : AnalogousGround → String
  | .refusal => "definitive-refusal" | .essentialTime => "essential-date" | .specialCircumstances => "special-facts"
  | .warningInstead => "warning-instead" | .anticipated => "anticipated"

def AnalogousGround.all : List AnalogousGround := [.refusal, .essentialTime, .specialCircumstances, .warningInstead, .anticipated]

structure CorrespondingCase where
  ground : AnalogousGround
  event : Occurrence
  contract : String
  counterperformance : String
  correspondenceEstablished : Evidence := .unknown
  circumstancesOfThisGroundEstablished : Evidence := .unknown
  deriving Repr

def CorrespondingCase.qualifies (other : CorrespondingCase) (context : Context) (time : Tick) : Guard := .all [
  .check "Entsprechende Anwendung betrifft genau diesen Vertrag und Gefährdungsanspruch"
    (other.contract == context.contract && other.counterperformance == context.counterperformance),
  other.event.observed time ("Tatsachen für entsprechende Anwendung · " ++ other.ground.citation) [analogousSource],
  .check "Der entsprechende Vorgang ist beim oder seit diesem Vertragsschluss aufgetreten"
    (context.formed.atTime ≤ other.event.atTime),
  fact analogousSource ("Die Voraussetzungen von " ++ other.ground.citation ++ " sind für diese Beziehung festgestellt")
    other.circumstancesOfThisGroundEstablished,
  fact analogousSource ("Rechtliche Anschlussprüfung trägt die entsprechende Anwendung von " ++ other.ground.citation ++ " auf diese Lage")
    other.correspondenceEstablished]

inductive RescissionExtent where
  | whole | affected (id : String) | unknown | disputed
  deriving Repr

structure RescissionLimits where
  extent : RescissionExtent := .unknown
  hasInterestInReceivedPart : Evidence := .unknown
  insignificantNonconformityBar : Evidence := .unknown
  claimantResponsibilityBar : Evidence := .unknown
  unassignedObstacleDuringAcceptanceDefaultBar : Evidence := .unknown
  deriving Repr

def RescissionLimits.within (limits : RescissionLimits) (partlyPerformed : Guard) : Guard := .all [
  match limits.extent with
  | .whole => .deny (.all [partlyPerformed, fact analogousSource
      "Der Vorleistungspflichtige hat ein Interesse an der rechtlich bewirkten Teilleistung" limits.hasInterestInReceivedPart])
  | .affected id => named analogousSource "Geprüfter abgrenzbarer Rücktrittsumfang" id
  | .unknown => fact analogousSource "Geprüfter Rücktrittsumfang nach § 323 Abs. 5" .unknown
  | .disputed => fact analogousSource "Geprüfter Rücktrittsumfang nach § 323 Abs. 5" .disputed,
  .deny (fact analogousSource "Ausschluss wegen unerheblicher Pflichtverletzung nach § 323 Abs. 5 Satz 2 liegt vor"
    limits.insignificantNonconformityBar),
  .deny (fact analogousSource "Alleinige oder weit überwiegende Verantwortlichkeit des Zurücktretenden im Sinne von § 323 Abs. 6 liegt vor"
    limits.claimantResponsibilityBar),
  .deny (fact analogousSource "Nicht zu vertretender Umstand während Annahmeverzugs des Zurücktretenden nach § 323 Abs. 6 liegt vor"
    limits.unassignedObstacleDuringAcceptanceDefaultBar)]

structure AcceptanceDefault where
  contract : String
  causedByNotAccepting : String
  defaultingParty : String
  period : ObservedPeriod
  legalDefaultProven : Evidence := .unknown
  deriving Repr

def AcceptanceDefault.applies (acceptance : AcceptanceDefault) (context : Context) (time : Tick) (source : String) : Guard := .all [
  .check "Der geprüfte Beklagte/Schuldner ist hinsichtlich genau der ihm gebührenden Gegenleistung im Annahmeverzug"
    (acceptance.contract == context.contract && acceptance.causedByNotAccepting == context.counterperformance &&
      acceptance.defaultingParty == context.debtor),
  acceptance.period.atTime time "Annahmeverzug bezüglich dieser Vorleistung oder Gegenleistung" source,
  .check "Annahmeverzug ist beim oder nach Vertragsschluss eingetreten" (context.formed.atTime ≤ acceptance.period.start.atTime),
  fact source "Angebot, mögliche Entbehrlichkeit und übrige Voraussetzungen des Annahmeverzugs nach §§ 293 ff. sind geprüft"
    acceptance.legalDefaultProven]

structure Lawsuit where
  id : String
  contract : String
  claimant : String
  defendant : String
  claim : String
  filed : Occurrence
  otherwiseAdmissible : Evidence := .unknown
  debtExists : Evidence := .unknown
  dutyCurrentlyDue : Evidence := .unknown
  seeksPerformanceAfterReceipt : Evidence := .unknown
  deriving Repr

def Lawsuit.qualifies (action : Lawsuit) (context : Context) (source : String) : Guard := .all [
  named source "Klagegegenstand" action.id,
  action.filed.observed context.asOf "Klage auf die geschuldete Leistung erhoben" [source],
  .check "Leistungsklage ist beim oder nach Vertragsschluss erhoben" (context.formed.atTime ≤ action.filed.atTime),
  .check "Klage betrifft den anderen Teil als Kläger und gerade die geschuldete Leistung des geprüften Schuldners"
    (action.contract == context.contract && action.claimant == context.other && action.defendant == context.debtor &&
      action.claim == context.own),
  fact source "Klage ist im Übrigen zulässig, einschließlich sonstiger Prozessvoraussetzungen" action.otherwiseAdmissible,
  fact source "Materieller Primäranspruch des Klägers im beanspruchten Umfang besteht" action.debtExists]

structure DefenceInvocation where
  event : Occurrence
  caseId : String
  actor : String
  counterperformance : String
  scopeId : String
  legallyRaised : Evidence := .unknown
  deriving Repr

def DefenceInvocation.qualifies (invocation : DefenceInvocation) (context : Context)
    (action : Lawsuit) (portion : RefusalPortion) : Guard := .all [
  .check "Beklagter erhebt gerade diese Gegenleistungseinrede bezüglich der Klage und des geprüften Leistungsteils"
    (invocation.caseId == action.id && invocation.actor == context.debtor &&
      invocation.counterperformance == context.counterperformance && invocation.scopeId == portion.id),
  invocation.event.observed context.asOf "Einrede im Prozess geltend gemacht" [concurrentActionSource],
  .check "Geltendmachung erfolgt bei oder nach Klageerhebung" (action.filed.atTime ≤ invocation.event.atTime),
  fact concurrentActionSource "Einrede im geprüften Umfang prozessual wirksam geltend gemacht" invocation.legallyRaised]

inductive JudgmentKind where
  | concurrent | afterReceipt | different | unknown | disputed
  deriving Repr

structure Judgment where
  event : Occurrence
  id : String
  contract : String
  creditor : String
  debtor : String
  adjudicatedDuty : String
  counterperformance : String
  kind : JudgmentKind
  appliesToThisEnforcementUnder274 : Evidence := .unknown
  deriving Repr

def Judgment.qualifies (judgment : Judgment) (context : Context) : Guard := .all [
  named enforcementSource "Konkret zugrunde gelegtes Urteil" judgment.id,
  judgment.event.observed context.asOf "Entscheidung tatsächlich ergangen" [enforcementSource],
  .check "Urteil ist nach Begründung dieser vertraglichen Verpflichtung ergangen" (context.formed.atTime ≤ judgment.event.atTime),
  .check "Urteil zwischen diesen Parteien zur Leistung und Gegenleistung dieses Vertrags"
    (judgment.contract == context.contract && judgment.creditor == context.other && judgment.debtor == context.debtor &&
      judgment.adjudicatedDuty == context.own && judgment.counterperformance == context.counterperformance),
  fact enforcementSource "Ergangenes Urteil gehört zum gesetzlichen Zug-um-Zug-Vollstreckungsbereich" (match judgment.kind with
    | .concurrent | .afterReceipt => judgment.appliesToThisEnforcementUnder274
    | .different => .no | .unknown => .unknown | .disputed => .disputed)]

structure Execution where
  judgment : Record Judgment := {}
  authoritiesAndProof : Evidence := .unknown
  titleClauseAndService : Evidence := .unknown
  deriving Repr

def Execution.proceduralRequirements (execution : Execution) : Guard := .all [
  fact enforcementSource "Einschlägiger Gerichtsvollzieher- oder Gerichtsweg und Nachweis nach §§ 756, 765 ZPO rechtlich bestätigt"
    execution.authoritiesAndProof,
  fact enforcementSource "Titel, gegebenenfalls Klausel und Zustellung nach §§ 704, 724, 750 ZPO und sonstige Prozessvoraussetzungen geklärt"
    execution.titleClauseAndService]

structure RescissionAct where
  id : String
  contract : String
  issuer : String
  recipient : String
  sent : Occurrence
  received : Occurrence
  expressesRescission : Evidence := .unknown
  furtherRequirements : Evidence := .unknown
  deriving Repr

def RescissionAct.qualifies (act : RescissionAct) (context : Context) : Guard := .all [
  named rescissionSource "Die tatsächlich abgegebene Rücktrittserklärung ist bezeichnet" act.id,
  .check "Der Vorleistungspflichtige erklärt gegenüber dem anderen Teil den Rücktritt von genau diesem Vertrag"
    (act.contract == context.contract && act.issuer == context.debtor && act.recipient == context.other),
  act.sent.observed context.asOf "Rücktrittserklärung abgegeben" [rescissionSource],
  act.received.observed context.asOf "Rücktrittserklärung gegenüber dem anderen Teil rechtlich zugegangen" [rescissionSource],
  .check "Rücktrittserklärung wurde bei oder nach Vertragsschluss abgegeben und ist danach oder gleichzeitig zugegangen"
    (context.formed.atTime ≤ act.sent.atTime && act.sent.atTime ≤ act.received.atTime),
  fact rescissionSource "Erklärung ist als Rücktritt für den bezeichneten Vertrag und Umfang zu verstehen" act.expressesRescission,
  fact rescissionSource "Weitere Wirksamkeitsvoraussetzungen und Ausübung gegenüber dem anderen Teil nach § 349 BGB sind geklärt"
    act.furtherRequirements]

structure Facts where
  context : Context
  refusal : RefusalPortion := {}
  performance : CounterHistory := {}
  danger : Record FinancialDanger := {}
  security : Record SecurityEvent := {}
  deadline : Record SafetyDemand := {}
  analogy : List CorrespondingCase := []
  analogyDossierComplete : Evidence := .unknown
  limits : RescissionLimits := {}
  rescissionNotice : Record RescissionAct := {}
  retainsMaturedRightDespiteLaterEvents : Evidence := .unknown
  lawsuit : Record Lawsuit := {}
  invocation : Record DefenceInvocation := {}
  acceptance : Record AcceptanceDefault := {}
  execution : Execution := {}
  deriving Repr

def Facts.completion (facts : Facts) (time : Tick) (source : String) : Guard :=
  facts.performance.shows facts.context .complete time source

def Facts.securityAt (facts : Facts) (time : Tick) : Guard :=
  facts.security.guard "Wirksam geleistete Sicherheit für die Gegenleistung" [collateralSource] (·.qualifies facts.context time)

def Facts.partial320 (facts : Facts) : Guard := .all [
  facts.performance.onlyPart facts.context facts.context.asOf goodFaithSource,
  facts.refusal.unfair]

def Facts.basic320 (facts : Facts) : Guard := .all [
  facts.context.validAt facts.context.asOf reciprocalSource,
  facts.refusal.qualifies facts.context,
  .deny (facts.context.preperformanceOfExamined concurrentSource),
  .deny (facts.completion facts.context.asOf reciprocalSource)]

def Facts.defence320 (facts : Facts) : Guard := .all [facts.basic320, .deny facts.partial320]

def Facts.multiple320 (facts : Facts) : Guard := .all [facts.defence320, facts.refusal.several]

def Facts.noGeneralCollateral320 (facts : Facts) : Guard := facts.defence320

def Facts.dangerAt (facts : Facts) (time : Tick) : Guard := .all [
  facts.context.validAt time insecuritySource,
  facts.context.preperformanceOfExamined insecuritySource,
  facts.danger.guard "Nachvertraglich erkennbar gewordene Anspruchsgefährdung" [insecuritySource]
    (·.qualifies facts.context time)]

def Facts.defence321 (facts : Facts) (time : Tick) : Guard := .all [facts.dangerAt time,
  .deny (facts.completion time inKindSource), .deny (facts.securityAt time)]

def Facts.set321 (facts : Facts) (test : SafetyDemand → Guard) : Guard :=
  facts.deadline.guard "Frist zur Gegenleistung oder Sicherheitsleistung Zug um Zug" [settingSource] fun demand => .all [
    demand.qualifies facts.context, facts.defence321 demand.delivered.atTime, test demand]

def Facts.frustrated321 (facts : Facts) (demand : SafetyDemand) : Guard := .all [
  demand.last.passed demand.delivered.atTime facts.context.asOf "Angemessene Frist für Gegenleistung oder Sicherheit" [rescissionSource],
  match demand.last.last with
  | none => fact rescissionSource "Letzte zulässige Zeitmarke für beide Erfüllungswege bestimmt" .unknown
  | some cutoff => facts.defence321 cutoff]

def Facts.limitsOfRescission (facts : Facts) (time : Tick) : Guard := facts.limits.within
  (facts.performance.onlyPart facts.context time analogousSource)

def Facts.rescissionMatured (facts : Facts) : Guard := facts.set321 fun demand => .all [facts.frustrated321 demand,
  match demand.last.last with
  | none => fact rescissionSource "Stichtag für den Umfang des mit Fristablauf entstehenden Rücktrittsrechts" .unknown
  | some cutoff => facts.limitsOfRescission cutoff]

def Facts.rescission321 (facts : Facts) : Guard := .all [facts.rescissionMatured,
  .any [.all [facts.defence321 facts.context.asOf, facts.limitsOfRescission facts.context.asOf],
    fact rescissionSource "Nachträgliche Entwicklung ist im Hinblick auf den Fortbestand des bereits entstandenen Rücktrittsrechts eigens geprüft"
      facts.retainsMaturedRightDespiteLaterEvents]]

def Facts.analogy321 (facts : Facts) (ground : AnalogousGround) : Guard := .all [
  facts.defence321 facts.context.asOf, facts.limitsOfRescission facts.context.asOf,
  .any [.any ((facts.analogy.filter (·.ground == ground)).map (·.qualifies facts.context facts.context.asOf)),
    fact analogousSource ("Weitere maßgebliche rechtliche Feststellung für " ++ ground.citation) (absentEvidence facts.analogyDossierComplete)]]

def Facts.exercised321 (facts : Facts) : Guard :=
  facts.rescissionNotice.guard "Bestimmte Rücktrittserklärung gegenüber dem anderen Teil" [rescissionSource] fun act =>
    let atReceipt := { facts with context := { facts.context with asOf := act.received.atTime } }
    .all [act.qualifies facts.context,
      .any [atReceipt.rescission321, .any (AnalogousGround.all.map atReceipt.analogy321)]]

def Facts.acceptanceAt (facts : Facts) (time : Tick) (source : String) : Guard :=
  facts.acceptance.guard "Annahmeverzug gerade hinsichtlich der bezeichneten Gegenleistung" [source]
    (·.applies facts.context time source)

def Facts.concurrentJudgment (facts : Facts) : Guard := .all [facts.defence320,
  facts.lawsuit.guard "Erhobene Leistungsklage" [concurrentActionSource] fun action => .all [
    action.qualifies facts.context concurrentActionSource,
    fact concurrentActionSource "Die in der Klage verfolgte Leistung ist im geprüften Umfang fällig" action.dutyCurrentlyDue,
    .check "Verfolgter Leistungsteil und Einrede betreffen den Leistungsempfänger dieser Klage"
      (facts.refusal.toWhom == action.claimant),
    facts.invocation.guard "Geltendmachung der bestehenden Einrede durch den Beklagten" [concurrentActionSource]
      (·.qualifies facts.context action facts.refusal)]]

def Facts.suesAfterReceiving (facts : Facts) : Guard := .all [
  facts.context.validAt facts.context.asOf priorActionSource,
  facts.context.preperformanceOfOther priorActionSource,
  facts.lawsuit.guard "Klage des Vorleistungspflichtigen" [priorActionSource] fun action => .all [
    action.qualifies facts.context priorActionSource,
    fact priorActionSource "Beantragt ist Leistung nach Empfang der Gegenleistung" action.seeksPerformanceAfterReceipt,
    facts.acceptanceAt action.filed.atTime priorActionSource]]

def Facts.withoutOwnPerformance (facts : Facts) : Guard := .all [
  facts.context.validAt facts.context.asOf enforcementSource,
  facts.execution.judgment.guard "Tatsächlich ergangenes einschlägiges Urteil" [enforcementSource]
    (·.qualifies facts.context),
  facts.acceptanceAt facts.context.asOf enforcementSource]

def Facts.executionRequirementsMet (facts : Facts) : Guard := .all [
  facts.withoutOwnPerformance, facts.execution.proceduralRequirements]

inductive Effect where
  | reciprocalDefence | severalRecipients | priorityBlocks320 | noGeneralSecurityRule | badFaithBarsPortion
  | insecurityDefence | fulfilledEndsDefence | securityEndsDefence | deadlinePermitted | properDeadlineSet
  | rescissionMatured | rescissionAfterDeadline | rescissionByAnalogy (ground : AnalogousGround) | rescissionExercised
  | judgmentConcurrent | claimAfterReceipt | withoutOwnPerformance | proceduralExecution
  deriving Repr

def Effect.render : Effect → String
  | .reciprocalDefence => "Leistung kann im geprüften Umfang bis zur Bewirkung der Gegenleistung verweigert werden."
  | .severalRecipients => "Der ihm gebührende Teil darf gegenüber dem bezeichneten einzelnen Leistungsempfänger bis zur Bewirkung der ganzen Gegenleistung verweigert werden."
  | .priorityBlocks320 => "Eigene Vorleistungspflicht schließt in dieser Beziehung die Einrede aus § 320 Abs. 1 Satz 1 aus."
  | .noGeneralSecurityRule => "Die Abwendungsregel des § 273 Abs. 3 greift für diese Einrede nicht ein."
  | .badFaithBarsPortion => "Bei nur teilweise bewirkter Gegenleistung ist Verweigerung im geprüften Umfang wegen Treu und Glauben gesperrt."
  | .insecurityDefence => "Der Vorleistungspflichtige kann die eigene Leistung wegen nachvertraglich erkennbarer Anspruchsgefährdung verweigern."
  | .fulfilledEndsDefence => "Bewirkte Gegenleistung lässt die Unsicherheitseinrede in dieser Beziehung entfallen."
  | .securityEndsDefence => "Tatsächlich und wirksam geleistete Sicherheit lässt die Unsicherheitseinrede in dieser Beziehung entfallen."
  | .deadlinePermitted => "Der Vorleistungspflichtige darf eine angemessene Frist für Gegenleistung oder Sicherheit nach Wahl des anderen Teils Zug um Zug bestimmen."
  | .properDeadlineSet => "Eine konkrete angemessene Frist mit Wahlrecht des anderen Teils und Zug-um-Zug-Verknüpfung ist im geprüften Umfang gesetzt."
  | .rescissionMatured => "Mit erfolglosem Ablauf der ordnungsgemäßen Frist ist unter den sonstigen geprüften Voraussetzungen ein Rücktrittsrecht entstanden."
  | .rescissionAfterDeadline => "Nach erfolglosem Fristablauf kann der Vorleistungspflichtige im geprüften Umfang vom Vertrag zurücktreten."
  | .rescissionByAnalogy ground => "Konkreter Rücktrittszugang nach § 321 Abs. 2 über die rechtlich belegte entsprechende Anwendung von " ++ ground.citation ++ "."
  | .rescissionExercised => "Das geprüfte Rücktrittsrecht wurde durch die dem anderen Teil zugegangene Rücktrittserklärung ausgeübt."
  | .judgmentConcurrent => "Die Geltendmachung führt im geprüften Umfang zur Verurteilung zur Erfüllung Zug um Zug."
  | .claimAfterReceipt => "Der vorleistungspflichtige Kläger kann wegen Annahmeverzugs auf Leistung nach Empfang der Gegenleistung klagen."
  | .withoutOwnPerformance => "Für das bezeichnete Urteil steht die noch nicht bewirkte eigene Leistung der Vollstreckung nach § 322 Abs. 3 und § 274 Abs. 2 im geprüften Umfang nicht entgegen."
  | .proceduralExecution => "Die getrennt geprüften vollstreckungsrechtlichen Voraussetzungen sind zusätzlich belegt."

def Facts.branch (facts : Facts) (id : String) (sources : List String) (effect : Effect) (path : Guard)
    (time : Option Tick := none) : Branch Effect := ⟨id, sources, facts.context.own, effect, path, time⟩

def Facts.refusalRules (facts : Facts) : List (Branch Effect) :=
  [facts.branch "withhold-under-320" [reciprocalSource, concurrentSource, goodFaithSource] .reciprocalDefence facts.defence320,
   facts.branch "each-share-until-whole-counterperformance" [recipientsSource, goodFaithSource] .severalRecipients facts.multiple320,
   facts.branch "prior-performance-bars-320" [concurrentSource] .priorityBlocks320
     (.all [facts.context.validAt facts.context.asOf concurrentSource, facts.context.preperformanceOfExamined concurrentSource]),
   facts.branch "no-general-security-abatement" [securitySource] .noGeneralSecurityRule facts.noGeneralCollateral320,
   facts.branch "partial-good-faith-bars-320" [goodFaithSource] .badFaithBarsPortion (.all [facts.basic320, facts.partial320])]

def Facts.insecurityRules (facts : Facts) : List (Branch Effect) :=
  let now := facts.context.asOf
  [facts.branch "insecurity-defence" [insecuritySource, inKindSource, collateralSource] .insecurityDefence (facts.defence321 now),
   facts.branch "insecurity-ended-by-fulfilment" [inKindSource] .fulfilledEndsDefence
     (.all [facts.dangerAt now, facts.completion now inKindSource]),
   facts.branch "insecurity-ended-by-security" [collateralSource] .securityEndsDefence
     (.all [facts.dangerAt now, facts.securityAt now]),
   facts.branch "may-set-safety-deadline" [settingSource] .deadlinePermitted (facts.defence321 now),
   facts.branch "proper-safety-deadline-set" [settingSource] .properDeadlineSet (facts.set321 (fun _ => .top))
     (facts.deadline.selected.map (·.delivered.atTime)),
   facts.branch "rescission-matured-after-safety-deadline" [rescissionSource, analogousSource] .rescissionMatured facts.rescissionMatured,
   facts.branch "rescission-after-safety-deadline" [rescissionSource, analogousSource] .rescissionAfterDeadline facts.rescission321,
   facts.branch "rescission-exercised" [rescissionSource, analogousSource] .rescissionExercised facts.exercised321
     (facts.rescissionNotice.selected.map (·.received.atTime))] ++
  (AnalogousGround.all.map fun ground => facts.branch ("rescission-analogous-" ++ ground.id) [analogousSource]
    (.rescissionByAnalogy ground) (facts.analogy321 ground))

def Facts.procedureRules (facts : Facts) : List (Branch Effect) :=
  [facts.branch "concurrent-judgment" [concurrentActionSource] .judgmentConcurrent facts.concurrentJudgment,
   facts.branch "prior-performing-claimant-action" [priorActionSource] .claimAfterReceipt facts.suesAfterReceiving,
   facts.branch "enforcement-without-own-performance" [enforcementSource] .withoutOwnPerformance facts.withoutOwnPerformance,
   facts.branch "enforcement-procedures-proven" [enforcementSource] .proceduralExecution facts.executionRequirementsMet]

def Facts.rules (facts : Facts) : List (Branch Effect) := facts.refusalRules ++ facts.insecurityRules ++ facts.procedureRules

def Facts.finding (facts : Facts) (id : String) (sign : Bool := true) : Bool :=
  facts.rules.any fun branch => branch.id == id && branch.guard.established sign

def Facts.openFinding (facts : Facts) (id : String) : Bool :=
  facts.rules.any fun branch => branch.id == id && !branch.supported && !branch.guard.established false

end GermanLegalLean.BGB.ReciprocalDefences

namespace GermanLegalLean.BGB.ReciprocalDefences

open GermanLegalLean.BGB.PerformanceBreach (Occurrence Record)

theorem same_role_cannot_support_both_defences (facts : Facts) :
    ¬ (facts.defence320.Holds true ∧ (facts.defence321 facts.context.asOf).Holds true) := by
  intro ⟨under320, under321⟩
  change facts.basic320.Holds true ∧ facts.partial320.Holds false at under320
  have base320 := under320.1
  change (facts.context.validAt facts.context.asOf reciprocalSource).Holds true ∧
    (facts.refusal.qualifies facts.context).Holds true ∧
    (facts.context.preperformanceOfExamined concurrentSource).Holds false ∧
    (facts.completion facts.context.asOf reciprocalSource).Holds false at base320
  change (facts.dangerAt facts.context.asOf).Holds true ∧
    (facts.completion facts.context.asOf inKindSource).Holds false ∧
    (facts.securityAt facts.context.asOf).Holds false at under321
  have base321 := under321.1
  change (facts.context.validAt facts.context.asOf insecuritySource).Holds true ∧
    (facts.context.preperformanceOfExamined insecuritySource).Holds true ∧ _ at base321
  have absentOrder : facts.context.order.firstByExamined = .no := base320.2.2.1
  have presentOrder : facts.context.order.firstByExamined = .yes := base321.2.1
  rw [absentOrder] at presentOrder
  cases presentOrder

namespace Examples

def seen (label : String) (time : Tick) : Occurrence := ⟨label, time, .yes⟩
def recorded (value : α) : Record α := ⟨some value, .yes⟩
def absent : Record α := { closed := .yes }

def context (order : Order := .together) (time : Tick := 25) : Context :=
  ⟨"Vertrag V", "A", "B", "Leistung L", "Gegenleistung G", seen "Vertragsschluss" 8, time,
    .yes, .yes, .yes, .yes, order⟩

def refuses : RefusalPortion := ⟨"Bezeichneter Anteil L1", "B", ["B"], .yes, .yes, .yes, .no⟩

def complete (time : Tick) : CounterEvent :=
  ⟨seen "Gegenleistung rechtlich voll bewirkt" time, "Vertrag V", "Gegenleistung G", .complete⟩

def partPerformance (time : Tick) : CounterEvent :=
  ⟨seen "Gegenleistung teilweise bewirkt" time, "Vertrag V", "Gegenleistung G", .onlyPart⟩

def secured (time : Tick) : SecurityEvent :=
  ⟨seen "Rechtlich ausreichende Sicherheit geleistet" time, "Vertrag V", "Gegenleistung G", .yes, .yes⟩

def base : Facts := {
  context := context, refusal := refuses, performance := ⟨[], .yes⟩,
  deadline := absent, analogyDossierComplete := .yes, rescissionNotice := absent,
  security := absent, lawsuit := absent, invocation := absent, danger := absent, acceptance := absent,
  execution := { judgment := absent } }

def several : Facts := { base with refusal := { refuses with owedRecipients := ["B", "C"] } }

def partialCase (inBadFaith : Evidence) : Facts := { base with
  performance := ⟨[partPerformance 15], .yes⟩,
  refusal := { refuses with inBadFaithIfWithheldAfterPartPerformance := inBadFaith } }

def danger : FinancialDanger := ⟨"Vertrag V", "Gegenleistung G",
  ⟨seen "Nach Vertragsschluss erkennbare konkrete Anspruchsgefährdung" 12, some 35, .yes, .no⟩, .yes, .yes⟩

def limits : RescissionLimits := ⟨.whole, .no, .no, .no, .no⟩

def riskCase (risk : FinancialDanger := danger) : Facts := { base with
  context := context .examinedPartyFirst, danger := recorded risk, limits }

def proper : SafetyDemand := ⟨"Fristsetzung E", "Vertrag V", "Gegenleistung G", "A", "B",
  seen "Fristsetzung zugegangen" 14, .yes, .yes, .yes, .yes, .yes, ⟨some 20, .yes⟩⟩

def noticeCase (demand : SafetyDemand := proper) : Facts := { riskCase with deadline := recorded demand }

def latePart : Facts := { noticeCase with
  performance := ⟨[partPerformance 22], .yes⟩, limits := { limits with hasInterestInReceivedPart := .yes } }

def correspondence (basis : AnalogousGround) (legal : Evidence := .yes) : Facts := { riskCase with
  analogy := [⟨basis, seen "Rechtlich zugeordneter Anschlussbefund" 15, "Vertrag V", "Gegenleistung G", legal, .yes⟩] }

def outgoing : RescissionAct := ⟨"Rücktrittserklärung R", "Vertrag V", "A", "B",
  seen "Rücktritt erklärt" 21, seen "Rücktritt dem anderen Teil zugegangen" 22, .yes, .yes⟩

def actualRescission : Facts := { noticeCase with rescissionNotice := recorded outgoing }

def filed : Lawsuit := ⟨"Leistungsklage K", "Vertrag V", "B", "A", "Leistung L",
  seen "Klage erhoben" 16, .yes, .yes, .yes, .no⟩

def pleaded : DefenceInvocation := ⟨seen "Einrede geltend gemacht" 18, "Leistungsklage K", "A",
  "Gegenleistung G", "Bezeichneter Anteil L1", .yes⟩

def litigation : Facts := { base with lawsuit := recorded filed, invocation := recorded pleaded }

def acceptance : AcceptanceDefault := ⟨"Vertrag V", "Gegenleistung G", "A",
  ⟨seen "Annahmeverzug bezüglich der Gegenleistung" 13, some 35, .yes, .no⟩, .yes⟩

def priorClaim : Facts := { base with
  context := context .counterpartyFirst,
  lawsuit := recorded { filed with seeksPerformanceAfterReceipt := .yes, dutyCurrentlyDue := .no },
  acceptance := recorded acceptance }

def adjudicated : Judgment := ⟨seen "Urteil tatsächlich ergangen" 19, "Urteil U", "Vertrag V", "B", "A",
  "Leistung L", "Gegenleistung G", .concurrent, .yes⟩

def enforced (procedural : Evidence) : Facts := { litigation with
  acceptance := recorded acceptance,
  execution := { judgment := recorded adjudicated, authoritiesAndProof := procedural, titleClauseAndService := .yes } }

end Examples

open Examples

theorem defence_needs_order_and_nonfulfilment :
    base.finding "withhold-under-320" = true ∧
    (riskCase).finding "withhold-under-320" false = true ∧
    (riskCase).finding "prior-performance-bars-320" = true ∧
    ({base with performance := ⟨[complete 17], .yes⟩} : Facts).finding "withhold-under-320" false = true ∧
    ({base with performance := {}} : Facts).openFinding "withhold-under-320" = true ∧
    Facts.finding ({base with context := { context with mutualExchangeForTheseObligations := .no }} : Facts)
      "withhold-under-320" false = true := by decide

theorem recipients_and_good_faith_are_scope_bound :
    several.finding "each-share-until-whole-counterperformance" = true ∧
    Facts.finding ({several with refusal := { several.refusal with toWhom := "D" }} : Facts)
      "each-share-until-whole-counterperformance" false = true ∧
    (partialCase .yes).finding "partial-good-faith-bars-320" = true ∧
    (partialCase .yes).finding "withhold-under-320" false = true ∧
    (partialCase .no).finding "withhold-under-320" = true ∧
    (partialCase .unknown).openFinding "withhold-under-320" = true ∧
    Facts.finding {several with
      performance := ⟨[partPerformance 15], .yes⟩,
      refusal := { several.refusal with inBadFaithIfWithheldAfterPartPerformance := .yes }}
      "each-share-until-whole-counterperformance" false = true := by decide

theorem security_differs_under_320_and_321 :
    ({base with security := recorded (secured 17)} : Facts).finding "withhold-under-320" = true ∧
    ({base with security := recorded (secured 17)} : Facts).finding "no-general-security-abatement" = true ∧
    ({riskCase with security := recorded (secured 17)} : Facts).finding "insecurity-ended-by-security" = true ∧
    ({riskCase with security := recorded (secured 17)} : Facts).finding "insecurity-defence" false = true ∧
    Facts.finding ({riskCase with security := recorded { secured 17 with actuallyFurnished := .no }} : Facts)
      "insecurity-defence" = true ∧
    ({riskCase with performance := ⟨[complete 17], .yes⟩} : Facts).finding "insecurity-ended-by-fulfilment" = true := by decide

theorem danger_needs_later_recognizability_and_cause :
    (riskCase).finding "insecurity-defence" = true ∧
    Facts.finding (riskCase { danger with whenRecognizable := {danger.whenRecognizable with start := seen "Schon erkennbare Gefahr" 7} })
      "insecurity-defence" false = true ∧
    (riskCase { danger with causedByOtherInability := .no }).finding "insecurity-defence" false = true ∧
    (riskCase { danger with causedByOtherInability := .unknown }).openFinding "insecurity-defence" = true ∧
    Facts.finding (riskCase { danger with whenRecognizable := {danger.whenRecognizable with knownThrough := some 19} })
      "insecurity-defence" false = true := by decide

theorem deadline_preserves_choice_and_timing :
    (noticeCase).finding "proper-safety-deadline-set" = true ∧
    (noticeCase {proper with otherCanChooseSecurity := .no}).finding "proper-safety-deadline-set" false = true ∧
    (noticeCase {proper with offersOwnPerformanceInExchange := .no}).finding "proper-safety-deadline-set" false = true ∧
    (noticeCase {proper with delivered := seen "Zu früh vor erkennbarem Risiko" 10}).finding "proper-safety-deadline-set" false = true ∧
    ({noticeCase with security := recorded (secured 17)} : Facts).finding "proper-safety-deadline-set" = true ∧
    ({noticeCase with security := recorded (secured 17)} : Facts).finding "rescission-after-safety-deadline" false = true ∧
    ({noticeCase with performance := ⟨[complete 20], .yes⟩} : Facts).finding "rescission-after-safety-deadline" false = true := by decide

theorem rescission_maturity_and_exercise_are_distinct :
    (noticeCase).finding "rescission-matured-after-safety-deadline" = true ∧
    (noticeCase).finding "rescission-exercised" false = true ∧
    actualRescission.finding "rescission-exercised" = true ∧
    Facts.finding ({actualRescission with rescissionNotice := recorded { outgoing with recipient := "C" }} : Facts)
      "rescission-exercised" false = true ∧
    Facts.finding ({actualRescission with rescissionNotice := recorded { outgoing with received := seen "Zugang vor Fristablauf" 19 }} : Facts)
      "rescission-exercised" false = true ∧
    ({noticeCase with performance := ⟨[complete 22], .yes⟩} : Facts).finding "rescission-matured-after-safety-deadline" = true ∧
    ({noticeCase with performance := ⟨[complete 22], .yes⟩} : Facts).openFinding "rescission-after-safety-deadline" = true ∧
    latePart.finding "rescission-matured-after-safety-deadline" = true ∧
    latePart.openFinding "rescission-after-safety-deadline" = true ∧
    ({latePart with retainsMaturedRightDespiteLaterEvents := .yes} : Facts).finding "rescission-after-safety-deadline" = true := by decide

theorem corresponding_section_323_is_separate_and_limited :
    (correspondence .refusal).finding "rescission-analogous-definitive-refusal" = true ∧
    (correspondence .essentialTime).finding "rescission-analogous-essential-date" = true ∧
    (correspondence .specialCircumstances).finding "rescission-analogous-special-facts" = true ∧
    (correspondence .warningInstead).finding "rescission-analogous-warning-instead" = true ∧
    (correspondence .anticipated).finding "rescission-analogous-anticipated" = true ∧
    (correspondence .refusal .unknown).openFinding "rescission-analogous-definitive-refusal" = true ∧
    Facts.finding ({noticeCase with limits := { limits with claimantResponsibilityBar := .yes }} : Facts)
      "rescission-after-safety-deadline" false = true ∧
    Facts.finding {noticeCase with
      performance := ⟨[partPerformance 15], .yes⟩, limits := { limits with hasInterestInReceivedPart := .yes }}
      "rescission-after-safety-deadline" false = true := by decide

theorem lawsuit_invocation_and_prior_performance :
    litigation.finding "concurrent-judgment" = true ∧
    ({litigation with invocation := absent} : Facts).finding "concurrent-judgment" false = true ∧
    ({litigation with invocation := {}} : Facts).openFinding "concurrent-judgment" = true ∧
    Facts.finding ({litigation with invocation := recorded { pleaded with scopeId := "Anderer Umfang" }} : Facts)
      "concurrent-judgment" false = true ∧
    priorClaim.finding "prior-performing-claimant-action" = true ∧
    ({priorClaim with acceptance := absent} : Facts).finding "prior-performing-claimant-action" false = true ∧
    ({priorClaim with context := context .together} : Facts).finding "prior-performing-claimant-action" false = true := by decide

theorem enforcement_needs_judgment_and_default :
    (enforced .unknown).finding "enforcement-without-own-performance" = true ∧
    (enforced .unknown).openFinding "enforcement-procedures-proven" = true ∧
    (enforced .yes).finding "enforcement-procedures-proven" = true ∧
    (enforced .no).finding "enforcement-procedures-proven" false = true ∧
    litigation.finding "enforcement-without-own-performance" false = true ∧
    Facts.finding ({enforced .yes with acceptance := recorded { acceptance with causedByNotAccepting := "Eine andere Pflicht" }} : Facts)
      "enforcement-without-own-performance" false = true := by decide

private def exampleCase (id description : String) (facts : Facts) (issues : List String := []) : PackageCase :=
  ⟨"GS-" ++ id, description, facts.rules.map (·.map Effect.render), some facts.context.asOf, [], issues⟩

def package : Package := ⟨"reciprocal-defences", "§§ 320–322 BGB – Gegenleistungseinreden und Zug-um-Zug-Rechtsfolgen",
  [exampleCase "reciprocal-no-performance" "Gegenseitiger Vertrag mit fälliger Gegenleistung. Keine Vorleistungspflicht und die Gegenleistung wurde nach vollständiger Akte noch nicht bewirkt." base,
   exampleCase "reciprocal-uncoupled" "Die bezeichneten Ansprüche bestehen, stehen aber ausdrücklich nicht im Gegenseitigkeitsverhältnis." {base with context := { context with mutualExchangeForTheseObligations := .no }},
   exampleCase "reciprocal-fulfilled" "Geschuldete Gegenleistung ist rechtlich im gesamten Umfang bewirkt." {base with performance := ⟨[complete 17], .yes⟩},
   exampleCase "reciprocal-fulfilment-open" "Ob eine Leistung zur Erfüllung der Gegenpflicht bewirkt wurde, ist offen." {base with performance := {}},
   exampleCase "reciprocal-prior-performance" "A ist zur Vorleistung verpflichtet. Eine nachvertraglich erkennbare Gefährdung wird getrennt geprüft." riskCase,
   exampleCase "recipient-several" "B und C sind Leistungsempfänger. Geprüft wird die Verweigerung gerade des B zustehenden Teils bis zur ganzen Gegenleistung." several,
   exampleCase "recipient-outsider" "D gehört ausdrücklich nicht zum Kreis der Leistungsempfänger." {several with refusal := { several.refusal with toWhom := "D" }},
   exampleCase "partial-in-good-faith" "B hat einen Teil der Gegenleistung bewirkt. A verweigert im bezeichneten Umfang ohne Verletzung von Treu und Glauben." (partialCase .no),
   exampleCase "partial-bad-faith" "B hat teilweise bewirkt. Leistung im bezeichneten Umfang zu verweigern verstößt gegen Treu und Glauben." (partialCase .yes),
   exampleCase "partial-good-faith-open" "Teilbewirkung steht fest. Zumutbarer Umfang der Verweigerung ist offen." (partialCase .unknown),
   exampleCase "partial-several-scope-barred" "§ 320 Abs. 2 begrenzt im bezeichneten Teilumfang auch den Mehrpersonenfall." {several with
     performance := ⟨[partPerformance 15], .yes⟩, refusal := { several.refusal with inBadFaithIfWithheldAfterPartPerformance := .yes }},
   exampleCase "security-under-320" "B hat eine Sicherheit geleistet, obwohl keine Vorleistungspflicht von A besteht. § 273 Abs. 3 ist auf diese Einrede nicht anwendbar." {base with security := recorded (secured 17)},
   exampleCase "late-visible-danger" "A muss vorleisten. Nach Vertragsschluss wird erkennbar, dass mangelnde Leistungsfähigkeit von B gerade die Gegenleistung gefährdet." riskCase,
   exampleCase "danger-already-visible" "Beim festgestellten Vertragsschluss war die konkrete Gefährdung bereits erkennbar." (riskCase { danger with whenRecognizable := {danger.whenRecognizable with start := seen "Gefahr schon zuvor sichtbar" 7} }),
   exampleCase "danger-other-cause" "Die festgestellte Gefahr beruht nicht auf mangelnder Leistungsfähigkeit des anderen Teils." (riskCase { danger with causedByOtherInability := .no }),
   exampleCase "danger-cause-open" "Der Zusammenhang mit der mangelnden Leistungsfähigkeit des anderen Teils ist offen." (riskCase { danger with causedByOtherInability := .unknown }),
   exampleCase "danger-ended" "Die Gefährdung besteht nach der letzten positiv belegten Zeitmarke t19 ausdrücklich nicht mehr." (riskCase { danger with whenRecognizable := {danger.whenRecognizable with knownThrough := some 19} }),
   exampleCase "insecurity-secured" "Eine ausreichende und wirksame Sicherheit für genau diesen Anspruch ist tatsächlich geleistet." {riskCase with security := recorded (secured 17)},
   exampleCase "insecurity-security-offered" "B hat ausreichende Sicherheit lediglich angeboten. Ihre tatsächliche Leistung ist ausdrücklich verneint." {riskCase with security := recorded { secured 17 with actuallyFurnished := .no }},
   exampleCase "insecurity-fulfilled" "B bewirkt die dem Vorleistungspflichtigen zustehende Gegenleistung vollständig." {riskCase with performance := ⟨[complete 17], .yes⟩},
   exampleCase "deadline-two-choices" "A setzt bei t14 eine angemessene Frist bis t20. B kann gegen Leistung von A entweder erfüllen oder Sicherheit leisten. Frist bleibt erfolglos." noticeCase,
   exampleCase "deadline-without-security-choice" "Die Erklärung nimmt B die Alternative, Sicherheit zu leisten." (noticeCase {proper with otherCanChooseSecurity := .no}),
   exampleCase "deadline-without-concurrent-offer" "Die Frist enthält ausdrücklich keine Verknüpfung Zug um Zug mit der eigenen Leistung." (noticeCase {proper with offersOwnPerformanceInExchange := .no}),
   exampleCase "deadline-before-risk" "Die Erklärung ging zu, bevor die Gefahr erkennbar wurde." (noticeCase {proper with delivered := seen "Zu früher Zugang" 10}),
   exampleCase "deadline-expires-later" "Bei t20 ist die letzte rechtlich zulässige Zeitmarke für beide Erfüllungswege gerade erreicht." {noticeCase with context := context .examinedPartyFirst 20},
   exampleCase "deadline-secured-before-expiry" "Bei Fristsetzung fehlte die Sicherheit. Wirksame Sicherheit wurde vor Ablauf bei t17 geleistet." {noticeCase with security := recorded (secured 17)},
   exampleCase "deadline-counter-at-last-mark" "Die volle Gegenleistung ist bei der letzten zulässigen Zeitmarke t20 bewirkt." {noticeCase with performance := ⟨[complete 20], .yes⟩},
   exampleCase "late-performance-effect-open" "Die Frist war erfolglos. Danach wurde die Gegenleistung bewirkt. Der Fortbestand des entstandenen Rücktrittsrechts wurde nicht gesondert beurteilt." {noticeCase with performance := ⟨[complete 22], .yes⟩},
   exampleCase "late-partial-performance" "Ein Teil der Gegenleistung, an dem Interesse besteht, wird erst nach erfolglosem Fristablauf bewirkt. Entstehung und aktueller Umfang werden getrennt geprüft." latePart,
   exampleCase "late-partial-effect-assessed" "Die spätere Teilbewirkung und das bestehende Teilinteresse wurden ausdrücklich auch im Hinblick auf den Fortbestand des entstandenen Rechts beurteilt."
     {latePart with retainsMaturedRightDespiteLaterEvents := .yes},
   exampleCase "rescission-announced" "A erklärt den Rücktritt nach Ablauf und übt das bestehende Recht durch rechtlichen Zugang gegenüber B aus." actualRescission,
   exampleCase "rescission-wrong-recipient" "A erklärt den Rücktritt nach Fristablauf gegenüber einer außenstehenden Person." {actualRescission with rescissionNotice := recorded {outgoing with recipient := "C"}},
   exampleCase "rescission-premature" "Rücktrittserklärung wurde bei t18 abgegeben und ging bei t19 zu. Die Frist endet erst mit Ablauf der Zeitmarke t20." {actualRescission with
     rescissionNotice := recorded {outgoing with sent := seen "Abgabe t18" 18, received := seen "Zugang t19" 19}},
   exampleCase "analogy-definitive-refusal" "Im konkreten Verhältnis ist der entsprechend anzuwendende Weg über ernsthafte endgültige Verweigerung rechtlich festgestellt." (correspondence .refusal),
   exampleCase "analogy-essential-date" "Die entsprechende Anwendung des qualifizierten Fixtermins ist als Anschlussentscheidung festgestellt." (correspondence .essentialTime),
   exampleCase "analogy-special-facts" "Die in diesem Fall entsprechend tragenden besonderen Umstände wurden gesondert festgestellt." (correspondence .specialCircumstances),
   exampleCase "analogy-warning" "Die in entsprechender Anwendung zulässige Abmahnung wird als Ersatzvorgang rechtlich bejaht." (correspondence .warningInstead),
   exampleCase "analogy-anticipated" "Voraussetzungen eines vorzeitigen Rücktritts sind in entsprechender Anwendung rechtlich festgestellt." (correspondence .anticipated),
   exampleCase "analogy-open" "Ob § 323 Abs. 2 Nr. 1 die gegebene Lage entsprechend erfasst, ist nicht geklärt." (correspondence .refusal .unknown),
   exampleCase "rescission-responsibility-bar" "Entsprechende Anwendung von § 323 Abs. 6 sperrt den Rücktritt wegen feststehender eigener Verantwortlichkeit." {noticeCase with limits := { limits with claimantResponsibilityBar := .yes }},
   exampleCase "rescission-interest-in-part" "Der Vorleistungspflichtige hat ein rechtlich festgestelltes Interesse an der bereits bewirkten Teilleistung. Geprüft ist der Rücktritt vom ganzen Vertrag." {noticeCase with
     performance := ⟨[partPerformance 15], .yes⟩, limits := { limits with hasInterestInReceivedPart := .yes }},
   exampleCase "concurrent-judgment" "B klagt auf die fällige Leistung. Beklagter A erhebt rechtlich wirksam die bestehende Einrede für genau den eingeklagten Umfang." litigation,
   exampleCase "no-defence-invoked" "Die Gegenleistungseinrede besteht, wurde aber im Prozess ausdrücklich nicht geltend gemacht." {litigation with invocation := absent},
   exampleCase "invocation-open" "Ob A die Einrede prozessual geltend gemacht hat, ist offen." {litigation with invocation := {}},
   exampleCase "invocation-other-scope" "Die Einredeerklärung betrifft einen anderen Umfang als die Klage." {litigation with invocation := recorded { pleaded with scopeId := "Anderer Umfang" }},
   exampleCase "preperforming-plaintiff" "Kläger B muss vorleisten. Beklagter A befindet sich mit dieser Vorleistung bei Klageerhebung im Annahmeverzug." priorClaim,
   exampleCase "preperforming-no-acceptance-default" "B muss vorleisten. Annahmeverzug von A ist im vollständigen Fall nicht belegt." {priorClaim with acceptance := absent},
   exampleCase "claimant-not-prior-debtor" "Annahmeverzug ist belegt. B ist aber nicht zur Vorleistung verpflichtet." {priorClaim with context := context .together},
   exampleCase "enforcement-proof-open" "Ein einschlägiges ergangenes Urteil und Annahmeverzug sind belegt. Die getrennten ZPO-Voraussetzungen sind offen." (enforced .unknown),
   exampleCase "enforcement-proven" "Ergangenes Urteil, Annahmeverzug und gesonderte prozessuale Voraussetzungen des geprüften Vollstreckungswegs sind belegt." (enforced .yes),
   exampleCase "enforcement-proof-no" "Der materielle Befund zu § 274 Abs. 2 besteht. Die prozessuale Nachweisvoraussetzung ist ausdrücklich nicht erfüllt." (enforced .no),
   exampleCase "enforcement-no-judgment" "Ein materieller Weg zur Verurteilung ist belegt. Ein tatsächlich ergangenes Urteil liegt nicht vor." litigation,
   exampleCase "enforcement-default-unrelated" "Die im Vollstreckungsfall behauptete Annahmeverzögerung betrifft ausdrücklich eine andere Pflicht." {enforced .yes with acceptance := recorded { acceptance with causedByNotAccepting := "Eine andere Pflicht" }}]⟩

end GermanLegalLean.BGB.ReciprocalDefences
