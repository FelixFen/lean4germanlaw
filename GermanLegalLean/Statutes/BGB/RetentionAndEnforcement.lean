import GermanLegalLean.Statutes.BGB.PerformancePlaceAndTime

namespace GermanLegalLean.BGB.RetentionAndEnforcement

open CreditorDefault (PerformanceEvent)
open PerformanceBreach (Occurrence Record)
open PerformancePlaceAndTime (Case)

abbrev sameRelationSource := "bgb.273.1.1.retention-for-due-connected-counterclaim"
abbrev expenseSource := "bgb.273.2.1.retention-for-expenditure-on-thing"
abbrev damageSource := "bgb.273.2.1.retention-for-damage-by-thing"
abbrev tortSource := "bgb.273.2.1.intentional-tort-excludes-retention-on-object"
abbrev securitySource := "bgb.273.3.1.provision-of-security-averts-retention"
abbrev suretySource := "bgb.273.3.2.surety-excluded-as-security"
abbrev judgmentSource := "bgb.274.1.1.judgment-against-receipt-of-counterperformance"
abbrev enforcementSource := "bgb.274.2.1.enforcement-on-acceptance-default"

private def finding (id subject outcome : String) (sources : List String) (conditions : Guard)
    (time : Option Tick := none) : Branch String :=
  ⟨"retention-" ++ id,sources,subject,outcome,conditions,if conditions.established then time else none⟩

structure Counterclaim where
  key : CreditorDefault.Performance
  dueSince : Option Tick := none
  legallyExistsAndIsDue : Evidence := .unknown
  performance : Record PerformanceEvent := {}
  deriving Repr

def Counterclaim.scope (f : Counterclaim) (c : Case) (source : String) : Guard := .all [f.key.scope,
  .check "Gegenanspruch steht genau dem Schuldner gegen den Gläubiger der Hauptleistung zu"
    (f.key.creditor == c.key.debtor && f.key.debtor == c.key.creditor && f.key != c.key),
  .fact "Genau dieser Gegenanspruch steht zu und ist fällig" f.legallyExistsAndIsDue [source],
  match f.dueSince with
  | some t => .check "Fälligkeit des Gegenanspruchs ist im Prüfzeitpunkt erreicht" (t ≤ c.asOf)
  | none => .fact "Rechtlich erheblicher Fälligkeitszeitpunkt des Gegenanspruchs ist offen" .unknown [source]]

def Counterclaim.outstanding (f : Counterclaim) (c : Case) (source : String) : Guard :=
  .deny (f.performance.guard "Geschuldete Gegenleistung wurde in diesem Umfang bereits bewirkt" [source] fun p =>
    p.bound f.key c.asOf "Genau diese Leistung auf den Gegenanspruch wurde bewirkt" source)

inductive ObjectRelation where
  | expenditure (thing : String)
  | damageByThing (thing : String)
  | other | unknown | disputed
  deriving Repr

structure ReturnGround where
  thing : String
  dutyToReturnThisThing : Evidence := .unknown
  arisesFrom : ObjectRelation
  causeLegallyQualifies : Evidence := .unknown
  obtainedThroughIntentionalTort : Evidence := .unknown
  deriving Repr

def ReturnGround.applies (r : ReturnGround) (c : Case) (asExpense : Bool) : Guard :=
  let src := if asExpense then expenseSource else damageSource
  .all [.check "Herausgabepflicht hat genau den bezeichneten Gegenstand zum Inhalt"
      (!r.thing.isEmpty && r.thing == c.key.subject),
    .fact "Herausgabe gerade dieses Gegenstands ist geschuldet" r.dutyToReturnThisThing [src],
    match r.arisesFrom with
    | .expenditure name => .check "Gegenanspruch wegen Verwendungen auf eben diesen Gegenstand" (asExpense && name == r.thing)
    | .damageByThing name => .check "Gegenanspruch wegen durch eben diesen Gegenstand verursachten Schadens" (!asExpense && name == r.thing)
    | .other => .bottom
    | .unknown => .fact "Gegenanspruch wegen einschlägiger Verwendungen oder verursachten Schadens ist einzuordnen" .unknown [src]
    | .disputed => .fact "Zuordnung des Gegenanspruchs zum Gegenstand ist streitig" .disputed [src],
    .fact "Der konkrete Gegenanspruch beruht rechtlich auf diesem Grund" r.causeLegallyQualifies [src]]

inductive SecurityMethod where
  | surety | legallyPermittedForm (designation : String) | unknown | disputed
  deriving Repr

structure Security where
  protects : CreditorDefault.Performance
  provides : String
  toHolder : String
  occurred : Occurrence
  method : SecurityMethod
  legallyAdequateForThisClaim : Evidence := .unknown
  deriving Repr

def Security.scope (s : Security) (c : Case) (f : Counterclaim) (source : String) : Guard := .all [
  .check "Sicherungsleistung kommt vom Hauptgläubiger und betrifft genau diesen Gegenanspruch"
    (s.protects == f.key && s.provides == c.key.creditor && s.toHolder == c.key.debtor),
  s.occurred.observed c.asOf "Konkret zugeordnete Sicherheit wurde geleistet" [source]]

def Security.averts (s : Security) (c : Case) (f : Counterclaim) : Guard := .all [s.scope c f securitySource,
  match s.method with
  | .surety => .bottom
  | .legallyPermittedForm name => .check "Art der zulässigen Sicherheit ist bezeichnet" !name.isEmpty
  | .unknown => .fact "Art der angebotenen und geleisteten Sicherheit ist einzeln zu bestimmen" .unknown [securitySource]
  | .disputed => .fact "Art der geleisteten Sicherheit ist widersprüchlich eingegeben" .disputed [securitySource],
  .fact "Geleistete Sicherheit ist nach Art und Umfang für genau diesen Anspruch rechtlich ausreichend"
    s.legallyAdequateForThisClaim [securitySource]]

structure Facts where
  case : Case
  counter : Counterclaim
  claimFollowsFromSameLegalRelation : Evidence := .unknown
  differentEffectFromDebtRelation : Evidence := .unknown
  returnGround : Record ReturnGround := {}
  security : Record Security := {}
  deriving Repr

def Facts.common (f : Facts) (source : String) : Guard := .all [f.case.scope source,
  f.counter.scope f.case source, f.counter.outstanding f.case source]

def Facts.sameRelation (f : Facts) : Guard := .all [f.common sameRelationSource,
  .fact "Hauptpflicht und Gegenanspruch beruhen auf demselben rechtlichen Verhältnis" f.claimFollowsFromSameLegalRelation [sameRelationSource],
  .deny (.fact "Das konkrete Schuldverhältnis ergibt gegenüber diesem Gegenanspruch eine andere, ausschließende Rechtsfolge"
    f.differentEffectFromDebtRelation [sameRelationSource])]

def Facts.objectBased (f : Facts) (asExpense : Bool) (tortException : Bool := false) : Guard :=
  let src := if asExpense then expenseSource else damageSource
  .all [f.common src, f.returnGround.guard "Grund des Gegenanspruchs bei der konkret geschuldeten Herausgabe" [src] fun r =>
    let unlawful := Guard.fact "Schuldner hat gerade diesen Gegenstand durch vorsätzliche unerlaubte Handlung erlangt"
      r.obtainedThroughIntentionalTort [tortSource]
    .all [r.applies f.case asExpense,if tortException then unlawful else .deny unlawful]]

def Facts.grounds (f : Facts) : Guard := .any [f.sameRelation,f.objectBased true,f.objectBased false]

def Facts.averted (f : Facts) : Guard := f.security.guard "Ausreichende und gesetzlich zulässige Sicherheit aus diesem Schuldverhältnis"
  [securitySource] (fun s => s.averts f.case f.counter)

def Facts.effective (f : Facts) : Guard := .all [f.grounds,.deny f.averted]

def Facts.rules (f : Facts) : List (Branch String) :=
  let subject := f.case.key.subject ++ ", Gegenanspruch " ++ f.counter.key.item
  [finding "connected-counterclaim" subject "Ein fälliger Gegenanspruch aus demselben Rechtsverhältnis trägt den gesetzlichen Zurückbehaltungsgrund."
    [sameRelationSource] f.sameRelation,
   finding "return-claim-expenditure" subject "Der Gegenanspruch wegen Verwendungen auf den herauszugebenden Gegenstand trägt den geprüften Zurückbehaltungsgrund."
    [expenseSource] (f.objectBased true),
   finding "return-claim-damage" subject "Der Gegenanspruch wegen vom herauszugebenden Gegenstand verursachten Schadens trägt den geprüften Zurückbehaltungsgrund."
    [damageSource] (f.objectBased false),
   finding "barred-by-obtaining-thing-through-intentional-tort" subject "Vorsätzlich unerlaubte Erlangung schließt den geprüften Zurückbehaltungsgrund aus § 273 Absatz 2 aus."
    [tortSource] (.any [f.objectBased true true,f.objectBased false true]),
   finding "averted-by-suitable-security" subject "Rechtlich ausreichende Sicherungsleistung wendet die Ausübung des Zurückbehaltungsrechts zu genau diesem Gegenanspruch ab."
    [securitySource] (.all [f.grounds,f.averted]) (f.security.selected.map (·.occurred.atTime)),
   finding "surety-cannot-avert-exercise" subject "Ein Bürge genügt für die Abwendung dieses Zurückbehaltungsrechts nicht als Sicherheit."
    [suretySource] (.all [f.grounds,f.security.guard "Bürgschaft für den geprüften Gegenanspruch" [suretySource] fun s =>
      .all [s.scope f.case f.counter suretySource, match s.method with
      | .surety => .top | .legallyPermittedForm _ => .bottom
      | .unknown => .fact "Art der Sicherheit ist offen" .unknown [suretySource]
      | .disputed => .fact "Art der Sicherheit ist streitig" .disputed [suretySource]]]),
   finding "may-withhold-until-counterperformance" subject "Der Schuldner kann die Leistung bis zur Bewirkung der geschuldeten Gegenleistung verweigern."
    [sameRelationSource,expenseSource,damageSource,securitySource] f.effective]

structure Lawsuit where
  actionId : String
  forMain : CreditorDefault.Performance
  claimForRetention : CreditorDefault.Performance
  claimant : String
  withholdingDebtor : String
  started : Occurrence
  invoked : Occurrence
  effectivelyInvokedInThisAction : Evidence := .unknown
  deriving Repr

def Lawsuit.judgmentAgainstReceipt (s : Lawsuit) (f : Facts) : Guard := .all [f.effective,
  .check "Klage und Geltendmachung betreffen dieselben konkret geprüften Leistungen und Parteien"
    (!s.actionId.isEmpty && s.forMain == f.case.key && s.claimForRetention == f.counter.key &&
      s.claimant == f.case.key.creditor && s.withholdingDebtor == f.case.key.debtor),
  s.started.observed f.case.asOf "Klage des Gläubigers im bezeichneten Verfahren" [judgmentSource],
  s.invoked.observed f.case.asOf "Schuldner hat das Zurückbehaltungsrecht gegenüber dieser Klage geltend gemacht" [judgmentSource],
  .check "Geltendmachung liegt innerhalb des betreffenden Verfahrens" (s.started.atTime ≤ s.invoked.atTime),
  .fact "Die konkrete Geltendmachung ist im betreffenden Verfahrensstadium rechtlich wirksam"
    s.effectivelyInvokedInThisAction [judgmentSource]]

def judgmentRule (s : Lawsuit) (f : Facts) : Branch String :=
  finding "court-judgment-only-against-receipt" s.actionId
    "Der Schuldner ist wegen der betreffenden Klage zur Leistung gegen Empfang seiner geschuldeten Gegenleistung zu verurteilen."
    [judgmentSource] (s.judgmentAgainstReceipt f)

structure Title where
  id : String
  main : CreditorDefault.Performance
  counter : CreditorDefault.Performance
  pronounced : Occurrence
  enforceableInThisScope : Evidence := .unknown
  issuedWithCounterperformanceUnder274 : Evidence := .unknown
  deriving Repr

structure Enforcement where
  case : Case
  counter : CreditorDefault.Performance
  title : Title
  proofOfAcceptanceDefault : Option CreditorDefault.Facts := none
  deriving Repr

def Enforcement.defaultGuard (f : Enforcement) : Guard :=
  let src := enforcementSource
  match f.proofOfAcceptanceDefault with
  | none => .fact "Annahmeverzug bezüglich der geschuldeten Gegenleistung ist noch nicht geprüft" .unknown [src]
  | some checked => .all [.check "Annahmeverzug betrifft genau die Gegenleistung und den Schuldner, der diese empfangen muss"
        (checked.key == f.counter && checked.key.creditor == f.case.key.debtor),
      if checked.asOf == f.case.asOf then checked.activeGuard f.case.asOf else
        .fact "Aktueller Annahmeverzug erfordert einen Befund für diesen Vollstreckungszeitpunkt" .unknown [src]]

def Enforcement.rules (f : Enforcement) : List (Branch String) :=
  let t := f.title
  let source := enforcementSource
  [finding "execution-without-performance-on-acceptance-default" t.id
    "Der Gläubiger kann aus genau diesem Titel ohne Bewirkung seiner Gegenleistung vollstrecken, weil der Schuldner im Annahmeverzug ist."
    [source] (.all [f.case.scope source,f.counter.scope,
      .check "Titel, Hauptleistung und Gegenleistung stimmen im genau geprüften Umfang überein"
        (!t.id.isEmpty && t.main == f.case.key && t.counter == f.counter &&
          f.counter.creditor == f.case.key.debtor && f.counter.debtor == f.case.key.creditor),
      t.pronounced.observed f.case.asOf "Titel mit Zug-um-Zug-Verurteilung ist ergangen" [source],
      .fact "Titel enthält die entsprechend zugeordnete Verurteilung nach § 274 Absatz 1" t.issuedWithCounterperformanceUnder274 [source],
      .fact "Titel ist für genau diese Leistung aktuell vollstreckbar" t.enforceableInThisScope [source],f.defaultGuard])]

namespace Examples

open PerformanceBreach.Examples (recorded absentRecord occurred)

def main : CreditorDefault.Performance := ⟨"Leihverhältnis V","Herausgabe G","Gerät Z","Schuldnerin S","Gläubiger G"⟩
def repairRefund : CreditorDefault.Performance := ⟨"Verwendungsersatz V-2","Aufwand A","Ersatzanspruch für das Gerät","Gläubiger G","Schuldnerin S"⟩
def debt : Case := ⟨main,occurred "Entstehung der Ablieferungspflicht" 10,62,.yes,.yes⟩
def counter : Counterclaim := ⟨repairRefund,some 24,.yes,absentRecord⟩
def general : Facts := ⟨debt,counter,.yes,.no,absentRecord,absentRecord⟩
def expense : ReturnGround := ⟨main.subject,.yes,.expenditure main.subject,.yes,.no⟩
def expended : Facts := { general with claimFollowsFromSameLegalRelation := .no,returnGround := recorded expense }
def damaged : Facts := { expended with returnGround := recorded { expense with arisesFrom := .damageByThing main.subject } }
def blocked : Facts := { expended with returnGround := recorded { expense with obtainedThroughIntentionalTort := .yes } }
def deposit : Security := ⟨repairRefund,main.creditor,main.debtor,occurred "Betrag für genau diesen Gegenanspruch hinterlegt" 36,
  .legallyPermittedForm "Hinterlegung",.yes⟩
def payment : PerformanceEvent := ⟨repairRefund,occurred "Gegenforderung vollständig erfüllt" 32,.yes⟩
def court : Lawsuit := ⟨"Klage Z 22",main,repairRefund,main.creditor,main.debtor,occurred "Klage erhoben" 28,
  occurred "Einrede im Prozess geltend gemacht" 33,.yes⟩
def title : Title := ⟨"Vollstreckbarer Titel KZ 22",main,repairRefund,occurred "Zug-um-Zug-Urteil" 45,.yes,.yes⟩
def offered : PerformanceEvent := ⟨repairRefund,occurred "Geschuldete Gegenleistung tatsächlich angeboten" 55,.yes⟩
def creditorDelay : CreditorDefault.Facts := {
  key := repairRefund
  asOf := debt.asOf
  time := 55
  obligationExamined := .yes
  actualOffer := recorded offered
  ability := some ⟨repairRefund,55,.yes⟩
  acceptance := .notAccepted
  tenderTime := .fixedTimeReached
  temporaryPrevention := .no
  ended := absentRecord }
def execution : Enforcement := ⟨debt,repairRefund,title,some creditorDelay⟩

private def flagged (facts : List (Branch String)) (branchName : String) (supported : Bool := true) : Bool :=
  facts.any (fun f => f.id == "retention-" ++ branchName && f.guard.established supported)

theorem owedCounterperformanceAndTheThreeIndependentGroundsKeepTheirOwnScope :
  general.effective.established ∧ expended.effective.established ∧ damaged.effective.established ∧
  blocked.effective.established false ∧
  flagged blocked.rules "barred-by-obtaining-thing-through-intentional-tort" ∧
  ({ general with counter := { counter with performance := recorded payment } } : Facts).effective.established false ∧
  ({ general with differentEffectFromDebtRelation := .yes } : Facts).effective.established false := by decide

theorem sufficientSecurityAvertsRetentionWhereasSuretyLeavesItEffective :
  let secured := { general with security := recorded deposit }
  let surety := { general with security := recorded { deposit with method := .surety } }
  secured.averted.established ∧ secured.effective.established false ∧ surety.effective.established ∧
  flagged surety.rules "surety-cannot-avert-exercise" ∧
  !({ general with security := {} } : Facts).effective.established ∧
  !({ general with security := {} } : Facts).effective.established false := by decide

theorem courtAndExecutionNeedDifferentActsAndTheExactReversedAcceptanceDuty :
  (judgmentRule court general).supported ∧
  (judgmentRule { court with claimForRetention := main } general).guard.established false ∧
  flagged execution.rules "execution-without-performance-on-acceptance-default" ∧
  flagged ({ execution with proofOfAcceptanceDefault := some { creditorDelay with key := main } } : Enforcement).rules
    "execution-without-performance-on-acceptance-default" false ∧
  flagged ({ execution with title := { title with issuedWithCounterperformanceUnder274 := .no } } : Enforcement).rules
    "execution-without-performance-on-acceptance-default" false := by decide

private def demo (id description : String) (findings : List (Branch String)) : PackageCase :=
  ⟨"retention-" ++ id,description,findings,some debt.asOf,[],[]⟩

def cases : List PackageCase := [
  demo "related-and-due" "Ein fälliger Gegenanspruch der Schuldnerin aus demselben rechtlichen Verhältnis ist belegt." general.rules,
  demo "contract-exception" "Das Schuldverhältnis beinhaltet eine einschlägige abweichende Regelung."
    ({ general with differentEffectFromDebtRelation := .yes } : Facts).rules,
  demo "paid" "Die Gegenleistung auf genau diesen Anspruch ist bereits bewirkt." ({ general with counter := { counter with performance := recorded payment } } : Facts).rules,
  demo "expenditure" "Die verlangte Herausgabe betrifft dasselbe Gerät, für das notwendige Verwendungen ersetzt werden." expended.rules,
  demo "damage-by-thing" "Derselbe Gegenstand verursachte den im Gegenanspruch rechtlich zugeordneten Schaden." damaged.rules,
  demo "intentional-tort" "Der Gegenstand wurde trotz bestehendem Verwendungsersatzanspruch durch vorsätzliche unerlaubte Handlung erlangt." blocked.rules,
  demo "lawful-deposit" "Der Hauptgläubiger hat eine für diesen Gegenanspruch rechtlich ausreichende und zulässige Hinterlegung geleistet."
    ({ general with security := recorded deposit } : Facts).rules,
  demo "surety" "Der Gläubiger bietet für denselben Gegenanspruch nur einen Bürgen auf."
    ({ general with security := recorded { deposit with method := .surety } } : Facts).rules,
  demo "security-open" "Die Voraussetzungen der Einrede sind belegt. Ob schon Sicherheit geleistet wurde, bleibt offen."
    ({ general with security := {} } : Facts).rules,
  demo "court" "Die Einrede wurde gegenüber der konkreten Klage wirksam geltend gemacht." [judgmentRule court general],
  demo "other-action" "Die Erklärung betrifft einen anderen Gegenanspruch als den aus der geprüften Einrede." [judgmentRule { court with claimForRetention := main } general],
  demo "enforcement" "Es liegt der zugeordnete Vollstreckungstitel vor. Das konkret angebotene Gegenleistungsverhältnis trägt Annahmeverzug am Bewertungszeitpunkt." execution.rules,
  demo "wrong-title" "Der sonst vollstreckbare Titel enthält die geprüfte Zug-um-Zug-Verurteilung nicht."
    ({ execution with title := { title with issuedWithCounterperformanceUnder274 := .no } } : Enforcement).rules,
  demo "foreign-default" "Die Annahmeakte betrifft eine andere Leistung und andere Empfängerrichtung."
    ({ execution with proofOfAcceptanceDefault := some { creditorDelay with key := main } } : Enforcement).rules]

end Examples

def package : Package := ⟨"retention-and-enforcement", "Zurückbehaltungsrecht und gerichtliche Folgen (§§ 273–274 BGB)", Examples.cases⟩

end GermanLegalLean.BGB.RetentionAndEnforcement
