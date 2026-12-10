import GermanLegalLean.Statutes.BGB.RealRightOfPreemption
import GermanLegalLean.Statutes.BGB.PurchaseDefectRemediesAndLimitation

namespace GermanLegalLean.BGB.ContractualPreemption

open AvoidanceGrounds (Moment)
open PerformanceBreach (Occurrence)
open PurchaseDefectRemediesAndLimitation (DatedOccurrence)
open RealRightOfPreemption (AgreementPosition MonetaryValue SidePerformance)

abbrev thirdSaleSource := "bgb.463.1.contractual-third-party-purchase"
abbrev exerciseSource := "bgb.464.1.1.contractual-declaration-to-obligor"
abbrev formSource := "bgb.464.1.2.contractual-exercise-form-independent"
abbrev newSaleSource := "bgb.464.2.1.contractual-preemption-purchase-terms"
abbrev antiAvoidanceSource := "bgb.465.1.contractual-relative-anti-avoidance"
abbrev monetarySource := "bgb.466.1.contractual-monetary-substitute"
abbrev unassessableSource := "bgb.466.2.contractual-unassessable-ancillary-performance"
abbrev dispensableSource := "bgb.466.2.contractual-ignorable-ancillary-performance"
abbrev ratioSource := "bgb.467.1.contractual-proportional-price"
abbrev extensionSource := "bgb.467.2.contractual-extension-to-nonseparable-objects"
abbrev securitySource := "bgb.468.1.1.contractual-deferral-security"
abbrev mortgageSource := "bgb.468.2.1.contractual-land-mortgage-exception"
abbrev shipMortgageSource := "bgb.468.2.2.contractual-ship-mortgage-analogy"
abbrev noticeSource := "bgb.469.1.1.contractual-notice-duty"
abbrev substituteNoticeSource := "bgb.469.1.2.contractual-substitute-notice-by-purchaser"
abbrev periodLandSource := "bgb.469.2.1.contractual-two-month-period-for-land"
abbrev periodOtherSource := "bgb.469.2.1.contractual-one-week-period-for-other-objects"
abbrev periodAgreedSource := "bgb.469.2.2.contractual-alternative-exercise-period"
abbrev heirSaleSource := "bgb.470.1.contractual-future-heir-sale-presumed-excluded"
abbrev processSource := "bgb.471.1.contractual-enforcement-and-insolvency-sale"
abbrev groupSource := "bgb.472.1.contractual-exercise-entire-joint-right"
abbrev remainingSource := "bgb.472.2.contractual-remaining-holders-exercise-the-whole"
abbrev transferSource := "bgb.473.1.contractual-transfer-absent-default"
abbrev inheritanceSource := "bgb.473.1.contractual-inheritance-absent-default"
abbrev limitedSource := "bgb.473.2.contractual-time-limited-right-presumed-inheritable"

private def branch (id : String) (sources : List String) (subject outcome : String) (guard : Guard)
    (t : Option Tick := none) : Branch String :=
  ⟨"contractual-preemption-" ++ id, sources, subject, outcome, guard, if guard.established then t else none⟩

private def notBefore (start finish : Tick) (order : Evidence) (label source : String) : Guard :=
  if start == finish then .fact (label ++ " bei gleicher Zeitmarke rechtlich bestätigt") order [source]
  else .check label (start < finish)

inductive SubjectClass where
  | land | movableOrOther | registeredShip | registeredShipUnderConstruction | unknown | disputed
  deriving BEq, Repr

def SubjectClass.duration : SubjectClass → Option Deadlines.Span
  | .land => some (.months 2)
  | .movableOrOther | .registeredShip | .registeredShipUnderConstruction => some (.weeks 1)
  | _ => none

structure Right where
  id : String
  object : String
  subjectClass : SubjectClass
  granted : Occurrence
  obligor : String
  holderReference : String
  asOf : Tick
  pinnedEditionApplies : Evidence := .unknown
  legallyExistsAsContractualRight : Evidence := .unknown
  deriving Repr

def Right.subject (r : Right) : String := s!"Vorkaufsrecht {r.id}, Gegenstand {r.object}"

def Right.scope (r : Right) (src : String) : Guard := .all [
  .check "Schuldrechtliches Vorkaufsrecht, Beteiligte und Gegenstand sind bestimmt"
    (!r.id.isEmpty && !r.object.isEmpty && !r.granted.name.isEmpty && !r.obligor.isEmpty &&
      !r.holderReference.isEmpty && r.obligor != r.holderReference),
  r.granted.observed r.asOf "Festgestellte Einräumung des schuldrechtlichen Vorkaufsrechts" [src],
  .fact "Zeitlicher Anwendungsbereich der gepinnten Fassung ist hierfür rechtlich zugeordnet" r.pinnedEditionApplies [src],
  .fact "Rechtlich bestehendes schuldrechtliches Vorkaufsrecht für genau diesen Gegenstand" r.legallyExistsAsContractualRight [src]]

inductive SaleMode where
  | ordinary | compulsoryExecution | insolvencyEstate | unknown | disputed
  deriving Repr

inductive HeirSaleReading where
  | expressInclusion | expressExclusion | doubt | unknown | disputed
  deriving Repr

structure ThirdSale where
  id : String
  right : String
  object : String
  vendor : String
  buyer : String
  concluded : DatedOccurrence
  effectiveAgainstPreemptorApartFrom465 : Evidence := .unknown
  withinTheGrantedScope : Evidence := .unknown
  mode : SaleMode := .unknown
  buyerWouldBeStatutoryHeir : Evidence := .unknown
  inViewOfFutureInheritance : Evidence := .unknown
  heirSaleReading : HeirSaleReading := .unknown
  grantOrderAtSameMark : Evidence := .unknown
  deriving Repr

def ThirdSale.subject (s : ThirdSale) (r : Right) : String := r.subject ++ ", Drittkauf " ++ s.id

def ThirdSale.scope (s : ThirdSale) (r : Right) (src : String) : Guard := .all [
  r.scope src,
  .check "Drittkauf passt zum Gegenstand und wurde vom Verpflichteten mit einem rechtlich anderen Käufer abgeschlossen"
    (!s.id.isEmpty && s.right == r.id && s.object == r.object && s.vendor == r.obligor && !s.buyer.isEmpty &&
      s.buyer != r.obligor && s.buyer != r.holderReference),
  notBefore r.granted.atTime s.concluded.occurrence.atTime s.grantOrderAtSameMark
    "Der Drittkauf liegt nach der Rechtseinräumung oder wird von ihr zeitlich erfasst" src,
  s.concluded.scope r.asOf "Zeitpunkt des zugeordneten Vertragsschlusses mit dem Dritten" src,
  .fact "Der konkrete Kauf ist vom gewährten Vorkaufsrecht sachlich und zeitlich erfasst"
    s.withinTheGrantedScope [src],
  .fact "Im Verhältnis zum Berechtigten erheblicher Kaufvertrag. Die Wirkung von Klauseln nach § 465 ist gesondert abgegrenzt"
    s.effectiveAgainstPreemptorApartFrom465 [src]]

def ThirdSale.excludedByHeirRule (s : ThirdSale) : Guard := .all [
  .fact "Gerade der Drittkäufer ist gesetzlicher Erbe dieses Verkäufers" s.buyerWouldBeStatutoryHeir [heirSaleSource],
  .fact "Der konkrete Verkauf erfolgte mit Rücksicht auf das künftige Erbrecht des Käufers"
    s.inViewOfFutureInheritance [heirSaleSource],
  .fact "Der geprüfte Verkauf ist ausdrücklich ausgeschlossen oder nach Auslegung verbleibt der gesetzliche Zweifelsfall"
    (match s.heirSaleReading with
      | .expressExclusion | .doubt => .yes | .expressInclusion => .no | .unknown => .unknown | .disputed => .disputed)
    [heirSaleSource]]

def ThirdSale.proceduralBar (s : ThirdSale) : Guard :=
  .fact "Kauf erfolgte im Wege der Zwangsvollstreckung oder aus einer Insolvenzmasse im Schuldrechtsbereich"
    (match s.mode with | .ordinary => .no | .compulsoryExecution | .insolvencyEstate => .yes | .unknown => .unknown | .disputed => .disputed)
    [processSource]

def exerciseOpeningRule (r : Right) (s : ThirdSale) : Branch String :=
  branch "right-exercisable-after-associated-third-party-sale" [thirdSaleSource] (s.subject r)
    "Der Drittkauf eröffnet für den bezeichneten Gegenstand den Weg zur Ausübung des schuldrechtlichen Vorkaufsrechts. Die konkrete Ausübung wird gesondert geprüft."
    (.all [s.scope r thirdSaleSource, .deny s.excludedByHeirRule, .deny s.proceduralBar]) (some s.concluded.occurrence.atTime)

def heirSaleExclusionRule (r : Right) (s : ThirdSale) : Branch String :=
  branch "future-heir-sale-excluded-within-specific-reading" [heirSaleSource] (s.subject r)
    "Das Vorkaufsrecht erfasst den konkret mit Rücksicht auf ein künftiges Erbrecht an den gesetzlichen Erben vorgenommenen Verkauf nach der zugeordneten Auslegung einschließlich der Zweifelsregel nicht."
    (.all [s.scope r heirSaleSource, s.excludedByHeirRule]) (some s.concluded.occurrence.atTime)

def compulsoryExecutionOrInsolvencyBarRule (r : Right) (s : ThirdSale) : Branch String :=
  branch "enforcement-or-estate-sale-bars-contractual-preemption" [processSource] (s.subject r)
    "Die Ausübung des schuldrechtlichen Vorkaufsrechts ist wegen des konkret rechtlich eingeordneten Vollstreckungs- oder Insolvenzverkaufs ausgeschlossen."
    (.all [s.scope r processSource, s.proceduralBar]) (some s.concluded.occurrence.atTime)

structure CaseLink where
  right : String
  object : String
  sale : String
  deriving BEq, Repr

def CaseLink.from (r : Right) (s : ThirdSale) : CaseLink := ⟨r.id, r.object, s.id⟩

def CaseLink.scope (m : CaseLink) (r : Right) (s : ThirdSale) : Guard :=
  .check "Beleg umfasst dasselbe Vorkaufsrecht, denselben Gegenstand und denselben Drittkauf" (m == CaseLink.from r s)

inductive BlockingClauseKind where
  | conditionalOnNonExercise | withdrawalOnExercise
  deriving Repr

def BlockingClauseKind.label : BlockingClauseKind → String
  | .conditionalOnNonExercise => "Bedingung der Nichtausübung"
  | .withdrawalOnExercise => "Rücktrittsvorbehalt für den Ausübungsfall"

structure BlockingClause where
  caseLink : CaseLink
  id : String
  kind : BlockingClauseKind
  madeByVendorAndBuyer : Evidence := .unknown
  deriving Repr

def blockingClauseIneffectiveAgainstHolderRule (r : Right) (s : ThirdSale) (c : BlockingClause) : Branch String :=
  let src := antiAvoidanceSource
  branch (match c.kind with | .conditionalOnNonExercise => "non-exercise-condition-relative" | .withdrawalOnExercise => "withdrawal-clause-relative")
    [src] (s.subject r ++ ", " ++ c.id)
    s!"Die konkret vereinbarte Klausel ({c.kind.label}) ist dem Vorkaufsberechtigten gegenüber unwirksam."
    (.all [s.scope r src, c.caseLink.scope r s, .check "Drittkaufklausel ist bezeichnet" !c.id.isEmpty,
      .fact "Genau diese Klausel vereinbarten Verpflichteter und Drittkäufer" c.madeByVendorAndBuyer [src]])

structure AncillaryTerms where
  caseLink : CaseLink
  performance : SidePerformance
  legalCoverageOfTerms : Evidence := .unknown
  deriving Repr

structure SideAssessment where
  allowed : Guard
  substitute : Guard := .bottom
  excluded : Guard := .bottom
  ignored : Guard := .bottom
  cents : Option Nat := none
  deriving Repr

def AncillaryTerms.assess (f : AncillaryTerms) : SideAssessment :=
  match f.performance with
  | .none => ⟨.top, .bottom, .bottom, .bottom, none⟩
  | .unknown => { allowed := .fact "Konkrete Nebenleistung, Erfüllbarkeit und Bedeutung im Drittkauf" .unknown [unassessableSource] }
  | .disputed => { allowed := .fact "Einordnung der konkreten Nebenleistungsabrede ist streitig" .disputed [unassessableSource] }
  | .required canPerform amount contractIndependent =>
    let ability := Guard.fact "Der Berechtigte kann die konkret übernommene Nebenleistung selbst bewirken" canPerform [monetarySource]
    let value := Guard.fact "Die konkrete Nebenleistung ist in Geld schätzbar" (match amount with
      | .assessed _ => .yes | .notAssessable => .no | .unknown => .unknown | .disputed => .disputed) [monetarySource]
    let independent := Guard.fact "Drittkauf wäre bei Wegfall genau dieser Nebenleistung auch zustande gekommen"
      contractIndependent [dispensableSource]
    ⟨.any [ability, value, independent], .all [.deny ability, value],
      .all [.deny ability, .deny value, .deny independent], .all [.deny ability, .deny value, independent],
      match amount with | .assessed n => some n | _ => none⟩

def AncillaryTerms.scope (f : AncillaryTerms) (r : Right) (s : ThirdSale) (src : String) : Guard := .all [
  f.caseLink.scope r s,
  .fact "Geprüfte Nebenleistungsabrede erfasst die für diesen Drittkauf rechtlich maßgeblichen Nebenleistungen"
    f.legalCoverageOfTerms [src]]

inductive SideConsequence where
  | substitute | exclusion | dispensable
  deriving Repr

def sidePerformanceRule (r : Right) (s : ThirdSale) (f : AncillaryTerms) (c : SideConsequence) : Branch String :=
  let assessed := f.assess
  let (src, key, outcome, guard) := match c with
    | .substitute => (monetarySource, "monetary-substitution",
        match assessed.cents with
        | some n => s!"Bei wirksamer Ausübung sind für die nicht selbst erfüllbare Nebenleistung {n} Cent zu entrichten."
        | none => "Bei wirksamer Ausübung ist der schätzbare Geldwert der nicht selbst erfüllbaren Nebenleistung zu entrichten.", assessed.substitute)
    | .exclusion => (unassessableSource, "unassessable-essential-side-performance-bars-exercise",
        "Die für den konkreten Drittkauf unerlässliche, für den Berechtigten unmögliche und nicht in Geld schätzbare Nebenleistung schließt die Ausübung aus.", assessed.excluded)
    | .dispensable => (dispensableSource, "unassessable-ancillary-performance-left-out",
        "Die rechtlich nicht ersetzbare Nebenleistung bleibt außer Betracht, weil der Drittkauf auch ohne sie zustande gekommen wäre.", assessed.ignored)
  branch key [src] (s.subject r) outcome (.all [s.scope r src, f.scope r s src, guard])

structure BundleItem where
  thing : String
  comparableValue : Nat
  deriving Repr

structure BundledPrice where
  caseLink : CaseLink
  totalCent : Nat
  items : List BundleItem
  partOfJointSaleAndRelativeValueLegallyAssessed : Evidence := .unknown
  deriving Repr

def BundledPrice.knownItems (p : BundledPrice) (r : Right) : Guard :=
  let names := p.items.map (·.thing)
  .check "Der geprüfte Gegenstand und weitere Gegenstände sind in der Gesamtpreisvereinbarung einzeln identifiziert"
    (names.contains r.object && names.length > 1 && names.length == names.eraseDups.length && names.all (fun n => !n.isEmpty))

def BundledPrice.totalValue (p : BundledPrice) : Nat := (p.items.map (·.comparableValue)).sum

def BundledPrice.proportionalNumerator (p : BundledPrice) (r : Right) : Nat :=
  p.totalCent * ((p.items.filter (·.thing == r.object)).map (·.comparableValue)).sum

def proportionalBundlePriceRule (r : Right) (s : ThirdSale) (p : BundledPrice) : Branch String :=
  let src := ratioSource
  branch "proportional-part-of-the-combined-price" [src] (s.subject r)
    s!"Der exakt berechnete Anteil am insgesamt vereinbarten Preis beträgt bei wirksamer Ausübung {p.proportionalNumerator r}/{p.totalValue} Cent."
    (.all [s.scope r src, p.caseLink.scope r s, p.knownItems r,
      .check "Gesamtpreis und gemeinsamer Bewertungsmaßstab sind für den Rechenweg positiv" (p.totalCent > 0 && p.totalValue > 0),
      .fact "Gegenstände, gemeinsame Preisvereinbarung und die rechtlich vergleichbaren Wertansätze sind vollständig festgestellt"
        p.partOfJointSaleAndRelativeValueLegallyAssessed [src]])

structure BundleExtension where
  items : List String
  demanded : Option Occurrence
  legalDisadvantageIfSeparated : Evidence := .unknown
  drivingObligorAndHolder : Evidence := .unknown
  deriving Repr

def extendsToNonseparableObjectsRule (r : Right) (s : ThirdSale) (p : BundledPrice) (e : BundleExtension)
    (actuallyDemanded : Bool) : Branch String :=
  let src := extensionSource
  let refs := p.items.map (·.thing)
  branch (if actuallyDemanded then "extension-to-nonseparable-objects-was-demanded" else "obligor-may-demand-extension")
    [src] (s.subject r ++ ", weitere Sachen " ++ String.intercalate ", " e.items)
    (if actuallyDemanded then "Der Verpflichtete hat die Erstreckung auf die im konkreten Umfang nicht ohne Nachteil trennbaren Sachen verlangt."
     else "Der Verpflichtete kann die Erstreckung des Vorkaufs auf die konkret nicht ohne Nachteil trennbaren Sachen verlangen.")
    (.all [s.scope r src, p.caseLink.scope r s, p.knownItems r,
      .check "Erstreckung betrifft eindeutig identifizierte weitere gemeinsam verkaufte Sachen"
        (!e.items.isEmpty && e.items.length == e.items.eraseDups.length && e.items.all (fun n => n != r.object && refs.contains n)),
      .fact "Gerade die bezeichneten Sachen sind für den Verpflichteten nicht ohne Nachteil rechtlich trennbar"
        e.legalDisadvantageIfSeparated [src],
      if actuallyDemanded then
        match e.demanded with
        | some ev => .all [
          .check "Verlangen gehört zeitlich zu diesem Kaufvertrag" (!ev.name.isEmpty && s.concluded.occurrence.atTime ≤ ev.atTime),
          ev.observed r.asOf "Erstreckungsverlangen des Verpflichteten" [src],
          .fact "Verpflichteter hat die bezeichnete Erstreckung gegenüber dem Berechtigten rechtlich wirksam verlangt"
            e.drivingObligorAndHolder [src]]
        | none => .fact "Wirksam ausgeübtes Erstreckungsverlangen" .unknown [src]
      else .top, (exerciseOpeningRule r s).guard]) (if actuallyDemanded then e.demanded.map (·.atTime) else none)

inductive SecuredDebtType where
  | agreedMortgage | debtWithExistingMortgageCreditedTowardPrice
  deriving Repr

structure QualifyingMortgage where
  item : String
  coversAssessedPart : Evidence := .unknown
  structurallyApplies : Evidence := .unknown
  kind : SecuredDebtType
  deriving Repr

inductive Collateral where
  | noMortgageLegallyConfirmed | landMortgage (mortgage : QualifyingMortgage)
  | shipMortgage (mortgage : QualifyingMortgage)
  | unknown | disputed
  deriving Repr

structure Deferral where
  caseLink : CaseLink
  amountDeferred : Nat
  amountEvaluated : Nat
  periodGrantedToThirdBuyer : Evidence := .unknown
  sufficientSecurityActuallyProvided : Evidence := .unknown
  collateral : Collateral := .unknown
  deriving Repr

def Deferral.scope (p : Deferral) (r : Right) (s : ThirdSale) : Guard := .all [
  s.scope r securitySource, p.caseLink.scope r s,
  .check "Beurteilter Betrag fällt innerhalb des konkret gestundeten Kaufpreisanteils"
    (p.amountEvaluated > 0 && p.amountEvaluated ≤ p.amountDeferred),
  .fact "Der Verpflichtete hat dem Drittkäufer genau diesen Preisanteil rechtlich wirksam gestundet" p.periodGrantedToThirdBuyer [securitySource]]

def Deferral.mortgageGuard (p : Deferral) (r : Right) : Guard :=
  let review (c : QualifyingMortgage) (src : String) :=
    let candidate := Guard.all [
      .check "Hypothek bezieht sich auf genau diesen Kaufgegenstand" (c.item == r.object),
      .fact "Die Hypothek erfasst den genau geprüften gestundeten Teilbetrag" c.coversAssessedPart [src],
      .fact (match c.kind with
        | .agreedMortgage => "Für den konkreten Betrag ist die entsprechende Hypothekenbestellung rechtlich vereinbart"
        | .debtWithExistingMortgageCreditedTowardPrice => "Eine entsprechend hypothekarisch gesicherte Schuld wurde unter Anrechnung gerade auf diesen Teil des Kaufpreises übernommen")
          c.structurallyApplies [src]]
    if candidate.established false then
      Guard.fact "Weitere einschlägige Sicherung für genau diesen Teilbetrag ist rechtlich zu prüfen"
        .unknown [src]
    else candidate
  let sources := [mortgageSource, shipMortgageSource]
  match p.collateral, r.subjectClass with
  | .noMortgageLegallyConfirmed, _ | _, .movableOrOther => .bottom
  | .disputed, _ | _, .disputed =>
    .fact "Einschlägige Sicherung oder Art des konkreten Vorkaufsgegenstands ist streitig" .disputed sources
  | .landMortgage c, .land => review c mortgageSource
  | .shipMortgage c, .registeredShip | .shipMortgage c, .registeredShipUnderConstruction =>
    review c shipMortgageSource
  | _, .unknown => .fact "Gesetzlich maßgebliche Art des konkreten Vorkaufsgegenstands" .unknown sources
  | _, _ => .fact "Einschlägige Hypothekenausnahme für den konkret gestundeten Teilbetrag" .unknown sources

def actualDeferralRule (r : Right) (s : ThirdSale) (p : Deferral) : Branch String :=
  let src := securitySource
  branch "buyer-of-preemption-may-take-the-specific-deferral" [src] (s.subject r)
    s!"Bei wirksamer Ausübung des Vorkaufs kann der Berechtigte die Stundung für genau {p.amountEvaluated} Cent beanspruchen."
    (.all [p.scope r s, .any [
      .fact "Berechtigter hat die erforderliche ausreichende Sicherheit für genau diesen gestundeten Teilbetrag geleistet"
        p.sufficientSecurityActuallyProvided [src], p.mortgageGuard r]])

def deferralSecurityNecessaryRule (r : Right) (s : ThirdSale) (p : Deferral) : Branch String :=
  branch "security-required-for-specific-deferral" [securitySource] (s.subject r)
    "Für die Beanspruchung der konkret gestundeten Teilforderung ist Sicherheitsleistung erforderlich."
    (.all [p.scope r s, .deny (p.mortgageGuard r)])

def deferralMortgageExceptionRule (r : Right) (s : ThirdSale) (p : Deferral) (ship : Bool) : Branch String :=
  let src := if ship then shipMortgageSource else mortgageSource
  let subject := match r.subjectClass with
    | .land => Guard.check "Die gesetzliche Ausnahme wird für ein Grundstück geprüft" !ship
    | .registeredShip | .registeredShipUnderConstruction =>
      Guard.check "Die gesetzliche Analogie wird für das eingetragene Schiff oder Schiffsbauwerk geprüft" ship
    | .movableOrOther => Guard.bottom
    | .unknown => Guard.fact "Gesetzlich maßgebliche Art des konkreten Vorkaufsgegenstands" .unknown [src]
    | .disputed => Guard.fact "Art des konkreten Vorkaufsgegenstands ist streitig" .disputed [src]
  branch (if ship then "registered-ship-mortgage-exception" else "land-mortgage-exception") [src] (s.subject r)
    "Bei wirksamer Ausübung gilt für den konkret abgesicherten Teilbetrag die zugeordnete Ausnahme von der gesonderten Sicherheitsleistung."
    (.all [p.scope r s, subject, p.mortgageGuard r])

inductive NoticeRole where
  | obligor | thirdBuyer | other
  deriving BEq, Repr

structure Notice where
  caseLink : CaseLink
  id : String
  sender : String
  recipient : String
  role : NoticeRole
  received : DatedOccurrence
  legalReceiptAndRequiredContent : Evidence := .unknown
  legallyPrompt : Evidence := .unknown
  purchaseOrderAtSameMark : Evidence := .unknown
  deriving Repr

private def DatedOccurrence.conflictingTime (a b : DatedOccurrence) : Bool :=
  !a.occurrence.name.isEmpty && a.occurrence.name == b.occurrence.name &&
    a.occurrence.atTime != b.occurrence.atTime

private def Notice.physicalReceipt (n : Notice) (r : Right) (s : ThirdSale) (through : Tick) (src : String) : Guard := .all [
  n.caseLink.scope r s,
  .check "Mitteilung und Empfangsperson sind bezeichnet" (!n.id.isEmpty && !n.recipient.isEmpty),
  .check "Mitteilung stammt vom Verpflichteten oder vom Käufer des konkret zugeordneten Drittkaufs"
    (match n.role with | .obligor => n.sender == r.obligor | .thirdBuyer => n.sender == s.buyer | .other => false),
  n.received.scope through "Tatsächlicher Empfang der bezeichneten Mitteilung über den Drittkauf" src]

def Notice.eventScope (n : Notice) (r : Right) (s : ThirdSale) (through : Tick) (src : String) : Guard :=
  let physical := n.physicalReceipt r s through src
  let legal := Guard.fact "Zuordenbare Mitteilung des rechtlich erforderlichen Vertragsinhalts wurde wirksam empfangen"
    n.legalReceiptAndRequiredContent [src]
  let actual := Guard.all [physical,legal]
  if actual.established && (s.scope r src).established && DatedOccurrence.conflictingTime n.received s.concluded then
    .fact "Drittkauf und derselbe als Empfang verwendete Vorgang sind widersprüchlich datiert" .disputed [src]
  else .all [actual,notBefore s.concluded.occurrence.atTime n.received.occurrence.atTime n.purchaseOrderAtSameMark
    "Empfang folgt zeitlich auf Abschluss des mitzuteilenden Drittkaufs" src]

def Notice.scopeFor (n : Notice) (r : Right) (s : ThirdSale) (through : Tick) (src recipient : String) : Guard :=
  .all [n.eventScope r s through src,
    .check "Mitteilung wurde persönlich von der für diesen Prüfzweig erforderlichen Person empfangen" (n.recipient == recipient)]

def Notice.scope (n : Notice) (r : Right) (s : ThirdSale) (through : Tick) (src : String) : Guard :=
  n.scopeFor r s through src r.holderReference

def dutyToNotifyRule (r : Right) (s : ThirdSale) : Branch String :=
  branch "obligor-must-promptly-inform-the-holder" [noticeSource] (s.subject r)
    "Der Verpflichtete muss den rechtlich erforderlichen Berechtigten den Inhalt des konkret bezeichneten Drittkaufs unverzüglich mitteilen."
    (exerciseOpeningRule r s).guard (some s.concluded.occurrence.atTime)

def promptNoticeFurnishedRule (r : Right) (s : ThirdSale) (n : Notice) : Branch String :=
  let src := noticeSource
  branch "notification-duty-promptly-performed" [src] (s.subject r)
    s!"Die rechtlich zugeordnete Mitteilung des Vertragsinhalts an {r.holderReference} wurde durch den Verpflichteten unverzüglich vorgenommen."
    (.all [(dutyToNotifyRule r s).guard, n.scope r s r.asOf src,
      .check "Der Verpflichtete hat selbst mitgeteilt" (n.role == .obligor),
      .fact "Die Mitteilung des Verpflichteten war im Einzelfall unverzüglich" n.legallyPrompt [src]]) (some n.received.occurrence.atTime)

def thirdBuyerNoticeSubstitutesRule (r : Right) (s : ThirdSale) (n : Notice) : Branch String :=
  let src := substituteNoticeSource
  branch "buyers-notification-substitutes-for-obligors-notice" [src] (s.subject r)
    s!"Die konkret zugegangene Mitteilung des Drittkäufers ersetzt gegenüber {r.holderReference} die Mitteilung des Verpflichteten über den Vertragsinhalt."
    (.all [(dutyToNotifyRule r s).guard, n.scope r s r.asOf src,
      .check "Mitteilung stammt vom Drittkäufer" (n.role == .thirdBuyer)]) (some n.received.occurrence.atTime)

structure CalendarRequest where
  purpose : Deadlines.Purpose
  holidays : Deadlines.Holidays := []
  purposeAndPlaceLegallyDetermined : Evidence := .unknown
  deriving Repr

def CalendarRequest.compute (f : CalendarRequest) (d : Deadlines.Date) (span : Deadlines.Span) : Option Tick := do
  if f.purposeAndPlaceLegallyDetermined != .yes then none
  else
    let time ← (Deadlines.evaluate .statute (.period d .event span f.purpose) f.holidays).firstAfter?
    (⟨time, 0⟩ : Moment).tick?

structure FixedExerciseDeadline where
  caseLink : CaseLink
  firstExcluded : Moment
  effectiveDetermination : Occurrence
  legalAndGovernsWithoutNotice : Evidence := .unknown
  deriving Repr

inductive NoticePeriod where
  | statutory (noAlternative : Evidence) (calendar : CalendarRequest)
  | replacesWithSpan (span : Deadlines.Span) (linkedToFirstNoticeLegally : Evidence) (calendar : CalendarRequest)
      (fallback : Option CalendarRequest := none)
  | replacesWithAbsolute (bound : FixedExerciseDeadline) (fallback : Option CalendarRequest := none)
  | unknown | disputed
  deriving Repr

def FixedExerciseDeadline.scope (b : FixedExerciseDeadline) (r : Right) (s : ThirdSale) : Guard :=
  let src := periodAgreedSource
  .all [b.caseLink.scope r s,
    .check "Unabhängige Fristbestimmung ist konkret bezeichnet" !b.effectiveDetermination.name.isEmpty,
    b.effectiveDetermination.observed r.asOf "Festgelegte andere Ausübungsfrist" [src],
    .fact "Diese rechtlich wirksame bestimmte Ausübungsfrist ersetzt die gesetzliche und hängt nicht vom Zugang einer Mitteilung ab"
      b.legalAndGovernsWithoutNotice [src]]

def NoticePeriod.usesLegalBoundary (p : NoticePeriod) (src : String) : Guard :=
  match p with
  | .statutory noAlternative calendar => .all [
      .fact "Wirksam bestimmte andere Frist fehlt nach Prüfung der konkreten Vertragslage" noAlternative [periodAgreedSource],
      .fact "Rechtlich einschlägiger Fristzweck und gegebenenfalls örtliche Kalendergrundlage sind zugeordnet"
        calendar.purposeAndPlaceLegallyDetermined [src]]
  | .replacesWithSpan _ legal calendar _ => .all [
      .fact "Andere wirksame Dauer ist gerade an den ersten gültigen Mitteilungsempfang geknüpft" legal [periodAgreedSource],
      .fact "Vertraglich maßgeblicher Fristzweck und Kalender sind rechtlich bestimmt"
        calendar.purposeAndPlaceLegallyDetermined [src]]
  | .replacesWithAbsolute _ _ => .bottom
  | .unknown => .fact "Gesetzliche oder wirksam bestimmte Frist" .unknown [src, periodAgreedSource]
  | .disputed => .fact "Fristbestimmung und Fristvoraussetzungen sind streitig" .disputed [src, periodAgreedSource]

def NoticePeriod.fromNotice (p : NoticePeriod) (r : Right) (n : Notice) : Option Tick :=
  match p with
  | .statutory _ cal => r.subjectClass.duration.bind (cal.compute n.received.calendar.day)
  | .replacesWithSpan span _ cal _ => cal.compute n.received.calendar.day span
  | _ => none

structure RepresentedReceipt where
  notice : Notice
  holders : List String
  legallyReceivesForTheseHolders : Evidence := .unknown
  deriving Repr

private def RepresentedReceipt.authorityFor (p : RepresentedReceipt) (src holder : String) : Guard := .all [
  .check "Vertretungsbeleg erfasst genau diese erforderliche Person"
    (p.holders.contains holder && p.holders.length == p.holders.eraseDups.length && p.holders.all (!·.isEmpty)),
  .fact "Zu diesem Empfangszeitpunkt wirkt der konkret bezeichnete Zugang rechtlich für die zugeordneten Personen"
    p.legallyReceivesForTheseHolders [src]]

def RepresentedReceipt.scopeFor (p : RepresentedReceipt) (r : Right) (s : ThirdSale)
    (through : Tick) (src holder : String) : Guard :=
  .all [p.notice.eventScope r s through src, p.authorityFor src holder]

inductive NoticeAudience where
  | single (soleHolder : Evidence)
  | stableJoint (holders : List String) (completeMembership : Evidence)
  | changing | unknown | disputed
  deriving Repr

def NoticeAudience.scope (a : NoticeAudience) (r : Right) : Guard :=
  let src := groupSource
  match a with
  | .single e => .fact "Der bezeichnete Empfänger ist für diesen Vorkaufsfall allein berechtigt" e [src]
  | .stableJoint holders e => .all [
    .fact "Alle in der geprüften Zugangsgeschichte dauerhaft Berechtigten sind bestimmt"
      (if e == .no then .unknown else e) [src],
    .check "Gemeinschaftliches Vorkaufsrecht ist den verschiedenen konkret bezeichneten Personen zugeordnet"
      (holders.length ≥ 2 && holders.length == holders.eraseDups.length && holders.contains r.holderReference &&
        holders.all (!·.isEmpty))]
  | .changing => .fact "Für die Frist nach § 469 ist der betroffene Berechtigtenwechsel zeitbezogen rechtlich zuzuordnen"
      .unknown [src, remainingSource]
  | .unknown => .fact "Gesamter maßgeblicher Empfängerkreis dieses Vorkaufsrechts" .unknown [src]
  | .disputed => .fact "Der für diese Mitteilungen maßgebliche Empfängerkreis ist streitig" .disputed [src]

def NoticeAudience.names (a : NoticeAudience) (r : Right) : List String :=
  match a with
  | .single _ => [r.holderReference]
  | .stableJoint holders _ => holders
  | _ => []

structure NoticeDossier where
  entries : List Notice := []
  verifiedThrough : Tick
  earlierNoticesEntirelyKnown : Evidence := .unknown
  period : NoticePeriod
  represented : List RepresentedReceipt := []
  deriving Repr

private def NoticeDossier.relevantReceipts (d : NoticeDossier) (r : Right) (s : ThirdSale)
    (audience : NoticeAudience) (source : String) : List Notice :=
  let recipients := audience.names r
  (d.entries.filter fun n => recipients.contains n.recipient && (n.physicalReceipt r s r.asOf source).established) ++
  ((d.represented.filter fun p => (p.notice.physicalReceipt r s r.asOf source).established &&
    recipients.any fun name => (p.authorityFor source name).established).map (·.notice))

private def Notice.consistentReceipt (n : Notice) (receipts : List Notice) (source : String) : Guard :=
  let actual := receipts.filter (·.legalReceiptAndRequiredContent == .yes)
  let sameAct (other : Notice) := other.received.occurrence.name == n.received.occurrence.name
  let matching := actual.filter sameAct
  let atTime := n.received.occurrence.atTime
  let exactly (other : Notice) := sameAct other && other.received.occurrence.atTime == atTime &&
    other.id == n.id && other.recipient == n.recipient && other.sender == n.sender
  let included := n.legalReceiptAndRequiredContent == .yes && matching.any exactly
  let legalConflict := receipts.any fun other => exactly other &&
    (other.legalReceiptAndRequiredContent == .no || other.legalReceiptAndRequiredContent == .disputed)
  if included && matching.any (fun other => DatedOccurrence.conflictingTime other.received n.received) then
    .fact "Derselbe belegte Empfangsvorgang ist für den relevanten Empfängerkreis widersprüchlich datiert" .disputed [source]
  else if included && legalConflict then
    .fact "Rechtlich vollständiger Empfang derselben Mitteilung ist für denselben Vorgang zugleich bestätigt und bestritten"
      .disputed [source]
  else .top

private def NoticeDossier.consistentWithDeclaration (d : NoticeDossier) (r : Right) (s : ThirdSale)
    (audience : NoticeAudience) (declaration : DatedOccurrence) (source : String) : Guard :=
  let receipts := d.relevantReceipts r s audience source
  if (s.scope r source).established && DatedOccurrence.conflictingTime declaration s.concluded then
    .fact "Drittkauf und Ausübung führen dieselbe Vorgangskennung mit widersprüchlichen Zeiten" .disputed [source]
  else if receipts.any (fun n => n.legalReceiptAndRequiredContent == .yes &&
      DatedOccurrence.conflictingTime n.received declaration) then
    .fact "Mitteilung und Ausübung führen dieselbe Empfangskennung mit widersprüchlichen Zeiten" .disputed [source]
  else .top

def NoticeDossier.completeThrough (d : NoticeDossier) (r : Right) (s : ThirdSale)
    (audience : NoticeAudience) (through : Tick) (src : String) : Guard :=
  let receipts := d.relevantReceipts r s audience src
  .all [audience.scope r, .all ((audience.names r).map fun holder =>
    .any (d.entries.map (fun entry => .all [entry.scopeFor r s through src holder, entry.consistentReceipt receipts src]) ++
      d.represented.map (fun entry => .all [
        entry.scopeFor r s through src holder, entry.notice.consistentReceipt receipts src])))]

def NoticeDossier.expiredAfterReceipt (d : NoticeDossier) (r : Right) (s : ThirdSale) (audience : NoticeAudience)
    (atTime : Tick) : Guard :=
  let source := if r.subjectClass == .land then periodLandSource else periodOtherSource
  let before := if atTime ≤ d.verifiedThrough then d.earlierNoticesEntirelyKnown else Evidence.unknown
  let earlier := Guard.fact "Weitere wirksame frühere Mitteilung und daraus abgelaufene Frist"
    (absentEvidence before) [source]
  let unknownIndependentPeriod := match d.period with
    | .statutory .yes _ | .replacesWithSpan _ .yes _ _ => Guard.bottom
    | _ => .fact "Eine vorrangige empfangsunabhängige Frist könnte bereits abgelaufen sein" .unknown [periodAgreedSource]
  let candidates := d.entries ++ d.represented.map (·.notice)
  let receipts := d.relevantReceipts r s audience source
  .any (earlier :: unknownIndependentPeriod :: candidates.map fun n => .all [
    n.eventScope r s atTime source, n.consistentReceipt receipts source,
    d.completeThrough r s audience n.received.occurrence.atTime source, d.period.usesLegalBoundary source,
    match d.period.fromNotice r n with
    | some t => .check s!"Ausübungsfrist nach dieser Mitteilung ist bereits abgelaufen (erste ausgeschlossene Zeitmarke t={t})" (t ≤ atTime)
    | none =>
      let raw := match d.period with
        | .statutory _ _ => r.subjectClass.duration.bind fun span =>
          (CalendarRequest.mk .other [] .yes).compute n.received.calendar.day span
        | .replacesWithSpan span _ _ _ => (CalendarRequest.mk .other [] .yes).compute n.received.calendar.day span
        | _ => none
      if raw.any (atTime < ·) then .check "Ausübung war bereits vor der nicht weiter verschobenen Fristgrenze" false
      else .fact "Kalendergrenze dieser empfangsbezogenen Frist, gegebenenfalls § 193 und örtliche Feiertage"
        .unknown [source, Deadlines.workingSource]])

def NoticeDossier.fallback (d : NoticeDossier) (r : Right) (s : ThirdSale) (audience : NoticeAudience) (atTime : Tick)
    (calendar : Option CalendarRequest) : Guard :=
  match calendar with
  | some cal => ({ d with period := .statutory .yes cal } : NoticeDossier).expiredAfterReceipt r s audience atTime
  | none => .fact "Maßgebliche gesetzliche Ausübungsfrist nach Wegfall der anderen Bestimmung" .unknown [periodAgreedSource]

def NoticeDossier.expired (d : NoticeDossier) (r : Right) (s : ThirdSale) (audience : NoticeAudience) (atTime : Tick) : Guard :=
  match d.period with
  | .replacesWithAbsolute b fallback =>
    if b.legalAndGovernsWithoutNotice == .no || b.effectiveDetermination.atTime > atTime then
      d.fallback r s audience atTime fallback
    else if (b.scope r s).established then
      match b.firstExcluded.tick? with
      | some t => .all [b.scope r s,
        .check s!"Vereinbarte unabhängige Ausübungsfrist ist abgelaufen (erste ausgeschlossene Zeitmarke t={t})" (t ≤ atTime)]
      | none => .fact "Rechtlich bestimmte andere Fristgrenze" .unknown [periodAgreedSource]
    else .fact "Zuordnung und Rechtswirksamkeit der empfangsunabhängigen Frist" .unknown [periodAgreedSource]
  | .statutory _ _ | .replacesWithSpan _ .yes _ _ => d.expiredAfterReceipt r s audience atTime
  | .replacesWithSpan _ .no _ fallback => d.fallback r s audience atTime fallback
  | .replacesWithSpan _ .unknown _ _ => .fact "Wirksamkeit der an den Empfang geknüpften Ersatzfrist" .unknown [periodAgreedSource]
  | .replacesWithSpan _ .disputed _ _ => .fact "Wirksamkeit der an den Empfang geknüpften Ersatzfrist" .disputed [periodAgreedSource]
  | .unknown => .fact "Ob eine wirksam bestimmte Ausübungsfrist bereits abgelaufen ist" .unknown [periodAgreedSource]
  | .disputed => .fact "Ablauf der konkret bestimmten Ausübungsfrist ist streitig" .disputed [periodAgreedSource]

def statutoryPreemptionDeadlineRule (r : Right) (s : ThirdSale) (n : Notice) (d : NoticePeriod) (land : Bool)
    (soleHolder : Evidence := .unknown) : Branch String :=
  let src := if land then periodLandSource else periodOtherSource
  branch (if land then "two-month-deadline-for-land" else "one-week-deadline-for-other-objects") [src] (s.subject r)
    (if land then "Für den Grundstücksvorkauf ist die gesetzliche Zweimonatsfrist ab erstem wirksamen Empfang der Mitteilung maßgeblich. Dieser konkrete Zugang zum Einzelberechtigten ist nachgewiesen."
     else "Für den Vorkauf des anderen Gegenstands ist die gesetzliche Wochenfrist ab erstem wirksamen Empfang der Mitteilung maßgeblich. Dieser konkrete Zugang zum Einzelberechtigten ist nachgewiesen.")
    (.all [(exerciseOpeningRule r s).guard, n.scope r s r.asOf src, (NoticeAudience.single soleHolder).scope r,
      match d with
      | .statutory absent _ => .all [
        .fact "Eine vorrangige Ausübungsfrist fehlt" absent [periodAgreedSource],
        match r.subjectClass.duration with
        | some _ => .check "Gegenstand fällt in den geprüften Fristzweig" ((r.subjectClass == .land) == land)
        | none => .fact "Gesetzliche Gegenstandsgruppe der Ausübungsfrist" .unknown [src]]
      | .unknown | .disputed => d.usesLegalBoundary src
      | _ => .bottom]) (some n.received.occurrence.atTime)

def determinedPreemptionDeadlineRule (r : Right) (s : ThirdSale) (d : NoticePeriod) : Branch String :=
  let src := periodAgreedSource
  branch "specific-valid-preemption-deadline-replaces-statute" [src] (s.subject r)
    "Für das konkret bezeichnete Vorkaufsrecht gilt die rechtlich wirksam bestimmte Ausübungsfrist anstelle der gesetzlichen Frist."
    (.all [(exerciseOpeningRule r s).guard, match d with
      | .replacesWithAbsolute f _ => f.scope r s
      | .replacesWithSpan _ e _ _ => .fact "Andere bestimmte Dauer ist als Ersatzfrist rechtlich maßgeblich" e [src]
      | .statutory _ _ => .bottom
      | _ => d.usesLegalBoundary src])

structure JointHolder where
  party : String
  decision : RealRightOfPreemption.MemberChoice
  time : Occurrence
  legallyDeterminedForThisRight : Evidence := .unknown
  deriving Repr

inductive Holders where
  | single (soleLegalHolder : Evidence)
  | joint (participants : List JointHolder) (completeMembership : Evidence)
  | unknown | disputed
  deriving Repr

def Holders.noticeAudience : Holders → NoticeAudience
  | .single e => .single e
  | .joint participants complete =>
    if participants.any (fun p => match p.decision with
        | .rightExpired | .didNotExercise => true
        | _ => false) then .changing
    else .stableJoint (participants.map (·.party)) complete
  | .unknown => .unknown
  | .disputed => .disputed

structure Declaration where
  caseLink : CaseLink
  actors : List String
  recipient : String
  received : DatedOccurrence
  validApartFromOriginalSaleForm : Evidence := .unknown
  coversWholeRight : Evidence := .unknown
  purchaseOrderAtSameMark : Evidence := .unknown
  deriving Repr

def JointHolder.recordScope (p : JointHolder) (r : Right) (a : Declaration) : Guard := .all [
  .check "Mitberechtigte Person und zeitlich zugeordnete Entscheidung sind bezeichnet"
    (!p.party.isEmpty && !p.time.name.isEmpty && p.time.atTime ≤ a.received.occurrence.atTime),
  p.time.observed r.asOf "Zeitpunkt der zugeordneten Rechtsstellung oder Entscheidung der mitberechtigten Person" [groupSource, remainingSource],
  .fact s!"Feststellung über {p.party} ist für dieses gemeinsame Recht und diese Ausübung rechtlich gesichert"
    p.legallyDeterminedForThisRight [groupSource, remainingSource]]

def Holders.groupGuard (h : Holders) (r : Right) (a : Declaration) : Guard :=
  match h with
  | .joint ps complete =>
    let names := ps.map (·.party)
    .all [.check "Gemeinschaftliches Vorkaufsrecht ist mehreren verschiedenen Personen zugeordnet"
        (names.length > 1 && names.length == names.eraseDups.length && names.contains r.holderReference),
      .fact "Berechtigtenkreis des konkret gemeinschaftlichen Rechts ist vollständig" complete [groupSource],
      .fact "Die Erklärung betrifft das gemeinschaftliche Vorkaufsrecht in seinem ganzen Umfang" a.coversWholeRight [groupSource],
      .check "Namentlich bezeichnete Erklärende gehören zum zugeordneten Kreis der Berechtigten"
        (!a.actors.isEmpty && a.actors.length == a.actors.eraseDups.length && a.actors.all names.contains),
      .all (ps.map fun p => .all [p.recordScope r a,
        match p.decision with
        | .joined => .check "Alle als mitausübend festgestellten Berechtigten wirken tatsächlich an der Erklärung mit" (a.actors.contains p.party)
        | .rightExpired | .didNotExercise => .check "Festgestellt nicht mitausübende Person gibt keine Ausübungserklärung ab" (!a.actors.contains p.party)
        | .unknown => .fact s!"Mitwirkung der Person {p.party} beim konkret geprüften Vorkauf" .unknown [remainingSource]
        | .disputed => .fact s!"Mitwirkung der Person {p.party} ist streitig" .disputed [remainingSource]])]
  | .single _ => .bottom
  | .unknown => .fact "Ob das Recht allein oder gemeinschaftlich ausgeübt werden muss" .unknown [groupSource]
  | .disputed => .fact "Gemeinschaftsberechtigung ist streitig" .disputed [groupSource]

def Holders.approvesActors (h : Holders) (r : Right) (a : Declaration) : Guard :=
  match h with
  | .single e => .all [.check "Erklärung stammt von dem zugeordneten Einzelberechtigten" (a.actors == [r.holderReference]),
      .fact "Namentlich bezeichnete Person ist allein ausübungsberechtigt" e [exerciseSource]]
  | _ => h.groupGuard r a

structure PreemptionExercise where
  right : Right
  sale : ThirdSale
  ancillary : AncillaryTerms
  holders : Holders
  declaration : Declaration
  notices : NoticeDossier
  deriving Repr

private def PreemptionExercise.identifiedReceipt (f : PreemptionExercise) (source : String) : Guard :=
  let a := f.declaration
  .all [a.caseLink.scope f.right f.sale,
    .check "Erklärung geht dem rechtlich Verpflichteten zu" (a.recipient == f.right.obligor),
    a.received.scope f.right.asOf "Zugang der Vorkaufserklärung" source,
    f.holders.approvesActors f.right a]

private def PreemptionExercise.receiptTimeline (f : PreemptionExercise) (source : String) : Guard :=
  if (f.identifiedReceipt source).established then
    f.notices.consistentWithDeclaration f.right f.sale f.holders.noticeAudience f.declaration.received source
  else .top

def PreemptionExercise.scope (f : PreemptionExercise) : Guard :=
  let r := f.right
  let s := f.sale
  let a := f.declaration
  let src := exerciseSource
  let timing := f.receiptTimeline src
  .all [(exerciseOpeningRule r s).guard, f.ancillary.scope r s src, f.ancillary.assess.allowed,
    f.identifiedReceipt src,
    .fact "Konkrete Ausübungserklärung ist abgesehen von der Form des Kaufvertrags rechtlich wirksam" a.validApartFromOriginalSaleForm [src],
    if timing.established then .all [
      notBefore s.concluded.occurrence.atTime a.received.occurrence.atTime a.purchaseOrderAtSameMark
        "Zugang der Ausübung folgt zeitlich auf Abschluss des Drittkaufs" src,
      .deny (f.notices.expired r s f.holders.noticeAudience a.received.occurrence.atTime)]
    else timing]

def statutoryReceiptExpiryRule (f : PreemptionExercise) : Branch String :=
  let r := f.right
  let s := f.sale
  let receipt := f.declaration.received
  let source := if r.subjectClass == .land then periodLandSource else periodOtherSource
  let timing := f.receiptTimeline source
  branch "statutory-period-expired-at-exercise" [source] (s.subject r)
    "Zum belegten Zeitpunkt des Erklärungsvorgangs war die gesetzliche Frist nach der Mitteilung bereits abgelaufen."
    (.all [(exerciseOpeningRule r s).guard, f.declaration.caseLink.scope r s,
      receipt.scope r.asOf "Bewertungszeitpunkt des Erklärungsvorgangs" source,
      if timing.established then
        match f.notices.period with
        | .statutory .. => f.notices.expiredAfterReceipt r s f.holders.noticeAudience receipt.occurrence.atTime
        | .unknown | .disputed => f.notices.period.usesLegalBoundary source
        | _ => .bottom
      else timing])

def thirdBuyerNoticeToJointHolderRule (f : PreemptionExercise) (person : String) (n : Notice) : Branch String :=
  let src := substituteNoticeSource
  let audience := f.holders.noticeAudience
  branch "buyers-notice-reaches-the-identified-joint-holder" [src] (f.sale.subject f.right ++ ", " ++ person)
    "Die Mitteilung des Drittkäufers ersetzt die Mitteilung des Verpflichteten für die konkret bezeichnete mitberechtigte Person. Zugang für den übrigen Kreis wird gesondert geprüft."
    (.all [(dutyToNotifyRule f.right f.sale).guard, audience.scope f.right,
      (match audience with
        | .stableJoint holders _ => .check "Betroffene Person gehört zum Kreis der Mitberechtigten" (holders.contains person)
        | _ => .fact "Zugeordnete Mitberechtigung an diesem Vorkaufsrecht" .unknown [groupSource]),
      n.scopeFor f.right f.sale f.right.asOf src person,
      .check "Mitteilung stammt vom Drittkäufer" (n.role == .thirdBuyer)]) (some n.received.occurrence.atTime)

def jointStatutoryDeadlineRule (f : PreemptionExercise) (start : DatedOccurrence) (land : Bool) : Branch String :=
  let src := if land then periodLandSource else periodOtherSource
  let r := f.right
  let s := f.sale
  let d := f.notices
  let t := start.occurrence.atTime
  let audience := f.holders.noticeAudience
  branch "statutory-period-starts-at-first-complete-communication" [src] (s.subject r)
    (if land then "Für das gemeinschaftliche Vorkaufsrecht am Grundstück beginnt die Zweimonatsfrist mit dem nachgewiesenen erstmaligen Zugang für sämtliche erforderlichen Personen."
     else "Für das gemeinschaftliche Vorkaufsrecht am anderen Gegenstand beginnt die Wochenfrist mit dem nachgewiesenen erstmaligen Zugang für sämtliche erforderlichen Personen.")
    (.all [(exerciseOpeningRule r s).guard,
      (match audience with
        | .stableJoint _ _ => audience.scope r
        | .single _ => .bottom
        | _ => audience.scope r),
      start.scope r.asOf "Rechtlich zugeordnete Zeitmarke des vollständigen Zugangs" src,
      d.completeThrough r s audience t src,
      .deny (d.completeThrough r s audience (t - 1) src),
      .fact "Der gesamte frühere Zugang von Mitteilungen ist für diese Zeitmarke rechtlich berücksichtigt"
        (if t ≤ d.verifiedThrough then d.earlierNoticesEntirelyKnown else .unknown) [src],
      (match d.period with
        | .statutory absent _ => .all [
          .fact "Eine vorrangige andere Frist fehlt" absent [periodAgreedSource],
          (match r.subjectClass.duration with
            | some _ => .check "Gegenstand fällt in den geprüften Fristzweig" ((r.subjectClass == .land) == land)
            | none => .fact "Gesetzliche Gegenstandsgruppe der Ausübungsfrist" .unknown [src])]
        | .unknown | .disputed => d.period.usesLegalBoundary src
        | _ => .bottom)]) (some t)

def preemptionDeclarationRule (f : PreemptionExercise) : Branch String :=
  branch "effective-declaration-toward-obligor" [exerciseSource] (f.sale.subject f.right)
    "Das Vorkaufsrecht ist durch die konkret zugeordnete wirksam zugegangene Erklärung gegenüber dem Verpflichteten ausgeübt."
    f.scope (some f.declaration.received.occurrence.atTime)

def exerciseFormIndependenceRule (f : PreemptionExercise) : Branch String :=
  branch "exercise-does-not-require-third-sales-form" [formSource] (f.sale.subject f.right)
    "Die Ausübungserklärung bedarf der für den Kaufvertrag bestimmten Form nicht. Die Wirksamkeit des Drittkaufs bleibt eigenständig geprüft."
    (.all [f.sale.scope f.right formSource, f.declaration.caseLink.scope f.right f.sale])

def newPreemptionPurchaseRule (f : PreemptionExercise) : Branch String :=
  branch "distinct-purchase-on-qualified-third-sale-terms" [newSaleSource] (f.sale.subject f.right)
    "Mit der wirksamen Ausübung kommt zwischen Berechtigten und Verpflichtetem ein Kauf zu den rechtlich übernommenen Bestimmungen des Drittkaufs zustande. Anpassung einzelner Vertragsbestimmungen und dinglicher Vollzug werden gesondert beurteilt."
    f.scope (some f.declaration.received.occurrence.atTime)

def jointRightEntiretyRule (f : PreemptionExercise) : Branch String :=
  branch "joint-preemption-right-requires-entire-exercise" [groupSource] (f.sale.subject f.right)
    "Das bezeichnete gemeinschaftliche Vorkaufsrecht wird im Ganzen ausgeübt."
    (.all [f.scope, f.holders.groupGuard f.right f.declaration]) (some f.declaration.received.occurrence.atTime)

def remainingHoldersExerciseRule (f : PreemptionExercise) : Branch String :=
  let src := remainingSource
  let absent := match f.holders with
    | .joint ps _ => Guard.any (ps.map fun p => .all [p.recordScope f.right f.declaration,
      .fact s!"{p.party} übt nicht aus oder das Recht ist für diese Person erloschen" (match p.decision with
        | .rightExpired | .didNotExercise => .yes | .joined => .no | .unknown => .unknown | .disputed => .disputed) [src]])
    | .single _ => .bottom
    | .unknown => .fact "Ausübung nach Nichtteilnahme oder Erlöschen für einen gemeinschaftlich Berechtigten" .unknown [src]
    | .disputed => .fact "Mitwirkung auf dieser Stufe der gemeinschaftlichen Berechtigung ist streitig" .disputed [src]
  branch "remaining-holders-exercise-the-entire-preemption-right" [src] (f.sale.subject f.right)
    "Die verbleibenden Berechtigten üben das gemeinschaftliche Vorkaufsrecht im Ganzen aus, weil die Nichtausübung oder das Erlöschen für mindestens einen gemeinschaftlich Berechtigten feststeht."
    (.all [f.scope, f.holders.groupGuard f.right f.declaration, absent]) (some f.declaration.received.occurrence.atTime)

structure TransferSetting where
  right : String
  originalHolder : String
  transfer : AgreementPosition
  inheritance : AgreementPosition
  limitedToSpecifiedDuration : Evidence := .unknown
  interpretationRemainsInDoubt : Evidence := .unknown
  deriving Repr

def TransferSetting.scope (f : TransferSetting) (r : Right) (src : String) : Guard := .all [r.scope src,
  .check "Rechtsübergang betrifft genau dieses Vorkaufsrecht und die zugeordnete berechtigte Person"
    (f.right == r.id && f.originalHolder == r.holderReference)]

private def agreedOtherwise (p : AgreementPosition) (src : String) : Guard :=
  .fact "Wirksame anderweitige Rechtsbestimmung gestattet den jeweils geprüften Übergang" (match p with
    | .allowed => .yes | .excluded | .noAgreement => .no | .unknown => .unknown | .disputed => .disputed) [src]

def TransferSetting.limitedPresumption (f : TransferSetting) : Guard := .all [
  .fact "Für genau dieses Recht fehlt eine wirksame anderweitige Bestimmung zur Vererblichkeit" (match f.inheritance with
    | .noAgreement => .yes | .allowed | .excluded => .no | .unknown => .unknown | .disputed => .disputed) [limitedSource],
  .fact "Vorkaufsrecht ist auf eine bestimmte Zeit beschränkt" f.limitedToSpecifiedDuration [limitedSource],
  .fact "Nach Auslegung besteht der rechtlich maßgebliche Zweifel über die Vererblichkeit"
    f.interpretationRemainsInDoubt [limitedSource]]

def presumedInheritableTimedRightRule (f : TransferSetting) (r : Right) : Branch String :=
  branch "time-limited-contractual-right-presumed-inheritable" [limitedSource] r.subject
    "Das auf bestimmte Dauer beschränkte schuldrechtliche Vorkaufsrecht ist im vorbezeichneten Auslegungszweifel vererblich."
    (.all [f.scope r limitedSource, f.limitedPresumption])

def transferRule (f : TransferSetting) (r : Right) (inheritance permitted : Bool) : Branch String :=
  let src := if inheritance then inheritanceSource else transferSource
  let chosen := if inheritance then f.inheritance else f.transfer
  let allowed := if inheritance then .any [agreedOtherwise chosen src, f.limitedPresumption] else agreedOtherwise chosen src
  branch (if inheritance then "inheritance-of-contractual-preemption" else "transfer-of-contractual-preemption") [src] r.subject
    (if inheritance then (if permitted then "Das Vorkaufsrecht ist nach der konkret belegten Bestimmung oder Zweifelsregel vererblich."
                         else "Das konkret bezeichnete Vorkaufsrecht geht nach der gesetzlichen Ausgangsregel nicht auf die Erben über.")
     else (if permitted then "Das schuldrechtliche Vorkaufsrecht ist aufgrund der konkret festgestellten anderweitigen Regelung übertragbar."
           else "Das schuldrechtliche Vorkaufsrecht ist nach der gesetzlichen Ausgangsregel nicht übertragbar."))
    (.all [f.scope r src, if permitted then allowed else .deny allowed])

private def dated (name : String) (m : Std.Time.Month.Ordinal) (d : Std.Time.Day.Ordinal) : DatedOccurrence :=
  let cal : Moment := ⟨Std.Time.PlainDate.ofYearMonthDayClip 2026 m d, 0⟩
  ⟨⟨name, cal.tick?.getD 0, .yes⟩, cal, .yes⟩

private def assessment := (dated "Bewertung" 12 15).occurrence.atTime
private def granted := dated "Schuldrechtliche Einräumung" 8 2
private def purchaseMade := dated "Verpflichteter und Dritter schließen Kauf" 8 14
private def right : Right := ⟨"Recht V", "Gegenstand S", .movableOrOther, granted.occurrence, "Verpflichteter A", "Berechtigte B", assessment, .yes, .yes⟩
private def thirdSale : ThirdSale := ⟨"Drittkauf D", right.id, right.object, right.obligor, "Dritter K", purchaseMade,
  .yes, .yes, .ordinary, .no, .no, .doubt, .unknown⟩
private def caseLink := CaseLink.from right thirdSale
private def land : Right := { right with subjectClass := .land }
private def ship : Right := { right with subjectClass := .registeredShip }
private def shipUnderConstruction : Right := { right with subjectClass := .registeredShipUnderConstruction }
private def heirTransfer : ThirdSale := { thirdSale with buyerWouldBeStatutoryHeir := .yes, inViewOfFutureInheritance := .yes }
private def condition : BlockingClause := ⟨caseLink, "Klausel K1", .conditionalOnNonExercise, .yes⟩
private def escape : BlockingClause := { condition with id := "Klausel K2", kind := .withdrawalOnExercise }
private def nothingExtra : AncillaryTerms := ⟨caseLink, .none, .yes⟩
private def withMonetaryReplacement : AncillaryTerms := ⟨caseLink, .required .no (.assessed 12000) .no, .yes⟩
private def essentialExtra : AncillaryTerms := ⟨caseLink, .required .no .notAssessable .no, .yes⟩
private def dispensableExtra : AncillaryTerms := ⟨caseLink, .required .no .notAssessable .yes, .yes⟩
private def overlappingSaleBundle : BundledPrice := ⟨caseLink, 100000, [⟨right.object, 60⟩, ⟨"Sachzusatz Z", 40⟩], .yes⟩
private def extension : BundleExtension := ⟨["Sachzusatz Z"], some (dated "Verpflichteter verlangt Erstreckung" 9 2).occurrence, .yes, .yes⟩
private def deferral : Deferral := ⟨caseLink, 50000, 30000, .yes, .yes, .noMortgageLegallyConfirmed⟩
private def landDeferral : Deferral := { deferral with
  sufficientSecurityActuallyProvided := .no
  collateral := .landMortgage ⟨right.object, .yes, .yes, .agreedMortgage⟩ }
private def shipDeferral : Deferral := { deferral with
  sufficientSecurityActuallyProvided := .no
  collateral := .shipMortgage ⟨right.object, .yes, .yes, .debtWithExistingMortgageCreditedTowardPrice⟩ }
private def firstNotice : Notice := ⟨caseLink, "Mitteilung M1", right.obligor, right.holderReference, .obligor,
  dated "Vollständiger Drittkauf wirksam mitgeteilt" 8 18, .yes, .yes, .unknown⟩
private def secondNotice : Notice := { firstNotice with
  id := "Mitteilung M2"
  received := dated "Zweite Mitteilung" 8 21 }
private def thirdBuyerNotice : Notice := { firstNotice with sender := thirdSale.buyer, role := .thirdBuyer, legallyPrompt := .no }
private def landNotice : Notice := { firstNotice with received := dated "Mitteilung des Grundstückskaufs" 8 20 }
private def calendar : CalendarRequest := {
  purpose := .declaration (some "Beispielort")
  holidays := [⟨(dated "Wochengrenze" 8 25).calendar.day, "Beispielort", .no⟩,
    ⟨(dated "Spätere hypothetische Wochengrenze" 8 28).calendar.day, "Beispielort", .no⟩,
    ⟨(dated "Zweimonatsgrenze" 10 20).calendar.day, "Beispielort", .no⟩]
  purposeAndPlaceLegallyDetermined := .yes }
private def statutory : NoticePeriod := .statutory .yes calendar
private def knownNotices : NoticeDossier := ⟨[firstNotice], assessment, .yes, statutory, []⟩
private def act : Declaration := ⟨caseLink, [right.holderReference], right.obligor,
  dated "Zugegangene Ausübung am letzten gesetzlichen Tag" 8 25, .yes, .yes, .unknown⟩
private def exercised : PreemptionExercise := ⟨right, thirdSale, nothingExtra, .single .yes, act, knownNotices⟩
private def dayAfterWeek := dated "Ausübung nach Ablauf" 8 26
private def dayAfterLand := dated "Ausübung am ersten Tag nach zwei Monaten" 10 21
private def expiredWeek : PreemptionExercise := { exercised with declaration := { act with received := dayAfterWeek } }
private def noEarlierNotice : PreemptionExercise := { exercised with notices := { knownNotices with entries := [] } }
private def landExercise : PreemptionExercise := { exercised with
  right := land
  declaration := { act with received := dated "Ende der Grundstücksfrist" 10 20 }
  notices := { knownNotices with entries := [landNotice] } }
private def fixed : FixedExerciseDeadline := ⟨caseLink, (dated "Absolutes bekanntes erstes Fristende" 8 23).calendar,
  granted.occurrence, .yes⟩
private def longerIndependentDeadline : FixedExerciseDeadline := { fixed with firstExcluded := (dated "Späteres bestimmtes Fristende" 8 30).calendar }
private def alternativeFixed : PreemptionExercise := { expiredWeek with
  notices := { knownNotices with period := .replacesWithAbsolute longerIndependentDeadline } }
private def earlierAbsolute : PreemptionExercise := { noEarlierNotice with
  notices := { noEarlierNotice.notices with period := .replacesWithAbsolute fixed } }
private def ineffectiveAlternative : PreemptionExercise := { exercised with
  notices := { knownNotices with period := .replacesWithAbsolute { fixed with legalAndGovernsWithoutNotice := .no } (some calendar) } }
private def joint := "Mitberechtigte Z"
private def originalJoint : JointHolder := ⟨right.holderReference, .joined, act.received.occurrence, .yes⟩
private def otherJoint : JointHolder := ⟨joint, .joined, act.received.occurrence, .yes⟩
private def both : PreemptionExercise := { exercised with
  holders := .joint [originalJoint, otherJoint] .yes
  declaration := { act with actors := [right.holderReference, joint] } }
private def remaining : PreemptionExercise := { exercised with
  holders := .joint [originalJoint, { otherJoint with decision := .rightExpired, time := (dated "Recht bei Z erloschen" 8 20).occurrence }] .yes }
private def missingGroup : PreemptionExercise := { exercised with holders := .joint [originalJoint, { otherJoint with decision := .unknown }] .yes }
private def otherGetsNotice : Notice := { thirdBuyerNotice with
  id := "Mitteilung an die zweite Mitberechtigte"
  recipient := joint
  received := dated "Zweiter Berechtigter erhält die vollständige Mitteilung" 8 21 }
private def bothAfterFirstWeek : PreemptionExercise := { both with
  declaration := { both.declaration with received := dayAfterWeek } }
private def bothPersonallyNotified : PreemptionExercise := { bothAfterFirstWeek with
  notices := { knownNotices with entries := [firstNotice, otherGetsNotice] } }
private def lastJointDay := dated "Letzter Tag nach gemeinschaftlichem Zugang" 8 28
private def firstExcludedJointDay := dated "Erster ausgeschlossener Tag nach gemeinschaftlichem Zugang" 8 29
private def representedFirstReceipt : RepresentedReceipt :=
  ⟨{ firstNotice with recipient := "Empfangsbevollmächtigte P" }, both.declaration.actors, .yes⟩
private def bothRepresented : PreemptionExercise := { bothAfterFirstWeek with
  notices := { knownNotices with entries := [], represented := [representedFirstReceipt] } }
private def ordinaryTransfer : TransferSetting := ⟨right.id, right.holderReference, .noAgreement, .noAgreement, .no, .yes⟩
private def limitedTransfer : TransferSetting := { ordinaryTransfer with limitedToSpecifiedDuration := .yes }
private def isOpen (b : Branch String) : Bool := !b.supported && !(b.guard.established false)

private def otherShipDeferral : Deferral :=
  let otherMortgage : QualifyingMortgage := ⟨"Anderes registriertes Schiff K44",.yes,.yes,.agreedMortgage⟩
  {shipDeferral with collateral := .shipMortgage otherMortgage}

private def absentShipMortgage : Deferral :=
  {shipDeferral with collateral := .noMortgageLegallyConfirmed}

private def disputedReceipt : Notice :=
  {firstNotice with received := dated firstNotice.received.occurrence.name 8 21}

private def disputedWeek : PreemptionExercise :=
  {expiredWeek with notices := {knownNotices with entries := [firstNotice, disputedReceipt]}}

private def weekendNotice : Notice :=
  {firstNotice with received := dated "Vollständiger Zugang zum registrierten Schiff" 10 3}

private def weekendCalendar : CalendarRequest :=
  {calendar with holidays := [⟨(dated "Bestätigter Werktag am Erklärungsort" 10 12).calendar.day,"Beispielort",.no⟩]}

private def weekendShip : PreemptionExercise :=
  {exercised with
    right := ship
    declaration := {act with received := dated "Ausübung am nächsten Werktag" 10 12}
    notices := {knownNotices with entries := [weekendNotice], period := .statutory .yes weekendCalendar}}

private def dayAfterWeekendShip :=
  {weekendShip with declaration.received := dated "Erster Tag nach der Wochenfrist mit § 193" 10 13}

private def declarationAlias : PreemptionExercise :=
  {exercised with declaration.received := dated firstNotice.received.occurrence.name 8 25}

private def purchaseAlias : PreemptionExercise :=
  let notice := {firstNotice with received := dated purchaseMade.occurrence.name 8 18}
  {expiredWeek with notices.entries := [notice]}

private def jointReceiptAlias : PreemptionExercise :=
  let notice := {otherGetsNotice with received := dated firstNotice.received.occurrence.name 8 21}
  {bothPersonallyNotified with
    declaration.received := firstExcludedJointDay
    notices.entries := [firstNotice,notice]}

private def contentConflict : PreemptionExercise :=
  {expiredWeek with notices.entries :=
    [firstNotice,{firstNotice with legalReceiptAndRequiredContent := .no}]}

private def hasStreit (b : Branch String) : Bool :=
  isOpen b && b.guard.gaps.any (·.evidence == .disputed)

set_option maxHeartbeats 5200000 in
set_option maxRecDepth 8192 in
theorem the_foreign_mortgage_does_not_establish_absence_of_relevant_security :
    isOpen (deferralMortgageExceptionRule ship thirdSale otherShipDeferral true) = true ∧
    (deferralMortgageExceptionRule land thirdSale otherShipDeferral true).guard.established false = true ∧
    (deferralMortgageExceptionRule ship thirdSale otherShipDeferral false).guard.established false = true ∧
    isOpen (deferralSecurityNecessaryRule ship thirdSale otherShipDeferral) = true ∧
    isOpen (actualDeferralRule ship thirdSale otherShipDeferral) = true ∧
    (actualDeferralRule ship thirdSale {otherShipDeferral with sufficientSecurityActuallyProvided := .yes}).supported = true ∧
    (deferralSecurityNecessaryRule ship thirdSale absentShipMortgage).supported = true := by decide +kernel

set_option maxHeartbeats 12500000 in
set_option maxRecDepth 8192 in
theorem the_weekends_and_receipt_identity_affect_the_exercise_deadline :
    weekendShip.notices.period.fromNotice weekendShip.right weekendNotice =
      some dayAfterWeekendShip.declaration.received.occurrence.atTime ∧
    (preemptionDeclarationRule weekendShip).supported = true ∧
    (statutoryReceiptExpiryRule dayAfterWeekendShip).supported = true ∧
    (preemptionDeclarationRule dayAfterWeekendShip).guard.established false = true ∧
    isOpen (statutoryReceiptExpiryRule disputedWeek) = true ∧
    isOpen (preemptionDeclarationRule disputedWeek) = true ∧
    ((statutoryReceiptExpiryRule disputedWeek).guard.gaps.any (·.evidence == .disputed)) = true ∧
    (statutoryReceiptExpiryRule {disputedWeek with notices.entries :=
      [firstNotice, {disputedReceipt with legalReceiptAndRequiredContent := .no}]}).supported = true ∧
    (statutoryReceiptExpiryRule {disputedWeek with notices.entries := [firstNotice, disputedReceipt,
      {firstNotice with received := dated "Selbständig bestätigte weitere Mitteilung" 8 18}]}).supported = true :=
  by decide +kernel

set_option maxHeartbeats 12500000 in
set_option maxRecDepth 8192 in
theorem receipt_conflicts_are_tied_to_the_actual_roles_times_and_legal_content :
    hasStreit (newPreemptionPurchaseRule declarationAlias) = true ∧
    hasStreit (statutoryReceiptExpiryRule purchaseAlias) = true ∧
    hasStreit (statutoryReceiptExpiryRule jointReceiptAlias) = true ∧
    hasStreit (statutoryReceiptExpiryRule contentConflict) = true ∧
    (statutoryReceiptExpiryRule {disputedWeek with notices.entries :=
      [firstNotice,{disputedReceipt with recipient := "Unbeteiligter Empfänger"}]}).supported = true ∧
    (statutoryReceiptExpiryRule {disputedWeek with notices.entries :=
      [firstNotice,{disputedReceipt with role := .other}]}).supported = true ∧
    (statutoryReceiptExpiryRule {expiredWeek with notices.entries := [firstNotice,firstNotice]}).supported = true :=
  by decide +kernel

set_option maxHeartbeats 4200000 in
set_option maxRecDepth 8192 in
theorem contractualThirdSaleAndActualExerciseCases :
    (exerciseOpeningRule right thirdSale).eventAt = some purchaseMade.occurrence.atTime ∧
    (exerciseOpeningRule right { thirdSale with effectiveAgainstPreemptorApartFrom465 := .no }).guard.established false = true ∧
    (preemptionDeclarationRule exercised).eventAt = some act.received.occurrence.atTime ∧
    (preemptionDeclarationRule { exercised with declaration := { act with recipient := "Andere Person" } }).guard.established false = true ∧
    (exerciseFormIndependenceRule exercised).supported = true ∧
    (newPreemptionPurchaseRule exercised).supported = true ∧
    isOpen (newPreemptionPurchaseRule { exercised with declaration := { act with received := purchaseMade } }) = true ∧
    (newPreemptionPurchaseRule { exercised with declaration := { act with received := purchaseMade, purchaseOrderAtSameMark := .yes } }).supported = true ∧
    (blockingClauseIneffectiveAgainstHolderRule right thirdSale condition).supported = true ∧
    (blockingClauseIneffectiveAgainstHolderRule right thirdSale escape).supported = true ∧
    (heirSaleExclusionRule right heirTransfer).supported = true ∧
    (exerciseOpeningRule right { heirTransfer with heirSaleReading := .expressInclusion }).supported = true ∧
    (compulsoryExecutionOrInsolvencyBarRule right { thirdSale with mode := .compulsoryExecution }).supported = true ∧
    (compulsoryExecutionOrInsolvencyBarRule right { thirdSale with mode := .insolvencyEstate }).supported = true ∧
    (preemptionDeclarationRule { exercised with sale := { thirdSale with mode := .insolvencyEstate } }).guard.established false = true := by decide

set_option maxHeartbeats 4200000 in
set_option maxRecDepth 8192 in
theorem ancillaryRequirementsProportionAndMortgageSecurityCases :
    (sidePerformanceRule right thirdSale withMonetaryReplacement .substitute).supported = true ∧
    (sidePerformanceRule right thirdSale essentialExtra .exclusion).supported = true ∧
    (preemptionDeclarationRule { exercised with ancillary := essentialExtra }).guard.established false = true ∧
    (sidePerformanceRule right thirdSale dispensableExtra .dispensable).supported = true ∧
    (preemptionDeclarationRule { exercised with ancillary := dispensableExtra }).supported = true ∧
    overlappingSaleBundle.proportionalNumerator right = 60000 * overlappingSaleBundle.totalValue ∧
    (proportionalBundlePriceRule right thirdSale overlappingSaleBundle).supported = true ∧
    (extendsToNonseparableObjectsRule right thirdSale overlappingSaleBundle extension false).supported = true ∧
    (extendsToNonseparableObjectsRule right thirdSale overlappingSaleBundle { extension with demanded := none } true).supported = false ∧
    (deferralSecurityNecessaryRule right thirdSale deferral).supported = true ∧
    (actualDeferralRule right thirdSale { deferral with sufficientSecurityActuallyProvided := .no }).guard.established false = true ∧
    (deferralMortgageExceptionRule land thirdSale landDeferral false).supported = true ∧
    (deferralMortgageExceptionRule ship thirdSale shipDeferral true).supported = true ∧
    (deferralMortgageExceptionRule shipUnderConstruction thirdSale shipDeferral true).supported = true ∧
    (deferralMortgageExceptionRule right thirdSale shipDeferral true).guard.established false = true := by decide

set_option maxHeartbeats 4200000 in
set_option maxRecDepth 8192 in
theorem contractualNoticeReceiptAndIndependentDeadlineCases :
    (dutyToNotifyRule right thirdSale).supported = true ∧
    (promptNoticeFurnishedRule right thirdSale firstNotice).supported = true ∧
    (thirdBuyerNoticeSubstitutesRule right thirdSale thirdBuyerNotice).supported = true ∧
    (statutoryPreemptionDeadlineRule right thirdSale firstNotice statutory false .yes).supported = true ∧
    (statutoryPreemptionDeadlineRule land thirdSale landNotice statutory true .yes).supported = true ∧
    isOpen (statutoryPreemptionDeadlineRule right thirdSale firstNotice statutory false) = true ∧
    (statutoryPreemptionDeadlineRule right { thirdSale with mode := .insolvencyEstate } firstNotice statutory false .yes).guard.established false = true ∧
    (determinedPreemptionDeadlineRule right heirTransfer alternativeFixed.notices.period).guard.established false = true ∧
    (preemptionDeclarationRule expiredWeek).guard.established false = true ∧
    (preemptionDeclarationRule { expiredWeek with notices := { knownNotices with entries := [firstNotice, secondNotice] } }).guard.established false = true ∧
    (preemptionDeclarationRule { exercised with notices := { knownNotices with entries := [thirdBuyerNotice] } }).supported = true ∧
    (preemptionDeclarationRule landExercise).supported = true ∧
    (preemptionDeclarationRule { landExercise with declaration := { landExercise.declaration with received := dayAfterLand } }).guard.established false = true ∧
    (preemptionDeclarationRule alternativeFixed).supported = true ∧
    (preemptionDeclarationRule earlierAbsolute).guard.established false = true ∧
    (preemptionDeclarationRule ineffectiveAlternative).supported = true ∧
    (preemptionDeclarationRule noEarlierNotice).supported = true ∧
    isOpen (preemptionDeclarationRule { noEarlierNotice with notices := { noEarlierNotice.notices with earlierNoticesEntirelyKnown := .unknown } }) = true ∧
    isOpen (preemptionDeclarationRule { noEarlierNotice with notices := { noEarlierNotice.notices with period := .statutory .unknown calendar } }) = true := by decide

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
theorem jointDeadlineRequiresFirstCompleteReceiptForTheRelevantHolders :
    (newPreemptionPurchaseRule bothAfterFirstWeek).supported = true ∧
    (jointStatutoryDeadlineRule bothAfterFirstWeek firstNotice.received false).guard.established false = true ∧
    (thirdBuyerNoticeToJointHolderRule bothPersonallyNotified joint otherGetsNotice).supported = true ∧
    (thirdBuyerNoticeToJointHolderRule bothPersonallyNotified right.holderReference otherGetsNotice).guard.established false = true ∧
    (jointStatutoryDeadlineRule bothPersonallyNotified otherGetsNotice.received false).eventAt =
      some otherGetsNotice.received.occurrence.atTime ∧
    (newPreemptionPurchaseRule { bothPersonallyNotified with
      declaration := { bothPersonallyNotified.declaration with received := lastJointDay } }).supported = true ∧
    (newPreemptionPurchaseRule { bothPersonallyNotified with
      declaration := { bothPersonallyNotified.declaration with received := firstExcludedJointDay } }).guard.established false = true ∧
    (jointStatutoryDeadlineRule bothRepresented firstNotice.received false).supported = true ∧
    (newPreemptionPurchaseRule bothRepresented).guard.established false = true ∧
    isOpen (newPreemptionPurchaseRule { bothRepresented with notices := { bothRepresented.notices with
      represented := [{ representedFirstReceipt with legallyReceivesForTheseHolders := .unknown }] } }) = true ∧
    isOpen (newPreemptionPurchaseRule { remaining with declaration := { remaining.declaration with received := dayAfterWeek } }) = true := by decide

set_option maxHeartbeats 4200000 in
set_option maxRecDepth 8192 in
theorem collectiveExerciseAndTransferAreSeparatedCases :
    (jointRightEntiretyRule both).supported = true ∧
    (jointRightEntiretyRule { both with declaration := { both.declaration with coversWholeRight := .no } }).guard.established false = true ∧
    (remainingHoldersExerciseRule remaining).supported = true ∧
    isOpen (remainingHoldersExerciseRule missingGroup) = true ∧
    (transferRule ordinaryTransfer right false false).supported = true ∧
    (transferRule ordinaryTransfer right true false).supported = true ∧
    (presumedInheritableTimedRightRule limitedTransfer right).supported = true ∧
    (transferRule limitedTransfer right true true).supported = true ∧
    (transferRule limitedTransfer right false false).supported = true ∧
    (transferRule { limitedTransfer with inheritance := .excluded } right true false).supported = true ∧
    (transferRule { ordinaryTransfer with transfer := .allowed } right false true).supported = true := by decide

private def demo (id description : String) (findings : List (Branch String))
    (issues : List String := []) : PackageCase := ⟨"SV-" ++ id, description, findings, some assessment, [], issues⟩

private def exerciseCases : List PackageCase := [
  demo "WIRKSAMER-DRITTKAUF-UND-AUSUEBUNG" "Der Verpflichtete schließt einen rechtswirksamen Kauf über den genau bezeichneten Gegenstand mit einem Dritten. Die Berechtigte übt ihr Recht rechtzeitig gegenüber dem Verpflichteten aus."
    [exerciseOpeningRule right thirdSale, preemptionDeclarationRule exercised, exerciseFormIndependenceRule exercised, newPreemptionPurchaseRule exercised],
  demo "DRITTKAUF-FREMDE-SACHE" "Der Drittkauf betrifft einen anderen Gegenstand als der zugrunde liegende Vorkauf."
    [exerciseOpeningRule right { thirdSale with object := "Fremder Gegenstand" }],
  demo "VORERKLAERUNG-FALSCHER-EMPFAENGER" "Die namens der Berechtigten abgegebene Erklärung geht einer Person zu, die nicht Verpflichteter oder dessen rechtlich geeignete Empfangsperson ist."
    [preemptionDeclarationRule { exercised with declaration := { act with recipient := "Andere Person" } }],
  demo "AUSUEBUNG-GLEICHE-ZEITMARKE-OFFEN" "Drittkauf und Ausübung tragen dieselbe Zeitmarke. Ob der Kauf bei Ausübung bereits zustande gekommen war, ist ungeklärt."
    [newPreemptionPurchaseRule { exercised with declaration := { act with received := purchaseMade } }],
  demo "NICHTAUSUEBUNGSBEDINGUNG" "Der Drittkauf wird durch Klausel ausdrücklich von der Nichtausübung des Vorkaufsrechts abhängig gemacht. Geprüft wird die Wirkung gegenüber genau dieser Berechtigten."
    [blockingClauseIneffectiveAgainstHolderRule right thirdSale condition],
  demo "RUECKTRITTSVORBEHALT-BEI-AUSUEBUNG" "Der Verkäufer hat sich gegenüber dem Dritten den Rücktritt für den Ausübungsfall vorbehalten."
    [blockingClauseIneffectiveAgainstHolderRule right thirdSale escape],
  demo "ERBENVERKAUF-IM-ZWEIFEL" "Verkauf an einen festgestellten gesetzlichen Erben gerade mit Rücksicht auf sein künftiges Erbrecht. Die Auslegung lässt die Reichweite des Vorkaufsrechts insoweit zweifelhaft."
    [heirSaleExclusionRule right heirTransfer, exerciseOpeningRule right heirTransfer],
  demo "ERBENVERKAUF-AUSDRUECKLICH-ERFASST" "Die Festlegung zum konkret eingeräumten Recht erfasst gerade diesen mit Rücksicht auf das Erbrecht erfolgten Kauf ausdrücklich."
    [heirSaleExclusionRule right { heirTransfer with heirSaleReading := .expressInclusion },
      exerciseOpeningRule right { heirTransfer with heirSaleReading := .expressInclusion }],
  demo "ZWANGSVOLLSTRECKUNGSVERKAUF" "Der bezeichnete Verkauf erfolgt im Wege der Zwangsvollstreckung. Das geprüfte Recht ist schuldrechtlich."
    [compulsoryExecutionOrInsolvencyBarRule right { thirdSale with mode := .compulsoryExecution }],
  demo "INSOLVENZMASSE-SCHULDRECHTLICHER-UMFANG" "Der konkret bezeichnete Verkauf erfolgt aus einer Insolvenzmasse. Für ein anderes Recht können gesonderte Rechtsnormen wirken."
    [compulsoryExecutionOrInsolvencyBarRule right { thirdSale with mode := .insolvencyEstate },
      preemptionDeclarationRule { exercised with sale := { thirdSale with mode := .insolvencyEstate } }],
  demo "GEMEINSCHAFT-IM-GANZEN" "Zwei Mitberechtigte erklären für denselben Drittkauf gemeinsam die Ausübung des Rechts im Ganzen."
    [jointRightEntiretyRule both, newPreemptionPurchaseRule both],
  demo "GEMEINSCHAFT-TEILAUSUEBUNG" "Die Erklärung soll nur einen Teil des einen gemeinschaftlichen Rechts erfassen."
    [jointRightEntiretyRule { both with declaration := { both.declaration with coversWholeRight := .no } }],
  demo "GEMEINSCHAFT-VERBLEIBEN-NACH-ERLOESCHEN" "Für einen Mitberechtigten ist das Recht nach zeitlich zugeordnetem Beleg erloschen. Die verbliebene Person erklärt für die Gemeinschaft die Ausübung im Ganzen."
    [remainingHoldersExerciseRule remaining],
  demo "GEMEINSCHAFT-NICHTAUSUEBUNG-FESTGESTELLT" "Der zweite Berechtigte übt sein Recht rechtlich festgestellt nicht aus. Die verbliebene Berechtigte erfasst das Recht im Ganzen."
    [remainingHoldersExerciseRule { exercised with holders := .joint [originalJoint, { otherJoint with decision := .didNotExercise }] .yes }],
  demo "GEMEINSCHAFT-MITWIRKUNG-OFFEN" "Ob der zweite Mitberechtigte mitausübend ist oder sein Recht nicht ausübt, ist nicht festgestellt."
    [remainingHoldersExerciseRule missingGroup]]

private def agreementCases : List PackageCase := [
  demo "NEBENLEISTUNG-GELDERSATZ" "Die konkret vereinbarte Nebenleistung kann von der Vorkaufsberechtigten nicht selbst erbracht werden. Bewerteter Geldwert beträgt 12.000 Cent."
    [sidePerformanceRule right thirdSale withMonetaryReplacement .substitute],
  demo "NEBENLEISTUNG-UNERSETZBAR-WESENTLICH" "Die nicht erfüllbare Nebenleistung ist nicht in Geld schätzbar und beim Drittkauf rechtlich unerlässlich."
    [sidePerformanceRule right thirdSale essentialExtra .exclusion,
      preemptionDeclarationRule { exercised with ancillary := essentialExtra }],
  demo "NEBENLEISTUNG-FUER-KAUF-ENTBEHRLICH" "Die nicht bewirkbare und nicht schätzbare Nebenleistung kann außer Betracht bleiben. Der Drittkauf wäre rechtlich auch ohne sie zustande gekommen."
    [sidePerformanceRule right thirdSale dispensableExtra .dispensable,
      preemptionDeclarationRule { exercised with ancillary := dispensableExtra }],
  demo "NEBENLEISTUNG-SCHAETZBARKEIT-OFFEN" "Es ist nicht festgestellt, ob für die unverzichtbare Nebenleistung ein Geldwert bestimmt werden kann."
    [sidePerformanceRule right thirdSale { essentialExtra with performance := .required .no .unknown .no } .exclusion],
  demo "GESAMTPREIS-VERHAELTNISMAESSIGER-ANTEIL" "Der Dritte hat zwei konkret zugeordnete Sachen zusammen für 100.000 Cent gekauft. Der rechtlich geprüfte Wertanteil des Vorkaufsgegenstands beträgt 60 von 100."
    [proportionalBundlePriceRule right thirdSale overlappingSaleBundle],
  demo "GESAMTPREIS-ERSTRECKUNG-VERLANGT" "Der verpflichtete Verkäufer kann die weiteren Sachen rechtlich nicht ohne Nachteil trennen und verlangt deshalb vom Berechtigten die Erstreckung."
    [extendsToNonseparableObjectsRule right thirdSale overlappingSaleBundle extension false,
      extendsToNonseparableObjectsRule right thirdSale overlappingSaleBundle extension true],
  demo "GESAMTPREIS-ERSTRECKUNG-TATSAECHLICH-OFFEN" "Die getrennt ausgewiesene Erstreckungsberechtigung ist belegt. Ein Ausübungsereignis dieser Befugnis wurde nicht festgestellt."
    [extendsToNonseparableObjectsRule right thirdSale overlappingSaleBundle { extension with demanded := none } false,
      extendsToNonseparableObjectsRule right thirdSale overlappingSaleBundle { extension with demanded := none } true],
  demo "STUNDUNG-AUSREICHENDE-SICHERHEIT" "Stundung ist für den Drittkäufer rechtlich vereinbart. Der Vorkaufsberechtigte hat für den geprüften Teil tatsächlich ausreichend Sicherheit geleistet."
    [deferralSecurityNecessaryRule right thirdSale deferral, actualDeferralRule right thirdSale deferral],
  demo "STUNDUNG-SICHERHEIT-FEHLT" "Die für den gestundeten Teilbetrag notwendige Sicherheit wurde nach vollständiger Prüfung nicht geleistet. Eine einschlägige Hypothekenausnahme fehlt."
    [deferralSecurityNecessaryRule right thirdSale deferral, actualDeferralRule right thirdSale { deferral with sufficientSecurityActuallyProvided := .no }],
  demo "STUNDUNG-HYPOTHEK-AM-FREMDEN-SCHIFF" "Die Akte belegt eine Hypothek an einem anderen Schiff. Ob für die geprüfte Stundungstranche eine einschlägige Hypothek am tatsächlich betroffenen Schiff besteht, bleibt offen."
    [deferralMortgageExceptionRule ship thirdSale otherShipDeferral true,
      deferralSecurityNecessaryRule ship thirdSale otherShipDeferral, actualDeferralRule ship thirdSale otherShipDeferral],
  demo "STUNDUNG-SCHIFF-HYPOTHEK-AUSGESCHLOSSEN" "Die vollständige Akte schließt eine Hypothekenausnahme für das konkret betroffene eingetragene Schiff und die erfasste Stundungstranche aus."
    [deferralMortgageExceptionRule ship thirdSale absentShipMortgage true,
      deferralSecurityNecessaryRule ship thirdSale absentShipMortgage],
  demo "STUNDUNG-GRUNDBUCHHYPOTHEK" "Die vereinbarte Hypothekenbestellung betrifft gerade das vorkaufsbetroffene Grundstück und den bestimmten gestundeten Betrag."
    [deferralMortgageExceptionRule land thirdSale landDeferral false, actualDeferralRule land thirdSale landDeferral],
  demo "STUNDUNG-SCHIFFSHYPOTHEK" "Ein eingetragenes Schiff ist genau der Vorkaufsgegenstand. Auf den bezeichneten Kaufpreisanteil wird eine bereits an diesem Schiff entsprechend gesicherte Schuld übernommen."
    [deferralMortgageExceptionRule ship thirdSale shipDeferral true],
  demo "STUNDUNG-EINGETRAGENES-SCHIFFSBAUWERK" "Das belegte eingetragene Schiffsbauwerk ist der konkrete Vorkaufsgegenstand mit entsprechend gesicherter Schuld."
    [deferralMortgageExceptionRule shipUnderConstruction thirdSale shipDeferral true],
  demo "STUNDUNG-KEIN-EINGETRAGENES-SCHIFF" "Der Vorkaufsgegenstand ist rechtlich weder eingetragenes Schiff noch eingetragenes Schiffsbauwerk."
    [deferralMortgageExceptionRule right thirdSale shipDeferral true]]

private def noticeCases : List PackageCase := [
  demo "VERPFLICHTETER-TEILT-KAUF-UNVERZUEGLICH-MIT" "Der Verpflichtete teilt der Berechtigten den erforderlichen Vertragsinhalt des bezeichneten Drittkaufs rechtlich unverzüglich mit."
    [dutyToNotifyRule right thirdSale, promptNoticeFurnishedRule right thirdSale firstNotice],
  demo "DRITTKAUEFER-ERSETZT-MITTEILUNG" "Der Drittkäufer übermittelt den vollständigen Vertragsinhalt wirksam an die Berechtigte."
    [thirdBuyerNoticeSubstitutesRule right thirdSale thirdBuyerNotice],
  demo "WOCHENFRIST-ANDERER-GEGENSTAND" "Mitteilung geht am 18. August zu. Die Woche für den konkret bezeichneten anderen Gegenstand endet mit Ablauf des 25. August. Die Ausübung erreicht den Verpflichteten noch an diesem Tag."
    [statutoryPreemptionDeadlineRule right thirdSale firstNotice statutory false .yes, preemptionDeclarationRule exercised],
  demo "ERSTER-TAG-NACH-WOCHENFRIST" "Die Ausübung geht nach der gesetzlich maßgeblichen Wochenfrist ein."
    [preemptionDeclarationRule expiredWeek],
  demo "INSOLVENZVERKAUF-KEINE-469-FRIST" "Der mitgeteilte konkrete Verkauf aus der Insolvenzmasse eröffnet keinen schuldrechtlichen Vorkaufsfall. Die Mitteilung löst deshalb für diese Lage keine Ausübungsfrist nach § 469 aus."
    [dutyToNotifyRule right { thirdSale with mode := .insolvencyEstate },
      statutoryPreemptionDeadlineRule right { thirdSale with mode := .insolvencyEstate } firstNotice statutory false .yes],
  demo "NUR-ERSTE-MITBERECHTIGTE-ERREICHT" "Nur eine von zwei feststehenden Mitberechtigten hat bei vollständig dokumentierter Zugangsgeschichte die Mitteilung erhalten. Ihre alleinige Empfangszeit setzt die gemeinsame Wochenfrist nicht in Gang."
    [jointStatutoryDeadlineRule bothAfterFirstWeek firstNotice.received false, newPreemptionPurchaseRule bothAfterFirstWeek],
  demo "VOLLSTAENDIGER-ZUGANG-ZWEI-MITBERECHTIGTE" "Die erste Berechtigte erhält die Mitteilung von der verpflichteten Person am 18. August. Die zweite erhält sie am 21. August vollständig vom Drittkäufer. Die gemeinsame Erklärung geht am letzten Tag der Wochenfrist zu."
    [thirdBuyerNoticeToJointHolderRule bothPersonallyNotified joint otherGetsNotice,
      jointStatutoryDeadlineRule bothPersonallyNotified otherGetsNotice.received false,
      newPreemptionPurchaseRule { bothPersonallyNotified with
        declaration := { bothPersonallyNotified.declaration with received := lastJointDay } }],
  demo "ABLAUF-NACH-ZUGANG-AN-ALLE" "Das letzte Mitglied hat die vollständige Mitteilung am 21. August erhalten. Die gemeinsame Ausübung erreicht den Verpflichteten erst am 29. August."
    [jointStatutoryDeadlineRule bothPersonallyNotified otherGetsNotice.received false,
      newPreemptionPurchaseRule { bothPersonallyNotified with
        declaration := { bothPersonallyNotified.declaration with received := firstExcludedJointDay } }],
  demo "VERTRETUNGSZUGANG-ERFASST-ALLE" "Eine Empfangsbevollmächtigte erhält die vollständige Mitteilung am 18. August nachweislich mit Rechtswirkung für beide Mitberechtigte. Der Zugang der Ausübung am 26. August liegt hinter der Wochenfrist."
    [jointStatutoryDeadlineRule bothRepresented firstNotice.received false, newPreemptionPurchaseRule bothRepresented],
  demo "VERTRETUNGSWIRKUNG-OFFEN" "Die Empfangsperson ist bestimmt und die Mitteilung bei ihr eingegangen. Ob der Zugang für beide Mitberechtigte wirkt, bleibt offen."
    [newPreemptionPurchaseRule { bothRepresented with notices := { bothRepresented.notices with
      represented := [{ representedFirstReceipt with legallyReceivesForTheseHolders := .unknown }] } }],
  demo "BERECHTIGTENWECHSEL-FRISTWIRKUNG-OFFEN" "Eine Mitberechtigte scheidet nach der ersten Mitteilung aus. Ob sich dadurch ein rechtlich maßgeblicher Zugang mit Auswirkung auf die später erklärte Ausübung ergibt, bleibt offen."
    [newPreemptionPurchaseRule { remaining with declaration := { remaining.declaration with received := dayAfterWeek } }],
  demo "ZWEITE-MITTEILUNG-KEIN-NEUBEGINN" "Eine spätere zusätzliche Mitteilung wird in dieselbe Akte aufgenommen. Die erste wirksame Mitteilung ist maßgeblich."
    [preemptionDeclarationRule { expiredWeek with notices := { knownNotices with entries := [firstNotice, secondNotice] } }],
  demo "EMPFANG-WIDERSPRUECHLICH-DATIERT" "Zwei Belege ordnen denselben wirksamen Empfang am 18. und 21. August derselben berechtigten Person zu. Der Ablauf der Wochenfrist bleibt bei der Ausübung am 26. August streitig."
    [statutoryReceiptExpiryRule disputedWeek, preemptionDeclarationRule disputedWeek],
  demo "EMPFANG-WIDERSPRUCH-ZU-KAUF-ODER-AUSUEBUNG" "Mitteilung und tatsächliche Ausübung werden im ersten Vergleich mit derselben Kennung zu verschiedenen Zeiten geführt. Im zweiten Vergleich benutzen Drittkauf und tatsächliche Mitteilung dieselbe Kennung mit zwei Zeiten."
    [newPreemptionPurchaseRule declarationAlias, statutoryReceiptExpiryRule purchaseAlias],
  demo "EMPFANG-ZWEIER-MITBERECHTIGTER-WIDERSPRUCH" "Die für beide Mitberechtigten angeblich wirksame Mitteilung trägt dieselbe Vorgangskennung und zwei verschiedene Zeiten."
    [statutoryReceiptExpiryRule jointReceiptAlias, newPreemptionPurchaseRule jointReceiptAlias],
  demo "EMPFANG-INHALT-WIDERSPRUECHLICH-BELEGT" "Rechtlich vollständiger Empfang derselben Nachricht zum selben Zeitpunkt und bei derselben Person ist sowohl bejaht als auch ausdrücklich verneint."
    [statutoryReceiptExpiryRule contentConflict, preemptionDeclarationRule contentConflict],
  demo "SCHIFF-WOCHENFRIST-AM-ERSTEN-WERKTAG" "Die vollständige Mitteilung zum Schiffsvorkauf geht am Samstag, 3. Oktober 2026, zu. Der darauffolgende Samstag und Sonntag verschieben das Fristende auf Montag, 12. Oktober. Für den Erklärungsort ist Montag als Werktag belegt."
    [statutoryPreemptionDeadlineRule ship thirdSale weekendNotice weekendShip.notices.period false .yes,
      statutoryReceiptExpiryRule weekendShip, preemptionDeclarationRule weekendShip],
  demo "SCHIFF-ERSTER-TAG-NACH-DER-WOCHENFRIST" "Dieselbe wirksame Mitteilung und dieselben Feiertagsbelege liegen vor. Die konkrete Vorkaufserklärung erreicht die verpflichtete Person am Dienstag, 13. Oktober."
    [statutoryReceiptExpiryRule dayAfterWeekendShip, preemptionDeclarationRule dayAfterWeekendShip],
  demo "ZWEI-MONATE-GRUNDSTUECK" "Für das konkret betroffene Grundstück wurde die Mitteilung am 20. August rechtlich empfangen. Die Ausübung geht am letzten Tag der Zweimonatsfrist zu."
    [statutoryPreemptionDeadlineRule land thirdSale landNotice statutory true .yes, preemptionDeclarationRule landExercise],
  demo "ERSTER-TAG-NACH-ZWEIMONATSFRIST" "Die Ausübung des schuldrechtlichen Grundstücksvorkaufsrechts geht am ersten ausgeschlossenen Kalendertag zu."
    [preemptionDeclarationRule { landExercise with declaration := { landExercise.declaration with received := dayAfterLand } }],
  demo "ANDERE-BESTIMMTE-FRIST" "Für das bezeichnete Recht wurde wirksam eine andere absolute Frist bestimmt. Die Erklärung geht während dieser längeren Frist zu."
    [determinedPreemptionDeadlineRule right thirdSale alternativeFixed.notices.period, preemptionDeclarationRule alternativeFixed],
  demo "ANDERE-FRIST-AUCH-OHNE-MITTEILUNG" "Eine andere wirksam bestimmte Frist ist für dieses Vorkaufsrecht unabhängig vom Zugang einer Mitteilung maßgeblich. Sie ist bereits abgelaufen."
    [determinedPreemptionDeadlineRule right thirdSale earlierAbsolute.notices.period, preemptionDeclarationRule earlierAbsolute],
  demo "UNWIRKSAME-ERSATZFRIST" "Die festgelegte Ersatzfrist ist ausdrücklich rechtsunwirksam. Die gesetzliche Wochenfrist bleibt maßgeblich und ist beim Empfang der Ausübung noch nicht abgelaufen."
    [determinedPreemptionDeadlineRule right thirdSale ineffectiveAlternative.notices.period, preemptionDeclarationRule ineffectiveAlternative],
  demo "MITTEILUNGSGESCHICHTE-OFFEN" "Eine frühere wirksame Mitteilung ist nicht ausgeschlossen. Die Rechtzeitigkeit der konkret zugegangenen Erklärung bleibt offen."
    [preemptionDeclarationRule { noEarlierNotice with notices := { noEarlierNotice.notices with earlierNoticesEntirelyKnown := .unknown } }],
  demo "KEINE-FRUEHERE-MITTEILUNG" "Die rechtlich vollständige Akte belegt, dass vor der Erklärung keine wirksame Mitteilung erfolgt ist. Eine unabhängige Fristbestimmung fehlt ausdrücklich."
    [preemptionDeclarationRule noEarlierNotice]]

private def transferCases : List PackageCase := [
  demo "UNUEBERTRAGBAR-UNVERERBLICH" "Für das konkret fortbestehende Recht fehlt eine anderweitige Bestimmung. Eine bestimmte zeitliche Beschränkung ist ausgeschlossen."
    [transferRule ordinaryTransfer right false false, transferRule ordinaryTransfer right true false],
  demo "UEBERTRAGUNG-AUSDRUECKLICH-GESTATTET" "Für genau dieses Recht wurde die Übertragbarkeit ausdrücklich wirksam bestimmt."
    [transferRule { ordinaryTransfer with transfer := .allowed } right false true],
  demo "VERERBLICHKEIT-AUSDRUECKLICH-BESTIMMT" "Für genau dieses Recht wurde die Vererblichkeit ausdrücklich wirksam bestimmt."
    [transferRule { ordinaryTransfer with inheritance := .allowed } right true true],
  demo "BEFRISTETES-RECHT-VERERBLICHKEIT-IM-ZWEIFEL" "Das Vorkaufsrecht ist rechtlich auf eine bestimmte Zeit beschränkt. Zur Vererblichkeit verbleibt ein Auslegungszweifel."
    [presumedInheritableTimedRightRule limitedTransfer right, transferRule limitedTransfer right true true,
      transferRule limitedTransfer right false false],
  demo "BEFRISTET-MIT-ANDERER-VERERBLICHKEITSREGEL" "Trotz Befristung ergibt sich aus der ausdrücklich wirksamen anderweitigen Regelung, dass gerade dieses Recht nicht vererblich sein soll."
    [presumedInheritableTimedRightRule { limitedTransfer with inheritance := .excluded } right,
      transferRule { limitedTransfer with inheritance := .excluded } right true false]]

def package : Package := {
  id := "contractual-preemption"
  title := "Schuldrechtlicher Vorkauf (§§ 463–473 BGB)"
  cases := exerciseCases ++ agreementCases ++ noticeCases ++ transferCases
}

end GermanLegalLean.BGB.ContractualPreemption
