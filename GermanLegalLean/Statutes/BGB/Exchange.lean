import GermanLegalLean.Statutes.BGB.PurchaseDefectRemediesAndLimitation
import GermanLegalLean.Statutes.BGB.PurchaseRiskAndCosts
import GermanLegalLean.Statutes.BGB.SpecialPurchaseSubjects

namespace GermanLegalLean.BGB.Exchange

open PerformanceBreach (Occurrence)
open PurchaseObligationsAndLegalDefects (Sale ThirdPartyRight RegistryRight)
open PurchaseDefectRemediesAndLimitation (Remedy)

abbrev source := "bgb.480.1.corresponding-purchase-rules-for-exchange"

inductive ObjectKind where
  | thing | right | otherNonThing | unknown | disputed
  deriving BEq, Repr

structure Promise where
  provider : String
  object : String
  kind : ObjectKind
  realProperty : Evidence := .unknown
  derivesFromExchangeAgreement : Evidence := .unknown
  deriving Repr

inductive Direction where
  | firstToSecond | secondToFirst
  deriving BEq, Repr

structure Agreement where
  id : String
  first : Promise
  second : Promise
  concluded : Occurrence
  asOf : Tick
  pinnedLawApplies : Evidence := .unknown
  legallyEffectiveExchangeUnder480 : Evidence := .unknown
  deriving Repr

def Agreement.promise (f : Agreement) : Direction → Promise
  | .firstToSecond => f.first
  | .secondToFirst => f.second

def Agreement.receiver (f : Agreement) : Direction → String
  | .firstToSecond => f.second.provider
  | .secondToFirst => f.first.provider

def Agreement.scope (f : Agreement) : Guard := .all [
  .check "Tausch und zwei verschiedene Beteiligte mit eigenen Leistungsversprechen sind bezeichnet"
    (!f.id.isEmpty && !f.first.provider.isEmpty && !f.second.provider.isEmpty && f.first.provider != f.second.provider),
  f.concluded.observed f.asOf "Abschluss des bezeichneten Tauschvertrags" [source],
  .fact "Gepinnter Wortlaut des § 480 ist auf den konkreten Tausch zeitlich anwendbar" f.pinnedLawApplies [source],
  .fact "Vertrag ist als wirksamer Tausch im Sinne des § 480 BGB rechtlich festgestellt"
    f.legallyEffectiveExchangeUnder480 [source]]

def Agreement.leg (f : Agreement) (d : Direction) : Guard :=
  let p := f.promise d
  .all [f.scope, .check "Gegenstand dieser Leistungspflicht ist bezeichnet" !p.object.isEmpty,
    .fact "Diese konkret zugeordnete Überlassung ist in der angegebenen Richtung geschuldete Tauschleistung"
      p.derivesFromExchangeAgreement [source]]

def Agreement.subject (f : Agreement) (d : Direction) : String :=
  s!"Tausch {f.id}, {(f.promise d).object} von {(f.promise d).provider} an {f.receiver d}"

def Agreement.objectIs (f : Agreement) (d : Direction) (kind : ObjectKind) : Guard :=
  let evidence := match (f.promise d).kind with
    | .unknown => Evidence.unknown | .disputed => Evidence.disputed | actual => if actual == kind then .yes else .no
  .fact (match kind with
    | .thing => "Geschuldeter Tauschgegenstand ist rechtlich eine Sache"
    | .right => "Geschuldeter Tauschgegenstand ist rechtlich ein übertragbares oder zu begründendes Recht"
    | .otherNonThing => "Geschuldeter Tauschgegenstand ist rechtlich ein anderer Gegenstand"
    | _ => "Art dieses geschuldeten Tauschgegenstands ist festgestellt") evidence [source]

structure LegRef where
  agreement : String
  thingOrRight : String
  provider : String
  receiver : String
  deriving BEq, Repr

def LegRef.from (f : Agreement) (d : Direction) : LegRef :=
  ⟨f.id, (f.promise d).object, (f.promise d).provider, f.receiver d⟩

def LegRef.scope (r : LegRef) (f : Agreement) (d : Direction) : Guard :=
  .check "Beleg gehört zu diesem Tausch, genau dem Gegenstand und seiner versprochenen Leistungsrichtung"
    (r == LegRef.from f d)

/-- Verwendet gemeinsame kaufrechtliche Identifikatoren für Beteiligte, Sache
und Zeit. Das Feld eines wirksamen Kaufvertrags bleibt bewusst offen. -/
def Agreement.comparisonFrame (f : Agreement) (d : Direction) : Sale :=
  let p := f.promise d
  ⟨f.id, p.provider, f.receiver d, p.object, f.concluded, f.asOf, .unknown, p.realProperty⟩

private def branch (id : String) (otherSources : List String) (subject outcome : String) (guard : Guard)
    (t : Option Tick := none) : Branch String :=
  ⟨"exchange-" ++ id, source :: otherSources, subject, outcome, guard, if guard.established then t else none⟩

def correspondingPurchaseLawRule (f : Agreement) : Branch String :=
  branch "purchase-provisions-apply-correspondingly" [] ("Tausch " ++ f.id)
    "Auf den rechtlich bezeichneten Tausch finden die Vorschriften über den Kauf entsprechend Anwendung."
    f.scope (some f.concluded.atTime)

inductive CoveredRule where
  | specified (purchaseRule : SpecialPurchaseSubjects.PurchaseRule)
  | separatelyIdentified (pinpoint : String) (isAProvisionOnPurchase : Evidence)
  deriving Repr

def CoveredRule.citation : CoveredRule → String
  | .specified r => r.citation | .separatelyIdentified name _ => name

def CoveredRule.scope : CoveredRule → Guard
  | .specified .buyerPriceAndAcceptance =>
    .fact "Zahlungs- und Abnahmepflicht aus § 433 Abs. 2 werden im Tausch getrennt zugeordnet" .unknown [source]
  | .specified _ => .top
  | .separatelyIdentified name statutory => .all [
    .check "Kaufvorschrift ist durch eine genaue Fundstelle konkret bezeichnet" !name.isEmpty,
    .fact "Die bezeichnete Norm ist im konkret bezeichneten Ausschnitt eine Vorschrift über den Kauf" statutory [source]]

structure Correspondence where
  leg : LegRef
  purchaseRule : CoveredRule
  correspondingApplicationOfThisRule : Evidence := .unknown
  correspondingReach : String
  deriving Repr

def correspondingSpecificRule (f : Agreement) (d : Direction) (b : Correspondence) : Branch String :=
  branch "specified-purchase-rule-with-assessed-correspondence" [] (f.subject d)
    s!"{b.purchaseRule.citation} ist im rechtlich bestimmten Teilbereich entsprechend anzuwenden ({b.correspondingReach})."
    (.all [f.leg d, b.leg.scope f d, b.purchaseRule.scope,
      .check "Sachlicher Teilbereich der entsprechenden Anwendung ist konkret bezeichnet" !b.correspondingReach.isEmpty,
      .fact "Entsprechende Anwendbarkeit gerade dieser Vorschrift in diesem Umfang ist rechtlich festgestellt"
        b.correspondingApplicationOfThisRule [source]])

inductive Obligation where
  | handOver | procureOwnership | procureConformity | takeDelivery | procureRight
  deriving Repr

def Obligation.key : Obligation → String
  | .handOver => "provide-object" | .procureOwnership => "procure-title" | .procureConformity => "provide-conformity"
  | .takeDelivery => "receive-object" | .procureRight => "procure-right"

def Obligation.refs : Obligation → List String
  | .handOver => [PurchaseObligationsAndLegalDefects.deliverySource]
  | .procureOwnership => [PurchaseObligationsAndLegalDefects.titleSource]
  | .procureConformity => [PurchaseObligationsAndLegalDefects.conformitySource]
  | .takeDelivery => [PurchaseObligationsAndLegalDefects.acceptanceSource]
  | .procureRight => [SpecialPurchaseSubjects.analogySource, PurchaseObligationsAndLegalDefects.titleSource]

def Obligation.outcome (o : Obligation) (provider receiver item : String) : String :=
  match o with
  | .handOver => s!"{provider} schuldet {receiver} die Übergabe der konkret bezeichneten Tauschsache {item}."
  | .procureOwnership => s!"{provider} schuldet {receiver} die Eigentumsverschaffung an der konkret bezeichneten Tauschsache {item}."
  | .procureConformity => s!"{provider} schuldet {receiver} die Verschaffung der konkret bezeichneten Tauschsache {item} frei von Sach- und Rechtsmängeln."
  | .takeDelivery => s!"{receiver} schuldet gegenüber {provider} die Abnahme der konkret bezeichneten Tauschsache {item}."
  | .procureRight => s!"{provider} schuldet {receiver} die Verschaffung des konkret bezeichneten Rechts {item} im Tausch."

def exchangeObligationRule (f : Agreement) (d : Direction) (o : Obligation) : Branch String :=
  let p := f.promise d
  branch o.key o.refs (f.subject d) (o.outcome p.provider (f.receiver d) p.object)
    (.all [f.leg d, f.objectIs d (match o with | .procureRight => .right | _ => .thing)])
    (some f.concluded.atTime)

structure ExchangeHandover where
  leg : LegRef
  occurred : Occurrence
  legallyOperatesAsHandover : Evidence := .unknown
  deriving Repr

def ExchangeHandover.scope (h : ExchangeHandover) (f : Agreement) (d : Direction) : Guard :=
  let src := PurchaseRiskAndCosts.deliveryRiskSource
  .all [h.leg.scope f d, .check "Übergabeereignis liegt frühestens beim Tauschabschluss"
    (f.concluded.atTime ≤ h.occurred.atTime),
    h.occurred.observed f.asOf "Tatsächliche Übergabe der konkret geschuldeten Tauschsache" [src],
    .fact "Übergabe der Kaufsache entspricht im geprüften Fall dem rechtlichen Vollzug dieser konkreten Tauschlieferung"
      h.legallyOperatesAsHandover [src]]

def riskByHandoverRule (f : Agreement) (d : Direction) (h : ExchangeHandover) : Branch String :=
  let src := PurchaseRiskAndCosts.deliveryRiskSource
  branch "risk-passes-with-handover-of-this-object" [src] (f.subject d)
    s!"Die Gefahr des zufälligen Untergangs und der zufälligen Verschlechterung dieser Tauschsache geht mit ihrer Übergabe auf {f.receiver d} über."
    (.all [f.leg d, f.objectIs d .thing, h.scope f d]) (some h.occurred.atTime)

structure Adjustment where
  agreement : String
  payer : String
  payee : String
  amount : Nat
  unit : String
  specificallyPromisedWithThisExchange : Evidence := .unknown
  deriving Repr

def Adjustment.scope (a : Adjustment) (f : Agreement) : Guard := .all [
  .check "Ausgleich gehört zu diesem Tausch und genau seinen beiden verschiedenen Parteien"
    (a.agreement == f.id && ((a.payer == f.first.provider && a.payee == f.second.provider) ||
      (a.payer == f.second.provider && a.payee == f.first.provider))),
  .check "Vereinbarter Betrag und Rechnungseinheit sind bestimmt" (a.amount > 0 && !a.unit.isEmpty),
  .fact "Genau dieser Geldausgleich wurde für den konkreten Tausch wirksam vereinbart"
    a.specificallyPromisedWithThisExchange [source]]

inductive Counterpayment where
  | onlyMutualNonMonetaryPerformance (established : Evidence)
  | withAdjustment (term : Adjustment)
  | unknown | disputed
  deriving Repr

def noMonetaryPriceRule (f : Agreement) (a : Counterpayment) : Branch String :=
  let src := PurchaseObligationsAndLegalDefects.priceSource
  branch "no-separate-price-in-the-mutual-exchange" [src] ("Tausch " ++ f.id)
    "Nach der vollständig belegten Abrede ist neben den wechselseitigen Tauschleistungen kein Geldbetrag geschuldet."
    (.all [f.scope, match a with
      | .onlyMutualNonMonetaryPerformance legal => .fact "Geprüfte Vertragsabreden sehen allein wechselseitige Sach- oder Rechtsleistungen vor"
          legal [source]
      | .withAdjustment term =>
        if (term.scope f).established then .deny (term.scope f)
        else .fact "Eine vollständige Beurteilung einer möglichen zusätzlichen Zahlung fehlt"
          (if term.specificallyPromisedWithThisExchange == .disputed then .disputed else .unknown) [source]
      | .unknown => .fact "Eine vollständige Beurteilung einer möglichen zusätzlichen Zahlung fehlt" .unknown [source]
      | .disputed => .fact "Eine zusätzliche Zahlung ist für diesen Tausch streitig" .disputed [source]])

def agreedAdjustmentRule (f : Agreement) (a : Counterpayment) : Branch String :=
  let (text, guard) := match a with
    | .withAdjustment term => (
      s!"Aus der ausdrücklich zugeordneten Zusatzabrede schuldet {term.payer} gegenüber {term.payee} den vereinbarten Ausgleich von {term.amount} {term.unit}.",
      term.scope f)
    | .onlyMutualNonMonetaryPerformance legal => ("Eine gesonderte Ausgleichspflicht besteht bei einer konkreten zusätzlichen Abrede.",
        .fact "Eine zusätzliche Zahlungsabrede für diesen Tausch ist festgestellt"
          (if legal == .yes then .no else if legal == .disputed then .disputed else .unknown) [source])
    | .unknown => ("Eine gesonderte Ausgleichspflicht besteht bei einer konkreten zusätzlichen Abrede.",
        .fact "Gegenstand und Wirksamkeit einer möglichen zusätzlichen Zahlungsabrede" .unknown [source])
    | .disputed => ("Eine gesonderte Ausgleichspflicht besteht bei einer konkreten zusätzlichen Abrede.",
        .fact "Vorliegen und Umfang einer Zahlung als zusätzlicher Ausgleich sind streitig" .disputed [source])
  branch "specifically-promised-monetary-adjustment" [] ("Tausch " ++ f.id) text (.all [f.scope, guard])

inductive DefectBasis where
  | quality (requirement : PurchaseProductConformity.Attribute)
  | unassumedRight (right : ThirdPartyRight)
  | falseEntry (right : RegistryRight)
  | unknown | disputed
  deriving Repr

def DefectBasis.refs : DefectBasis → List String
  | .quality a => PurchaseProductConformity.riskSource :: a.kind.source :: a.kind.detail
  | .unassumedRight _ => [PurchaseObligationsAndLegalDefects.thirdPartySource]
  | .falseEntry _ => [PurchaseObligationsAndLegalDefects.registrySource]
  | _ => []

structure Defect where
  leg : LegRef
  id : String
  reference : Tick
  referenceLegallyDeterminedForThisDefect : Evidence := .unknown
  basis : DefectBasis
  deriving Repr

def Defect.basisGuard (f : Defect) (exchange : Agreement) (d : Direction) : Guard :=
  let position := exchange.comparisonFrame d
  match f.basis with
  | .quality a =>
    let c := a.criterion
    .all [.check "Das konkret bezeichnete Merkmal gehört zu den vereinbarten Eigenschaften dieser Tauschsache"
      (a.kind == .agreedQuality && c.id == f.id),
      c.observation.scope { sale := position, riskAt := some f.reference }, c.presence, .deny c.metAtRisk]
  | .unassumedRight right => .all [.check "Bezeichneter Rechtsmangel und bestrittenes Drittrecht stimmen überein"
      (right.identity.right == f.id), right.exercisable position f.reference,
      .deny (.fact "Empfänger hat gerade dieses Drittrecht im konkreten Tauschvertrag übernommen"
        right.expresslyOrImplicitlyAssumedInSale [PurchaseObligationsAndLegalDefects.thirdPartySource])]
  | .falseEntry right => .all [.check "Bezeichneter Rechtsmangel und betroffene Grundbucheintragung stimmen überein"
      (right.identity.right == f.id), right.adverse position f.reference]
  | .unknown => .fact "Konkreter Mangel dieser Tauschleistung ist rechtlich offen" .unknown [source]
  | .disputed => .fact "Der konkrete Mangel für diese Tauschleistung ist streitig" .disputed [source]

def Defect.scope (f : Defect) (exchange : Agreement) (d : Direction) : Guard := .all [
  exchange.leg d, exchange.objectIs d .thing, f.leg.scope exchange d,
  .check "Ein konkreter Mangel und ein Bezugspunkt zwischen Tauschschluss und Bewertung sind angegeben"
    (!f.id.isEmpty && exchange.concluded.atTime ≤ f.reference && f.reference ≤ exchange.asOf),
  .fact "Zeitmarke ist der rechtlich maßgebliche Bezugspunkt für diesen konkreten Mangel"
    f.referenceLegallyDeterminedForThisDefect (source :: f.basis.refs),
  if let .falseEntry _ := f.basis then
    .fact "Betroffene Tauschsache ist das Grundstück der konkret untersuchten Grundbucheintragung"
      (exchange.promise d).realProperty f.basis.refs
  else .top,
  f.basisGuard exchange d]

def exchangeDefectRule (f : Agreement) (d : Direction) (defect : Defect) : Branch String :=
  branch "specifically-proved-defect-of-exchange-performance" defect.basis.refs (f.subject d ++ ", " ++ defect.id)
    "Für diese konkrete Leistung im Tausch ist der bezeichnete Mangel im entsprechenden kaufrechtlichen Umfang nachgewiesen."
    (defect.scope f d) (some defect.reference)

structure RemedyReview where
  leg : LegRef
  forDefect : String
  defectReference : Tick
  kind : Remedy
  correspondingConditionsEstablished : Evidence := .unknown
  remedyNotBarredByOtherRuleOrAgreement : Evidence := .unknown
  deriving Repr

def exchangeRemedyRule (f : Agreement) (d : Direction) (defect : Defect) (r : RemedyReview) : Branch String :=
  let src := r.kind.source
  branch ("defect-remedy-" ++ r.kind.key) (src :: defect.basis.refs) (f.subject d ++ ", " ++ defect.id)
    s!"{f.receiver d} kann hinsichtlich dieses Mangels gegenüber {(f.promise d).provider} das zugeordnete Recht geltend machen ({r.kind.route})."
    (.all [defect.scope f d, r.leg.scope f d,
      .check "Geprüftes Mängelrecht betrifft denselben bezeichneten Mangel und denselben maßgeblichen Zeitpunkt"
        (r.forDefect == defect.id && r.defectReference == defect.reference),
      .fact "Zusätzliche Voraussetzungen und genaue Reichweite dieses entsprechend angewandten Mängelrechts sind rechtlich festgestellt"
        r.correspondingConditionsEstablished [src],
      .fact "Für dieses Recht ist ein entgegenstehender wirksamer Ausschluss rechtlich verneint"
        r.remedyNotBarredByOtherRuleOrAgreement [src]])

private def agreement : Agreement :=
  ⟨"X", ⟨"Ada", "Fräse A", .thing, .no, .yes⟩, ⟨"Bela", "Presse B", .thing, .no, .yes⟩,
    ⟨"Tauschvertrag geschlossen", 10, .yes⟩, 30, .yes, .yes⟩

private def first := Direction.firstToSecond
private def second := Direction.secondToFirst
private def left := LegRef.from agreement first
private def right := LegRef.from agreement second

private def rightExchange : Agreement := { agreement with second :=
  ⟨"Bela", "Abtretbarer Anspruch B", .right, .no, .yes⟩ }

private def firstHandover : ExchangeHandover := ⟨left, ⟨"Fräse an Bela übergeben", 16, .yes⟩, .yes⟩
private def secondHandover : ExchangeHandover := ⟨right, ⟨"Presse an Ada übergeben", 22, .yes⟩, .yes⟩
private def adjustment : Adjustment := ⟨agreement.id, "Ada", "Bela", 15000, "Cent", .yes⟩

private def substitution : Correspondence := ⟨left, .specified .sellerProvidingFreeOfDefects, .yes,
  "Verschaffung der Fräse A frei von Sach- und Rechtsmängeln"⟩
private def separateRightRule : Correspondence := ⟨LegRef.from rightExchange second,
  .separatelyIdentified "§ 453 Abs. 2 BGB" .yes, .unknown, "Begründungs- und Übertragungskosten des abtretbaren Anspruchs"⟩

private def quality : PurchaseProductConformity.Attribute := ⟨"Vereinbarte Fräsgenauigkeit", .agreedQuality,
  ⟨agreement.id, left.thingOrRight, firstHandover.occurred.atTime⟩, .yes, .no⟩
private def defect : Defect := ⟨left, quality.id, firstHandover.occurred.atTime, .yes, .quality quality⟩
private def cure : RemedyReview := ⟨left, defect.id, defect.reference, .cure, .yes, .yes⟩

private def adverseRight : ThirdPartyRight := ⟨⟨agreement.id, right.thingOrRight, "Gebrauchsrecht C",
  secondHandover.occurred.atTime⟩, "Chris", .yes, .yes, .no⟩
private def legalDefect : Defect := ⟨right, adverseRight.identity.right, secondHandover.occurred.atTime, .yes,
  .unassumedRight adverseRight⟩

private def estateExchange := { agreement with first := ⟨"Ada", "Flurstück L", .thing, .yes, .yes⟩ }
private def wrongRegistry : RegistryRight := ⟨⟨estateExchange.id, estateExchange.first.object, "Eingetragenes Recht D", 20⟩, .yes, .no⟩
private def formalDefect : Defect := ⟨LegRef.from estateExchange first, wrongRegistry.identity.right, 20, .yes,
  .falseEntry wrongRegistry⟩

private def isOpen (b : Branch String) : Bool := !b.supported && !(b.guard.established false)

theorem eachPartyHasSeparateProviderAndRecipientObligations :
    (correspondingPurchaseLawRule agreement).supported = true ∧
    (exchangeObligationRule agreement first .handOver).eventAt = some 10 ∧
    (exchangeObligationRule agreement first .procureOwnership).supported = true ∧
    (exchangeObligationRule agreement second .procureConformity).supported = true ∧
    (exchangeObligationRule agreement first .takeDelivery).supported = true ∧
    (exchangeObligationRule agreement second .takeDelivery).supported = true ∧
    (exchangeObligationRule rightExchange second .procureRight).supported = true ∧
    (exchangeObligationRule rightExchange second .procureOwnership).guard.established false = true ∧
    isOpen (exchangeObligationRule { agreement with first := { agreement.first with kind := .unknown } } first .handOver) = true ∧
    (riskByHandoverRule agreement first firstHandover).eventAt = some 16 ∧
    (riskByHandoverRule agreement second secondHandover).eventAt = some 22 ∧
    (riskByHandoverRule agreement second firstHandover).guard.established false = true ∧
    isOpen (riskByHandoverRule agreement second { secondHandover with
      occurred := { secondHandover.occurred with established := .unknown } }) = true ∧
    (agreement.comparisonFrame first).effectiveSaleOfThing = .unknown := by decide

theorem noAutomaticMonetaryPriceOrUnassessedRuleProjection :
    (noMonetaryPriceRule agreement (.onlyMutualNonMonetaryPerformance .yes)).supported = true ∧
    (agreedAdjustmentRule agreement (.onlyMutualNonMonetaryPerformance .yes)).guard.established false = true ∧
    isOpen (agreedAdjustmentRule agreement (.onlyMutualNonMonetaryPerformance .no)) = true ∧
    (agreedAdjustmentRule agreement (.withAdjustment adjustment)).supported = true ∧
    (noMonetaryPriceRule agreement (.withAdjustment adjustment)).guard.established false = true ∧
    (agreedAdjustmentRule agreement (.withAdjustment { adjustment with payee := "Unbeteiligte Person" })).guard.established false = true ∧
    isOpen (noMonetaryPriceRule agreement (.withAdjustment { adjustment with agreement := "Anderer Vertrag" })) = true ∧
    (correspondingSpecificRule agreement first substitution).supported = true ∧
    (correspondingSpecificRule agreement second substitution).guard.established false = true ∧
    isOpen (correspondingSpecificRule rightExchange second separateRightRule) = true ∧
    isOpen (correspondingSpecificRule agreement first
      { substitution with purchaseRule := .specified .buyerPriceAndAcceptance }) = true := by decide

theorem defectAndRemedyBindTheExactDirectionObjectAndReference :
    (exchangeDefectRule agreement first defect).eventAt = some 16 ∧
    (exchangeDefectRule agreement second defect).guard.established false = true ∧
    (exchangeDefectRule agreement first { defect with basis := .quality { quality with metAtRisk := .yes } }).guard.established false = true ∧
    isOpen (exchangeDefectRule agreement first { defect with referenceLegallyDeterminedForThisDefect := .unknown }) = true ∧
    (exchangeDefectRule agreement second legalDefect).eventAt = some 22 ∧
    (exchangeDefectRule agreement second { legalDefect with
      basis := .unassumedRight { adverseRight with expresslyOrImplicitlyAssumedInSale := .yes } }).guard.established false = true ∧
    (exchangeDefectRule estateExchange first formalDefect).eventAt = some 20 ∧
    (exchangeRemedyRule agreement first defect cure).supported = true ∧
    (exchangeRemedyRule agreement first defect { cure with defectReference := 22 }).guard.established false = true ∧
    isOpen (exchangeRemedyRule agreement first defect { cure with correspondingConditionsEstablished := .unknown }) = true := by decide

private def demo (id description : String) (findings : List (Branch String)) (issues : List String := []) : PackageCase :=
  ⟨"TA-" ++ id, description, findings, some agreement.asOf, [], issues⟩

def package : Package := {
  id := "exchange"
  title := "Tausch und entsprechend anwendbare Kaufvorschriften (§ 480 BGB)"
  cases := [
    demo "ZWEI-TAUSCHRICHTUNGEN" "Ada und Bela vereinbaren den wechselseitigen Tausch zweier Sachen. Beide schuldrechtlichen Leistungsrichtungen sind getrennt festgestellt."
      [correspondingPurchaseLawRule agreement, exchangeObligationRule agreement first .handOver,
        exchangeObligationRule agreement first .procureOwnership, exchangeObligationRule agreement first .takeDelivery,
        exchangeObligationRule agreement second .handOver, exchangeObligationRule agreement second .procureConformity,
        exchangeObligationRule agreement second .takeDelivery],
    demo "GEFAHRUEBERGAENGE-VERSCHIEDENE-ZEITEN" "Ada hat die Fräse bei t16 an Bela übergeben. Belas tatsächliche Übergabe der Presse an Ada erfolgt erst bei t22."
      [riskByHandoverRule agreement first firstHandover, riskByHandoverRule agreement second secondHandover],
    demo "GEFAHRUEBERGANG-FALSCHE-RICHTUNG" "Die Übergabe der Fräse wird als Beleg zum Gefahrübergang der Presse angeboten. Sie betrifft die andere Sache und Leistungsrichtung."
      [riskByHandoverRule agreement second firstHandover],
    demo "ZWEITE-UEBERGABE-OFFEN" "Vertragspflichten in beiden Richtungen stehen fest. Die Akte belegt bisher nur den Vollzug für die von Ada zu liefernde Sache."
      [riskByHandoverRule agreement first firstHandover, exchangeObligationRule agreement second .handOver,
        riskByHandoverRule agreement second { secondHandover with occurred := { secondHandover.occurred with established := .unknown } }],
    demo "RECHT-ALS-GEGENLEISTUNG" "Bela schuldet als Gegenleistung zur Fräse einen genau bezeichneten Anspruch. Welche Kosten des Rechtsübergangs er zu tragen hat, bleibt offen."
      [exchangeObligationRule rightExchange second .procureRight, exchangeObligationRule rightExchange second .procureOwnership,
        correspondingSpecificRule rightExchange second separateRightRule],
    demo "AUSSCHLIESSLICH-SACHLEISTUNGEN" "Die vollständige Abrede sieht nur Fräse gegen Presse vor. Eine zusätzliche Zahlung ist ausdrücklich ausgeschlossen."
      [noMonetaryPriceRule agreement (.onlyMutualNonMonetaryPerformance .yes),
        agreedAdjustmentRule agreement (.onlyMutualNonMonetaryPerformance .yes)],
    demo "GELDAUSGLEICH-GESONDERT-VEREINBART" "Zusätzlich zu den beiden Sachleistungen ist ein Ausgleich von 15.000 Cent von Ada an Bela ausdrücklich wirksam vereinbart."
      [agreedAdjustmentRule agreement (.withAdjustment adjustment), noMonetaryPriceRule agreement (.withAdjustment adjustment)],
    demo "FREMDE-PERSON-ALS-AUSGLEICHSEMPFAENGER" "Der bezeichnete Ausgleich bezieht eine unbeteiligte andere Person ein. Damit ist er im geprüften Modell nicht als Ausgleich zwischen den konkreten Parteien nachweisbar."
      [agreedAdjustmentRule agreement (.withAdjustment { adjustment with payee := "Unbeteiligte Person" }),
        noMonetaryPriceRule agreement (.withAdjustment { adjustment with payee := "Unbeteiligte Person" })]
      ["Eine etwaige Pflicht gegenüber einem beteiligten Dritten aus einer anderen Rechtsgrundlage bleibt gesondert prüfbar."],
    demo "KONKRETE-KAUFRECHTSBRUECKE-GEPRUEFT" "§ 433 Abs. 1 Satz 2 ist in genau der ausdrücklich festgestellten Richtung und Reichweite zugeordnet."
      [correspondingSpecificRule agreement first substitution, correspondingSpecificRule agreement second substitution],
    demo "AUF-EINEN-KAUF-UMQUALIFIZIERT" "Die rechtliche Prüfung ergibt einen Sachkauf mit Kaufpreis. Die Voraussetzungen eines Tauschs sind ausdrücklich verneint."
      [correspondingPurchaseLawRule { agreement with legallyEffectiveExchangeUnder480 := .no }],
    demo "GEGENSTAND-UND-MANGELZEIT" "Die von Ada geschuldete konkrete Fräse weist die vereinbarte Genauigkeit bei ihrem Gefahrübergang ausdrücklich nicht auf. Die Voraussetzungen für Nacherfüllung stehen fest."
      [exchangeDefectRule agreement first defect, exchangeDefectRule agreement second defect, exchangeRemedyRule agreement first defect cure],
    demo "DATUM-DES-MANGELS-OFFEN" "Welche Zeit für den gewählten konkreten Mangel rechtlich maßgeblich ist, bleibt offen. Der Befund zur Fräse kann die zeitliche Voraussetzung noch nicht tragen."
      [exchangeDefectRule agreement first { defect with referenceLegallyDeterminedForThisDefect := .unknown }],
    demo "DRITTRECHT-NICHT-UEBERNOMMEN" "Bei der von Bela gelieferten Presse ist ein ausübbares Drittrecht exakt bezeichnet. Ada hat dieses Drittrecht im Tauschvertrag ausdrücklich nicht übernommen."
      [exchangeDefectRule agreement second legalDefect],
    demo "DRITTRECHT-UEBERNOMMEN" "Bei derselben Art austauschbarer Presse hat Ada das konkrete Drittrecht im geprüften Tauschvertrag ausdrücklich übernommen."
      [exchangeDefectRule agreement second
        { legalDefect with basis := .unassumedRight { adverseRight with expresslyOrImplicitlyAssumedInSale := .yes } }],
    demo "SCHEINEINTRAGUNG-FLURSTUECK" "Das Grundstück ist im ersten Tauschversprechen bestimmt. Die konkrete Eintragung eines materiell nicht bestehenden Rechts ist für genau dieses Grundstück festgestellt."
      [exchangeDefectRule estateExchange first formalDefect],
    demo "MINDERUNGSFOLGE-OFFEN" "Der Mangel der Fräse steht fest. Berechnung, Reichweite und Voraussetzungen der Minderung bei dieser Sachgegenleistung bleiben offen."
      [exchangeDefectRule agreement first defect,
        exchangeRemedyRule agreement first defect { cure with kind := .reduction, correspondingConditionsEstablished := .unknown }]]
}

end GermanLegalLean.BGB.Exchange
