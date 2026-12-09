import GermanLegalLean.Statutes.BGB.DigitalProductScope

namespace GermanLegalLean.BGB.SpecialPurchaseSubjects

abbrev shipSource := "bgb.452.1.land-sale-rules-for-registered-vessels"
abbrev analogySource := "bgb.453.1.1.rules-for-things-apply-correspondingly"
abbrev digitalExceptionSource := "bgb.453.1.2.consumer-digital-content-exception"
abbrev digitalDeliverySource := "bgb.453.1.2.1.excluded-delivery-and-timing-rules"
abbrev digitalDefectSource := "bgb.453.1.2.2.excluded-defect-rules"
abbrev digitalSubstituteSource := "bgb.453.1.3.digital-product-rules-in-place"
abbrev establishCostsSource := "bgb.453.2.1.seller-pays-establishment-costs"
abbrev transferCostsSource := "bgb.453.2.1.seller-pays-transfer-costs"
abbrev possessionSource := "bgb.453.3.1.deliver-thing-free-of-defects-when-right-confers-possession"

open ConsumerContractScope (Contract)
open DigitalProductScope (ProductKind)

inductive PurchaseObject where
  | thing | ship | shipUnderConstruction | right | otherNonThing | unknown | disputed
  deriving Repr, BEq

structure Purchase where
  contract : Contract
  asOf : Tick
  subjectId : String
  kind : PurchaseObject
  purchasedExactlyThisSubject : Evidence := .unknown
  digitalKind : ProductKind := .unknown
  deriving Repr

def Purchase.contractEvidence (f : Purchase) : ConsumerContractScope.Facts := { asOf := f.asOf, contract := f.contract }

def Purchase.scope (f : Purchase) (source : String) : Guard :=
  let facts := f.contractEvidence
  .all [facts.base, facts.closed, .check "Gegenstand des Kaufs ist eindeutig bezeichnet" !f.subjectId.isEmpty,
    .fact "Bezeichneter Vertrag ist als Kauf über genau diesen Gegenstand festgestellt" f.purchasedExactlyThisSubject [source],
    .fact "Andere Wirksamkeitsvoraussetzungen für den bezeichneten Kauf sind festgestellt" f.contract.otherwiseEffective [source]]

def Purchase.subject (f : Purchase) : String := s!"Kauf {f.contract.id} über {f.subjectId}"

def Purchase.isOfKind (f : Purchase) (accepted : PurchaseObject → Bool) (source label : String) : Guard :=
  .fact label (match f.kind with
    | .unknown => .unknown
    | .disputed => .disputed
    | k => if accepted k then .yes else .no) [source]

def Purchase.isRight (f : Purchase) (source : String) : Guard :=
  f.isOfKind (· == .right) source "Konkreter Kaufgegenstand ist ein Recht"

def Purchase.correspondence (f : Purchase) : Guard := .all [f.scope analogySource,
  f.isOfKind (fun k => k == .right || k == .otherNonThing) analogySource
    "Gekauftes Recht oder anderer Gegenstand fällt unter § 453 Abs. 1 Satz 1"]

def Purchase.digitalException (f : Purchase) : Guard := .all [
  f.scope digitalExceptionSource, f.contractEvidence.roles, f.digitalKind.digitalContent]

inductive LandSaleRule where
  | registerShowsNonexistentRight | publicCharges | limitationStartsAtHandover | purchaseAndTransferCosts
  | otherIdentified (provision : String) (isLandSaleRuleInThisSubtitle : Evidence)
  deriving Repr

def LandSaleRule.citation : LandSaleRule → String
  | .registerShowsNonexistentRight => "§ 435 Satz 2 BGB"
  | .publicCharges => "§ 436 BGB"
  | .limitationStartsAtHandover => "§ 438 Abs. 2 BGB"
  | .purchaseAndTransferCosts => "§ 448 Abs. 2 BGB"
  | .otherIdentified provision _ => provision

def LandSaleRule.qualifies (f : LandSaleRule) : Guard := match f with
  | .otherIdentified provision qualifies => .all [.check "Rechtsvorschrift bezeichnet" !provision.isEmpty,
      .fact "Die konkrete Vorschrift regelt Grundstückskauf innerhalb des bezeichneten Untertitels"
        qualifies [shipSource]]
  | _ => .top

structure Registration where
  purchaseId : String
  vessel : String
  registeredAtPurchase : Evidence := .unknown
  deriving Repr

def vesselAnalogyRule (f : Purchase) (registration : Registration) (norm : LandSaleRule) : Branch String :=
  ⟨"land-sale-rule-applies-correspondingly-to-vessel", [shipSource], f.subject,
    s!"{norm.citation} ist auf den bezeichneten Schiffskauf entsprechend anzuwenden. Die entsprechende Tatbestandsprüfung folgt für das konkrete Schiff.",
    .all [f.scope shipSource, f.isOfKind (fun k => k == .ship || k == .shipUnderConstruction) shipSource
      "Kaufgegenstand ist das bezeichnete Schiff oder Schiffsbauwerk",
      .check "Registerbeleg gehört zu genau diesem Kauf und Kaufgegenstand"
        (registration.purchaseId == f.contract.id && registration.vessel == f.subjectId),
      .fact "Das Schiff oder Schiffsbauwerk ist zum maßgeblichen Kauf in das einschlägige Register eingetragen"
        registration.registeredAtPurchase [shipSource], norm.qualifies], none⟩

inductive PurchaseRule where
  | sellerDeliveryOrTitle | consumerDeliveryTiming | sellerProvidingFreeOfDefects
  | generalDefect (indexFrom434 : Fin 9)
  | noUseValueAfterConsumerReplacement
  | consumerCure (indexFrom4 : Fin 4)
  | variantAgreement | consumerBurdenOfProof
  | buyerPriceAndAcceptance | riskHandover | assignmentOfCosts
  deriving Repr

def PurchaseRule.citation : PurchaseRule → String
  | .sellerDeliveryOrTitle => "§ 433 Abs. 1 Satz 1 BGB"
  | .consumerDeliveryTiming => "§ 475 Abs. 1 BGB"
  | .sellerProvidingFreeOfDefects => "§ 433 Abs. 1 Satz 2 BGB"
  | .generalDefect i => s!"§ {434 + i.val} BGB"
  | .noUseValueAfterConsumerReplacement => "§ 475 Abs. 3 Satz 1 BGB"
  | .consumerCure i => s!"§ 475 Abs. {4 + i.val} BGB"
  | .variantAgreement => "§ 476 BGB"
  | .consumerBurdenOfProof => "§ 477 BGB"
  | .buyerPriceAndAcceptance => "§ 433 Abs. 2 BGB"
  | .riskHandover => "§ 446 BGB"
  | .assignmentOfCosts => "§ 448 BGB"

def PurchaseRule.exclusionSource : PurchaseRule → Option String
  | .sellerDeliveryOrTitle | .consumerDeliveryTiming => some digitalDeliverySource
  | .buyerPriceAndAcceptance | .riskHandover | .assignmentOfCosts => none
  | _ => some digitalDefectSource

/-- Nur die Antragstypen mit einer strukturierten gesetzlichen Fundstelle tragen den Ausschluss. -/
def digitalExclusionRule (f : Purchase) (norm : PurchaseRule) : Branch String :=
  let applies := match norm.exclusionSource with | some _ => f.digitalException | none => .bottom
  ⟨"specified-purchase-rule-displaced-for-digital-content", [digitalExceptionSource] ++ norm.exclusionSource.toList,
    f.subject, s!"{norm.citation} ist nach § 453 Abs. 1 Satz 2 auf diesen Verbrauchervertrag nicht anzuwenden.", applies, none⟩

def digitalReplacementRule (f : Purchase) (norm : PurchaseRule) : Branch String :=
  ⟨"digital-product-subtitle-takes-the-place-of-the-displaced-rule", [digitalSubstituteSource], f.subject,
    s!"An die Stelle der ausgeschlossenen Vorschrift {norm.citation} treten die für diesen Gegenstand einschlägigen Regeln aus Abschnitt 3 Titel 2a Untertitel 1.",
    (digitalExclusionRule f norm).guard, none⟩

def analogicalApplicationRule (f : Purchase) (norm : PurchaseRule) : Branch String :=
  ⟨"rules-for-sale-of-things-apply-correspondingly", [analogySource], f.subject,
    s!"{norm.citation} ist im zu prüfenden Umfang für den Kauf des Rechts oder sonstigen Gegenstands entsprechend anzuwenden.",
    .all [f.correspondence, .deny (digitalExclusionRule f norm).guard], none⟩

def Purchase.digitalContextMatches (f : Purchase) (target : DigitalProductScope.Context) : Guard :=
  .check "Digitalprüfung betrifft genau denselben Kauf, die Parteien, den Leistungsgegenstand und den Zeitpunkt"
    (target.contract.id == f.contract.id && target.contract.customer == f.contract.customer &&
      target.contract.business == f.contract.business && target.product.id == f.subjectId &&
      target.contract.atTime == f.contract.atTime && target.asOf == f.asOf)

def digitalScopeRule (f : Purchase) (norm : PurchaseRule) (target : DigitalProductScope.Context) : Branch String :=
  ⟨"digital-subtitle-applies-to-this-content", [digitalSubstituteSource], f.subject,
    "Die Prüfungen des verbundenen Digitalpakets bestätigen die Anwendbarkeit für den konkret bezeichneten Inhalt. Einzelne Leistungspflichten bleiben gesondert prüfbar.",
    .all [(digitalReplacementRule f norm).guard, f.digitalContextMatches target,
      target.product.kind.digitalContent, target.generalScope], none⟩

inductive RightsCost where
  | creation | transferring | otherwise | unknown | disputed
  deriving BEq, Repr

structure Cost where
  purchaseId : String
  rightId : String
  id : String
  kind : RightsCost
  legallyAssignedToThisAct : Evidence := .unknown
  deriving Repr

def sellerPaysRightsCostRule (f : Purchase) (cost : Cost) (kind : RightsCost) : Branch String :=
  let source := if kind == .creation then establishCostsSource else transferCostsSource
  let act := if kind == .creation then "Begründung" else "Übertragung"
  ⟨"seller-bears-cost-of-right", [source], f.subject ++ ", Kostenposition " ++ cost.id,
    s!"Der Verkäufer trägt die bezeichneten Kosten der {act} dieses Rechts.",
    .all [f.scope source, f.isRight source,
      .check "Kostenposition betrifft genau diesen Kauf und dieses Recht"
        (cost.purchaseId == f.contract.id && cost.rightId == f.subjectId && !cost.id.isEmpty),
      .fact s!"Kostenart entspricht der {act} des verkauften Rechts"
        (match cost.kind with
          | .unknown => .unknown
          | .disputed => .disputed
          | found => if found == kind && (kind == .creation || kind == .transferring) then .yes else .no) [source],
      .fact "Die konkret bezeichnete Kostenposition gehört rechtlich zu diesem Vorgang" cost.legallyAssignedToThisAct [source]], none⟩

structure PossessionRight where
  purchaseId : String
  rightId : String
  thing : String
  rightEntitlesBuyerToPossessionOfThisThing : Evidence := .unknown
  deriving Repr

def possessionDeliveryRules (f : Purchase) (p : PossessionRight) : List (Branch String) :=
  let scope := Guard.all [f.scope possessionSource, f.isRight possessionSource,
    .check "Recht und zugeordnete besitzfähige Sache sind getrennt bestimmt"
      (p.purchaseId == f.contract.id && p.rightId == f.subjectId && !p.thing.isEmpty && p.thing != p.rightId),
    .fact "Gerade dieses verkaufte Recht berechtigt zum Besitz gerade dieser Sache" p.rightEntitlesBuyerToPossessionOfThisThing
      [possessionSource]]
  let subject := f.subject ++ ", Sache " ++ p.thing
  [⟨"right-seller-owes-delivery-of-possessable-thing", [possessionSource], subject,
    "Der Verkäufer hat die bezeichnete Sache dem Käufer zu übergeben.", scope, none⟩,
   ⟨"right-seller-owes-delivery-free-of-material-defects", [possessionSource], subject,
    "Die anderweitig bezeichnete Sache ist frei von Sachmängeln zu übergeben.", scope, none⟩,
   ⟨"right-seller-owes-delivery-free-of-legal-defects", [possessionSource], subject,
    "Die anderweitig bezeichnete Sache ist frei von Rechtsmängeln zu übergeben.", scope, none⟩]

def exampleContract : Contract := ⟨"Vertrag N", "K", "V", 2100, .yes, .yes, .given .yes, .given .yes, .yes⟩

def exampleShip : Purchase := ⟨exampleContract, 2150, "Binnenschiff S", .ship, .yes, .other⟩

def exampleRegistration : Registration := ⟨exampleContract.id, exampleShip.subjectId, .yes⟩

def exampleRight : Purchase := ⟨exampleContract, 2150, "Übertragbares Recht R", .right, .yes, .other⟩

def exampleDigital : Purchase := {
  exampleRight with subjectId := "Digitale Datenedition D", digitalKind := .content ⟨.yes, .yes⟩ }

def exampleContext : DigitalProductScope.Context := {
  contract := exampleDigital.contract, asOf := exampleDigital.asOf,
  product := {
    id := exampleDigital.subjectId, kind := exampleDigital.digitalKind,
    objectOfPromisedSupplyByTrader := .yes, carrier := .noPhysicalCarrier },
  price := .monetary, transition := .contractFrom2022, linked := .independent,
  exceptions := {
    telecommunications := .notTelecom, treatmentUnder630a := .no, financialService := .no,
    gambling := { gamblingService := .no }, publicEvent := { toThePublic := .no }, informationWithinReferencedIwg := .no } }

def exampleCost : Cost := ⟨exampleContract.id, exampleRight.subjectId, "Kostenrechnung Nr. 12", .creation, .yes⟩

def examplePossession : PossessionRight := ⟨exampleContract.id, exampleRight.subjectId, "Mietgerät M", .yes⟩

def findingOpen (b : Branch String) : Bool := !b.supported && !(b.guard.established false)

theorem correspondingLandRuleDependsOnTheExactRegisteredVessel :
    (vesselAnalogyRule exampleShip exampleRegistration .publicCharges).supported ∧
    (vesselAnalogyRule { exampleShip with kind := .shipUnderConstruction } exampleRegistration .purchaseAndTransferCosts).supported ∧
    (vesselAnalogyRule exampleShip { exampleRegistration with vessel := "Anderes Schiff" }
      .limitationStartsAtHandover).guard.established false ∧
    findingOpen (vesselAnalogyRule exampleShip { exampleRegistration with registeredAtPurchase := .unknown }
      .limitationStartsAtHandover) ∧
    (vesselAnalogyRule exampleShip exampleRegistration (.otherIdentified "§ 311b BGB" .no)).guard.established false := by decide

theorem digitalExclusionsAreBoundedByRolesAndTheSpecifiedRuleList :
    (digitalExclusionRule exampleDigital .sellerDeliveryOrTitle).supported ∧
    (digitalExclusionRule exampleDigital .consumerDeliveryTiming).supported ∧
    ([PurchaseRule.sellerProvidingFreeOfDefects, .generalDefect 0, .generalDefect 8,
      .noUseValueAfterConsumerReplacement, .consumerCure 0, .consumerCure 3, .variantAgreement, .consumerBurdenOfProof].all
      fun n => (digitalExclusionRule exampleDigital n).supported) ∧
    (digitalExclusionRule exampleDigital .buyerPriceAndAcceptance).guard.established false ∧
    (analogicalApplicationRule exampleDigital .buyerPriceAndAcceptance).supported ∧
    (analogicalApplicationRule exampleDigital .sellerDeliveryOrTitle).guard.established false ∧
    (analogicalApplicationRule exampleRight .sellerDeliveryOrTitle).supported ∧
    (analogicalApplicationRule { exampleRight with kind := .otherNonThing } .sellerDeliveryOrTitle).supported ∧
    (digitalExclusionRule { exampleDigital with contract := { exampleContract with customerStatus := .given .no } }
      .sellerDeliveryOrTitle).guard.established false ∧
    (digitalExclusionRule { exampleDigital with digitalKind := .service { enablesAccess := .yes } }
      .sellerDeliveryOrTitle).guard.established false ∧
    findingOpen (digitalExclusionRule { exampleDigital with contract := { exampleContract with businessStatus := .given .unknown } }
      .sellerDeliveryOrTitle) := by decide

theorem replacementInvokesTheDigitalSubtitleForExactlyThePurchasedItem :
    (digitalReplacementRule exampleDigital .consumerDeliveryTiming).supported ∧
    (digitalScopeRule exampleDigital .consumerDeliveryTiming exampleContext).supported ∧
    (digitalScopeRule exampleDigital .consumerDeliveryTiming { exampleContext with
      product := { exampleContext.product with id := "Fremde Datei" } }).guard.established false ∧
    findingOpen (digitalScopeRule exampleDigital .consumerDeliveryTiming { exampleContext with transition := .unknown }) ∧
    (digitalReplacementRule exampleDigital .riskHandover).guard.established false := by decide

theorem rightCostAndDeliveryScopeAreIndependent :
    (sellerPaysRightsCostRule exampleRight exampleCost .creation).supported ∧
    (sellerPaysRightsCostRule exampleRight { exampleCost with kind := .transferring } .transferring).supported ∧
    (sellerPaysRightsCostRule exampleRight exampleCost .transferring).guard.established false ∧
    (sellerPaysRightsCostRule exampleRight { exampleCost with rightId := "Fremdes Recht" } .creation).guard.established false ∧
    (possessionDeliveryRules exampleRight examplePossession).length = 3 ∧
    (possessionDeliveryRules exampleRight examplePossession).all Branch.supported ∧
    (possessionDeliveryRules exampleRight { examplePossession with rightEntitlesBuyerToPossessionOfThisThing := .no }).all
      (fun result => result.guard.established false) ∧
    (possessionDeliveryRules exampleRight { examplePossession with rightEntitlesBuyerToPossessionOfThisThing := .unknown }).all findingOpen := by decide

def reportCase (id description : String) (findings : List (Branch String)) : PackageCase :=
  ⟨"special-sale-" ++ id, description, findings, some exampleShip.asOf, [], []⟩

def cases : List PackageCase := [
  reportCase "registered-ship" "Eintragung des im Kauf bezeichneten Schiffs steht fest. Für vier grundstücksbezogene Vorschriften wird die entsprechende Anwendung ermittelt."
    ([.registerShowsNonexistentRight, .publicCharges, .limitationStartsAtHandover, .purchaseAndTransferCosts].map
      (vesselAnalogyRule exampleShip exampleRegistration)),
  reportCase "registered-construction" "Das gekaufte Schiffsbauwerk ist im einschlägigen Register eingetragen."
    [vesselAnalogyRule { exampleShip with kind := .shipUnderConstruction } exampleRegistration .purchaseAndTransferCosts],
  reportCase "unregistered" "Die erforderliche Eintragung für das tatsächlich gekaufte Schiff liegt ausdrücklich nicht vor."
    [vesselAnalogyRule exampleShip { exampleRegistration with registeredAtPurchase := .no } .publicCharges],
  reportCase "foreign-vessel" "Die Akte mit der unterstellten Eintragung betrifft ein anderes Schiff."
    [vesselAnalogyRule exampleShip { exampleRegistration with vessel := "Anderes Schiff" } .limitationStartsAtHandover],
  reportCase "registration-open" "Die Eintragung des bezeichneten Schiffes ist noch ungeklärt."
    [vesselAnalogyRule exampleShip { exampleRegistration with registeredAtPurchase := .unknown } .publicCharges],
  reportCase "outside-subtitle" "§ 311b regelt den Grundstückskauf außerhalb dieses Untertitels. Die Erwerbsvoraussetzung wird hier gesondert beurteilt."
    [vesselAnalogyRule exampleShip exampleRegistration (.otherIdentified "§ 311b BGB" .no)],
  reportCase "right" "Gegenstand des Kaufs ist ein eindeutig bezeichnetes Recht. Dessen Verhältnis zum Sachkaufrecht wird geprüft."
    [analogicalApplicationRule exampleRight .sellerDeliveryOrTitle],
  reportCase "other-purchase-object" "Rechtlich ist der erworbene Kaufgegenstand einer anderen Art zugeordnet."
    [analogicalApplicationRule { exampleRight with kind := .otherNonThing } .sellerDeliveryOrTitle],
  reportCase "digital-delivery" "Ein Unternehmer verkauft digitale Inhalte an einen Verbraucher. Der Bericht weist die Anwendung der digitalen Leistungszeitregeln als eigenen Zweig aus."
    [digitalExclusionRule exampleDigital .sellerDeliveryOrTitle, digitalExclusionRule exampleDigital .consumerDeliveryTiming,
      digitalReplacementRule exampleDigital .consumerDeliveryTiming, digitalScopeRule exampleDigital .consumerDeliveryTiming exampleContext,
      analogicalApplicationRule exampleDigital .sellerDeliveryOrTitle],
  reportCase "digital-defects" "Der geprüfte digitale Kauf fällt unter §§ 13, 14 und § 453 Abs. 1 Satz 2 Nr. 2. Die gesetzlich bezeichneten Zweige werden einzeln ausgewiesen."
    ((([.sellerProvidingFreeOfDefects, .noUseValueAfterConsumerReplacement, .variantAgreement, .consumerBurdenOfProof] : List PurchaseRule) ++
      (List.finRange 9).map PurchaseRule.generalDefect ++ (List.finRange 4).map PurchaseRule.consumerCure).map
      (digitalExclusionRule exampleDigital)),
  reportCase "different-digital-part" "Der Beleg für die Regeln über digitale Produkte betrifft eine andere Datei desselben Vertrags."
    [digitalScopeRule exampleDigital .consumerDeliveryTiming { exampleContext with
      product := { exampleContext.product with id := "Andere Datei" } }],
  reportCase "digital-beyond-exception" "Der Kaufpreis und die Abnahme sind im §-453-Abs.-1-Satz-2-Katalog nicht genannt."
    [digitalExclusionRule exampleDigital .buyerPriceAndAcceptance, analogicalApplicationRule exampleDigital .buyerPriceAndAcceptance],
  reportCase "digital-business-purchase" "Der Käufer digitaler Inhalte tritt bei diesem Vertrag ohne Verbraucherstatus auf."
    [digitalExclusionRule { exampleDigital with contract := { exampleContract with customerStatus := .given .no } }
      .sellerDeliveryOrTitle],
  reportCase "digital-service" "Die konkret gebuchte digitale Dienstleistung ist kein digitaler Inhalt. Ihre eigene Anspruchsgrundlage bleibt gesondert."
    [digitalExclusionRule { exampleDigital with digitalKind := .service { enablesAccess := .yes } } .sellerDeliveryOrTitle],
  reportCase "trader-open" "Die Unternehmereigenschaft des Verkäufers bleibt offen."
    [digitalExclusionRule { exampleDigital with contract := { exampleContract with businessStatus := .given .unknown } }
      .sellerDeliveryOrTitle],
  reportCase "creating-right" "Kostenposition betrifft die Begründung des verkauften Rechts."
    [sellerPaysRightsCostRule exampleRight exampleCost .creation, sellerPaysRightsCostRule exampleRight exampleCost .transferring],
  reportCase "transferring-right" "Kostenposition betrifft die Übertragung des verkauften Rechts."
    [sellerPaysRightsCostRule exampleRight { exampleCost with kind := .transferring } .transferring],
  reportCase "cost-of-foreign-right" "Die Fallbelege betreffen Kosten für die Begründung und Übertragung eines anderen Rechts."
    [sellerPaysRightsCostRule exampleRight { exampleCost with rightId := "Fremdes Recht" } .creation,
      sellerPaysRightsCostRule exampleRight { exampleCost with rightId := "Fremdes Recht", kind := .transferring } .transferring],
  reportCase "right-to-possession" "Das verkaufte Recht gewährt Besitz an einer eigenständig festgestellten Sache."
    (possessionDeliveryRules exampleRight examplePossession),
  reportCase "no-possession" "Das erworbene Recht verleiht ausdrücklich keinen Besitz an der bezeichneten Sache."
    (possessionDeliveryRules exampleRight { examplePossession with rightEntitlesBuyerToPossessionOfThisThing := .no }),
  reportCase "possession-unclear" "Ob das Recht zum Besitz der bezeichneten Sache berechtigt, ist ungeklärt."
    (possessionDeliveryRules exampleRight { examplePossession with rightEntitlesBuyerToPossessionOfThisThing := .unknown })]

def package : Package := ⟨"special-purchase-subjects", "Schiffskauf, Rechtskauf und Kauf digitaler Inhalte (§§ 452–453 BGB)", cases⟩

end GermanLegalLean.BGB.SpecialPurchaseSubjects
