import GermanLegalLean.Statutes.BGB.ConsumerWithdrawalBasics
import GermanLegalLean.Statutes.BGB.ConsumerLoanWithdrawal

namespace GermanLegalLean.BGB.LinkedConsumerLoanContracts

open ConsumerWithdrawalBasics (Notice RightBasis Deadline)
open PerformanceBreach (Occurrence)
open WorkContracts (fact gap)

abbrev linkedSource := "bgb.358.3.1.financing-with-an-economic-unit"
abbrev ordinaryUnitSource := "bgb.358.3.2.ordinary-indicators-of-economic-unit"
abbrev landUnitSource := "bgb.358.3.3.special-economic-unit-in-land-acquisition"

inductive SupplyKind where
  | goods | service | landAcquisition | unknown | disputed
  deriving Repr, BEq

structure Pair where
  supply : ConsumerWithdrawalBasics.Context
  loan : ConsumerWithdrawalBasics.Context
  supplyKind : SupplyKind
  particularLoanAndSupplyTypesConfirmed : Evidence := .unknown
  financedInWholeOrInPart : Evidence := .unknown
  purchasesFinancialInstruments : Evidence := .unknown
  performance : Option String := none
  deriving Repr

def Pair.scope (p : Pair) (source : String) : Guard := .all [
  p.supply.namedDeclaration,p.supply.contractFacts.closed,
  p.loan.contractFacts.base,p.loan.contractFacts.consumer,p.loan.contractFacts.closed,
  .check "Darlehens- und Liefervertrag sind zwei Verträge desselben Verbrauchers mit gemeinsamem Bewertungszeitpunkt"
    (p.supply.contract.customer == p.loan.contract.customer && p.supply.contract.id != p.loan.contract.id &&
      p.supply.asOf == p.loan.asOf && !p.loan.originalDeclaration.name.isEmpty),
  p.loan.originalDeclaration.observed p.loan.asOf "Bezeichnete Erklärung zum Darlehensvertrag" [source],
  fact source "Ursprüngliche Darlehenserklärung ist genau diesem Vertrag zugeordnet" p.loan.originalDeclarationForThisContract,
  if p.loan.originalDeclaration.established == .yes && p.loan.contract.concluded == .yes &&
    p.loan.originalDeclaration.atTime > p.loan.contract.atTime then
    fact source "Die zum Darlehen gehörende Erklärung und sein Abschluss sind widersprüchlich datiert" .disputed
  else .top,
  fact source "Konkret bezeichnete Verträge sind ein Darlehensvertrag und ein Verbrauchervertrag über die Leistung eines Unternehmers"
    p.particularLoanAndSupplyTypesConfirmed]

def Pair.matchesPerformance (p : Pair) (source item : String) : Guard :=
  match p.performance with
  | some performance => .check "Die maßgebliche Leistung ist genau der finanzierten Vertragsakte zugeordnet"
      (!item.isEmpty && item == performance)
  | none => gap source "Bezeichnung der Leistung aus dem zugeordneten finanzierten Vertrag"

structure Cooperation where
  lender : String
  supplier : String
  loanId : String
  supplyId : String
  lenderRelyingOnThisSupplierForThisLoan : Evidence := .unknown
  marketing : Evidence := .unknown
  preparation : Evidence := .unknown
  conclusion : Evidence := .unknown
  deriving Repr

def Cooperation.statutoryIndicator (c : Cooperation) (p : Pair) : Guard := .all [
  .check "Mitwirkung betrifft den konkreten Drittdarlehensgeber, Lieferunternehmer und beide Vertragsakten"
    (c.lender == p.loan.contract.business && c.supplier == p.supply.contract.business && c.lender != c.supplier &&
      c.loanId == p.loan.contract.id && c.supplyId == p.supply.contract.id),
  fact ordinaryUnitSource "Drittdarlehensgeber bedient sich bei genau diesem Darlehensvertrag der Mitwirkung des Lieferunternehmers"
    c.lenderRelyingOnThisSupplierForThisLoan,
  .any [fact ordinaryUnitSource "Mitwirkung im Marketing dieses Darlehens" c.marketing,
    fact ordinaryUnitSource "Mitwirkung bei der Vorbereitung dieses Darlehens" c.preparation,
    fact ordinaryUnitSource "Mitwirkung beim Abschluss dieses Darlehens" c.conclusion]]

structure OrdinaryUnit where
  supplierFinancesThisConsideration : Evidence := .unknown
  thirdParty : Option Cooperation := none
  separatelyEstablishedEconomicUnit : Evidence := .unknown
  deriving Repr

def OrdinaryUnit.indicated (u : OrdinaryUnit) (p : Pair) : Guard := .any [
  .all [.check "Unternehmer des finanzierten Geschäfts ist selbst der bezeichnete Darlehensgeber"
      (p.supply.contract.business == p.loan.contract.business),
    fact ordinaryUnitSource "Dieses Darlehen finanziert die an diesen Unternehmer geschuldete Gegenleistung"
      u.supplierFinancesThisConsideration],
  u.thirdParty.elim (gap ordinaryUnitSource "Mitwirkung des Unternehmers am konkret zugeordneten Drittdarlehen")
    (·.statutoryIndicator p)]

structure LandUnit where
  lender : String
  supplier : String
  loanId : String
  supplyId : String
  land : String
  suppliedLandByLender : Evidence := .unknown
  cooperatedBeyondProvidingMoney : Evidence := .unknown
  adoptsSupplierSaleInterest : Evidence := .unknown
  takesSellerProjectFunctions : Evidence := .unknown
  favorsSellerOneSidedly : Evidence := .unknown
  deriving Repr

def LandUnit.special (l : LandUnit) (p : Pair) : Guard := .all [
  .check "Grundstückserwerb, Beteiligte und beide Verträge sind konkret zugeordnet"
    (!l.land.isEmpty && l.lender == p.loan.contract.business && l.supplier == p.supply.contract.business &&
      l.loanId == p.loan.contract.id && l.supplyId == p.supply.contract.id),
  .any [fact landUnitSource "Darlehensgeber verschafft dem Verbraucher das Grundstück oder grundstücksgleiche Recht selbst"
      l.suppliedLandByLender,
    .all [fact landUnitSource "Darlehensgeber fördert durch Zusammenwirken den konkreten Erwerb über die bloße Finanzierung hinaus"
        l.cooperatedBeyondProvidingMoney,
      .any [fact landUnitSource "Darlehensgeber macht sich die Veräußerungsinteressen zu eigen" l.adoptsSupplierSaleInterest,
        fact landUnitSource "Darlehensgeber übernimmt bei Planung, Werbung oder Durchführung Funktionen des Veräußerers"
          l.takesSellerProjectFunctions,
        fact landUnitSource "Darlehensgeber begünstigt den Veräußerer des konkreten Grundstücks einseitig"
          l.favorsSellerOneSidedly]]]]

structure LinkReview where
  pair : Pair
  ordinary : OrdinaryUnit := {}
  land : Option LandUnit := none
  loanScope : Option ConsumerLoanWithdrawal.Facts := none
  deriving Repr

def LinkReview.withLoan (f : LinkReview) (source : String) (evaluate : ConsumerLoanWithdrawal.Facts → Guard) : Guard :=
  let loan := f.pair.loan
  match f.loanScope with
  | none => gap source "Anwendbare Verbraucherdarlehensfassung und die rechtlichen Bereichsausnahmen sind für dieses Darlehen zu prüfen"
  | some facts =>
    let scope := facts.loan.context
    if scope.reference.loan != loan.contract.id || scope.reference.lender != loan.contract.business ||
       scope.reference.borrower != loan.contract.customer || scope.timeMark != some loan.contract.atTime ||
       scope.evaluationMark != some loan.asOf then
      gap source "Darlehensakte, maßgeblicher Zeitpunkt und Beurteilungszeitpunkt müssen zu demselben Darlehen gehören"
    else if scope.relevantTimeEstablished == .yes &&
      (!ConsumerLoanScope.reformCutoff.noLaterThan scope.atTime ||
        (ConsumerLoanScope.reformCutoff.tick?).any (f.pair.supply.contract.atTime < ·)) then
      gap source "Das ältere oder zeitlich gemischte Schuldverhältnis benötigt eine gesonderte Fassungsprüfung nach Art. 229 § 71 EGBGB"
    else evaluate facts

def LinkReview.scopeFor (f : LinkReview) (source : String) (provision : ConsumerLoanScope.Provision) : Guard :=
  f.withLoan source fun facts =>
    if facts.loan.anyConsumerLoan.established false then
      gap source "Die Reichweite der Vorschrift für das bezeichnete Darlehen außerhalb der geprüften §-491-Kategorien ist gesondert zu beurteilen"
    else facts.loan.withinScope provision

def LinkReview.economicUnit (f : LinkReview) : Guard := match f.pair.supplyKind with
  | .goods | .service => .any [f.ordinary.indicated f.pair,
      fact linkedSource "Die wirtschaftliche Einheit ist für dieses Paar auch unabhängig von den gesetzlichen Beispielen belegt"
        f.ordinary.separatelyEstablishedEconomicUnit]
  | .landAcquisition => f.land.elim (gap landUnitSource "Besondere Bedingungen des finanzierten Grundstückserwerbs")
      (·.special f.pair)
  | .unknown => gap linkedSource "Konkrete Lieferart, insbesondere möglicher Erwerb eines Grundstücks oder grundstücksgleichen Rechts"
  | .disputed => fact linkedSource "Rechtliche Einordnung des finanzierten Erwerbs ist streitig" .disputed

def LinkReview.linked (f : LinkReview) : Guard := .all [
  f.pair.scope linkedSource,
  f.withLoan linkedSource (·.loan.context.modernDate),
  fact linkedSource "Genau dieses Darlehen dient vollständig oder teilweise der Finanzierung des bezeichneten anderen Vertrags"
    f.pair.financedInWholeOrInPart,f.economicUnit]

structure DeclarationOrder where
  withdrawnNotice : String
  otherDeclaration : String
  precededEffectWithinSharedMark : Evidence := .unknown
  deriving Repr

def DeclarationOrder.otherAlreadyDeclared (source notice : String) (other : ConsumerWithdrawalBasics.Context)
    (receiving : Guard × Option Tick) (record : Option DeclarationOrder) : Guard := .all [
  receiving.1,other.namedDeclaration,
  match receiving.2 with
  | none => gap source "Wirksamkeitszeitpunkt des Widerrufs der Ausgangserklärung"
  | some time =>
    if other.originalDeclaration.atTime == time then
      match record with
      | some entry =>
        if entry.withdrawnNotice == notice && entry.otherDeclaration == other.originalDeclaration.name then
          fact source "Die andere Verbrauchererklärung lag bei Wirksamwerden des Widerrufs innerhalb derselben Zeitmarke vor"
            entry.precededEffectWithinSharedMark
        else gap source "Reihenfolgenbeleg gehört genau zum Widerruf und zur gekoppelten Erklärung"
      | none => gap source "Reihenfolge der anderen Verbrauchererklärung und des wirksamen Widerrufs bei gleicher Zeitmarke"
    else .check "Die gekoppelte Verbrauchererklärung wurde vor Wirksamwerden des Widerrufs abgegeben"
      (other.originalDeclaration.atTime < time)]

structure Exercise where
  notice : Notice
  right : RightBasis
  deadline : Deadline
  counterpartOrder : Option DeclarationOrder := none
  deriving Repr

def Exercise.effective (e : Exercise) (c : ConsumerWithdrawalBasics.Context) : Guard :=
  e.notice.relief c e.right e.deadline

end GermanLegalLean.BGB.LinkedConsumerLoanContracts
