import GermanLegalLean.Statutes.BGB.CustodyRemuneration

namespace GermanLegalLean.BGB.IrregularCustody

open CustodyAgreements
open PaidBusinessManagement (fact gap chronology)
open PerformanceBreach (Occurrence)
open Obligations (Datum)

abbrev titleMoneySource := "bgb.700.1.1.money-loan-rules-on-deposit-transferring-ownership-of-money"
abbrev titleGoodsSource := "bgb.700.1.1.commodity-loan-rules-on-deposit-transferring-ownership-of-fungible-goods"
abbrev takeMoneySource := "bgb.700.1.2.money-loan-rules-after-authorized-appropriation-of-money"
abbrev takeGoodsSource := "bgb.700.1.2.commodity-loan-rules-after-authorized-appropriation-of-other-fungibles"
abbrev custodyReturnTimeSource := "bgb.700.1.3.time-of-return-follows-custody-rules-in-doubt"
abbrev custodyReturnPlaceSource := "bgb.700.1.3.place-of-return-follows-custody-rules-in-doubt"
abbrev securitiesSource := "bgb.700.2.1.irregular-custody-of-securities-requires-express-agreement"

inductive Regime where | moneyLoan | commodityLoan
  deriving BEq, Repr

structure Terms where
  ref : Ref
  agreed : Occurrence
  partiesActuallyAgreedTheseTerms : Evidence := .unknown
  expresslyAgreed : Evidence := .unknown
  assetLegallyFungible : Evidence := .unknown
  effectiveByTriggerAtSharedMark : Evidence := .unknown
  deriving Repr

def Terms.forSecurities (a : Terms) (c : Contract) : Guard :=
  match c.objectKind with
  | .securities _ => fact securitiesSource "Unregelmäßige Hinterlegung der konkreten Wertpapiere ist ausdrücklich vereinbart" a.expresslyAgreed
  | .unknown => gap securitiesSource "Einordnung der Sache als Wertpapier, dessen Abrede ausdrücklich sein muss"
  | .disputed => fact securitiesSource "Wertpapierqualität und damit ausdrückliche Vereinbarungspflicht sind streitig" .disputed
  | _ => .top

def Terms.binding (a : Terms) (c : Contract) (d : Deposit) (event : Occurrence) (source : String) : Guard := .all [
  d.safekeepingOwed c,
  ({ref := a.ref,event := a.agreed} : Point).bound c.ref c.asOf source "Konkrete Abrede zur unregelmäßigen Aufbewahrung ist getroffen",
  chronology source [c.concluded,d.handover,a.agreed,event],
  followsOrCoincides source "Die konkret vereinbarte Regelung gilt vor oder bei dem jeweiligen Übergang in das Darlehensregime"
    a.agreed event a.effectiveByTriggerAtSharedMark,
  fact source "Beide Parteien haben die konkret beanstandete unregelmäßige Verwahrungsabrede tatsächlich wirksam getroffen"
    a.partiesActuallyAgreedTheseTerms,
  (match c.objectKind with
  | .animal _ => .all [c.correspondingRule .fungibility event.atTime Objects.fungibleSource,
    .fact "Der konkrete Tierbestand ist nach Verkehrspraxis bei entsprechender Anwendung des § 91 vertretbar"
      a.assetLegallyFungible [Objects.analogousSource,Objects.fungibleSource,source]]
  | _ => fact source "Gegenstand der genau geprüften Hinterlegung ist als vertretbare Sache eingeordnet" a.assetLegallyFungible),
  a.forSecurities c]

def Terms.securitiesExpressRequirement (a : Terms) (c : Contract) : Guard := .all [
  c.formed securitiesSource,
  .check "Erklärung zur unregelmäßigen Verwahrung betrifft konkret die hinterlegten Wertpapiere" (a.ref == c.ref),
  ({ref := a.ref,event := a.agreed} : Point).bound c.ref c.asOf securitiesSource "Die bezeichnete Wertpapierabrede ist tatsächlich getroffen",
  (match c.objectKind with
  | .securities physical => fact securitiesSource "Bei der Hinterlegung handelt es sich um die konkret bezeichneten körperlichen Wertpapiere" physical
  | .unknown => gap securitiesSource "Gegenstand der Hinterlegung ist als Wertpapier einzuordnen"
  | .disputed => fact securitiesSource "Einordnung als Wertpapier ist streitig" .disputed
  | _ => .bottom),
  a.forSecurities c]

structure TitleTransfer where
  terms : Terms
  transferred : Occurrence
  ownershipActuallyTransferredToKeeper : Evidence := .unknown
  obligationToReturnSameKindQualityAndQuantity : Evidence := .unknown
  afterDepositAtSharedMark : Evidence := .unknown
  deriving Repr

def TitleTransfer.activates (o : TitleTransfer) (c : Contract) (d : Deposit) (source : String) : Guard := .all [
  o.terms.binding c d o.transferred source,
  c.correspondingRule .ownershipTransferLoan o.transferred.atTime source,
  ({ref := o.terms.ref,event := o.transferred} : Point).bound c.ref c.asOf source "Eigentumsübergang auf den Verwahrer ist für diese hinterlegte Sache belegt",
  chronology source [c.concluded,d.handover,o.transferred,o.terms.agreed],
  followsOrCoincides source "Eigentum ging für diese Hinterlegung bei oder nach der konkreten Übergabe über"
    d.handover o.transferred o.afterDepositAtSharedMark,
  fact source "Die Sachen wurden in der Art hinterlegt, dass ihr Eigentum auf den konkret bezeichneten Verwahrer überging"
    o.ownershipActuallyTransferredToKeeper,
  fact source "Der Verwahrer ist verpflichtet, Sachen von gleicher Art, Güte und Menge zurückzugewähren"
    o.obligationToReturnSameKindQualityAndQuantity]

structure ConsumptionPermission where
  terms : Terms
  depositorLegallyPermittedConsumptionOfThisAsset : Evidence := .unknown
  took : Datum (Option Point)
  custodianActuallyAppropriatedTheFungibleGoods : Evidence := .unknown
  afterDepositAtSharedMark : Evidence := .unknown
  deriving Repr

def ConsumptionPermission.withAppropriation (p : ConsumptionPermission) (c : Contract) (d : Deposit)
    (source : String) (answer : Occurrence → Guard) : Guard :=
  p.took.checked "Tatsächliche Aneignung der konkret zur Verwendung überlassenen vertretbaren Sachen" [source] fun
    | none => .check "Gestattung für sich genügt ohne tatsächliche Aneignung nicht" false
    | some taking => .all [
      p.terms.binding c d taking.event source,
      c.correspondingRule .appropriationLoan taking.event.atTime source,
      taking.bound c.ref c.asOf source "Verwahrer eignet sich den hierfür konkret überlassenen Bestand tatsächlich an",
      chronology source [c.concluded,d.handover,p.terms.agreed,taking.event],
      PaidBusinessManagement.ordered source "Aneignung betrifft genau den bereits hinterlegten Bestand"
        d.handover taking.event p.afterDepositAtSharedMark,
      fact source "Hinterleger gestattete gerade den Verbrauch dieser konkret hinterlegten vertretbaren Sache"
        p.depositorLegallyPermittedConsumptionOfThisAsset,
      fact source "Verwahrer hat sich die konkrete hinterlegte Sache im rechtlich einschlägigen Sinne tatsächlich angeeignet"
        p.custodianActuallyAppropriatedTheFungibleGoods,
      answer taking.event]

inductive Transition where
  | transferOwnership (details : TitleTransfer)
  | appropriationAfterPermission (details : ConsumptionPermission)
  | noSuchTransition (affirmativelyExcluded : Evidence)
  | unknown | disputed
  deriving Repr

def Transition.ruleSource (t : Transition) (kind : Regime) : String :=
  match t,kind with
  | .transferOwnership _,.moneyLoan => titleMoneySource
  | .transferOwnership _,.commodityLoan => titleGoodsSource
  | _,.moneyLoan => takeMoneySource
  | _,.commodityLoan => takeGoodsSource

def Transition.refersTo (t : Transition) (ref : Ref) : Bool :=
  match t with
  | .transferOwnership o => o.terms.ref == ref
  | .appropriationAfterPermission p => p.terms.ref == ref &&
      (match p.took with | .found (some point) => point.ref == ref | _ => true)
  | _ => true

def Transition.knownEvents (t : Transition) (c : Contract) : List Occurrence :=
  if !t.refersTo c.ref then [] else
  match t with
  | .transferOwnership o => [o.terms.agreed,o.transferred]
  | .appropriationAfterPermission p => p.terms.agreed ::
      (match p.took with | .found (some taking) => [taking.event] | _ => [])
  | _ => []

private def Transition.regimeGuard (r : Regime) (c : Contract) (source : String) : Guard :=
  match c.objectKind with
  | .cash code known => .all [
    .check "Darlehensverweisung betrifft den konkret hinterlegten Geldbestand" (!code.isEmpty && r == .moneyLoan),
    fact source "Betreffender hinterlegter Gegenstand ist tatsächlich körperliches Geld" known]
  | .ordinaryMovable known | .fungibleGoods known | .securities known => .all [
    .check "Sachverweisung gilt nur für gerade diese anderen vertretbaren Sachen" (r == .commodityLoan),
    fact source "Verweisung betrifft eine tatsächlich vom Geld zu unterscheidende konkrete Sache" known]
  | .animal a => .all [
    .check "Für den Tierbestand kommt nur die Sach-, nicht die Gelddarlehensverweisung in Betracht" (r == .commodityLoan),
    a.custodySubject]
  | .immovable => .bottom
  | .unknown => gap source "Klassifikation des tatsächlich hinterlegten Bestands als Geld oder andere vertretbare Sache"
  | .disputed => fact source "Geld- oder Sachqualität des konkret hinterlegten Gegenstands ist streitig" .disputed

def Transition.withRegimeAt (t : Transition) (c : Contract) (d : Deposit) (kind : Regime) (evaluated : Tick)
    (answer : Tick → Guard) : Guard :=
  let source := t.ruleSource kind
  let consequence := fun start : Occurrence => .all [
    Transition.regimeGuard kind c source,
    .check "Auswertung erfolgt ab dem konkret belegten Wirkungsbeginn und innerhalb der Akte"
      (start.atTime ≤ evaluated && evaluated ≤ c.asOf),answer start.atTime]
  if !t.refersTo c.ref then gap source "Vorgelegte Übergangsakte betrifft eine andere Sache, Vertragsposition oder beteiligte Person"
  else match t with
    | .transferOwnership terms => .all [terms.activates c d source,consequence terms.transferred]
    | .appropriationAfterPermission terms => terms.withAppropriation c d source consequence
    | .noSuchTransition known =>
      if known == .yes then .deny (fact source "Eigentumsübertragung und gestattete Aneignung sind für diesen Vorgang rechtlich ausgeschlossen" known)
      else if known == .disputed then fact source "Unregelmäßige Verwahrung für den Bestand streitig" known
      else gap source "Unregelmäßige Verwahrung ist noch nicht abschließend beurteilt"
    | .unknown => gap source "Eigentumsübergang oder tatsächliche Aneignung nach wirksamer Gestattung für diesen Bestand"
    | .disputed => fact source "Zeitpunkt und Art des Übergangs in das Darlehensregime sind streitig" .disputed

def Transition.moneyLoanAt (t : Transition) (c : Contract) (d : Deposit) (atTime : Tick) : Guard :=
  t.withRegimeAt c d .moneyLoan atTime (fun _ => .top)

def Transition.commodityLoanAt (t : Transition) (c : Contract) (d : Deposit) (atTime : Tick) : Guard :=
  t.withRegimeAt c d .commodityLoan atTime (fun _ => .top)

inductive ReturnIssue where | time | place
  deriving BEq, Repr

def ReturnIssue.source (p : ReturnIssue) : String :=
  match p with | .time => custodyReturnTimeSource | .place => custodyReturnPlaceSource

inductive ReturnArrangement where
  | custodyRulesInResidualDoubt (actualResidualDoubtAfterAssessingSpecificTerms : Evidence)
  | differentRule (ref : Ref) (which : ReturnIssue) (agreement : Occurrence)
      (legallyChangesThisQuestion : Evidence) (beforeRelevantMomentAtSharedMark : Evidence)
  | unknown | disputed
  deriving Repr

def ReturnArrangement.usesCustodyLaw (a : ReturnArrangement) (t : Transition) (c : Contract) (d : Deposit)
    (kind : Regime) (which : ReturnIssue) (assessed : Point) : Guard :=
  let source := which.source
  let relevant := match a with
    | .differentRule ref issue agreed _ _ => if ref == c.ref && issue == which then [agreed] else []
    | _ => []
  let coherent := chronology source ([c.concluded,d.handover,assessed.event] ++ t.knownEvents c ++ relevant)
  if !coherent.established then coherent else
  .all [assessed.bound c.ref c.asOf source "Konkret zu entscheidende Rückgabezeit oder Rückgabeort ist bestimmt",
    c.correspondingRule (if which == .time then .loanReturnTime else .loanReturnPlace) assessed.event.atTime source,
    t.withRegimeAt c d kind assessed.event.atTime (fun _ => .top),
    match a with
    | .custodyRulesInResidualDoubt verified =>
      fact source "Nach Prüfung bleibt für genau diese Rückgabefrage der gesetzlich maßgebliche Zweifel über eine andere Bestimmung" verified
    | .differentRule ref issue agreed legally shared =>
      if ref != c.ref || issue != which then gap source "Abweichende Bestimmung betrifft nicht die konkret geprüfte Rückgabefrage"
      else
        let valid := .all [
          ({ref := ref,event := agreed} : Point).bound c.ref c.asOf source "Abweichende konkrete Rückgabeabrede ist getroffen",
          chronology source [c.concluded,d.handover,agreed,assessed.event],
          followsOrCoincides source "Konkrete abweichende Regel wirkt bei Entscheidung über diese Rückgabefrage bereits" agreed assessed.event shared,
          fact source "Abweichende Regel ist für diese konkrete Rückgabezeit oder diesen konkreten Rückgabeort wirksam" legally]
        if valid.established then .deny valid
        else if valid.established false then gap source "Aus der unzureichenden Abweichungsakte folgt kein endgültig geprüfter gesetzlicher Zweifelsfall"
        else valid
    | .unknown => gap source "Prüfung der Rückgabeabreden für genau diesen Zeit- oder Ortsaspekt"
    | .disputed => fact source "Anwendung der Verwahrungsvorschriften auf die konkrete Rückgabefrage ist streitig" .disputed]

def ordinaryUseInterest (u : CustodyReturn.MoneyUse) (t : Transition) (c : Contract) (d : Deposit) : Guard :=
  let coherent := chronology CustodyReturn.ownMoneySource
    ([c.concluded,d.handover,u.point.action.event] ++ t.knownEvents c)
  if !coherent.established then coherent else .all [
    u.interestOwed c d,.deny (t.moneyLoanAt c d u.point.action.event.atTime)]

end GermanLegalLean.BGB.IrregularCustody
