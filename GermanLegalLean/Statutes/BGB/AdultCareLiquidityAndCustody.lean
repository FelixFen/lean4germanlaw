import GermanLegalLean.Statutes.BGB.AdultCareAssetManagement

namespace GermanLegalLean.BGB.AdultCareLiquidityAndCustody

open AdultCareAppointment (Area CaseEvent CaseRef)
open AdultCareAssetManagement (AssetMatter AssetStandard FinancialDecision StandardAssessment)
open KinshipAndParentage (Event)

private def availableId := "bgb.1839.1.1.disposal-funds-on-current-account"
private def cashId := "bgb.1839.1.2.cash-for-statutory-exceptions"
private def reserveId := "bgb.1839.2.1.separate-interest-bearing-reserve-account"
private def paymentId := "bgb.1840.1.1.cashless-transactions-through-current-account"
private def paymentExceptId := "bgb.1840.2.1.payment-exceptions"
private def customaryId := "bgb.1840.2.1.1.customary-cash-payment"
private def paidToPersonId := "bgb.1840.2.1.2.cash-payout-to-person"
private def investId := "bgb.1841.1.1.invest-money-not-needed-for-expenses"
private def recommendationId := "bgb.1841.2.1.ordinary-interest-bearing-account"
private def securityId := "bgb.1842.1.adequate-protection-for-the-investment"
private def depotId := "bgb.1843.1.1.individual-or-collective-custody"
private def safeId := "bgb.1843.2.1.other-securities-in-bank-safe-deposit"
private def safeExceptId := "bgb.1843.3.1.no-custody-if-protection-does-not-require-it"

private def fact (source label : String) (value : Evidence) : Guard := .fact label value [source]
private def gap (source label : String) : Guard := fact source label .unknown
private def same (source label selected actual : String) : Guard :=
  if selected.isEmpty || actual.isEmpty then gap source label else .check label (selected == actual)
private def withVerifiedTime (f : CaseEvent) : CaseEvent :=
  if f.event.occurred == .yes && f.qualified == .yes then f
  else { f with event := { f.event with time := none } }
private def withBoundEvidence (source label : String) (binding conclusion : Guard) : Guard :=
  if binding.established then .all [binding, conclusion]
  else fact source label (if binding.gaps.any (·.evidence == .disputed) then .disputed else .unknown)
private def branch (subject id : String) (sources : List String) (outcome : String) (g : Guard)
    (eventAt : Option Tick := none) : Branch String :=
  ⟨"adult-care-liquidity-and-custody-" ++ id, sources, subject, outcome, g, if g.established then eventAt else none⟩

inductive AccountKind where
  | current | investment | currentAndInvestment | other | unknown | disputed
  deriving BEq, Repr

structure Account where
  reference : String
  owner : String
  institution : String
  kind : AccountKind
  qualifiesAsCreditInstitution : Evidence := .unknown
  suitableForInterestBearingInvestment : Evidence := .unknown
  deriving Repr

def Account.ownAtBank (f : Account) (expectedOwner source : String) : Guard := .all [
  .check "Konto und Kreditinstitut sind jeweils eigenständig bezeichnet" (!f.reference.isEmpty && !f.institution.isEmpty),
  same source "Konto lautet auf die betreute Person" expectedOwner f.owner,
  fact source "Der bezeichnete Kontoführer ist ein Kreditinstitut" f.qualifiesAsCreditInstitution]

def Account.kindIs (f : Account) (kind : AccountKind) (source : String) : Guard :=
  fact source "Die geforderte Art des konkret bezeichneten Kontos ist festgestellt"
    (match f.kind, kind with
      | .currentAndInvestment, .current | .currentAndInvestment, .investment => .yes
      | .unknown, _ => .unknown
      | .disputed, _ => .disputed
      | known, _ => if known == kind then .yes else .no)

def Account.currentFor (f : Account) (person source : String) : Guard := .all [
  f.ownAtBank person source, f.kindIs .current source]

def Account.interestBearingFor (f : Account) (person source : String) : Guard := .all [
  f.ownAtBank person source, f.kindIs .investment source,
  fact source "Das bezeichnete Konto ist zur verzinslichen Anlage geeignet" f.suitableForInterestBearingInvestment]

structure PaymentParties where
  payer : String
  payee : String
  deriving Repr

def PaymentParties.connectedTo (f : PaymentParties) (person : String) : Bool :=
  !f.payer.isEmpty && !f.payee.isEmpty && f.payer != f.payee && (f.payer == person || f.payee == person)

structure CashPurpose where
  ordinaryInThisBusiness : Evidence := .unknown
  qualifiesAsPayoutToResident : Evidence := .unknown
  deriving Repr

def CashPurpose.forCustomaryBusiness (f : CashPurpose) : Guard :=
  fact customaryId "Die konkrete Barzahlung ist im betreffenden Geschäftsverkehr üblich" f.ordinaryInThisBusiness

def CashPurpose.forPayout (f : CashPurpose) (parties : PaymentParties) (person : String) : Guard := .all [
  same paidToPersonId "Die Auszahlung wird an die betreute Person selbst geleistet" person parties.payee,
  fact paidToPersonId "Die zugeordnete Zahlung ist rechtlich als Bargeldauszahlung an die betreute Person eingeordnet"
    f.qualifiesAsPayoutToResident]

structure CashAllocation where
  money : String
  plannedPayment : String
  parties : PaymentParties
  purpose : CashPurpose
  heldForThatParticularPayment : Evidence := .unknown
  deriving Repr

def CashAllocation.allowed (f : CashAllocation) (money person : String) : Guard :=
  withBoundEvidence cashId "Eine geplante Zahlung für genau diesen Bargeldbestand ist zugeordnet"
    (same cashId "Das bereitgehaltene Bargeld ist gerade dieser Zahlung zugeordnet" money f.money)
    (.all [.check "Ausgabe und beteiligte Personen sind konkret bezeichnet und betreffen den Betreuten"
        (!f.plannedPayment.isEmpty && f.parties.connectedTo person),
      fact cashId "Der konkrete Bargeldbestand dient dieser vorgesehenen Ausgabe oder Auszahlung" f.heldForThatParticularPayment,
      .any [f.purpose.forCustomaryBusiness, f.purpose.forPayout f.parties person]])

structure SecuredDeposit where
  context : CaseRef
  money : String
  account : String
  institution : String
  scheme : String
  institutionBelongsToScheme : Evidence := .unknown
  schemeAdequateForDeposit : Evidence := .unknown
  deriving Repr

def SecuredDeposit.protects (f : SecuredDeposit) (account : Account) (subject : AssetMatter) : Guard :=
  if f.context != subject.matter.context || f.money != subject.asset || f.account != account.reference ||
      f.institution != account.institution then
    gap securityId "Sicherungsbeleg wird genau diesem Geldbestand, Geldinstitut, Konto und Prüfzeitpunkt zugeordnet"
  else .all [.check "Die konkret beteiligte Sicherungseinrichtung ist bezeichnet" !f.scheme.isEmpty,
    fact securityId "Das Kreditinstitut gehört dieser Sicherungseinrichtung an" f.institutionBelongsToScheme,
    fact securityId "Die Sicherungseinrichtung reicht für die konkrete Einlage aus" f.schemeAdequateForDeposit]

inductive MoneyPlacement where
  | account (account : Account) (separateForDisposalMoney : Evidence := .unknown)
  | cash (purpose : CashAllocation)
  | otherInvestment (placedInInvestment : Evidence)
  | uninvested | unknown | disputed
  deriving Repr

structure Funds where
  subject : AssetMatter
  requiredForResidentExpenses : Evidence := .unknown
  placement : MoneyPlacement := .unknown
  actualPlacementOfIdentifiedFunds : Evidence := .unknown
  accountInvestmentIsLegallyEstablished : Evidence := .unknown
  security : Option SecuredDeposit := none
  deriving Repr

def Funds.disposalMoney (f : Funds) (source : String) : Guard := .all [f.subject.covered source,
  fact source "Das konkret bezeichnete Geld wird am Prüfzeitpunkt für Ausgaben der betreuten Person benötigt" f.requiredForResidentExpenses]

def Funds.investmentMoney (f : Funds) : Guard := .all [f.subject.covered investId,
  .deny (fact investId "Das konkret bezeichnete Geld wird für Ausgaben im Sinne des § 1839 benötigt" f.requiredForResidentExpenses)]

private def Funds.withPlacement (f : Funds) (source : String) (conclusion : Guard) : Guard :=
  let label := "Die festgestellte Anlage oder Bereithaltung betrifft genau diesen Geldbestand"
  withBoundEvidence source label (fact source label f.actualPlacementOfIdentifiedFunds) conclusion

def Funds.giroReserve (f : Funds) : Guard :=
  f.withPlacement availableId (match f.placement with
  | .account a _ => a.currentFor f.subject.matter.context.person availableId
  | .unknown => gap availableId "Girokonto für dieses Verfügungsgeld ist festgestellt"
  | .disputed => fact availableId "Bereithaltung auf einem Girokonto für dieses Verfügungsgeld ist streitig" .disputed
  | _ => fact availableId "Dieses Verfügungsgeld liegt auf einem geeigneten Girokonto" .no)

def Funds.cashReserve (f : Funds) : Guard := .all [f.disposalMoney cashId,
  f.withPlacement cashId (match f.placement with
  | .cash forPayment => forPayment.allowed f.subject.asset f.subject.matter.context.person
  | .unknown => gap cashId "Bargeld für einen § 1840 Absatz 2-Fall ist zugeordnet"
  | .disputed => fact cashId "Bestimmung des bereitgehaltenen Bargelds ist streitig" .disputed
  | _ => fact cashId "Der bezeichnete Geldbestand wird als ausnahmsweise zugelassenes Bargeld gehalten" .no)]

def Funds.interestReserve (f : Funds) : Guard := .all [f.disposalMoney reserveId,
  f.withPlacement reserveId (match f.placement with
  | .account a separate => .all [a.interestBearingFor f.subject.matter.context.person reserveId,
    fact reserveId "Das Konto ist für diese Bereithaltung von den Anlagekonten für Anlagegeld gesondert" separate]
  | .unknown => gap reserveId "Das für die Bereithaltung verwendete gesonderte Konto ist festgestellt"
  | .disputed => fact reserveId "Gesonderte verzinsliche Bereithaltung dieses Gelds ist streitig" .disputed
  | _ => fact reserveId "Das Verfügungsgeld wird auf einem gesonderten geeigneten Zinskonto gehalten" .no)]

def Funds.giroRequired (f : Funds) : Guard := .all [f.disposalMoney availableId,
  .deny f.cashReserve, .deny f.interestReserve]

def Funds.disposalMoneyKeptAsPrescribed (f : Funds) : Guard := .all [f.disposalMoney availableId,
  .any [f.giroReserve, f.cashReserve, f.interestReserve]]

def Funds.ordinaryInvestment (f : Funds) : Guard := .all [f.investmentMoney,
  f.withPlacement recommendationId (match f.placement with
  | .account a _ => .all [a.interestBearingFor f.subject.matter.context.person recommendationId,
      fact recommendationId "Dieses Geld wurde auf dem betrachteten Konto rechtswirksam angelegt" f.accountInvestmentIsLegallyEstablished]
  | .unknown => gap recommendationId "Ein geeignetes Anlagekonto für dieses Anlagegeld ist festgestellt"
  | .disputed => fact recommendationId "Anlage des konkreten Betrags auf dem vorgesehenen Konto ist streitig" .disputed
  | _ => fact recommendationId "Das bezeichnete Anlagegeld ist auf dem vorgesehenen Anlagekonto angelegt" .no)]

def Funds.invested (f : Funds) : Guard := .all [f.investmentMoney,
  f.withPlacement investId (match f.placement with
  | .account a _ => .all [a.ownAtBank f.subject.matter.context.person investId,
      fact investId "Dieses Geld wurde auf dem bezeichneten Konto rechtswirksam angelegt" f.accountInvestmentIsLegallyEstablished]
  | .otherInvestment e => fact investId "Eine andere Anlegung dieses Geldbestands ist tatsächlich und rechtswirksam erfolgt" e
  | .unknown => gap investId "Rechtswirksame Anlegung dieses Geldbestands ist geprüft"
  | .disputed => fact investId "Rechtswirksame Anlegung dieses Geldbestands ist streitig" .disputed
  | _ => fact investId "Rechtswirksame Anlegung dieses Geldbestands ist erfolgt" .no)]

def Funds.depositRuleApplies (f : Funds) : Guard :=
  .any [.all [f.disposalMoney availableId, f.giroReserve], f.interestReserve, f.ordinaryInvestment]

def Funds.depositProtected (f : Funds) : Guard := .all [f.depositRuleApplies,
  match f.placement, f.security with
  | .account a _, some coverage => coverage.protects a f.subject
  | _, _ => gap securityId "Angehörigkeit zu einer für diese Einlage ausreichenden Sicherungseinrichtung ist festgestellt"]

def Funds.findings (f : Funds) : List (Branch String) :=
  let asset := f.subject.asset
  [branch asset "disposal-money-status" [availableId] "Der bezeichnete Geldbestand ist als Verfügungsgeld für Ausgaben der betreuten Person bestimmt." (f.disposalMoney availableId),
   branch asset "current-account-required" [availableId] "Für das bezeichnete Verfügungsgeld gilt die Bereithaltung auf einem Girokonto des Betreuten bei einem Kreditinstitut." f.giroRequired,
   branch asset "disposal-money-kept-as-prescribed" [availableId] "Das Verfügungsgeld wird auf einer nach § 1839 vorgesehenen Grundlage bereitgehalten." f.disposalMoneyKeptAsPrescribed,
   branch asset "keeping-authorized-cash" [cashId] "Der konkrete Bargeldbestand dient einer nach § 1840 Absatz 2 ausgenommenen Zahlung." f.cashReserve,
   branch asset "separate-interest-bearing-reserve" [reserveId] "Der Geldbestand wird auf einem gesonderten, zur verzinslichen Anlage geeigneten Konto der betreuten Person bereitgehalten." f.interestReserve,
   branch asset "investment-of-unneeded-money-required" [investId] "Die Anlage des für Ausgaben nicht benötigten Gelds ist geboten." f.investmentMoney,
   branch asset "investment-completed" [investId] "Die rechtswirksame Anlegung gerade dieses Geldbestands ist festgestellt." f.invested,
   branch asset "ordinary-investment-account-should-be-used" [recommendationId] "Eine Anlage auf einem geeigneten verzinslichen Konto der betreuten Person ist gesetzlich vorgesehen." f.investmentMoney,
   branch asset "ordinary-investment-account-used" [recommendationId] "Der Geldbestand liegt auf dem vorgesehenen Anlagekonto der betreuten Person." f.ordinaryInvestment,
   branch asset "adequate-deposit-protection-required" [securityId] "Das Kreditinstitut muss für diese Einlage einer ausreichenden Sicherungseinrichtung angehören." f.depositRuleApplies,
   branch asset "deposit-adequately-protected" [securityId] "Angehörigkeit zu einer für genau diese Einlage ausreichenden Sicherungseinrichtung ist festgestellt." f.depositProtected]

inductive PaymentMode where
  | viaCurrentAccount (account : Account) (under1839MaintainedAccount : Evidence)
  | cash (purpose : CashPurpose)
  | other | unknown | disputed
  deriving Repr

structure Payment where
  subject : AssetMatter
  parties : PaymentParties
  mode : PaymentMode := .unknown
  handledByCaretakerForTheResident : Evidence := .unknown
  actualMotion : CaseEvent := {}
  payerFromActualMotion : String := ""
  /-- Das für die Ausführung genau dieser Zahlung nachgewiesene Konto. Ein Konto,
  von dem das bei einer späteren Zahlung verwendete Bargeld zuvor abgehoben wurde,
  bleibt hier außer Betracht. -/
  accountFromActualMotion : String := ""
  deriving Repr

def Payment.inScope (f : Payment) : Guard := .all [f.subject.covered paymentId,
  .check "Die konkrete Zahlung wird von der betreuten Person oder an sie bewirkt" (f.parties.connectedTo f.subject.matter.context.person),
  fact paymentId "Der Betreuer nimmt die konkrete Zahlung für die betreute Person im zugewiesenen Bereich wahr"
    f.handledByCaretakerForTheResident]

def Payment.verifiedMotion (f : Payment) : Guard :=
  let m := f.subject.matter
  let actual := withVerifiedTime f.actualMotion
  .all [m.carerAct actual f.parties.payee paymentId
      "Durchführung oder Entgegennahme der konkret bezeichneten Zahlung ist am Prüfzeitpunkt belegt",
    (match actual.event.time with
     | some t => .check "Historische Amtsprüfung und konkrete Zahlung beziehen sich auf denselben Vollzugszeitpunkt" (t == m.context.asOf)
     | none => gap paymentId "Amtsprüfung betrifft den belegten Vollzugszeitpunkt der konkreten Zahlung"),
    same paymentId "Zahlungsbeleg weist denselben Leistenden aus" f.parties.payer f.payerFromActualMotion]

private def Payment.assessCashMode (f : Payment) (source : String) (finding : Guard) : Guard :=
  if !f.accountFromActualMotion.isEmpty && f.verifiedMotion.established then
    fact source "Für dieselbe belegte Zahlung sind Barzahlung und Kontozahlung angegeben" .disputed
  else finding

def Payment.customaryCash (f : Payment) : Guard := .all [f.inScope,
  match f.mode with
  | .cash purpose => f.assessCashMode customaryId purpose.forCustomaryBusiness
  | .unknown => gap customaryId "Der Zahlungsweg für den konkreten Zahlungsvorgang ist festgestellt"
  | .disputed => fact customaryId "Der Zahlungsweg ist streitig" .disputed
  | _ => fact customaryId "Der Zahlungsvorgang ist eine im Geschäftsverkehr übliche Barzahlung" .no]

def Payment.paidToResident (f : Payment) : Guard := .all [f.inScope,
  match f.mode with
  | .cash purpose => f.assessCashMode paidToPersonId (purpose.forPayout f.parties f.subject.matter.context.person)
  | .unknown => gap paidToPersonId "Der Zahlungsweg für den konkreten Zahlungsvorgang ist festgestellt"
  | .disputed => fact paidToPersonId "Der Zahlungsweg ist streitig" .disputed
  | _ => fact paidToPersonId "Der Zahlungsvorgang ist eine Barauszahlung an die betreute Person" .no]

def Payment.cashException (f : Payment) : Guard := .any [f.customaryCash, f.paidToResident]

def Payment.giroRequired (f : Payment) : Guard := .all [f.inScope, .deny f.cashException]

def Payment.accountRoute (f : Payment) : Guard :=
  match f.mode with
  | .viaCurrentAccount a maintained => .all [a.currentFor f.subject.matter.context.person paymentId,
      fact paymentId "Es handelt sich um das im bezeichneten Zahlungsverkehr nach § 1839 Absatz 1 unterhaltene Girokonto"
        maintained]
  | .cash _ => f.assessCashMode paymentId (fact paymentId "Zahlung wird über das bezeichnete gesetzliche Girokonto abgewickelt" .no)
  | .unknown => gap paymentId "Zahlung ist dem nach § 1839 unterhaltenen Girokonto zugeordnet"
  | .disputed => fact paymentId "Nutzung des nach § 1839 unterhaltenen Girokontos ist streitig" .disputed
  | _ => fact paymentId "Zahlung wird über das bezeichnete gesetzliche Girokonto abgewickelt" .no

def Payment.paidAsPrescribed (f : Payment) : Guard :=
  .all [f.inScope, withBoundEvidence paymentId "Ausführung genau dieser Zahlung am Prüfzeitpunkt ist eindeutig belegt"
    f.verifiedMotion
    (.any [f.cashException, .all [f.accountRoute,
        match f.mode with
        | .viaCurrentAccount a _ => same paymentId "Tatsächliche Zahlung ist genau dem angegebenen Girokonto zugeordnet"
            a.reference f.accountFromActualMotion
        | _ => .top]])]

def Payment.findings (f : Payment) : List (Branch String) :=
  let q := f.subject.matter.question
  [branch q "payment-through-current-account-required" [paymentId] "Der Betreuer hat die Zahlung bargeldlos über das nach § 1839 unterhaltene Girokonto durchzuführen." f.giroRequired,
   branch q "payment-performed-as-prescribed" [paymentId] "Durchführung der konkret bezeichneten Zahlung nach dem vorgesehenen Zahlungsweg ist belegt."
     f.paidAsPrescribed f.actualMotion.event.time,
   branch q "cash-payment-exception" [paymentExceptId] "Die Zahlung ist von der Pflicht zur bargeldlosen Abwicklung ausgenommen." f.cashException,
   branch q "customary-cash-payment" [customaryId] "Die konkrete Barzahlung ist im einschlägigen Geschäftsverkehr üblich." f.customaryCash,
   branch q "payout-in-cash-to-resident" [paidToPersonId] "Es handelt sich um eine Auszahlung von Bargeld an die betreute Person." f.paidToResident]

inductive DepotInstrument where
  | share | miningShare | interimCertificate | interestCoupon | profitShareCoupon | renewalCoupon
  | bearerDebtSecurity | endorsableDebtSecurity
  | registeredDebtSecurity (issuedToCentralSecuritiesDepository : Evidence)
  | otherSecurity (fungible : Evidence)
  | electronicSecurity (fungible : Evidence)
  | banknoteOrPaperMoney | notSecurity | unknown | disputed
  deriving Repr

def DepotInstrument.isSecurity (f : DepotInstrument) (source : String) : Guard :=
  fact source "Die konkrete Vermögensposition ist ein Wertpapier der betreuten Person"
    (match f with | .banknoteOrPaperMoney | .notSecurity => .no | .unknown => .unknown | .disputed => .disputed | _ => .yes)

def DepotInstrument.inDepositAct (f : DepotInstrument) : Guard :=
  fact depotId "Wertpapier fällt unter die gesetzliche Abgrenzung des § 1 Absatz 1 DepotG"
    (match f with
      | .share | .miningShare | .interimCertificate | .interestCoupon | .profitShareCoupon | .renewalCoupon
      | .bearerDebtSecurity | .endorsableDebtSecurity => .yes
      | .registeredDebtSecurity central => central
      | .otherSecurity fungible | .electronicSecurity fungible => fungible
      | .banknoteOrPaperMoney | .notSecurity => .no
      | .unknown => .unknown
      | .disputed => .disputed)

inductive DepotMode where
  | individual | collective | other | unknown | disputed
  deriving Repr

structure DepotStorage where
  inventoryAsset : String
  bank : String
  deposit : String
  mode : DepotMode
  custodyConfirmed : CaseEvent := {}
  bankIsCreditInstitution : Evidence := .unknown
  inCourseOfBusiness : Evidence := .unknown
  entrustedUnsealed : Evidence := .unknown
  remainsInExactlyThisCustody : Evidence := .unknown
  deriving Repr

def DepotStorage.correctMode (f : DepotStorage) : Guard :=
  fact depotId "Für das konkrete Wertpapier wurde Einzel- oder Sammelverwahrung gewählt"
    (match f.mode with | .individual | .collective => .yes | .other => .no | .unknown => .unknown | .disputed => .disputed)

def DepotStorage.observedFor (f : DepotStorage) (subject : AssetMatter) : Guard :=
  let c := subject.matter.context
  let actual := withVerifiedTime f.custodyConfirmed
  withBoundEvidence depotId "Verwahrung für genau dieses Wertpapier und Depot ist eindeutig belegt"
    (.all [same depotId "Depotverwahrung gehört zu genau demselben Wertpapier" subject.asset f.inventoryAsset,
      .check "Das Depot und das konkret verwahrende Kreditinstitut sind bezeichnet" (!f.deposit.isEmpty && !f.bank.isEmpty),
      actual.forSubject c f.bank f.deposit depotId "Verwahrung in genau diesem Depot ist festgestellt" c.asOf,
      actual.forRecipient c.person depotId])
    (.all [f.correctMode,
      fact depotId "Die konkret bezeichnete Stelle ist ein Kreditinstitut" f.bankIsCreditInstitution,
      fact depotId "Die Verwahrung wurde dem Institut im Betrieb seines Gewerbes anvertraut" f.inCourseOfBusiness,
      fact depotId "Das Wertpapier ist zur Verwahrung im Sinne von § 1 Absatz 2 DepotG unverschlossen anvertraut"
        f.entrustedUnsealed,
      fact depotId "Die zugeordnete Einzel- oder Sammelverwahrung besteht am Bewertungsstichtag fort"
        f.remainsInExactlyThisCustody])

structure SafeStorage where
  inventoryAsset : String
  bank : String
  compartment : String
  safeCustodyConfirmed : CaseEvent := {}
  bankIsCreditInstitution : Evidence := .unknown
  remainsInBankSafe : Evidence := .unknown
  deriving Repr

def SafeStorage.observedFor (f : SafeStorage) (subject : AssetMatter) : Guard :=
  let c := subject.matter.context
  let actual := withVerifiedTime f.safeCustodyConfirmed
  withBoundEvidence safeId "Hinterlegung genau dieses Wertpapiers im angegebenen Schließfach ist eindeutig belegt"
    (.all [same safeId "Hinterlegung ist genau dem angegebenen Wertpapier zugeordnet" subject.asset f.inventoryAsset,
      .check "Schließfach und es unterhaltendes Institut sind eigenständig bezeichnet" (!f.compartment.isEmpty && !f.bank.isEmpty),
      actual.forSubject c f.bank f.compartment safeId "Hinterlegung in genau diesem Schließfach ist festgestellt" c.asOf,
      actual.forRecipient c.person safeId])
    (.all [fact safeId "Es handelt sich um das Schließfach eines Kreditinstituts" f.bankIsCreditInstitution,
      fact safeId "Das Wertpapier befindet sich am Bewertungsstichtag weiterhin in genau diesem Schließfach" f.remainsInBankSafe])

inductive SecuritiesStorage where
  | depot (details : DepotStorage) | bankSafe (details : SafeStorage)
  | otherwiseKept | unknown | disputed
  deriving Repr

structure Securities where
  subject : AssetMatter
  instrument : DepotInstrument := .unknown
  appropriateToProtectInThisCase : Evidence := .unknown
  storage : SecuritiesStorage := .unknown
  deriving Repr

def Securities.inScope (f : Securities) (source : String) : Guard := .all [
  f.subject.covered source, f.instrument.isSecurity source]

def Securities.protectiveNeed (f : Securities) : Guard :=
  fact safeExceptId "Nach Art des Wertpapiers und den konkreten Umständen ist die einschlägige Maßnahme zur Vermögenssicherung geboten"
    f.appropriateToProtectInThisCase

def Securities.exceptionApplies (f : Securities) : Guard := .all [f.inScope safeExceptId, .deny f.protectiveNeed]

def Securities.depotOwed (f : Securities) : Guard := .all [f.inScope depotId, f.instrument.inDepositAct, f.protectiveNeed]

def Securities.safeOwed (f : Securities) : Guard := .all [f.inScope safeId, .deny f.instrument.inDepositAct, f.protectiveNeed]

def Securities.depotUsed (f : Securities) : Guard := .all [f.depotOwed,
  match f.storage with
  | .depot d => d.observedFor f.subject
  | .unknown => gap depotId "Einzel- oder Sammelverwahrung des konkret bezeichneten Wertpapiers ist belegt"
  | .disputed => fact depotId "Einzel- oder Sammelverwahrung des konkret bezeichneten Wertpapiers ist streitig" .disputed
  | _ => fact depotId "Das konkret bezeichnete Wertpapier wird im vorgeschriebenen Depot verwahrt" .no]

def Securities.safeUsed (f : Securities) : Guard := .all [f.safeOwed,
  match f.storage with
  | .bankSafe d => d.observedFor f.subject
  | .unknown => gap safeId "Hinterlegung im Schließfach dieses Kreditinstituts ist belegt"
  | .disputed => fact safeId "Hinterlegung im Schließfach dieses Kreditinstituts ist streitig" .disputed
  | _ => fact safeId "Das konkret bezeichnete Wertpapier ist im Schließfach eines Kreditinstituts hinterlegt" .no]

def Securities.findings (f : Securities) : List (Branch String) :=
  let asset := f.subject.asset
  [branch asset "deposit-act-instrument" [depotId] "Die konkrete Anlage fällt in die Wertpapierabgrenzung des § 1 Absatz 1 DepotG." f.instrument.inDepositAct,
   branch asset "individual-or-collective-custody-owed" [depotId] "Dieses Wertpapier ist bei einem Kreditinstitut in Einzel- oder Sammelverwahrung zu geben." f.depotOwed,
   branch asset "individual-or-collective-custody-observed" [depotId] "Die zugeordnete Einzel- oder Sammelverwahrung bei einem Kreditinstitut ist festgestellt."
     f.depotUsed (match f.storage with | .depot d => d.custodyConfirmed.event.time | _ => none),
   branch asset "bank-safe-custody-owed" [safeId] "Dieses sonstige Wertpapier ist im Schließfach eines Kreditinstituts zu hinterlegen." f.safeOwed,
   branch asset "bank-safe-custody-observed" [safeId] "Die zugeordnete Hinterlegung im Schließfach eines Kreditinstituts ist festgestellt."
     f.safeUsed (match f.storage with | .bankSafe d => d.safeCustodyConfirmed.event.time | _ => none),
   branch asset "no-custody-duty-when-not-necessary" [safeExceptId] "Die einschlägige Depotverwahrung oder Hinterlegung ist zur Sicherung des Vermögens in diesem Fall nicht geboten." f.exceptionApplies]

structure StandardReading where
  subject : AssetMatter
  standard : AssetStandard
  relevant : Guard
  conforms : Guard
  deriving Repr

def StandardReading.evidence (g : Guard) : Evidence :=
  if g.established then .yes else if g.established false then .no
  else if g.gaps.any (fun p => p.evidence == .disputed) then .disputed else .unknown

theorem StandardReading.evidenceYesMeansDerivable (g : Guard) :
    StandardReading.evidence g = .yes ↔ g.Holds true := by
  rw [← Guard.established_iff g true]
  unfold StandardReading.evidence
  cases h : g.established <;> simp [h]
  split <;> simp_all
  split <;> simp_all

def StandardReading.sameScope (f : StandardReading) (d : FinancialDecision) : Bool :=
  let actual := f.subject.matter
  let requested := d.subject.matter
  !actual.question.isEmpty && !f.subject.asset.isEmpty && f.subject.asset == d.subject.asset &&
    actual.context == requested.context && actual.question == requested.question && actual.audience == requested.audience &&
    actual.area == requested.area && actual.office.order.reference == requested.office.order.reference &&
    actual.office.order.court == requested.office.order.court &&
    actual.office.order.issued.eventId == requested.office.order.issued.eventId &&
    actual.office.order.holder == requested.office.order.holder && d.standard.standard == f.standard &&
    d.standard.affectedAct == requested.question

def StandardReading.forDecision (f : StandardReading) (d : FinancialDecision) : Option FinancialDecision :=
  if f.sameScope d then
    some { d with standard := ⟨f.standard, f.subject.matter.question, evidence f.relevant, evidence f.conforms,
      d.standard.sufficientConcreteIndiciaForContraryWill⟩ }
  else none

def Funds.disposalStandard (f : Funds) : StandardReading :=
  ⟨f.subject, .disposalFunds, f.disposalMoney availableId, f.disposalMoneyKeptAsPrescribed⟩

def Payment.standard (f : Payment) : StandardReading :=
  ⟨f.subject, .cashlessPayments, f.inScope, f.paidAsPrescribed⟩

def Funds.investmentStandard (f : Funds) : StandardReading :=
  ⟨f.subject, .investmentFunds, f.investmentMoney, f.ordinaryInvestment⟩

def Funds.protectionStandard (f : Funds) : StandardReading :=
  ⟨f.subject, .depositProtection, f.depositRuleApplies, f.depositProtected⟩

def Securities.standard (f : Securities) : StandardReading :=
  ⟨f.subject, .securitiesCustody, f.inScope depotId, .any [f.depotUsed, f.safeUsed, f.exceptionApplies]⟩

namespace Examples

private def ctx : CaseRef := ⟨"Betreuung P50", "Mila", 80⟩
private def court := "Betreuungsgericht P"
private def carer := "Kim"
private def area : Area := .ordinary "Vermögenssorge Bereich P50"
private def event (id actor recipient subject : String) (t : Tick) : CaseEvent :=
  ⟨ctx.docket, ctx.person, id, actor, recipient, subject, Event.known t, .yes⟩

private def asset (property question : String) (time : Tick := ctx.asOf) : AssetMatter :=
  let c := { ctx with asOf := time }
  let o : AdultCareAppointment.CourtOrder := {
    context := c, court := court, holder := carer, reference := "BESTELLUNG P1",
    issued := event "ERLASS P1" court "Akte" "BESTELLUNG P1" 20, appointsThisHolderInThisCase := .yes,
    notice := .ordinary (event "BEKANNTGABE P1" court carer "BESTELLUNG P1" 25) }
  let office : AdultCareAppointment.Scope.Facts := {
    order := o, assignments := [⟨area, .yes, .no⟩], completeAssignmentList := .yes,
    effectBasis := .ordinary ⟨{ c with asOf := 20 }, court, o.reference, o.issued.eventId, some 62, .yes⟩,
    stillOperativeInThisCase := .yes }
  ⟨⟨office, area, question, "", .yes⟩, property, .yes, .yes⟩

private def checking : Account := ⟨"GIROKONTO G2", ctx.person, "Bank G2", .current, .yes, .no⟩
private def savings : Account := ⟨"ZINSKONTO Z3", ctx.person, "Bank Z3", .investment, .yes, .yes⟩
private def reserveMoney := asset "Geldbestand T3" "Bereithaltung T3"

private def insured (a : Account) (money : AssetMatter) : SecuredDeposit :=
  ⟨money.matter.context, money.asset, a.reference, a.institution, "Einlagensicherung S6", .yes, .yes⟩

private def usingChecking : Funds := {
  subject := reserveMoney, requiredForResidentExpenses := .yes, placement := .account checking,
  actualPlacementOfIdentifiedFunds := .yes, accountInvestmentIsLegallyEstablished := .no, security := some (insured checking reserveMoney) }
private def usingReserve : Funds := { usingChecking with
  placement := .account savings .yes, security := some (insured savings reserveMoney) }
private def wrongReserve : Funds := { usingReserve with placement := .account savings .no }
private def wrongAccountOwner : Funds := { usingChecking with placement := .account { checking with owner := carer } }
private def cashAllocation : CashAllocation := ⟨reserveMoney.asset, "AUSGABE T3", ⟨ctx.person, "Dienstleister A1"⟩, ⟨.yes, .no⟩, .yes⟩
private def cashReserve : Funds := { usingChecking with placement := .cash cashAllocation, security := none }
private def personalCashReserve : Funds := { usingChecking with
  placement := .cash { cashAllocation with parties := ⟨carer, ctx.person⟩, purpose := ⟨.no, .yes⟩ }, security := none }
private def unrelatedCashReserve : Funds := { cashReserve with placement := .cash { cashAllocation with money := "Fremder Geldbestand" } }
private def unlinkedPlacement : Funds := { wrongAccountOwner with actualPlacementOfIdentifiedFunds := .no }
private def inadequateSecurity : Funds := { usingReserve with
  security := some { insured savings reserveMoney with schemeAdequateForDeposit := .no } }
private def securityForOtherMoney : Funds := { usingReserve with security := some (insured savings (asset "Geldbestand R5" "Bereithaltung R5")) }
private def unclearSecurity : Funds := { usingReserve with
  security := some { insured savings reserveMoney with schemeAdequateForDeposit := .unknown } }

private def investmentMoney := asset "Geldbestand T4" "Anlage T4"
private def idleMoney : Funds := { usingChecking with
  subject := investmentMoney, requiredForResidentExpenses := .no, security := none }
private def ordinaryInvestment : Funds := { idleMoney with
  placement := .account savings, accountInvestmentIsLegallyEstablished := .yes, security := some (insured savings investmentMoney) }
private def alternativeInvestment : Funds := { idleMoney with placement := .otherInvestment .yes }
private def nonstandardAccountInvestment : Funds := { ordinaryInvestment with
  placement := .account { savings with suitableForInterestBearingInvestment := .no } }
private def dualPurposeAccount : Funds := { ordinaryInvestment with
  placement := .account { savings with kind := .currentAndInvestment } }
private def spendingNeedUnknown : Funds := { usingChecking with requiredForResidentExpenses := .unknown }

private def moneyTransfer := asset "Zahlungsbetrag Z4" "Zahlung Z4" 76
private def outgoing : Payment := {
  subject := moneyTransfer, parties := ⟨ctx.person, "Dienstleister A1"⟩,
  mode := .viaCurrentAccount checking .yes, handledByCaretakerForTheResident := .yes,
  actualMotion := event "ABFLUSS Z4" carer "Dienstleister A1" moneyTransfer.matter.question 76,
  payerFromActualMotion := ctx.person, accountFromActualMotion := checking.reference }
private def incoming : Payment := { outgoing with
  parties := ⟨"Drittschuldner D4", ctx.person⟩,
  actualMotion := event "ZUGANG Z4" carer ctx.person moneyTransfer.matter.question 76, payerFromActualMotion := "Drittschuldner D4" }
private def casualCash : Payment := { outgoing with mode := .cash ⟨.yes, .no⟩, accountFromActualMotion := "" }
private def cashToPerson : Payment := { incoming with
  parties := ⟨carer, ctx.person⟩, payerFromActualMotion := carer,
  mode := .cash ⟨.no, .yes⟩, accountFromActualMotion := "" }
private def cashWithoutException : Payment := { casualCash with mode := .cash ⟨.no, .no⟩ }
private def cashQualificationUnknown : Payment := { casualCash with mode := .cash ⟨.unknown, .no⟩ }
private def cashAndAccount : Payment := { casualCash with accountFromActualMotion := checking.reference }
private def payoutAndAccount : Payment := { cashToPerson with accountFromActualMotion := checking.reference }
private def foreignAccountTransfer : Payment := { outgoing with accountFromActualMotion := "ANDERES GIROKONTO" }
private def mereElectronicPayment : Payment := { outgoing with mode := .other, accountFromActualMotion := "" }
private def unverifiedMotion : Payment := { outgoing with actualMotion := {
  outgoing.actualMotion with event := ⟨.unknown, some 88⟩ } }
private def disputedMotion : Payment := { outgoing with actualMotion := {
  outgoing.actualMotion with event := Event.known 88, qualified := .disputed } }

private def securitiesMatter := asset "Wertpapier W1" "Verwahrung W1"
private def securitiesBank := "Kreditinstitut V1"
private def depotDetails : DepotStorage := {
  inventoryAsset := securitiesMatter.asset, bank := securitiesBank, deposit := "Depot W1", mode := .individual,
  custodyConfirmed := event "DEPOTBELEG W1" securitiesBank ctx.person "Depot W1" 15,
  bankIsCreditInstitution := .yes, inCourseOfBusiness := .yes, entrustedUnsealed := .yes, remainsInExactlyThisCustody := .yes }
private def singleSecurity : Securities := ⟨securitiesMatter, .share, .yes, .depot depotDetails⟩
private def pooledSecurity : Securities := { singleSecurity with storage := .depot { depotDetails with mode := .collective } }
private def heldPrivately : Securities := { singleSecurity with storage := .otherwiseKept }
private def noVerifiableNeed : Securities := { heldPrivately with appropriateToProtectInThisCase := .unknown }
private def exemptDepot : Securities := { heldPrivately with appropriateToProtectInThisCase := .no }
private def safeDetails : SafeStorage := {
  inventoryAsset := securitiesMatter.asset, bank := securitiesBank, compartment := "Schließfach W4",
  safeCustodyConfirmed := event "HINTERLEGUNGSBELEG W4" securitiesBank ctx.person "Schließfach W4" 30,
  bankIsCreditInstitution := .yes, remainsInBankSafe := .yes }
private def otherSecurity : Securities := { singleSecurity with
  instrument := .registeredDebtSecurity .no, storage := .bankSafe safeDetails }
private def exemptSafe : Securities := { otherSecurity with
  appropriateToProtectInThisCase := .no, storage := .otherwiseKept }
private def securityOfWrongAsset : Securities := { otherSecurity with
  storage := .bankSafe { safeDetails with inventoryAsset := "Fremdes Wertpapier W2" } }
private def unverifiedCustody : Securities := { singleSecurity with storage := .depot {
  depotDetails with custodyConfirmed := {
    depotDetails.custodyConfirmed with event := ⟨.unknown, some 88⟩ } } }
private def paperMoney : Securities := { singleSecurity with instrument := .banknoteOrPaperMoney, storage := .otherwiseKept }
private def electronicSecurity : Securities := { singleSecurity with instrument := .electronicSecurity .yes }
private def unclassifiedElectronic : Securities := { singleSecurity with instrument := .electronicSecurity .unknown }

private def decision (f : AssetMatter) (standard : AssetStandard) : FinancialDecision := {
  subject := f, observedAt := ctx.asOf, court := court,
  standard := ⟨standard, f.matter.question, .unknown, .unknown, .no⟩,
  will := ⟨f.matter, .cannotAscertain .yes, {}, none, .no⟩ }
private def compatible (f : StandardReading) (d : FinancialDecision) : Guard :=
  match f.forDecision d with
  | some reviewed => reviewed.presumedCompatible
  | none => gap securityId "Die importierte Befundgrundlage betrifft diese Vermögensentscheidung nicht"

private def paymentDecision : FinancialDecision := { decision moneyTransfer .cashlessPayments with
  will := ⟨moneyTransfer.matter,
    .declared ⟨.supportsQuestion, event "WAHRNEHMUNGSWUNSCH Z4" ctx.person carer moneyTransfer.matter.question 48, .yes, .no⟩,
    ⟨.no, .no, .no, .no, .no, .no⟩, none, .no⟩ }

private def paymentDeparture (f : Payment) : Guard :=
  match f.standard.forDecision paymentDecision with
  | some reviewed => reviewed.departureUnderWishes
  | none => gap paymentId "Zahlungsbefund betrifft dieselbe Vermögensentscheidung"

private def yes (g : Guard) : Prop := g.established = true
private def no (g : Guard) : Prop := g.established false = true
private def openBy (g : Guard) : Prop := g.established = false ∧ g.established false = false
private instance (g : Guard) : Decidable (yes g) := inferInstanceAs (Decidable (g.established = true))
private instance (g : Guard) : Decidable (no g) := inferInstanceAs (Decidable (g.established false = true))
private instance (g : Guard) : Decidable (openBy g) := inferInstanceAs (Decidable (g.established = false ∧ g.established false = false))

theorem disposal_money_has_separate_permitted_routes :
    yes usingChecking.giroRequired ∧ yes usingChecking.disposalMoneyKeptAsPrescribed ∧
    yes usingReserve.interestReserve ∧ no usingReserve.giroRequired ∧ no wrongReserve.disposalMoneyKeptAsPrescribed ∧
    yes cashReserve.cashReserve ∧ yes personalCashReserve.cashReserve ∧ no cashReserve.giroRequired ∧
    openBy unrelatedCashReserve.cashReserve ∧ no wrongAccountOwner.disposalMoneyKeptAsPrescribed ∧
    openBy unlinkedPlacement.disposalMoneyKeptAsPrescribed ∧
    openBy spendingNeedUnknown.giroRequired ∧ openBy spendingNeedUnknown.investmentMoney := by decide

theorem cashless_payment_checks_tender_actual_route_and_parties :
    yes outgoing.paidAsPrescribed ∧ yes incoming.paidAsPrescribed ∧ yes outgoing.giroRequired ∧
    yes casualCash.customaryCash ∧ yes cashToPerson.paidToResident ∧ no cashToPerson.giroRequired ∧
    yes cashWithoutException.giroRequired ∧ no cashWithoutException.paidAsPrescribed ∧
    no mereElectronicPayment.paidAsPrescribed ∧ no foreignAccountTransfer.paidAsPrescribed ∧
    openBy ({ incoming with payerFromActualMotion := "Anderer Schuldner" } : Payment).paidAsPrescribed ∧
    openBy ({ outgoing with subject := asset moneyTransfer.asset moneyTransfer.matter.question 79 } : Payment).paidAsPrescribed ∧
    openBy cashQualificationUnknown.cashException ∧
    no ({ casualCash with mode := .cash ⟨.no, .yes⟩ } : Payment).paidToResident := by decide

theorem contradictory_payment_route_cannot_establish_cash_exception_or_compliance :
    yes casualCash.paidAsPrescribed ∧ yes cashToPerson.paidAsPrescribed ∧
    yes cashAndAccount.verifiedMotion ∧
    StandardReading.evidence cashAndAccount.paidAsPrescribed = .disputed ∧
    StandardReading.evidence cashAndAccount.giroRequired = .disputed ∧
    StandardReading.evidence cashAndAccount.customaryCash = .disputed ∧
    StandardReading.evidence payoutAndAccount.paidToResident = .disputed ∧
    StandardReading.evidence payoutAndAccount.paidAsPrescribed = .disputed ∧
    openBy (paymentDeparture cashAndAccount) := by decide

theorem unverified_booking_cannot_establish_a_departure_from_cashless_payment :
    yes unverifiedMotion.giroRequired ∧ openBy unverifiedMotion.paidAsPrescribed ∧
    StandardReading.evidence disputedMotion.paidAsPrescribed = .disputed ∧
    openBy (paymentDeparture unverifiedMotion) ∧ openBy (paymentDeparture disputedMotion) ∧
    no (paymentDeparture outgoing) ∧ yes (paymentDeparture mereElectronicPayment) := by decide

theorem investment_duty_is_separate_from_the_ordinary_account_method :
    yes idleMoney.investmentMoney ∧ no idleMoney.invested ∧
    yes ordinaryInvestment.invested ∧ yes ordinaryInvestment.ordinaryInvestment ∧
    yes alternativeInvestment.invested ∧ no alternativeInvestment.ordinaryInvestment ∧
    yes nonstandardAccountInvestment.invested ∧ no nonstandardAccountInvestment.ordinaryInvestment ∧
    yes dualPurposeAccount.invested ∧ yes dualPurposeAccount.ordinaryInvestment := by decide

theorem prudential_protection_belongs_to_the_concrete_deposit :
    yes usingChecking.depositProtected ∧ yes usingReserve.depositProtected ∧ yes ordinaryInvestment.depositProtected ∧
    yes inadequateSecurity.depositRuleApplies ∧ no inadequateSecurity.depositProtected ∧
    openBy securityForOtherMoney.depositProtected ∧ openBy unclearSecurity.depositProtected ∧
    openBy ({ usingReserve with security := some { insured savings reserveMoney with context := { ctx with asOf := 70 } } } : Funds).depositProtected ∧
    no alternativeInvestment.depositRuleApplies ∧ no cashReserve.depositRuleApplies := by decide

theorem custody_requires_protection_need_and_the_correct_legal_venue :
    yes singleSecurity.depotOwed ∧ yes singleSecurity.depotUsed ∧ yes pooledSecurity.depotUsed ∧
    yes heldPrivately.depotOwed ∧ no heldPrivately.depotUsed ∧ yes electronicSecurity.depotOwed ∧
    openBy unclassifiedElectronic.depotOwed ∧ openBy noVerifiableNeed.depotOwed ∧
    yes otherSecurity.safeOwed ∧ yes otherSecurity.safeUsed ∧ no otherSecurity.depotOwed ∧
    openBy securityOfWrongAsset.safeUsed ∧ openBy unverifiedCustody.depotUsed ∧
    no paperMoney.safeOwed ∧ no paperMoney.depotOwed ∧
    yes exemptDepot.exceptionApplies ∧ no exemptDepot.depotOwed ∧ yes exemptSafe.exceptionApplies ∧ no exemptSafe.safeOwed := by decide

theorem supported_financial_standards_transfer_only_between_exact_matters :
    yes (compatible usingChecking.disposalStandard (decision reserveMoney .disposalFunds)) ∧
    yes (compatible ordinaryInvestment.investmentStandard (decision investmentMoney .investmentFunds)) ∧
    yes (compatible incoming.standard (decision moneyTransfer .cashlessPayments)) ∧
    no (compatible inadequateSecurity.protectionStandard (decision reserveMoney .depositProtection)) ∧
    yes (compatible exemptSafe.standard (decision securitiesMatter .securitiesCustody)) ∧
    openBy (compatible usingChecking.disposalStandard (decision reserveMoney .cashlessPayments)) ∧
    openBy (compatible usingChecking.disposalStandard (decision (asset reserveMoney.asset reserveMoney.matter.question 75) .disposalFunds)) ∧
    openBy (compatible usingChecking.disposalStandard (decision (asset "Anderer Geldbestand" reserveMoney.matter.question) .disposalFunds)) ∧
    let d := decision reserveMoney .disposalFunds
    openBy (compatible usingChecking.disposalStandard { d with standard := { d.standard with affectedAct := "Andere Verwendung" } }) := by decide

private def row (id description : String) (findings : List (Branch String)) : PackageCase :=
  ⟨"GELD-UND-VERWAHRUNG-" ++ id, description, findings, some ctx.asOf, [], []⟩

def cases : List PackageCase := [
  row "DISPOSAL-GIRO-ACCOUNT" "Der für laufende Ausgaben benötigte Betrag liegt auf dem Girokonto der betreuten Person bei einem Kreditinstitut." usingChecking.findings,
  row "DISPOSAL-INTEREST-RESERVE" "Das Verfügungsgeld wird auf einem gesonderten geeigneten Zinskonto der betreuten Person bereitgehalten." usingReserve.findings,
  row "DISPOSAL-INTEREST-ACCOUNT-NOT-SEPARATE" "Das Zinskonto der betreuten Person ist vom Konto für Anlagegeld nicht gesondert." wrongReserve.findings,
  row "CARETAKER-NAMED-AS-ACCOUNT-HOLDER" "Das für die betreute Person eingerichtete Girokonto lautet auf den persönlich handelnden Betreuer." wrongAccountOwner.findings,
  row "KEEP-CASH-FOR-CUSTOMARY-PAYMENT" "Ein konkret zugeordneter Bargeldbestand wird für eine im Geschäftsverkehr übliche Barausgabe bereitgehalten." cashReserve.findings,
  row "KEEP-CASH-FOR-PERSONAL-PAYOUT" "Der konkrete Bargeldbestand wird für eine nachweislich zugeordnete Auszahlung an die betreute Person bereitgehalten." personalCashReserve.findings,
  row "UNRELATED-CASH-PURPOSE" "Die vorgesehene Barausgabe ist im Geschäftsverkehr üblich, betrifft aber einen anderen Bargeldbestand." unrelatedCashReserve.findings,
  row "ACCOUNT-LINK-OPEN" "Ein Konto lautet auf den Betreuer. Der Beleg betrifft den geprüften Geldbestand nachweislich nicht." unlinkedPlacement.findings,
  row "SPENDING-NEED-UNKNOWN" "Ob der Betrag zur Deckung der Ausgaben der betreuten Person gebraucht wird, ist ungeklärt." spendingNeedUnknown.findings,
  row "INCOMING-GIRO-PAYMENT" "Ein Drittschuldner zahlt an die betreute Person. Der Betreuer nimmt die Zahlung über das zugeordnete Girokonto entgegen." incoming.findings,
  row "OUTGOING-GIRO-PAYMENT" "Der Betreuer zahlt für die betreute Person über deren im Zahlungsverkehr unterhaltenes Girokonto an einen Dienstleister." outgoing.findings,
  row "CUSTOMARY-CASH-PAYMENT" "Die für die betreute Person geleistete Barzahlung ist im maßgeblichen Geschäftsverkehr üblich." casualCash.findings,
  row "CASH-PAID-TO-RESIDENT" "Der Betreuer zahlt der betreuten Person den konkret zugeordneten Betrag in bar aus." cashToPerson.findings,
  row "CASH-AND-ACCOUNT-FOR-ONE-PAYMENT" "Für denselben belegten Vollzug sind eine übliche Barzahlung und die Abwicklung über ein Konto angegeben."
    (cashAndAccount.findings ++ ((cashAndAccount.standard.forDecision paymentDecision).map (·.findings)).getD []),
  row "CASH-TRANSFER-WITHOUT-EXCEPTION" "Die an einen Dritten geleistete Barzahlung ist nachweislich unüblich und keine Auszahlung an die betreute Person." cashWithoutException.findings,
  row "PRACTICE-FOR-CASH-TRANSFER-UNKNOWN" "Die Zahlung ist bar erfolgt. Ein nachgewiesener Befund zur Üblichkeit fehlt." cashQualificationUnknown.findings,
  row "GIRO-PAYMENT-FOR-OTHER-ACCOUNT" "Der Zahlungsbeleg weist ein anderes als das für die Prüfung zugeordnete Girokonto aus." foreignAccountTransfer.findings,
  row "ELECTRONIC-PAYMENT-WITHOUT-GIRO" "Die Zahlung erfolgte elektronisch mit einem anderen Zahlungsmittel und ohne Nutzung des vorgesehenen Girokontos." mereElectronicPayment.findings,
  row "UNVERIFIED-BOOKING-FOR-FINANCIAL-DECISION" "Der Zahlungsweg ist vorgegeben. Die Buchung für die Vermögensentscheidung ist noch ungeklärt."
    (unverifiedMotion.findings ++ ((unverifiedMotion.standard.forDecision paymentDecision).map (·.findings)).getD []),
  row "INVESTMENT-MONEY-LEFT-IDLE" "Geld, das nicht für Ausgaben gebraucht wird, liegt auf dem Girokonto und wird dort nicht angelegt." idleMoney.findings,
  row "ORDINARY-INVESTMENT-ACCOUNT" "Anlagegeld ist rechtswirksam auf einem geeigneten Anlagekonto der betreuten Person bei einem Kreditinstitut angelegt." ordinaryInvestment.findings,
  row "OTHER-LAWFUL-INVESTMENT" "Eine andere Anlegung ist im konkreten Fall rechtswirksam festgestellt. Sie benutzt kein Anlagekonto nach § 1841 Absatz 2." alternativeInvestment.findings,
  row "NONSTANDARD-INVESTMENT-ACCOUNT" "Die Anlegung ist rechtswirksam festgestellt. Das dafür tatsächlich verwendete Konto ist nicht zur verzinslichen Anlage geeignet." nonstandardAccountInvestment.findings,
  row "ACCOUNT-WITH-BOTH-QUALIFICATIONS" "Dasselbe Konto wird ausdrücklich sowohl als Girokonto als auch als zur verzinslichen Anlage geeignetes Konto eingeordnet. Die Anlage gerade dieses Geldbestands ist festgestellt." dualPurposeAccount.findings,
  row "PROTECTION-INSUFFICIENT-FOR-THIS-DEPOSIT" "Das Institut gehört einer Sicherungseinrichtung an. Diese reicht für die konkrete Einlage nicht aus." inadequateSecurity.findings,
  row "PROTECTION-BELONGS-TO-OTHER-DEPOSIT" "Einlagensicherung ist ausschließlich für einen anderen Geldbestand belegt." securityForOtherMoney.findings,
  row "DEPOSIT-PROTECTION-OPEN" "Angehörigkeit ist belegt. Die konkrete Deckung für diese Einlage ist noch nicht ermittelt." unclearSecurity.findings,
  row "INDIVIDUAL-DEPOT-CUSTODY" "Eine Aktie befindet sich fortdauernd seit t15 in Einzelverwahrung bei einem Kreditinstitut. Die Betreuung wurde bei t25 wirksam." singleSecurity.findings,
  row "COLLECTIVE-DEPOT-CUSTODY" "Das dem Betreuten gehörende depotfähige Wertpapier wird bei einem Kreditinstitut in Sammelverwahrung gehalten." pooledSecurity.findings,
  row "DEPOT-CUSTODY-IS-NEEDED-BUT-ABSENT" "Eine Aktie benötigt nach rechtlicher Feststellung Depotverwahrung und wird gleichwohl privat aufbewahrt." heldPrivately.findings,
  row "OTHER-SECURITY-IN-BANK-SAFE" "Die Namensschuldverschreibung wurde nicht auf den Namen einer Wertpapiersammelbank ausgestellt und wird im Bank-Schließfach hinterlegt." otherSecurity.findings,
  row "SAFE-RECORD-FOR-WRONG-SECURITY" "Der Hinterlegungsbeleg weist ein anderes als das konkret geprüfte Wertpapier aus." securityOfWrongAsset.findings,
  row "DEPOT-RECORD-NOT-YET-VERIFIED" "Die Aktie benötigt Depotverwahrung. Der angegebene Verwahrvorgang ist noch nicht bestätigt." unverifiedCustody.findings,
  row "CUSTODY-NEED-UNKNOWN" "Die Aktie ist depotfähig. Ob die Verwahrung zum Schutz des Vermögens geboten ist, bleibt offen." noVerifiableNeed.findings,
  row "DEPOT-CUSTODY-NOT-NEEDED" "Die Depotverwahrung ist für dieses depotfähige Wertpapier nach rechtlicher Würdigung nicht zur Sicherung des Vermögens geboten." exemptDepot.findings,
  row "BANK-SAFE-CUSTODY-NOT-NEEDED" "Bei diesem nicht depotfähigen Wertpapier ist die Schließfachhinterlegung nach rechtlicher Würdigung nicht zur Sicherung des Vermögens geboten." exemptSafe.findings,
  row "PAPER-MONEY-IS-NOT-A-DEPOT-SECURITY" "Der vorgelegte Gegenstand ist eine Banknote. Die beiden Wertpapierverwahrungspflichten greifen dafür nicht." paperMoney.findings,
  row "FUNGIBLE-ELECTRONIC-SECURITY" "Es handelt sich um ein rechtlich als vertretbar eingeordnetes elektronisch begebenes Wertpapier." electronicSecurity.findings,
  row "ELECTRONIC-SECURITY-FUNGIBILITY-OPEN" "Elektronisch begebenes Wertpapier ist belegt. Die rechtliche Vertretbarkeit wurde noch nicht eingeordnet." unclassifiedElectronic.findings,
  row "QUALIFIED-STANDARD-IN-SECTION-1838" "Die Girobereithaltung ist für denselben Geldbestand, dieselbe Angelegenheit und Zeit bestätigt. Der konkrete Befund geht bei abgeschlossen erfolgloser Wunscherhebung in die Vermutungsprüfung nach § 1838 ein."
    (usingChecking.findings ++ ((usingChecking.disposalStandard.forDecision (decision reserveMoney .disposalFunds)).map (·.findings)).getD [])]

end Examples

def package : Package := ⟨"adult-care-liquidity-and-custody", "Verwaltung von Geld und Wertpapieren nach §§ 1839–1843 BGB", Examples.cases⟩

end GermanLegalLean.BGB.AdultCareLiquidityAndCustody
