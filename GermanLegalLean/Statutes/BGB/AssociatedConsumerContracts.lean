import GermanLegalLean.Statutes.BGB.LinkedConsumerLoanWithdrawal
import GermanLegalLean.Statutes.BGB.HolidayWithdrawalConsequences

namespace GermanLegalLean.BGB.AssociatedConsumerContracts

open LinkedConsumerLoanContracts (Exercise LinkReview)
open LinkedConsumerLoanWithdrawal (LinkedDigitalCompensation RegimeReview RestitutionTarget)
open HolidayWithdrawalConsequences (ExpenseBasis RemunerationKind)
open PerformanceBreach (Occurrence)
open WorkContracts (fact gap)
open Obligations (Datum)

abbrev releaseSource := "bgb.360.1.1.release-associated-declaration-without-linked-contract"
abbrev returnSource := "bgb.360.1.2.corresponding-specified-restitution-rules"
abbrev holidaySource := "bgb.360.1.3.no-holiday-associated-costs-and-specified-restitution"
abbrev relationSource := "bgb.360.2.1.related-service-by-business-or-agreed-third-party"
abbrev exclusiveLoanSource := "bgb.360.2.2.exclusive-purpose-loan-with-precisely-designated-performance"

structure Pair where
  origin : ConsumerWithdrawalBasics.Context
  companion : ConsumerWithdrawalBasics.Context
  legallyApplicableVersion : Evidence := .unknown
  deriving Repr

def Pair.scope (p : Pair) (source : String) : Guard := .all [
  p.origin.namedDeclaration,p.origin.contractFacts.closed,
  p.companion.contractFacts.base,p.companion.contractFacts.consumer,p.companion.contractFacts.closed,
  .check "Beide Geschäfte betreffen denselben Verbraucher, zwei verschiedene Verträge und denselben Bewertungszeitpunkt"
    (p.origin.contract.customer == p.companion.contract.customer && p.origin.asOf == p.companion.asOf &&
      p.origin.contract.id != p.companion.contract.id && !p.companion.originalDeclaration.name.isEmpty),
  p.companion.originalDeclaration.observed p.companion.asOf "Ursprüngliche Verbrauchererklärung zum zweiten Geschäft" [source],
  fact source "Verbrauchererklärung zum genau bezeichneten zweiten Geschäft ist diesem Vertrag zugeordnet"
    p.companion.originalDeclarationForThisContract,
  if p.companion.originalDeclaration.established == .yes && p.companion.contract.concluded == .yes &&
      p.companion.contract.atTime < p.companion.originalDeclaration.atTime then
    fact source "Die zum zweiten Vertrag gehörende Erklärung und sein Abschluss sind widersprüchlich datiert" .disputed
  else .top,
  fact source "Die aktuelle Fassung der verknüpften Vorschriften gilt für dieses Vertragsverhältnis"
    p.legallyApplicableVersion]

private def sameContract (a b : ConsumerWithdrawalBasics.Context) : Bool :=
  a.contract.id == b.contract.id && a.contract.customer == b.contract.customer &&
    a.contract.business == b.contract.business && a.contract.atTime == b.contract.atTime && a.asOf == b.asOf

private def consistentConclusion (a b : ConsumerWithdrawalBasics.Context) : Bool :=
  let before := a.contract.concluded
  let current := b.contract.concluded
  !(before == .disputed || current == .disputed ||
    (before == .yes && current == .no) || (before == .no && current == .yes))

structure RelationshipCheck where
  origin : String
  companion : String
  consumer : String
  assessedAt : Tick
  legalBasis : String
  requirementsOf358Present : Evidence := .unknown
  deriving Repr

inductive LinkedAssessment where
  | bySection358 (review : LinkReview)
  | separatelyAssessed (review : RelationshipCheck)
  | unknown | disputed
  deriving Repr

def LinkedAssessment.excluded (a : LinkedAssessment) (p : Pair) (exclusive : Guard) : Guard := match a with
  | .bySection358 f =>
    let (origin,companion) := if sameContract f.pair.supply p.origin then (f.pair.supply,f.pair.loan)
      else (f.pair.loan,f.pair.supply)
    if !sameContract origin p.origin || !sameContract companion p.companion then
      gap releaseSource "Beurteilung eines möglichen verbundenen Vertrags betrifft dieselben beiden Geschäfte"
    else if !consistentConclusion origin p.origin || !consistentConclusion companion p.companion then
      fact releaseSource "Akten zum verbundenen und zum zusammenhängenden Vertrag widersprechen sich beim Vertragsschluss" .disputed
    else if f.pair.loan.contract.id == p.companion.contract.id && f.pair.financedInWholeOrInPart == .no && exclusive.established then
      fact releaseSource "Dasselbe Darlehen soll den Ausgangsvertrag ausschließlich finanzieren und zugleich überhaupt nicht finanzieren" .disputed
    else if !(f.pair.scope releaseSource).established then
      gap releaseSource "Für den Vergleich nach § 358 sind die beiden konkreten Verträge und ihre Zuordnung festgestellt"
    else .all [f.withLoan releaseSource (·.loan.context.modernDate),.deny f.linked]
  | .separatelyAssessed a =>
    if a.origin == p.origin.contract.id && a.companion == p.companion.contract.id &&
       a.consumer == p.origin.contract.customer && a.assessedAt == p.origin.asOf && !a.legalBasis.isEmpty then
      .deny (fact releaseSource ("Voraussetzungen eines verbundenen Vertrags sind gesondert beurteilt nach " ++ a.legalBasis)
        a.requirementsOf358Present)
    else gap releaseSource "Externe Prüfung der Voraussetzungen des § 358 ist demselben Vertragsverhältnis zugeordnet"
  | .unknown => gap releaseSource "Ob § 358 für diese konkreten Geschäfte eingreift, bleibt zu klären"
  | .disputed => fact releaseSource "Vorliegen der Voraussetzungen eines verbundenen Vertrags ist streitig" .disputed

structure ProviderAgreement where
  origin : String
  companion : String
  originalBusiness : String
  thirdProvider : String
  agreedPerformance : String
  agreement : Occurrence
  establishesDeliveryByThisThirdParty : Evidence := .unknown
  agreementEstablishedAtWithdrawalIfSharedTime : Evidence := .unknown
  deriving Repr

def ProviderAgreement.applies (a : ProviderAgreement) (p : Pair) (performance : String) : Guard := .all [
  .check "Vereinbarung ordnet genau dem anderen Vertragspartner die bezeichnete Zusatzleistung zu"
    (a.origin == p.origin.contract.id && a.companion == p.companion.contract.id &&
      a.originalBusiness == p.origin.contract.business && a.thirdProvider == p.companion.contract.business &&
      a.originalBusiness != a.thirdProvider && a.agreedPerformance == performance &&
      !performance.isEmpty && !a.agreement.name.isEmpty),
  a.agreement.observed p.origin.asOf "Vereinbarung über die Leistung mit dem konkret bezeichneten Dritten" [relationSource],
  fact relationSource "Gerade diese zugeordnete Leistung des Dritten beruht auf seiner Vereinbarung mit dem Ausgangsunternehmer"
    a.establishesDeliveryByThisThirdParty]

inductive ProviderBasis where
  | primaryBusiness (provider : String) (providesThisPerformance : Evidence)
  | thirdParty (agreement : ProviderAgreement)
  | unknown | disputed
  deriving Repr

def ProviderBasis.applies (b : ProviderBasis) (p : Pair) (performance : String) : Guard := match b with
  | .primaryBusiness provider supplies => .all [
    .check "Leistender ist derselbe Unternehmer wie beim Ausgangsgeschäft"
      (provider == p.origin.contract.business && provider == p.companion.contract.business && !performance.isEmpty),
    fact relationSource "Der Unternehmer erbringt gerade die zugeordnete Leistung des zweiten Vertrags" supplies]
  | .thirdParty a => a.applies p performance
  | .unknown => gap relationSource "Leistender Unternehmer oder aus seiner Vereinbarung verpflichteter Dritter ist zu bestimmen"
  | .disputed => fact relationSource "Leistender Unternehmer oder Drittvereinbarung ist streitig" .disputed

structure PerformanceRelation where
  origin : String
  companion : String
  performance : String
  refersToOrigin : Evidence := .unknown
  concernsThisPerformance : Evidence := .unknown
  provider : ProviderBasis := .unknown
  deriving Repr

def PerformanceRelation.applies (r : PerformanceRelation) (p : Pair) : Guard := .all [
  .check "Bezug und Leistung sind genau dem ersten und dem zweiten Vertrag zugeordnet"
    (r.origin == p.origin.contract.id && r.companion == p.companion.contract.id && !r.performance.isEmpty),
  fact relationSource "Der zweite Vertrag weist einen konkreten Bezug zum Ausgangsvertrag auf" r.refersToOrigin,
  fact relationSource "Der zweite Vertrag betrifft genau diese dem Verbraucher zu erbringende Leistung" r.concernsThisPerformance,
  r.provider.applies p r.performance]

structure ExclusiveCredit where
  origin : String
  loan : String
  lender : String
  borrower : String
  providerOfFinancedPerformance : String
  actualPerformance : String
  specificallyDescribedInLoan : Datum String := .unknown
  loanExtendedByEnterpriseToConsumer : Evidence := .unknown
  exclusivelyFundsOrigin : Evidence := .unknown
  descriptionLegallyPrecise : Evidence := .unknown
  deriving Repr

def ExclusiveCredit.applies (c : ExclusiveCredit) (p : Pair) : Guard := .all [
  .check "Darlehen, Unternehmer, Verbraucher und Leistung des Ausgangsvertrags sind konkret zugeordnet"
    (c.origin == p.origin.contract.id && c.loan == p.companion.contract.id &&
      c.lender == p.companion.contract.business && c.borrower == p.origin.contract.customer &&
      c.providerOfFinancedPerformance == p.origin.contract.business && !c.actualPerformance.isEmpty),
  p.companion.contractFacts.roles,
  fact exclusiveLoanSource "Es handelt sich um das bezeichnete Darlehen eines Unternehmers an diesen Verbraucher"
    c.loanExtendedByEnterpriseToConsumer,
  fact exclusiveLoanSource "Das Darlehen dient ausschließlich der Finanzierung des konkret widerrufenen Vertrags"
    c.exclusivelyFundsOrigin,
  fact exclusiveLoanSource "Die Umschreibung im Darlehensvertrag bezeichnet die Ausgangsleistung mit der rechtlich nötigen Genauigkeit"
    c.descriptionLegallyPrecise,
  c.specificallyDescribedInLoan.checked "Die Darlehensurkunde bezeichnet die im Ausgangsvertrag erbrachte Leistung genau"
    [exclusiveLoanSource] (fun performance => .check "Im Darlehen angegebene und konkret finanzierte Leistung stimmen überein"
      (performance == c.actualPerformance))]

structure Review where
  pair : Pair
  exercise : Exercise
  linked : LinkedAssessment := .unknown
  relation : ConsumerLoanScope.Assessment PerformanceRelation := .unknown
  credit : ConsumerLoanScope.Assessment ExclusiveCredit := .unknown
  deriving Repr

def Review.ordinary (r : Review) : Guard := .all [r.pair.scope relationSource,
  r.relation.guard relationSource "Sachbezug und Erbringung der konkreten Zusatzleistung sind ermittelt" (·.applies r.pair)]

def Review.exclusiveLoan (r : Review) : Guard := .all [r.pair.scope exclusiveLoanSource,
  r.credit.guard exclusiveLoanSource "Genau bezeichneter ausschließlicher Darlehenszweck" (·.applies r.pair)]

def Review.associated (r : Review) : Guard := .any [r.ordinary,r.exclusiveLoan]

def Review.received (r : Review) : Guard × Option Tick := r.exercise.notice.received r.pair.origin

def Review.associatedByWithdrawal (r : Review) : Guard :=
  let (access,timing) := r.received
  .all [access,match timing with
    | none => gap releaseSource "Zeitpunkt des wirksamen Ausgangswiderrufs für den Zusammenhang"
    | some time =>
      let cutoff := {r with pair.origin.asOf := time,pair.companion.asOf := time}
      let agreementOrder := match r.relation with
        | .recorded relation => match relation.provider with
          | .thirdParty associated =>
            if associated.agreement.atTime == time then
              fact relationSource "Die Drittvereinbarung bestand bei Wirksamwerden des Widerrufs innerhalb derselben Zeitmarke"
                associated.agreementEstablishedAtWithdrawalIfSharedTime
            else .top
          | _ => .top
        | _ => .top
      .any [.all [cutoff.ordinary,agreementOrder],cutoff.exclusiveLoan]]

def Review.companionAlreadyDeclared (r : Review) : Guard :=
  let declaration := r.pair.companion.originalDeclaration
  let (access,stamp) := r.received
  .all [access,match stamp with
    | none => gap releaseSource "Zeitpunkt des wirksamen Widerrufs des Ausgangsvertrags"
    | some time =>
      if declaration.atTime == time then
        match r.exercise.counterpartOrder with
        | some entry =>
          if entry.withdrawnNotice == r.exercise.notice.made.name && entry.otherDeclaration == declaration.name then
            fact releaseSource "Die zweite Verbrauchererklärung lag bei wirksamem Widerruf dieser Ausgangserklärung schon vor"
              entry.precededEffectWithinSharedMark
          else gap releaseSource "Beleg zur Reihenfolge bezeichnet dieselben beiden Erklärungen"
        | none => gap releaseSource "Reihenfolge der Erklärungen ist innerhalb derselben Zeitmarke zu beurteilen"
      else .check "Die zweite Verbrauchererklärung lag vor dem wirksamen Widerruf vor" (declaration.atTime < time)]

def Review.releases (r : Review) : Guard := .all [r.associatedByWithdrawal,r.linked.excluded r.pair r.exclusiveLoan,
  r.exercise.effective r.pair.origin,r.companionAlreadyDeclared]

def Review.corresponds (r : Review) (rules : RegimeReview) (target : RestitutionTarget) : Guard := .all [r.releases,
  .check "Rückgewährakte betrifft genau den zusammenhängenden Vertrag" (rules.contract == r.pair.companion.contract.id),
  if target == .general355 then .top else .all [
    fact returnSource "Die Art des zusammenhängenden Vertrags ist für die Zielvorschrift rechtlich bestimmt"
      rules.legalClassificationConfirmed,
    rules.regime.corresponds target]]

def Review.digitalCompensation (r : Review) (file : LinkedDigitalCompensation) : Guard := .all [
  r.releases,file.owedFor r.pair.companion r.received returnSource]

inductive HolidayFamily where
  | partTimeHousing | longTermHoliday | other | unknown | disputed
  deriving Repr

structure HolidayReview where
  origin : String
  family : HolidayFamily
  legallyClassified : Evidence := .unknown
  deriving Repr

def HolidayReview.noCosts (h : HolidayReview) (r : Review) : Guard := .all [r.releases,
  .check "Die Ferienbetrachtung betrifft den tatsächlich widerrufenen Ausgangsvertrag" (h.origin == r.pair.origin.contract.id),
  fact holidaySource "Die Vertragsart des widerrufenen Ausgangsvertrags ist rechtlich eingeordnet" h.legallyClassified,
  match h.family with
  | .partTimeHousing | .longTermHoliday => .top
  | .other => .bottom
  | .unknown => gap holidaySource "Qualifikation als Teilzeit-Wohnrechtevertrag oder langfristiges Urlaubsprodukt"
  | .disputed => fact holidaySource "Vertragsart des widerrufenen Ferienvertrags ist streitig" .disputed]

structure Expense where
  companion : String
  consumer : String
  incurred : Occurrence
  basis : ExpenseBasis
  pertainsToThisAgreement : Evidence := .unknown
  paidByConsumer : Evidence := .unknown
  paymentCents : Datum Nat := .unknown
  deriving Repr

def Expense.refund (x : Expense) (h : HolidayReview) (r : Review) : Guard × Option Nat :=
  let checked := Guard.all [h.noCosts r,
    .check "Kosten sind genau diesem zusammenhängenden Geschäft und Verbraucher zugeordnet"
      (x.companion == r.pair.companion.contract.id && x.consumer == r.pair.companion.contract.customer &&
        !x.incurred.name.isEmpty),
    x.incurred.observed r.pair.companion.asOf "Konkrete Kostenposition" [holidaySource],
    x.basis.covered holidaySource,
    fact holidaySource "Die konkrete Kostenposition fällt dem zusammenhängenden Vertrag zu" x.pertainsToThisAgreement,
    fact holidaySource "Der Verbraucher hat diese Kosten tatsächlich bezahlt" x.paidByConsumer,
    x.paymentCents.checked "Nachgewiesener Zahlbetrag in Cent" [holidaySource]
      (fun cents => .check "Für die bezeichnete Position ist ein positiver Betrag bezahlt" (0 < cents))]
  (checked,if checked.established then x.paymentCents.value? else none)

structure PaymentPosition where
  companion : String
  kind : RemunerationKind
  performance : Occurrence
  remunerationForThisService : Evidence := .unknown
  deriving Repr

def PaymentPosition.excluded (v : PaymentPosition) (h : HolidayReview) (r : Review) : Guard := .all [h.noCosts r,
  .check "Die beanspruchte Vergütung betrifft den zusammenhängenden Vertrag und einen bestimmten Leistungsvorgang"
    (v.companion == r.pair.companion.contract.id && !v.performance.name.isEmpty),
  v.performance.observed r.pair.companion.asOf "Vorgang der geltend gemachten Vergütung" [holidaySource],
  fact holidaySource "Die Zahlung wird als Vergütung für genau diese erbrachte Leistung oder Nutzungsüberlassung beansprucht"
    v.remunerationForThisService,
  match v.kind with
  | .service | .lodging => .top
  | .outside => .bottom
  | .unknown => gap holidaySource "Einordnung der Vergütung als Dienst oder Gebrauchsüberlassung"
  | .disputed => fact holidaySource "Art der Vergütung ist streitig" .disputed]

end GermanLegalLean.BGB.AssociatedConsumerContracts
