import GermanLegalLean.Statutes.BGB.ModernisationHardship
import GermanLegalLean.Statutes.BGB.ResidentialRentAgreements

namespace GermanLegalLean.BGB.ModernisationRentIncrease

open AvoidanceGrounds (Moment Observation)
open Deadlines (Date dateText)
open LeaseObligationsAndRentReduction (LeaseContext LeaseRef ProjectRef)
open MaintenanceAndModernisation (Modernisation ModernisationKind)
open ModernisationHardship (Dossier GroundRef HardshipClaim)
open Obligations (Datum)
open ResidentialRentAgreements (Scope ProtectedRentClause)
open Std.Internal (Rat mkRat)

abbrev eligibleSource := "bgb.559.1.1.completed-eligible-modernisation"
abbrev rateSource := "bgb.559.1.1.eight-percent-of-eligible-apartment-costs"
abbrev fibreSource := "bgb.559.1.2.fibre-choice-and-no-provision-levy"
abbrev maintenanceSource := "bgb.559.2.1.necessary-maintenance-costs-excluded"
abbrev estimateSource := "bgb.559.2.1.estimate-necessary-maintenance-if-required"
abbrev wearSource := "bgb.559.2.2.account-for-wear-in-modernising-renewal"
abbrev allocationSource := "bgb.559.3.1.reasonable-allocation-among-apartments"
abbrev generalCapSource := "bgb.559.3a.1.three-euros-per-square-metre-over-six-years"
abbrev lowRentSource := "bgb.559.3a.2.two-euros-below-seven-euros-per-square-metre"
abbrev heatingCapSource := "bgb.559.3a.3.additional-heating-cap-of-fifty-cents"
abbrev hardshipSource := "bgb.559.4.1.exclusion-for-unjustifiable-financial-hardship"
abbrev usualSource := "bgb.559.4.2.1.no-balance-for-merely-usual-condition"
abbrev externalSource := "bgb.559.4.2.2.no-balance-if-landlord-not-responsible"
abbrev externalHeatingSource := "bgb.559.4.2.2.heating-qualification-preserves-balancing"
abbrev hardshipTimeSource := "bgb.559.5.1.procedural-requirements-for-hardship"
abbrev hardshipVarianceSource := "bgb.559.5.2.over-ten-percent-removes-hardship-exclusion-period"
abbrev protectedSource := "bgb.559.6.1.adverse-agreement-ineffective"

abbrev coveredCostSource := "bgb.559a.1.1.exclude-costs-covered-by-tenant-third-party-or-public-grant"
abbrev interestReductionSource := "bgb.559a.2.1.deduct-annual-interest-benefit"
abbrev originalLoanSource := "bgb.559a.2.2.compare-interest-rates-on-original-principal"
abbrev marketRateSource := "bgb.559a.2.3.first-ranking-mortgage-rate-at-completion"
abbrev runningSupportSource := "bgb.559a.2.4.deduct-annual-grant-or-loan-for-running-costs"
abbrev equivalentLoanSource := "bgb.559a.3.1.equivalent-tenant-loan-prepayment-or-third-party-contribution"
abbrev publicInstitutionSource := "bgb.559a.3.2.federal-or-state-financing-institution-is-public-budget"
abbrev sharedFundingSource := "bgb.559a.4.1.allocate-unassigned-funding-by-apartment-costs"
abbrev protectedFundingSource := "bgb.559a.5.1.adverse-agreement-ineffective"

def fact (source label : String) (value : Evidence) : Guard := .fact label value [source]
def gap (source label : String) : Guard := fact source label .unknown

def finding (id : String) (sources : List String) (subject outcome : String) (guard : Guard)
    (atTime : Option Tick := none) : Branch String :=
  ⟨id,sources,subject,outcome,guard,if guard.established then atTime else none⟩

def cents (amount : Nat) : Rat := mkRat (Int.ofNat amount) 1

def sameMoment (a b : Moment) : Bool := a.noLaterThan b && b.noLaterThan a

def before (a b : Date) : Bool := (compare a b).isLT

def noLater (a b : Date) : Bool := (compare a b).isLE

structure FibreTerms where
  project : ProjectRef
  freeChoiceOfPublicTelecomProvider : Evidence := .unknown
  leviedProvisionFeeUnder72TKGNowOrBefore : Evidence := .unknown
  deriving Repr

def FibreTerms.permits (f : FibreTerms) (project : ProjectRef) : Guard :=
  if f.project != project then gap fibreSource "Freie Anbieterwahl und Bereitstellungsentgelt für genau diesen Anschluss"
  else .all [fact fibreSource "Mieter kann den Anbieter öffentlich zugänglicher Dienste über diesen Anschluss frei wählen"
      f.freeChoiceOfPublicTelecomProvider,
    .deny (fact fibreSource "Der Vermieter legt oder legte das Bereitstellungsentgelt nach § 72 TKG als Betriebskosten um"
      f.leviedProvisionFeeUnder72TKGNowOrBefore)]

structure Works where
  measure : Modernisation
  completion : Observation
  performedByLandlordForThisDwelling : Evidence := .unknown
  ordinaryRouteAvailableForThisRent : Evidence := .unknown
  inThisBuildingForCommissioningHeating : Evidence := .unknown
  fibreTerms : Option FibreTerms := none
  deriving Repr

def Works.project (w : Works) : ProjectRef := w.measure.ref.project

def Works.completed (w : Works) (s : Scope) : Guard := .all [s.rentRules eligibleSource,
  w.measure.base s.lease,
  w.completion.seen s.atTime "Diese Modernisierung ist tatsächlich beendet" [eligibleSource],
  s.during w.completion eligibleSource,
  fact eligibleSource "Der Vermieter hat die Arbeiten für die bezeichnete Wohnung durchgeführt" w.performedByLandlordForThisDwelling,
  match w.completion.when?.bind Moment.tick? with
  | some time => .check "Abschluss der Maßnahme liegt seit dem rechtlichen Bezugspunkt" (w.measure.ref.assessedAt ≤ time)
  | none => gap eligibleSource "Maßgeblicher Abschluss dieses Vorhabens für die konkrete Wohnung"]

def Works.fibreRoute (w : Works) (s : Scope) : Guard := .all [w.measure.category s.lease .fibre,
  match w.fibreTerms with
  | some terms => terms.permits w.project
  | none => gap fibreSource "Anbieterwahl und nachvollzogene Umlage eines Bereitstellungsentgelts"]

def Works.permits (w : Works) (s : Scope) : Guard := .all [w.completed s,
  fact eligibleSource "Der gesetzliche Modernisierungsweg steht für diese konkrete Miete materiell offen"
    w.ordinaryRouteAvailableForThisRent,
  .any ([.finalEnergy,.water,.utility,.housingConditions,.outsideCause].map (w.measure.category s.lease) ++ [w.fibreRoute s])]

def Works.heating (w : Works) (s : Scope) : Guard := .all [
  fact heatingCapSource "Einbau oder Aufstellung einer Heizungsanlage in diesem Gebäude zur Inbetriebnahme"
    w.inThisBuildingForCommissioningHeating,
  .any [w.measure.category s.lease .finalEnergy,w.measure.category s.lease .heating]]

inductive MaintenanceAmount where
  | determined (necessaryCents : Nat) (legallyDetermined : Evidence) (wearAccountedFor : Evidence)
  | estimated (necessaryCents : Nat) (estimateNeeded : Evidence) (adequatelyEstimated : Evidence) (wearAccountedFor : Evidence)
  | unknown | disputed
  deriving Repr

def MaintenanceAmount.amount? : MaintenanceAmount → Option Nat
  | .determined n .. | .estimated n .. => some n
  | _ => none

def MaintenanceAmount.wear : MaintenanceAmount → Guard
  | .determined _ _ accounted | .estimated _ _ _ accounted =>
      fact wearSource "Abnutzungsgrad bei modernisierender Erneuerung ist angemessen bewertet" accounted
  | .unknown => gap wearSource "Erfasste Bauteile und ihr rechtlich berücksichtigter Abnutzungsgrad"
  | .disputed => fact wearSource "Angemessene Berücksichtigung der Abnutzung ist streitig" .disputed

def MaintenanceAmount.proven (entry : MaintenanceAmount) : Guard :=
  let amount := match entry with
    | .determined _ verified _ =>
      fact maintenanceSource "Erforderliche Erhaltungskosten sind für diese Wohnung ermittelt" verified
    | .estimated n needed checked _ => .all [
      fact estimateSource "Erhaltungsanteil muss bei den zugeordneten Kosten geschätzt werden" needed,
      fact estimateSource s!"Die notwendige Erhaltung ist mit {n} Cent angemessen geschätzt" checked]
    | .unknown => gap maintenanceSource "Abzuziehender Teil der notwendigen Erhaltungskosten"
    | .disputed => fact maintenanceSource "Höhe der notwendigen Erhaltungskosten ist streitig" .disputed
  .all [amount,entry.wear]

structure ApartmentCosts where
  dwelling : String
  spentShareCents : Nat
  maintenance : MaintenanceAmount
  deriving Repr

structure CostLedger where
  project : ProjectRef
  totalActuallySpentCents : Datum Nat := .unknown
  expensesIncurredForThisMeasure : Evidence := .unknown
  shares : List ApartmentCosts := []
  coversAllAffectedApartments : Evidence := .unknown
  allocationReasonableForTheseApartments : Evidence := .unknown
  deriving Repr

def CostLedger.share? (c : CostLedger) : Option ApartmentCosts :=
  c.shares.find? (·.dwelling == c.project.lease.thing)

def CostLedger.assigned (c : CostLedger) (w : Works) : Guard :=
  if c.project != w.project then gap allocationSource "Auslagen und Wohnungsanteile gehören zu genau dieser Maßnahme"
  else .all [fact maintenanceSource "Die bezeichneten Aufwendungen sind für diese Modernisierung entstanden"
      c.expensesIncurredForThisMeasure,
    fact allocationSource "Alle von der Maßnahme erfassten Wohnungen und ihre Anteile sind vollständig erfasst"
      c.coversAllAffectedApartments,
    fact allocationSource "Die Anteile sind nach rechtlicher Prüfung den Wohnungen angemessen zugerechnet"
      c.allocationReasonableForTheseApartments,
    c.totalActuallySpentCents.checked "Insgesamt für die Maßnahme aufgewandte Kosten" [allocationSource] fun total =>
      let ids := c.shares.map (·.dwelling)
      .all [.check "Jede der erfassten Wohnungen einschließlich der geprüften Wohnung hat genau einen Anteil"
          (ids.contains c.project.lease.thing && ids.all (!·.isEmpty) && ids.eraseDups.length == ids.length),
        .check "Die zugeordneten Wohnungsbeträge ergeben die gesamten nachgewiesenen Kosten"
          ((c.shares.map (·.spentShareCents)).sum == total)]]

def CostLedger.apartmentBase (c : CostLedger) (w : Works) : Option Nat := do
  let share ← c.share?
  let maintenance ← share.maintenance.amount?
  if (c.assigned w).established && share.maintenance.proven.established && maintenance ≤ share.spentShareCents
    then some (share.spentShareCents - maintenance) else none

inductive LoanOrigin where
  | publicBudget | federalFinancialInstitution | stateFinancialInstitution | tenantLoan | prepaidRent | thirdForTenant
  deriving Repr

def LoanOrigin.sources : LoanOrigin → List String
  | .publicBudget => []
  | .federalFinancialInstitution | .stateFinancialInstitution => [publicInstitutionSource]
  | .tenantLoan | .prepaidRent | .thirdForTenant => [equivalentLoanSource]

def LoanOrigin.verified (origin : LoanOrigin) (legal : Evidence) (source : String) : Guard :=
  .fact "Die Finanzierung stammt rechtlich aus der bezeichneten Quelle oder steht ihr gleich" legal (source :: origin.sources)

inductive FundingAllocation where
  | forApartment (apartment : String) (assignedToThisUnit : Evidence)
  | forBuilding (notAttributableToIndividualApartments : Evidence)
  deriving Repr

def FundingAllocation.part (allocation : FundingAllocation) (costs : CostLedger) (amount : Rat) : Option Rat :=
  match allocation with
  | .forApartment apartment .yes => if apartment == costs.project.lease.thing then some amount else none
  | .forBuilding .yes => do
    let total ← costs.totalActuallySpentCents.value?
    let share ← costs.share?
    if total == 0 then none else some ((amount * cents share.spentShareCents) / cents total)
  | _ => none

inductive CostPaymentKind where
  | tenant | thirdForTenant | grantFromPublicBudget
  | grantFromFederalFinancialInstitution | grantFromStateFinancialInstitution
  deriving Repr

def CostPaymentKind.sources : CostPaymentKind → List String
  | .grantFromFederalFinancialInstitution | .grantFromStateFinancialInstitution => [publicInstitutionSource]
  | _ => []

structure ReducedInterest where
  origin : LoanOrigin
  originalPrincipalCents : Nat
  preferentialBasisPoints : Nat
  firstMortgageMarketBasisPoints : Nat
  marketDeterminedAt : Moment
  fundingLegallyQualifies : Evidence := .unknown
  principalAndPreferentialRateLegallyDetermined : Evidence := .unknown
  referenceRateForFirstRankMortgages : Evidence := .unknown
  deriving Repr

def ReducedInterest.annualDeduction (r : ReducedInterest) : Rat :=
  mkRat (Int.ofNat (r.originalPrincipalCents * (r.firstMortgageMarketBasisPoints - r.preferentialBasisPoints))) 10000

def ReducedInterest.established (r : ReducedInterest) (w : Works) : Guard := .all [
  r.origin.verified r.fundingLegallyQualifies interestReductionSource,
  fact originalLoanSource "Ursprungsbetrag und ermäßigter Zinssatz des konkreten Darlehens sind festgestellt"
    r.principalAndPreferentialRateLegallyDetermined,
  .check "Auf den Ursprungsbetrag wird ein kleinerer oder ein Nullzins angewendet"
    (0 < r.originalPrincipalCents && r.preferentialBasisPoints < r.firstMortgageMarketBasisPoints),
  fact marketRateSource "Der Marktzinssatz betrifft erstrangige Hypotheken" r.referenceRateForFirstRankMortgages,
  match w.completion.when? with
  | some endAt => .check "Marktzinssatz gilt zum belegten Abschluss dieser Modernisierung" (sameMoment endAt r.marketDeterminedAt)
  | none => gap marketRateSource "Maßgeblicher Zeitpunkt der Beendigung dieses Vorhabens"]

inductive FundingKind where
  | coversCost (source : CostPaymentKind) (cents : Nat) (qualifies : Evidence)
  | subsidisedInterest (loan : ReducedInterest)
  | runningAmount (origin : LoanOrigin) (annualCents : Nat) (legallyGrantedForRunningCosts : Evidence)
  deriving Repr

def FundingKind.source : FundingKind → String
  | .coversCost .. => coveredCostSource
  | .subsidisedInterest _ => interestReductionSource
  | .runningAmount .. => runningSupportSource

def FundingKind.evidence (k : FundingKind) (w : Works) : Guard :=
  match k with
  | .coversCost payment amount supported => Guard.fact s!"Diese Kostenposition von {amount} Cent wurde rechtlich wirksam von der bezeichneten Seite getragen"
      supported (coveredCostSource :: payment.sources)
  | .subsidisedInterest loan => loan.established w
  | .runningAmount origin _ supported => origin.verified supported runningSupportSource

def FundingKind.value (k : FundingKind) (w : Works) : Option Rat :=
  if !(k.evidence w).established then none else some (match k with
    | .coversCost _ amount _ | .runningAmount _ amount _ => cents amount
    | .subsidisedInterest loan => loan.annualDeduction)

structure FundingPosition where
  project : ProjectRef
  id : String
  allocation : FundingAllocation
  kind : FundingKind
  deriving Repr

def FundingPosition.adjustment (f : FundingPosition) (w : Works) (costs : CostLedger) : Option (Rat × Rat) := do
  if f.project != w.project || f.id.isEmpty then none else do
    let amount ← f.kind.value w
    let portion ← f.allocation.part costs amount
    match f.kind with
    | .coversCost .. => some (portion,0)
    | _ => some (0,portion)

structure FundingLedger where
  project : ProjectRef
  components : List FundingPosition := []
  allFundingRecordedWithoutOverlap : Evidence := .unknown
  deriving Repr

def FundingLedger.adjustments (f : FundingLedger) (w : Works) (c : CostLedger) : Option (Rat × Rat) := do
  let ids := f.components.map (·.id)
  if f.project != w.project || f.allFundingRecordedWithoutOverlap != .yes || ids.eraseDups.length != ids.length ||
      !(c.assigned w).established then none else do
    let amounts ← f.components.mapM (·.adjustment w c)
    return amounts.foldl (fun (cost,annual) (moreCost,moreAnnual) => (cost + moreCost,annual + moreAnnual)) (0,0)

def annualRate (cost : Rat) : Rat := cost * mkRat 8 100

def annualRemainder (eligibleCost deductions : Rat) : Rat :=
  let net := annualRate eligibleCost - deductions
  if net < 0 then 0 else net

structure Increase where
  project : ProjectRef
  id : String
  landlord : String
  tenant : String
  rentComponent : String
  effectiveDay : Date
  monthlyCents : Datum Nat := .unknown
  legallyMeasuresThisRentIncrease : Evidence := .unknown
  deriving Repr

def Increase.bound (i : Increase) (w : Works) : Guard :=
  if i.project != w.project || i.id.isEmpty || i.landlord != i.project.lease.landlord ||
      i.tenant != i.project.lease.tenant || i.rentComponent.isEmpty then
    gap rateSource "Bezifferte Modernisierungserhöhung für dieselbe Wohnung, Maßnahme und Mietkomponente"
  else fact rateSource "Bezifferter Monatsbetrag und Beginn gehören rechtlich zu genau dieser Erhöhung"
    i.legallyMeasuresThisRentIncrease

inductive EarlierBasis where
  | comparable558 | operatingCosts560
  | counted (heatingComponent : Datum Nat)
  deriving Repr

structure EarlierIncrease where
  lease : LeaseRef
  id : String
  separateIncrease : String
  component : String
  began : Datum Date := .unknown
  monthlyCents : Datum Nat := .unknown
  basis : EarlierBasis
  legallyCountedForThisRent : Evidence := .unknown
  deriving Repr

def Increase.inSixYearWindow (i : Increase) (day : Date) : Bool :=
  before (i.effectiveDay.subYearsClip 6) day && noLater day i.effectiveDay

def EarlierIncrease.contribution (e : EarlierIncrease) (i : Increase) : Option (Nat × Nat) := do
  let day ← e.began.value?
  if !(i.inSixYearWindow day) then some (0,0)
  else if e.lease != i.project.lease || e.component != i.rentComponent || e.id.isEmpty || e.separateIncrease.isEmpty ||
      e.separateIncrease == i.id || e.legallyCountedForThisRent != .yes then none
  else match e.basis with
  | .comparable558 | .operatingCosts560 => some (0,0)
  | .counted heating => do
    let amount ← e.monthlyCents.value?
    let heating ← heating.value?
    if heating ≤ amount then some (amount,heating) else none

structure CapLedger where
  project : ProjectRef
  demand : String
  component : String
  effectiveDay : Date
  areaHundredthsOfSquareMetre : Datum Nat := .unknown
  formerMonthlyCents : Datum Nat := .unknown
  areaAndFormerRentLegallyEstablished : Evidence := .unknown
  earlier : List EarlierIncrease := []
  allRelevantIncreasesInThisWindowRecorded : Evidence := .unknown
  deriving Repr

def CapLedger.history (c : CapLedger) (i : Increase) : Option (Nat × Nat) := do
  let potential := c.earlier.filter (fun e => e.began.value?.all i.inSixYearWindow)
  let ids := potential.map (·.id)
  let increases := potential.map (·.separateIncrease)
  if c.project != i.project || c.demand != i.id || c.component != i.rentComponent || c.effectiveDay != i.effectiveDay ||
      c.allRelevantIncreasesInThisWindowRecorded != .yes || ids.eraseDups.length != ids.length ||
      increases.eraseDups.length != increases.length then none else do
    let amounts ← potential.mapM (·.contribution i)
    return amounts.foldl (fun (ordinary,heating) (moreOrdinary,moreHeating) => (ordinary + moreOrdinary,heating + moreHeating)) (0,0)

def CapLedger.areaAndRent (c : CapLedger) : Option (Nat × Nat) := do
  let area ← c.areaHundredthsOfSquareMetre.value?
  let former ← c.formerMonthlyCents.value?
  if c.areaAndFormerRentLegallyEstablished != .yes || area == 0 then none else some (area,former)

def lowRent (areaHundredths priorCents : Nat) : Bool := 100 * priorCents < 700 * areaHundredths

def CapLedger.generalRemainder (c : CapLedger) (i : Increase) : Option Rat := do
  let (area,former) ← c.areaAndRent
  let (earlier,_) ← c.history i
  let perSquareMetre := if lowRent area former then 200 else 300
  let limit := mkRat (Int.ofNat (area * perSquareMetre)) 100 - cents earlier
  return if limit < 0 then 0 else limit

def CapLedger.heatingRemainder (c : CapLedger) (i : Increase) : Option Rat := do
  let (area,_) ← c.areaAndRent
  let (_,priorHeating) ← c.history i
  let limit := mkRat (Int.ofNat (area * 50)) 100 - cents priorHeating
  return if limit < 0 then 0 else limit

def noticeDossierBound (d : Dossier) (w : Works) (s : Scope) (source : String) : Guard :=
  if d.review.measure.ref != w.measure.ref || !d.review.assessment.noLaterThan s.atTime then
    gap source "Ankündigungsakte, Wohnungsakte und tatsächliche Maßnahme sind in demselben Zeitraum verknüpft"
  else .all [d.review.inScope s.lease,
    match d.review.beginning,w.completion.when? with
    | .occurred start,some finish => .check "Der tatsächliche Beginn liegt vor oder bei Abschluss der Arbeiten" (start.noLaterThan finish)
    | .disputed,_ => fact source "Beginn der durchgeführten Maßnahme ist streitig" .disputed
    | _,_ => gap source "Tatsächlicher Beginn und Ende dieser durchgeführten Maßnahme"]

def exceedsOneTenth (actual announced : Nat) : Bool := 110 * announced < 100 * actual

def announcedVariance (i : Increase) (d : Dossier) (w : Works) (s : Scope) (source : String) : Guard := .all [
  i.bound w,noticeDossierBound d w s source,
  match d.announcement with
  | .confirmedAbsent => fact source "Eine angekündigte Erhöhung für dieses Vorhaben, mit der verglichen werden kann, liegt vor" .no
  | .recorded a => .all [a.received d.review s.lease source,
    a.notice.content.rentAmount,
    i.monthlyCents.checked "Tatsächlich verlangter monatlicher Mehrbetrag" [source] fun actual =>
      a.notice.content.disclosedIncreaseInCents.checked "Angekündigter monatlicher Mehrbetrag derselben Maßnahme" [source] fun announced =>
        .check "Der bezifferte tatsächliche Mehrbetrag liegt um mehr als zehn Prozent über der Ankündigung"
          (exceedsOneTenth actual announced)]
  | .unknown => gap source "Ob und in welcher Höhe derselbe Erhöhungsmehrbetrag angekündigt wurde"
  | .disputed => fact source "Ankündigung der betragsmäßig zu vergleichenden Erhöhung ist streitig" .disputed]

structure RentHardship where
  demand : String
  reviewedMonthlyCents : Nat
  hardship : HardshipClaim
  futureOperatingCostsConsidered : Evidence := .unknown
  landlordInterestsConsidered : Evidence := .unknown
  unjustifiableForThisActualRentIncrease : Evidence := .unknown
  deriving Repr

def RentHardship.submissionAdmissible (h : RentHardship) (i : Increase) (d : Dossier) (w : Works) (s : Scope) : Guard :=
  let claim := h.hardship
  if claim.explicitlyNoSubmission == .yes && claim.receiptEstablished d s.lease then
    fact hardshipTimeSource "Für denselben Härtegrund sind Zugang und Ausbleiben der Mitteilung zugleich dokumentiert" .disputed
  else .all [noticeDossierBound d w s hardshipTimeSource,claim.relatesToRentReview d s.lease,
    .any [claim.procedure d s.lease,
      .all [announcedVariance i d w s hardshipVarianceSource,
        match claim.submission with
        | some submission => .all [submission.boundAndReceived claim.ref d s.lease,
          .any [submission.textForm,d.hintException s.lease]]
        | none =>
          if claim.explicitlyNoSubmission == .yes then fact hardshipVarianceSource "Der bezeichnete Härtegrund ist mitgeteilt" .no
          else gap hardshipVarianceSource "Mitteilung des konkret bezeichneten Härtegrundes"]]]

def RentHardship.blocks (h : RentHardship) (i : Increase) (d : Dossier) (w : Works) (s : Scope) : Guard :=
  if h.demand != i.id then gap hardshipSource "Härteprüfung für die konkret bezifferte Erhöhung und ihre Folgen"
  else i.monthlyCents.checked "Rechtlich geprüfter Monatsmehrbetrag" [hardshipSource] fun actual =>
    if actual != h.reviewedMonthlyCents then gap hardshipSource "Abwägung für genau den geltend gemachten Mehrbetrag"
    else
      let method := Guard.all [fact hardshipSource "Voraussichtliche künftige Betriebskosten sind in die Härteabwägung einbezogen"
          h.futureOperatingCostsConsidered,
        fact hardshipSource "Berechtigte Interessen des Vermieters sind in der Härteabwägung gewürdigt" h.landlordInterestsConsidered]
      let result := if method.established then fact hardshipSource "Härte durch diesen Mietmehrbetrag ist nach Abwägung nicht zu rechtfertigen"
          h.unjustifiableForThisActualRentIncrease else .any [method,gap hardshipSource "Vollständige wirtschaftliche Härteabwägung"]
      .all [h.hardship.protectedPerson d s.lease,h.submissionAdmissible i d w s,result]

structure HardshipLedger where
  project : ProjectRef
  demand : String
  dossier : Dossier
  claims : List RentHardship := []
  completeForTheseConsequences : Evidence := .unknown
  merelyReachedGenerallyUsualCondition : Evidence := .unknown
  performedDueToCircumstancesBeyondLandlordsResponsibility : Evidence := .unknown
  deriving Repr

def HardshipLedger.usualCondition (h : HardshipLedger) : Guard :=
  fact usualSource "Die Mietsache wurde lediglich in einen allgemein üblichen Zustand versetzt"
    h.merelyReachedGenerallyUsualCondition

def HardshipLedger.externalCircumstances (h : HardshipLedger) (w : Works) (s : Scope) : Guard := .all [
  fact externalSource "Die Modernisierung beruht auf Umständen, die der Vermieter nicht zu vertreten hat"
    h.performedDueToCircumstancesBeyondLandlordsResponsibility,
  .deny (w.heating s)]

def HardshipLedger.permits (h : HardshipLedger) (i : Increase) (w : Works) (s : Scope) : Guard :=
  if h.project != i.project || h.demand != i.id then gap hardshipSource "Wirtschaftliche Härteprüfung gehört zur geltend gemachten Erhöhung"
  else .all [noticeDossierBound h.dossier w s hardshipSource,
    .any [h.usualCondition,h.externalCircumstances w s,
      .deny (.any (h.claims.map (·.blocks i h.dossier w s) ++ [
        .deny (fact hardshipSource "Alle für diesen Bezugsbetrag möglichen beachtlichen Härtegründe sind geprüft"
          (if h.completeForTheseConsequences == .no then .unknown else h.completeForTheseConsequences))]))]]

structure Review where
  works : Works
  increase : Increase
  costs : CostLedger
  funding : FundingLedger
  caps : CapLedger
  hardship : HardshipLedger
  deriving Repr

def Review.annualIncrease (r : Review) : Option Rat := do
  let maintenanceAdjusted ← r.costs.apartmentBase r.works
  let (costCovered,annualDeductions) ← r.funding.adjustments r.works r.costs
  let eligible := cents maintenanceAdjusted - costCovered
  return annualRemainder eligible annualDeductions

private def smaller (a b : Rat) : Rat := if a ≤ b then a else b

def Review.monthlyLimit (r : Review) (s : Scope) : Option Rat := do
  let annual ← r.annualIncrease
  let room ← r.caps.generalRemainder r.increase
  let general := smaller room (annual / 12)
  let heating := r.works.heating s
  if heating.established then return smaller general (← r.caps.heatingRemainder r.increase)
  else if heating.established false then return general
  else none

def Review.amountsFit (r : Review) (s : Scope) : Guard := .all [r.increase.bound r.works,
  r.increase.monthlyCents.checked "Konkret geltend gemachter Monatsmehrbetrag in Cent" [rateSource] fun requested =>
    match r.monthlyLimit s with
    | some limit => .check s!"Ein positiver Monatsmehrbetrag liegt innerhalb der Höchstgrenze von {limit} Cent"
        (0 < requested && cents requested ≤ limit)
    | none => gap rateSource "Belegte Kosten, Drittmittel, Mietverlauf, Wohnfläche und gegebenenfalls Heizungsanteil"]

def Review.permits (r : Review) (s : Scope) : Guard := .all [r.works.permits s,r.amountsFit s,
  s.during (.occurred ⟨r.increase.effectiveDay,0⟩) rateSource,
  (match r.works.completion.when? with
   | some completion => .check "Der Beginn der erhöhten Miete liegt nicht vor dem Abschluss der Modernisierung"
       (completion.noLaterThan ⟨r.increase.effectiveDay,0⟩)
   | none => gap rateSource "Abschluss der Arbeiten liegt bis zum Beginn der Erhöhung vor"),
  r.hardship.permits r.increase r.works s]

def FundingPosition.finding (f : FundingPosition) (r : Review) (s : Scope) : Branch String :=
  let sources := (match f.kind with
    | .coversCost payment .. => coveredCostSource :: payment.sources
    | .subsidisedInterest loan => [interestReductionSource,originalLoanSource,marketRateSource] ++ loan.origin.sources
    | .runningAmount origin .. => runningSupportSource :: origin.sources) ++
    (match f.allocation with | .forBuilding _ => [sharedFundingSource] | _ => [])
  ModernisationRentIncrease.finding ("559a-assigned-third-party-funds-" ++ f.id) sources
    (r.works.measure.ref.subject ++ " · " ++ f.id)
    (match f.adjustment r.works r.costs with
     | some (cost,annual) => s!"Drittmittel mindern die Wohnungsaufwendungen um {cost} Cent und den jährlichen Mehrbetrag um {annual} Cent."
     | none => "Rechtliche Zuordnung und Höhe des Drittmittelabzugs sind zu klären.")
    (.all [f.kind.evidence r.works,r.costs.assigned r.works,
      if (f.adjustment r.works r.costs).isSome then .top
      else gap f.kind.source "Drittmittelbetrag, Herkunft und Anteil dieser Wohnung sind zugeordnet"]) s.atTime.tick?

def Review.findings (r : Review) (s : Scope) : List (Branch String) :=
  let subject := r.works.measure.ref.subject
  let time := s.atTime.tick?
  let dossier := r.hardship.dossier
  [finding "559-qualified-completed-works" [eligibleSource] subject
      "Die durchgeführte Maßnahme trägt eine Erhöhung nach § 559 Abs. 1." (r.works.permits s) time,
   finding "559-fibre-conditions" [fibreSource] subject
      "Die Anbieterwahl über den Glasfaseranschluss ist frei und das Bereitstellungsentgelt wurde zu keinem maßgeblichen Zeitpunkt auf Betriebskosten umgelegt."
      (.all [r.works.completed s,r.works.fibreRoute s]) time,
   finding "559-reasonable-apartment-allocation" [allocationSource] subject
      "Die tatsächlich aufgewandten Kosten sind den erfassten Wohnungen nach geprüften Anteilen zugeordnet."
      (r.costs.assigned r.works) time,
   finding "559-necessary-maintenance-deducted" [maintenanceSource,wearSource] subject
      "Der notwendige und bei Erneuerung nach dem Abnutzungsgrad bewertete Erhaltungsanteil ist aus den Wohnungsaufwendungen herausgerechnet."
      (if (r.costs.apartmentBase r.works).isSome then .top
       else gap maintenanceSource "Spartenweise ermittelte Erhaltungsaufwendungen für diese Wohnung") time,
   finding "559-necessary-maintenance-estimated" [estimateSource,wearSource] subject
      "Die erforderliche Schätzung des Erhaltungsanteils berücksichtigt den Abnutzungsgrad."
      (.all [r.costs.assigned r.works,
        match r.costs.share? with
        | some ⟨_,_,amount@(.estimated ..)⟩ => amount.proven
        | some ⟨_,_,.determined ..⟩ => .bottom
        | _ => gap estimateSource "Erforderliche Schätzung für die auf diese Wohnung entfallenden Kosten"]) time,
   finding "559-annual-amount-before-rent-caps" [rateSource] subject
      (match r.annualIncrease with
       | some annual => s!"Der aus acht Prozent der bereinigten Kosten abzüglich laufender Drittmittel angesetzte Jahresbetrag beträgt {annual} Cent."
       | none => "Der ermittelte Jahresmehrbetrag für diese Wohnung ist offen.")
      (.all [r.works.permits s,if r.annualIncrease.isSome then .top else gap rateSource "Kostengrundlage und anrechenbare Mittel"]) time,
   finding "559-six-year-cap" [generalCapSource,lowRentSource] subject
      (match r.caps.generalRemainder r.increase with
       | some remainder => s!"Nach den anzurechnenden früheren Erhöhungen bleiben im Sechsjahreszeitraum {remainder} Cent monatlich."
       | none => "Der maßgebliche Rest innerhalb der Kappungsgrenze ist offen.")
      (if (r.caps.generalRemainder r.increase).isSome then .top else gap generalCapSource "Der Kappenrechnung zugeordnete Mietdaten") time,
   finding "559-heating-six-year-cap" [heatingCapSource] subject
      (match r.caps.heatingRemainder r.increase with
       | some remainder => s!"Für die Wohneinheit verbleiben im geprüften Sechsjahreszeitraum {remainder} Cent monatlich unter der Heizungsgrenze."
       | none => "Der verbleibende Betrag nach der zusätzlichen Heizungsgrenze ist offen.")
      (.all [r.works.heating s,
        if (r.caps.heatingRemainder r.increase).isSome then .top else gap heatingCapSource "Wohnfläche und berücksichtigte Heizungsmehrbeträge"]) time,
   finding "559-no-balance-for-usual-condition" [usualSource] subject
      "Die Ausnahme von der Härteabwägung wegen der lediglich allgemein üblichen Beschaffenheit greift."
      (r.hardship.usualCondition) time,
   finding "559-no-balance-for-external-circumstances" [externalSource] subject
      "Wegen nicht vom Vermieter zu vertretender Umstände greift die Ausnahme von der Härteabwägung."
      (r.hardship.externalCircumstances r.works s) time,
   finding "559-heating-preserves-hardship-balance" [externalHeatingSource] subject
      "Bei der qualifizierten Heizungsmodernisierung entfällt die Härteabwägung trotz der fremden Umstände nicht über diese Ausnahme."
      (.all [fact externalSource "Die ursächlichen Umstände sind vom Vermieter nicht zu vertreten"
          r.hardship.performedDueToCircumstancesBeyondLandlordsResponsibility,r.works.heating s]) time,
   finding "559-ten-percent-hardship-period-exception" [hardshipVarianceSource] subject
      "Die tatsächliche Erhöhung übersteigt die Ankündigung um mehr als zehn Prozent. Die Ausschlussfrist für den Härteeinwand wird deshalb nicht angewendet."
      (announcedVariance r.increase dossier r.works s hardshipVarianceSource) time,
   finding "559-material-increase-permitted" [rateSource,generalCapSource,hardshipSource] subject
      "Die geltend gemachte Monatssteigerung besteht die materielle Kosten-, Kappen- und Härteprüfung."
      (r.permits s) time] ++
  (r.hardship.claims.map fun h => finding ("559-hardship-excludes-claimed-increase-" ++ h.hardship.ref.id) [hardshipSource,hardshipTimeSource]
    (subject ++ " · " ++ h.hardship.ref.id) "Der beachtliche Härtegrund schließt die Erhöhung im konkret geltend gemachten Umfang aus."
    (h.blocks r.increase dossier r.works s) time) ++
  r.funding.components.map (·.finding r s)

def protectedClause (p : ProtectedRentClause) (s : Scope) (funds : Bool := false) : Branch String :=
  let source := if funds then protectedFundingSource else protectedSource
  let id := if funds then "559a-adverse-agreement" else "559-adverse-agreement"
  finding id [source] (p.agreement.lease.subject ++ " · " ++ p.agreement.id)
    "Die für dieses Mietverhältnis nachteilig von der geprüften Vorschrift abweichende Abrede ist unwirksam."
    (p.ineffectiveUnder s source) s.atTime.tick?


namespace Examples

open Std.Time
open ModernisationNotice (Notice RequiredContent)
open ModernisationFollowUp (Announcement)
open ModernisationHardship (Submission)

def date (year : Year.Offset) (month : Month.Ordinal) (day : Day.Ordinal) : Date :=
  PlainDate.ofYearMonthDayClip year month day

def point (year : Year.Offset) (month : Month.Ordinal) (day : Day.Ordinal) : Moment := ⟨date year month day,0⟩

def tick (point : Moment) : Tick := point.tick?.getD 0

def key : LeaseRef := ⟨"Mietvertrag L15","Wohnung E1","Jana","Holger"⟩

def project : ProjectRef := ⟨key,"Modernisierung P17"⟩

def evaluated := point 2028 7 14

def lease : LeaseContext := ⟨key,⟨"Abschluss Januar",tick (point 2019 12 13),.yes⟩,
  ⟨tick (point 2020 1 1),none,tick (point 2030 1 1),.yes⟩,tick (point 2030 1 1),.residential,.yes,.yes,.yes⟩

def scopeAt (when : Moment) : Scope := ⟨⟨lease,tick when,⟨none,.yes⟩,⟨none,.yes⟩,⟨none,.yes⟩,⟨none,.yes⟩⟩,
  when,.expresslyExcluded⟩

def scope := scopeAt evaluated

def receiptOfPlan := point 2027 1 3

def actualStart := point 2027 5 2

def completedAt := point 2027 7 18

def ordinaryDay := date 2027 11 1

def extendedDay := date 2028 5 1

def measure : Modernisation := {
  ref := ⟨project,tick receiptOfPlan⟩
  structuralAlteration := .yes
  sustainablySavesFinalEnergyForThisProperty := .yes
  heating := .neither
  sustainablyReducesWaterUse := .no
  sustainablyIncreasesUtilityOfThisProperty := .no
  fibre := ⟨.no,.no,.no,.no⟩
  improvesGeneralHousingConditionsDurably := .no
  identifiedExternalCause := "Bisherige Anlage und Energieverluste"
  workDueToThisCause := .no
  causeNotAttributableToLandlord := .no
  notMaintenance := .noMaintenance .yes
}

def works : Works := ⟨measure,.occurred completedAt,.yes,.yes,.no,none⟩

def durable : Form.DeclarationFacts := {
  readable := .yes
  declarantNamed := .yes
  declarationOnMedium := .yes
  personallyAddressed := .yes
  sufficientlyAccessibleRetention := .yes
  unchangedReproduction := .yes}
private def firstReview : ModernisationNotice.Review := ⟨measure,receiptOfPlan,.projected (.found actualStart.day) .yes,
  .no,.no,.ordinary559,.no⟩

def actualReview : ModernisationNotice.Review := {firstReview with assessment := evaluated,beginning := .occurred actualStart}

def noticeFor (announced : Nat) : Notice :=
  ⟨⟨project,"Vorankündigung M17",key.landlord,key.tenant⟩,.occurred receiptOfPlan,.yes,durable,
    ⟨.yes,.yes,.day actualStart.day,.yes,.yes,.found announced,.yes,.yes,.no⟩,⟨.yes,.yes⟩⟩

def dossierFor (announced : Nat) : Dossier := ⟨actualReview,.recorded ⟨noticeFor announced,firstReview,.yes,.yes⟩,.unadjusted .yes⟩

def baseIncrease : Increase :=
  ⟨project,"Erhöhung R17",key.landlord,key.tenant,"Nettokaltmiete",ordinaryDay,.found 6000,.yes⟩

private def costs : CostLedger := ⟨project,.found 6000000,.yes,
  [⟨key.thing,2400000,.estimated 400000 .yes .yes .yes⟩,⟨"Wohnung E2",3600000,.determined 0 .yes .yes⟩],.yes,.yes⟩

private def paidByTenant : FundingPosition :=
  ⟨project,"Kosten-Z17",.forApartment key.thing .yes,.coversCost .tenant 200000 .yes⟩
private def sharedGrant : FundingPosition :=
  ⟨project,"Zuschuss-Z44",.forBuilding .yes,.coversCost .grantFromStateFinancialInstitution 1000000 .yes⟩
private def likePublicLoan : ReducedInterest := ⟨.tenantLoan,500000,100,500,completedAt,.yes,.yes,.yes⟩
private def cheapLoan : FundingPosition :=
  ⟨project,"Darlehen-D18",.forApartment key.thing .yes,.subsidisedInterest likePublicLoan⟩
private def runningGrant : FundingPosition :=
  ⟨project,"Laufende-Mittel-L5",.forApartment key.thing .yes,.runningAmount .publicBudget 12000 .yes⟩
private def funds : FundingLedger := ⟨project,[paidByTenant,sharedGrant,cheapLoan,runningGrant],.yes⟩

private def previous (id : String) (day : Date) (amount : Nat) (basis : EarlierBasis) : EarlierIncrease :=
  ⟨key,id,id,baseIncrease.rentComponent,.found day,.found amount,basis,.yes⟩
private def caps : CapLedger := ⟨project,baseIncrease.id,baseIncrease.rentComponent,ordinaryDay,.found 6000,.found 60000,.yes,
  [previous "M16" (date 2027 6 1) 1000 (.counted (.found 500)),
   previous "V16" (date 2027 4 1) 7000 .comparable558,
   previous "B13" (date 2027 3 1) 3000 .operatingCosts560,
   previous "M12" (date 2021 11 1) 2000 (.counted (.found 1000))],.yes⟩

private def noHardship : HardshipLedger := ⟨project,baseIncrease.id,dossierFor 5500,[],.yes,.no,.no⟩

def regular : Review := ⟨works,baseIncrease,costs,funds,caps,noHardship⟩

def changed (r : Review) (newDay : Date) (amount : Nat) : Review := {r with
  increase := {r.increase with effectiveDay := newDay,monthlyCents := .found amount}
  caps := {r.caps with effectiveDay := newDay}}

private def low : Review := {regular with caps := {caps with formerMonthlyCents := .found 41999}}
private def futureEntry : EarlierIncrease :=
  {previous "Zukunft-M20" (date 2028 12 1) 7000 (.counted .unknown) with legallyCountedForThisRent := .unknown}
private def knownOutside : Review := {regular with caps := {caps with earlier := futureEntry :: caps.earlier}}
private def chronologyUnknown : Review := {regular with caps := {caps with
  earlier := {futureEntry with began := .unknown} :: caps.earlier}}
private def heating : Review := {regular with works := {works with
  inThisBuildingForCommissioningHeating := .yes,measure := {measure with heating := .installed .yes}}}

private def fibreWork : Works := {works with
  measure := {measure with sustainablySavesFinalEnergyForThisProperty := .no,fibre := ⟨.yes,.yes,.yes,.yes⟩}
  fibreTerms := some ⟨project,.yes,.no⟩}

private def ground : GroundRef := ⟨project,"E-204",key.tenant,.expectedOperatingCosts⟩
private def hardshipAt (received : Moment) (cents : Nat) (form : Form.DeclarationFacts := durable) : RentHardship :=
  let submission : Submission := ⟨ground,"Härtemitteilung H4",key.tenant,key.landlord,.occurred received,.yes,.yes,form,none⟩
  ⟨baseIncrease.id,cents,⟨ground,.tenant,.yes,{},some submission,.no⟩,.yes,.yes,.yes⟩
private def reportedHardship (r : Review) (reportedAt : Moment) (cents : Nat) : Review := {r with
  hardship := {r.hardship with claims := [hardshipAt reportedAt cents]}}
private def earlyHardship := reportedHardship regular (point 2027 2 1) 6000
private def exceptionalHardship := reportedHardship (changed regular extendedDay 6051) (point 2027 5 20) 6051
private def lateHardship := reportedHardship (changed regular ordinaryDay 6050) (point 2027 5 20) 6050
private def noFormHardship : Review := {exceptionalHardship with
  hardship := {exceptionalHardship.hardship with
    claims := [hardshipAt (point 2027 5 20) 6051 {durable with readable := .no}]}}
private def missingHint : Announcement := ⟨{noticeFor 5500 with hardship := ⟨.no,.yes⟩},firstReview,.yes,.yes⟩
private def noFormButMissingHint : Review := {noFormHardship with
  hardship := {noFormHardship.hardship with dossier := {noFormHardship.hardship.dossier with
    announcement := .recorded missingHint}}}
private def clause (id : String) : ProtectedRentClause :=
  ⟨⟨key,id,key.landlord,key.tenant,baseIncrease.rentComponent,.occurred (point 2027 1 1),.yes⟩,.yes⟩

set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

theorem completed_eligible_works_and_fibre_conditions_are_separate :
    (works.permits scope).established = true ∧
    ({works with completion := .absent}.permits scope).established false = true ∧
    (fibreWork.permits scope).established = true ∧
    ({fibreWork with fibreTerms := some ⟨project,.yes,.yes⟩}.permits scope).established false = true ∧
    ({fibreWork with fibreTerms := some ⟨project,.no,.no⟩}.permits scope).established false = true := by decide

theorem apportioned_costs_exclude_maintenance_and_each_kind_of_funding :
    costs.apartmentBase works = some 2000000 ∧
    sharedGrant.adjustment works costs = some (400000,0) ∧
    cheapLoan.adjustment works costs = some (0,20000) ∧
    runningGrant.adjustment works costs = some (0,12000) ∧
    funds.adjustments works costs = some (600000,32000) ∧ regular.annualIncrease = some 80000 ∧
    regular.monthlyLimit scope = some (mkRat 20000 3) ∧
    ({regular with funding := {funds with components := cheapLoan :: funds.components}}.annualIncrease) = none ∧
    ({cheapLoan with kind := .subsidisedInterest {likePublicLoan with marketDeterminedAt := point 2027 7 19}}.adjustment works costs) = none := by decide

theorem caps_count_relevant_increases_and_heating_and_compare_seven_euros_strictly :
    caps.history baseIncrease = some (1000,500) ∧ caps.generalRemainder baseIncrease = some 17000 ∧
    low.caps.generalRemainder baseIncrease = some 11000 ∧
    ({caps with formerMonthlyCents := .found 42000}.generalRemainder baseIncrease) = some 17000 ∧
    knownOutside.caps.generalRemainder baseIncrease = some 17000 ∧
    ({caps with earlier := futureEntry :: futureEntry :: caps.earlier}.generalRemainder baseIncrease) = some 17000 ∧
    chronologyUnknown.caps.generalRemainder baseIncrease = none ∧
    {futureEntry with began := .found (date 2027 5 1)}.contribution baseIncrease = none ∧
    heating.monthlyLimit scope = some 2500 ∧
    ((changed heating ordinaryDay 2500).amountsFit scope).established = true ∧
    ((changed heating ordinaryDay 2501).amountsFit scope).established false = true := by decide

theorem hardship_requires_the_correct_amount_and_the_ten_percent_boundary_is_strict :
    (regular.permits scope).established = true ∧ (earlyHardship.permits scope).established false = true ∧
    (lateHardship.permits scope).established = true ∧ (exceptionalHardship.permits scope).established false = true ∧
    (noFormHardship.permits scope).established = true ∧ (noFormButMissingHint.permits scope).established false = true ∧
    (announcedVariance lateHardship.increase noHardship.dossier works scope hardshipVarianceSource).established false = true ∧
    (announcedVariance exceptionalHardship.increase noHardship.dossier works scope hardshipVarianceSource).established = true := by decide

theorem usual_condition_and_external_circumstances_have_the_statutory_heating_limit :
    let ordinaryWithExternal := {earlyHardship with hardship := {earlyHardship.hardship with
      performedDueToCircumstancesBeyondLandlordsResponsibility := .yes}}
    let heatingWithExternal := {ordinaryWithExternal with works := heating.works}
    let ordinaryWithUsual := {earlyHardship with hardship := {earlyHardship.hardship with
      merelyReachedGenerallyUsualCondition := .yes}}
    (ordinaryWithExternal.hardship.permits ordinaryWithExternal.increase works scope).established = true ∧
    (heatingWithExternal.hardship.permits heatingWithExternal.increase heating.works scope).established false = true ∧
    (ordinaryWithUsual.permits scope).established = true ∧
    (protectedClause (clause "Kein Abzug für Erhaltung") scope).supported = true ∧
    (protectedClause (clause "Kein Abzug für Förderung") scope true).supported = true := by decide

private def demo (id description : String) (r : Review) : PackageCase :=
  ⟨"MRE-" ++ id,description,r.findings scope,scope.atTime.tick?,[],[]⟩

def cases : List PackageCase := [
  demo "KOSTEN-ERHALTUNG-UND-DRITTMITTEL" "Für die Modernisierung zweier Wohnungen fallen 60.000 EUR an. Für die geprüfte Wohnung werden die notwendigen Erhaltungsaufwendungen, direkt getragene Kosten, ein proportionaler Zuschuss, eine Zinsverbilligung und ein jährlicher Zuschuss berücksichtigt." regular,
  demo "DRITTMITTELBELEG-STREITIG" "Für das ermäßigte Darlehen ist der Marktzinssatz zu einem anderen Zeitpunkt belegt. Ob und in welcher Höhe dieser Beitrag die Erhöhung mindert, bleibt offen." {regular with funding := {funds with components := [paidByTenant,sharedGrant,{cheapLoan with kind := .subsidisedInterest {likePublicLoan with marketDeterminedAt := point 2027 7 19}},runningGrant]}},
  demo "GLASFASER-FREIE-ANBIETERWAHL" "Für diesen Anschluss kann die Mieterin ihren Anbieter frei wählen. Ein Bereitstellungsentgelt wurde nicht umgelegt." {regular with works := fibreWork},
  demo "GLASFASER-BEREITSTELLUNGSENTGELT" "Der Vermieter hat für den Anschluss ein Bereitstellungsentgelt nach § 72 TKG umgelegt." {regular with works := {fibreWork with fibreTerms := some ⟨project,.yes,.yes⟩}},
  demo "MIETE-UNTER-SIEBEN-EURO" "Die bisherige Nettomiete für 60 Quadratmeter liegt bei 419,99 EUR. Eine beachtliche Erhöhung von zehn Euro ist im Sechsjahreszeitraum bereits eingetreten." low,
  demo "SPAETERE-ERHOEHUNG-AUSSERHALB" "Die Akte betrifft die Modernisierungserhöhung zum 1. November 2027. Ein noch nicht rechtlich vollständig eingeordneter Mietanstieg liegt nachweislich erst ab Dezember 2028." knownOutside,
  demo "ZEITPUNKT-WEITERER-ERHOEHUNG-OFFEN" "Die Akte enthält Anhaltspunkte für eine weitere Erhöhung. Der Anfangstag und die rechtliche Zuordnung sind für diese Prüfung noch offen." chronologyUnknown,
  demo "HEIZUNG-HOECHSTBETRAG" "Aus der zusätzlichen Heizungsgrenze verbleiben nach einem früheren Heizungsmehrbetrag 25 Euro im Monat. Genau dieser Betrag wird für die neue Maßnahme verlangt." (changed heating ordinaryDay 2500),
  demo "HEIZUNG-GRENZE-UEBERSCHRITTEN" "Für die Heizungsmodernisierung wird ein Cent mehr als die verbliebenen 25 Euro verlangt." (changed heating ordinaryDay 2501),
  demo "RECHTZEITIGE-MIETHAERTE" "Die Mieterin macht rechtzeitig die Betriebskostenfolge geltend. Die konkrete Erhöhung ist nach Würdigung der Vermieterinteressen wirtschaftlich nicht zu rechtfertigen." earlyHardship,
  demo "HAERTE-ZU-SPAET-BEI-GENAU-ZEHN-PROZENT" "Die Erhöhung überschreitet die Ankündigung genau um zehn Prozent. Der Einwand wird erst nach Beginn der Arbeiten mitgeteilt." lateHardship,
  demo "HAERTE-BEACHTLICH-UEBER-ZEHN-PROZENT" "Die Erhöhung liegt einen Cent über der Grenze von zehn Prozent. Der zugegangene wirtschaftliche Härteeinwand ist trotz später Mitteilung beachtlich." exceptionalHardship,
  demo "HAERTE-FORMFEHLER-UEBER-ZEHN-PROZENT" "Die Erhöhung liegt mehr als zehn Prozent über der Ankündigung. Die Mieterin wurde ordnungsgemäß belehrt und teilt den Härtegrund ohne Textform mit." noFormHardship,
  demo "HAERTE-FORMHINWEIS-FEHLT" "Der Mehrbetrag übersteigt die Ankündigung um mehr als zehn Prozent. Die Ankündigung enthält den gesetzlich vorgesehenen Formhinweis nicht. Der konkret zugegangene formlose Härteeinwand wird berücksichtigt." noFormButMissingHint,
  demo "NUR-ALLGEMEIN-UEBLICHER-ZUSTAND" "Nach rechtlicher Feststellung wurde die Mietsache nur in den allgemein üblichen Zustand versetzt." {earlyHardship with hardship := {earlyHardship.hardship with merelyReachedGenerallyUsualCondition := .yes}},
  demo "UMSTAENDE-VON-AUSSEN" "Der Vermieter hat den Anlass der Modernisierung nicht zu vertreten. Die ausgeführte Maßnahme betrifft keine Inbetriebnahme einer Heizungsanlage." {earlyHardship with hardship := {earlyHardship.hardship with performedDueToCircumstancesBeyondLandlordsResponsibility := .yes}},
  demo "HEIZUNG-HAERTEABWAEGUNG-BLEIBT" "Fremde Umstände führten zum Einbau einer Anlage zur Inbetriebnahme. Die gesetzliche Heizungsqualifikation ist zusätzlich erfüllt." {heating with hardship := {heating.hardship with performedDueToCircumstancesBeyondLandlordsResponsibility := .yes}},
  ⟨"MRE-NACHTEILIGE-ABREDEN", "Die Abreden schließen zum Nachteil der Mieterin den gesetzlich gebotenen Abzug für Erhaltung und Förderung aus.",
    [protectedClause (clause "Kein Abzug für Erhaltung") scope,protectedClause (clause "Kein Abzug für Förderung") scope true],
    scope.atTime.tick?,[],[]⟩
]

end Examples

def package : Package := ⟨"modernisation-rent-increase", "Modernisierungserhöhung und Drittmittel nach §§ 559, 559a BGB", Examples.cases⟩

end GermanLegalLean.BGB.ModernisationRentIncrease
