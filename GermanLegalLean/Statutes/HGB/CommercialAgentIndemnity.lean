import GermanLegalLean.Statutes.HGB.CompanyRegister

namespace GermanLegalLean.HGB.CommercialAgentIndemnity

open BGB.Deadlines (Date)
open BGB.AvoidanceGrounds (Moment Observation)
open Std.Time

abbrev claimSource := "hgb.89b.1.1.claim"
abbrev benefitsSource := "hgb.89b.1.1.benefits"
abbrev equitySource := "hgb.89b.1.1.equity"
abbrev expansionSource := "hgb.89b.1.2.expansion"
abbrev capSource := "hgb.89b.2.1.cap"
abbrev ownSource := "hgb.89b.3.1.own"
abbrev faultSource := "hgb.89b.3.1.fault"
abbrev successorSource := "hgb.89b.3.1.successor"
abbrev successorTimeSource := "hgb.89b.3.1.successorTime"
abbrev mandatorySource := "hgb.89b.4.1.mandatory"
abbrev annualSource := "hgb.89b.4.2.annual"
abbrev insuranceSource := "hgb.89b.5.1.insurance"
abbrev insuranceCapSource := "hgb.89b.5.2.insuranceCap"
abbrev savingsSource := "hgb.89b.5.3.savings"
abbrev savingsCapSource := "hgb.89b.5.3.savingsCap"

open BGB.AvoidanceGrounds (EndSetting endDay withinEnd)

inductive Sector where | commercial | insurance | buildingSociety deriving BEq, Repr
inductive Acquisition where | customer | policy | savingsContract | other deriving BEq, Repr
inductive EndBy where | agent | principal | other deriving BEq, Repr

structure Remuneration where
  /-- Festgestellte Dauer der gesamten Tätigkeit in Jahren als Bruch. -/
  yearsNumerator : Nat
  yearsDenominator : Nat
  /-- Summe aus Provision und sonstiger Vergütung im letzten Fünfjahresfenster
      bzw. in der gesamten kürzeren Tätigkeitszeit, in Cent. -/
  totalInReferenceWindowCents : Nat
  incomeAndWindowVerified : Evidence
  deriving Repr

structure Review where
  assessment : CompanyRegister.Assessment
  qualifyingAgency : Evidence
  sector : Sector
  acquisition : Acquisition
  newBusinessAcquiredByAgent : Evidence
  expandedByAgent : Evidence
  expansionEconomicallyEquivalent : Evidence
  significantContinuingBenefits : Evidence
  equitableAmountAfterAllCircumstances : Evidence
  equitableCents : Nat
  claimedCents : Nat
  remuneration : Remuneration
  contractEnd : Observation
  endedBy : EndBy
  principalGaveJustifiedCause : Evidence
  ageMakesContinuationUnreasonable : Evidence
  illnessMakesContinuationUnreasonable : Evidence
  importantGroundDueToAgentFaultCausedDismissal : Evidence
  successorAgreement : Observation
  partiesAgreedSubstitution : Evidence
  thirdTookPlaceOfAgent : Observation
  exclusionAgreed : Observation
  assertedToPrincipal : Observation
  annualDeadline : EndSetting
  deriving Repr

def Review.scope (r : Review) : Guard := .all [r.assessment.scope claimSource,
  .fact "Der Vertreter fällt unter § 89b einschließlich der persönlichen und vertraglichen Anwendungsregeln"
    r.qualifyingAgency [claimSource]]

def Review.sectorObject (r : Review) : Guard := .check "Die Beziehung betrifft den richtigen Kunden- oder Vertragstyp"
  (match r.sector with
  | .commercial => r.acquisition == .customer
  | .insurance => r.acquisition == .policy
  | .buildingSociety => r.acquisition == .savingsContract)

def Review.equivalentExpansion (r : Review) : Guard := .all [r.scope,r.sectorObject,
  .fact "Der Vertreter hat die bestehende Geschäftsverbindung oder den Vertrag wesentlich erweitert"
    r.expandedByAgent [expansionSource,insuranceSource,savingsSource],
  .fact "Die Erweiterung entspricht wirtschaftlich der jeweiligen Neuwerbung oder Neuvermittlung"
    r.expansionEconomicallyEquivalent [expansionSource,insuranceSource,savingsSource]]

def Review.qualifyingBusiness (r : Review) : Guard := .all [r.scope,r.sectorObject,
  .any [.fact "Der Vertreter hat den Kunden geworben oder den einschlägigen neuen Vertrag vermittelt"
    r.newBusinessAcquiredByAgent [benefitsSource,insuranceSource,savingsSource],r.equivalentExpansion]]

def Review.continuingBenefits (r : Review) : Guard := .all [r.qualifyingBusiness,
  r.contractEnd.seen r.assessment.asOf "Das Vertreterverhältnis ist beendet" [claimSource],
  .fact "Der Unternehmer hat aus den betreffenden Verbindungen nach Vertragsende erhebliche Vorteile"
    r.significantContinuingBenefits [benefitsSource]]

def Review.fairAmount (r : Review) : Guard := .all [r.scope,
  .fact "Die Billigkeitsbewertung berücksichtigt alle Umstände einschließlich gerade dieser entgehenden Provisionen"
    r.equitableAmountAfterAllCircumstances [equitySource],
  .check "Der beanspruchte Teilbetrag ist positiv und vom festgestellten Billigkeitsbetrag gedeckt"
    (0 < r.claimedCents && r.claimedCents ≤ r.equitableCents)]

/-- Vergleich ohne Division: Auch ein kürzeres Tätigkeitsjahr und nicht ganzzahlige
    Cent-Obergrenzen werden ohne Rundung auf dem Weg zum Vergleich berücksichtigt. -/
def Review.withinMultiple (r : Review) (multiple : Nat) : Guard :=
  let history := r.remuneration
  let window := min history.yearsNumerator (5 * history.yearsDenominator)
  .all [r.scope,
    .fact "Dauer, alle Bezüge und ihre Zuordnung zum richtigen Referenzzeitraum sind belegt"
      history.incomeAndWindowVerified [capSource,insuranceCapSource],
    .check "Die Tätigkeitsdauer ist ein positiver Jahresbruch" (0 < window && 0 < history.yearsDenominator),
    .check "Der Betrag überschreitet das Vielfache der durchschnittlichen Jahresvergütung nicht"
      (r.claimedCents * window ≤ multiple * history.totalInReferenceWindowCents * history.yearsDenominator)]

def Review.commercialCap (r : Review) : Guard := .all [
  .check "Allgemeiner Handelsvertreter" (r.sector == .commercial),r.withinMultiple 1]

def Review.insuranceCap (r : Review) : Guard := .all [
  .check "Versicherungsvertreter" (r.sector == .insurance),r.withinMultiple 3]

def Review.savingsCap (r : Review) : Guard := .all [
  .check "Bausparkassenvertreter" (r.sector == .buildingSociety),r.withinMultiple 3]

def Review.insuranceBusiness (r : Review) : Guard := .all [r.qualifyingBusiness,
  .check "Versicherungsvertreter mit Versicherungsvertrag" (r.sector == .insurance)]

def Review.savingsBusiness (r : Review) : Guard := .all [r.qualifyingBusiness,
  .check "Bausparkassenvertreter mit Bausparvertrag" (r.sector == .buildingSociety)]

def Review.agentExclusion (r : Review) : Guard := .all [r.scope,
  .check "Eigenkündigung des Vertreters" (r.endedBy == .agent),
  .deny (.any [.fact "Ein Verhalten des Unternehmers gab begründeten Anlass" r.principalGaveJustifiedCause [ownSource],
    .fact "Fortsetzung ist wegen Alters unzumutbar" r.ageMakesContinuationUnreasonable [ownSource],
    .fact "Fortsetzung ist wegen Krankheit unzumutbar" r.illnessMakesContinuationUnreasonable [ownSource]])]

def Review.principalExclusion (r : Review) : Guard := .all [r.scope,
  .check "Kündigung durch den Unternehmer" (r.endedBy == .principal),
  .fact "Die Kündigung beruhte auf einem wichtigen Grund wegen schuldhaften Vertreterverhaltens"
    r.importantGroundDueToAgentFaultCausedDismissal [faultSource]]

private def chronological (a b : Observation) (strict : Bool := false) : Guard :=
  match a.when?, b.when? with
  | some x, some y => .check "Zeitliche Reihenfolge der bezeichneten Erklärungen und Ereignisse"
      (if strict then !y.noLaterThan x else x.noLaterThan y)
  | _, _ => .top

def Review.prematureSubstitution (r : Review) : Guard := .all [r.scope,
  r.successorAgreement.seen r.assessment.asOf "Die Eintrittsvereinbarung wurde getroffen" [successorTimeSource],
  r.contractEnd.seen r.assessment.asOf "Das Vertreterverhältnis ist beendet" [successorTimeSource],
  .fact "Die bisherigen Parteien vereinbarten den Eintritt eines Dritten" r.partiesAgreedSubstitution [successorTimeSource],
  chronological r.successorAgreement r.contractEnd true]

def Review.successorExclusion (r : Review) : Guard := .all [r.scope,
  r.contractEnd.seen r.assessment.asOf "Das Vertreterverhältnis ist beendet" [successorSource],
  r.successorAgreement.seen r.assessment.asOf "Eintrittsvereinbarung" [successorSource],
  .fact "Unternehmer und bisheriger Vertreter haben den Eintritt eines Dritten vereinbart"
    r.partiesAgreedSubstitution [successorSource],
  chronological r.contractEnd r.successorAgreement,
  r.thirdTookPlaceOfAgent.seen r.assessment.asOf "Der Dritte ist aufgrund der Vereinbarung an die Stelle des Vertreters getreten" [successorSource],
  chronological r.successorAgreement r.thirdTookPlaceOfAgent]

def Review.advanceExclusionIneffective (r : Review) : Guard := .all [r.scope,
  r.exclusionAgreed.seen r.assessment.asOf "Der Anspruch wurde vertraglich ausgeschlossen" [mandatorySource],
  match r.contractEnd with
  | .absent => .top
  | .occurred _ => chronological r.exclusionAgreed r.contractEnd true
  | .unknown => .fact "Das Vertragsende steht zeitlich fest" .unknown [mandatorySource]
  | .disputed => .fact "Das Vertragsende steht zeitlich fest" .disputed [mandatorySource]]

def Review.timelyAssertion (r : Review) : Guard := .all [r.scope,
  r.contractEnd.seen r.assessment.asOf "Das Vertreterverhältnis ist beendet" [annualSource],
  r.assertedToPrincipal.seen r.assessment.asOf "Der Vertreter hat den Ausgleich beim Unternehmer geltend gemacht" [annualSource],
  match r.contractEnd.when?, r.assertedToPrincipal.when? with
  | some stop, some demand =>
    if demand.noLaterThan stop && !stop.noLaterThan demand then
      .fact "Die Wirksamkeit einer vorgezogenen Geltendmachung bedarf gesonderter Prüfung" .unknown [annualSource]
    else withinEnd (endDay stop.day 1 r.annualDeadline) demand
  | _, _ => .top]

def Review.payable (r : Review) : Guard := .all [r.continuingBenefits,r.fairAmount,
  .any [r.commercialCap,r.insuranceCap,r.savingsCap],
  .deny r.agentExclusion,.deny r.principalExclusion,.deny r.successorExclusion,r.timelyAssertion]

end GermanLegalLean.HGB.CommercialAgentIndemnity
