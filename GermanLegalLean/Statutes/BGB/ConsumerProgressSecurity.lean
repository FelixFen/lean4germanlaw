import GermanLegalLean.Statutes.BGB.ConsumerConstructionContracts
import GermanLegalLean.Statutes.BGB.WorkProgressPayments

namespace GermanLegalLean.BGB.ConsumerProgressSecurity

abbrev ConstructionContext := ConsumerConstructionContracts.Context
open Obligations (Datum)
open PerformanceBreach (Occurrence)
open WorkContracts (fact gap)

abbrev capSource := "bgb.650m.1.1.total-statutory-installments-limited-to-ninety-percent"
abbrev firstSource := "bgb.650m.2.1.first-installment-security-five-percent"
abbrev additionalSource := "bgb.650m.2.2.additional-security-for-an-increase-exceeding-ten-percent"
abbrev retentionSource := "bgb.650m.2.3.security-by-retaining-installments-at-contractors-request"
abbrev instrumentSource := "bgb.650m.3.1.guarantee-or-payment-promise-of-qualified-institution"
abbrev ceilingSource := "bgb.650m.4.1.invalid-consumer-security-above-statutory-limits"
abbrev agreedSource := "bgb.650m.4.2.corresponding-rule-for-agreed-installments"

private def inContract (c : ConstructionContext) (contract source : String) (e : Occurrence) (label : String) : Guard := .all [
  .check "Vorgang gehört zum bezeichneten Verbraucherbauvertrag" (contract == c.contract.id),
  .check "Vorgang ist eindeutig bezeichnet und liegt beim oder nach dem Vertragsschluss"
    (!e.name.isEmpty && c.contract.atTime ≤ e.atTime),
  e.observed c.asOf label [source]]

private def compatibleEvents (a b : Occurrence) (source : String) : Guard :=
  if a.name == b.name && a.atTime != b.atTime then
    fact source "Dieselbe Vorgangskennung ist Ereignissen mit verschiedenen Zeitpunkten zugeordnet" .disputed
  else .top

structure Compensation where
  contract : String
  agreement : Occurrence
  cents : Datum Nat
  isRelevantAgreedTotal : Evidence := .unknown
  deriving Repr

def Compensation.basis (v : Compensation) (c : ConstructionContext) (atTime : Tick) (source : String) : Guard := .all [
  inContract c v.contract source v.agreement "Maßgebliche Vergütungsabrede",
  .check "Vergütungsabrede war zum Zeitpunkt des geprüften Vorgangs maßgeblich" (v.agreement.atTime ≤ atTime),
  fact source "Betrag ist die für diese Rechtsfrage vereinbarte Gesamtvergütung dieses Vertrags"
    v.isRelevantAgreedTotal]

structure Demand where
  contract : String
  notice : Occurrence
  invokesSection632a : Evidence := .unknown
  deriving Repr

def Demand.statutory (d : Demand) (c : ConstructionContext) (source : String) : Guard := .all [
  inContract c d.contract source d.notice "Abschlagsforderung des Unternehmers",
  .fact "Der Unternehmer verlangt diesen Abschlag nach § 632a"
    d.invokesSection632a [source,WorkProgressPayments.valueSource]]

structure AggregateDemand where
  demand : Demand
  remuneration : Compensation
  section650cSupplementCents : Datum Nat
  aggregateDemandedCents : Datum Nat
  supplementaryRemunerationCompleteAndDistinct : Evidence := .unknown
  allInstallmentsCountedOnce : Evidence := .unknown
  deriving Repr

def AggregateDemand.applies (a : AggregateDemand) (c : ConstructionContext) : Guard := .all [
  c.chapterApplies,a.demand.statutory c capSource,
  .deny (c.landComponent.forDevelopment capSource)]

def AggregateDemand.agreedPriceBasis (a : AggregateDemand) (c : ConstructionContext) : Guard := .all [
  a.applies c,a.remuneration.basis c a.demand.notice.atTime capSource,
  fact capSource "Zusätzliche Vergütung für Nachtragsleistungen nach § 650c ist vollständig und ohne Überschneidung ermittelt"
    a.supplementaryRemunerationCompleteAndDistinct]

/-- Exact hundredths of a cent for the arithmetic comparison. -/
def AggregateDemand.ceilingNumerator (a : AggregateDemand) (c : ConstructionContext) : Option Nat := do
  if !(a.agreedPriceBasis c).established then none else
    let base ← a.remuneration.cents.value?
    let extras ← a.section650cSupplementCents.value?
    return 90 * (base + extras)

def AggregateDemand.exceedsCeiling (a : AggregateDemand) (c : ConstructionContext) : Guard := .all [
  a.agreedPriceBasis c,
  fact capSource "Die bezeichnete Summe erfasst alle verlangten Abschläge für diesen Vertrag bis zu dieser Forderung genau einmal"
    a.allInstallmentsCountedOnce,
  a.remuneration.cents.checked "Vereinbarte Gesamtvergütung in Cent" [capSource] fun base =>
    a.section650cSupplementCents.checked "Einzubeziehende Vergütung nach § 650c in Cent" [capSource] fun extra =>
      a.aggregateDemandedCents.checked "Gesamtsumme der Abschlagsforderungen in Cent" [capSource] fun requested =>
        .check s!"{requested} Cent verlangte Abschläge übersteigen 90 Prozent aus {base + extra} Cent"
          (90 * (base + extra) < 100 * requested)]

structure Instalment where
  contract : String
  occasion : Occurrence
  cents : Datum Nat
  legallyDueForCurrentSettlement : Evidence := .unknown
  deriving Repr

def Instalment.atPayment (p : Instalment) (c : ConstructionContext) (source : String) : Guard := .all [
  inContract c p.contract source p.occasion "Anlass der Abschlagszahlung",
  fact source "Dieser Abschlag wird geleistet oder steht rechtlich zur gleichzeitigen Abwicklung an"
    p.legallyDueForCurrentSettlement]

structure FirstSecurity where
  instalment : Instalment
  remuneration : Compensation
  noEarlierInstalment : Evidence := .unknown
  deriving Repr

def FirstSecurity.owed (s : FirstSecurity) (c : ConstructionContext) : Guard := .all [
  c.chapterApplies,s.instalment.atPayment c firstSource,
  fact firstSource "Dies ist die erste Abschlagszahlung dieses Vertrags" s.noEarlierInstalment,
  s.remuneration.basis c s.instalment.occasion.atTime firstSource]

def FirstSecurity.numerator (s : FirstSecurity) (c : ConstructionContext) : Option Nat :=
  if (s.owed c).established then s.remuneration.cents.value?.map (5 * ·) else none

inductive IncreaseKind where
  | consumerOrder (validUnderSections650bAnd650c : Evidence)
  | contractualChange (agreedOtherwise : Evidence)
  | contractualSupplement (agreedOtherwise : Evidence)
  | other | unknown | disputed
  deriving Repr

def IncreaseKind.qualifies (c : ConstructionContext) : IncreaseKind → Guard
  | .consumerOrder e => .all [
    .deny (c.landComponent.forDevelopment additionalSource),
    fact additionalSource "Bezeichnete Erhöhung beruht auf Anordnung des Verbrauchers nach §§ 650b und 650c" e]
  | .contractualChange e => fact additionalSource "Bezeichnete Erhöhung beruht auf sonstiger Änderung des Vertrags" e
  | .contractualSupplement e => fact additionalSource "Bezeichnete Erhöhung beruht auf Ergänzung des Vertrags" e
  | .other => fact additionalSource "Erhöhung beruht auf einem gesetzlich bezeichneten Vorgang" .no
  | .unknown => gap additionalSource "Rechtsgrund der Erhöhung des Vergütungsanspruchs"
  | .disputed => fact additionalSource "Rechtsgrund der Erhöhung des Vergütungsanspruchs ist streitig" .disputed

structure AdditionalSecurity where
  contract : String
  increase : Occurrence
  kind : IncreaseKind
  remuneration : Compensation
  additionalCents : Datum Nat
  linkedNetIncreaseOfTheClaim : Evidence := .unknown
  nextInstalment : Instalment
  noInterveningInstalment : Evidence := .unknown
  deriving Repr

def AdditionalSecurity.passesThreshold (s : AdditionalSecurity) (c : ConstructionContext) : Guard := .all [
  c.chapterApplies,
  inContract c s.contract additionalSource s.increase "Erhöhung des Vergütungsanspruchs",
  s.kind.qualifies c,s.remuneration.basis c s.increase.atTime additionalSource,
  fact additionalSource "Der zusätzliche Betrag ist der rechtlich ermittelte Zuwachs aus genau diesem Anlass"
    s.linkedNetIncreaseOfTheClaim,
  s.remuneration.cents.checked "Maßgebliche Gesamtvergütung vor der Erhöhung in Cent" [additionalSource] fun base =>
    s.additionalCents.checked "Erhöhung des Vergütungsanspruchs in Cent" [additionalSource] fun extra =>
      .check s!"{extra} Cent Erhöhung übersteigen zehn Prozent aus {base} Cent" (base < 10 * extra)]

def AdditionalSecurity.owed (s : AdditionalSecurity) (c : ConstructionContext) : Guard := .all [
  s.passesThreshold c,s.nextInstalment.atPayment c additionalSource,
  compatibleEvents s.increase s.nextInstalment.occasion additionalSource,
  if s.increase.atTime == s.nextInstalment.occasion.atTime then
    gap additionalSource "Reihenfolge zwischen Vergütungserhöhung und Abschlag bei gleicher Zeitmarke"
  else .check "Abschlag folgt auf die maßgebliche Vergütungserhöhung" (s.increase.atTime < s.nextInstalment.occasion.atTime),
  fact additionalSource "Seit der Vergütungserhöhung liegt keine vorrangige Abschlagszahlung vor" s.noInterveningInstalment]

def AdditionalSecurity.numerator (s : AdditionalSecurity) (c : ConstructionContext) : Option Nat :=
  if (s.owed c).established then s.additionalCents.value?.map (5 * ·) else none

/-- Statutory security in favour of the consumer. Distinct from the reverse contractual security of Absatz 4. -/
inductive Entitlement where
  | first (basis : FirstSecurity)
  | additional (basis : AdditionalSecurity)
  deriving Repr

def Entitlement.id : Entitlement → String
  | .first s => "erste Abschlagszahlung · " ++ s.instalment.occasion.name
  | .additional s => "Vergütungserhöhung · " ++ s.increase.name

def Entitlement.owed (e : Entitlement) (c : ConstructionContext) : Guard :=
  match e with
  | .first s => s.owed c
  | .additional s => s.owed c

def Entitlement.numerator (e : Entitlement) (c : ConstructionContext) : Option Nat :=
  match e with
  | .first s => s.numerator c
  | .additional s => s.numerator c

def Entitlement.dueAt : Entitlement → Tick
  | .first s => s.instalment.occasion.atTime
  | .additional s => s.nextInstalment.occasion.atTime

structure Retention where
  contract : String
  request : Occurrence
  actualRequestByContractor : Evidence := .unknown
  instalment : Instalment
  debts : List Entitlement
  securedCentsBeforeThisInstalment : Datum Nat
  accountCompleteAndNonOverlapping : Evidence := .unknown
  deriving Repr

def Retention.requested (r : Retention) (c : ConstructionContext) : Guard := .all [
  c.chapterApplies,r.instalment.atPayment c retentionSource,
  inContract c r.contract retentionSource r.request "Verlangen nach Sicherheit durch Einbehalt",
  compatibleEvents r.request r.instalment.occasion retentionSource,
  .check "Verlangen nach Einbehalt liegt bis zur betreffenden Zahlung vor" (r.request.atTime ≤ r.instalment.occasion.atTime),
  fact retentionSource "Der Unternehmer verlangt die gesetzliche Sicherheit durch Einbehalt"
    r.actualRequestByContractor]

def Retention.accountBasis (r : Retention) (c : ConstructionContext) : Guard := .all [
  r.requested c,
  fact retentionSource "Sicherheiten sind vor dieser Zahlung vollständig, einzeln und überschneidungsfrei zugeordnet"
    r.accountCompleteAndNonOverlapping,
  .check "Sicherheitsposten sind eindeutig" (r.debts.map Entitlement.id).Nodup,
  .all (r.debts.map fun e => .all [e.owed c,
    .check "Die geschuldete Sicherheit ist bei der geprüften Abschlagszahlung bereits zu leisten"
      (e.dueAt ≤ r.instalment.occasion.atTime)])]

def Retention.outstanding (r : Retention) (c : ConstructionContext) : Option Nat := do
  if !(r.accountBasis c).established then none else
    let gross ← r.debts.foldlM (fun acc e => (e.numerator c).map (acc + ·)) 0
    let prior ← r.securedCentsBeforeThisInstalment.value?
    return gross - 100 * prior

def Retention.byWithholding (r : Retention) (c : ConstructionContext) : Guard := .all [
  r.accountBasis c,
  match r.outstanding c with
  | some amount => .check s!"Die verbleibende Sicherheit beträgt {amount}/100 Cent" (0 < amount)
  | none => gap retentionSource "Gesamthöhe der geschuldeten und bereits gestellten Sicherheiten ist beziffert"]

def Retention.numeratorForThisInstalment (r : Retention) (c : ConstructionContext) : Option Nat := do
  let outstanding ← r.outstanding c
  let amount ← r.instalment.cents.value?
  return min outstanding (100 * amount)

structure Instrument where
  contract : String
  furnished : Occurrence
  beneficiary : String
  entitlement : String
  kind : WorkProgressPayments.InstrumentKind
  issuer : String
  issuerKind : WorkProgressPayments.FinancialIssuer
  authorizedInTerritorialScope : Evidence := .unknown
  legallySecuresTimelyNonDefectiveConstruction : Evidence := .unknown
  deriving Repr

def Instrument.qualifies (i : Instrument) (s : Entitlement) (c : ConstructionContext) : Guard := .all [
  s.owed c,
  inContract c i.contract instrumentSource i.furnished (match i.kind with
    | .guarantee => "Gestellte Garantie"
    | .otherPaymentPromise => "Sonstiges Zahlungsversprechen"),
  .check "Aussteller und begünstigter Verbraucher sind identifiziert und die Sicherheit betrifft denselben Anspruch"
    (!i.issuer.isEmpty && i.beneficiary == c.contract.customer && i.entitlement == s.id),
  match i.issuerKind with
  | .creditInstitution | .creditInsurer => .top
  | .other => fact instrumentSource "Aussteller ist Kreditinstitut oder Kreditversicherer" .no
  | .unknown => gap instrumentSource "Einordnung als Kreditinstitut oder Kreditversicherer"
  | .disputed => fact instrumentSource "Einordnung als Kreditinstitut oder Kreditversicherer ist streitig" .disputed,
  fact instrumentSource "Aussteller ist im Geltungsbereich des BGB zum Geschäftsbetrieb befugt"
    i.authorizedInTerritorialScope,
  fact instrumentSource "Das Zahlungsinstrument sichert die rechtzeitige Herstellung ohne wesentliche Mängel im geprüften Umfang"
    i.legallySecuresTimelyNonDefectiveConstruction]

structure AgreedInstalments where
  contract : String
  agreement : Occurrence
  effectiveAgreementOnInstalments : Evidence := .unknown
  deriving Repr

def AgreedInstalments.applies (a : AgreedInstalments) (c : ConstructionContext) : Guard := .all [
  inContract c a.contract agreedSource a.agreement "Abrede über Abschlagszahlungen",
  fact agreedSource "Die Parteien haben Abschlagszahlungen für diesen Vertrag wirksam vereinbart"
    a.effectiveAgreementOnInstalments]

structure NextInstalmentLimit where
  contract : String
  instalmentId : String
  cents : Datum Nat
  confirmedAsTheNextLegallyRelevantInstalment : Evidence := .unknown
  deriving Repr

structure ConsumerSecurityAgreement where
  contract : String
  agreement : Occurrence
  bindsConsumerToSecureAgreedRemuneration : Evidence := .unknown
  securityCents : Datum Nat
  demand : Datum Demand
  agreementOnInstalments : Datum AgreedInstalments
  next : NextInstalmentLimit
  remuneration : Compensation
  deriving Repr

def ConsumerSecurityAgreement.applies (a : ConsumerSecurityAgreement) (c : ConstructionContext) : Guard := .all [
  c.chapterApplies,inContract c a.contract ceilingSource a.agreement "Verbraucher belastende Sicherungsabrede",
  fact ceilingSource "Gerade diese Abrede verpflichtet den Verbraucher, die vereinbarte Vergütung zu sichern"
    a.bindsConsumerToSecureAgreedRemuneration,
  .any [
    a.demand.checked "Ob nach § 632a Abschläge verlangt werden" [ceilingSource] (·.statutory c ceilingSource),
    a.agreementOnInstalments.checked "Ob Abschläge vertraglich vereinbart sind" [agreedSource] (·.applies c)]]

def ConsumerSecurityAgreement.exceedsNextInstalment (a : ConsumerSecurityAgreement) (c : ConstructionContext) : Guard := .all [
  .check "Nächste Abschlagszahlung ist demselben Vertrag zugeordnet"
    (a.next.contract == c.contract.id && !a.next.instalmentId.isEmpty),
  fact ceilingSource "Die bezeichnete Zahlung ist bei der Reichweitenprüfung die nächste maßgebliche Abschlagszahlung"
    a.next.confirmedAsTheNextLegallyRelevantInstalment,
  a.securityCents.checked "Umfang der vereinbarten Verbrauchersicherheit in Cent" [ceilingSource] fun security =>
    a.next.cents.checked "Höhe der nächsten Abschlagszahlung in Cent" [ceilingSource] fun amount =>
      .check s!"{security} Cent Verbrauchersicherheit übersteigen den nächsten Abschlag von {amount} Cent" (amount < security)]

def ConsumerSecurityAgreement.exceedsTwentyPercent (a : ConsumerSecurityAgreement) (c : ConstructionContext) : Guard := .all [
  a.remuneration.basis c c.asOf ceilingSource,
  a.securityCents.checked "Umfang der vereinbarten Verbrauchersicherheit in Cent" [ceilingSource] fun security =>
    a.remuneration.cents.checked "Höhe der vereinbarten Vergütung in Cent" [ceilingSource] fun amount =>
      .check s!"{security} Cent Verbrauchersicherheit übersteigen 20 Prozent aus {amount} Cent" (amount < 5 * security)]

inductive CeilingProfile where
  | ordinaryCautious | disjunctiveWording | legislativeMaterial
  deriving Repr

private def openForInterpretation : Guard :=
  .atom ⟨"Die beiden Lesarten der Betragsgrenze nach § 650m Abs. 4 ergeben noch keine gemeinsame Entscheidung",
    .unknown,.interpretation,[ceilingSource]⟩

/-- The draft rationale in BT-Drs. 18/8486 S. 64–65 treats the fixed 20-percent share as an alternative.
    The second profile tests the disjunction of the two exceedances against the statutory wording. -/
def ConsumerSecurityAgreement.invalid (a : ConsumerSecurityAgreement) (c : ConstructionContext)
    (profile : CeilingProfile := .ordinaryCautious) : Guard :=
  let parts := [a.exceedsNextInstalment c,a.exceedsTwentyPercent c]
  let strict := Guard.any parts
  let material := Guard.all parts
  let amount := match profile with
    | .disjunctiveWording => .all [.assumed "Im Wortlautprofil genügt die Überschreitung einer der beiden Grenzen" true
          [ceilingSource],strict]
    | .legislativeMaterial => .all [.assumed "Im Materialienprofil ist die Pauschalgrenze eine Alternative nach BT-Drs. 18/8486 S. 65"
          true [ceilingSource],material]
    | .ordinaryCautious =>
      if material.established then material
      else if strict.established false then strict
      else .all (openForInterpretation :: parts.filter (fun g => !(g.established || g.established false)))
  .all [a.applies c,amount]

end GermanLegalLean.BGB.ConsumerProgressSecurity
