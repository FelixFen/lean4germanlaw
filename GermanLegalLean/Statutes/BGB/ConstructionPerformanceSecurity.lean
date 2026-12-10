import GermanLegalLean.Statutes.BGB.ConstructionMortgageClaim

namespace GermanLegalLean.BGB.ConstructionPerformanceSecurity

open AvoidanceGrounds (Moment Observation)
open ConstructionMortgageClaim (ConstructionBasis)
open Obligations (Datum)
open WorkContracts (Review WorkRef fact gap)

abbrev demandSource := "bgb.650f.1.1.security-for-unpaid-remuneration-and-additional-orders"
abbrev tenPercentSource := "bgb.650f.1.1.ancillary-claims-at-ten-percent"
abbrev replacementSource := "bgb.650f.1.2.substitute-claims"
abbrev continuingSource := "bgb.650f.1.3.performance-or-acceptance-does-not-bar-security"
abbrev setoffSource := "bgb.650f.1.4.offset-only-if-undisputed-or-final"
abbrev reservationSource := "bgb.650f.1.5.restricted-revocation-reservation"
abbrev instrumentSource := "bgb.650f.2.1.eligible-institution-guarantee-or-payment-promise"
abbrev bankPaymentSource := "bgb.650f.2.2.qualified-payment-by-security-provider"
abbrev reimbursementSource := "bgb.650f.3.1.usual-costs-with-annual-two-percent-cap"
abbrev objectionCostsSource := "bgb.650f.3.2.no-reimbursement-for-unfounded-objections"
abbrev mortgageSource := "bgb.650f.4.1.obtained-security-excludes-overlapping-mortgage-claim"
abbrev stopSource := "bgb.650f.5.1.withhold-work-after-fruitless-period"
abbrev terminateSource := "bgb.650f.5.1.terminate-after-fruitless-period"
abbrev wagesSource := "bgb.650f.5.2.remuneration-less-statutory-credits"
abbrev estimateSource := "bgb.650f.5.3.five-percent-of-unrendered-remuneration"
abbrev publicSource := "bgb.650f.6.1.1.public-customer-without-insolvency"
abbrev consumerSource := "bgb.650f.6.1.2.consumer-in-protected-construction-or-development-contract"
abbrev managerSource := "bgb.650f.6.2.financing-manager-exception"
abbrev invalidClauseSource := "bgb.650f.7.1.nonconforming-agreement-invalid"

def sameTime (a b : Moment) : Bool := a.noLaterThan b && b.noLaterThan a

inductive ProtectedContract where
  | consumerConstruction (legallyUnder650i : Evidence)
  | development (legallyUnder650u : Evidence)
  | otherConfirmed | unknown | disputed
  deriving Repr

def ProtectedContract.qualifies : ProtectedContract → Guard
  | .consumerConstruction e => fact consumerSource "Es liegt ein Verbraucherbauvertrag nach § 650i vor" e
  | .development e => fact consumerSource "Es liegt ein Bauträgervertrag nach § 650u vor" e
  | .otherConfirmed => .bottom
  | .unknown => gap consumerSource "Der Vertrag ist im Umfang des Verbraucherausschlusses eingeordnet"
  | .disputed => fact consumerSource "Die für den Verbraucherausschluss maßgebliche Vertragsart ist streitig" .disputed

structure Regime where
  basis : ConstructionBasis
  publicLawEntity : Evidence := .unknown
  separatePublicEstate : Evidence := .unknown
  insolvencyLegallyUnavailable : Evidence := .unknown
  customerConsumer : Evidence := .unknown
  protectedContract : ProtectedContract := .unknown
  authorizedFinancingManager : Evidence := .unknown
  actuallyManagedByThatPerson : Evidence := .unknown
  deriving Repr

def Regime.publicExcluded (g : Regime) (r : Review) : Guard := .all [
  g.basis.applies r,
  .any [fact publicSource "Besteller ist juristische Person des öffentlichen Rechts" g.publicLawEntity,
    fact publicSource "Besteller ist öffentlich-rechtliches Sondervermögen" g.separatePublicEstate],
  fact publicSource "Insolvenzverfahren über das Vermögen gerade dieses Bestellers ist unzulässig"
    g.insolvencyLegallyUnavailable]

def Regime.privateBase (g : Regime) (r : Review) : Guard := .all [
  g.basis.applies r,fact consumerSource "Besteller handelt für diesen Vertrag als Verbraucher" g.customerConsumer,
  g.protectedContract.qualifies]

def Regime.managerException (g : Regime) (r : Review) : Guard := .all [
  g.privateBase r,
  fact managerSource "Baubetreuer ist für die Verfügung über die Finanzierungsmittel des Bestellers ermächtigt"
    g.authorizedFinancingManager,
  fact managerSource "Gerade dieser Baubetreuer betreut das bezeichnete Bauvorhaben" g.actuallyManagedByThatPerson]

def Regime.consumerExcluded (g : Regime) (r : Review) : Guard :=
  .all [g.privateBase r,.deny (g.managerException r)]

def Regime.applies (g : Regime) (r : Review) : Guard :=
  .all [g.basis.applies r,.deny (.any [g.publicExcluded r,g.consumerExcluded r])]

inductive ComponentKind where
  | original
  | additional (order : String)
  | substitute (formerClaim : String)
  deriving Repr

structure FeeComponent where
  ref : WorkRef
  demand : String
  item : String
  basis : ComponentKind
  entitlementLegallyVerified : Evidence := .unknown
  unpaidCents : Datum Nat := .unknown
  deriving Repr

def FeeComponent.qualified (p : FeeComponent) (demand : String) (r : Review) : Guard :=
  let source := match p.basis with | .substitute _ => replacementSource | _ => demandSource
  .all [r.inCase p.ref source,.check "Vergütungsteil gehört zu dieser Sicherungsforderung"
      (p.demand == demand && !p.item.isEmpty),
    match p.basis with
    | .original => fact source "Vergütung dieses Werkvertrages ist vereinbart" p.entitlementLegallyVerified
    | .additional order => .all [.check "Zugeordneter Zusatzauftrag ist bezeichnet" !order.isEmpty,
        fact source "Die Vergütung aus dem bezeichneten Zusatzauftrag ist vereinbart" p.entitlementLegallyVerified]
    | .substitute previous => .all [.check "Ursprünglicher Vergütungsanspruch ist bezeichnet" !previous.isEmpty,
        fact source "Der bezeichnete Anspruch tritt an die Stelle dieser Vergütung" p.entitlementLegallyVerified]]

structure Offset where
  contract : WorkRef
  securityDemand : String
  claim : String
  assessedAt : Moment
  canLegallySetOffAgainstThisFee : Evidence := .unknown
  undisputed : Evidence := .unknown
  establishedByFinalDecision : Evidence := .unknown
  cents : Datum Nat := .unknown
  deriving Repr

def Offset.counts (o : Offset) (demand : String) (r : Review) : Guard :=
  if o.contract != r.ref || o.securityDemand != demand || o.claim.isEmpty || !sameTime o.assessedAt r.asOf then
    gap setoffSource "Gegenforderung und Aufrechnungslage sind für denselben Vergütungsanspruch und Prüfzeitpunkt beurteilt"
  else .all [
    fact setoffSource "Der Besteller kann mit der bezeichneten Gegenforderung gegen diese Vergütung aufrechnen"
      o.canLegallySetOffAgainstThisFee,
    .any [fact setoffSource "Gegenforderung ist unstreitig" o.undisputed,
      fact setoffSource "Gegenforderung ist rechtskräftig festgestellt" o.establishedByFinalDecision]]

def Offset.deduction (o : Offset) (demand : String) (r : Review) : Option Nat :=
  let qualifies := o.counts demand r
  if qualifies.established then o.cents.value?
  else if qualifies.established false then some 0 else none

structure SecurityDemand where
  id : String
  parts : List FeeComponent
  offsets : List Offset
  amountsOutstandingBeforeOffsets : Evidence := .unknown
  feeAndOffsetFileComplete : Evidence := .unknown
  performanceRemainsDemandable : Evidence := .unknown
  acceptedWork : Evidence := .unknown
  deriving Repr

def SecurityDemand.basis (d : SecurityDemand) (g : Regime) (r : Review) : Guard :=
  let items := d.parts.map (·.item)
  let claims := d.offsets.map (·.claim)
  let replacedClaims := d.parts.filterMap fun item => match item.basis with
    | .substitute previous => some previous
    | _ => none
  .all [g.applies r,.check "Sicherungsforderung und getrennte Vergütungsposten sind eindeutig bezeichnet"
      (!d.id.isEmpty && !items.isEmpty && items.length == items.eraseDups.length && claims.length == claims.eraseDups.length),
    .check "Eine durch einen anderen Anspruch ersetzte Vergütungsposition wird nicht nochmals als eigener Posten gesichert"
      (replacedClaims.length == replacedClaims.eraseDups.length && replacedClaims.all (fun id => !items.contains id)),
    .all (d.parts.map (·.qualified d.id r)),
    fact demandSource "Die Eingabeposten sind ausstehende Vergütung vor Anrechnung der gesondert geprüften Gegenforderungen"
      d.amountsOutstandingBeforeOffsets,
    fact setoffSource "Vergütungskomponenten und Gegenforderungen sind vollständig und überschneidungsfrei geprüft"
      d.feeAndOffsetFileComplete]

def SecurityDemand.netPrincipal (d : SecurityDemand) (g : Regime) (r : Review) : Option Nat := do
  if !(d.basis g r).established then none else
    let fees ← d.parts.mapM (·.unpaidCents.value?)
    let credits ← d.offsets.mapM (·.deduction d.id r)
    return fees.sum - credits.sum

/-- Amount in hundredths of a cent, so no monetary rounding is assumed. -/
def SecurityDemand.totalHundredths (d : SecurityDemand) (g : Regime) (r : Review) : Option Nat :=
  (d.netPrincipal g r).map (· * 110)

def SecurityDemand.demandable (d : SecurityDemand) (g : Regime) (r : Review) : Guard := .all [
  d.basis g r,
  match d.netPrincipal g r with
  | some amount => .check "Nach den gesetzlich zu berücksichtigenden Gegenforderungen ist Vergütung offen" (0 < amount)
  | none => gap demandSource "Offene Vergütung und gesetzlich zu berücksichtigende Gegenforderungen sind betragsmäßig ermittelt"]

def SecurityDemand.despitePerformance (d : SecurityDemand) (g : Regime) (r : Review) : Guard := .all [
  d.demandable g r,
  .any [fact continuingSource "Besteller kann Erfüllung verlangen" d.performanceRemainsDemandable,
    fact continuingSource "Besteller hat das Werk abgenommen" d.acceptedWork]]

inductive Provider where
  | otherAllowedSecurity (legallyAdmissibleKind : Evidence)
  | bank (authorizedHere : Evidence)
  | creditInsurer (authorizedHere : Evidence)
  | other | unknown | disputed
  deriving Repr

def Provider.instrument (p : Provider) : Guard :=
  match p with
  | .bank authorized => fact instrumentSource "Kreditinstitut ist im Geltungsbereich zum Geschäftsbetrieb befugt" authorized
  | .creditInsurer authorized => fact instrumentSource "Kreditversicherer ist im Geltungsbereich zum Geschäftsbetrieb befugt" authorized
  | .unknown => gap instrumentSource "Anbieter ist als gesetzlich erfasstes Institut eingeordnet"
  | .disputed => fact instrumentSource "Betriebsbefugnis oder Institutsart ist streitig" .disputed
  | _ => .bottom

inductive PromiseKind where
  | guarantee | otherPaymentPromise | other | unknown | disputed
  deriving Repr

inductive Revocation where
  | noneConfirmed
  | subjectTo (onlyMaterialDeterioration : Evidence) (onlyUnrenderedAtAccess : Evidence)
  | unknown | disputed
  deriving Repr

def Revocation.acceptable : Revocation → Guard
  | .noneConfirmed => .top
  | .subjectTo event extent => .all [
      fact reservationSource "Widerruf setzt wesentliche Verschlechterung der Vermögensverhältnisse des Bestellers voraus" event,
      fact reservationSource "Widerruf erfasst nur Bauleistungen, die bei Zugang der Widerrufserklärung noch nicht erbracht sind" extent]
  | .unknown => gap reservationSource "Vorbehalt und sein rechtlich zulässiger Umfang sind geprüft"
  | .disputed => fact reservationSource "Widerrufsvorbehalt ist streitig" .disputed

structure Instrument where
  contract : WorkRef
  demand : String
  id : String
  providerId : String
  provider : Provider
  promise : PromiseKind
  offered : Observation
  appliesToThisSecurityDemand : Evidence := .unknown
  amountCents : Datum Nat := .unknown
  revocation : Revocation := .unknown
  deriving Repr

def Instrument.linked (s : Instrument) (d : SecurityDemand) (r : Review) (source : String) : Guard := .all [
  r.inCase s.contract source,
  .check "Bezeichnetes Sicherungsmittel und Sicherungsgeber sind zur Sicherungsforderung identifiziert"
    (s.demand == d.id && !s.id.isEmpty && !s.providerId.isEmpty),
  s.offered.seen r.asOf "Die bezeichnete Sicherheit ist dem Fall zugeordnet angeboten" [source],
  fact source "Das Sicherungsmittel dient rechtlich dieser Sicherungsforderung" s.appliesToThisSecurityDemand]

def Instrument.bankRoute (s : Instrument) (d : SecurityDemand) (g : Regime) (r : Review) : Guard := .all [
  g.applies r,s.linked d r instrumentSource,s.provider.instrument,
  match s.promise with
  | .guarantee | .otherPaymentPromise => .top
  | .other => .bottom
  | .unknown => gap instrumentSource "Garantie oder sonstiges Zahlungsversprechen ist festgestellt"
  | .disputed => fact instrumentSource "Einordnung des Zahlungsversprechens ist streitig" .disputed]

def Instrument.sufficient (s : Instrument) (d : SecurityDemand) (g : Regime) (r : Review) : Guard := .all [
  d.demandable g r,
  match s.provider with
  | .otherAllowedSecurity legal => .all [s.linked d r demandSource,
      fact demandSource "Die andere konkrete Sicherheitsform ist rechtlich zulässig" legal]
  | _ => s.bankRoute d g r,
  s.revocation.acceptable,
  match s.amountCents.value?,d.totalHundredths g r with
  | some covers,some total => .check "Das Sicherungsmittel deckt den gesamten geforderten Betrag" (covers * 100 ≥ total)
  | _,_ => gap demandSource "Deckungsbetrag und verlangte Sicherheit werden verglichen"]

inductive PayAuthority where
  | acknowledged (byCustomer : Evidence)
  | provisionalJudgment (identifiesThisAward : Evidence) (enforcementMayStart : Evidence)
  | unknown | disputed
  deriving Repr

structure BankPayment where
  contract : WorkRef
  instrument : String
  demand : String
  provider : String
  linkedAuthority : PayAuthority
  amountCents : Datum Nat := .unknown
  concernsOnlyRecognizedOrAwardedClaim : Evidence := .unknown
  deriving Repr

def BankPayment.allows (p : BankPayment) (s : Instrument) (d : SecurityDemand) (g : Regime) (r : Review) : Guard := .all [
  s.bankRoute d g r,
  .check "Auszahlung betrifft die Garantiesicherheit und genau die von ihr erfasste Vergütung"
    (p.contract == r.ref && p.instrument == s.id && p.demand == d.id && p.provider == s.providerId),
  fact bankPaymentSource "Der Auszahlungsumfang ist der anerkannten oder titulierten Vergütung rechtlich zugeordnet"
    p.concernsOnlyRecognizedOrAwardedClaim,
  (match p.linkedAuthority with
  | .acknowledged e => fact bankPaymentSource "Der Besteller hat gerade diesen Vergütungsanspruch anerkannt" e
  | .provisionalJudgment judgment enforceable => .all [
      fact bankPaymentSource "Vorläufig vollstreckbares Leistungsurteil betrifft diese Vergütung" judgment,
      fact bankPaymentSource "Die gesetzlichen Voraussetzungen für den Beginn der Vollstreckung liegen vor" enforceable]
  | .unknown => gap bankPaymentSource "Anerkenntnis oder vorläufig vollstreckbares Urteil mit Vollstreckungsvoraussetzungen"
  | .disputed => fact bankPaymentSource "Anknüpfender Zahlungsgrund ist streitig" .disputed),
  match p.amountCents.value?,s.amountCents.value? with
  | some amount,some cap => .check "Auszahlung bleibt innerhalb der übernommenen Sicherheit" (0 < amount && amount ≤ cap)
  | _,_ => gap bankPaymentSource "Zahlungsbetrag und Deckung sind beziffert"]

structure Divergence where
  ref : WorkRef
  id : String
  agreed : Observation
  deviatingFromOneOfFirstFiveParagraphs : Evidence := .unknown
  deriving Repr

def Divergence.invalid (v : Divergence) (g : Regime) (r : Review) : Guard := .all [
  g.applies r,r.inCase v.ref invalidClauseSource,
  .check "Abweichende Vereinbarung ist bezeichnet" !v.id.isEmpty,
  v.agreed.seen r.asOf "Die Vereinbarung ist getroffen" [invalidClauseSource],
  fact invalidClauseSource "Die konkret geprüfte Vereinbarung weicht von § 650f Absätzen 1 bis 5 ab"
    v.deviatingFromOneOfFirstFiveParagraphs]

end GermanLegalLean.BGB.ConstructionPerformanceSecurity
