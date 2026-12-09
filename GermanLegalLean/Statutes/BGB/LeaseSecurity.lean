import GermanLegalLean.Statutes.BGB.ResidentialLeaseScope

namespace GermanLegalLean.BGB.LeaseSecurity

open LeaseObligationsAndRentReduction (LeaseRef LeaseContext)
open ResidentialLeaseScope (Hall)
open PerformanceBreach (Occurrence)
open Obligations (Datum)
open Std.Internal (Rat mkRat)

abbrev ceilingSource := "bgb.551.1.1.cap-on-aggregate-principal-excludes-designated-operating-costs"
abbrev installmentsSource := "bgb.551.2.1.three-equal-monthly-installments-for-money-security"
abbrev firstDueSource := "bgb.551.2.2.first-installment-due-when-tenancy-begins"
abbrev laterDueSource := "bgb.551.2.3.other-installments-due-with-next-two-rent-payments"
abbrev bankSource := "bgb.551.3.1.standard-investment-and-three-month-savings-rate"
abbrev alternativeSource := "bgb.551.3.2.parties-may-agree-another-investment"
abbrev segregationSource := "bgb.551.3.3.separation-from-landlord-assets"
abbrev ownershipSource := "bgb.551.3.3.investment-earnings-belong-to-the-tenant"
abbrev increaseSource := "bgb.551.3.4.earnings-increase-security"
abbrev dormitorySource := "bgb.551.3.5.no-statutory-interest-duty-for-student-or-youth-hall"
abbrev clauseSource := "bgb.551.4.1.adverse-departure-is-ineffective"

private def fact (src label : String) (value : Evidence) : Guard := .fact label value [src]
private def gap (src label : String) : Guard := fact src label .unknown
private def emit (id : String) (refs : List String) (subject outcome : String) (g : Guard)
    (time : Option Tick := none) : Branch String :=
  ⟨"551-" ++ id, refs, subject, outcome, g, if g.established then time else none⟩

private def observed (event : Occurrence) (atTime : Tick) (src label : String) : Guard :=
  match event.established with
  | .yes => if event.name.isEmpty then gap src (label ++ " · Ereignisbezeichnung")
    else event.observed atTime label [src]
  | e => fact src label e

structure SecurityRef where
  lease : LeaseRef
  id : String
  deriving BEq, Repr

def SecurityRef.label (r : SecurityRef) : String := r.lease.subject ++ " · " ++ r.id

def SecurityRef.applies (r : SecurityRef) (l : LeaseContext) (t : Tick) (src : String) : Guard :=
  if r.lease != l.key || r.id.isEmpty then gap src "Das Beweismittel muss genau diese Sicherheit und dieses Mietverhältnis betreffen"
  else match l.formation.established with
  | .yes => l.contract t src
  | .no => .bottom
  | e => fact src "Vertragsschluss für genau diese Sicherheit" e

inductive SecurityKind where
  | money | other | unresolved | disputed
  deriving Repr

structure SecurityCommitment where
  ref : SecurityRef
  kind : SecurityKind
  owesSecurityForTenantDuties : Evidence := .unknown
  deriving Repr

def SecurityCommitment.qualifies (s : SecurityCommitment) (l : LeaseContext) (t : Tick) (src : String) : Guard := .all [
  s.ref.applies l t src, l.residential src,
  fact src "Der Mieter muss genau diese Sicherheit dem Vermieter für seine mietvertraglichen Pflichten leisten" s.owesSecurityForTenantDuties]

def SecurityCommitment.moneyQualifies (s : SecurityCommitment) (l : LeaseContext) (t : Tick) (src : String) : Guard := .all [
  s.qualifies l t src,
  match s.kind with
  | .money => .top
  | .other => .bottom
  | .unresolved => gap src "Art der konkret geschuldeten Sicherheit"
  | .disputed => fact src "Art der Sicherheit ist streitig" .disputed]

inductive OperatingCosts where
  | separatelyDeclared (cents : Nat)
  | noneDeclared
  deriving Repr

structure MonthlyRentReview where
  security : SecurityRef
  reviewedAt : Tick
  monthlyCents : Datum Nat := .unknown
  operatingItems : Datum OperatingCosts := .unknown
  rentBasisAndItemizationsEstablished : Evidence := .unknown
  deriving Repr

def MonthlyRentReview.cap (r : MonthlyRentReview) (s : SecurityCommitment) (l : LeaseContext)
    (t : Tick) : Option Nat := do
  if r.security != s.ref || r.reviewedAt != t || !((s.qualifies l t ceilingSource).established) ||
    r.rentBasisAndItemizationsEstablished != .yes then none else do
    let rent ← r.monthlyCents.value?
    let charges ← r.operatingItems.value?
    let costs := match charges with | .separatelyDeclared cents => cents | .noneDeclared => 0
    if costs ≤ rent then some (3 * (rent - costs)) else none

def MonthlyRentReview.net (r : MonthlyRentReview) (s : SecurityCommitment) (l : LeaseContext)
    (t : Tick) (pred : Nat → Guard) : Guard :=
  if r.security != s.ref || r.reviewedAt != t then gap ceilingSource "Monatsmiete und Betriebskosten für genau diese Sicherheitsbestellung"
  else .all [s.qualifies l t ceilingSource,
    fact ceilingSource "Monatsmiete und ihre als Pauschale oder Vorauszahlung ausgewiesenen Betriebskosten sind rechtlich festgestellt"
      r.rentBasisAndItemizationsEstablished,
    r.monthlyCents.checked "Belegte auf den Monat entfallende Bruttomiete in Cent" [ceilingSource] fun rent =>
      r.operatingItems.checked "Belegte Ausweisung der Betriebskosten" [ceilingSource] fun charges =>
        let costs := match charges with | .separatelyDeclared cents => cents | .noneDeclared => 0
        .all [.check "Ausgewiesene Betriebskosten übersteigen die erfasste Monatsmiete nicht" (costs ≤ rent), pred (rent - costs)]]

structure PrincipalReview where
  security : SecurityRef
  assessedAt : Tick
  totalRequiredCents : Datum Nat := .unknown
  allCoveredCashAndNonCashSecurityIncluded : Evidence := .unknown
  deriving Repr

def PrincipalReview.withinCap (p : PrincipalReview) (s : SecurityCommitment) (l : LeaseContext)
    (t : Tick) (r : MonthlyRentReview) : Guard :=
  if p.security != s.ref || p.assessedAt != t then gap ceilingSource "Sicherheitenübersicht für genau diese Verpflichtung und diesen Prüfzeitpunkt"
  else .all [fact ceilingSource "Alle rechtlich zurechenbaren Sicherheiten sind im Gesamtbetrag ausgewiesen, Anlageerträge gesondert"
      p.allCoveredCashAndNonCashSecurityIncluded,
    r.net s l t fun net => p.totalRequiredCents.checked "Belegte insgesamt verlangte Sicherheit ohne Anlageerträge in Cent" [ceilingSource]
      fun demanded => .check s!"Verlangte Sicherheit ist höchstens dreimal {net} Cent" (demanded ≤ 3 * net)]

def principalRules (s : SecurityCommitment) (l : LeaseContext) (t : Tick)
    (r : MonthlyRentReview) (p : PrincipalReview) : List (Branch String) :=
  let cap := s!"{(r.cap s l t).getD 0} Cent"
  [emit "statutory-ceiling" [ceilingSource] s.ref.label
      (match r.cap s l t with
      | some _ => "Die gesetzliche Obergrenze des verlangten Grundbetrags beträgt " ++ cap ++ "."
      | none => "Die gesetzliche Obergrenze des verlangten Grundbetrags ist beziffert.")
      (r.net s l t fun _ => .top) (some t),
   emit "principal-within-ceiling" [ceilingSource] s.ref.label
      "Die im konkreten Umfang verlangte Sicherheit liegt innerhalb der gesetzlichen Höchstgrenze."
      (p.withinCap s l t r) (some t),
   emit "principal-exceeds-ceiling" [ceilingSource] s.ref.label
      "Der insgesamt verlangte Grundbetrag übersteigt die gesetzliche Höchstgrenze."
      (.all [r.net s l t fun _ => .top,
        if p.security == s.ref && p.assessedAt == t && p.allCoveredCashAndNonCashSecurityIncluded == .yes then
          .deny (p.withinCap s l t r)
        else gap ceilingSource "Der erfasste Betrag betrifft alle verlangten Sicherheiten dieser Vereinbarung"])
      (some t)]

/-- Missing fractional cents require an independent settlement determination. -/
def installmentShare (requiredCents : Nat) : Rat := mkRat (Int.ofNat requiredCents) 3

structure InstallmentPlan where
  security : SecurityRef
  assessedAt : Tick
  requiredCashCents : Datum Nat := .unknown
  cashPrincipalLegallyDueInThisAmount : Evidence := .unknown
  followingRentDue : Datum (Tick × Tick) := .unknown
  areImmediateNextTwoRentPayments : Evidence := .unknown
  deriving Repr

def InstallmentPlan.identifies (p : InstallmentPlan) (s : SecurityCommitment) (t : Tick) (src : String) : Guard :=
  if p.security == s.ref && p.assessedAt == t then .top else gap src "Ratenakte zu genau dieser Geldsicherheit und diesem Bezugspunkt"

def InstallmentPlan.dates (p : InstallmentPlan) (l : LeaseContext) : Guard := .all [
  fact laterDueSource "Die Termine betreffen die unmittelbar folgenden beiden monatlichen Mietzahlungen"
    p.areImmediateNextTwoRentPayments,
  p.followingRentDue.checked "Fälligkeitstermine der zwei folgenden Mietzahlungen" [laterDueSource]
    fun (second, third) => .check "Beide Mietzahlungstermine folgen dem Mietbeginn in der belegten Reihenfolge"
      (l.period.beginsAt < second && second < third)]

def installmentRules (s : SecurityCommitment) (l : LeaseContext) (t : Tick) (p : InstallmentPlan) : List (Branch String) :=
  let owed := s.moneyQualifies l t installmentsSource
  let anchored := Guard.all [owed, p.identifies s t installmentsSource]
  let installmentText := match p.requiredCashCents.value? with
    | some cents => s!"Jede der drei Teilzahlungen ist in der Modellrechnung genau {installmentShare cents} Cent."
    | none => "Der Centbetrag einer jeden Teilzahlung ist bestimmt."
  let dueDate (which : Bool) : Option Tick := p.followingRentDue.value?.map fun (second, third) => if which then second else third
  [emit "right-to-three-equal-installments" [installmentsSource] s.ref.label
      "Der Mieter darf die zu stellende Geldsicherheit in drei gleichen monatlichen Teilzahlungen leisten." owed (some t),
   emit "equal-installment-amount" [installmentsSource] s.ref.label installmentText
      (.all [anchored, fact installmentsSource "Der rechtlich verlangbare Geldbetrag dieser Sicherheit ist bestimmt"
        p.cashPrincipalLegallyDueInThisAmount,
        p.requiredCashCents.checked "Belegter Geldbetrag der rechtlich geschuldeten Sicherheit" [installmentsSource]
          fun amount => .check "Geschuldete Sicherheit ist ein positiver Centbetrag" (0 < amount)]) (some t),
   emit "first-installment-due-at-lease-start" [firstDueSource] s.ref.label
      "Die erste Teilzahlung ist zu Beginn dieses Mietverhältnisses fällig."
      (.all [owed, fact firstDueSource "Der Zeitpunkt des Mietbeginns ist für den Vertrag belegt" l.period.legallyCoversThisExtent])
      (some l.period.beginsAt),
   emit "second-installment-due-at-next-rent-payment" [laterDueSource] s.ref.label
      "Die zweite Teilzahlung ist zusammen mit der unmittelbar folgenden Mietzahlung fällig."
      (.all [anchored,p.dates l]) (dueDate true),
   emit "third-installment-due-at-following-rent-payment" [laterDueSource] s.ref.label
      "Die dritte Teilzahlung ist zusammen mit der darauf unmittelbar folgenden Mietzahlung fällig."
      (.all [anchored,p.dates l]) (dueDate false)]

inductive InvestmentChoice where
  | noDifferentAgreement (completeReview : Evidence)
  | different (security : SecurityRef) (agreed : Occurrence) (chosenForm : String) (effective : Evidence)
  | unresolved | disputed
  deriving Repr

structure DepositAdministration where
  ref : SecurityRef
  receiver : String
  transfer : Occurrence
  handedToLandlordAsThisMoneySecurity : Evidence := .unknown
  choice : InvestmentChoice := .unresolved
  hall : Option Hall := none
  deriving Repr

def DepositAdministration.receivedMoney (a : DepositAdministration) (l : LeaseContext) (t : Tick) : Guard := .all [
  a.ref.applies l t bankSource,
  .check "Empfänger der bezeichneten Geldsicherheit ist der Vermieter dieses Mietverhältnisses" (a.receiver == l.key.landlord),
  observed a.transfer t bankSource "Tatsächliche Überlassung dieser Geldsicherheit",
  fact bankSource "Der Vermieter hat diese Geldsumme als Sicherheit für das konkrete Mietverhältnis erhalten"
    a.handedToLandlordAsThisMoneySecurity]

def DepositAdministration.effectiveAlternative (a : DepositAdministration) (t : Tick) : Guard :=
  match a.choice with
  | .noDifferentAgreement full => fact alternativeSource "Keine wirksam abweichende Anlageform für diese Sicherheit" (absentEvidence full)
  | .different security made kind effective =>
      if security != a.ref then gap alternativeSource "Abweichende Anlageabrede über genau diese Sicherheit"
      else .all [observed made t alternativeSource "Vereinbarung der anderen Anlageform durch die Parteien",
        .check "Eine konkrete andere Anlageform ist bezeichnet" (!kind.isEmpty),
        fact alternativeSource "Die andere Anlageform wurde rechtlich wirksam vereinbart" effective]
  | .unresolved => gap alternativeSource "Wirksame Vereinbarung einer anderen Anlageform"
  | .disputed => fact alternativeSource "Abweichende Anlageform ist streitig" .disputed

def DepositAdministration.hallException (a : DepositAdministration) (l : LeaseContext) (t : Tick) : Guard :=
  match a.hall with
  | some proof => proof.applies l t
  | none => gap dormitorySource "Rechtlich einschlägige Einordnung als Studenten- oder Jugendwohnheim"

def DepositAdministration.noEffectiveAlternative (a : DepositAdministration) (t : Tick) : Guard :=
  match a.choice with
  | .noDifferentAgreement full => fact bankSource "Das Fehlen einer anderen wirksamen Anlageabrede ist für diese Sicherheit geprüft" full
  | .different .. =>
      let candidate := a.effectiveAlternative t
      if candidate.established then .bottom
      else if candidate.gaps.any (·.evidence == .disputed) then
        fact bankSource "Wirksame andere Anlageabrede im maßgeblichen Fall ist streitig" .disputed
      else gap bankSource "Vollständig geprüfter Ausschluss einer wirksamen alternativen Anlageform"
  | .unresolved => gap bankSource "Ausschluss einer wirksamen alternativen Anlageform"
  | .disputed => fact bankSource "Wirksame andere Anlageabrede im maßgeblichen Fall ist streitig" .disputed

def DepositAdministration.defaultBankDuty (a : DepositAdministration) (l : LeaseContext) (t : Tick) : Guard := .all [
  a.receivedMoney l t, a.noEffectiveAlternative t]

def DepositAdministration.normalRateDuty (a : DepositAdministration) (l : LeaseContext) (t : Tick) : Guard := .all [
  a.defaultBankDuty l t, .deny (a.hallException l t)]

structure CashPlacement where
  security : SecurityRef
  investment : String
  placed : Occurrence
  atCreditInstitution : Evidence := .unknown
  customaryThreeMonthSavingsRate : Evidence := .unknown
  actuallyUnderAgreedAlternative : Evidence := .unknown
  separateFromLandlordsAssets : Evidence := .unknown
  deriving Repr

def CashPlacement.qualifies (p : CashPlacement) (a : DepositAdministration) (t : Tick) (src : String) : Guard :=
  if p.security != a.ref then gap src "Anlagebeleg zu genau dieser überlassenen Geldsicherheit"
  else .all [observed p.placed t src "Tatsächliche Anlage der bezeichneten Sicherheit",
    .check "Konkrete Anlage ist identifiziert" (!p.investment.isEmpty),
    if p.placed.established == .yes && a.transfer.established == .yes then
      .check "Die Anlage wird zeitlich der tatsächlich erhaltenen Geldsicherheit zugeordnet" (a.transfer.atTime ≤ p.placed.atTime)
    else gap src "Nachgewiesene zeitliche Zuordnung von Überlassung und Anlage"]

structure EarnedProceeds where
  security : SecurityRef
  fromInvestment : String
  credited : Occurrence
  principalReceivedCents : Nat
  positiveEarnedCents : Nat
  amountActuallyEarnedOnThisSecurity : Evidence := .unknown
  recordedPrincipalIsActualDeposit : Evidence := .unknown
  deriving Repr

def EarnedProceeds.qualifies (e : EarnedProceeds) (a : DepositAdministration) (placement : Option CashPlacement)
    (t : Tick) : Guard :=
  if e.security != a.ref then gap ownershipSource "Ertrag aus genau dieser Sicherheit"
  else .all [observed e.credited t ownershipSource "Tatsächlich angefallene Anlageerträge",
    .check "Positiver Ertrag in Cent" (0 < e.positiveEarnedCents),
    fact ownershipSource "Der bezifferte Ertrag ist tatsächlich auf genau diese Sicherheit entstanden" e.amountActuallyEarnedOnThisSecurity,
    match placement with
    | some p => .all [p.qualifies a t ownershipSource,
      if e.fromInvestment == p.investment then
        if p.placed.established == .yes && e.credited.established == .yes then
          .check "Der Ertrag entsteht erst bei oder nach der konkreten Anlage" (p.placed.atTime ≤ e.credited.atTime)
        else gap ownershipSource "Zeitliche Einordnung des konkreten Ertrags"
      else gap ownershipSource "Ertrag aus der nachgewiesenen Anlage"]
    | none => gap ownershipSource "Konkrete Anlage, auf welcher der Ertrag entstanden ist"]

def EarnedProceeds.increasedCents (e : EarnedProceeds) : Nat := e.principalReceivedCents + e.positiveEarnedCents

theorem theIncreaseIsExactlyTheEarnedAmount (principal earnings : Nat) :
    (principal + earnings) - principal = earnings := by omega

def DepositAdministration.findings (a : DepositAdministration) (l : LeaseContext) (t : Tick)
    (placement : Option CashPlacement := none) (proceeds : Option EarnedProceeds := none) : List (Branch String) :=
  let residential := l.residential bankSource
  let given := Guard.all [residential,a.receivedMoney l t]
  let applied (src : String) (requirement : CashPlacement → Guard) := match placement with
    | some actual => .all [actual.qualifies a t src,requirement actual]
    | none => gap src "Konkrete Anlage der Geldsicherheit"
  let earned := match proceeds with
    | some yield => yield.qualifies a placement t
    | none => gap ownershipSource "Tatsächlich angefallene Erträge dieser Sicherheit"
  let principal := match proceeds with
    | some yield => fact increaseSource "Dem Ertrag ist der tatsächlich überlassene Grundbetrag zugeordnet" yield.recordedPrincipalIsActualDeposit
    | none => gap increaseSource "Belegter Grundbetrag und Ertrag"
  let creditTime := proceeds.map (·.credited.atTime)
  [emit "default-investment-at-credit-institution-required" [bankSource] a.ref.label
     "Für die erhaltene Geldsicherheit gilt die gesetzliche Anlage bei einem Kreditinstitut." (.all [residential,a.defaultBankDuty l t]) (some t),
   emit "customary-three-month-savings-interest-required" [bankSource] a.ref.label
     "Der Vermieter muss zum üblichen Zinssatz für Spareinlagen mit dreimonatiger Kündigungsfrist anlegen." (.all [residential,a.normalRateDuty l t]) (some t),
   emit "standard-bank-and-rate-observed" [bankSource] a.ref.label
     "Die tatsächliche Anlage beim Kreditinstitut erfüllt den geprüften gesetzlichen Zinsmaßstab."
     (.all [residential,a.normalRateDuty l t,applied bankSource fun p => .all [
       fact bankSource "Kreditinstitut ist für diese Anlage belegt" p.atCreditInstitution,
       fact bankSource "Der übliche Zinssatz für Spareinlagen mit dreimonatiger Kündigungsfrist wird eingehalten" p.customaryThreeMonthSavingsRate]]) (some t),
   emit "agreed-different-investment" [alternativeSource] a.ref.label
     "Die Parteien haben für diese Sicherheit wirksam eine andere Anlageform vereinbart." (.all [given,a.effectiveAlternative t]) (some t),
   emit "agreed-investment-was-implemented" [alternativeSource] a.ref.label
     "Die nachgewiesene Anlage entspricht der vereinbarten anderen Anlageform."
     (.all [given,a.effectiveAlternative t,applied alternativeSource fun p =>
       fact alternativeSource "Anlage entspricht genau der wirksam vereinbarten anderen Anlageform" p.actuallyUnderAgreedAlternative]) (some t),
   emit "segregation-required-for-either-investment" [segregationSource] a.ref.label
     "Die Anlage muss vom Vermögen des Vermieters getrennt erfolgen." given (some t),
   emit "segregated-placement-observed" [segregationSource] a.ref.label
     "Die erhaltene Geldsicherheit ist in der geprüften Anlage vom Vermögen des Vermieters getrennt."
     (.all [given,applied segregationSource fun p => fact segregationSource "Tatsächliche Vermögenstrennung für diese Anlage" p.separateFromLandlordsAssets]) (some t),
   emit "actual-interest-or-other-yield-belongs-to-tenant" [ownershipSource] a.ref.label
     "Die tatsächlich erzielten Erträge aus der Anlage dieser Geldsumme stehen dem Mieter zu." (.all [given,earned]) creditTime,
   emit "earned-proceeds-increase-security" [increaseSource,ownershipSource] a.ref.label
     (match proceeds with
      | some yield => s!"Die Erträge erhöhen die konkret überlassene Sicherheit auf {yield.increasedCents} Cent."
       | none => "Die nachgewiesenen Anlageerträge erhöhen diese Sicherheit.")
     (.all [given,earned,principal]) creditTime,
   emit "hall-landlord-exempt-from-interest-duty" [dormitorySource] a.ref.label
     "Für den Wohnraum im Studenten- oder Jugendwohnheim besteht die gesetzliche Verzinsungspflicht für diese Sicherheit nicht."
     (.all [given,a.hallException l t]) (some t)]

inductive DepositProtection where
  | principalCeiling | installments | investmentAndInterest | segregation | proceeds
  deriving Repr

def DepositProtection.label : DepositProtection → String
  | .principalCeiling => "Höchstgrenze"
  | .installments => "Teilzahlungsrecht und Fälligkeit"
  | .investmentAndInterest => "Anlage und Zins"
  | .segregation => "Vermögenstrennung"
  | .proceeds => "Ertragszuordnung und Erhöhung der Sicherheit"

structure AdverseTerm where
  security : SecurityRef
  clause : String
  reviewedAt : Tick
  changes : DepositProtection
  actuallyAgreedAndApplicable : Evidence := .unknown
  legallyHarmsTenantComparedToApplicableStatute : Evidence := .unknown
  deriving Repr

def AdverseTerm.ineffective (p : AdverseTerm) (s : SecurityCommitment) (l : LeaseContext) (t : Tick) : Guard :=
  if p.security != s.ref || p.reviewedAt != t then gap clauseSource "Klauselprüfung für genau diese Sicherheit"
  else .all [s.qualifies l t clauseSource,
    (match p.changes with | .installments => s.moneyQualifies l t clauseSource | _ => .top),
    .check "Die konkrete Klausel ist bezeichnet" (!p.clause.isEmpty),
    fact clauseSource "Die abweichende Vereinbarung ist für genau diese Sicherheit tatsächlich getroffen" p.actuallyAgreedAndApplicable,
    fact clauseSource "Die Abweichung vom einschlägigen gesetzlichen Schutz wirkt rechtlich zum Nachteil des Mieters"
      p.legallyHarmsTenantComparedToApplicableStatute]

def adverseRule (p : AdverseTerm) (s : SecurityCommitment) (l : LeaseContext) (t : Tick) : Branch String :=
  emit "tenant-detrimental-departure-ineffective" [clauseSource] (s.ref.label ++ " · " ++ p.clause)
    s!"Die zum Nachteil des Mieters getroffene Abweichung zu {p.changes.label} ist unwirksam."
    (p.ineffective s l t) (some t)

namespace Examples

private def leaseKey : LeaseRef := ⟨"Wohnraummiete D37", "Wohnung D", "Lena", "Yusuf"⟩
private def lease : LeaseContext := ⟨leaseKey,⟨"Wohnraummiete wirksam geschlossen",10,.yes⟩,
  ⟨20,none,100,.yes⟩,100,.residential,.yes,.yes,.yes⟩
private def when : Tick := 85
private def security : SecurityRef := ⟨leaseKey,"Mietsicherheit K37"⟩
private def foreignSecurity : SecurityRef := ⟨leaseKey,"Mietsicherheit K38"⟩
private def cash : SecurityCommitment := ⟨security,.money,.yes⟩
private def other : SecurityCommitment := ⟨security,.other,.yes⟩
private def rent : MonthlyRentReview := ⟨security,when,.found 85000,.found (.separatelyDeclared 15000),.yes⟩
private def owed : PrincipalReview := ⟨security,when,.found 210000,.yes⟩
private def plan : InstallmentPlan := ⟨security,when,.found 209999,.yes,.found (50,80),.yes⟩
private def standard : DepositAdministration := ⟨security,leaseKey.landlord,⟨"Geldsicherheit überlassen",20,.yes⟩,.yes,
  .noDifferentAgreement .yes,some ⟨⟨leaseKey,when⟩,.other,.yes⟩⟩
private def student : DepositAdministration := {standard with hall := some ⟨⟨leaseKey,when⟩,.student,.yes⟩}
private def alternate : DepositAdministration := {standard with choice := .different security ⟨"Anlagevertrag",11,.yes⟩ "Separater Fonds" .yes}
private def placement : CashPlacement := ⟨security,"Verwahrdepot V37",⟨"Sicherheit tatsächlich angelegt",23,.yes⟩,.yes,.yes,.no,.yes⟩
private def differentlyPlaced : CashPlacement := {placement with atCreditInstitution := .no, actuallyUnderAgreedAlternative := .yes}
private def earnings : EarnedProceeds := ⟨security,placement.investment,⟨"Zinsertrag gutgeschrieben",84,.yes⟩,210000,600,.yes,.yes⟩
private def term : AdverseTerm := ⟨security,"Raten werden ausgeschlossen",when,.installments,.yes,.yes⟩

private def result (rs : List (Branch String)) (id : String) : Guard :=
  (rs.find? (·.id == ("551-" ++ id))).map (·.guard) |>.getD .bottom

private def eventAt (rs : List (Branch String)) (id : String) : Option Tick :=
  (rs.find? (·.id == ("551-" ++ id))) >>= (·.eventAt)

private def openGuard (g : Guard) : Bool := !g.established && !g.established false

theorem onlySeparatelyDeclaredOperatingCostsReduceTheCeiling :
    rent.cap cash lease when = some 210000 ∧
    ({rent with operatingItems := .found .noneDeclared} : MonthlyRentReview).cap cash lease when = some 255000 ∧
    (owed.withinCap cash lease when rent).established = true ∧
    (({owed with totalRequiredCents := .found 210001} : PrincipalReview).withinCap other lease when rent).established false = true ∧
    openGuard (owed.withinCap cash lease when {rent with operatingItems := .unknown}) = true := by decide

theorem ceilingCoversAggregatePrincipalWithoutAttributingForeignEvidence :
    (result (principalRules other lease when rent {owed with totalRequiredCents := .found 230000}) "principal-exceeds-ceiling").established = true ∧
    openGuard (result (principalRules cash lease when rent {owed with security := foreignSecurity}) "principal-exceeds-ceiling") = true ∧
    openGuard (result (principalRules cash lease when rent {owed with allCoveredCashAndNonCashSecurityIncluded := .unknown}) "principal-exceeds-ceiling") = true := by decide

theorem cashSharesAndTheThreeNamedPaymentTimesAreSeparate :
    installmentShare 209999 * 3 == mkRat 209999 1 ∧
    (result (installmentRules cash lease when plan) "right-to-three-equal-installments").established = true ∧
    (result (installmentRules other lease when plan) "right-to-three-equal-installments").established false = true ∧
    eventAt (installmentRules cash lease when plan) "first-installment-due-at-lease-start" = some 20 ∧
    eventAt (installmentRules cash lease when plan) "second-installment-due-at-next-rent-payment" = some 50 ∧
    eventAt (installmentRules cash lease when plan) "third-installment-due-at-following-rent-payment" = some 80 ∧
    openGuard (result (installmentRules cash lease when {plan with followingRentDue := .unknown})
      "third-installment-due-at-following-rent-payment") = true := by decide

theorem standardAndAgreedInvestmentRoutesLeaveSegregationIntact :
    (result (standard.findings lease when (some placement)) "standard-bank-and-rate-observed").established = true ∧
    (result (alternate.findings lease when (some differentlyPlaced)) "agreed-investment-was-implemented").established = true ∧
    (result (alternate.findings lease when (some differentlyPlaced)) "default-investment-at-credit-institution-required").established false = true ∧
    (result (alternate.findings lease when (some {differentlyPlaced with separateFromLandlordsAssets := .no})) "segregated-placement-observed").established false = true ∧
    (result (alternate.findings lease when (some differentlyPlaced)) "segregation-required-for-either-investment").established = true ∧
    openGuard (({alternate with choice := .different foreignSecurity ⟨"Fremde Anlageentscheidung",11,.yes⟩ "Fonds" .no} : DepositAdministration).defaultBankDuty lease when) = true := by decide

theorem hallExemptsInterestDutyAndRetainsTenantOwnershipOfActualEarnings :
    (student.normalRateDuty lease when).established false = true ∧
    (result (student.findings lease when (some placement) (some earnings)) "hall-landlord-exempt-from-interest-duty").established = true ∧
    (result (student.findings lease when (some placement) (some earnings)) "segregation-required-for-either-investment").established = true ∧
    (result (student.findings lease when (some placement) (some earnings)) "actual-interest-or-other-yield-belongs-to-tenant").established = true ∧
    eventAt (student.findings lease when (some placement) (some earnings)) "earned-proceeds-increase-security" = some 84 ∧
    earnings.increasedCents = 210600 ∧ (owed.withinCap cash lease when rent).established = true := by decide

theorem actualReceiptYieldsAndPurchaserIdentityAreDistinctPreconditions :
    openGuard (({standard with transfer := ⟨"Platzhalter",98,.unknown⟩} : DepositAdministration).receivedMoney lease when) = true ∧
    openGuard (result (standard.findings lease when (some placement) (some {earnings with fromInvestment := "Fremde Geldanlage"}))
      "actual-interest-or-other-yield-belongs-to-tenant") = true ∧
    openGuard (result (standard.findings lease when (some placement) (some {earnings with recordedPrincipalIsActualDeposit := .unknown}))
      "earned-proceeds-increase-security") = true ∧
    (result (standard.findings lease when (some placement) (some {earnings with recordedPrincipalIsActualDeposit := .unknown}))
      "actual-interest-or-other-yield-belongs-to-tenant").established = true := by decide

theorem adverseInstallmentWaiverRequiresTheSameResidentialCashSecurity :
    (term.ineffective cash lease when).established = true ∧
    (term.ineffective other lease when).established false = true ∧
    (term.ineffective cash {lease with kind := .nonResidentialRooms} when).established false = true ∧
    openGuard (({term with security := foreignSecurity} : AdverseTerm).ineffective cash lease when) = true ∧
    openGuard (({term with legallyHarmsTenantComparedToApplicableStatute := .unknown} : AdverseTerm).ineffective cash lease when) = true := by decide

private def demo (id description : String) (findings : List (Branch String)) : PackageCase :=
  ⟨"LS-" ++ id,description,findings,some when,[],[]⟩

def cases : List PackageCase := [
  demo "KAPPUNG-AUSGEWIESENE-KOSTEN" "Von 850 Euro Monatsmiete entfallen 150 Euro auf ausgewiesene Betriebskosten. Verlangte 2.100 Euro erreichen die Höchstgrenze."
    (principalRules cash lease when rent owed),
  demo "KAPPUNG-KOSTEN-NICHT-AUSGEWIESEN" "Keine als Pauschale oder Vorauszahlung ausgewiesenen Betriebskosten. Daher bildet die volle Monatsmiete den Ausgangsbetrag."
    (principalRules cash lease when {rent with operatingItems := .found .noneDeclared} {owed with totalRequiredCents := .found 255000}),
  demo "KAPPUNG-GESAMTSICHERHEIT" "Für Wohnraum wird eine Sicherheit außerhalb der Geldsumme verlangt. Die Gesamthöhe von 2.300 Euro kann die Grenze überschreiten."
    (principalRules other lease when rent {owed with totalRequiredCents := .found 230000}),
  demo "KAPPUNG-BETRIEBSKOSTEN-OFFEN" "Die rechtlich ausgewiesenen Betriebskosten fehlen in der Akte."
    (principalRules cash lease when {rent with operatingItems := .unknown} owed),
  demo "RATEN-UND-FAELLIGKEIT" "Eine Geldsumme ist geschuldet. Drei gleich große rechnerische Teilbeträge und die Fälligkeiten sind Gegenstand der Prüfung."
    (installmentRules cash lease when plan),
  demo "RATEN-SPAETERE-TERMINE-OFFEN" "Das Recht auf Teilzahlungen besteht. Die späteren Mietzahlungstermine sind noch ungeklärt."
    (installmentRules cash lease when {plan with followingRentDue := .unknown}),
  demo "KEINE-GELDSICHERHEIT" "Die geschuldete Sicherheit ist keine Geldsumme."
    (installmentRules other lease when plan),
  demo "KREDITINSTITUT-GETRENNT-ERTRAEGE" "Tatsächlich erhaltene Geldsicherheit ist bei einem Kreditinstitut zu üblichem Zinssatz getrennt angelegt. Belegte Erträge erhöhen den Betrag."
    (standard.findings lease when (some placement) (some earnings)),
  demo "ANLAGEFORM-ABWEICHEND" "Die Vertragsparteien haben wirksam eine bestimmte andere Anlageform vereinbart und die Gelder getrennt angelegt."
    (alternate.findings lease when (some differentlyPlaced)),
  demo "VERMOEGEN-VERMISCHT" "Auch die wirksam abweichende Anlageform unterliegt der Vermögenstrennung. Die tatsächliche Anlage ist vermischt."
    (alternate.findings lease when (some {differentlyPlaced with separateFromLandlordsAssets := .no})),
  demo "ERTRAG-FREMDE-ANLAGE" "Ein ausgewiesener Ertrag ist einer anderen Geldanlage zugeordnet."
    (standard.findings lease when (some placement) (some {earnings with fromInvestment := "Anderes Depot"})),
  demo "STUDENTENWOHNHEIM-ZINS-UND-TRENNUNG" "Ein Studentenzimmer ist im Studentenwohnheim belegt. Aus der tatsächlich getrennt angelegten Sicherheit sind Erträge entstanden."
    (student.findings lease when (some placement) (some earnings)),
  demo "WOHNHEIM-RECHTLICH-OFFEN" "Die rechtliche Wohnheimeinordnung ist nicht geklärt."
    (({standard with hall := none} : DepositAdministration).findings lease when (some placement) (some earnings)),
  demo "KLAUSEL-NACHTEILIG" "Die konkret vereinbarte Klausel schließt die Teilzahlungen bei einer Geldsicherheit zugunsten des Vermieters aus."
    [adverseRule term cash lease when],
  demo "KLAUSEL-NACHTEIL-OFFEN" "Die für genau diese Sicherheit vereinbarte Abweichung ist bekannt. Ihre nachteilige Wirkung bleibt ungeklärt."
    [adverseRule {term with legallyHarmsTenantComparedToApplicableStatute := .unknown} cash lease when]]

end Examples

def package : Package := ⟨"lease-security", "Begrenzung, Teilzahlungen und Anlage der Mietsicherheit nach § 551 BGB", Examples.cases⟩

end GermanLegalLean.BGB.LeaseSecurity
