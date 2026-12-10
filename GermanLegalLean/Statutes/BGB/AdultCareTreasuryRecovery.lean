import GermanLegalLean.Statutes.BGB.AdultCareRemuneration
import GermanLegalLean.Statutes.BGB.Deadlines

namespace GermanLegalLean.BGB.AdultCareTreasuryRecovery

open AdultCareAppointment (CaseEvent CaseRef)
open AdultCareApprovalProcedure (before)
open AdultCareDepositBlocking (verifiedAt verifiedEvent)
open AdultCareRemuneration (PaymentKey PaymentReview volunteerRegimeId)
open AdultCareTransactionApprovals (fact gap report)
open Obligations (Datum)

abbrev treasuryId := "bgb.1879.1.volunteer-expense-claim-against-treasury"
abbrev indigenceId := "bgb.1880.1.1.deemed-indigence-for-this-claim"
abbrev unavailableId := "bgb.1880.1.1.no-deployable-assets-for-payment"
abbrev incompleteId := "bgb.1880.1.1.partial-payment-from-assets"
abbrev installmentsId := "bgb.1880.1.1.payment-from-assets-only-by-installments"
abbrev assetsId := "bgb.1880.2.1.asset-use-under-social-law"
abbrev transferId := "bgb.1881.1.subrogation-only-to-extent-satisfied"
abbrev estateId := "bgb.1881.2.heir-liability-capped-at-estate-at-death"
abbrev baseProtectionId := "bgb.1881.2.corresponding-basic-estate-protection"
abbrev carerProtectionId := "bgb.1881.2.corresponding-carer-estate-protection"
abbrev hardshipId := "bgb.1881.2.corresponding-estate-hardship-protection"
abbrev expiryId := "bgb.1881.2.corresponding-extinction-period"
abbrev heirAssetsId := "bgb.1881.2.resident-asset-use-rule-excluded-for-heir"

inductive ExpenseKind where
  | advance | actualExpenses | flatAllowance
  deriving BEq, Repr

def ExpenseKind.label : ExpenseKind → String
  | .advance => "Vorschuss nach § 1877 Absatz 1"
  | .actualExpenses => "Aufwendungsersatz nach § 1877"
  | .flatAllowance => "Aufwandspauschale nach § 1878"

structure ClaimKey where
  officeAndServices : PaymentKey
  name : String
  kind : ExpenseKind
  deriving BEq, Repr

inductive BalanceSnapshot where
  | atAssessment
  | immediatelyBefore (paymentReference : String)
  deriving BEq, Repr

/-- Der im Sachverhalt bereits rechtlich bestimmte offene Betrag, bezogen auf
    genau eine Anspruchsposition und einen festgestellten Stand. -/
structure ExpenseClaim where
  review : PaymentReview
  key : ClaimKey
  checkedAt : Tick
  snapshot : BalanceSnapshot
  outstandingCents : Datum Nat := .unknown
  establishedUnderClaimBasis : Evidence := .unknown
  deriving Repr

def ExpenseClaim.context (c : ExpenseClaim) : CaseRef := c.review.care.context
def ExpenseClaim.holder (c : ExpenseClaim) : String := c.review.office.order.holder

def ExpenseClaim.identified (c : ExpenseClaim) (source : String) : Guard :=
  if c.key.officeAndServices != c.review.key then
    gap source "Anspruchsposition ist dem konkret festgestellten Amt und den geprüften Tätigkeiten zugeordnet"
  else .all [
    c.review.regime .volunteerBgb,
    .check "Anspruchsposition ist namentlich bestimmt" !c.key.name.isEmpty,
    .check "Die Forderungsbewertung gehört zeitlich zu dieser Amtsführung und dem maßgeblichen Aktenstand"
      (c.review.office.order.context.asOf ≤ c.checkedAt && c.checkedAt ≤ c.context.asOf)]

def ExpenseClaim.existsAt (c : ExpenseClaim) (source : String) : Guard := .all [
  c.identified source,
  fact source ("Offene Forderung der Betreuungsperson gegen die betreute Person ist zu diesem Stand aus " ++
    c.key.kind.label ++ " rechtlich festgestellt, einschließlich etwaigen Erlöschens und Teilzahlungen")
    c.establishedUnderClaimBasis,
  c.outstandingCents.checked "Der zu diesem Stand noch offene Betrag ist rechtlich bestimmt" [source]
    (fun n => .check ("Der offene Betrag ist positiv · " ++ toString n ++ " Cent") (0 < n))]

inductive FurtherFunding where
  | totalAvailable (cents : Nat)
  | byInstallments (totalCents : Nat) (legallyAvailableInThisForm : Evidence)
  | unknown | disputed
  deriving Repr

def FurtherFunding.total : FurtherFunding → Datum Nat
  | .totalAvailable cents | .byInstallments cents .yes => .found cents
  | .byInstallments _ .disputed | .disputed => .disputed
  | _ => .unknown

structure ResidentAssets where
  claim : ClaimKey
  checkedAt : Tick
  evaluatedUnderSgbXii90 : Evidence := .unknown
  lumpSumCents : Datum Nat := .unknown
  further : FurtherFunding := .unknown
  deriving Repr

def ResidentAssets.requirement (a : ResidentAssets) (c : ExpenseClaim) : Guard := .all [
  c.existsAt assetsId,
  if a.claim == c.key && a.checkedAt == c.checkedAt && c.snapshot == .atAssessment then .top
  else gap assetsId "Vermögensprüfung betrifft diese Position und denselben maßgeblichen Bewertungszeitpunkt"]

def ResidentAssets.reviewed (a : ResidentAssets) (c : ExpenseClaim) : Guard := .all [
  a.requirement c,
  fact assetsId "Verwertbarkeit, Schonvermögen und Härte wurden nach § 90 SGB XII fallbezogen beurteilt"
    a.evaluatedUnderSgbXii90]

def ResidentAssets.shortfall (a : ResidentAssets) (c : ExpenseClaim) : Guard := .all [
  a.reviewed c,
  a.lumpSumCents.checked "Der aus einzusetzendem Vermögen für diese fällige Position rechtlich in einem Betrag aufbringbare Anteil ist festgestellt"
    [indigenceId] (fun liquid => .all [
      match a.further.total with
      | .found total => if total < liquid then
          fact indigenceId "Festgestellte Obergrenze des Vermögenseinsatzes liegt unter dem bereits aufbringbaren Betrag" .disputed
        else .top
      | _ => .top,
      c.outstandingCents.checked "Offene Anspruchshöhe ist festgestellt" [indigenceId]
        (fun due => .check s!"Der für die Einmalzahlung aufbringbare Betrag von {liquid} Cent erreicht den offenen Betrag von {due} Cent nicht"
          (liquid < due))])]

def ResidentAssets.noneAvailable (a : ResidentAssets) (c : ExpenseClaim) : Guard := .all [
  a.shortfall c,
  a.lumpSumCents.checked "Einmalig aufbringbarer Anteil ist bestimmt" [unavailableId]
    (fun immediate => .check "Für eine Einmalzahlung steht kein einzusetzendes Vermögen zur Verfügung" (immediate == 0)),
  a.further.total.checked "Auch später aufbringbares Vermögen ist für diese Position geklärt" [unavailableId]
    (fun total => .check "Für diese Position ist insgesamt kein Vermögen einsetzbar" (total == 0))]

def ResidentAssets.partAvailable (a : ResidentAssets) (c : ExpenseClaim) : Guard := .all [
  a.shortfall c, a.further.total.checked "Der insgesamt aufbringbare Anteil ist geklärt" [incompleteId]
    (fun total => c.outstandingCents.checked "Offener Anspruch ist beziffert" [incompleteId]
      (fun due => .check s!"Insgesamt sind {total} Cent aufbringbar. Die Forderung übersteigt diesen Teilbetrag" (0 < total && total < due)))]

def ResidentAssets.onlyByInstallments (a : ResidentAssets) (c : ExpenseClaim) : Guard := .all [
  a.shortfall c,
  match a.further with
  | .byInstallments total certified => .all [
      fact installmentsId "Zahlungen in Raten sind für dieses Vermögen und diese Position rechtlich feststellbar" certified,
      a.lumpSumCents.checked "Einmalig aufbringbares Vermögen ist bestimmt" [installmentsId]
        (fun immediate => .check "Das Ratenangebot reicht über den einmalig aufbringbaren Betrag hinaus" (immediate < total))]
  | .totalAvailable total =>
    a.lumpSumCents.checked "Einmalig aufbringbares Vermögen ist bestimmt" [installmentsId]
      (fun immediate => if immediate == total then
        .check "Der gesamte aufbringbare Vermögensbetrag ist bereits für eine Einmalzahlung verfügbar" false
      else gap installmentsId "Eine auf dieses Vermögen bezogene Ratenzahlung ist festgestellt oder ausdrücklich ausgeschlossen")
  | .unknown => gap installmentsId "Die Zahlungsfähigkeit in Raten ist geprüft"
  | .disputed => fact installmentsId "Die Zahlungsfähigkeit in Raten ist streitig" .disputed]

structure TreasuryOffice where
  name : String
  claim : ClaimKey
  isCompetentForThisPosition : Evidence := .unknown
  deriving Repr

def TreasuryOffice.matches (t : TreasuryOffice) (c : ExpenseClaim) (source : String) : Guard :=
  if t.claim != c.key then gap source "Staatskasse ist für genau diese Anspruchsposition bezeichnet"
  else .all [ .check "Staatskasse, Betreuer und betreute Person sind unterscheidbar"
      (!t.name.isEmpty && t.name != c.holder && t.name != c.context.person),
    fact source ("Zuständigkeit von " ++ t.name ++ " als Staatskasse ist für diese Position festgestellt")
      t.isCompetentForThisPosition]

structure TreasuryDemand where
  claim : ExpenseClaim
  assets : ResidentAssets
  treasury : TreasuryOffice
  deriving Repr

def TreasuryDemand.owed (d : TreasuryDemand) : Guard := .all [
  d.assets.shortfall d.claim, d.treasury.matches d.claim treasuryId]

def TreasuryDemand.amountCents (d : TreasuryDemand) : Option Nat :=
  if d.owed.established then d.claim.outstandingCents.value? else none

structure Payout where
  balance : ExpenseClaim
  treasury : TreasuryOffice
  event : CaseEvent
  paidCents : Datum Nat := .unknown
  satisfiedFromPaymentCents : Datum Nat := .unknown
  legalAllocationToThisPosition : Evidence := .unknown
  deriving Repr

def Payout.transfer (p : Payout) : Guard :=
  let c := p.balance
  .all [c.existsAt transferId, p.treasury.matches c transferId,
    .check "Die betreute Person und der Gläubiger der Ausgangsforderung sind verschiedene Personen"
      (c.context.person != c.holder),
    (verifiedEvent p.event).forSubject c.context p.treasury.name c.key.name transferId
      "Die zugeordnete Staatskasse hat tatsächlich zugunsten dieser Forderungsposition gezahlt" c.context.asOf,
    p.event.forRecipient c.holder transferId,
    if c.snapshot == .immediatelyBefore p.event.eventId && some c.checkedAt == verifiedAt p.event then .top
    else gap transferId "Der Bestand der Ausgangsforderung ist unmittelbar vor genau dieser Zahlung geprüft",
    fact transferId "Die Zahlung ist im zugeordneten Umfang rechtlich eine Befriedigung dieser Forderung"
      p.legalAllocationToThisPosition,
    p.satisfiedFromPaymentCents.checked "Befriedigter Teil dieser Forderung ist beziffert" [transferId] (fun part =>
      p.paidCents.checked "Tatsächlich gezahlter Betrag ist beziffert" [transferId] (fun paid =>
        c.outstandingCents.checked "Unmittelbar vor Zahlung offener Betrag ist beziffert" [transferId] (fun openAmount =>
          if paid < part || openAmount < part then
            fact transferId "Angeblich befriedigter Teil übersteigt Zahlung oder Ausgangsforderung" .disputed
          else .check s!"Der aus der Zahlung befriedigte Betrag beträgt {part} Cent" (0 < part))))]

def Payout.transferredCents (p : Payout) : Option Nat :=
  if p.transfer.established then p.satisfiedFromPaymentCents.value? else none

def Payout.remainingWithOriginalCreditor (p : Payout) : Option Nat := do
  let initial ← p.balance.outstandingCents.value?
  let transferred ← p.transferredCents
  return initial - transferred

structure LocalDate where
  day : Deadlines.Date
  legallyDetermined : Evidence := .unknown
  deriving Repr

def LocalDate.established (d : LocalDate) (source note : String) : Guard := fact source note d.legallyDetermined

structure EstateRef where
  claim : ClaimKey
  heir : String
  inventory : String
  deathEvent : String
  deriving BEq, Repr

structure Succession where
  paid : Payout
  estate : String
  death : CaseEvent
  deathDate : LocalDate
  heir : String
  heirIsThisResidentsSuccessor : Evidence := .unknown
  deriving Repr

def Succession.key (s : Succession) : EstateRef := ⟨s.paid.balance.key,s.heir,s.estate,s.death.eventId⟩

structure RecourseRef where
  estate : EstateRef
  satisfactionEvent : String
  transferredCents : Nat
  deriving BEq, Repr

def Succession.recourseKey (s : Succession) : Option RecourseRef := do
  let credited ← s.paid.transferredCents
  return ⟨s.key,s.paid.event.eventId,credited⟩

def Succession.recourseAgainstHeir (s : Succession) (source : String) : Guard :=
  let c := s.paid.balance
  .all [s.paid.transfer,
    .check "Nachlass und Erbe sind von der Person des Erblassers unterscheidbar bezeichnet"
      (!s.estate.isEmpty && !s.heir.isEmpty && s.heir != c.context.person),
    (verifiedEvent s.death).forSubject c.context c.context.person s.estate source
      "Der Todesfall der konkreten betreuten Person ist festgestellt" c.context.asOf,
    if s.death.eventId == s.paid.event.eventId then
      fact source "Todesfall und Zahlung beanspruchen dieselbe Ereigniskennung für verschiedene Vorgänge" .disputed
    else .top,
    before source "Der Todesfall liegt beim oder nach dem Beginn der zugeordneten Amtsführung"
      (some c.review.office.order.context.asOf) (verifiedAt s.death) true,
    fact source "Diese Person ist für den zugeordneten Erbfall rechtlich als Erbe festgestellt"
      s.heirIsThisResidentsSuccessor]

def Succession.heirAssetsExcluded (s : Succession) : Guard :=
  s.recourseAgainstHeir heirAssetsId

def Succession.start (s : Succession) : Option Tick := do
  let a ← verifiedAt s.paid.event
  let b ← verifiedAt s.death
  return max a b

structure EstateValuation where
  forEstate : EstateRef
  valueCents : Datum Nat := .unknown
  legallyValuedAtThisDeath : Evidence := .unknown
  deriving Repr

def EstateValuation.measured (v : EstateValuation) (s : Succession) : Guard := .all [
  s.recourseAgainstHeir estateId,
  if v.forEstate == s.key then .top else gap estateId "Bewertung betrifft diesen Erben und genau den zugeordneten Erbfall",
  fact estateId "Maßgeblicher Wert des beim Erbfall vorhandenen Nachlasses ist auf diesen Stichtag rechtlich bestimmt"
    v.legallyValuedAtThisDeath,
  v.valueCents.checked "Nachlasswert beim Erbfall ist beziffert" [estateId]
    (fun value => .check s!"Der festgestellte Nachlasswert beim Erbfall beträgt {value} Cent" true)]

def EstateValuation.capCents (v : EstateValuation) (s : Succession) : Option Nat := do
  if ! (v.measured s).established then none
  else
    let value ← v.valueCents.value?
    let debt ← s.paid.transferredCents
    return min value debt

inductive Relationship where
  | married | civilPartner | relative | other | unknown | disputed
  deriving BEq, Repr

def Relationship.qualifies : Relationship → Evidence
  | .married | .civilPartner | .relative => .yes
  | .other => .no
  | .unknown => .unknown
  | .disputed => .disputed

structure EstateProtection where
  valuation : EstateValuation
  ordinaryBaseCents : Datum Nat := .unknown
  applicableBaseUnderSgbXii85 : Evidence := .unknown
  relationship : Relationship := .unknown
  householdUntilDeathNonTransient : Evidence := .unknown
  caredUntilDeath : Evidence := .unknown
  hardshipBeyondThresholdsCents : Datum Nat := .unknown
  hardshipExtentLegallyDetermined : Evidence := .unknown
  deriving Repr

def EstateProtection.baseReady (p : EstateProtection) (s : Succession) : Guard := .all [
  p.valuation.measured s,
  fact baseProtectionId "Der Grundbetrag nach § 85 Absatz 1 SGB XII ist für den rechtlich maßgeblichen Ort und Zeitpunkt ermittelt"
    p.applicableBaseUnderSgbXii85,
  p.ordinaryBaseCents.checked "Maßgeblicher Grundbetrag ist beziffert" [baseProtectionId]
    (fun n => .check s!"Der dreifache Grundbetrag beträgt {3 * n} Cent" (0 < n))]

def EstateProtection.carerCondition (p : EstateProtection) : Guard := .all [
  fact carerProtectionId "Der Erbe ist Ehegatte, Lebenspartner oder Verwandter der betreuten Person" p.relationship.qualifies,
  fact carerProtectionId "Die häusliche Gemeinschaft dieser Personen bestand bis zum Tod und war nicht nur vorübergehend"
    p.householdUntilDeathNonTransient,
  fact carerProtectionId "Der Erbe hat die Person bis zu deren Tod gepflegt" p.caredUntilDeath]

def EstateProtection.carerReady (p : EstateProtection) (s : Succession) : Guard :=
  .all [p.valuation.measured s,p.carerCondition]

def protectedCarerCents : Nat := 1534000

/-- Obergrenze nach der jeweiligen Schutzvorschrift. Mehrere Freibeträge
    schützen denselben Nachlassteil ab dem unteren Ende. -/
def EstateProtection.ordinaryCap (p : EstateProtection) (s : Succession) : Option Nat := do
  if !(p.baseReady s).established then none
  else return min (← s.paid.transferredCents) ((← p.valuation.valueCents.value?) - 3 * (← p.ordinaryBaseCents.value?))

def EstateProtection.carerCap (p : EstateProtection) (s : Succession) : Option Nat := do
  if !(p.carerReady s).established then none
  else return min (← s.paid.transferredCents) ((← p.valuation.valueCents.value?) - protectedCarerCents)

def EstateProtection.standardAllowance (p : EstateProtection) (s : Succession) : Option Nat := do
  if !(p.baseReady s).established then none
  else
    let base := 3 * (← p.ordinaryBaseCents.value?)
    if p.carerCondition.established then return max base protectedCarerCents
    else if p.carerCondition.established false || protectedCarerCents ≤ base then return base
    else none

def EstateProtection.hardshipReady (p : EstateProtection) (s : Succession) : Guard := .all [
  p.valuation.measured s,
  fact hardshipId "Der in dieser Einzelfallprüfung zusätzlich geschützte Umfang besonderer Härte (auch null) ist rechtlich festgestellt"
    p.hardshipExtentLegallyDetermined,
  p.hardshipBeyondThresholdsCents.checked "Der zusätzliche, durch besondere Härte geschützte Eurobetrag ist beziffert" [hardshipId]
    (fun coveredCents =>
      match p.standardAllowance s, p.valuation.valueCents.value? with
      | some allowance, some value =>
        if coveredCents ≤ value - allowance then
          .check s!"Der zusätzliche Härteschutz ist auf {coveredCents} Cent beziffert" true
        else fact hardshipId "Angeblicher zusätzlicher Härteschutz übersteigt den nach Freibeträgen verbliebenen Nachlasswert" .disputed
      | _, _ => gap hardshipId "Der zusätzliche Härteschutz ist von den Schutzbeträgen für denselben Nachlass abgegrenzt")]

def EstateProtection.combinedCap (p : EstateProtection) (s : Succession) : Option Nat := do
  if p.ordinaryCap s == some 0 || p.carerCap s == some 0 || p.valuation.capCents s == some 0 then
    return 0
  else
    let allowance ← p.standardAllowance s
    if !(p.hardshipReady s).established then none
    else
      let coveredCents ← p.hardshipBeyondThresholdsCents.value?
      let value ← p.valuation.valueCents.value?
      return min (← s.paid.transferredCents) (value - allowance - coveredCents)

inductive ExpiryHistory where
  | ordinary (legalReviewComplete : Evidence)
  | adjusted (throughDay : Deadlines.Date) (effectsDeterminedUnderApplicableRules : Evidence)
  | unknown | disputed
  deriving Repr

structure ExpiryReview where
  recourse : RecourseRef
  assessedAt : Tick
  assessedDate : LocalDate
  history : ExpiryHistory := .unknown
  deriving Repr

def Succession.ordinaryEnd (s : Succession) : Option Deadlines.Date :=
  if (s.deathDate.established expiryId "Kalendarischer Todestag der betreuten Person ist belegt").established then
    ((Deadlines.periodEnd s.deathDate.day .event (.years 3)).toOption.map (·.lastDay))
  else none

def ExpiryReview.lastDay (e : ExpiryReview) (s : Succession) : Option Deadlines.Date := do
  if some e.recourse != s.recourseKey then none else
    let ordinary ← s.ordinaryEnd
    match e.history with
    | .ordinary .yes => return ordinary
    | .adjusted later .yes => if compare later ordinary != .lt then some later else none
    | _ => none

def ExpiryReview.elapsed (e : ExpiryReview) (s : Succession) : Guard :=
  let heirRecourse := s.recourseAgainstHeir expiryId
  if some e.recourse != s.recourseKey then .all [heirRecourse,
    gap expiryId "Fristprüfung betrifft diesen Erben, Anspruch und den durch genau diese Zahlung übergegangenen Teilbetrag"]
  else .all [heirRecourse,
  before expiryId "Prüfung erfolgt beim oder nach dem maßgeblichen Forderungsübergang und Erbfall"
    s.start (some e.assessedAt) true,
  .check "Prüfung liegt innerhalb des bezeichneten Aktenstands" (e.assessedAt ≤ s.paid.balance.context.asOf),
  e.assessedDate.established expiryId "Der örtlich maßgebliche Kalendertag der Fristprüfung ist festgestellt",
  s.deathDate.established expiryId "Kalendarischer Todestag der betreuten Person ist belegt",
  if compare e.assessedDate.day s.deathDate.day == .lt ||
     (some e.assessedAt == verifiedAt s.death && compare e.assessedDate.day s.deathDate.day != .eq) then
    fact expiryId "Prüfdatum und Todestag widersprechen der belegten Zeitfolge oder Zeitgleichheit" .disputed
  else
    match e.history with
    | .disputed | .ordinary .disputed | .adjusted _ .disputed =>
      fact expiryId "Die Fristgeschichte für genau diesen Todesfall enthält widersprüchliche Belege" .disputed
    | .adjusted day .yes =>
      match s.ordinaryEnd with
      | some raw =>
        if compare day raw == .lt then fact expiryId "Angegebenes Ende der verlängerten Frist liegt vor dem ordentlichen Ende" .disputed
        else .check ("Rechtlich angepasstes Ende des letzten Tages · " ++ Deadlines.dateText day)
          (compare e.assessedDate.day day == .gt)
      | none => gap expiryId "Ordentliche Dreijahresfrist wurde ausgehend vom Tod kalendarisch bestimmt"
    | _ =>
      match e.lastDay s, s.ordinaryEnd with
      | some endDay, _ => .check ("Ende des letzten Tages der ordentlichen Dreijahresfrist · " ++ Deadlines.dateText endDay)
          (compare e.assessedDate.day endDay == .gt)
      | none, some raw => if compare e.assessedDate.day raw != .gt then
          .check "Der letzte Tag der unverschobenen Dreijahresfrist ist noch nicht vorüber" false
        else gap expiryId "Hemmung, Ablaufhemmung, Neubeginn, die Wirkung von Klage oder entsprechendem Leistungsbescheid und eine einschlägige Feiertagskorrektur sind rechtlich geprüft"
      | none, none => gap expiryId "Beginn und gesetzliche Fristgeschichte sind für diesen Fall festgestellt"]

private def emit (object id : String) (sources : List String) (message : String) (condition : Guard)
    (atTime : Option Tick := none) : Branch String :=
  report "adult-care-treasury-recovery" object id sources message condition atTime

private def amountText (amount : Option Nat) : String :=
  match amount with | some cents => s!"{cents} Cent" | none => "ein offener Betrag"

def TreasuryDemand.findings (d : TreasuryDemand) : List (Branch String) :=
  let c := d.claim
  let a := d.assets
  let when := some c.checkedAt
  [emit c.key.name "resident-asset-use-standard" [assetsId]
    "Für diese Forderung bestimmt § 90 SGB XII den Umfang des Vermögenseinsatzes der betreuten Person."
    (a.requirement c) when,
   emit c.key.name "deemed-indigent-for-specific-claim" [indigenceId,assetsId]
    "Für die konkret geprüfte offene Forderung gilt die betreute Person als mittellos. Ihr einzusetzendes Vermögen deckt die Einmalzahlung nicht."
    (a.shortfall c) when,
   emit c.key.name "cannot-pay-from-assets" [unavailableId]
    "Für diese Position steht im geprüften Umfang gar kein einzusetzendes Vermögen zur Verfügung." (a.noneAvailable c) when,
   emit c.key.name "can-partly-pay-from-assets" [incompleteId]
    "Mit einzusetzendem Vermögen ist nur ein Teil der offenen Forderung insgesamt aufbringbar." (a.partAvailable c) when,
   emit c.key.name "can-only-pay-by-installments" [installmentsId]
    "Das einzusetzende Vermögen ist im geprüften Umfang nur in Raten verfügbar." (a.onlyByInstallments c) when,
   emit c.key.name "claim-against-treasury" [treasuryId,indigenceId,assetsId,volunteerRegimeId]
    (s!"Für {c.key.kind.label} kann die Betreuungsperson aus der zuständigen Staatskasse {amountText d.amountCents} verlangen.")
    d.owed when]

def Payout.findings (p : Payout) : List (Branch String) :=
  [emit p.balance.key.name "paid-portion-transfers" [transferId]
    (s!"Die Staatskasse tritt durch tatsächliche Befriedigung im Umfang von {amountText p.transferredCents} in die Forderung ein. Bei der bisherigen Gläubigerin verbleiben {amountText p.remainingWithOriginalCreditor}.")
    p.transfer (verifiedAt p.event)]

def Succession.findings (s : Succession) (p : EstateProtection) (e : ExpiryReview) : List (Branch String) :=
  let subject := s.paid.balance.key.name ++ " / " ++ s.estate
  [emit subject "heir-liability-capped" [estateId]
    "Die Haftung für den übergegangenen Anspruch ist auf den beim Erbfall vorhandenen Nachlasswert begrenzt."
    (s.recourseAgainstHeir estateId) s.start,
   emit subject "valued-estate-cap" [estateId]
    (s!"Ohne weitere Anspruchsgrenzen beträgt die Obergrenze {amountText (p.valuation.capCents s)}.")
    (p.valuation.measured s) s.start,
   emit subject "estate-general-protection" [baseProtectionId]
    (s!"Nach Schutz in Höhe des dreifachen Grundbetrags verbleibt höchstens {amountText (p.ordinaryCap s)}.")
    (p.baseReady s) s.start,
   emit subject "estate-carer-protection" [carerProtectionId]
    (s!"Im Fall qualifizierter häuslicher Pflege verbleibt nach diesem Nachlassschutz höchstens {amountText (p.carerCap s)}.")
    (p.carerReady s) s.start,
   emit subject "estate-protection-additional-hardship" [hardshipId]
    (s!"Unter Berücksichtigung des zusätzlich bestimmten Härteschutzes verbleibt höchstens {amountText (p.combinedCap s)}.")
    (p.hardshipReady s) s.start,
   emit subject "recourse-period-elapsed" [expiryId]
    "Der übergegangene Anspruch gegen diesen Erben ist nach entsprechender Anwendung der Dreijahresfrist erloschen."
    (e.elapsed s) (some e.assessedAt),
   emit subject "resident-asset-use-excluded-for-heir" [heirAssetsId]
    "Die Vorschrift für den Vermögenseinsatz der betreuten Person aus § 1880 Absatz 2 ist auf diesen Erben bei diesem Rückgriff nicht anzuwenden."
    s.heirAssetsExcluded s.start]

end GermanLegalLean.BGB.AdultCareTreasuryRecovery
