import GermanLegalLean.Statutes.BGB.PostDivorceCare
import GermanLegalLean.Statutes.BGB.PostDivorceNeed

namespace GermanLegalLean.BGB.PostDivorcePerformance

open FamilySupport
open PostDivorceCare (ClaimKey Review)
open PostDivorceNeed (AmountContext)
open MarriageImpediments (Key)
open KinshipAndParentage (Event)

abbrev annuitySource := "bgb.1585.1.1.ongoing-support-in-money-annuity"
abbrev advanceSource := "bgb.1585.1.2.monthly-advance-payment"
abbrev entireMonthSource := "bgb.1585.1.3.full-month-on-creditors-death-or-remarriage"
abbrev capitalSource := "bgb.1585.2.1.capital-settlement-for-important-reason-without-unfair-burden"
abbrev securitySource := "bgb.1585a.1.1.provide-security-on-demand"
abbrev noSecuritySource := "bgb.1585a.1.2.security-excused-for-absence-of-risk-or-unfair-burden"
abbrev annualSource := "bgb.1585a.1.3.security-normally-limited-to-single-year-of-annuity"
abbrev methodSource := "bgb.1585a.2.1.method-of-security-depends-on-circumstances"
abbrev notLimitedBy232Source := "bgb.1585a.2.1.security-not-restricted-by-section-232"

inductive EndingEvent where
  | remarriage (newMarriage : Key) (legallyEffective : Evidence)
  | registeredPartnership (partner : String) (legalPartnership : String) (legallyEffective : Evidence)
  | death (actualDeathOfThisPersonEstablished : Evidence)
  deriving Repr

structure ClaimEnding where
  support : ClaimKey
  person : String
  occurrence : Event
  kind : EndingEvent
  afterDivorceWithinSameTick : Evidence := .unknown
  monthlyEntitlementAccruedBeforeEndingWithinSameTick : Evidence := .unknown
  deriving Repr

def ClaimEnding.qualifies (a : ClaimEnding) (r : Review) (source : String) : Guard :=
  if a.support != r.key || a.person != r.key.creditor then
    gap source "Das konkrete Beendigungsereignis betrifft den Unterhaltsberechtigten genau dieser Sache"
  else .all [r.scope source,
    a.occurrence.byCutoff source "Das Ereignis beim berechtigten Ehegatten ist bis zum Bewertungsstand tatsächlich eingetreten"
      r.divorce.examinedAt,
    (match a.occurrence.time,r.ruling.legallyEffectiveFinality.time with
     | some whenOccurred,some final =>
       if whenOccurred == final then
         fact source "Das Ereignis folgte innerhalb derselben Zeitmarke auf die Rechtskraft der Scheidung"
           a.afterDivorceWithinSameTick
       else .check "Das Ereignis liegt zeitlich nach der Rechtskraft dieser Scheidung" (final < whenOccurred)
     | _,_ => gap source "Scheidungsrechtskraft und Beendigungsereignis sind zeitlich in derselben Sache bestimmt"),
    match a.kind with
    | .remarriage marriage effective =>
      .all [
        .check "Die bezeichnete spätere Ehe betrifft genau die berechtigte Person und eine davon verschiedene Person"
          (!marriage.marriage.isEmpty && marriage.marriage != r.key.marriage.marriage &&
            marriage.contains a.person && marriage.first != marriage.second && !marriage.first.isEmpty && !marriage.second.isEmpty),
        fact source "Die konkret bezeichnete Wiederheirat der berechtigten Person ist rechtlich wirksam" effective]
    | .registeredPartnership partner id effective =>
      .all [
        .check "Die bezeichnete Partnerschaft besteht zwischen der berechtigten und einer davon verschiedenen Person"
          (!partner.isEmpty && partner != a.person && !id.isEmpty),
        fact source "Eine nach dem maßgeblichen Partnerschaftsrecht zulässige Lebenspartnerschaft ist wirksam neu begründet" effective]
    | .death effective => fact source "Der konkret bezeichnete Unterhaltsberechtigte ist tatsächlich gestorben" effective]

def ClaimEnding.recognizedBy1585 (a : ClaimEnding) : Bool :=
  match a.kind with
  | .remarriage .. | .death _ => true
  | .registeredPartnership .. => false

structure MaintenanceMonth where
  context : AmountContext
  month : String
  begins : Tick
  nextBegins : Tick
  entitlementBeganAt : Tick
  calendarDatesLegallyIdentified : Evidence := .unknown
  monthlyPaymentOwedBeforeAnyEndingEvent : Evidence := .unknown
  settledMonthlyCents : Option Nat := none
  monthlyAmountLegallyEstablished : Evidence := .unknown
  deriving Repr

def MaintenanceMonth.running (m : MaintenanceMonth) (r : Review) (source : String) : Guard :=
  if !m.context.equalsCase r then gap source "Der laufende Unterhalt gehört rechtlich zu demselben nachehelichen Anspruchsteil"
  else .all [r.scope source,
    fact source "Der konkret benannte laufende Unterhalt war vor einem etwaigen Erlöschensereignis zu diesem Zeitpunkt geschuldet"
      m.monthlyPaymentOwedBeforeAnyEndingEvent,
    (if m.monthlyPaymentOwedBeforeAnyEndingEvent == .yes && m.monthlyAmountLegallyEstablished == .yes &&
        m.settledMonthlyCents == some 0 then
      fact source "Der bestätigte Nullbetrag widerspricht der Behauptung tatsächlich geschuldeten laufenden Unterhalts" .disputed
    else .top),
    match r.ruling.legallyEffectiveFinality.time with
    | some final =>
      if m.entitlementBeganAt < final || r.claimedAt < m.entitlementBeganAt then
        fact source "Der behauptete Anspruchsbeginn widerspricht der Scheidungsrechtskraft oder dem bereits zu diesem Zeitpunkt bestehenden Unterhalt"
          .disputed
      else .top
    | none => gap source "Anspruchsbeginn und Scheidungsrechtskraft sind zeitlich genau zugeordnet"]

def MaintenanceMonth.qualifies (m : MaintenanceMonth) (r : Review) (source : String) : Guard := .all [
  m.running r source,
  (if m.month.isEmpty then gap source "Der betreffende Kalendermonat ist bezeichnet" else .top),
  fact source "Beginn des geprüften und des darauf folgenden Kalendermonats sind rechtlich bestimmt"
    (PostDivorceNeed.trueOrOpen m.calendarDatesLegallyIdentified),
  if m.calendarDatesLegallyIdentified == .yes then
    .check "Der geprüfte Unterhaltszeitpunkt liegt in dem konkret bestimmten Kalendermonat"
      (m.begins ≤ r.claimedAt && r.claimedAt < m.nextBegins)
  else .top]

def MaintenanceMonth.advanceDate (m : MaintenanceMonth) : Tick := max m.begins m.entitlementBeganAt

def MaintenanceMonth.fullMonth (m : MaintenanceMonth) (e : ClaimEnding) (r : Review) : Guard := .all [
  m.qualifies r entireMonthSource,e.qualifies r entireMonthSource,
  .check "Das gesetzlich genannte Erlöschensereignis ist Tod oder Wiederheirat der berechtigten Person" e.recognizedBy1585,
  match e.occurrence.time with
  | some ceased => .all [
    .check "Das Erlöschen betrifft genau den gesetzlich bezeichneten Kalendermonat" (m.begins ≤ ceased && ceased < m.nextBegins),
    if ceased == m.advanceDate then
      fact entireMonthSource "Der Monatsunterhalt war innerhalb derselben Zeitmarke bereits vor Eintritt des Erlöschensereignisses entstanden"
        e.monthlyEntitlementAccruedBeforeEndingWithinSameTick
    else .check "Der Anspruch auf diesen Monatsunterhalt war vor dem Erlöschen bereits entstanden" (m.advanceDate < ceased)]
  | none => gap entireMonthSource "Der Erlöschenszeitpunkt ist dem bereits entstandenen Monatsanspruch zugeordnet"]

def MaintenanceMonth.fullMonthAmount (m : MaintenanceMonth) (e : ClaimEnding) (r : Review) : Option Nat :=
  if (m.fullMonth e r).established && m.monthlyAmountLegallyEstablished == .yes then m.settledMonthlyCents
  else none

def MaintenanceMonth.rules (m : MaintenanceMonth) (r : Review) (ending : Option ClaimEnding := none) : List (Branch String) :=
  let key := m.month
  let atTime := some r.claimedAt
  [emit "post-divorce-ongoing-maintenance-paid-as-money-annuity" key
      "Der konkret geschuldete laufende Unterhalt ist in Form einer Geldrente zu zahlen."
      [annuitySource] (m.running r annuitySource) atTime,
   emit "post-divorce-monthly-money-annuity-due-in-advance" key
      "Die Geldrente ist für den konkret bestimmten Kalendermonat im Voraus zu entrichten."
      [advanceSource,annuitySource] (m.qualifies r advanceSource) (some m.advanceDate)] ++
  match ending with
  | some e =>
    let msg := match m.fullMonthAmount e r with
      | some cents => s!"Trotz Erlöschens durch Tod oder Wiederheirat im laufenden Monat bleibt der volle Monatsbetrag von {cents} Cent geschuldet."
      | none => "Trotz Erlöschens durch Tod oder Wiederheirat im laufenden Monat bleibt der volle Monatsbetrag geschuldet."
    [emit "post-divorce-full-month-despite-creditors-death-or-remarriage" key msg [entireMonthSource]
      (m.fullMonth e r) e.occurrence.time]
  | none => []

structure CapitalSettlement where
  context : AmountContext
  demand : Event
  importantReasonForCapitalInsteadOfAnnuity : Evidence := .unknown
  wouldUnfairlyBurdenThisDebtor : Evidence := .unknown
  amountCents : Option Nat := none
  amountLegallyDeterminedForThisCapitalSettlement : Evidence := .unknown
  deriving Repr

def CapitalSettlement.permission (c : CapitalSettlement) (m : MaintenanceMonth) (r : Review) : Guard :=
  if !c.context.equalsCase r then gap capitalSource "Die Kapitalabfindung gehört zu genau diesem Unterhaltsverhältnis und den bezeichneten Parteien"
  else .all [m.running r capitalSource,
    fact capitalSource "Für eine Kapitalabfindung statt der laufenden Rente liegt ein konkret bejahter wichtiger Grund vor"
      c.importantReasonForCapitalInsteadOfAnnuity,
    .deny (fact capitalSource "Die Kapitalabfindung würde den Verpflichteten nach der konkreten Bewertung unbillig belasten"
      c.wouldUnfairlyBurdenThisDebtor)]

def CapitalSettlement.claim (c : CapitalSettlement) (m : MaintenanceMonth) (r : Review) : Guard := .all [
  c.permission m r,
  c.demand.byCutoff capitalSource "Die berechtigte Person hat für genau diese Unterhaltspflicht eine Kapitalabfindung wirksam verlangt"
    r.claimedAt,
  match c.demand.time with
  | some date => .check "Das Auszahlungsbegehren betrifft eine bereits entstandene laufende Unterhaltspflicht" (m.entitlementBeganAt ≤ date)
  | none => gap capitalSource "Die Abfindungsfrage ist der Entstehung des laufenden Unterhalts zugeordnet"]

def CapitalSettlement.measured (c : CapitalSettlement) (m : MaintenanceMonth) (r : Review) : Guard := .all [
  c.claim m r,
  (if c.amountCents.isSome then fact capitalSource "Die Höhe der konkreten Kapitalabfindung ist rechtlich bestimmt"
    (PostDivorceNeed.trueOrOpen c.amountLegallyDeterminedForThisCapitalSettlement)
   else gap capitalSource "Die Höhe der geltend gemachten Kapitalabfindung ist offen")]

def CapitalSettlement.rules (c : CapitalSettlement) (m : MaintenanceMonth) (r : Review) : List (Branch String) :=
  let msg := match c.amountCents with
    | some amount => s!"Die rechtlich bezifferte Kapitalabfindung für dieses Unterhaltsverhältnis beträgt {amount} Cent."
    | none => "Die rechtlich maßgebliche Höhe der Kapitalabfindung ist bestimmt."
  [emit "post-divorce-important-reason-permits-capital-instead-of-annuity" r.key.portion
      "Der Berechtigte kann statt der laufenden Rente eine Kapitalabfindung verlangen."
      [capitalSource] (c.permission m r) (some r.claimedAt),
   emit "post-divorce-capital-settlement-demand-was-exercised" r.key.portion
      "Die berechtigte Person hat die Kapitalabfindung für den zugeordneten Unterhalt wirksam verlangt."
      [capitalSource] (c.claim m r) c.demand.time,
   emit "post-divorce-measured-capital-instead-of-annuity" r.key.portion msg [capitalSource] (c.measured m r) c.demand.time]

inductive AnnualReference where
  | uniformMonthly (context : AmountContext) (monthlyCents : Nat) (allTwelveInstallmentsAtThisAmountLegallyAssessed : Evidence)
  | independentlyDefined (context : AmountContext) (oneYearCents : Nat) (sameClaimAndFullYearLegallyAssessed : Evidence)
  | unknown | disputed
  deriving Repr

def AnnualReference.calculate (a : AnnualReference) (m : MaintenanceMonth) (r : Review) : Guard × Nat :=
  match a with
  | .uniformMonthly context n e =>
    if !context.equalsCase r then (gap annualSource "Die angenommene gleichbleibende Jahresrente betrifft denselben Anspruch",0)
    else if e == .yes && m.monthlyAmountLegallyEstablished == .yes && m.settledMonthlyCents.any (· != n) then
      (fact annualSource "Gleichbleibende Jahresraten und bestätigt geschuldeter Monatsbetrag widersprechen sich" .disputed,0)
    else (fact annualSource "Der rechtlich maßgebliche Jahresbetrag umfasst zwölf gleich hohe Monatsraten"
      (PostDivorceNeed.trueOrOpen e),12*n)
  | .independentlyDefined context n e =>
    if !context.equalsCase r then (gap annualSource "Der andernorts bestimmte Jahresbetrag gehört zu demselben Unterhaltsanspruch",0)
    else (fact annualSource "Der Jahresbetrag der konkret betrachteten Unterhaltsrente ist rechtlich bestimmt"
      (PostDivorceNeed.trueOrOpen e),n)
  | .unknown => (gap annualSource "Einfacher Jahresbetrag der betroffenen Unterhaltsrente ist bestimmt",0)
  | .disputed => (fact annualSource "Der Jahresbetrag der konkret betroffenen Unterhaltsrente ist streitig" .disputed,0)

inductive SecurityType where
  | withinEnumeratedTypesOf232
  | outsideEnumeratedTypesOf232
  | unknown | disputed
  deriving Repr

structure ProposedSecurity where
  context : AmountContext
  instrument : String
  legalType : SecurityType
  methodAppropriateToTheConcreteCircumstances : Evidence := .unknown
  availableAndLegallyEffectiveForThisSpecificDebt : Evidence := .unknown
  deriving Repr

def ProposedSecurity.qualified (s : ProposedSecurity) (r : Review) : Guard :=
  if !s.context.equalsCase r || s.instrument.isEmpty then
    gap methodSource "Die konkrete Sicherungsart ist demselben bestehenden Unterhalt und den betreffenden Umständen zugeordnet"
  else .all [
    fact methodSource "Die konkrete Art der Sicherheitsleistung entspricht den rechtlich bewerteten Umständen"
      s.methodAppropriateToTheConcreteCircumstances,
    fact methodSource "Diese Sicherungsart ist für die konkret bezeichnete Forderung rechtlich wirksam einsetzbar"
      s.availableAndLegallyEffectiveForThisSpecificDebt]

structure SecurityDemand where
  context : AmountContext
  request : Event
  demandLegallyForThisSupportObligation : Evidence := .unknown
  reasonExistsToAssumeSupportEndangered : Evidence := .unknown
  providingSecurityWouldUnfairlyBurdenDebtor : Evidence := .unknown
  requestedCents : Option Nat := none
  annual : AnnualReference := .unknown
  greaterSecurityAppropriateInThisExceptionalCase : Evidence := .unknown
  method : Option ProposedSecurity := none
  deriving Repr

def SecurityDemand.requestScope (s : SecurityDemand) (m : MaintenanceMonth) (r : Review) : Guard :=
  if !s.context.equalsCase r then gap securitySource "Sicherungsverlangen und geschuldeter Unterhalt gehören zu demselben Gegenstand und Zeitraum"
  else .all [m.running r securitySource,
    s.request.byCutoff securitySource "Das Verlangen nach der konkret zugeordneten Sicherheit ist tatsächlich wirksam geworden"
      r.claimedAt,
    (match s.request.time with
     | some date => .check "Das wirksame Verlangen erfolgt seit Bestehen der konkreten Unterhaltspflicht" (m.entitlementBeganAt ≤ date)
     | none => gap securitySource "Das Verlangen ist dem Entstehungsdatum der Unterhaltspflicht zugeordnet"),
    fact securitySource "Die berechtigte Person verlangt gerade diese Sicherheit für das bereits bezeichnete Unterhaltsverhältnis"
      s.demandLegallyForThisSupportObligation]

def SecurityDemand.excused (s : SecurityDemand) (m : MaintenanceMonth) (r : Review) : Guard := .all [s.requestScope m r,
  .any [.deny (fact noSecuritySource "Es besteht ein Grund zur Annahme, dass die konkrete Unterhaltsleistung gefährdet ist"
      s.reasonExistsToAssumeSupportEndangered),
    fact noSecuritySource "Die konkret beurteilte Sicherheitsleistung würde den Verpflichteten unbillig belasten"
      s.providingSecurityWouldUnfairlyBurdenDebtor]]

def SecurityDemand.owed (s : SecurityDemand) (m : MaintenanceMonth) (r : Review) : Guard :=
  .all [s.requestScope m r,.deny (s.excused m r)]

def SecurityDemand.cap (s : SecurityDemand) (m : MaintenanceMonth) (r : Review) : Guard := .all [
  s.owed m r,
  match s.requestedCents with
  | some amount =>
    let (test,oneYear) := s.annual.calculate m r
    .all [
      .check "Eine konkret bezifferte positive Sicherheitsleistung ist verlangt" (0 < amount),
      .any [
        .all [test,
          if test.established then
            .check "Der verlangte Sicherheitsbetrag überschreitet den einfachen Jahresbetrag der Rente nicht"
              (amount ≤ oneYear)
          else gap annualSource "Der verlangte Betrag wird mit dem rechtlich bestimmten Jahresbetrag verglichen"],
        fact annualSource "Besondere Umstände dieses Falls rechtfertigen die in dieser Höhe verlangte höhere Sicherheit"
          s.greaterSecurityAppropriateInThisExceptionalCase]]
  | none => gap annualSource "Der konkret als Sicherheit verlangte Betrag ist bestimmt"]

def SecurityDemand.kind (s : SecurityDemand) (m : MaintenanceMonth) (r : Review) : Guard := .all [
  s.owed m r,
  match s.method with
  | some v => v.qualified r
  | none => gap methodSource "Die konkret nach den Umständen zu bestimmende Art der Sicherheit ist bezeichnet"]

def SecurityDemand.rules (s : SecurityDemand) (m : MaintenanceMonth) (r : Review) : List (Branch String) :=
  let name := r.key.portion
  let when := s.request.time
  let (annualCheck,annualCents) := s.annual.calculate m r
  let summary := match s.requestedCents with
    | some amount => s!"Die konkret verlangte Sicherheit von {amount} Cent wahrt die gesetzlich geprüfte Höhe."
    | none => "Die Höhe der konkret verlangten Sicherheit ist rechtlich gedeckt."
  [emit "post-divorce-eligible-security-on-demand" name
      "Der Unterhaltsverpflichtete muss die gesetzlich zulässige Sicherheit auf das konkret geprüfte Verlangen leisten."
      [securitySource,noSecuritySource] (s.owed m r) when,
   emit "post-divorce-security-duty-excused" name
      "Die besondere Pflicht zur Sicherheitsleistung entfällt wegen fehlenden Gefährdungsgrundes oder unbilliger Belastung."
      [securitySource,noSecuritySource] (s.excused m r) when,
   emit "post-divorce-separately-assessed-ordinary-annual-security-reference" name
      (if annualCheck.established then s!"Der rechtlich ermittelte Jahresvergleichswert beträgt {annualCents} Cent."
       else "Der rechtlich ermittelte Jahresvergleichswert wird gesondert geprüft.")
      [annualSource] (.all [s.owed m r,annualCheck]) when,
   emit "post-divorce-security-amount-annual-limit-or-specific-justification" name summary
      [annualSource,securitySource,noSecuritySource] (s.cap m r) when,
   emit "post-divorce-security-may-use-method-outside-section-232" name
      "Die konkret geprüfte Art der Sicherheitsleistung ist nach den Umständen zulässig. Die gesetzliche Beschränkung des § 232 wird nicht angewandt."
      [methodSource,notLimitedBy232Source] (s.kind m r) when]

end GermanLegalLean.BGB.PostDivorcePerformance
