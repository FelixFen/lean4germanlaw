import GermanLegalLean.Statutes.BGB.PledgeIncidentsAndCare

namespace GermanLegalLean.BGB.PledgeProtectionAndSubstitution

open AvoidanceGrounds (Moment Observation)
open MortgageEstablishmentAndScope (Money)
open PledgeIncidentsAndCare (PledgeAt PledgeKey AncillaryCost)

abbrev expenseSource := "bgb.1216.1.expense-reimbursement-under-management-rules"
abbrev removalSource := "bgb.1216.2.pledgee-may-remove-its-installation"
abbrev judicialDepositSource := "bgb.1217.1.1.demand-deposit-at-pledgees-expense"
abbrev depositarySource := "bgb.1217.1.1.demand-court-appointed-depositary-if-unsuitable"
abbrev returnOnPaymentSource := "bgb.1217.2.1.demand-return-instead-against-satisfaction"
abbrev earlyDiscountSource := "bgb.1217.2.2.discount-unmatured-interest-free-debt"
abbrev replacementSecuritySource := "bgb.1218.1.1.demand-return-against-different-security"
abbrev excludesSuretySource := "bgb.1218.1.2.surety-cannot-replace-the-pledge"
abbrev deteriorationNoticeSource := "bgb.1218.2.1.prompt-notice-of-impending-deterioration"
abbrev impossibleDeteriorationNoticeSource := "bgb.1218.2.1.omit-impracticable-deterioration-notice"
abbrev auctionAuthoritySource := "bgb.1219.1.1.public-auction-where-security-is-endangered"
abbrev proceedsSubstitutionSource := "bgb.1219.2.1.proceeds-replace-the-pledge"
abbrev proceedsDepositSource := "bgb.1219.2.2.deposit-proceeds-if-pledgor-requests"
abbrev auctionWarningSource := "bgb.1220.1.1.warn-pledgor-before-auction"
abbrev urgentWarningSource := "bgb.1220.1.1.omit-warning-if-deterioration-and-delay-danger"
abbrev substitutePeriodSource := "bgb.1220.1.2.appropriate-expired-period-for-other-security"
abbrev auctionNotifySource := "bgb.1220.2.1.prompt-post-auction-notice"
abbrev omittedNotifyDamagesSource := "bgb.1220.2.1.damages-for-omitted-notice"
abbrev impossibleAuctionWarningSource := "bgb.1220.3.1.omit-impracticable-auction-warning"
abbrev impossiblePeriodSource := "bgb.1220.3.1.omit-impracticable-period-designation"
abbrev impossibleAuctionNoticeSource := "bgb.1220.3.1.omit-impracticable-post-auction-notice"
abbrev freeHandSource := "bgb.1221.1.permits-free-hand-sale-at-current-exchange-or-market-price"
abbrev brokerSource := "bgb.1221.1.publicly-authorized-commercial-broker"
abbrev auctioneerSaleSource := "bgb.1221.1.person-authorized-for-public-auctions"

private def premise (label : String) (value : Evidence) (refs : List String) : Guard := .fact label value refs
private def gap (label : String) (refs : List String) : Guard := premise label .unknown refs
private def tick (o : Observation) : Option Tick := o.when?.bind Moment.tick?
private def before (a b : Moment) : Bool := a.noLaterThan b && !b.noLaterThan a
private def same (a b : Moment) : Bool := a.noLaterThan b && b.noLaterThan a

private def ordered (x y : Observation) (accept : Moment → Moment → Bool) (label : String)
    (refs : List String) : Guard :=
  match x, y with
  | .occurred a, .occurred b => .check label (accept a b)
  | .disputed, _ | _, .disputed => premise label .disputed refs
  | .absent, _ | _, .absent => premise label .no refs
  | _, _ => gap label refs

private def latest (x y : Observation) : Observation :=
  match x, y with
  | .occurred a, .occurred b => .occurred (if a.noLaterThan b then b else a)
  | .disputed, _ | _, .disputed => .disputed
  | .absent, _ | _, .absent => .absent
  | _, _ => .unknown

private def branch (id : String) (sources : List String) (subject outcome : String)
    (guard : Guard) (t : Option Tick := none) : Branch String :=
  ⟨id, sources.eraseDups, subject, outcome, guard, if guard.established then t else none⟩

structure PartiesAt where
  security : PledgeAt
  pledgor : String
  isPledgorForTheSpecificRightAndTime : Evidence := .unknown
  deriving Repr

def PartiesAt.asOf (c : PartiesAt) : Moment := c.security.pledge.context.asOf

private def PartiesAt.guard (c : PartiesAt) (refs : List String) : Guard :=
  .all [c.security.guard refs, .check "Berechtigter Verpfänder ist bezeichnet" (!c.pledgor.isEmpty),
    premise "Diese Person ist der rechtlich erhebliche Verpfänder bezogen auf Pfand und Zeitmarke"
      c.isPledgorForTheSpecificRightAndTime refs]

structure Communication where
  pledge : PledgeKey
  matter : String
  id : String
  fromParty : String
  toParty : String
  received : Observation
  legallyEffectiveAndSpecific : Evidence := .unknown
  deriving Repr

private def Communication.attached (m : Communication) (c : PartiesAt) (matter : String) (fromParty toParty : String) : Bool :=
  m.pledge == c.security.key && m.matter == matter && m.fromParty == fromParty && m.toParty == toParty && !m.id.isEmpty

private def Communication.guard (m : Communication) (c : PartiesAt) (matter : String) (fromParty toParty : String)
    (label : String) (refs : List String) : Guard :=
  if !m.attached c matter fromParty toParty then gap (label ++ " und Zuordnung zu Anlass, Pfandsache und Parteien") refs
  else .all [m.received.seen c.asOf label refs,
    premise "Anlass, Zugang, erforderlicher Inhalt und rechtliche Parteizuordnung der Mitteilung sind geprüft"
      m.legallyEffectiveAndSpecific refs]

structure Expenditure where
  pledge : PledgeKey
  id : String
  claimedAmount : Money
  paidOn : Observation
  actuallyMadeForThisPledgedThingByCreditor : Evidence := .unknown
  applyingManagementWithoutMandateRulesIsJustified : Evidence := .unknown
  intentToClaimReimbursement : Evidence := .unknown
  qualifyingEvenApartFromThisExpenseRule : Evidence := .unknown
  deriving Repr

structure ExpenseManagement where
  meetsInterestOfPledgor : Evidence := .unknown
  meetsActualOrPresumedWill : Evidence := .unknown
  legallyRelevantOverrideUnder679 : Evidence := .unknown
  claimantCouldRegardTheseExpensesAsNecessary : Evidence := .unknown
  ratification : Option Communication := none
  validRatificationExcluded : Evidence := .unknown
  deriving Repr

structure ExpenseEnrichment where
  expense : String
  pledge : PledgeKey
  amount : Money
  restitutionConditionsAndScopeEstablished : Evidence := .unknown
  deriving Repr

private def Expenditure.guard (e : Expenditure) (c : PartiesAt) (refs : List String) : Guard :=
  .all [c.guard refs,
    .check "Aufwendung, Betrag und Pfandsache gehören zu derselben Bestellungsbeziehung"
      (e.pledge == c.security.key && !e.id.isEmpty && e.claimedAmount.positive),
    ordered c.security.pledge.completed e.paidOn Moment.noLaterThan "Aufwendung erfolgt bei oder nach der Verpfändung" refs,
    ordered e.paidOn c.security.atTime Moment.noLaterThan "Aufwendung ist beim bewerteten Ersatzanspruch bereits erbracht" refs,
    premise "Gerade der Pfandgläubiger hat diese Verwendung in diesem Umfang auf die Sache erbracht"
      e.actuallyMadeForThisPledgedThingByCreditor refs,
    premise "Dies ist eine unter § 1216 der Geschäftsführung ohne Auftrag zuzuordnende Verwendung"
      e.applyingManagementWithoutMandateRulesIsJustified refs,
    premise "Bei der Geschäftsführung bestand Ersatzabsicht im Sinne des § 685 Abs. 1" e.intentToClaimReimbursement refs,
    premise "Eigenständige Anforderungen und etwaige weitere Anspruchshindernisse der geprüften Ersatzposition sind geklärt"
      e.qualifyingEvenApartFromThisExpenseRule refs]

private def ExpenseManagement.authorized (m : ExpenseManagement) : Guard :=
  let refs := [expenseSource]
  .any [.all [premise "Die Übernahme der Geschäftsführung liegt im Interesse des Verpfänders" m.meetsInterestOfPledgor refs,
      premise "Übernahme entspricht dem wirklichen oder mutmaßlichen Willen des Verpfänders" m.meetsActualOrPresumedWill refs],
    premise "Trotz entgegenstehenden Willens ist der konkret einschlägige Pflichtfall des § 679 belegt"
      m.legallyRelevantOverrideUnder679 refs]

private def ExpenseManagement.approved (m : ExpenseManagement) (c : PartiesAt) (e : Expenditure) : Guard :=
  let refs := [expenseSource]
  let noApproval := Guard.all [.deny (premise "Wirksame Genehmigung der Geschäftsführung ist ausgeschlossen" m.validRatificationExcluded refs),
     gap "Genehmigung gerade dieser Geschäftsführung nach § 684 Satz 2" refs]
  match m.ratification with
  | none => noApproval
  | some a => .all [a.guard c e.id c.pledgor c.security.holder "Zugegangene Genehmigung der Geschäftsführung" refs,
      if a.attached c e.id c.pledgor c.security.holder then .all [
        ordered e.paidOn a.received Moment.noLaterThan "Genehmigung gilt der belegten Geschäftsführung" refs,
        ordered a.received c.security.atTime Moment.noLaterThan "Genehmigung liegt beim bewerteten Anspruch vor" refs] else .top]

private def ordinaryExpense (c : PartiesAt) (e : Expenditure) (m : ExpenseManagement) : Guard :=
  let refs := [expenseSource]
  .all [e.guard c refs, .any [m.authorized, m.approved c e],
    premise "Der Pfandgläubiger durfte gerade diese Aufwendungen für erforderlich halten (§ 670)"
      m.claimantCouldRegardTheseExpensesAsNecessary refs]

def expenditureRules (c : PartiesAt) (e : Expenditure) (m : ExpenseManagement)
    (enrichment : Option ExpenseEnrichment := none) : List (Branch String) :=
  let refs := [expenseSource]
  let ordinary := ordinaryExpense c e m
  let rest := match enrichment with
    | none => gap "Mit der konkreten Verwendung erlangte und herauszugebende Bereicherung nach § 684 Satz 1" refs
    | some r =>
      if r.expense != e.id || r.pledge != e.pledge then gap "Bereicherung aus der Geschäftsführung wegen gerade dieser Aufwendung" refs
      else .all [.check "Bezifferte Bereicherung im Fall hat eine passende Einheit und einen positiven Betrag"
          (r.amount.currencyUnit == e.claimedAmount.currencyUnit && r.amount.positive),
        premise "Verpfänder erlangte im angegebenen Umfang rechtlich herauszugebende Bereicherung aus dieser konkreten Geschäftsführung"
          r.restitutionConditionsAndScopeEstablished refs]
  let when := tick c.security.atTime
  let baseCost : AncillaryCost := ⟨e.pledge, c.security.holder, e.id, .expenditureReimbursement, e.claimedAmount, e.paidOn, .yes⟩
  let coverage := PledgeIncidentsAndCare.ancillaryCostRule c.security baseCost
  let value := enrichment.map (·.amount)
  [branch "1216-reimbursement-for-necessary-pledged-thing-expenses" refs e.id
      s!"Die Verwendungen sind in Höhe von {e.claimedAmount.units} {e.claimedAmount.currencyUnit} nach den geprüften Regeln der Geschäftsführung ohne Auftrag zu ersetzen."
      ordinary when,
   branch "1216-restitution-of-qualified-enrichment-for-the-expense" refs e.id
      (value.elim "Anspruch nach dem Umfang der herauszugebenden Bereicherung."
        (fun v => s!"Die aus dieser Geschäftsführung herauszugebende Bereicherung beträgt {v.units} {v.currencyUnit}."))
      (.all [e.guard c refs, .deny (.any [m.authorized, m.approved c e]), rest]) when,
   branch "1210-1216-pledge-covers-established-expense-reimbursement" (refs ++ coverage.sources) e.id
     coverage.outcome (.all [ordinary, coverage.guard]) when]

structure InstallationRemoval where
  pledge : PledgeKey
  id : String
  installer : String
  installed : Observation
  byPledgeeOnThisThingInThatRole : Evidence := .unknown
  isThisPersonsLegallyRemovableInstallation : Evidence := .unknown
  mattersAtReview : Evidence := .unknown
  deriving Repr

def installationRemovalRule (c : PartiesAt) (i : InstallationRemoval) : Branch String :=
  let refs := [removalSource]
  branch "1216-pledgee-may-remove-own-installation" refs i.id
    "Der Pfandgläubiger darf die bezeichnete Einrichtung wegnehmen, mit der er diese Pfandsache versehen hat."
    (.all [c.guard refs,
      .check "Die bezeichnete Einrichtung gehört zum konkret geprüften Pfand und wurde vom geprüften Pfandgläubiger angebracht"
        (i.pledge == c.security.key && i.installer == c.security.holder && !i.id.isEmpty),
      ordered c.security.pledge.completed i.installed Moment.noLaterThan "Einrichtung wurde in der bestehenden Pfandbeziehung angebracht" refs,
      ordered i.installed c.security.atTime Moment.noLaterThan "Einrichtung wurde vor der Entnahmeprüfung angebracht" refs,
      premise "Gerade dieser Pfandgläubiger hat die Sache mit der Einrichtung versehen" i.byPledgeeOnThisThingInThatRole refs,
      premise "Gegenstand ist eine Einrichtung im Sinne des § 1216 Satz 2, die dieser Person rechtlich zuzuordnen ist"
        i.isThisPersonsLegallyRemovableInstallation refs,
      premise "Einrichtung ist noch vorhanden und eigenständige Hindernisse der Wegnahme sind geklärt" i.mattersAtReview refs])
    (tick c.security.atTime)

structure ContinuedViolation where
  pledge : PledgeKey
  id : String
  began : Observation
  warning : Communication
  rightOfThisPledgorSubstantiallyViolated : Evidence := .unknown
  sameViolatingBehaviorContinuesAfterWarning : Evidence := .unknown
  eligibleForDeposit : Evidence := .unknown
  deriving Repr

private def ContinuedViolation.guard (v : ContinuedViolation) (c : PartiesAt) (refs : List String) : Guard :=
  .all [c.guard refs,
    .check "Verletzungsvorgang und Pfandsache sind konkret zugeordnet" (v.pledge == c.security.key && !v.id.isEmpty),
    ordered c.security.pledge.completed v.began Moment.noLaterThan "Rechtsverletzung liegt in der belegten Pfandbeziehung" refs,
    premise "Der Pfandgläubiger verletzt ein konkretes Recht dieses Verpfänders in erheblichem Maße"
      v.rightOfThisPledgorSubstantiallyViolated refs,
    v.warning.guard c v.id c.pledgor c.security.holder "Wirksame Abmahnung desselben Verhaltens durch den Verpfänder" refs,
    if v.warning.attached c v.id c.pledgor c.security.holder then .all [
      ordered v.began v.warning.received Moment.noLaterThan "Abmahnung bezieht sich auf bereits begonnenes verletzendes Verhalten" refs,
      ordered v.warning.received c.security.atTime before "Fortsetzung des Verhaltens wird nach wirksamer Abmahnung geprüft" refs] else .top,
    premise "Pfandgläubiger setzt dasselbe verletzende Verhalten ungeachtet der Abmahnung fort"
      v.sameViolatingBehaviorContinuesAfterWarning refs]

def continuedViolationRules (c : PartiesAt) (v : ContinuedViolation) : List (Branch String) :=
  let custody := v.guard c [judicialDepositSource, depositarySource]
  let eligible := premise "Die konkrete Pfandsache eignet sich für die beantragte Hinterlegung" v.eligibleForDeposit
    [judicialDepositSource, depositarySource]
  let t := tick c.security.atTime
  [branch "1217-demand-pledge-deposit-at-creditors-expense" [judicialDepositSource] v.id
    "Der Verpfänder kann Hinterlegung der Pfandsache auf Kosten des Pfandgläubigers verlangen."
    (.all [custody, eligible]) t,
   branch "1217-demand-delivery-to-court-appointed-depositary" [depositarySource] v.id
    "Der Verpfänder kann Ablieferung der zur Hinterlegung ungeeigneten Pfandsache an einen gerichtlich zu bestellenden Verwahrer verlangen."
    (.all [custody, .deny eligible]) t,
   branch "1217-demand-return-instead-against-satisfaction" [returnOnPaymentSource] v.id
    "Der Verpfänder kann anstelle von Hinterlegung oder Ablieferung die Rückgabe des Pfandes gegen Befriedigung des Pfandgläubigers verlangen."
    (v.guard c [returnOnPaymentSource]) t]

structure EarlySatisfaction where
  pledge : PledgeKey
  claim : String
  faceAmount : Money
  paymentTime : Observation
  maturity : Observation := .unknown
  interestFreeAtPayment : Evidence := .unknown
  exactDebtAndPrincipalAmount : Evidence := .unknown
  exactLegalYearFraction : Evidence := .unknown
  yearsNumerator : Nat
  yearsDenominator : Nat
  noOtherStatutoryRate : Evidence := .unknown
  deriving Repr

structure DiscountedAmount where
  numerator : Nat
  denominator : Nat
  deriving Repr, DecidableEq

def amountAtLegalInterest (amount yearsNumerator yearsDenominator : Nat) : DiscountedAmount :=
  ⟨100 * yearsDenominator * amount, 100 * yearsDenominator + 4 * yearsNumerator⟩

def earlySatisfactionRule (c : PartiesAt) (v : ContinuedViolation) (p : EarlySatisfaction) : Branch String :=
  let refs := [earlyDiscountSource, returnOnPaymentSource, Obligations.fourPercentSource]
  let amount := amountAtLegalInterest p.faceAmount.units p.yearsNumerator p.yearsDenominator
  branch "1217-discounted-satisfaction-amount-for-unmatured-interest-free-debt" refs p.claim
    s!"Der für diese vorzeitige Befriedigung nach dem gesetzlichen Zinssatz bestimmte Betrag entspricht exakt {amount.numerator}/{amount.denominator} {p.faceAmount.currencyUnit}."
    (.all [v.guard c refs, .check "Getilgt werden soll exakt die gesicherte Forderung aus der bezeichneten Pfandbestellung"
        (p.pledge == c.security.key && p.claim == c.security.pledge.claim.id && p.faceAmount.positive),
      ordered p.paymentTime c.security.atTime same "Pfand- und Forderungsstatus werden zum angesetzten vorzeitigen Zahlungszeitpunkt geprüft" refs,
      ordered p.paymentTime p.maturity before "Forderung ist zum Zahlungszeitpunkt noch nicht fällig" refs,
      premise "Gerade diese Forderung ist unverzinslich" p.interestFreeAtPayment refs,
      premise "Aktueller Nennbetrag und rechtlich einschlägiger Fälligkeitstermin der gesicherten Forderung sind belegt"
        p.exactDebtAndPrincipalAmount refs,
      premise "Der Zeitbruch in gesetzlichen Jahren ist für dieses konkrete Zahlungs- und Fälligkeitsintervall rechtlich bestimmt"
        p.exactLegalYearFraction refs,
      .check "Dauer zwischen Zahlung und Fälligkeit ist mit einem positiven Jahresbruch angesetzt"
        (0 < p.yearsNumerator && 0 < p.yearsDenominator),
      premise "Für die gesetzliche Abzinsung gilt § 246 mit vier Prozent, eine andere gesetzliche Grundlage ist ausgeschlossen"
        p.noOtherStatutoryRate refs]) (tick p.paymentTime)

structure RiskReview where
  pledge : PledgeKey
  id : String
  observed : Observation
  deteriorationThreatens : Evidence := .unknown
  substantialValueLossThreatens : Evidence := .unknown
  jeopardizesCreditorBecauseOfDeterioration : Evidence := .unknown
  jeopardizesCreditorBecauseOfValueLoss : Evidence := .unknown
  deriving Repr

private def RiskReview.guard (r : RiskReview) (c : PartiesAt) (refs : List String) : Guard :=
  .all [c.guard refs,
    .check "Gefahr betrifft genau das bezeichnete Pfand" (r.pledge == c.security.key && !r.id.isEmpty),
    ordered r.observed c.security.atTime Moment.noLaterThan "Gefahr ist beim Bezugszeitpunkt dieser Prüfung bereits festgestellt" refs]

private def RiskReview.deterioration (r : RiskReview) (refs : List String) : Guard :=
  premise "Bei der geprüften Zeitmarke ist der Verderb gerade dieser Pfandsache zu besorgen" r.deteriorationThreatens refs

private def RiskReview.valueLoss (r : RiskReview) (refs : List String) : Guard :=
  premise "Bei der geprüften Zeitmarke ist eine wesentliche Minderung des Wertes der Pfandsache zu besorgen"
    r.substantialValueLossThreatens refs

inductive ReplacementKind where
  | otherQualifyingSecurity (legalNature : String) (qualifiesAndProtectsThisCreditor : Evidence)
  | surety | unknown | disputed
  deriving Repr

structure ReplacementSecurity where
  pledge : PledgeKey
  risk : String
  id : String
  kind : ReplacementKind
  deriving Repr

def replacementSecurityRules (c : PartiesAt) (r : RiskReview) (s : ReplacementSecurity) : List (Branch String) :=
  let refs := [replacementSecuritySource, excludesSuretySource]
  let scope := Guard.all [r.guard c refs, .any [r.deterioration refs, r.valueLoss refs],
    .check "Bezeichnete Ersatzsicherheit wird für genau dieses gefährdete Pfand verlangt beziehungsweise angeboten"
      (s.pledge == c.security.key && s.risk == r.id && !s.id.isEmpty)]
  let qualifies := match s.kind with
    | .otherQualifyingSecurity how qualified => .all [.check "Art der anderweitigen Sicherheit ist konkret bezeichnet" !how.isEmpty,
        premise "Diese anderweitige Sicherheit genügt rechtlich für den Pfandgläubiger und diese Forderung" qualified refs]
    | .surety => .bottom
    | .unknown => gap "Art und Zulässigkeit der konkret angebotenen Ersatzsicherheit" refs
    | .disputed => premise "Art der beanspruchten Ersatzsicherheit ist streitig" .disputed refs
  let surety := match s.kind with
    | .surety => Guard.top
    | .otherQualifyingSecurity _ _ => .bottom
    | .unknown => gap "Ersatzsicherheit ist eine Bürgschaft" refs
    | .disputed => premise "Bürgschaftscharakter der Ersatzsicherheit ist streitig" .disputed refs
  [branch "1218-demand-return-against-qualified-substitute-security" refs s.id
    "Der Verpfänder kann bei dieser Gefahr Rückgabe der Sache gegen Leistung der rechtlich geeigneten anderen Sicherheit verlangen."
    (.all [scope, qualifies]) (tick c.security.atTime),
   branch "1218-surety-cannot-serve-as-this-substitute-security" [excludesSuretySource] s.id
    "Die angebotene Bürgschaft kann für dieses Rückgabeverlangen keine anderweitige Sicherheit nach § 1218 sein."
    (.all [scope, surety]) (tick c.security.atTime)]

structure PromptAlert where
  communication : Communication
  timely : Evidence := .unknown
  deriving Repr

def deteriorationNoticeRules (c : PartiesAt) (r : RiskReview) (impracticable : Evidence)
    (notice : Option PromptAlert := none) : List (Branch String) :=
  let refs := [deteriorationNoticeSource, impossibleDeteriorationNoticeSource]
  let threat := Guard.all [r.guard c refs, r.deterioration refs]
  let exception := premise "Die unverzügliche Verderbsanzeige ist im konkreten Fall untunlich" impracticable refs
  let duty := Guard.all [threat, .deny exception]
  let given := match notice with
    | none => gap "Tatsächliche unverzügliche Anzeige des drohenden Verderbs an diesen Verpfänder" refs
    | some n => .all [n.communication.guard c r.id c.security.holder c.pledgor "Konkrete Anzeige des drohenden Verderbs" refs,
      if n.communication.attached c r.id c.security.holder c.pledgor then
        ordered (latest r.observed c.security.pledge.completed) n.communication.received Moment.noLaterThan
          "Zugang der Anzeige liegt bei oder nach der ersten rechtlich erheblichen Gefahrenzeit in dieser Pfandbeziehung" refs
      else .top,
      premise "Die konkrete Anzeige ist bei den gegebenen Umständen unverzüglich" n.timely refs]
  [branch "1218-pledgee-must-notify-pledgor-of-threatened-deterioration" [deteriorationNoticeSource] r.id
    "Der Pfandgläubiger muss dem Verpfänder drohenden Verderb unverzüglich anzeigen." duty (tick c.security.atTime),
   branch "1218-impracticable-deterioration-notice-may-be-omitted" [impossibleDeteriorationNoticeSource] r.id
    "Die konkret untunliche Verderbsanzeige darf unterbleiben." (.all [threat, exception]) (tick c.security.atTime),
   branch "1218-deterioration-notice-is-timely-and-legally-given" [deteriorationNoticeSource] r.id
    "Die zugeordnete Verderbsanzeige erreicht den Verpfänder unverzüglich." (.all [duty, given])
    (notice.bind (fun n => tick n.communication.received))]

inductive EmergencyGround where
  | deterioration | valueDecline
  deriving Repr, BEq

structure EmergencySale where
  pledge : PledgeKey
  id : String
  risk : RiskReview
  ground : EmergencyGround
  atTime : Observation
  deriving Repr

private def EmergencySale.guard (s : EmergencySale) (c : PartiesAt) (refs : List String) : Guard :=
  .all [s.risk.guard c refs,
    .check "Verwertungsgegenstand und Gefahrenprüfung betreffen die konkrete Pfandsache" (s.pledge == c.security.key && !s.id.isEmpty),
    ordered s.atTime c.security.atTime same "Verwertungsvorgang und Pfandposition sind zur selben rechtlichen Zeitmarke geprüft" refs,
    match s.ground with
    | .deterioration => .all [s.risk.deterioration refs,
        premise "Drohender Verderb gefährdet gerade die Sicherheit dieses Pfandgläubigers"
          s.risk.jeopardizesCreditorBecauseOfDeterioration refs]
    | .valueDecline => .all [s.risk.valueLoss refs,
        premise "Die wesentliche Wertminderung gefährdet gerade die Sicherheit dieses Pfandgläubigers"
          s.risk.jeopardizesCreditorBecauseOfValueLoss refs]]

def auctionAuthorityRule (c : PartiesAt) (s : EmergencySale) : Branch String :=
  let refs := [auctionAuthoritySource]
  branch "1219-may-have-the-pledge-publicly-auctioned-on-this-ground" refs s.id
    "Die Gefährdung der Sicherheit eröffnet den Weg zur öffentlichen Versteigerung der Pfandsache. Die Zulässigkeit der Durchführung unterliegt weiteren Voraussetzungen."
    (s.guard c refs) (tick s.atTime)

structure AlternativeSecurityPeriod where
  direction : Communication
  firstTimeAfterExpiry : Observation
  reasonableDeadlineToProvideAlternativeSecurity : Evidence := .unknown
  correctEffectiveExpiryUnderApplicableCalendar : Evidence := .unknown
  deriving Repr

structure AuctionSafeguards where
  warning : Option Communication := none
  otherSecurityPeriod : Option AlternativeSecurityPeriod := none
  delayOfDeteriorationAuctionIsDangerous : Evidence := .unknown
  impracticableWarning : Evidence := .unknown
  impracticableToSetPeriod : Evidence := .unknown
  deriving Repr

private def AuctionSafeguards.warned (a : AuctionSafeguards) (s : EmergencySale) (c : PartiesAt) : Guard :=
  let refs := [auctionWarningSource]
  match a.warning with
  | none => gap "Vorangegangene konkrete Androhung an den Verpfänder" refs
  | some w => .all [w.guard c s.id c.security.holder c.pledgor "Verpfänder erhielt die konkret zugeordnete Versteigerungsandrohung" refs,
      if w.attached c s.id c.security.holder c.pledgor then
        ordered w.received s.atTime before "Androhung geht dem konkreten Versteigerungszeitpunkt voraus" refs
      else .top]

private def AuctionSafeguards.urgent (a : AuctionSafeguards) (s : EmergencySale) : Guard :=
  let refs := [urgentWarningSource]
  match s.ground with
  | .deterioration => .all [s.risk.deterioration refs,
      premise "Gerade der Aufschub dieser Versteigerung verbindet sich bei dem drohenden Verderb mit Gefahr"
        a.delayOfDeteriorationAuctionIsDangerous refs]
  | .valueDecline => .bottom

private def AuctionSafeguards.warningException (a : AuctionSafeguards) : Guard :=
  premise "Die konkrete Versteigerungsandrohung ist untunlich" a.impracticableWarning [impossibleAuctionWarningSource]

private def AuctionSafeguards.periodException (a : AuctionSafeguards) : Guard :=
  premise "Die Bestimmung einer angemessenen Frist zur Leistung einer anderweitigen Sicherheit ist untunlich"
    a.impracticableToSetPeriod [impossiblePeriodSource]

private def AuctionSafeguards.periodExpired (a : AuctionSafeguards) (s : EmergencySale) (c : PartiesAt) : Guard :=
  let refs := [substitutePeriodSource]
  match a.otherSecurityPeriod with
  | none => gap "Gegenüber dem Verpfänder bestimmte angemessene Frist zur Leistung anderer Sicherheit" refs
  | some p => .all [p.direction.guard c s.id c.security.holder c.pledgor "Konkrete Fristsetzung zur Leistung anderer Sicherheit" refs,
      if p.direction.attached c s.id c.security.holder c.pledgor then .all [
        ordered p.direction.received p.firstTimeAfterExpiry before "Frist hat nach ihrer konkreten Mitteilung einen Ablaufzeitpunkt" refs,
        ordered p.firstTimeAfterExpiry s.atTime Moment.noLaterThan "Wirksames Fristende ist beim geplanten Verkauf bereits überschritten" refs] else .top,
      premise "Die Frist ist für die Leistung anderweitiger Sicherheit rechtlich angemessen" p.reasonableDeadlineToProvideAlternativeSecurity refs,
      premise "Erste Zeitmarke nach Fristablauf ist für diese konkrete Frist rechtlich bestimmt"
        p.correctEffectiveExpiryUnderApplicableCalendar refs]

private def AuctionSafeguards.guard (a : AuctionSafeguards) (s : EmergencySale) (c : PartiesAt) : Guard :=
  .all [.any [a.warned s c, a.urgent s, a.warningException],
    match s.ground with
    | .deterioration => .top
    | .valueDecline => .any [a.periodExpired s c, a.periodException]]

def auctionSafeguardRules (c : PartiesAt) (s : EmergencySale) (a : AuctionSafeguards) : List (Branch String) :=
  let underlying := s.guard c [auctionAuthoritySource]
  let value := Guard.all [underlying, .check "Veräußerungsbefugnis stützt sich hier auf wesentliche Wertminderung"
    (s.ground == .valueDecline)]
  let when := tick s.atTime
  [branch "1220-warning-required-before-ordinary-auction" [auctionWarningSource] s.id
    "Die Versteigerung setzt eine vorangegangene Androhung an den Verpfänder voraus."
    (.all [underlying, .deny (a.urgent s), .deny a.warningException]) when,
   branch "1220-deterioration-and-delay-danger-excuse-warning" [urgentWarningSource] s.id
    "Die Versteigerungsandrohung darf wegen der mit dem Aufschub verbundenen Gefahr des konkreten Verderbs unterbleiben."
    (.all [underlying, a.urgent s]) when,
   branch "1220-impracticable-auction-warning-may-be-omitted" [impossibleAuctionWarningSource] s.id
    "Die konkret untunliche Versteigerungsandrohung darf unterbleiben."
    (.all [underlying, a.warningException]) when,
   branch "1220-appropriate-substitute-security-period-has-expired" [substitutePeriodSource] s.id
    "Für die durch Wertminderung begründete Versteigerung ist die angemessene gesetzte Frist zur Leistung anderer Sicherheit abgelaufen."
    (.all [value, a.periodExpired s c]) when,
   branch "1220-impracticable-substitute-security-period-may-be-omitted" [impossiblePeriodSource] s.id
    "Die konkret untunliche Fristbestimmung zur Leistung anderer Sicherheit darf unterbleiben."
    (.all [value, a.periodException]) when,
   branch "1219-1220-preconditions-for-the-particular-protective-auction" [auctionAuthoritySource, auctionWarningSource, substitutePeriodSource] s.id
    "Die Versteigerungsbefugnis und die im konkret geprüften Gefahrenweg anwendbaren Anforderungen an Androhung und Frist sind belegt."
    (.all [underlying, a.guard s c]) when]

inductive SaleAgentQualification where
  | broker (publiclyEmpoweredForSalesOfThisKind : Evidence)
  | auctioneer (authorizedForPublicAuction : Evidence)
  | other | unknown | disputed
  deriving Repr

structure AtMarketPrice where
  pledge : PledgeKey
  sale : String
  seller : String
  atTime : Observation
  quotedRate : Money
  proposedOrActualPrice : Money
  exchangeOrMarketRateForThisThingAtThisTime : Evidence := .unknown
  qualification : SaleAgentQualification := .unknown
  deriving Repr

private def AtMarketPrice.guard (m : AtMarketPrice) (c : PartiesAt) (s : String) (refs : List String) : Guard :=
  .all [c.guard refs,
    .check "Konkreter freihändiger Verkauf, Pfandsache und eingesetzte Person sind bestimmt"
      (m.pledge == c.security.key && m.sale == s && !m.sale.isEmpty && !m.seller.isEmpty),
    ordered m.atTime c.security.atTime same "Marktpreis und Verkaufsweise werden beim konkreten Verwertungsereignis bewertet" refs,
    premise "Für die konkrete Pfandsache besteht zu dieser Zeit ein rechtlich festgestellter Börsen- oder Marktpreis"
      m.exchangeOrMarketRateForThisThingAtThisTime refs,
    .check "Verkaufspreis entspricht dem belegten positiven laufenden Preis in derselben Einheit"
      (m.quotedRate.positive && m.proposedOrActualPrice == m.quotedRate),
    match m.qualification with
    | .broker authorized => premise "Handelsmakler ist öffentlich zu gerade solchen Verkäufen ermächtigt" authorized [brokerSource]
    | .auctioneer authorized => premise "Die bezeichnete Person ist zur öffentlichen Versteigerung befugt" authorized [auctioneerSaleSource]
    | .other => .bottom
    | .unknown => gap "Einschlägige Befugnis der beauftragten Verkaufsperson" refs
    | .disputed => premise "Rechtlich einschlägige Befugnis der beauftragten Verkaufsperson ist streitig" .disputed refs]

def freeHandMethodRule (c : PartiesAt) (sale : String) (m : AtMarketPrice) : Branch String :=
  let refs := [freeHandSource] ++ match m.qualification with
    | .broker _ => [brokerSource]
    | .auctioneer _ => [auctioneerSaleSource]
    | _ => [brokerSource, auctioneerSaleSource]
  branch "1221-free-hand-market-price-method" refs sale
    "Bei einer Verwertungsbefugnis ist der Verkauf aus freier Hand zum laufenden Börsen- oder Marktpreis durch die qualifizierte Person als Verkaufsweise zulässig."
    (m.guard c sale refs) (tick m.atTime)

inductive SaleRoute where
  | publicAuction (controls : AuctionSafeguards) (publicFormEstablished : Evidence)
  | freeHand (market : AtMarketPrice) (separateProtectiveRequirementsAreMet : Evidence)
  deriving Repr

structure CompletedSale where
  authority : EmergencySale
  route : SaleRoute
  actuallyCompletedThisSale : Evidence := .unknown
  saleEffectiveUnderApplicableRequirements : Evidence := .unknown
  deriving Repr

private def CompletedSale.actual (sale : CompletedSale) (c : PartiesAt) (refs : List String) : Guard :=
  let s := sale.authority
  .all [c.guard refs,
    .check "Tatsächlicher Verkauf betrifft die bezeichnete Pfandsache und dieselbe Verwertungsakte"
      (s.pledge == c.security.key && !s.id.isEmpty),
    ordered s.atTime c.security.atTime same "Tatsächlicher Verkauf betrifft den festgestellten Bezugszeitpunkt" refs,
    premise "Gerade dieser Verwertungsvorgang hat tatsächlich stattgefunden" sale.actuallyCompletedThisSale refs]

private def CompletedSale.guard (sale : CompletedSale) (c : PartiesAt) : Guard :=
  let s := sale.authority
  let refs := [auctionAuthoritySource]
  .all [sale.actual c refs, s.guard c refs,
    premise "Die Verwertung hat die für die Erlöszuordnung maßgebliche rechtliche Wirkung" sale.saleEffectiveUnderApplicableRequirements refs,
    match sale.route with
    | .publicAuction a isPublic => .all [a.guard s c,
        premise "Durchführung der konkreten Versteigerung ist öffentlich und erfüllt ihre eigenständigen Verfahrensanforderungen"
          isPublic [auctionAuthoritySource]]
    | .freeHand m safeguards => .all [(freeHandMethodRule c s.id m).guard,
        premise "Alle für den freihändigen Schutzverkauf hier rechtlich einschlägigen Schutzanforderungen sind geprüft und erfüllt"
          safeguards [auctionWarningSource, substitutePeriodSource, freeHandSource]]]

structure SaleProceeds where
  pledge : PledgeKey
  sale : String
  id : String
  amount : Money
  received : Observation
  attributedToThisSale : Evidence := .unknown
  deriving Repr

private def SaleProceeds.guard (r : SaleProceeds) (sale : CompletedSale) (c : PartiesAt) : Guard :=
  let refs := [proceedsSubstitutionSource]
  .all [sale.guard c,
    .check "Konkreter Erlös ist demselben Pfand und Verwertungsvorgang zugeordnet"
      (r.pledge == c.security.key && r.sale == sale.authority.id && !r.id.isEmpty && r.amount.positive),
    r.received.seen c.asOf "Konkretes aus der Pfandsache erlangtes Erlösobjekt" refs,
    ordered sale.authority.atTime r.received Moment.noLaterThan "Der nachgewiesene Erlös ist bei oder nach der konkreten Verwertung erlangt" refs,
    premise "Gerade dieser Betrag ist dem Pfandverkauf rechtlich als erlangter Erlös zuzurechnen"
      r.attributedToThisSale refs]

def proceedsRules (c : PartiesAt) (sale : CompletedSale) (r : SaleProceeds)
    (depositRequest : Option Communication := none) : List (Branch String) :=
  let substitution := r.guard sale c
  let refs := [proceedsDepositSource]
  let requested := match depositRequest with
    | none => gap "Verlangen dieses Verpfänders auf Hinterlegung des Erlöses" refs
    | some n => n.guard c r.id c.pledgor c.security.holder "Wirksames Hinterlegungsverlangen des Verpfänders für diesen Erlös" refs
  let when := depositRequest.bind (fun n => tick (latest n.received r.received))
  [branch "1219-existing-proceeds-replace-the-pledged-thing" [proceedsSubstitutionSource] r.id
    s!"Der konkret erlangte Erlös von {r.amount.units} {r.amount.currencyUnit} tritt bei der geprüften Schutzverwertung an die Stelle des Pfandes."
    substitution (tick r.received),
   branch "1219-pledgee-must-deposit-proceeds-on-pledgors-request" refs r.id
    "Der erlangte Erlös ist auf konkret zugeordnetes Verlangen des Verpfänders zu hinterlegen."
    (.all [substitution, requested]) when]

inductive AuctionNoticeHistory where
  | given (notice : PromptAlert)
  | absenceAfterOpportunity (checkedThrough : Observation) (necessityAndFullFailureEstablished : Evidence)
  | unknown | disputed
  deriving Repr

def postAuctionNoticeRules (c : PartiesAt) (sale : CompletedSale) (impracticable : Evidence)
    (history : AuctionNoticeHistory) : List (Branch String) :=
  let src := auctionNotifySource
  let refs := [src, impossibleAuctionNoticeSource, omittedNotifyDamagesSource]
  let s := sale.authority
  let scope := Guard.all [sale.actual c refs, match sale.route with | .publicAuction .. => .top | .freeHand .. => .bottom]
  let excuse := premise "Benachrichtigung über genau diese Versteigerung ist untunlich" impracticable refs
  let duty := Guard.all [scope, .deny excuse]
  let (given, violated, receivedAt, failureAssessedAt) := match history with
    | .given n =>
      let happened := Guard.all [n.communication.guard c s.id c.security.holder c.pledgor "Nachricht von der tatsächlich erfolgten Versteigerung" refs,
        if n.communication.attached c s.id c.security.holder c.pledgor then
          ordered s.atTime n.communication.received Moment.noLaterThan "Benachrichtigung betrifft die bereits erfolgte Versteigerung" refs
        else .top]
      let timely := premise "Die zugeordnete Nachricht ist rechtlich als unverzüglich festgestellt" n.timely refs
      (Guard.all [happened, timely], Guard.all [happened, .deny timely], tick n.communication.received, none)
    | .absenceAfterOpportunity limit established =>
      let verifiedFailure := Guard.all [limit.seen c.asOf "Ende des rechtlich beurteilten Zeitraums für die prompte Benachrichtigung" refs,
        ordered s.atTime limit before "Fristgemäßes Unterlassen wird erst nach der Versteigerung festgestellt" refs,
        premise "Möglichkeit und ausdrückliches Unterlassen der gebotenen rechtzeitigen Nachricht sind für diese Versteigerung festgestellt"
          established refs]
      (.all [.deny verifiedFailure, gap "Tatsächliche rechtzeitige Benachrichtigung" refs], verifiedFailure, none, tick limit)
    | .unknown => (gap "Tatsächliche rechtzeitige Benachrichtigung" refs, gap "Unterlassen der rechtlich gebotenen Benachrichtigung" refs, none, none)
    | .disputed => (premise "Nachträgliche Benachrichtigung ist streitig" .disputed refs,
        premise "Unterlassen der rechtlich gebotenen Benachrichtigung ist streitig" .disputed refs, none, none)
  [branch "1220-must-notify-pledgor-promptly-after-auction" [src] s.id
    "Der Pfandgläubiger muss den Verpfänder von der tatsächlich durchgeführten Versteigerung unverzüglich benachrichtigen."
    duty (tick s.atTime),
   branch "1220-post-auction-notice-actually-received-in-time" [src] s.id
    "Die unverzügliche Benachrichtigung des Verpfänders über die Versteigerung ist rechtlich festgestellt."
    (.all [duty, given]) receivedAt,
   branch "1220-impracticable-post-auction-notice-may-be-omitted" [impossibleAuctionNoticeSource] s.id
    "Die konkret untunliche Benachrichtigung von der Versteigerung darf unterbleiben."
    (.all [scope, excuse]) (tick s.atTime),
   branch "1220-damages-liability-for-omitted-auction-notice" [omittedNotifyDamagesSource] s.id
    "Die festgestellte Unterlassung der unverzüglichen Nachricht löst die gesetzliche Pflicht zum Schadensersatz aus. Kausalität und Betrag eines konkreten Schadens werden gesondert beurteilt."
    (.all [duty, violated]) failureAssessedAt]

private def day (year : Std.Time.Year.Offset) (month : Std.Time.Month.Ordinal) (date : Std.Time.Day.Ordinal) : Moment :=
  ⟨Std.Time.PlainDate.ofYearMonthDayClip year month date, 0⟩

private def july := day 2030 7
private def seen (date : Std.Time.Day.Ordinal) : Observation := .occurred (july date)
private def reviewMoment := day 2030 8 24
private def creditor := "Tara"
private def pledgor := "Yunus"
private def borrower := "Luis"
private def pledgeSubject : MovablesTitle.Object := ⟨⟨"Beweglicher Kühlbehälter K3", .movable⟩, none⟩
private def anotherPledge : PledgeKey := ⟨"Pfand O7", ⟨"Gegenstand W", none⟩⟩
private def issue : MovablePledges.PledgeCase := {
  context := ⟨"Pfand L89", pledgeSubject, pledgor, creditor, reviewMoment, .yes,
    [⟨pledgeSubject.key, july 2, .before, .ownership pledgor, .yes⟩,
     ⟨pledgeSubject.key, july 2, .before, .directPossession pledgor, .yes⟩,
     ⟨pledgeSubject.key, july 2, .atTime, .directPossession creditor, .yes⟩]⟩
  claim := ⟨"Gesicherte Forderung K38", borrower, creditor, .yes, .present .yes⟩
  agreement := ⟨⟨pledgeSubject.key, pledgor, creditor, seen 1, .yes⟩, "Gesicherte Forderung K38", .yes, .yes⟩
  route := .delivery ⟨⟨pledgeSubject.key, pledgor, creditor, seen 2, .yes⟩, .pledgor, .yes, .yes⟩ }

private def activeAt (atTime : Observation) : PartiesAt := ⟨⟨issue, .byOwner, atTime, creditor, .yes⟩, pledgor, .yes⟩
private def active := activeAt (seen 15)
private def key := active.security.key

private def send (id matter : String) (when : Observation) (towardPledgor : Bool := true) : Communication :=
  ⟨key, matter, id, if towardPledgor then creditor else pledgor, if towardPledgor then pledgor else creditor, when, .yes⟩

private def expense : Expenditure := ⟨key, "Verwendung U1", ⟨720, "Cent"⟩, seen 4, .yes, .yes, .yes, .yes⟩
private def labors : ExpenseManagement := ⟨.yes, .yes, .no, .yes, none, .yes⟩
private def againstWill : ExpenseManagement := { labors with meetsActualOrPresumedWill := .no }
private def approvedExpense : ExpenseManagement := { againstWill with
  ratification := some (send "Genehmigung G" expense.id (seen 10) false), validRatificationExcluded := .unknown }
private def enriched : ExpenseEnrichment := ⟨expense.id, key, ⟨220, "Cent"⟩, .yes⟩
private def installation : InstallationRemoval := ⟨key, "Vorrichtung V8", creditor, seen 4, .yes, .yes, .yes⟩

private def violation : ContinuedViolation := ⟨key, "Erhebliche Verletzung A4", seen 5,
  send "Abmahnung AW" "Erhebliche Verletzung A4" (seen 6) false, .yes, .yes, .yes⟩
private def stopped : ContinuedViolation := { violation with sameViolatingBehaviorContinuesAfterWarning := .no }
private def aWarningFromAnotherMatter : ContinuedViolation := { violation with
  warning := send "Abmahnung fremder Vorgang" "Andere Pflichtverletzung" (seen 18) false }
private def incapableOfDeposit : ContinuedViolation := { violation with eligibleForDeposit := .no }
private def early : EarlySatisfaction := ⟨key, issue.claim.id, ⟨10400, "Cent"⟩, seen 15,
  .occurred (day 2031 7 15), .yes, .yes, .yes, 1, 1, .yes⟩

private def deterioration : RiskReview := ⟨key, "Verderb droht D9", seen 8, .yes, .no, .yes, .no⟩
private def loss : RiskReview := ⟨key, "Wesentliche Wertminderung W9", seen 8, .no, .yes, .no, .yes⟩
private def substitute : ReplacementSecurity := ⟨key, deterioration.id, "Ersatzsicherheit S5", .otherQualifyingSecurity "Geldsicherheit" .yes⟩
private def substituteAfterLoss : ReplacementSecurity := { substitute with risk := loss.id }
private def deteriorationAlert : PromptAlert := ⟨send "Verderbsanzeige M3" deterioration.id (seen 9), .yes⟩
private def emergency : EmergencySale := ⟨key, "Schutzverkauf S19", deterioration, .deterioration, seen 15⟩
private def valueAuction : EmergencySale := ⟨key, "Schutzverkauf S20", loss, .valueDecline, seen 15⟩
private def schedule : AlternativeSecurityPeriod := ⟨send "Fristbestimmung FB" valueAuction.id (seen 10), seen 15, .yes, .yes⟩
private def safe : AuctionSafeguards := {
  warning := some (send "Versteigerungsandrohung VD" emergency.id (seen 11))
  delayOfDeteriorationAuctionIsDangerous := .no
  impracticableWarning := .no, impracticableToSetPeriod := .no }
private def safeForLoss : AuctionSafeguards := { safe with
  warning := some (send "Versteigerungsandrohung WV" valueAuction.id (seen 11))
  otherSecurityPeriod := some schedule }
private def urgency : AuctionSafeguards := { safe with warning := none, delayOfDeteriorationAuctionIsDangerous := .yes }
private def warningInfeasible : AuctionSafeguards := { safe with warning := none, impracticableWarning := .yes }
private def substitutionPeriodInfeasible : AuctionSafeguards := { safeForLoss with
  otherSecurityPeriod := none, impracticableToSetPeriod := .yes }
private def periodNotYetExpired : AuctionSafeguards := { safeForLoss with
  otherSecurityPeriod := some { schedule with firstTimeAfterExpiry := seen 16 } }
private def valueNotUrgency : AuctionSafeguards := { safeForLoss with
  warning := some { send "Keine frühere Androhung" valueAuction.id .absent with legallyEffectiveAndSpecific := .no },
  delayOfDeteriorationAuctionIsDangerous := .yes }
private def auctioned : CompletedSale := ⟨emergency, .publicAuction safe .yes, .yes, .yes⟩
private def auctionedIrregularly : CompletedSale := { auctioned with saleEffectiveUnderApplicableRequirements := .no }
private def payout : SaleProceeds := ⟨key, emergency.id, "Erlös R11", ⟨7100, "Cent"⟩, seen 16, .yes⟩
private def depositRequest : Communication := send "Hinterlegungsverlangen HV" payout.id (seen 17) false
private def timelyNotice : PromptAlert := ⟨send "Benachrichtigung Versteigerung BV" emergency.id (seen 16), .yes⟩
private def lateNotice : PromptAlert := ⟨send "Verspätete Benachrichtigung BV" emergency.id (seen 17), .no⟩
private def market : AtMarketPrice := ⟨key, emergency.id, "Verkaufsperson Mika", seen 15, ⟨7100, "Cent"⟩,
  ⟨7100, "Cent"⟩, .yes, .broker .yes⟩
private def soldFromHand : CompletedSale := ⟨emergency, .freeHand market .yes, .yes, .yes⟩

private def findBranch (rules : List (Branch String)) (id : String) : Option (Branch String) := rules.find? (·.id == id)
private def supports (rules : List (Branch String)) (id : String) : Bool := ((findBranch rules id).map (·.supported)).getD false
private def refutes (rules : List (Branch String)) (id : String) : Bool := ((findBranch rules id).map (·.guard.established false)).getD false
private def openBy (rules : List (Branch String)) (id : String) : Bool :=
  ((findBranch rules id).map (fun b => !b.supported && !(b.guard.established false))).getD false
private def effect (rules : List (Branch String)) (id : String) : Option Tick := (findBranch rules id).bind (·.eventAt)

private def refundBranch := "1216-reimbursement-for-necessary-pledged-thing-expenses"
private def refundCoverageBranch := "1210-1216-pledge-covers-established-expense-reimbursement"
private def enrichmentBranch := "1216-restitution-of-qualified-enrichment-for-the-expense"
private def depositBranch := "1217-demand-pledge-deposit-at-creditors-expense"
private def custodianBranch := "1217-demand-delivery-to-court-appointed-depositary"
private def returnBranch := "1217-demand-return-instead-against-satisfaction"
private def substituteBranch := "1218-demand-return-against-qualified-substitute-security"
private def exclusionBranch := "1218-surety-cannot-serve-as-this-substitute-security"
private def warnDeteriorationBranch := "1218-pledgee-must-notify-pledgor-of-threatened-deterioration"
private def omitDeteriorationBranch := "1218-impracticable-deterioration-notice-may-be-omitted"
private def notifiedOfDeteriorationBranch := "1218-deterioration-notice-is-timely-and-legally-given"
private def auctionEligibleBranch := "1219-1220-preconditions-for-the-particular-protective-auction"
private def ongoingNoticeBranch := "1220-must-notify-pledgor-promptly-after-auction"
private def noticePerformedBranch := "1220-post-auction-notice-actually-received-in-time"
private def damagesBranch := "1220-damages-liability-for-omitted-auction-notice"
private def substitutesProceedsBranch := "1219-existing-proceeds-replace-the-pledged-thing"
private def depositProceedsBranch := "1219-pledgee-must-deposit-proceeds-on-pledgors-request"

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem expenditureBasisControlsReimbursementPledgeCoverageAndEnrichment :
    supports (expenditureRules active expense labors) refundBranch = true ∧
    supports (expenditureRules active expense labors) refundCoverageBranch = true ∧
    refutes (expenditureRules active expense againstWill (some enriched)) refundBranch = true ∧
    supports (expenditureRules active expense againstWill (some enriched)) enrichmentBranch = true ∧
    supports (expenditureRules active expense { againstWill with legallyRelevantOverrideUnder679 := .yes }) refundBranch = true ∧
    supports (expenditureRules active expense approvedExpense) refundBranch = true ∧
    refutes (expenditureRules active expense approvedExpense (some enriched)) enrichmentBranch = true ∧
    refutes (expenditureRules active { expense with intentToClaimReimbursement := .no } labors) refundBranch = true ∧
    openBy (expenditureRules active expense { labors with claimantCouldRegardTheseExpensesAsNecessary := .unknown }) refundBranch = true := by decide

set_option maxRecDepth 8192 in
theorem fixtureRemovalDependsOnInstallerAndPreservationRequiresContinuedInfringement :
    (installationRemovalRule active installation).supported = true ∧
    (installationRemovalRule active { installation with installer := pledgor }).guard.established false = true ∧
    supports (continuedViolationRules active violation) depositBranch = true ∧
    refutes (continuedViolationRules active violation) custodianBranch = true ∧
    supports (continuedViolationRules active incapableOfDeposit) custodianBranch = true ∧
    supports (continuedViolationRules active incapableOfDeposit) returnBranch = true ∧
    refutes (continuedViolationRules active stopped) returnBranch = true ∧
    openBy (continuedViolationRules active aWarningFromAnotherMatter) returnBranch = true := by decide

set_option maxRecDepth 8192 in
theorem discountUsesTheFutureInterestFreeDebtAndItsEstablishedInterval :
    (earlySatisfactionRule active violation early).supported = true ∧
    amountAtLegalInterest 10400 1 1 = ⟨1040000, 104⟩ ∧
    (earlySatisfactionRule active violation { early with maturity := seen 14 }).guard.established false = true ∧
    (earlySatisfactionRule active violation { early with interestFreeAtPayment := .no }).guard.established false = true ∧
    openBy [earlySatisfactionRule active violation { early with exactLegalYearFraction := .unknown }]
      "1217-discounted-satisfaction-amount-for-unmatured-interest-free-debt" = true := by decide

theorem discountedAmountSolvesLinearInterest (face yearsNumerator yearsDenominator : Nat) :
    let q := amountAtLegalInterest face yearsNumerator yearsDenominator
    q.numerator * (100 * yearsDenominator + 4 * yearsNumerator) =
      (face * (100 * yearsDenominator)) * q.denominator := by
  simp [amountAtLegalInterest, Nat.mul_comm face (100 * yearsDenominator)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem claimToReplaceCollateralAndDeteriorationNoticeHaveSeparateGuards :
    supports (replacementSecurityRules active deterioration substitute) substituteBranch = true ∧
    supports (replacementSecurityRules active loss substituteAfterLoss) substituteBranch = true ∧
    supports (replacementSecurityRules active loss { substituteAfterLoss with kind := .surety }) exclusionBranch = true ∧
    refutes (replacementSecurityRules active loss { substituteAfterLoss with kind := .surety }) substituteBranch = true ∧
    supports (deteriorationNoticeRules active deterioration .no (some deteriorationAlert)) warnDeteriorationBranch = true ∧
    supports (deteriorationNoticeRules active deterioration .no (some deteriorationAlert)) notifiedOfDeteriorationBranch = true ∧
    refutes (deteriorationNoticeRules active loss .no) warnDeteriorationBranch = true ∧
    supports (deteriorationNoticeRules active { deterioration with observed := seen 1 } .no) warnDeteriorationBranch = true ∧
    supports (deteriorationNoticeRules active deterioration .yes) omitDeteriorationBranch = true ∧
    openBy (deteriorationNoticeRules active deterioration .unknown) warnDeteriorationBranch = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem effectiveAuctionRequiresRiskToTheSecurityAndTheApplicableSafeguards :
    (auctionAuthorityRule active emergency).supported = true ∧
    (auctionAuthorityRule active { emergency with risk := { deterioration with jeopardizesCreditorBecauseOfDeterioration := .no } }).guard.established false = true ∧
    supports (auctionSafeguardRules active emergency safe) auctionEligibleBranch = true ∧
    supports (auctionSafeguardRules active emergency urgency) auctionEligibleBranch = true ∧
    supports (auctionSafeguardRules active emergency warningInfeasible) auctionEligibleBranch = true ∧
    supports (auctionSafeguardRules active valueAuction safeForLoss) auctionEligibleBranch = true ∧
    supports (auctionSafeguardRules active valueAuction substitutionPeriodInfeasible) auctionEligibleBranch = true ∧
    refutes (auctionSafeguardRules active valueAuction periodNotYetExpired) auctionEligibleBranch = true ∧
    refutes (auctionSafeguardRules active valueAuction valueNotUrgency) auctionEligibleBranch = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem resultingProceedsRequireEffectiveSaleButPostAuctionNoticeIsIndependent :
    supports (proceedsRules active auctioned payout (some depositRequest)) substitutesProceedsBranch = true ∧
    supports (proceedsRules active auctioned payout (some depositRequest)) depositProceedsBranch = true ∧
    effect (proceedsRules active auctioned payout (some depositRequest)) substitutesProceedsBranch = tick (seen 16) ∧
    effect (proceedsRules active auctioned payout (some (send "Frühes Verlangen" payout.id (seen 14) false))) depositProceedsBranch = tick (seen 16) ∧
    refutes (proceedsRules active auctioned { payout with received := seen 14 }) substitutesProceedsBranch = true ∧
    refutes (proceedsRules active auctionedIrregularly payout) substitutesProceedsBranch = true ∧
    supports (postAuctionNoticeRules active auctionedIrregularly .no .unknown) ongoingNoticeBranch = true ∧
    supports (postAuctionNoticeRules active auctioned .no (.given timelyNotice)) noticePerformedBranch = true ∧
    supports (postAuctionNoticeRules active auctioned .no (.given lateNotice)) damagesBranch = true ∧
    supports (postAuctionNoticeRules active auctioned .no (.absenceAfterOpportunity (seen 18) .yes)) damagesBranch = true ∧
    refutes (postAuctionNoticeRules active auctioned .yes (.absenceAfterOpportunity (seen 18) .yes)) damagesBranch = true ∧
    openBy (postAuctionNoticeRules active auctioned .no .unknown) damagesBranch = true := by decide

set_option maxRecDepth 8192 in
theorem freeHandSaleNeedsAuthorizedPersonAndPriceAndLeavesFurtherRequirementsOpen :
    (freeHandMethodRule active emergency.id market).supported = true ∧
    (freeHandMethodRule active emergency.id { market with qualification := .auctioneer .yes }).supported = true ∧
    (freeHandMethodRule active emergency.id { market with qualification := .broker .no }).guard.established false = true ∧
    (freeHandMethodRule active emergency.id { market with proposedOrActualPrice := ⟨7000, "Cent"⟩ }).guard.established false = true ∧
    supports (proceedsRules active soldFromHand payout) substitutesProceedsBranch = true ∧
    openBy (proceedsRules active { soldFromHand with route := .freeHand market .unknown } payout) substitutesProceedsBranch = true := by decide

private def scenario (id description : String) (findings : List (Branch String))
    (issues : List String := []) : PackageCase := ⟨"PS-" ++ id, description, findings, reviewMoment.tick?, [], issues⟩

private def expenseAndViolationCases : List PackageCase := [
  scenario "1216-REQUIRED-EXPENDITURE-AND-SECURITY-SCOPE" "Die bezahlte Verwendung für die Pfandsache wurde im Interesse des Verpfänders und entsprechend seinem Willen übernommen. Sie war nach gesonderter Prüfung erforderlich."
    (expenditureRules active expense labors),
  scenario "1216-RATIFIED-MANAGEMENT" "Der Verpfänder genehmigt die genau bezeichnete fremde Geschäftsführung nach der Verwendung."
    (expenditureRules active expense approvedExpense (some enriched)),
  scenario "1216-EXCEPTION-UNDER-679" "Der gesondert belegte Pflichttatbestand des § 679 trägt die Geschäftsführung auch beim ausdrücklich entgegenstehenden Willen des Verpfänders."
    (expenditureRules active expense { againstWill with legallyRelevantOverrideUnder679 := .yes }),
  scenario "1216-RETAINED-ENRICHMENT-SEPARATE" "Das rechtlich herauszugebende Vorteilsvermögen beträgt 220 Cent. Berechtigung und Genehmigung der Geschäftsführung sind ausgeschlossen."
    (expenditureRules active expense againstWill (some enriched)),
  scenario "1216-REIMBURSEMENT-INTENTION-EXCLUDED" "Bei der konkret ausgeführten Geschäftsführung war die Absicht, Ersatz zu verlangen, ausdrücklich ausgeschlossen."
    (expenditureRules active { expense with intentToClaimReimbursement := .no } labors),
  scenario "1216-NECESSITY-OPEN" "Ob der Pfandgläubiger die konkrete Verwendung für erforderlich halten durfte, bleibt offen."
    (expenditureRules active expense { labors with claimantCouldRegardTheseExpensesAsNecessary := .unknown }),
  scenario "1216-PLEDGEE-INSTALLED-THE-FIXTURE" "Die Pfandgläubigerin hat die Einrichtung selbst an der Pfandsache angebracht. Die rechtliche Entnahmesituation ist für diese Sache begutachtet."
    [installationRemovalRule active installation],
  scenario "1216-ANOTHER-PERSON-INSTALLED-THE-FIXTURE" "Die festgestellte Einrichtung stammt vom Verpfänder."
    [installationRemovalRule active { installation with installer := pledgor }],
  scenario "1217-CONTINUED-MAJOR-INFRINGEMENT-DEPOSIT" "Die nachgewiesene erhebliche Verletzung setzt sich nach wirksamer Abmahnung desselben Verhaltens fort. Die Sache eignet sich zur Hinterlegung."
    (continuedViolationRules active violation),
  scenario "1217-COURT-DEPOSITARY-FOR-UNSUITABLE-THING" "Wegen fortgesetzter erheblicher Rechtsverletzung ist Ablieferung zu prüfen. Die Pfandsache eignet sich ausdrücklich nicht zur Hinterlegung."
    (continuedViolationRules active incapableOfDeposit),
  scenario "1217-NO-CONTINUATION-AFTER-WARNING" "Das zunächst erheblich verletzende Verhalten wurde nach der wirksamen Abmahnung eingestellt."
    (continuedViolationRules active stopped),
  scenario "1217-WARNING-ABOUT-DIFFERENT-CONDUCT" "Das einzige Abmahnschreiben in der Akte betrifft eine andere Pflichtverletzung."
    (continuedViolationRules active aWarningFromAnotherMatter),
  scenario "1217-INTEREST-FREE-DEBT-DISCOUNT" "Die vorzeitige Zahlung liegt rechtlich ein Jahr vor Fälligkeit. Auf 104 Euro unverzinsliche Schuld genügt bei vier Prozent gesetzlicher Jahresverzinsung exakt der Gegenwert von 100 Euro."
    [earlySatisfactionRule active violation early],
  scenario "1217-DISCOUNT-DENIED-FOR-MATURE-CLAIM" "Die Forderung war schon vor der vorgesehenen Zahlung fällig."
    [earlySatisfactionRule active violation { early with maturity := seen 14 }],
  scenario "1217-DISCOUNT-DENIED-FOR-INTEREST-BEARING-CLAIM" "Für die zu tilgende Forderung sind Zinsen geschuldet."
    [earlySatisfactionRule active violation { early with interestFreeAtPayment := .no }],
  scenario "1217-LEGAL-FRACTION-OPEN" "Zahlungszeit und Fälligkeit sind bezeichnet. Der für den konkreten Zeitabschnitt rechtlich maßgebliche Jahresbruch ist ungeklärt."
    [earlySatisfactionRule active violation { early with exactLegalYearFraction := .unknown }]]

private def riskAndAuctionCases : List PackageCase := [
  scenario "1218-REPLACEMENT-SECURITY-DESPITE-SUFFICIENT-CREDIT-COVERAGE" "Drohender Verderb und eine rechtlich geeignete Ersatzsicherheit sind festgestellt. Die Sicherheit des Gläubigers ist im konkreten Fall davon noch nicht gefährdet."
    (replacementSecurityRules active { deterioration with jeopardizesCreditorBecauseOfDeterioration := .no } substitute ++
      [auctionAuthorityRule active { emergency with risk := { deterioration with jeopardizesCreditorBecauseOfDeterioration := .no } }]),
  scenario "1218-VALUE-DECLINE-AND-OTHER-SECURITY" "Die zu besorgende wesentliche Wertminderung ist festgestellt. Der Verpfänder bietet eine überprüfte anderweitige Sicherheit."
    (replacementSecurityRules active loss substituteAfterLoss ++ deteriorationNoticeRules active loss .no),
  scenario "1218-SURETY-PROHIBITED" "Anstelle der geeigneten Ersatzsicherheit bietet der Verpfänder ausschließlich eine Bürgschaft."
    (replacementSecurityRules active loss { substituteAfterLoss with kind := .surety }),
  scenario "1218-DUTY-AND-PROMPT-DETERIORATION-NOTICE" "Drohender Verderb und unverzügliche wirksame Anzeige an den Verpfänder sind gesondert festgestellt."
    (deteriorationNoticeRules active deterioration .no (some deteriorationAlert)),
  scenario "1218-PREEXISTING-ONGOING-DETERIORATION" "Drohender Verderb wurde schon vor Verpfändung bekannt und besteht im relevanten Pfandzeitpunkt fort."
    (deteriorationNoticeRules active { deterioration with observed := seen 1 } .no),
  scenario "1218-IMPRACTICABLE-DETERIORATION-NOTICE" "Unter den konkret festgestellten Umständen ist die Verderbsanzeige untunlich."
    (deteriorationNoticeRules active deterioration .yes),
  scenario "1218-NOTICE-PRACTICABILITY-OPEN" "Drohender Verderb ist festgestellt. Ob seine Anzeige untunlich ist, lässt die Akte offen."
    (deteriorationNoticeRules active deterioration .unknown),
  scenario "1219-PUBLIC-AUCTION-AFTER-WARNING" "Drohender Verderb gefährdet die Sicherheit des Pfandgläubigers. Die beabsichtigte öffentliche Versteigerung ist zuvor passend angedroht."
    ([auctionAuthorityRule active emergency] ++ auctionSafeguardRules active emergency safe),
  scenario "1220-URGENT-DETERIORATION-EXCUSES-PREWARNING" "Bei drohendem Verderb verursacht der Aufschub der Versteigerung eine konkret belegte Gefahr."
    (auctionSafeguardRules active emergency urgency ++ postAuctionNoticeRules active { auctioned with route := .publicAuction urgency .yes } .no .unknown),
  scenario "1220-IMPRACTICABLE-AUCTION-WARNING" "Gerade die Androhung der Versteigerung ist untunlich."
    (auctionSafeguardRules active emergency warningInfeasible),
  scenario "1220-DECLINE-REQUIRES-EXPIRED-SUBSTITUTE-SECURITY-PERIOD" "Für die wertbedingte Versteigerung erhielt der Verpfänder die Androhung und eine angemessene Frist zur Leistung anderer Sicherheit. Die Versteigerung liegt am ersten Zeitpunkt nach dem geprüften Fristablauf."
    (auctionSafeguardRules active valueAuction safeForLoss),
  scenario "1220-DECLINE-PERIOD-NOT-YET-EXPIRED" "Die unabhängig rechtlich bestimmte Frist läuft zur geplanten Versteigerung wegen Wertminderung noch."
    (auctionSafeguardRules active valueAuction periodNotYetExpired),
  scenario "1220-IMPRACTICABLE-SUBSTITUTE-SECURITY-PERIOD" "Die Bestimmung einer angemessenen Frist zur Stellung anderer Sicherheit ist untunlich. Eine wirksame Androhung ist gesondert belegt."
    (auctionSafeguardRules active valueAuction substitutionPeriodInfeasible),
  scenario "1220-VALUE-DECLINE-DOES-NOT-USE-DETERIORATION-EXCUSE" "Die Verwertung stützt sich ausschließlich auf Wertminderung. Die Androhung fehlt ausdrücklich und wäre den Umständen nach tunlich."
    (auctionSafeguardRules active valueAuction valueNotUrgency)]

private def saleAndNoticeCases : List PackageCase := [
  scenario "1219-PROCEEDS-SUBSTITUTE-AND-DEPOSIT-DEMAND" "Nach der wirksamen Versteigerung am 15. Juli geht der konkrete Erlös am 16. Juli ein. Der Verpfänder verlangt am 17. Juli seine Hinterlegung."
    (proceedsRules active auctioned payout (some depositRequest)),
  scenario "1219-NO-SUBSTITUTION-BEFORE-PROCEEDS-RECEIPT" "Der Erlös soll aus einer erst später vorgenommenen Versteigerung stammen. Diese zeitliche Angabe sperrt die Zuordnung."
    (proceedsRules active auctioned { payout with received := seen 14 }),
  scenario "1219-IRREGULAR-AUCTION-SUBSTITUTION-SEPARATE-FROM-NOTICE" "Eine tatsächliche Versteigerung ist belegt. Der Sachverhalt ergibt ausdrücklich keine rechtlich wirksame Schutzverwertung."
    (proceedsRules active auctionedIrregularly payout ++ postAuctionNoticeRules active auctionedIrregularly .no .unknown),
  scenario "1220-PROMPT-NOTICE-AFTER-AUCTION" "Die Zuordnung und unverzügliche Benachrichtigung nach konkret durchgeführter öffentlicher Versteigerung sind belegt."
    (postAuctionNoticeRules active auctioned .no (.given timelyNotice)),
  scenario "1220-TIMELY-NOTICE-EXPLICITLY-OMITTED" "Nach dem rechtlich maßgeblichen Prüfzeitraum steht das Unterlassen der möglichen rechtzeitigen Nachricht fest."
    (postAuctionNoticeRules active auctioned .no (.absenceAfterOpportunity (seen 18) .yes)),
  scenario "1220-NOTICE-AFTER-THE-REQUIRED-TIME" "Die zugeordnete Nachricht ist verspätet zugegangen. Ihr späterer Zugang ist festgestellt."
    (postAuctionNoticeRules active auctioned .no (.given lateNotice)),
  scenario "1220-IMPRACTICABLE-POST-AUCTION-NOTICE" "Im konkreten Fall ist die nachträgliche Benachrichtigung untunlich."
    (postAuctionNoticeRules active auctioned .yes (.absenceAfterOpportunity (seen 18) .yes)),
  scenario "1220-NOTICE-ACTUAL-PERFORMANCE-OPEN" "Die rechtlich geschuldete Benachrichtigung steht fest. Über ihre tatsächliche Erfüllung gibt die Akte keine Auskunft."
    (postAuctionNoticeRules active auctioned .no .unknown),
  scenario "1221-FREE-HAND-SALE-BY-AUTHORIZED-BROKER" "Die Verkaufsweise zum laufenden Marktpreis wird mit dem öffentlich zu solchen Verkäufen ermächtigten Handelsmakler geprüft."
    [freeHandMethodRule active emergency.id market],
  scenario "1221-FREE-HAND-SALE-BY-AUTHORIZED-AUCTIONEER" "Eine öffentlich zur Versteigerung befugte Person soll die Pfandsache zum festgestellten laufenden Preis verkaufen."
    [freeHandMethodRule active emergency.id { market with qualification := .auctioneer .yes }],
  scenario "1221-DIFFERENT-PRICE-DOES-NOT-QUALIFY" "Vorgesehen ist ein Betrag unter dem ausdrücklich belegten laufenden Marktpreis."
    [freeHandMethodRule active emergency.id { market with proposedOrActualPrice := ⟨7000, "Cent"⟩ }],
  scenario "1221-FREE-HAND-SALE-PROCEEDS" "Die Gefahr, rechtmäßige Durchführung des freihändigen Verkaufs, dessen laufender Preis und der erhaltene Erlös sind in derselben Akte belegt."
    ([freeHandMethodRule active emergency.id market] ++ proceedsRules active soldFromHand payout),
  scenario "1221-FREE-HAND-SALE-OTHER-REQUIREMENTS-OPEN" "Der laufende Marktpreis und die Berechtigung der Verkaufsperson sind geprüft. Weitere für diese Schutzverwertung anwendbare Anforderungen bleiben offen."
    ([freeHandMethodRule active emergency.id market] ++
      proceedsRules active { soldFromHand with route := .freeHand market .unknown } payout)
    ["Die Voraussetzungen für die rechtmäßige Schutzverwertung bleiben gesondert von der Verkaufsweise prüfbar."]]

def package : Package :=
  ⟨"pledge-protection-and-substitution", "Verwendungen, Pfandschutz, Schutzverwertung und Erlös nach §§ 1216–1221 BGB",
    expenseAndViolationCases ++ riskAndAuctionCases ++ saleAndNoticeCases⟩

end GermanLegalLean.BGB.PledgeProtectionAndSubstitution
