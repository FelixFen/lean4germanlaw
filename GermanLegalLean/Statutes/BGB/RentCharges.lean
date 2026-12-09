import GermanLegalLean.Statutes.BGB.GroundChargeEffects
import GermanLegalLean.Statutes.BGB.MortgageProtection

namespace GermanLegalLean.BGB.RentCharges

open AvoidanceGrounds (Moment Observation)
open FindCompletion (Deadline)
open GroundChargeEffects (EstablishedCharge PaymentPlaceCase)
open MortgageEstablishmentAndScope (Money)
open LandRegisterTransactions (AgreementFacts BurdensAssessment ProtectionFacts RegisterApplication RestrictionEvent)
open PerformanceBreach (Occurrence Record)

abbrev recurringChargeSource := "bgb.1199.1.1.specific-sum-payable-from-land-on-recurring-dates"
abbrev determineRedemptionSumSource := "bgb.1199.2.1.determine-the-rent-redemption-sum-on-creation"
abbrev registerRedemptionSumSource := "bgb.1199.2.2.state-the-redemption-sum-in-the-register"
abbrev installmentAnalogySource := "bgb.1200.1.1.mortgage-interest-rules-apply-to-individual-installments"
abbrev redemptionAnalogySource := "bgb.1200.1.1.ground-charge-capital-rules-apply-to-redemption-sum"
abbrev actualCapitalEffectSource := "bgb.1200.2.1.payment-to-creditor-has-the-effect-of-capital-payment"
abbrev ownerRedemptionSource := "bgb.1201.1.1.owner-holds-the-redemption-right"
abbrev creditorCannotAcquireRedemptionRightSource := "bgb.1201.2.1.creditor-cannot-be-granted-redemption-demand-right"
abbrev dangerDemandSource := "bgb.1201.2.2.creditor-can-demand-redemption-sum-in-1133-sentence-2-case"
abbrev noticeRequiredSource := "bgb.1202.1.1.owner-redemption-requires-prior-notice"
abbrev noticePeriodSource := "bgb.1202.1.2.six-month-period-unless-otherwise-determined"
abbrev noticeRestrictionSource := "bgb.1202.2.1.guarantee-of-notice-after-thirty-years-with-six-months"
abbrev demandAfterOwnerNoticeSource := "bgb.1202.3.1.creditor-demand-after-owner-notice-period-expired"
abbrev rentToOrdinarySource := "bgb.1203.1.rent-charge-can-be-converted-to-ordinary-ground-charge"
abbrev ordinaryToRentSource := "bgb.1203.1.ordinary-ground-charge-can-be-converted-to-rent-charge"
abbrev conversionConsentSource := "bgb.1203.2.equal-or-lower-ranked-participant-consent-not-required-as-such"

private def premise (label : String) (value : Evidence) (refs : List String) : Guard := .fact label value refs
private def gap (label : String) (refs : List String) : Guard := premise label .unknown refs
private def complete (label : String) (value : Evidence) (refs : List String) : Guard :=
  premise label (if value == .no then .unknown else value) refs
private def tick (o : Observation) : Option Tick := o.when?.bind Moment.tick?
private def before (a b : Moment) : Bool := a.noLaterThan b && !b.noLaterThan a
private def same (a b : Moment) : Bool := a.noLaterThan b && b.noLaterThan a
private def moneyText (a : Money) : String := s!"{a.units} {a.currencyUnit}"

private def ordered (label : String) (refs : List String) (a b : Observation) (accept : Moment → Moment → Bool) : Guard :=
  match a, b with
  | .occurred x, .occurred y => .check label (accept x y)
  | .disputed, _ | _, .disputed => premise label .disputed refs
  | .absent, _ | _, .absent => .bottom
  | _, _ => gap label refs

private def tiedTick (o : Observation) (t : Option Tick) (label : String) (refs : List String) : Guard :=
  match o with
  | .occurred moment => match moment.tick?, t with
    | some seen, some expected => .check label (seen == expected)
    | _, _ => gap label refs
  | .absent => .bottom
  | .disputed => premise label .disputed refs
  | .unknown => gap label refs

private def branch (id : String) (sources : List String) (subject outcome : String) (guard : Guard) (t : Option Tick := none) : Branch String :=
  ⟨id, sources.eraseDups, subject, outcome, guard, if guard.established then t else none⟩

inductive RentSchedule where
  | eachWeeks (weeks : Nat)
  | eachMonths (months : Nat)
  | otherEstablishedRegularTerms (description : String) (legallyRecurringRegularly : Evidence)
  | nonrecurring | unknown | disputed
  deriving Repr

def RentSchedule.guard (s : RentSchedule) (refs : List String) : Guard :=
  match s with
  | .eachWeeks weeks => .check s!"Regelmäßiger zeitlicher Abstand von {weeks} Wochen ist bestimmt" (0 < weeks)
  | .eachMonths months => .check s!"Regelmäßiger zeitlicher Abstand von {months} Monaten ist bestimmt" (0 < months)
  | .otherEstablishedRegularTerms description regular => .all [.check "Rechtlich einschlägige Terminreihe ist bezeichnet" !description.isEmpty,
      premise "Die bezeichneten Zahlungstermine kehren in rechtlich regelmäßiger Weise wieder" regular refs]
  | .nonrecurring => .bottom
  | .unknown => gap "Rechtlich bestimmte, regelmäßig wiederkehrende Zahlungstermine" refs
  | .disputed => premise "Regelmäßigkeit der Zahlungstermine ist streitig" .disputed refs

structure RegisteredRedemptionSum where
  rent : String
  parcel : String
  registry : String
  registeredAmount : Money
  registeredAt : Observation := .unknown
  registerSpecifiesThisRedemptionSum : Evidence := .unknown
  deriving Repr

structure RentCharge where
  standing : EstablishedCharge
  registry : String
  periodicSum : Money
  schedule : RentSchedule
  recurringSumOwedOutOfThisLand : Evidence := .unknown
  redemptionSumDeterminedByCreation : Evidence := .unknown
  redemptionEntry : Record RegisteredRedemptionSum := {}
  deriving Repr

def RentCharge.redemptionAmount (f : RentCharge) : Money := f.standing.charge.capital

def RentCharge.periodicTerms (f : RentCharge) : Guard :=
  let refs := [recurringChargeSource]
  .all [f.standing.charge.scope, .check "Die einzelne wiederkehrende Geldleistung ist bestimmt" f.periodicSum.positive,
    f.schedule.guard refs,
    premise "Diese bestimmte Geldsumme ist nach dem Bestellungsinhalt zu den wiederkehrenden Terminen aus dem Grundstück zu zahlen"
      f.recurringSumOwedOutOfThisLand refs]

def RentCharge.redemptionTerms (f : RentCharge) : Guard :=
  let refs := [determineRedemptionSumSource]
  .all [.check "Der konkret bestimmte Geldbetrag der Ablösung ist beziffert" f.redemptionAmount.positive,
    premise "Bei der geprüften Bestellung ist gerade dieser Betrag zur Ablösung der Rentenschuld bestimmt"
      f.redemptionSumDeterminedByCreation refs]

def RentCharge.registeredRedemption (f : RentCharge) : Guard :=
  let c := f.standing.charge
  let refs := [registerRedemptionSumSource]
  f.redemptionEntry.guard "Grundbucheintrag der konkreten Ablösungssumme" refs (fun r => .all [
    .check "Der genannte Betrag steht für diese Rentenschuld am selben Grundstück im bezeichneten Grundbuch"
      (r.rent == c.id && r.parcel == c.land.id && r.registry == f.registry && !f.registry.isEmpty && r.registeredAmount == f.redemptionAmount),
    r.registeredAt.seen c.asOf "Genau diese Ablösungssumme ist tatsächlich eingetragen" refs,
    ordered "Eintragung gehört zur geprüften Bestellung und liegt spätestens bei ihrem Wirksamwerden vor"
      refs r.registeredAt f.standing.began Moment.noLaterThan,
    premise "Dieser Eintrag bestimmt rechtlich die Ablösungssumme für die geprüfte Rentenschuld"
      r.registerSpecifiesThisRedemptionSum refs])

def RentCharge.scope (f : RentCharge) : Guard :=
  .all [f.periodicTerms, f.redemptionTerms, f.registeredRedemption, f.standing.scope [recurringChargeSource]]

private def RentCharge.particularMoment (f : RentCharge) (when : Observation) (refs : List String) : Guard :=
  .all [f.scope, when.seen f.standing.charge.asOf "Maßgebliches Ereignis ist mit Zeitpunkt belegt" refs,
    ordered "Die betrachtete Rentenschuld besteht bereits beim bezeichneten Ereignis" refs f.standing.began when Moment.noLaterThan]

def creationRules (f : RentCharge) : List (Branch String) :=
  let c := f.standing.charge
  [branch "1199-regularly-recurring-specific-rent-may-be-secured-on-land" [recurringChargeSource] c.id
    s!"Die Grundschuld kann als Rentenschuld mit der einzelnen Zahlung von {moneyText f.periodicSum} aus dem Grundstück zu regelmäßigen Terminen ausgestaltet werden."
    f.periodicTerms,
   branch "1199-redemption-required-sum-determined-on-creation" [determineRedemptionSumSource] c.id
    s!"Für diese Rentenschuld ist der Betrag zur Ablösung bei Bestellung bestimmt ({moneyText f.redemptionAmount})."
    (.all [f.periodicTerms, f.redemptionTerms]),
   branch "1199-redemption-amount-entered-for-this-rent-charge" [registerRedemptionSumSource] c.id
    "Der Registereintrag gibt die konkret bestimmte Ablösungssumme dieser Rentenschuld an."
    (.all [f.periodicTerms, f.redemptionTerms, f.registeredRedemption])
    (f.redemptionEntry.selected.bind (fun r => tick r.registeredAt)),
   branch "1199-rent-charge-effectively-created" [recurringChargeSource, determineRedemptionSumSource, registerRedemptionSumSource] c.id
    "Die wirksame Rentenschuld mit wiederkehrenden Rentenzahlungen und der bestimmten eingetragenen Ablösungssumme ist belegt."
    f.scope (tick f.standing.began)]

structure IndividualRentPayment where
  installment : String
  rent : String
  parcel : String
  amount : Money
  due : Observation := .unknown
  exactlyThisRecurringTermAndSum : Evidence := .unknown
  legallyOutstandingAtReview : Evidence := .unknown
  deriving Repr

def IndividualRentPayment.scope (p : IndividualRentPayment) (f : RentCharge) (refs : List String) : Guard :=
  let c := f.standing.charge
  .all [f.scope,
    .check "Einzelleistung gehört zu diesem Grundstück, dieser Rentenschuld und ihrem festgelegten Leistungsbetrag"
      (!p.installment.isEmpty && p.rent == c.id && p.parcel == c.land.id && p.amount == f.periodicSum),
    ordered "Der zugeordnete Zahlungstermin liegt bei oder nach Begründung der Rentenschuld" refs
      f.standing.began p.due Moment.noLaterThan,
    premise "Termin und Geldsumme sind nach dem rechtlich geprüften Inhalt als diese wiederkehrende Rentenleistung bestimmt"
      p.exactlyThisRecurringTermAndSum refs]

inductive InterestRuleQuestion where
  | arrearsUnder1178
  | otherIdentifiedRule (citation : String) (legallyCoversThisInstallment : Evidence)
  | unknown | disputed
  deriving Repr

def installmentAnalogyRule (f : RentCharge) (p : IndividualRentPayment) (kind : InterestRuleQuestion) : Branch String :=
  let refs := [installmentAnalogySource]
  let (name, qualified, linkedSources) := match kind with
    | .arrearsUnder1178 => ("§ 1178", Guard.all [p.due.seen f.standing.charge.asOf "Fälligkeit der konkreten einzelnen Rentenleistung" refs,
        premise "Ein Rückstand dieser Einzelleistung ist im Prüfzeitpunkt gesondert nachgewiesen"
          p.legallyOutstandingAtReview refs], [MortgageArrearsAndDeletion.arrearsEndsSource])
    | .otherIdentifiedRule name e => (name, Guard.all [
        .check "Vorschrift und konkrete Frage für Hypothekenzinsen sind bezeichnet" !name.isEmpty,
        premise "Die konkrete Regel zu Hypothekenzinsen passt im geprüften Ausschnitt auf diese Einzelleistung" e refs], [])
    | .unknown => ("betreffende Vorschrift", gap "Konkret einschlägige Hypothekenzinsregel zur Einzelleistung" refs, [])
    | .disputed => ("betreffende Vorschrift", premise "Passende Hypothekenzinsregel zur Einzelleistung ist streitig" .disputed refs, [])
  branch "1200-identified-mortgage-interest-rule-applies-to-this-individual-installment" (refs ++ linkedSources) p.installment
    s!"Die bezeichnete Hypothekenzinsregel ({name}) findet für diese einzelne Rentenleistung entsprechende Anwendung."
    (.all [p.scope f refs, qualified])

def redemptionPaymentPlaceRules (f : RentCharge) (p : PaymentPlaceCase) : List (Branch String) :=
  let refs := [redemptionAnalogySource]
  let c := f.standing.charge
  let capitalComponent := match p.component with
    | .principal => Guard.top
    | .interest | .ancillary => Guard.bottom
    | .unknown => gap "Zahlungsort muss für die Ablösungssumme als Kapital bestimmt sein" refs
    | .disputed => premise "Zuordnung der Zahlung zum Kapital oder zu anderen Leistungen ist streitig" .disputed refs
  let matching := Guard.all [f.scope,
    .check "Die Zahlungsortsakte betrifft die Ablösungssumme genau dieser Rentenschuld und dasselbe Grundstück"
      (p.right.charge.id == c.id && p.right.charge.land.id == c.land.id && p.right.charge.capital == f.redemptionAmount &&
        same p.right.charge.asOf c.asOf && p.registry == f.registry), capitalComponent]
  (GroundChargeEffects.paymentPlaceRules p).map fun found =>
    branch ("1200-redemption-" ++ found.id) (refs ++ found.sources) c.id
      ("Für die Ablösungssumme gilt die entsprechende Grundschuldkapitalregel. " ++ found.outcome)
      (.all [matching, found.guard]) found.eventAt

inductive CapitalRuleQuestion where
  | maturityControlledBySpecialRules
  | otherIdentifiedCapitalRule (reference : String) (whenCompatibleWith1201And1202 : Evidence)
  | unknown | disputed
  deriving Repr

def redemptionCapitalRule (f : RentCharge) (q : CapitalRuleQuestion) : Branch String :=
  let refs := [redemptionAnalogySource]
  let (message, qualified, cited) := match q with
    | .maturityControlledBySpecialRules =>
      ("Die Ablösungssumme fällt unter die entsprechende Grundschuldkapitalregel. Für Ausübung, Fälligkeit und Forderung gehen §§ 1201–1202 vor.", Guard.top,
        [ownerRedemptionSource, dangerDemandSource, noticeRequiredSource, demandAfterOwnerNoticeSource])
    | .otherIdentifiedCapitalRule reference applies =>
      (s!"{reference} gilt für die Ablösungssumme im konkret bezeichneten Umfang entsprechend.",
        .all [.check "Konkrete Grundschuldkapitalregel im Fall ist bezeichnet" !reference.isEmpty,
          premise "Diese Regel ist im bezeichneten Umfang mit dem Sonderrecht der Rentenschuld vereinbar" applies refs], [])
    | .unknown => ("Entsprechende Kapitalregel ist noch konkret zu bestimmen.", gap "Dingliche Frage und konkret einschlägige Grundschuldkapitalregel" refs, [])
    | .disputed => ("Entsprechende Kapitalregel ist streitig.", premise "Zuordnung der Kapitalregel ist streitig" .disputed refs, [])
  branch "1200-redemption-sum-follows-specific-ground-charge-capital-rule" (refs ++ cited) f.standing.charge.id message
    (.all [f.scope, qualified])

inductive CapitalPaymentConsequence where
  | ownerAcquisition (person : String) (propertyEffectLegallyEstablished : Evidence)
  | realRightExtinguished (legalBasis : String) (propertyEffectLegallyEstablished : Evidence)
  | otherEffect (description : String) (specificEffectUnderCapitalPaymentLegallyEstablished : Evidence)
  | unknown | disputed
  deriving Repr

structure RedemptionPayment where
  receipt : String
  rent : String
  parcel : String
  payer : String
  toCreditor : String
  amount : Money
  occurred : Observation := .unknown
  paymentEffectivelyReceived : Evidence := .unknown
  recipientHoldsThisRentChargeAtPayment : Evidence := .unknown
  satisfiesExactlyTheRedemptionSum : Evidence := .unknown
  correspondingCapitalEffect : CapitalPaymentConsequence := .unknown
  deriving Repr

def RedemptionPayment.scope (r : RedemptionPayment) (f : RentCharge) : Guard :=
  let c := f.standing.charge
  let refs := [actualCapitalEffectSource]
  .all [f.particularMoment r.occurred refs,
    .check "Zahlungsbeleg betrifft diese Rentenschuld am selben Grundstück und exakt die Ablösungssumme"
      (!r.receipt.isEmpty && r.rent == c.id && r.parcel == c.land.id && !r.payer.isEmpty && !r.toCreditor.isEmpty && r.amount == f.redemptionAmount),
    premise "Die exakt bezeichnete Zahlung ist beim Empfänger tatsächlich und wirksam bewirkt" r.paymentEffectivelyReceived refs,
    premise "Empfänger war beim geprüften Leistungsvorgang Gläubiger dieser Rentenschuld" r.recipientHoldsThisRentChargeAtPayment refs,
    premise "Die Zahlung ist rechtlich auf die genau bezeichnete Ablösungssumme geleistet" r.satisfiesExactlyTheRedemptionSum refs]

def redemptionPaymentRules (f : RentCharge) (r : RedemptionPayment) : List (Branch String) :=
  let refs := [actualCapitalEffectSource]
  let c := f.standing.charge
  let (outcome, effect) := match r.correspondingCapitalEffect with
    | .ownerAcquisition person law =>
      (s!"Für diese Ablösung trägt der gesondert festgestellte dingliche Erwerb durch den Eigentümer {person} entsprechend der Kapitalzahlung.",
        .all [.check "Erwerbende Eigentümerperson ist identifiziert" !person.isEmpty,
          premise "Der entsprechende Kapitalzahlungsfall bewirkt rechtlich gerade den Übergang in die angegebene Eigentümerposition" law refs])
    | .realRightExtinguished basis law =>
      (s!"Die dingliche Position erlischt in diesem gesondert festgestellten entsprechenden Kapitalzahlungsfall ({basis}).",
        .all [.check "Erlöschensgrund der konkreten Kapitalwirkung ist bezeichnet" !basis.isEmpty,
          premise "Entsprechende Kapitalzahlungswirkung ist gerade das konkret rechtlich geprüfte Erlöschen" law refs])
    | .otherEffect description law =>
      (s!"Für die Ablösung trägt die rechtlich geprüfte entsprechende Kapitalzahlungswirkung ({description}).",
        .all [.check "Konkrete Kapitalzahlungswirkung ist bezeichnet" !description.isEmpty,
          premise "Der rechtlich entsprechende Kapitalzahlungsfall trägt diese Wirkung im genau geprüften Umfang" law refs])
    | .unknown => ("Die konkrete Kapitalzahlungswirkung bedarf eigenständiger rechtlicher Einordnung.",
        gap "Wirkung der entsprechenden Zahlung von Grundschuldkapital im genau bezeichneten Fall" refs)
    | .disputed => ("Die konkrete Kapitalzahlungswirkung ist streitig.",
        premise "Gesetzlich beigefügte Kapitalzahlungswirkung ist streitig" .disputed refs)
  [branch "1200-actual-redemption-payment-has-ground-charge-capital-payment-effect" refs c.id
    "Die der konkreten Rentenschuld zugeordnete Ablösungssumme ist an ihren Gläubiger gezahlt. Die passende Kapitalzahlungswirkung gilt entsprechend."
    (r.scope f) (tick r.occurred),
   branch "1200-specific-established-property-consequence-of-payment" refs c.id
    outcome (.all [r.scope f, effect]) (tick r.occurred)]

structure UnsettledRentAfterRedemption where
  right : RentCharge
  installment : IndividualRentPayment
  redemptionPayment : RedemptionPayment
  independentlyRemainsLegallyDue : Evidence := .unknown
  deriving Repr

def remainingInstallmentRule (r : UnsettledRentAfterRedemption) : Branch String :=
  let refs := [installmentAnalogySource, actualCapitalEffectSource]
  branch "1200-review-of-earlier-installment-distinct-from-redemption-payment" refs r.installment.installment
    "Die zuvor fällige Einzelleistung bleibt nach der Ablösungszahlung im gesondert festgestellten Umfang geschuldet."
    (.all [r.installment.scope r.right refs, r.redemptionPayment.scope r.right,
      ordered "Die konkret bezeichnete Einzelleistung war bereits bei Zahlung der Ablösungssumme fällig"
        refs r.installment.due r.redemptionPayment.occurred Moment.noLaterThan,
      premise "Der Fortbestand der konkreten Einzelleistung nach der Ablösung ist gesondert rechtlich geprüft"
        r.independentlyRemainsLegallyDue refs])

structure OwnerRedemptionStanding where
  right : RentCharge
  person : String
  review : Observation := .unknown
  actuallyOwnsThisLandAtReview : Evidence := .unknown
  deriving Repr

def OwnerRedemptionStanding.scope (f : OwnerRedemptionStanding) : Guard :=
  let refs := [ownerRedemptionSource]
  .all [f.right.particularMoment f.review refs, .check "Eigentümerperson für diese Rentenschuld ist bezeichnet" !f.person.isEmpty,
    premise "Diese Person ist zum geprüften Zeitpunkt Eigentümer des belasteten Grundstücks"
      f.actuallyOwnsThisLandAtReview refs]

def ownerRedemptionRule (f : OwnerRedemptionStanding) : Branch String :=
  branch "1201-redemption-right-belongs-to-the-owner" [ownerRedemptionSource] f.right.standing.charge.id
    s!"Das Ablösungsrecht steht {f.person} als Eigentümer zu. Voraussetzungen seiner konkreten Ausübung werden gesondert geprüft."
    f.scope (tick f.review)

structure CreditorRightGrant where
  right : RentCharge
  agreement : String
  amountReceiver : String
  grant : Observation := .unknown
  namedBeneficiaryIsExistingOrIntendedRentCreditor : Evidence := .unknown
  confersOwnDemandForRedemption : Evidence := .unknown
  deriving Repr

def prohibitedCreditorRight (f : CreditorRightGrant) : Branch String :=
  let refs := [creditorCannotAcquireRedemptionRightSource]
  branch "1201-own-redemption-demand-right-cannot-be-granted-to-creditor" refs f.right.standing.charge.id
    "Die konkret bezeichnete Regel kann dem Gläubiger kein eigenes Recht einräumen, die Ablösung zu verlangen."
    (.all [f.right.periodicTerms, f.grant.seen f.right.standing.charge.asOf "Rechtseinräumung oder Abrede zur Bestellung ist zeitlich festgestellt" refs,
      .check "Abrede und dadurch begünstigter Gläubiger sind bezeichnet" (!f.agreement.isEmpty && !f.amountReceiver.isEmpty),
      premise "Die begünstigte Person ist dem Vorgang rechtlich als bereits berechtigter oder bei Bestellung vorgesehener Gläubiger zugeordnet"
        f.namedBeneficiaryIsExistingOrIntendedRentCreditor refs,
      premise "Die konkret bezeichnete Regel soll ein eigenes Recht des Gläubigers auf Ablösung einräumen"
        f.confersOwnDemandForRedemption refs]) (tick f.grant)

structure RentSecurityDanger where
  id : String
  rent : String
  parcel : String
  actualDeteriorationAt : Observation := .unknown
  landDeterioratedLegallyRelevant : Evidence := .unknown
  thisDeteriorationEndangersThisRentCharge : Evidence := .unknown
  deriving Repr

structure RentCureDemand where
  id : String
  hazard : String
  rent : String
  parcel : String
  fromCreditor : String
  toOwner : String
  received : Observation := .unknown
  creditorAtDemand : Evidence := .unknown
  ownerAtDemand : Evidence := .unknown
  directedAtRemovalOfThisDanger : Evidence := .unknown
  adequateAndOtherwiseEffective : Evidence := .unknown
  expires : Deadline := .unknown
  deriving Repr

structure RentDangerCure where
  id : String
  hazard : String
  rent : String
  atTime : Observation := .unknown
  mode : MortgageProtection.RemedyKind
  eliminatesThisRisk : Evidence := .unknown
  deriving Repr

structure RentCureHistory where
  events : List RentDangerCure := []
  examinedThrough : Observation := .unknown
  completeForThisHazard : Evidence := .unknown
  deriving Repr

structure DangerRedemptionCase where
  right : RentCharge
  hazard : RentSecurityDanger
  demand : RentCureDemand
  cures : RentCureHistory
  creditor : String
  isCreditorAtReview : Evidence := .unknown
  deriving Repr

private def DangerRedemptionCase.hazardGuard (f : DangerRedemptionCase) : Guard :=
  let c := f.right.standing.charge
  let h := f.hazard
  let refs := [dangerDemandSource, MortgageProtection.remedyPeriodSource]
  .all [f.right.particularMoment h.actualDeteriorationAt refs,
    .check "Derselben Rentenschuld ist eine konkret bezeichnete Gefahr an ihrem Grundstück zugeordnet"
      (!h.id.isEmpty && h.rent == c.id && h.parcel == c.land.id),
    premise "Das konkret belastete Grundstück hat sich rechtlich erheblich verschlechtert" h.landDeterioratedLegallyRelevant refs,
    premise "Gerade diese Verschlechterung gefährdet die Sicherheit dieser Rentenschuld"
      h.thisDeteriorationEndangersThisRentCharge refs]

private def DangerRedemptionCase.demandGuard (f : DangerRedemptionCase) : Guard :=
  let c := f.right.standing.charge
  let d := f.demand
  let refs := [dangerDemandSource, MortgageProtection.remedyPeriodSource]
  .all [f.right.particularMoment d.received refs,
    .check "Fristbestimmung ist der konkreten Gefährdung, Rentenschuld und Eigentümerperson am Grundstück zugeordnet"
      (!d.id.isEmpty && d.hazard == f.hazard.id && d.rent == c.id && d.parcel == c.land.id &&
        !d.fromCreditor.isEmpty && !d.toOwner.isEmpty && d.fromCreditor != d.toOwner),
    ordered "Die Fristbestimmung ist nach Eintritt der Gefährdung zugegangen"
      refs f.hazard.actualDeteriorationAt d.received Moment.noLaterThan,
    ordered "Die für den Ablauf ermittelte Zeitmarke liegt nach dem Zugang der Fristbestimmung"
      refs d.received d.expires.observation before,
    premise "Die bestimmende Person war im Zugangszeitpunkt Gläubiger der konkreten Rentenschuld" d.creditorAtDemand refs,
    premise "Der Erklärungsempfänger war im Zugangszeitpunkt Eigentümer des belasteten Grundstücks" d.ownerAtDemand refs,
    premise "Die Fristsetzung betrifft gerade die Beseitigung der nachgewiesenen Gefahr" d.directedAtRemovalOfThisDanger refs,
    premise "Angemessenheit, Zugang und rechtliche Wirksamkeit der Fristbestimmung sind festgestellt" d.adequateAndOtherwiseEffective refs]

private def DangerRedemptionCase.qualifyingCure (f : DangerRedemptionCase) (cure : RentDangerCure) (review : Moment) : Guard :=
  let c := f.right.standing.charge
  let refs := [dangerDemandSource, MortgageProtection.improvementSource, MortgageProtection.replacementMortgageSource]
  if cure.hazard != f.hazard.id || cure.rent != c.id then .bottom else
  .all [.check "Der konkrete Beseitigungsvorgang ist bezeichnet" !cure.id.isEmpty,
    cure.atTime.seen review "Gefahrenbeseitigung ist bis zum Prüfzeitpunkt vollzogen" refs,
    ordered "Der Beseitigungsvorgang liegt frühestens beim Eintritt der Gefährdung" refs
      f.hazard.actualDeteriorationAt cure.atTime Moment.noLaterThan,
    premise "Maßnahme beseitigt gerade die festgestellte Gefahr für diese Rentenschuld" cure.eliminatesThisRisk refs,
    match cure.mode with
    | .improvement e => premise "Wirksame Verbesserung betrifft dieses belastete Grundstück" e refs
    | .replacementMortgage id otherLand e => .all [
        .check "Anderweitige Hypothek und zugehöriges Grundstück sind bezeichnet" (!id.isEmpty && id != c.id && !otherLand.isEmpty),
        premise "Eine anderweitige Hypothek ist rechtlich wirksam bestellt und für den Vorgang geeignet" e refs]
    | .other => .bottom
    | .unknown => gap "Einschlägige Verbesserung oder anderweitige Hypothekenbestellung" refs
    | .disputed => premise "Verbesserung oder anderweitige Hypothekenbestellung ist streitig" .disputed refs]

private def DangerRedemptionCase.noCureBy (f : DangerRedemptionCase) (when : Observation) : Guard :=
  let refs := [dangerDemandSource, MortgageProtection.improvementSource, MortgageProtection.replacementMortgageSource]
  let c := f.right.standing.charge
  match when with
  | .occurred review =>
    let unrecorded := match f.cures.examinedThrough with
      | .occurred horizon => if review.noLaterThan horizon && horizon.noLaterThan c.asOf then
          match f.cures.completeForThisHazard with | .yes => Evidence.no | .disputed => .disputed | _ => .unknown
        else .unknown
      | .disputed => .disputed
      | _ => .unknown
    .deny (.any (premise "Weitere Gefahrenbeseitigung bis zum maßgeblichen Zeitpunkt ist nach vollständiger Erhebung ausgeschlossen"
      unrecorded refs :: f.cures.events.map (fun cure => f.qualifyingCure cure review)))
  | .disputed => premise "Maßgeblicher Zeitpunkt für die Gefahrenbeseitigung ist streitig" .disputed refs
  | _ => gap "Maßgeblicher Zeitpunkt für die Gefahrenbeseitigung ist noch offen" refs

def dangerRedemptionRules (f : DangerRedemptionCase) : List (Branch String) :=
  let c := f.right.standing.charge
  let refs := [dangerDemandSource, MortgageProtection.satisfactionSource]
  let atExpiry := Guard.all [f.hazardGuard, f.demandGuard, f.noCureBy f.demand.received,
    f.demand.expires.elapsed c.asOf refs, f.noCureBy f.demand.expires.observation]
  [branch "1201-exceptional-demand-for-redemption-sum-available-at-expiry" refs c.id
    "Im Fall des § 1133 Satz 2 ist mit Ablauf der wirksam bestimmten Frist ein Anspruch des Gläubigers auf die Ablösungssumme aus dem Grundstück eröffnet."
    atExpiry (tick f.demand.expires.observation),
   branch "1201-exceptional-demand-for-redemption-sum-available-now" refs c.id
    s!"Der aktuelle Gläubiger darf im geprüften Gefährdungsfall {moneyText f.right.redemptionAmount} aus dem Grundstück verlangen."
    (.all [atExpiry, .check "Fordernde Gläubigerperson ist bestimmt" !f.creditor.isEmpty,
      premise "Diese Person ist im Prüfzeitpunkt Gläubiger der konkret bezeichneten Rentenschuld" f.isCreditorAtReview refs,
      f.noCureBy (.occurred c.asOf)]) c.asOf.tick?]

private def firstAfter (start : Moment) (span : Deadlines.Span) : Option Moment := do
  let date ← (Deadlines.evaluate .statute (.period start.day .event span .other)).firstAfter?
  return ⟨date, 0⟩

structure RestrictionClock where
  rent : String
  parcel : String
  starts : Observation := .unknown
  legalBeginningOfThirtyYearPeriod : Evidence := .unknown
  calendarEvaluationLegallyApplies : Evidence := .unknown
  deriving Repr

def RestrictionClock.firstStatutoryOpening (s : RestrictionClock) : Option Moment :=
  s.starts.when?.bind (fun t => firstAfter t (.years 30))

private def RestrictionClock.scope (s : RestrictionClock) (f : RentCharge) (refs : List String) : Guard :=
  let c := f.standing.charge
  .all [f.scope, .check "Dreißigjahresuhr gehört zu genau dieser Rentenschuld am belasteten Grundstück"
      (s.rent == c.id && s.parcel == c.land.id),
    s.starts.seen c.asOf "Rechtlich einschlägiger Beginn der Dreißigjahresfrist ist belegt" refs,
    complete "Der bezeichnete Zeitpunkt ist für genau diese Rentenschuld rechtlich als Fristbeginn der Höchstgrenze ermittelt"
      s.legalBeginningOfThirtyYearPeriod refs,
    complete "Die kalendarische Ereignisfrist nach §§ 186–188 ist für diesen gesetzlichen Wartezeitraum rechtlich bestimmt"
      s.calendarEvaluationLegallyApplies refs]

structure NoticeLimitation where
  agreement : String
  rent : String
  parcel : String
  earliestDateAtWhichOwnerMayGiveNotice : Observation := .unknown
  termActuallyRegulatesThisOwnersNotice : Evidence := .unknown
  legallyDeterminesTheEarliestNoticeDate : Evidence := .unknown
  minNoticeMonthsAtStatutoryOpening : Option Nat := none
  noticePeriodAtStatutoryOpeningLegallyDetermined : Evidence := .unknown
  otherTermsAllowNoticeAtStatutoryOpening : Evidence := .unknown
  deriving Repr

private def NoticeLimitation.scope (a : NoticeLimitation) (f : RentCharge) : Guard :=
  let refs := [noticeRestrictionSource]
  .all [.check "Beschränkende Bestimmung bezieht sich genau auf diese Rentenschuld und dasselbe Grundstück"
      (!a.agreement.isEmpty && a.rent == f.standing.charge.id && a.parcel == f.standing.charge.land.id),
    premise "Die bezeichnete Bestimmung betrifft die Kündigung durch Eigentümer dieser Rentenschuld"
      a.termActuallyRegulatesThisOwnersNotice refs]

private def NoticeLimitation.opensBy (a : NoticeLimitation) (when : Observation) (label : String) : Guard :=
  let refs := [noticeRestrictionSource]
  let determined := complete "Zeitpunkt, ab dem nach der Bestimmung erstmals gekündigt werden darf, ist rechtlich festgestellt"
    a.legallyDeterminesTheEarliestNoticeDate refs
  if determined.established then
    match a.earliestDateAtWhichOwnerMayGiveNotice with
    | .absent => premise "Ermittelter Kündigungsbeginn widerspricht der Beleglage zum fehlenden Zeitpunkt" .disputed refs
    | _ => .all [determined, ordered label refs a.earliestDateAtWhichOwnerMayGiveNotice when Moment.noLaterThan]
  else determined

private def NoticeLimitation.assessedLimit (a : NoticeLimitation) (clock : RestrictionClock) : Guard :=
  let refs := [noticeRestrictionSource]
  let established := complete "Mindestkündigungsfrist beim gesetzlichen Öffnungszeitpunkt ist rechtlich bestimmt"
    a.noticePeriodAtStatutoryOpeningLegallyDetermined refs
  let sixMonths := if established.established then
    match a.minNoticeMonthsAtStatutoryOpening with
    | some months => .check "Im Zeitraum nach der gesetzlichen Grenze sind höchstens sechs Monate als Mindestfrist erforderlich" (months ≤ 6)
    | none => gap "Ermittelte Mindestkündigungsfrist in Monaten ist noch nicht angegeben" refs
    else established
  .all [a.opensBy (clock.firstStatutoryOpening.map Observation.occurred |>.getD .unknown)
      "Bestimmung lässt die Kündigung spätestens nach Ablauf von dreißig Jahren zu", sixMonths,
    premise "Am gesetzlichen Öffnungszeitpunkt lassen weitere vereinbarte Bedingungen die Kündigung zu"
      a.otherTermsAllowNoticeAtStatutoryOpening refs]

def restrictionRules (f : RentCharge) (clock : RestrictionClock) (a : NoticeLimitation) : List (Branch String) :=
  let refs := [noticeRestrictionSource]
  let subject := f.standing.charge.id
  let common := Guard.all [clock.scope f refs, a.scope f]
  let limit := a.assessedLimit clock
  [branch "1202-specified-notice-restriction-stays-within-statutory-guarantee" refs subject
    "Die geprüfte Beschränkung belässt die Kündigung nach Ablauf von dreißig Jahren unter Wahrung der Sechsmonatsfrist."
    (.all [common, limit]),
   branch "1202-specified-notice-restriction-exceeds-statutory-guarantee" refs subject
    "Die geprüfte Beschränkung ist im festgestellten Umfang unzulässig, weil sie das gesetzlich garantierte Kündigungsrecht nach dreißig Jahren nicht wahrt."
    (.all [common, .deny limit])]

structure OwnerRentNotice where
  id : String
  rent : String
  parcel : String
  declarant : String
  recipient : String
  received : Observation := .unknown
  wasOwnerAtReceipt : Evidence := .unknown
  properLegalRecipientAtReceipt : Evidence := .unknown
  receivesNoticeWithThisRedemptionContent : Evidence := .unknown
  deriving Repr

private def OwnerRentNotice.scope (n : OwnerRentNotice) (f : RentCharge) : Guard :=
  let refs := [noticeRequiredSource, ownerRedemptionSource]
  .all [f.particularMoment n.received refs,
    .check "Kündigende Person, empfangende Person und genau betroffene Rentenschuld sind bezeichnet"
      (!n.id.isEmpty && !n.declarant.isEmpty && !n.recipient.isEmpty && n.rent == f.standing.charge.id && n.parcel == f.standing.charge.land.id),
    premise "Kündigende Person war beim einschlägigen Zugang Eigentümer des Grundstücks" n.wasOwnerAtReceipt refs,
    premise "Empfangende Person war für diese Kündigung rechtlich einschlägiger Empfänger" n.properLegalRecipientAtReceipt refs,
    premise "Zugang und Inhalt einer auf die Ablösung gerade dieser Rentenschuld gerichteten Kündigungserklärung sind festgestellt"
      n.receivesNoticeWithThisRedemptionContent refs]

inductive NoticePermissionTerms where
  | noRestriction (proved : Evidence)
  | restricted (term : NoticeLimitation) (remainingTermAllowsThisNoticeEvenBeforeStatutoryOpening : Evidence)
  | unknown | disputed
  deriving Repr

structure AgreedNoticeBoundary where
  term : String
  rent : String
  parcel : String
  notice : String
  firstAfterPeriod : Observation := .unknown
  provisionIsApplicableAndValid : Evidence := .unknown
  boundaryLegallyCalculatedUnderProvision : Evidence := .unknown
  deriving Repr

inductive OwnerNoticePeriod where
  | statutory (applicableDeviationExcluded : Evidence)
  | afterThirtyYearsUsingStatutoryGuarantee
  | expresslyDetermined (terms : AgreedNoticeBoundary)
  | unknown | disputed
  deriving Repr

structure RentCancellationCase where
  right : RentCharge
  notice : Record OwnerRentNotice := {}
  noticesRestricted : NoticePermissionTerms
  period : OwnerNoticePeriod
  clock : RestrictionClock
  sixMonthCalculationLegallyApplies : Evidence := .unknown
  ownerAtReview : Evidence := .unknown
  creditorAtReview : Evidence := .unknown
  deriving Repr

private def RentCancellationCase.guaranteedAfterThirtyYears (f : RentCancellationCase) (n : OwnerRentNotice) : Guard :=
  let refs := [noticeRestrictionSource]
  let clock := f.clock.scope f.right refs
  if clock.established then .all [clock,
      ordered "Nach Ablauf von dreißig Jahren ist der gesetzliche Schutz gerade beim Zugang der Kündigung erreicht"
        refs (f.clock.firstStatutoryOpening.map Observation.occurred |>.getD .unknown) n.received Moment.noLaterThan]
  else clock

private def RentCancellationCase.noticePermission (f : RentCancellationCase) (n : OwnerRentNotice) : Guard :=
  let refs := [noticeRestrictionSource]
  let after := f.guaranteedAfterThirtyYears n
  let ordinary := match f.noticesRestricted with
    | .noRestriction e => complete "Weitere einschränkende Bestimmungen für diese Kündigung sind ausgeschlossen" e refs
    | .restricted terms applies => .all [terms.scope f.right,
        terms.opensBy n.received "Die verbleibende rechtlich maßgebliche Grenze der Kündigungsbestimmung ist eingehalten",
        premise "Die rechtlich wirksamen Teile der Bestimmung erlauben diese frühere Kündigung"
          applies refs]
    | .unknown => gap "Mögliche rechtlich beachtliche Beschränkung der Kündigung" refs
    | .disputed => premise "Beschränkung des Kündigungsrechts ist streitig" .disputed refs
  match f.period with
  | .afterThirtyYearsUsingStatutoryGuarantee => after
  | _ => .any [ordinary, after]

private def RentCancellationCase.firstAfterNotice (f : RentCancellationCase) (n : OwnerRentNotice) : Observation :=
  match f.period with
  | .statutory _ | .afterThirtyYearsUsingStatutoryGuarantee =>
      (n.received.when?.bind (fun t => firstAfter t (.months 6))).map Observation.occurred |>.getD .unknown
  | .expresslyDetermined p => p.firstAfterPeriod
  | .unknown => .unknown
  | .disputed => .disputed

private def RentCancellationCase.boundaryGuard (f : RentCancellationCase) (n : OwnerRentNotice) : Guard :=
  let c := f.right.standing.charge
  let refs := [noticePeriodSource]
  let computed := premise "Sechs Kalendermonate ab Zugang sind für diese Wartezeit als unverschobene Ereignisfrist eingeordnet"
    f.sixMonthCalculationLegallyApplies refs
  match f.period with
  | .statutory e => .all [complete "Abweichende wirksame Bestimmung zur Kündigungsfrist ist ausgeschlossen" e refs, computed]
  | .afterThirtyYearsUsingStatutoryGuarantee => .all [f.guaranteedAfterThirtyYears n, computed]
  | .expresslyDetermined a => .all [
      .check "Abweichend festgelegte Frist erfasst genau diese Rentenschuld, den Grundbesitz und die Kündigung"
        (!a.term.isEmpty && a.rent == c.id && a.parcel == c.land.id && a.notice == n.id),
      ordered "Ablauf der belegt abweichenden Kündigungsfrist liegt bei oder nach Kündigungszugang"
        refs n.received a.firstAfterPeriod Moment.noLaterThan,
      premise "Die abweichende Bestimmung ist für diese konkrete Kündigung rechtlich wirksam" a.provisionIsApplicableAndValid refs,
      premise "Der Zeitpunkt des Fristablaufs ist nach dieser wirksamen Bestimmung rechtlich ermittelt"
        a.boundaryLegallyCalculatedUnderProvision refs]
  | .unknown => gap "Einschlägige Kündigungsfrist von sechs Monaten oder rechtlich abweichende Bestimmung" refs
  | .disputed => premise "Die einschlägige Kündigungsfrist ist streitig" .disputed refs

private def RentCancellationCase.receivedNotice (f : RentCancellationCase) (n : OwnerRentNotice) : Guard :=
  .all [n.scope f.right, f.noticePermission n]

private def RentCancellationCase.termExpired (f : RentCancellationCase) (n : OwnerRentNotice) : Guard :=
  let refs := [noticePeriodSource, demandAfterOwnerNoticeSource]
  let boundary := f.boundaryGuard n
  let elapsed := if boundary.established then .all [boundary,
      (f.firstAfterNotice n).seen f.right.standing.charge.asOf "Die rechtlich bestimmte Kündigungsfrist ist bereits abgelaufen" refs]
    else boundary
  .all [f.receivedNotice n, elapsed]

def cancellationRules (f : RentCancellationCase) : List (Branch String) :=
  let c := f.right.standing.charge
  let refs := [noticeRequiredSource, noticePeriodSource, demandAfterOwnerNoticeSource]
  let received := f.notice.guard "Wirksam zugegangene Kündigung des Eigentümers" refs (fun n => f.receivedNotice n)
  let expired := f.notice.guard "Ablauf der einschlägigen Frist für diese Eigentümerkündigung" refs (fun n => f.termExpired n)
  let opening := f.notice.selected.bind (fun n => tick (f.firstAfterNotice n))
  [branch "1202-owner-notice-precedes-exercise-of-redemption" [noticeRequiredSource] c.id
    "Die konkrete Kündigung des Eigentümers zur späteren Ausübung des Ablösungsrechts ist belegt."
    received (f.notice.selected.bind (fun n => tick n.received)),
   branch "1202-notice-period-finished-under-statutory-or-proven-different-rule" [noticePeriodSource] c.id
    "Die Kündigungsfrist von sechs Monaten oder die nachweislich wirksam andere Frist ist für die konkrete Eigentümerkündigung abgelaufen."
    expired opening,
   branch "1202-owner-can-now-exercise-right-to-redeem" (refs ++ [ownerRedemptionSource]) c.id
    "Das Ablösungsrecht kann nach der belegten Kündigung und dem Fristablauf im Prüfzeitpunkt vom Eigentümer ausgeübt werden."
    (.all [expired, premise "Die aktuell geprüfte Person ist im Ausübungszeitpunkt Eigentümer des belasteten Grundstücks"
      f.ownerAtReview refs]) c.asOf.tick?,
   branch "1202-creditor-may-demand-redemption-amount-after-owner-notice" refs c.id
    s!"Nach Ablauf der Kündigungsfrist kann der aktuelle Gläubiger die Ablösungssumme ({moneyText f.right.redemptionAmount}) aus dem Grundstück verlangen."
    (.all [expired, premise "Aktuell geprüfte Person ist Gläubiger der konkret bezeichneten Rentenschuld"
      f.creditorAtReview refs]) c.asOf.tick?]

inductive RentConversionForms where
  | rentIntoOrdinary (rent : RentCharge) (newForm : EstablishedCharge) (ordinaryGroundChargeLegallyDetermined : Evidence)
  | ordinaryIntoRent (current : EstablishedCharge) (rent : RentCharge) (previouslyOrdinaryGroundCharge : Evidence)
  deriving Repr

inductive RentConversionRestriction where
  | excluded (reviewComplete : Evidence)
  | intervening (application : Record RegisterApplication) (restriction : Record RestrictionEvent)
      (declarationCancelledBeforeRestriction : Evidence)
  | unknown | disputed
  deriving Repr

structure RentConversion where
  form : RentConversionForms
  transaction : AgreementFacts
  ownerAtChange : String
  creditorAtChange : String
  completed : Observation := .unknown
  ownerAtChangeVerified : Evidence := .unknown
  creditorAtChangeVerified : Evidence := .unknown
  sameRealRightChangesForm : Evidence := .unknown
  newRegisteredFormLegallyEstablished : Evidence := .unknown
  thirdBurdens : BurdensAssessment := {}
  restriction : RentConversionRestriction := .unknown
  deriving Repr

private structure ChangeScope where
  source : String
  targetDescription : String
  former : EstablishedCharge
  newForm : EstablishedCharge
  preliminary : Guard

private def RentConversion.changeScope (f : RentConversion) : ChangeScope :=
  match f.form with
  | .rentIntoOrdinary beforeForm afterForm legal =>
    let refs := [rentToOrdinarySource]
    ⟨rentToOrdinarySource, "gewöhnliche Grundschuld", beforeForm.standing, afterForm,
      .all [beforeForm.scope, afterForm.charge.scope,
        premise "Neue Rechtsform der zugeordneten Position ist eine gewöhnliche Grundschuld" legal refs]⟩
  | .ordinaryIntoRent beforeForm afterForm legal =>
    let refs := [ordinaryToRentSource]
    ⟨ordinaryToRentSource, "Rentenschuld", beforeForm, afterForm.standing,
      .all [beforeForm.scope refs, afterForm.periodicTerms, afterForm.redemptionTerms,
        premise "Die bestehende Rechtsform ist die gewöhnliche Grundschuld" legal refs]⟩

def RentConversion.scope (f : RentConversion) : Guard :=
  let changing := f.changeScope
  let tx := f.transaction
  let beforeForm := changing.former.charge
  let afterForm := changing.newForm.charge
  let refs := [changing.source]
  .all [changing.preliminary,
    .check "Ausgangsrecht, Zielinhalt und dingliche Vereinbarung betreffen dasselbe Grundstück und genau diese Rechtsänderung"
      (beforeForm.land.id == afterForm.land.id && tx.matter.parcel == beforeForm.land.id && tx.operation == .changeContent beforeForm.id &&
        same beforeForm.asOf afterForm.asOf),
    tiedTick (.occurred beforeForm.asOf) (some tx.matter.asOf) "Bewertungszeit in Rechtsakt und Registerakte stimmen überein" refs,
    .check "Einigung ist dem rechtlich geprüften Eigentümer und Gläubiger beim Umwandlungsvorgang zugeordnet"
      (!f.ownerAtChange.isEmpty && !f.creditorAtChange.isEmpty && tx.matter.holder == f.creditorAtChange && tx.matter.other == f.ownerAtChange),
    premise "Diese Person ist beim Formwechsel Eigentümer des belasteten Grundstücks" f.ownerAtChangeVerified refs,
    premise "Diese Person ist beim Formwechsel Gläubiger des umzuwandelnden dinglichen Rechts" f.creditorAtChangeVerified refs,
    premise "Geprüfte Umwandlung betrifft dasselbe dingliche Recht im rechtlich bestimmten Änderungsumfang" f.sameRealRightChangesForm refs]

private def RentConversion.restrictionGuard (f : RentConversion) : Guard :=
  let refs := [LandRegisterTransactions.restrictionSource]
  match f.restriction with
  | .excluded e => complete "Weitere für den Formwechsel erhebliche Verfügungsbeschränkungen sind nach vollständiger Prüfung ausgeschlossen" e refs
  | .intervening app restraint cancelled =>
    let protection : ProtectionFacts := ⟨.bilateral f.transaction, app, restraint, cancelled⟩
    .all [(LandRegisterTransactions.dispositionProtectionRule protection).guard,
      match tick f.completed with
      | some atTime => restraint.guard "Beschränkung in der konkreten Änderungsakte" refs (fun r =>
          .check "Die Beschränkung ist beim Formwechsel bereits relevant" (r.observation.atTime ≤ atTime))
      | none => gap "Vollzug des Formwechsels im Verhältnis zur Verfügungsbeschränkung" refs]
  | .unknown => gap "Rechtlich erhebliche Verfügungsbeschränkungen für die Umwandlung" refs
  | .disputed => premise "Verfügungsbeschränkung im geprüften Formwechsel ist streitig" .disputed refs

def conversionRules (f : RentConversion) : List (Branch String) :=
  let c := f.changeScope
  let original := c.former.charge
  let refs := [c.source]
  let content := LandRegisterTransactions.contentChangeWithThirdRightsRule f.transaction f.thirdBurdens
  let newScope := match f.form with
    | .rentIntoOrdinary _ _ _ => Guard.top
    | .ordinaryIntoRent _ r _ => r.registeredRedemption
  [branch "1203-specified-real-right-may-change-to-the-other-form" refs original.id
    s!"Die bezeichnete dingliche Position kann in die Rechtsform {c.targetDescription} umgewandelt werden."
    f.scope,
   branch "1203-specific-change-of-form-effective-after-agreement-and-entry"
    (refs ++ [LandRegisterTransactions.contentSource]) original.id
    s!"Die bezeichnete dingliche Position ist durch den belegten Vollzug in die Rechtsform {c.targetDescription} umgewandelt."
    (.all [f.scope, content.guard, f.restrictionGuard, newScope,
      ordered "Das Ausgangsrecht besteht vor Vollzug des Formwechsels" refs c.former.began f.completed before,
      tiedTick f.completed content.eventAt "Vollzug der Umwandlung ist der belegten Einigungs- und Registerakte zugeordnet" refs,
      ordered "Die ermittelte neue Form beginnt mit dem geprüften Formwechsel" refs c.newForm.began f.completed same,
      premise "Die im Grundbuch eingetragene neue Form ist im konkret bezeichneten Umfang rechtswirksam"
        f.newRegisteredFormLegallyEstablished refs]) (tick f.completed)]

structure NeighborConsentReview where
  neighboringRight : String
  holder : String
  againstConvertedRight : String
  parcel : String
  rank : MortgageSpecialFormsAndGroundCharge.NeighborRank
  relativeRankAndExistenceVerified : Evidence := .unknown
  deriving Repr

def conversionConsentRule (f : RentConversion) (right : NeighborConsentReview) : Branch String :=
  let prior := f.changeScope.former.charge
  let refs := [conversionConsentSource]
  let relevantRank := match right.rank with
    | .equal | .later => Guard.top
    | .prior => Guard.bottom
    | .unknown => gap "Konkreter Rang der anderen Grundstücksbelastung ist nicht abschließend festgestellt" refs
    | .disputed => premise "Konkreter Rang der anderen Grundstücksbelastung ist streitig" .disputed refs
  branch "1203-equal-or-lower-ranked-participant-consent-not-required-as-such" refs right.neighboringRight
    "Die Zustimmung des gleich- oder nachrangig Berechtigten ist allein aus dieser Rangstellung für den konkreten Formwechsel entbehrlich."
    (.all [f.scope, .check "Rangfrage betrifft die umgewandelte Grundstücksbelastung und das genau zugeordnete weitere Recht"
      (!right.neighboringRight.isEmpty && right.neighboringRight != prior.id && right.againstConvertedRight == prior.id &&
        right.parcel == prior.land.id && !right.holder.isEmpty), relevantRank,
      premise "Weiteres Recht und sein relativer Rang für diese Umwandlung sind belegt" right.relativeRankAndExistenceVerified refs])

private def dated (year : Std.Time.Year.Offset) (month : Std.Time.Month.Ordinal) (value : Std.Time.Day.Ordinal) : Moment :=
  ⟨Std.Time.PlainDate.ofYearMonthDayClip year month value, 0⟩
private def day := dated 2028
private def happened (month : Std.Time.Month.Ordinal) (value : Std.Time.Day.Ordinal) : Observation := .occurred (day month value)
private def stamp (when : Moment) : Tick := when.tick?.getD 0
private def act (name : String) (when : Moment) : Occurrence := ⟨name, stamp when, .yes⟩
private def saved (a : α) : Record α := ⟨some a, .yes⟩
private def cents (n : Nat) : Money := ⟨n, "Eurocent"⟩
private def pick (rules : List (Branch String)) (id subject : String) : Option (Branch String) :=
  rules.find? fun b => b.id == id && b.subject == subject
private def has (rules : List (Branch String)) (id subject : String) : Bool :=
  ((pick rules id subject).map (·.supported)).getD false
private def refutes (rules : List (Branch String)) (id subject : String) : Bool :=
  ((pick rules id subject).map (·.guard.established false)).getD false
private def isOpen (rules : List (Branch String)) (id subject : String) : Bool :=
  ((pick rules id subject).map (fun b => !b.supported && !(b.guard.established false))).getD false
private def effect (rules : List (Branch String)) (id subject : String) : Option Tick := (pick rules id subject).bind (·.eventAt)

private def now := day 12 20
private def land : Possession.Thing := ⟨"Grundstück R17", .land⟩
private def owner := "Oda"
private def creditor := "Lukas Rentengläubiger"
private def registry := "Grundbuchamt S"
private def grounding : MortgageSpecialFormsAndGroundCharge.GroundCharge :=
  ⟨"Rentenschuld R", land, owner, creditor, cents 7400000, now, .yes, .yes⟩
private def start := Observation.occurred (dated 2020 1 10)
private def standing : EstablishedCharge := ⟨grounding, .separatelyProved start .yes, .yes⟩
private def registered : RegisteredRedemptionSum := ⟨grounding.id, land.id, registry, grounding.capital, start, .yes⟩
private def rent : RentCharge := ⟨standing, registry, cents 45000, .eachMonths 3, .yes, .yes, saved registered⟩
private def installment : IndividualRentPayment :=
  ⟨"Quartalsrate Q2", grounding.id, land.id, rent.periodicSum, happened 4 15, .yes, .yes⟩
private def nextInstallment : IndividualRentPayment :=
  { installment with installment := "Spätere Rate Q1", due := .occurred (dated 2029 1 15) }
private def payPlace : PaymentPlaceCase := ⟨standing, .principal, .yes, registry, "Sitz S", .yes, .statutory .yes⟩
private def paid : RedemptionPayment := ⟨"Ablösungszahlung Z", grounding.id, land.id, owner, "Bei Zahlung historischer Gläubiger Egon",
  rent.redemptionAmount, happened 5 1, .yes, .yes, .yes, .ownerAcquisition owner .yes⟩
private def separateArrears : UnsettledRentAfterRedemption := ⟨rent, installment, paid, .yes⟩
private def redemptionOwner : OwnerRedemptionStanding := ⟨rent, "Frühere Eigentümerin Barbara", happened 4 11, .yes⟩
private def forbiddenGrant : CreditorRightGrant := ⟨rent, "Vereinbarung A2", creditor, happened 4 5, .yes, .yes⟩

private def danger : RentSecurityDanger := ⟨"Verschlechterung V", grounding.id, land.id, happened 3 2, .yes, .yes⟩
private def demand : RentCureDemand := ⟨"Fristsetzung F", danger.id, grounding.id, land.id, "Historische Gläubigerin Jana", owner,
  happened 3 10, .yes, .yes, .yes, .yes, .known (day 4 10).day⟩
private def dangerCase : DangerRedemptionCase := ⟨rent, danger, demand, ⟨[], happened 12 20, .yes⟩, creditor, .yes⟩
private def improvement : RentDangerCure := ⟨"Sanierung S", danger.id, grounding.id, happened 4 8, .improvement .yes, .yes⟩
private def newMortgage : RentDangerCure := ⟨"Neue zusätzliche Sicherheit H", danger.id, grounding.id, happened 4 9,
  .replacementMortgage "Hypothek N" "Anderes Grundstück mit ausreichendem Wert" .yes, .yes⟩
private def curedAtExpiry : DangerRedemptionCase := { dangerCase with cures := { dangerCase.cures with events := [improvement] } }
private def curedLater : DangerRedemptionCase := { dangerCase with
  cures := { dangerCase.cures with events := [{ newMortgage with atTime := happened 6 8 }] } }

private def historicStart := Observation.occurred (dated 1998 1 12)
private def historic : RentCharge := { rent with
  standing := { standing with origin := .separatelyProved historicStart .yes }
  redemptionEntry := saved { registered with registeredAt := historicStart } }
private def historicClock : RestrictionClock := ⟨grounding.id, land.id, historicStart, .yes, .yes⟩
private def clock : RestrictionClock := ⟨grounding.id, land.id, start, .yes, .yes⟩
private def nominalNotice : OwnerRentNotice := ⟨"Eigentümerkündigung K", grounding.id, land.id, "Bei Zugang Eigentümerin Bo", creditor,
  happened 4 15, .yes, .yes, .yes⟩
private def standard : RentCancellationCase :=
  ⟨rent, saved nominalNotice, .noRestriction .yes, .statutory .yes, clock, .yes, .yes, .yes⟩
private def beforeStandardExpiry : RentCancellationCase :=
  { standard with right := { rent with standing := { standing with charge := { grounding with asOf := day 10 15 } } } }
private def shortTerm : AgreedNoticeBoundary :=
  ⟨"Wirksam vereinbarte abweichende Frist", grounding.id, land.id, nominalNotice.id, happened 5 16, .yes, .yes⟩
private def usesShortTerm : RentCancellationCase := { standard with period := .expresslyDetermined shortTerm }
private def validRestriction : NoticeLimitation :=
  ⟨"Kündigungsausschluss L", grounding.id, land.id, .occurred (dated 2027 1 13), .yes, .yes, some 6, .yes, .yes⟩
private def delayedOpening : NoticeLimitation :=
  { validRestriction with earliestDateAtWhichOwnerMayGiveNotice := .occurred (dated 2029 1 13) }
private def excessiveMonths : NoticeLimitation := { validRestriction with minNoticeMonthsAtStatutoryOpening := some 9 }
private def guaranteedNotice : OwnerRentNotice := { nominalNotice with received := happened 1 13 }
private def guaranteed : RentCancellationCase :=
  ⟨historic, saved guaranteedNotice, .restricted delayedOpening .no, .afterThirtyYearsUsingStatutoryGuarantee,
    historicClock, .yes, .yes, .yes⟩
private def beforeThirty : RentCancellationCase := { guaranteed with notice := saved { guaranteedNotice with received := happened 1 12 } }

private def oldOrdinary : EstablishedCharge :=
  { standing with charge := { grounding with id := "Gewöhnliche Grundschuld G" } }
private def newOrdinary : EstablishedCharge := { oldOrdinary with origin := .separatelyProved (happened 8 15) .yes }
private def newRent : RentCharge := { rent with
  standing := { standing with origin := .separatelyProved (happened 8 15) .yes }
  redemptionEntry := saved { registered with registeredAt := happened 8 15 } }
private def changeTransaction (previous : String) : AgreementFacts :=
  let matter : LandRegisterTransactions.Matter := ⟨"Formwechsel W", land.id, creditor, owner, registry, .yes, stamp now⟩
  let operation : LandRegisterTransactions.Operation := .changeContent previous
  { matter, operation
    agreement := saved ⟨act "Einigung über die Änderung" (day 8 1), matter.id, operation, creditor, owner, .yes, .yes⟩
    registration := saved ⟨act "Geänderte Rechtsform eingetragen" (day 8 15), matter.id, registry, .entry, .yes⟩
    statuteOtherwiseProvides := .no, agreementContinuingAtCompletion := .yes }
private def toOrdinary : RentConversion := ⟨.rentIntoOrdinary rent newOrdinary .yes,
  changeTransaction grounding.id, owner, creditor, happened 8 15, .yes, .yes, .yes, .yes, ⟨[], .yes⟩, .excluded .yes⟩
private def toRent : RentConversion := { toOrdinary with
  form := .ordinaryIntoRent oldOrdinary newRent .yes
  transaction := changeTransaction oldOrdinary.charge.id }
private def missingSumInConversion : RentConversion := { toRent with
  form := .ordinaryIntoRent oldOrdinary { newRent with redemptionEntry := ⟨none, .yes⟩ } .yes }
private def neighbor : NeighborConsentReview := ⟨"Recht des Rangnachbarn E", "Eda", grounding.id, land.id, .equal, .yes⟩
private def directThird : LandRegisterTransactions.ThirdBurden := {
  right := "Eigenständiges Pfandrecht an der Rentenschuld", holder := "Inhaber I", position := .directlyOnRight
  burdenExistsForThisDisposition := .yes, consent := ⟨none, .yes⟩ }
private def conversionWithoutOtherConsent : RentConversion := { toOrdinary with thirdBurdens := ⟨[directThird], .yes⟩ }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2600000 in
theorem rentEstablishmentSeparatesPeriodicAmountAndRecordedRedemption :
    rent.periodicSum.units = 45000 ∧ rent.redemptionAmount.units = 7400000 ∧
    has (creationRules rent) "1199-rent-charge-effectively-created" grounding.id = true ∧
    refutes (creationRules { rent with schedule := .nonrecurring })
      "1199-regularly-recurring-specific-rent-may-be-secured-on-land" grounding.id = true ∧
    refutes (creationRules { rent with redemptionEntry := saved { registered with registeredAmount := rent.periodicSum } })
      "1199-redemption-amount-entered-for-this-rent-charge" grounding.id = true ∧
    isOpen (creationRules { rent with redemptionSumDeterminedByCreation := .unknown })
      "1199-redemption-required-sum-determined-on-creation" grounding.id = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2600000 in
theorem installmentAndCapitalReferencesHaveDistinctSubjects :
    (installmentAnalogyRule rent installment .arrearsUnder1178).supported = true ∧
    (installmentAnalogyRule rent nextInstallment .arrearsUnder1178).guard.established false = true ∧
    !(installmentAnalogyRule rent { installment with amount := rent.redemptionAmount } .arrearsUnder1178).supported = true ∧
    (redemptionCapitalRule rent .maturityControlledBySpecialRules).supported = true ∧
    has (redemptionPaymentPlaceRules rent payPlace) "1200-redemption-1194-exact-component-payable-at-seat-of-competent-registry" grounding.id = true ∧
    refutes (redemptionPaymentPlaceRules rent { payPlace with component := .interest })
      "1200-redemption-1194-exact-component-payable-at-seat-of-competent-registry" grounding.id = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2600000 in
theorem actualRedemptionRequiresExactSumAndEffectivePaymentToCreditor :
    has (redemptionPaymentRules rent paid) "1200-actual-redemption-payment-has-ground-charge-capital-payment-effect" grounding.id = true ∧
    has (redemptionPaymentRules rent paid) "1200-specific-established-property-consequence-of-payment" grounding.id = true ∧
    refutes (redemptionPaymentRules rent { paid with amount := rent.periodicSum })
      "1200-actual-redemption-payment-has-ground-charge-capital-payment-effect" grounding.id = true ∧
    refutes (redemptionPaymentRules rent { paid with recipientHoldsThisRentChargeAtPayment := .no })
      "1200-actual-redemption-payment-has-ground-charge-capital-payment-effect" grounding.id = true ∧
    isOpen (redemptionPaymentRules rent { paid with correspondingCapitalEffect := .unknown })
      "1200-specific-established-property-consequence-of-payment" grounding.id = true ∧
    (remainingInstallmentRule separateArrears).supported = true ∧
    (remainingInstallmentRule { separateArrears with installment := nextInstallment }).guard.established false = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem creditorDangerRouteAndContractualGrantHaveSeparateLegalGrounds :
    (ownerRedemptionRule redemptionOwner).supported = true ∧
    (prohibitedCreditorRight forbiddenGrant).supported = true ∧
    (prohibitedCreditorRight { forbiddenGrant with grant := .occurred (dated 2019 12 20) }).supported = true ∧
    has (dangerRedemptionRules dangerCase) "1201-exceptional-demand-for-redemption-sum-available-now" grounding.id = true ∧
    refutes (dangerRedemptionRules curedAtExpiry) "1201-exceptional-demand-for-redemption-sum-available-at-expiry" grounding.id = true ∧
    has (dangerRedemptionRules curedLater) "1201-exceptional-demand-for-redemption-sum-available-at-expiry" grounding.id = true ∧
    refutes (dangerRedemptionRules curedLater) "1201-exceptional-demand-for-redemption-sum-available-now" grounding.id = true ∧
    refutes (dangerRedemptionRules { dangerCase with cures := { dangerCase.cures with events := [newMortgage] } })
      "1201-exceptional-demand-for-redemption-sum-available-now" grounding.id = true ∧
    isOpen (dangerRedemptionRules { dangerCase with cures := {} }) "1201-exceptional-demand-for-redemption-sum-available-now" grounding.id = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem expiryDistinguishesNoticeFromExerciseAndDemand :
    has (cancellationRules beforeStandardExpiry) "1202-owner-notice-precedes-exercise-of-redemption" grounding.id = true ∧
    refutes (cancellationRules beforeStandardExpiry) "1202-owner-can-now-exercise-right-to-redeem" grounding.id = true ∧
    refutes (cancellationRules beforeStandardExpiry) "1202-creditor-may-demand-redemption-amount-after-owner-notice" grounding.id = true ∧
    has (cancellationRules standard) "1202-owner-can-now-exercise-right-to-redeem" grounding.id = true ∧
    has (cancellationRules standard) "1202-creditor-may-demand-redemption-amount-after-owner-notice" grounding.id = true ∧
    (effect (cancellationRules standard) "1202-notice-period-finished-under-statutory-or-proven-different-rule" grounding.id == tick (happened 10 16)) = true ∧
    (effect (cancellationRules usesShortTerm) "1202-notice-period-finished-under-statutory-or-proven-different-rule" grounding.id == tick (happened 5 16)) = true ∧
    refutes (cancellationRules { standard with notice := ⟨none, .yes⟩ }) "1202-owner-can-now-exercise-right-to-redeem" grounding.id = true ∧
    isOpen (cancellationRules { standard with period := .unknown }) "1202-creditor-may-demand-redemption-amount-after-owner-notice" grounding.id = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem thirtyYearGuaranteeRejectsLaterOpeningAndLongerMinimumPeriod :
    has (restrictionRules historic historicClock validRestriction) "1202-specified-notice-restriction-stays-within-statutory-guarantee" grounding.id = true ∧
    has (restrictionRules historic historicClock delayedOpening) "1202-specified-notice-restriction-exceeds-statutory-guarantee" grounding.id = true ∧
    has (restrictionRules historic historicClock excessiveMonths) "1202-specified-notice-restriction-exceeds-statutory-guarantee" grounding.id = true ∧
    isOpen (restrictionRules historic historicClock { delayedOpening with legallyDeterminesTheEarliestNoticeDate := .unknown })
      "1202-specified-notice-restriction-exceeds-statutory-guarantee" grounding.id = true ∧
    refutes (cancellationRules beforeThirty) "1202-owner-notice-precedes-exercise-of-redemption" grounding.id = true ∧
    has (cancellationRules guaranteed) "1202-owner-notice-precedes-exercise-of-redemption" grounding.id = true ∧
    (effect (cancellationRules guaranteed) "1202-notice-period-finished-under-statutory-or-proven-different-rule" grounding.id == tick (happened 7 14)) = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem conversionBothWaysRequiresFormSpecificRegistrationAndPreservesConsentScope :
    has (conversionRules toOrdinary) "1203-specific-change-of-form-effective-after-agreement-and-entry" grounding.id = true ∧
    has (conversionRules toRent) "1203-specific-change-of-form-effective-after-agreement-and-entry" oldOrdinary.charge.id = true ∧
    refutes (conversionRules missingSumInConversion) "1203-specific-change-of-form-effective-after-agreement-and-entry" oldOrdinary.charge.id = true ∧
    (conversionConsentRule toOrdinary neighbor).supported = true ∧
    (conversionConsentRule toOrdinary { neighbor with rank := .prior }).guard.established false = true ∧
    refutes (conversionRules conversionWithoutOtherConsent) "1203-specific-change-of-form-effective-after-agreement-and-entry" grounding.id = true ∧
    (conversionConsentRule conversionWithoutOtherConsent neighbor).supported = true := by decide

private def demo (id description : String) (findings : List (Branch String))
    (review : Moment := now) (issues : List String := []) : PackageCase :=
  { id := "HR-" ++ id, description, findings, asOf := review.tick?, issues }

def package : Package where
  id := "rent-charges"
  title := "Rentenschuld und Ablösung nach §§ 1199–1203 BGB"
  cases := [
    demo "1199-RECURRING-RIGHT-AND-REDEMPTION-SUM" "Alle drei Monate sind aus dem Grundstück 450 Euro zu zahlen. Bei Bestellung waren 74.000 Euro zur Ablösung bestimmt und eingetragen."
      (creationRules rent),
    demo "1199-SINGLE-PAYMENT-DOES-NOT-RECUR" "Die Geldleistung ist bestimmt, aber nur einmalig geschuldet."
      (creationRules { rent with schedule := .nonrecurring }),
    demo "1199-REDEMPTION-SUM-OPEN" "Die wiederkehrende Leistung ist bestimmt. Die bei Bestellung rechtlich festgelegte Ablösungssumme bleibt offen."
      (creationRules { rent with redemptionSumDeterminedByCreation := .unknown }),
    demo "1199-WRONG-REGISTERED-SUM" "Der Grundbucheintrag nennt die einzelne Rentenleistung anstelle der als Ablösung bestimmten Summe."
      (creationRules { rent with redemptionEntry := saved { registered with registeredAmount := rent.periodicSum } }),
    demo "1199-REDEMPTION-ENTRY-ABSENT" "Bei sonst belegter Bestellungsabsicht fehlt die Angabe der Ablösungssumme im Grundbuch erwiesenermaßen."
      (creationRules { rent with redemptionEntry := ⟨none, .yes⟩ }),
    demo "1200-INDIVIDUAL-ARREARS-AND-FUTURE-INSTALLMENT" "Die bereits fällige rückständige Rate und die erst später fällige Rate werden getrennt darauf geprüft, ob die Rückstandsregel für Hypothekenzinsen einschlägig ist."
      [installmentAnalogyRule rent installment .arrearsUnder1178, installmentAnalogyRule rent nextInstallment .arrearsUnder1178],
    demo "1200-CAPITAL-PAYMENT-PLACE-AND-MATURITY" "Die Ablösungssumme wird entsprechend dem Grundschuldkapital geprüft. Beim gesetzlichen Zahlungsort ist der Sitz des einschlägigen Grundbuchamts belegt. Für Fälligkeit und Ausübung gelten die besonderen Rentenschuldregeln."
      (redemptionCapitalRule rent .maturityControlledBySpecialRules :: redemptionPaymentPlaceRules rent payPlace),
    demo "1200-DIFFERENT-COMPONENT-PLACE" "Der übermittelte Zahlungsortbefund erfasst rechtlich Zinsen einer anderen Leistung."
      (redemptionPaymentPlaceRules rent { payPlace with component := .interest }),
    demo "1200-ACTUAL-REDEMPTION-TO-HISTORICAL-CREDITOR" "Die richtige Summe ist am 1. Mai wirksam an den damaligen Gläubiger gezahlt. Der danach konkret eingeordnete Eigentümererwerb ist als eigenständige rechtliche Annahme belegt."
      (redemptionPaymentRules rent paid),
    demo "1200-PERIODIC-PAYMENT-IS-NOT-REDEMPTION-SUM" "Es ist tatsächlich nur der Betrag der einzelnen Rate gezahlt."
      (redemptionPaymentRules rent { paid with amount := rent.periodicSum }),
    demo "1200-RECIPIENT-WAS-NOT-CREDITOR" "Die vollständige Summe ging an eine Person, deren Gläubigerstellung bei der Zahlung ausdrücklich verneint ist."
      (redemptionPaymentRules rent { paid with recipientHoldsThisRentChargeAtPayment := .no }),
    demo "1200-SPECIFIC-CAPITAL-EFFECT-OPEN" "Der konkrete Zahlungsvorgang ist belegt. Seine entsprechende dingliche Kapitalzahlungswirkung ist noch gesondert einzuordnen."
      (redemptionPaymentRules rent { paid with correspondingCapitalEffect := .unknown }),
    demo "1200-LEFTOVER-INSTALLMENT-AFTER-REDEMPTION" "Der rechtlich fortbestehende Rückstand der vor Ablösung fälligen konkreten Quartalsrate ist gesondert belegt."
      (redemptionPaymentRules rent paid ++ [remainingInstallmentRule separateArrears]),
    demo "1201-REDEMPTION-ENTITLEMENT-AT-OWNERSHIP" "Die berechtigte Person ist zum geprüften Zeitpunkt Eigentümerin des mit der Rentenschuld belasteten Grundstücks."
      [ownerRedemptionRule redemptionOwner],
    demo "1201-DECLARED-CREDITOR-GRANT-PROHIBITED" "Die Vertragsklausel soll dem Gläubiger ein eigenes Recht geben, Ablösung zu verlangen."
      [prohibitedCreditorRight forbiddenGrant],
    demo "1201-CREDITOR-GRANT-CLAUSE-BEFORE-CREATION" "Schon die Abrede zur Bestellung sieht für den künftigen Gläubiger ein eigenes Recht vor, die Ablösung zu verlangen."
      [prohibitedCreditorRight { forbiddenGrant with grant := .occurred (dated 2019 12 20) }],
    demo "1201-DANGER-DEMAND-INDEPENDENT-OF-GRANT" "Die vertragliche Rechtseinräumung scheitert. Ein wirksam festgestellter, fortbestehender Gefährdungsfall nach angemessener Frist trägt daneben den Anspruch aus § 1201 Absatz 2 Satz 2."
      (prohibitedCreditorRight forbiddenGrant :: dangerRedemptionRules dangerCase),
    demo "1201-IMPROVEMENT-BEFORE-EXPIRY" "Die wirksame Verbesserung beseitigt die konkrete Gefährdung vor Ablauf der bestimmten Frist."
      (dangerRedemptionRules curedAtExpiry),
    demo "1201-ALTERNATIVE-MORTGAGE-BEFORE-EXPIRY" "Eine anderweitige Hypothek beseitigt nach rechtlicher Prüfung noch vor Fristablauf die konkrete Gefährdung."
      (dangerRedemptionRules { dangerCase with cures := { dangerCase.cures with events := [newMortgage] } }),
    demo "1201-CURE-AFTER-EXPIRY" "Die Gefahr besteht bei Fristablauf fort, wird jedoch vor aktueller Bewertung durch geeignete andere Hypothek beseitigt."
      (dangerRedemptionRules curedLater),
    demo "1201-CURE-HISTORY-INCOMPLETE" "Die mögliche Beseitigung der Gefahr und die Reichweite der Erhebung bleiben offen."
      (dangerRedemptionRules { dangerCase with cures := {} }),
    demo "1201-APPROPRIATENESS-OF-PERIOD-OPEN" "Gefahr und zugehörige Fristbestimmung sind belegt. Ihre Angemessenheit und rechtliche Geltung sind nicht abschließend festgestellt."
      (dangerRedemptionRules { dangerCase with demand := { demand with adequateAndOtherwiseEffective := .unknown } }),
    demo "1202-VALID-OWNER-NOTICE-THEN-EXERCISE-AND-DEMAND" "Nach Zugang der Eigentümerkündigung am 15. April sind bei der Prüfung sechs Kalendermonate abgelaufen. Das Eigentümerrecht und das Verlangen des Gläubigers werden getrennt geprüft."
      (cancellationRules standard),
    demo "1202-VALID-NOTICE-BEFORE-EXPIRY" "Kündigung wurde wirksam erklärt. Die Prüfung findet noch am letzten Tag der Kündigungsfrist statt."
      (cancellationRules beforeStandardExpiry) (day 10 15),
    demo "1202-PROVED-DIFFERENT-NOTICE-BOUNDARY" "Wirksam vereinbart und für die juristisch zugeordnete Kündigung ermittelt ist ein abweichender Fristablauf im Mai."
      (cancellationRules usesShortTerm),
    demo "1202-PRIOR-NOTICE-ABSENT" "Ein der geprüften Rentenschuld zuzuordnender Kündigungszugang ist nach vollständiger Prüfung ausgeblieben."
      (cancellationRules { standard with notice := ⟨none, .yes⟩ }),
    demo "1202-AGREED-BOUNDARY-OPEN" "Die Kündigung ist im Grundsatz belegt. Die einschlägige Fristbestimmung bedarf weiterer Feststellungen."
      (cancellationRules { standard with period := .unknown }),
    demo "1202-RESTRICTION-LEAVES-THE-STATUTORY-OPENING-AVAILABLE" "Die Grenze liegt innerhalb von dreißig Jahren. Bei gesetzlichem Öffnungszeitpunkt beträgt die Mindestkündigungsfrist sechs Monate."
      (restrictionRules historic historicClock validRestriction),
    demo "1202-RESTRICTION-ATTEMPTS-LATER-OPENING" "Die Kündigung wäre nach der behaupteten Bestimmung erst jenseits der rechtlich bestimmten Dreißigjahresgrenze möglich."
      (restrictionRules historic historicClock delayedOpening),
    demo "1202-RESTRICTION-ATTEMPTS-LONGER-MINIMUM-AT-OPENING" "Die früheste Kündigung läge innerhalb der Dreißigjahresgrenze. Die Bestimmung erzwingt jedoch beim gesetzlichen Öffnungszeitpunkt neun Monate."
      (restrictionRules historic historicClock excessiveMonths),
    demo "1202-RESTRICTION-OPENING-FACTS-OPEN" "Die behauptete spätere Zeitmarke ist für die konkrete rechtliche Bestimmung des Kündigungsbeginns noch nicht geprüft."
      (restrictionRules historic historicClock { delayedOpening with legallyDeterminesTheEarliestNoticeDate := .unknown }),
    demo "1202-LAST-DAY-BEFORE-STATUTORY-GUARANTEE" "Die Kündigung geht noch am letzten Tag der gesetzlich maßgeblichen dreißig Jahre zu. Für diesen Fall ist allein die gesetzliche Garantie als Weg behauptet."
      (cancellationRules beforeThirty),
    demo "1202-THIRTY-YEAR-GUARANTEE-AND-SIX-MONTHS" "Die Eigentümerkündigung geht am ersten Zeitpunkt nach Ablauf von dreißig Jahren zu. Der Eigentümer nutzt die gesetzlich garantierte Möglichkeit mit sechsmonatiger Frist."
      (cancellationRules guaranteed),
    demo "1203-RENT-INTO-ORDINARY-GROUND-CHARGE" "Die Rentenschuld ist vorhanden. Eigentümer und Gläubiger vereinbaren die Umwandlung derselben dinglichen Position in eine gewöhnliche Grundschuld, die danach eingetragen wird."
      (conversionRules toOrdinary),
    demo "1203-ORDINARY-GROUND-CHARGE-INTO-RENT" "Bei Umwandlung in die Rentenschuld sind ihre wiederkehrenden Leistungen und die festgelegte eingetragene Ablösungssumme belegt."
      (conversionRules toRent),
    demo "1203-NEW-RENT-REDEMPTION-ENTRY-ABSENT" "Die allgemeine Einigungs- und Registerakte bezieht sich auf den Formwechsel. Die für die neue Rentenschuld erforderliche Angabe der Ablösungssumme fehlt."
      (conversionRules missingSumInConversion),
    demo "1203-EQUAL-AND-LOWER-RANKED-RIGHTS" "Für die Umwandlung sind Rangbezüge eines gleichrangigen und eines nachrangigen Rechts gesondert belegt."
      [conversionConsentRule toOrdinary neighbor, conversionConsentRule toOrdinary { neighbor with
        neighboringRight := "Nachrangiges Recht N", rank := .later }],
    demo "1203-HIGHER-RANKED-RIGHT" "Das andere Recht ist vorrangig. Der gesetzlich bezeichnete Ausschluss des Zustimmungserfordernisses für gleich- oder nachrangige Rechte erfasst den Fall nicht."
      [conversionConsentRule toOrdinary { neighbor with rank := .prior }],
    demo "1203-INDEPENDENT-BURDEN-REQUIRES-CONSENT" "Die Zustimmung allein aufgrund des Gleichrangs entfällt. Eine eigenständige Drittbelastung des umzuwandelnden Rechts bedarf separat der Zustimmung nach § 876."
      (conversionRules conversionWithoutOtherConsent ++ [conversionConsentRule conversionWithoutOtherConsent neighbor])]

end GermanLegalLean.BGB.RentCharges
