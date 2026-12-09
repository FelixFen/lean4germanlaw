import GermanLegalLean.Statutes.BGB.Objects
import GermanLegalLean.Statutes.BGB.Possession

namespace GermanLegalLean.BGB.FindAndCustody

open AvoidanceGrounds (Moment Observation)

def directNoticeSource := "bgb.965.1.1.notice-to-entitled-person"
def authorityNoticeSource := "bgb.965.2.1.notice-to-authority"
def smallNoticeSource := "bgb.965.2.2.small-find-notice-exemption"
def custodySource := "bgb.966.1.1.custody-duty"
def auctionSource := "bgb.966.2.1.public-auction"
def preAuctionSource := "bgb.966.2.2.pre-auction-notice"
def proceedsSource := "bgb.966.2.3.proceeds-replace-find"
def surrenderSource := "bgb.967.1.surrender-to-authority"
def faultSource := "bgb.968.1.intent-and-gross-negligence"
def returnSource := "bgb.969.1.return-to-loser"
def expenseSource := "bgb.970.1.necessary-expenses"
def rewardSource := "bgb.971.1.1.finder-reward"
def rateSource := "bgb.971.1.2.reward-rate"
def discretionSource := "bgb.971.1.3.recipient-only-value"
def rewardBarSource := "bgb.971.2.1.breach-or-concealment"
def remedySource := "bgb.972.1.corresponding-possessor-remedies"
def acquisitionSource := "bgb.973.1.1.acquisition-after-notice"
def extinguishSource := "bgb.973.1.2.other-rights-extinguished"
def smallClockSource := "bgb.973.2.1.period-from-find"
def smallConcealSource := "bgb.973.2.2.concealment-bars-acquisition"
def smallRegistrationSource := "bgb.973.2.3.registration-harmless"

inductive FindKind where
  | movableThing | animal | outside | unknown | disputed
  deriving Repr

inductive Regime where
  | ordinary | publicInstitution | outside | unknown | disputed
  deriving Repr

inductive Value where
  | monetary (cent : Nat)
  | recipientOnly (atMostTenEuro : Evidence := .unknown)
  | unknown | disputed
  deriving Repr

structure Context where
  possession : Possession.ControlAcquisition
  kind : FindKind
  regime : Regime
  lostFoundAndTaken : Evidence := .unknown
  applicable : Evidence := .unknown
  animalAnalogy : Evidence := .unknown
  value : Value := .unknown
  deriving Repr

def Context.asOf (c : Context) : Moment := c.possession.asOf
def Context.find (c : Context) : Observation := c.possession.acquisition
def Context.findId (c : Context) : String := c.possession.thing.id
def Context.finder (c : Context) : String := c.possession.acquirer

private def Context.at (c : Context) (moment : Moment) : Context :=
  { c with possession := { c.possession with asOf := moment } }

def Context.base (c : Context) : Guard := .all [
  (Possession.controlAcquisitionRule c.possession).guard,
  .fact "Finder hat genau die verlorene Sache gefunden und an sich genommen" c.lostFoundAndTaken,
  .fact "Zeitlicher und sachlicher Anwendungsbereich des Fundrechts ist belegt" c.applicable,
  match c.kind with
  | .movableThing => c.possession.thing.isKind .movable directNoticeSource
  | .animal => .fact "Fundregeln sind auf dieses Tier entsprechend anwendbar" c.animalAnalogy [Objects.analogousSource]
  | .outside => .bottom
  | .unknown => .fact "Erfasster Fundgegenstand" .unknown
  | .disputed => .fact "Erfasster Fundgegenstand" .disputed]

private def Context.ordinary (c : Context) : Guard := .all [c.base,
  .fact "Allgemeines Fundrecht gilt für diese Frage einschließlich der Abgrenzung zum besonderen Behörden- und Verkehrsfund"
    (match c.regime with
      | .ordinary => .yes | .publicInstitution | .outside => .no | .unknown => .unknown | .disputed => .disputed)]

private def Context.smallValue (c : Context) (sources : List String) : Guard :=
  .fact "Wert der Fundsache beträgt höchstens zehn Euro" (match c.value with
    | .monetary cent => if cent ≤ 1000 then .yes else .no
    | .recipientOnly assessment => assessment
    | .unknown => .unknown | .disputed => .disputed) sources

private def branch (c : Context) (id : String) (refs : List String) (effect : α) (guard : Guard)
    (event : Observation := .unknown) (subject : String := c.findId) : Branch α :=
  ⟨id, refs, subject, effect, guard, event.when?.bind Moment.tick?⟩

private def ordered (label : String) (earlier later : Observation) (strict : Bool)
    (sources : List String) : Guard :=
  match earlier, later with
  | .occurred first, .occurred second =>
    if strict && first.noLaterThan second && second.noLaterThan first then .fact label .unknown sources
    else .check label (first.noLaterThan second)
  | .disputed, _ | _, .disputed => .fact label .disputed sources
  | .absent, _ | _, .absent => .fact label .no sources
  | _, _ => .fact label .unknown sources

inductive Role where
  | loser | owner | otherEntitledPerson
  deriving Repr

def Role.text : Role → String
  | .loser => "Verlierer" | .owner => "Eigentümer" | .otherEntitledPerson => "sonstiger Empfangsberechtigter"

structure Recipient where
  name : String
  role : Role
  legallyQualified : Evidence := .unknown
  deriving Repr

private def Recipient.guard (r : Recipient) (refs : List String) : Guard := .all [
  .check "Empfangsberechtigter ist bezeichnet" !r.name.isEmpty,
  .fact s!"{r.name} ist Empfangsberechtigter in der Rolle {r.role.text}" r.legallyQualified refs]

inductive RecipientKnowledge where
  | knownAndReachable (recipient : Recipient)
  | whereaboutsUnknown (recipient : Recipient)
  | noEligibleRecipientKnown | unknown | disputed
  deriving Repr

structure Authority where
  name : String
  competent : Evidence := .unknown
  deriving Repr

private def Authority.guard (a : Authority) (refs : List String) : Guard := .all [
  .fact "Behörde ist bezeichnet" (if a.name.isEmpty then .unknown else .yes) refs,
  .fact s!"{a.name} ist im konkret bezeichneten Fundvorgang die zuständige Behörde" a.competent refs]

structure Notice where
  sendTo : String := ""
  foundItem : String := ""
  atTime : Observation := .unknown
  reportsFind : Evidence := .unknown
  reportsRelevantCircumstances : Evidence := .unknown
  withoutUndueDelay : Evidence := .unknown
  deriving Repr

structure Notifications where
  knowledge : RecipientKnowledge := .unknown
  authority : Authority
  privateNotice : Notice := {}
  authorityNotice : Notice := {}
  promptOpportunityEnded : Observation := .unknown
  deriving Repr

private def Notice.valid (c : Context) (notice : Notice) (recipient : String) (refs : List String) : Guard :=
  let observed := notice.atTime.seen c.asOf "Anzeige dieses Fundes" refs
  match notice.atTime with
  | .occurred _ => .all [observed,
      .fact s!"Anzeige über {c.findId} ging an den bezeichneten Empfänger {recipient}"
        (if notice.sendTo.isEmpty || notice.foundItem.isEmpty then .unknown
         else if notice.sendTo == recipient && notice.foundItem == c.findId then .yes else .no) refs,
      ordered "Anzeige erfolgte bei oder nach der Besitzaufnahme" c.find notice.atTime false refs,
      .fact "Mitteilung war inhaltlich die Anzeige dieser Fundsache" notice.reportsFind refs]
  | _ => observed

private def Notifications.privateDuty (n : Notifications) : Guard :=
  match n.knowledge with
  | .knownAndReachable r => r.guard [directNoticeSource]
  | .whereaboutsUnknown _ | .noEligibleRecipientKnown => .bottom
  | .unknown => .fact "Ein für den Finder erkennbarer Empfangsberechtigter ist erreichbar" .unknown [directNoticeSource]
  | .disputed => .fact "Ein für den Finder erkennbarer Empfangsberechtigter ist erreichbar" .disputed [directNoticeSource]

private def Notifications.authorityLane (n : Notifications) : Guard :=
  match n.knowledge with
  | .noEligibleRecipientKnown => .fact "Dem Finder war kein Empfangsberechtigter bekannt" .yes [authorityNoticeSource]
  | .whereaboutsUnknown r => .all [r.guard [authorityNoticeSource],
      .fact "Aufenthalt des Empfangsberechtigten war dem Finder unbekannt" .yes [authorityNoticeSource]]
  | .knownAndReachable _ => .bottom
  | .unknown => .fact "Kenntnis und Erreichbarkeit aus Sicht des Finders" .unknown [authorityNoticeSource]
  | .disputed => .fact "Kenntnis und Erreichbarkeit aus Sicht des Finders" .disputed [authorityNoticeSource]

private def Notifications.privateName (n : Notifications) : String :=
  match n.knowledge with
  | .knownAndReachable r => r.name
  | _ => "zu bestimmender Empfangsberechtigter"

private def Notifications.authorityDuty (c : Context) (n : Notifications) : Guard := .all [
  n.authorityLane, .deny (c.smallValue [smallNoticeSource])]

private def Notifications.timelyPrivate (c : Context) (n : Notifications) : Guard := .all [
  n.privateNotice.valid c n.privateName [directNoticeSource],
  .fact "Anzeige an den Empfangsberechtigten war unverzüglich" n.privateNotice.withoutUndueDelay [directNoticeSource]]

private def Notifications.timelyAuthority (c : Context) (n : Notifications) : Guard := .all [
  n.authority.guard [authorityNoticeSource],
  n.authorityNotice.valid c n.authority.name [authorityNoticeSource],
  .fact "Behördenanzeige war unverzüglich" n.authorityNotice.withoutUndueDelay [authorityNoticeSource],
  .fact "Für die Ermittlung erhebliche Umstände wurden mitgeteilt"
    n.authorityNotice.reportsRelevantCircumstances [authorityNoticeSource]]

def notificationBreach (c : Context) (n : Notifications) : Guard :=
  let refs := [directNoticeSource, authorityNoticeSource]
  let window := Guard.all [n.promptOpportunityEnded.seen c.asOf
      "Rechtlich festgestellter Ablauf der Möglichkeit unverzüglicher Anzeige" refs,
    ordered "Die Möglichkeit unverzüglicher Anzeige endete nach der Besitzaufnahme" c.find n.promptOpportunityEnded true refs]
  let cutoff := c.at (n.promptOpportunityEnded.when?.getD c.asOf)
  .all [c.ordinary, window, .any [
    .all [n.privateDuty, .deny (n.timelyPrivate cutoff)],
    .all [n.authorityDuty c, .deny (n.timelyAuthority cutoff)]]]

def notificationRules (c : Context) (n : Notifications) : List (Branch String) :=
  [branch c "965-notify-entitled-person" [directNoticeSource]
      s!"{c.finder} muss {n.privateName} unverzüglich Anzeige machen."
      (.all [c.ordinary, n.privateDuty]) c.find,
   branch c "965-notify-authority" [authorityNoticeSource]
      s!"{c.finder} muss der zuständigen Behörde den Fund und die für die Ermittlung erheblichen Umstände unverzüglich anzeigen."
      (.all [c.ordinary, n.authorityDuty c]) c.find,
   branch c "965-small-find-authority-exemption" [smallNoticeSource]
      "Die Fundanzeige bei der Behörde ist für den Fund bis zehn Euro in diesem Auffangfall nicht erforderlich."
      (.all [c.ordinary, n.authorityLane, c.smallValue [smallNoticeSource]]) c.find,
   branch c "965-established-breach" [directNoticeSource, authorityNoticeSource]
      "Die konkret bestehende Anzeigepflicht wurde verletzt." (notificationBreach c n) n.promptOpportunityEnded]

structure Auction where
  spoilageFeared : Evidence := .unknown
  disproportionateCustodyCost : Evidence := .unknown
  preAuctionNotice : Notice := {}
  happened : Observation := .unknown
  qualifyingPublicAuction : Evidence := .unknown
  proceeds : String := ""
  deriving Repr

private def Auction.grounds (a : Auction) : Guard := .any [
  .fact "Verderb der Fundsache ist zu besorgen" a.spoilageFeared [auctionSource],
  .fact "Aufbewahrung führt zu unverhältnismäßigen Kosten" a.disproportionateCustodyCost [auctionSource]]

def proceedsReplacement (c : Context) (a : Auction) : Guard := .all [c.ordinary, a.grounds,
  a.happened.seen c.asOf "Durchgeführte öffentliche Versteigerung der Fundsache" [proceedsSource],
  ordered "Versteigerung folgte der Besitzaufnahme" c.find a.happened true [proceedsSource],
  .fact "Diese Versteigerung ist für den gesetzlichen Erlösersatz rechtlich maßgeblich"
    a.qualifyingPublicAuction [proceedsSource],
  .check "Erlös und ursprüngliche Fundsache sind unterscheidbar bezeichnet"
    (!a.proceeds.isEmpty && a.proceeds != c.findId)]

def custodyRules (c : Context) (authority : Authority) (a : Auction) : List (Branch String) :=
  [branch c "966-custody-duty" [custodySource] "Die Besitzaufnahme begründet die Verwahrungspflicht des Finders."
      c.ordinary c.find,
   branch c "966-public-auction-duty" [auctionSource] "Der Finder muss die bezeichnete Sache öffentlich versteigern lassen."
      (.all [c.ordinary, a.grounds]),
   branch c "966-prior-notice-duty" [preAuctionSource] "Vor dieser Versteigerung ist der zuständigen Behörde Anzeige zu machen."
      (.all [c.ordinary, a.grounds]),
   branch c "966-prior-notice-established" [preAuctionSource] "Der Finder hat die erforderliche Anzeige vor dem Versteigerungstermin gemacht."
      (.all [c.ordinary, a.grounds, authority.guard [preAuctionSource],
        a.preAuctionNotice.valid c authority.name [preAuctionSource],
        ordered "Die Versteigerungsanzeige erfolgte vor der Versteigerung" a.preAuctionNotice.atTime a.happened true [preAuctionSource]])
      a.preAuctionNotice.atTime,
   branch c "966-proceeds-replace-find" [proceedsSource] s!"Der Versteigerungserlös {a.proceeds} tritt an die Stelle der Fundsache."
      (proceedsReplacement c a) a.happened]

inductive FundObject where
  | original | proceeds (id : String)
  deriving BEq, Repr

private def FundObject.name (item : FundObject) (c : Context) : String :=
  match item with | .original => c.findId | .proceeds id => id

private def FundObject.guard (item : FundObject) (c : Context) (a : Auction) (originalRemains : Evidence) : Guard :=
  match item with
  | .original => .all [.fact "Die Fundsache ist weiter der gesetzliche Herausgabegegenstand"
      originalRemains, .deny (proceedsReplacement c a)]
  | .proceeds id => .all [.check "Der geprüfte Betrag ist der Erlös aus genau dieser Versteigerung" (a.proceeds == id),
      proceedsReplacement c a]

structure Surrender where
  item : FundObject
  originalRemains : Evidence := .unknown
  authority : Authority
  order : Observation := .unknown
  qualifiedOrder : Evidence := .unknown
  deriving Repr

def surrenderRules (c : Context) (a : Auction) (f : Surrender) : List (Branch String) :=
  let refs := [surrenderSource]
  let id := f.item.name c
  let base := Guard.all [c.ordinary, f.authority.guard refs, f.item.guard c a f.originalRemains]
  [branch c "967-surrender-authorized" refs s!"Der Finder darf {id} an die zuständige Behörde abliefern." base (subject := id),
   branch c "967-surrender-ordered" refs s!"Die Anordnung verpflichtet den Finder zur Ablieferung von {id} an die zuständige Behörde."
      (.all [base, f.order.seen c.asOf "Anordnung der zuständigen Behörde für genau diesen Gegenstand" refs,
        ordered "Ablieferungsanordnung folgte der Besitzaufnahme" c.find f.order false refs,
        .fact "Die Ablieferungsanordnung ist für diesen Finder wirksam" f.qualifiedOrder refs]) f.order id]

inductive Fault where
  | intent | grossNegligence | ordinaryNegligence | none | unknown | disputed
  deriving Repr

def faultRules (c : Context) (fault : Fault) : List (Branch String) :=
  let refs := [faultSource]
  let scope := Guard.all [c.base, .fact "Es gilt der Maßstab des § 968 in diesem Fundverhältnis"
    (match c.regime with
      | .ordinary | .publicInstitution => .yes | .outside => .no | .unknown => .unknown | .disputed => .disputed) refs]
  let covered := Guard.fact "Beteiligter Finder handelte vorsätzlich oder grob fahrlässig"
    (match fault with
      | .intent | .grossNegligence => .yes | .ordinaryNegligence | .none => .no
      | .unknown => .unknown | .disputed => .disputed) refs
  [branch c "968-fault-threshold" refs "Der festgestellte Verschuldensgrad ist vom Verantwortungsmaßstab des § 968 erfasst."
      (.all [scope, covered]),
   branch c "968-outside-fault-threshold" refs "Der festgestellte Verschuldensgrad genügt für das Vertretenmüssen nach § 968 nicht."
      (.all [scope, .deny covered])]

structure ReturnToLoser where
  item : FundObject
  originalRemains : Evidence := .unknown
  recipient : String
  isLoser : Evidence := .unknown
  delivery : Observation := .unknown
  legallyReturned : Evidence := .unknown
  deriving Repr

def returnToLoserRule (c : Context) (a : Auction) (r : ReturnToLoser) : Branch String :=
  let refs := [returnSource]
  let item := r.item.name c
  let before := c.at (r.delivery.when?.getD c.asOf)
  branch c "969-release-after-return-to-loser" refs
    s!"Die Herausgabe an den Verlierer {r.recipient} befreit den Finder in Bezug auf {item} auch gegenüber den sonstigen Empfangsberechtigten."
    (.all [c.ordinary, r.item.guard before a r.originalRemains,
      r.delivery.seen c.asOf "Herausgabe des bezeichneten Gegenstands" refs,
      ordered "Herausgabe erfolgte nach der Besitzaufnahme" c.find r.delivery true refs,
      .check "Empfänger der Herausgabe ist bezeichnet" !r.recipient.isEmpty,
      .fact "Herausgabeempfänger ist der Verlierer der Fundsache" r.isLoser refs,
      .fact "An den bezeichneten Verlierer ist wirksam herausgegeben worden" r.legallyReturned refs]) r.delivery item

inductive ExpensePurpose where
  | custody | preservation | findingEntitledPerson | other | unknown | disputed
  deriving Repr

structure Expense where
  id : String
  incurred : Observation := .unknown
  purpose : ExpensePurpose := .unknown
  forThisFund : Evidence := .unknown
  amountCent : Nat
  couldReasonablyConsiderNecessary : Evidence := .unknown
  deriving Repr

structure Concealment where
  inquiry : Observation := .unknown
  concealed : Observation := .unknown
  qualifiedConcealmentOnInquiry : Evidence := .unknown
  deriving Repr

private def Concealment.guard (c : Context) (f : Concealment) (ref : String) : Guard := .all [
  f.inquiry.seen c.asOf "Nachfrage nach genau dieser Fundsache" [ref],
  f.concealed.seen c.asOf "Verheimlichen dieses Funds auf Nachfrage" [ref],
  ordered "Nachfrage erfolgte nach der Besitzaufnahme" c.find f.inquiry false [ref],
  ordered "Verheimlichen bezog sich auf die vorherige oder gleichzeitige Nachfrage" f.inquiry f.concealed false [ref],
  .fact "Das Verhalten ist als Verheimlichen dieses Funds auf Nachfrage einzuordnen"
    f.qualifiedConcealmentOnInquiry [ref]]

inductive ClaimKind where
  | expenses | reward
  deriving BEq, Repr

structure Claim where
  id : String
  kind : ClaimKind
  claimant : String
  debtor : String
  deriving Repr

structure Claims where
  recipient : Recipient
  notices : Notifications
  concealment : Concealment := {}
  expenses : List Expense := []
  discretionaryRewardHundredthCent : Option Nat := none
  discretionDetermined : Evidence := .unknown
  deriving Repr

private def expenseRule (c : Context) (r : Recipient) (f : Expense) : Branch Claim :=
  let refs := [expenseSource]
  let claim := Claim.mk f.id .expenses c.finder r.name
  branch c "970-expense-claim" refs claim (.all [c.ordinary, r.guard refs,
    .check "Aufwendung ist benannt und tatsächlich angefallener positiver Betrag ist beziffert" (!f.id.isEmpty && 0 < f.amountCent),
    f.incurred.seen c.asOf s!"Aufwendung {f.id} über {f.amountCent} Cent" refs,
    ordered "Die Aufwendung erfolgte bei oder nach Besitzaufnahme" c.find f.incurred false refs,
    .fact "Aufwendung dient der Verwahrung, Erhaltung oder Ermittlung eines Empfangsberechtigten"
      (match f.purpose with
        | .custody | .preservation | .findingEntitledPerson => .yes | .other => .no
        | .unknown => .unknown | .disputed => .disputed) refs,
    .fact "Die Aufwendung betrifft diesen Fund" f.forThisFund refs,
    .fact "Finder durfte die Aufwendung den Umständen nach für erforderlich halten"
      f.couldReasonablyConsiderNecessary refs]) f.incurred

/-- Exakter Betrag in Hundertstelcent. Eine Rundungsregel ist kein Teil des Modells. -/
def rewardRate (cent : Nat) (animal : Bool) : Nat :=
  if animal then 3 * cent else 5 * min 50000 cent + 3 * (cent - 50000)

private def rewardClaim (c : Context) (f : Claims) : Branch Claim :=
  let ref := [rewardSource]
  branch c "971-reward-claim" ref ⟨"finder-reward", .reward, c.finder, f.recipient.name⟩
    (.all [c.ordinary, f.recipient.guard ref,
      .deny (notificationBreach c f.notices), .deny (f.concealment.guard c rewardBarSource)])

def claimCandidates (c : Context) (f : Claims) : List (Branch Claim) :=
  rewardClaim c f :: f.expenses.map (expenseRule c f.recipient)

def remunerationRules (c : Context) (f : Claims) : List (Branch String) :=
  let reward := rewardClaim c f
  let raw := reward.map fun claim => s!"{claim.claimant} kann dem Grunde nach Finderlohn von {claim.debtor} verlangen."
  let priced := match c.value with
    | .monetary cent => some cent
    | _ => none
  let valueOfRecipientOnly := Guard.fact "Fundsache hat nur für den Empfangsberechtigten einen Wert"
    (match c.value with
      | .recipientOnly _ => .yes | .monetary _ => .no | .unknown => .unknown | .disputed => .disputed) [discretionSource]
  let amount := priced.map fun cent => rewardRate cent (match c.kind with | .animal => true | _ => false)
  let amountText := amount.map (fun hundredthCent => s!"Der nach gesetzlichem Tarif berechnete Betrag lautet {hundredthCent} Hundertstelcent.")
  let equitableText := f.discretionaryRewardHundredthCent.map fun a =>
    s!"Die rechtlich festgestellte Höhe nach billigem Ermessen beträgt {a} Hundertstelcent."
  let costs := f.expenses.map fun expense => (expenseRule c f.recipient expense).map fun claim =>
    s!"{claim.claimant} kann {expense.amountCent} Cent für die Aufwendung {expense.id} von {claim.debtor} verlangen."
  [raw,
   branch c "971-reward-rate" [rateSource] (amountText.getD "Die Berechnung nach dem gesetzlichen Tarif braucht einen bewerteten Betrag.")
      (.all [reward.guard, .fact "Die Fundsache besitzt einen für den gesetzlichen Tarif festgestellten Geldwert"
        (match c.value with | .monetary _ => .yes | .recipientOnly _ => .no | .unknown => .unknown | .disputed => .disputed)
        [rateSource]]),
   branch c "971-assess-by-equity" [discretionSource]
      "Die Höhe des Finderlohns ist im Empfängerwertfall nach billigem Ermessen zu bestimmen."
      (.all [reward.guard, valueOfRecipientOnly]),
   branch c "971-equitably-assessed-amount" [discretionSource]
      (equitableText.getD "Ein Betrag nach billigem Ermessen ist noch nicht festgestellt.")
      (.all [reward.guard, valueOfRecipientOnly,
        .fact "Billiges Ermessen trägt den Betrag in der Eingabe" f.discretionDetermined [discretionSource],
        .fact "Ein nach billigem Ermessen festgestellter Betrag ist vorhanden"
          (if f.discretionaryRewardHundredthCent.isSome then .yes else .unknown) [discretionSource]]),
   branch c "971-reward-excluded" [rewardBarSource] "Die Verletzung der Anzeigepflicht oder das Verheimlichen auf Nachfrage schließt Finderlohn aus."
      (.all [c.ordinary, f.recipient.guard [rewardBarSource],
        .any [notificationBreach c f.notices, f.concealment.guard c rewardBarSource]])] ++ costs

inductive ProtectionTime where
  | ordinaryCalendar
  | adjusted (firstAfter : Deadlines.Date)
  | unknown | disputed
  deriving Repr

structure RemedyFacts where
  claim : String
  kind : ClaimKind
  finderStillHasThing : Evidence := .unknown
  controlThroughIntentionalTort : Evidence := .unknown
  satisfaction : Observation := .unknown
  recipientRecovered : Observation := .unknown
  recipientRecoveredAsEntitled : Evidence := .unknown
  explicitApproval : Observation := .unknown
  explicitApprovalQualifies : Evidence := .unknown
  acceptedUnderReservation : Observation := .unknown
  reservationAndAcceptanceQualify : Evidence := .unknown
  backToFinder : Observation := .unknown
  returnedByRecipient : Evidence := .unknown
  releaseToRecipient : Observation := .unknown
  finderReleasedToEntitledRecipient : Evidence := .unknown
  assertedInCourt : Observation := .unknown
  judicialAssertionQualifies : Evidence := .unknown
  protectionTime : ProtectionTime := .unknown
  calendarPurpose : Deadlines.Purpose := .unknown
  holidays : Deadlines.Holidays := []
  deriving Repr

private def qualifiedEvent (side : Observation) (c : Context) (qualifies : Evidence) (label : String) : Guard := .all [
  side.seen c.asOf label [remedySource],
  ordered "Vorgang erfolgte bei oder nach der Besitzaufnahme" c.find side false [remedySource],
  .fact "Vorgang betrifft diesen Anspruch und diesen Empfangsberechtigten" qualifies [remedySource]]

private def RemedyFacts.approval (c : Context) (f : RemedyFacts) : Guard := .any [
  qualifiedEvent f.explicitApproval c f.explicitApprovalQualifies "Genehmigung des Anspruchs durch den Empfangsberechtigten",
  qualifiedEvent f.acceptedUnderReservation c f.reservationAndAcceptanceQualify
    "Annahme der vom Finder unter Anspruchsvorbehalt angebotenen Sache"]

private def RemedyFacts.recovered (c : Context) (f : RemedyFacts) : Guard :=
  qualifiedEvent f.recipientRecovered c f.recipientRecoveredAsEntitled "Wiedererlangung durch den Empfangsberechtigten"

private def RemedyFacts.released (c : Context) (f : RemedyFacts) : Guard :=
  qualifiedEvent f.releaseToRecipient c f.finderReleasedToEntitledRecipient "Herausgabe durch den Finder an den Empfangsberechtigten"

private def RemedyFacts.liberated (c : Context) (f : RemedyFacts) : Guard := .all [
  qualifiedEvent f.backToFinder c f.returnedByRecipient "Rückgabe der wiedererlangten Sache an den Finder",
  f.recovered (c.at (f.backToFinder.when?.getD c.asOf)),
  ordered "Rückgabe folgte der Wiedererlangung" f.recipientRecovered f.backToFinder true [remedySource],
  .deny (f.approval (c.at (f.backToFinder.when?.getD c.asOf)))]

private def dayBoundary (day : Deadlines.Date) : Moment := ⟨day, 0⟩

private def afterDate (start : Observation) (months : Nat) (purpose : Deadlines.Purpose)
    (holidays : Deadlines.Holidays) : Option Deadlines.Date :=
  start.when?.bind fun event =>
    (Deadlines.evaluate .statute (.period event.day .event (.months months) purpose) holidays).firstAfter?

/-- Ausschlussfrist ab Herausgabe mit einer gesetzlich vorgegebenen Monatsdauer.
    Eine anwendbare Schutzfrist geht als rechtlich bestimmte Grenze ein. -/
def expenseDeadline (delivery : Observation) (months : Nat) (purpose : Deadlines.Purpose)
    (holidays : Deadlines.Holidays) (protection : ProtectionTime) : Option Deadlines.Date := do
  let raw ← afterDate delivery months purpose holidays
  match protection with
  | .ordinaryCalendar => some raw
  | .adjusted adjusted => if (compare raw adjusted).isLE then some adjusted else none
  | .unknown | .disputed => none

def remedyBoundary (f : RemedyFacts) : Option Deadlines.Date :=
  expenseDeadline f.releaseToRecipient 1 f.calendarPurpose f.holidays f.protectionTime

private def beforeBoundary (c : Context) (event : Observation) (boundary : Deadlines.Date)
    (label : String) (refs : List String) : Guard :=
  match event with
  | .occurred when => .all [event.seen c.asOf label refs,
      .check "Das Ereignis lag vor der exklusiven Tagesgrenze" (!(dayBoundary boundary).noLaterThan when)]
  | _ => event.seen c.asOf label refs

private def RemedyFacts.elapsed (c : Context) (f : RemedyFacts) : Guard := .all [f.released c,
  match remedyBoundary f with
  | some day => .check s!"Einmonatsfrist ist seit {Deadlines.dateText day} abgelaufen" ((dayBoundary day).noLaterThan c.asOf)
  | none => .fact "Einmonatsfrist einschließlich gegebenenfalls anwendbarer Anpassungen nach §§ 206, 210, 211"
      (match f.protectionTime with | .disputed => .disputed | _ => .unknown) [remedySource]]

private def RemedyFacts.expired (c : Context) (f : RemedyFacts) : Guard :=
  let approved (event : Observation) (qualified : Evidence) (label : String) (boundary : Deadlines.Date) :=
    Guard.all [qualifiedEvent event c qualified label, beforeBoundary c event boundary label [remedySource]]
  let prevented (boundary : Deadlines.Date) := Guard.any [
    .all [beforeBoundary c f.assertedInCourt boundary "Gerichtliche Geltendmachung dieses Anspruchs" [remedySource],
      .fact "Gerichtliche Geltendmachung dieses Anspruchs war wirksam" f.judicialAssertionQualifies [remedySource]],
    approved f.explicitApproval f.explicitApprovalQualifies "Genehmigung vor Ablauf der Frist" boundary,
    approved f.acceptedUnderReservation f.reservationAndAcceptanceQualify "Annahme unter Vorbehalt vor Ablauf der Frist" boundary]
  .all [f.elapsed c, match remedyBoundary f with
    | some boundary => .deny (prevented boundary)
    | none => .fact "Rechtzeitigkeit einer gerichtlichen Geltendmachung oder Genehmigung" .unknown [remedySource]]

def remedyRules (c : Context) (claims : Claims) (f : RemedyFacts) : List (Branch String) :=
  let refs := [remedySource]
  let origins := (claimCandidates c claims).filter fun b => b.outcome.id == f.claim && b.outcome.kind == f.kind
  origins.flatMap fun existing =>
    let subject := existing.outcome.id
    let positiveClaim := match existing.outcome.kind with
      | .expenses => Guard.top
      | .reward => match c.value with
        | .monetary cent => .check "Gesetzlicher Finderlohn hat einen positiven Betrag" (0 < cent)
        | .recipientOnly _ => match claims.discretionaryRewardHundredthCent with
          | some amount => if claims.discretionDetermined == .yes then
              .check "Festgestellter Finderlohn nach billigem Ermessen ist positiv" (0 < amount) else .top
          | none => .top
        | .unknown => .fact "Finderlohn hat einen positiven Betrag" .unknown [rewardSource]
        | .disputed => .fact "Finderlohn hat einen positiven Betrag" .disputed [rewardSource]
    let denial := Guard.fact "Finder erlangte die Sache durch eine vorsätzlich begangene unerlaubte Handlung"
      f.controlThroughIntentionalTort refs
    let openClaim := Guard.all [existing.guard, positiveClaim, .deny (f.satisfaction.seen c.asOf "Befriedigung aus diesem Anspruch" refs),
      .deny (f.liberated c), .deny (f.expired c)]
    [branch c "972-retention" refs "Der Finder kann wegen des bezeichneten noch offenen Anspruchs die Herausgabe verweigern."
        (.all [openClaim, .fact "Finder hält die herauszugebende Sache" f.finderStillHasThing refs, .deny denial]) (subject := subject),
     branch c "972-retention-excluded" refs "Der vorsätzlich unerlaubte Sacherwerb schließt das Zurückbehaltungsrecht aus."
        (.all [existing.guard, denial]) (subject := subject),
     branch c "972-claim-enforceable" refs "Der Anspruch ist nach Wiedererlangung oder Genehmigung geltend machbar."
        (.all [openClaim, .any [f.recovered c, f.approval c]]) (subject := subject),
     branch c "972-approval-by-reserved-acceptance" refs "Die Annahme der unter Anspruchsvorbehalt angebotenen Sache gilt als Genehmigung."
        (.all [existing.guard, qualifiedEvent f.acceptedUnderReservation c f.reservationAndAcceptanceQualify
          "Annahme der unter Vorbehalt angebotenen Sache"]) f.acceptedUnderReservation subject,
     branch c "972-release-by-return" refs "Die Rückgabe der wiedererlangten Sache vor Genehmigung befreit den Empfangsberechtigten vom Anspruch."
        (.all [existing.guard, f.liberated c]) f.backToFinder subject,
     branch c "972-one-month-expiry" refs "Der Anspruch ist nach der Herausgabe infolge Fristablaufs erloschen."
        (.all [existing.guard, f.expired c])
        (((remedyBoundary f).map (fun d => Observation.occurred (dayBoundary d))).getD .unknown) subject]

structure OwnershipFacts where
  notifications : Notifications
  finderLearnedEntitledPerson : Observation := .unknown
  knownPersonLegallyEntitled : Evidence := .unknown
  rightRegistered : Observation := .unknown
  registeredRightQualifies : Evidence := .unknown
  concealment : Concealment := {}
  acquisitionRightStillHeld : Evidence := .unknown
  calendarPurpose : Deadlines.Purpose := .unknown
  holidays : Deadlines.Holidays := []
  item : FundObject := .original
  originalRemains : Evidence := .unknown
  deriving Repr

inductive TitleRoute where
  | afterAuthorityReport | smallFromFinding
  deriving BEq, Repr

def TitleRoute.source : TitleRoute → String
  | .afterAuthorityReport => acquisitionSource | .smallFromFinding => smallClockSource

private def OwnershipFacts.start (c : Context) (f : OwnershipFacts) (route : TitleRoute) : Observation :=
  match route with
  | .afterAuthorityReport => f.notifications.authorityNotice.atTime
  | .smallFromFinding => c.find

def titleBoundary (c : Context) (f : OwnershipFacts) (route : TitleRoute) : Option Deadlines.Date :=
  afterDate (f.start c route) 6 f.calendarPurpose f.holidays

private def OwnershipFacts.startGuard (c : Context) (f : OwnershipFacts) (route : TitleRoute) : Guard :=
  let small := c.smallValue [smallClockSource]
  match route with
  | .afterAuthorityReport => .all [.deny small, f.notifications.authority.guard [acquisitionSource],
      f.notifications.authorityNotice.valid c f.notifications.authority.name [acquisitionSource]]
  | .smallFromFinding => small

private def OwnershipFacts.knownBefore (c : Context) (f : OwnershipFacts) (boundary : Deadlines.Date) : Guard :=
  let refs := [acquisitionSource]
  let earlier := Guard.all [
    beforeBoundary c f.finderLearnedEntitledPerson boundary "Empfangsberechtigter wurde dem Finder bekannt" refs,
    ordered "Die Kenntnis betrifft den Finder im bezeichneten Fundverhältnis" c.find f.finderLearnedEntitledPerson false refs,
    .fact "Der bekannt gewordene Beteiligte ist tatsächlich empfangsberechtigt" f.knownPersonLegallyEntitled refs]
  match f.notifications.knowledge with
  | .knownAndReachable person | .whereaboutsUnknown person => .any [earlier, .all [person.guard refs,
      beforeBoundary c c.find boundary "Empfangsberechtigter war bereits bei Fundaufnahme bekannt" refs]]
  | .disputed => .any [earlier, .fact "Kenntnis bereits bei Fundaufnahme" .disputed refs]
  | .unknown => .any [earlier, .fact "Kenntnis bereits bei Fundaufnahme" .unknown refs]
  | .noEligibleRecipientKnown => earlier

private def OwnershipFacts.registeredBefore (c : Context) (f : OwnershipFacts) (boundary : Deadlines.Date) : Guard := .all [
  beforeBoundary c f.rightRegistered boundary "Recht wurde vorher bei der zuständigen Behörde angemeldet" [acquisitionSource],
  ordered "Rechtsanmeldung betraf genau diesen Fund nach Besitzaufnahme" c.find f.rightRegistered false [acquisitionSource],
  .fact "Anmeldung war die rechtlich einschlägige Anmeldung eines Empfangsberechtigten"
    f.registeredRightQualifies [acquisitionSource], f.notifications.authority.guard [acquisitionSource]]

private def OwnershipFacts.concealedBefore (c : Context) (f : OwnershipFacts) (boundary : Deadlines.Date) : Guard := .all [
  beforeBoundary c f.concealment.concealed boundary "Verheimlichen auf Nachfrage vor der Erwerbsgrenze" [smallConcealSource],
  f.concealment.guard c smallConcealSource]

private def boundaryGuard (c : Context) (f : OwnershipFacts) (route : TitleRoute)
    (test : Deadlines.Date → Guard) : Guard :=
  match titleBoundary c f route with
  | some boundary => test boundary
  | none => .fact "Das rechtlich maßgebliche Ende der Sechsmonatsfrist ist feststellbar"
      (match f.calendarPurpose, f.start c route with
        | .disputed, _ | _, .disputed => .disputed | _, _ => .unknown) [route.source]

def titleCandidates (c : Context) (a : Auction) (f : OwnershipFacts) : List (Branch String) :=
  [.afterAuthorityReport, .smallFromFinding].map fun route =>
    let subject := f.item.name c
    let id := match route with | .afterAuthorityReport => "973-title-after-notice" | .smallFromFinding => "973-title-small-find"
    let atBoundary := boundaryGuard c f route fun boundary => .all [
      .check s!"Die Sechsmonatsfrist ist seit {Deadlines.dateText boundary} abgelaufen"
        ((dayBoundary boundary).noLaterThan c.asOf),
      f.item.guard (c.at (dayBoundary boundary)) a f.originalRemains,
      .deny (f.knownBefore c boundary),
      match route with
      | .afterAuthorityReport => .deny (f.registeredBefore c boundary)
      | .smallFromFinding => .deny (f.concealedBefore c boundary)]
    let event := (titleBoundary c f route).map (fun day => Observation.occurred (dayBoundary day))
    branch c id [route.source, acquisitionSource] s!"{c.finder} hat mit Ablauf der Sechsmonatsfrist Eigentum an {subject} erworben."
      (.all [c.ordinary, f.startGuard c route,
        .fact "Das Recht des Finders zum Eigentumserwerb ist im bezeichneten Zeitraum erhalten"
          f.acquisitionRightStillHeld [acquisitionSource], atBoundary]) (event.getD .unknown) subject

structure OtherRight where
  id : String
  holder : String
  object : String
  existsAtAcquisition : Evidence := .unknown
  deriving Repr

def acquisitionRules (c : Context) (a : Auction) (f : OwnershipFacts) (rights : List OtherRight := []) :
    List (Branch String) :=
  let titles := titleCandidates c a f
  let afterNotice (test : Deadlines.Date → Guard) :=
    Guard.all [c.ordinary, f.startGuard c .afterAuthorityReport, boundaryGuard c f .afterAuthorityReport test]
  let fromFind (test : Deadlines.Date → Guard) :=
    Guard.all [c.ordinary, f.startGuard c .smallFromFinding, boundaryGuard c f .smallFromFinding test]
  let subject := f.item.name c
  [branch c "973-known-person-blocks-title" [acquisitionSource]
      "Rechtzeitige Kenntnis des Finders von einem Empfangsberechtigten sperrt diesen Eigentumserwerb."
      (.any [afterNotice (f.knownBefore c), fromFind (f.knownBefore c)]),
   branch c "973-registration-blocks-title" [acquisitionSource]
      "Die vorherige Anmeldung eines Rechts bei der zuständigen Behörde sperrt den Eigentumserwerb nach § 973 Abs. 1."
      (afterNotice (f.registeredBefore c)),
   branch c "973-small-concealment-blocks-title" [smallConcealSource]
      "Das Verheimlichen des Kleinwertfunds auf Nachfrage sperrt den Eigentumserwerb."
      (fromFind (f.concealedBefore c)) f.concealment.concealed,
   branch c "973-small-registration-harmless" [smallRegistrationSource]
      "Die vorherige Behördenanmeldung sperrt den Erwerb dieses Kleinwertfunds für sich allein nicht."
      (fromFind (f.registeredBefore c)) f.rightRegistered] ++ titles ++
  titles.flatMap fun acquisition => rights.map fun right =>
    ⟨"973-other-right-extinguished", [extinguishSource], subject,
      s!"Das Recht {right.id} von {right.holder} an {subject} erlischt mit diesem Eigentumserwerb.",
      .all [acquisition.guard, .check "Recht am konkret erworbenen Gegenstand und Rechtsinhaber sind bezeichnet"
        (!right.id.isEmpty && !right.holder.isEmpty && right.object == subject),
        .fact "Dieses sonstige Recht bestand bis zum Eigentumserwerb" right.existsAtAcquisition [extinguishSource]],
      acquisition.eventAt⟩

private def has (branches : List (Branch α)) (id : String) : Bool :=
  branches.any fun b => b.id == id && b.supported

private def unresolved (branches : List (Branch α)) (id : String) : Bool :=
  branches.any fun b => b.id == id && !b.supported && !(Guard.deny b.guard).established

private def date (month : Std.Time.Month.Ordinal) (day : Std.Time.Day.Ordinal) : Deadlines.Date :=
  Std.Time.PlainDate.ofYearMonthDayClip 2026 month day

private def jan (second : Fin 86400) : Moment := ⟨date 1 1, second⟩
private def observed (second : Fin 86400) : Observation := .occurred (jan second)
private def later (month : Std.Time.Month.Ordinal) (day : Std.Time.Day.Ordinal) : Observation :=
  .occurred (dayBoundary (date month day))

private def bag : Context :=
  { possession := {
      thing := ⟨"Verlorene Tasche T", .movable⟩
      acquirer := "F"
      asOf := jan 150
      acquisition := observed 10
      actualControlObtained := .yes
      solelyActingAsPossessionServant := .no }
    kind := .movableThing
    regime := .ordinary
    lostFoundAndTaken := .yes
    applicable := .yes
    value := .monetary 60000 }

private def small : Context := { bag with value := .monetary 1000 }
private def slightAboveSmall : Context := { bag with value := .monetary 1001 }
private def publicFind : Context := { bag with regime := .publicInstitution }
private def owner : Recipient := ⟨"E", .owner, .yes⟩
private def competent : Authority := ⟨"Fundbehörde B", .yes⟩

private def notice (target : String) (second : Fin 86400) : Notice :=
  ⟨target, bag.findId, observed second, .yes, .yes, .yes⟩

private def government : Notifications :=
  { knowledge := .noEligibleRecipientKnown, authority := competent,
    privateNotice := { atTime := .absent }, authorityNotice := notice competent.name 20,
    promptOpportunityEnded := observed 40 }

private def governmentLate : Notifications :=
  { government with authorityNotice := { (notice competent.name 50) with withoutUndueDelay := .no } }

private def direct : Notifications :=
  { government with
    knowledge := .knownAndReachable owner
    privateNotice := notice owner.name 20
    authorityNotice := { atTime := .absent } }

private def noConcealment : Concealment := ⟨.absent, .absent, .no⟩
private def concealment : Concealment := ⟨observed 70, observed 70, .yes⟩

private def noAuction : Auction := { spoilageFeared := .no, disproportionateCustodyCost := .no, happened := .absent }

private def plannedAuction : Auction :=
  { spoilageFeared := .yes, disproportionateCustodyCost := .no, preAuctionNotice := notice competent.name 75,
    happened := observed 90, qualifyingPublicAuction := .yes, proceeds := "Erlös P" }

private def retainItem : Surrender := ⟨.original, .yes, competent, .absent, .no⟩
private def surrenderOrder : Surrender := ⟨.original, .yes, competent, observed 90, .yes⟩
private def surrenderProceeds : Surrender := ⟨.proceeds plannedAuction.proceeds, .no, competent, observed 95, .yes⟩
private def giveBack : ReturnToLoser := ⟨.original, .yes, "L", .yes, observed 80, .yes⟩

private def cost : Expense := ⟨"Aufwendungen K", observed 30, .custody, .yes, 800, .yes⟩

private def claims : Claims :=
  { recipient := owner, notices := government, concealment := noConcealment, expenses := [cost] }

private def animalFind : Context :=
  { bag with
    possession := { bag.possession with thing := ⟨"Verlorenes Tier T", .other⟩ }
    kind := .animal
    animalAnalogy := .yes }

private def animalClaims : Claims :=
  { claims with
    notices := { government with authorityNotice := { government.authorityNotice with foundItem := animalFind.findId } }
    expenses := [] }

private def beforeReturn : RemedyFacts :=
  { claim := cost.id, kind := .expenses, finderStillHasThing := .yes, controlThroughIntentionalTort := .no,
    satisfaction := .absent, recipientRecovered := .absent, explicitApproval := .absent, acceptedUnderReservation := .absent,
    backToFinder := .absent, releaseToRecipient := .absent, assertedInCourt := .absent,
    protectionTime := .ordinaryCalendar, calendarPurpose := .other }

private def alreadyReturned : RemedyFacts :=
  { beforeReturn with
    finderStillHasThing := .no
    releaseToRecipient := later 1 31
    finderReleasedToEntitledRecipient := .yes
    recipientRecovered := later 1 31
    recipientRecoveredAsEntitled := .yes }

private def reservation : RemedyFacts :=
  { alreadyReturned with acceptedUnderReservation := later 1 31, reservationAndAcceptanceQualify := .yes }

private def releasedBack : RemedyFacts :=
  { alreadyReturned with backToFinder := later 2 3, returnedByRecipient := .yes }

private def afterSixMonths : Context := bag.at (dayBoundary (date 7 3))
private def afterSixMonthsSmall : Context := small.at (dayBoundary (date 7 3))

private def titleFile : OwnershipFacts :=
  { notifications := government,
    finderLearnedEntitledPerson := .absent, rightRegistered := .absent, concealment := noConcealment,
    acquisitionRightStillHeld := .yes, calendarPurpose := .other, originalRemains := .yes }

private def rightOfThird : OtherRight := ⟨"Pfandrecht P", "D", bag.findId, .yes⟩

private def registeredFile : OwnershipFacts :=
  { titleFile with rightRegistered := later 6 30, registeredRightQualifies := .yes }

private def smallRegisteredFile : OwnershipFacts :=
  { registeredFile with notifications := { government with authorityNotice := { atTime := .absent } } }

private def reportAtEndOfJanuary : OwnershipFacts :=
  { titleFile with notifications := { government with authorityNotice := { government.authorityNotice with atTime := later 1 31 } } }

private def knownFile : OwnershipFacts :=
  { titleFile with finderLearnedEntitledPerson := later 6 30, knownPersonLegallyEntitled := .yes }

private def initialKnowledgeOpen : OwnershipFacts :=
  { titleFile with notifications := { government with knowledge := .unknown } }

theorem noticeThresholdAndUnknownStatusChecked :
    has (notificationRules small government) "965-small-find-authority-exemption" = true ∧
    has (notificationRules small direct) "965-notify-entitled-person" = true ∧
    has (notificationRules small direct) "965-small-find-authority-exemption" = false ∧
    has (notificationRules slightAboveSmall government) "965-notify-authority" = true ∧
    has (notificationRules bag governmentLate) "965-established-breach" = true ∧
    unresolved (notificationRules bag { government with authorityNotice := {} }) "965-established-breach" = true ∧
    has (notificationRules publicFind government) "965-notify-authority" = false := by decide

theorem custodyAuctionAndSurrenderChecked :
    has (custodyRules bag competent noAuction) "966-custody-duty" = true ∧
    has (custodyRules bag competent noAuction) "966-public-auction-duty" = false ∧
    has (custodyRules bag competent plannedAuction) "966-proceeds-replace-find" = true ∧
    has (custodyRules small competent plannedAuction) "966-prior-notice-duty" = true ∧
    has (custodyRules bag competent plannedAuction) "966-prior-notice-established" = true ∧
    has (custodyRules bag competent { plannedAuction with preAuctionNotice := notice competent.name 95 })
      "966-prior-notice-established" = false ∧
    has (surrenderRules bag noAuction retainItem) "967-surrender-authorized" = true ∧
    has (surrenderRules bag noAuction retainItem) "967-surrender-ordered" = false ∧
    has (surrenderRules bag noAuction surrenderOrder) "967-surrender-ordered" = true ∧
    has (surrenderRules bag plannedAuction surrenderProceeds) "967-surrender-ordered" = true := by decide

theorem faultAndReturnDoNotDecideTitle :
    has (faultRules bag .ordinaryNegligence) "968-outside-fault-threshold" = true ∧
    has (faultRules bag .ordinaryNegligence) "968-fault-threshold" = false ∧
    has (faultRules publicFind .grossNegligence) "968-fault-threshold" = true ∧
    (returnToLoserRule bag noAuction giveBack).supported = true ∧
    (returnToLoserRule bag noAuction { giveBack with isLoser := .no }).supported = false := by decide

theorem expensesAndRewardRatesChecked :
    has (remunerationRules bag claims) "970-expense-claim" = true ∧
    has (remunerationRules bag { claims with expenses := [{ cost with purpose := .other }] }) "970-expense-claim" = false ∧
    unresolved (remunerationRules bag { claims with expenses := [{ cost with couldReasonablyConsiderNecessary := .unknown }] })
      "970-expense-claim" = true ∧
    rewardRate 50000 false = 250000 ∧ rewardRate 60000 false = 280000 ∧ rewardRate 60000 true = 180000 ∧
    has (remunerationRules bag claims) "971-reward-rate" = true ∧
    has (remunerationRules animalFind animalClaims) "971-reward-rate" = true ∧
    has (remunerationRules { bag with value := .recipientOnly } claims) "971-assess-by-equity" = true ∧
    has (remunerationRules { bag with value := .recipientOnly } claims) "971-reward-rate" = false ∧
    has (remunerationRules bag { claims with notices := governmentLate }) "971-reward-excluded" = true ∧
    has (remunerationRules bag { claims with concealment }) "971-reward-excluded" = true := by decide

theorem retentionAndEnforceabilityAreSeparate :
    has (remedyRules bag claims beforeReturn) "972-retention" = true ∧
    has (remedyRules bag claims { beforeReturn with claim := "finder-reward", kind := .reward }) "972-retention" = true ∧
    has (remedyRules { bag with value := .monetary 0 } claims { beforeReturn with
      claim := "finder-reward", kind := .reward }) "972-retention" = false ∧
    has (remedyRules bag claims beforeReturn) "972-claim-enforceable" = false ∧
    has (remedyRules bag claims { beforeReturn with controlThroughIntentionalTort := .yes }) "972-retention" = false ∧
    has (remedyRules bag claims { beforeReturn with controlThroughIntentionalTort := .yes }) "972-retention-excluded" = true ∧
    has (remedyRules (bag.at (dayBoundary (date 2 10))) claims reservation) "972-approval-by-reserved-acceptance" = true ∧
    has (remedyRules (bag.at (dayBoundary (date 2 10))) claims releasedBack) "972-release-by-return" = true := by decide

set_option maxRecDepth 8192 in
theorem expiryUsesExclusiveMonthBoundary :
    remedyBoundary alreadyReturned = some (date 3 1) ∧
    has (remedyRules (bag.at (dayBoundary (date 2 28))) claims alreadyReturned) "972-one-month-expiry" = false ∧
    has (remedyRules (bag.at (dayBoundary (date 3 1))) claims alreadyReturned) "972-one-month-expiry" = true ∧
    has (remedyRules (bag.at (dayBoundary (date 3 1))) claims reservation) "972-one-month-expiry" = false ∧
    has (remedyRules (bag.at (dayBoundary (date 3 1))) claims { alreadyReturned with
      assertedInCourt := later 2 28
      judicialAssertionQualifies := .yes }) "972-one-month-expiry" = false ∧
    unresolved (remedyRules (bag.at (dayBoundary (date 3 1))) claims { alreadyReturned with protectionTime := .unknown })
      "972-one-month-expiry" = true := by decide

set_option maxRecDepth 8192 in
theorem ordinaryTitleAndItsNoticeDateChecked :
    titleBoundary afterSixMonths titleFile .afterAuthorityReport = some (date 7 2) ∧
    titleBoundary afterSixMonths reportAtEndOfJanuary .afterAuthorityReport = some (date 8 1) ∧
    has (acquisitionRules afterSixMonths noAuction reportAtEndOfJanuary) "973-title-after-notice" = false ∧
    has (acquisitionRules (bag.at (dayBoundary (date 7 1))) noAuction titleFile) "973-title-after-notice" = false ∧
    has (acquisitionRules afterSixMonths noAuction titleFile [rightOfThird]) "973-title-after-notice" = true ∧
    has (acquisitionRules afterSixMonths noAuction titleFile [rightOfThird]) "973-other-right-extinguished" = true ∧
    has (acquisitionRules afterSixMonths noAuction registeredFile) "973-title-after-notice" = false ∧
    has (acquisitionRules afterSixMonths noAuction { titleFile with notifications := governmentLate })
      "973-title-after-notice" = true ∧
    unresolved (acquisitionRules afterSixMonths noAuction { titleFile with calendarPurpose := .unknown })
      "973-title-after-notice" = true := by decide

set_option maxRecDepth 8192 in
theorem smallFindRetainsSeparateBars :
    titleBoundary afterSixMonthsSmall smallRegisteredFile .smallFromFinding = some (date 7 2) ∧
    has (acquisitionRules afterSixMonthsSmall noAuction smallRegisteredFile) "973-small-registration-harmless" = true ∧
    has (acquisitionRules afterSixMonthsSmall noAuction smallRegisteredFile) "973-title-small-find" = true ∧
    has (acquisitionRules afterSixMonthsSmall noAuction knownFile) "973-known-person-blocks-title" = true ∧
    has (acquisitionRules afterSixMonthsSmall noAuction knownFile) "973-title-small-find" = false ∧
    has (acquisitionRules afterSixMonthsSmall noAuction { titleFile with concealment }) "973-small-concealment-blocks-title" = true ∧
    has (acquisitionRules afterSixMonthsSmall noAuction { titleFile with concealment }) "973-title-small-find" = false := by decide

set_option maxRecDepth 8192 in
theorem unknownInitialKnowledgeStaysOpen :
    unresolved (acquisitionRules afterSixMonths noAuction initialKnowledgeOpen) "973-title-after-notice" = true ∧
    unresolved (acquisitionRules afterSixMonthsSmall noAuction initialKnowledgeOpen) "973-title-small-find" = true ∧
    has (acquisitionRules afterSixMonths noAuction { initialKnowledgeOpen with
      finderLearnedEntitledPerson := later 6 30
      knownPersonLegallyEntitled := .yes }) "973-known-person-blocks-title" = true := by decide

private def caseOf (id description : String) (c : Context) (results : List (Branch String)) : PackageCase :=
  { id, description, findings := results, asOf := c.asOf.tick?,
    issues := ["Geprüft sind die angegebenen allgemeinen Fundregeln und gegebenenfalls der Verschuldensmaßstab beim institutionellen Fund. Erfüllung, Herausgabe und Eigentum sind gesonderte Rechtsfragen."] }

def package : Package where
  id := "find-and-custody"
  title := "§§ 965–973 BGB: Fundanzeige, Verwahrung, Finderansprüche und Eigentumserwerb"
  cases := [
    caseOf "V-965-SMALL-PRIVATE" "Die Sache ist genau zehn Euro wert. Ein erreichbarer Empfangsberechtigter ist bekannt." small (notificationRules small direct),
    caseOf "V-965-SMALL-AUTHORITY" "Die Sache ist genau zehn Euro wert. Dem Finder ist kein Empfangsberechtigter bekannt." small (notificationRules small government),
    caseOf "V-965-ABOVE-TEN" "Bei einem Wert von zehn Euro und einem Cent kennt der Finder keinen Empfangsberechtigten." slightAboveSmall (notificationRules slightAboveSmall government),
    caseOf "V-965-WHEREABOUTS" "Der Finder kennt die Person, aber nicht ihren Aufenthalt. Eine Anzeige an die zuständige Behörde ist erfolgt." bag
      (notificationRules bag { government with knowledge := .whereaboutsUnknown owner }),
    caseOf "V-965-UNKNOWN-NOTICE" "Die rechtlich bestimmte Möglichkeit unverzüglicher Behördenanzeige ist verstrichen. Ob eine Anzeige erfolgt ist, bleibt offen." bag
      (notificationRules bag { government with authorityNotice := {} }),
    caseOf "V-966-CUSTODY" "Der Finder hat die Fundsache an sich genommen. Verderb und unverhältnismäßige Aufbewahrungskosten sind verneint." bag (custodyRules bag competent noAuction),
    caseOf "V-966-AUCTION" "Verderb droht. Die Fundbehörde wird vor der rechtlich maßgeblichen öffentlichen Versteigerung benachrichtigt. Der Erlös ist bezeichnet." bag
      (custodyRules bag competent plannedAuction),
    caseOf "V-966-SMALL-AUCTION" "Bei diesem Kleinwertfund droht Verderb. Vor der vorgesehenen Versteigerung trifft den Finder die eigenständige Anzeigepflicht." small
      (custodyRules small competent plannedAuction),
    caseOf "V-966-NOTICE-TOO-LATE" "Die vor der öffentlichen Versteigerung erforderliche Mitteilung wurde erst danach abgegeben. Die Versteigerung ist für den Erlösersatz aus eigenständig festgestellten Gründen rechtlich maßgeblich." bag
      (custodyRules bag competent { plannedAuction with preAuctionNotice := notice competent.name 95 }),
    caseOf "V-967-OPTIONAL" "Die Fundbehörde ist zuständig. Eine Ablieferungsanordnung liegt nicht vor." bag (surrenderRules bag noAuction retainItem),
    caseOf "V-967-ORDER" "Die zuständige Behörde ordnet wirksam die Ablieferung der Fundsache an." bag (surrenderRules bag noAuction surrenderOrder),
    caseOf "V-967-PROCEEDS" "Die zuständige Behörde ordnet die Ablieferung des zuvor an die Stelle der Fundsache getretenen Erlöses an." bag
      (surrenderRules bag plannedAuction surrenderProceeds),
    caseOf "V-968-SIMPLE-FAULT" "Der Finder handelt leicht fahrlässig. Geprüft ist nur der Verschuldensmaßstab." bag (faultRules bag .ordinaryNegligence),
    caseOf "V-968-PUBLIC-GROSS-FAULT" "Die Voraussetzungen des institutionellen Fundes sind festgestellt. Der Finder handelt grob fahrlässig." publicFind
      (faultRules publicFind .grossNegligence ++ notificationRules publicFind government),
    caseOf "V-969-LOSER" "Der Finder gibt die Tasche an den tatsächlichen Verlierer heraus. Ein anderer Beteiligter ist Eigentümer." bag
      [returnToLoserRule bag noAuction giveBack],
    caseOf "V-969-OTHER" "Der Herausgabeempfänger ist nicht der Verlierer. Geprüft ist die besondere Befreiung nach § 969." bag
      [returnToLoserRule bag noAuction { giveBack with isLoser := .no }],
    caseOf "V-970-COSTS" "Aufwendungen für Verwahrung, Erhaltung und Ermittlung stehen einer sachfremden Aufwendung und einer unklar erforderlichen Aufwendung gegenüber." bag
      (remunerationRules bag { claims with expenses := [cost,
        { cost with id := "Pflege", purpose := .preservation }, { cost with id := "Ermittlung", purpose := .findingEntitledPerson },
        { cost with id := "Privataufwand", purpose := .other }, { cost with id := "Erforderlichkeit offen", couldReasonablyConsiderNecessary := .unknown }] }),
    caseOf "V-971-TARIFF" "Ausgehend von 600 Euro sind der gesetzliche Stufentarif und der dem Grunde nach entstandene Finderlohn geprüft." bag (remunerationRules bag claims),
    caseOf "V-971-ANIMAL" "Ein aufgenommenes verlorenes Tier hat einen Geldwert von 600 Euro. Die entsprechende Anwendung der Fundregeln ist festgestellt." animalFind
      (remunerationRules animalFind animalClaims),
    caseOf "V-971-EQUITY" "Die Fundsache besitzt nur für den Empfangsberechtigten einen Wert. Ein Betrag nach billigem Ermessen ist noch nicht ermittelt." { bag with value := .recipientOnly }
      (remunerationRules { bag with value := .recipientOnly } claims),
    caseOf "V-971-CONCEALMENT" "Der Finder hat trotz Nachfrage den Fund verheimlicht." bag (remunerationRules bag { claims with concealment }),
    caseOf "V-971-973-LATE-NOTICE" "Eine wirksame Behördenanzeige ging verspätet ein. Die Anzeige setzt den Eigentumserwerbszeitraum in Gang. Die verspätete Erfüllung der Pflicht schließt den Finderlohn aus." afterSixMonths
      (remunerationRules afterSixMonths { claims with notices := governmentLate } ++
        acquisitionRules afterSixMonths noAuction { titleFile with notifications := governmentLate }),
    caseOf "V-972-RETENTION" "Die notwendige Aufwendung ist belegt. Der Finder hält die Sache noch. Der Empfangsberechtigte hat sie noch nicht wiedererlangt und nicht genehmigt." bag (remedyRules bag claims beforeReturn),
    caseOf "V-972-REWARD-RETENTION" "Ausgehend vom Finderlohn hält der Finder die Sache zurück. Der Empfangsberechtigte hat sie noch nicht wiedererlangt und nicht genehmigt." bag
      (remedyRules bag claims { beforeReturn with claim := "finder-reward", kind := .reward }),
    caseOf "V-972-NO-POSITIVE-REWARD" "Aus dem feststehenden tariflichen Finderlohn von null folgt kein Zurückbehaltungsrecht wegen eines positiven Betrags." { bag with value := .monetary 0 }
      (remedyRules { bag with value := .monetary 0 } claims { beforeReturn with claim := "finder-reward", kind := .reward }),
    caseOf "V-972-INTENTIONAL-TORT" "Bei im Übrigen bestehendem Fundanspruch hat der Finder den Besitz durch eine vorsätzlich begangene unerlaubte Handlung erlangt." bag
      (remedyRules bag claims { beforeReturn with controlThroughIntentionalTort := .yes }),
    caseOf "V-972-RESERVED-ACCEPTANCE" "Der Empfangsberechtigte nimmt die Sache unter dem erklärten Vorbehalt des Fundanspruchs an." (bag.at (dayBoundary (date 2 10)))
      (remedyRules (bag.at (dayBoundary (date 2 10))) claims reservation),
    caseOf "V-972-RETURN-REGAINED" "Der Empfangsberechtigte hat die Sache wiedererlangt und gibt sie vor Genehmigung zurück." (bag.at (dayBoundary (date 2 10)))
      (remedyRules (bag.at (dayBoundary (date 2 10))) claims releasedBack),
    caseOf "V-972-ONE-MONTH" "Herausgabe erfolgte am 31. Januar 2026. Am 1. März ist die Monatsfrist abgelaufen. Gerichtliche Geltendmachung und Genehmigung sind bis dahin ausgeschlossen." (bag.at (dayBoundary (date 3 1)))
      (remedyRules (bag.at (dayBoundary (date 3 1))) claims alreadyReturned),
    caseOf "V-972-PROTECTION-OPEN" "Die entsprechende Anwendung der Schutzfristen ist für den Januarfall noch nicht geklärt." (bag.at (dayBoundary (date 3 1)))
      (remedyRules (bag.at (dayBoundary (date 3 1))) claims { alreadyReturned with protectionTime := .unknown }),
    caseOf "V-973-ACQUIRED" "Seit der Behördenanzeige sind sechs Monate abgelaufen. Kein Empfangsberechtigter wurde vorher bekannt oder meldete sein Recht an. Ein sonstiges Recht an der Fundsache ist belegt." afterSixMonths
      (acquisitionRules afterSixMonths noAuction titleFile [rightOfThird]),
    caseOf "V-973-WAIT" "Der letzte Tag der Sechsmonatsfrist ist erreicht. Der Eigentumserwerb setzt erst mit Ablauf dieses Tages ein." (bag.at (dayBoundary (date 7 1)))
      (acquisitionRules (bag.at (dayBoundary (date 7 1))) noAuction titleFile),
    caseOf "V-973-NOTICE-BOUNDARY" "Fund am 1. Januar und wirksame Behördenanzeige am 31. Januar. Am 3. Juli ist die ab Anzeige laufende Sechsmonatsfrist noch nicht abgelaufen." afterSixMonths
      (acquisitionRules afterSixMonths noAuction reportAtEndOfJanuary),
    caseOf "V-973-REGISTERED" "Vor Ablauf der Frist nach der Behördenanzeige meldet ein Empfangsberechtigter sein Recht bei der zuständigen Behörde an." afterSixMonths
      (acquisitionRules afterSixMonths noAuction registeredFile),
    caseOf "V-973-CALENDAR-OPEN" "Ob § 193 für die konkret geprüfte Zeitgrenze eingreift, ist offen. Die Sechsmonatsgrenze bleibt deshalb offen." afterSixMonths
      (acquisitionRules afterSixMonths noAuction { titleFile with calendarPurpose := .unknown }),
    caseOf "V-973-INITIAL-KNOWLEDGE-OPEN" "Der Finder hat nach Fundaufnahme von keinem Empfangsberechtigten erfahren. Seine anfängliche Kenntnis bei Fundaufnahme bleibt offen." afterSixMonths
      (acquisitionRules afterSixMonths noAuction initialKnowledgeOpen),
    caseOf "V-973-SMALL-INITIAL-KNOWLEDGE-OPEN" "Beim Kleinwertfund ist eine neue Kenntnis nach Fundaufnahme ausgeschlossen. Die anfängliche Kenntnis bei Fundaufnahme bleibt offen." afterSixMonthsSmall
      (acquisitionRules afterSixMonthsSmall noAuction initialKnowledgeOpen),
    caseOf "V-973-SMALL-REGISTRATION" "Bei zehn Euro beginnt die Frist ohne eigene Behördenanzeige am Fundtag. Ein Recht wird vorher bei der Behörde angemeldet. Der Finder selbst erfährt bis zum Ablauf nichts vom Empfangsberechtigten." afterSixMonthsSmall
      (acquisitionRules afterSixMonthsSmall noAuction smallRegisteredFile),
    caseOf "V-973-SMALL-KNOWN" "Beim Kleinwertfund erfährt der Finder vor Ablauf der Frist von einem Empfangsberechtigten." afterSixMonthsSmall
      (acquisitionRules afterSixMonthsSmall noAuction knownFile),
    caseOf "V-973-SMALL-CONCEALED" "Der Finder verheimlicht den Kleinwertfund vor Ablauf der Sechsmonatsfrist auf Nachfrage." afterSixMonthsSmall
      (acquisitionRules afterSixMonthsSmall noAuction { titleFile with concealment })]

end GermanLegalLean.BGB.FindAndCustody
