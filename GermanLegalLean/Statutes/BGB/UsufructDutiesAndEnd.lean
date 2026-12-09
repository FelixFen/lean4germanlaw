import GermanLegalLean.Statutes.BGB.FindCompletion

namespace GermanLegalLean.BGB.UsufructDutiesAndEnd

open AvoidanceGrounds (Moment Observation)
open FindCompletion (Deadline)

def insureSource := "bgb.1045.1.1.insurance-during-usufruct"
def ownerCreditorSource := "bgb.1045.1.2.owner-as-insurance-creditor"
def premiumsSource := "bgb.1045.2.1.existing-insurance-costs"
def policyUsufructSource := "bgb.1046.1.1.usufruct-of-insurance-claim"
def restorationFundsSource := "bgb.1046.2.1.use-of-insurance-benefit"
def restorationManagementSource := "bgb.1046.2.2.owner-organizes-or-delegates"
def publicBurdensSource := "bgb.1047.1.public-burdens-and-exception"
def privateBurdensSource := "bgb.1047.1.existing-private-burdens"
def dispositionSource := "bgb.1048.1.1.inventory-disposition"
def replaceInventorySource := "bgb.1048.1.2.ordinary-inventory-replacement"
def newInventoryTitleSource := "bgb.1048.1.2.ownership-on-incorporation"
def valuationInventorySource := "bgb.1048.2.1.inventory-received-at-valuation"
def expenditureSource := "bgb.1049.1.1.voluntary-expense-reimbursement"
def removableSource := "bgb.1049.2.1.remove-own-installation"
def wearSource := "bgb.1050.1.ordinary-wear"
def concernSource := "bgb.1051.1.security-for-substantial-risk"
def substituteSource := "bgb.1052.1.1.administration-instead-of-security"
def courtPeriodSource := "bgb.1052.1.2.court-period-and-timely-security"
def timelySecuritySource := "bgb.1052.1.2.timely-security-bars-order"
def oversightSource := "bgb.1052.2.1.court-supervision"
def ownerAdministratorSource := "bgb.1052.2.2.owner-eligible-as-administrator"
def liftSource := "bgb.1052.3.1.lift-after-late-security"
def injunctionSource := "bgb.1053.1.injunction-after-warning"
def misconductAdministrationSource := "bgb.1054.1.administration-for-continuing-violation"
def returnSource := "bgb.1055.1.1.return-after-termination"
def farmSource := "bgb.1055.2.1.agricultural-land-return-rules"
def estateSource := "bgb.1055.2.1.agricultural-estate-additional-rule"
def leaseContinuesSource := "bgb.1056.1.1.corresponding-lease-continuation"
def noticeSource := "bgb.1056.2.1.owner-statutory-notice"
def renunciationSource := "bgb.1056.2.2.defer-notice-after-renunciation"
def requestSource := "bgb.1056.3.1.tenant-demand-to-declare"
def requestDeadlineSource := "bgb.1056.3.2.notice-before-deadline"
def ownerLimitSource := "bgb.1057.1.six-month-owner-claim"
def holderLimitSource := "bgb.1057.1.six-month-holder-claims"
def referenceLimitSource := "bgb.1057.2.corresponding-section-548"
def deemedOwnerSource := "bgb.1058.1.deemed-owner-between-parties"
def knowledgeExceptionSource := "bgb.1058.1.known-non-owner-exception"

inductive EndCause where
  | renunciation | deathOrDissolution | elapsedTerm | other | unknown | disputed
  deriving Repr

inductive EndHistory where
  | ended (cause : EndCause) (atTime : Moment) (legallyEffective : Evidence)
  | ongoing | unknown | disputed
  deriving Repr

def EndHistory.event : EndHistory → Observation
  | .ended _ t _ => .occurred t
  | .ongoing => .absent
  | .unknown => .unknown
  | .disputed => .disputed

structure Scope where
  id : String
  thing : Possession.Thing
  holder : String
  owner : String
  asOf : Moment
  established : Observation := .unknown
  rightEstablished : Evidence := .unknown
  actualOwner : Evidence := .unknown
  applicable : Evidence := .unknown
  ends : EndHistory := .unknown
  deriving Repr

private def fact (label : String) (status : Evidence) (refs : List String) : Guard :=
  .fact label status refs

private def ordered (earlier later : Observation) (strict : Bool) (refs : List String) : Guard :=
  let label := if strict then "Vorgang geht dem Bezugsvorgang voraus" else "Vorgang lag spätestens beim Bezugsvorgang vor"
  match earlier, later with
  | .occurred a, .occurred b =>
    if strict && a.noLaterThan b && b.noLaterThan a then fact label .unknown refs
    else .check label (a.noLaterThan b)
  | .absent, _ | _, .absent => fact label .no refs
  | .disputed, _ | _, .disputed => fact label .disputed refs
  | _, _ => fact label .unknown refs

private def Scope.identity (s : Scope) (refs : List String) : Guard := .all [s.thing.identified,
  .check "Nießbrauch, Nießbraucher und Gegenpartei sind konkret bezeichnet"
    (!s.id.isEmpty && !s.holder.isEmpty && !s.owner.isEmpty && s.owner != s.holder),
  fact "Sachlicher und zeitlicher Geltungsbereich ist im konkreten Verhältnis festgestellt" s.applicable refs]

private def Scope.ownerRole (s : Scope) (refs : List String) : Guard :=
  fact s!"{s.owner} ist für diese Rechtsfrage Eigentümer der Sache" s.actualOwner refs

private def Scope.origin (s : Scope) (moment : Moment) (refs : List String) : Guard := .all [s.identity refs,
  s.established.seen moment "Rechtswirksame Bestellung oder sonstiger Beginn des Nießbrauchs" refs,
  fact "Nießbrauch an dieser Sache und zugunsten dieses Berechtigten ist rechtlich festgestellt" s.rightEstablished refs]

def Scope.endedBy (s : Scope) (moment : Moment) (refs : List String) : Guard := .all [
  s.origin moment refs, s.ends.event.seen moment "Beendigung des konkreten Nießbrauchs" refs,
  ordered s.established s.ends.event false refs,
  fact "Beendigungsereignis bewirkt rechtlich das Erlöschen dieses Nießbrauchs" (match s.ends with
    | .ended _ _ status => status | .ongoing => .no | .unknown => .unknown | .disputed => .disputed) refs]

private def Scope.activeAt (s : Scope) (event : Observation) (refs : List String) : Guard :=
  match event with
  | .occurred time => .all [event.seen s.asOf "Für den Nießbrauch maßgeblicher Vorgang" refs,
      s.origin time refs, .deny (s.endedBy time refs)]
  | _ => event.seen s.asOf "Für den Nießbrauch maßgeblicher Vorgang" refs

private def branch (s : Scope) (id : String) (refs : List String) (result : String) (guard : Guard)
    (event : Observation := .unknown) (subject : String := s.thing.id) : Branch String :=
  ⟨id, refs, subject, result, guard, event.when?.bind Moment.tick?⟩

inductive Risk where
  | fire | otherAccident | outside | unknown | disputed
  deriving Repr

def Risk.covers : Risk → Evidence
  | .fire | .otherAccident => .yes | .outside => .no | .unknown => .unknown | .disputed => .disputed

structure InsuranceAssessment where
  policyItem : String
  risk : Risk
  evaluatedAt : Observation := .unknown
  ordinarilyPrudent : Evidence := .unknown
  alreadyCovered : Evidence := .unknown
  premiumForCoveredPeriod : Evidence := .unknown
  deriving Repr

def insuranceRules (s : Scope) (a : InsuranceAssessment) : List (Branch String) :=
  let refs := [insureSource]
  let core := Guard.all [s.activeAt a.evaluatedAt refs, s.ownerRole refs,
    .check "Versicherter oder zu versichernder Gegenstand ist genau diese Sache" (a.policyItem == s.thing.id),
    fact "Für diese Prüfung maßgeblich sind Brandschaden oder sonstige Unfälle" a.risk.covers refs,
    fact "Die Deckung dieses Risikos entspricht ordnungsmäßiger Wirtschaft" a.ordinarilyPrudent refs]
  let covered := fact "Für diese Sache und dieses Risiko besteht bereits Versicherungsschutz" a.alreadyCovered [premiumsSource]
  [branch s "1045-holder-must-insure" refs
      s!"{s.holder} hat die Sache für die Dauer des Nießbrauchs auf eigene Kosten gegen das erfasste Risiko zu versichern."
      (.all [core, .deny covered]) a.evaluatedAt,
   branch s "1045-new-policy-owner-claim" [ownerCreditorSource]
      s!"Die erforderliche Versicherung ist so zu nehmen, dass {s.owner} der Anspruch gegen den Versicherer zusteht."
      (.all [core, .deny covered]) a.evaluatedAt,
   branch s "1045-existing-premiums" [premiumsSource]
      s!"{s.holder} trägt die bezeichneten Zahlungen der bestehenden Deckung für seine Nießbrauchszeit."
      (.all [core, covered, fact "Die Zahlung ist für diese Deckung während des Nießbrauchs zu leisten"
        a.premiumForCoveredPeriod [premiumsSource]]) a.evaluatedAt]

structure InsuranceClaim where
  id : String
  insuredItem : String
  creditor : String
  insurer : String
  establishedAt : Observation := .unknown
  existingAndDueToPolicy : Evidence := .unknown
  insuredDamage : Observation := .unknown
  coveredDamage : Evidence := .unknown
  prudentUseForRestorationOrReplacement : Evidence := .unknown
  requester : String := ""
  deriving Repr

def insuranceClaimRules (s : Scope) (f : InsuranceClaim) : List (Branch String) :=
  let refs := [policyUsufructSource]
  let funds := [restorationFundsSource]
  let claim := Guard.all [s.activeAt f.establishedAt refs, s.ownerRole refs,
    .check "Versicherungsforderung, Versicherer und Gläubiger sind genau zugeordnet"
      (!f.id.isEmpty && !f.insurer.isEmpty && f.insuredItem == s.thing.id && f.creditor == s.owner),
    fact "Es besteht die konkret bezeichnete Forderung des Eigentümers gegen den Versicherer"
      f.existingAndDueToPolicy refs]
  let damage := Guard.all [claim, s.activeAt f.insuredDamage funds,
    ordered f.insuredDamage f.establishedAt false funds,
    fact "Eingetretener Schaden ist der konkreten Versicherungsdeckung zugeordnet" f.coveredDamage funds,
    fact "Wiederherstellung oder Ersatzbeschaffung entspricht im geprüften Umfang ordnungsmäßiger Wirtschaft"
      f.prudentUseForRestorationOrReplacement funds]
  [branch s "1046-right-in-insurance-claim" refs
      s!"{s.holder} hat Nießbrauch an {f.id} nach den für eine auf Zinsen ausstehende Forderung maßgeblichen Vorschriften."
      claim f.establishedAt f.id,
   branch s "1046-parties-may-demand-use-of-funds" funds
      s!"{f.requester} kann zweckgebundene Verwendung der Versicherungssumme für Wiederherstellung oder Ersatzbeschaffung im erforderlichen Umfang verlangen."
      (.all [damage, .check "Antragsteller ist Eigentümer oder Nießbraucher"
        (f.requester == s.owner || f.requester == s.holder)]) f.insuredDamage f.id,
   branch s "1046-owner-may-arrange-work" [restorationManagementSource]
      s!"{s.owner} kann die Verwendung selbst besorgen oder {s.holder} überlassen."
      damage f.insuredDamage f.id]

inductive BurdenKind where
  | public (extraordinary principalValue : Evidence)
  | mortgageInterest | landChargeInterest | annuityService | otherPrivate
  | outside | unknown | disputed
  deriving Repr

structure Burden where
  id : String
  chargedThing : String
  kind : BurdenKind
  chargeAt : Observation := .unknown
  burdenRestsOnThing : Evidence := .unknown
  alreadyAtAppointment : Evidence := .unknown
  deriving Repr

def burdenRules (s : Scope) (f : Burden) : List (Branch String) :=
  let refs := [publicBurdensSource, privateBurdensSource]
  let base := Guard.all [s.activeAt f.chargeAt refs, s.ownerRole refs,
    .check "Die bezeichnete Last ist derselben Sache zugeordnet" (!f.id.isEmpty && f.chargedThing == s.thing.id),
    fact "Rechtlich auf dieser Sache ruhende Last im bezeichneten Zeitraum" f.burdenRestsOnThing refs]
  let (isPublic, exception, privateKind) := match f.kind with
    | .public extraordinary principalValue => (Guard.top, Guard.all [
        fact "Öffentliche Last ist außerordentlich" extraordinary [publicBurdensSource],
        fact "Öffentliche Last ist auf den Stammwert der Sache gelegt" principalValue [publicBurdensSource]], Guard.bottom)
    | .mortgageInterest | .landChargeInterest | .annuityService | .otherPrivate => (Guard.bottom, Guard.bottom, Guard.top)
    | .outside => (Guard.bottom, Guard.bottom, Guard.bottom)
    | .unknown => (fact "Öffentlich-rechtliche Last" .unknown refs, Guard.bottom, fact "Privatrechtliche Last" .unknown refs)
    | .disputed => (fact "Öffentlich-rechtliche Last" .disputed refs, Guard.bottom, fact "Privatrechtliche Last" .disputed refs)
  [branch s "1047-holder-bears-public-charge" [publicBurdensSource]
      s!"{s.holder} trägt diese öffentliche Last für die Nießbrauchszeit im Verhältnis zu {s.owner}."
      (.all [base, isPublic, .deny exception]) f.chargeAt f.id,
   branch s "1047-extraordinary-principal-charge-exception" [publicBurdensSource]
      "Die außerordentliche, auf dem Stammwert liegende öffentliche Last fällt aus der gesetzlichen Tragungspflicht heraus."
      (.all [base, isPublic, exception]) f.chargeAt f.id,
   branch s "1047-holder-bears-prior-private-charge" [privateBurdensSource]
      s!"{s.holder} trägt diese bereits bei Bestellung ruhende Privatrechtslast für die geprüfte Zeit im Verhältnis zu {s.owner}."
      (.all [base, privateKind, fact "Die Privatrechtslast ruhte schon bei Bestellung auf der Sache"
        f.alreadyAtAppointment [privateBurdensSource]]) f.chargeAt f.id]

inductive InventoryExit where
  | ordinary | prudentRemoval | outside | unknown | disputed
  deriving Repr

structure Inventory where
  land : String
  id : String
  owner : String
  includedInUsufruct : Evidence := .unknown
  ownerIdentified : Evidence := .unknown
  deriving Repr

private def Inventory.guard (s : Scope) (i : Inventory) (refs : List String) : Guard := .all [
  s.thing.isKind .land dispositionSource,
  .check "Grundstück, Inventar und Inventareigentümer sind bezeichnet"
    (i.land == s.thing.id && !i.id.isEmpty && !i.owner.isEmpty),
  fact "Genau dieses Inventar ist mit dem Grundstück Gegenstand des Nießbrauchs" i.includedInUsufruct refs]

structure InventoryEvent where
  inventory : Inventory
  item : String
  atTime : Observation := .unknown
  currentItemInInventory : Evidence := .unknown
  dispositionWithinOrdinaryManagement : Evidence := .unknown
  exitReason : InventoryExit := .unknown
  replacementItem : String := ""
  acquiredByHolder : Observation := .unknown
  acquiredForThisInventory : Evidence := .unknown
  incorporated : Observation := .unknown
  actualIncorporation : Evidence := .unknown
  deriving Repr

def inventoryRules (s : Scope) (f : InventoryEvent) : List (Branch String) :=
  let refs := [dispositionSource]
  let base := Guard.all [f.inventory.guard s refs, s.activeAt f.atTime refs,
    .check "Einzelstück des bezeichneten Inventars ist identifiziert" !f.item.isEmpty,
    fact "Ausgangsstück gehört zum Inventar" f.currentItemInInventory refs]
  let ordinaryExit := match f.exitReason with
    | .ordinary | .prudentRemoval => .yes
    | .outside => .no
    | .unknown => .unknown
    | .disputed => .disputed
  let replacement := Guard.all [base, fact "Stück ging gewöhnlich ab oder scheidet nach ordnungsmäßiger Wirtschaft aus"
    ordinaryExit [replaceInventorySource]]
  let acquisition := [newInventoryTitleSource]
  [branch s "1048-dispose-individual-inventory" refs
      s!"{s.holder} darf im geprüften Rahmen über {f.item} verfügen."
      (.all [base, fact "Die konkrete Verfügung hält die Grenzen ordnungsmäßiger Wirtschaft ein"
        f.dispositionWithinOrdinaryManagement refs]) f.atTime f.item,
   branch s "1048-obtain-replacement" [replaceInventorySource]
      s!"{s.holder} hat Ersatz für {f.item} zu beschaffen." replacement f.atTime f.item,
   branch s "1048-inventory-owner-acquires-replacement" acquisition
      s!"{f.inventory.owner} erwirbt das Eigentum an {f.replacementItem} mit der Einverleibung in das Inventar."
      (.all [f.inventory.guard s acquisition, s.activeAt f.incorporated acquisition,
        .check "Das angeschaffte Stück ist konkret bezeichnet" !f.replacementItem.isEmpty,
        f.acquiredByHolder.seen s.asOf "Anschaffung des Ersatzstücks durch den Nießbraucher" acquisition,
        ordered f.acquiredByHolder f.incorporated false acquisition,
        fact "Die Anschaffung betrifft die Ergänzung genau dieses Inventars" f.acquiredForThisInventory acquisition,
        fact "Das angeschaffte Stück wurde diesem Inventar tatsächlich einverleibt" f.actualIncorporation acquisition,
        fact "Angegeben ist der tatsächliche Eigentümer des Inventars beim Einverleiben"
          f.inventory.ownerIdentified acquisition]) f.incorporated f.replacementItem]

structure ValuedInventory where
  inventory : Inventory
  received : Observation := .unknown
  assumedAtAppraisedValue : Evidence := .unknown
  returnAtAppraisedValueAgreed : Evidence := .unknown
  alignmentOfPartiesFor582a : Evidence := .unknown
  rejectedItem : String := ""
  newlyObtainedItemInReturnInventory : Evidence := .unknown
  redundantOrTooValuable : Evidence := .unknown
  refusal : Observation := .unknown
  ownerDeclinedPreciselyThisItem : Evidence := .unknown
  valueReceived : Option Nat := none
  valueToReturn : Option Nat := none
  pricesAtTermination : Evidence := .unknown
  deriving Repr

def valuedInventoryRules (s : Scope) (f : ValuedInventory) : List (Branch String) :=
  let refs := [valuationInventorySource]
  let arrangement := Guard.all [f.inventory.guard s refs, s.activeAt f.received refs,
    fact "Nießbraucher übernimmt dieses Inventar zum Schätzwert" f.assumedAtAppraisedValue refs,
    fact "Rückgewähr zum Schätzwert bei Beendigung des Nießbrauchs ist verbindlich vereinbart"
      f.returnAtAppraisedValueAgreed refs]
  let adapted := Guard.all [arrangement, fact "Beteiligte sind für die entsprechende Anwendung von § 582a rechtlich zugeordnet"
    f.alignmentOfPartiesFor582a refs]
  let after := Guard.all [adapted, s.endedBy s.asOf refs]
  let eligibleRejection := Guard.all [after, .check "Inventarstück ist identifiziert" !f.rejectedItem.isEmpty,
    fact "Stück gehört zu den vom Nießbraucher angeschafften Stücken des zurückzugewährenden Inventars"
      f.newlyObtainedItemInReturnInventory refs,
    fact "Stück ist für dieses Grundstück bei ordnungsmäßiger Wirtschaft überflüssig oder zu wertvoll"
      f.redundantOrTooValuable refs]
  let value := match f.valueReceived, f.valueToReturn with
    | some received, some returned => .check "Die maßgeblichen Gesamtwerte weisen einen Unterschied auf" (received != returned)
    | _, _ => fact "Gesamtschätzwerte liegen vergleichbar vor" .unknown refs
  let difference := match f.valueReceived, f.valueToReturn with
    | some received, some returned => s!"Der nach Endpreisen festgestellte Wertunterschied von {max received returned - min received returned} Cent ist in Geld auszugleichen."
    | _, _ => "Ein Geldbetrag kann nach Feststellung beider Gesamtschätzwerte bestimmt werden."
  [branch s "1048-582a-applies" refs "Für die so vereinbarte Schätzwertübernahme gilt § 582a entsprechend."
      arrangement f.received f.inventory.id,
   branch s "1048-582a-fortuitous-risk" refs
      s!"{s.holder} trägt während der Schätzwertübernahme die Gefahr zufälligen Untergangs und zufälliger Verschlechterung des Inventars."
      adapted f.received f.inventory.id,
   branch s "1048-582a-ordinary-maintenance" refs
      s!"{s.holder} muss das Inventar nach den Regeln ordnungsmäßiger Wirtschaft erhalten und laufend ersetzen."
      adapted f.received f.inventory.id,
   branch s "1048-582a-return-inventory" refs
      "Das vorhandene Inventar ist nach Beendigung im festgestellten Schätzwertverhältnis zurückzugewähren."
      after s.ends.event f.inventory.id,
   branch s "1048-582a-rejection-permitted" refs
      "Die Übernahme des konkret bezeichneten Inventarstücks darf im geprüften Umfang abgelehnt werden."
      eligibleRejection s.ends.event f.rejectedItem,
   branch s "1048-582a-ownership-on-rejection" refs
      s!"Mit der festgestellten Ablehnung geht das Eigentum am Stück auf {s.holder} über."
      (.all [eligibleRejection, f.refusal.seen s.asOf "Ablehnung der Übernahme dieses Stücks" refs,
        ordered s.ends.event f.refusal false refs,
        fact "Die Ablehnung wurde tatsächlich durch die für § 582a zugeordnete Gegenpartei erklärt"
          f.ownerDeclinedPreciselyThisItem refs]) f.refusal f.rejectedItem,
   branch s "1048-582a-equalize-value" refs difference
      (.all [after, value, fact "Den Gesamtschätzwerten liegen die Preise im Zeitpunkt der Beendigung zugrunde"
        f.pricesAtTermination refs]) s.ends.event f.inventory.id]

structure Expense where
  id : String
  onThing : String
  byHolder : String
  incurred : Observation := .unknown
  qualifiesAsExpenseOnThing : Evidence := .unknown
  underSeparateDuty : Evidence := .unknown
  goaAppliesForReimbursement : Evidence := .unknown
  recoverableAmountCent : Option Nat := none
  deriving Repr

def expenseRules (s : Scope) (e : Expense) : List (Branch String) :=
  let refs := [expenditureSource]
  let voluntary := Guard.all [s.activeAt e.incurred refs, s.ownerRole refs,
    .check "Verwendung betrifft dieselbe Sache und denselben Nießbraucher"
      (!e.id.isEmpty && e.onThing == s.thing.id && e.byHolder == s.holder),
    fact "Eigenständig zugeordnete Verwendung an der Sache ist tatsächlich erbracht" e.qualifiesAsExpenseOnThing refs,
    .deny (fact "Für genau diese Verwendung bestand eine Pflicht" e.underSeparateDuty refs)]
  let compensation := match e.recoverableAmountCent with
    | some amount => s!"Ersatz nach den zugeordneten GoA-Regeln in Höhe von {amount} Cent ist festgestellt."
    | none => "Der Ersatz nach den Regeln der Geschäftsführung ohne Auftrag ist dem Grunde nach festgestellt."
  [branch s "1049-relevant-expense-goa" refs
      "Die Ersatzpflicht für die konkret zugeordnete freiwillige Verwendung bestimmt sich nach den Regeln der Geschäftsführung ohne Auftrag."
      voluntary e.incurred e.id,
   branch s "1049-goa-compensation" refs compensation
      (.all [voluntary, fact "Voraussetzungen eines konkreten Ersatzanspruchs nach den einschlägigen GoA-Regeln sind festgestellt"
        e.goaAppliesForReimbursement refs]) e.incurred e.id]

structure Installation where
  id : String
  principal : String
  installed : Observation := .unknown
  byHolder : Evidence := .unknown
  qualifiesAsInstallation : Evidence := .unknown
  removalOccurred : Observation := .unknown
  removalLawfulUnderThisRight : Evidence := .unknown
  principalMustBeReturned : Evidence := .unknown
  principalIsWithOwner : Evidence := .unknown
  removalRisksDamage : Evidence := .unknown
  appropriateSecurityProvided : Evidence := .unknown
  deriving Repr

def removalRules (s : Scope) (i : Installation) : List (Branch String) :=
  let refs := [removableSource]
  let right := Guard.all [s.activeAt i.installed refs,
    .check "Eigene Einrichtung und zugeordnete Hauptsache sind bezeichnet und verschieden"
      (!i.id.isEmpty && i.id != s.thing.id && i.principal == s.thing.id),
    fact "Nießbraucher hat diese Einrichtung an der Sache angebracht" i.byHolder refs,
    fact "Gegenstand ist rechtlich als Einrichtung eingeordnet" i.qualifiesAsInstallation refs]
  let returnable := Guard.all [right, s.ownerRole refs, fact "Hauptsache ist an genau diesen Eigentümer herauszugeben"
      i.principalMustBeReturned refs]
  let ownerHolds := fact "Eigentümer hat Besitz an der Hauptsache erlangt" i.principalIsWithOwner refs
  let damage := fact "Die Wegnahme kann den erfassten Schaden verursachen" i.removalRisksDamage refs
  let security := fact "Ausreichende Sicherheit für diesen Schaden ist tatsächlich geleistet"
    i.appropriateSecurityProvided refs
  [branch s "1049-can-remove-own-installation" refs s!"{s.holder} ist zur Wegnahme der eigenen Einrichtung berechtigt."
      right i.installed i.id,
   branch s "1049-258-restore-after-removal" refs
      "Bei geprüfter rechtmäßiger Wegnahme einer Einrichtung an der herauszugebenden Sache ist der frühere Zustand auf eigene Kosten wiederherzustellen."
      (.all [returnable, i.removalOccurred.seen s.asOf "Tatsächliche Wegnahme genau dieser Einrichtung" refs,
        ordered i.installed i.removalOccurred true refs,
        fact "Rechtmäßige Ausübung genau des Wegnahmerechts in der konkreten Situation" i.removalLawfulUnderThisRight refs]) i.removalOccurred,
   branch s "1049-258-permit-removal" refs "Der Eigentümer im Besitz muss die Wegnahme unter den geprüften Voraussetzungen gestatten."
      (.all [returnable, ownerHolds, .any [.deny damage, security]]) (subject := i.id),
   branch s "1049-258-withhold-until-security" refs "Der Eigentümer im Besitz darf die Gestattung bis zur erforderlichen Sicherheitsleistung verweigern."
      (.all [returnable, ownerHolds, damage, .deny security]) (subject := i.id)]

structure Wear where
  thing : String
  causedAt : Observation := .unknown
  changedOrDeteriorated : Evidence := .unknown
  resultOfOrderlyExercise : Evidence := .unknown
  deriving Repr

def ordinaryWearRule (s : Scope) (w : Wear) : Branch String :=
  let refs := [wearSource]
  branch s "1050-no-responsibility-for-ordinary-wear" refs
    "Der Nießbraucher hat diese durch ordnungsmäßige Ausübung verursachte Veränderung oder Verschlechterung nicht zu vertreten."
    (.all [s.activeAt w.causedAt refs,
      .check "Veränderung betrifft die konkrete Nießbrauchssache" (w.thing == s.thing.id),
      fact "Die Sache ist tatsächlich verändert oder verschlechtert" w.changedOrDeteriorated refs,
      fact "Ursache ist die ordnungsmäßige Ausübung gerade dieses Nießbrauchs" w.resultOfOrderlyExercise refs]) w.causedAt

structure SecurityRef where
  id : String
  right : String
  item : String
  holder : String
  owner : String
  deriving BEq, Repr

private def SecurityRef.guard (s : Scope) (r : SecurityRef) : Guard :=
  .check "Sicherheit betrifft den bezeichneten Nießbrauch, die Sache und seine Beteiligten"
    (!r.id.isEmpty && r.right == s.id && r.item == s.thing.id && r.holder == s.holder && r.owner == s.owner)

structure Concern where
  security : SecurityRef
  conduct : String
  atTime : Observation := .unknown
  attributableToHolder : Evidence := .unknown
  concernOfSeriousOwnerRightsViolation : Evidence := .unknown
  deriving Repr

def securityRightRule (s : Scope) (c : Concern) : Branch String :=
  let refs := [concernSource]
  branch s "1051-owner-may-demand-security" refs s!"{s.owner} kann die zugeordnete Sicherheitsleistung verlangen."
    (.all [s.activeAt c.atTime refs, s.ownerRole refs, c.security.guard s,
      .check "Das Verhalten des Nießbrauchers ist individuell bezeichnet" !c.conduct.isEmpty,
      fact "Das Verhalten ist dem Nießbraucher zuzurechnen" c.attributableToHolder refs,
      fact "Sein Verhalten begründet die Besorgnis einer erheblichen Verletzung der Eigentümerrechte"
        c.concernOfSeriousOwnerRightsViolation refs]) c.atTime c.security.id

structure SecurityPayment where
  security : SecurityRef
  furnished : Observation := .unknown
  lawfulAndSufficient : Evidence := .unknown
  deriving Repr

private def SecurityPayment.qualified (s : Scope) (p : SecurityPayment) (requirement : SecurityRef)
    (refs : List String) : Guard := .all [p.security.guard s,
  .check "Leistung betrifft genau die titulierte Sicherheit" (p.security == requirement),
  p.furnished.seen s.asOf "Sicherheitsleistung ist tatsächlich bewirkt" refs,
  fact "Geprüfte Sicherheit ist rechtlich wirksam und ausreichend" p.lawfulAndSufficient refs]

structure SecurityProceeding where
  required : SecurityRef
  judgmentFinalAt : Observation := .unknown
  judgmentOrdersThisSecurity : Evidence := .unknown
  askedForCourtDeadline : Observation := .unknown
  ownerRequestedForThisSecurity : Evidence := .unknown
  courtSetDeadline : Observation := .unknown
  courtPeriodValidForThisSecurity : Evidence := .unknown
  firstTooLate : Deadline := .unknown
  payment : SecurityPayment
  deriving Repr

def securityAdministrationRules (s : Scope) (p : SecurityProceeding) : List (Branch String) :=
  let refs := [substituteSource]
  let procedure := [courtPeriodSource]
  let claim := Guard.all [s.activeAt p.judgmentFinalAt refs, s.ownerRole refs, p.required.guard s,
    p.judgmentFinalAt.seen s.asOf "Rechtskraft der gerichtlichen Sicherheitsverurteilung" refs,
    fact "Das Urteil verurteilt diesen Nießbraucher genau zu dieser Sicherheitsleistung"
      p.judgmentOrdersThisSecurity refs]
  let window := Guard.all [claim,
    p.askedForCourtDeadline.seen s.asOf "Antrag des Eigentümers auf gerichtliche Bestimmung der Leistungsfrist" procedure,
    fact "Antrag des Eigentümers bezieht sich auf genau die bezeichnete Sicherheit"
      p.ownerRequestedForThisSecurity procedure,
    p.courtSetDeadline.seen s.asOf "Gerichtliche Bestimmung der maßgeblichen Leistungsfrist" procedure,
    fact "Gerichtliche Frist ist gegenüber dem Nießbraucher für diese Sicherheit wirksam bestimmt"
      p.courtPeriodValidForThisSecurity procedure,
    ordered p.askedForCourtDeadline p.courtSetDeadline false procedure,
    ordered p.courtSetDeadline p.firstTooLate.observation true procedure]
  let provided := p.payment.qualified s p.required procedure
  let timely := Guard.all [provided,
    p.firstTooLate.before p.payment.furnished s.asOf "Sicherheit wurde vor Ablauf der gerichtlichen Frist geleistet" [timelySecuritySource]]
  let eligibleAt : Observation := match p.judgmentFinalAt, p.firstTooLate.observation with
    | .occurred judgment, .occurred afterPeriod =>
      .occurred (if judgment.noLaterThan afterPeriod then afterPeriod else judgment)
    | .disputed, _ | _, .disputed => .disputed
    | .absent, _ | _, .absent => .absent
    | _, _ => .unknown
  let providedByEligibility := match eligibleAt.when? with
    | some moment => .all [p.payment.qualified { s with asOf := moment } p.required procedure,
        ordered p.payment.furnished eligibleAt true procedure]
    | none => eligibleAt.seen s.asOf "Zeitpunkt, in dem Fristablauf und Rechtskraft zusammentreffen" procedure
  [branch s "1052-owner-may-demand-administration" refs
      s!"{s.owner} kann statt der Sicherheit gerichtlich bestellte Verwaltung für Rechnung von {s.holder} verlangen."
      (.all [claim, s.activeAt (.occurred s.asOf) refs, .deny provided]) p.judgmentFinalAt p.required.id,
   branch s "1052-administration-permitted-after-period" procedure
      "Nach Rechtskraft und Ablauf der gerichtlichen Leistungsfrist waren die geprüften zeitlichen Voraussetzungen der Anordnung erfüllt."
      (.all [window, s.activeAt eligibleAt procedure, .deny providedByEligibility]) eligibleAt p.required.id,
   branch s "1052-timely-security-blocks-order" [timelySecuritySource]
      "Rechtzeitige ausreichende Leistung der bezeichneten Sicherheit schließt die Anordnung der Verwaltung nach diesem Weg aus."
      (.all [window, timely]) p.payment.furnished p.required.id]

structure Conduct where
  id : String
  affectedThing : String
  claimantOwner : String
  actorHolder : String
  firstAct : Observation := .unknown
  atFirstUnauthorizedUse : Evidence := .unknown
  atFirstSeriouslyViolatesOwnerRights : Evidence := .unknown
  warningReceived : Observation := .unknown
  warningByOwnerForThisConduct : Evidence := .unknown
  continuation : Observation := .unknown
  sameConductContinued : Evidence := .unknown
  deriving Repr

def conductRules (s : Scope) (c : Conduct) : List (Branch String) :=
  let refs := [injunctionSource, misconductAdministrationSource]
  let base := Guard.all [s.ownerRole refs,
    .check "Verhalten, Sache, abmahnender Eigentümer und Nießbraucher gehören zu demselben Verhältnis"
      (!c.id.isEmpty && c.affectedThing == s.thing.id && c.claimantOwner == s.owner && c.actorHolder == s.holder),
    s.activeAt c.firstAct refs, s.activeAt c.continuation refs,
    c.warningReceived.seen s.asOf "Zugang der einschlägigen Abmahnung" refs,
    ordered c.firstAct c.warningReceived false refs, ordered c.warningReceived c.continuation true refs,
    fact "Abmahnung des Eigentümers betrifft genau dieses Verhalten und ist rechtlich zugeordnet"
      c.warningByOwnerForThisConduct refs,
    fact "Nießbraucher setzt dasselbe tatbestandsmäßige Verhalten ungeachtet dieser Abmahnung fort"
      c.sameConductContinued refs]
  [branch s "1053-owner-injunction-after-warning" [injunctionSource]
      s!"{s.owner} kann wegen des nach Abmahnung fortgesetzten unbefugten Gebrauchs auf Unterlassung klagen."
      (.all [base, fact "Die geprüfte Nutzung ist unbefugter Gebrauch"
        c.atFirstUnauthorizedUse [injunctionSource]]) c.continuation c.id,
   branch s "1054-owner-may-demand-administration" [misconductAdministrationSource]
      s!"{s.owner} kann wegen der fortgesetzten erheblichen Rechtsverletzung die Anordnung gerichtlicher Verwaltung verlangen."
      (.all [base, fact "Die geprüfte Handlung verletzt Rechte des Eigentümers in erheblichem Maße"
        c.atFirstSeriouslyViolatesOwnerRights [misconductAdministrationSource]]) c.continuation c.id]

inductive AdministrationCause where
  | failureToSecure (requirement : SecurityRef)
  | continuingViolation (conductId : String)
  | unknown | disputed
  deriving Repr

structure Appointment where
  id : String
  right : String
  administrator : String
  cause : AdministrationCause
  orderedAt : Observation := .unknown
  courtOrderEffective : Evidence := .unknown
  securityPaid : Option SecurityPayment := none
  deriving Repr

def appointmentRules (s : Scope) (a : Appointment) : List (Branch String) :=
  let refs := [oversightSource]
  let base := Guard.all [s.activeAt a.orderedAt refs, s.ownerRole refs,
    .check "Gerichtliche Verwaltung und bestellte Person sind bezeichnet und betreffen diesen Nießbrauch"
      (!a.id.isEmpty && !a.administrator.isEmpty && a.right == s.id),
    fact "Die gerichtliche Anordnung und Bestellung zum Verwalter sind tatsächlich und wirksam erfolgt"
      a.courtOrderEffective refs]
  let failure := match a.cause, a.securityPaid with
    | .failureToSecure required, some paid => Guard.all [required.guard s, paid.qualified s required [liftSource],
        ordered a.orderedAt paid.furnished true [liftSource]]
    | .failureToSecure _, none => fact "Ausreichende nachträgliche Sicherheit im angeordneten Verfahren" .unknown [liftSource]
    | .continuingViolation _, _ => .bottom
    | .unknown, _ => fact "Anordnungsgrund der konkreten Verwaltung" .unknown [liftSource]
    | .disputed, _ => fact "Anordnungsgrund der konkreten Verwaltung" .disputed [liftSource]
  [branch s "1052-court-supervises-appointed-administrator" refs
      s!"{a.administrator} steht unter gerichtlicher Aufsicht wie bei der Zwangsverwaltung eines Grundstücks."
      base a.orderedAt a.id,
   branch s "1052-owner-eligible-as-administrator" [ownerAdministratorSource]
      s!"Auch {s.owner} ist als Verwalter bestellbar. Die Person des tatsächlich bestellten Verwalters folgt der konkreten Anordnung."
      base a.orderedAt a.id,
   branch s "1052-lift-on-late-security" [liftSource]
      "Die wegen fehlender Sicherheit angeordnete Verwaltung ist wegen der belegten nachträglichen Leistung aufzuheben."
      (.all [base, failure]) (match a.securityPaid with | some paid => paid.furnished | none => .unknown) a.id]

inductive ReturnCategory where
  | ordinary | farmland | agriculturalEstate | unknown | disputed
  deriving Repr

structure ReturnFacts where
  category : ReturnCategory
  returned : Observation := .unknown
  returnOfRightThingToOwner : Evidence := .unknown
  ordinaryFarmingCondition : Evidence := .unknown
  deriving Repr

def returnRules (s : Scope) (f : ReturnFacts) : List (Branch String) :=
  let refs := [returnSource]
  let base := Guard.all [s.endedBy s.asOf refs, s.ownerRole refs]
  let farmland := match f.category with
    | .farmland | .agriculturalEstate => .yes | .ordinary => .no | .unknown => .unknown | .disputed => .disputed
  let estate := match f.category with
    | .agriculturalEstate => .yes | .farmland | .ordinary => .no | .unknown => .unknown | .disputed => .disputed
  let special := Guard.all [base, fact "Gegenstand ist ein landwirtschaftliches Grundstück oder Landgut" farmland [farmSource],
    s.thing.isKind .land farmSource]
  let delivered := Guard.all [base, f.returned.seen s.asOf "Rückgabe der Nießbrauchssache an den Eigentümer" refs,
    ordered s.ends.event f.returned false refs,
    fact "Zurückgegeben wurde genau diese Sache an den hierzu bezeichneten Eigentümer"
      f.returnOfRightThingToOwner refs]
  [branch s "1055-holder-must-return" refs s!"{s.holder} hat die Sache nach Beendigung des Nießbrauchs an {s.owner} zurückzugeben."
      base s.ends.event,
   branch s "1055-return-performed" refs "Die Rückgabe der konkret bezeichneten Sache an den Eigentümer ist belegt."
      delivered f.returned,
   branch s "1055-farm-return-condition-and-fruit-rules" [farmSource]
      "§ 596 Absatz 1 und § 596a gelten entsprechend für Rückgabezustand und Ersatz bei vorzeitigem Ende."
      special s.ends.event,
   branch s "1055-farm-delivery-meets-condition" [farmSource]
      "Die tatsächlich zurückgegebene Sache entspricht dem bei ordnungsmäßig fortgesetzter Bewirtschaftung erforderlichen Zustand."
      (.all [special, delivered, fact "Rückgabezustand entspricht ordnungsmäßiger Bewirtschaftung bis zur Rückgabe"
        f.ordinaryFarmingCondition [farmSource]]) f.returned,
   branch s "1055-additional-estate-supplies-rules" [estateSource]
      "Beim Landgut sind auch die Rücklassungs- und Ersatzregeln des § 596b entsprechend anzuwenden."
      (.all [special, fact "Gegenstand des Nießbrauchs ist ein Landgut" estate [estateSource]]) s.ends.event]

inductive LeaseKind where
  | tenancy | agriculturalOrOtherLease | outside | unknown | disputed
  deriving Repr

structure Lease where
  id : String
  premises : String
  grantedBy : String
  tenant : String
  kind : LeaseKind
  madeAt : Observation := .unknown
  effectiveContract : Evidence := .unknown
  extendsBeyondUsufruct : Evidence := .unknown
  deriving Repr

private def Lease.scope (s : Scope) (l : Lease) : Guard :=
  let refs := [leaseContinuesSource]
  .all [s.endedBy s.asOf refs, s.ownerRole refs, s.thing.isKind .land leaseContinuesSource,
    s.activeAt l.madeAt refs,
    .check "Vertrag über genau das Grundstück wurde von diesem Nießbraucher mit dem bezeichneten Vertragspartner geschlossen"
      (!l.id.isEmpty && l.premises == s.thing.id && l.grantedBy == s.holder && !l.tenant.isEmpty && l.tenant != s.owner),
    fact "Es handelt sich um Miete oder Pacht" (match l.kind with
      | .tenancy | .agriculturalOrOtherLease => .yes | .outside => .no | .unknown => .unknown | .disputed => .disputed) refs,
    fact "Miet- oder Pachtvertrag besteht wirksam" l.effectiveContract refs,
    fact "Vertrag reicht über die wirkliche Nießbrauchsdauer hinaus" l.extendsBeyondUsufruct refs]

structure DeclarationRequest where
  lease : String
  recipient : String
  requester : String
  received : Observation := .unknown
  statesSuitableDeclarationRequest : Evidence := .unknown
  reasonableTimeAllowed : Evidence := .unknown
  firstTooLate : Deadline := .unknown
  deriving Repr

inductive RequestHistory where
  | request (notice : DeclarationRequest)
  | none | unknown | disputed
  deriving Repr

private def DeclarationRequest.valid (s : Scope) (l : Lease) (r : DeclarationRequest) (asOf : Moment) : Guard :=
  let refs := [requestSource]
  .all [.check "Auffordernder und Empfänger sind Vertragspartner und Eigentümer des bezeichneten Miet- oder Pachtverhältnisses"
      (r.lease == l.id && r.recipient == s.owner && r.requester == l.tenant),
    r.received.seen asOf "Zugang der Aufforderung zur Erklärung" refs,
    ordered s.ends.event r.received false refs,
    fact "Aufforderung richtet sich wirksam auf Erklärung über die Kündigungsabsicht"
      r.statesSuitableDeclarationRequest refs,
    fact "Die gesetzte Erklärungsfrist ist angemessen" r.reasonableTimeAllowed refs,
    ordered r.received r.firstTooLate.observation true [requestDeadlineSource]]

structure TenantNotice where
  lease : String
  byOwner : String
  toTenant : String
  received : Observation := .unknown
  legallyEffectiveDeclarationOtherwise : Evidence := .unknown
  compliesWithStatutoryNoticePeriod : Evidence := .unknown
  deriving Repr

structure LeaseExit where
  lease : Lease
  wouldExpireWithoutRenunciation : Observation := .unknown
  hypotheticalEndLegallyEstablished : Evidence := .unknown
  requests : RequestHistory := .unknown
  notice : TenantNotice
  deriving Repr

private def waived (s : Scope) : Guard :=
  fact "Nießbrauch ist durch rechtswirksamen Verzicht beendet" (match s.ends with
    | .ended cause _ _ => match cause with
      | .renunciation => .yes | .unknown => .unknown | .disputed => .disputed | _ => .no
    | .ongoing => .no | .unknown => .unknown | .disputed => .disputed) [renunciationSource]

private def LeaseExit.afterWait (s : Scope) (l : LeaseExit) (event : Observation) : Guard :=
  let refs := [renunciationSource]
  .any [.all [.deny (waived s), ordered s.ends.event event false refs],
    .all [waived s,
      fact "Maßgebliches Erlöschen ohne Verzicht ist im Gegenverlauf rechtlich bestimmt"
        l.hypotheticalEndLegallyEstablished refs,
      ordered s.ends.event l.wouldExpireWithoutRenunciation false refs,
      ordered l.wouldExpireWithoutRenunciation event false refs]]

private def LeaseExit.requestWindow (s : Scope) (l : LeaseExit) (event : Observation) (asOf : Moment) : Guard :=
  let refs := [requestDeadlineSource]
  match l.requests with
  | .none => fact "Es gab für die Prüfung keine wirksame Aufforderung mit Erklärungsfrist" .yes refs
  | .unknown => fact "Eine rechtlich wirksame Aufforderung und ihre Fristlage sind zu ermitteln" .unknown refs
  | .disputed => fact "Wirksame Aufforderung mit gesetzter Frist ist streitig" .disputed refs
  | .request r => .any [.deny (r.valid s l.lease asOf),
      .all [ordered r.received r.firstTooLate.observation true refs,
        r.firstTooLate.before event asOf "Kündigung geschah vor Ablauf der gesetzten Erklärungsfrist" refs]]

def leaseExitRules (s : Scope) (l : LeaseExit) : List (Branch String) :=
  let base := l.lease.scope s
  let now := Observation.occurred s.asOf
  let rights := [noticeSource]
  let request := match l.requests with
    | .request r => .all [base, r.valid s l.lease s.asOf]
    | .none => .bottom
    | .unknown => fact "Ob eine wirksame Aufforderung erklärt wurde, ist offen" .unknown [requestSource]
    | .disputed => fact "Aufforderung zur Erklärung ist streitig" .disputed [requestSource]
  let requestEvent := match l.requests with | .request r => r.received | _ => .unknown
  let actualNotice := Guard.all [base,
    .check "Zugegangene Kündigung betrifft diesen Eigentümer, Vertrag und Mieter oder Pächter"
      (l.notice.lease == l.lease.id && l.notice.byOwner == s.owner && l.notice.toTenant == l.lease.tenant),
    l.notice.received.seen s.asOf "Zugang der Kündigung des Eigentümers" rights,
    l.afterWait s l.notice.received,
    l.requestWindow s l.notice.received (l.notice.received.when?.getD s.asOf),
    fact "Kündigungserklärung erfüllt die sonstigen Voraussetzungen" l.notice.legallyEffectiveDeclarationOtherwise rights,
    fact "Gesetzliche Kündigungsfrist ist gewahrt" l.notice.compliesWithStatutoryNoticePeriod rights]
  [branch s "1056-corresponding-continuation-rules" [leaseContinuesSource]
      "Auf das überdauernde Miet- oder Pachtverhältnis sind die bezeichneten Vorschriften über Veräußerung entsprechend anzuwenden."
      base s.ends.event l.lease.id,
   branch s "1056-owner-has-special-notice-right" [noticeSource, requestDeadlineSource]
      s!"{s.owner} kann derzeit unter Beachtung der gesetzlichen Kündigungsfrist kündigen."
      (.all [base, l.afterWait s now, l.requestWindow s now s.asOf]) (subject := l.lease.id),
   branch s "1056-renunciation-defers-notice" [renunciationSource]
      "Der Verzicht verschiebt die früheste zulässige Ausübung des Kündigungsrechts bis zum Erlöschenszeitpunkt ohne Verzicht."
      (.all [base, waived s]) l.wouldExpireWithoutRenunciation l.lease.id,
   branch s "1056-tenant-may-require-decision" [requestSource]
      s!"{l.lease.tenant} kann den Eigentümer mit angemessener Frist zu einer Erklärung über sein Kündigungsrecht auffordern."
      base s.ends.event l.lease.id,
   branch s "1056-qualifying-request-controls-notice" [requestSource, requestDeadlineSource]
      "Die wirksame Aufforderung begrenzt die Ausübung der Kündigung auf den Zeitraum bis zum Ablauf der gesetzten Frist."
      (.all [base, request]) requestEvent l.lease.id,
   branch s "1056-notice-declared-in-time" rights
      "Die zugegangene Kündigung wahrt die geprüften zeitlichen und gegenständlichen Voraussetzungen."
      actualNotice l.notice.received l.lease.id]

inductive SpecialClaimKind where
  | ownerForChangeOrDeterioration | holderForExpenses | holderForConsentToRemove
  | other | unknown | disputed
  deriving BEq, Repr

structure ClaimRef where
  id : String
  right : String
  item : String
  creditor : String
  debtor : String
  deriving BEq, Repr

private def ClaimRef.guard (s : Scope) (f : ClaimRef) (ownerCreditor : Bool) : Guard :=
  .check "Anspruch ist derselben Sache, demselben Nießbrauch und der richtigen Rollenrichtung zugeordnet"
    (!f.id.isEmpty && f.right == s.id && f.item == s.thing.id &&
      (if ownerCreditor then f.creditor == s.owner && f.debtor == s.holder
        else f.creditor == s.holder && f.debtor == s.owner))

inductive SixMonthSetting where
  | noAdjustment (purpose : Deadlines.Purpose) (holidays : Deadlines.Holidays)
  | legallyAdjusted (boundary : Deadline) (forClaim : ClaimRef) (valid : Evidence)
  | unknown | disputed
  deriving Repr

structure ShortLimitation where
  claim : ClaimRef
  kind : SpecialClaimKind
  rightClaimRecognized : Evidence := .unknown
  ownerRecovered : Observation := .unknown
  legallyRelevantRecoveryByOwner : Evidence := .unknown
  recoveredThing : String := ""
  returnClaim : ClaimRef
  relatedReturnTimeBar : Observation := .unknown
  relevantReturnClaimTimeBarRecognized : Evidence := .unknown
  sixMonthSetting : SixMonthSetting := .unknown
  deriving Repr

def shortBoundary (f : ShortLimitation) (start : Observation) : Deadline × Guard :=
  let refs := [referenceLimitSource]
  match f.sixMonthSetting with
  | .unknown => (.unknown, fact "Fristmodifikationen für diesen Anspruch müssen rechtlich geklärt sein" .unknown refs)
  | .disputed => (.disputed, fact "Fristmodifikation für diesen Anspruch ist streitig" .disputed refs)
  | .legallyAdjusted boundary claim applies => (boundary, .all [
      .check "Fristmodifikation gehört zu genau demselben Anspruch" (claim == f.claim),
      fact "Fristmodifikation berücksichtigt einschlägige Hemmung, Ablaufhemmung und Neubeginn" applies refs,
      ordered start boundary.observation true refs])
  | .noAdjustment purpose holidays =>
    let bound := match start with
      | .occurred time => match (Deadlines.evaluate .statute (.period time.day .event (.months 6) purpose) holidays).firstAfter? with
        | some limit => Deadline.known limit
        | none => match purpose with | .disputed => .disputed | _ => .unknown
      | .disputed => .disputed
      | _ => .unknown
    (bound, fact "Auf diese Frist sind im geprüften Ausschnitt keine weiteren Anpassungen anzuwenden" .yes refs)

private def limitationRulesFor (s : Scope) (f : ShortLimitation) (isOwner : Bool) : List (Branch String) :=
  let annual := [referenceLimitSource]
  let refs := if isOwner then [ownerLimitSource] else [holderLimitSource]
  let branchKind := match f.kind with
    | .ownerForChangeOrDeterioration => if isOwner then .yes else .no
    | .holderForExpenses | .holderForConsentToRemove => if isOwner then .no else .yes
    | .other => .no | .unknown => .unknown | .disputed => .disputed
  let base := Guard.all [s.origin s.asOf refs, s.ownerRole refs,
    fact "Bezeichneter Anspruch ist vom sachlichen Anwendungsbereich der kurzen Verjährung erfasst" branchKind refs,
    f.claim.guard s isOwner,
    fact "Der konkret bezeichnete Anspruch ist dem Grunde nach gesondert festgestellt" f.rightClaimRecognized refs]
  let recovery := Guard.all [f.ownerRecovered.seen s.asOf "Rechtlich maßgeblicher Rückerhalt durch den Eigentümer" annual,
    .check "Rückerhalt betrifft diese Nießbrauchssache" (f.recoveredThing == s.thing.id),
    ordered s.established f.ownerRecovered false annual,
    fact "Der Vorgang ist als Rückerhalt durch genau diesen Eigentümer festgestellt" f.legallyRelevantRecoveryByOwner annual]
  let start := if isOwner then f.ownerRecovered else s.ends.event
  let startQualified := if isOwner then recovery else s.endedBy s.asOf annual
  let (boundary, checks) := shortBoundary f start
  let connected := Guard.all [base, .check "Gekoppelter Anspruch ist ein Ersatzanspruch des Eigentümers" isOwner,
    f.returnClaim.guard s true,
    .check "Rückgabe- und Ersatzanspruch sind eigenständig bezeichnet" (f.returnClaim.id != f.claim.id),
    f.relatedReturnTimeBar.seen s.asOf "Eintritt der Verjährung des Rückgabeanspruchs der Eigentümerseite" annual,
    ordered s.ends.event f.relatedReturnTimeBar false annual,
    s.endedBy (f.relatedReturnTimeBar.when?.getD s.asOf) annual,
    fact "Verjährung betrifft den rechtlich zugeordneten Rückgabeanspruch dieser Sache"
      f.relevantReturnClaimTimeBarRecognized annual]
  [branch s "1057-six-month-period" refs
      "Der bezeichnete Anspruch unterliegt der kurzen sechsmonatigen Verjährungsfrist."
      base (subject := f.claim.id),
   branch s "1057-period-start" annual
      (if isOwner then "Für den Eigentümerersatzanspruch beginnt die Frist mit dem rechtlichen Rückerhalt."
        else "Für den Anspruch des Nießbrauchers knüpft die Frist an die Beendigung des Nießbrauchs an.")
      (.all [base, startQualified]) start f.claim.id,
   branch s "1057-time-bar-by-six-month-period" (refs ++ annual)
      "Der Ablauf der maßgeblich berechneten Sechsmonatsfrist trägt die Verjährung dieses Anspruchs."
      (.all [base, startQualified, checks, boundary.elapsed s.asOf (refs ++ annual)]) boundary.observation f.claim.id,
   branch s "1057-time-bar-with-owner-return-claim" [ownerLimitSource, referenceLimitSource]
      "Mit der Verjährung des konkret zugeordneten Rückgabeanspruchs verjährt auch der Ersatzanspruch des Eigentümers."
      connected f.relatedReturnTimeBar f.claim.id]

def limitationRules (s : Scope) (f : ShortLimitation) : List (Branch String) :=
  match f.kind with
  | .ownerForChangeOrDeterioration => limitationRulesFor s f true
  | .holderForExpenses | .holderForConsentToRemove | .other => limitationRulesFor s f false
  | .unknown | .disputed => limitationRulesFor s f true ++ limitationRulesFor s f false

structure BestellerPosition where
  right : String
  item : String
  grantor : String
  questionAt : Observation := .unknown
  positionAsGrantorEstablished : Evidence := .unknown
  favorableInOwnerRelationship : Evidence := .unknown
  holderKnowsGrantorNotOwner : Evidence := .unknown
  deriving Repr

def grantorRules (s : Scope) (f : BestellerPosition) : List (Branch String) :=
  let refs := [deemedOwnerSource, knowledgeExceptionSource]
  let base := Guard.all [s.identity refs, f.questionAt.seen s.asOf "Zeitpunkt im Verhältnis zwischen Nießbraucher und Eigentümer" refs,
    .check "Besteller, Recht und konkrete Sache sind zugeordnet"
      (!f.grantor.isEmpty && f.right == s.id && f.item == s.thing.id),
    fact "Diese Person ist der rechtlich zugeordnete Besteller" f.positionAsGrantorEstablished refs,
    fact "Die Behandlung betrifft das Eigentümerverhältnis zugunsten des Nießbrauchers"
      f.favorableInOwnerRelationship refs]
  let knows := fact "Nießbraucher weiß positiv, dass der Besteller nicht Eigentümer ist" f.holderKnowsGrantorNotOwner refs
  [branch s "1058-grantor-treated-as-owner" [deemedOwnerSource]
      s!"In diesem Verhältnis gilt {f.grantor} zugunsten des Nießbrauchers als Eigentümer."
      (.all [base, .deny knows]) f.questionAt,
   branch s "1058-positive-knowledge-bars-deeming" [knowledgeExceptionSource]
      "Positive Kenntnis des Nießbrauchers von der fehlenden Eigentümerstellung schließt diese Behandlung aus."
      (.all [base, knows]) f.questionAt]

private def has (branches : List (Branch String)) (id : String) : Bool :=
  branches.any fun b => b.id == id && b.supported

private def openBy (branches : List (Branch String)) (id : String) : Bool :=
  branches.any fun b => b.id == id && !b.supported && !(Guard.deny b.guard).established

private def day (year : Std.Time.Year.Offset) (month : Std.Time.Month.Ordinal)
    (ordinal : Std.Time.Day.Ordinal) : Moment :=
  ⟨Std.Time.PlainDate.ofYearMonthDayClip year month ordinal, 0⟩

private def atDay (month : Std.Time.Month.Ordinal) (ordinal : Std.Time.Day.Ordinal) : Observation :=
  .occurred (day 2026 month ordinal)

private def farm : Scope :=
  ⟨"N-1", ⟨"Hof H", .land⟩, "Mara", "Nora", day 2026 9 10, atDay 1 1, .yes, .yes, .yes, .ongoing⟩
private def endedFarm : Scope := { farm with ends := .ended .elapsedTerm (day 2026 6 1) .yes }
private def waivedFarm : Scope := { farm with ends := .ended .renunciation (day 2026 6 1) .yes }

private def fireInsurance : InsuranceAssessment := ⟨farm.thing.id, .fire, atDay 2 3, .yes, .no, .no⟩
private def oldPolicy : InsuranceAssessment := { fireInsurance with
  alreadyCovered := .yes, premiumForCoveredPeriod := .yes }
private def insuredFire : InsuranceClaim :=
  ⟨"Police-Forderung F", farm.thing.id, farm.owner, "Versicherer V", atDay 3 2, .yes, atDay 3 2, .yes, .yes, farm.holder⟩

private def taxBurden : Burden := ⟨"Öffentliche Last L", farm.thing.id, .public .no .no, atDay 3 3, .yes, .unknown⟩
private def extraordinaryBurden : Burden := { taxBurden with kind := .public .yes .yes }
private def preExistingDebt : Burden := { taxBurden with
  id := "Grundschuldzinsen Z", kind := .landChargeInterest, alreadyAtAppointment := .yes }

private def inventory : Inventory := ⟨farm.thing.id, "Hofinventar I", "Inventar-Eigentümer Ivo", .yes, .yes⟩
private def ordinaryLoss : InventoryEvent := {
  inventory
  item := "Alte Pumpe"
  atTime := atDay 3 5
  currentItemInInventory := .yes
  dispositionWithinOrdinaryManagement := .yes
  exitReason := .ordinary
  replacementItem := "Pumpe P"
  acquiredByHolder := atDay 3 6
  acquiredForThisInventory := .yes
  incorporated := atDay 3 12
  actualIncorporation := .yes }
private def appraisal : ValuedInventory := {
  inventory := { inventory with owner := farm.owner }
  received := atDay 1 3
  assumedAtAppraisedValue := .yes
  returnAtAppraisedValueAgreed := .yes
  alignmentOfPartiesFor582a := .yes
  rejectedItem := "Überschüssige Zugmaschine"
  newlyObtainedItemInReturnInventory := .yes
  redundantOrTooValuable := .yes
  refusal := atDay 6 4
  ownerDeclinedPreciselyThisItem := .yes
  valueReceived := some 60000
  valueToReturn := some 55000
  pricesAtTermination := .yes }

private def optionalRepairs : Expense :=
  ⟨"Verwendung A", farm.thing.id, farm.holder, atDay 2 2, .yes, .no, .yes, some 2000⟩
private def ownInstallation : Installation := {
  id := "Lösbare Anlage T"
  principal := farm.thing.id
  installed := atDay 3 4
  byHolder := .yes
  qualifiesAsInstallation := .yes
  removalOccurred := .absent
  removalLawfulUnderThisRight := .no
  principalMustBeReturned := .yes
  principalIsWithOwner := .yes
  removalRisksDamage := .yes
  appropriateSecurityProvided := .no }
private def ordinaryWear : Wear := ⟨farm.thing.id, atDay 5 5, .yes, .yes⟩

private def riskSecurity : SecurityRef := ⟨"Sicherheit S", farm.id, farm.thing.id, farm.holder, farm.owner⟩
private def threatenedDamage : Concern := ⟨riskSecurity, "Beschriebene Nutzung an der Hofanlage", atDay 2 10, .yes, .yes⟩
private def securityCase : SecurityProceeding := {
  required := riskSecurity
  judgmentFinalAt := atDay 3 3
  judgmentOrdersThisSecurity := .yes
  askedForCourtDeadline := atDay 3 5
  ownerRequestedForThisSecurity := .yes
  courtSetDeadline := atDay 3 10
  courtPeriodValidForThisSecurity := .yes
  firstTooLate := .known (day 2026 4 1).day
  payment := ⟨riskSecurity, .absent, .no⟩ }
private def paidInTime : SecurityProceeding := { securityCase with payment := ⟨riskSecurity, atDay 3 31, .yes⟩ }
private def finalAfterFrist : SecurityProceeding := { securityCase with judgmentFinalAt := atDay 4 8 }
private def securedBeforeLateFinal : SecurityProceeding := { finalAfterFrist with payment := ⟨riskSecurity, atDay 4 3, .yes⟩ }
private def courtAppointsOwner : Appointment :=
  ⟨"Beschluss B", farm.id, farm.owner, .failureToSecure riskSecurity, atDay 4 5, .yes,
    some ⟨riskSecurity, atDay 4 20, .yes⟩⟩
private def continuousUse : Conduct :=
  ⟨"Gleiches Verhalten G", farm.thing.id, farm.owner, farm.holder,
    atDay 2 5, .yes, .yes, atDay 2 15, .yes, atDay 3 2, .yes⟩

private def release : ReturnFacts := ⟨.farmland, atDay 8 1, .yes, .yes⟩
private def longLease : Lease :=
  ⟨"Pachtvertrag P", farm.thing.id, farm.holder, "Pächter Per", .agriculturalOrOtherLease, atDay 2 1, .yes, .yes⟩
private def renterRequest : DeclarationRequest :=
  ⟨longLease.id, farm.owner, longLease.tenant, atDay 6 10, .yes, .yes, .known (day 2026 8 1).day⟩
private def tenancyExit : LeaseExit :=
  ⟨longLease, atDay 10 1, .yes, .none, ⟨longLease.id, farm.owner, longLease.tenant, atDay 8 10, .yes, .yes⟩⟩
private def earlyRequestExit : LeaseExit := { tenancyExit with requests := .request renterRequest }
private def timelyExit : LeaseExit := { earlyRequestExit with notice := { tenancyExit.notice with received := atDay 7 28 } }
private def reversedRequestExit : LeaseExit := { tenancyExit with
  requests := .request { renterRequest with received := atDay 8 10, firstTooLate := .known (day 2026 8 9).day } }
private def expiredRightButLaterExit : LeaseExit :=
  { tenancyExit with notice := { tenancyExit.notice with received := atDay 10 3 } }

private def returnClaim : ClaimRef := ⟨"Rückgabe R", farm.id, farm.thing.id, farm.owner, farm.holder⟩
private def ownerExpenseClaim : ClaimRef := { returnClaim with id := "Verschlechterung V" }
private def holderExpenseClaim : ClaimRef := ⟨"Verwendungsersatz E", farm.id, farm.thing.id, farm.holder, farm.owner⟩
private def ownerClock : ShortLimitation := {
  claim := ownerExpenseClaim
  kind := .ownerForChangeOrDeterioration
  rightClaimRecognized := .yes
  ownerRecovered := atDay 8 1
  legallyRelevantRecoveryByOwner := .yes
  recoveredThing := farm.thing.id
  returnClaim
  relatedReturnTimeBar := .absent
  relevantReturnClaimTimeBarRecognized := .no
  sixMonthSetting := .noAdjustment .other [] }
private def holderClock : ShortLimitation := { ownerClock with
  claim := holderExpenseClaim, kind := .holderForExpenses }
private def oldFarm : Scope := { endedFarm with
  established := .occurred (day 2019 1 1), ends := .ended .elapsedTerm (day 2020 3 1) .yes }
private def returnClock : ShortLimitation := { ownerClock with
  ownerRecovered := .absent
  legallyRelevantRecoveryByOwner := .no
  relatedReturnTimeBar := .occurred (day 2024 1 1)
  relevantReturnClaimTimeBarRecognized := .yes }

private def adjustedOwnerClock : ShortLimitation := { ownerClock with
  sixMonthSetting := .legallyAdjusted (.known (day 2027 3 2).day) ownerExpenseClaim .yes }

private def grantor : BestellerPosition := ⟨farm.id, farm.thing.id, "Besteller Bela", atDay 2 20, .yes, .yes, .no⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
theorem coverageCostsClaimAndUseRemainSeparate :
    has (insuranceRules farm fireInsurance) "1045-holder-must-insure" = true ∧
    has (insuranceRules farm fireInsurance) "1045-new-policy-owner-claim" = true ∧
    has (insuranceRules farm oldPolicy) "1045-holder-must-insure" = false ∧
    has (insuranceRules farm oldPolicy) "1045-existing-premiums" = true ∧
    has (insuranceRules farm { oldPolicy with ordinarilyPrudent := .no }) "1045-existing-premiums" = false ∧
    has (insuranceClaimRules farm insuredFire) "1046-right-in-insurance-claim" = true ∧
    has (insuranceClaimRules farm insuredFire) "1046-parties-may-demand-use-of-funds" = true ∧
    has (insuranceClaimRules farm { insuredFire with requester := farm.owner }) "1046-parties-may-demand-use-of-funds" = true ∧
    has (insuranceClaimRules farm { insuredFire with creditor := farm.holder }) "1046-right-in-insurance-claim" = false ∧
    openBy (insuranceClaimRules farm { insuredFire with prudentUseForRestorationOrReplacement := .unknown })
      "1046-owner-may-arrange-work" = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
theorem publicPrincipalBurdenAndExistingPrivateBurdenChecked :
    has (burdenRules farm taxBurden) "1047-holder-bears-public-charge" = true ∧
    has (burdenRules farm extraordinaryBurden) "1047-extraordinary-principal-charge-exception" = true ∧
    has (burdenRules farm extraordinaryBurden) "1047-holder-bears-public-charge" = false ∧
    has (burdenRules farm { taxBurden with kind := .public .yes .no }) "1047-holder-bears-public-charge" = true ∧
    has (burdenRules farm preExistingDebt) "1047-holder-bears-prior-private-charge" = true ∧
    has (burdenRules farm { preExistingDebt with alreadyAtAppointment := .no }) "1047-holder-bears-prior-private-charge" = false ∧
    openBy (burdenRules farm { preExistingDebt with alreadyAtAppointment := .unknown })
      "1047-holder-bears-prior-private-charge" = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
theorem replacementTransfersOnIncorporationAndValuedInventoryHasSeparateConditions :
    has (inventoryRules farm ordinaryLoss) "1048-dispose-individual-inventory" = true ∧
    has (inventoryRules farm ordinaryLoss) "1048-obtain-replacement" = true ∧
    has (inventoryRules farm ordinaryLoss) "1048-inventory-owner-acquires-replacement" = true ∧
    has (inventoryRules farm { ordinaryLoss with incorporated := .absent }) "1048-inventory-owner-acquires-replacement" = false ∧
    has (valuedInventoryRules endedFarm appraisal) "1048-582a-fortuitous-risk" = true ∧
    has (valuedInventoryRules endedFarm appraisal) "1048-582a-ownership-on-rejection" = true ∧
    has (valuedInventoryRules endedFarm appraisal) "1048-582a-equalize-value" = true ∧
    has (valuedInventoryRules endedFarm { appraisal with returnAtAppraisedValueAgreed := .no }) "1048-582a-applies" = false := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
theorem compensationRemovalAndOrdinaryWearChecked :
    has (expenseRules farm optionalRepairs) "1049-goa-compensation" = true ∧
    has (expenseRules farm { optionalRepairs with underSeparateDuty := .yes }) "1049-relevant-expense-goa" = false ∧
    openBy (expenseRules farm { optionalRepairs with goaAppliesForReimbursement := .unknown }) "1049-goa-compensation" = true ∧
    has (removalRules endedFarm ownInstallation) "1049-can-remove-own-installation" = true ∧
    has (removalRules endedFarm ownInstallation) "1049-258-withhold-until-security" = true ∧
    has (removalRules endedFarm { ownInstallation with appropriateSecurityProvided := .yes }) "1049-258-permit-removal" = true ∧
    (ordinaryWearRule endedFarm ordinaryWear).supported = true ∧
    (ordinaryWearRule endedFarm { ordinaryWear with resultOfOrderlyExercise := .no }).supported = false := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
theorem securityOrderAndLatePerformanceHaveSeparateStages :
    (securityRightRule farm threatenedDamage).supported = true ∧
    has (securityAdministrationRules farm securityCase) "1052-owner-may-demand-administration" = true ∧
    has (securityAdministrationRules { farm with asOf := day 2026 3 31 } securityCase)
      "1052-administration-permitted-after-period" = false ∧
    has (securityAdministrationRules farm securityCase) "1052-administration-permitted-after-period" = true ∧
    has (securityAdministrationRules farm paidInTime) "1052-timely-security-blocks-order" = true ∧
    has (securityAdministrationRules farm paidInTime) "1052-administration-permitted-after-period" = false ∧
    has (appointmentRules farm courtAppointsOwner) "1052-owner-eligible-as-administrator" = true ∧
    has (appointmentRules farm courtAppointsOwner) "1052-lift-on-late-security" = true ∧
    has (appointmentRules farm { courtAppointsOwner with cause := .continuingViolation "G" })
      "1052-lift-on-late-security" = false := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
theorem warningAndContinuedSeriousInfringementChecked :
    has (conductRules farm continuousUse) "1053-owner-injunction-after-warning" = true ∧
    has (conductRules farm continuousUse) "1054-owner-may-demand-administration" = true ∧
    has (conductRules farm { continuousUse with atFirstSeriouslyViolatesOwnerRights := .no })
      "1053-owner-injunction-after-warning" = true ∧
    has (conductRules farm { continuousUse with atFirstSeriouslyViolatesOwnerRights := .no })
      "1054-owner-may-demand-administration" = false ∧
    has (conductRules farm { continuousUse with warningReceived := .absent })
      "1054-owner-may-demand-administration" = false := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
theorem returnAndSpecialLeaseNoticeHaveDistinctEffects :
    has (returnRules endedFarm release) "1055-holder-must-return" = true ∧
    has (returnRules farm release) "1055-holder-must-return" = false ∧
    has (returnRules endedFarm release) "1055-farm-delivery-meets-condition" = true ∧
    has (returnRules endedFarm release) "1055-additional-estate-supplies-rules" = false ∧
    has (returnRules endedFarm { release with category := .agriculturalEstate }) "1055-additional-estate-supplies-rules" = true ∧
    has (leaseExitRules endedFarm tenancyExit) "1056-corresponding-continuation-rules" = true ∧
    has (leaseExitRules endedFarm tenancyExit) "1056-notice-declared-in-time" = true ∧
    has (leaseExitRules waivedFarm tenancyExit) "1056-notice-declared-in-time" = false ∧
    has (leaseExitRules { waivedFarm with asOf := day 2026 10 10 } expiredRightButLaterExit)
      "1056-notice-declared-in-time" = true ∧
    has (leaseExitRules endedFarm earlyRequestExit) "1056-notice-declared-in-time" = false ∧
    has (leaseExitRules endedFarm timelyExit) "1056-notice-declared-in-time" = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
theorem expiryStartsAndCoupledReturnClaimChecked :
    has (limitationRules { endedFarm with asOf := day 2026 12 2 } holderClock) "1057-time-bar-by-six-month-period" = true ∧
    has (limitationRules { endedFarm with asOf := day 2026 12 2 } ownerClock) "1057-time-bar-by-six-month-period" = false ∧
    has (limitationRules { endedFarm with asOf := day 2027 2 2 } ownerClock) "1057-time-bar-by-six-month-period" = true ∧
    has (limitationRules { endedFarm with asOf := day 2027 2 2 } adjustedOwnerClock) "1057-time-bar-by-six-month-period" = false ∧
    has (limitationRules { endedFarm with asOf := day 2027 3 2 } adjustedOwnerClock) "1057-time-bar-by-six-month-period" = true ∧
    has (limitationRules oldFarm returnClock) "1057-time-bar-with-owner-return-claim" = true ∧
    has (limitationRules oldFarm returnClock) "1057-time-bar-by-six-month-period" = false ∧
    openBy (limitationRules { endedFarm with asOf := day 2027 2 2 } { ownerClock with sixMonthSetting := .unknown })
      "1057-time-bar-by-six-month-period" = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
theorem grantorDeemingUsesActualKnowledgeInScopedRelation :
    has (grantorRules { farm with actualOwner := .unknown } grantor) "1058-grantor-treated-as-owner" = true ∧
    has (grantorRules farm { grantor with holderKnowsGrantorNotOwner := .yes }) "1058-positive-knowledge-bars-deeming" = true ∧
    has (grantorRules farm { grantor with holderKnowsGrantorNotOwner := .yes }) "1058-grantor-treated-as-owner" = false ∧
    openBy (grantorRules farm { grantor with holderKnowsGrantorNotOwner := .unknown }) "1058-grantor-treated-as-owner" = true ∧
    has (grantorRules farm { grantor with favorableInOwnerRelationship := .no }) "1058-grantor-treated-as-owner" = false := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
theorem orderEligibilityAndDeclarationBoundariesRespectEventChronology :
    (securityAdministrationRules farm finalAfterFrist).any (fun b =>
      b.id == "1052-administration-permitted-after-period" && b.supported && b.eventAt == (day 2026 4 8).tick?) = true ∧
    has (securityAdministrationRules { farm with asOf := day 2026 4 6 } finalAfterFrist)
      "1052-administration-permitted-after-period" = false ∧
    has (securityAdministrationRules farm securedBeforeLateFinal) "1052-administration-permitted-after-period" = false ∧
    has (leaseExitRules endedFarm reversedRequestExit) "1056-qualifying-request-controls-notice" = false ∧
    has (leaseExitRules endedFarm reversedRequestExit) "1056-notice-declared-in-time" = true := by decide

private def demo (id description : String) (s : Scope) (findings : List (Branch String))
    (issues : List String := []) : PackageCase :=
  { id, description, findings, asOf := s.asOf.tick?, issues }

def package : Package where
  id := "usufruct-duties-and-end"
  title := "Pflichten, Behelfe und Beendigung beim Nießbrauch nach §§ 1045–1058 BGB"
  cases := [
    demo "U-1045-NEW-POLICY" "Brandschutz entspricht ordnungsmäßiger Wirtschaft. Für Hof H besteht noch kein Schutz für das konkret geprüfte Brandrisiko." farm
      (insuranceRules farm fireInsurance),
    demo "U-1045-EXISTING-POLICY" "Für das Risiko besteht bereits Schutz. Die konkrete Zahlung betrifft den während des Nießbrauchs erforderlichen Versicherungsschutz." farm
      (insuranceRules farm oldPolicy),
    demo "U-1045-UNECONOMIC" "Die bestehende Deckung entspricht im geprüften Umfang keiner ordnungsmäßigen Wirtschaft." farm
      (insuranceRules farm { oldPolicy with ordinarilyPrudent := .no }),
    demo "U-1045-OPEN-COST-SCOPE" "Ordnungsmäßigkeit der bestehenden Deckung ist belegt. Der zeitliche Bezug der konkreten Zahlung bleibt offen." farm
      (insuranceRules farm { oldPolicy with premiumForCoveredPeriod := .unknown }),
    demo "U-1046-HOLDER-DEMANDS-FUNDS" "Ein versicherter Brandschaden löst die Versicherungsforderung der Eigentümerin aus. Mara verlangt zweckgebundene Wiederherstellung." farm
      (insuranceClaimRules farm insuredFire),
    demo "U-1046-OWNER-DEMANDS-FUNDS" "Die Eigentümerin verlangt die nach ordnungsmäßiger Wirtschaft erforderliche Verwendung der Versicherungssumme." farm
      (insuranceClaimRules farm { insuredFire with requester := farm.owner }),
    demo "U-1046-DAMAGE-COVERAGE-OPEN" "Die Forderungsstellung ist belegt. Umfang der Deckung dieses konkreten Schadens und zweckentsprechende Verwendung sind noch zu prüfen." farm
      (insuranceClaimRules farm { insuredFire with coveredDamage := .unknown, prudentUseForRestorationOrReplacement := .unknown }),
    demo "U-1046-WRONG-CREDITOR" "Die geltend gemachte Versicherungsforderung steht einer anderen Person zu als der Eigentümerin." farm
      (insuranceClaimRules farm { insuredFire with creditor := "Tara" }),
    demo "U-1047-PUBLIC-CHARGE" "Eine konkret zugeordnete laufende öffentliche Sachlast fällt in die Nießbrauchsdauer." farm
      (burdenRules farm taxBurden),
    demo "U-1047-PRINCIPAL-EXCEPTION" "Die öffentliche Last ist außerordentlich und rechtlich auf den Stammwert des Hofs gelegt." farm
      (burdenRules farm extraordinaryBurden),
    demo "U-1047-EXTRAORDINARY-NOT-PRINCIPAL" "Die öffentliche Last ist außerordentlich. Ihre Einordnung als auf den Stammwert gelegt ist ausdrücklich verneint." farm
      (burdenRules farm { taxBurden with kind := .public .yes .no }),
    demo "U-1047-PRIOR-PRIVATE-CHARGE" "Die betrachtete Grundschuldzinslast ruhte bei Bestellung bereits auf dem Hof." farm
      (burdenRules farm preExistingDebt),
    demo "U-1047-LATER-PRIVATE-CHARGE" "Die geprüfte Privatrechtslast entstand erst nach Bestellung des Nießbrauchs." farm
      (burdenRules farm { preExistingDebt with alreadyAtAppointment := .no }),
    demo "U-1047-PRIVATE-CHARGE-OPEN" "Ob die zugeordnete privatrechtliche Last schon bei Bestellung auf dem Hof ruhte, ist noch ungeklärt." farm
      (burdenRules farm { preExistingDebt with alreadyAtAppointment := .unknown }),
    demo "U-1048-ORDINARY-REPLACEMENT" "Mara beschafft nach gewöhnlichem Abgang eine Pumpe. Mit ihrer Einverleibung erwirbt Ivo als Eigentümer des Inventars, dessen Person von der Grundstückseigentümerin verschieden ist." farm
      (inventoryRules farm ordinaryLoss),
    demo "U-1048-PRUDENT-WITHOUT-INCORPORATION" "Eine Pumpe scheidet ordnungsmäßig aus. Ersatz ist gekauft und noch nicht einverleibt." farm
      (inventoryRules farm { ordinaryLoss with exitReason := .prudentRemoval, incorporated := .absent }),
    demo "U-1048-OUTSIDE-MANAGEMENT" "Die konkrete Verfügung würde die Grenzen ordnungsmäßiger Wirtschaft überschreiten. Ein ersatzpflichtiger Abgang ist verneint." farm
      (inventoryRules farm { ordinaryLoss with dispositionWithinOrdinaryManagement := .no, exitReason := .outside, incorporated := .absent }),
    demo "U-1048-APPRAISED-INVENTORY" "Mara hat das Inventar mit bindender Schätzwert-Rückgabe übernommen. Die Eigentümerin lehnt nach Ende der Nutzung eine von Mara beschaffte überflüssige Maschine ab. Die Preisbasis der Wertdifferenz ist geklärt." endedFarm
      (valuedInventoryRules endedFarm appraisal),
    demo "U-1048-VALUATION-ONLY" "Das Inventar wurde bei Übernahme geschätzt. Eine Verpflichtung zur Rückgewähr zum Schätzwert ist ausdrücklich verneint." endedFarm
      (valuedInventoryRules endedFarm { appraisal with returnAtAppraisedValueAgreed := .no }),
    demo "U-1049-VOLUNTARY-EXPENSE" "Die Verwendung erfolgte freiwillig. Ihr konkreter Ersatzanspruch nach den GoA-Regeln steht mit einem Betrag von 20 Euro fest." farm
      (expenseRules farm optionalRepairs),
    demo "U-1049-DUTY-BASED-EXPENSE" "Mara führte dieselbe Arbeit kraft einer konkret festgestellten Erhaltungspflicht aus." farm
      (expenseRules farm { optionalRepairs with underSeparateDuty := .yes }),
    demo "U-1049-GOA-OPEN" "Die freiwillige Verwendung steht fest. Geschäftsführung, Berechtigung und Höhe nach den einschlägigen GoA-Regeln bedürfen weiterer Feststellungen." farm
      (expenseRules farm { optionalRepairs with goaAppliesForReimbursement := .unknown, recoverableAmountCent := none }),
    demo "U-1049-OWN-INSTALLATION" "Mara hat die Einrichtung selbst angebracht. Die Hauptsache ist herauszugeben und derzeit bei Nora. Erfasster Wegnahmeschaden ist noch nicht abgesichert." endedFarm
      (removalRules endedFarm ownInstallation),
    demo "U-1049-SECURED-AND-REMOVED" "Die zugeordnete Sicherheit ist geleistet. Die eigene Einrichtung wird anschließend rechtmäßig weggenommen." endedFarm
      (removalRules endedFarm { ownInstallation with
        appropriateSecurityProvided := .yes, removalOccurred := atDay 8 5, removalLawfulUnderThisRight := .yes }),
    demo "U-1050-ORDINARY-WEAR" "Eine tatsächliche Abnutzung wurde durch ordnungsmäßige Gebrauchsausübung verursacht." endedFarm
      [ordinaryWearRule endedFarm ordinaryWear],
    demo "U-1050-OUTSIDE-ORDINARY-USE" "Festgestellte Verschlechterung stammt aus anderer als ordnungsmäßiger Ausübung. Eine Anspruchsgrundlage für Ersatz wird gesondert geprüft." endedFarm
      [ordinaryWearRule endedFarm { ordinaryWear with resultOfOrderlyExercise := .no }],
    demo "U-1051-SUBSTANTIAL-RISK" "Bezeichnetes Verhalten des Nießbrauchers begründet die Besorgnis einer erheblichen Verletzung von Eigentümerrechten." farm
      [securityRightRule farm threatenedDamage],
    demo "U-1051-NEGLIGIBLE-RISK" "Rechtlich erhebliche Gefährdung ist für dieselbe Nutzung verneint." farm
      [securityRightRule farm { threatenedDamage with concernOfSeriousOwnerRightsViolation := .no }],
    demo "U-1052-SECURITY-JUDGMENT" "Ein rechtskräftiges Urteil verpflichtet Mara zur Sicherheit. Die auf Antrag gesetzte gerichtliche Frist läuft am Prüfzeitpunkt noch." { farm with asOf := day 2026 3 31 }
      (securityAdministrationRules { farm with asOf := day 2026 3 31 } securityCase),
    demo "U-1052-PERIOD-ELAPSED" "Die für die titulierte Sicherheit gerichtliche Frist ist abgelaufen. Eine Sicherheitsleistung fehlt ausdrücklich." farm
      (securityAdministrationRules farm securityCase),
    demo "U-1052-SECURITY-TIMELY" "Die geschuldete Sicherheit ist vor dem maßgeblichen Fristablauf ausreichend geleistet." farm
      (securityAdministrationRules farm paidInTime),
    demo "U-1052-JUDGMENT-FINAL-AFTER-PERIOD" "Die gerichtliche Leistungsfrist läuft vor dem festgestellten Rechtskraftzeitpunkt ab. Der Befund zur Anordnungsreife beginnt erst an diesem späteren Zeitpunkt." farm
      (securityAdministrationRules farm finalAfterFrist),
    demo "U-1052-SECURED-BEFORE-LATER-FINALITY" "Die Sicherheitsleistung erfolgt nach der gerichtlichen Frist und vor der erst später eintretenden Rechtskraft. Bei Eintritt der Rechtskraft ist die Sicherheit geleistet." farm
      (securityAdministrationRules farm securedBeforeLateFinal),
    demo "U-1052-SECURITY-UNKNOWN" "Ob die titelspezifische Sicherheit vor Fristablauf geleistet wurde, bleibt offen." farm
      (securityAdministrationRules farm { securityCase with payment := ⟨riskSecurity, .unknown, .unknown⟩ }),
    demo "U-1052-OWNER-APPOINTED-SECURITY-LATE" "Das Gericht bestellt die Eigentümerin zur Verwalterin. Nach wirksamer Anordnung leistet Mara die titulierte Sicherheit." farm
      (appointmentRules farm courtAppointsOwner),
    demo "U-1052-WRONG-SECURITY-LATE" "Die bei bestehender Verwaltung verspätet geleistete Sicherheit gehört zu einem anderen Verfahren." farm
      (appointmentRules farm { courtAppointsOwner with
        securityPaid := some ⟨{ riskSecurity with id := "Andere Sicherheit" }, atDay 4 20, .yes⟩ }),
    demo "U-1053-CONTINUED-UNAUTHORIZED-USE" "Mara setzt einen unbefugten Gebrauch nach der Abmahnung fort. Eine erhebliche Eigentumsrechtsverletzung ist verneint." farm
      (conductRules farm { continuousUse with atFirstSeriouslyViolatesOwnerRights := .no }),
    demo "U-1053-WARNING-NOT-RECEIVED" "Der unbefugte Gebrauch ist belegt. Eine zugegangene Abmahnung fehlt ausdrücklich." farm
      (conductRules farm { continuousUse with warningReceived := .absent }),
    demo "U-1054-SERIOUS-MISCONDUCT" "Die bezeichnete erhebliche Verletzung der Eigentümerrechte setzt sich ungeachtet der wirksamen Abmahnung fort." farm
      (conductRules farm continuousUse),
    demo "U-1054-CONTINUATION-OPEN" "Warnung und ursprünglich erhebliche Verletzung sind belegt. Ob Mara das relevante Verhalten fortsetzt, ist offen." farm
      (conductRules farm { continuousUse with sameConductContinued := .unknown }),
    demo "U-1055-FARM-RETURN" "Der Nießbrauch ist beendet. Das landwirtschaftliche Grundstück wird im Zustand ordnungsmäßig fortgesetzter Bewirtschaftung zurückgegeben." endedFarm
      (returnRules endedFarm release),
    demo "U-1055-ESTATE-RETURN" "Gegenstand des beendeten Nießbrauchs ist ein als Landgut eingeordneter Hof." endedFarm
      (returnRules endedFarm { release with category := .agriculturalEstate }),
    demo "U-1055-BEFORE-END" "Der Nießbrauch besteht fort. Eine auf seine Beendigung gestützte Rückgabepflicht wird geprüft." farm
      (returnRules farm { release with returned := .absent }),
    demo "U-1056-LEASE-CONTINUATION" "Ein wirksamer Pachtvertrag besteht über das reguläre Ende des Nießbrauchs hinaus. Die Kündigung des Eigentümers wahrt die gesetzliche Kündigungsfrist." endedFarm
      (leaseExitRules endedFarm tenancyExit),
    demo "U-1056-WAIVER-EARLY" "Der Nießbrauch endet durch Verzicht im Juni. Ohne Verzicht wäre er im Oktober erloschen. Die Eigentümerin erklärt die Kündigung im August." waivedFarm
      (leaseExitRules waivedFarm tenancyExit),
    demo "U-1056-WAIVER-AFTER-WAIT" "Die Kündigung geht nach dem rechtlich festgestellten Erlöschen ohne Verzicht zu." { waivedFarm with asOf := day 2026 10 10 }
      (leaseExitRules { waivedFarm with asOf := day 2026 10 10 } expiredRightButLaterExit),
    demo "U-1056-EARLY-REQUEST-LATE-NOTICE" "Der Pächter hat wirksam mit angemessener Frist aufgefordert. Die Kündigung geht erst nach der maßgeblichen Frist zu." endedFarm
      (leaseExitRules endedFarm earlyRequestExit),
    demo "U-1056-DEMAND-AND-TIMELY-NOTICE" "Die nach wirksamer Aufforderung zugestellte Kündigung geht vor Ablauf der Erklärungsfrist zu." endedFarm
      (leaseExitRules endedFarm timelyExit),
    demo "U-1056-AFTER-NOTICE-REQUEST" "Eine im September erhaltene Aufforderung ist gesondert erfasst. Die sonst ordnungsmäßige Kündigung ging bereits im August zu." endedFarm
      (leaseExitRules endedFarm { tenancyExit with requests := .request { renterRequest with
        received := atDay 9 2, firstTooLate := .known (day 2026 10 5).day } }),
    demo "U-1056-DEADLINE-BEFORE-REQUEST" "Für die Aufforderung ist eine Fristgrenze angegeben, die bereits vor dem Zugang der Aufforderung lag. Die geprüfte Frist beschränkt die Ausübung des Kündigungsrechts nicht." endedFarm
      (leaseExitRules endedFarm reversedRequestExit),
    demo "U-1056-REQUEST-DEADLINE-OPEN" "Die rechtswirksame Erklärung zur Ausübung des Kündigungsrechts war angefordert. Ihre gesetzte Frist lässt sich noch nicht rechtlich bestimmen." endedFarm
      (leaseExitRules endedFarm { tenancyExit with requests := .request { renterRequest with firstTooLate := .unknown } }),
    demo "U-1057-HOLDER-MONTHS-FROM-END" "Der Anspruch von Mara auf Verwendungsersatz wird anhand des Nießbrauchsendes im Juni geprüft. Anfang Dezember ist die Frist abgelaufen." { endedFarm with asOf := day 2026 12 2 }
      (limitationRules { endedFarm with asOf := day 2026 12 2 } holderClock),
    demo "U-1057-OWNER-RECEIPT-LATER" "Die Eigentümerin hat den Hof erst im August zurückerhalten. Im Dezember sind deren sechs Monate noch nicht erreicht." { endedFarm with asOf := day 2026 12 2 }
      (limitationRules { endedFarm with asOf := day 2026 12 2 } ownerClock),
    demo "U-1057-OWNER-MONTHS-FROM-RECEIPT" "Der Rückerhalt im August löst die Frist der Eigentümerin aus. Die Fristgrenze ist im Februar erreicht." { endedFarm with asOf := day 2027 2 2 }
      (limitationRules { endedFarm with asOf := day 2027 2 2 } ownerClock),
    demo "U-1057-RETURN-CLAIM-ALTERNATIVE" "Der Nießbrauch endete 2020 und der maßgebliche Rückgabeanspruch verjährte 2024. Ein Rückerhalt der Sache ist ausdrücklich verneint." oldFarm
      (limitationRules oldFarm returnClock),
    demo "U-1057-PERIOD-ADJUSTED" "Eine einschlägige Hemmung verschiebt die rechtlich bestimmte Fristgrenze des konkret zugeordneten Ersatzanspruchs in den März." { endedFarm with asOf := day 2027 3 2 }
      (limitationRules { endedFarm with asOf := day 2027 3 2 } adjustedOwnerClock),
    demo "U-1057-OPEN-ADJUSTMENT" "Rückerhalt der Sache und Anspruchsart sind festgestellt. Eine mögliche Modifikation des Fristlaufs bleibt rechtlich offen." { endedFarm with asOf := day 2027 2 2 }
      (limitationRules { endedFarm with asOf := day 2027 2 2 } { ownerClock with sixMonthSetting := .unknown }),
    demo "U-1057-REMOVAL-CONSENT" "Der Anspruch auf Gestattung der Wegnahme wird durch dieselbe Anknüpfung am Nießbrauchsende erfasst." { endedFarm with asOf := day 2026 12 2 }
      (limitationRules { endedFarm with asOf := day 2026 12 2 } { holderClock with
        claim := { holderExpenseClaim with id := "Gestattungsanspruch W" }, kind := .holderForConsentToRemove }),
    demo "U-1058-GRANTOR-DEEMED-OWNER" "Die Behandlung des Bestellers wird für das konkrete Verhältnis zugunsten der Nießbraucherin geprüft. Positive Kenntnis fehlenden Eigentums ist verneint." { farm with actualOwner := .unknown }
      (grantorRules { farm with actualOwner := .unknown } grantor),
    demo "U-1058-KNOWN-NON-OWNER" "Mara weiß nach der Feststellung, dass der Besteller kein Eigentümer ist." farm
      (grantorRules farm { grantor with holderKnowsGrantorNotOwner := .yes }),
    demo "U-1058-KNOWLEDGE-OPEN" "Kenntnis von der fehlenden Eigentümerstellung des Bestellers ist weder festgestellt noch verneint." farm
      (grantorRules farm { grantor with holderKnowsGrantorNotOwner := .unknown })]

end GermanLegalLean.BGB.UsufructDutiesAndEnd
