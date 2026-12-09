import GermanLegalLean.Statutes.BGB.OwnershipClaims
import GermanLegalLean.Statutes.BGB.FindCompletion

namespace GermanLegalLean.BGB.OwnershipExpenseClaims

open AvoidanceGrounds (Moment Observation)
open FindCompletion (Deadline)

def necessarySource := "bgb.994.1.1.necessary-expenses"
def ordinaryCareSource := "bgb.994.1.2.ordinary-maintenance-exclusion"
def mandateSource := "bgb.994.2.1.management-without-mandate"
def burdensSource := "bgb.995.1.expenses-for-burdens"
def retainedBurdensSource := "bgb.995.2.extraordinary-capital-burdens"
def usefulSource := "bgb.996.1.residual-value-increase"
def severanceSource := "bgb.997.1.1.sever-and-appropriate"
def restorationSource := "bgb.997.1.2.corresponding-restoration-security"
def severanceBarSource := "bgb.997.2.1.severance-exclusion"
def cultivationSource := "bgb.998.1.cultivation-costs"
def successorSource := "bgb.999.1.1.predecessor-expenses"
def subsequentOwnerSource := "bgb.999.2.1.expenses-before-new-owner"
def retentionSource := "bgb.1000.1.retain-thing-until-satisfied"
def intentionalTortSource := "bgb.1000.2.intentional-tort-exception"
def claimReadySource := "bgb.1001.1.regained-or-approved"
def returnedSource := "bgb.1001.2.release-by-return-before-approval"
def assumedApprovalSource := "bgb.1001.3.reserved-acceptance-is-approval"
def claimsExpireSource := "bgb.1002.1.1.expiry-after-release"
def protectedTimeSource := "bgb.1002.2.1.corresponding-protection-periods"
def demandSource := "bgb.1003.1.1.demand-approval-with-specified-amount"
def realizationSource := "bgb.1003.1.2.realization-from-the-thing"
def renewedDemandSource := "bgb.1003.2.1.renewed-demand-after-final-determination"
def approvalBarSource := "bgb.1003.2.1.approval-bars-realization"

structure Context where
  thing : Possession.Thing
  claimant : String
  owner : String
  asOf : Moment
  ownerEstablished : Evidence := .unknown
  ownerAcquired : Observation := .unknown
  applicable : Evidence := .unknown
  deriving Repr

def Context.position (c : Context) : OwnershipClaims.Position := ⟨c.thing.id, c.owner, c.claimant⟩

private def Context.identity (c : Context) : Guard := .all [c.thing.identified,
  .check "Besitzer oder besitzender Rechtsnachfolger und Eigentümer sind konkret bezeichnet und verschieden"
    (!c.claimant.isEmpty && !c.owner.isEmpty && c.owner != c.claimant),
  .fact "Zeitlicher und sachlicher Anwendungsbereich für diese Verwendung ist rechtlich festgestellt" c.applicable,
  .fact s!"{c.owner} ist im konkret geprüften Anspruchsverhältnis Eigentümer" c.ownerEstablished]

private def branch (c : Context) (id : String) (refs : List String) (effect : α) (guard : Guard)
    (event : Observation := .unknown) (subject : String := c.thing.id) : Branch α :=
  ⟨id, refs, subject, effect, guard, event.when?.bind Moment.tick?⟩

private def ordered (label : String) (earlier later : Observation) (strict : Bool)
    (refs : List String) : Guard :=
  match earlier, later with
  | .occurred first, .occurred second =>
    if strict && first.noLaterThan second && second.noLaterThan first then .fact label .unknown refs
    else .check label (first.noLaterThan second)
  | .disputed, _ | _, .disputed => .fact label .disputed refs
  | .absent, _ | _, .absent => .fact label .no refs
  | _, _ => .fact label .unknown refs

private def sameInstant (a b : Observation) (label : String) (refs : List String) : Guard :=
  .fact label (match a, b with
    | .occurred first, .occurred second => if first.noLaterThan second && second.noLaterThan first then .yes else .unknown
    | .disputed, _ | _, .disputed => .disputed | _, _ => .unknown) refs

private def ordinal (date : Deadlines.Date) : Observation := .occurred ⟨date, 0⟩

inductive SpendingKind where
  | ordinaryWork
  | burden (name : String) (legallyAssessedBurden : Evidence)
  | agriculture
  deriving Repr

structure Expenditure where
  historical : OwnershipClaims.Context
  incurred : OwnershipClaims.Occurrence
  possession : OwnershipClaims.PossessionHistory
  amountCent : Nat
  recognizedUseOfFunds : Evidence := .unknown
  kind : SpendingKind
  necessary : Evidence := .unknown
  ordinaryMaintenance : Evidence := .unknown
  usesRemainedWithPossessor : Evidence := .unknown
  extraordinaryBurden : Evidence := .unknown
  chargedToPrincipalValue : Evidence := .unknown
  deriving Repr

structure Succession where
  predecessor : String
  acquired : Observation := .unknown
  legalSuccessorInPossession : Evidence := .unknown
  predecessorWouldHaveClaimOnReturn : Evidence := .unknown
  deriving Repr

structure MandateAssessment where
  awardAmountCent : Option Nat := none
  claimUnderManagementWithoutMandate : Evidence := .unknown
  deriving Repr

structure UsefulValue where
  regained : Observation := .unknown
  ownerRegainedThisThing : Evidence := .unknown
  assessedAt : Observation := .unknown
  valueWithUseCent : Nat
  valueWithoutUseCent : Nat
  causalAndComparable : Evidence := .unknown
  deriving Repr

structure Cultivation where
  fruit : String
  farmProperty : Evidence := .unknown
  propertyMustBeReturned : Evidence := .unknown
  fruitNotYetSeparated : Evidence := .unknown
  wouldSeparate : Observation := .unknown
  businessYearEnd : Observation := .unknown
  normalCultivationAndSeparation : Evidence := .unknown
  normalCostCent : Nat
  fruitValueCent : Nat
  amountsAreComparable : Evidence := .unknown
  deriving Repr

structure Dossier where
  expense : Expenditure
  succession : Option Succession := none
  mandate : MandateAssessment := {}
  useful : Option UsefulValue := none
  farming : Option Cultivation := none
  deriving Repr

private def Expenditure.atReview (c : Context) (f : Expenditure) : OwnershipClaims.Context :=
  { f.historical with asOf := c.asOf }

def Expenditure.base (c : Context) (f : Expenditure) : Guard := .all [c.identity,
  .check "Historische Ausgabe gehört zur selben Sache" (c.thing.id == f.historical.thing.id),
  f.incurred.at (f.atReview c) f.possession [necessarySource],
  .fact "Aufwand wurde als Verwendung auf genau diese Sache erbracht" f.recognizedUseOfFunds [necessarySource],
  .check "Der tatsächlich aufgewendete Betrag ist positiv" (0 < f.amountCent)]

private def Expenditure.burden (f : Expenditure) : Guard :=
  match f.kind with
  | .burden name recognized => .all [.check "Last der Sache ist bezeichnet" !name.isEmpty,
      .fact s!"Aufwendung diente der Bestreitung der rechtlich zugeordneten Last {name}" recognized [burdensSource]]
  | .ordinaryWork | .agriculture => .bottom

private def Expenditure.necessaryGuard (f : Expenditure) : Guard :=
  match f.kind with
  | .burden .. => f.burden
  | .ordinaryWork | .agriculture => .fact "Verwendung ist zur Erhaltung der Sache notwendig" f.necessary [necessarySource]

private def Expenditure.excludedOrdinary (f : Expenditure) : Guard := .all [f.necessaryGuard,
  .fact "Verwendung ist gewöhnlicher Erhaltungsaufwand" f.ordinaryMaintenance [ordinaryCareSource],
  .fact "Dem Besitzer verbleiben während dieses Aufwandszeitraums die Nutzungen"
      f.usesRemainedWithPossessor [ordinaryCareSource]]

private def Expenditure.ordinaryCostsCovered (f : Expenditure) : Guard :=
  let retained := Guard.fact "Dem Besitzer verbleiben während dieses Aufwandszeitraums die Nutzungen"
    f.usesRemainedWithPossessor [retainedBurdensSource]
  match f.kind with
  | .burden .. => .any [.deny retained,
    .all [.fact "Last ist außerordentlich" f.extraordinaryBurden [retainedBurdensSource],
      .fact "Last liegt auf dem Stammwert genau dieser Sache" f.chargedToPrincipalValue [retainedBurdensSource]]]
  | .ordinaryWork | .agriculture => .deny f.excludedOrdinary

private def Expenditure.beforeHeightenedLiability (c : Context) (f : Expenditure) : Guard :=
  let refs := [necessarySource, usefulSource]
  let historical := f.atReview c
  .deny (.any [f.possession.litigation.before historical f.incurred.event false refs,
    .deny f.possession.faith, f.possession.knowledgeAt historical f.incurred.event])

private def Expenditure.afterHeightenedLiability (c : Context) (f : Expenditure) : Guard :=
  let refs := [mandateSource]
  let historical := f.atReview c
  .any [f.possession.litigation.before historical f.incurred.event true refs,
    .all [.deny f.possession.faith,
      ordered "Verwendung erfolgte nach dem Beginn der Haftung beim Besitzerwerb"
        f.possession.acquired f.incurred.event true refs],
    .all [f.possession.knowledgeAt historical f.incurred.event,
      ordered "Verwendung erfolgte nach dem Beginn der Haftung durch Kenntnis"
        f.possession.knowledge f.incurred.event true refs]]

private def Dossier.successor (c : Context) (d : Dossier) : Guard :=
  let refs := [successorSource]
  match d.succession with
  | none => .fact "Rechtsnachfolge zum konkret bezeichneten verwendenden Vorbesitzer" .unknown refs
  | some succession => .all [
      .check "Vorbesitzer ist identisch mit Verwender und vom jetzigen Anspruchsteller verschieden"
        (succession.predecessor == d.expense.historical.possessor && succession.predecessor != c.claimant),
      succession.acquired.seen c.asOf "Eintritt des Rechtsnachfolgers in diese Besitzposition" refs,
      ordered "Rechtsnachfolge folgte nach der Verwendung des Vorbesitzers" d.expense.incurred.event succession.acquired false refs,
      .fact "Anspruchsteller ist Rechtsnachfolger des bezeichneten Vorbesitzers"
        succession.legalSuccessorInPossession refs,
      .fact "Dem Vorbesitzer hätte bei hypothetischer Herausgabe Ersatz gerade in diesem Umfang zugestanden"
        succession.predecessorWouldHaveClaimOnReturn refs]

private def Dossier.newOwner (c : Context) (d : Dossier) : Guard := .all [
  .check "Verwendung betrifft dieselbe Sache trotz späterem Eigentümerwechsel"
    (c.thing.id == d.expense.historical.thing.id && c.owner != d.expense.historical.owner),
  c.ownerAcquired.seen c.asOf "Eigentumserwerb des jetzigen Eigentümers" [subsequentOwnerSource],
  ordered "Verwendung lag vor dem Eigentumserwerb des jetzigen Eigentümers" d.expense.incurred.event c.ownerAcquired true
    [subsequentOwnerSource]]

inductive ClaimBasis where
  | necessary | management | useful | cultivation
  deriving BEq, Repr

structure ExpenseClaim where
  id : String
  basis : ClaimBasis
  creditor : String
  debtor : String
  amountCent : Option Nat
  deriving Repr

def ExpenseClaim.text (f : ExpenseClaim) : String :=
  match f.amountCent with
  | some amount => s!"{f.creditor} hat gegen {f.debtor} einen Verwendungsersatzanspruch über {amount} Cent dem Grunde und Betrag nach."
  | none => s!"Der Verwendungsersatz von {f.creditor} gegen {f.debtor} benötigt noch eine rechtlich zugeordnete Betragsfeststellung."

def usefulReimbursement (cost : Nat) (v : UsefulValue) : Nat := min cost (v.valueWithUseCent - v.valueWithoutUseCent)

def cultivationReimbursement (cost : Nat) (f : Cultivation) : Nat := min cost (min f.normalCostCent f.fruitValueCent)

def expenseClaims (c : Context) (d : Dossier) : List (Branch ExpenseClaim) :=
  let f := d.expense
  let timing := f.beforeHeightenedLiability c
  let parties := Guard.all [
    .any [.check "Anspruchsteller hat die Verwendung selbst vorgenommen" (c.claimant == f.historical.possessor), d.successor c],
    .any [.check "Eigentümer im Verwendungszeitpunkt ist derselbe Anspruchsgegner" (c.owner == f.historical.owner), d.newOwner c]]
  let base := Guard.all [f.base c, parties]
  let claimed (id : String) (refs : List String) (basis : ClaimBasis) (amount : Option Nat) (g : Guard) :=
    branch c id refs ⟨f.incurred.id, basis, c.claimant, c.owner, amount⟩ (.all [base, g]) f.incurred.event f.incurred.id
  let refs := match f.kind with | .burden .. => [necessarySource, burdensSource, retainedBurdensSource] | _ => [necessarySource]
  let mandateLimit := match f.kind with | .burden .. => f.ordinaryCostsCovered | _ => .top
  let useful := match d.useful with
    | none => claimed "996-useful-expenses" [usefulSource] .useful none (.all [timing, .deny f.necessaryGuard,
        .fact "Wiedererlangung und verbleibende Werterhöhung müssen festgestellt werden" .unknown [usefulSource]])
    | some value =>
      let cost := usefulReimbursement f.amountCent value
      claimed "996-useful-expenses" [usefulSource] .useful (some cost) (.all [timing, .deny f.necessaryGuard,
        value.regained.seen c.asOf "Wiedererlangung genau dieser Sache durch diesen Eigentümer" [usefulSource],
        .fact "Wiedererlangung durch diesen Eigentümer ist rechtlich festgestellt" value.ownerRegainedThisThing [usefulSource],
        ordered "Die Wiedererlangung folgte der Verwendung" f.incurred.event value.regained false [usefulSource],
        sameInstant value.assessedAt value.regained "Werterhöhung ist im Zeitpunkt der Wiedererlangung bewertet" [usefulSource],
        .fact "Vergleichbare Wertzustände unterscheiden sich gerade infolge der Verwendung" value.causalAndComparable [usefulSource],
        .check "Eine positive verbleibende Werterhöhung ist belegt" (0 < cost)])
  let crops := match d.farming with
    | none => []
    | some crops =>
      let refs := [cultivationSource]
      let cost := cultivationReimbursement f.amountCent crops
      [claimed "998-crop-establishment-costs" refs .cultivation (some cost) (.all [
        c.thing.isKind .land cultivationSource, .check "Konkrete Frucht ist bezeichnet" !crops.fruit.isEmpty,
        .fact "Betroffen ist ein landwirtschaftlich eingeordnetes Grundstück" crops.farmProperty refs,
        .fact "Das landwirtschaftliche Grundstück ist herauszugeben" crops.propertyMustBeReturned refs,
        .fact "Die konkret bezeichneten Früchte sind noch nicht getrennt" crops.fruitNotYetSeparated refs,
        .fact "Verwendungen und zu erwartende Trennung entsprechen ordnungsmäßiger Wirtschaft"
          crops.normalCultivationAndSeparation refs,
        ordered "Nach ordnungsmäßiger Wirtschaft zu erwartende Trennung liegt vor Ende des Wirtschaftsjahrs"
          crops.wouldSeparate crops.businessYearEnd true refs,
        .fact "Tatsächliche Kosten, ordnungsmäßiger Anteil und Wert der Früchte sind vergleichbar"
          crops.amountsAreComparable refs,.check "Ein positiver ersatzfähiger Anteil bleibt" (0 < cost)])]
  [claimed "994-necessary-expenses" refs .necessary (some f.amountCent) (.all [
      timing, f.necessaryGuard, f.ordinaryCostsCovered]),
   claimed "994-expenses-after-heightened-liability" [mandateSource] .management d.mandate.awardAmountCent (.all [
      f.necessaryGuard, f.afterHeightenedLiability c, mandateLimit,
      .fact "Die konkrete Ersatzpflicht nach dem Recht der Geschäftsführung ohne Auftrag ist belegt"
        d.mandate.claimUnderManagementWithoutMandate [mandateSource],
      .fact "Ein positiver nach den Regeln der Geschäftsführung ohne Auftrag ersatzfähiger Betrag ist belegt"
        (match d.mandate.awardAmountCent with
          | some amount => if 0 < amount then .yes else .no | none => .unknown) [mandateSource]]), useful] ++ crops

def expenseRules (c : Context) (d : Dossier) : List (Branch String) :=
  let f := d.expense
  let candidates := expenseClaims c d
  let established := Guard.any (candidates.map Branch.guard)
  let retentionExclusion := Guard.all [f.base c, f.beforeHeightenedLiability c, f.excludedOrdinary,
    match f.kind with | .burden .. => .bottom | _ => .top]
  [branch c "994-ordinary-maintenance-exclusion" [ordinaryCareSource]
      "Gewöhnliche Erhaltungskosten für die Zeit verbleibender Nutzungen sind nach § 994 Absatz 1 Satz 2 ausgeschlossen."
      retentionExclusion f.incurred.event f.incurred.id,
   branch c "995-burden-is-necessary-expense" [burdensSource]
      "Die bezeichnete Last ist in die Prüfung der notwendigen Verwendungen einbezogen." (.all [f.base c, f.burden]) f.incurred.event,
   branch c "995-burden-excluded-during-retention" [retainedBurdensSource]
      "Die Last steht im Zeitraum verbleibender Nutzungen außerhalb der ersatzfähigen außerordentlichen Lasten des Stammwerts."
      (.all [f.base c, f.burden, .deny f.ordinaryCostsCovered]) f.incurred.event,
   branch c "999-predecessor-scope" [successorSource]
      "Der Rechtsnachfolger kann Ersatz im festgestellten hypothetischen Anspruchsumfang des Vorbesitzers verlangen."
      (.all [established, d.successor c]) f.incurred.event,
   branch c "999-subsequent-owner" [subsequentOwnerSource]
      "Der Anspruch gegen den jetzigen Eigentümer umfasst die belegte Verwendung vor dessen Eigentumserwerb."
      (.all [established, d.newOwner c]) f.incurred.event] ++ candidates.map (·.map ExpenseClaim.text)

inductive RemovalExpense where
  | establishedOrdinaryCostExclusion (evidence : Evidence)
  | fromAssociatedExpense (facts : Expenditure) (sameInstallation : Evidence)
  deriving Repr

structure Removal where
  component : Possession.Thing
  principalThing : String
  installed : Observation := .unknown
  occupantInstalledIt : Evidence := .unknown
  essentialWhenInstalled : Evidence := .unknown
  costStatus : RemovalExpense := .establishedOrdinaryCostExclusion .unknown
  beneficialOnSeparation : Evidence := .unknown
  valueOfSeparatedPartToClaimant : Option Nat := none
  paidAmountCent : Option Nat := none
  actualCompensation : Observation := .unknown
  assessmentAndPaymentQualify : Evidence := .unknown
  ownerHoldsThingNow : Evidence := .unknown
  estimatedDamageFromRemoval : Evidence := .unknown
  security : Observation := .unknown
  securityLegallySufficient : Evidence := .unknown
  removed : Observation := .unknown
  lawfulSeparation : Evidence := .unknown
  appropriation : Observation := .unknown
  lawfullyAppropriated : Evidence := .unknown
  deriving Repr

private def Removal.costExclusion (c : Context) (r : Removal) : Guard :=
  let refs := [ordinaryCareSource, severanceBarSource]
  match r.costStatus with
  | .establishedOrdinaryCostExclusion status =>
    .fact "Für genau diese Verbindung schließt § 994 Absatz 1 Satz 2 den Ersatz aus" status refs
  | .fromAssociatedExpense f sameInstallation => .all [f.base c,
      .check "Verwendung und Verbindung betreffen denselben Verwender" (c.claimant == f.historical.possessor),
      sameInstant f.incurred.event r.installed "Ausgabe und Einbau gehören zu demselben rechtlich beurteilten Vorgang" refs,
      .fact "Die Ausgabe ist genau diesem Einbau zugeordnet" sameInstallation refs,
      f.beforeHeightenedLiability c,f.excludedOrdinary]

private def Removal.compensationBars (c : Context) (f : Removal) : Guard := .all [
  f.actualCompensation.seen c.asOf "Tatsächliche Werterstattung wegen dieses Bestandteils" [severanceBarSource],
  ordered "Werterstattung folgte auf die Verbindung" f.installed f.actualCompensation false [severanceBarSource],
  .fact "Wert nach Abtrennung für den Besitzer und geleisteter Ersatz sind gerade hierfür nachgewiesen"
    f.assessmentAndPaymentQualify [severanceBarSource],
  match f.valueOfSeparatedPartToClaimant, f.paidAmountCent with
  | some value, some paid => .check "Der tatsächlich gezahlte Ersatz erreicht den Wert nach Abtrennung" (value ≤ paid)
  | _, _ => .fact "Vergleichbare Werterstattung und Wert der abgetrennten Sache für den Besitzer" .unknown [severanceBarSource]]

def removalRules (c : Context) (r : Removal) : List (Branch String) :=
  let refs := [severanceSource]
  let measure := Guard.all [c.identity, r.component.identified,
    .check "Hauptsache und hinzugefügter Bestandteil sind genau zugeordnet und verschieden"
      (c.thing.id == r.principalThing && c.thing.id != r.component.id),
    r.installed.seen c.asOf "Verbindung des konkret bezeichneten Bestandteils" refs,
    .fact "Anspruchsteller hat die andere Sache als Besitzer mit dieser Sache verbunden"
      r.occupantInstalledIt refs,
    .fact "Die andere Sache wurde durch Verbindung zum wesentlichen Bestandteil dieser Sache"
      r.essentialWhenInstalled refs]
  let a := r.costExclusion c
  let beneficial := Guard.fact "Abtrennung bringt dem Besitzer einen Nutzen" r.beneficialOnSeparation [severanceBarSource]
  let removalInHistory := r.removed.when?.filter (·.noLaterThan c.asOf)
  let compensated := match removalInHistory with
    | none => r.compensationBars c
    | some atRemoval => .all [r.compensationBars { c with asOf := atRemoval },
        ordered "Die Werterstattung ging der untersuchten Abtrennung voraus"
          r.actualCompensation r.removed true [severanceBarSource]]
  let right := Guard.all [measure, .deny a, beneficial, .deny compensated]
  let ownerHasThing := Guard.fact "Der Eigentümer hat inzwischen die Hauptsache im Besitz" r.ownerHoldsThingNow [restorationSource]
  let damage := Guard.fact "Die zulässige Wegnahme kann den festgestellten Schaden verursachen"
    r.estimatedDamageFromRemoval [restorationSource]
  let security := Guard.all [r.security.seen c.asOf "Sicherheitsleistung für den mit der Wegnahme verbundenen Schaden"
      [restorationSource], .fact "Die Sicherheitsleistung ist rechtlich ausreichend" r.securityLegallySufficient [restorationSource]]
  let separated := Guard.all [r.removed.seen c.asOf "Für die geltend gemachte Rechtsfolge maßgebliche Wegnahme"
      [restorationSource], ordered "Abtrennung folgte auf die Verbindung" r.installed r.removed true [severanceSource],
    right,
    .fact "Die bezeichnete Abtrennung war eine rechtmäßige Ausübung des Wegnahmerechts" r.lawfulSeparation [severanceSource]]
  [branch c "997-right-to-sever-and-appropriate" refs
      "Der Besitzer darf den rechtlich zugeordneten wesentlichen Bestandteil abtrennen und sich aneignen." right r.installed r.component.id,
   branch c "997-ordinary-maintenance-blocks" [severanceBarSource] "Der Erhaltungskostenausschluss sperrt die Abtrennung."
      (.all [measure, a]) r.installed r.component.id,
   branch c "997-no-benefit-blocks" [severanceBarSource] "Die festgestellte Nutzlosigkeit für den Besitzer schließt die Abtrennung aus."
      (.all [measure, .deny beneficial]) r.installed r.component.id,
   branch c "997-compensated-value-blocks" [severanceBarSource] "Die tatsächlich geleistete Werterstattung sperrt die Abtrennung."
      (.all [measure, compensated]) r.actualCompensation r.component.id,
   branch c "997-258-restore-after-removal" [restorationSource] "Der Wegnehmende muss nach der Wegnahme die Hauptsache auf eigene Kosten in den früheren Stand setzen."
      separated r.removed,
   branch c "997-258-permit-removal" [restorationSource] "Der Eigentümer im Besitz muss die Wegnahme unter den geprüften Voraussetzungen gestatten."
      (.all [right, ownerHasThing, .any [.deny damage, security]]) (subject := r.component.id),
   branch c "997-258-security" [restorationSource] "Der Eigentümer im Besitz darf die Gestattung bis zur erforderlichen Sicherheitsleistung verweigern."
      (.all [right, ownerHasThing, damage, .deny security]) (subject := r.component.id),
   branch c "997-acquired-separated-component" refs "Der Besitzer hat den rechtmäßig getrennten Bestandteil durch die belegte Aneignung erworben."
      (.all [separated, r.appropriation.seen c.asOf "Aneignung des getrennten Bestandteils" refs,
        ordered "Aneignung erfolgte bei oder nach der Abtrennung" r.removed r.appropriation false refs,
        .fact "Der Besitzer hat den getrennten Bestandteil wirksam angeeignet" r.lawfullyAppropriated refs]) r.appropriation r.component.id]

structure ClaimRef where
  position : OwnershipClaims.Position
  id : String
  basis : ClaimBasis
  deriving BEq, Repr

structure Procedure where
  claim : ClaimRef
  currentlyHoldsThing : Evidence := .unknown
  controlThroughIntentionalTort : Evidence := .unknown
  satisfaction : Observation := .unknown
  claimFullySatisfied : Evidence := .unknown
  ownerRegained : Observation := .unknown
  recoveryConcernsThing : Evidence := .unknown
  expressApproval : Observation := .unknown
  approvalConcernsExpense : Evidence := .unknown
  offeredWithReservation : Observation := .unknown
  reservationConcernsClaim : Evidence := .unknown
  acceptedOffer : Observation := .unknown
  acceptanceConcernsThisOffer : Evidence := .unknown
  ownerGaveBack : Observation := .unknown
  returnConcernsThing : Evidence := .unknown
  releasedToOwner : Observation := .unknown
  releaseConcernsThing : Evidence := .unknown
  assertedInCourt : Observation := .unknown
  assertionConcernsClaim : Evidence := .unknown
  protectionTime : FindAndCustody.ProtectionTime := .unknown
  purpose : Deadlines.Purpose := .unknown
  holidays : Deadlines.Holidays := []
  deriving Repr

private def Procedure.scope (c : Context) (p : Procedure) (claim : ExpenseClaim) : Guard :=
  .check "Verfahrensakte betrifft dieselbe Sache, dieselben Beteiligten und denselben Verwendungsanspruch"
    (p.claim == ⟨c.position, claim.id, claim.basis⟩)

private def qualifiedEvent (c : Context) (d : Dossier) (e : Observation) (status : Evidence) (label source : String) : Guard := .all [
  e.seen c.asOf label [source],
  ordered "Vorgang setzt zeitlich bei oder nach der konkret zu ersetzenden Verwendung an" d.expense.incurred.event e false [source],
  .fact "Vorgang betrifft diesem Eigentümer gegenüber genau diese Sache beziehungsweise diese Forderung" status [source]]

private def Procedure.assumedApproval (c : Context) (d : Dossier) (p : Procedure) : Guard := .all [
  qualifiedEvent c d p.offeredWithReservation p.reservationConcernsClaim "Angebot unter Vorbehalt des konkreten Anspruchs" assumedApprovalSource,
  qualifiedEvent c d p.acceptedOffer p.acceptanceConcernsThisOffer "Eigentümer nimmt die unter Vorbehalt angebotene Sache an" assumedApprovalSource,
  ordered "Annahme folgte dem Angebot unter Anspruchsvorbehalt"
    p.offeredWithReservation p.acceptedOffer true [assumedApprovalSource]]

private def Procedure.express (c : Context) (d : Dossier) (p : Procedure) : Guard :=
  qualifiedEvent c d p.expressApproval p.approvalConcernsExpense "Ausdrückliche Genehmigung der Verwendungen" claimReadySource

private def Procedure.approved (c : Context) (d : Dossier) (p : Procedure) : Guard := .any [p.express c d, p.assumedApproval c d]

private def Procedure.recovered (c : Context) (d : Dossier) (p : Procedure) : Guard :=
  qualifiedEvent c d p.ownerRegained p.recoveryConcernsThing "Eigentümer hat die Sache wiedererlangt" claimReadySource

private def Procedure.returnedBeforeApproval (c : Context) (d : Dossier) (p : Procedure) : Guard :=
  let returned := qualifiedEvent c d p.ownerGaveBack p.returnConcernsThing "Rückgabe der wiedererlangten Sache an den Besitzer" returnedSource
  let approvalBeforeReturn := Guard.any [
    .all [p.express c d, ordered "Ausdrückliche Genehmigung ging der Rückgabe voraus"
      p.expressApproval p.ownerGaveBack true [returnedSource]],
    .all [p.assumedApproval c d, ordered "Genehmigung aufgrund Annahme ging der Rückgabe voraus"
      p.acceptedOffer p.ownerGaveBack true [returnedSource]]]
  .all [returned, p.recovered c d,
    ordered "Sache wurde nach ihrer Wiedererlangung zurückgegeben" p.ownerRegained p.ownerGaveBack true [returnedSource],
    .deny approvalBeforeReturn]

def expenseExpiryBoundary (c : Context) (p : Procedure) : Deadline :=
  let months := match c.thing.kind with | .movable => some 1 | .land => some 6 | _ => none
  match months.bind fun months =>
      FindAndCustody.expenseDeadline p.releasedToOwner months p.purpose p.holidays p.protectionTime with
  | some date => .known date
  | none => match c.thing.kind, p.protectionTime, p.purpose with
    | .disputed, _, _ | _, .disputed, _ | _, _, .disputed => .disputed
    | _, _, _ => .unknown

private def Procedure.approvalBeforeBoundary (c : Context) (d : Dossier) (p : Procedure) (boundary : Deadline)
    (refs : List String) : Guard := .any [
  .all [p.express c d, boundary.before p.expressApproval c.asOf "Rechtzeitige ausdrückliche Genehmigung" refs],
  .all [p.assumedApproval c d, boundary.before p.acceptedOffer c.asOf "Rechtzeitige Annahme unter Anspruchsvorbehalt" refs]]

private def Procedure.expiry (c : Context) (d : Dossier) (p : Procedure) : Guard :=
  let refs := [claimsExpireSource, protectedTimeSource]
  let boundary := expenseExpiryBoundary c p
  let judicial := Guard.all [
    qualifiedEvent c d p.assertedInCourt p.assertionConcernsClaim "Gerichtliche Geltendmachung des Anspruchs" claimsExpireSource,
    boundary.before p.assertedInCourt c.asOf "Gerichtliche Geltendmachung vor Ablauf der Frist" refs]
  .all [qualifiedEvent c d p.releasedToOwner p.releaseConcernsThing "Herausgabe des Besitzers an den Eigentümer" claimsExpireSource,
    boundary.elapsed c.asOf refs, .deny (.any [judicial, p.approvalBeforeBoundary c d boundary refs])]

private def Procedure.unsatisfiedClaim (c : Context) (d : Dossier) (p : Procedure) (b : Branch ExpenseClaim) : Guard := .all [
  b.guard, p.scope c b.outcome,
  .deny (qualifiedEvent c d p.satisfaction p.claimFullySatisfied "Vollständige Befriedigung aus diesem Verwendungsanspruch" retentionSource),
  .deny (p.returnedBeforeApproval c d), .deny (p.expiry c d)]

def procedureRules (c : Context) (d : Dossier) (p : Procedure) : List (Branch String) :=
  let id := p.claim.id
  ((expenseClaims c d).filter fun b => b.outcome.id == id && b.outcome.basis == p.claim.basis).flatMap fun basis =>
    let active := p.unsatisfiedClaim c d basis
    let core := Guard.all [basis.guard, p.scope c basis.outcome]
    let held := Guard.fact "Der Besitzer hat die herauszugebende Sache noch in Besitz" p.currentlyHoldsThing [retentionSource]
    let disallowed := Guard.fact "Besitzer erlangte gerade diese Sache durch eine vorsätzlich begangene unerlaubte Handlung"
      p.controlThroughIntentionalTort [intentionalTortSource]
    let protectedBoundary := match p.protectionTime, expenseExpiryBoundary c p with
      | .adjusted _, .known _ => Guard.fact "Eine rechtlich bestimmte Anpassung der Erlöschensgrenze berücksichtigt §§ 206, 210, 211"
          .yes [protectedTimeSource]
      | .ordinaryCalendar, .known _ => .fact "Keiner der entsprechenden Hemmungsgründe ändert die gesetzliche Fristgrenze"
          .yes [protectedTimeSource]
      | .disputed, _ => .fact "Entsprechende Schutzfrist" .disputed [protectedTimeSource]
      | _, _ => .fact "Entsprechende Schutzfrist ist noch zu klären" .unknown [protectedTimeSource]
    [branch c "1000-retention-until-satisfaction" [retentionSource]
        "Der Besitzer darf die Herausgabe bis zur Befriedigung des offenen Verwendungsanspruchs verweigern."
        (.all [active, held, .deny disallowed]) (subject := id),
     branch c "1000-retention-excluded" [intentionalTortSource]
        "Vorsätzlich unerlaubte Besitzverschaffung schließt das Zurückbehaltungsrecht aus."
        (.all [core, held, disallowed]) (subject := id),
     branch c "1001-enforceable-claim" [claimReadySource]
        "Der Verwendungsanspruch ist wegen Wiedererlangung oder Genehmigung geltend machbar."
        (.all [active, .any [p.recovered c d, p.approved c d]]) (subject := id),
     branch c "1001-return-releases-claim" [returnedSource]
        "Die Rückgabe der wiedererlangten Sache vor Genehmigung befreit den Eigentümer vom Verwendungsanspruch."
        (.all [core, p.returnedBeforeApproval c d]) p.ownerGaveBack id,
     branch c "1001-reserved-acceptance-approval" [assumedApprovalSource]
        "Die Annahme der unter Vorbehalt angebotenen Sache gilt als Genehmigung der zugeordneten Verwendung."
        (.all [core, p.assumedApproval c d]) p.acceptedOffer id,
     branch c "1002-expiry" [claimsExpireSource]
        "Der Verwendungsanspruch ist nach Herausgabe mit Ablauf der maßgeblichen Ausschlussfrist erloschen."
        (.all [core, p.expiry c d]) (expenseExpiryBoundary c p).observation id,
     branch c "1002-protection-periods" [protectedTimeSource]
        "Die entsprechende Anwendung der Schutzregeln ist für die konkrete Erlöschensgrenze geprüft."
        (.all [core, qualifiedEvent c d p.releasedToOwner p.releaseConcernsThing "Herausgabe an den Eigentümer" claimsExpireSource,
          protectedBoundary]) (expenseExpiryBoundary c p).observation id]

structure RequestRound where
  received : Observation := .unknown
  statedAmountCent : Option Nat := none
  validRequestAndAdequatePeriod : Evidence := .unknown
  deadline : Deadline := .unknown
  disputed : Observation := .unknown
  disputeConcernsClaim : Evidence := .unknown
  deriving Repr

structure Realization where
  procedure : Procedure
  rightToSeekSatisfactionConcernsThing : Evidence := .unknown
  first : RequestRound
  finalDetermination : Observation := .unknown
  finalAmountCent : Option Nat := none
  decisionEstablishesThisAmount : Evidence := .unknown
  renewed : Option RequestRound := none
  deriving Repr

private def RequestRound.valid (c : Context) (d : Dossier) (r : RequestRound) : Guard := .all [
  qualifiedEvent c d r.received r.validRequestAndAdequatePeriod "Zugang der wirksamen Aufforderung mit angemessener Frist" demandSource,
  .fact "Aufforderung gibt den verlangten Ersatzbetrag an" (match r.statedAmountCent with
    | some amount => if 0 < amount then .yes else .no | none => .unknown) [demandSource]]

private def RequestRound.contested (c : Context) (d : Dossier) (r : RequestRound) : Guard := .all [
  qualifiedEvent c d r.disputed r.disputeConcernsClaim "Eigentümer bestreitet genau diesen Anspruch" renewedDemandSource,
  ordered "Das Bestreiten bezieht sich auf die vorherige Aufforderung" r.received r.disputed false [renewedDemandSource],
  r.deadline.before r.disputed c.asOf "Bestreiten erfolgte vor Ablauf der gesetzten Frist" [renewedDemandSource]]

private def RequestRound.closed (c : Context) (d : Dossier) (r : RequestRound) : Guard := .all [
  r.valid c d, r.deadline.elapsed c.asOf [realizationSource],
  ordered "Frist endete nach maßgeblichem Zugang der Aufforderung"
    r.received r.deadline.observation true [realizationSource]]

def realizationRules (c : Context) (d : Dossier) (f : Realization) : List (Branch String) :=
  let p := f.procedure
  let id := p.claim.id
  ((expenseClaims c d).filter fun b => b.outcome.id == id && b.outcome.basis == p.claim.basis).flatMap fun claim =>
    let core := Guard.all [p.unsatisfiedClaim c d claim,
      .fact "Der Besitzer hat die für die Befriedigung bezeichnete Sache noch inne" p.currentlyHoldsThing [realizationSource],
      .fact "Recht zur Befriedigung betrifft diese Sache und diesen Anspruch"
        f.rightToSeekSatisfactionConcernsThing [realizationSource]]
    let property := Guard.any [c.thing.isKind .movable realizationSource, c.thing.isKind .land realizationSource]
    let effect := if c.thing.kind == .land then
        "Der Besitzer darf nach den Vorschriften über die Zwangsvollstreckung in das unbewegliche Vermögen Befriedigung suchen."
      else "Der Besitzer darf Befriedigung aus der beweglichen Sache nach den Vorschriften über den Pfandverkauf suchen."
    let timelyFirst := p.approvalBeforeBoundary c d f.first.deadline [approvalBarSource]
    let next := match f.renewed with
      | none => []
      | some round =>
        let earlier := Guard.all [core, property, f.first.valid c d, f.first.contested c d,
          qualifiedEvent c d f.finalDetermination f.decisionEstablishesThisAmount "Rechtskräftige Feststellung des verlangten Betrags"
            renewedDemandSource,
          ordered "Feststellung folgte dem rechtzeitigen Bestreiten" f.first.disputed f.finalDetermination true [renewedDemandSource],
          ordered "Erneute Aufforderung folgte der rechtskräftigen Feststellung" f.finalDetermination round.received true [renewedDemandSource],
          .fact "Die erneute Aufforderung nennt den rechtskräftig festgestellten Betrag" (match f.finalAmountCent, round.statedAmountCent with
            | some decided, some stated => if decided == stated then .yes else .no
            | _, _ => .unknown) [renewedDemandSource],
          round.closed c d, .deny timelyFirst]
        let approved := p.approvalBeforeBoundary c d round.deadline [approvalBarSource]
        [branch c "1003-realization-after-renewal" [renewedDemandSource, realizationSource] effect
            (.all [earlier, .deny approved]) round.deadline.observation id,
         branch c "1003-renewed-approval-bars-realization" [approvalBarSource]
            "Die rechtzeitige Genehmigung in der erneuten Frist schließt das Recht auf Befriedigung aus der Sache aus."
            (.all [earlier, approved]) (subject := id)]
    [branch c "1003-demand-approval" [demandSource]
        "Der Besitzer kann den Eigentümer unter Angabe des verlangten Betrags zur Erklärung in einer angemessenen Frist auffordern."
        core (subject := id),
     branch c "1003-first-realization" [realizationSource] effect
        (.all [core, property, f.first.closed c d, .deny (f.first.contested c d), .deny timelyFirst])
        f.first.deadline.observation id,
     branch c "1003-contest-requires-renewal" [renewedDemandSource]
        "Bei rechtzeitigem Bestreiten erfordert die Befriedigung die rechtskräftige Betragsfeststellung und erneute angemessene Aufforderung."
        (.all [core, f.first.valid c d, f.first.contested c d]) f.first.disputed id,
     branch c "1003-approval-bars-realization" [realizationSource, approvalBarSource]
        "Die rechtzeitige Genehmigung schließt das Recht auf Befriedigung aus der Sache aus."
        (.all [core, f.first.valid c d, timelyFirst]) (subject := id)] ++ next

private def has (branches : List (Branch α)) (id : String) : Bool :=
  branches.any fun b => b.id == id && b.supported

private def unresolved (branches : List (Branch α)) (id : String) : Bool :=
  branches.any fun b => b.id == id && !b.supported && !(Guard.deny b.guard).established

private def date (month : Std.Time.Month.Ordinal) (day : Std.Time.Day.Ordinal) : Deadlines.Date :=
  Std.Time.PlainDate.ofYearMonthDayClip 2026 month day

private def onDay (month : Std.Time.Month.Ordinal) (day : Std.Time.Day.Ordinal) : Observation := ordinal (date month day)

private def review : Moment := ⟨date 9 1, 0⟩

private def machine : Context := ⟨⟨"Pumpwerk P", .movable⟩, "B", "E", review, .yes, onDay 1 1, .yes⟩

private def field : Context := { machine with thing := ⟨"Landwirtschaftliches Grundstück G", .land⟩ }

private def need (c : Context) : Expenditure :=
  let atExpense := onDay 1 2
  let h : OwnershipClaims.Context := ⟨c.thing, c.owner, c.claimant, c.asOf, .yes⟩
  let snap : OwnershipClaims.Snapshot := ⟨h.position, atExpense, .yes, .yes, .yes⟩
  let possession : OwnershipClaims.PossessionHistory :=
    ⟨h.position, onDay 1 1, .yes, onDay 1 1, .yes, .absent, .no, ⟨.absent, .no⟩⟩
  { historical := h, incurred := ⟨"Verwendung X", atExpense, snap⟩, possession, amountCent := 1000,
    recognizedUseOfFunds := .yes, kind := .ordinaryWork, necessary := .yes, ordinaryMaintenance := .no,
    usesRemainedWithPossessor := .no, extraordinaryBurden := .no, chargedToPrincipalValue := .no }

private def ordinary : Dossier := { expense := need machine }

private def ordinaryField : Dossier := { expense := need field }

private def everydayKeptUse : Dossier :=
  { expense := { need machine with ordinaryMaintenance := .yes, usesRemainedWithPossessor := .yes } }

private def litigationBeforeExpense : Dossier :=
  { ordinary with
    expense := { ordinary.expense with
      possession := { ordinary.expense.possession with litigation := ⟨.occurred ⟨date 1 1, 35⟩, .yes⟩ } }
    mandate := ⟨some 800, .yes⟩ }

private def knowledgeBeforeExpense : Dossier :=
  { ordinary with
    expense := { ordinary.expense with
      possession := { ordinary.expense.possession with
        knowledge := .occurred ⟨date 1 1, 60⟩
        actuallyLearnedLackOfRight := .yes } }
    mandate := ⟨some 800, .yes⟩ }

private def burdenKept : Dossier :=
  { expense := { need field with
      kind := .burden "Last L" .yes
      necessary := .no
      usesRemainedWithPossessor := .yes
      extraordinaryBurden := .no } }

private def capitalBurden : Dossier :=
  { burdenKept with expense := { burdenKept.expense with extraordinaryBurden := .yes, chargedToPrincipalValue := .yes } }

private def burdenUnderMandate (d : Dossier) : Dossier :=
  { d with
    expense := { d.expense with
      possession := { d.expense.possession with litigation := ⟨.occurred ⟨date 1 1, 35⟩, .yes⟩ } }
    mandate := ⟨some 600, .yes⟩ }

private def useful : Dossier :=
  { expense := { need machine with necessary := .no }, useful := some ⟨onDay 4 1, .yes, onDay 4 1, 11600, 11000, .yes⟩ }

private def planting : Dossier :=
  { expense := { need field with kind := .agriculture, necessary := .no },
    farming := some ⟨"Noch verbundene Ernte H", .yes, .yes, .yes, onDay 9 15, onDay 10 1, .yes, 800, 700, .yes⟩ }

private def successor : Context := { machine with claimant := "N" }

private def boughtLater : Context := { machine with owner := "K", ownerAcquired := onDay 2 3 }

private def predecessorClaim : Dossier :=
  { ordinary with succession := some ⟨"B", onDay 2 1, .yes, .yes⟩ }

private def attachment : Removal :=
  { component := ⟨"Motor M", .movable⟩, principalThing := machine.thing.id, installed := onDay 1 2,
    occupantInstalledIt := .yes, essentialWhenInstalled := .yes, costStatus := .establishedOrdinaryCostExclusion .no,
    beneficialOnSeparation := .yes, actualCompensation := .absent,
    ownerHoldsThingNow := .yes, estimatedDamageFromRemoval := .yes, security := .absent,
    removed := .absent, appropriation := .absent }

private def detached : Removal :=
  { attachment with
    security := onDay 3 1
    securityLegallySufficient := .yes
    removed := onDay 3 3
    lawfulSeparation := .yes
    appropriation := onDay 3 4
    lawfullyAppropriated := .yes }

private def paidPart (amount : Nat) : Removal :=
  { attachment with
    valueOfSeparatedPartToClaimant := some 600
    paidAmountCent := some amount
    actualCompensation := onDay 2 1
    assessmentAndPaymentQualify := .yes }

private def detachedWithPayment (payment : Observation) : Removal :=
  { detached with
    valueOfSeparatedPartToClaimant := some 600
    paidAmountCent := some 600
    actualCompensation := payment
    assessmentAndPaymentQualify := .yes }

private def procedure (c : Context) : Procedure :=
  { claim := ⟨c.position, (need c).incurred.id, .necessary⟩,
    currentlyHoldsThing := .yes, controlThroughIntentionalTort := .no, satisfaction := .absent,
    ownerRegained := .absent, expressApproval := .absent, offeredWithReservation := .absent, acceptedOffer := .absent,
    ownerGaveBack := .absent, releasedToOwner := .absent, assertedInCourt := .absent,
    protectionTime := .ordinaryCalendar, purpose := .other }

private def recovered (c : Context) : Procedure :=
  { procedure c with currentlyHoldsThing := .no, ownerRegained := onDay 1 31, recoveryConcernsThing := .yes }

private def released (c : Context) : Procedure :=
  { recovered c with releasedToOwner := onDay 1 31, releaseConcernsThing := .yes }

private def reserved : Procedure :=
  { procedure machine with
    offeredWithReservation := onDay 2 2
    reservationConcernsClaim := .yes
    acceptedOffer := onDay 2 3
    acceptanceConcernsThisOffer := .yes
    currentlyHoldsThing := .no }

private def returned : Procedure := { recovered machine with ownerGaveBack := onDay 2 5, returnConcernsThing := .yes }

private def satisfied : Procedure := { procedure machine with satisfaction := onDay 2 2, claimFullySatisfied := .yes }

private def rescheduled : Procedure := { released machine with protectionTime := .adjusted (date 4 15) }

private def requestRound : RequestRound :=
  ⟨onDay 2 1, some 1000, .yes, .known (date 3 1), .absent, .no⟩

private def request (c : Context) : Realization := ⟨procedure c, .yes, requestRound, .absent, none, .no, none⟩

private def contested : Realization :=
  { request machine with first := { requestRound with disputed := onDay 2 15, disputeConcernsClaim := .yes } }

private def renewed : Realization :=
  { contested with
    finalDetermination := onDay 3 8
    finalAmountCent := some 800
    decisionEstablishesThisAmount := .yes
    renewed := some ⟨onDay 3 15, some 800, .yes, .known (date 4 1), .absent, .no⟩ }

private def timelyApproval : Realization :=
  { request machine with
    procedure := { procedure machine with expressApproval := onDay 2 28, approvalConcernsExpense := .yes } }

private def approvedRenewal : Realization :=
  { renewed with procedure := { renewed.procedure with expressApproval := onDay 3 20, approvalConcernsExpense := .yes } }

private def supportedAmount (c : Context) (d : Dossier) (basis : ClaimBasis) : Option Nat :=
  ((expenseClaims c d).find? fun b => b.outcome.basis == basis && b.supported).bind (·.outcome.amountCent)

theorem ordinaryAndHeightenedNecessaryExpensesChecked :
    supportedAmount machine ordinary .necessary = some 1000 ∧
    supportedAmount machine everydayKeptUse .necessary = none ∧
    has (expenseRules machine everydayKeptUse) "994-ordinary-maintenance-exclusion" = true ∧
    supportedAmount machine litigationBeforeExpense .necessary = none ∧
    supportedAmount machine litigationBeforeExpense .management = some 800 ∧
    supportedAmount machine knowledgeBeforeExpense .management = some 800 ∧
    unresolved (expenseClaims machine { litigationBeforeExpense with mandate := {} }) "994-expenses-after-heightened-liability" = true := by decide

theorem retainedBurdenRequiresBothCharacteristics :
    has (expenseRules field burdenKept) "995-burden-is-necessary-expense" = true ∧
    has (expenseRules field burdenKept) "995-burden-excluded-during-retention" = true ∧
    supportedAmount field burdenKept .necessary = none ∧
    supportedAmount field capitalBurden .necessary = some 1000 ∧
    supportedAmount field (burdenUnderMandate burdenKept) .management = none ∧
    supportedAmount field (burdenUnderMandate capitalBurden) .management = some 600 ∧
    supportedAmount field { capitalBurden with expense := { capitalBurden.expense with chargedToPrincipalValue := .no } }
      .necessary = none := by decide

theorem usefulValueAndCultivationAreLimitedAtTheirOwnTimes :
    supportedAmount machine useful .useful = some 600 ∧
    unresolved (expenseClaims machine { useful with useful := useful.useful.map fun v => { v with assessedAt := onDay 3 1 } })
      "996-useful-expenses" = true ∧
    supportedAmount machine { useful with useful := useful.useful.map fun v => { v with valueWithUseCent := v.valueWithoutUseCent } }
      .useful = none ∧
    supportedAmount machine { useful with expense := { useful.expense with possession := knowledgeBeforeExpense.expense.possession } }
      .useful = none ∧
    supportedAmount field planting .cultivation = some 700 ∧
    supportedAmount field { planting with farming := planting.farming.map fun f => { f with fruitNotYetSeparated := .no } }
      .cultivation = none := by decide

theorem removalPermissionRestorationSecurityAndPaymentChecked :
    has (removalRules machine attachment) "997-right-to-sever-and-appropriate" = true ∧
    has (removalRules machine attachment) "997-258-security" = true ∧
    has (removalRules machine attachment) "997-258-permit-removal" = false ∧
    has (removalRules machine detached) "997-258-permit-removal" = true ∧
    has (removalRules machine detached) "997-258-restore-after-removal" = true ∧
    has (removalRules machine detached) "997-acquired-separated-component" = true ∧
    has (removalRules machine (paidPart 599)) "997-right-to-sever-and-appropriate" = true ∧
    has (removalRules machine (paidPart 600)) "997-compensated-value-blocks" = true ∧
    has (removalRules machine { attachment with beneficialOnSeparation := .no }) "997-right-to-sever-and-appropriate" = false ∧
    has (removalRules machine { attachment with costStatus := .fromAssociatedExpense everydayKeptUse.expense .yes })
      "997-ordinary-maintenance-blocks" = true := by decide

set_option maxRecDepth 8192 in
theorem priorValueCompensationBarsSeparationWithoutBackwardEffect :
    has (removalRules machine (detachedWithPayment (onDay 2 1))) "997-compensated-value-blocks" = true ∧
    has (removalRules machine (detachedWithPayment (onDay 2 1))) "997-acquired-separated-component" = false ∧
    has (removalRules machine (detachedWithPayment (onDay 3 6))) "997-acquired-separated-component" = true ∧
    has (removalRules machine (detachedWithPayment (onDay 3 6))) "997-compensated-value-blocks" = false ∧
    unresolved (removalRules machine (detachedWithPayment (onDay 3 3))) "997-acquired-separated-component" = true := by decide

theorem predecessorAndNewOwnerAreDifferentConsistentPositions :
    has (expenseRules successor predecessorClaim) "999-predecessor-scope" = true ∧
    supportedAmount successor predecessorClaim .necessary = some 1000 ∧
    supportedAmount successor { predecessorClaim with succession := predecessorClaim.succession.map fun s =>
      { s with predecessorWouldHaveClaimOnReturn := .no } } .necessary = none ∧
    has (expenseRules boughtLater ordinary) "999-subsequent-owner" = true ∧
    supportedAmount boughtLater ordinary .necessary = some 1000 := by decide

theorem retentionApprovalAndReacquisitionRemainSeparate :
    has (procedureRules machine ordinary (procedure machine)) "1000-retention-until-satisfaction" = true ∧
    has (procedureRules machine ordinary (procedure machine)) "1001-enforceable-claim" = false ∧
    has (procedureRules machine ordinary satisfied) "1000-retention-until-satisfaction" = false ∧
    has (procedureRules machine ordinary { procedure machine with controlThroughIntentionalTort := .yes })
      "1000-retention-excluded" = true ∧
    has (procedureRules machine ordinary (recovered machine)) "1001-enforceable-claim" = true ∧
    has (procedureRules machine ordinary returned) "1001-return-releases-claim" = true ∧
    has (procedureRules machine ordinary reserved) "1001-reserved-acceptance-approval" = true ∧
    has (procedureRules machine ordinary { reserved with acceptanceConcernsThisOffer := .no })
      "1001-reserved-acceptance-approval" = false := by decide

set_option maxRecDepth 8192 in
theorem claimExpiryUsesSeparateCalendarPeriods :
    (expenseExpiryBoundary machine (released machine)).observation.when?.map Moment.display = (onDay 3 1).when?.map Moment.display ∧
    (expenseExpiryBoundary field (released field)).observation.when?.map Moment.display = (onDay 8 1).when?.map Moment.display ∧
    has (procedureRules machine ordinary (recovered machine)) "1002-expiry" = false ∧
    has (procedureRules machine ordinary (released machine)) "1002-expiry" = true ∧
    has (procedureRules { field with asOf := ⟨date 7 31, 0⟩ } ordinaryField (released field)) "1002-expiry" = false ∧
    has (procedureRules field ordinaryField (released field)) "1002-expiry" = true ∧
    has (procedureRules machine ordinary { released machine with
      assertedInCourt := onDay 2 28
      assertionConcernsClaim := .yes }) "1002-expiry" = false ∧
    has (procedureRules { machine with asOf := ⟨date 3 15, 0⟩ } ordinary rescheduled) "1002-expiry" = false ∧
    has (procedureRules machine ordinary rescheduled) "1002-expiry" = true ∧
    unresolved (procedureRules machine ordinary { released machine with protectionTime := .unknown }) "1002-expiry" = true := by decide

set_option maxRecDepth 8192 in
theorem satisfactionRoutesRequireTheirOwnDemandAndApproval :
    has (realizationRules machine ordinary (request machine)) "1003-first-realization" = true ∧
    has (realizationRules field ordinaryField (request field)) "1003-first-realization" = true ∧
    has (realizationRules machine ordinary timelyApproval) "1003-first-realization" = false ∧
    has (realizationRules machine ordinary timelyApproval) "1003-approval-bars-realization" = true ∧
    has (realizationRules machine ordinary contested) "1003-first-realization" = false ∧
    has (realizationRules machine ordinary contested) "1003-contest-requires-renewal" = true ∧
    has (realizationRules machine ordinary renewed) "1003-realization-after-renewal" = true ∧
    has (realizationRules machine ordinary approvedRenewal) "1003-renewed-approval-bars-realization" = true ∧
    has (realizationRules machine ordinary approvedRenewal) "1003-realization-after-renewal" = false := by decide

private def demo (id description : String) (c : Context) (rules : List (Branch String)) : PackageCase :=
  { id, description, findings := rules, asOf := c.asOf.tick?,
    issues := ["Geprüft sind die bezeichnete Sache, die Verwendung und das konkrete Anspruchsverhältnis. Andere Kostengründe und die tatsächliche Durchführung einer Verwertung sind eigenständige Fragen."] }

def package : Package where
  id := "ownership-expense-claims"
  title := "§§ 994–1003 BGB: Verwendungen, Wegnahme und Sicherung des Verwendungsersatzes"
  cases := [
    demo "V-994-NECESSARY" "B nimmt am Pumpwerk vor Rechtshängigkeit und vor Haftungsbeginn eine notwendige Reparatur vor. Die belegten Kosten betragen zehn Euro." machine
      (expenseRules machine ordinary),
    demo "V-994-ORDINARY-RETAINED" "Dem Besitzer verbleiben während der Verwendung die Nutzungen. Geprüft sind gewöhnliche Erhaltungskosten." machine
      (expenseRules machine everydayKeptUse),
    demo "V-994-AFTER-LITIGATION" "Die notwendige Verwendung erfolgt nach Rechtshängigkeit. Als rechtlich belegter Ersatz aus Geschäftsführung ohne Auftrag stehen acht Euro fest." machine
      (expenseRules machine litigationBeforeExpense),
    demo "V-994-AFTER-KNOWLEDGE" "Der Besitzer erfährt vor der notwendigen Verwendung tatsächlich von der fehlenden Besitzberechtigung. Der Ersatz ist nach den Vorschriften über Geschäftsführung ohne Auftrag rechtlich beurteilt." machine
      (expenseRules machine knowledgeBeforeExpense),
    demo "V-994-MANDATE-OPEN" "Die Verwendung liegt nach Rechtshängigkeit. Ob die einschlägigen Voraussetzungen der Geschäftsführung ohne Auftrag erfüllt sind, bleibt offen." machine
      (expenseRules machine { litigationBeforeExpense with mandate := {} }),
    demo "V-995-ORDINARY-BURDEN" "B trägt eine gewöhnliche Last des Grundstücks in der Zeit, für welche ihm die Nutzungen verbleiben." field
      (expenseRules field burdenKept),
    demo "V-995-CAPITAL-BURDEN" "Während verbleibender Nutzungen bezahlt B eine außerordentliche Last des Stammwerts des Grundstücks." field
      (expenseRules field capitalBurden),
    demo "V-995-NOT-CAPITAL" "Die Last ist außerordentlich. Sie ist ausdrücklich nicht auf den Stammwert des Grundstücks gelegt." field
      (expenseRules field { capitalBurden with expense := { capitalBurden.expense with chargedToPrincipalValue := .no } }),
    demo "V-995-BURDEN-AFTER-LITIGATION" "Die gewöhnliche Last betrifft eine Zeit verbleibender Nutzungen. Die Zahlung selbst erfolgt erst nach Rechtshängigkeit." field
      (expenseRules field (burdenUnderMandate burdenKept)),
    demo "V-996-INCREASE" "B hat zehn Euro für eine nicht notwendige Verbesserung aufgewendet. Bei Wiedererlangung beträgt die fortbestehende, zurechenbare Werterhöhung sechs Euro." machine
      (expenseRules machine useful),
    demo "V-996-TIME-MISMATCH" "Die Beurteilung einer möglichen Werterhöhung liegt nur für einen früheren Zeitpunkt vor. Der Wert bei Wiedererlangung ist offen." machine
      (expenseRules machine { useful with useful := useful.useful.map fun v => { v with assessedAt := onDay 3 1 } }),
    demo "V-996-NO-REMAINING-INCREASE" "Am maßgeblichen Tag der Wiedererlangung ist keine Werterhöhung mehr vorhanden." machine
      (expenseRules machine { useful with useful := useful.useful.map fun v => { v with valueWithUseCent := v.valueWithoutUseCent } }),
    demo "V-997-SECURITY" "B hat den wesentlichen Bestandteil selbst verbunden. Bei geplanter Wegnahme kann der Eigentümer Sicherheit für den festgestellten Schaden verlangen." machine
      (removalRules machine attachment),
    demo "V-997-DETACHED" "Der Bestandteil ist nach Sicherheitsleistung rechtmäßig abgetrennt und danach angeeignet. Wiederherstellung und Erwerb werden an ihren jeweiligen Ereignissen geprüft." machine
      (removalRules machine detached),
    demo "V-997-PAID-VALUE" "Gezahlt sind sechs Euro. Der belegte Wert des Bestandteils für den Besitzer nach Abtrennung beträgt ebenfalls sechs Euro." machine
      (removalRules machine (paidPart 600)),
    demo "V-997-PAYMENT-BEFORE-DETACHMENT" "Der volle Wert ist vor der Abtrennung erstattet. Die Akte bezeichnet die Abtrennung dennoch als rechtmäßige Ausübung des Wegnahmerechts. Die belegte frühere Zahlung sperrt die Aneignung über § 997." machine
      (removalRules machine (detachedWithPayment (onDay 2 1))),
    demo "V-997-PAYMENT-AFTER-DETACHMENT" "Abtrennung und Aneignung sind rechtmäßig erfolgt. Der volle Wert wird erst danach gezahlt. Die spätere Zahlung ändert die zeitlich frühere Rechtsfolge nicht." machine
      (removalRules machine (detachedWithPayment (onDay 3 6))),
    demo "V-997-PAYMENT-TIMING-OPEN" "Vollständige Werterstattung und Abtrennung sind für denselben Zeitwert erfasst. Ihre genaue Reihenfolge bleibt ungeklärt." machine
      (removalRules machine (detachedWithPayment (onDay 3 3))),
    demo "V-997-LOWER-PAYMENT" "Die tatsächliche Zahlung liegt einen Cent unter dem belegten Wert des Bestandteils nach Abtrennung." machine
      (removalRules machine (paidPart 599)),
    demo "V-997-NO-BENEFIT" "Die Abtrennung bringt dem Besitzer nach den festgestellten Umständen keinen Nutzen." machine
      (removalRules machine { attachment with beneficialOnSeparation := .no }),
    demo "V-997-MAINTENANCE-EXCLUSION" "Verbindung und zugeordnete Ausgabe bilden denselben Vorgang. Die Verwendung fällt unter den Ausschluss gewöhnlicher Erhaltungskosten bei verbleibenden Nutzungen." machine
      (removalRules machine { attachment with costStatus := .fromAssociatedExpense everydayKeptUse.expense .yes }),
    demo "V-998-CROP-COSTS" "Das landwirtschaftliche Grundstück ist herauszugeben. Zehn Euro sind ausgegeben, acht Euro entsprechen ordnungsmäßiger Wirtschaft und der Wert der noch verbundenen Ernte beträgt sieben Euro." field
      (expenseRules field planting),
    demo "V-998-CROP-SEPARATED" "Die konkrete Ernte ist zum Prüfzeitpunkt bereits getrennt." field
      (expenseRules field { planting with farming := planting.farming.map fun f => { f with fruitNotYetSeparated := .no } }),
    demo "V-999-PREDECESSOR" "Der heutige Anspruchsteller ist Rechtsnachfolger des verwendenden Vorbesitzers. Dessen hypothetischer Ersatzanspruch ist im selben Umfang festgestellt." successor
      (expenseRules successor predecessorClaim),
    demo "V-999-NEW-OWNER" "Der jetzige Eigentümer erwirbt die Sache erst nach der dokumentierten notwendigen Verwendung des Besitzers." boughtLater
      (expenseRules boughtLater ordinary),
    demo "V-1000-RETENTION" "Der festgestellte Anspruch ist unbefriedigt. B hat die Sache noch. Der Eigentümer hat sie noch nicht wiedererlangt und keine Genehmigung erteilt." machine
      (procedureRules machine ordinary (procedure machine)),
    demo "V-1000-CLAIM-SATISFIED" "Der bezeichnete Verwendungsanspruch ist vollständig befriedigt. B hält die Sache noch im Besitz." machine
      (procedureRules machine ordinary satisfied),
    demo "V-1000-INTENTIONAL-TORT" "B hat die Sache nach der rechtlichen Fallfeststellung durch eine vorsätzlich begangene unerlaubte Handlung erlangt." machine
      (procedureRules machine ordinary { procedure machine with controlThroughIntentionalTort := .yes }),
    demo "V-1001-RECOVERY" "Der Eigentümer hat die Sache wiedererlangt. Eine Herausgabe durch den Besitzer als Auslöser des § 1002 ist ausdrücklich verneint." machine
      (procedureRules machine ordinary (recovered machine)),
    demo "V-1001-RESERVED-ACCEPTANCE" "Der Eigentümer nimmt die zuvor unter Anspruchsvorbehalt angebotene Sache an." machine
      (procedureRules machine ordinary reserved),
    demo "V-1001-RETURNED" "Der Eigentümer gibt die wiedererlangte Sache vor Genehmigung an den Besitzer zurück." machine
      (procedureRules machine ordinary returned),
    demo "V-1002-ONE-MONTH" "Der Besitzer gibt die bewegliche Sache am 31. Januar heraus. Am 1. März ist die Monatsfrist abgelaufen. Frühere Geltendmachung und Genehmigung fehlen ausdrücklich." { machine with asOf := ⟨date 3 1, 0⟩ }
      (procedureRules { machine with asOf := ⟨date 3 1, 0⟩ } ordinary (released machine)),
    demo "V-1002-SIX-MONTHS" "Der Besitzer gibt das Grundstück am 31. Januar heraus. Die sechsmonatige Frist beginnt an diesem Ereignis. Eine gerichtliche Geltendmachung oder Genehmigung liegt nicht vor." field
      (procedureRules field ordinaryField (released field)),
    demo "V-1002-PROTECTED" "Die Erlöschensgrenze im Fall der beweglichen Sache ist wegen einschlägiger Schutzvorschriften rechtlich bestimmt verschoben. Am 15. März ist die angepasste Frist noch nicht abgelaufen." { machine with asOf := ⟨date 3 15, 0⟩ }
      (procedureRules { machine with asOf := ⟨date 3 15, 0⟩ } ordinary rescheduled),
    demo "V-1002-PROTECTION-OPEN" "Der Herausgabezeitpunkt steht fest. Ob die Schutzvorschriften die Erlöschensgrenze verschieben, bleibt offen." machine
      (procedureRules machine ordinary { released machine with protectionTime := .unknown }),
    demo "V-1003-MOVABLE" "Der Eigentümer hat auf die wirksame bezifferte Aufforderung bis Fristablauf weder rechtzeitig genehmigt noch bestritten. Geprüft ist die rechtliche Befugnis zur Befriedigung aus der beweglichen Sache." machine
      (realizationRules machine ordinary (request machine)),
    demo "V-1003-LAND" "Der noch nicht befriedigte Anspruch betrifft eine Verwendung auf ein Grundstück. Die angemessene Erklärungsfrist ist ohne Genehmigung oder Bestreiten abgelaufen." field
      (realizationRules field ordinaryField (request field)),
    demo "V-1003-TIMELY-APPROVAL" "Der Eigentümer genehmigt die Verwendung vor Ende der angemessenen Frist." machine
      (realizationRules machine ordinary timelyApproval),
    demo "V-1003-CONTESTED" "Der Eigentümer bestreitet den Anspruch innerhalb der ersten Frist. Die rechtskräftige Betragsfeststellung und erneute Aufforderung liegen noch nicht vor." machine
      (realizationRules machine ordinary contested),
    demo "V-1003-RENEWED" "Auf rechtzeitiges Bestreiten folgen die rechtskräftige Betragsfeststellung und die erneute Aufforderung mit zutreffendem Betrag. Die neue Frist verstreicht." machine
      (realizationRules machine ordinary renewed),
    demo "V-1003-RENEWED-APPROVAL" "Der Eigentümer genehmigt die Verwendung innerhalb der erneuten angemessenen Frist." machine
      (realizationRules machine ordinary approvedRenewal)]

end GermanLegalLean.BGB.OwnershipExpenseClaims
