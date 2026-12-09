import GermanLegalLean.Statutes.BGB.DamageCompensation
import GermanLegalLean.Statutes.BGB.SecurityPerformance
import GermanLegalLean.Statutes.BGB.OwnershipExpenseClaims

namespace GermanLegalLean.BGB.ReimbursementAndRemoval

open PerformanceBreach (Occurrence Record)
open Obligations (Datum)
open DamageCompensation (DamageRef Matter)

abbrev assignmentSource := "bgb.255.1.compensation-against-assignment-of-third-party-claims"
abbrev moneySource := "bgb.256.1.interest-from-money-expenditure"
abbrev valueSource := "bgb.256.1.interest-on-replacement-value"
abbrev retentionSource := "bgb.256.2.no-interest-while-use-or-fruits-retained-without-compensation"
abbrev releaseSource := "bgb.257.1.release-from-purpose-related-liability"
abbrev securityInLieuSource := "bgb.257.2.security-instead-of-release-before-maturity"
abbrev restoreSource := "bgb.258.1.restore-after-removal-at-own-expense"
abbrev permitSource := "bgb.258.2.permission-after-acquisition-of-possession"
abbrev removalSecuritySource := "bgb.258.2.refusal-until-security-for-removal-damage"

private def premise (source label : String) (value : Evidence) : Guard := .fact label value [source]
private def finding (id source subject outcome : String) (condition : Guard) (atTime : Option Tick := none) : Branch String :=
  ⟨id, [source], subject, outcome, condition, if condition.established then atTime else none⟩

inductive LostPosition where
  | thing (id : String) | right (id : String) | other | unknown | disputed
  deriving Repr

def LostPosition.identified (position : LostPosition) : Guard :=
  match position with
  | .thing id | .right id => .check "Genau die verlorene Sache oder das verlorene Recht ist bezeichnet" !id.isEmpty
  | .other => Guard.bottom
  | .unknown => premise assignmentSource "Rechtlich einschlägiger Verlustgegenstand ist offen" .unknown
  | .disputed => premise assignmentSource "Rechtlich einschlägiger Verlustgegenstand ist streitig" .disputed

inductive ThirdClaimGround where
  | ownership (thing : String) | lostRight (right : String) | unrelated | unknown | disputed
  deriving Repr

def ThirdClaimGround.matches (ground : ThirdClaimGround) (lost : LostPosition) : Guard :=
  match ground, lost with
  | .ownership a, .thing b | .lostRight a, .right b => .check "Drittanspruch stützt sich auf Eigentum an dieser Sache oder dieses verlorene Recht" (a == b)
  | .disputed, _ | _, .disputed => premise assignmentSource "Grundlage des bezeichneten Drittanspruchs ist streitig" .disputed
  | .unknown, _ | _, .unknown => premise assignmentSource "Anspruchsgrundlage in Bezug auf den Verlustgegenstand" .unknown
  | _, _ => .check "Drittanspruch hat einen anderen Rechtsgrund" false

structure AssignmentAct where
  damage : DamageRef
  thirdClaim : String
  formerCreditor : String
  newCreditor : String
  thirdDebtor : String
  act : Occurrence
  legallyEffective : Evidence := .unknown
  deriving Repr

structure ThirdClaim where
  damage : DamageRef
  claim : String
  against : String
  heldBy : String
  ground : ThirdClaimGround
  ownedAndLegallySubsistingAtRelevantPoint : Evidence := .unknown
  legallyTransferable : Evidence := .unknown
  transferred : Record AssignmentAct := {}
  qualifiesAsConcurrentOffer : Evidence := .unknown
  deriving Repr

structure AssignmentCase where
  matter : Matter
  lost : LostPosition
  actualLossRequiresCompensation : Evidence := .unknown
  thirdClaims : List ThirdClaim := []
  thirdClaimsComplete : Evidence := .unknown
  deriving Repr

def AssignmentCase.scope (f : AssignmentCase) : Guard := .all [f.matter.scope assignmentSource, f.lost.identified,
  premise assignmentSource "Schadensersatz wird für den Verlust genau dieser Sache oder dieses Rechts geschuldet"
    f.actualLossRequiresCompensation]

def ThirdClaim.qualifies (claim : ThirdClaim) (f : AssignmentCase) : Guard := .all [
  .check "Der Drittanspruch gehört zu genau diesem Schadensereignis, Verlust und Ersatzberechtigten"
    (claim.damage == f.matter.ref && claim.heldBy == f.matter.ref.injured && !claim.claim.isEmpty && claim.claim != f.matter.ref.claim),
  .check "Der Schuldner des Drittanspruchs ist ein Dritter in dieser Schadensersatzbeziehung"
    (!claim.against.isEmpty && claim.against != f.matter.ref.liable && claim.against != f.matter.ref.injured),
  claim.ground.matches f.lost,
  premise assignmentSource "Anspruch steht dem Ersatzberechtigten zum maßgeblichen Zeitpunkt vor etwaiger Abtretung zu"
    claim.ownedAndLegallySubsistingAtRelevantPoint]

def ThirdClaim.effectiveTransfer (claim : ThirdClaim) (f : AssignmentCase) : Guard :=
  let actual := claim.transferred.guard "Abtretung dieses Drittanspruchs an den Ersatzpflichtigen" [assignmentSource] fun t => .all [
    .check "Abtretung ist diesem Anspruch, seinen Parteien und genau dieser § 255-Beziehung zugeordnet"
      (t.damage == f.matter.ref && t.thirdClaim == claim.claim && t.formerCreditor == claim.heldBy &&
        t.newCreditor == f.matter.ref.liable && t.thirdDebtor == claim.against),
    t.act.observed f.matter.asOf "Wirksamer Abtretungsvorgang" [assignmentSource],
    .check "Abtretung liegt bei oder nach dem für § 255 geprüften Schadensereignis" (f.matter.damageAt ≤ t.act.atTime),
    premise assignmentSource "Abtretung ist nach §§ 398 ff. für diesen Drittanspruch rechtswirksam" t.legallyEffective]
  if actual.established && (claim.legallyTransferable == .no || claim.legallyTransferable == .disputed) then
    premise assignmentSource "Attestierte Abtretungswirkung und Befund zur Abtretbarkeit widersprechen sich" .disputed
  else actual

def AssignmentCase.claimRoster (f : AssignmentCase) : Guard :=
  let ids := f.thirdClaims.map (·.claim)
  if ids.eraseDups.length == ids.length then .top
  else premise assignmentSource "Mehrfache Aktenzuordnung derselben Drittanspruchs-ID muss abgeglichen werden" .disputed

def AssignmentCase.anyEligible (f : AssignmentCase) : Guard := .all [f.claimRoster, .any (
  f.thirdClaims.map (·.qualifies f) ++ [premise assignmentSource "Ein weiterer einschlägiger Drittanspruch kann bestehen"
    (absentEvidence f.thirdClaimsComplete)])]

def AssignmentCase.rules (f : AssignmentCase) : List (Branch String) :=
  let scope := f.scope
  let source := assignmentSource
  [finding "assignment-requirement-for-loss-damages" source f.matter.ref.claim
     "Für die konkret geprüfte Schadensersatzverbindlichkeit ist mindestens ein abtretungsbezogener Drittanspruch festgestellt."
     (.all [scope, f.anyEligible]),
   finding "no-assignment-requirement-on-complete-claims-record" source f.matter.ref.claim
     "Die vollständig geprüfte Drittanspruchslage ergibt für diesen Verlust keine Bedingung nach § 255."
     (.all [scope, .deny f.anyEligible])] ++ f.thirdClaims.flatMap fun claim =>
    let eligible := Guard.all [scope, f.claimRoster, claim.qualifies f]
    let transfer := claim.effectiveTransfer f
    let offer := premise source "Eine tatsächlich zurechenbare gleichzeitige Abtretung dieses Anspruchs ist ordnungsgemäß angeboten"
      claim.qualifiesAsConcurrentOffer
    [finding "particular-third-claim-covered-by-compensation-condition" source claim.claim
       "Für diesen Drittanspruch gilt der Abtretungsvorbehalt des § 255."
       eligible,
     finding "particular-assignment-already-effective" source claim.claim
       "Die Abtretung dieses konkreten Drittanspruchs an den Ersatzpflichtigen ist rechtswirksam bewirkt."
       (.all [eligible, transfer]) (claim.transferred.selected.map (·.act.atTime)),
     finding "compensation-may-be-held-pending-this-assignment" source claim.claim
       "Die Leistung kann wegen des konkreten abtretbaren Drittanspruchs bis zur Abtretung oder deren ordnungsgemäßem gleichzeitigen Angebot zurückgehalten werden."
       (.all [eligible, premise source "Dieser Anspruch ist rechtlich abtretbar" claim.legallyTransferable, .deny transfer, .deny offer])]

structure ExpenseKey where
  claim : String
  reimbursementRecipient : String
  reimbursingParty : String
  purpose : String
  deriving BEq, Repr

def ExpenseKey.bound (k : ExpenseKey) (_source : String) : Guard := .all [
  .check "Ersatzanspruch, beide Personen und konkreter Aufwandzweck sind bestimmt"
    (!k.claim.isEmpty && !k.reimbursementRecipient.isEmpty && !k.reimbursingParty.isEmpty && !k.purpose.isEmpty &&
      k.reimbursementRecipient != k.reimbursingParty)]

inductive SpentMedium where
  | cash (amountCent : Datum Nat) | otherItem (object : String) (replacementValueCent : Datum Nat)
  | unknown | disputed
  deriving Repr

def SpentMedium.isCash (medium : SpentMedium) (cash : Bool) : Evidence := match medium with
  | .cash _ => if cash then .yes else .no
  | .otherItem .. => if cash then .no else .yes
  | .unknown => .unknown | .disputed => .disputed

def SpentMedium.amount (medium : SpentMedium) : Datum Nat := match medium with
  | .cash amount | .otherItem _ amount => amount
  | .unknown => .unknown | .disputed => .disputed

inductive SpentOn where
  | item (object : String) (returnedOrOwedToReimburser : Evidence) | noObject | unknown | disputed
  deriving Repr

inductive RetainedBenefit where
  | use | fruit | neither | unknown | disputed
  deriving Repr

def RetainedBenefit.qualifies : RetainedBenefit → Evidence
  | .use | .fruit => .yes | .neither => .no | .unknown => .unknown | .disputed => .disputed

structure RetentionWindow where
  key : ExpenseKey
  object : String
  who : String
  fromTime : Tick
  untilTime : Tick
  kind : RetainedBenefit
  legallyRetainedUncompensated : Evidence := .unknown
  deriving Repr

def RetentionWindow.applies (r : RetentionWindow) (key : ExpenseKey) (object : String) (time : Tick) : Guard := .all [
  .check "Zeitraum betrifft denselben Gegenstand, dieselbe Aufwendung und den Ersatzberechtigten"
    (r.key == key && r.object == object && r.who == key.reimbursementRecipient),
  .check "Der abgefragte Zeitpunkt liegt im rechtlich bestimmten halboffenen Nutzungszeitraum"
    (r.fromTime < r.untilTime && r.fromTime ≤ time && time < r.untilTime),
  premise retentionSource "Es verbleiben Nutzungen oder Früchte des herauszugebenden Gegenstands" r.kind.qualifies,
  premise retentionSource "Die festgestellten Nutzungen oder Früchte verbleiben ohne Vergütung" r.legallyRetainedUncompensated]

structure InterestCase where
  key : ExpenseKey
  expense : Occurrence
  asOf : Tick
  legalTextApplies : Evidence := .unknown
  mustReimburseThisExpense : Evidence := .unknown
  medium : SpentMedium
  spentOn : SpentOn := .unknown
  retained : List RetentionWindow := []
  retentionHistoryComplete : Evidence := .unknown
  differentInterestRateDetermined : Evidence := .unknown
  deriving Repr

def InterestCase.base (f : InterestCase) (source : String) : Guard := .all [f.key.bound source,
  premise source "Der gepinnte Normenstand ist im maßgeblichen Zeitpunkt anwendbar" f.legalTextApplies,
  premise source "Die konkrete tatsächlich getätigte Aufwendung ist nach eigenständigem Rechtsgrund zu ersetzen"
    f.mustReimburseThisExpense,
  f.expense.observed f.asOf "Zeitpunkt der tatsächlichen Aufwendung" [source]]

def InterestCase.kind (f : InterestCase) (cash : Bool) : Guard := .all [
  premise (if cash then moneySource else valueSource) "Bezeichneter Aufwand entspricht der maßgeblichen Geld- oder Sachleistung"
    (f.medium.isCash cash),
  match f.medium with
  | .otherItem object _ => .check "Verwendeter nicht in Geld bestehender Gegenstand ist bestimmt" !object.isEmpty
  | _ => .top,
  match f.medium.amount with
  | .found paid => .check "Ein bezifferter Zinsgrundbetrag ist positiv" (0 < paid)
  | _ => .top]

def InterestCase.amountBase (f : InterestCase) : Option Nat :=
  if (f.base moneySource).established && (Guard.any [f.kind true, f.kind false]).established then f.medium.amount.value?
  else none

def InterestCase.exemptAt (f : InterestCase) (t : Tick) : Guard := match f.spentOn with
  | .noObject => Guard.bottom
  | .unknown => premise retentionSource "Ob es um einen dem Ersatzpflichtigen herauszugebenden Gegenstand geht, ist offen" .unknown
  | .disputed => premise retentionSource "Ob es um einen dem Ersatzpflichtigen herauszugebenden Gegenstand geht, ist streitig" .disputed
  | .item object returns => .all [
    premise retentionSource "Aufwendungen betreffen einen dem Ersatzpflichtigen herauszugebenden Gegenstand" returns,
    .check "Herauszugebender Gegenstand ist bezeichnet" !object.isEmpty,
    .any (f.retained.map (·.applies f.key object t) ++ [premise retentionSource
      "Ein zusätzlicher zu diesem Zeitpunkt einschlägiger Zeitraum ist nach der Nutzungsakte möglich"
      (absentEvidence f.retentionHistoryComplete)])]

def InterestCase.queryScope (f : InterestCase) (t : Tick) : Guard := .all [f.base moneySource,
  .any [f.kind true, f.kind false], .check "Zinszeitpunkt liegt bei oder nach der Aufwendung bis zum Bewertungszeitpunkt"
    (f.expense.atTime ≤ t && t ≤ f.asOf)]

def InterestCase.rules (f : InterestCase) (t : Tick) : List (Branch String) :=
  let start := f.expense.atTime
  let scope := f.queryScope t
  let exception := f.exemptAt t
  let payable := Guard.all [scope, .deny exception]
  let baseText := f.amountBase.map (fun n => s!"{n} Cent") |>.getD "offen"
  let statutoryRate := Obligations.defaultInterestRule {
    obligation := ⟨f.key.claim, ⟨f.key.reimbursementRecipient, f.key.reimbursingParty⟩, .yes⟩
    bearsInterestUnderLawOrTransaction := .yes
    differentRateIsDetermined := f.differentInterestRateDetermined
  }
  [finding "interest-origin-money-expense" moneySource f.key.claim
      (s!"Der gezahlte Geldbetrag ist grundsätzlich ab Aufwand zu verzinsen. Bemessungsgrundlage {baseText}.")
      (.all [f.base moneySource, f.kind true]) (some start),
   finding "interest-origin-noncash-replacement-value" valueSource f.key.claim
      (s!"Der zu zahlende Wertersatz ist grundsätzlich ab tatsächlicher Sachaufwendung zu verzinsen. Bemessungsgrundlage {baseText}.")
      (.all [f.base valueSource, f.kind false]) (some start),
   finding "interest-exception-at-reference-time" retentionSource f.key.claim
      "Für den Zeitpunkt in der belegten Zeit unvergütet verbleibender Nutzungen oder Früchte sind keine Zinsen zu entrichten."
      (.all [scope, exception]) (some t),
   finding "interest-payable-at-reference-time" retentionSource f.key.claim
      "Für diesen Zeitpunkt greift die Ausnahme zu unvergütet verbleibenden Nutzungen oder Früchten nicht ein."
      payable (some t),
   { statutoryRate with
     sources := [Obligations.fourPercentSource, moneySource, valueSource]
     guard := .all [payable, statutoryRate.guard]
     eventAt := if payable.established && statutoryRate.supported then some t else none }]

inductive Maturity where
  | atTime (when : Tick) (legallyFixed : Evidence)
  | notYetThrough (when : Tick) (legallyVerified : Evidence)
  | dueBy (when : Tick) (legallyVerified : Evidence)
  | unknown | disputed
  deriving Repr

def Maturity.notYet (m : Maturity) (t : Tick) : Guard :=
  let source := securityInLieuSource
  let openDue := premise source "Rechtlich einschlägiger Fälligkeitsstand zu diesem Zeitpunkt ist offen" .unknown
  let observed (label : String) (verified : Evidence) (condition : Guard) : Guard :=
    if verified == .yes then condition else .any [premise source label verified, openDue]
  match m with
  | .atTime when verified => observed "Fälligkeitszeitpunkt ist rechtlich bestimmt" verified
      (.check "Die Verbindlichkeit ist zu diesem Zeitpunkt noch nicht fällig" (t < when))
  | .notYetThrough when verified => observed "Noch nicht eingetretene Fälligkeit ist rechtlich belegt" verified
      (if t ≤ when then .top else openDue)
  | .dueBy when verified => observed "Bereits eingetretene Fälligkeit ist rechtlich belegt" verified
      (if when ≤ t then .bottom else openDue)
  | .unknown => openDue
  | .disputed => premise source "Fälligkeit dieser Drittverbindlichkeit ist streitig" .disputed

structure OutstandingDebt where
  key : ExpenseKey
  debt : String
  thirdCreditor : String
  assumption : Occurrence
  madeForThisPurpose : Evidence := .unknown
  legallyEffective : Evidence := .unknown
  stillOutstandingAtAssessment : Evidence := .unknown
  maturity : Maturity := .unknown
  deriving Repr

def OutstandingDebt.scope (debt : OutstandingDebt) (key : ExpenseKey) (through : Tick) : Guard := .all [
  .check "Eingegangene Verbindlichkeit gehört genau zu dieser Ersatz- und Zweckbeziehung"
    (debt.key == key && !debt.debt.isEmpty && !debt.thirdCreditor.isEmpty &&
      debt.thirdCreditor != key.reimbursementRecipient && debt.thirdCreditor != key.reimbursingParty),
  debt.assumption.observed through "Konkrete Verbindlichkeit wurde eingegangen" [releaseSource],
  premise releaseSource "Verbindlichkeit ist für genau den vom Aufwendungsersatz erfassten Zweck eingegangen"
    debt.madeForThisPurpose,
  premise releaseSource "Die eingegangene Verbindlichkeit ist rechtswirksam" debt.legallyEffective,
  premise releaseSource "Drittverbindlichkeit besteht am Bewertungszeitpunkt fort" debt.stillOutstandingAtAssessment]

inductive SecurityAssessment where
  | externallyVerified (event : Occurrence) (coversRequiredHarm : Evidence)
  | fromSecurityProvisions (duty : SecurityPerformance.Duty) (medium : SecurityPerformance.Medium)
  deriving Repr

def SecurityAssessment.atTime : SecurityAssessment → Tick
  | .externallyVerified event _ => event.atTime
  | .fromSecurityProvisions duty medium => (medium.assessment duty).eventAt

inductive CollateralTarget where
  | release (key : ExpenseKey) (debt : String)
  | removal (right thing installation damage : String)
  deriving BEq, Repr

def CollateralTarget.id : CollateralTarget → String
  | .release _ debt => debt
  | .removal _ _ _ damage => damage

structure Collateral where
  secured : CollateralTarget
  provider : String
  beneficiary : String
  assessment : SecurityAssessment
  stillSufficientAtAssessment : Evidence := .unknown
  deriving Repr

def Collateral.wasGiven (s : Collateral) (secured : CollateralTarget) (provider beneficiary : String)
    (through : Tick) (source : String) : Guard :=
  .all [.check "Sicherheit dient genau der bezeichneten Verbindlichkeit oder dem bezeichneten Wegnahmeschaden"
      (s.secured == secured && !s.secured.id.isEmpty && s.provider == provider && s.beneficiary == beneficiary),
    .check "Bezeichneter Sicherungsakt liegt bis zum Bewertungszeitpunkt" (s.assessment.atTime ≤ through),
    match s.assessment with
    | .externallyVerified event covers => .all [event.observed through "Sicherheitsleistung ist tatsächlich erfolgt" [source],
        premise source "Geleistete Sicherheit ist nach einschlägigem Maßstab rechtlich ausreichend" covers]
    | .fromSecurityProvisions duty medium =>
      .all [.check "§§ 232 ff. prüfen dieselbe Sicherheit, dieselben Beteiligten und denselben Bezugszeitpunkt"
          (duty.id == secured.id && duty.giver == provider && duty.beneficiary == beneficiary && duty.asOf == through),
        match (SecurityPerformance.securityRules duty medium).find? (·.id == "amount-of-security-covered") with
        | some covered => covered.guard
        | none => premise source "Erforderliche Deckung ist nach §§ 232 ff. noch nicht geprüft" .unknown]]

def Collateral.currentlyCovers (s : Collateral) (secured : CollateralTarget) (provider beneficiary : String)
    (through : Tick) (source : String) : Guard :=
  .all [s.wasGiven secured provider beneficiary through source,
    premise source "Die geleistete Sicherheit deckt diesen Gegenstand am Bewertungszeitpunkt weiterhin" s.stillSufficientAtAssessment]

structure ReleaseCase where
  key : ExpenseKey
  asOf : Tick
  legalTextApplies : Evidence := .unknown
  expenseClaimPossibleForPurpose : Evidence := .unknown
  debt : OutstandingDebt
  security : Record Collateral := {}
  deriving Repr

def ReleaseCase.release (f : ReleaseCase) : Guard := .all [f.key.bound releaseSource,
  premise releaseSource "Der gepinnte Normenstand ist im maßgeblichen Zeitpunkt anwendbar" f.legalTextApplies,
  premise releaseSource "Für gerade diesen Zweck besteht eine rechtlich festgestellte Ersatzberechtigung"
    f.expenseClaimPossibleForPurpose,
  f.debt.scope f.key f.asOf]

def ReleaseCase.mayGiveSecurity (f : ReleaseCase) : Guard := .all [f.release, f.debt.maturity.notYet f.asOf]

def ReleaseCase.actualSecurity (f : ReleaseCase) : Guard :=
  f.security.guard "Rechtlich geeignete Sicherheitsleistung anstelle der Freistellung" [securityInLieuSource] fun s => .all [
    s.currentlyCovers (.release f.key f.debt.debt) f.key.reimbursingParty f.key.reimbursementRecipient f.asOf securityInLieuSource,
    .check "Sicherheitsleistung folgte auf die Eingehung der gesicherten Verbindlichkeit"
      (f.debt.assumption.atTime ≤ s.assessment.atTime),
    f.debt.maturity.notYet s.assessment.atTime]

def ReleaseCase.rules (f : ReleaseCase) : List (Branch String) := [
  finding "release-demand-on-purpose-related-debt" releaseSource f.debt.debt
    "Der Befreiungsanspruch für die tatsächlich eingegangene fortbestehende Schuld ist dem Grunde nach gegeben."
    f.release (some f.asOf),
  finding "security-in-lieu-before-debt-due" securityInLieuSource f.debt.debt
    "Solange diese Verbindlichkeit noch nicht fällig ist, kann der Ersatzpflichtige anstelle der Freistellung Sicherheit leisten."
    f.mayGiveSecurity (some f.asOf),
  finding "security-has-been-given-instead-of-release" securityInLieuSource f.debt.debt
    "Die für diese Drittverbindlichkeit rechtzeitig tatsächlich geleistete und ausreichende Sicherheit kann die Freistellung im gegenwärtig geprüften Zeitraum ersetzen."
    (.all [f.mayGiveSecurity, f.actualSecurity]) (f.security.selected.map (·.assessment.atTime)),
  finding "release-currently-enforceable-without-security-substitute" releaseSource f.debt.debt
    "Für die gegenwärtige Freistellung ist kein wirksam ausgeübter und noch fortwirkender Sicherheitsersatz festgestellt."
    (.all [f.release, .deny (.all [f.mayGiveSecurity, f.actualSecurity])]) (some f.asOf)]

structure RemovalKey where
  right : String
  thing : String
  installation : String
  personRemoving : String
  surrenderRecipient : String
  deriving BEq, Repr

def RemovalKey.bound (key : RemovalKey) (_source : String) : Guard := .all [
  .check "Herausgabe, bezeichnete Einrichtung und Personen sind zugeordnet"
    (!key.right.isEmpty && !key.thing.isEmpty && !key.installation.isEmpty && key.thing != key.installation &&
      !key.personRemoving.isEmpty && !key.surrenderRecipient.isEmpty && key.personRemoving != key.surrenderRecipient)]

inductive RemovalGround where
  | assessed (rightForThisInstallation : Evidence)
  | under997 (context : OwnershipExpenseClaims.Context) (removal : OwnershipExpenseClaims.Removal)
  deriving Repr

def RemovalGround.applies (r : RemovalGround) (key : RemovalKey) (t : Tick) : Guard := match r with
  | .assessed e => premise permitSource "Wegnahmerecht aus eigenständigem Rechtsgrund für genau diese Einrichtung" e
  | .under997 c input => .all [
    .check "§ 997 ist für dieselbe Hauptsache, Einrichtung, Personen und den selben Zeitpunkt geprüft"
      (c.thing.id == key.thing && input.component.id == key.installation && c.claimant == key.personRemoving &&
        c.owner == key.surrenderRecipient && c.asOf.tick? == some t),
    match (OwnershipExpenseClaims.removalRules c input).find? (·.id == "997-right-to-sever-and-appropriate") with
    | some right => right.guard
    | none => premise permitSource "Abtrennungsrecht für diesen Bestandteil ist nicht belegt" .unknown]

structure RemovalAct where
  key : RemovalKey
  act : Occurrence
  withinExistingRemovalRight : Evidence := .unknown
  surrenderWasOwedAtRemoval : Evidence := .unknown
  deriving Repr

def RemovalAct.tookPlace (event : RemovalAct) (key : RemovalKey) (t : Tick) : Guard := .all [
  .check "Wegnahme betrifft exakt die Einrichtung und die Parteien des Herausgabeverhältnisses" (event.key == key),
  event.act.observed t "Die tatsächliche Wegnahme ist bis zum Bewertungszeitpunkt erfolgt" [restoreSource]]

def RemovalAct.valid (event : RemovalAct) (key : RemovalKey) (t : Tick) : Guard := .all [
  event.tookPlace key t,
  premise restoreSource "Der sachliche Umfang des seinerzeit bestehenden Wegnahmerechts erfasst diese Einrichtung"
    event.withinExistingRemovalRight,
  premise restoreSource "Wegnehmender war dem bezeichneten Empfänger zur Herausgabe der Hauptsache verpflichtet"
    event.surrenderWasOwedAtRemoval]

structure RecipientPossession where
  key : RemovalKey
  act : Occurrence
  legallyObtainedPossession : Evidence := .unknown
  stillPossessesAtAssessment : Evidence := .unknown
  deriving Repr

def RecipientPossession.held (possession : RecipientPossession) (key : RemovalKey) (t : Tick) : Guard := .all [
  .check "Besitzerlangung betrifft die konkrete Hauptsache und genau den Herausgabeempfänger" (possession.key == key),
  possession.act.observed t "Der Herausgabeempfänger hat Besitz an der Hauptsache erlangt" [permitSource],
  premise permitSource "Die Besitzerlangung ist rechtlich belegt" possession.legallyObtainedPossession,
  premise permitSource "Der Herausgabeempfänger ist zum Bewertungszeitpunkt weiterhin Besitzer" possession.stillPossessesAtAssessment]

structure RemovalCase where
  key : RemovalKey
  asOf : Tick
  legalTextApplies : Evidence := .unknown
  obligationToSurrender : Evidence := .unknown
  ground : RemovalGround := .assessed .unknown
  removal : Record RemovalAct := {}
  possession : Record RecipientPossession := {}
  securityId : String
  expectedDamageFromThisRemoval : Evidence := .unknown
  security : Record Collateral := {}
  deriving Repr

def RemovalCase.base (f : RemovalCase) (source : String) : Guard := .all [f.key.bound source,
  premise source "Der gepinnte Normenstand ist für den beurteilten Vorgang anwendbar" f.legalTextApplies]

def RemovalCase.removed (f : RemovalCase) : Guard :=
  f.removal.guard "Wirksame tatsächliche Ausübung genau dieses Wegnahmerechts" [restoreSource]
    (fun occurred => occurred.valid f.key f.asOf)

def RemovalCase.actualRemoval (f : RemovalCase) : Guard :=
  f.removal.guard "Tatsächliche Wegnahme der betroffenen Einrichtung" [restoreSource]
    (fun occurred => occurred.tookPlace f.key f.asOf)

def RemovalCase.permission (f : RemovalCase) : Guard := .all [f.base permitSource,
  premise permitSource "Herausgabe der Hauptsache ist dem bezeichneten Empfänger geschuldet oder hierfür schon erbracht"
    f.obligationToSurrender,
  f.ground.applies f.key f.asOf,
  f.possession.guard "Bezeichneter Herausgabeempfänger besitzt die Hauptsache" [permitSource]
    (fun possession => possession.held f.key f.asOf),
  .deny f.actualRemoval]

def RemovalCase.secured (f : RemovalCase) : Guard :=
  f.security.guard "Zugeordnete ausreichende Sicherheit für den drohenden Wegnahmeschaden" [removalSecuritySource] fun s =>
    let target := CollateralTarget.removal f.key.right f.key.thing f.key.installation f.securityId
    s.currentlyCovers target f.key.personRemoving f.key.surrenderRecipient f.asOf removalSecuritySource

def RemovalCase.damage (f : RemovalCase) : Guard :=
  let prospective := premise removalSecuritySource "Belegter Schaden kann gerade durch diese Wegnahme entstehen"
    f.expectedDamageFromThisRemoval
  if f.securityId.isEmpty && f.expectedDamageFromThisRemoval != .no then
    .all [prospective, premise removalSecuritySource "Bezeichneter Wegnahmeschaden und Sicherungsbezug fehlen" .unknown]
  else prospective

def RemovalCase.mayRefuse (f : RemovalCase) : Guard := .all [f.permission, f.damage, .deny f.secured]

def RemovalCase.rules (f : RemovalCase) : List (Branch String) := [
  finding "restore-previous-state-at-own-expense-after-removal" restoreSource f.key.thing
    "Nach der tatsächlichen Wegnahme muss der Wegnehmende die Hauptsache auf eigene Kosten in ihren vorigen Stand setzen."
    (.all [f.base restoreSource, f.removed]) (f.removal.selected.map (·.act.atTime)),
  finding "possessor-owes-removal-permission-in-principle" permitSource f.key.installation
    "Der Herausgabeempfänger muss nach belegter Besitzerlangung die noch ausstehende berechtigte Wegnahme grundsätzlich gestatten."
    f.permission (some f.asOf),
  finding "possessor-may-refuse-until-removal-damage-secured" removalSecuritySource f.key.installation
    "Der Besitzer darf die Gestattung bis zur ausreichenden Sicherheitsleistung für den mit der konkreten Wegnahme verbundenen Schaden verweigern."
    f.mayRefuse (some f.asOf),
  finding "permission-currently-enforceable-without-security-objection" permitSource f.key.installation
    "Die Gestattung der konkret anstehenden Wegnahme ist im geprüften Umfang ohne Sicherheitseinwand durchsetzbar."
    (.all [f.permission, .any [.deny f.damage, f.secured]]) (some f.asOf)]

namespace Examples

private def dated (label : String) (when : Tick) : Occurrence := ⟨label, when, .yes⟩
private def inRecord (entry : α) : Record α := ⟨some entry, .yes⟩
private def noEvent : Record α := { closed := .yes }

def damageRef : DamageRef := ⟨"Verlustschaden K", "Gitta", "Sven", "Verlust t12", "Eigentum an Bild B"⟩

def damageCase : Matter := ⟨damageRef, 12, 50, .yes,
  { subject := damageRef.claim, alreadyLiable := .yes, kind := .propertyDamage }⟩

def third : ThirdClaim := {
  damage := damageRef, claim := "Drittforderung P", against := "Tara", heldBy := damageRef.injured,
  ground := .ownership "Bild B", ownedAndLegallySubsistingAtRelevantPoint := .yes, legallyTransferable := .yes,
  transferred := noEvent, qualifiesAsConcurrentOffer := .no
}

def transfer : AssignmentAct := ⟨damageRef, third.claim, third.heldBy, damageRef.liable, third.against,
  dated "Abtretungsvertrag mit belegter Wirksamkeit" 28, .yes⟩

def assignCase : AssignmentCase := ⟨damageCase, .thing "Bild B", .yes, [third], .yes⟩

def expenseKey : ExpenseKey := ⟨"Aufwendungsersatz E", "Ada", "Bernd", "Erhaltung H"⟩

def retainedWindow : RetentionWindow := ⟨expenseKey, "Haus H", expenseKey.reimbursementRecipient, 15, 23, .use, .yes⟩

def interest : InterestCase := {
  key := expenseKey, expense := dated "Aufwendung tatsächlich erbracht" 10, asOf := 45,
  legalTextApplies := .yes, mustReimburseThisExpense := .yes, medium := .cash (.found 7500),
  spentOn := .item "Haus H" .yes, retained := [retainedWindow], retentionHistoryComplete := .yes,
  differentInterestRateDetermined := .no
}

def distinctMedium : InterestCase := { interest with medium := .otherItem "Ersatzteil P" (.found 12300) }

def liability : OutstandingDebt := ⟨expenseKey, "Werklohn W", "Dritte Daniela",
  dated "Zweckgebundene Verbindlichkeit wirksam eingegangen" 12, .yes, .yes, .yes, .atTime 35 .yes⟩

def releaseCase : ReleaseCase := ⟨expenseKey, 30, .yes, .yes, liability, noEvent⟩

def releaseCash (when : Tick := 20) : SecurityPerformance.Deposit := {
  object := "Bargeldbetrag zur Werklohnabsicherung", placed := dated "Bargeld rechtswirksam hinterlegt" when,
  concernsThisSecurity := .yes, kind := .cash (some 10000) .yes, title := .unchanged
}

def releaseCollateral : Collateral := {
  secured := .release expenseKey liability.debt,
  provider := expenseKey.reimbursingParty, beneficiary := expenseKey.reimbursementRecipient,
  assessment := .fromSecurityProvisions ⟨liability.debt, expenseKey.reimbursingParty,
    expenseKey.reimbursementRecipient, 30, some 7500, .yes⟩ (.deposit releaseCash),
  stillSufficientAtAssessment := .yes
}

def externalReleaseCollateral (when : Tick) : Collateral := { releaseCollateral with
  assessment := .externallyVerified (dated "Rechtlich ausreichende Sicherung geleistet" when) .yes }

def removalKey : RemovalKey := ⟨"Wegnahmerecht T", "Werkhalle", "Trennwand T", "Alma", "Boris"⟩

def taken : RemovalAct := ⟨removalKey, dated "Trennwand tatsächlich weggenommen" 34, .yes, .yes⟩

def inPossession : RecipientPossession := ⟨removalKey, dated "Boris erlangt Besitz an der Werkhalle" 24, .yes, .yes⟩

def removalCase : RemovalCase := {
  key := removalKey, asOf := 45, legalTextApplies := .yes, obligationToSurrender := .yes,
  ground := .assessed .yes, removal := noEvent, possession := inRecord inPossession,
  securityId := "Vernünftiger Prognoseschaden A", expectedDamageFromThisRemoval := .yes, security := noEvent
}

def removalCollateral : Collateral := ⟨.removal removalKey.right removalKey.thing removalKey.installation removalCase.securityId,
  removalKey.personRemoving, removalKey.surrenderRecipient,
  .externallyVerified (dated "Sicherheit für die Wegnahme an den Besitzer geleistet" 29) .yes, .yes⟩

private def moment (seconds : Fin 86400) : AvoidanceGrounds.Moment :=
  ⟨Std.Time.PlainDate.ofYearMonthDayClip 1970 1 1, seconds⟩

def estate997 : OwnershipExpenseClaims.Context := {
  thing := ⟨removalKey.thing, .land⟩, claimant := removalKey.personRemoving, owner := removalKey.surrenderRecipient,
  asOf := moment 45, ownerEstablished := .yes, applicable := .yes
}

def fixture997 : OwnershipExpenseClaims.Removal := {
  component := ⟨removalKey.installation, .movable⟩, principalThing := removalKey.thing,
  installed := .occurred (moment 5), occupantInstalledIt := .yes, essentialWhenInstalled := .yes,
  costStatus := .establishedOrdinaryCostExclusion .no, beneficialOnSeparation := .yes, actualCompensation := .absent
}

def branch (rules : List (Branch String)) (id : String) : Guard :=
  ((rules.find? (·.id == id)).map (·.guard)).getD Guard.bottom

private def unresolved (g : Guard) : Bool := !g.established && !g.established false

set_option maxRecDepth 8192
set_option maxHeartbeats 3200000

theorem lossConditionBindsOnlyTheRelevantThirdPartyClaims :
  assignCase.anyEligible.established ∧
  ({ assignCase with thirdClaims := [{ third with against := damageRef.liable }] }).anyEligible.established false ∧
  ({ assignCase with thirdClaims := [{ third with ground := .ownership "anderes Bild" }] }).anyEligible.established false ∧
  ({ assignCase with lost := .right "Recht R", thirdClaims := [{ third with ground := .lostRight "Recht R" }] }).anyEligible.established ∧
  unresolved ({ assignCase with thirdClaims := [], thirdClaimsComplete := .unknown }).anyEligible := by decide

theorem assignmentAndConcurrentOfferChangeOnlyTheIndependentWithholdingQuestion :
  (branch assignCase.rules "compensation-may-be-held-pending-this-assignment").established ∧
  (branch ({ assignCase with thirdClaims := [{ third with qualifiesAsConcurrentOffer := .yes }] }).rules
    "compensation-may-be-held-pending-this-assignment").established false ∧
  (branch ({ assignCase with thirdClaims := [{ third with transferred := inRecord transfer }] }).rules
    "particular-assignment-already-effective").established ∧
  (branch ({ assignCase with thirdClaims := [{ third with transferred := inRecord { transfer with thirdClaim := "andere Forderung" } }] }).rules
    "particular-assignment-already-effective").established false ∧
  unresolved (branch ({ assignCase with thirdClaims := [{ third with legallyTransferable := .no, transferred := inRecord transfer }] }).rules
    "particular-assignment-already-effective") := by decide

theorem interestUsesPaidMoneyOrReplacementValueAndItsOwnStart :
  interest.amountBase = some 7500 ∧ distinctMedium.amountBase = some 12300 ∧
  (branch (distinctMedium.rules 10) "interest-origin-noncash-replacement-value").established ∧
  (branch (interest.rules 9) "interest-payable-at-reference-time").established false ∧
  (branch (interest.rules 10) "interest-payable-at-reference-time").established ∧
  (branch (interest.rules 10) "interest-statutory-four-percent").established := by decide

theorem onlyUncompensatedBenefitFromTheReturnedObjectSuspendsInterest :
  (branch (interest.rules 15) "interest-exception-at-reference-time").established ∧
  (branch (interest.rules 23) "interest-payable-at-reference-time").established ∧
  (branch (({ interest with retained := [{ retainedWindow with kind := .fruit }] } : InterestCase).rules 16)
    "interest-exception-at-reference-time").established ∧
  (branch (({ interest with retained := [{ retainedWindow with legallyRetainedUncompensated := .no }] } : InterestCase).rules 16)
    "interest-payable-at-reference-time").established ∧
  (branch (({ interest with retained := [{ retainedWindow with object := "anderes Haus" }] } : InterestCase).rules 16)
    "interest-payable-at-reference-time").established ∧
  unresolved (branch (({ interest with retained := [], retentionHistoryComplete := .unknown } : InterestCase).rules 16)
    "interest-exception-at-reference-time") := by decide

theorem releaseRequiresPurposeAndAnEnteredOutstandingLiability :
  releaseCase.release.established ∧
  ({ releaseCase with debt := { liability with madeForThisPurpose := .no } }).release.established false ∧
  ({ releaseCase with debt := { liability with assumption := dated "Erst später eingegangen" 31 } }).release.established false ∧
  ({ releaseCase with debt := { liability with stillOutstandingAtAssessment := .no } }).release.established false ∧
  unresolved ({ releaseCase with expenseClaimPossibleForPurpose := .unknown }).release := by decide

theorem collateralMustCoverTheExactLiabilityWhileTheStatutoryChoiceApplies :
  releaseCase.mayGiveSecurity.established ∧
  (branch ({ releaseCase with security := inRecord releaseCollateral }).rules
    "security-has-been-given-instead-of-release").established ∧
  (branch ({ releaseCase with asOf := 35, security := inRecord (externalReleaseCollateral 20) }).rules
    "security-has-been-given-instead-of-release").established false ∧
  (branch ({ releaseCase with security := inRecord (externalReleaseCollateral 11) }).rules
    "security-has-been-given-instead-of-release").established false ∧
  (branch ({ releaseCase with security := inRecord { releaseCollateral with secured := .release expenseKey "andere Schuld" } }).rules
    "security-has-been-given-instead-of-release").established false ∧
  unresolved ({ releaseCase with debt := { liability with maturity := .unknown } }).mayGiveSecurity := by decide

theorem actualRemovalCreatesRestorationWhilePossessionTriggersPermission :
  (branch ({ removalCase with removal := inRecord taken, ground := .assessed .no }).rules
    "restore-previous-state-at-own-expense-after-removal").established ∧
  (branch removalCase.rules "restore-previous-state-at-own-expense-after-removal").established false ∧
  removalCase.permission.established ∧
  ({ removalCase with possession := noEvent }).permission.established false ∧
  ({ removalCase with removal := inRecord { taken with withinExistingRemovalRight := .no } }).permission.established false ∧
  ({ removalCase with ground := .under997 estate997 fixture997 }).permission.established ∧
  ({ removalCase with ground := .under997 { estate997 with asOf := moment 46 } fixture997 }).permission.established false := by decide

theorem onlyMatchingSecurityLiftsTheCurrentRemovalObjection :
  removalCase.mayRefuse.established ∧
  (branch ({ removalCase with security := inRecord removalCollateral }).rules
    "permission-currently-enforceable-without-security-objection").established ∧
  ({ removalCase with security := inRecord { removalCollateral with beneficiary := "Dritter" } }).mayRefuse.established ∧
  ({ removalCase with security := inRecord { removalCollateral with
    secured := .removal removalKey.right "Andere Halle" removalKey.installation removalCase.securityId } }).mayRefuse.established ∧
  unresolved ({ removalCase with security := {}, expectedDamageFromThisRemoval := .unknown }).mayRefuse ∧
  unresolved (branch ({ removalCase with securityId := "" }).rules
    "permission-currently-enforceable-without-security-objection") := by decide

private def demo (id description : String) (asOf : Tick) (rules : List (Branch String)) : PackageCase :=
  ⟨"rr-" ++ id, description, rules, some asOf, [], []⟩

private def assignmentDemo (id description : String) (f : AssignmentCase) : PackageCase := demo id description f.matter.asOf f.rules
private def interestDemo (id description : String) (f : InterestCase) (t : Tick) : PackageCase := demo id description f.asOf (f.rules t)
private def releaseDemo (id description : String) (f : ReleaseCase) : PackageCase := demo id description f.asOf f.rules
private def removalDemo (id description : String) (f : RemovalCase) : PackageCase := demo id description f.asOf f.rules

def cases : List PackageCase := [
  assignmentDemo "loss-item" "Ersatz für den Verlust des Bildes. Die Geschädigte hat daneben einen übertragbaren Drittanspruch aus Eigentum an demselben Bild." assignCase,
  assignmentDemo "loss-right" "Die Ersatzpflicht betrifft den Verlust eines Rechts. Eine Forderung gegen eine Dritte beruht gerade auf diesem Recht."
    { assignCase with lost := .right "Recht R", thirdClaims := [{ third with ground := .lostRight "Recht R" }] },
  assignmentDemo "loss-unrelated-claim" "Die Drittanspruchsakte ist vollständig. Der einzige Drittanspruch stammt aus Eigentum an einem anderen Bild."
    { assignCase with thirdClaims := [{ third with ground := .ownership "anderes Bild" }] },
  assignmentDemo "loss-no-third" "Die fragliche zusätzliche Forderung richtet sich gegen den Ersatzpflichtigen selbst. Die Drittanspruchsakte ist vollständig."
    { assignCase with thirdClaims := [{ third with against := damageRef.liable }] },
  assignmentDemo "loss-list-open" "Die Akte enthält noch keine Prüfung möglicher Ansprüche gegen Dritte aus Eigentum am verlorenen Bild."
    { assignCase with thirdClaims := [], thirdClaimsComplete := .unknown },
  assignmentDemo "loss-assigned" "Gitta tritt den exakt betroffenen Drittanspruch zum belegten Zeitpunkt an Sven ab."
    { assignCase with thirdClaims := [{ third with transferred := inRecord transfer }] },
  assignmentDemo "loss-offered" "Die Abtretung des konkreten Anspruchs ist noch nicht vollzogen. Ein rechtlich ordnungsgemäßes Angebot gegen gleichzeitige Zahlung liegt vor."
    { assignCase with thirdClaims := [{ third with qualifiesAsConcurrentOffer := .yes }] },
  assignmentDemo "loss-assigned-other" "Die Abtretung hängt mit einer anderen Drittposition zusammen. Der ausgewählte Anspruch ist nach der abgeschlossenen Akte weiterhin unübertragen."
    { assignCase with thirdClaims := [{ third with transferred := inRecord { transfer with thirdClaim := "andere Forderung" } }] },
  assignmentDemo "loss-transfer-conflict" "Eine wirksame Abtretung ist bezeugt, zugleich wird für exakt dieselbe Forderung die Abtretbarkeit verneint."
    { assignCase with thirdClaims := [{ third with legallyTransferable := .no, transferred := inRecord transfer }] },
  interestDemo "cash-start" "Ada verauslagt 7500 Cent am Zeitpunkt 10. Das Entstehen der Ersatzpflicht ist aus eigenem Rechtsgrund festgestellt. Eine andere Zinshöhe ist ausgeschlossen." interest 10,
  interestDemo "before-expense" "Die Zinsfrage betrifft t9. Die Aufwendung wird tatsächlich erst t10 erbracht." interest 9,
  interestDemo "replacement-value" "Eine Sache ist anstelle von Geld aufgewendet. Maßgeblich ist der zu zahlende Wertersatz von 12300 Cent ab t10." distinctMedium 10,
  interestDemo "retained-use" "Die Aufwendungen betreffen das herauszugebende Haus H. Die Nutzungen verbleiben im belegten Zeitraum [15, 23) ohne Vergütung bei Ada." interest 15,
  interestDemo "retained-fruits" "An die Stelle der Nutzung treten rechtlich zugeordnete unvergütet verbleibende Früchte desselben Gegenstands."
    { interest with retained := [{ retainedWindow with kind := .fruit }] } 16,
  interestDemo "retention-ended" "Der vollständigen Nutzungsakte zufolge endet die Ausnahme zu t23. Ab diesem Zeitpunkt ist in der betrachteten Beziehung wieder zu verzinsen." interest 23,
  interestDemo "retention-compensated" "Die Nutzungen an Haus H verbleiben bei Ada gegen Vergütung. Der Ausnahmetatbestand ist widerlegt."
    { interest with retained := [{ retainedWindow with legallyRetainedUncompensated := .no }] } 16,
  interestDemo "wrong-retention-object" "Vergütungsfreie Nutzung betrifft nur ein anderes Haus. Für Haus H ist der abgefragte Zeitraum vollständig erhoben."
    { interest with retained := [{ retainedWindow with object := "anderes Haus" }] } 16,
  interestDemo "retention-history-open" "Ob Ada im geprüften Zeitraum vergütungsfrei Nutzungen aus dem herauszugebenden Haus behält, ist ungeklärt."
    { interest with retained := [], retentionHistoryComplete := .unknown } 16,
  releaseDemo "release-before-payment" "Ada ist für diesen Erhaltungszweck aufwendungsersatzberechtigt und schuldet der Werkstatt bereits eine wirksam begründete Vergütung. Die Schuld wurde noch nicht bezahlt." releaseCase,
  releaseDemo "release-wrong-purpose" "Die unbezahlte Werklohnforderung gehört einem anderen Erhaltungszweck an."
    { releaseCase with debt := { liability with madeForThisPurpose := .no } },
  releaseDemo "release-debt-not-yet-entered" "Der Werkvertrag wird rechtswirksam erst nach dem hier zu beurteilenden Zeitpunkt abgeschlossen."
    { releaseCase with debt := { liability with assumption := dated "Rechtsbindung ab t31" 31 } },
  releaseDemo "release-already-discharged" "Die bestehende Schuld wurde inzwischen rechtlich wirksam erfüllt."
    { releaseCase with debt := { liability with stillOutstandingAtAssessment := .no } },
  releaseDemo "release-deposited-security" "Die Werklohnverbindlichkeit ist noch nicht fällig. Bernd hat rechtlich ausreichend Bargeld für diese Schuld hinterlegt."
    { releaseCase with security := inRecord releaseCollateral },
  releaseDemo "release-maturity-boundary" "Die Drittverbindlichkeit ist genau zum Bewertungszeitpunkt fällig. Eine frühere Sicherheit ersetzt die Freistellung im gegenwärtigen Zweig nicht mehr."
    { releaseCase with asOf := 35, security := inRecord (externalReleaseCollateral 20) },
  releaseDemo "release-collateral-too-early" "Die ausgewählte Sicherheit wurde vor der wirksamen Eingehung der damit bezeichneten Verbindlichkeit gestellt. Eine Erstreckung ist nicht festgestellt."
    { releaseCase with security := inRecord (externalReleaseCollateral 11) },
  releaseDemo "release-collateral-another-debt" "Sicherheit ist für eine andere Verpflichtung mit denselben Parteien geleistet."
    { releaseCase with security := inRecord { releaseCollateral with secured := .release expenseKey "andere Schuld" } },
  releaseDemo "release-due-date-open" "Die zweckentsprechend eingegangene Verpflichtung besteht. Ob sie bereits fällig ist, ist ungeklärt."
    { releaseCase with debt := { liability with maturity := .unknown } },
  removalDemo "permission-possessor" "Boris hat Besitz an der Werkhalle erlangt. Die Trennwand ist noch vorhanden, das Wegnahmerecht belegt. Mit der Entfernung droht ein konkret beurteiltes Risiko, für das noch keine Sicherheit geleistet ist." removalCase,
  removalDemo "permission-no-possession" "Boris ist Herausgabeempfänger, hat Besitz an der Werkhalle aber nach der abgeschlossenen Akte noch nicht erlangt."
    { removalCase with possession := noEvent },
  removalDemo "permission-damage-not-expected" "Die Besitzübergabe ist belegt. Es besteht kein drohender Wegnahmeschaden."
    { removalCase with expectedDamageFromThisRemoval := .no },
  removalDemo "permission-with-adequate-security" "Alma hat für den konkreten Wegnahmeschaden ausreichende und fortbestehende Sicherheit an Boris geleistet."
    { removalCase with security := inRecord removalCollateral },
  removalDemo "permission-security-another-beneficiary" "Die gegebene Sicherheit ging an eine andere Person als an den Besitzer der Hauptsache."
    { removalCase with security := inRecord { removalCollateral with beneficiary := "Dritter" } },
  removalDemo "permission-damage-unclear" "Ob gerade die anstehende Wegnahme den bezeichneten Schaden verursachen kann, ist ungeklärt. Die Sicherheitsakte ist offen."
    { removalCase with expectedDamageFromThisRemoval := .unknown, security := {} },
  removalDemo "permission-derived-from-997" "Die Erlaubnis zur Abtrennung wird aus einer zugeordneten § 997-Akte für die eingebaute Trennwand hergeleitet. Danach prüft § 258 die Gestattung beim Besitzer."
    { removalCase with ground := .under997 estate997 fixture997 },
  removalDemo "permission-wrong-997-time" "Die übergebene § 997-Akte betrifft einen späteren Zeitpunkt. Für den gewählten Bewertungszeitpunkt trägt sie kein Wegnahmerecht."
    { removalCase with ground := .under997 { estate997 with asOf := moment 46 } fixture997 },
  removalDemo "restore-after-taking" "Alma hat die vom damaligen Wegnahmerecht erfasste Trennwand tatsächlich weggenommen. Das Recht besteht am Bewertungszeitpunkt nicht mehr fort."
    { removalCase with removal := inRecord taken, ground := .assessed .no },
  removalDemo "wrong-installation-taken" "Herausgenommen wurde eine andere Einrichtung. Für die bezeichnete Trennwand zieht das keinen § 258-Herstellungsanspruch nach sich."
    { removalCase with removal := inRecord { taken with key := { removalKey with installation := "Nachbarregal" } } }]

end Examples

def package : Package := ⟨"reimbursement-and-removal", "Abtretung, Aufwendungszinsen, Befreiung und Wegnahme (§§ 255–258 BGB)", Examples.cases⟩

end GermanLegalLean.BGB.ReimbursementAndRemoval
