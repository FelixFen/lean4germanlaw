import GermanLegalLean.Statutes.BGB.LeaseDefectRemediesAndNotice
import GermanLegalLean.Statutes.BGB.ReimbursementAndRemoval

namespace GermanLegalLean.BGB.LeaseUseExpensesAndThirdParty

open LeaseObligationsAndRentReduction (LeaseRef LeaseContext Interval AgreedRent)
open LeaseDefectRemediesAndNotice (SelfRemedyReview)
open Obligations (Datum)
open PerformanceBreach (Occurrence Record)

abbrev personalSource := "bgb.537.1.1.personal-inability-does-not-exempt-rent"
abbrev savingsSource := "bgb.537.1.2.credit-actual-savings"
abbrev benefitsSource := "bgb.537.1.2.credit-benefits-actually-obtained"
abbrev landlordThirdSource := "bgb.537.2.1.landlord-no-longer-can-grant-use-after-third-party-transfer"
abbrev wearSource := "bgb.538.1.tenant-not-responsible-for-conforming-use-wear"
abbrev otherExpenseSource := "bgb.539.1.1.other-expenses-under-unauthorized-management"
abbrev fixtureSource := "bgb.539.2.1.tenant-may-remove-attached-fixture"
abbrev permissionSource := "bgb.540.1.1.no-third-party-use-without-permission"
abbrev subleaseSource := "bgb.540.1.1.subletting-included-in-third-party-use"
abbrev refusalSource := "bgb.540.1.2.extraordinary-termination-with-statutory-notice-on-refusal"
abbrev importantReasonSource := "bgb.540.1.2.tenant-termination-excluded-for-reason-in-third-party"
abbrev attributionSource := "bgb.540.2.1.attribution-of-third-party-fault"
abbrev attributionDespitePermissionSource := "bgb.540.2.1.permission-does-not-exclude-fault-attribution"

private def fact (src description : String) (e : Evidence) : Guard := .fact description e [src]
private def gap (src description : String) : Guard := fact src description .unknown
private def emit (id : String) (srcs : List String) (subject outcome : String) (g : Guard)
    (time : Option Tick := none) : Branch String :=
  ⟨"lease-use-" ++ id,srcs,subject,outcome,g,if g.established then time else none⟩

structure UsePeriodRef where
  lease : LeaseRef
  extent : String
  fromTime : Tick
  untilTime : Tick
  deriving BEq, Repr

def UsePeriodRef.applies (p : UsePeriodRef) (f : LeaseContext) (time : Tick) (src : String) : Guard := .all [
  f.during time src,
  .check "Konkrete Mietnutzung und ihr halboffener untersuchter Zeitraum sind bezeichnet"
    (p.lease == f.key && !p.extent.isEmpty && p.fromTime < p.untilTime && p.fromTime ≤ time && time < p.untilTime)]

structure PersonalHindrance where
  period : UsePeriodRef
  actor : String
  cause : String
  assessedAt : Tick
  personalToTenant : Evidence := .unknown
  preventsExerciseOfThisUseRight : Evidence := .unknown
  legallyThisIsTenantSideRiskInTheCase : Evidence := .unknown
  deriving Repr

def PersonalHindrance.applies (r : PersonalHindrance) (f : LeaseContext) : Guard := .all [
  r.period.applies f r.assessedAt personalSource,
  .check "Bezeichneter Mieter und individuelle Ursache gehören zu genau dieser Mietnutzung"
    (r.actor == f.key.tenant && !r.cause.isEmpty),
  fact personalSource "Die Ursache liegt in der Person dieses Mieters" r.personalToTenant,
  fact personalSource "Gerade diese Ursache hindert den Mieter an der Ausübung des bezeichneten Gebrauchsrechts"
    r.preventsExerciseOfThisUseRight,
  fact personalSource "Der Ausfall gehört im konkret geprüften Umfang rechtlich zum persönlichen Verwendungsrisiko des Mieters"
    r.legallyThisIsTenantSideRiskInTheCase]

def personalHindranceRule (r : PersonalHindrance) (f : LeaseContext) : Branch String :=
  emit "537-personal-hindrance-leaves-rent-duty-unchanged-for-this-reason" [personalSource]
    (f.key.subject ++ " · " ++ r.period.extent)
    "Die persönliche Verhinderung des Mieters lässt die Mietzahlungspflicht aus diesem Grund im geprüften Zeitraum bestehen."
    (r.applies f) (some r.assessedAt)

inductive CreditKind where
  | savedExpense | realisedOtherUseBenefit
  deriving BEq, Repr

def CreditKind.source : CreditKind → String
  | .savedExpense => savingsSource | .realisedOtherUseBenefit => benefitsSource

structure CreditEntry where
  period : UsePeriodRef
  id : String
  byLandlord : String
  obtained : Occurrence
  kind : CreditKind
  legallyOccurredForThisUse : Evidence := .unknown
  assessedAmount : Datum Nat := .unknown
  unit : String := ""
  deriving Repr

def CreditEntry.applies (e : CreditEntry) (f : LeaseContext) (r : PersonalHindrance)
    (reviewedAt : Tick) : Guard :=
  let src := e.kind.source
  let label := match e.kind with
    | .savedExpense => "Genau diese Aufwendung ist dem Vermieter für den bezeichneten Gebrauch rechtlich tatsächlich erspart geblieben"
    | .realisedOtherUseBenefit => "Den genau bezeichneten Vorteil hat der Vermieter aus der anderweitigen Verwertung dieses Gebrauchs rechtlich tatsächlich erlangt"
  .all [r.applies f,
    .check "Beleg identifiziert dem Vermieter zugeordneten Betrag für genau diesen Zeitraum und Gebrauch"
      (e.period == r.period && e.byLandlord == f.key.landlord && !e.id.isEmpty && reviewedAt ≤ f.asOf),
    e.obtained.observed reviewedAt "Tatsächlicher Anrechnungsgrund ist bis zur Bewertung eingetreten" [src],
    fact src label e.legallyOccurredForThisUse]

def creditRule (e : CreditEntry) (f : LeaseContext) (r : PersonalHindrance) (reviewedAt : Tick) : Branch String :=
  let (id,description) := match e.kind with
    | .savedExpense => ("537-credit-saved-costs", "Der Wert der konkreten tatsächlich ersparten Aufwendung ist anzurechnen.")
    | .realisedOtherUseBenefit => ("537-credit-realised-use-benefit", "Der Vorteil aus der konkret beurteilten anderweitigen Gebrauchsverwertung ist anzurechnen.")
  emit id [e.kind.source] (f.key.subject ++ " · " ++ e.id) description (e.applies f r reviewedAt) (some e.obtained.atTime)

structure CreditLedger where
  period : UsePeriodRef
  assessment : Tick
  entries : List CreditEntry
  completeForThisPeriod : Evidence := .unknown
  doNotDoubleCountSameAdvantage : Evidence := .unknown
  deriving Repr

def CreditLedger.categoriesAndAmounts (s : CreditLedger) (l : LeaseContext) (r : PersonalHindrance) (p : AgreedRent) : Guard :=
  let names := s.entries.map (·.id)
  .all ([r.applies l,p.known l r.assessedAt,
    .check "Mietbetrag, Vorteilsverzeichnis und durch persönliche Verhinderung betroffener Teil stimmen überein"
      (s.period == r.period && p.periodId == r.period.extent && s.assessment ≤ l.asOf &&
        r.assessedAt ≤ s.assessment && !p.unit.isEmpty),
    fact savingsSource "Der rechtlich maßgebliche Ausgangsbetrag ist genau für diesen Mietzeitraum und Umfang bestimmt"
      p.actualLegalReductionBase,
    fact savingsSource "Alle für Anrechnung im Mietabschnitt einschlägigen Vorteile sind für diese Rechnung vollständig berücksichtigt"
      s.completeForThisPeriod,
    (if names.eraseDups.length == names.length then .top else
      fact savingsSource "Ein und derselbe Vorteilsbeleg erscheint mehrfach in der Rechnung" .disputed),
    fact benefitsSource "Ersparnisse und andere Erlöse werden als wirtschaftlicher Vorteil jeweils nur einmal berücksichtigt"
      s.doNotDoubleCountSameAdvantage] ++ s.entries.map (fun e =>
    let applicable := e.applies l r s.assessment
    let quantified := e.assessedAmount.checked "Rechtlich bestimmter Anrechnungswert in einer zugeordneten Einheit" [e.kind.source] fun _ =>
      .check "Anrechnungswert ist in der bezifferten Einheit der Miete bestimmt" (e.unit == p.unit)
    .any [.deny applicable,.all [applicable,quantified]]))

def CreditLedger.provenTotal (s : CreditLedger) (l : LeaseContext) (r : PersonalHindrance) : Nat :=
  (s.entries.filterMap fun entry =>
    if (entry.applies l r s.assessment).established then entry.assessedAmount.value? else none).sum

def CreditLedger.remainder (s : CreditLedger) (l : LeaseContext) (r : PersonalHindrance) (p : AgreedRent) : Option Nat := do
  let rent ← p.amount.value?
  if (s.categoriesAndAmounts l r p).established then
    some (rent - s.provenTotal l r)
  else none

def CreditLedger.balanceRule (s : CreditLedger) (l : LeaseContext) (r : PersonalHindrance) (p : AgreedRent) : Branch String :=
  let text := match s.remainder l r p with
    | some amount => s!"Nach den konkret geprüften Anrechnungen verbleiben aus dem Ausgangsbetrag {amount} {p.unit} Miete."
    | none => "Ein Nettobetrag kann bei vollständig belegtem Ausgangsbetrag und rechtlich bestimmten Anrechnungswerten ermittelt werden."
  emit "537-net-rent-after-proven-savings-and-benefits" [savingsSource,benefitsSource] (l.key.subject ++ " · " ++ s.period.extent)
    text (.all [s.categoriesAndAmounts l r p,p.amount.checked "Ausgangsbetrag derselben vereinbarten Miete" [savingsSource] (fun _ => .top)])
    (some s.assessment)

structure LandlordThirdUse where
  key : UsePeriodRef
  grantedBy : String
  thirdUser : String
  actuallyGranted : Occurrence
  legalExtentOfGrant : Evidence := .unknown
  inability : Interval
  unableToServeTenantDueToThisGrant : Evidence := .unknown
  deriving Repr

def LandlordThirdUse.noRent (d : LandlordThirdUse) (f : LeaseContext) (time : Tick) : Guard := .all [
  d.key.applies f time landlordThirdSource,
  .check "Nur vom Vermieter eingeräumte Drittüberlassung zum maßgeblichen Zeitpunkt ist erfasst"
    (d.grantedBy == f.key.landlord && !d.thirdUser.isEmpty && d.thirdUser != f.key.tenant &&
      d.thirdUser != d.grantedBy && d.actuallyGranted.atTime ≤ d.inability.beginsAt),
  d.actuallyGranted.observed time "Wirksame tatsächliche Überlassung des bezeichneten Gebrauchs an den Dritten" [landlordThirdSource],
  fact landlordThirdSource "Die konkrete Überlassung an den Dritten betrifft gerade den mit dem Mieter abgegrenzten Gebrauch"
    d.legalExtentOfGrant,
  d.inability.contains time landlordThirdSource "Belegter Zeitraum, in dem der Vermieter diesen Gebrauch nicht gewähren kann",
  fact landlordThirdSource "Die Unfähigkeit des Vermieters beruht gerade auf der konkreten Überlassung an diesen Dritten"
    d.unableToServeTenantDueToThisGrant]

def landlordThirdUseRule (d : LandlordThirdUse) (f : LeaseContext) (time : Tick) : Branch String :=
  emit "537-no-rent-while-landlord-third-party-transfer-prevents-use" [landlordThirdSource] (f.key.subject ++ " · " ++ d.key.extent)
    "Solange der Vermieter infolge der konkret geprüften Drittüberlassung den geschuldeten Gebrauch nicht gewähren kann, schuldet der Mieter insoweit keine Miete."
    (d.noRent f time) (some time)

structure ChangeFromUse where
  lease : LeaseRef
  thing : String
  change : String
  atUse : Occurrence
  deteriorationFound : Evidence := .unknown
  dueToContractuallyConformingUse : Evidence := .unknown
  deriving Repr

def ChangeFromUse.notImputed (w : ChangeFromUse) (f : LeaseContext) (time : Tick) : Guard := .all [
  f.during w.atUse.atTime wearSource,
  .check "Bezeichnete Veränderung gehört genau zu dieser Mietsache und zu diesem Beobachtungszeitraum"
    (w.lease == f.key && w.thing == f.key.thing && !w.change.isEmpty && time ≤ f.asOf),
  w.atUse.observed time "Konkreter Gebrauch und sein festgestellter Effekt auf die Mietsache" [wearSource],
  fact wearSource "Veränderung oder Verschlechterung der Mietsubstanz ist nachgewiesen" w.deteriorationFound,
  fact wearSource "Gerade vertragsgemäßer Gebrauch führte die konkret bezeichnete Veränderung oder Verschlechterung herbei"
    w.dueToContractuallyConformingUse]

def wearRule (w : ChangeFromUse) (f : LeaseContext) (time : Tick) : Branch String :=
  emit "538-tenant-does-not-answer-for-conforming-use-wear" [wearSource] (f.key.subject ++ " · " ++ w.change)
    "Der Mieter hat die durch den konkret nachgewiesenen vertragsgemäßen Gebrauch herbeigeführte Änderung oder Verschlechterung nicht zu vertreten."
    (w.notImputed f time) (some w.atUse.atTime)

structure ExpenseRef where
  lease : LeaseRef
  id : String
  work : String
  deriving BEq, Repr

inductive ExpensePriority where
  | assessed (specialReimbursementIsOwed goaRemainsLegallyAvailable : Evidence)
  | fromSelfRemedy (review : SelfRemedyReview) (goaRemainsLegallyAvailable : Evidence)
  | unknown | disputed
  deriving Repr

structure TenantExpense where
  ref : ExpenseRef
  incurred : Occurrence
  paidBy : String
  actuallyExpenseOnThisThing : Evidence := .unknown
  priority : ExpensePriority := .unknown
  deriving Repr

def TenantExpense.eligible (e : TenantExpense) (f : LeaseContext) (time : Tick) : Guard := .all [
  f.contract time otherExpenseSource,
  .check "Konkrete Aufwendung des Mieters ist derselben Mietsache und Maßnahme zugeordnet"
    (e.ref.lease == f.key && !e.ref.id.isEmpty && !e.ref.work.isEmpty && e.paidBy == f.key.tenant),
  e.incurred.observed time "Tatsächliche Aufwendung des Mieters" [otherExpenseSource],
  fact otherExpenseSource "Die konkret bezeichnete Aufwendung ist eine Aufwendung des Mieters auf diese Mietsache"
    e.actuallyExpenseOnThisThing]

def TenantExpense.fallback (e : TenantExpense) (f : LeaseContext) (time : Tick) : Guard :=
  let src := otherExpenseSource
  let evaluateAvailability (hasSpecialClaim : Guard) (available : Evidence) : Guard := .all [
    .deny hasSpecialClaim,
    fact src "Geschäftsführung ohne Auftrag bleibt für gerade diese Aufwendung nach gesonderter Prüfung des Vorrangs oder einer abschließenden Sperrwirkung eröffnet"
      available]
  .all [e.eligible f time,
    match e.priority with
    | .assessed payable available => evaluateAvailability
        (fact src "Vermieter schuldet Ersatz gerade dieser Aufwendung nach § 536a Abs. 2" payable) available
    | .fromSelfRemedy r available =>
      match r.expenses with
      | some costs =>
        if r.matter.lease.key == f.key && r.matter.lease.formation.name == f.formation.name &&
            r.matter.lease.formation.atTime == f.formation.atTime && r.actionId == e.ref.work && costs.id == e.ref.id &&
            costs.incurred.name == e.incurred.name && costs.incurred.atTime == e.incurred.atTime &&
            costs.incurredBy == f.key.tenant && r.asOf == time then
          evaluateAvailability (.any [r.expenseRecovery false,r.expenseRecovery true]) available
        else gap src "Spezialprüfung nach § 536a Abs. 2 betrifft genau dieselbe Aufwendung und denselben Bezugspunkt"
      | none => gap src "Zuordnung der konkret geprüften Aufwendung zur Prüfung nach § 536a Abs. 2"
    | .unknown => gap src "Einschlägiger Spezialanspruch oder Sperrwirkung aus § 536a Abs. 2"
    | .disputed => fact src "Vorrang oder Sperrwirkung des prüfungsbezogenen Spezialanspruchs ist streitig" .disputed]

inductive ManagementGround where
  | interestAndWill (matchesInterest matchesActualOrPresumedWill : Evidence)
  | mandatoryDuty (publicInterestDutyOrStatutorySupport wouldOtherwiseBeLate : Evidence)
  | approved (approval : Occurrence) (legallyApprovesThisWork : Evidence)
  | benefitOnly (noSection683Right enrichmentActuallyObtained restitutionDueUnderEnrichmentRules : Evidence)
  | unknown | disputed
  deriving Repr

structure VoluntaryManagement where
  expense : ExpenseRef
  keeper : String
  handled : Occurrence
  attendedAnotherPersonsAffair : Evidence := .unknown
  knowinglyHandledForThisLandlord : Evidence := .unknown
  notPreviouslyMandatedOrOtherwiseEntitled : Evidence := .unknown
  intendedReimbursement : Evidence := .unknown
  couldRegardExpenseAsNecessary : Evidence := .unknown
  rule : ManagementGround := .unknown
  deriving Repr

def VoluntaryManagement.context (g : VoluntaryManagement) (e : TenantExpense) (f : LeaseContext) (t : Tick) : Guard :=
  let src := otherExpenseSource
  .all [e.fallback f t,
    .check "Rechtsbeurteilung der Geschäftsführung gehört zu genau diesem Aufwand und dem Vermieter als Geschäftsherrn"
      (g.expense == e.ref && g.keeper == f.key.landlord && g.handled.atTime ≤ e.incurred.atTime),
    g.handled.observed t "Tatsächlich übernommene Geschäftsführung für den Vermieter" [src],
    fact src "Mieter besorgte gerade ein Geschäft des Vermieters" g.attendedAnotherPersonsAffair,
    fact src "Mieter führte das Geschäft rechtlich belegt für den Vermieter als fremden Geschäftsherrn"
      g.knowinglyHandledForThisLandlord,
    fact src "Mieter war bei Übernahme gegenüber dem Vermieter weder hierzu beauftragt noch anderweitig berechtigt"
      g.notPreviouslyMandatedOrOtherwiseEntitled,
    fact src "Mieter hatte die Absicht, vom Vermieter Ersatz zu verlangen" g.intendedReimbursement]

def VoluntaryManagement.reimburse (g : VoluntaryManagement) (e : TenantExpense) (f : LeaseContext) (t : Tick) : Guard :=
  let src := otherExpenseSource
  .all [g.context e f t,
    fact src "Der Mieter durfte gerade diese Aufwendungen den Umständen nach für erforderlich halten"
      g.couldRegardExpenseAsNecessary,
    match g.rule with
    | .interestAndWill interest will => .all [
      fact src "Übernahme entsprach dem rechtlich beurteilten Interesse des Vermieters" interest,
      fact src "Übernahme entsprach dem wirklichen oder rechtlich bestimmten mutmaßlichen Willen des Vermieters" will]
    | .mandatoryDuty covered promptly => .all [
      fact src "Betroffen ist eine im öffentlichen Interesse liegende Pflicht oder gesetzliche Unterhaltspflicht des Geschäftsherrn" covered,
      fact src "Ohne Übernahme wäre diese Pflicht rechtlich nicht rechtzeitig erfüllt worden" promptly]
    | .approved approval e => .all [
      .check "Genehmigung folgt der konkret zugeordneten Übernahme der Geschäftsführung" (g.handled.atTime ≤ approval.atTime),
      approval.observed t "Tatsächlich wirksame Genehmigung des Vermieters" [src],
      fact src "Genehmigung betrifft diese bereits übernommene konkrete Geschäftsführung" e]
    | .benefitOnly absent .. =>
      fact src "Ein Aufwendungsersatzanspruch nach § 683 ist in der gesondert untersuchten Bereicherungslage ausgeschlossen"
        (absentEvidence absent)
    | .unknown => gap src "Einschlägige Rechtsgrundlage des Aufwendungsersatzes nach den GoA-Vorschriften"
    | .disputed => fact src "Einschlägiger GoA-Ersatzgrund ist streitig" .disputed]

def VoluntaryManagement.restitutionOfBenefit (g : VoluntaryManagement) (e : TenantExpense)
    (f : LeaseContext) (t : Tick) : Guard :=
  let src := otherExpenseSource
  .all [g.context e f t,
    match g.rule with
    | .benefitOnly absent advantage due => .all [
      fact src "Voraussetzungen des § 683 fehlen hinsichtlich der gerade übernommenen Geschäftsführung" absent,
      fact src "Vermieter hat aus genau dieser Geschäftsführung tatsächlich das rechtlich bezeichnete Herausgabegut erlangt"
        advantage,
      fact src "Herausgabe gerade dieses Erlangten ist im geprüften Umfang nach Bereicherungsrecht geschuldet" due]
    | .interestAndWill .. | .mandatoryDuty .. | .approved .. => .bottom
    | .unknown => gap src "Aufwendungsersatz oder Herausgabe des durch die Geschäftsführung Erlangten"
    | .disputed => fact src "Rechtliche GoA-Anschlussfolge ist streitig" .disputed]

def expenseRules (g : VoluntaryManagement) (e : TenantExpense) (f : LeaseContext) (t : Tick) : List (Branch String) :=
  let subject := f.key.subject ++ " · " ++ e.ref.id
  [emit "539-uncovered-expense-can-be-reimbursed-under-goa" [otherExpenseSource] subject
    "Der Mieter kann die konkret erforderliche Aufwendung nach den für sie geprüften Vorschriften über die Geschäftsführung ohne Auftrag ersetzt verlangen."
    (g.reimburse e f t) (some t),
   emit "539-separate-restitution-of-benefit-under-goa" [otherExpenseSource] subject
    "In der konkret geprüften GoA-Konstellation besteht nach § 684 Satz 1 die Pflicht zur Herausgabe des tatsächlich Erlangten."
    (g.restitutionOfBenefit e f t) (some t)]

structure Fixture where
  lease : LeaseRef
  facilityId : String
  tenantInstalled : String
  installed : Occurrence
  qualifiesAsATenantInstallationOnThisThing : Evidence := .unknown
  tenantActuallyFittedIt : Evidence := .unknown
  deriving Repr

def Fixture.removalRight (i : Fixture) (f : LeaseContext) (time : Tick) : Guard := .all [
  f.contract time fixtureSource,f.during i.installed.atTime fixtureSource,
  .check "Die bestimmte Einrichtung und die Mietsache sind unterschieden und die Anbringung dem Mieter zugeordnet"
    (i.lease == f.key && !i.facilityId.isEmpty && i.facilityId != f.key.thing && i.tenantInstalled == f.key.tenant),
  i.installed.observed time "Einrichtung tatsächlich angebracht" [fixtureSource],
  fact fixtureSource "Der Gegenstand ist eine Einrichtung im mietrechtlichen Sinn an der konkret vermieteten Sache"
    i.qualifiesAsATenantInstallationOnThisThing,
  fact fixtureSource "Der Mieter hat die Mietsache tatsächlich mit der konkret bezeichneten Einrichtung versehen"
    i.tenantActuallyFittedIt]

def fixtureRule (i : Fixture) (f : LeaseContext) (time : Tick) : Branch String :=
  emit "539-tenant-has-statutory-right-to-remove-own-installation" [fixtureSource] (f.key.subject ++ " · " ++ i.facilityId)
    "Das mietrechtliche Wegnahmerecht besteht für die konkret vom Mieter an der Mietsache angebrachte Einrichtung."
    (i.removalRight f time) (some time)

private def evidenceOfGuard (g : Guard) : Evidence :=
  if g.established then .yes else if g.established false then .no
  else if g.gaps.any (·.evidence == .disputed) then .disputed else .unknown

structure FixtureHandoverReview where
  fixture : Fixture
  lease : LeaseContext
  scopeOfRight : String
  limitsOfExerciseLegallyCleared : Evidence := .unknown
  deriving Repr

def FixtureHandoverReview.connect (r : FixtureHandoverReview) (theCase : ReimbursementAndRemoval.RemovalCase) :
    Option ReimbursementAndRemoval.RemovalCase :=
  let key := r.lease.key
  if theCase.key == ⟨r.scopeOfRight,key.thing,r.fixture.facilityId,key.tenant,key.landlord⟩ &&
      theCase.asOf ≤ r.lease.asOf then
    match theCase.ground with
    | .under997 .. => none
    | .assessed previous =>
      let rightAt t := Guard.all [r.fixture.removalRight r.lease t,
        fact fixtureSource "Ausübung des Wegnahmerechts ist nach Prüfung der weiteren Grenzen in diesem Fall rechtlich eröffnet"
          r.limitsOfExerciseLegallyCleared]
      let checkedRemoval := theCase.removal.selected.map fun event =>
        { event with withinExistingRemovalRight := evidenceOfGuard (.all [rightAt event.act.atTime,
          fact fixtureSource "Tatsächliche Wegnahme hielt sich im rechtlich festgestellten Umfang des Rechts"
            event.withinExistingRemovalRight]) }
      let establishedRight := evidenceOfGuard (rightAt theCase.asOf)
      let carriedRight :=
        if previous == .disputed || (previous == .yes && establishedRight == .no) ||
            (previous == .no && establishedRight == .yes) then .disputed else establishedRight
      some {theCase with
        ground := .assessed carriedRight,
        removal := {theCase.removal with selected := checkedRemoval} }
  else none

def FixtureHandoverReview.findings (r : FixtureHandoverReview) (issue : ReimbursementAndRemoval.RemovalCase) :
    List (Branch String) :=
  let original := fixtureRule r.fixture r.lease issue.asOf
  match r.connect issue with
  | some paired => original :: paired.rules.map fun branch => {branch with sources := fixtureSource :: branch.sources}
  | none => [original,emit "539-handover-requires-the-corresponding-removal-case" [fixtureSource]
      (r.lease.key.subject ++ " · " ++ r.fixture.facilityId)
      "§ 258 wird anhand einer genau zugeordneten Herausgabesache und einer Ausübung dieses mietrechtlichen Wegnahmerechts geprüft."
      (gap fixtureSource "§ 258-Akte betrifft genau diese Einrichtung, ihre Herausgabeparteien und dieses Wegnahmerecht")]

structure ThirdUseRef where
  lease : LeaseRef
  id : String
  user : String
  grantedExtent : String
  deriving BEq, Repr

structure ThirdUsePlan where
  ref : ThirdUseRef
  intendedBy : String
  substantiveLegalThirdPartyUse : Evidence := .unknown
  isSubletting : Evidence := .unknown
  deriving Repr

def ThirdUsePlan.applies (p : ThirdUsePlan) (f : LeaseContext) (time : Tick) (src : String) : Guard := .all [
  f.during time src,
  .check "Beabsichtigte Drittüberlassung erfasst den konkret bezeichneten Dritten und Gebrauchsumfang genau dieses Mietverhältnisses"
    (p.ref.lease == f.key && p.intendedBy == f.key.tenant && !p.ref.id.isEmpty && !p.ref.user.isEmpty &&
      p.ref.user != f.key.tenant && p.ref.user != f.key.landlord && !p.ref.grantedExtent.isEmpty),
  fact src "Die konkrete Nutzung ist rechtlich eine Überlassung an einen Dritten im Sinne der Vorschrift"
    p.substantiveLegalThirdPartyUse]

structure Permit where
  plan : ThirdUseRef
  issuedBy : String
  received : Occurrence
  appliesDuring : Interval
  legalPermissionActuallyCoversThisUse : Evidence := .unknown
  deriving Repr

def Permit.clears (e : Permit) (p : ThirdUsePlan) (f : LeaseContext) (t : Tick) : Guard := .all [
  .check "Die Vermietererlaubnis passt auf genau diese Drittperson, diesen Gebrauch und Vertragsgegenstand"
    (e.plan == p.ref && e.issuedBy == f.key.landlord),
  e.received.observed t "Rechtlich einschlägige Erlaubnis des Vermieters" [permissionSource],
  e.appliesDuring.contains t permissionSource "Wirkungszeitraum der genau zugeordneten Erlaubnis",
  fact permissionSource "Die rechtlich wirksame Erlaubnis deckt den konkret bezeichneten Drittgebrauch in diesem Umfang"
    e.legalPermissionActuallyCoversThisUse]

structure PermitDossier where
  plan : ThirdUseRef
  observedThrough : Tick
  approvals : List Permit := []
  completeForThisLeaseAndUsage : Evidence := .unknown
  deriving Repr

def PermitDossier.permission (d : PermitDossier) (p : ThirdUsePlan) (f : LeaseContext) (t : Tick) : Guard :=
  let src := permissionSource
  if d.plan != p.ref then gap src "Rechtlich einschlägige Erlaubnisakte für die konkrete Drittüberlassung"
  else
    .any (d.approvals.map (·.clears p f t) ++ [fact src "Eine weitere Erlaubnis im einschlägigen Zeitraum ist möglich"
      (if t ≤ d.observedThrough && d.observedThrough ≤ f.asOf then absentEvidence d.completeForThisLeaseAndUsage else .unknown)])

def permissionRules (p : ThirdUsePlan) (f : LeaseContext) (d : PermitDossier) (time : Tick) : List (Branch String) :=
  let subject := f.key.subject ++ " · " ++ p.ref.user ++ " · " ++ p.ref.grantedExtent
  let applicable := p.applies f time permissionSource
  let allowed := d.permission p f time
  [emit "540-third-party-use-without-permission-is-unauthorised" [permissionSource] subject
     "Der Mieter ist im geprüften Fall ohne entsprechende Erlaubnis des Vermieters zur konkret beschriebenen Drittüberlassung nicht berechtigt."
     (.all [applicable,.deny allowed]) (some time),
   emit "540-proven-permission-clears-this-third-party-use" [permissionSource] subject
     "Die rechtlich maßgebliche Erlaubnis des Vermieters deckt die konkret bezeichnete Drittüberlassung."
     (.all [applicable,allowed]) (some time),
   emit "540-subletting-requires-permission" [permissionSource,subleaseSource] subject
     "Die konkret geprüfte Untervermietung ist ohne die erforderliche Erlaubnis des Vermieters unzulässig."
     (.all [applicable,fact subleaseSource "Die bezeichnete Überlassung ist eine Untervermietung" p.isSubletting,
       .deny allowed]) (some time)]

structure PermissionRequest where
  scope : ThirdUseRef
  id : String
  requester : String
  addressedTo : String
  arrived : Occurrence
  asksForLegallyIdentifiedUse : Evidence := .unknown
  deriving Repr

def PermissionRequest.mapped (r : PermissionRequest) (p : ThirdUsePlan) (f : LeaseContext) (time : Tick) : Guard := .all [
  .check "Antrag, Vermieter und Mieter passen zu genau diesem Vorhaben"
    (r.scope == p.ref && r.requester == f.key.tenant && r.addressedTo == f.key.landlord && !r.id.isEmpty &&
      !r.arrived.name.isEmpty),
  r.arrived.observed time "Anfrage nach Erlaubnis für genau diesen Drittgebrauch ist dem Vermieter zugegangen" [refusalSource],
  fact refusalSource "Anfrage benennt rechtlich den konkreten Dritten und den geprüften Überlassungsumfang"
    r.asksForLegallyIdentifiedUse]

structure Refusal where
  request : PermissionRequest
  respondsTo : String
  refusal : Occurrence
  refusingParty : String
  followsRequestAtSharedTime : Evidence := .unknown
  definitivelyRefusesNamedPermission : Evidence := .unknown
  stillRelevantRefusalAtAssessment : Evidence := .unknown
  deriving Repr

def Refusal.qualified (r : Refusal) (p : ThirdUsePlan) (f : LeaseContext) (time : Tick) : Guard := .all [
  r.request.mapped p f time,
  .check "Die tatsächliche Antwort ist dem richtigen Antrag und dem Vermieter zugeordnet"
    (r.respondsTo == r.request.id && r.refusingParty == f.key.landlord && !r.refusal.name.isEmpty),
  r.refusal.observed time "Tatsächliche Verweigerung der Erlaubnis" [refusalSource],
  AssignmentDebtorProtection.precedes r.request.arrived.atTime r.refusal.atTime r.followsRequestAtSharedTime
    "Antwort folgt auf den ordnungsgemäß zugeordneten Antrag" refusalSource,
  fact refusalSource "Der zugeordnete Vorgang ist eine rechtlich einschlägige Verweigerung dieser Erlaubnis"
    r.definitivelyRefusesNamedPermission,
  fact refusalSource "Die konkrete Erlaubnisverweigerung ist zum Bezugspunkt weiterhin rechtlich maßgeblich"
    r.stillRelevantRefusalAtAssessment]

structure ThirdPartyReason where
  plan : ThirdUseRef
  assessedAt : Tick
  importantReasonInThisPersonsSphere : Evidence := .unknown
  deriving Repr

def ThirdPartyReason.applies (r : ThirdPartyReason) (p : ThirdUsePlan) (time : Tick) : Guard :=
  if r.plan == p.ref && r.assessedAt == time then
    fact importantReasonSource "Ein wichtiger Grund liegt in der Person genau des bezeichneten Dritten"
      r.importantReasonInThisPersonsSphere
  else gap importantReasonSource "Prüfung muss genau diese Drittperson, Überlassung und den rechtlich maßgeblichen Zeitpunkt betreffen"

structure TenantTerminationReview where
  lease : LeaseContext
  p : ThirdUsePlan
  atTime : Tick
  refusal : Record Refusal := {}
  reason : Option ThirdPartyReason := none
  deriving Repr

def TenantTerminationReview.qualifiedRefusal (c : TenantTerminationReview) : Guard := .all [
  c.p.applies c.lease c.atTime refusalSource,
  c.refusal.guard "Rechtlich erhebliche Verweigerung gerade der konkret beantragten Erlaubnis" [refusalSource]
    (·.qualified c.p c.lease c.atTime)]

def TenantTerminationReview.importantGround (c : TenantTerminationReview) : Guard :=
  match c.reason with
  | some r => r.applies c.p c.atTime
  | none => gap importantReasonSource "Ein wichtiger Grund in der Person des konkret bezeichneten Dritten"

def TenantTerminationReview.mayGiveNotice (c : TenantTerminationReview) : Guard :=
  .all [c.qualifiedRefusal,.deny c.importantGround]

structure TerminationExercise where
  lease : LeaseRef
  plan : ThirdUseRef
  notice : Occurrence
  issuedBy : String
  toLandlord : String
  takesEffectAt : Datum Tick := .unknown
  fulfillsRequiredDeclarationAccessAndForm : Evidence := .unknown
  takesEffectWithApplicableStatutoryNotice : Evidence := .unknown
  deriving Repr

def TerminationExercise.effect (e : TerminationExercise) (c : TenantTerminationReview) (review : Tick) : Guard := .all [
  c.mayGiveNotice,
  .check "Kündigung betrifft dieses Mietverhältnis, das bezeichnete Überlassungsvorhaben und die richtigen Parteien"
    (e.lease == c.lease.key && e.plan == c.p.ref && e.issuedBy == e.lease.tenant && e.toLandlord == e.lease.landlord &&
      e.notice.atTime == c.atTime && review ≤ c.lease.asOf),
  e.notice.observed review "Rechtlich in Betracht kommende Kündigungserklärung des Mieters" [refusalSource],
  fact refusalSource "Für diese Kündigung maßgeblicher Zugang, Form und Erklärungstatbestand sind gesondert geprüft"
    e.fulfillsRequiredDeclarationAccessAndForm,
  fact refusalSource "Rechtlich einschlägige gesetzliche Kündigungsfrist führt zum bezeichneten Wirkungszeitpunkt"
    e.takesEffectWithApplicableStatutoryNotice,
  e.takesEffectAt.checked "Nach der einschlägigen gesetzlichen Frist bestimmter Kündigungszeitpunkt" [refusalSource] fun t =>
    .all [.check "Ende liegt nach der Kündigungserklärung" (e.notice.atTime < t),
      match c.lease.period.endsBefore with
      | some earlierEnd => .check "Die Kündigung wirkt spätestens zu einem anderweitig bereits bestimmten Vertragsende"
          (t ≤ earlierEnd)
      | none => .top]]

def TenantTerminationReview.findings (c : TenantTerminationReview) : List (Branch String) :=
  let subj := c.lease.key.subject ++ " · " ++ c.p.ref.user
  [emit "540-tenant-may-terminate-extraordinarily-on-statutory-notice" [refusalSource,importantReasonSource] subj
    "Der Mieter kann nach der konkret zugeordneten Verweigerung außerordentlich mit der gesetzlichen Frist kündigen."
    c.mayGiveNotice (some c.atTime),
   emit "540-important-reason-in-third-person-excludes-termination" [importantReasonSource,refusalSource] subj
    "Ein wichtiger Grund in der Person des Dritten sperrt in der geprüften Verweigerungslage diesen Kündigungsweg."
    (.all [c.qualifiedRefusal,c.importantGround]) (some c.atTime)]

def terminationExerciseRule (e : TerminationExercise) (c : TenantTerminationReview) (asOf : Tick) : Branch String :=
  let timing := match e.takesEffectAt.value? with
  | some t => s!"Die geprüfte Kündigung beendet den Mietvertrag zum rechtlich bestimmten Fristzeitpunkt {t}."
  | none => "Die Beendigung setzt eine wirksame Kündigungserklärung und einen rechtlich bestimmten Fristzeitpunkt voraus."
  emit "540-exercise-of-termination-with-statutory-notice" [refusalSource,importantReasonSource]
    (c.lease.key.subject ++ " · " ++ c.p.ref.user) timing (e.effect c asOf) e.takesEffectAt.value?

structure ActualThirdUse where
  plan : ThirdUsePlan
  actualGrant : Occurrence
  continues : Interval
  actuallyTransferredByTenant : Evidence := .unknown
  deriving Repr

def ActualThirdUse.inEffect (a : ActualThirdUse) (f : LeaseContext) (time : Tick) : Guard := .all [
  a.plan.applies f time attributionSource,
  a.actualGrant.observed time "Mieter hat dem konkret genannten Dritten den Gebrauch tatsächlich überlassen" [attributionSource],
  .check "Tatsächliche Überlassung war beim betrachteten Gebrauch bereits eingetreten"
    (a.actualGrant.atTime ≤ a.continues.beginsAt),
  a.continues.contains time attributionSource "Der Dritte übte den konkret überlassenen Gebrauch in diesem Zeitraum aus",
  fact attributionSource "Der Mieter hat den genau bezeichneten Gebrauch tatsächlich dem Dritten überlassen"
    a.actuallyTransferredByTenant]

structure ThirdUseFault where
  plan : ThirdUseRef
  occurred : Occurrence
  user : String
  event : String
  thisIsFaultOfThisThirdUser : Evidence := .unknown
  occurredDuringThisTransferredUse : Evidence := .unknown
  deriving Repr

def ThirdUseFault.imputed (d : ThirdUseFault) (actual : ActualThirdUse) (f : LeaseContext) (t : Tick) : Guard := .all [
  actual.inEffect f d.occurred.atTime,
  .check "Verschulden betrifft genau den bezeichneten Dritten und den übertragenen Gebrauch"
    (d.user == actual.plan.ref.user && d.plan == actual.plan.ref && !d.event.isEmpty && t ≤ f.asOf),
  d.occurred.observed t "Zugeordnetes Ereignis beim Gebrauch der konkret bezeichneten Mietsache" [attributionSource],
  fact attributionSource "Der konkret untersuchte Vorgang fällt in den ausgeübten, tatsächlich überlassenen Gebrauch"
    d.occurredDuringThisTransferredUse,
  fact attributionSource "Verschulden gerade des bezeichneten Dritten bei diesem Gebrauch ist rechtlich festgestellt"
    d.thisIsFaultOfThisThirdUser]

def thirdUseFaultRule (d : ThirdUseFault) (a : ActualThirdUse) (f : LeaseContext) (time : Tick) : Branch String :=
  emit "540-third-party-fault-attributed-to-tenant" [attributionSource,attributionDespitePermissionSource]
    (f.key.subject ++ " · " ++ d.user ++ " · " ++ d.event)
    "Der Mieter hat das konkret festgestellte Verschulden des Dritten bei dessen überlassenem Gebrauch zu vertreten."
    (d.imputed a f time) (some d.occurred.atTime)

theorem positiveRentBalanceIsBoundedByItsInput (ledger : CreditLedger) (lease : LeaseContext)
    (hindrance : PersonalHindrance) (rent : AgreedRent) (base amount : Nat)
    (declared : rent.amount.value? = some base) (computed : ledger.remainder lease hindrance rent = some amount) :
    amount ≤ base := by
  unfold CreditLedger.remainder at computed
  rw [declared] at computed
  change (if (ledger.categoriesAndAmounts lease hindrance rent).established then
    some (base - ledger.provenTotal lease hindrance) else none) = some amount at computed
  split at computed
  · simp only [Option.some.injEq] at computed
    rw [← computed]
    exact Nat.sub_le _ _
  · contradiction

namespace Examples

open LeaseObligationsAndRentReduction (Defect)
open LeaseDefectRemediesAndNotice (Matter RightReview UrgentRepair TenantRepairExpense)
open ReimbursementAndRemoval (RemovalCase)

private def event (label : String) (time : Tick) : Occurrence := ⟨label,time,.yes⟩
private def key : LeaseRef := ⟨"Mietvertrag Atelier A","Atelier mit Werkstatt","Vermieterin Ines","Mieter Sam"⟩
private def lease : LeaseContext :=
  ⟨key,event "Ateliervertrag wirksam geschlossen" 10,⟨15,some 90,110,.yes⟩,110,.nonResidentialRooms,.yes,.yes,.yes⟩
private def period : UsePeriodRef := ⟨key,"Bezeichneter Atelierabschnitt im Herbst",20,50⟩
private def hindrance : PersonalHindrance := ⟨period,key.tenant,"Krankheitsbedingte Reiseunfähigkeit",25,.yes,.yes,.yes⟩
private def startingRent : AgreedRent := ⟨key,period.extent,25,.found 1000,"EUR",.yes,.yes⟩
private def saving : CreditEntry :=
  ⟨period,"Ersparte betriebsabhängige Kosten",key.landlord,event "Kosten tatsächlich erspart" 26,.savedExpense,.yes,.found 100,"EUR"⟩
private def benefit : CreditEntry :=
  ⟨period,"Erlös aus der tatsächlich gewährten Zwischennutzung",key.landlord,event "Erlös erlangt" 35,.realisedOtherUseBenefit,.yes,.found 200,"EUR"⟩
private def ledger : CreditLedger := ⟨period,42,[saving,benefit],.yes,.yes⟩
private def otherGrant : LandlordThirdUse :=
  ⟨period,key.landlord,"Verein B",event "Vermieterin überlässt tatsächlich dem Verein" 27,.yes,⟨28,some 39,42,.yes⟩,.yes⟩
private def wear : ChangeFromUse :=
  ⟨key,key.thing,"Gebrauchsspuren auf dem Werkstattboden",event "Spuren bei normaler Nutzung festgestellt" 62,.yes,.yes⟩

private def expense : TenantExpense :=
  ⟨⟨key,"Rechnung 017","Entfernung einer nachbarlichen Gefahrenquelle"⟩,event "Ausgabe auf die Mietsache" 62,key.tenant,.yes,.assessed .no .yes⟩
private def manages : VoluntaryManagement :=
  ⟨expense.ref,key.landlord,event "Objektiv fremdes Geschäft übernommen" 60,.yes,.yes,.yes,.yes,.yes,.interestAndWill .yes .yes⟩
private def urgencyDefect : Defect := ⟨⟨key,"Leck im tragenden Teil"⟩,.duringTenancy (event "Regenwasser tritt ein" 50),.yes⟩
private def urgentMatter : Matter := ⟨lease,urgencyDefect,"Konkrete Abdichtung"⟩
private def urgentCosts : TenantRepairExpense :=
  ⟨urgencyDefect.ref,"Sofortabdichtung",key.tenant,event "Rechnung für die Notabdichtung" 63,"Rechnung N",.yes⟩
private def urgentMeasure : UrgentRepair := ⟨urgencyDefect.ref,urgentCosts.action,61,.yes,.yes⟩
private def rights : RightReview where
  knowledge := ⟨urgentMatter,70,some ⟨urgencyDefect.ref,key.tenant,10,.no,.no⟩,none,⟨none,.yes⟩⟩
  closedForNoticeBarInThisContext := .yes
private def urgentReview : SelfRemedyReview := ⟨urgentMatter,urgentCosts.action,61,none,some urgentMeasure,
  some (event "Tatsächlich abgedichtet" 64),some urgentCosts,rights,"Abdichtung am Leck",70⟩
private def urgentExpense : TenantExpense :=
  ⟨⟨key,urgentCosts.id,urgentCosts.action⟩,urgentCosts.incurred,key.tenant,.yes,.fromSelfRemedy urgentReview .yes⟩
private def urgentManagement : VoluntaryManagement :=
  {manages with expense := urgentExpense.ref, handled := event "Sofortabdichtung als Aufgabe übernommen" 61}

private def fixture : Fixture := ⟨key,"Abnehmbare Werkbank M",key.tenant,event "Mieter hat Werkbank angebracht" 35,.yes,.yes⟩
private def fixtureReview : FixtureHandoverReview := ⟨fixture,lease,"Herausgabe des Ateliers",.yes⟩
private def fixtureHandover : RemovalCase :=
  let r : ReimbursementAndRemoval.RemovalKey := ⟨fixtureReview.scopeOfRight,key.thing,fixture.facilityId,key.tenant,key.landlord⟩
  { key := r, asOf := 95, legalTextApplies := .yes, obligationToSurrender := .yes, securityId := "Wegnahmeschaden offen"
    removal := ⟨none,.yes⟩, possession := ⟨some ⟨r,event "Atelier an Vermieterin zurückgegeben" 92,.yes,.yes⟩,.yes⟩ }

private def plan : ThirdUsePlan := ⟨⟨key,"Überlassung U","Toni","Zeitraum und Teil der Werkstatt"⟩,key.tenant,.yes,.no⟩
private def permit : Permit := ⟨plan.ref,key.landlord,event "Vermieterin erlaubt konkret diese Nutzung" 35,⟨35,some 76,100,.yes⟩,.yes⟩
private def permissions : PermitDossier := ⟨plan.ref,90,[permit],.yes⟩
private def permissionRequest : PermissionRequest :=
  ⟨plan.ref,"Ersuchen E",key.tenant,key.landlord,event "Ersuchen über Teil der Werkstatt zugegangen" 24,.yes⟩
private def refusal : Refusal := ⟨permissionRequest,permissionRequest.id,event "Absage dieser Nutzung" 30,key.landlord,.unknown,.yes,.yes⟩
private def terminates : TenantTerminationReview := ⟨lease,plan,36,⟨some refusal,.yes⟩,some ⟨plan.ref,36,.no⟩⟩
private def exercise : TerminationExercise :=
  ⟨key,plan.ref,event "Rechtlich zugeordnete Kündigung geht zu" 36,key.tenant,key.landlord,.found 84,.yes,.yes⟩
private def givenUse : ActualThirdUse := ⟨plan,event "Sam räumt Toni Gebrauch tatsächlich ein" 40,⟨40,some 66,90,.yes⟩,.yes⟩
private def thirdFault : ThirdUseFault :=
  ⟨plan.ref,event "Toni beschädigt beim Gebrauch eine Tür" 49,plan.ref.user,"Schaden bei Nutzung der Werkstatt",.yes,.yes⟩

private def statusOpen (g : Guard) : Bool := !g.established && !g.established false

theorem personRiskAndCreditBothRequireSeparateFacts :
    (hindrance.applies lease).established = true ∧
    (({hindrance with personalToTenant := .no} : PersonalHindrance).applies lease).established false = true ∧
    statusOpen (({hindrance with legallyThisIsTenantSideRiskInTheCase := .unknown} : PersonalHindrance).applies lease) = true ∧
    (saving.applies lease hindrance 42).established = true ∧ (benefit.applies lease hindrance 42).established = true ∧
    (({benefit with legallyOccurredForThisUse := .no} : CreditEntry).applies lease hindrance 42).established false = true ∧
    ledger.remainder lease hindrance startingRent = some 700 := by decide

theorem ledgerDoesNotSumDuplicateOrUnquantifiedBenefits :
    ({ledger with entries := [saving,saving]} : CreditLedger).remainder lease hindrance startingRent = none ∧
    statusOpen (({ledger with entries := [saving,saving]} : CreditLedger).categoriesAndAmounts lease hindrance startingRent) = true ∧
    ({ledger with entries := [saving,{benefit with legallyOccurredForThisUse := .no}]} : CreditLedger).remainder lease hindrance startingRent = some 900 ∧
    ({ledger with entries := [saving,{benefit with legallyOccurredForThisUse := .unknown}]} : CreditLedger).remainder lease hindrance startingRent = none ∧
    ({ledger with entries := [saving,{benefit with assessedAmount := .unknown}]} : CreditLedger).remainder lease hindrance startingRent = none ∧
    ({ledger with entries := [saving,{benefit with unit := "Cent"}]} : CreditLedger).remainder lease hindrance startingRent = none ∧
    ledger.remainder lease hindrance {startingRent with amount := .found 240} = some 0 := by decide

theorem rentExclusionFollowsTheLandlordsCausalThirdPartyUseOnlyWithinItsPeriod :
    (otherGrant.noRent lease 28).established = true ∧ (otherGrant.noRent lease 38).established = true ∧
    (otherGrant.noRent lease 39).established false = true ∧
    (({otherGrant with grantedBy := key.tenant} : LandlordThirdUse).noRent lease 30).established false = true ∧
    statusOpen (({otherGrant with unableToServeTenantDueToThisGrant := .unknown} : LandlordThirdUse).noRent lease 30) = true := by decide

theorem physicalWearRequiresConformingUseInThisLease :
    (wear.notImputed lease 64).established = true ∧
    (({wear with dueToContractuallyConformingUse := .no} : ChangeFromUse).notImputed lease 64).established false = true ∧
    statusOpen (({wear with dueToContractuallyConformingUse := .unknown} : ChangeFromUse).notImputed lease 64) = true ∧
    (({wear with thing := "Nicht vermietet"} : ChangeFromUse).notImputed lease 64).established false = true := by decide

theorem substituteExpenseNeedsItsOwnAccruedGroundAndCannotDuplicateUrgentRemedy :
    (manages.reimburse expense lease 70).established = true ∧
    statusOpen (manages.reimburse {expense with priority := .assessed .no .unknown} lease 70) = true ∧
    (manages.reimburse {expense with priority := .assessed .yes .yes} lease 70).established false = true ∧
    (({manages with knowinglyHandledForThisLandlord := .no} : VoluntaryManagement).reimburse expense lease 70).established false = true ∧
    (urgentReview.expenseRecovery true).established = true ∧
    (urgentExpense.fallback lease 70).established false = true ∧
    statusOpen (({urgentExpense with incurred := event "Anderer Beleg" 63} : TenantExpense).fallback lease 70) = true := by decide

theorem enrichmentAndExpenseReimbursementHaveIndependentRequirements :
    (manages.reimburse expense lease 70).established = true ∧ (manages.restitutionOfBenefit expense lease 70).established false = true ∧
    (({manages with rule := .benefitOnly .yes .yes .yes} : VoluntaryManagement).reimburse expense lease 70).established false = true ∧
    (({manages with rule := .benefitOnly .yes .yes .yes} : VoluntaryManagement).restitutionOfBenefit expense lease 70).established = true ∧
    statusOpen (({manages with rule := .benefitOnly .yes .yes .unknown} : VoluntaryManagement).restitutionOfBenefit expense lease 70) = true ∧
    (({manages with rule := .approved (event "Vermieterin genehmigt" 66) .yes} : VoluntaryManagement).reimburse expense lease 70).established = true ∧
    (({manages with rule := .mandatoryDuty .yes .yes} : VoluntaryManagement).reimburse expense lease 70).established = true := by decide

private def connectsWithPermission (r : FixtureHandoverReview) (record : RemovalCase) : Bool :=
  (r.connect record).any fun actual => actual.permission.established

theorem fixtureRightAndItsEnforcementUseTheCorrespondingThing :
    (fixture.removalRight lease 95).established = true ∧
    (({fixture with tenantActuallyFittedIt := .no} : Fixture).removalRight lease 95).established false = true ∧
    connectsWithPermission fixtureReview fixtureHandover = true ∧
    (fixtureReview.connect {fixtureHandover with key := {fixtureHandover.key with installation := "Fremde Einrichtung"}}).isNone = true ∧
    connectsWithPermission fixtureReview {fixtureHandover with ground := .assessed .no} = false ∧
    connectsWithPermission {fixtureReview with limitsOfExerciseLegallyCleared := .unknown} fixtureHandover = false := by decide

theorem permissionAndThirdPartyFaultTestDifferentFacts :
    (permissions.permission plan lease 49).established = true ∧
    (permissions.permission plan lease 31).established false = true ∧
    statusOpen (({permissions with approvals := [],completeForThisLeaseAndUsage := .unknown} : PermitDossier).permission plan lease 49) = true ∧
    (thirdFault.imputed givenUse lease 70).established = true ∧
    (({thirdFault with occurred := event "Vorgang nach Ende der Überlassung" 66} : ThirdUseFault).imputed givenUse lease 70).established false = true ∧
    (({thirdFault with user := "Andere Person"} : ThirdUseFault).imputed givenUse lease 70).established false = true ∧
    statusOpen (({thirdFault with thisIsFaultOfThisThirdUser := .disputed} : ThirdUseFault).imputed givenUse lease 70) = true := by decide

private def subleaseNeedsPermission (s : ThirdUsePlan) (record : PermitDossier) (time : Tick) : Bool :=
  (permissionRules s lease record time).any fun b => b.sources.contains subleaseSource && b.supported

theorem aSpecifiedSubleaseRequiresTheCorrespondingPermission :
    subleaseNeedsPermission {plan with isSubletting := .yes} {permissions with approvals := []} 49 = true ∧
    subleaseNeedsPermission {plan with isSubletting := .yes} permissions 49 = false ∧
    subleaseNeedsPermission plan {permissions with approvals := []} 49 = false := by decide

theorem statutoryNoticeRequiresRefusalAbsenceOfPersonalGroundAndLaterEffectiveDate :
    terminates.mayGiveNotice.established = true ∧
    ({terminates with reason := some ⟨plan.ref,36,.yes⟩} : TenantTerminationReview).mayGiveNotice.established false = true ∧
    statusOpen ({terminates with reason := none} : TenantTerminationReview).mayGiveNotice = true ∧
    statusOpen ({terminates with refusal := {}} : TenantTerminationReview).mayGiveNotice = true ∧
    statusOpen ({terminates with refusal := ⟨some {refusal with respondsTo := "Fremde Anfrage"},.unknown⟩} : TenantTerminationReview).mayGiveNotice = true ∧
    ({terminates with refusal := ⟨some {refusal with respondsTo := "Fremde Anfrage"},.yes⟩} : TenantTerminationReview).mayGiveNotice.established false = true ∧
    (exercise.effect terminates 38).established = true ∧
    (terminationExerciseRule exercise terminates 38).eventAt = some 84 ∧
    (({exercise with takesEffectAt := .found 36} : TerminationExercise).effect terminates 38).established false = true ∧
    (exercise.effect {terminates with lease := {lease with period := {lease.period with endsBefore := some 75}}} 38).established false = true ∧
    statusOpen (({exercise with takesEffectAt := .unknown} : TerminationExercise).effect terminates 38) = true := by decide

private def demo (id description : String) (time : Tick) (findings : List (Branch String))
    (issues : List String := []) : PackageCase :=
  ⟨"LU-" ++ id,description,findings,some time,[],issues⟩

private def creditCase (id description : String) (record : CreditLedger) :=
  demo id description record.assessment
    ([personalHindranceRule hindrance lease] ++ record.entries.map (creditRule · lease hindrance record.assessment) ++
      [record.balanceRule lease hindrance startingRent])

private def expensesCase (id description : String) (r : VoluntaryManagement) (e : TenantExpense) :=
  demo id description 70 (expenseRules r e lease 70)

private def terminationCase (id description : String) (c : TenantTerminationReview) :=
  demo id description c.atTime c.findings

def cases : List PackageCase := [
  creditCase "PERSOENLICH-KOSTEN-UND-ERLOES" "Sam kann aus belegten persönlichen Gründen nicht in das Atelier reisen. Die Vermieterin spart im bezeichneten Abschnitt 100 EUR und erlangt weitere 200 EUR durch anderweitige Verwertung. Abgerechnet werden diese zwei Vorteile auf den für diesen Abschnitt rechtlich bestimmten Ausgangsbetrag von 1.000 EUR." ledger,
  creditCase "NUR-VORGESTELLTER-VORTEIL" "Ein möglicher Nutzungsvertrag wird ausdrücklich nicht verwirklicht. Der geschätzte Vorteil tritt nach der Akte tatsächlich nicht ein." {ledger with entries := [saving,{benefit with legallyOccurredForThisUse := .no}]},
  creditCase "WERT-OFFEN" "Die Ersparnis und die Realisierung eines Erlöses sind festgestellt. Der rechtlich anzurechnende Wert des Erlöses ist offen." {ledger with entries := [saving,{benefit with assessedAmount := .unknown}]},
  creditCase "DOPPELTER-ANRECHNUNGSBELEG" "Ein identischer Beleg über Ersparnisse steht zweimal in der Liste. Der einzelne Anrechnungsgrund bleibt nachgewiesen. Die Mehrfacherfassung sperrt die Rechnung." {ledger with entries := [saving,saving]},
  demo "PERSOENLICH-EINORDNUNG-OFFEN" "Eine Reiseunfähigkeit ist festgestellt. Ihre Zuordnung zum persönlichen Verwendungsrisiko bleibt offen." 25
    [personalHindranceRule {hindrance with legallyThisIsTenantSideRiskInTheCase := .unknown} lease],
  demo "VERMIETER-UEBERLAESST-WEITERE-NUTZUNG" "Die Vermieterin überlässt denselben Mietgebrauch dem Verein und kann ihn dem Mieter vom Zeitpunkt 28 bis vor 39 deswegen nicht mehr gewähren. Sams eigene Verhinderung betrifft die gesondert bezeichnete Ursache des Nutzungsausfalls." 30
    [personalHindranceRule {hindrance with assessedAt := 30} lease,landlordThirdUseRule otherGrant lease 30],
  demo "VERMIETER-WIEDER-LEISTUNGSFAEHIG" "Der gerade durch die Überlassung verursachte Nutzungsausfall ist am Zeitpunkt 39 bereits beendet." 39
    [landlordThirdUseRule otherGrant lease 39],
  demo "FREMDE-VERMIETER-UEBERLASSUNG" "Sam selbst hat dem Verein die Nutzung eingeräumt. § 537 Abs. 2 wird für das Überlassen durch die Vermieterin geprüft." 30
    [landlordThirdUseRule {otherGrant with grantedBy := key.tenant} lease 30],
  demo "UEBERLASSUNG-URSACHE-OFFEN" "Die konkrete Überlassung durch die Vermieterin ist festgestellt. Ihre Ursächlichkeit für den Nutzungsausfall bleibt offen." 30
    [landlordThirdUseRule {otherGrant with unableToServeTenantDueToThisGrant := .unknown} lease 30],
  demo "ABNUTZUNG-VERTRAGSGEMAESS" "Die Gebrauchsspuren am Werkstattboden beruhen nach der Fallbeurteilung auf vertragsgemäßem Gebrauch." 64 [wearRule wear lease 64],
  demo "ABNUTZUNG-VERTRAGSWIDRIG" "Der konkret bezeichnete Gebrauch ist in der Fallakte ausdrücklich als vertragswidrig beurteilt." 64
    [wearRule {wear with dueToContractuallyConformingUse := .no} lease 64]
    ["Entstehung, Zurechnung und Umfang eines möglichen Schadensersatzanspruchs bleiben getrennt zu prüfen."],
  demo "ABNUTZUNG-EINORDNUNG-OFFEN" "Der Werkstattboden ist beschädigt. Der vertragsgemäße Gebrauch als konkrete Ursache bleibt offen." 64
    [wearRule {wear with dueToContractuallyConformingUse := .unknown} lease 64],
  expensesCase "GOA-AUFWENDUNGSERSATZ" "Der Mieter hat ein Geschäft der Vermieterin ohne Auftrag oder sonstiges Recht übernommen. Interesse und rechtlich beurteilte Willensübereinstimmung sowie die Erforderlichkeit der Aufwendung sind belegt. Die eigenständige GoA-Prüfung ist für diese Ausgabe eröffnet." manages expense,
  expensesCase "GOA-IRRTUEMLICH-EIGENES-GESCHAEFT" "Sam behandelt die Maßnahme nach den Fallbelegen irrtümlich als sein eigenes Geschäft. Die eigenständige GoA-Prüfung verlangt die Führung für einen fremden Geschäftsherrn." {manages with knowinglyHandledForThisLandlord := .no} expense,
  expensesCase "GOA-ANDERER-SPEZIALVORRANG" "Für gerade diesen Aufwand besteht bereits der besondere Ersatzanspruch nach § 536a Abs. 2. Der anschließende GoA-Ersatz für denselben Aufwand ist gesperrt." manages {expense with priority := .assessed .yes .yes},
  demo "GOA-AUS-DRINGLICHER-SELBSTBESEITIGUNG" "Die notwendige Abdichtung ist als dringliche und tatsächlich durchgeführte Selbstbeseitigung mit derselben Rechnung positiv geprüft. Die Ergebnisse aus § 536a Abs. 2 werden für die § 539-Prüfung übernommen." 70
    (urgentReview.findings ++ expenseRules urgentManagement urgentExpense lease 70),
  expensesCase "GOA-ZUGANG-OFFEN" "Der besondere Ersatzanspruch ist ausdrücklich ausgeschlossen. Offen bleibt, ob für genau diese Aufwendung ein Rückgriff auf GoA rechtlich möglich ist." manages {expense with priority := .assessed .no .unknown},
  expensesCase "GOA-GENEHMIGT" "Die Vermieterin hat die gerade bezeichnete Geschäftsführung nach ihrer Übernahme genehmigt." {manages with rule := .approved (event "Vermieterin genehmigt" 66) .yes} expense,
  expensesCase "GOA-PFLICHT-DECKUNG" "Ohne die Übernahme hätte die Vermieterin eine rechtlich einschlägige, im öffentlichen Interesse liegende Pflicht nicht rechtzeitig erfüllt." {manages with rule := .mandatoryDuty .yes .yes} expense,
  expensesCase "GOA-BEREICHERUNG" "Die § 683-Voraussetzungen des Aufwendungsersatzes fehlen nach Prüfung. Die Vermieterin hat konkret belegtes Herausgabegut erlangt und schuldet die Herausgabe im geprüften Umfang nach Bereicherungsrecht." {manages with rule := .benefitOnly .yes .yes .yes} expense,
  expensesCase "GOA-BEREICHERUNG-REICHWEITE-OFFEN" "Die Vermieterin hat aus dem Geschäft einen Vorteil erlangt. Ob er nach Bereicherungsrecht im bezeichneten Umfang herauszugeben ist, bleibt offen." {manages with rule := .benefitOnly .yes .yes .unknown} expense,
  demo "EINRICHTUNG-WEGNAHME-NACH-RUECKGABE" "Sam hat die Werkbank an der Mietsache angebracht. Die zur Herausgabe berechtigte Vermieterin hat die Hauptsache zurückerhalten und die Wegnahmevoraussetzungen aus § 258 sind gesondert erfasst." 95
    (fixtureReview.findings fixtureHandover) ["Ein Abwendungsrecht nach § 552, die nähere dingliche Zuordnung und weitere Grenzen bedürfen eines eigenen Befunds, soweit einschlägig."],
  demo "EINRICHTUNG-NUR-LOSE-ABGESTELLT" "Die Werkbank ist als möglicher Einrichtungsgegenstand identifiziert. Der Mieter hat sie ausdrücklich nur lose in die Werkstatt gestellt." 64
    [fixtureRule {fixture with tenantActuallyFittedIt := .no} lease 64],
  demo "EINRICHTUNG-FREMDER-HERAUSGABEBELEG" "Die § 258-Herausgabeakte erfasst eine andere Einrichtung. Das nachgewiesene mietrechtliche Wegnahmerecht bezieht sich nur auf die bezeichnete eigene Einrichtung." 95
    (fixtureReview.findings {fixtureHandover with key := {fixtureHandover.key with installation := "Andere fremde Werkbank"}}),
  demo "DRITTER-ERLAUBNIS-EXAKT" "Der Vermieterin ist die benannte Nutzung durch Toni bekannt. Sie hat diese konkret im geprüften Umfang für den Zeitpunkt 49 erlaubt." 49
    (permissionRules plan lease permissions 49),
  demo "DRITTER-ERLAUBNIS-ERST-SPAETER" "Die einzige einschlägige Erlaubnis geht dem Mieter erst am Zeitpunkt 35 zu. Die Akte über frühere wirksame Erlaubnisse ist vollständig." 31
    (permissionRules plan {lease with asOf := 31} {permissions with observedThrough := 31} 31),
  demo "DRITTER-ERLAUBNIS-FREMDER-UMFANG" "Eine wirksame Erlaubnis deckt eine andere Nutzungsfläche. Weitere Erlaubnisse sind in der für diesen Zeitraum geschlossenen Beweisakte ausdrücklich ausgeschlossen." 49
    (permissionRules plan {lease with asOf := 49} {
      permissions with
      observedThrough := 49
      approvals := [{permit with plan := {permit.plan with grantedExtent := "Anderer Raum"}}]
    } 49),
  demo "DRITTER-UNTERMIETE-OHNE-ERLAUBNIS" "Der konkret geplante Gebrauch durch Toni ist als Untervermietung bestimmt. Nach vollständiger Prüfung liegt dafür keine Erlaubnis vor." 49
    (permissionRules {plan with isSubletting := .yes} lease {permissions with approvals := []} 49),
  demo "DRITTER-ERLAUBNIS-OFFEN" "Die konkrete Rechtsnatur als Drittüberlassung ist geklärt. Ob für diese Nutzung eine Erlaubnis vorliegt, kann die unvollständige Akte nicht beantworten." 49
    (permissionRules plan {lease with asOf := 49} {permissions with observedThrough := 49, approvals := [],completeForThisLeaseAndUsage := .unknown} 49),
  terminationCase "DRITTER-ECHTE-VERWEIGERUNG" "Die Vermieterin lehnt das konkrete Erlaubnisersuchen ab. Ein wichtiger Grund in Tonis Person ist ausdrücklich ausgeschlossen." terminates,
  terminationCase "DRITTER-WICHTIGER-GRUND" "Die konkrete Anfrage ist abgelehnt. Ein wichtiger Grund gerade in der Person des vorgesehenen Dritten ist rechtlich belegt." {terminates with reason := some ⟨plan.ref,36,.yes⟩},
  terminationCase "DRITTER-PERSONALGRUND-OFFEN" "Eine ausdrückliche Ablehnung ist festgestellt. Die Bewertung eines möglichen wichtigen Grunds in der Person des konkreten Dritten bleibt offen." {terminates with reason := none},
  terminationCase "DRITTER-KEIN-BELEG-FUER-VERWEIGERUNG" "Die Anfrage ist bekannt. Die offene Akte enthält keine rechtlich zugeordnete Ablehnung." {terminates with refusal := {}},
  demo "DRITTER-KUENDIGUNGSFRIST-BELEGT" "Die wirksame Kündigungserklärung ist am Zeitpunkt 36 zugegangen. Das rechtlich bestimmte Vertragsende nach gesetzlicher Frist liegt am Zeitpunkt 84." 38
    (terminates.findings ++ [terminationExerciseRule exercise terminates 38]),
  demo "DRITTER-KUENDIGUNGSFRIST-OFFEN" "Der Zugang der Kündigung und das besondere Kündigungsrecht sind geprüft. Der aus der Frist folgende Wirkungszeitpunkt ist noch offen." 38
    [terminationExerciseRule {exercise with takesEffectAt := .unknown} terminates 38],
  demo "DRITTER-VERSCHULDEN-TROTZ-ERLAUBNIS" "Toni hat bei der tatsächlich überlassenen und von der Vermieterin erlaubten Nutzung schuldhaft eine Tür beschädigt." 70
    (permissionRules plan lease permissions 49 ++ [thirdUseFaultRule thirdFault givenUse lease 70]),
  demo "DRITTER-VERSCHULDEN-OHNE-ERLAUBNIS" "Toni verursacht bei der tatsächlich überlassenen Nutzung den konkret festgestellten Vorfall schuldhaft. Die vollständige Akte belegt ausdrücklich keine Erlaubnis für sie." 70
    (permissionRules plan lease {permissions with approvals := []} 49 ++ [thirdUseFaultRule thirdFault givenUse lease 70]),
  demo "DRITTER-SPAETERER-VORFALL" "Der Dritte hat seinen tatsächlich überlassenen Gebrauch beendet. Ein Vorgang genau an der Grenze gehört zu einem späteren Zeitraum." 70
    [thirdUseFaultRule {thirdFault with occurred := event "Vorgang nach Ende der Überlassung" 66} givenUse lease 70],
  demo "DRITTER-VERSCHULDEN-STREITIG" "Tatsächliche Überlassung und Gebrauch sind belegt. Tonis eigenes Verschulden ist nach den Eingabebelegen streitig." 70
    [thirdUseFaultRule {thirdFault with thisIsFaultOfThisThirdUser := .disputed} givenUse lease 70] ]

end Examples

def package : Package where
  id := "lease-use-expenses-and-third-party"
  title := "Mietgebrauch, Aufwendungen und Gebrauchsüberlassung an Dritte"
  cases := Examples.cases

end GermanLegalLean.BGB.LeaseUseExpensesAndThirdParty
