import GermanLegalLean.Statutes.BGB.BusinessManagementSideDuties
import GermanLegalLean.Statutes.BGB.EnrichmentClaims

namespace GermanLegalLean.BGB.BusinessManagementBenefits

open BusinessManagementWithoutMandate
open BusinessManagementSideDuties (NoticeOpportunity Waiting Information AssetReceipt OwnUse RestrictedGround)
open EnrichmentClaims (Benefit)
open PaidBusinessManagement (fact gap chronology)
open PerformanceBreach (Occurrence)
open Obligations (Datum)

abbrev regularExpensesSource := "bgb.683.0.1.expenses-for-takeover-in-principals-interest-and-will"
abbrev dutyExpensesSource := "bgb.683.0.2.expenses-despite-opposition-under-section-679"
abbrev restitutionSource := "bgb.684.0.1.surrender-actual-enrichment-if-section-683-conditions-absent"
abbrev approvalSource := "bgb.684.0.2.approval-gives-the-section-683-expense-claim"
abbrev noIntentionSource := "bgb.685.1.1.no-claim-if-manager-did-not-intend-to-demand-reimbursement"
abbrev maintenanceDoubtSource := "bgb.685.2.1.presumed-no-demand-for-maintenance-between-ancestors-and-descendants"
abbrev mistakenIdentitySource := "bgb.686.0.1.true-principal-gains-rights-and-duties-despite-mistaken-identity"
abbrev mistakenlyOwnSource := "bgb.687.1.1.sections-677-to-686-inapplicable-to-fremdgeschaeft-mistaken-for-own"
abbrev reciprocalSource := "bgb.687.2.2.claimant-principal-then-owes-section-684-sentence-one-restitution"

structure InterestAtTakeover where
  ref : Ref
  owner : String
  time : Tick
  takeOverWasInRealPrincipalsInterest : Evidence := .unknown
  deriving Repr

def InterestAtTakeover.applies (i : InterestAtTakeover) (m : Management) : Guard :=
  if i.ref != m.ref || i.owner != m.ref.principal || i.time != m.undertook.atTime then
    gap regularExpensesSource "Interesse des wirklichen Geschäftsherrn an genau dieser Übernahme zu ihrer tatsächlichen Zeit"
  else fact regularExpensesSource "Die Übernahme des bezeichneten Geschäfts entsprach dem Interesse des wirklichen Geschäftsherrn"
    i.takeOverWasInRealPrincipalsInterest

structure EntitlementReview where
  interest : InterestAtTakeover
  will : WillReview
  specialDuty : PriorityReview
  deriving Repr

def EntitlementReview.regular (e : EntitlementReview) (m : Management) : Guard := .all [
  m.genuine regularExpensesSource,e.interest.applies m,e.will.favorsTakeover m regularExpensesSource]

def EntitlementReview.despiteOpposition (e : EntitlementReview) (m : Management) : Guard := .all [
  m.genuine dutyExpensesSource,e.specialDuty.disregards m m.undertook m.ref.subject,
  .any [e.interest.applies m,e.will.opposesTakeover m dutyExpensesSource]]

def EntitlementReview.entitledByTakeover (e : EntitlementReview) (m : Management) : Guard := .any [
  e.regular m,e.despiteOpposition m]

structure Approval where
  ref : Ref
  issuerOrRepresentative : String
  approvedByTheActualPrincipal : Evidence := .unknown
  approvalEffectivelyReached : Occurrence
  concernsThisPreviouslyManagedBusiness : Evidence := .unknown
  becameEffectiveAfterTakeoverAtSameMark : Evidence := .unknown
  effectiveFrom : Datum Tick
  retroactiveEffectExpresslyEstablished : Evidence := .unknown
  namedDeclarantRepresentedTheActualPrincipal : Evidence := .unknown
  deriving Repr

def Approval.bound (a : Approval) (m : Management) : Guard := .all [
  m.genuine approvalSource,
  .check "Nachträgliche Genehmigung betrifft genau die bezeichnete Geschäftsübernahme und hat einen identifizierten Erklärenden"
    (a.ref == m.ref && !a.issuerOrRepresentative.isEmpty),
  ({ref := a.ref,event := a.approvalEffectivelyReached} : Point).bound m.ref m.asOf approvalSource "Rechtlich wirksame Genehmigung wurde tatsächlich erklärt",
  chronology approvalSource [m.undertook,a.approvalEffectivelyReached],
  PaidBusinessManagement.ordered approvalSource "Die Genehmigung erfolgte nach der konkret erfolgten Übernahme" m.undertook a.approvalEffectivelyReached
    a.becameEffectiveAfterTakeoverAtSameMark,
  fact approvalSource "Tatsächlich genehmigt hat der Geschäftsherr oder eine für genau diese Erklärung rechtlich berechtigte Person"
    a.approvedByTheActualPrincipal,
  (if a.issuerOrRepresentative == m.ref.principal then .top else
    fact approvalSource "Abweichender Erklärender vertrat den konkret bezeichneten tatsächlichen Geschäftsherrn bei dieser Genehmigung wirksam"
      a.namedDeclarantRepresentedTheActualPrincipal),
  fact approvalSource "Die nachträgliche Genehmigung gilt der konkret erfolgten fremden Geschäftsführung"
    a.concernsThisPreviouslyManagedBusiness,
  a.effectiveFrom.checked "Rechtlicher Wirkungsbeginn genau dieser Genehmigung" [approvalSource] fun begins => .all [
    .check "Wirkungszeitpunkt liegt innerhalb der zeitlichen Prüfung der tatsächlich übernommenen Geschäftsführung"
      (m.undertook.atTime ≤ begins && begins ≤ m.asOf),
    if begins < a.approvalEffectivelyReached.atTime then
      fact approvalSource "Rechtlich rückwirkender Wirkungsbeginn dieser Genehmigung ist eigenständig festgestellt"
        a.retroactiveEffectExpresslyEstablished
    else .top]]

inductive ApprovalReview where
  | approved (record : Approval)
  | noEffectiveApproval (checkedThrough : Tick) (affirmativelyAbsentThroughThen : Evidence)
  | unknown | disputed
  deriving Repr

def ApprovalReview.operative (v : ApprovalReview) (m : Management) : Guard :=
  match v with
  | .approved a => a.bound m
  | .noEffectiveApproval through known =>
    if through < m.asOf then gap approvalSource "Ergebnisse der Genehmigungsprüfung reichen nicht bis zum maßgeblichen Bewertungszeitpunkt"
    else if known == .yes then .deny (fact approvalSource "Keine das konkrete Geschäft wirksam genehmigende Erklärung bis zum Bewertungszeitpunkt" known)
    else if known == .disputed then fact approvalSource "Vorliegen einer das konkrete Geschäft genehmigenden Erklärung streitig" known
    else gap approvalSource "Keine gesicherte vollständige Aussage über eine wirksame konkrete Genehmigung"
  | .unknown => gap approvalSource "Wirksame nachträgliche Genehmigung genau dieser Geschäftsführung"
  | .disputed => fact approvalSource "Nachträgliche Genehmigung des konkreten Geschäfts ist streitig" .disputed

def ApprovalReview.operativeWith (v : ApprovalReview) (m : Management) (event : Occurrence) : Guard :=
  match v with
  | .approved a =>
    if a.ref != m.ref then gap approvalSource "Genehmigung bezieht sich auf ein anderes Geschäft"
    else .all [v.operative m,chronology approvalSource [m.undertook,a.approvalEffectivelyReached,event]]
  | _ => v.operative m

structure FamilyMaintenance where
  ref : Ref
  giver : String
  receiver : String
  given : Occurrence
  ancestorsOrDescendantsOfOneAnother : Evidence := .unknown
  wasActualMaintenance : Evidence := .unknown
  doubtRemainsAfterExaminingIntent : Evidence := .unknown
  deriving Repr

def FamilyMaintenance.presumedNoDemand (f : FamilyMaintenance) (m : Management) : Guard := .all [
  m.genuine maintenanceDoubtSource,
  .check "Geprüfter Unterhalt wurde exakt zwischen dem Geschäftsführer und dem tatsächlichen Geschäftsherrn gewährt"
    (f.ref == m.ref && f.giver == m.ref.manager && f.receiver == m.ref.principal),
  ({ref := f.ref,event := f.given} : Point).bound m.ref m.asOf maintenanceDoubtSource "Eine konkrete Unterhaltsleistung wurde tatsächlich erbracht",
  chronology maintenanceDoubtSource [m.undertook,f.given],
  .check "Unterhaltsleistung gehört zeitlich zur übernommenen Geschäftsführung" (m.undertook.atTime ≤ f.given.atTime),
  fact maintenanceDoubtSource "Geber und Empfänger sind Eltern oder Voreltern und Abkömmlinge in einer der beiden gesetzlichen Richtungen"
    f.ancestorsOrDescendantsOfOneAnother,
  fact maintenanceDoubtSource "Konkret bewirkte Leistung ist Unterhalt für den bezeichneten Empfänger" f.wasActualMaintenance,
  fact maintenanceDoubtSource "Nach Beurteilung der gegenteiligen Belege verbleiben Zweifel am Erstattungswillen" f.doubtRemainsAfterExaminingIntent]

inductive DemandIntention where
  | intended (provedForThisManagement : Evidence)
  | didNotIntend (affirmativelyEstablished : Evidence)
  | doubtfulMaintenance (actualMaintenance : FamilyMaintenance)
  | unknown | disputed
  deriving Repr

def DemandIntention.bars (i : DemandIntention) (m : Management) : Guard := .all [m.genuine noIntentionSource,
  match i with
  | .intended proved =>
    if proved == .yes then .deny (fact noIntentionSource "Geschäftsführer hatte rechtlich festgestellte Absicht, vom wirklichen Geschäftsherrn Ersatz zu verlangen" proved)
    else if proved == .disputed then fact noIntentionSource "Absicht, Ersatz vom Geschäftsherrn zu verlangen, streitig" proved
    else gap noIntentionSource "Fehlender positiver Absichtsbeleg ersetzt keine Feststellung fehlender Ersatzabsicht"
  | .didNotIntend proved => fact noIntentionSource "Geschäftsführer wollte vom Geschäftsherrn nachweislich keinen Ersatz verlangen" proved
  | .doubtfulMaintenance f =>
    let inference := f.presumedNoDemand m
    if inference.established false then gap noIntentionSource "Ohne einschlägige Unterhaltsvermutung bleibt der tatsächliche Erstattungswille eigenständig festzustellen"
    else inference
  | .unknown => gap noIntentionSource "Ersatzabsicht bei der konkreten Übernahme"
  | .disputed => fact noIntentionSource "Ersatzabsicht ist in dieser Geschäftsführung streitig" .disputed]

structure Outlay where
  point : Point
  expense : String
  incurredBy : String
  kind : MandateExpenses.ExpenseKind
  amountCents : Datum Nat
  madeForThisManagement : Evidence := .unknown
  reasonablyNecessaryWhenMade : Evidence := .unknown
  afterTakeoverAtSharedMark : Evidence := .unknown
  deriving Repr

def Outlay.eligible (o : Outlay) (m : Management) (approval : ApprovalReview) (e : EntitlementReview) (i : DemandIntention) : Guard := .all [
  .any [e.entitledByTakeover m,approval.operativeWith m o.point.event],
  .deny (i.bars m),
  .check "Konkret entstandene Position gehört zu den Aufwendungen dieses Geschäftsführers" (!o.expense.isEmpty && o.incurredBy == m.ref.manager),
  o.point.bound m.ref m.asOf MandateExpenses.reimbursementSource "Konkrete Aufwendung wurde tatsächlich getätigt",
  chronology regularExpensesSource [m.undertook,o.point.event],
  earlierOrSame regularExpensesSource "Aufwendung ist der schon übernommenen konkreten Geschäftsführung zugeordnet"
    m.undertook o.point.event o.afterTakeoverAtSharedMark,
  fact MandateExpenses.reimbursementSource "Konkrete Aufwendung dient der Durchführung genau dieser Geschäftsführung" o.madeForThisManagement,
  fact MandateExpenses.reimbursementSource "Der Geschäftsführer durfte diese Aufwendung nach den damaligen Umständen für erforderlich halten"
    o.reasonablyNecessaryWhenMade]

def Outlay.reimbursed (o : Outlay) (m : Management) (approval : ApprovalReview) (e : EntitlementReview) (i : DemandIntention)
    (next : Nat → Guard) : Guard := .all [
  o.eligible m approval e i,
  (match o.kind with
  | .paidOrExpendedAsset => .top
  | .incurredLiability _ => .check "Unbezahlte Verbindlichkeit muss zunächst über die getrennte Befreiungsposition geprüft werden" false
  | .unknown => gap MandateExpenses.reimbursementSource "Tatsächliche Ausgabe oder nur eingegangene Verbindlichkeit"
  | .disputed => fact MandateExpenses.reimbursementSource "Art der Aufwendung ist streitig" .disputed),
  o.amountCents.checked "Rechtlich zugeordneter Wert der tatsächlich getätigten Aufwendung" [MandateExpenses.reimbursementSource] fun amount =>
    .all [.check "Geprüfte Ausgabe ist positiv beziffert" (0 < amount),next amount]]

def Outlay.withDebt (o : Outlay) (m : Management) (approval : ApprovalReview) (e : EntitlementReview)
    (i : DemandIntention) (check : ReimbursementAndRemoval.ReleaseCase → Guard) : Guard :=
  match o.kind with
  | .incurredLiability debt => .all [o.eligible m approval e i,
    .check "Übernommene Verbindlichkeit betrifft genau die bezeichnete Aufwendung" (sameEvent o.point.event debt.assumption),
    let key : ReimbursementAndRemoval.ExpenseKey := ⟨o.expense,m.ref.manager,m.ref.principal,m.ref.subject⟩
    check ⟨key,m.asOf,m.pinnedCivilLawApplies,.yes,debt,{}⟩]
  | .paidOrExpendedAsset => .bottom
  | .unknown => gap MandateExpenses.reimbursementSource "Tatsächlich eingegangene und noch wirksame Drittverbindlichkeit"
  | .disputed => fact MandateExpenses.reimbursementSource "Eingehung der konkreten Drittverbindlichkeit streitig" .disputed

def Outlay.releaseOwed (o : Outlay) (m : Management) (approval : ApprovalReview) (e : EntitlementReview)
    (i : DemandIntention) : Guard := o.withDebt m approval e i ReimbursementAndRemoval.ReleaseCase.release

def Outlay.principalMayGiveSecurity (o : Outlay) (m : Management) (approval : ApprovalReview) (e : EntitlementReview)
    (i : DemandIntention) : Guard := o.withDebt m approval e i ReimbursementAndRemoval.ReleaseCase.mayGiveSecurity

structure MistakenIdentity where
  ref : Ref
  believedPrincipal : String
  whenTakingOver : Occurrence
  genuinelyBelievedThatOtherPersonWasPrincipal : Evidence := .unknown
  deriving Repr

def MistakenIdentity.truePrincipalPosition (a : MistakenIdentity) (m : Management) (entitledOrObligedPerson : String) : Guard := .all [
  m.genuine mistakenIdentitySource,
  .check "Der belegte Irrtum betrifft die Identität eines anderen Geschäftsherrn bei genau dieser Übernahme"
    (a.ref == m.ref && sameEvent a.whenTakingOver m.undertook && !a.believedPrincipal.isEmpty &&
      a.believedPrincipal != m.ref.principal && a.believedPrincipal != m.ref.manager),
  ({ref := a.ref,event := a.whenTakingOver} : Point).bound m.ref m.asOf mistakenIdentitySource "Der Identitätsirrtum betrifft den Zeitpunkt der Übernahme",
  fact mistakenIdentitySource "Geschäftsführer hielt bei der Übernahme eine andere Person wirklich für den Geschäftsherrn"
    a.genuinelyBelievedThatOtherPersonWasPrincipal,
  (match m.intention with
    | .forAnother believed _ => believed.checked "Person, für die der Geschäftsführer die Sache nach seiner damaligen Überzeugung besorgte"
        [mistakenIdentitySource] fun named => .check "Irrtum betrifft den im selben Übernahmeakt tatsächlich gemeinten Geschäftsherrn"
          (named == a.believedPrincipal)
    | _ => .bottom),
  .check "Rechte und Pflichten aus der Geschäftsführung betreffen den wirklichen Geschäftsherrn" (entitledOrObligedPerson == m.ref.principal)]

def Management.mistakenAsOwn (m : Management) : Guard := .all [m.actualForeignBusiness mistakenlyOwnSource,
  match m.relation with
  | .neutralButTreatedForAnother _ => gap mistakenlyOwnSource "Objektiv fremde Angelegenheit unabhängig vom tatsächlichen Irrtum über die eigene Angelegenheit"
  | _ => .top,
  match m.intention with
  | .believedEntirelyOwn established => fact mistakenlyOwnSource "Geschäftsführer hielt ein tatsächlich fremdes Geschäft im Übernahmezeitpunkt für sein eigenes" established
  | .forAnother believed established =>
    let purpose := m.foreignPurpose believed established mistakenlyOwnSource
    if purpose.established then .deny purpose
    else if !purpose.established false then purpose
    else gap mistakenlyOwnSource "Ob ein Irrtum über die Fremdheit der Sache bestand, muss eigenständig beurteilt werden"
  | .treatedAsOwn knew =>
    if knew == .yes then .deny (fact mistakenlyOwnSource "Die Sache wurde nachweislich wissentlich unberechtigt als eigene behandelt" knew)
    else if knew == .disputed then fact mistakenlyOwnSource "Wissentliche Behandlung oder bloßer Irrtum ist streitig" knew
    else gap mistakenlyOwnSource "Behandlung als eigene Angelegenheit entscheidet die irrige Annahme und die Wissentlichkeit nicht"
  | .unknown => gap mistakenlyOwnSource "Ob der Geschäftsführer das fremde Geschäft irrtümlich für ein eigenes hielt"
  | .disputed => fact mistakenlyOwnSource "Annahme eines eigenen Geschäfts streitig" .disputed]

inductive AssertedGround where
  | governance (measure : CourseOfConduct) (will : WillReview) (priority : PriorityReview)
  | takeoverLoss (loss : TakeoverDamage) (will : WillReview) (priority : PriorityReview)
      (capacity : CapacityAt) (emergency : TakeoverRescueReview)
  | notice (review : NoticeOpportunity)
  | waiting (review : Waiting)
  | information (review : Information)
  | asset (review : AssetReceipt)
  | interest (review : OwnUse)
  | restricted (capacity : CapacityAt) (event : Point) (afterTakeoverAtSharedMark : Evidence) (basis : RestrictedGround)
  deriving Repr

def AssertedGround.supported (a : AssertedGround) (m : Management) : Guard :=
  match a with
  | .governance measure will priority => measure.owed m (.appropriation .guidance677) will priority
  | .takeoverLoss loss will priority capacity emergency => loss.entitlement m (.appropriation .takeover678) will priority capacity emergency
  | .notice review => review.owed m (.appropriation .ancillary681)
  | .waiting review => review.owed m (.appropriation .ancillary681)
  | .information review => review.owed m (.appropriation .ancillary681)
  | .asset review => review.owed m (.appropriation .ancillary681)
  | .interest review => review.interestOwed m (.appropriation .ancillary681)
  | .restricted capacity action shared basis => BusinessManagementSideDuties.CapacityAt.responsibleOnRestrictedGround
      capacity m (.appropriation .restricted682) action shared basis

def AssertedGround.event (a : AssertedGround) (m : Management) : Occurrence :=
  match a with
  | .governance measure _ _ => measure.requiredAt
  | .takeoverLoss harm _ _ _ _ => harm.damage
  | .notice review => review.earliestFeasible
  | .waiting review => review.decisionPhase
  | .information review =>
    match review.ground with
    | .statusDemand req => req.received
    | .completed endOfBusiness _ => endOfBusiness.event
    | _ => m.undertook
  | .asset review => review.obtained.event
  | .interest review => review.use.event
  | .restricted _ action _ _ => action.event

structure Assertion where
  claim : String
  holder : String
  respondent : String
  invoked : Point
  ground : AssertedGround
  legallyAssertedExactlyThisClaim : Evidence := .unknown
  afterTakeoverAtSharedMark : Evidence := .unknown
  afterTriggerAtSharedMark : Evidence := .unknown
  deriving Repr

def Assertion.made (a : Assertion) (m : Management) : Guard := .all [
  m.knowingAppropriation,
  .check "Der tatsächliche Geschäftsherr macht die genau bezeichnete Position gegen den anmaßenden Geschäftsführer geltend"
    (a.holder == m.ref.principal && a.respondent == m.ref.manager && !a.claim.isEmpty),
  a.invoked.bound m.ref m.asOf reciprocalSource "Geltendmachung des konkret zugeordneten Anspruchs ist tatsächlich nachgewiesen",
  chronology reciprocalSource [m.undertook,a.ground.event m,a.invoked.event],
  PaidBusinessManagement.ordered reciprocalSource "Die Geltendmachung betrifft die vorausgegangene Geschäftsführung"
    m.undertook a.invoked.event a.afterTakeoverAtSharedMark,
  a.ground.supported m,
  PaidBusinessManagement.ordered reciprocalSource "Die tatsächliche Geltendmachung betrifft einen bereits konkret entstandenen Anspruch"
    (a.ground.event m) a.invoked.event a.afterTriggerAtSharedMark,
  fact reciprocalSource "Geschäftsherr hat den aufgrund § 687 Abs. 2 S. 1 einschlägigen Anspruch für dieses Geschäft rechtlich geltend gemacht"
    a.legallyAssertedExactlyThisClaim]

inductive RestitutionRoute where
  | ordinary (eligibility : EntitlementReview) (approval : ApprovalReview) (intention : DemandIntention)
  | followingAssertion (assertion : Assertion)
  deriving Repr

/-- This is an independent legal basis for applying the consequences of unjust enrichment.
    It does not require that a separate § 812 claim is made out. -/
structure Restitution where
  business : Management
  benefit : Benefit
  route : RestitutionRoute
  actuallyGainedThroughPreciselyThisManagement : Evidence := .unknown
  receiptAfterTakeoverAtSharedMark : Evidence := .unknown
  deriving Repr

def Restitution.surrender (r : Restitution) (asOf : Tick) : Guard :=
  let m := {r.business with asOf := asOf}
  .all [
    r.benefit.acquired asOf restitutionSource,
    .check "Empfangsvorgang, tatsächlicher Geschäftsherr und Geschäftsführer stimmen für die Herausgabeposition überein"
      (r.benefit.key.exchange == m.ref.operation && r.benefit.key.recipient == m.ref.principal && r.benefit.key.claimant == m.ref.manager),
    chronology restitutionSource [m.undertook,r.benefit.received],
    earlierOrSame restitutionSource "Der tatsächliche Vorteil ist aus dieser bereits übernommenen Geschäftsführung erlangt"
      m.undertook r.benefit.received r.receiptAfterTakeoverAtSharedMark,
    fact restitutionSource "Der Geschäftsherr hat genau diesen bezeichneten Nutzen kausal durch die konkrete Geschäftsführung erlangt"
      r.actuallyGainedThroughPreciselyThisManagement,
    match r.route with
    | .ordinary conditions approval intention => .all [
      m.genuine restitutionSource,.deny (conditions.entitledByTakeover m),.deny (approval.operativeWith m r.benefit.received),.deny (intention.bars m)]
    | .followingAssertion assertion => .all [assertion.made m,
      chronology reciprocalSource [m.undertook,r.benefit.received,assertion.ground.event m,assertion.invoked.event]]]

end GermanLegalLean.BGB.BusinessManagementBenefits
