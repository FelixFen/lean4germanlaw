import GermanLegalLean.Statutes.BGB.TestamentaryExecutorLitigation
import GermanLegalLean.Statutes.BGB.MandateEnding
import GermanLegalLean.Statutes.BGB.MandateExpenses

namespace GermanLegalLean.BGB.TestamentaryExecutorHeirRelation

open PerformanceBreach (Occurrence)
open InheritanceAcceptance (Observed)
open TestamentaryExecutorAssumption (AppointmentRef)
open TestamentaryExecutorDuties (OfficeState)
open TestamentaryExecutorLitigation (HeirParty ManagementAt)
open MandatePerformance (AssetReceipt AssetReturn InformationReview Message PerformanceClaim Point Ref ThirdPerson)
open MandateExpenses (MoneyUse Outlay)
open ReimbursementAndRemoval (OutstandingDebt ReleaseCase)

abbrev delegationSource := "bgb.2218.1.1.corresponding-personal-performance-and-attribution"
abbrev informationSource := "bgb.2218.1.1.corresponding-information-and-accounting"
abbrev surrenderSource := "bgb.2218.1.1.corresponding-surrender-of-entrusted-or-acquired-items"
abbrev interestSource := "bgb.2218.1.1.corresponding-interest-on-personal-use-of-money"
abbrev expenseSource := "bgb.2218.1.1.corresponding-reimbursement-of-expenses"
abbrev deathSource := "bgb.2218.1.1.corresponding-heirs-duties-on-executors-death"
abbrev continuationSource := "bgb.2218.1.1.corresponding-continuation-in-former-executors-favor"
abbrev annualSource := "bgb.2218.2.1.annual-accounting-on-demand-in-longer-administration"

private def fact (source label : String) (e : Evidence) : Guard := .fact label e [source]
private def gap (source label : String) : Guard := fact source label .unknown

private def emit (id subject outcome source : String) (guard : Guard) (time : Option Tick := none) :
    Branch String :=
  ⟨id, [source], subject, outcome, guard, if guard.established then time else none⟩

structure HeirRelation where
  office : AppointmentRef
  heir : HeirParty
  business : String
  deriving Repr

def HeirRelation.established (r : HeirRelation) (o : OfficeState) (source : String) : Guard :=
  .all [o.context.bound [source],r.heir.bound o source,
    .check "Der Prüfgegenstand betrifft dasselbe Amt und die hier getrennte Stellung von Amtsinhaber und Erben"
      (r.office == o.ref && !r.business.isEmpty && r.heir.person != o.accepted.person &&
        o.atTime ≤ o.context.asOf),
    o.accepted.established o.context o.accepted.person [source],
    o.accepted.accepted.byTime "Die Annahme dieser Ernennung ist bis zum Prüfzeitpunkt belegt"
      o.atTime [source]]

/-- Der Referenztyp aus dem Auftragsrecht bindet Belege an ihre Rollen und ihren Gegenstand.
    Der gesetzliche Wirkungsgrund bleibt das durch wirksame Annahme entstandene Amt. -/
def HeirRelation.ref (r : HeirRelation) : Ref :=
  ⟨s!"{r.office.key.caseId} · {r.office.key.estate} · {r.office.id}",
    r.heir.person,r.office.person,r.business⟩

private def sinceAcceptance (o : OfficeState) (time : Tick) (source : String) : Guard :=
  o.accepted.accepted.byTime "Die konkrete Handlung folgt der Annahme des Amts" time [source]

def HeirRelation.event (r : HeirRelation) (o : OfficeState) (p : Point) (source description : String) :
    Guard :=
  .all [.check "Ereignis betrifft genau dieses Amtsverhältnis und ist bezeichnet" (p.ref == r.ref && !p.event.name.isEmpty),
    p.event.observed o.atTime description [source]]

def HeirRelation.message (r : HeirRelation) (o : OfficeState) (m : Message)
    (sender recipient subject source description : String) : Guard :=
  .all [r.event o m.point source description,
    .check "Absender, Empfänger und Gegenstand der Mitteilung sind konkret zugeordnet"
      (!subject.isEmpty && m.sender == sender && m.recipient == recipient && m.relatesTo == subject),
    fact source description m.contentEstablished]

def HeirRelation.delegationScope (r : HeirRelation) (o : OfficeState) (d : ThirdPerson) : Guard :=
  .all [r.established o delegationSource,
    .check "Ausführungsfrage, Tätigkeit und dritte Person sind dem Amtsinhaber und Erben zugeordnet"
      (d.ref == r.ref && !d.person.isEmpty && d.person != o.accepted.person &&
        d.person != r.heir.person && d.person != o.context.will.testator &&
        !d.act.isEmpty && d.reviewedAt ≤ o.atTime),
    sinceAcceptance o d.reviewedAt delegationSource,
    fact delegationSource "Die konkret zugewiesene Ausführungspflicht ist für diese Tätigkeit einschlägig"
      d.dutyRelevantAtReview]

def HeirRelation.personalExecution (r : HeirRelation) (o : OfficeState) (d : ThirdPerson) : Guard :=
  .all [r.delegationScope o d,d.asRole false delegationSource,
    d.transferFinding.residualDoubt delegationSource]

def HeirRelation.limitedResponsibilityForTransfer (r : HeirRelation) (o : OfficeState)
    (d : ThirdPerson) : Guard :=
  .all [r.delegationScope o d,d.asRole false delegationSource,d.transferFinding.allows delegationSource,
    fact delegationSource "Die gestattete Übertragung ist in diesem Umfang tatsächlich erfolgt" d.transferOccurred]

def HeirRelation.transferFault (r : HeirRelation) (o : OfficeState) (d : ThirdPerson) : Guard :=
  .all [r.limitedResponsibilityForTransfer o d,
    fact delegationSource "Gerade bei der gestatteten Übertragung fällt dem Testamentsvollstrecker eigenes Verschulden zur Last"
      d.ownFaultInThisTransfer]

def HeirRelation.assistantFault (r : HeirRelation) (o : OfficeState) (d : ThirdPerson) : Guard :=
  let responsibility : PerformanceStandards.ResponsibilityFacts := {
    debtor := o.accepted.person, obligationEstablished := .yes,
    otherConduct := some ⟨d.person,.usedForPerformance,d.assistanceActuallyUsed,d.actualFaultAttributableAsOwnUnder278⟩ }
  let attribution := (PerformanceStandards.responsibilityRules responsibility).find?
    (fun branch => branch.id == "attribution-of-fault-of-others")
  .all [r.delegationScope o d,d.asRole true delegationSource,
    (attribution.map (·.guard)).getD (gap delegationSource "Zurechnung nach § 278 ist geprüft")]

def HeirRelation.executionClaimNontransferable (r : HeirRelation) (o : OfficeState)
    (p : PerformanceClaim) : Guard :=
  .all [r.established o delegationSource,
    .check "Es geht um den konkreten Ausführungsanspruch dieses Erben"
      (p.ref == r.ref && !p.claimId.isEmpty && p.reviewedAt ≤ o.atTime),
    sinceAcceptance o p.reviewedAt delegationSource,
    fact delegationSource "Dem Erben steht aus dem Amtsverhältnis der bezeichnete persönliche Ausführungsanspruch zu"
      p.claimOfThisPrincipalForExecutionExists,
    p.transferFinding.residualDoubt delegationSource]

def HeirRelation.delegationFindings (r : HeirRelation) (o : OfficeState) (d : ThirdPerson)
    (p : PerformanceClaim) : List (Branch String) := [
  emit "2218-doubt-precludes-transfer-of-the-executors-performance" d.act
    "Nach entsprechender Anwendung von § 664 bleibt die Ausführung im festgestellten Zweifelsfall persönlich geschuldet."
    delegationSource (r.personalExecution o d) (some d.reviewedAt),
  emit "2218-executor-responsibility-for-authorized-transfer-is-limited-to-own-transfer-fault" d.act
    "Für diese gestattete Übertragung ist das eigene Verschulden bei der Übertragung maßgeblich."
    delegationSource (r.limitedResponsibilityForTransfer o d) (some d.reviewedAt),
  emit "2218-own-fault-in-authorized-transfer-is-established" d.act
    "Dem Testamentsvollstrecker fällt bei der konkret gestatteten Übertragung eigenes Verschulden zur Last."
    delegationSource (r.transferFault o d) (some d.reviewedAt),
  emit "2218-executors-assistants-fault-is-attributed-under-section-278" d.act
    "Im bezeichneten Umfang ist das Verschulden des eingesetzten Gehilfen nach § 278 zuzurechnen."
    delegationSource (r.assistantFault o d) (some d.reviewedAt),
  emit "2218-doubt-precludes-transfer-of-the-heirs-performance-claim" p.claimId
    "Der abgegrenzte Anspruch des Erben auf Ausführung ist im festgestellten Zweifelsfall nicht übertragbar."
    delegationSource (r.executionClaimNontransferable o p) (some p.reviewedAt)]

def HeirRelation.informationOwed (r : HeirRelation) (o : OfficeState) (i : InformationReview) : Guard :=
  let source := informationSource
  .all [r.established o source,
    .check "Nachricht, Auskunft oder Rechenschaft ist diesem Amtsverhältnis zugeordnet"
      (i.ref == r.ref && !i.report.isEmpty),
    fact source "Der konkrete Zeitraum und die betroffene Ausführung fallen unter diese Informationspflicht"
      i.dutyApplicableToQuestion,
    match i.ground with
    | .necessaryUpdate needed => fact source "Die bezeichnete Nachricht ist aus der konkreten Amtsführung erforderlich" needed
    | .progressRequest request =>
      .all [r.message o request r.heir.person o.accepted.person i.report source
        "Der Erbe hat Auskunft über den Stand der bezeichneten Amtsangelegenheit verlangt",
        sinceAcceptance o request.point.event.atTime source]
    | .executionCompleted done =>
      .all [r.event o done source "Der bezeichnete Verwaltungsabschnitt ist tatsächlich ausgeführt",
        sinceAcceptance o done.event.atTime source]]

def HeirRelation.informationSupplied (r : HeirRelation) (o : OfficeState) (i : InformationReview) : Guard :=
  let source := informationSource
  .all [r.informationOwed o i,
    i.supplied.guard "Tatsächliche Erfüllung der bezeichneten Informationspflicht" [source] fun supplied =>
      let timing := match i.ground with
        | .necessaryUpdate _ => sinceAcceptance o supplied.point.event.atTime source
        | .progressRequest requested =>
          .all [MandatePerformance.distinctEvents requested.point.event supplied.point.event source,
            .check "Die Auskunft ist dem konkreten Verlangen zeitlich nachgeordnet"
              (requested.point.event.atTime ≤ supplied.point.event.atTime)]
        | .executionCompleted finished =>
          .all [MandatePerformance.distinctEvents finished.event supplied.point.event source,
            .check "Rechenschaft erfolgte nach der Ausführung"
              (finished.event.atTime ≤ supplied.point.event.atTime)]
      .all [r.message o supplied o.accepted.person r.heir.person i.report source
          "Mitteilung an den Erben im angegebenen Umfang ist festgestellt",
        timing,fact source "Durch die Mitteilung wurde die konkrete Informationspflicht vollständig erfüllt"
          i.fulfilledContent]]

def HeirRelation.informationFindings (r : HeirRelation) (o : OfficeState)
    (i : InformationReview) : List (Branch String) :=
  let description := match i.ground with
    | .necessaryUpdate _ => "Der Testamentsvollstrecker schuldet dem Erben die erforderliche Nachricht."
    | .progressRequest _ => "Auf das wirksame Verlangen des Erben schuldet der Testamentsvollstrecker Auskunft über den Stand."
    | .executionCompleted _ => "Nach Ausführung des konkreten Geschäfts schuldet der Testamentsvollstrecker dem Erben Rechenschaft."
  [emit "2218-corresponding-information-duty-is-owed" i.report description
    informationSource (r.informationOwed o i) (some o.atTime),
   emit "2218-corresponding-information-duty-was-fulfilled" i.report
    "Die dafür erforderliche Nachricht, Auskunft oder Rechenschaft wurde dem Erben vollständig erteilt."
    informationSource (r.informationSupplied o i) (i.supplied.selected.map (·.point.event.atTime))]

structure AnnualAccount where
  office : AppointmentRef
  heir : String
  period : String
  periodStart : Tick
  periodEnd : Tick
  requested : Observed
  managedForALongerPeriod : Evidence := .unknown
  legallyAssignedAnnualPeriod : Evidence := .unknown
  requestedAnnualAccountForThisPeriod : Evidence := .unknown
  annualDutyStillOutstanding : Evidence := .unknown
  deriving Repr

def AnnualAccount.mayDemand (a : AnnualAccount) (r : HeirRelation) (o : OfficeState) : Guard := .all [
  r.established o annualSource,
  .check "Erbe, Amtsstellung und Jahresabschnitt sind eindeutig bezeichnet"
    (a.office == o.ref && a.heir == r.heir.person && !a.period.isEmpty && a.periodStart < a.periodEnd),
  sinceAcceptance o a.periodStart annualSource,
  .check "Der bezeichnete Jahresabschnitt ist zum Bewertungszeitpunkt abgelaufen" (a.periodEnd ≤ o.atTime),
  a.requested.byTime "Der Erbe hat Rechnungslegung für diesen Jahresabschnitt verlangt" o.atTime [annualSource],
  fact annualSource "Eine länger dauernde Verwaltung im Sinne der Vorschrift ist festgestellt"
    a.managedForALongerPeriod,
  fact annualSource "Der Jahresabschnitt ist dem geprüften Amtsverlauf rechtlich zugeordnet"
    a.legallyAssignedAnnualPeriod,
  fact annualSource "Das rechtlich wirksame Verlangen betrifft die jährliche Rechenschaft genau für diesen Zeitraum"
    a.requestedAnnualAccountForThisPeriod,
  fact annualSource "Die jährliche Rechnungslegung ist für den beanspruchten Umfang weiterhin offen"
    a.annualDutyStillOutstanding]

def AnnualAccount.finding (a : AnnualAccount) (r : HeirRelation) (o : OfficeState) : Branch String :=
  emit "2218-heir-can-demand-an-annual-account-in-longer-estate-administration" a.period
    "Bei der länger dauernden Verwaltung kann der Erbe für diesen Zeitraum jährliche Rechnungslegung verlangen."
    annualSource (a.mayDemand r o) (a.requested.time.map (max a.periodEnd))

def HeirRelation.assetReceived (r : HeirRelation) (o : OfficeState) (a : AssetReceipt) (source : String) :
    Guard := .all [r.established o source,r.event o a.point source "Empfang oder Erlangung dieses Gegenstands ist belegt",
  .check "Der bestimmte Gegenstand ist von diesem Amtsinhaber erlangt worden"
    (a.obtainedBy == o.accepted.person && !a.asset.isEmpty),
  match o.accepted.accepted.time with
    | some accepted =>
      if a.point.event.atTime < accepted then
        fact source "Ein früher empfangener Gegenstand wurde dem nachfolgenden Amt rechtlich und tatsächlich zugeordnet"
          a.entrustedToMandateAfterEarlierReceipt
      else .top
    | none => gap source "Empfang und Amtsbeginn sind einander zugeordnet"]

def HeirRelation.surrenderFrom (r : HeirRelation) (o : OfficeState) (a : AssetReceipt)
    (entrusted : Bool) : Guard := .all [r.assetReceived o a surrenderSource,
  fact surrenderSource (if entrusted then "Gegenstand wurde gerade zur Ausführung der Testamentsvollstreckung empfangen"
    else "Gegenstand wurde gerade aus der Besorgung des Amts erlangt")
    (match a.origin with
     | .forExecution => if entrusted then .yes else .no
     | .fromManagement => if entrusted then .no else .yes
     | .unrelated => .no
     | .unknown => .unknown
     | .disputed => .disputed)]

def HeirRelation.surrendered (r : HeirRelation) (o : OfficeState) (a : AssetReceipt) (d : AssetReturn) :
    Guard := .all [.any [r.surrenderFrom o a true,r.surrenderFrom o a false],
  .check "Herausgabe betrifft den bezeichneten Gegenstand" (d.asset == a.asset),
  r.message o d.delivered o.accepted.person r.heir.person a.point.event.name surrenderSource
    "Tatsächliche Herausgabe an den bezeichneten Erben ist belegt",
  sinceAcceptance o d.delivered.point.event.atTime surrenderSource,
  MandatePerformance.distinctEvents a.point.event d.delivered.point.event surrenderSource,
  .check "Herausgabe folgt auf den bezeichneten Empfang oder Erwerb"
    (a.point.event.atTime ≤ d.delivered.point.event.atTime),
  fact surrenderSource "Durch die Herausgabe ist die konkrete Pflicht erfüllt" d.effectsReturnOfThisAsset]

/-- Eine bereits zugeordnete Sache kann für weitere Amtsaufgaben noch benötigt werden. -/
structure SurrenderMaturity where
  relation : Ref
  receipt : String
  asset : String
  time : Tick
  owedNowAfterCheckingAdministrationAndAnyRightOfRetention : Evidence := .unknown
  deriving Repr

def SurrenderMaturity.verified (m : SurrenderMaturity) (r : HeirRelation) (o : OfficeState)
    (a : AssetReceipt) : Guard :=
  if m.relation != r.ref || m.asset != a.asset || m.receipt != a.point.event.name || m.time != o.atTime then
    gap surrenderSource "Fälligkeitsbeleg ist dem konkreten Gegenstand, dem Amtsverhältnis und dem Zeitpunkt zuzuordnen"
  else fact surrenderSource "Die Herausgabe ist nach Prüfung der laufenden Amtsaufgaben und weiterer Behaltensrechte jetzt fällig"
    m.owedNowAfterCheckingAdministrationAndAnyRightOfRetention

def HeirRelation.surrenderDue (r : HeirRelation) (o : OfficeState) (a : AssetReceipt) (d : AssetReturn)
    (entrusted : Bool) (maturity : Option SurrenderMaturity := none) : Guard :=
  let due := match maturity with
    | some scope => scope.verified r o a
    | none => gap surrenderSource "Fälligkeit der Herausgabe und fortbestehender Bedarf für die Amtsausführung sind geprüft"
  let fulfilled := r.surrendered o a d
  .all [r.surrenderFrom o a entrusted,
    if fulfilled.established then
      if due.established then fact surrenderSource
        "Belege zur bereits erfüllten Herausgabe und zum zugleich noch offenen Anspruch widersprechen einander"
        .disputed
      else .deny fulfilled
    else due]

def HeirRelation.surrenderFindings (r : HeirRelation) (o : OfficeState) (a : AssetReceipt)
    (d : AssetReturn) (maturity : Option SurrenderMaturity := none) : List (Branch String) := [
  emit "2218-executor-must-surrender-items-received-for-execution" a.asset
    "Der Testamentsvollstrecker schuldet die Herausgabe des zur Amtsausführung empfangenen Gegenstands."
    surrenderSource (r.surrenderDue o a d true maturity) (some o.atTime),
  emit "2218-executor-must-surrender-items-obtained-from-estate-management" a.asset
    "Der Testamentsvollstrecker schuldet die Herausgabe des aus der Amtsführung erlangten Gegenstands."
    surrenderSource (r.surrenderDue o a d false maturity) (some o.atTime),
  emit "2218-item-was-surrendered-to-the-heir" a.asset
    "Die Herausgabe des bezeichneten Gegenstands an den Erben ist erfolgt."
    surrenderSource (r.surrendered o a d) (some d.delivered.point.event.atTime)]

def HeirRelation.interestOwed (r : HeirRelation) (o : OfficeState) (u : MoneyUse) : Guard :=
  .all [r.assetReceived o u.funds interestSource,
    r.event o u.use interestSource "Die Eigenverwendung des bezeichneten Geldes ist belegt",
    sinceAcceptance o u.use.event.atTime interestSource,
    MandatePerformance.distinctEvents u.funds.point.event u.use.event interestSource,
    .check "Der Testamentsvollstrecker verwendete die bezeichnete Geldposition seit dem Empfang"
      (!u.portion.isEmpty && u.usedBy == o.accepted.person &&
        u.funds.point.event.atTime ≤ u.use.event.atTime),
    fact interestSource "Der konkret betroffene Gegenstand ist Geld" u.qualifiesAsMoney,
    u.actualPositiveUse,
    .any [fact interestSource "Bei der Eigenverwendung bestand für das Geld eine Pflicht zur Herausgabe an den Erben"
          u.legalDutyToReturnAtUse,
      fact interestSource "Bei der Eigenverwendung war das Geld für den Erben zu verwenden"
          u.legalDutyToUseForPrincipalAtUse]]

def HeirRelation.interestFinding (r : HeirRelation) (o : OfficeState) (u : MoneyUse) : Branch String :=
  emit "2218-executor-owes-interest-from-personal-use-of-the-specific-funds" u.portion
    "Für das Geld, das der Testamentsvollstrecker für sich verwendete, schuldet er ab der Verwendung Verzinsung."
    interestSource (r.interestOwed o u) (some u.use.event.atTime)

def HeirRelation.expenseBasis (r : HeirRelation) (o : OfficeState) (a : Outlay) : Guard :=
  .all [r.established o expenseSource,
    .check "Die konkrete Aufwendung stammt vom Testamentsvollstrecker aus diesem Amtsverhältnis"
      (a.ref == r.ref && !a.expense.isEmpty && a.expendedBy == o.accepted.person),
    r.event o a.occurrence expenseSource "Die bezeichnete Aufwendung ist tatsächlich erfolgt",
    sinceAcceptance o a.occurrence.event.atTime expenseSource,
    fact expenseSource "Die Aufwendung wurde zum Zweck der konkreten Amtsausführung gemacht"
      a.spentForExecutingThisMandate,
    fact expenseSource "Der Amtsinhaber durfte diese Aufwendung unter den Umständen für erforderlich halten"
      a.couldReasonablyConsiderNecessary]

def HeirRelation.reimbursement (r : HeirRelation) (o : OfficeState) (a : Outlay) : Guard :=
  .all [r.expenseBasis o a,
    fact expenseSource "Der konkrete Vermögensaufwand wurde tatsächlich erbracht" (match a.kind with
      | .paidOrExpendedAsset => .yes
      | .incurredLiability _ => .no
      | .unknown => .unknown
      | .disputed => .disputed)]

def HeirRelation.releaseFromDebt (r : HeirRelation) (o : OfficeState) (a : Outlay) : Guard :=
  .all [r.expenseBasis o a,
    match a.kind with
    | .incurredLiability debt =>
      let release : ReleaseCase :=
        ⟨⟨a.expense,o.accepted.person,r.heir.person,r.business⟩,o.atTime,.yes,.yes,debt,{}⟩
      .all [.check "Drittverbindlichkeit und bezeichnete Amtsaufwendung beruhen auf demselben Ereignis"
          (debt.assumption.name == a.occurrence.event.name && debt.assumption.atTime == a.occurrence.event.atTime),
        release.release]
    | .paidOrExpendedAsset => .bottom
    | .unknown => gap expenseSource "Begründung einer Drittverbindlichkeit für diesen Aufwand ist geprüft"
    | .disputed => fact expenseSource "Begründung dieser Drittverbindlichkeit ist streitig" .disputed]

def HeirRelation.expenseFindings (r : HeirRelation) (o : OfficeState) (a : Outlay) :
    List (Branch String) := [
  emit "2218-executor-can-demand-reimbursement-for-the-specific-necessary-outlay" a.expense
    "Für diese nach den damaligen Umständen erforderliche Amtsaufwendung kann der Testamentsvollstrecker Ersatz verlangen."
    expenseSource (r.reimbursement o a) (some a.occurrence.event.atTime),
  emit "2218-executor-can-demand-release-from-the-specific-expense-liability" a.expense
    "Für die zweckgebunden eingegangene Drittverbindlichkeit kann der Testamentsvollstrecker gemäß § 257 Befreiung verlangen."
    expenseSource (r.releaseFromDebt o a) (some a.occurrence.event.atTime)]

inductive EndKind where
  | executorsDeath | otherThanRevocation | revocationOrLegallyCorrespondingBar | unknown | disputed
  deriving Repr

structure OfficeEnd where
  office : AppointmentRef
  formerExecutor : String
  kind : EndKind
  event : Occurrence
  legallyEndsExactlyThisOffice : Evidence := .unknown
  deriving Repr

def OfficeEnd.identified (e : OfficeEnd) (r : HeirRelation) (o : OfficeState) (source : String) : Guard :=
  let proved := Guard.all [r.established o source,
    .check "Beendigungsereignis betrifft die konkrete Ernennung und den bisherigen Amtsinhaber"
      (e.office == o.ref && e.formerExecutor == o.accepted.person && !e.event.name.isEmpty),
    e.event.observed o.atTime "Das bezeichnete Beendigungsereignis ist eingetreten" [source],
    sinceAcceptance o e.event.atTime source,
    fact source "Das Ereignis hat genau dieses Amt rechtlich beendet" e.legallyEndsExactlyThisOffice]
  if proved.established && (o.stillHoldsThisOfficeAtTime == .yes || o.stillHoldsThisOfficeAtTime == .disputed) then
    .all [proved,fact source "Beendigung und Fortbestand genau dieses Amts sind für denselben Amtsverlauf streitig" .disputed]
  else proved

structure ExecutorDeathReview where
  endOfOffice : OfficeEnd
  successor : MandateEnding.Heir
  deathNotice : PerformanceBreach.Record Message := {}
  notificationWithoutCulpableDelay : Evidence := .unknown
  deriving Repr

def ExecutorDeathReview.noticeOwed (d : ExecutorDeathReview) (r : HeirRelation) (o : OfficeState) :
    Guard :=
  let source := deathSource
  let e := d.endOfOffice
  .all [e.identified r o source,
    (match e.kind with
     | .executorsDeath => .top
     | .unknown => gap source "Tod des bezeichneten Amtsinhabers ist als Amtsende geklärt"
     | .disputed => fact source "Tod des bezeichneten Amtsinhabers als Beendigungsgrund ist streitig" .disputed
     | _ => .bottom),
    .check "Der anzeigepflichtige Erbe ist gerade diesem Todesfall des Testamentsvollstreckers zugeordnet"
      (!d.successor.person.isEmpty && d.successor.person != e.formerExecutor &&
        d.successor.person != o.context.will.testator && d.successor.relatedChange == e.event.name),
    fact source "Die bezeichnete Person ist Erbe des verstorbenen Testamentsvollstreckers"
      d.successor.authorizedHeirOfThisAgent]

def ExecutorDeathReview.noticeSupplied (d : ExecutorDeathReview) (r : HeirRelation) (o : OfficeState) :
    Guard :=
  let source := deathSource
  let death := d.endOfOffice.event
  .all [d.noticeOwed r o,
    d.deathNotice.guard "Tatsächliche unverzügliche Todesanzeige" [source] fun message =>
      .all [r.message o message d.successor.person r.heir.person death.name source
          "Der Erbe des Testamentsvollstreckers hat den Tod dem Erben des Nachlasses angezeigt",
        MandatePerformance.distinctEvents death message.point.event source,
        .check "Die Anzeige folgt auf diesen Tod" (death.atTime ≤ message.point.event.atTime),
        fact source "Die Todesanzeige erfolgte ohne schuldhaftes Zögern"
          d.notificationWithoutCulpableDelay]]

structure EmergencyContinuation where
  death : ExecutorDeathReview
  act : String
  atTime : Tick
  estateHeir : String
  concernedExistingEstateBusiness : Evidence := .unknown
  dangerInDelayingThisAct : Evidence := .unknown
  alternativeCare : MandateEnding.CareAvailability := .unknown
  deriving Repr

def EmergencyContinuation.owed (e : EmergencyContinuation) (r : HeirRelation) (o : OfficeState) :
    Guard :=
  let source := deathSource
  let death := e.death.endOfOffice.event
  .all [e.death.noticeOwed r o,
    .check "Notmaßnahme, maßgebliche Zeit und Erbe dieses Nachlasses sind zugeordnet"
      (!e.act.isEmpty && e.estateHeir == r.heir.person && death.atTime ≤ e.atTime && e.atTime ≤ o.atTime),
    fact source "Die Maßnahme führt das konkret betroffene Amtsgeschäft fort"
      e.concernedExistingEstateBusiness,
    fact source "Mit dem Aufschub gerade dieser Maßnahme ist Gefahr verbunden"
      e.dangerInDelayingThisAct,
    e.alternativeCare.outstanding death.atTime e.atTime o.atTime source "den Erben des Nachlasses"]

def EmergencyContinuation.fiction (e : EmergencyContinuation) (r : HeirRelation) (o : OfficeState)
    (act : String) : Guard := .all [e.owed r o,
  .check "Fortbestehensfiktion reicht nur bis zur konkret gebotenen Notmaßnahme" (act == e.act)]

def EmergencyContinuation.findings (e : EmergencyContinuation)
    (r : HeirRelation) (o : OfficeState) : List (Branch String) :=
  let d := e.death
  [
  emit "2218-executors-heir-owes-prompt-death-notice" d.successor.person
    "Der Erbe des verstorbenen Testamentsvollstreckers schuldet dem Erben des Nachlasses unverzügliche Anzeige des Todes."
    deathSource (d.noticeOwed r o) (some d.endOfOffice.event.atTime),
  emit "2218-prompt-death-notice-was-given" d.endOfOffice.event.name
    "Die Todesanzeige ist dem Erben des Nachlasses in diesem Vorgang unverzüglich zugegangen."
    deathSource (d.noticeSupplied r o) (d.deathNotice.selected.map (·.point.event.atTime)),
  emit "2218-executors-heir-owes-specific-emergency-continuation" e.act
    "Der Erbe des Testamentsvollstreckers muss die konkret gefährdete Besorgung fortsetzen, solange der Erbe des Nachlasses nicht anderweitig Fürsorge treffen kann."
    deathSource (e.owed r o) (some e.atTime),
  emit "2218-estate-office-continues-fictionally-for-the-specific-emergency-business" e.act
    "Nur für die konkret gebotene Notgeschäftsbesorgung greift die Fortbestehensfiktion."
    deathSource (e.fiction r o e.act) (some e.atTime)]

structure FavorableTime where
  ended : OfficeEnd
  beneficiary : String
  question : String
  atTime : Tick
  linkedEndEvent : String
  operatesInFavorOfTheFormerExecutor : Evidence := .unknown
  actualKnowledge : MandateEnding.Awareness := .unknown
  dutyToKnow : MandateEnding.Awareness := .unknown
  deriving Repr

def FavorableTime.applies (f : FavorableTime) (r : HeirRelation) (o : OfficeState) : Guard :=
  let source := continuationSource
  let ended := f.ended.event
  .all [f.ended.identified r o source,
    .check "Begünstigte Person, Beendigungsereignis, Frage und Zeitpunkt stimmen überein"
      (f.beneficiary == o.accepted.person && !f.question.isEmpty &&
        f.linkedEndEvent == ended.name && ended.atTime ≤ f.atTime && f.atTime ≤ o.atTime),
    (match f.ended.kind with
     | .otherThanRevocation => .top
     | .revocationOrLegallyCorrespondingBar | .executorsDeath => .bottom
     | .unknown => gap source "Endgrund für die dem bisherigen Amtsinhaber günstige Fortgeltung ist eingeordnet"
     | .disputed => fact source "Einordnung des Amtsendes ist streitig" .disputed),
    fact source "Der abgegrenzte Fortbestand wirkt in dieser Frage zugunsten des bisherigen Testamentsvollstreckers"
      f.operatesInFavorOfTheFormerExecutor,
    f.actualKnowledge.absentAt ended.atTime f.atTime o.atTime source "Tatsächliche Kenntnis vom Ende dieses Amts",
    f.dutyToKnow.absentAt ended.atTime f.atTime o.atTime source "Kennenmüssen des konkreten Amtsendes"]

def FavorableTime.finding (f : FavorableTime) (r : HeirRelation) (o : OfficeState) : Branch String :=
  emit "2218-limited-beneficial-continuation-until-knowledge-or-duty-to-know" f.question
    "Die bezeichnete Wirkung gilt zugunsten des bisherigen Testamentsvollstreckers fort, solange er das Amtsende weder kennt noch kennen muss."
    continuationSource (f.applies r o) (some f.atTime)

namespace Examples

open TestamentaryExecutorLitigation.Examples (office)

private def relation : HeirRelation :=
  ⟨office.ref, ⟨office.context.key, "Melina Wolke", .yes, .unknown⟩, "Geschäftsvorgänge Nachlass Wolke"⟩

private def point (name : String) (time : Tick) : Point := ⟨relation.ref, ⟨name,time,.yes⟩⟩

private def message (name sender recipient topic : String) (t : Tick) : Message :=
  ⟨point name t,sender,recipient,topic,.yes⟩

private def otherPerson : ThirdPerson :=
  ⟨relation.ref,"Verwalter Eli Ried","Verwaltung dieser Werkstatt",640,.takesOverExecution,.doubtAfterInterpretation,
    .yes,.no,.unknown,.no,.unknown⟩

private def assist : ThirdPerson :=
  { otherPerson with
    role := .assistsAgent
    assistanceActuallyUsed := .yes
    actualFaultAttributableAsOwnUnder278 := .yes }

private def performClaim : PerformanceClaim :=
  ⟨relation.ref,"Ausführung der Testamentsanordnung X82",650,.yes,.doubtAfterInterpretation⟩

private def notification : InformationReview :=
  ⟨relation.ref,"Sachstand der Werkstatt",.necessaryUpdate .yes,.yes,{},.unknown⟩

private def requestInfo : InformationReview :=
  let ask := message "Auskunftsverlangen A37" relation.heir.person office.accepted.person notification.report 650
  let answer := message "Auskunft erteilt A38" office.accepted.person relation.heir.person notification.report 712
  ⟨relation.ref,notification.report,.progressRequest ask,.yes,⟨some answer,.yes⟩,.yes⟩

private def accountAfter : InformationReview :=
  {notification with ground := .executionCompleted (point "Werkstattübergabe vollständig" 850)}

private def annual : AnnualAccount :=
  ⟨office.ref,relation.heir.person,"Rechnungsjahr des laufenden Mandats J19",480,810,
    Observed.at 820,.yes,.yes,.yes,.yes⟩

private def asset : AssetReceipt :=
  ⟨point "Erhalt einer Erlösmappe" 580,"Erlösmappe D18",office.accepted.person,.fromManagement,.unknown⟩

private def returned : AssetReturn :=
  ⟨message "Herausgabe der Erlösmappe" office.accepted.person relation.heir.person asset.point.event.name 770,
    asset.asset,.yes⟩

private def outstandingReturn : AssetReturn :=
  {returned with delivered.point.event.established := .no, effectsReturnOfThisAsset := .no}

private def surrenderNow : SurrenderMaturity :=
  ⟨relation.ref,asset.point.event.name,asset.asset,office.atTime,.yes⟩

private def usedFunds : MoneyUse :=
  ⟨asset,point "Eigenverwendung X11" 645,"Eigenverwendeter Erlösteil",office.accepted.person,.yes,
    .yes,.yes,.no,.found 47000⟩

private def expense : Outlay :=
  ⟨relation.ref,"Zahlung für ordnungsgemäße Lagerung",point "Lagerkosten B17 bezahlt" 640,
    office.accepted.person,.paidOrExpendedAsset,.yes,.yes,.yes⟩

private def outstandingExpense : Outlay :=
  let assumption := point "Lagervertrag E16 abgeschlossen" 620
  let claim := "Freistellung von Lagerentgelt F25"
  let key : ReimbursementAndRemoval.ExpenseKey := ⟨claim,office.accepted.person,relation.heir.person,relation.business⟩
  let debt : OutstandingDebt := ⟨key,"Lagerentgelt L45","Stadtlager Bogenried",assumption.event,
    .yes,.yes,.yes,.atTime 970 .yes⟩
  ⟨relation.ref,claim,assumption,office.accepted.person,.incurredLiability debt,.yes,.yes,.yes⟩

private def died : OfficeEnd :=
  ⟨office.ref,office.accepted.person,.executorsDeath,⟨"Tod des Testamentsvollstreckers",780,.yes⟩,.yes⟩

private def deathReview : ExecutorDeathReview :=
  let s : MandateEnding.Heir := ⟨"Melchior Reede",died.event.name,.yes⟩
  let notified := message "Todesanzeige H23" s.person relation.heir.person died.event.name 795
  ⟨died,s,⟨some notified,.yes⟩,.yes⟩

private def emergency : EmergencyContinuation :=
  ⟨deathReview,"Zahlung zur Sicherung des Kühlhauses",800,relation.heir.person,.yes,.yes,.firstPossible 825⟩

private def favorable : FavorableTime :=
  let endOfOffice : OfficeEnd :=
    ⟨office.ref,office.accepted.person,.otherThanRevocation,⟨"Wirksame Beendigung E21",790,.yes⟩,.yes⟩
  ⟨endOfOffice,office.accepted.person,"Abrechnung der bis zur Kenntnis getätigten Aufwendung",805,
    endOfOffice.event.name,.yes,.firstAt 830,.absentThrough 825⟩

private def afterOffice : OfficeState := {office with stillHoldsThisOfficeAtTime := .no}
private def openFinding (g : Guard) : Bool := !g.established && !g.established false

set_option maxRecDepth 18000
set_option maxHeartbeats 35000000

theorem delegation_and_attribution_require_different_roles_and_acknowledged_execution_duties :
    let permitted := {otherPerson with transferFinding := .permissionEstablished, transferOccurred := .yes}
    (relation.personalExecution office otherPerson).established &&
    (relation.personalExecution office assist).established false &&
    (relation.limitedResponsibilityForTransfer office permitted).established &&
    (relation.transferFault office {permitted with ownFaultInThisTransfer := .yes}).established &&
    (relation.transferFault office {permitted with ownFaultInThisTransfer := .no}).established false &&
    (relation.assistantFault office assist).established &&
    (relation.assistantFault office permitted).established false &&
    (relation.executionClaimNontransferable office performClaim).established &&
    openFinding (relation.executionClaimNontransferable office {performClaim with transferFinding := .unknown}) := by decide

theorem information_and_accounting_distinguish_required_notice_request_and_business_completion :
    (relation.informationOwed office notification).established &&
    (relation.informationOwed office requestInfo).established &&
    (relation.informationSupplied office requestInfo).established &&
    (relation.informationOwed afterOffice accountAfter).established &&
    openFinding (relation.informationSupplied office accountAfter) &&
    let future := {accountAfter with ground := .executionCompleted (point "Noch nicht ausgeführt" 950)}
    (relation.informationOwed office future).established false := by decide

theorem annual_accounting_does_not_depend_on_finishing_all_long_term_administration :
    (annual.mayDemand relation office).established &&
    (annual.mayDemand relation (office annual.periodEnd)).established false &&
    (annual.mayDemand relation (office annual.periodEnd.pred)).established false &&
    ({annual with requested := Observed.at 600}.mayDemand relation (office annual.periodEnd)).established &&
    ({annual with managedForALongerPeriod := .no}.mayDemand relation office).established false &&
    ({annual with annualDutyStillOutstanding := .no}.mayDemand relation office).established false &&
    ({annual with requested := Observed.absent}.mayDemand relation office).established false &&
    openFinding ({annual with legallyAssignedAnnualPeriod := .unknown}.mayDemand relation office) := by decide

theorem surrender_distinguishes_origins_and_covered_person_and_legal_fulfillment :
    (relation.surrenderFrom office asset false).established &&
    (relation.surrenderFrom office asset true).established false &&
    (relation.surrenderFrom office {asset with origin := .forExecution} true).established &&
    (relation.surrenderFrom office {asset with origin := .unrelated} false).established false &&
    (relation.surrendered afterOffice asset returned).established &&
    (relation.surrendered afterOffice asset {returned with delivered.recipient := "Anderer Erbe"}).established false &&
    (relation.surrenderDue office asset outstandingReturn false (some surrenderNow)).established &&
    openFinding (relation.surrenderDue office asset outstandingReturn false) &&
    (relation.surrenderDue office asset outstandingReturn false
      (some {surrenderNow with owedNowAfterCheckingAdministrationAndAnyRightOfRetention := .no})).established false &&
    (relation.surrenderDue office asset returned false (some surrenderNow)).gaps.any (·.evidence == .disputed) := by decide

theorem interest_has_its_own_time_and_reimbursement_its_own_purpose_and_necessity :
    (relation.interestOwed office usedFunds).established &&
    (relation.interestFinding office usedFunds).eventAt == some usedFunds.use.event.atTime &&
    (relation.interestOwed office {usedFunds with useOfThisMoneyForOwnPurpose := .no}).established false &&
    openFinding (relation.interestOwed office {usedFunds with cents := .found 0}) &&
    (relation.reimbursement afterOffice expense).established &&
    (relation.reimbursement afterOffice {expense with couldReasonablyConsiderNecessary := .no}).established false &&
    (relation.reimbursement office {expense with spentForExecutingThisMandate := .no}).established false &&
    (relation.releaseFromDebt office outstandingExpense).established &&
    (relation.reimbursement office outstandingExpense).established false &&
    (relation.releaseFromDebt office expense).established false := by decide

theorem the_executors_heir_continues_only_the_specified_emergency_until_alternative_care :
    (deathReview.noticeOwed relation afterOffice).established &&
    (deathReview.noticeSupplied relation afterOffice).established &&
    (emergency.owed relation afterOffice).established &&
    (emergency.fiction relation afterOffice emergency.act).established &&
    (emergency.fiction relation afterOffice "Sachfremdes Geschäft").established false &&
    ({emergency with atTime := 825}.owed relation afterOffice).established false &&
    ({emergency with dangerInDelayingThisAct := .no}.owed relation afterOffice).established false &&
    ({deathReview with successor.relatedChange := "Tod einer anderen Person"}.noticeOwed relation afterOffice).established false &&
    (deathReview.noticeOwed relation office).gaps.any (·.evidence == .disputed) &&
    openFinding (emergency.owed relation office) :=
  by decide

theorem favorable_continuation_ends_with_knowledge_and_excludes_the_other_beneficiary :
    (favorable.applies relation afterOffice).established &&
    ({favorable with atTime := 830}.applies relation afterOffice).established false &&
    ({favorable with dutyToKnow := .firstAt 801}.applies relation afterOffice).established false &&
    ({favorable with ended.kind := .revocationOrLegallyCorrespondingBar}.applies relation afterOffice).established false &&
    ({favorable with beneficiary := relation.heir.person}.applies relation afterOffice).established false &&
    openFinding ({favorable with actualKnowledge := .unknown}.applies relation afterOffice) &&
    (favorable.applies relation office).gaps.any (·.evidence == .disputed) := by decide

private def row (id description : String) (o : OfficeState) (findings : List (Branch String)) : PackageCase :=
  ⟨"TEH-" ++ id, description, findings, some o.atTime, [],
    ["Die Auftragsregeln wirken entsprechend im konkret geprüften Amtsverhältnis zwischen Erben und Testamentsvollstrecker."]⟩

def cases : List PackageCase := [
  row "DELEGATION-DOUBT" "Nach der Auslegung bleibt Zweifel an der Übertragbarkeit der Ausführung."
    office (relation.delegationFindings office otherPerson performClaim),
  row "AUTHORIZED-TRANSFER" "Bei der ausdrücklich gestatteten Übertragung ist eigenes Auswahlverschulden festgestellt."
    office (relation.delegationFindings office { otherPerson with
      transferFinding := .permissionEstablished
      transferOccurred := .yes
      ownFaultInThisTransfer := .yes } performClaim),
  row "ASSISTANT-FAULT" "Ein eingesetzter Gehilfe verursacht den berücksichtigten Pflichtverstoß."
    office (relation.delegationFindings office assist performClaim),
  row "NEEDED-NOTICE" "Der Amtsinhaber schuldet eine konkret erforderliche Nachricht."
    office (relation.informationFindings office notification),
  row "NEEDED-NOTICE-ABSENT" "Es ist nachgewiesen, dass die behauptete Nachricht für diese Angelegenheit nicht erforderlich war."
    office (relation.informationFindings office {notification with ground := .necessaryUpdate .no}),
  row "STATUS" "Das Auskunftsverlangen des Erben und die vollständige spätere Antwort sind belegt."
    office (relation.informationFindings office requestInfo),
  row "ACCOUNT-AFTER" "Der ausgeführte Verwaltungsabschnitt begründet Rechenschaft. Ihre Erteilung bleibt offen."
    afterOffice (relation.informationFindings afterOffice accountAfter),
  row "ANNUAL-ACCOUNT" "Während länger dauernder Verwaltung hat der Erbe Rechnungslegung für einen rechtlich bestimmten Abschnitt verlangt."
    office [annual.finding relation office],
  row "ANNUAL-ALREADY-GIVEN" "Die jährliche Rechnungslegung für den beanspruchten Abschnitt wurde bereits erfüllt."
    office [{annual with annualDutyStillOutstanding := .no}.finding relation office],
  row "FUTURE-ACCOUNT" "Der bezeichnete Jahresabschnitt liegt am Stichtag vollständig in der Zukunft."
    office [{annual with periodStart := 940, periodEnd := 1250}.finding relation office],
  row "SURRENDER-ACQUIRED" "Der aus der Verwaltung stammende Gegenstand ist herauszugeben und bereits an den Erben herausgegeben."
    office (relation.surrenderFindings office asset returned),
  row "SURRENDER-ENTRUSTED" "Der zum Zweck der Ausführung empfangene Gegenstand wurde nicht durch die Verwaltung erlangt."
    office (relation.surrenderFindings office {asset with origin := .forExecution} outstandingReturn (some surrenderNow)),
  row "SURRENDER-STILL-NEEDED" "Die Erlösmappe ist diesem Amt zugeordnet und wird für konkrete laufende Verwaltungsaufgaben weiterhin benötigt."
    office (relation.surrenderFindings office asset outstandingReturn
      (some {surrenderNow with owedNowAfterCheckingAdministrationAndAnyRightOfRetention := .no})),
  row "PERSONAL-USE" "Der Testamentsvollstrecker verwendete verzinsungspflichtige Geldmittel für sich."
    office [relation.interestFinding office usedFunds],
  row "UNPROVEN-USE" "Ein bekannter Empfang allein trägt die Verzinsung mangels eigener Verwendung nicht."
    office [relation.interestFinding office {usedFunds with useOfThisMoneyForOwnPurpose := .no}],
  row "NECESSARY-OUTLAY" "Der frühere Amtsinhaber kann tatsächlich entstandenen, erforderlich erscheinenden Aufwand ersetzt verlangen."
    afterOffice (relation.expenseFindings afterOffice expense),
  row "EXPENSE-DEBT" "Der Amtsinhaber hat eine geeignete Lagerung rechtswirksam vereinbart und schuldet dem Lagerbetrieb dafür noch Entgelt."
    office (relation.expenseFindings office outstandingExpense),
  row "FOREIGN-OUTLAY" "Die Zahlung betrifft eine andere Angelegenheit und erfüllt den Zweckbezug nicht."
    office (relation.expenseFindings office {expense with spentForExecutingThisMandate := .no}),
  row "EMERGENCY" "Der Erbe des verstorbenen Testamentsvollstreckers meldete den Tod. Die Notfortführung hält bis zur anderen Fürsorgemöglichkeit an."
    afterOffice (emergency.findings relation afterOffice),
  row "REPLACEMENT" "Zum Zeitpunkt der fraglichen Maßnahme kann der Erbe des Nachlasses bereits anderweitig Fürsorge treffen."
    afterOffice ({emergency with atTime := 825}.findings relation afterOffice),
  row "DISPUTED-END" "Die Befunde geben für dieselbe Ernennung ein bereits eingetretenes Amtsende und fortdauernde Amtsführung an."
    office (emergency.findings relation office ++ [favorable.finding relation office]),
  row "FAVORABLE-CONTINUATION" "Die betrachtete Wirkung begünstigt den bisherigen Amtsinhaber, solange er das Amtsende weder kennt noch kennen muss."
    afterOffice [favorable.finding relation afterOffice],
  row "KNOWLEDGE" "Zu diesem Zeitpunkt kennt der bisherige Amtsinhaber das Ende."
    afterOffice [{favorable with atTime := 830}.finding relation afterOffice]]

end Examples

def package : Package :=
  ⟨"testamentary-executor-heir-relation", "Rechtsverhältnis zwischen Testamentsvollstrecker und Erben (§ 2218 BGB)", Examples.cases⟩

end GermanLegalLean.BGB.TestamentaryExecutorHeirRelation
