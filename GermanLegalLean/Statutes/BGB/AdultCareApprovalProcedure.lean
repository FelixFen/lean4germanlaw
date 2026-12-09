import GermanLegalLean.Statutes.BGB.AdultCareOtherTransactions

namespace GermanLegalLean.BGB.AdultCareApprovalProcedure

open AdultCareAppointment (Area CaseEvent CaseRef)
open AdultCareDutiesAndWishes (Matter)
open AdultCareDepositBlocking (verifiedAt verifiedEvent)
open AdultCareTransactionApprovals (ReviewedTransaction fact gap same report)
open AdultCareOtherTransactions (OtherDealReview)
open KinshipAndParentage (Event)

abbrev declareId := "bgb.1855.1.declaration-only-to-appointed-caretaker"
abbrev ensuingId := "bgb.1856.1.1.effectiveness-depends-on-later-approval"
abbrev communicateId := "bgb.1856.1.2.decision-effective-toward-counterparty-on-caretakers-notice"
abbrev demandId := "bgb.1856.2.1.two-month-notice-period-after-demand"
abbrev silenceId := "bgb.1856.2.1.refusal-if-approval-not-notified"
abbrev personallyId := "bgb.1856.3.1.residents-approval-after-guardianship-ends"
abbrev withdrawId := "bgb.1857.1.withdrawal-after-false-assertion-of-approval"
abbrev knewId := "bgb.1857.1.withdrawal-excluded-if-counterparty-knew-at-conclusion"
abbrev retroactivityId := "bgb.184.1.1.later-approval-and-retroactivity"

inductive TransactionForm where
  | contract | privateDeclaration | unilateralWithoutRecipient | beforeCourt | beforeAgency | other | unknown | disputed
  deriving BEq, Repr

def TransactionForm.is (f expected : TransactionForm) (src : String) : Guard :=
  fact src "Die rechtlich eingeordnete Handlung gehört zum betrachteten Verfahrensweg"
    (match f with | .unknown => .unknown | .disputed => .disputed | concrete => if concrete == expected then .yes else .no)

structure ProcedureRef where
  atAct : CaseRef
  transaction : String
  declaration : String
  recipient : String
  form : TransactionForm
  deriving BEq, Repr

structure ProcedureDeal where
  matterAtAct : Matter
  transaction : ReviewedTransaction
  declaration : String
  recipient : String
  form : TransactionForm
  assessedAt : Tick
  deriving Repr

def ProcedureDeal.reference (d : ProcedureDeal) : ProcedureRef := ⟨d.matterAtAct.context,d.transaction.id,d.declaration,d.recipient,d.form⟩
def ProcedureDeal.context (d : ProcedureDeal) : CaseRef := { d.matterAtAct.context with asOf := d.assessedAt }
def ProcedureDeal.actAt (d : ProcedureDeal) : Tick := d.matterAtAct.context.asOf

def before (src label : String) (first second : Option Tick) (includeEquality : Bool := false) : Guard :=
  match first, second with
  | some a, some b => if a == b && !includeEquality then gap src (label ++ " · Reihenfolge an derselben Zeitmarke ist offen")
    else .check label (if includeEquality then a ≤ b else a < b)
  | _, _ => gap src label

def ProcedureDeal.occurred (d : ProcedureDeal) (src : String) : Guard := .all [
  d.transaction.scoped d.matterAtAct src,
  .check "Aktenprüfung liegt beim oder nach dem für die Geschäftsvornahme maßgeblichen Zeitpunkt" (d.actAt ≤ d.assessedAt),
  match d.transaction.event with
  | .performed action => .all [
    same src "Der Geschäftsbeleg ist der konkreten Willenserklärung oder dem Vertrag zugeordnet" d.declaration action.event.eventId,
    if d.form == .unilateralWithoutRecipient then .top else action.event.forRecipient d.recipient src]
  | .planned _ => fact src "Die bezeichnete Handlung ist tatsächlich vorgenommen" .no
  | .unknown => gap src "Die Vornahme des konkreten Geschäfts ist festgestellt"
  | .disputed => fact src "Die Vornahme des konkreten Geschäfts ist streitig" .disputed]

inductive CheckedRequirementSource where
  | ownHousing | alternativeInvestment | assetDisposition | landAndVessel | inheritance | business | longTermContract | otherEstablishedRule
  deriving Repr

def CheckedRequirementSource.citation : CheckedRequirementSource → String
  | .ownHousing => "§ 1833 Absatz 3"
  | .alternativeInvestment => "§ 1848"
  | .assetDisposition => "§ 1849"
  | .landAndVessel => "§ 1850"
  | .inheritance => "§ 1851"
  | .business => "§ 1852"
  | .longTermContract => "§ 1853"
  | .otherEstablishedRule => "bezeichneten weiteren Genehmigungsvorschrift"

inductive ApprovalRequirement where
  | assessed (ref : ProcedureRef) (source : CheckedRequirementSource) (approvalIsRequired : Evidence)
  | under1854 (assessment : OtherDealReview)
  | unknown | disputed
  deriving Repr

def ApprovalRequirement.inCase (r : ApprovalRequirement) (d : ProcedureDeal) (src : String) : Guard :=
  match r with
  | .assessed key ns verdict =>
    if key == d.reference then fact src ("Eine fallbezogene Prüfung nach " ++ ns.citation ++ " hat das Genehmigungserfordernis beurteilt") verdict
    else gap src "Genehmigungserfordernis für genau dieses Rechtsgeschäft und seine Erklärung ist geprüft"
  | .under1854 f =>
    if f.matter.context == d.matterAtAct.context && f.matter.question == d.matterAtAct.question &&
      f.matter.office.order.reference == d.matterAtAct.office.order.reference && f.transaction.id == d.transaction.id then
      f.approvalRequired
    else gap src "Prüfung nach § 1854 ist genau diesem Rechtsgeschäft zugeordnet"
  | .unknown => gap src "Ein für dieses Geschäft maßgebliches gerichtliches Genehmigungserfordernis ist festgestellt"
  | .disputed => fact src "Das Genehmigungserfordernis für genau dieses Geschäft ist streitig" .disputed

inductive CaseFile (α : Type) where
  | documented (record : α) (completeReview : Evidence := .unknown)
  | absentAfterReview | unknown | disputed
  deriving Repr

def CaseFile.data? (f : CaseFile α) : Option α := match f with | .documented data _ => some data | _ => none

def CaseFile.check (f : CaseFile α) (src label : String) (inspect : α → Guard) : Guard :=
  match f with
  | .documented record complete =>
    let evidence := inspect record
    if evidence.established || (complete == .yes && evidence.established false) then evidence
    else fact src label (if complete == .disputed || evidence.gaps.any (·.evidence == .disputed) then .disputed else .unknown)
  | .absentAfterReview => fact src label .no
  | .unknown => gap src label
  | .disputed => fact src label .disputed

structure CaretakerAtEvent where
  reference : ProcedureRef
  person : String
  checkedAt : Option Tick
  wasCompetentCaretakerForThisTransaction : Evidence := .unknown
  deriving Repr

def CaretakerAtEvent.verified (r : CaretakerAtEvent) (d : ProcedureDeal) (e : CaseEvent) (src : String) : Guard :=
  if r.reference == d.reference && !r.person.isEmpty && r.checkedAt.isSome && r.checkedAt == verifiedAt e then
    fact src "Diese Person war beim belegten Ereignis als Betreuer gerade für dieses Geschäft zuständig"
      r.wasCompetentCaretakerForThisTransaction
  else gap src "Betreuerzuständigkeit ist für dasselbe Geschäft und genau diesen Zeitpunkt geprüft"

inductive DecisionDirection where
  | approves | refuses
  deriving BEq, Repr

structure CourtDecision where
  reference : ProcedureRef
  order : String
  direction : DecisionDirection
  issued : CaseEvent := {}
  declared : CaseEvent := {}
  addressee : CaretakerAtEvent
  becameFinal : CaseEvent := {}
  effectiveRefusal : CaseEvent := {}
  directionCertified : Evidence := .unknown
  deriving Repr

def CourtDecision.statement (o : CourtDecision) (d : ProcedureDeal) : Guard :=
  let src := declareId
  let court := d.matterAtAct.office.order.court
  if o.reference != d.reference || o.order.isEmpty then gap src "Entscheidung und Erklärung betreffen genau das bezeichnete Rechtsgeschäft"
  else
    let declared := Guard.all [
      (verifiedEvent o.issued).forSubject d.context court o.order src "Das Betreuungsgericht hat den konkret bezeichneten Beschluss erlassen" d.assessedAt,
      (verifiedEvent o.declared).forSubject d.context court o.order src "Das Betreuungsgericht hat den konkreten Beschluss erklärt" d.assessedAt,
      o.addressee.verified d o.declared src,
      fact src "Der Beschluss enthält die konkret geprüfte Genehmigung oder Versagung" o.directionCertified,
      before src "Erklärung des konkret zugeordneten Beschlusses liegt beim oder nach seinem Erlass"
        (verifiedAt o.issued) (verifiedAt o.declared) true]
    if declared.established then
      let correctlyAddressed := o.declared.forRecipient o.addressee.person src
      .all [declared, if correctlyAddressed.established false then
        fact src "Belegter Erklärungsempfänger und zugeordneter zuständiger Betreuer sind verschiedene Personen" .disputed
      else correctlyAddressed]
    else declared

def CourtDecision.finalFor (o : CourtDecision) (d : ProcedureDeal) (src : String) : Guard :=
  let declaration := o.statement d
  if declaration.established then .all [declaration,
    (verifiedEvent o.becameFinal).forSubject d.context d.matterAtAct.office.order.court o.order src
      "Die Rechtskraft genau dieses Beschlusses ist festgestellt" d.assessedAt,
    before src "Rechtskraft liegt beim oder nach der Erklärung dieses Beschlusses an den Betreuer"
      (verifiedAt o.declared) (verifiedAt o.becameFinal) true]
  else declaration

def CourtDecision.declaredDirection (o : CourtDecision) (d : ProcedureDeal) (expected : DecisionDirection) : Guard :=
  let declared := o.statement d
  if declared.established then
    .all [declared, .check "Festgestellter Inhalt ist die hier geprüfte Genehmigung oder Versagung" (o.direction == expected)]
  else declared

def CourtDecision.effectiveAt (o : CourtDecision) : Option Tick :=
  match o.direction with | .approves => verifiedAt o.becameFinal | .refuses => verifiedAt o.effectiveRefusal

def CourtDecision.effective (o : CourtDecision) (d : ProcedureDeal) (src : String) : Guard :=
  match o.direction with
  | .approves => o.finalFor d src
  | .refuses =>
    let declaration := o.statement d
    if declaration.established then .all [declaration,
      (verifiedEvent o.effectiveRefusal).forSubject d.context d.matterAtAct.office.order.court o.order src
        "Das rechtlich maßgebliche Wirksamwerden der zugeordneten Versagung ist festgestellt" d.assessedAt,
      before src "Die Versagung ist beim oder nach der zugeordneten Erklärung an den Betreuer wirksam geworden"
        (verifiedAt o.declared) (verifiedAt o.effectiveRefusal) true]
    else declaration

structure DecisionDelivery where
  reference : ProcedureRef
  order : String
  direction : DecisionDirection
  delivered : CaseEvent := {}
  sender : CaretakerAtEvent
  deriving Repr

def DecisionDelivery.receivedFor (n : DecisionDelivery) (o : CourtDecision) (d : ProcedureDeal) : Guard :=
  let src := communicateId
  if n.reference != d.reference || o.reference != d.reference || n.order != o.order || n.direction != o.direction then
    gap src "Mitteilung betrifft denselben Beschluss, dieselbe Entscheidungsrichtung und denselben Vertrag"
  else .all [o.effective d src,
    (verifiedEvent n.delivered).forSubject d.context n.sender.person d.transaction.id src
      "Die Mitteilung dieser konkreten Entscheidung an den anderen Teil ist zugegangen" d.assessedAt,
    n.delivered.forRecipient d.recipient src,
    n.sender.verified d n.delivered src,
    before src "Mitteilung folgt beim oder nach dem Wirksamwerden genau dieses Beschlusses"
      (o.effectiveAt) (verifiedAt n.delivered) true,
    before src "Mitteilung im Nachgenehmigungsweg folgt auf den Vertragsschluss" (some d.actAt) (verifiedAt n.delivered)]

structure ApprovalDemand where
  reference : ProcedureRef
  received : CaseEvent := {}
  caretaker : CaretakerAtEvent
  firstEffectiveDemand : Evidence := .unknown
  firstTimeAfterDeadline : Option Tick := none
  legallyDeterminedDeadlineForThisDemand : Evidence := .unknown
  deriving Repr

def ApprovalDemand.receivedFor (q : ApprovalDemand) (d : ProcedureDeal) : Guard :=
  let src := demandId
  if q.reference != d.reference then gap src "Aufforderung zur Genehmigungsmitteilung betrifft genau diesen Vertrag"
  else .all [
    (verifiedEvent q.received).forSubject d.context d.recipient d.transaction.id src
      "Der andere Vertragsteil hat den Betreuer zur Mitteilung der gerichtlichen Genehmigung aufgefordert" d.assessedAt,
    q.received.forRecipient q.caretaker.person src, q.caretaker.verified d q.received src,
    before src "Aufforderung ist nach Abschluss dieses Vertrags zugegangen" (some d.actAt) (verifiedAt q.received),
    fact src "Diese Aufforderung ist die maßgebliche wirksame Aufforderung für genau diesen Vertrag" q.firstEffectiveDemand]

def ApprovalDemand.boundary (q : ApprovalDemand) (d : ProcedureDeal) : Guard := .all [q.receivedFor d,
  fact demandId "Die erste Zeitmarke nach dem rechtlich bestimmten Ablauf des zweiten Monats wurde aus genau diesem Zugang ermittelt"
    q.legallyDeterminedDeadlineForThisDemand,
  before demandId "Die bestimmte Zweimonatsgrenze liegt nach dem Empfang der Aufforderung"
    (verifiedAt q.received) q.firstTimeAfterDeadline]

def ApprovalDemand.timely (q : ApprovalDemand) (d : ProcedureDeal) (measured : Option Tick) : Guard :=
  .any [.all [q.receivedFor d, before demandId "Die Genehmigung war bereits vor Zugang der Aufforderung wirksam mitgeteilt"
        measured (verifiedAt q.received)],
    .all [q.boundary d,
      match measured, q.firstTimeAfterDeadline with
      | some atTime, some cutoff => .check "Der maßgebliche Zeitpunkt liegt vor der ersten Zeitmarke nach Fristablauf" (atTime < cutoff)
      | _, _ => gap demandId "Zeitpunkt der Genehmigung und rechtlich bestimmte Fristgrenze sind festgestellt"]]

structure EndOfGuardianship where
  reference : ProcedureRef
  completed : CaseEvent := {}
  actingAuthority : String
  legallyEndedForThisTransaction : Evidence := .unknown
  deriving Repr

def EndOfGuardianship.applicable (f : EndOfGuardianship) (d : ProcedureDeal) : Guard :=
  if f.reference != d.reference then gap personallyId "Aufhebung oder Ende der Betreuung ist für dieses konkrete Geschäft festgestellt"
  else .all [
    (verifiedEvent f.completed).forSubject d.context f.actingAuthority d.transaction.id personallyId
      "Das Ende oder die Aufhebung der Betreuung ist für das konkret betrachtete Geschäft belegt" d.assessedAt,
    fact personallyId "Das Ende oder die Aufhebung ist für den Aufgabenbereich dieses Geschäfts rechtlich wirksam"
      f.legallyEndedForThisTransaction,
    before personallyId "Das konkrete Geschäft liegt vor dem Ende oder der Aufhebung der Betreuung" (some d.actAt) (verifiedAt f.completed)]

structure PersonalApproval where
  reference : ProcedureRef
  given : CaseEvent := {}
  legallyEffectiveInThisMatter : Evidence := .unknown
  deriving Repr

def PersonalApproval.effect (p : PersonalApproval) (ended : EndOfGuardianship) (d : ProcedureDeal) : Guard :=
  if p.reference != d.reference then gap personallyId "Eigene Genehmigung betrifft genau denselben früheren Vertrag"
  else .all [ended.applicable d,
    (verifiedEvent p.given).forSubject d.context d.context.person d.transaction.id personallyId
      "Die betreute Person hat die nachträgliche Genehmigung dieses früheren Geschäfts selbst erklärt" d.assessedAt,
    p.given.forRecipient d.recipient personallyId,
    fact personallyId "Die eigene Genehmigung erfüllt die für genau diese Erklärung geltenden Wirksamkeitsvoraussetzungen"
      p.legallyEffectiveInThisMatter,
    before personallyId "Die eigene wirksame Erklärung liegt beim oder nach rechtlicher Beendigung der Betreuung"
      (verifiedAt ended.completed) (verifiedAt p.given) true]

structure FalseAssertion where
  reference : ProcedureRef
  assertion : CaseEvent := {}
  sender : CaretakerAtEvent
  assertsCourtApproval : Evidence := .unknown
  assertionObjectivelyFalseAtThatTime : Evidence := .unknown
  deriving Repr

def FalseAssertion.proved (f : FalseAssertion) (d : ProcedureDeal) : Guard :=
  if f.reference != d.reference then gap withdrawId "Die Behauptung bezieht sich auf den genau bezeichneten Vertrag"
  else .all [
    (verifiedEvent f.assertion).forSubject d.context f.sender.person d.transaction.id withdrawId
      "Der zuständige Betreuer hat die genau diesem Vertrag zugeordnete Behauptung erklärt" d.assessedAt,
    f.assertion.forRecipient d.recipient withdrawId, f.sender.verified d f.assertion withdrawId,
    fact withdrawId "Die Behauptung lautete, die gerichtliche Genehmigung sei erteilt" f.assertsCourtApproval,
    fact withdrawId "Die Behauptung war beim belegten Erklärungszeitpunkt objektiv falsch" f.assertionObjectivelyFalseAtThatTime]

structure ProcedureHistory where
  deal : ProcedureDeal
  requirement : ApprovalRequirement
  court : CaseFile CourtDecision := .unknown
  knownApprovalPrecedesActOnSameTick : Evidence := .unknown
  deriving Repr

structure ContractHistory extends ProcedureHistory where
  delivery : CaseFile DecisionDelivery := .unknown
  demand : CaseFile ApprovalDemand := .unknown
  ended : CaseFile EndOfGuardianship := .unknown
  personal : CaseFile PersonalApproval := .unknown
  assertion : CaseFile FalseAssertion := .unknown
  counterpartyKnewAtConclusion : Evidence := .unknown
  retroactivityUnder184Abs1 : Evidence := .unknown
  deriving Repr

def ProcedureHistory.priorApproval (f : ProcedureHistory) : Guard :=
  let d := f.deal
  f.court.check ensuingId "Eine wirksame gerichtliche Genehmigung gerade dieses Geschäfts lag schon vor seiner Vornahme vor" fun decision =>
    if decision.reference != d.reference then gap ensuingId "Vorgängige Genehmigungsprüfung ist genau dem Geschäft zugeordnet"
    else
      let issued := (verifiedEvent decision.issued).forSubject d.context d.matterAtAct.office.order.court decision.order ensuingId
        "Erlass des genau bezeichneten Beschlusses ist festgestellt" d.assessedAt
      let issuedBeforeAct :=
        if issued.established then
          .check "Der Beschluss war spätestens bei der Vornahme des Rechtsgeschäfts erlassen"
            ((verifiedAt decision.issued).any (· ≤ d.actAt))
        else issued
      if issuedBeforeAct.established false then issuedBeforeAct
      else
        let approval := decision.declaredDirection d .approves
        if approval.established then .all [issuedBeforeAct, approval, decision.effective d ensuingId,
          match decision.effectiveAt with
          | some t => if t == d.actAt then fact ensuingId "Die wirksame Genehmigung ging der Vornahme bei gemeinsamer Zeitmarke voraus"
                f.knownApprovalPrecedesActOnSameTick
              else .check "Die wirksame Genehmigung liegt vor der Vornahme des Rechtsgeschäfts" (t < d.actAt)
          | none => gap ensuingId "Zeitpunkt der wirksamen Genehmigung zu genau diesem Geschäft ist festgestellt"]
        else approval

def ProcedureHistory.requiredAtAct (f : ProcedureHistory) (src : String) : Guard := .all [
  f.deal.occurred src, f.requirement.inCase f.deal src]

def ContractHistory.needsLaterApproval (f : ContractHistory) : Guard := .all [f.toProcedureHistory.requiredAtAct ensuingId,
  TransactionForm.is f.deal.form .contract ensuingId, .deny f.toProcedureHistory.priorApproval]

def ContractHistory.decisionReceived (f : ContractHistory) (direction : DecisionDirection) : Guard :=
  let d := f.deal
  f.delivery.check communicateId "Die wirksam gewordene gerichtliche Entscheidung ist dem anderen Teil durch den Betreuer mitgeteilt" fun notice =>
    if notice.reference != d.reference then gap communicateId "Mitteilung betrifft genau denselben Vertrag"
    else f.court.check communicateId "Die passende gerichtliche Entscheidung zur Mitteilung ist festgestellt" fun decision =>
      let received := notice.receivedFor decision d
      if received.established then
        .all [received, .check "Die zugestellte, konkret zugeordnete Entscheidung hat die geprüfte Richtung" (notice.direction == direction)]
      else received

def ContractHistory.admissibleTime (f : ContractHistory) (whenAt : Option Tick) : Guard :=
  .any [.deny (f.demand.check demandId "Eine wirksame Aufforderung ist für den Vertrag belegt" (·.receivedFor f.deal)),
    match f.demand.data? with
    | some q => q.timely f.deal whenAt
    | none => .bottom]

def ContractHistory.courtApprovedOnTime (f : ContractHistory) : Guard := .all [
  f.decisionReceived .approves, f.admissibleTime (f.delivery.data?.bind (verifiedAt ·.delivered))]

def ContractHistory.residentMayApprove (f : ContractHistory) : Guard := .all [f.needsLaterApproval,
  f.ended.check personallyId "Die Betreuung ist für die Angelegenheit rechtlich aufgehoben oder beendet" (·.applicable f.deal)]

def ContractHistory.personallyApprovedOnTime (f : ContractHistory) : Guard :=
  let ended := f.ended.check personallyId "Die Betreuung ist für die Angelegenheit rechtlich aufgehoben oder beendet" (·.applicable f.deal)
  let personally := f.personal.check personallyId "Eine eigene wirksame Genehmigung nach Ende der Betreuung ist festgestellt" fun p =>
    f.ended.check personallyId "Rechtlich einschlägiges Ende der Betreuung ist vor der Genehmigung belegt" fun e => p.effect e f.deal
  let personalAt := f.personal.data?.bind (verifiedAt ·.given)
  let priorCourtEffect := Guard.any [f.decisionReceived .refuses, f.courtApprovedOnTime]
  .all [ended, personally, f.admissibleTime personalAt,
    .any [.deny priorCourtEffect, .all [priorCourtEffect,
      before personallyId "Eigene Genehmigung liegt vor einer bereits wirksam mitgeteilten gerichtlichen Entscheidung" personalAt
        (f.delivery.data?.bind (verifiedAt ·.delivered))]]]

def ContractHistory.laterApproval (f : ContractHistory) : Guard := .all [f.needsLaterApproval,
  .any [f.courtApprovedOnTime, f.personallyApprovedOnTime]]

def ContractHistory.expired (f : ContractHistory) : Guard :=
  f.demand.check demandId "Eine wirksam ausgelöste Mitteilungsfrist ist abgelaufen" fun q => .all [q.boundary f.deal,
    before silenceId "Die erste Zeitmarke nach Ablauf des zweiten Monats ist erreicht"
      q.firstTimeAfterDeadline (some f.deal.assessedAt) true]

def ContractHistory.refusalBySilence (f : ContractHistory) : Guard := .all [
  f.needsLaterApproval, f.expired, .deny f.courtApprovedOnTime, .deny f.personallyApprovedOnTime]

def ContractHistory.refusedByNotice (f : ContractHistory) : Guard := .all [
  f.needsLaterApproval, f.decisionReceived .refuses,
  .deny f.personallyApprovedOnTime]

def ContractHistory.stillAwaitsApproval (f : ContractHistory) : Guard := .all [
  f.needsLaterApproval, .deny f.laterApproval, .deny f.refusalBySilence, .deny f.refusedByNotice]

def ContractHistory.retroactive (f : ContractHistory) : Guard := .all [f.laterApproval,
  fact retroactivityId "Für die konkret wirksame Nachgenehmigung greift die Rückwirkung nach § 184 Absatz 1"
    f.retroactivityUnder184Abs1]

def ContractHistory.mayWithdraw (f : ContractHistory) : Guard := .all [f.needsLaterApproval,
  f.assertion.check withdrawId "Die wahrheitswidrige Behauptung der gerichtlichen Genehmigung gegenüber dem anderen Teil ist belegt"
    (·.proved f.deal),
  .deny (fact knewId "Der andere Teil kannte bei Vertragsschluss das Fehlen der Genehmigung" f.counterpartyKnewAtConclusion),
  .deny f.laterApproval, .deny f.refusalBySilence, .deny f.refusedByNotice]

def ContractHistory.findings (f : ContractHistory) : List (Branch String) :=
  let d := f.deal
  let emit := report "adult-care-approval-procedure" d.transaction.id
  [emit "declaration-to-caretaker" [declareId]
    "Das Betreuungsgericht hat den Beschluss dem für genau dieses Geschäft zuständigen Betreuer gegenüber erklärt."
    (f.court.check declareId "Die Erklärung des Gerichts an den zuständigen Betreuer ist festgestellt" (·.statement d))
    (f.court.data?.bind (verifiedAt ·.declared)),
   emit "depends-on-later-approval" [ensuingId]
    "Der Vertragsschluss ohne vorherige erforderliche Genehmigung eröffnet den gesetzlichen Weg der Nachgenehmigung."
    f.needsLaterApproval (some d.actAt),
   emit "still-awaits-approval" [ensuingId]
    "Im geprüften Genehmigungsumfang war das Geschäft am Bewertungszeitpunkt noch genehmigungsabhängig."
    f.stillAwaitsApproval (some d.assessedAt),
   emit "effective-approval-notified" [communicateId]
    "Die wirksame gerichtliche Genehmigung wurde dem anderen Teil durch den zuständigen Betreuer mitgeteilt."
    (.all [f.needsLaterApproval, f.decisionReceived .approves]) (f.delivery.data?.bind (verifiedAt ·.delivered)),
   emit "effective-refusal-notified" [communicateId]
    "Die wirksam gewordene Versagung wurde dem anderen Teil durch den zuständigen Betreuer mitgeteilt und wirkt im geprüften Vertrag."
    f.refusedByNotice (f.delivery.data?.bind (verifiedAt ·.delivered)),
   emit "timely-approval-notice" [demandId, communicateId]
    "Die wirksame Genehmigung wurde dem anderen Teil innerhalb der für genau diesen Vertrag maßgeblichen Zeit mitgeteilt."
    (.all [f.needsLaterApproval, f.courtApprovedOnTime]) (f.delivery.data?.bind (verifiedAt ·.delivered)),
   emit "later-approval-established" [ensuingId, communicateId, demandId, personallyId]
    "Eine wirksame Nachgenehmigung wurde für das konkret geprüfte Genehmigungshindernis festgestellt." f.laterApproval none,
   emit "retroactive-to-contract-conclusion" [ensuingId, retroactivityId]
    "Die wirksame Nachgenehmigung wirkt im geprüften Genehmigungsumfang auf den Zeitpunkt des Vertragsschlusses zurück."
    f.retroactive (some d.actAt),
   emit "refusal-by-silence" [silenceId, demandId]
    "Die Genehmigung gilt nach nachgewiesenem Fristablauf ohne fristgemäße Genehmigung als verweigert."
    f.refusalBySilence (f.demand.data?.bind (·.firstTimeAfterDeadline)),
   emit "personal-approval-now-possible" [personallyId]
    "Nach Aufhebung oder Ende der Betreuung kann die persönliche Genehmigung im geprüften Geschäft an die Stelle der gerichtlichen Genehmigung treten."
    f.residentMayApprove (f.ended.data?.bind (verifiedAt ·.completed)),
   emit "personal-approval-established" [personallyId]
    "Die betreute Person hat das frühere Geschäft im geprüften Genehmigungsumfang wirksam genehmigt."
    (.all [f.needsLaterApproval, f.personallyApprovedOnTime]) (f.personal.data?.bind (verifiedAt ·.given)),
   emit "may-withdraw" [withdrawId, knewId]
    "Der andere Vertragsteil kann im geprüften Zeitpunkt wegen der wahrheitswidrig behaupteten Genehmigung widerrufen." f.mayWithdraw none,
   emit "knowledge-bars-withdrawal" [knewId, withdrawId]
    "Die bei Vertragsschluss belegte Kenntnis des Fehlens der Genehmigung schließt dieses Widerrufsrecht aus."
    (.all [f.needsLaterApproval, f.assertion.check withdrawId "Die falsche Behauptung ist belegt" (·.proved d),
      fact knewId "Der andere Teil kannte das Fehlen der Genehmigung bei Vertragsschluss" f.counterpartyKnewAtConclusion]) (some d.actAt)]

namespace Examples

open AdultCareAssetNotices (ActionOccurrence)

private def ctx : CaseRef := ⟨"AG N · XVII 17", "Levin Rios", 35⟩
private def court := "Betreuungsgericht N"
private def caretaker := "Robin Klein"
private def otherParty := "Kreditanstalt N"
private def area : Area := .ordinary "Vermögensangelegenheiten"
private def event (id actor recipient subject : String) (time : Tick) : CaseEvent :=
  ⟨ctx.docket, ctx.person, id, actor, recipient, subject, Event.known time, .yes⟩
private def matter (question : String) : Matter :=
  let order : AdultCareAppointment.CourtOrder := {
    context := ctx, court := court, holder := caretaker, reference := "BESTELLUNG N17",
    issued := event "ERLASS N17" court "Akte" "BESTELLUNG N17" 10, appointsThisHolderInThisCase := .yes,
    notice := .ordinary (event "BEKANNTGABE N17" court caretaker "BESTELLUNG N17" 15) }
  let office : AdultCareAppointment.Scope.Facts := {
    order := order, assignments := [⟨area, .yes, .no⟩], completeAssignmentList := .yes,
    effectBasis := .ordinary ⟨{ ctx with asOf := 10 }, court, order.reference, order.issued.eventId, some 50, .yes⟩,
    stillOperativeInThisCase := .yes }
  ⟨office, area, question, "", .yes⟩
private def deal : ProcedureDeal :=
  let m := matter "Kreditvertrag K28"
  let performed : ActionOccurrence := ⟨event "SCHLUSS K28" caretaker otherParty m.question 35, "K28"⟩
  ⟨m,⟨"K28",.performed performed,.yes⟩,performed.event.eventId,otherParty,.contract,94⟩
private def loan : OtherDealReview := ⟨deal.matterAtAct,deal.transaction,[.borrow .yes .separateCredit],[],.yes,.yes⟩
private def history : ContractHistory := {
  deal := deal, requirement := .under1854 loan, court := .absentAfterReview, delivery := .absentAfterReview,
  demand := .absentAfterReview, ended := .absentAfterReview, personal := .absentAfterReview,
  assertion := .absentAfterReview, counterpartyKnewAtConclusion := .no }
private def role (time : Tick) (person : String := caretaker) : CaretakerAtEvent := ⟨deal.reference,person,some time,.yes⟩
private def order (issued declared final : Tick) : CourtDecision := {
  reference := deal.reference, order := "BESCHLUSS G28", direction := .approves,
  issued := event "ERLASS G28" court "Akte" "BESCHLUSS G28" issued,
  declared := event "ERKLÄRUNG G28" court caretaker "BESCHLUSS G28" declared,
  addressee := role declared,
  becameFinal := event "RECHTSKRAFT G28" court "Akte" "BESCHLUSS G28" final,
  directionCertified := .yes }
private def reported (o : CourtDecision) (time : Tick) : DecisionDelivery :=
  ⟨deal.reference,o.order,o.direction,event "MITTEILUNG G28" caretaker otherParty deal.transaction.id time,role time⟩
private def approval := order 44 48 62
private def approvedButNotCommunicated : ContractHistory := { history with court := .documented approval .yes }
private def approvedAndCommunicated : ContractHistory := { approvedButNotCommunicated with
  delivery := .documented (reported approval 67) .yes
  retroactivityUnder184Abs1 := .yes }
private def retroactivityUnknown := { approvedAndCommunicated with retroactivityUnder184Abs1 := .unknown }
private def approvalNotFinal : ContractHistory :=
  let pending := {approval with becameFinal := { approval.becameFinal with event := ⟨.unknown,some 141⟩ } }
  { approvedAndCommunicated with court := .documented pending .yes }
private def directToBank : ContractHistory :=
  let incorrectlyAddressed := { approval with declared := {approval.declared with recipient := otherParty} }
  { approvedAndCommunicated with court := .documented incorrectlyAddressed .yes }
private def legallyJustDifferentCaretaker : ContractHistory :=
  let notice := reported approval 67
  let successorNotice := {notice with
    delivered := {notice.delivered with actor := "Neue Betreuerin"}
    sender := role 67 "Neue Betreuerin" }
  { approvedAndCommunicated with delivery := .documented successorNotice .yes }
private def directlyFromCourt : ContractHistory :=
  let notice := reported approval 67
  let courtDelivery := {notice with delivered := {notice.delivered with actor := court} }
  { approvedAndCommunicated with delivery := .documented courtDelivery .yes }
private def forgedRelationship : ContractHistory :=
  let foreignNotice := { (reported approval 67) with order := "ANDERER BESCHLUSS" }
  { approvedAndCommunicated with delivery := .documented foreignNotice .yes }
private def earlierApproval : ContractHistory := { history with court := .documented (order 20 24 31) .yes }
private def priorUnknown : ContractHistory := { history with court := .unknown }
private def wrongTransactionRequirement : ContractHistory := { history with requirement := .under1854 {loan with
  transaction := { loan.transaction with id := "Anderer Vertrag" } } }
private def noApprovalRequired : ContractHistory := { history with requirement := .assessed deal.reference .assetDisposition .no }
private def refusal : CourtDecision := { approval with
  direction := .refuses, becameFinal := {},
  effectiveRefusal := event "WIRKSAM G28" court "Akte" "BESCHLUSS G28" 50 }
private def refusalNotified : ContractHistory := { history with
  court := .documented refusal .yes,
  delivery := .documented (reported refusal 56) .yes }
private def refusalOnlyByCourt : ContractHistory := { refusalNotified with delivery := .absentAfterReview }
private def beforeActTypeUnconfirmed : ContractHistory :=
  let markedRefusal := { (order 20 24 31) with direction := .refuses, directionCertified := .unknown }
  { history with court := .documented markedRefusal .yes }
private def reportedTypeUnconfirmed : ContractHistory :=
  { refusalNotified with court := .documented {refusal with directionCertified := .unknown} .yes }

private def demand : ApprovalDemand := ⟨deal.reference,
  event "AUFFORDERUNG K28" otherParty caretaker deal.transaction.id 41, role 41, .yes, some 81, .yes⟩
private def demanded : ContractHistory := { history with demand := .documented demand .yes }
private def timely : ContractHistory := { approvedAndCommunicated with
  demand := demanded.demand,
  delivery := .documented (reported approval 80) .yes }
private def boundaryAlreadyExpired : ContractHistory := { timely with delivery := .documented (reported approval 81) .yes }
private def notificationUnknown : ContractHistory := { demanded with delivery := .unknown }
private def dateOnlyDemand : ContractHistory :=
  let uncertain := { demand with received := {demand.received with event := ⟨.unknown,some 190⟩} }
  { demanded with demand := .documented uncertain .yes }
private def beforeDemand : ContractHistory :=
  let later := { demand with
    received := event "SPÄTERE AUFFORDERUNG K28" otherParty caretaker deal.transaction.id 74
    caretaker := role 74
    firstTimeAfterDeadline := none
    legallyDeterminedDeadlineForThisDemand := .unknown }
  { approvedAndCommunicated with demand := .documented later .yes }

private def ended : EndOfGuardianship := ⟨deal.reference,event "ENDE K28" court caretaker deal.transaction.id 58,court,.yes⟩
private def own : PersonalApproval := ⟨deal.reference,event "PERSÖNLICHE GENEHMIGUNG K28" ctx.person otherParty deal.transaction.id 61,.yes⟩
private def onlyEnded : ContractHistory := { demanded with ended := .documented ended .yes }
private def approvedPersonally : ContractHistory := { onlyEnded with personal := .documented own .yes }
private def wrongOwnRecipient : ContractHistory :=
  let incorrectlyAddressed := { own with given := {own.given with recipient := "Andere Vertragspartei"} }
  { approvedPersonally with personal := .documented incorrectlyAddressed .yes }
private def ownPreviouslyRefused : ContractHistory := { approvedPersonally with court := refusalNotified.court, delivery := refusalNotified.delivery }
private def ownDeclaresTooLate : ContractHistory :=
  let late := { own with given := {own.given with event := Event.known 82} }
  { approvedPersonally with personal := .documented late .yes }

private def falseAssertion : FalseAssertion := ⟨deal.reference,
  event "BEHAUPTUNG K28" caretaker otherParty deal.transaction.id 38,role 38,.yes,.yes⟩
private def asserted : ContractHistory := { history with assertion := .documented falseAssertion .yes }
private def knew : ContractHistory := { asserted with counterpartyKnewAtConclusion := .yes }
private def knowledgeOpen : ContractHistory := { asserted with counterpartyKnewAtConclusion := .unknown }
private def assertionUnconfirmed : ContractHistory :=
  let unconfirmed := { falseAssertion with assertionObjectivelyFalseAtThatTime := .unknown }
  { asserted with assertion := .documented unconfirmed .yes }
private def assertedButApproved : ContractHistory := { approvedAndCommunicated with assertion := asserted.assertion }
private def assertedButRefused : ContractHistory := { demanded with assertion := asserted.assertion }

private def yes (g : Guard) : Prop := g.established = true
private def no (g : Guard) : Prop := g.established false = true
private def openBy (g : Guard) : Prop := g.established = false ∧ g.established false = false
private instance (g : Guard) : Decidable (yes g) := inferInstanceAs (Decidable (g.established = true))
private instance (g : Guard) : Decidable (no g) := inferInstanceAs (Decidable (g.established false = true))
private instance (g : Guard) : Decidable (openBy g) := inferInstanceAs (Decidable (g.established = false ∧ g.established false = false))

theorem prior_approval_and_material_scope_are_not_guessed :
  yes history.needsLaterApproval ∧ no earlierApproval.needsLaterApproval ∧ openBy priorUnknown.needsLaterApproval ∧
  no noApprovalRequired.needsLaterApproval ∧ openBy wrongTransactionRequirement.needsLaterApproval ∧
  yes history.stillAwaitsApproval ∧ no approvedAndCommunicated.stillAwaitsApproval ∧
  yes approvedAndCommunicated.retroactive ∧ yes retroactivityUnknown.laterApproval ∧ openBy retroactivityUnknown.retroactive := by decide

theorem unconfirmed_direction_does_not_exclude_a_prior_approval_or_effective_notice :
  openBy beforeActTypeUnconfirmed.toProcedureHistory.priorApproval ∧ openBy beforeActTypeUnconfirmed.needsLaterApproval ∧
  yes reportedTypeUnconfirmed.needsLaterApproval ∧ openBy (reportedTypeUnconfirmed.decisionReceived .approves) ∧
  openBy reportedTypeUnconfirmed.refusedByNotice := by decide

theorem declaration_finality_and_notification_have_different_addressees_and_effects :
  yes (approval.statement deal) ∧ no approvedButNotCommunicated.laterApproval ∧ yes approvedAndCommunicated.laterApproval ∧
  yes approvalNotFinal.needsLaterApproval ∧ openBy approvalNotFinal.laterApproval ∧
  openBy directToBank.laterApproval ∧
  (directToBank.court.check declareId "Erklärung" (·.statement deal)).gaps.any (·.evidence == .disputed) = true ∧
  yes legallyJustDifferentCaretaker.laterApproval ∧ no directlyFromCourt.laterApproval ∧ openBy forgedRelationship.laterApproval ∧
  yes refusalNotified.refusedByNotice ∧ no refusalOnlyByCourt.refusedByNotice := by decide

theorem two_month_boundary_requires_a_scoped_demand_and_closed_negative_record :
  yes demanded.refusalBySilence ∧ yes timely.laterApproval ∧ no timely.refusalBySilence ∧
  no boundaryAlreadyExpired.laterApproval ∧ yes boundaryAlreadyExpired.refusalBySilence ∧
  openBy notificationUnknown.refusalBySilence ∧ openBy dateOnlyDemand.expired ∧ yes beforeDemand.laterApproval := by decide

theorem personally_approved_needs_its_own_post_termination_event :
  yes onlyEnded.residentMayApprove ∧ no onlyEnded.laterApproval ∧ yes approvedPersonally.laterApproval ∧
  no approvedPersonally.refusalBySilence ∧ no wrongOwnRecipient.laterApproval ∧ no ownPreviouslyRefused.laterApproval ∧
  yes ownPreviouslyRefused.refusedByNotice ∧ no ownDeclaresTooLate.laterApproval := by decide

theorem false_assertion_right_ends_with_the_legally_relevant_event :
  yes asserted.mayWithdraw ∧ no knew.mayWithdraw ∧ openBy knowledgeOpen.mayWithdraw ∧
  openBy assertionUnconfirmed.mayWithdraw ∧ no assertedButApproved.mayWithdraw ∧ no assertedButRefused.mayWithdraw := by decide

private def row (id description : String) (f : ContractHistory) : PackageCase :=
  ⟨"GENEHMIGUNGSVERFAHREN-" ++ id,description,f.findings,some f.deal.assessedAt,[],[]⟩

def cases : List PackageCase := [
  row "CONTRACT-AWAITS-LATER-APPROVAL" "Der Betreuer schließt einen nach § 1854 genehmigungsbedürftigen Kreditvertrag. Eine gerichtliche Genehmigung liegt nach abgeschlossener Prüfung bei Vertragsschluss nicht vor." history,
  row "APPROVAL-PRECEDES-CONTRACT" "Die konkret zugeordnete gerichtliche Genehmigung wurde vor Vertragsschluss wirksam." earlierApproval,
  row "PRIOR-APPROVAL-UNDETERMINED" "Ob eine wirksame gerichtliche Genehmigung beim Vertragsschluss vorlag, ist ungeklärt." priorUnknown,
  row "EARLIER-COURT-DIRECTION-UNCONFIRMED" "Vor Vertragsschluss ist ein Beschluss ergangen. Die Akte markiert ihn als Versagung. Der Inhalt ist nicht verifiziert." beforeActTypeUnconfirmed,
  row "REQUIREMENT-FOR-OTHER-TRANSACTION" "Die beigefügte Prüfung nach § 1854 betrifft einen anderen Vertrag." wrongTransactionRequirement,
  row "NO-APPROVAL-REQUIREMENT" "Nach belegt zugeordneter Prüfung ist der Vertrag nicht gerichtsgenehmigungsbedürftig." noApprovalRequired,
  row "APPROVAL-WITHOUT-COUNTERPARTY-NOTICE" "Die Entscheidung wurde dem Betreuer gegenüber rechtskräftig. Eine Mitteilung durch den Betreuer an die andere Vertragspartei fehlt nach abgeschlossener Erhebung." approvedButNotCommunicated,
  row "APPROVAL-AND-NOTIFICATION" "Eine wirksame gerichtliche Genehmigung wird durch den zuständigen Betreuer dem anderen Teil mitgeteilt." approvedAndCommunicated,
  row "GENEHMIGUNG-RUECKWIRKUNG-OPEN" "Die Genehmigung wurde wirksam mitgeteilt. Ob die Rückwirkung für die konkret geprüfte Rechtsfolge eingreift, bleibt offen." retroactivityUnknown,
  row "FINALITY-UNCONFIRMED" "Der Genehmigungsbeschluss wurde nach Vertragsschluss erlassen und dem Betreuer erklärt. Seine Rechtskraft ist offen." approvalNotFinal,
  row "COURT-ADDRESSES-THE-BANK" "Die gerichtliche Erklärung nennt die Bank. Als zuständiger Adressat ist der Betreuer ermittelt." directToBank,
  row "SUCCESSOR-NOTIFIES-CONTRACT-PARTY" "Eine in der Zwischenzeit bestellte und für dieses Geschäft zuständige Betreuerin teilt dem anderen Teil die wirksame Entscheidung mit." legallyJustDifferentCaretaker,
  row "COURT-NOTIFIES-CONTRACT-PARTY-DIRECTLY" "Der Vertragspartner erhielt die Mitteilung vom Gericht. Eine Mitteilung des zuständigen Betreuers ist nicht erfolgt." directlyFromCourt,
  row "NOTICE-OF-LINKED-DECISION-OPEN" "Die vorgelegte Mitteilung nennt einen anderen Beschluss." forgedRelationship,
  row "REFUSAL-NOTIFIED" "Die wirksame gerichtliche Versagung wurde dem anderen Teil durch den Betreuer mitgeteilt." refusalNotified,
  row "REFUSAL-ANNOUNCED-TO-CARETAKER-ONLY" "Die wirksame gerichtliche Versagung ist in der Betreuungsakte. Eine Mitteilung an den anderen Teil wurde nicht abgegeben." refusalOnlyByCourt,
  row "NOTIFIED-COURT-DIRECTION-UNCONFIRMED" "Der spätere Beschluss ist vorläufig als Versagung bezeichnet. Sein Inhalt und dessen Mitteilung bleiben zur Bestätigung offen." reportedTypeUnconfirmed,
  row "SILENCE-AFTER-DEADLINE" "Die Aufforderung ging dem Betreuer zu. Die rechtlich bestimmte Zweimonatsfrist ist nach bestätigter fehlender Mitteilung abgelaufen." demanded,
  row "TIMELY-FINAL-DAY-NOTICE" "Die Mitteilung der wirksamen Genehmigung liegt noch vor der ersten ausgeschlossenen Zeitmarke." timely,
  row "NOTICE-AFTER-BOUNDARY" "Die Mitteilung der Genehmigung erreicht die Vertragspartei an der ersten Zeitmarke nach Fristablauf." boundaryAlreadyExpired,
  row "TIMELY-NOTICE-UNKNOWN" "Die Frist ist abgelaufen. Ob die Genehmigung innerhalb der Frist mitgeteilt wurde, ist ungeklärt." notificationUnknown,
  row "REQUEST-RECEIPT-UNCONFIRMED" "Der Vorgang enthält ein eingetragenes Datum. Der Zugang der Aufforderung ist noch ungeklärt." dateOnlyDemand,
  row "APPROVAL-EFFECTIVE-BEFORE-DEMAND" "Die wirksame Genehmigung ging dem anderen Teil schon vor Empfang einer Aufforderung zu. Die gesetzliche Fristgrenze der späteren Aufforderung ist noch ungeklärt." beforeDemand,
  row "END-OF-GUARDIANSHIP-ALONE" "Die Betreuung ist für das konkret betrachtete Geschäft rechtlich beendet. Eine persönliche Nachgenehmigung wurde noch nicht erklärt." onlyEnded,
  row "PERSONAL-APPROVAL-AFTER-END" "Nach Beendigung der Betreuung geht dem anderen Teil die rechtlich wirksame persönliche Genehmigung zu." approvedPersonally,
  row "PERSONAL-APPROVAL-WRONG-RECIPIENT" "Die eigene Genehmigung wird der falschen Vertragspartei gegenüber erklärt. Mangels einer anderen Mitteilung ist das geprüfte Genehmigungserfordernis nicht erfüllt." wrongOwnRecipient,
  row "PERSONAL-APPROVAL-AFTER-REFUSAL" "Vor der späteren persönlichen Erklärung hat der Betreuer dem anderen Teil die wirksame Versagung mitgeteilt." ownPreviouslyRefused,
  row "PERSONAL-APPROVAL-TOO-LATE" "Erst nach Ablauf der für denselben Vertrag wirksam ausgelösten Frist erklärt die betreute Person selbst die Genehmigung." ownDeclaresTooLate,
  row "FALSE-ASSERTION-AND-NO-KNOWLEDGE" "Der Betreuer behauptet gegenüber dem anderen Teil wahrheitswidrig eine Genehmigung. Der andere Teil kannte ihr Fehlen bei Vertragsschluss nachweislich nicht." asserted,
  row "FALSE-ASSERTION-AND-KNOWLEDGE" "Der andere Teil wusste bei Vertragsschluss vom Fehlen der Genehmigung." knew,
  row "FALSE-ASSERTION-KNOWLEDGE-OPEN" "Die falsche Behauptung ist belegt. Ob der andere Teil das Fehlen der Genehmigung beim Vertragsschluss kannte, ist ungeklärt." knowledgeOpen,
  row "ASSERTION-FALSITY-UNCONFIRMED" "Die Behauptung zur Genehmigung ist belegt. Ob sie objektiv falsch war, ist ungeklärt." assertionUnconfirmed,
  row "FALSE-ASSERTION-BUT-APPROVAL-NOW-NOTIFIED" "Die ursprünglich falsche Behauptung ist belegt. Der Betreuer hat die spätere wirksame Genehmigung inzwischen mitgeteilt." assertedButApproved,
  row "FALSE-ASSERTION-BUT-REFUSAL-BY-SILENCE" "Eine falsche Behauptung ist belegt. Wegen Fristablaufs gilt die Genehmigung anschließend als verweigert." assertedButRefused]

end Examples

def package : Package := ⟨"adult-care-approval-procedure", "Erklärung, Nachgenehmigung, Verweigerung und Widerruf nach §§ 1855–1857 BGB", Examples.cases⟩

end GermanLegalLean.BGB.AdultCareApprovalProcedure
