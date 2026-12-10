import GermanLegalLean.Statutes.BGB.AdultCareTermination
import GermanLegalLean.Statutes.BGB.AdultCareRelief

namespace GermanLegalLean.BGB.AdultCareClosingAccounts

open AdultCareAppointment
open AdultCareTermination
open AdultCareJudicialOversight (OfficeKey)
open AdultCareApprovalProcedure (CaseFile before)
open AdultCareDepositBlocking (ReliefOrigin verifiedAt verifiedEvent)
open AdultCareRelief (ReliefDossier ReliefQuery sameOrigin)
open AdultCareTransactionApprovals (fact gap report)
open KinshipAndParentage (Event)

abbrev endHandoverId := "bgb.1872.1.1.handover-on-end-of-care"
abbrev requestedAccountId := "bgb.1872.1.1.account-on-entitled-persons-demand"
abbrev endingOverviewId := "bgb.1872.2.1.file-assured-assets-overview-after-end"
abbrev recurringAmountsId := "bgb.1872.2.2.overview-should-include-recurring-amounts"
abbrev changeHandoverId := "bgb.1872.3.1.handover-to-successor"
abbrev closingAccountId := "bgb.1872.3.2.account-for-final-management-period"
abbrev fileAccountId := "bgb.1872.3.3.file-closing-account-with-court"
abbrev statutoryReliefId := "bgb.1872.4.1.statutory-relief-allows-overview-instead"

inductive Transition where
  | fullEnd (ending : TerminationReview)
  | changeOfOffice (replacement : Scope.Facts) (departure : CaseEvent)
      (newOfficeTakesOverSameContinuingCare : Evidence)
  deriving Repr

structure ClosingKey where
  care : CareKey
  former : OfficeKey
  successor : Option OfficeKey
  deriving BEq, Repr

structure ClosingReview where
  care : CareReview
  former : Scope.Facts
  transition : Transition
  formerOfficeOperativeUntilExactEnd : Evidence := .unknown
  deriving Repr

def ClosingReview.successor (r : ClosingReview) : Option Scope.Facts :=
  match r.transition with
  | .fullEnd _ => none
  | .changeOfOffice s _ _ => some s

def ClosingReview.key (r : ClosingReview) : ClosingKey :=
  ⟨r.care.key,OfficeKey.of r.former,r.successor.map OfficeKey.of⟩

def ClosingReview.historicalOffice (r : ClosingReview) (source : String) : Guard :=
  if !sameCase r.care.context r.former.order.context || r.care.court != r.former.order.court then
    gap source "Das frühere Amt gehört zu genau dieser Betreuung und zum zuständigen Gericht"
  else .all [r.care.identified source,r.former.active source,
    fact source "Das bezeichnete frühere Amt war bis zu dem konkreten Ende in dieser Betreuung wirksam"
      r.formerOfficeOperativeUntilExactEnd]

def ClosingReview.fullEnd (r : ClosingReview) (source : String) : Guard :=
  match r.transition with
  | .changeOfOffice .. => .bottom
  | .fullEnd ending =>
    if ending.care.key != r.care.key || ending.care.context.asOf != r.care.context.asOf ||
        ending.care.court != r.care.court then gap source "Rechtswirksames Ende betrifft dieselbe Betreuung und Akte"
    else
      let last := some r.former.order.context.asOf
      let priorTo (observed : Guard) (t : Option Tick) :=
        if observed.established then before source "Das frühere Amt ist vor dem erwiesenen Betreuungsende belegt" last t
        else .top
      .all [r.historicalOffice source,ending.ended,
        priorTo ending.revocationRecorded ending.revocationTime,
        priorTo ending.residentDeathRecorded ending.residentDeathTime]

def ClosingReview.change (r : ClosingReview) (source : String) : Guard :=
  match r.transition with
  | .fullEnd _ => .bottom
  | .changeOfOffice next exit continuity =>
    if !sameCase next.order.context r.care.context || next.order.court != r.care.court then
      gap source "Wirksame Nachfolgebestellung betrifft genau dieselbe fortbestehende Betreuung"
    else .all [r.historicalOffice source,next.active source,
      .check "Nachfolgende und bisherige Bestellung bezeichnen verschiedene Personen in verschiedenen Ämtern"
        (next.order.holder != r.former.order.holder && next.order.reference != r.former.order.reference),
      .check "Der Befund über die Nachfolgebestellung liegt bei dieser Auswertung vor"
        (next.order.context.asOf ≤ r.care.context.asOf),
      (verifiedEvent exit).forSubject r.care.context exit.actor r.former.order.reference source
        "Das rechtlich bestimmte Ausscheiden aus dem bezeichneten Amt ist dokumentiert" r.care.context.asOf,
      fact source "Die wirksame neue Bestellung übernimmt das bisherige Amt im selben fortdauernden Betreuungsvorgang"
        continuity,
      before source "Die nachweislich operative frühere Bestellung geht dem Ausscheiden voraus"
        (some r.former.order.context.asOf) (verifiedAt exit),
      before source "Die neue Bestellung übernimmt das bezeichnete Amt beim oder nach dem Ausscheiden"
        (verifiedAt exit) next.effectTime true]

def ClosingReview.departureAt (r : ClosingReview) : Option Tick :=
  match r.transition with
  | .fullEnd e => if (r.fullEnd endHandoverId).established then e.endAt else none
  | .changeOfOffice _ exit _ => if (r.change changeHandoverId).established then verifiedAt exit else none

def ClosingReview.afterDeparture (r : ClosingReview) (t : Option Tick) (source : String) : Guard :=
  match r.transition with
  | .fullEnd e => .all [r.fullEnd source,e.endedBefore t source]
  | .changeOfOffice .. => .all [r.change source,
    before source "Der geprüfte Abschlussvorgang liegt nach dem Amtswechsel" (r.successor.bind (·.effectTime)) t]

def ClosingReview.handoverOwed (r : ClosingReview) : Guard :=
  .any [r.fullEnd endHandoverId,r.change changeHandoverId]

inductive RecipientRole where
  | formerResident
  | heir
  | otherEntitled
  | newGuardian
  deriving BEq, Repr

structure Recipient where
  closing : ClosingKey
  person : String
  role : RecipientRole
  entitledForThisTransferAndAccounting : Evidence := .unknown
  deriving Repr

def Recipient.entitled (p : Recipient) (r : ClosingReview) (source : String) (atTime : Option Tick) : Guard :=
  if p.closing != r.key then gap source "Empfangsberechtigung betrifft genau diesen Abschlussvorgang"
  else .all [.check "Der maßgebliche Empfänger ist konkret bezeichnet" !p.person.isEmpty,
    match r.transition,p.role with
    | .fullEnd ending,.formerResident =>
      .all [r.fullEnd source,.check "Empfänger ist die früher betreute Person" (p.person == r.care.context.person),
        if ending.residentDeathRecorded.established then
          before source "Die frühere betreute Person lebte im Zeitpunkt des Vorgangs noch"
            atTime ending.residentDeathTime
        else .top,
        fact source "Empfangsberechtigung der betroffenen Person in diesem Umfang besteht"
          p.entitledForThisTransferAndAccounting]
    | .fullEnd ending,.heir => .all [r.fullEnd source,
      .check "Die Erbenstellung betrifft eine andere Person als die verstorbene betreute Person"
        (p.person != r.care.context.person),
      ending.residentDeathRecorded,
      before source "Die Stellung als Erbe wird nach dem belegten Tod der betreuten Person geprüft"
        ending.residentDeathTime atTime,
      fact source "Erbenstellung für genau diesen Umfang ist belegt" p.entitledForThisTransferAndAccounting]
    | .fullEnd ending,.otherEntitled => .all [r.fullEnd source,
      if p.person == r.care.context.person && ending.residentDeathRecorded.established then
        before source "Die im Vorgang persönlich handelnde betreute Person lebte noch"
          atTime ending.residentDeathTime
      else .top,
      fact source "Sonstige Berechtigung für genau diesen Umfang ist belegt"
        p.entitledForThisTransferAndAccounting]
    | .changeOfOffice next _ _,.newGuardian =>
      .all [r.change source,.check "Empfänger ist die rechtlich wirksam bestellte Nachfolgeperson"
        (p.person == next.order.holder),
        fact source "Die Berechtigung der Nachfolgeperson für diese konkrete Übergabe ist geprüft"
          p.entitledForThisTransferAndAccounting]
    | _,_ => .bottom]

inductive ManagedItem where
  | asset (reference : String) (managedByFormer : Evidence)
  | document (reference : String) (obtainedDuringThisCare : Evidence)
  deriving Repr

def ManagedItem.reference : ManagedItem → String
  | .asset n _ | .document n _ => n

def ManagedItem.inScope (x : ManagedItem) (source : String) : Guard := .all [
  .check "Vermögensgegenstand oder Unterlage ist genau bezeichnet" !x.reference.isEmpty,
  match x with
  | .asset _ managed => fact source "Der Vermögensgegenstand unterlag der Verwaltung in genau diesem Amt" managed
  | .document _ obtained => fact source "Die Unterlage wurde im Rahmen genau dieser Betreuung erlangt" obtained]

structure Transfer where
  recipient : Recipient
  item : ManagedItem
  delivery : CaseEvent
  performedOnBehalfOfResponsibleFormerOffice : Evidence := .unknown
  deriving Repr

def Transfer.completed (h : Transfer) (r : ClosingReview) : Guard :=
  let source := if r.successor.isSome then changeHandoverId else endHandoverId
  .all [h.recipient.entitled r source (verifiedAt h.delivery),h.item.inScope source,
    fact source "Die tatsächlich ausgeführte Übergabe ist der Herausgabe aus diesem Amt rechtlich zugeordnet"
      h.performedOnBehalfOfResponsibleFormerOffice,
    (verifiedEvent h.delivery).forSubject r.care.context h.delivery.actor h.item.reference source
      "Die bezeichnete Handlung zur Herausgabe ist belegt" r.care.context.asOf,
    h.delivery.forRecipient h.recipient.person source,
    r.afterDeparture (verifiedAt h.delivery) source]

structure AccountingDemand where
  recipient : Recipient
  request : CaseEvent
  appliesToManagementInThisClosing : Evidence := .unknown
  deriving Repr

def AccountingDemand.owed (a : AccountingDemand) (r : ClosingReview) : Guard := .all [
  r.fullEnd requestedAccountId,a.recipient.entitled r requestedAccountId (verifiedAt a.request),
  (verifiedEvent a.request).forSubject r.care.context a.recipient.person r.former.order.reference requestedAccountId
    "Das Verlangen zur Rechnungslegung für genau dieses Amt ist erklärt" r.care.context.asOf,
  a.request.forRecipient r.former.order.holder requestedAccountId,
  fact requestedAccountId "Das Verlangen löst im geprüften Umfang die Rechenschaft für diesen Abschluss aus"
    a.appliesToManagementInThisClosing]

structure ReliefAtDeparture where
  closing : ClosingKey
  query : ReliefQuery
  file : ReliefDossier
  coversAccountingScopeOfThisClosing : Evidence := .unknown
  deriving Repr

def ReliefAtDeparture.statutory (p : ReliefAtDeparture) (r : ClosingReview) : Guard :=
  let source := statutoryReliefId
  let q := p.query
  if p.closing != r.key || OfficeKey.of q.matter.office != r.key.former ||
      some q.matter.context.asOf != r.departureAt ||
      q.restriction.kind != .accountToCourt then
    gap source "§-1859-Befreiung von der Rechnungslegung ist für genau dieses Amt unmittelbar bis zu seinem Ende geprüft"
  else
    let candidates := (p.file.bases q).filter (fun candidate => sameOrigin candidate.1 .statutory1859)
    .all [q.named source,
      fact source "Die beurteilte Befreiung betrifft den Umfang der betreffenden Rechnungslegung an das Gericht"
        p.coversAccountingScopeOfThisClosing,
      .any (candidates.map Prod.snd ++ [fact source
      "Eine weitere gesetzliche Befreiung nach § 1859 für diese Rechnungslegung kommt in Betracht"
      (match p.file.completeInquiry with | .yes => .no | .disputed => .disputed | _ => .unknown)])]

def ClosingReview.allowOverviewInstead (r : ClosingReview) (p : CaseFile ReliefAtDeparture) : Guard :=
  .all [r.change statutoryReliefId,
    p.check statutoryReliefId "Gesetzliche Befreiung bei Ende dieses früheren Amts" (·.statutory r)]

def ClosingReview.ordinaryAccountOwed (r : ClosingReview) (p : CaseFile ReliefAtDeparture) : Guard :=
  .all [r.change closingAccountId,.deny (r.allowOverviewInstead p)]

def ClosingReview.overviewOwed (r : ClosingReview) (p : CaseFile ReliefAtDeparture) : Guard :=
  .any [r.fullEnd endingOverviewId,r.allowOverviewInstead p]

structure Filing where
  closing : ClosingKey
  document : String
  submitted : CaseEvent
  submissionOnBehalfOfResponsibleFormerOffice : Evidence := .unknown
  deriving Repr

def Filing.withCourt (f : Filing) (r : ClosingReview) (source : String) : Guard :=
  if f.closing != r.key || f.document.isEmpty then
    gap source "Das eingereichte Schriftstück gehört zum genau bezeichneten Abschluss"
  else .all [
    fact source "Die Einreichung dieses Dokuments ist der Pflicht aus dem früheren Amt zugeordnet"
      f.submissionOnBehalfOfResponsibleFormerOffice,
    (verifiedEvent f.submitted).forSubject r.care.context f.submitted.actor f.document source
      "Der Eingang des bezeichneten Dokuments ist nachgewiesen" r.care.context.asOf,
    f.submitted.forRecipient r.care.court source]

structure EstateOverview where
  filing : Filing
  containsAssetInventoryForThisClosing : Evidence := .unknown
  assuranceOfAccuracy : Evidence := .unknown
  assuranceOfCompleteness : Evidence := .unknown
  coversRecurringIncomeAndExpenses : Evidence := .unknown
  justifiedExceptionToRecurringInformation : Evidence := .unknown
  deriving Repr

def EstateOverview.submittedWithAssurances (f : EstateOverview) (r : ClosingReview)
    (p : CaseFile ReliefAtDeparture) : Guard := .all [r.overviewOwed p,
  f.filing.withCourt r endingOverviewId,r.afterDeparture (verifiedAt f.filing.submitted) endingOverviewId,
  fact endingOverviewId "Die Einreichung enthält die Vermögensübersicht genau für diesen Abschluss"
    f.containsAssetInventoryForThisClosing,
  fact endingOverviewId "Die Richtigkeit der konkret eingereichten Übersicht ist versichert" f.assuranceOfAccuracy,
  fact endingOverviewId "Die Vollständigkeit der konkret eingereichten Übersicht ist versichert" f.assuranceOfCompleteness]

def EstateOverview.recurringRequirement (f : EstateOverview) (r : ClosingReview)
    (p : CaseFile ReliefAtDeparture) : Guard :=
  .all [r.overviewOwed p,f.filing.withCourt r recurringAmountsId,
    r.afterDeparture (verifiedAt f.filing.submitted) recurringAmountsId,
    fact recurringAmountsId "Der geprüfte Teil ist dieselbe Vermögensübersicht"
      f.containsAssetInventoryForThisClosing,
    .any [fact recurringAmountsId "Übersicht gibt die regelmäßigen Einnahmen und Ausgaben des Betreuten an"
        f.coversRecurringIncomeAndExpenses,
      fact recurringAmountsId "Für genau diese Sollangaben ist eine rechtlich begründete Ausnahme belegt"
        f.justifiedExceptionToRecurringInformation]]

structure PreviousAccount where
  name : String
  reachedThrough : Tick
  submission : CaseEvent
  filedForThisManagementAndIsLast : Evidence := .unknown
  deriving Repr

structure ManagementPeriod where
  closing : ClosingKey
  managedFrom : Tick
  startOfManagementInThisOfficeEstablished : Evidence := .unknown
  lastAccount : CaseFile PreviousAccount := .unknown
  deriving Repr

def ManagementPeriod.start (m : ManagementPeriod) : Option Tick :=
  match m.lastAccount with
  | .absentAfterReview => some m.managedFrom
  | .documented l .yes => some l.reachedThrough
  | _ => none

def ManagementPeriod.checked (m : ManagementPeriod) (r : ClosingReview) : Guard :=
  if m.closing != r.key then gap closingAccountId "Rechnungslegungszeitraum betrifft denselben Amtswechsel"
  else .all [r.change closingAccountId,
    fact closingAccountId "Beginn der konkret betroffenen Vermögensverwaltung im früheren Amt steht fest"
      m.startOfManagementInThisOfficeEstablished,
    before closingAccountId "Die Verwaltung begann bei oder nach Wirksamwerden der früheren Bestellung"
      r.former.effectTime (some m.managedFrom) true,
    before closingAccountId "Die Verwaltung begann vor dem Ausscheiden aus dem Amt"
      (some m.managedFrom) r.departureAt,
    match m.lastAccount with
    | .absentAfterReview => .check "Für dieses Amt ist nach vollständiger Prüfung keine frühere Einreichung vorhanden" true
    | _ => m.lastAccount.check closingAccountId "Die letzte eingereichte Rechnung ist belegt" fun l => .all [
      .check "Die frühere Rechnung ist eigenständig bezeichnet" !l.name.isEmpty,
      fact closingAccountId "Die frühere Rechnung betrifft dieselbe Verwaltung und ist die letzte bis zum Ausscheiden"
        l.filedForThisManagementAndIsLast,
      (verifiedEvent l.submission).forSubject r.care.context l.submission.actor l.name closingAccountId
        "Eingang der letzten Rechnungslegung ist belegt" r.care.context.asOf,
      l.submission.forRecipient r.care.court closingAccountId,
      before closingAccountId "Frühere Rechnung reicht vom Beginn der Verwaltung bis zu ihrem angegebenen Abschluss"
        (some m.managedFrom) (some l.reachedThrough) true,
      before closingAccountId "Die frühere Rechnung wurde bei oder nach Abschluss ihres Zeitraums eingereicht"
        (some l.reachedThrough) (verifiedAt l.submission) true,
      before closingAccountId "Letzte frühere Einreichung liegt spätestens beim Ausscheiden"
        (verifiedAt l.submission) r.departureAt true]]

structure ClosingAccount where
  filing : Filing
  startsAfterLastCoveredBoundary : Tick
  endsAtDeparture : Tick
  contentAccountsForWholeRelevantManagementPeriod : Evidence := .unknown
  deriving Repr

def ClosingAccount.correctPeriod (f : ClosingAccount) (r : ClosingReview) (m : ManagementPeriod) : Guard := .all [
  m.checked r,
  (match m.start,r.departureAt with
  | some first,some last => .check "Die Schlussrechnung deckt den offenen Teil der Verwaltung bis zum Ausscheiden ab"
    (first == f.startsAfterLastCoveredBoundary && last == f.endsAtDeparture)
  | _,_ => gap closingAccountId "Beginn und Ende des betroffenen Rechnungsabschnitts sind bestimmt"),
  fact closingAccountId "Die Schlussrechnung legt Rechenschaft über die gesamte Verwaltung in diesem Abschnitt ab"
    f.contentAccountsForWholeRelevantManagementPeriod]

def ClosingAccount.filedInStatutoryForm (f : ClosingAccount) (r : ClosingReview)
    (m : ManagementPeriod) : Guard := .all [r.change fileAccountId,f.correctPeriod r m,
  f.filing.withCourt r fileAccountId,r.afterDeparture (verifiedAt f.filing.submitted) fileAccountId]

def ClosingReview.findings (r : ClosingReview) (p : CaseFile ReliefAtDeparture) : List (Branch String) :=
  let emit := report "adult-care-closing-accounts" r.former.order.reference
  [emit "handover-after-care-end" [endHandoverId]
     "Das verwaltete Vermögen und alle im Rahmen der Betreuung erhaltenen Unterlagen sind an die gesetzlich zuständige Person herauszugeben."
     (r.fullEnd endHandoverId) r.departureAt,
   emit "handover-on-guardian-change" [changeHandoverId]
     "Das verwaltete Vermögen und alle im Rahmen der Betreuung erhaltenen Unterlagen sind an den wirksam bestellten neuen Betreuer herauszugeben."
     (r.change changeHandoverId) r.departureAt,
   emit "overview-required" [endingOverviewId,statutoryReliefId]
     "Eine Vermögensübersicht mit Versicherung der Richtigkeit und Vollständigkeit ist beim Betreuungsgericht für diesen Abschluss einzureichen."
     (r.overviewOwed p) r.departureAt,
   emit "overview-should-cover-recurring-information" [recurringAmountsId]
     "Die für diesen Abschluss erforderliche Vermögensübersicht soll Angaben zu regelmäßigen Einnahmen und Ausgaben enthalten."
     (r.overviewOwed p) r.departureAt,
   emit "ordinary-final-account-required" [closingAccountId,fileAccountId]
     "Für die Verwaltung seit der letzten eingereichten Rechnungslegung ist eine Schlussrechnung beim Betreuungsgericht einzureichen."
     (r.ordinaryAccountOwed p) r.departureAt,
   emit "statutory-overview-alternative" [statutoryReliefId]
     "Bei diesem Amtswechsel genügt aufgrund der fortgeltenden Befreiung nach § 1859 die Vermögensübersicht zur abschließenden Rechnungslegung."
     (r.allowOverviewInstead p) r.departureAt]

def EstateOverview.findings (f : EstateOverview) (r : ClosingReview) (p : CaseFile ReliefAtDeparture) : List (Branch String) :=
  let emit := report "adult-care-closing-accounts" f.filing.document
  [emit "overview-with-assurances-filed" [endingOverviewId,statutoryReliefId]
    "Die zugeordnete Vermögensübersicht mit beiden Versicherungen ist beim Betreuungsgericht eingegangen."
    (f.submittedWithAssurances r p) (verifiedAt f.filing.submitted),
   emit "recurring-information-covered" [recurringAmountsId]
    "Die Sollvorgabe zu regelmäßigen Einnahmen und Ausgaben ist durch Angaben oder eine belegte Ausnahme erfüllt."
    (f.recurringRequirement r p) (verifiedAt f.filing.submitted)]

def ClosingAccount.finding (f : ClosingAccount) (r : ClosingReview)
    (m : ManagementPeriod) : Branch String :=
  report "adult-care-closing-accounts" f.filing.document "complete-final-account-filed" [closingAccountId,fileAccountId]
    "Die Schlussrechnung über den ausstehenden Verwaltungsabschnitt ist beim Betreuungsgericht eingereicht."
    (f.filedInStatutoryForm r m) (verifiedAt f.filing.submitted)

namespace Examples

def ctx : CaseRef := ⟨"XVII 619","Emre Jürgens",240⟩
def court := "Betreuungsgericht Waldtal"
def outgoing := "Lena Studer"
def incoming := "Lars Bähr"
def area : Area := .ordinary "Vermögenssorge"
def care : CareReview := ⟨ctx,court,"Betreuung M831",.yes⟩

def event (name actor recipient subject : String) (when : Tick) : CaseEvent :=
  ⟨ctx.docket,ctx.person,name,actor,recipient,subject,Event.known when,.yes⟩

def appointment (holder reference : String) (issued effective observed : Tick) : Scope.Facts :=
  let c := {ctx with asOf := observed}
  let order : CourtOrder := {
    context := c
    court
    reference
    holder
    issued := event ("E " ++ reference) court "Gerichtsakte" reference issued
    appointsThisHolderInThisCase := .yes
    notice := .ordinary (event ("B " ++ reference) court holder reference effective) }
  ⟨order,[⟨area,.yes,.no⟩],.yes,
    .ordinary ⟨{c with asOf := issued},court,reference,order.issued.eventId,some 57,.yes⟩,.yes⟩

def previous := appointment outgoing "Bestellung V128" 10 15 95
def next := appointment incoming "Bestellung V129" 112 120 182
def revoked : TerminationReview :=
  let ref := "Aufhebung O141"
  let d : JudicialChange :=
    ⟨care.key,OfficeKey.of previous,ref,.endsCare,event "E O141" court "Gerichtsakte" ref 111,
      .immediate .yes .yes .no (.affectedPerson (event "B O141" court ctx.person ref 118)),.yes,.yes⟩
  ⟨care,.documented d .yes,.absentAfterReview⟩
def stopped : ClosingReview := ⟨care,previous,.fullEnd revoked,.yes⟩
def death : RecordedDeath :=
  ⟨care.key,ctx.person,"Standesamt Waldtal",Event.known 118,
    event "Sterbeurkunde T91" "Standesamt Waldtal" "Gerichtsakte" ctx.person 128,.yes⟩
def endedByDeath : TerminationReview := ⟨care,.absentAfterReview,.documented death .yes⟩
def deceased : ClosingReview := {stopped with transition := .fullEnd endedByDeath}
def switched : ClosingReview :=
  ⟨care,previous,.changeOfOffice next (event "Wirksamer Entlassungsbeschluss N8"
    court "Gerichtsakte" previous.order.reference 119) .yes,.yes⟩

def ordinary : CaseFile ReliefAtDeparture := .absentAfterReview
def reliefFile : ReliefAtDeparture :=
  let q : ReliefQuery := ⟨⟨{previous with order := {previous.order with context := {ctx with asOf := 119}}},
    area,"Gesamte Abschlusssorge M831",court,.yes⟩,⟨.accountToCourt,"Verwaltetes Vermögen M831","Rechnungslegung bis Amtsende","gesamtes Amt"⟩⟩
  ⟨switched.key,q,{automatic := some ⟨AdultCareRelief.AppointmentKey.of q.matter,119,.spouse .yes,
    .absentAfterReview⟩,completeInquiry := .yes},.yes⟩
def exempt : CaseFile ReliefAtDeparture := .documented reliefFile .yes

def asset : ManagedItem := .asset "Guthaben G8" .yes
def transfer (r : ClosingReview) (role : RecipientRole) (person : String) (item : ManagedItem) : Transfer :=
  ⟨⟨r.key,person,role,.yes⟩,item,event "Abgabe N31" outgoing person item.reference 138,.yes⟩

def demanded : AccountingDemand :=
  ⟨⟨stopped.key,ctx.person,.formerResident,.yes⟩,
    event "Verlangen I127" ctx.person outgoing previous.order.reference 132,.yes⟩

def filing (r : ClosingReview) (name : String) (t : Tick) : Filing :=
  ⟨r.key,name,event ("Eingang " ++ name) outgoing court name t,.yes⟩
def overview (r : ClosingReview) : EstateOverview :=
  ⟨filing r "Vermögensübersicht B81" 150,.yes,.yes,.yes,.yes,.no⟩
def historicalAccount : PreviousAccount := ⟨"Jahresrechnung J5",82,
  event "Eingang J5" outgoing court "Jahresrechnung J5" 89,.yes⟩
def period : ManagementPeriod := ⟨switched.key,15,.yes,.documented historicalAccount .yes⟩
def account : ClosingAccount := ⟨filing switched "Schlussrechnung C26" 160,82,119,.yes⟩

private def no (g : Guard) : Bool := g.established false
private def opened (g : Guard) : Bool := !g.established && !g.established false

theorem completion_of_handover_depends_on_management_and_the_actual_recipient :
    let toResident := transfer stopped .formerResident ctx.person asset
    let toNamedHeir := transfer deceased .heir "Erbengemeinschaft H12" asset
    let sameItemWrongRecipient := {toResident with delivery := {toResident.delivery with recipient := "Anderer Empfänger"}}
    let correctNew := transfer switched .newGuardian incoming (.document "Kontoauszüge H9" .yes)
    let priorAddress := transfer switched .newGuardian ctx.person asset
    let privateDoc := transfer switched .newGuardian incoming (.document "Privater Brief der Betreuerin" .no)
    (stopped.fullEnd endHandoverId).established ∧ (switched.change changeHandoverId).established ∧
    (toResident.completed stopped).established ∧ no (sameItemWrongRecipient.completed stopped) ∧
    (toNamedHeir.completed deceased).established ∧
    opened ({toNamedHeir with recipient := {toNamedHeir.recipient with entitledForThisTransferAndAccounting := .unknown}}.completed deceased) ∧
    (correctNew.completed switched).established ∧ no (priorAddress.completed switched) ∧
    no (privateDoc.completed switched) := by decide

theorem personal_receipt_and_a_personal_request_are_checked_at_their_time_against_known_death :
    let lateDeath := {death with
      death := Event.known 143
      evidenceFiled := event "Spätere Sterbeurkunde" "Standesamt Waldtal" "Gerichtsakte" ctx.person 150}
    let revokedFirst := {stopped with transition := .fullEnd {revoked with deathOfResident := .documented lateDeath .yes}}
    let atTransfer := {lateDeath with death := Event.known 138}
    let sameTime := {revoked with deathOfResident := .documented atTransfer .yes}
    let deathAtTransfer := {stopped with transition := .fullEnd sameTime}
    no ((transfer deceased .formerResident ctx.person asset).completed deceased) ∧
    no (demanded.owed deceased) ∧
    ((transfer revokedFirst .formerResident ctx.person asset).completed revokedFirst).established ∧
    (demanded.owed revokedFirst).established ∧
    opened ((transfer deathAtTransfer .formerResident ctx.person asset).completed deathAtTransfer) := by decide

theorem entitled_persons_demand_during_full_ending_differs_from_automatic_closing_account :
    (demanded.owed stopped).established ∧
    no ({demanded with recipient := {demanded.recipient with entitledForThisTransferAndAccounting := .no}}.owed stopped) ∧
    opened ({demanded with request := {demanded.request with qualified := .unknown}}.owed stopped) ∧
    no (stopped.ordinaryAccountOwed ordinary) ∧ (switched.ordinaryAccountOwed ordinary).established := by decide

theorem both_assurances_and_actual_court_filing_are_separate_from_recurring_information :
    let good := overview stopped
    let short := {good with coversRecurringIncomeAndExpenses := .no}
    let lacking := {good with assuranceOfCompleteness := .no}
    let toElsewhere := {good with filing := {good.filing with submitted := {good.filing.submitted with recipient := "Nachlassgericht"}}}
    (good.submittedWithAssurances stopped ordinary).established ∧ (good.recurringRequirement stopped ordinary).established ∧
    (short.submittedWithAssurances stopped ordinary).established ∧ no (short.recurringRequirement stopped ordinary) ∧
    ({short with justifiedExceptionToRecurringInformation := .yes}.recurringRequirement stopped ordinary).established ∧
    no (lacking.submittedWithAssurances stopped ordinary) ∧ no (toElsewhere.submittedWithAssurances stopped ordinary) := by decide

theorem final_account_starts_at_last_covered_boundary_and_must_reach_the_correct_court :
    let historyAtNo := {period with lastAccount := .absentAfterReview}
    let lateFiling := {historicalAccount with
      submission := event "Eingang J5" outgoing court historicalAccount.name 124}
    let lateHistory := {period with lastAccount := .documented lateFiling .yes}
    let premature := {account with filing := filing switched account.filing.document 97}
    (account.filedInStatutoryForm switched period).established ∧
    no ({account with startsAfterLastCoveredBoundary := 89}.filedInStatutoryForm switched period) ∧
    no (account.filedInStatutoryForm switched lateHistory) ∧
    opened (account.filedInStatutoryForm switched {period with lastAccount := .unknown}) ∧
    ({account with startsAfterLastCoveredBoundary := 15}.filedInStatutoryForm switched historyAtNo).established ∧
    no (premature.filedInStatutoryForm switched period) := by decide

theorem valid_1859_relief_at_departure_preserves_handover_and_substitutes_overview :
    let noPersonalBasis := {reliefFile with file := {reliefFile.file with automatic := none}}
    let wrongDate := {reliefFile with query := {reliefFile.query with matter := {reliefFile.query.matter with
      office := previous}}}
    (switched.allowOverviewInstead exempt).established ∧ no (switched.ordinaryAccountOwed exempt) ∧
    ((overview switched).submittedWithAssurances switched exempt).established ∧
    switched.handoverOwed.established ∧
    ((transfer switched .newGuardian incoming asset).completed switched).established ∧
    (switched.ordinaryAccountOwed (.documented noPersonalBasis .yes)).established ∧
    opened (switched.ordinaryAccountOwed (.documented wrongDate .yes)) ∧
    opened (switched.ordinaryAccountOwed .unknown) := by decide

private def row (id description : String) (r : ClosingReview) (p : CaseFile ReliefAtDeparture)
    (extra : List (Branch String) := []) : PackageCase :=
  ⟨"VERMOEGENSABSCHLUSS-" ++ id,description,r.findings p ++ extra,some r.care.context.asOf,[],[]⟩

private def release (t : Transfer) (r : ClosingReview) : Branch String :=
  report "adult-care-closing-accounts" t.item.reference "item-handed-over"
    [if r.successor.isSome then changeHandoverId else endHandoverId]
    "Der Vermögensgegenstand oder die Unterlage ist nach dem Ende an den jeweils Berechtigten herausgegeben worden."
    (t.completed r) (verifiedAt t.delivery)

private def request (a : AccountingDemand) : Branch String :=
  report "adult-care-closing-accounts" a.recipient.person "accounting-properly-requested" [requestedAccountId]
    "Auf das nachgewiesene Verlangen des berechtigten Empfängers ist Rechenschaft über diese Verwaltung abzulegen."
    (a.owed stopped) (verifiedAt a.request)

def cases : List PackageCase :=
  let allEntries := overview stopped
  let noRecurring := {allEntries with coversRecurringIncomeAndExpenses := .no}
  let wrongAddress := {allEntries with filing := {allEntries.filing with
    submitted := {allEntries.filing.submitted with recipient := "Nachlassgericht"}}}
  let premature := {account with filing := filing switched account.filing.document 97}
  [
    row "FULL-END-HANDOVER-AND-DEMAND" "Nach der Aufhebung geht das verwaltete Guthaben an die berechtigte ehemals betreute Person. Sie verlangt Rechenschaft." stopped ordinary
      [release (transfer stopped .formerResident ctx.person asset) stopped,request demanded],
    row "UNKNOWN-HEIR" "Nach Ende der Betreuung durch Tod steht die Herausgabepflicht fest. Die Berechtigung des als Erben benannten Empfängers ist offen." deceased ordinary
      [release {transfer deceased .heir "Erbengemeinschaft H12" asset with
        recipient := ⟨deceased.key,"Erbengemeinschaft H12",.heir,.unknown⟩} deceased],
    row "DIRECT-TRANSFER-TO-DECEASED" "Nach dem belegten Tod kann das verwaltete Guthaben nicht mehr an die verstorbene Person selbst herausgegeben werden." deceased ordinary
      [release (transfer deceased .formerResident ctx.person asset) deceased],
    row "REQUESTER-WITHOUT-ENTITLEMENT" "Eine nicht zum Empfang berechtigte Person verlangt Rechenschaft." stopped ordinary
      [request {demanded with recipient := {demanded.recipient with entitledForThisTransferAndAccounting := .no}}],
    row "FULL-OVERVIEW-CORRECT-COURT" "Beide Versicherungen und die regelmäßigen Einnahmen und Ausgaben sind in der beim Betreuungsgericht eingegangenen Übersicht enthalten." stopped ordinary
      (allEntries.findings stopped ordinary),
    row "OVERVIEW-WRONG-COURT" "Die ansonsten vollständige Übersicht wird beim Nachlassgericht eingereicht." stopped ordinary
      (wrongAddress.findings stopped ordinary),
    row "OVERVIEW-ASSURANCE-OMITTED" "Die Vollständigkeit der eingereichten Übersicht wird nicht versichert." stopped ordinary
      ({allEntries with assuranceOfCompleteness := .no}.findings stopped ordinary),
    row "OVERVIEW-RECURRING-OMITTED" "Regelmäßige Einnahmen und Ausgaben fehlen ohne einschlägige Ausnahme." stopped ordinary
      (noRecurring.findings stopped ordinary),
    row "OVERVIEW-RECURRING-EXCEPTION" "Für die ausnahmsweise entbehrlichen Sollangaben gibt es einen belegten Grund." stopped ordinary
      ({noRecurring with justifiedExceptionToRecurringInformation := .yes}.findings stopped ordinary),
    row "CHANGE-OF-GUARDIAN-AND-ACCOUNT" "Die neue Betreuung übernimmt den fortdauernden Vorgang und erhält die im alten Amt erlangten Unterlagen. Das Betreuungsgericht erhält die Schlussrechnung." switched ordinary
      [release (transfer switched .newGuardian incoming (.document "Unterlagen P45" .yes)) switched,
        account.finding switched period],
    row "CHANGE-HANDOVER-WRONG-RECIPIENT" "Die Herausgabe im fortbestehenden Verfahren geht an eine Person ohne Nachfolgebestellung." switched ordinary
      [release (transfer switched .newGuardian ctx.person asset) switched],
    row "OPEN-PRIOR-ACCOUNT" "Ob eine frühere Rechnungslegung beim Gericht vorlag, wurde noch nicht geklärt." switched ordinary
      [account.finding switched {period with lastAccount := .unknown}],
    row "PERIOD-ALREADY-SUBMITTED" "Die Schlussrechnung knüpft an das Ende der früher abgedeckten Periode an. Der spätere Eingangszeitpunkt ist eigens belegt." switched ordinary
      [account.finding switched period],
    row "ACCOUNT-USES-FILING-DATE-AS-START" "Die Schlussrechnung knüpft erst am späteren Eingang der alten Rechnung an. Die dazwischen liegende Zeit bleibt unbehandelt." switched ordinary
      [{account with startsAfterLastCoveredBoundary := 89}.finding switched period],
    row "ACCOUNT-NEVER-SUBMITTED-BEFORE" "Das Gericht hatte noch keine Rechnung erhalten. Die Schlussrechnung erfasst die Verwaltung seit Amtsbeginn." switched ordinary
      [{account with startsAfterLastCoveredBoundary := 15}.finding switched {period with lastAccount := .absentAfterReview}],
    row "ACCOUNT-PREMATURE" "Der Eingang des als Schlussrechnung bezeichneten Dokuments ist lange vor Ende des Amtes erfolgt." switched ordinary
      [premature.finding switched period],
    row "STATUTORY-RELIEF-AT-DEPARTURE" "Die in diesem Umfang bis zum Ausscheiden gesetzlich befreite Ehepartnerin legt die Vermögensübersicht vor. Die Übergabe wird getrennt geprüft." switched exempt
      (release (transfer switched .newGuardian incoming asset) switched :: (overview switched).findings switched exempt),
    row "RELIEF-TIME-OPEN" "Eine frühere Befreiungsakte deckt den Zeitpunkt des tatsächlichen Ausscheidens nicht ab." switched (.documented
      {reliefFile with query := {reliefFile.query with matter := {reliefFile.query.matter with office := previous}}} .yes)
  ]

end Examples

def package : Package := ⟨"adult-care-closing-accounts","Herausgabe und Rechnungsabschluss nach § 1872 BGB",Examples.cases⟩

end GermanLegalLean.BGB.AdultCareClosingAccounts
