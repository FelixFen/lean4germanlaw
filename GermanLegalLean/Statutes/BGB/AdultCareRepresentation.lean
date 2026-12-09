import GermanLegalLean.Statutes.BGB.AdultCareDutiesAndWishes
import GermanLegalLean.Statutes.BGB.RepresentationWithoutAuthority

namespace GermanLegalLean.BGB.AdultCareRepresentation

open AdultCareAppointment (Area CaseEvent CaseRef sameCase)
open AdultCareDutiesAndWishes (Matter)
open KinshipAndParentage (KinshipFacts lineal)

private def mandateId := "bgb.1823.1.representation-within-assigned-area"
private def familyTransactionId := "bgb.1824.1.1.1.transactions-with-spouse-or-direct-relative"
private def securityTransactionId := "bgb.1824.1.1.2.transactions-affecting-enumerated-security"
private def litigationId := "bgb.1824.1.1.3.covered-disputes"
private def preservedSelfDealingId := "bgb.1824.2.1.self-dealing-rule-remains-applicable"

private def fact (source label : String) (value : Evidence) : Guard := .fact label value [source]
private def absent (source label : String) (value : Evidence) : Guard := .deny (fact source label value)
private def gap (source label : String) : Guard := fact source label .unknown

private def named (source label expected actual : String) : Guard :=
  if expected.isEmpty || actual.isEmpty then gap source label else .check label (expected == actual)

private def branch (subject id : String) (sources : List String) (outcome : String) (guard : Guard)
    (eventAt : Option Tick := none) : Branch String :=
  ⟨"adult-care-representation-" ++ id, sources, subject, outcome, guard, if guard.established then eventAt else none⟩

inductive Forum where
  | judicial | extrajudicial | unknown | disputed
  deriving BEq, Repr

def Forum.is (observed : Forum) (expected : Forum) (source : String) : Guard :=
  fact source "Die Handlung ist dem geprüften gerichtlichen oder außergerichtlichen Vertretungsbereich zugeordnet"
    (match observed with | .unknown => .unknown | .disputed => .disputed | f => if f == expected then .yes else .no)

structure Action where
  matter : Matter
  event : CaseEvent := {}
  forum : Forum
  legalActForThisPerson : Evidence := .unknown
  pinnedTextAppliesInThisCase : Evidence := .unknown
  deriving Repr

def Action.generalMandate (f : Action) : Guard := .all [f.matter.covered mandateId,
  fact mandateId "Die ausgewertete BGB-Fassung ist für diesen Fall zeitlich einschlägig" f.pinnedTextAppliesInThisCase]

def Action.scopeAtAct (f : Action) : Guard := .all [f.generalMandate,
  f.matter.carerEvent f.event mandateId "Die konkrete Handlung des bezeichneten Betreuers ist belegt",
  .check "Der Amts- und Aufgabenbereich wurde zum Zeitpunkt genau dieser Handlung geprüft"
    (f.event.event.time == some f.matter.context.asOf),
  fact mandateId "Der Betreuer nimmt die konkrete Handlung für die bezeichnete betreute Person vor"
    f.legalActForThisPerson,
  .any [f.forum.is .judicial mandateId, f.forum.is .extrajudicial mandateId]]

structure EventBinding where
  context : CaseRef
  actEvent : String
  subject : String
  deriving Repr

def EventBinding.matches (f : EventBinding) (action : Action) (source : String) : Guard :=
  if sameCase f.context action.matter.context && f.context.asOf == action.matter.context.asOf &&
    !f.actEvent.isEmpty && f.actEvent == action.event.eventId && f.subject == action.matter.question then .top
  else gap source "Beleg betrifft genau diese Person, Handlung, Angelegenheit und diesen Zeitpunkt"

inductive LinealEvidence where
  | path (relationship : KinshipFacts)
  | doesNotExist (legallyEstablished : Evidence)
  | unknown | disputed
  deriving Repr

structure Parties where
  binding : EventBinding
  representedParty : String
  otherParty : String
  exactPartiesLegallyEstablished : Evidence := .unknown
  deriving Repr

def Parties.identified (f : Parties) (action : Action) (source : String) : Guard := .all [
  f.binding.matches action source,
  named source "Die betreute Person ist genau die Partei auf der vertretenen Seite" action.matter.context.person f.representedParty,
  .check "Der andere Beteiligte ist bestimmt und vom Betreuten verschieden"
    (!f.otherParty.isEmpty && f.otherParty != action.matter.context.person),
  fact source "Andere Partei und vertretene Partei sind in dieser Rechtsfrage abschließend zugeordnet"
    (if f.exactPartiesLegallyEstablished == .no then .unknown else f.exactPartiesLegallyEstablished)]

structure Relationship where
  binding : EventBinding
  carer : String
  otherParty : String
  marriedToCarer : Evidence := .unknown
  straightLine : LinealEvidence := .unknown
  deriving Repr

def Relationship.inStraightLine (f : Relationship) (source : String) : Guard :=
  match f.straightLine with
  | .path ancestry =>
    let attaches := (ancestry.first == f.carer && ancestry.second == f.otherParty) ||
      (ancestry.second == f.carer && ancestry.first == f.otherParty)
    if !attaches then gap source "Abstammungsbefund betrifft genau diese Person und den Betreuer"
    else
      let derived := lineal ancestry
      if derived.established && ancestry.noStraightLine == .yes then
        fact source "Belegter gerader Abstammungsweg widerspricht der behaupteten fehlenden Verwandtschaft" .disputed
      else if ancestry.noStraightLine == .yes then .bottom
      else if ancestry.noStraightLine == .disputed then fact source "Gerade Verwandtschaft ist streitig" .disputed
      else if derived.established false then gap source "Aus dem geprüften Weg ist gerade Verwandtschaft noch nicht festgestellt"
      else derived
  | .doesNotExist verified => match verified with
    | .yes => fact source "Andere Partei ist mit dem Betreuer in gerader Linie verwandt" .no
    | .no | .unknown => gap source "Fehlende Verwandtschaft in gerader Linie ist rechtlich festgestellt"
    | .disputed => fact source "Fehlende Verwandtschaft in gerader Linie ist streitig" .disputed
  | .unknown => gap source "Gerade Verwandtschaft mit dem Betreuer ist geprüft"
  | .disputed => fact source "Verwandtschaft mit dem Betreuer ist streitig" .disputed

def Relationship.qualifies (f : Relationship) (p : Parties) (a : Action) (source : String) : Guard :=
  if f.carer != a.matter.office.order.holder || f.otherParty != p.otherParty then
    gap source "Ehegatte oder gerader Verwandter betrifft genau den bestellten Betreuer und diese andere Partei"
  else .all [p.identified a source, f.binding.matches a source,
    .any [fact source "Andere Partei ist Ehegatte des Betreuers im Zeitpunkt der Handlung" f.marriedToCarer,
      f.inStraightLine source]]

inductive SecurityKind where
  | pledge | mortgage | shipMortgage | surety | other | unknown | disputed
  deriving BEq, Repr

def SecurityKind.enumerated (f : SecurityKind) (source : String) : Guard := fact source
  "Sicherungsrecht ist Pfandrecht, Hypothek, Schiffshypothek oder Bürgschaft"
  (match f with
    | .pledge | .mortgage | .shipMortgage | .surety => .yes
    | .other => .no | .unknown => .unknown | .disputed => .disputed)

inductive Operation where
  | transferClaim | encumberClaim | removeSecurity | reduceSecurity | other | unknown | disputed
  deriving BEq, Repr

def Operation.covered (f : Operation) (source : String) : Guard := fact source
  "Gegenstand ist Übertragung oder Belastung der Forderung oder Aufhebung oder Minderung der Sicherheit"
  (match f with
    | .transferClaim | .encumberClaim | .removeSecurity | .reduceSecurity => .yes
    | .other => .no | .unknown => .unknown | .disputed => .disputed)

inductive OperationMode where
  | ownObject
  | commitment (obligated : String)
  | other | unknown | disputed
  deriving Repr

structure SecuredOperation where
  binding : EventBinding
  claim : String
  creditor : String
  debtor : String
  security : String
  kind : SecurityKind
  operation : Operation
  mode : OperationMode
  exactClaimAndSecurity : Evidence := .unknown
  exactObjectOrObligation : Evidence := .unknown
  deriving Repr

def SecuredOperation.qualifies (f : SecuredOperation) (a : Action) (source : String) : Guard :=
  let c := a.matter.context
  if !(f.binding.matches a source).established then f.binding.matches a source
  else .all [
    (if f.claim.isEmpty || f.security.isEmpty then gap source "Forderung und zugeordnete Sicherheit sind bestimmt" else .top),
    named source "Die gesicherte Forderung steht gerade der betreuten Person zu" c.person f.creditor,
    named source "Schuldner dieser Forderung ist genau der bestellte Betreuer" a.matter.office.order.holder f.debtor,
    f.kind.enumerated source, f.operation.covered source,
    fact source "Die bezeichnete Sicherheit sichert genau diese Forderung" f.exactClaimAndSecurity,
    fact source "Rechtsgeschäft oder Streitgegenstand betrifft gerade diese Operation an derselben Forderung oder Sicherheit" f.exactObjectOrObligation,
    match f.mode with
    | .ownObject => .top
    | .commitment person => named source "Verpflichtet ist bei der konkreten Verpflichtungsvariante gerade der Betreute" c.person person
    | .other => .bottom
    | .unknown => gap source "Unmittelbarer Gegenstand oder Verpflichtungsvariante ist bestimmt"
    | .disputed => fact source "Unmittelbarer Gegenstand oder Verpflichtungsvariante ist streitig" .disputed]

inductive SecuredDossier where
  | reviewed (items : List SecuredOperation) (complete : Evidence)
  | unknown | disputed
  deriving Repr

def SecuredDossier.applicable (f : SecuredDossier) (a : Action) (source : String) : Guard :=
  match f with
  | .reviewed items complete =>
    let found := Guard.any (items.map (·.qualifies a source))
    if found.established || complete == .yes then found
    else if complete == .disputed then fact source "Vollständigkeit der Prüfung einschlägiger Sicherheiten ist streitig" .disputed
    else .any [found, gap source "Forderungen, Sicherheiten und jeweilige Operationen sind für diese Angelegenheit vollständig geprüft"]
  | .unknown => gap source "Erfasste Forderungen und Sicherheiten liegen für den konkreten Gegenstand vor"
  | .disputed => fact source "Forderungen oder Sicherheiten sind streitig" .disputed

structure SelfDealingFacts where
  kind : Option RepresentationWithoutAuthority.SelfDealing.Kind := none
  otherSideRoleLegallyEstablished : Evidence := .unknown
  particularlyPermitted : Evidence := .unknown
  deriving Repr

structure Transaction where
  binding : EventBinding
  civilTransactionEstablished : Evidence := .unknown
  parties : Option Parties := none
  relationship : Option Relationship := none
  exclusivelyPerformance : Evidence := .unknown
  security : SecuredDossier := .unknown
  selfDealing : SelfDealingFacts := {}
  deriving Repr

inductive TransactionDossier where
  | reviewed (transaction : Transaction)
  | explicitlyAbsent (determination : Evidence)
  | unknown | disputed
  deriving Repr

structure Dispute where
  binding : EventBinding
  disputeAtIssueLegallyEstablished : Evidence := .unknown
  parties : Option Parties := none
  relationship : Option Relationship := none
  security : SecuredDossier := .unknown
  deriving Repr

inductive DisputeDossier where
  | reviewed (dispute : Dispute)
  | explicitlyAbsent (determination : Evidence)
  | unknown | disputed
  deriving Repr

structure Review where
  action : Action
  transaction : TransactionDossier := .unknown
  dispute : DisputeDossier := .unknown
  deriving Repr

private def explicitAbsence (checked : Evidence) (source label : String) : Guard :=
  match checked with
  | .yes => .bottom
  | .no | .unknown => gap source label
  | .disputed => fact source label .disputed

def Review.forTransaction (f : Review) (source : String) (guard : Transaction → Guard) : Guard :=
  match f.transaction with
  | .reviewed t =>
    let matching := t.binding.matches f.action source
    if matching.established then .all [fact source "Bezeichnete Handlung betrifft ein Rechtsgeschäft" t.civilTransactionEstablished,
      guard t] else matching
  | .explicitlyAbsent noTransaction => explicitAbsence noTransaction source "Geprüfte Handlung ist rechtlich als außerhalb eines Rechtsgeschäfts einzuordnen"
  | .unknown => gap source "Rechtsgeschäft ist für genau diese Handlung geprüft"
  | .disputed => fact source "Rechtsgeschäftliche Einordnung der Handlung ist streitig" .disputed

def Review.forDispute (f : Review) (source : String) (guard : Dispute → Guard) : Guard :=
  match f.dispute with
  | .reviewed d =>
    let matching := d.binding.matches f.action source
    if matching.established then .all [fact source "Die gerichtliche Vertreterhandlung betrifft genau diesen Rechtsstreit"
        d.disputeAtIssueLegallyEstablished,
      f.action.forum.is .judicial source, guard d] else matching
  | .explicitlyAbsent checked => explicitAbsence checked source "Einbeziehung in einen Rechtsstreit ist rechtlich geprüft"
  | .unknown => gap source "Zuordnung der Handlung zu einem konkreten Rechtsstreit ist geprüft"
  | .disputed => fact source "Zuordnung zu einem Rechtsstreit ist streitig" .disputed

private def relatedParties (a : Action) (p : Option Parties) (r : Option Relationship) (source : String) : Guard :=
  match p, r with
  | some parties, some relationship => relationship.qualifies parties a source
  | _, _ => gap source "Partei und Verwandtschafts- oder Ehebeziehung sind genau dieser Angelegenheit zugeordnet"

def Review.familyTransactionBar (f : Review) : Guard := .all [f.action.scopeAtAct,
  f.forTransaction familyTransactionId fun t => .all [
    relatedParties f.action t.parties t.relationship familyTransactionId,
    absent familyTransactionId "Das genau bezeichnete Rechtsgeschäft besteht ausschließlich in Erfüllung einer Verbindlichkeit"
      t.exclusivelyPerformance]]

def Review.onlyPerformanceException (f : Review) : Guard := .all [f.action.scopeAtAct,
  f.forTransaction familyTransactionId fun t => .all [
    relatedParties f.action t.parties t.relationship familyTransactionId,
    fact familyTransactionId "Rechtsgeschäft besteht nach dem Fallbefund ausschließlich in der Erfüllung einer Verbindlichkeit"
      t.exclusivelyPerformance]]

def Review.securityTransactionBar (f : Review) : Guard := .all [f.action.scopeAtAct,
  f.forTransaction securityTransactionId (·.security.applicable f.action securityTransactionId)]

def Review.familyLitigationBar (f : Review) : Guard := .all [f.action.scopeAtAct,
  f.forDispute litigationId fun d => relatedParties f.action d.parties d.relationship litigationId]

def Review.securityLitigationBar (f : Review) : Guard := .all [f.action.scopeAtAct,
  f.forDispute litigationId (·.security.applicable f.action litigationId)]

def Review.reusesSelfDealing (f : Review) (t : Transaction) (kind : RepresentationWithoutAuthority.SelfDealing.Kind) : Guard :=
  let c := f.action.matter.context
  let inherited : RepresentationWithoutAuthority.SelfDealing.Facts := {
    context := ⟨c.docket, "", f.action.matter.question, c.asOf, f.action.pinnedTextAppliesInThisCase⟩,
    actAt := c.asOf, kind, representsPrincipal := f.action.legalActForThisPerson,
    permission := t.selfDealing.particularlyPermitted, exclusivelyPerformance := t.exclusivelyPerformance }
  ((inherited.findings.find? (·.id == "self-dealing-barred")).map (·.guard)).getD
    (gap preservedSelfDealingId "Die einschlägige Vertretungsprüfung nach § 181 ist zugeordnet")

def Review.selfDealingBar (f : Review) : Guard := .all [f.action.scopeAtAct,
  f.forTransaction preservedSelfDealingId fun t =>
    match t.parties, t.selfDealing.kind with
    | some parties, some kind =>
      let roles := Guard.all [parties.identified f.action preservedSelfDealingId,
        fact preservedSelfDealingId "Eigengeschäft, Doppelvertretung oder ihr Ausschluss ist für die konkrete andere Seite rechtlich geprüft"
          t.selfDealing.otherSideRoleLegallyEstablished]
      if roles.established then
        if (kind == .ownNameOnOtherSide) != (parties.otherParty == f.action.matter.office.order.holder) then
          fact preservedSelfDealingId "Bezeichnete Gegenseite widerspricht der eingeordneten Form des Insichgeschäfts" .disputed
        else f.reusesSelfDealing t kind
      else .any [roles, gap preservedSelfDealingId "Rollen beider Parteien des konkreten Rechtsgeschäfts sind vollständig ermittelt"]
    | _, _ => gap preservedSelfDealingId "Geschäft auf eigener Seite oder in beiderseitiger Vertretung ist rechtlich eingeordnet"]

def Review.exclusions (f : Review) : List Guard := [f.familyTransactionBar, f.securityTransactionBar,
  f.familyLitigationBar, f.securityLitigationBar, f.selfDealingBar]

def Review.noReviewedExclusion (f : Review) : Guard := .all [f.action.scopeAtAct, .deny (.any f.exclusions)]

def Review.findings (f : Review) : List (Branch String) :=
  let subject := f.action.matter.question
  let time := f.action.event.event.time
  [branch subject "general-court-assignment" [mandateId]
     "Die gerichtlich zugeordnete Bestellung vermittelt im geprüften Bereich grundsätzlich Vertretungsmacht."
     f.action.generalMandate f.action.matter.office.effectTime,
   branch subject "judicial-representation-in-assigned-scope" [mandateId]
     "Die bezeichnete gerichtliche Vertreterhandlung fällt in den gerichtlich zugewiesenen Aufgabenbereich."
     (.all [f.action.scopeAtAct, f.action.forum.is .judicial mandateId]) time,
   branch subject "extrajudicial-representation-in-assigned-scope" [mandateId]
     "Die bezeichnete außergerichtliche Vertreterhandlung fällt in den gerichtlich zugewiesenen Aufgabenbereich."
     (.all [f.action.scopeAtAct, f.action.forum.is .extrajudicial mandateId]) time,
   branch subject "family-transaction-excluded" [familyTransactionId]
     "Für dieses Rechtsgeschäft zwischen der betreuten Person und dem Ehegatten oder geraden Verwandten des Betreuers greift der Vertretungsausschluss."
     f.familyTransactionBar time,
   branch subject "family-transaction-only-performance-exception" [familyTransactionId]
     "Für die ausschließliche Erfüllung einer Verbindlichkeit greift die Ausnahme des § 1824 Absatz 1 Nummer 1."
     f.onlyPerformanceException time,
   branch subject "secured-claim-transaction-excluded" [securityTransactionId]
     "Für das Rechtsgeschäft über die konkret zugeordnete gesicherte Forderung der betreuten Person gegen den Betreuer greift der Vertretungsausschluss."
     f.securityTransactionBar time,
   branch subject "litigation-with-family-party-excluded" [litigationId]
     "Die gerichtliche Vertretung ist im betreffenden Rechtsstreit zwischen den in § 1824 Absatz 1 Nummer 1 bezeichneten Personen ausgeschlossen."
     f.familyLitigationBar time,
   branch subject "litigation-over-secured-claim-excluded" [litigationId]
     "Die gerichtliche Vertretung ist im Rechtsstreit über die konkret zugeordnete Angelegenheit nach § 1824 Absatz 1 Nummer 2 ausgeschlossen."
     f.securityLitigationBar time,
   branch subject "independent-self-dealing-exclusion" [preservedSelfDealingId]
     "Im konkreten Rechtsgeschäft greift das nach § 1824 Absatz 2 unberührt bleibende Hindernis nach § 181."
     f.selfDealingBar time,
   branch subject "representation-power-in-reviewed-scope" [mandateId, familyTransactionId,
       securityTransactionId, litigationId, preservedSelfDealingId]
     "Die Vertretungsmacht ist im nach §§ 1823, 1824 und 181 geprüften Umfang gedeckt."
     f.noReviewedExclusion time]

namespace Examples
open AdultCareAppointment
open AdultCareDutiesAndWishes (Activity)
open KinshipAndParentage (Event)

private def ctx : CaseRef := ⟨"Verfahren A39", "Sora", 92⟩
private def court := "Betreuungsgericht T"
private def carer := "Ruth"
private def area : Area := .ordinary "Vermögensangelegenheit V8"
private def question := "Vorgang G71 im bezeichneten Aufgabenbereich"
private def eventAt (id actor recipient subject : String) (t : Tick) : CaseEvent :=
  ⟨ctx.docket, ctx.person, id, actor, recipient, subject, Event.known t, .yes⟩
private def appointment : CourtOrder := {
  context := ctx, court, reference := "Bestellung B21", holder := carer,
  issued := eventAt "ERLASS B21" court "Akte" "Bestellung B21" 42, appointsThisHolderInThisCase := .yes,
  notice := .ordinary (eventAt "BEKANNTGABE B21" court carer "Bestellung B21" 50) }
private def office : Scope.Facts := {
  order := appointment, assignments := [⟨area, .yes, .no⟩], completeAssignmentList := .yes,
  effectBasis := .ordinary ⟨{ ctx with asOf := 42 }, court, appointment.reference, appointment.issued.eventId, some 52, .yes⟩,
  stillOperativeInThisCase := .yes }
private def matter : Matter := ⟨office, area, question, "", .yes⟩
private def act : Action := ⟨matter, eventAt "ERKLÄRUNG E32" carer "Gegenseite" question ctx.asOf,
  .extrajudicial, .yes, .yes⟩
private def binding : EventBinding := ⟨ctx, act.event.eventId, question⟩
private def parties (other : String) : Parties := ⟨binding, ctx.person, other, .yes⟩
private def unrelated (other : String) : Relationship := ⟨binding, carer, other, .no, .doesNotExist .yes⟩

private def normalDeal : Transaction := {
  binding, civilTransactionEstablished := .yes, parties := some (parties "Cima"),
  relationship := some (unrelated "Cima"), exclusivelyPerformance := .no, security := .reviewed [] .yes,
  selfDealing := ⟨some .neither, .yes, .unknown⟩ }
private def ordinary : Review := ⟨act, .reviewed normalDeal, .explicitlyAbsent .yes⟩
private def unnecessaryRepresentation : Activity := {
  matter, requiredToHandleLegally := .yes, caseAllowsSelfHandlingWithSupport := .yes,
  exerciseOfRepresentationNeeded := .no, counterpart := act.event.recipient, actualRepresentation := act.event }
private def spouse : Transaction := { normalDeal with
  parties := some (parties "Dani"), relationship := some { unrelated "Dani" with marriedToCarer := .yes } }
private def spouseDeal : Review := { ordinary with transaction := .reviewed spouse }
private def wrongFamilyRelation : Relationship := { unrelated "Dani" with
  carer := ctx.person, marriedToCarer := .yes }
private def relationshipToWrongSubject : Review := { spouseDeal with
  transaction := .reviewed { spouse with relationship := some wrongFamilyRelation } }
private def performance : Transaction := { spouse with exclusivelyPerformance := .yes }
private def performanceDeal : Review := { ordinary with transaction := .reviewed performance }
private def relationToAncestor : KinshipFacts := {
  first := carer, second := "Noa", straightPath := ⟨carer, [⟨"Noa", .yes⟩]⟩ }
private def linealDeal : Review := { ordinary with transaction := .reviewed { normalDeal with
  parties := some (parties "Noa"), relationship := some { unrelated "Noa" with straightLine := .path relationToAncestor } } }

private def security : SecuredOperation := {
  binding, claim := "Forderung F7", creditor := ctx.person, debtor := carer, security := "Sicherungsrecht Q7",
  kind := .mortgage, operation := .transferClaim, mode := .ownObject,
  exactClaimAndSecurity := .yes, exactObjectOrObligation := .yes }
private def securedDeal (s : SecuredOperation) : Review := { ordinary with
  transaction := .reviewed { normalDeal with security := .reviewed [s] .yes } }
private def fourSecuredOperations : List SecuredOperation := [
  { security with kind := .pledge, operation := .transferClaim },
  { security with kind := .mortgage, operation := .encumberClaim },
  { security with kind := .shipMortgage, operation := .removeSecurity },
  { security with kind := .surety, operation := .reduceSecurity, mode := .commitment ctx.person }]
private def noOtherShield : Review := { ordinary with transaction := .reviewed { performance with security := .reviewed [security] .yes } }

private def withCourt : Action := { act with forum := .judicial }
private def jointPartiesInCourt : Dispute := {
  binding, disputeAtIssueLegallyEstablished := .yes, parties := spouse.parties, relationship := spouse.relationship,
  security := .reviewed [] .yes }
private def familyInCourt : Review := ⟨withCourt, .reviewed performance, .reviewed jointPartiesInCourt⟩
private def securityInCourt : Review := ⟨withCourt, .explicitlyAbsent .yes, .reviewed {
  binding, disputeAtIssueLegallyEstablished := .yes, security := .reviewed [security] .yes }⟩
private def ordinaryInCourt : Review := ⟨withCourt, .explicitlyAbsent .yes, .reviewed {
  binding, disputeAtIssueLegallyEstablished := .yes, parties := some (parties "Cima"),
  relationship := some (unrelated "Cima"), security := .reviewed [] .yes }⟩

private def own : Transaction := { normalDeal with
  parties := some (parties carer), relationship := some (unrelated carer),
  selfDealing := ⟨some .ownNameOnOtherSide, .yes, .no⟩ }
private def ownDeal : Review := { ordinary with transaction := .reviewed own }
private def ownAuthorized : Review := { ordinary with transaction := .reviewed { own with
  selfDealing := { own.selfDealing with particularlyPermitted := .yes } } }
private def doubleRoleSpouse : Review := { ordinary with transaction := .reviewed { spouse with
  selfDealing := ⟨some .representsThirdOnOtherSide, .yes, .yes⟩ } }

private def yes (g : Guard) : Prop := g.established true = true
private def no (g : Guard) : Prop := g.established false = true
private def openBy (g : Guard) : Prop := g.established true = false ∧ g.established false = false
private instance (g : Guard) : Decidable (yes g) := inferInstanceAs (Decidable (g.established true = true))
private instance (g : Guard) : Decidable (no g) := inferInstanceAs (Decidable (g.established false = true))
private instance (g : Guard) : Decidable (openBy g) := inferInstanceAs (Decidable (g.established true = false ∧ g.established false = false))

theorem assigned_scope_and_internal_necessity_produce_different_findings :
  yes ordinary.action.generalMandate ∧ yes ordinary.noReviewedExclusion ∧ yes unnecessaryRepresentation.unnecessaryUse ∧
  no unnecessaryRepresentation.useInternallyJustified ∧ yes ordinaryInCourt.noReviewedExclusion ∧
  no ({ ordinary with action := { act with event := { act.event with actor := "Andere Person" } } } : Review).noReviewedExclusion ∧
  no ({ ordinary with action := { act with matter := { matter with area := .ordinary "Unzugewiesener Bereich" } } } : Review).action.scopeAtAct ∧
  no ({ ordinary with action := { act with event := eventAt act.event.eventId carer "Gegenseite" question 88 } } : Review).action.scopeAtAct ∧
  openBy ({ ordinary with action := { act with forum := .unknown } } : Review).noReviewedExclusion := by decide

theorem family_transaction_uses_specific_parties_and_performance_exception :
  yes spouseDeal.familyTransactionBar ∧ no spouseDeal.noReviewedExclusion ∧
  yes linealDeal.familyTransactionBar ∧ yes performanceDeal.onlyPerformanceException ∧
  no performanceDeal.familyTransactionBar ∧ yes performanceDeal.noReviewedExclusion ∧
  openBy relationshipToWrongSubject.familyTransactionBar ∧
  openBy ({ spouseDeal with transaction := .reviewed { spouse with exclusivelyPerformance := .unknown } } : Review).familyTransactionBar ∧
  yes noOtherShield.securityTransactionBar ∧ no noOtherShield.familyTransactionBar := by decide

theorem security_catalogue_direction_and_commitment_are_checked_per_claim :
  (fourSecuredOperations.all (fun s => (securedDeal s).securityTransactionBar.established)) = true ∧
  no (securedDeal { security with kind := .other }).securityTransactionBar ∧
  no (securedDeal { security with debtor := ctx.person, creditor := carer }).securityTransactionBar ∧
  no (securedDeal { security with mode := .commitment "Dritte Person" }).securityTransactionBar ∧
  no (securedDeal { security with operation := .other }).securityTransactionBar ∧
  openBy (securedDeal { security with binding := { binding with actEvent := "Fremde Handlung" } }).securityTransactionBar ∧
  openBy ({ ordinary with transaction := .reviewed { normalDeal with security := .reviewed [] .no } } : Review).noReviewedExclusion := by decide

theorem related_litigation_does_not_inherit_the_performance_exception :
  yes familyInCourt.familyLitigationBar ∧ yes familyInCourt.onlyPerformanceException ∧ no familyInCourt.familyTransactionBar ∧
  no familyInCourt.noReviewedExclusion ∧ yes securityInCourt.securityLitigationBar ∧
  no securityInCourt.noReviewedExclusion ∧
  openBy ({ familyInCourt with dispute := .reviewed { jointPartiesInCourt with binding := { binding with actEvent := "Andere Klage" } } } : Review).familyLitigationBar := by decide

theorem preserved_self_dealing_rule_does_not_remove_care_specific_bar :
  yes ownDeal.selfDealingBar ∧ no ownDeal.noReviewedExclusion ∧ no ownAuthorized.selfDealingBar ∧
  yes ownAuthorized.noReviewedExclusion ∧ no doubleRoleSpouse.selfDealingBar ∧
  yes doubleRoleSpouse.familyTransactionBar ∧ no doubleRoleSpouse.noReviewedExclusion ∧
  openBy ({ ownDeal with transaction := .reviewed { own with
      selfDealing := { own.selfDealing with particularlyPermitted := .unknown } } } : Review).selfDealingBar ∧
  openBy ({ ownDeal with transaction := .reviewed { own with
      selfDealing := { own.selfDealing with kind := some .neither } } } : Review).selfDealingBar := by decide

private def caseRow (id description : String) (findings : List (Branch String))
    (issues : List String := []) : PackageCase :=
  ⟨"BETREUERVERTRETUNG-" ++ id, description, findings, some ctx.asOf, [], issues⟩

def cases : List PackageCase := [
  caseRow "EXTRAJUDICIAL-MANDATE-IN-SCOPE" "Der Betreuer nimmt die Angelegenheit außerhalb eines Gerichts wahr. Die geprüften Einschränkungen sind ausgeschlossen."
    ordinary.findings,
  caseRow "JUDICIAL-MANDATE-IN-SCOPE" "Der Betreuer handelt im gerichtlich zugeordneten Bereich in einem Rechtsstreit ohne die untersuchten Ausschlüsse."
    ordinaryInCourt.findings,
  caseRow "NOT-NECESSARY-INTERNALLY-BUT-IN-FORMAL-SCOPE" "Der Gebrauch der Vertretungsmacht war für die geprüfte Handlung nicht erforderlich. Dieser Innenbefund und die formal geprüfte Vertretungsmacht stehen nebeneinander."
    (unnecessaryRepresentation.findings ++ ordinary.findings),
  caseRow "UNASSIGNED-AREA" "Für die Angelegenheit ist im vollständigen Beschluss ein anderer Aufgabenbereich ausgewiesen."
    ({ ordinary with action := { act with matter := { matter with area := .ordinary "Anderer Bereich" } } } : Review).findings,
  caseRow "WRONG-OFFICE-TIME" "Die Vertreterhandlung ist t88 erfolgt. Der zugeordnete Amtsnachweis betrifft t92."
    ({ ordinary with action := { act with event := eventAt act.event.eventId carer "Gegenseite" question 88 } } : Review).findings,
  caseRow "SPOUSE-OF-CARE-CARER-BAR" "Der Ehegatte des Betreuers ist Partei auf der Gegenseite und die bloße Erfüllung einer Verbindlichkeit ist ausgeschlossen."
    spouseDeal.findings,
  caseRow "DIRECT-ANCESTOR-OF-CARE-CARER-BAR" "Ein direkt nachgewiesener rechtlicher Elternteil des Betreuers ist andere Partei."
    linealDeal.findings,
  caseRow "FAMILY-RELATION-TO-OTHER-PERSON-OPEN" "Der Nachweis bezieht sich auf die betreute Person. Die rechtliche Beziehung zum Betreuer bleibt offen."
    relationshipToWrongSubject.findings,
  caseRow "ONLY-PERFORMANCE-FAMILY-EXCEPTION" "Die genau bezeichnete Erklärung des Betreuers erfüllt ausschließlich eine bestehende Verbindlichkeit."
    performanceDeal.findings,
  caseRow "ONLY-PERFORMANCE-DOES-NOT-REMOVE-SECURITY-BAR" "Die Erfüllungsausnahme für das Geschäft mit dem Ehegatten greift. Dieselbe Handlung betrifft außerdem die erfasste gesicherte Forderung gegen den Betreuer."
    noOtherShield.findings,
  caseRow "FAMILY-PERFORMANCE-OPEN" "Die Beziehung auf der Gegenseite ist belegt. Ob das Geschäft ausschließlich erfüllt, ist offen."
    ({ spouseDeal with transaction := .reviewed { spouse with exclusivelyPerformance := .unknown } } : Review).findings,
  caseRow "PLEDGE-COVERED-TRANSFER" "Übertragung der konkret durch Pfandrecht gesicherten Forderung des Betreuten gegen den Betreuer."
    (securedDeal { security with kind := .pledge, operation := .transferClaim }).findings,
  caseRow "MORTGAGE-COVERED-ENCUMBRANCE" "Belastung der rechtlich zugeordneten hypothekarisch gesicherten Forderung."
    (securedDeal { security with kind := .mortgage, operation := .encumberClaim }).findings,
  caseRow "SHIP-MORTGAGE-COVERED-REMOVAL" "Das Geschäft betrifft die Aufhebung der rechtlich zugeordneten Schiffshypothek."
    (securedDeal { security with kind := .shipMortgage, operation := .removeSecurity }).findings,
  caseRow "SURETY-COVERED-UNDERTAKING-TO-REDUCE" "Der Betreute soll sich konkret zur Minderung der die Forderung sichernden Bürgschaft verpflichten."
    (securedDeal { security with kind := .surety, operation := .reduceSecurity, mode := .commitment ctx.person }).findings,
  caseRow "OTHER-SECURITY-OUTSIDE-LIST" "Die eingeordnete andere Sicherungsart ist nicht im gesetzlichen Viererkatalog enthalten."
    (securedDeal { security with kind := .other }).findings,
  caseRow "DEBT-DIRECTION-REVERSED" "Die Forderung steht dem Betreuer gegen die betreute Person zu. Ihr Gläubiger und Schuldner sind belegt."
    (securedDeal { security with debtor := ctx.person, creditor := carer }).findings,
  caseRow "FOREIGN-CLAIM-ACT-BINDING" "Der vorgelegte Sicherungsbefund betrifft ein anderes Handlungsereignis."
    (securedDeal { security with binding := { binding with actEvent := "Fremde Handlung" } }).findings,
  caseRow "LITIGATION-PARTY-NOT-EXEMPT-BY-PERFORMANCE" "Der gerichtliche Vorgang betrifft zugleich eine ausschließliche Erfüllungshandlung und den Rechtsstreit mit dem Ehegatten des Betreuers."
    familyInCourt.findings,
  caseRow "LITIGATION-OVER-ENUMERATED-SECURITY" "Der Streit betrifft die genau bezeichnete gesicherte Forderung des Betreuten gegen den Betreuer, auch wenn zu weiteren Parteibeziehungen noch Angaben fehlen."
    securityInCourt.findings,
  caseRow "OWN-NAME-SELF-DEALING-REMAINS-BARRED" "Der Betreuer handelt auf der anderen Seite im eigenen Namen. Eine besondere Gestattung und die bloße Erfüllung sind ausgeschlossen."
    ownDeal.findings,
  caseRow "VALID-SELF-DEALING-PERMISSION" "Das Eigengeschäft ist nach dem konkreten Befund besonders gestattet. Andere geprüfte Ausschlüsse sind ausgeschlossen."
    ownAuthorized.findings,
  caseRow "DOUBLE-REPRESENTATION-PERMISSION-DOES-NOT-CURE-FAMILY-BAR" "Für die Doppelvertretung liegt eine besonders festgestellte Gestattung vor. Die andere Partei ist zugleich Ehegatte des Betreuers."
    doubleRoleSpouse.findings,
  caseRow "SELF-DEALING-ROLE-DOES-NOT-MATCH-PARTIES" "Die dokumentierte Gegenseite ist der Betreuer selbst. Das Geschäft wird zugleich als ohne Eigengeschäft oder Doppelvertretung eingeordnet."
    ({ ownDeal with transaction := .reviewed { own with selfDealing := { own.selfDealing with kind := some .neither } } } : Review).findings
    ["Gegenseite und Art der Vertretung können für dieselbe Handlung so nicht gleichzeitig zutreffen."]]

end Examples

def package : Package := ⟨"adult-care-representation", "Vertretungsbefugnis und Vertretungsausschlüsse nach §§ 1823–1824 BGB", Examples.cases⟩

end GermanLegalLean.BGB.AdultCareRepresentation
