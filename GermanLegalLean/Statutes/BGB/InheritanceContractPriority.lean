import GermanLegalLean.Statutes.BGB.InheritanceContractChallenge

namespace GermanLegalLean.BGB.InheritanceContractPriority

open InheritanceContractChallenge (strictlyAfter)
open InheritanceContractDispositions (ReviewedContract)
open TestamentaryDesignations (Will)
open PerformanceBreach (Occurrence)

abbrev priorSource := "bgb.2289.1.1.earlier-will-set-aside-to-extent-of-impairment-of-contractual-beneficiary"
abbrev laterSource := "bgb.2289.1.2.later-death-disposition-ineffective-to-the-same-extent"
abbrev reservationSource := "bgb.2289.1.2.section-2297-reserved"
abbrev descendantSource := "bgb.2289.2.1.later-permitted-protective-conditions-for-compulsory-share-descendant"

private def fact (source label : String) (e : Evidence) : Guard := .fact label e [source]
private def gap (source label : String) : Guard := fact source label .unknown
private def emit (id subject outcome source : String) (guard : Guard) (t : Option Tick := none) : Branch String :=
  ⟨id,[source],subject,outcome,guard,if guard.established then t else none⟩

structure ContractualRight where
  contract : ReviewedContract
  disposition : InheritanceContractDispositions.Disposition
  beneficiary : String
  estate : String
  extent : String
  specificallyProtectedInThisExtent : Evidence := .unknown
  deriving Repr

def ContractualRight.bound (r : ContractualRight) (source : String) : Guard := .all [
  r.disposition.contractual r.contract source,
  .check "Bedachter, Nachlass und rechtlich zu prüfender Ausschnitt sind bezeichnet"
    (!r.beneficiary.isEmpty && !r.estate.isEmpty && !r.extent.isEmpty && r.beneficiary != r.disposition.declarant),
  fact source "Der Vertragsbedachte ist in diesem Umfang für diese konkrete Klausel geschützt"
    r.specificallyProtectedInThisExtent]

inductive Origin where
  | testament (personalTestamentaryExecution : Evidence)
  | otherDispositionOnDeath (legallySufficientAndNotALifetimeTransaction : Evidence)
  | lifetimeTransaction | unknown | disputed
  deriving Repr

structure OtherDisposition where
  will : Will
  clause : String
  eventId : String
  origin : Origin
  estate : String
  extentToCompare : String
  supportsAnotherEqualAndExclusiveHeirInThisExtent : Option String := none
  legallySufficientApartFromContractualPriority : Evidence := .unknown
  deriving Repr

def OtherDisposition.originApplies (d : OtherDisposition) (requiresTestament : Bool) (source : String) : Guard :=
  match d.origin with
  | .testament e => fact source "Die bezeichnete Erklärung ist als persönlich errichtete letztwillige Verfügung eingeordnet" e
  | .otherDispositionOnDeath e => if requiresTestament then .bottom else
      fact source "Die bezeichnete Erklärung ist rechtlich als andere Verfügung von Todes wegen eingeordnet" e
  | .lifetimeTransaction => .bottom
  | .unknown => gap source "Rechtsnatur und Erklärungstyp der bezeichneten Verfügung sind festgestellt"
  | .disputed => fact source "Einordnung der konkreten Verfügung ist streitig" .disputed

def OtherDisposition.sameCase (d : OtherDisposition) (r : ContractualRight) (source : String) : Guard :=
  let c := r.contract.document
  .all [r.bound source,d.will.guard [source],
    .check "Urkunde der Verfügung stammt vom selben Erblasser für denselben Nachlass und den konkret verglichenen Umfang"
      (d.will.review.caseId == c.caseId && d.will.review.asOf == c.asOf && d.will.id != c.id &&
        d.will.testator == r.disposition.declarant && d.estate == r.estate && d.extentToCompare == r.extent &&
        !d.clause.isEmpty && !d.eventId.isEmpty),
    if d.eventId == c.concluded.name && d.will.executed.time.isSome && c.concluded.established == .yes then
      fact source "Der beurkundete Vertragsschluss und die gesonderte Verfügung verwenden dieselbe Ereigniskennung" .disputed
    else .top,
    fact source "Die andere Verfügung ist für den verglichenen Ausschnitt abgesehen von der Bindungsfrage rechtlich geprüft"
      d.legallySufficientApartFromContractualPriority]

inductive Impairment where
  | exclusiveHeirInSamePosition (contractRequiresTheSameExclusiveHeirPosition : Evidence)
  | legallyAssessed (thisSpecificExtentIsImpaired : Evidence)
  | unknown | disputed
  deriving Repr

structure Comparison where
  right : ContractualRight
  other : OtherDisposition
  impairment : Impairment
  deriving Repr

def Comparison.subject (p : Comparison) : String :=
  p.right.contract.document.id ++ " · " ++ p.right.disposition.clause ++ " · " ++ p.other.will.id ++ " · " ++
  p.other.clause ++ " · " ++ p.right.extent

def Comparison.legallyImpairs (p : Comparison) (source : String) : Guard :=
  match p.impairment with
  | .exclusiveHeirInSamePosition e => .all [
      (match p.right.disposition.kind with
        | .heirAppointment => .top
        | .unknown => gap source "Der geschützte Ausschnitt ist als ausgeschlossene konkurrierende Erbposition eingeordnet"
        | .disputed => fact source "Erbposition des Vertragsbedachten ist streitig" .disputed
        | _ => .bottom),
      fact source "In diesem Umfang kann nur dieselbe konkrete Erbposition allein besetzt werden" e,
      match p.other.supportsAnotherEqualAndExclusiveHeirInThisExtent with
      | some person => .check "Beide wirksamen Anordnungen würden im selben Umfang verschiedene Alleinberechtigte einsetzen"
          (!person.isEmpty && person != p.right.beneficiary)
      | none => gap source "Weitere ausschließlich zugewiesene Person ist diesem Ausschnitt zugeordnet"]
  | .legallyAssessed e => fact source "Die andere Verfügung beeinträchtigt gerade dieses vertraglich geschützte Recht im geprüften Umfang" e
  | .unknown => gap source "Beeinträchtigung genau dieses geschützten Rechts ist eingeordnet"
  | .disputed => fact source "Beeinträchtigung des bezeichneten geschützten Rechts ist streitig" .disputed

def Comparison.hasEarlierWill (p : Comparison) : Guard := .all [p.other.sameCase p.right priorSource,
  p.other.originApplies true priorSource,p.legallyImpairs priorSource,
  match p.other.will.executed.time with
  | some t => strictlyAfter p.right.contract.document.concluded.atTime t priorSource
  | none => gap priorSource "Frühere Errichtung ist zeitlich zum Vertragsschluss festgestellt"]

def Comparison.laterActBound (p : Comparison) (source : String) : Guard := .all [p.other.sameCase p.right source,
  p.other.originApplies false source,
  match p.other.will.executed.time with
  | some t => strictlyAfter t p.right.contract.document.concluded.atTime source
  | none => gap source "Spätere Errichtung ist zeitlich zum Vertragsschluss festgestellt"]

def Comparison.laterCandidate (p : Comparison) : Guard := .all [p.laterActBound laterSource,p.legallyImpairs laterSource]

structure ReservedWithdrawal where
  contract : String
  protectedClause : String
  laterDeed : String
  laterClause : String
  acted : String
  officialRightAssessment : String
  otherParty : String
  actualDeath : Occurrence
  legallySupportsTheSpecificWithdrawalUnder2297 : Evidence := .unknown
  extent : String
  executedAt : Tick
  caseId : String
  deriving Repr

def ReservedWithdrawal.applies (r : ReservedWithdrawal) (p : Comparison) : Guard :=
  let c := p.right.contract.document
  if !(r.contract == c.id && r.protectedClause == p.right.disposition.clause && r.laterDeed == p.other.will.id &&
      r.laterClause == p.other.clause && r.acted == p.other.eventId && !r.officialRightAssessment.isEmpty &&
      r.otherParty == (p.right.contract.party p.right.disposition.author.other).person && !r.actualDeath.name.isEmpty &&
      r.extent == p.right.extent && some r.executedAt == p.other.will.executed.time && r.caseId == c.caseId) then
    gap reservationSource "Rücktrittsrecht, konkrete Aufhebung und Tod der anderen Vertragsseite sind diesem Vertrag und Testament zugeordnet"
  else .all [p.laterActBound reservationSource,p.other.originApplies true reservationSource,
    r.actualDeath.observed c.asOf "Der andere Vertragschließende ist tatsächlich gestorben" [reservationSource],
    if r.actualDeath.established == .yes && (r.actualDeath.name == c.concluded.name || r.actualDeath.name == r.acted) then
      fact reservationSource "Todesfall und rechtsgeschäftlicher Vorgang sind unter derselben Ereigniskennung registriert" .disputed
    else .top,
    strictlyAfter r.actualDeath.atTime c.concluded.atTime reservationSource,
    (match p.other.will.executed.time with
     | some t => strictlyAfter t r.actualDeath.atTime reservationSource
     | none => gap reservationSource "Zeit des ordnungsgemäß errichteten Aufhebungstestaments ist zugeordnet"),
    fact reservationSource "Für genau diese Aufhebung sind das fortbestehende Rücktrittsrecht und die weiteren Voraussetzungen des § 2297 fachlich festgestellt"
      r.legallySupportsTheSpecificWithdrawalUnder2297]

inductive Risk where
  | spendthrift (legallySubstantialRiskAtExecution : Evidence)
  | overIndebted (legallySubstantialRiskAtExecution : Evidence)
  | other | unknown | disputed
  deriving Repr

inductive ProtectiveContent where
  | statutorySuccessorHeirs (byLegalShares : Evidence)
  | statutorySubsequentLegatees (byLegalShares : Evidence)
  | lifetimeAdministration (executor : String) (annualNetYieldToDescendant : Evidence)
  | other | unknown | disputed
  deriving Repr

structure ProtectiveScope where
  caseId : String
  will : String
  act : String
  executedAt : Tick
  extent : String
  deriving BEq, Repr

def ProtectiveScope.matches (s : ProtectiveScope) (p : Comparison) : Bool :=
  s.caseId == p.right.contract.document.caseId && s.will == p.other.will.id && s.act == p.other.eventId &&
    some s.executedAt == p.other.will.executed.time && s.extent == p.right.extent

structure ProtectiveOrder where
  contract : String
  protectedClause : String
  order : String
  descendant : String
  mandatoryShareDescendantOfThisTestator : Evidence := .unknown
  risk : Risk
  content : ProtectiveContent
  reasonGivenAndEstablishedUnder2336 : Evidence := .unknown
  extentAndAct : ProtectiveScope
  deriving Repr

def ProtectiveOrder.initiallyPermitted (o : ProtectiveOrder) (p : Comparison) : Guard :=
  if !(o.contract == p.right.contract.document.id && o.protectedClause == p.right.disposition.clause &&
      o.order == p.other.clause && o.descendant == p.right.beneficiary && o.extentAndAct.matches p) then
    gap descendantSource "Schutzanordnung und pflichtteilsberechtigter Abkömmling sind diesem Vertrag, der Klausel und dem späteren Testament zugeordnet"
  else .all [p.laterActBound descendantSource,p.other.originApplies true descendantSource,
  fact descendantSource "Die konkret bedachte Person ist pflichtteilsberechtigter Abkömmling des Erblassers" o.mandatoryShareDescendantOfThisTestator,
  (match o.risk with
   | .spendthrift e | .overIndebted e => fact descendantSource "Überschuldung oder Verschwendung gefährdet den Erwerb im gesetzlich erheblichen Maß" e
   | .other => .bottom
   | .unknown => gap descendantSource "Gesetzlicher erheblicher Gefährdungsgrund bei Errichtung ist eingeordnet"
   | .disputed => fact descendantSource "Der konkrete Gefährdungsgrund ist streitig" .disputed),
  (match o.content with
   | .statutorySuccessorHeirs e | .statutorySubsequentLegatees e =>
      fact descendantSource "Einsatz der gesetzlichen Erben des Abkömmlings nach dem Verhältnis ihrer gesetzlichen Quoten ist belegt" e
   | .lifetimeAdministration executor payout => .all [
       .check "Konkrete Testamentsvollstreckung auf Lebenszeit ist bezeichnet" !executor.isEmpty,
       fact descendantSource "Die bezeichnete Anordnung wahrt den Anspruch auf den jährlichen Reinertrag" payout]
   | .other => .bottom
   | .unknown => gap descendantSource "Inhalt der konkreten Beschränkung nach § 2338 ist eingeordnet"
   | .disputed => fact descendantSource "Inhalt der konkreten Beschränkung ist streitig" .disputed),
  fact descendantSource "Der konkret bezeichnete Grund und die sonstigen Voraussetzungen nach §§ 2336 und 2338 sind geprüft"
    o.reasonGivenAndEstablishedUnder2336]

inductive StateAtOpening where
  | enduringChangeInSpending (hasPermanentlyChanged : Evidence)
  | overIndebtedness (stillExists : Evidence)
  | unknown | disputed
  deriving Repr

structure EffectAtOpening where
  order : String
  descendant : String
  testator : String
  death : Occurrence
  state : StateAtOpening
  extentAndAct : ProtectiveScope
  deriving Repr

def ProtectiveOrder.stillOperates (o : ProtectiveOrder) (p : Comparison) (e : EffectAtOpening) : Guard := .all [
  o.initiallyPermitted p,
  .check "Fortbestehen des beurteilten Grundes betrifft dieselbe Anordnung, denselben Abkömmling und den Tod des Erblassers"
    (e.order == o.order && e.descendant == o.descendant && e.testator == p.right.disposition.declarant && e.extentAndAct == o.extentAndAct &&
      !e.death.name.isEmpty && e.death.name != p.other.eventId && e.death.name != p.right.contract.document.concluded.name),
  e.death.observed p.right.contract.document.asOf "Erbfall für die konkrete Schutzanordnung ist erfolgt" [descendantSource],
  (match p.other.will.executed.time with
   | some t => strictlyAfter e.death.atTime t descendantSource
   | none => gap descendantSource "Die spätere Anordnung ist vor Eintritt des Erbfalls errichtet"),
  match o.risk,e.state with
  | .spendthrift _,.enduringChangeInSpending e => .deny (fact descendantSource
      "Der Abkömmling hatte sich bis zum Erbfall dauerhaft von der Verschwendung abgewendet" e)
  | .overIndebted _,.overIndebtedness e => fact descendantSource "Die konkrete Überschuldung bestand beim Erbfall noch" e
  | _,.disputed => fact descendantSource "Der Fortbestand des konkreten Schutzgrundes beim Erbfall ist streitig" .disputed
  | _,_ => gap descendantSource "Für diesen konkreten Gefährdungsgrund ist der Zustand beim Erbfall festgestellt"]

inductive ExceptionEvidence (α : Type) where
  | documented (evidence : α)
  | excludedAfterReview | unknown | disputed
  deriving Repr

def ExceptionEvidence.checked {α} (f : ExceptionEvidence α) (source label : String) (check : α → Guard) : Guard :=
  match f with
  | .documented evidence => check evidence
  | .excludedAfterReview => fact source label .no
  | .unknown => gap source label
  | .disputed => fact source label .disputed

structure LaterReview where
  comparison : Comparison
  reservedWithdrawal : ExceptionEvidence ReservedWithdrawal := .unknown
  descendantOrder : ExceptionEvidence ProtectiveOrder := .unknown
  protectionAtOpening : Option EffectAtOpening := none
  deriving Repr

def LaterReview.consistentExecutionHistory (r : LaterReview) : Guard :=
  match r.protectionAtOpening,r.comparison.other.will.executed.time with
  | some death,some exercised =>
    if death.extentAndAct.caseId == r.comparison.right.contract.document.caseId &&
        death.testator == r.comparison.other.will.testator && death.death.established == .yes &&
        death.death.atTime ≤ r.comparison.right.contract.document.asOf then
      if death.death.name == r.comparison.other.eventId || death.death.atTime < exercised then
        fact descendantSource "Todesbefund und späterer persönlich errichteter Akt widersprechen sich bei Ereigniskennung oder Reihenfolge" .disputed
      else if death.death.atTime == exercised then gap descendantSource "Reihenfolge der Errichtung und des Todes an derselben Zeitmarke"
      else .top
    else .top
  | _,_ => .top

def LaterReview.withdrawalException (r : LaterReview) : Guard :=
  .all [r.comparison.other.originApplies true reservationSource,
    r.reservedWithdrawal.checked reservationSource "Fallbezogenes Aufhebungstestament nach § 2297" (·.applies r.comparison)]

def LaterReview.protectionException (r : LaterReview) : Guard :=
  .all [r.comparison.other.originApplies true descendantSource,r.consistentExecutionHistory,
    r.descendantOrder.checked descendantSource "Gesetzlich erlaubte Schutzanordnung für gerade diesen Abkömmling"
      (·.initiallyPermitted r.comparison)]

def LaterReview.protectionEffect (r : LaterReview) : Guard :=
  let initial := r.protectionException
  if initial.gaps.any (·.evidence == .disputed) then initial
  else .all [initial,match r.descendantOrder,r.protectionAtOpening with
      | .documented order,some e => order.stillOperates r.comparison e
      | _,_ => gap descendantSource "Erbfall und weiterer Bestand des konkret bezeichneten Schutzgrundes sind geprüft"]

def LaterReview.ineffective (r : LaterReview) : Guard := .all [r.consistentExecutionHistory,r.comparison.laterCandidate,
  .deny (.any [r.withdrawalException,r.protectionException])]

def Comparison.priorFinding (p : Comparison) : Branch String :=
  emit "2289-earlier-will-set-aside-in-precisely-the-impaired-extent" p.subject
    "Der Erbvertrag hebt die frühere letztwillige Verfügung nur im bezeichneten beeinträchtigenden Umfang auf."
    priorSource p.hasEarlierWill (some p.right.contract.document.concluded.atTime)

def LaterReview.findings (r : LaterReview) : List (Branch String) :=
  let p := r.comparison
  let subject := p.subject
  let time := p.other.will.executed.time
  [emit "2289-later-disposition-is-a-candidate-for-contractual-priority" subject
    "Die spätere Verfügung würde im bezeichneten Umfang das Recht des Vertragsbedachten beeinträchtigen."
    laterSource (.all [p.laterCandidate,r.consistentExecutionHistory]) time,
   emit "2289-later-disposition-ineffective-in-the-impaired-extent" subject
    "In diesem beeinträchtigenden Umfang ist die spätere Verfügung unwirksam."
    laterSource r.ineffective time,
   emit "2289-ineffectiveness-displaced-by-the-specific-withdrawal-under-2297" subject
    "Das §§ 2289 und 2297 unterfallende Aufhebungstestament verdrängt die sonst einschlägige Unwirksamkeitsfolge."
    reservationSource (.all [p.laterCandidate,r.withdrawalException]) time,
   emit "2289-specific-protection-order-can-be-made-in-the-tested-extent" subject
    "Diese spätere Schutzanordnung für den konkret bezeichneten Abkömmling ist nach §§ 2289 und 2338 im geprüften Umfang zulässig. Ein späterer Wegfall des Grundes ist für ihre Wirkung gesondert zu prüfen."
    descendantSource r.protectionException time,
   emit "2289-and-2338-specific-protection-order-remains-operative-at-opening" subject
    "Die spätere Schutzanordnung bleibt im bezeichneten Umfang bei Eintritt des Erbfalls wirksam. Der konkret bezeichnete Gefährdungsgrund bestand noch."
    descendantSource r.protectionEffect (r.protectionAtOpening.map (·.death.atTime))]

namespace Examples

open InheritanceContractChallenge.Examples (syntheticAttempt)
open InheritanceAcceptance (Observed)

private def contract := (syntheticAttempt 250 390 391 950).matter
private def estate := "Konkreter Nachlass Klaus"
private def extent := "Einzige Erbenposition für diesen geprüften Nachlass"
private def beneficiary := "Nils Klaus"
private def protectedPosition : ContractualRight := ⟨contract.agreement,
  {contract.disposition with clause := "Vertragliche Erbeinsetzung für Nils",kind := .heirAppointment},
  beneficiary,estate,extent,.yes⟩
private def will (id : String) (stamp : Tick) : Will :=
  ⟨⟨contract.agreement.document.caseId,"Kollision mit vertragsmäßiger Rechtsstellung",contract.asOf,.yes⟩,
    id,contract.testator,Observed.at stamp⟩
private def otherAct (id : String) (stamp : Tick) : OtherDisposition :=
  ⟨will id stamp,"Unvereinbare außerordentliche Erbeinsetzung",id ++ " Erklärung",.testament .yes,
    estate,extent,some "Lila Meier",.yes⟩
private def before : Comparison := ⟨protectedPosition,otherAct "Frühere Urkunde P13" 180,.exclusiveHeirInSamePosition .yes⟩
private def later : Comparison := {before with other := otherAct "Späteres Testament T14" 430}
private def regular : LaterReview := ⟨later,.excludedAfterReview,.excludedAfterReview,none⟩
private def reviewedLaterAgreement : LaterReview :=
  {comparison := {later with other.origin := .otherDispositionOnDeath .yes}}
private def reserved : ReservedWithdrawal := ⟨contract.agreement.document.id,protectedPosition.disposition.clause,
  later.other.will.id,later.other.clause,later.other.eventId,"Zuordnungsprüfung RV77",contract.counterparty,
  ⟨"Tod der anderen Vertragspartei",370,.yes⟩,.yes,extent,430,contract.agreement.document.caseId⟩
private def subjectToWithdrawal : LaterReview := {regular with reservedWithdrawal := .documented reserved}
private def anotherExtent : LaterReview := {
  subjectToWithdrawal with
  comparison.right.extent := "Gesonderte Position derselben Klausel"
  comparison.other.extentToCompare := "Gesonderte Position derselben Klausel" }
private def laterProtection : Comparison := {
  later with
  other.clause := "Lebenslange Verwaltung für den Abkömmling"
  impairment := .legallyAssessed .yes }
private def protectedAct : ProtectiveScope :=
  ⟨contract.agreement.document.caseId,laterProtection.other.will.id,laterProtection.other.eventId,430,extent⟩
private def protective : ProtectiveOrder := ⟨contract.agreement.document.id,protectedPosition.disposition.clause,
  laterProtection.other.clause,beneficiary,.yes,.overIndebted .yes,
  .lifetimeAdministration "Testamentsvollstreckerin Elena Härtel" .yes,.yes,protectedAct⟩
private def laterDeath : EffectAtOpening := ⟨protective.order,beneficiary,contract.testator,
  ⟨"Erbfall nach Schutzanordnung",730,.yes⟩,.overIndebtedness .yes,protectedAct⟩
private def protection : LaterReview := ⟨laterProtection,.excludedAfterReview,.documented protective,some laterDeath⟩
private def anotherProtection : LaterReview := {
  protection with
  comparison.other.will := will "Andere Urkunde mit derselben Klauselnummer" 550
  comparison.other.eventId := "Andere Erklärung E48" }
private def posthumous : LaterReview := {protection with protectionAtOpening := some {laterDeath with death.atTime := 405}}
private def openGuard (g : Guard) : Bool := !g.established && !g.established false
private def disputed (g : Guard) : Bool := g.gaps.any (·.evidence == .disputed)

set_option maxRecDepth 20500
set_option maxHeartbeats 54500000

theorem prior_disposition_is_only_revoked_in_the_specific_exclusive_appointment_scope :
    before.hasEarlierWill.established && before.laterCandidate.established false &&
    ({before with other.extentToCompare := "Gesonderter rechtlicher Teil"}.hasEarlierWill).established false &&
    ({before with other.supportsAnotherEqualAndExclusiveHeirInThisExtent := some beneficiary}.hasEarlierWill).established false &&
    ({before with other.origin := .lifetimeTransaction}.hasEarlierWill).established false &&
    openGuard ({before with impairment := .unknown}.hasEarlierWill) := by decide

theorem default_later_ineffectiveness_and_a_properly_bound_withdrawal_are_separate :
    regular.comparison.laterCandidate.established && regular.ineffective.established && reviewedLaterAgreement.ineffective.established &&
    subjectToWithdrawal.comparison.laterCandidate.established && subjectToWithdrawal.withdrawalException.established &&
    subjectToWithdrawal.ineffective.established false &&
    openGuard anotherExtent.withdrawalException &&
    openGuard ({regular with reservedWithdrawal := .unknown}.ineffective) &&
    openGuard ({regular with reservedWithdrawal := .documented {reserved with protectedClause := "Andere Klausel"}}.ineffective) &&
    ({regular with reservedWithdrawal := .documented {reserved with actualDeath.atTime := 500}}.withdrawalException).established false &&
    disputed ({regular with comparison.other.eventId := contract.agreement.document.concluded.name}.ineffective) := by decide

theorem protective_order_authority_and_its_effect_at_the_inheritance_opening_are_distinct :
    protection.protectionException.established && protection.ineffective.established false && protection.protectionEffect.established &&
    ({protection with protectionAtOpening := some {laterDeath with state := .overIndebtedness .no}}.protectionException).established &&
    ({protection with protectionAtOpening := some {laterDeath with state := .overIndebtedness .no}}.protectionEffect).established false &&
    ({protection with descendantOrder := .documented {protective with mandatoryShareDescendantOfThisTestator := .no}}.ineffective).established &&
    openGuard ({protection with descendantOrder := .documented {protective with risk := .unknown}}.ineffective) &&
    ({protection with comparison.impairment := .legallyAssessed .no}.protectionException).established := by decide

theorem protective_procedure_and_its_succession_effect_require_the_same_deed_and_credible_chronology :
    protection.protectionException.established && protection.protectionEffect.established &&
    openGuard anotherProtection.protectionException && !anotherProtection.protectionEffect.established &&
    disputed posthumous.protectionException && disputed posthumous.protectionEffect &&
    disputed posthumous.ineffective := by decide

private def row (id description : String) (results : List (Branch String)) : PackageCase :=
  ⟨"ICP-" ++ id,description,results,some contract.asOf,[],
    ["Untersucht wird der bezeichnete konkrete Ausschnitt. Die anderen Klauseln des Erbvertrags und der weiteren Verfügung sind getrennte Prüfgegenstände."]⟩

def cases : List PackageCase := [
  row "EARLIER-WILL" "Ein früheres Testament und der spätere Erbvertrag würden verschiedene Personen für genau dieselbe ausschließliche Erbposition einsetzen."
    [before.priorFinding],
  row "EARLIER-COMPATIBLE-WILL" "Beide Anordnungen betreffen denselben Umfang und dieselbe Person."
    [({before with other.supportsAnotherEqualAndExclusiveHeirInThisExtent := some beneficiary}).priorFinding],
  row "EARLIER-OTHER-EXTENT" "Die ältere Verfügung betrifft einen rechtlich getrennten Ausschnitt."
    [({before with other.extentToCompare := "Anderer Leistungsumfang"}).priorFinding],
  row "DEFAULT-LATER-INEFFECTIVE" "Die spätere Verfügung würde das konkret bezeichnete Vertragsrecht beeinträchtigen. Beide Ausnahmen sind geprüft ausgeschlossen."
    regular.findings,
  row "OTHER-DISPOSITION-ON-DEATH" "Die beeinträchtigende spätere Weisung ist als andere Verfügung von Todes wegen eingeordnet."
    reviewedLaterAgreement.findings,
  row "WITHDRAWAL-VERIFIED" "Das konkrete spätere Testament hebt die Vertragsverfügung nach einem festgestellten Rücktrittsrecht und nach dem Tod der anderen Partei auf."
    subjectToWithdrawal.findings,
  row "WITHDRAWAL-OTHER-CLAUSE" "Das vorgelegte Testament hat einen belegten Rücktritt zur anderen Vertragsverfügung ausgeübt."
    ({regular with reservedWithdrawal := .documented {reserved with protectedClause := "Andere Klausel"}}).findings,
  row "WITHDRAWAL-OTHER-EXTENT" "Der beigebrachte Rücktritt betrifft einen eigenständigen anderen Umfang derselben Vertragsklausel."
    anotherExtent.findings,
  row "SHARED-EVENT-IDENTITY" "Der gesonderte spätere Erklärungsakt und der belegte Vertragsschluss tragen dieselbe Ereigniskennung."
    ({regular with comparison.other.eventId := contract.agreement.document.concluded.name}).findings,
  row "PROTECTION-PERMITTED-AND-PERSISTS" "Der erheblich überschuldete pflichtteilsberechtigte Abkömmling wird mit einer Verwaltung auf Lebenszeit geschützt. Die Überschuldung besteht beim Erbfall."
    protection.findings,
  row "PROTECTION-GROUND-CEASED" "Die bei der Errichtung zulässige Schutzanordnung wurde aufgrund einer Überschuldung getroffen, die beim Erbfall nicht mehr besteht."
    ({protection with protectionAtOpening := some {laterDeath with state := .overIndebtedness .no}}).findings,
  row "PROTECTION-OTHER-DEED" "Die andere spätere Urkunde verwendet dieselbe Klauselnummer. Die geprüften Schutzbefunde betreffen die frühere konkrete Anordnung."
    anotherProtection.findings,
  row "DEATH-BEFORE-SUPPOSED-PERSONAL-PROTECTION-ORDER" "Der Erblasser ist vor der als persönlich errichtet angegebenen späteren Schutzanordnung nachweislich verstorben."
    posthumous.findings,
  row "NO-COMPULSORY-SHARE-DESCENDANT" "Der Bedachte ist als nicht pflichtteilsberechtigt belegt. Die spätere Anordnung würde sein konkretes Recht aus dem Erbvertrag einschränken."
    ({protection with descendantOrder := .documented {protective with mandatoryShareDescendantOfThisTestator := .no}}).findings,
  row "PROTECTION-RISK-OPEN" "Wirkungsumfang und Pflichtteilsstatus stehen fest. Der gesetzliche Gefährdungsgrund ist noch ungeklärt."
    ({protection with descendantOrder := .documented {protective with risk := .unknown}}).findings]

end Examples

def package : Package := ⟨"inheritance-contract-priority",
  "Kollision zwischen Erbvertrag und anderen Verfügungen nach § 2289 BGB",Examples.cases⟩

end GermanLegalLean.BGB.InheritanceContractPriority
