import GermanLegalLean.Statutes.HGB.CommercialRegisterFiling

namespace GermanLegalLean.HGB.CommercialRegisterCoercion

open BGB.AvoidanceGrounds (Moment Observation)
open CompanyRegister (Assessment)

abbrev enforcementSource := "hgb.14.1.register-court-enforces-outstanding-duty"
abbrev limitSource := "hgb.14.2.individual-coercive-payment-limit"

def procedureStart : Moment := ⟨date("2009-09-01"), 0⟩

def maximumCents : Nat := 500000

def amountAllowed (cents : Nat) : Guard :=
  .check "Das einzelne Zwangsgeld ist positiv und überschreitet 5.000 Euro nicht"
    (cents > 0 && cents <= maximumCents)

inductive DutyKind where
  | application | filingDocument | publication | accountsDisclosure | other | unresolved
  deriving Repr

def DutyKind.covered (kind : DutyKind) : Guard :=
  match kind with
  | .application | .filingDocument => .top
  | .unresolved => .fact "Gegenstand ist eine Anmeldung oder Einreichung zum Handelsregister" .unknown [enforcementSource]
  | _ => .bottom

structure RegisterDuty where
  assessment : Assessment
  dutyId : String
  legalBasis : String
  obligedPerson : String
  competentCourt : String
  kind : DutyKind
  matured : Observation
  actuallyBinding : Evidence := .unknown
  ended : Observation := .unknown
  deriving Repr

def RegisterDuty.enforceableAt (d : RegisterDuty) (atTime : Moment) : Guard := .all [
  d.assessment.scope enforcementSource,
  .check "Pflicht, Rechtsgrund, Verpflichteter und zuständiges Registergericht sind bestimmt"
    (!d.dutyId.isEmpty && !d.legalBasis.isEmpty && !d.obligedPerson.isEmpty && !d.competentCourt.isEmpty),
  .check "Prüfzeitpunkt liegt im erfassten Geltungszeitraum des FamFG"
    (procedureStart.noLaterThan atTime && atTime.noLaterThan d.assessment.asOf),
  d.kind.covered,
  d.matured.seen atTime "Die Pflicht ist fällig" [enforcementSource],
  .fact "Die gesetzliche Anmeldung oder Einreichung obliegt gerade dieser Person"
    d.actuallyBinding [enforcementSource],
  .deny (d.ended.seen atTime "Die Pflicht dieser Person ist entfallen" [enforcementSource])]

structure ReportedCompliance where
  dutyFulfilled : Observation
  relatesToDuty : Evidence := .unknown
  prescribedFormMet : Evidence := .unknown
  deriving Repr

def ReportedCompliance.effectiveBy (c : ReportedCompliance) (deadline : Moment) : Guard := .all [
  c.dutyFulfilled.seen deadline "Anmeldung oder Einreichung ist bis zum Prüfzeitpunkt beim Registergericht eingegangen" [enforcementSource],
  .fact "Der Vorgang erfüllt die konkret verfolgte Pflicht" c.relatesToDuty [enforcementSource],
  .fact "Die Anmeldung oder Einreichung ist formgerecht" c.prescribedFormMet [enforcementSource]]

structure Threat where
  duty : RegisterDuty
  compliance : ReportedCompliance
  noticeId : String
  directedAt : String
  issuedBy : String
  commandedDuty : String
  judicialKnowledge : Observation
  credibleBasis : Evidence := .unknown
  served : Observation
  deadline : Moment
  effectiveDeadlineAndNotice : Evidence := .unknown
  opportunityToObject : Evidence := .unknown
  threatenedCents : Nat
  deriving Repr

def Threat.complies (n : Threat) : Guard :=
  let now := n.duty.assessment.asOf
  .all [
    .check "Androhung betrifft dieselbe Pflicht, denselben Verpflichteten und das zuständige Registergericht"
      (!n.noticeId.isEmpty && n.directedAt == n.duty.obligedPerson &&
        n.commandedDuty == n.duty.dutyId && n.issuedBy == n.duty.competentCourt),
    .fact "Das Registergericht hat glaubhafte Kenntnis der für sein Einschreiten maßgeblichen Tatsachen"
      n.credibleBasis [enforcementSource],
    .fact "Aufforderung und bestimmte Frist wurden wirksam bekanntgegeben"
      n.effectiveDeadlineAndNotice [enforcementSource],
    .fact "Die Aufforderung ermöglicht Erfüllung oder Rechtfertigung mittels Einspruchs"
      n.opportunityToObject [enforcementSource],
    n.served.seen now "Androhung dem Pflichtigen bekanntgegeben" [enforcementSource],
    (match n.served.when? with
     | some served => .all [
       n.judicialKnowledge.seen served "Gericht hatte bei der Androhung Kenntnis vom Sachverhalt" [enforcementSource],
       n.duty.enforceableAt served,
       .deny (n.compliance.effectiveBy served),
       .check "Die bestimmte Frist läuft nach Bekanntgabe ab" (!n.deadline.noLaterThan served)]
     | none => .fact "Zeitpunkt der Bekanntgabe der Androhung" .unknown [enforcementSource]),
    amountAllowed n.threatenedCents]

structure Objection where
  directedAgainst : String
  lodgedBy : String
  courtReceived : Observation
  legallyEffective : Evidence := .unknown
  deriving Repr

def Objection.timelyAgainst (o : Objection) (n : Threat) : Guard := .all [
  .check "Der Einspruch betrifft diese Androhung und stammt vom Beteiligten"
    (o.directedAgainst == n.noticeId && o.lodgedBy == n.directedAt),
  o.courtReceived.seen n.deadline "Einspruch innerhalb der bestimmten Frist eingegangen" [enforcementSource],
  .fact "Einspruch ist für dieses Verfahren wirksam" o.legallyEffective [enforcementSource]]

structure CoerciveOrder where
  threat : Threat
  objection : Objection
  decidingCourt : String
  addressedPerson : String
  orderedAgainstDuty : String
  reliesOnThreat : String
  signedOrder : Observation
  byDecision : Evidence := .unknown
  imposedCents : Nat
  objectionRejected : Evidence := .unknown
  circumstancesJustifyReduction : Evidence := .unknown
  deriving Repr

def CoerciveOrder.decisionContext (o : CoerciveOrder) : Guard :=
  let n := o.threat
  .all [
    n.complies,
    .check "Der Beschluss betrifft die zugestellte Androhung, denselben Verpflichteten und dieselbe Pflicht"
      (o.reliesOnThreat == n.noticeId && o.addressedPerson == n.duty.obligedPerson &&
        o.orderedAgainstDuty == n.duty.dutyId && o.decidingCourt == n.duty.competentCourt),
    .fact "Das zuständige Registergericht entscheidet durch Beschluss" o.byDecision [enforcementSource],
    o.signedOrder.seen n.duty.assessment.asOf "Beschluss im Zwangsgeldverfahren ergangen" [enforcementSource],
    match o.signedOrder.when? with
    | some decision => .all [
      .check "Bei Festsetzung ist die bestimmte Frist abgelaufen" (!decision.noLaterThan n.deadline),
      n.duty.enforceableAt decision,
      .deny (n.compliance.effectiveBy decision)]
    | none => .fact "Zeitpunkt der Festsetzung" .unknown [enforcementSource]]

def CoerciveOrder.withoutTimelyObjection (o : CoerciveOrder) : Guard := .all [
  o.decisionContext,
  .deny (o.objection.timelyAgainst o.threat),
  amountAllowed o.imposedCents,
  .check "Ohne fristgerechten Einspruch wird das angedrohte Zwangsgeld festgesetzt"
    (o.imposedCents == o.threat.threatenedCents)]

def CoerciveOrder.rejectsObjection (o : CoerciveOrder) : Guard := .all [
  o.decisionContext, o.objection.timelyAgainst o.threat,
  .fact "Der fristgerechte Einspruch ist in diesem Beschluss verworfen" o.objectionRejected [enforcementSource]]

def CoerciveOrder.afterRejectedObjection (o : CoerciveOrder) : Guard := .all [
  o.rejectsObjection,
  amountAllowed o.imposedCents,
  .any [
    .check "Festgesetzt ist der angedrohte Betrag" (o.imposedCents == o.threat.threatenedCents),
    .all [
      .check "Der festgesetzte Betrag ist geringer als der angedrohte Betrag"
        (o.imposedCents < o.threat.threatenedCents),
      .fact "Die Umstände rechtfertigen die geringere Festsetzung" o.circumstancesJustifyReduction [enforcementSource]]]]

def CoerciveOrder.mayWaiveAfterObjection (o : CoerciveOrder) : Guard := .all [
  o.rejectsObjection,
  .check "Das Gericht sieht von der Festsetzung eines Zwangsgeldes ab" (o.imposedCents == 0),
  .fact "Die Umstände rechtfertigen das Absehen von der Festsetzung"
    o.circumstancesJustifyReduction [enforcementSource]]

def CoerciveOrder.complies (o : CoerciveOrder) : Guard :=
  .any [o.withoutTimelyObjection, o.afterRejectedObjection]

structure RenewedThreat where
  prior : CoerciveOrder
  later : Threat
  repeatsInSameDecision : Evidence := .unknown
  rejectionBecameFinal : Observation := .unknown
  appliesDeadlineFromFinality : Evidence := .unknown
  deriving Repr

def RenewedThreat.complies (r : RenewedThreat) : Guard := .all [
  r.later.complies,
  .check "Erneute Aufforderung gilt derselben noch ausstehenden Pflicht und hat eine eigene Androhung"
    (r.later.noticeId != r.prior.threat.noticeId &&
      r.later.duty.dutyId == r.prior.threat.duty.dutyId &&
      r.later.duty.obligedPerson == r.prior.threat.duty.obligedPerson &&
      r.later.duty.competentCourt == r.prior.threat.duty.competentCourt),
  .fact "Die erneute Aufforderung wird mit der Festsetzung erlassen" r.repeatsInSameDecision [enforcementSource],
  (match r.prior.signedOrder.when?, r.later.served.when? with
   | some decided, some served => .check "Bekanntgabe der zweiten Androhung folgt auf die Entscheidung"
       (decided.noLaterThan served)
   | _, _ => .fact "Zeitfolge von Festsetzung und Bekanntgabe der erneuten Androhung" .unknown [enforcementSource]),
  .any [
    r.prior.withoutTimelyObjection,
    .all [
      .any [r.prior.afterRejectedObjection, r.prior.mayWaiveAfterObjection],
      .fact "Die neue Frist beginnt mit Rechtskraft der Einspruchsverwerfung"
        r.appliesDeadlineFromFinality [enforcementSource],
      match r.rejectionBecameFinal.when? with
      | some finality => .check "Neue Frist endet nach Rechtskraft der Verwerfung"
          (!r.later.deadline.noLaterThan finality)
      | none => .fact "Zeitpunkt der Rechtskraft für die neue Frist" .unknown [enforcementSource]]]]

end GermanLegalLean.HGB.CommercialRegisterCoercion
