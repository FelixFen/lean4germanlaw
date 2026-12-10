import GermanLegalLean.Statutes.HGB.CommercialEmployeeTerms

namespace GermanLegalLean.HGB.EmployeeContractRatification

open BGB.AvoidanceGrounds (Moment Observation)

abbrev mediationSource := "hgb.75h.1.1.outside-mediation-and-unauthorised-contract"
abbrev knowledgeSource := "hgb.75h.1.1.third-party-lacks-actual-knowledge"
abbrev noticeSource := "hgb.75h.1.1.notice-of-conclusion-and-essential-terms"
abbrev approvalSource := "hgb.75h.1.1.approval-if-no-timely-refusal"
abbrev closingSource := "hgb.75h.2.1.fiction-when-closing-authority-exceeded"

inductive Assignment where
  | mediationOnly | contractClosing | other | unresolved
  deriving Repr

structure Notice where
  sender : String
  recipient : String
  transaction : String
  explainsConclusion : Evidence
  explainsEssentialContents : Evidence
  received : Observation
  deriving Repr

structure Refusal where
  sender : String
  recipient : String
  transaction : String
  clearlyDeclines : Evidence
  received : Observation
  deriving Repr

inductive ReviewPeriod where
  | ordinaryTwoWeeks
  | individual (lastDay : BGB.Deadlines.Date)
  | unresolved
  deriving Repr

structure Review where
  relationship : CommercialEmployeeTerms.Relationship
  asOf : Moment
  assignment : Assignment
  actsWithinOutsideAssignment : Evidence
  transaction : String
  party : String
  concludedInPrincipalsName : Evidence
  concluded : Observation
  ordinaryForBusiness : Evidence
  authorityForDeal : Evidence
  partyKnewLackOfAuthority : Evidence
  notice : Notice
  refusal : Refusal
  reviewPeriod : ReviewPeriod
  deriving Repr

def Review.assessment (r : Review) : CompanyRegister.Assessment :=
  ⟨r.relationship.operation.business.operator,r.asOf,r.relationship.operation.pinnedVersionApplies⟩

def Review.scope (r : Review) (source : String) : Guard := .all [
  r.relationship.qualifies,
  .check "Geschäft und beteiligter Dritter sind bestimmt"
    (!r.transaction.isEmpty && !r.party.isEmpty && r.party != r.assessment.subject &&
      r.party != r.relationship.employee),
  .fact "Der Gehilfe schloss das bezeichnete Geschäft im Namen seines Prinzipals"
    r.concludedInPrincipalsName [source],
  r.concluded.seen r.asOf "Abschluss des Geschäfts" [source],
  match r.concluded.when? with
  | some t => .check "Die Stellung des Gehilfen ist für den Geschäftsabschluss beurteilt"
      (t.noLaterThan r.relationship.operation.atTime && r.relationship.operation.atTime.noLaterThan t)
  | none => .fact "Zeitpunkt für die Beurteilung der Stellung des Gehilfen" .unknown [source],
  .fact "Das Geschäft ist für den Betrieb nach Art, Umfang und Risiko gewöhnlich"
    r.ordinaryForBusiness [source],
  .deny (.fact "Für dieses Geschäft bestand Abschlussvollmacht" r.authorityForDeal [source])]

def Review.mediationRoute (r : Review) : Guard := .all [r.scope mediationSource,
  match r.assignment with
  | .mediationOnly => .fact "Der Gehilfe handelte im Rahmen seines Vermittlungsauftrags im Außendienst"
      r.actsWithinOutsideAssignment [mediationSource]
  | .unresolved => .fact "Die Aufgaben des Gehilfen sind ungeklärt" .unknown [mediationSource]
  | _ => .bottom]

def Review.closingRoute (r : Review) : Guard := .all [r.scope closingSource,
  match r.assignment with
  | .contractClosing => .top
  | .unresolved => .fact "Der Abschlussauftrag des Gehilfen ist ungeklärt" .unknown [closingSource]
  | _ => .bottom]

def Review.noActualKnowledge (r : Review) : Guard := .all [
  .any [r.mediationRoute,r.closingRoute],
  .deny (.fact "Der Dritte kannte beim Abschluss den Mangel der Vertretungsmacht"
    r.partyKnewLackOfAuthority [knowledgeSource])]

private def inOrder (first second : Observation) (source : String) : Guard :=
  match first.when?, second.when? with
  | some a, some b => .check "Reihenfolge der bezeichneten Ereignisse" (a.noLaterThan b)
  | _, _ => .fact "Zeitliche Reihenfolge der bezeichneten Ereignisse" .unknown [source]

def Review.completeNotice (r : Review) : Guard := .all [
  .any [r.mediationRoute,r.closingRoute],
  .check "Gehilfe oder Vertragspartner benachrichtigt den Prinzipal über dieses Geschäft"
    (r.notice.recipient == r.assessment.subject && r.notice.transaction == r.transaction &&
      (r.notice.sender == r.relationship.employee || r.notice.sender == r.party)),
  .fact "Die Benachrichtigung enthält den Geschäftsabschluss" r.notice.explainsConclusion [noticeSource],
  .fact "Die Benachrichtigung enthält alle für die Entscheidung wesentlichen Angaben"
    r.notice.explainsEssentialContents [noticeSource],
  r.notice.received.seen r.asOf "Zugang der Benachrichtigung beim Prinzipal" [noticeSource],
  inOrder r.concluded r.notice.received noticeSource]

/-- Die Angemessenheit der Frist ergibt sich aus den konkreten Umständen.
    Nur im ausdrücklich festgestellten Regelfall rechnet das Modell mit zwei Wochen. -/
def Review.lastDay (r : Review) : Option BGB.Deadlines.Date := do
  let receipt ← r.notice.received.when?
  match r.reviewPeriod with
  | .ordinaryTwoWeeks =>
    return (← (BGB.Deadlines.periodEnd receipt.day .event (.weeks 2)).toOption).lastDay
  | .individual last => if compare receipt.day last != .gt then some last else none
  | .unresolved => none

def Review.timelyRefusal (r : Review) : Guard := .all [
  r.completeNotice,
  r.refusal.received.seen r.asOf "Zugang der Ablehnung beim Dritten" [approvalSource],
  .check "Die Ablehnung richtet sich vom Prinzipal an den Vertragspartner und betrifft dieses Geschäft"
    (r.refusal.sender == r.assessment.subject && r.refusal.recipient == r.party &&
      r.refusal.transaction == r.transaction),
  .fact "Die Erklärung lehnt das Geschäft eindeutig ab" r.refusal.clearlyDeclines [approvalSource],
  inOrder r.notice.received r.refusal.received approvalSource,
  match r.refusal.received.when?, r.lastDay with
  | some receipt, some last => .check "Die Ablehnung geht innerhalb der Überlegungsfrist zu"
      (compare receipt.day last != .gt)
  | _, _ => .fact "Rechtzeitigkeit der Ablehnung" .unknown [approvalSource]]

def Review.periodExpired (r : Review) : Guard := .all [
  r.completeNotice,
  match r.lastDay with
  | some last => .check "Die Überlegungsfrist ist vollständig abgelaufen" (compare last r.asOf.day == .lt)
  | none => .fact "Das angemessene Fristende ist ungeklärt" .unknown [approvalSource]]

def Review.deemedApproval (r : Review) : Guard := .all [
  r.noActualKnowledge,r.periodExpired,.deny r.timelyRefusal]

def Review.approvalAfterClosing (r : Review) : Guard := .all [r.closingRoute,r.deemedApproval]

end GermanLegalLean.HGB.EmployeeContractRatification
