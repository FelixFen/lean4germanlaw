import GermanLegalLean.Statutes.HGB.CompanyRegister

namespace GermanLegalLean.HGB.AgentCommissionEntitlement

open BGB.AvoidanceGrounds (Moment Observation)

abbrev personalSource := "hgb.87.1.1.causal-or-repeat-customer"
abbrev personalPrioritySource := "hgb.87.1.2.prior-agent-personal-priority"
abbrev districtSource := "hgb.87.2.1.assigned-territory-or-customers"
abbrev districtPrioritySource := "hgb.87.2.2.prior-agent-district-priority"
abbrev preparedSource := "hgb.87.3.1.1.post-contract-preparation"
abbrev offerSource := "hgb.87.3.1.2.pre-termination-offer-received"
abbrev equitableSource := "hgb.87.3.2.equitable-successor-share"
abbrev collectionSource := "hgb.87.4.1.collection-commission"

inductive OfferAddressee where
  | agent | principal | other | unresolved
  deriving Repr

structure Review where
  assessment : CompanyRegister.Assessment
  agentInRelationship : Evidence
  starts : Moment
  ends : Option Moment
  closed : Moment
  attributable : Evidence
  recruitedCustomer : Evidence
  sameKind : Evidence
  inAssignedDistrict : Evidence
  inAssignedCustomerGroup : Evidence
  /-- Anteil der konkreten Provision, der dem Vorgänger nach Abs. 3 endgültig zusteht, in Basispunkten. -/
  priorShareBps : Option (Fin 10001)
  mediated : Evidence
  initiated : Evidence
  preparedPredominantly : Evidence
  reasonableInterval : Evidence
  thirdPartyOffer : Observation
  offerAddressee : OfferAddressee
  successorExists : Evidence
  extraordinaryCircumstances : Evidence
  divisionEquitable : Evidence
  collectedCents : Option Nat
  collectedUnderMandate : Evidence
  collectedAt : Observation
  deriving Repr

def Review.scope (r : Review) (source : String) : Guard := .all [
  r.assessment.scope source,
  .fact "Das Handelsvertreterverhältnis mit dem betroffenen Unternehmer ist festgestellt" r.agentInRelationship [source],
  .check "Das Vertragsende liegt frühestens beim Vertragsbeginn"
    ((r.ends.map (r.starts.noLaterThan ·)).getD true)]

def Review.during (r : Review) (source : String) : Guard := .all [
  r.scope source,
  .check "Der Geschäftsabschluss fällt in die Laufzeit und liegt bis zum Stichtag vor"
    (r.starts.noLaterThan r.closed && r.closed.noLaterThan r.assessment.asOf &&
     (r.ends.map (fun e => !e.noLaterThan r.closed)).getD true)]

def Review.afterEnd (r : Review) (source : String) : Guard := .all [
  r.scope source,
  .check "Der Vertrag ist im Zeitpunkt des späteren Geschäftsabschlusses bereits beendet"
    ((r.ends.map (·.noLaterThan r.closed)).getD false && r.closed.noLaterThan r.assessment.asOf)]

def Review.personalConnection (r : Review) : Guard := .any [
  .fact "Das konkrete Geschäft beruht auf der Vertretertätigkeit" r.attributable [personalSource],
  .all [.fact "Der Vertreter hat den Dritten selbst als Kunden geworben" r.recruitedCustomer [personalSource],
        .fact "Der Kunde wurde für Geschäfte der gleichen Art geworben" r.sameKind [personalSource]]]

def Review.assignedConnection (r : Review) : Guard := .any [
  .fact "Der Dritte gehört zum ausdrücklich oder schlüssig zugewiesenen Bezirk" r.inAssignedDistrict [districtSource],
  .fact "Der Dritte gehört zum zugewiesenen Kundenkreis" r.inAssignedCustomerGroup [districtSource]]

def Review.priorShare (r : Review) (predicate : Nat → Bool) (source : String) : Guard :=
  match r.priorShareBps with
  | some fraction => .check "Anteil nach Berücksichtigung der dem Vorgänger zustehenden Provision" (predicate fraction.val)
  | none => .fact "Umfang der vorrangigen Provision des ausgeschiedenen Vertreters" .unknown [source]

def Review.personalCommission (r : Review) : Guard := .all [
  r.during personalSource,r.personalConnection,r.priorShare (· < 10000) personalPrioritySource]

def Review.personalPriority (r : Review) : Guard := .all [
  r.during personalPrioritySource,r.personalConnection,r.priorShare (· > 0) personalPrioritySource]

def Review.districtCommission (r : Review) : Guard := .all [
  r.during districtSource,r.assignedConnection,r.priorShare (· < 10000) districtPrioritySource]

def Review.districtPriority (r : Review) : Guard := .all [
  r.during districtPrioritySource,r.assignedConnection,r.priorShare (· > 0) districtPrioritySource]

def Review.remainingFractionBps (r : Review) : Option Nat := r.priorShareBps.map (10000 - ·.val)

def Review.postContractPreparation (r : Review) : Guard := .all [
  r.afterEnd preparedSource,
  .any [.fact "Der frühere Vertreter vermittelte das Geschäft" r.mediated [preparedSource],
        .all [.fact "Er leitete das Geschäft ein" r.initiated [preparedSource],
              .fact "Seine Vorbereitung war für den Abschluss überwiegend ursächlich" r.preparedPredominantly [preparedSource]]],
  .fact "Der Abschluss erfolgte innerhalb einer im konkreten Fall angemessenen Frist" r.reasonableInterval [preparedSource]]

def Review.postContractOffer (r : Review) : Guard := .all [
  r.afterEnd offerSource,
  .any [r.personalConnection,r.assignedConnection],
  match r.offerAddressee with
  | .agent | .principal => .top
  | .other => .bottom
  | .unresolved => .fact "Empfang durch Vertreter oder Unternehmer ist ungeklärt" .unknown [offerSource],
  match r.ends, r.thirdPartyOffer with
  | some e, .occurred received => .check "Das Angebot des Dritten ging vor Beendigung des Vertretervertrags zu"
      (!e.noLaterThan received)
  | _, .unknown => .fact "Zeitlicher Zugang des Angebots" .unknown [offerSource]
  | _, .disputed => .fact "Zeitlicher Zugang des Angebots ist streitig" .disputed [offerSource]
  | _, _ => .bottom]

def Review.successorParticipation (r : Review) : Guard := .all [
  .any [r.postContractPreparation,r.postContractOffer],
  .fact "Es gibt einen nachfolgenden Handelsvertreter für das Geschäft" r.successorExists [equitableSource],
  .fact "Besondere Umstände betreffen diesen Geschäftsabschluss" r.extraordinaryCircumstances [equitableSource],
  .fact "Die anteilige Aufteilung entspricht der Billigkeit" r.divisionEquitable [equitableSource]]

def Review.collectionCommission (r : Review) : Guard := .all [
  r.scope collectionSource,
  r.collectedAt.seen r.assessment.asOf "Der Vertreter hat einen Betrag eingezogen" [collectionSource],
  .fact "Der Einzug erfolgte auftragsgemäß" r.collectedUnderMandate [collectionSource],
  match r.collectedCents with
  | some cents => .check "Es wurde tatsächlich ein positiver Betrag eingezogen" (cents > 0)
  | none => .fact "Eingezogener Betrag ungeklärt" .unknown [collectionSource]]

end GermanLegalLean.HGB.AgentCommissionEntitlement
