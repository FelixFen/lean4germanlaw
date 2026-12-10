import GermanLegalLean.Statutes.HGB.CommercialAgentStatus

namespace GermanLegalLean.HGB.AgentDelCredere

abbrev commissionSource := "hgb.86b.1.1.special-commission-for-del-credere"
abbrev waiverSource := "hgb.86b.1.1.advance-exclusion-ineffective"
abbrev scopeSource := "hgb.86b.1.2.specific-deal-or-designated-third-party"
abbrev writingSource := "hgb.86b.1.3.written-form-for-undertaking"
abbrev creationSource := "hgb.86b.2.1.claim-arises-at-closing"
abbrev abroadSource := "hgb.86b.3.1.foreign-establishment-or-subsidiary-domicile"
abbrev powerSource := "hgb.86b.3.2.unlimited-authority-to-conclude-and-perform"

open BGB.AvoidanceGrounds (Observation)

inductive Location where
  | establishment (foreignCountry : Evidence)
  | noEstablishment (foreignDomicile : Evidence)
  | unknown
  deriving Repr

def Location.abroad : Location → Guard
  | .establishment e => .fact "Die maßgebliche Niederlassung liegt im Ausland" e [abroadSource]
  | .noEstablishment e => .fact "Mangels Niederlassung ist der ausländische Wohnsitz maßgeblich" e [abroadSource]
  | .unknown => .fact "Die maßgebliche Niederlassung oder der subsidiäre Wohnsitz ist offen" .unknown [abroadSource]

inductive Coverage where
  | single (deal : String)
  | thirdParties (parties : List String)
  | blanket
  deriving Repr

inductive Role where
  | mediated | concluded | other | unresolved
  deriving Repr

inductive Exclusion where
  | none | inAdvance | afterAccrual
  deriving BEq, Repr

structure Review where
  relationship : CommercialAgentStatus.Relationship
  deal : String
  customer : String
  coverage : Coverage
  role : Role
  assumesPerformanceLiability : Evidence
  written : Evidence
  principalLocation : Location
  customerLocation : Location
  unlimitedClosing : Evidence
  unlimitedPerformance : Evidence
  closed : Observation
  exclusion : Exclusion
  independentDelCredereFee : Evidence
  deriving Repr

def Review.foreignException (r : Review) : Guard := .all [
  r.relationship.isCommercialAgent, .any [r.principalLocation.abroad,r.customerLocation.abroad]]
def Review.authorityException (r : Review) : Guard := .all [
  r.relationship.isCommercialAgent,
  .fact "Für dieses Geschäft besteht unbeschränkte Abschlussvollmacht" r.unlimitedClosing [powerSource],
  .fact "Für dieses Geschäft besteht unbeschränkte Ausführungsvollmacht" r.unlimitedPerformance [powerSource]]

def Review.inFirstParagraph (r : Review) : Guard := .all [
  r.relationship.isCommercialAgent, r.foreignException.deny, r.authorityException.deny]

def Review.permittedScope (r : Review) : Guard := .all [
  r.inFirstParagraph,
  match r.coverage with
  | .single deal => .check "Das einzelne Geschäft ist bestimmt" (!deal.isEmpty && deal == r.deal)
  | .thirdParties parties => .all [
    .check "Der Dritte ist in der Übernahme bestimmt" (!r.customer.isEmpty && parties.contains r.customer),
    match r.role with
    | .mediated | .concluded => .top
    | .other => .bottom
    | .unresolved => .fact "Die Vermittlung oder der Abschluss durch den Vertreter ist ungeklärt" .unknown [scopeSource]]
  | .blanket => .bottom]

def Review.formSatisfied (r : Review) : Guard := .all [
  r.inFirstParagraph, .fact "Die Übernahmeerklärung wahrt die gesetzliche Schriftform" r.written [writingSource]]
def Review.protectedUndertaking (r : Review) : Guard := .all [
  r.permittedScope, r.formSatisfied, .fact "Der Vertreter hat für die Erfüllung der Geschäftsverbindlichkeit einzustehen" r.assumesPerformanceLiability [commissionSource]]
def Review.advanceExclusionBarred (r : Review) : Guard := .all [
  r.protectedUndertaking, .check "Die Delkredereprovision wurde im Voraus ausgeschlossen" (r.exclusion == .inAdvance)]
def Review.claimArisen (r : Review) : Guard := .all [
  r.relationship.isCommercialAgent,
  .any [r.protectedUndertaking,.all [.any [r.foreignException,r.authorityException],
    .fact "Eine anderweitige Delkredereübernahme mit Vergütungsanspruch ist festgestellt" r.independentDelCredereFee [creationSource]]],
  r.closed.seen r.relationship.assessment.asOf "Das einzelne Geschäft wurde bis zum Prüfzeitpunkt abgeschlossen" [creationSource]]

end GermanLegalLean.HGB.AgentDelCredere
