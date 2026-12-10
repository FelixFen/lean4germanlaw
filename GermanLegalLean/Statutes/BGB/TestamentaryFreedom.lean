import GermanLegalLean.Statutes.BGB.AvoidanceGrounds
import GermanLegalLean.Statutes.BGB.Package

namespace GermanLegalLean.BGB.TestamentaryFreedom

open AvoidanceGrounds (Moment Observation)

abbrev source := "bgb.2302.1.contractual-promise-concerning-a-testamentary-disposition-is-void"

inductive TestamentaryAction where
  | make | refrainFromMaking | revoke | refrainFromRevoking
  deriving Repr

def TestamentaryAction.label : TestamentaryAction → String
  | .make => "Errichtung"
  | .refrainFromMaking => "Unterlassen der Errichtung"
  | .revoke => "Aufhebung"
  | .refrainFromRevoking => "Unterlassen der Aufhebung"

inductive Provision where
  | contractualCommitment (action : TestamentaryAction) (disposition : String)
  | directDisposition | nonbindingWish | other | unknown | disputed
  deriving Repr

structure Review where
  agreement : String
  provisionId : String
  promisor : String
  parties : List String
  conclusion : Observation
  assessedAt : Moment
  actualContractualAgreement : Evidence := .unknown
  applicableVersionConfirmed : Evidence := .unknown
  provision : Provision := .unknown
  deriving Repr

def Review.bound (r : Review) : Guard := .all [
  .check "Die konkrete Vertragsbestimmung und die verpflichtete Vertragspartei sind bezeichnet"
    (!r.agreement.isEmpty && !r.provisionId.isEmpty && !r.promisor.isEmpty && r.parties.contains r.promisor),
  .check "Die beteiligten Vertragsparteien sind eindeutig bezeichnet"
    (r.parties.length ≥ 2 && r.parties.all (!·.isEmpty) && r.parties.eraseDups.length == r.parties.length),
  r.conclusion.seen r.assessedAt "Der Zusammenschluss zu der bezeichneten Vereinbarung ist erfolgt" [source],
  .fact "Eine tatsächliche vertragliche Einigung zu dieser Bestimmung ist festgestellt" r.actualContractualAgreement [source],
  .fact "Die ausgewiesene Fassung ist auf die Vereinbarung anwendbar" r.applicableVersionConfirmed [source]]

def Provision.isPromise : Provision → Guard
  | .contractualCommitment _ disposition =>
      if disposition.isEmpty then .fact "Die betroffene Verfügung von Todes wegen ist noch zuzuordnen" .unknown [source]
      else .top
  | .directDisposition | .nonbindingWish | .other => .bottom
  | .unknown => .fact "Rechtliche Einordnung der Bestimmung als vertragliche Verpflichtung" .unknown [source]
  | .disputed => .fact "Inhalt oder rechtliche Einordnung der Bestimmung ist streitig" .disputed [source]

def Review.nullity (r : Review) : Guard := .all [r.bound, r.provision.isPromise]

def Review.finding (r : Review) : Branch String :=
  let guard := r.nullity
  let outcome := match r.provision with
    | .contractualCommitment action disposition =>
        s!"Nichtigkeit der Vereinbarung über die {action.label} der bezeichneten Verfügung ({disposition})"
    | _ => "Nichtigkeit wegen einer Bindung an die Errichtung oder Aufhebung einer Verfügung von Todes wegen"
  ⟨"testamentary-freedom-nullity", [source], r.agreement ++ " · " ++ r.provisionId, outcome,
    guard, if guard.established then r.conclusion.when?.bind Moment.tick? else none⟩

namespace Examples

def conclusionAt : Moment := ⟨date("2026-10-12"), 0⟩
def evaluatedAt : Moment := ⟨date("2026-12-10"), 0⟩

def review (provision : Provision) : Review :=
  ⟨"Vereinbarung E-2302","Klausel A","Elena",["Elena","Jonas"],.occurred conclusionAt,evaluatedAt,.yes,.yes,provision⟩

def promise (action : TestamentaryAction) : Review :=
  review (.contractualCommitment action "Testament über die Erbeinsetzung")

theorem all_four_commitments_trigger_nullity_at_conclusion :
    ([.make,.refrainFromMaking,.revoke,.refrainFromRevoking].all fun action =>
      (promise action).finding.supported && (promise action).finding.eventAt == conclusionAt.tick?) = true := by decide

theorem direct_disposition_and_nonbinding_wishes_are_not_commitments :
    ((review .directDisposition).nullity).established false = true ∧
    ((review .nonbindingWish).nullity).established false = true ∧
    ((review .other).nullity).established false = true := by decide

theorem unresolved_commitment_and_future_conclusion_do_not_trigger_nullity :
    ((review .unknown).nullity).established = false ∧
    ((review .unknown).nullity).established false = false ∧
    ((review .disputed).nullity).established = false ∧
    ((review .disputed).nullity).established false = false ∧
    ({ promise .make with conclusion := .occurred ⟨date("2026-12-11"),0⟩ } : Review).finding.supported = false ∧
    ({ promise .make with promisor := "Unbeteiligte Dritte" } : Review).finding.supported = false := by decide

private def demo (id description : String) (r : Review) : PackageCase :=
  ⟨"testamentary-freedom-" ++ id,description,[r.finding],r.assessedAt.tick?,[],
    ["Geprüft ist die bezeichnete vertragliche Bindung. Wirkungen der Verfügung selbst und der Fortbestand weiterer Bestimmungen bleiben eigene Fragen."]⟩

def cases : List PackageCase := [
  demo "make" "Die Vertragspartei verpflichtet sich, ein bestimmtes Testament zu errichten." (promise .make),
  demo "refrain-making" "Die Vertragspartei verpflichtet sich, die bezeichnete Verfügung nicht zu errichten." (promise .refrainFromMaking),
  demo "revoke" "Die Vertragspartei verpflichtet sich, ihr Testament aufzuheben." (promise .revoke),
  demo "refrain-revoking" "Die Vertragspartei verpflichtet sich, ihr Testament nicht aufzuheben." (promise .refrainFromRevoking),
  demo "direct-disposition" "Die Erklärung ist die unmittelbare Verfügung selbst." (review .directDisposition),
  demo "wish" "Die Parteien haben nur einen unverbindlichen Wunsch festgehalten." (review .nonbindingWish),
  demo "unknown" "Die rechtliche Einordnung des Wortlauts als Verpflichtung ist offen." (review .unknown),
  demo "future-agreement" "Die konkrete Vereinbarung wird erst nach dem Prüfungsstichtag geschlossen."
    { promise .make with conclusion := .occurred ⟨date("2026-12-11"),0⟩ }
]

end Examples

def package : Package := ⟨"testamentary-freedom","Unbeschränkbare Testierfreiheit nach § 2302 BGB",Examples.cases⟩

end GermanLegalLean.BGB.TestamentaryFreedom
