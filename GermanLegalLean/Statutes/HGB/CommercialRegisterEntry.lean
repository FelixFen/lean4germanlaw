import GermanLegalLean.Statutes.HGB.CommercialRegister

namespace GermanLegalLean.HGB.CommercialRegisterEntry

open BGB (Branch Package PackageCase)
open BGB.AvoidanceGrounds (Moment Observation)

abbrev effectSource := "hgb.8a.1.1.effect-from-storage-and-durable-reproduction"
abbrev competenceSource := "hgb.8a.2.1.state-ordinances-with-federal-priority"
abbrev detailSource := "hgb.8a.2.2.transfer-and-document-format-details"
abbrev delegationSource := "hgb.8a.2.3.delegation-to-state-justice-administration"

structure EntryEvent where
  collection : String
  entry : String
  store : String
  event : Observation
  deriving Repr

structure EntryAssessment where
  register : CommercialRegister.Assessment
  entry : String
  designatedStore : String
  stored : EntryEvent
  readable : EntryEvent
  storeDesignatedByLaw : Evidence := .unknown
  durableUnchangedAndLegible : Evidence := .unknown
  deriving Repr

def EntryAssessment.matches (a : EntryAssessment) (event : EntryEvent) : Bool :=
  !a.entry.isEmpty && !a.designatedStore.isEmpty && event.collection == a.register.collection.id &&
    event.entry == a.entry && event.store == a.designatedStore

def EntryAssessment.effect (a : EntryAssessment) : Guard :=
  if !(a.matches a.stored && a.matches a.readable) then
    .fact "Speicherung und lesbare Wiedergabefähigkeit sind genau dieser Eintragung zuzuordnen" .unknown [effectSource]
  else .all [
    a.register.officialElectronicRegister,
    .fact "Der Datenspeicher ist rechtlich für Handelsregistereintragungen bestimmt" a.storeDesignatedByLaw [effectSource],
    a.stored.event.seen a.register.asOf "Aufnahme in den bestimmten Datenspeicher" [effectSource],
    a.readable.event.seen a.register.asOf "Zeitpunkt der nachgewiesenen Wiedergabefähigkeit" [effectSource],
    .fact "Die Wiedergabefähigkeit ist dauerhaft, inhaltlich unverändert und lesbar"
      a.durableUnchangedAndLegible [effectSource]]

def EntryAssessment.effectiveMoment (a : EntryAssessment) : Option Moment := do
  if !a.effect.established then none
  else
    let stored ← a.stored.event.when?
    let readable ← a.readable.event.when?
    some (if stored.noLaterThan readable then readable else stored)

def EntryAssessment.effectiveAt (a : EntryAssessment) : Option Tick :=
  a.effectiveMoment >>= Moment.tick?

def EntryAssessment.finding (a : EntryAssessment) : Branch String :=
  ⟨"commercial-register-entry-effective", [effectSource], a.register.collection.id ++ " · " ++ a.entry,
    "Die konkrete Eintragung ist mit nachgewiesener Speicherung und Wiedergabefähigkeit wirksam geworden",
    a.effect, a.effectiveAt⟩

inductive Matter where
  | keeping | registration | submittedDocuments | preservation | transferDetails | documentFormat | outside
  deriving BEq, Repr

def Matter.isDetail : Matter → Bool
  | .transferDetails | .documentFormat => true
  | _ => false

inductive StateAuthority where
  | government (state : String) | justiceAdministration (state : String) | other | unknown
  deriving Repr

structure Delegation where
  state : String
  matter : Matter
  cameIntoEffect : Observation
  byOrdinanceOfStateGovernment : Evidence := .unknown
  appliesToThisDelegation : Evidence := .unknown
  deriving Repr

structure OrdinanceAssessment where
  state : String
  matter : Matter
  issuer : StateAuthority
  asOf : Moment
  enacted : Observation
  pinnedVersionApplies : Evidence := .unknown
  federalOrdinanceCoversSameMatter : Evidence := .unknown
  stateOrdinanceForm : Evidence := .unknown
  suitableForCourtProcessing : Evidence := .unknown
  delegation : Option Delegation := none
  deriving Repr

def OrdinanceAssessment.scope (a : OrdinanceAssessment) : Guard := .all [
  .check "Das Land und ein von § 8a Abs. 2 erfasster Regelungsgegenstand sind bezeichnet"
    (!a.state.isEmpty && a.matter != .outside),
  .fact "Die geprüfte HGB-Fassung ist für die Verordnung anwendbar" a.pinnedVersionApplies [competenceSource],
  .deny (.fact "Eine Bundesrechtsverordnung nach § 387 Abs. 2 FamFG regelt genau diese Frage"
    a.federalOrdinanceCoversSameMatter [competenceSource])]

def Delegation.covers (d : Delegation) (a : OrdinanceAssessment) : Guard := .all [
  .check "Die Übertragung betrifft dasselbe Land und denselben Regelungsgegenstand"
    (d.state == a.state && d.matter == a.matter),
  d.cameIntoEffect.seen a.asOf "Wirksamkeit der Übertragungsverordnung" [delegationSource],
  .fact "Die Landesregierung hat durch Rechtsverordnung auf die Landesjustizverwaltung übertragen"
    d.byOrdinanceOfStateGovernment [delegationSource],
  .fact "Die konkrete Zuständigkeit ist von dieser Übertragung erfasst" d.appliesToThisDelegation [delegationSource],
  match d.cameIntoEffect.when?, a.enacted.when? with
  | some delegated, some issued =>
    .check "Die Übertragung war bei Erlass wirksam" (delegated.noLaterThan issued)
  | _, _ => .fact "Zeitverhältnis zwischen Übertragung und Erlass" .unknown [delegationSource]]

def OrdinanceAssessment.emitterAuthorised (a : OrdinanceAssessment) : Guard :=
  match a.issuer with
  | .government state => .check "Die Landesregierung handelt für dasselbe Land" (state == a.state)
  | .justiceAdministration state => .all [
    .check "Die Landesjustizverwaltung handelt für dasselbe Land" (state == a.state),
    match a.delegation with
    | some delegation => delegation.covers a
    | none => .fact "Rechtsverordnung zur Übertragung auf die Landesjustizverwaltung" .unknown [delegationSource]]
  | .other => .bottom
  | .unknown => .fact "Erlassende Landesstelle" .unknown [competenceSource]

def OrdinanceAssessment.authorised (a : OrdinanceAssessment) : Guard := .all [
  a.scope,
  a.emitterAuthorised,
  a.enacted.seen a.asOf "Erlass der konkreten Verordnung" [competenceSource],
  .fact "Die landesrechtliche Regelung ist als Rechtsverordnung erlassen" a.stateOrdinanceForm [competenceSource],
  if a.matter.isDetail then
    .fact "Die Regelung stellt die Eignung für die Bearbeitung durch das Gericht sicher"
      a.suitableForCourtProcessing [detailSource]
  else .top]

def OrdinanceAssessment.detailAuthority (a : OrdinanceAssessment) : Guard :=
  .all [.check "Die Verordnung regelt Übermittlungsdetails oder die elektronische Dokumentform" a.matter.isDetail,
    a.authorised]

def OrdinanceAssessment.delegatedAuthority (a : OrdinanceAssessment) : Guard :=
  match a.issuer with
  | .justiceAdministration _ => a.authorised
  | .unknown => .fact "Ausübung einer übertragenen Zuständigkeit" .unknown [delegationSource]
  | _ => .bottom

def OrdinanceAssessment.findings (a : OrdinanceAssessment) : List (Branch String) :=
  let eventTime := a.asOf.tick?
  let finding (id source outcome : String) (guard : Guard) : Branch String :=
    ⟨id,[source],a.state,outcome,guard,if guard.established then eventTime else none⟩
  [finding "state-register-ordinance-authorised" competenceSource "Die Regelung ist von der landesrechtlichen Ermächtigung erfasst" a.authorised,
   finding "electronic-filing-detail-authorised" detailSource "Die Ermächtigung erfasst das konkrete Übermittlungs- oder Formdetail"
     a.detailAuthority,
   finding "state-justice-administration-delegation" delegationSource "Die Landesjustizverwaltung handelt im Rahmen der übertragenen Ermächtigung"
     a.delegatedAuthority]

namespace Examples

open CommercialBusiness.Examples (evaluation)
open CommercialRegister.Examples (official)

def storedAt : Moment := ⟨date("2026-10-12"),0⟩
def readyAt : Moment := ⟨date("2026-10-13"),0⟩
def entry : EntryAssessment :=
  let event : EntryEvent := ⟨official.collection.id,"Eintragung H8a","Registerspeicher H8a",.occurred storedAt⟩
  ⟨official,event.entry,event.store,event,{ event with event := .occurred readyAt },.yes,.yes⟩
def foreignEntry : EntryAssessment :=
  let foreign := { entry.readable with entry := "Andere Eintragung" }
  { entry with readable := foreign }
def noDurability : EntryAssessment := { entry with durableUnchangedAndLegible := .no }
def futureReadability : EntryAssessment :=
  let future := { entry.readable with event := .occurred ⟨date("2026-12-11"),0⟩ }
  { entry with readable := future }

def originalOrdinance : OrdinanceAssessment := {
  state := "Land A"
  matter := .registration
  issuer := .government "Land A"
  asOf := evaluation
  enacted := .occurred readyAt
  pinnedVersionApplies := .yes
  federalOrdinanceCoversSameMatter := .no
  stateOrdinanceForm := .yes
}
def federalCoverage : OrdinanceAssessment := { originalOrdinance with federalOrdinanceCoversSameMatter := .yes }
def openFederalCoverage : OrdinanceAssessment := { originalOrdinance with federalOrdinanceCoversSameMatter := .unknown }
def documentFormat : OrdinanceAssessment :=
  { originalOrdinance with matter := .documentFormat, suitableForCourtProcessing := .yes }
def unsuitableFormat : OrdinanceAssessment := { documentFormat with suitableForCourtProcessing := .no }
def delegated : OrdinanceAssessment :=
  let delegation : Delegation := ⟨originalOrdinance.state,.registration,.occurred storedAt,.yes,.yes⟩
  { originalOrdinance with issuer := .justiceAdministration originalOrdinance.state, delegation := some delegation }
def delegationLate : OrdinanceAssessment :=
  let delegation : Delegation := ⟨originalOrdinance.state,.registration,.occurred evaluation,.yes,.yes⟩
  { delegated with delegation := some delegation }

set_option maxRecDepth 8192

theorem effect_requires_both_events_for_the_same_entry :
    entry.effectiveAt = readyAt.tick? ∧
    !foreignEntry.effect.established ∧ !foreignEntry.effect.established false ∧
    noDurability.effect.established false ∧ futureReadability.effectiveAt = none := by decide

theorem federal_priority_and_formats_bound_state_ordinances :
    originalOrdinance.authorised.established ∧ federalCoverage.authorised.established false ∧
    !openFederalCoverage.authorised.established ∧ !openFederalCoverage.authorised.established false ∧
    documentFormat.detailAuthority.established ∧ unsuitableFormat.detailAuthority.established false := by decide

theorem delegation_must_be_effective_at_enactment :
    delegated.delegatedAuthority.established ∧ delegationLate.delegatedAuthority.established false ∧
    !({ delegated with delegation := none } : OrdinanceAssessment).authorised.established := by decide

private def entryCase (id description : String) (a : EntryAssessment) : PackageCase :=
  ⟨"hgb-register-entry-" ++ id,description,[a.finding],a.register.asOf.tick?,[],[]⟩

private def ordinanceCase (id description : String) (a : OrdinanceAssessment) : PackageCase :=
  ⟨"hgb-register-ordinance-" ++ id,description,a.findings,a.asOf.tick?,[],
    ["Die rechtliche Reichweite der Bundesverordnung und der Übertragung sind für den konkreten Regelungsgegenstand festgestellt."]⟩

def cases : List PackageCase := [
  entryCase "both-events" "Die gesicherte Lesbarkeit tritt erst am Tag nach der Speicherung ein." entry,
  entryCase "wrong-entry" "Die Wiedergabeprüfung betrifft eine andere Eintragung." foreignEntry,
  entryCase "temporary-readability" "Die lesbare Wiedergabe ist nachweislich nur vorübergehend möglich." noDurability,
  entryCase "future-readability" "Der Nachweis dauerhafter Lesbarkeit beginnt erst nach dem Stichtag." futureReadability,
  ordinanceCase "state-government" "Die Landesregierung regelt eine von der Bundesverordnung freigelassene elektronische Anmeldung." originalOrdinance,
  ordinanceCase "federal-priority" "Eine Bundesverordnung regelt bereits genau diese Frage." federalCoverage,
  ordinanceCase "federal-scope-open" "Die Reichweite einer einschlägigen Bundesverordnung bleibt offen." openFederalCoverage,
  ordinanceCase "format-suitable" "Die näher bestimmte Dokumentform eignet sich für die gerichtliche Verarbeitung." documentFormat,
  ordinanceCase "format-unsuitable" "Die vorgesehene Dokumentform eignet sich nachweislich nicht für die gerichtliche Verarbeitung." unsuitableFormat,
  ordinanceCase "delegation-matched" "Die Landesjustizverwaltung erlässt die Verordnung nach rechtzeitiger Übertragung." delegated,
  ordinanceCase "delegation-late" "Die Übertragung auf die Landesjustizverwaltung wird erst nach Erlass wirksam." delegationLate
]

end Examples

def package : Package := ⟨"commercial-register-entry","Wirksamkeit und Verordnungsermächtigung nach § 8a HGB",Examples.cases⟩

end GermanLegalLean.HGB.CommercialRegisterEntry
