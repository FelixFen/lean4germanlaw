import GermanLegalLean.Statutes.HGB.RegisteredMerchant

namespace GermanLegalLean.HGB.RegisteredFirmReliance

open BGB (Branch Package PackageCase)
open BGB.AvoidanceGrounds (Observation)
open RegisteredMerchant (Entry RegisterFile)

abbrev source := "hgb.5.1.reliance-precludes-denial-of-commercial-business"

structure Reliance where
  person : String
  firm : String
  registerId : String
  invokedAt : Observation
  legallyInvokesThisEntry : Evidence := .unknown
  deriving Repr

def Reliance.matches (r : Reliance) (e : Entry) (a : CommercialBusiness.Assessment) : Guard := .all [
  .check "Die bezeichnete Person beruft sich auf die im Fall geprüfte Firma und Eintragung"
    (!r.person.isEmpty && r.firm == e.firm && r.registerId == e.registerId),
  r.invokedAt.seen a.atTime "Berufung auf die Registereintragung" [source],
  .fact "Die Person beruft sich rechtlich im konkreten Verhältnis auf genau diese Eintragung"
    r.legallyInvokesThisEntry [source]]

structure Assessment where
  operation : CommercialBusiness.Assessment
  register : RegisterFile := .unknown
  reliance : Option Reliance := none
  deriving Repr

def Assessment.denialPrecluded (a : Assessment) : Guard := .all [
  a.operation.identityScope source,
  .fact "Das Gewerbe wird unter der eingetragenen Firma betrieben" a.operation.operatesTrade [source],
  a.register.active a.operation source,
  match a.register, a.reliance with
  | .recorded e, some r => r.matches e a.operation
  | _, _ => .fact "Konkrete Berufung der bezeichneten Person auf den Registereintrag" .unknown [source]]

def Assessment.finding (a : Assessment) : Branch String :=
  let person := (a.reliance.map (·.person)).getD "Person noch offen"
  let subject := a.operation.business.id ++ " · " ++ person
  let result := a.denialPrecluded
  ⟨"registered-firm-denial-precluded", [source], subject,
    "Gegenüber dieser Person ist der Einwand fehlender Handelsgewerbeeigenschaft ausgeschlossen",
    result, if result.established then a.operation.atTime.tick? else none⟩

namespace Examples

open RegisteredMerchant.Examples (smallTrade entry)

def invocation : Reliance := ⟨"Mina Roth",entry.firm,entry.registerId,.occurred smallTrade.atTime,.yes⟩
def relied : Assessment := ⟨smallTrade,.recorded entry,some invocation⟩
def otherEntry : Assessment :=
  { relied with reliance := some { invocation with registerId := "HRA 4222" } }
def noRelianceEvidence : Assessment := { relied with reliance := none }
def deleted : Assessment :=
  let removed := { entry with deleted := .occurred ⟨date("2026-12-01"),0⟩ }
  { relied with register := .recorded removed }

theorem the_objection_is_precluded_even_though_commercial_organisation_is_unnecessary :
    relied.denialPrecluded.established ∧ relied.operation.commercialBusiness.established false := by decide

theorem reliance_is_specific_to_the_firm_entry_and_concrete_person :
    otherEntry.denialPrecluded.established false ∧
    !noRelianceEvidence.denialPrecluded.established ∧ !noRelianceEvidence.denialPrecluded.established false ∧
    deleted.denialPrecluded.established false := by decide

private def demo (id description : String) (a : Assessment) : PackageCase :=
  ⟨"hgb-reliance-" ++ id,description,[a.finding],a.operation.atTime.tick?,[],
    ["Der Befund betrifft allein den Einwand im Verhältnis zur Person, die sich auf die Eintragung beruft."]⟩

def cases : List PackageCase := [
  demo "same-entry" "Die Person beruft sich auf die wirksame Eintragung der konkret betriebenen Firma." relied,
  demo "other-entry" "Die Berufung bezieht sich auf eine andere Eintragung." otherEntry,
  demo "unknown-invocation" "Der Eintrag ist belegt. Ob sich die andere Person auf ihn beruft, ist offen." noRelianceEvidence,
  demo "deleted-entry" "Die bezeichnete Eintragung ist vor dem maßgeblichen Stichtag wirksam gelöscht." deleted
]

end Examples

def package : Package := ⟨"registered-firm-reliance","Berufung auf die Eintragung einer Firma nach § 5 HGB",Examples.cases⟩

end GermanLegalLean.HGB.RegisteredFirmReliance
