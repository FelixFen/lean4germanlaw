import GermanLegalLean.Statutes.HGB.CommercialOrderInstrument

namespace GermanLegalLean.HGB.ElectronicTransportPolicy

open CommercialOrderInstrument (Instrument)
open BGB.AvoidanceGrounds (Moment)

abbrev equivalenceSource := "hgb.365a.1.electronic-policy-equivalence"
abbrev regulationSource := "hgb.365a.2.regulation-making-competence"

def applicable (a : CompanyRegister.Assessment) (source : String) : Guard := .all [
  a.scope source,
  .check "§ 365a HGB ist seit dem 1. März 2023 in Kraft"
    (Moment.noLaterThan ⟨date("2023-03-01"),0⟩ a.asOf)]

structure Record where
  assessment : CompanyRegister.Assessment
  toOrder : Evidence
  transportPolicy : Evidence
  electronic : Evidence
  proofFunction : Evidence
  legitimationFunction : Evidence
  otherFunctionsEquivalent : Evidence
  authenticityAssured : Evidence
  integrityAssured : Evidence
  deriving Repr

def Record.equivalent (r : Record) : Guard := .all [
  applicable r.assessment equivalenceSource,
  .fact "Die Bezugsurkunde ist eine Transportversicherungspolice" r.transportPolicy [equivalenceSource],
  .fact "Die Police liegt als elektronische Aufzeichnung vor" r.electronic [equivalenceSource],
  .fact "Die Aufzeichnung erfüllt die Beweisfunktion der Transportversicherungspolice"
    r.proofFunction [equivalenceSource],
  .fact "Die Aufzeichnung ermöglicht den formellen Nachweis der Legitimation"
    r.legitimationFunction [equivalenceSource],
  .fact "Weitere Funktionen der Police, etwa Vorlage, Übertragung und Rückgabe, werden gleichwertig erfüllt"
    r.otherFunctionsEquivalent [equivalenceSource],
  .fact "Die Authentizität der Aufzeichnung bleibt gewahrt" r.authenticityAssured [equivalenceSource],
  .fact "Die Integrität der Aufzeichnung bleibt gewahrt" r.integrityAssured [equivalenceSource]]

def Record.asInstrument (r : Record) : Instrument :=
  { assessment := r.assessment, kind := .transportInsurancePolicy, toOrder := r.toOrder,
    medium := .electronic r.equivalent }

def Record.transferable (r : Record) : Guard := r.asInstrument.specifiedDocumentTransferable

inductive RegulatorySubject where
  | issuing | presentation | returnOfPolicy | transfer | subsequentEntry | other | unresolved
  deriving Repr

structure Regulation where
  assessment : CompanyRegister.Assessment
  issuedByJusticeMinistry : Evidence
  agreementInteriorMinistry : Evidence
  kind : RegulatorySubject
  deriving Repr

def Regulation.authorized (r : Regulation) : Guard := .all [
  applicable r.assessment regulationSource,
  .fact "Das zuständige Bundesjustizministerium erlässt die Rechtsverordnung" r.issuedByJusticeMinistry [regulationSource],
  .fact "Das zuständige Bundesinnenministerium hat sein Einvernehmen erklärt" r.agreementInteriorMinistry [regulationSource],
  match r.kind with
  | .issuing | .presentation | .returnOfPolicy | .transfer | .subsequentEntry => .top
  | .other => .bottom
  | .unresolved => .fact "Der Regelungsgegenstand liegt in der gesetzlichen Ermächtigung" .unknown [regulationSource]]

def Regulation.withoutBundesratConsent (r : Regulation) : Guard := r.authorized

end GermanLegalLean.HGB.ElectronicTransportPolicy
