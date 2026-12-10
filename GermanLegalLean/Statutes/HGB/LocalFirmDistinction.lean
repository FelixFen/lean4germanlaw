import GermanLegalLean.Statutes.HGB.FirmNameCriteria
import GermanLegalLean.Statutes.HGB.DomesticSeatRelocation

namespace GermanLegalLean.HGB.LocalFirmDistinction

open BGB.AvoidanceGrounds (Moment Observation)
open DomesticSeatRelocation (RegistryKind)

abbrev distinctionSource := "hgb.30.1.1.distinct-from-all-prior-local-registered-names"
abbrev namesakeSource := "hgb.30.2.1.distinguishing-addition-for-namesake"
abbrev branchSource := "hgb.30.3.1.distinguishing-addition-for-branch"
abbrev stateSource := "hgb.30.4.1.state-designation-joins-nearby-places"

structure Locality where
  place : String
  municipality : String
  land : String
  deriving BEq, Repr

structure LandDesignation where
  land : String
  first : Locality
  second : Locality
  neighbouring : Evidence
  issuedByCompetentGovernment : Evidence
  effective : Observation
  repealed : Observation
  deriving Repr

def LandDesignation.applies (d : LandDesignation) (first second : Locality) (atTime : Moment) : Guard := .all [
  .check "Die Landesbestimmung betrifft beide geprüften Orte oder Gemeinden desselben Landes"
    (d.land == first.land && d.land == second.land &&
      ((d.first == first && d.second == second) || (d.first == second && d.second == first))),
  .fact "Die Orte oder Gemeinden sind benachbart" d.neighbouring [stateSource],
  .fact "Die Bestimmung geht auf die zuständige Landesregierung zurück"
    d.issuedByCompetentGovernment [stateSource],
  d.effective.seen atTime "Die Bestimmung gilt am Prüfzeitpunkt" [stateSource],
  .deny (d.repealed.seen atTime "Die Bestimmung ist am Prüfzeitpunkt bereits außer Kraft" [stateSource])]

inductive TerritorialRelation where
  | designated (rule : LandDesignation)
  | separate
  | unresolved
  deriving Repr

def TerritorialRelation.expands (relation : TerritorialRelation) (first second : Locality) (atTime : Moment) : Guard :=
  match relation with
  | .designated rule => rule.applies first second atTime
  | .separate => .bottom
  | .unresolved => .fact "Eine wirksame Bestimmung der Landesregierung für diese Gebiete ist ungeklärt" .unknown [stateSource]

def TerritorialRelation.sameLocality (relation : TerritorialRelation)
    (first second : Locality) (atTime : Moment) : Guard := .any [
  .check "Die Firmen gehören zum selben Ort oder zur selben Gemeinde"
    (first.land == second.land &&
      ((!first.place.isEmpty && first.place == second.place) ||
       (!first.municipality.isEmpty && first.municipality == second.municipality))),
  relation.expands first second atTime]

structure PersonalName where
  givenNames : String
  surname : String
  deriving BEq, Repr

structure NameProposal where
  candidate : FirmNameCriteria.FirmCandidate
  locality : Locality
  baseName : String
  namesUsed : Option PersonalName := none
  branch : Bool := false
  qualifyingAddition : Evidence := .no
  deriving Repr

structure Comparison where
  firm : String
  holder : String
  locality : Locality
  territorial : TerritorialRelation
  register : RegistryKind
  registered : Observation
  stillExists : Evidence
  clearlyDifferent : Evidence
  namesUsed : Option PersonalName := none
  deriving Repr

def Comparison.priorLocalEntry (c : Comparison) (p : NameProposal) (source : String) : Guard := .all [
  .check "Es handelt sich um eine andere bezeichnete Firma in einem erfassten Register"
    (c.holder != p.candidate.legalHolder && !c.holder.isEmpty && !c.firm.isEmpty),
  c.register.relevant source,
  c.territorial.sameLocality p.locality c.locality p.candidate.assessment.asOf,
  c.registered.seen p.candidate.assessment.asOf "Die andere Firma ist im Vergleichszeitpunkt bereits eingetragen" [source],
  .fact "Die eingetragene Firma besteht weiterhin" c.stillExists [source]]

def Comparison.distinguishes (c : Comparison) (p : NameProposal) (source : String) : Guard := .all [
  .check "Die angemeldete Gesamtfirma lautet anders als die eingetragene Firma" (p.candidate.firm != c.firm),
  .fact "Die Gesamtfirmen sind nach ihrem prägenden Eindruck deutlich unterscheidbar"
    c.clearlyDifferent [source]]

def Comparison.needsNamesakeAddition (c : Comparison) (p : NameProposal) : Guard := .all [
  p.candidate.scope namesakeSource, c.priorLocalEntry p namesakeSource,
  (match c.register with
   | .commercial => .top
   | .unresolved => .fact "Der andere Kaufmann ist im Handelsregister eingetragen" .unknown [namesakeSource]
   | _ => .bottom),
  .check "Beide Kaufleute verwenden dieselben Vornamen und denselben Familiennamen als Firma"
    (p.namesUsed.isSome && p.namesUsed == c.namesUsed)]

def Comparison.needsBranchAddition (c : Comparison) (p : NameProposal) : Guard := .all [
  p.candidate.scope branchSource, c.priorLocalEntry p branchSource,
  .check "Am Ort der neuen Zweigniederlassung besteht bereits eine Firma gleichen Wortlauts"
    (p.branch && p.baseName == c.firm)]

def Comparison.hasAddition (c : Comparison) (p : NameProposal) (source : String) : Guard := .all [
  .check "Die Gesamtfirma enthält eine zusätzliche Angabe gegenüber der Ausgangsfirma"
    (!p.baseName.isEmpty && p.candidate.firm != p.baseName),
  .fact "Die zusätzliche Angabe ist ein Bestandteil der angemeldeten Firma" p.qualifyingAddition [source],
  c.distinguishes p source]

structure Review where
  proposal : NameProposal
  comparisons : List Comparison
  registerSearchComplete : Evidence := .unknown
  deriving Repr

def Review.distinctFromAllLocalEntries (r : Review) : Guard := .all [
  r.proposal.candidate.scope distinctionSource,
  .all (r.comparisons.map fun prior =>
    .any [.deny (prior.priorLocalEntry r.proposal distinctionSource), prior.distinguishes r.proposal distinctionSource]),
  match r.registerSearchComplete with
  | .yes => .top
  | .disputed => .fact "Vollständigkeit der Suche in den einschlägigen Registern ist streitig" .disputed [distinctionSource]
  | _ => .fact "Die Suche nach weiteren örtlichen Voreintragungen ist noch offen" .unknown [distinctionSource]]

def Comparison.namesakeAdditionSuffices (c : Comparison) (p : NameProposal) : Guard :=
  .all [c.needsNamesakeAddition p, c.hasAddition p namesakeSource]

def Comparison.branchAdditionSuffices (c : Comparison) (p : NameProposal) : Guard :=
  .all [c.needsBranchAddition p, c.hasAddition p branchSource]

end GermanLegalLean.HGB.LocalFirmDistinction
