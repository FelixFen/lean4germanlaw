import GermanLegalLean.Statutes.BGB.SuretyAgreement

namespace GermanLegalLean.BGB.SettlementAgreements

open SuretyAgreement (fact gap)
open PerformanceBreach (Occurrence)

abbrev mutualSettlementSource := "bgb.779.1.1.settlement-resolves-a-dispute-by-mutual-concessions"
abbrev mistakenBasisSource := "bgb.779.1.1.settlement-ineffective-if-material-assumed-fact-is-false"
abbrev realizationRiskSource := "bgb.779.2.1.uncertain-realization-counts-as-legal-uncertainty"

structure Relation where
  subject : String
  first : String
  second : String
  deriving BEq, Repr

def Relation.identified (r : Relation) : Bool :=
  !r.subject.isEmpty && !r.first.isEmpty && !r.second.isEmpty && r.first != r.second

def Relation.sameMatter (first second : Relation) : Bool :=
  first.subject == second.subject &&
    ((first.first == second.first && first.second == second.second) ||
      (first.first == second.second && first.second == second.first))

inductive PriorPosition where
  | legalDisagreement (relation : Relation) (evidence : Evidence)
  | legalUncertainty (relation : Relation) (evidence : Evidence)
  | insecureRealization (relation : Relation) (claim : String) (uncertainAtConclusion : Evidence)
  | noQualifyingDispute (complete : Evidence)
  | unknown | disputed
  deriving Repr

def PriorPosition.realizationUncertain (p : PriorPosition) (r : Relation) : Guard := match p with
  | .insecureRealization matter claim risk =>
    if !r.sameMatter matter || claim.isEmpty then
      gap realizationRiskSource "Unsichere Verwirklichung eines Anspruchs aus genau diesem Rechtsverhältnis"
    else fact realizationRiskSource "Die Verwirklichung des bezeichneten Anspruchs war bei Vergleichsschluss unsicher" risk
  | .noQualifyingDispute complete =>
    fact realizationRiskSource "Unsichere Anspruchsverwirklichung ist nach vollständiger Prüfung festgestellt" (absentEvidence complete)
  | .unknown => gap realizationRiskSource "Unsicherheit über die Verwirklichung des konkreten Anspruchs"
  | .disputed => fact realizationRiskSource "Unsicherheit der Anspruchsverwirklichung ist streitig" .disputed
  | _ => .bottom

def PriorPosition.qualifies (p : PriorPosition) (r : Relation) : Guard := match p with
  | .legalDisagreement matter proven | .legalUncertainty matter proven =>
    if r.sameMatter matter then
      fact mutualSettlementSource "Streit oder Ungewissheit über das bezeichnete Rechtsverhältnis bei Vertragsschluss" proven
    else gap mutualSettlementSource "Der Streit oder die Ungewissheit muss gerade dieses Rechtsverhältnis betreffen"
  | .unknown => gap mutualSettlementSource "Streit, Ungewissheit oder unsichere Verwirklichung eines bezeichneten Anspruchs"
  | .disputed => fact mutualSettlementSource "Kennzeichen des beigelegten Streits sind streitig" .disputed
  | .noQualifyingDispute complete =>
    fact mutualSettlementSource "Relevanter Streit oder Ungewissheit nach vollständiger Prüfung" (absentEvidence complete)
  | .insecureRealization .. => p.realizationUncertain r

structure Concession where
  agreement : String
  madeBy : String
  madeTo : String
  content : String
  legallyConcededToResolveThisMatter : Evidence := .unknown
  deriving Repr

def Concession.binding (p : Concession) (agreement party counterparty : String) : Guard :=
  if p.agreement != agreement || p.madeBy != party || p.madeTo != counterparty || p.content.isEmpty then
    gap mutualSettlementSource "Gegenseitiges Nachgeben durch die jeweils bezeichnete Partei in diesem Vertrag"
  else fact mutualSettlementSource "Die bezeichnete Partei gibt zur Beilegung des konkreten Streits tatsächlich nach"
    p.legallyConcededToResolveThisMatter

structure Bargain where
  identifier : String
  relation : Relation
  conclusion : Occurrence
  originalPosition : PriorPosition
  firstContribution : Concession
  secondContribution : Concession
  agreedToRemoveThisDispute : Evidence := .unknown
  versionApplies : Evidence := .unknown
  deriving Repr

def Bargain.isSettlement (b : Bargain) (asOf : Tick) : Guard := .all [
  .check "Konkreter Vergleichsvertrag und sein Rechtsverhältnis sind bezeichnet"
    (!b.identifier.isEmpty && b.relation.identified && !b.conclusion.name.isEmpty),
  b.conclusion.observed asOf "Vertrag über die Einigung wurde geschlossen" [mutualSettlementSource],
  fact mutualSettlementSource "Die verwendete Gesetzesfassung ist auf diese Einigung anwendbar" b.versionApplies,
  b.originalPosition.qualifies b.relation,
  b.firstContribution.binding b.identifier b.relation.first b.relation.second,
  b.secondContribution.binding b.identifier b.relation.second b.relation.first,
  fact mutualSettlementSource "Die konkrete vertragliche Einigung beseitigt gerade den Streit oder die Ungewissheit"
    b.agreedToRemoveThisDispute]

inductive RoleOfFact where
  | fixedByAgreement (proved : Evidence)
  | itselfDisputed (classification : Evidence)
  | notTakenAsFixed (classification : Evidence)
  | unknown | disputed
  deriving BEq, Repr

def RoleOfFact.fixedEvidence (p : RoleOfFact) : Evidence := match p with
  | .fixedByAgreement classification => classification
  | .itselfDisputed classification | .notTakenAsFixed classification => absentEvidence classification
  | .unknown => .unknown
  | .disputed => .disputed

structure BasisFact where
  agreement : String
  factId : String
  atConclusion : Tick
  role : RoleOfFact
  differsFromRealityAtConclusion : Evidence := .unknown
  noDisputeOrUncertaintyHadThePartiesKnown : Evidence := .unknown
  deriving BEq, Repr

private def joinEvidence (a b : Evidence) : Evidence :=
  if a == .unknown then b
  else if b == .unknown || a == b then a
  else .disputed

def BasisFact.mistakenBasis (f : BasisFact) (b : Bargain) (others : List BasisFact := []) : Guard :=
  if f.agreement != b.identifier || f.atConclusion != b.conclusion.atTime || f.factId.isEmpty then
    gap mistakenBasisSource "Als feststehend gesetzte Tatsache im konkreten Vertrag bei dessen Abschluss"
  else
    let sameFact := f :: others.filter (fun p =>
      p.agreement == f.agreement && p.atConclusion == f.atConclusion && p.factId == f.factId)
    let evidenceFor := fun p => sameFact.foldl (fun facts datum => joinEvidence facts (p datum)) .unknown
    .all [fact mistakenBasisSource "Der Inhalt des konkreten Vergleichs legt die Tatsache als feststehend zugrunde"
        (evidenceFor (·.role.fixedEvidence)),
      fact mistakenBasisSource "Die als feststehend zugrunde gelegte Tatsache weicht von der Wirklichkeit ab"
        (evidenceFor (·.differsFromRealityAtConclusion)),
      fact mistakenBasisSource "Bei Kenntnis der wirklichen Sachlage wäre der beigelegte Streit oder die Ungewissheit nicht entstanden"
        (evidenceFor (·.noDisputeOrUncertaintyHadThePartiesKnown))]

structure FactFile where
  premises : List BasisFact := []
  inquiryComplete : Evidence := .unknown
  deriving Repr

def FactFile.invalidUnder779 (f : FactFile) (b : Bargain) (asOf : Tick) : Guard :=
  let candidates := f.premises.filter (fun p => p.agreement == b.identifier && p.atConclusion == b.conclusion.atTime)
  let occurrences := (candidates.map (·.factId)).eraseDups.filterMap (fun id => candidates.find? (·.factId == id))
  let outside := if f.premises.any (fun p => p.agreement != b.identifier || p.atConclusion != b.conclusion.atTime) then
    gap mistakenBasisSource "Aktenzeichen und Abschlusszeit der abweichenden Belege"
  else .bottom
  .all [b.isSettlement asOf,
    .any (outside :: fact mistakenBasisSource "Mögliche weitere feststehende Tatsachengrundlage wurde geprüft"
      (absentEvidence f.inquiryComplete) :: occurrences.map (fun p => p.mistakenBasis b candidates))]

end GermanLegalLean.BGB.SettlementAgreements
