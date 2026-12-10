import GermanLegalLean.Statutes.HGB.CompanyRegister

namespace GermanLegalLean.HGB.DependentAgentMinimum

abbrev dependencySource := "hgb.92a.1.1.single-principal-agent"
abbrev regulationSource := "hgb.92a.1.1.protective-minimum-ordinance"
abbrev bindingSource := "hgb.92a.1.2.nonwaivable-minimum"
abbrev networkSource := "hgb.92a.2.1.connected-insurers"
abbrev allocationSource := "hgb.92a.2.2.debtor-allocation"
abbrev recourseSource := "hgb.92a.2.2.internal-recourse"

structure Network where
  insurers : List String
  insuranceMandateForEach : Evidence
  sameInsuranceGroup : Evidence
  organisationalCommunity : Evidence
  linkedTermination : Evidence
  deriving Repr

inductive Allocation where
  | joint | apportioned (parts : List (String × Nat)) | sole (insurer : String)
  deriving Repr

structure Ordinance where
  justiceMinistry : Evidence
  agreementEconomicsMinistry : Evidence
  heardAgentAssociations : Evidence
  heardPrincipalAssociations : Evidence
  protectsNecessarySocialEconomicNeeds : Evidence
  effectiveAndApplicable : Evidence
  allocation : Option Allocation
  internalRecourse : Evidence
  deriving Repr

inductive ProposedTerm where
  | excludesMinimum | restrictsMinimum | meetsOrExceedsMinimum | unresolved
  deriving Repr

structure Review where
  assessment : CompanyRegister.Assessment
  commercialAgent : Evidence
  exclusivityByContract : Evidence
  otherPrincipalsImpossibleGivenWork : Evidence
  network : Option Network
  ordinance : Ordinance
  term : ProposedTerm
  deriving Repr

def Review.scope (r : Review) : Guard := .all [
  r.assessment.scope dependencySource, .fact "Ein Handelsvertretervertrag besteht" r.commercialAgent [dependencySource]]

def Review.singlePrincipal (r : Review) : Guard := .all [
  r.scope,
  .any [.fact "Der Vertrag untersagt die Tätigkeit für weitere Unternehmer" r.exclusivityByContract [dependencySource],
        .fact "Art und Umfang der verlangten Tätigkeit lassen weitere Vertretungen tatsächlich nicht zu"
          r.otherPrincipalsImpossibleGivenWork [dependencySource]]]

def Review.connectedInsuranceMandates (r : Review) : Guard :=
  match r.network with
  | none => .bottom
  | some n => .all [
    r.scope,
    .check "Mindestens zwei verschiedene Versicherer sind bestimmt"
      (n.insurers.length >= 2 && n.insurers.eraseDups.length == n.insurers.length &&
       n.insurers.all (fun name => !name.isEmpty)),
    .fact "Die Versicherungsvertreterin ist für jeden dieser Versicherer mit Vermittlung oder Abschluss betraut"
      n.insuranceMandateForEach [networkSource],
    .any [.fact "Die Versicherer gehören zu einem Versicherungskonzern" n.sameInsuranceGroup [networkSource],
          .fact "Zwischen ihnen besteht eine Organisationsgemeinschaft" n.organisationalCommunity [networkSource]],
    .fact "Das Ende eines Vertragsverhältnisses würde im Zweifel zum Ende der übrigen führen"
      n.linkedTermination [networkSource]]

def Review.maySetMinimum (r : Review) : Guard := .all [
  .any [r.singlePrincipal,r.connectedInsuranceMandates],
  .fact "Das Bundesministerium der Justiz handelt im Verordnungsweg" r.ordinance.justiceMinistry [regulationSource],
  .fact "Einvernehmen mit dem nach der Prüffassung zuständigen Wirtschaftsministerium besteht"
    r.ordinance.agreementEconomicsMinistry [regulationSource],
  .fact "Verbände der Handelsvertreter wurden angehört" r.ordinance.heardAgentAssociations [regulationSource],
  .fact "Verbände der Unternehmer wurden angehört" r.ordinance.heardPrincipalAssociations [regulationSource],
  .fact "Die Untergrenze dient den notwendigen sozialen und wirtschaftlichen Bedürfnissen der erfassten Vertretergruppe"
    r.ordinance.protectsNecessarySocialEconomicNeeds [regulationSource]]

def Review.minimumApplies (r : Review) : Guard := .all [
  r.maySetMinimum,
  .fact "Eine wirksame Verordnung setzt die Untergrenze für die betroffene Leistung und Gruppe fest"
    r.ordinance.effectiveAndApplicable [bindingSource]]

def Review.contractualReductionBarred (r : Review) : Guard := .all [
  r.minimumApplies,
  match r.term with
  | .excludesMinimum | .restrictsMinimum => .top
  | .meetsOrExceedsMinimum => .bottom
  | .unresolved => .fact "Auswirkung der Klausel auf die festgesetzte Leistung ist ungeklärt" .unknown [bindingSource]]

def Allocation.matches (allocation : Allocation) (insurers : List String) : Bool :=
  match allocation with
  | .joint => true
  | .sole insurer => insurers.contains insurer
  | .apportioned parts =>
    let names := parts.map Prod.fst
    names.length == insurers.length && names.eraseDups.length == names.length &&
      insurers.all names.contains && parts.all (fun p => p.2 > 0) && (parts.map Prod.snd).sum == 10000

def Review.regulatedLiability (r : Review) : Guard := .all [
  r.connectedInsuranceMandates,r.minimumApplies,
  match r.network, r.ordinance.allocation with
  | some n, some allocation => .check "Die angeordnete Schuldnerverteilung betrifft die vertretenen Versicherer"
      (allocation.matches n.insurers)
  | _, _ => .bottom]

def Review.regulatedRecourse (r : Review) : Guard := .all [
  r.connectedInsuranceMandates,r.minimumApplies,
  .fact "Die Verordnung bestimmt den internen Ausgleich zwischen den Versicherern"
    r.ordinance.internalRecourse [recourseSource]]

end GermanLegalLean.HGB.DependentAgentMinimum
