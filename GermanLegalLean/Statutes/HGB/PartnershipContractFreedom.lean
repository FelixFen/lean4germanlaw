import GermanLegalLean.Statutes.HGB.GeneralPartnership

namespace GermanLegalLean.HGB.PartnershipContractFreedom

open BGB.AvoidanceGrounds (Observation)

abbrev departureSource := "hgb.108.1.partnership-agreement-may-depart-from-internal-rules"
abbrev mandatorySource := "hgb.108.1.mandatory-law-limits-departure"

structure Clause where
  companyId : String
  provision : Nat
  differsFromRule : Evidence
  partOfAgreement : Evidence
  effective : Observation
  mandatoryLawPrecludesDeparture : Evidence
  deriving Repr

def Clause.withinTitle (c : Clause) : Guard :=
  .check "Die Vorschrift gehört zum Zweiten Titel des OHG-Abschnitts (§§ 108 bis 122)"
    (108 ≤ c.provision && c.provision ≤ 122)

def Clause.concreteDeparture (c : Clause) (company : GeneralPartnership.Company) : Guard := .all [
  company.isGeneralPartnership,
  .check "Die Vertragsbestimmung betrifft dieselbe Gesellschaft"
    (!c.companyId.isEmpty && c.companyId == company.business.business.id),
  c.withinTitle,
  c.effective.seen company.business.atTime "Die Vertragsregelung ist bis zum Prüfzeitpunkt in Kraft getreten" [departureSource],
  .fact "Die Regelung ist Bestandteil des Gesellschaftsvertrags" c.partOfAgreement [departureSource],
  .fact "Die Vertragsregelung weicht von der bezeichneten Gesetzesregel ab" c.differsFromRule [departureSource]]

def Clause.mandatoryLimit (c : Clause) (company : GeneralPartnership.Company) : Guard := .all [
  c.concreteDeparture company,
  .fact "Das Gesetz schließt die konkrete Abweichung aus" c.mandatoryLawPrecludesDeparture [mandatorySource]]

def Clause.appliesUnder108 (c : Clause) (company : GeneralPartnership.Company) : Guard := .all [
  c.concreteDeparture company,
  .deny (c.mandatoryLimit company)]

end GermanLegalLean.HGB.PartnershipContractFreedom
