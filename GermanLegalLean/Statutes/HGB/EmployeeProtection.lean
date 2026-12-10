import GermanLegalLean.Statutes.HGB.CommercialEmployeeTerms

namespace GermanLegalLean.HGB.EmployeeProtection

abbrev healthSource := "hgb.62.1.1.workplace-health"
abbrev decencySource := "hgb.62.1.1.morals-and-decency"
abbrev householdSource := "hgb.62.2.1.household-protection"
abbrev damagesSource := "hgb.62.3.1.personal-injury-remedies"
abbrev waiverSource := "hgb.62.4.1.advance-waiver"

inductive WorkplaceMeasure where
  | equipPremises | maintainPremises | equipInstallations | maintainInstallations
  | provideEquipment | maintainEquipment | regulateOperations | regulateWorkingTime | privateLeisure
  deriving BEq, Repr

inductive HouseholdMeasure where
  | accommodation | sleepingQuarters | catering | workingTime | restTime | privatePurchases
  deriving BEq, Repr

inductive Interest where
  | health | decencyAndMorals | religion | economicConvenience
  deriving BEq, Repr

inductive Measure where
  | workplace (action : WorkplaceMeasure) | domestic (action : HouseholdMeasure)
  deriving Repr

inductive ContractTerm where
  | advanceExclusion | advanceRestriction | subsequentSettlement | additionalProtection | none
  deriving BEq, Repr

inductive Loss where
  | impairedEarningsOrAdvancement | diminishedCapacityOrExtraNeeds
  | deathBurialMaintenanceOrBereavement | statutoryServicesToThirdParty | ordinaryProperty
  deriving BEq, Repr

structure Review where
  employee : CommercialEmployeeTerms.Relationship
  measure : Measure
  interest : Interest
  neededForInterest : Evidence
  feasibleInOperation : Evidence
  admittedToHousehold : Evidence
  protectionProvided : Evidence
  lifeOrHealthInjuryCaused : Evidence
  otherwiseLiableForDamages : Evidence
  loss : Loss
  injuredPartyContributed : Evidence
  term : ContractTerm
  deriving Repr

def Review.workplaceMeasure (r : Review) : Guard :=
  match r.measure with
  | .workplace action => .check "Die Maßnahme betrifft Räume, Betriebsmittel, Betriebsablauf oder Arbeitszeit"
      (action != .privateLeisure)
  | .domestic _ => .check "Betriebliche Maßnahme" false

def Review.workplaceHealth (r : Review) : Guard := .all [
  r.employee.qualifies,r.workplaceMeasure,
  .check "Die Gefahr betrifft die Gesundheit" (r.interest == .health),
  .fact "Die Maßnahme schützt vor der konkret festgestellten Gefahr" r.neededForInterest [healthSource],
  .fact "Die Natur des Betriebs gestattet den Gesundheitsschutz in dieser Form" r.feasibleInOperation [healthSource]]

def Review.workplaceDecency (r : Review) : Guard := .all [
  r.employee.qualifies,r.workplaceMeasure,
  .check "Es geht um gute Sitten und Anstand" (r.interest == .decencyAndMorals),
  .fact "Die Maßnahme ist hierfür im Betrieb erforderlich" r.neededForInterest [decencySource]]

def Review.domesticProtection (r : Review) : Guard := .all [
  r.employee.qualifies,
  .fact "Der Gehilfe wurde in die häusliche Gemeinschaft aufgenommen" r.admittedToHousehold [householdSource],
  match r.measure with
  | .domestic action => .check "Wohn- und Schlafraum, Verpflegung, Arbeits- oder Erholungszeit betroffen"
      (action != .privatePurchases)
  | .workplace _ => .check "Maßnahme innerhalb des Haushalts" false,
  .check "Die Maßnahme betrifft Gesundheit, Sittlichkeit oder Religion"
    ([Interest.health,.decencyAndMorals,.religion].contains r.interest),
  .fact "Die Einrichtung oder Anordnung ist in diesem Haushalt für das Schutzgut erforderlich" r.neededForInterest [householdSource]]

def Review.duty (r : Review) : Guard := .any [r.workplaceHealth,r.workplaceDecency,r.domesticProtection]

def Review.injuryRules (r : Review) : Guard := .all [
  r.duty, .check "Verletzung einer lebens- oder gesundheitsbezogenen Schutzpflicht" (r.interest == .health),
  .deny (.fact "Der Prinzipal hat den geschuldeten Schutz gewährleistet" r.protectionProvided [damagesSource]),
  .fact "Das Unterbleiben hat Leben oder Gesundheit des Gehilfen verletzt" r.lifeOrHealthInjuryCaused [damagesSource],
  .fact "Die Ersatzpflicht ist dem Grunde nach gegeben, einschließlich etwaiger Haftungsprivilegien"
    r.otherwiseLiableForDamages [damagesSource],
  .check "Die Schadensposition fällt unter die entsprechende Anwendung der §§ 842 bis 845 BGB"
    (r.loss != .ordinaryProperty)]

def Review.thirdPartyContribution (r : Review) : Guard := .all [
  r.injuryRules, .check "Es geht um einen Drittschaden nach §§ 844 oder 845 BGB"
    ([Loss.deathBurialMaintenanceOrBereavement,.statutoryServicesToThirdParty].contains r.loss),
  .fact "Ein Verschulden des Verletzten hat an diesem Drittschaden mitgewirkt" r.injuredPartyContributed [damagesSource]]

def Review.advanceWaiverIneffective (r : Review) : Guard := .all [
  r.duty, .check "Der Vertrag hebt eine Schutzpflicht im Voraus auf oder beschränkt sie"
    ([ContractTerm.advanceExclusion,.advanceRestriction].contains r.term)]

end GermanLegalLean.HGB.EmployeeProtection
