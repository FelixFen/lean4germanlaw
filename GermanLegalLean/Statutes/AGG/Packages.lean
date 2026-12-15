import GermanLegalLean.Statutes.AGG.CivilNonDiscrimination
import GermanLegalLean.Statutes.AGG.Definitions
import GermanLegalLean.Statutes.AGG.EmployerDuties
import GermanLegalLean.Statutes.AGG.EmploymentProhibition
import GermanLegalLean.Statutes.AGG.RetaliationAndAssociations
import GermanLegalLean.Statutes.AGG.ScopeAndGoals

namespace GermanLegalLean.AGG

def pinnedNormSet : String := "agg-gii-xml-20260506175555"

def packages : List BGB.Package := [ScopeAndGoals.package, Definitions.package, EmploymentProhibition.package, EmployerDuties.package, CivilNonDiscrimination.package, RetaliationAndAssociations.package]

end GermanLegalLean.AGG
