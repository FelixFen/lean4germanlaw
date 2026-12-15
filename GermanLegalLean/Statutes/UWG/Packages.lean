import GermanLegalLean.Statutes.BGB.Package
import GermanLegalLean.Statutes.UWG.ScopeAndDefinitions
import GermanLegalLean.Statutes.UWG.GeneralClauseAndBreach
import GermanLegalLean.Statutes.UWG.CompetitorConduct
import GermanLegalLean.Statutes.UWG.MisleadingActs
import GermanLegalLean.Statutes.UWG.MisleadingOmission
import GermanLegalLean.Statutes.UWG.UnreasonableHarassment
import GermanLegalLean.Statutes.UWG.ClaimsAndProfitSkimming

namespace GermanLegalLean.UWG

def pinnedNormSet : String := "uwg-gii-xml-20261119215525"

def packages : List BGB.Package := [ScopeAndDefinitions.package, GeneralClauseAndBreach.package, CompetitorConduct.package, MisleadingActs.package, MisleadingOmission.package, UnreasonableHarassment.package, ClaimsAndProfitSkimming.package]

end GermanLegalLean.UWG
