import GermanLegalLean.Statutes.BDSG.ScopePublicVideo
import GermanLegalLean.Statutes.BDSG.DataProtectionOfficers
import GermanLegalLean.Statutes.BDSG.SpecialEmployment
import GermanLegalLean.Statutes.BDSG.RightsRestrictions
import GermanLegalLean.Statutes.BDSG.CreditScoringAutomated
import GermanLegalLean.Statutes.BDSG.SupervisionSanctions

namespace GermanLegalLean.BDSG

def pinnedNormSet : String := "bdsg-gii-xml-20261119215526"

def packages : List BGB.Package := [ScopePublicVideo.package, DataProtectionOfficers.package, SpecialEmployment.package, RightsRestrictions.package, CreditScoringAutomated.package, SupervisionSanctions.package]

end GermanLegalLean.BDSG
