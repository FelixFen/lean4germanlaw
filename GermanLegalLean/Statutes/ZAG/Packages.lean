import GermanLegalLean.Statutes.ZAG.DefinitionsAndScope
import GermanLegalLean.Statutes.ZAG.Licensing
import GermanLegalLean.Statutes.ZAG.OngoingDutiesAndIncidents
import GermanLegalLean.Statutes.ZAG.OwnFundsAndSafeguarding
import GermanLegalLean.Statutes.ZAG.RefusalAndExpiry
import GermanLegalLean.Statutes.ZAG.SupervisionMeasures

namespace GermanLegalLean.ZAG

def pinnedNormSet : String := "zag-gii-xml-20260702-215526"

def packages : List BGB.Package := [DefinitionsAndScope.package, Licensing.package, RefusalAndExpiry.package, OwnFundsAndSafeguarding.package, SupervisionMeasures.package, OngoingDutiesAndIncidents.package]

end GermanLegalLean.ZAG
