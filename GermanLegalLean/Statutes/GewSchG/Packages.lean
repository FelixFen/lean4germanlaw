import GermanLegalLean.Statutes.GewSchG.ClaimBasis
import GermanLegalLean.Statutes.GewSchG.OrderCatalogue
import GermanLegalLean.Statutes.GewSchG.DwellingClaim
import GermanLegalLean.Statutes.GewSchG.DwellingLimits
import GermanLegalLean.Statutes.GewSchG.CriminalLiability
import GermanLegalLean.Statutes.GewSchG.ScopeCoordination

namespace GermanLegalLean.GewSchG

def pinnedNormSet : String := "gewschg-gii-xml-20260904215504"

def packages : List BGB.Package := [ClaimBasis.package, OrderCatalogue.package, DwellingClaim.package, DwellingLimits.package, CriminalLiability.package, ScopeCoordination.package]

end GermanLegalLean.GewSchG
