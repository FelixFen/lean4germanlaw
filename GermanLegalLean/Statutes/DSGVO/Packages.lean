import GermanLegalLean.Statutes.BGB.Package
import GermanLegalLean.Statutes.DSGVO.Definitions
import GermanLegalLean.Statutes.DSGVO.PrinciplesAndLawfulness
import GermanLegalLean.Statutes.DSGVO.ConsentAndSpecialCategories
import GermanLegalLean.Statutes.DSGVO.InformationAndAccess
import GermanLegalLean.Statutes.DSGVO.ErasureAndObjection
import GermanLegalLean.Statutes.DSGVO.SecurityBreachAndDpia

namespace GermanLegalLean.DSGVO

def pinnedNormSet : String := "dsgvo-oj-l119-fmx4-20160504"

def packages : List BGB.Package := [Definitions.package, PrinciplesAndLawfulness.package, ConsentAndSpecialCategories.package, InformationAndAccess.package, ErasureAndObjection.package, SecurityBreachAndDpia.package]

end GermanLegalLean.DSGVO
