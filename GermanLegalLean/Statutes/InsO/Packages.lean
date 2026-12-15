import GermanLegalLean.Statutes.BGB.Package
import GermanLegalLean.Statutes.InsO.OpeningGroundsCourt
import GermanLegalLean.Statutes.InsO.InsolvencyApplication
import GermanLegalLean.Statutes.InsO.PreliminaryProcedure
import GermanLegalLean.Statutes.InsO.OpeningEffects
import GermanLegalLean.Statutes.InsO.EstateAndClaims
import GermanLegalLean.Statutes.InsO.AdministratorDispositions

namespace GermanLegalLean.InsO

def pinnedNormSet : String := "inso-gii-xml-20261204215518"

def packages : List BGB.Package := [OpeningGroundsCourt.package, InsolvencyApplication.package, PreliminaryProcedure.package, OpeningEffects.package, EstateAndClaims.package, AdministratorDispositions.package]

end GermanLegalLean.InsO
