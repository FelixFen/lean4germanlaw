import GermanLegalLean.Statutes.ProdHaftG.DamagesScope
import GermanLegalLean.Statutes.ProdHaftG.LiabilityAndDefences
import GermanLegalLean.Statutes.ProdHaftG.LimitationPeriods
import GermanLegalLean.Statutes.ProdHaftG.ManufacturerStatus
import GermanLegalLean.Statutes.ProdHaftG.ScopeAndTransitions

namespace GermanLegalLean.ProdHaftG

def pinnedNormSet : String := "prodhaftg-gii-xml-20261027220026"

def packages : List BGB.Package := [LiabilityAndDefences.package, ManufacturerStatus.package, DamagesScope.package, LimitationPeriods.package, ScopeAndTransitions.package]

end GermanLegalLean.ProdHaftG
