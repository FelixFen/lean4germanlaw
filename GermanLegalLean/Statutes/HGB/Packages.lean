import GermanLegalLean.Statutes.HGB.CommercialBusiness
import GermanLegalLean.Statutes.HGB.RegisteredMerchant
import GermanLegalLean.Statutes.HGB.AgriculturalMerchants
import GermanLegalLean.Statutes.HGB.RegisteredFirmReliance

namespace GermanLegalLean.HGB

def pinnedNormSet : String := "hgb-gii-xml-20261204-215503"

def packages : List BGB.Package := [CommercialBusiness.package, RegisteredMerchant.package, AgriculturalMerchants.package, RegisteredFirmReliance.package]

end GermanLegalLean.HGB
