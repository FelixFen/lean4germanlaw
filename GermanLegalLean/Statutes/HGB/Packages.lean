import GermanLegalLean.Statutes.HGB.CommercialBusiness
import GermanLegalLean.Statutes.HGB.RegisteredMerchant

namespace GermanLegalLean.HGB

def pinnedNormSet : String := "hgb-gii-xml-20261204-215503"

def packages : List BGB.Package := [CommercialBusiness.package, RegisteredMerchant.package]

end GermanLegalLean.HGB
