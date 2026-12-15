import GermanLegalLean.Statutes.ZPO.AuthorisedRepresentatives
import GermanLegalLean.Statutes.ZPO.Commencement
import GermanLegalLean.Statutes.ZPO.CostsBasic
import GermanLegalLean.Statutes.ZPO.LegalAid
import GermanLegalLean.Statutes.ZPO.PartyCapacity
import GermanLegalLean.Statutes.ZPO.Restoration
import GermanLegalLean.Statutes.ZPO.SecurityForCosts
import GermanLegalLean.Statutes.ZPO.Service

namespace GermanLegalLean.ZPO

def pinnedNormSet : String := "zpo-gii-xml-20261130215505"

def packages : List BGB.Package := [PartyCapacity.package, AuthorisedRepresentatives.package, CostsBasic.package, SecurityForCosts.package, LegalAid.package, Service.package, Restoration.package, Commencement.package]

end GermanLegalLean.ZPO
