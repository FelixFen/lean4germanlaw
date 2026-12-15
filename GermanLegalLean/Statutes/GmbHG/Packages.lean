import GermanLegalLean.Statutes.BGB.Package
import GermanLegalLean.Statutes.GmbHG.CapitalChanges
import GermanLegalLean.Statutes.GmbHG.CapitalMaintenance
import GermanLegalLean.Statutes.GmbHG.DissolutionAndLiquidation
import GermanLegalLean.Statutes.GmbHG.FormationAndCapital
import GermanLegalLean.Statutes.GmbHG.ManagingDirectors
import GermanLegalLean.Statutes.GmbHG.ShareholderMeetings
import GermanLegalLean.Statutes.GmbHG.SharesAndContributions

namespace GermanLegalLean.GmbHG

def pinnedNormSet : String := "gmbh-gii-xml-20261202215516"

def packages : List BGB.Package := [FormationAndCapital.package, SharesAndContributions.package, CapitalMaintenance.package, ManagingDirectors.package, ShareholderMeetings.package, CapitalChanges.package, DissolutionAndLiquidation.package]

end GermanLegalLean.GmbHG
