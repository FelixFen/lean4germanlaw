import GermanLegalLean.Statutes.StGB.AttemptAndWithdrawal
import GermanLegalLean.Statutes.StGB.IntentMistakeAndCulpability
import GermanLegalLean.Statutes.StGB.OmissionAgencyAndParliament
import GermanLegalLean.Statutes.StGB.Participation
import GermanLegalLean.Statutes.StGB.SelfDefenceAndNecessity

namespace GermanLegalLean.StGB

def pinnedNormSet : String := "stgb-gii-xml-20260928220002"

def packages : List BGB.Package := [IntentMistakeAndCulpability.package, AttemptAndWithdrawal.package, Participation.package, OmissionAgencyAndParliament.package, SelfDefenceAndNecessity.package]

end GermanLegalLean.StGB
