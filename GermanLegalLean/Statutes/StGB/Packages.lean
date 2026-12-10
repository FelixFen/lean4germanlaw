import GermanLegalLean.Statutes.StGB.AttemptAndWithdrawal
import GermanLegalLean.Statutes.StGB.IntentMistakeAndCulpability
import GermanLegalLean.Statutes.StGB.SelfDefenceAndNecessity

namespace GermanLegalLean.StGB

def pinnedNormSet : String := "stgb-gii-xml-20260928220002"

def packages : List BGB.Package := [IntentMistakeAndCulpability.package, AttemptAndWithdrawal.package, SelfDefenceAndNecessity.package]

end GermanLegalLean.StGB
