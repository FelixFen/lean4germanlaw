import GermanLegalLean.Statutes.KSchG.ComplaintDeadlines
import GermanLegalLean.Statutes.KSchG.MassDismissalNotification
import GermanLegalLean.Statutes.KSchG.ScopeApplication
import GermanLegalLean.Statutes.KSchG.SeveranceDissolution
import GermanLegalLean.Statutes.KSchG.SocialJustification
import GermanLegalLean.Statutes.KSchG.WorksCouncilProtection

namespace GermanLegalLean.KSchG

def pinnedNormSet : String := "kschg-gii-xml-20260506174759"

def packages : List BGB.Package := [SocialJustification.package, ComplaintDeadlines.package, SeveranceDissolution.package, WorksCouncilProtection.package, MassDismissalNotification.package, ScopeApplication.package]

end GermanLegalLean.KSchG
