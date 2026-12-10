import GermanLegalLean.Statutes.BGB.PackageTravelCureCases
import GermanLegalLean.Statutes.BGB.PackageTravelLodgingCases

namespace GermanLegalLean.BGB.PackageTravelRemediesCases

def package : Package := ⟨"package-travel-remedies","Abhilfe, Ersatzleistungen und Beherbergung nach § 651k BGB",
  PackageTravelCureCases.cases ++ PackageTravelLodgingCases.cases⟩

end GermanLegalLean.BGB.PackageTravelRemediesCases
