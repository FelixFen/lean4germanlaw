import GermanLegalLean.Statutes.BGB.Package

namespace GermanLegalLean.ZPO.SecurityForCosts

open BGB (Branch Package PackageCase)

abbrev kindSource := "zpo.108.1.1.court-determines-kind-and-amount-of-security"
abbrev defaultSource := "zpo.108.1.2.default-guarantee-or-deposit-if-no-determination"
abbrev returnDeadlineSource := "zpo.109.1.1.deadline-for-consent-to-return"
abbrev returnOrderSource := "zpo.109.2.1.return-ordered-after-deadline-absent-claim"
abbrev dutySource := "zpo.110.1.1.security-for-costs-for-non-eu-claimant-on-demand"
abbrev assetsExceptionSource := "zpo.110.2.3.no-security-if-sufficient-domestic-assets"
abbrev laterSource := "zpo.111.1.later-security-if-prerequisites-arise-during-case"
abbrev amountSource := "zpo.112.1.1.court-sets-amount-of-security"
abbrev probableSource := "zpo.112.2.1.probable-defendant-costs-as-basis"
abbrev furtherSource := "zpo.112.3.1.further-security-if-first-insufficient"
abbrev deadlineSource := "zpo.113.1.court-sets-deadline-for-security"
abbrev expirySource := "zpo.113.2.claim-deemed-withdrawn-if-security-not-given"

structure SecurityCase where
  person : String
  securityOrdered : Evidence := .unknown
  courtDeterminedKindAndAmount : Evidence := .unknown
  defaultPerformanceAsDescribed : Evidence := .unknown
  reasonForSecurityGone : Evidence := .unknown
  returnApplicationMade : Evidence := .unknown
  returnDeadlineExpired : Evidence := .unknown
  claimFilingProven : Evidence := .unknown
  claimantResidenceOutsideEUorEEA : Evidence := .unknown
  defendantDemandsSecurity : Evidence := .unknown
  domesticAssetsSufficient : Evidence := .unknown
  otherSecurityException : Evidence := .unknown
  prerequisitesAriseLater : Evidence := .unknown
  undisputedPartCoversCosts : Evidence := .unknown
  courtSetsAmount : Evidence := .unknown
  probableDefendantCosts : Nat := 0
  securityNowInsufficient : Evidence := .unknown
  courtSetSecurityDeadline : Evidence := .unknown
  defendantAppliesAfterExpiry : Evidence := .unknown
  decisionTick : Tick := 0
  securityProvidedTick : Option Tick := none
  deriving Repr

def SecurityCase.securityNotProvided (s : SecurityCase) : Bool :=
  s.securityProvidedTick.elim true (fun t => s.decisionTick < t)

def SecurityCase.courtDetermination (s : SecurityCase) : Guard := .all [
  .fact "Eine prozessuale Sicherheit ist zu bestellen" s.securityOrdered [kindSource],
  .fact "Das Gericht bestimmt Art und Höhe der Sicherheit nach freiem Ermessen" s.courtDeterminedKindAndAmount [kindSource]]

def SecurityCase.defaultPerformance (s : SecurityCase) : Guard := .all [
  .deny (.fact "Das Gericht hat eine Bestimmung getroffen oder die Parteien haben ein anderes vereinbart" s.courtDeterminedKindAndAmount [defaultSource]),
  .fact "Die Leistung erfolgt durch die bezeichnete Bürgschaft oder Hinterlegung" s.defaultPerformanceAsDescribed [defaultSource]]

def SecurityCase.returnDeadline (s : SecurityCase) : Guard := .all [
  .fact "Die Veranlassung für die Sicherheitsleistung ist weggefallen" s.reasonForSecurityGone [returnDeadlineSource],
  .fact "Die Rückgabe wird beantragt" s.returnApplicationMade [returnDeadlineSource]]

def SecurityCase.returnOrdered (s : SecurityCase) : Guard := .all [
  .fact "Die Frist zur Einwilligung oder Klageerhebung ist abgelaufen" s.returnDeadlineExpired [returnOrderSource],
  .fact "Die Rückgabe wird beantragt" s.returnApplicationMade [returnOrderSource],
  .deny (.fact "Die Erhebung der Klage ist nachgewiesen" s.claimFilingProven [returnOrderSource])]

def SecurityCase.costsSecurityDuty (s : SecurityCase) : Guard := .all [
  .check "Der Kläger ist bezeichnet" !s.person.isEmpty,
  .fact "Der Kläger hat seinen gewöhnlichen Aufenthalt nicht in einem EU- oder EWR-Staat" s.claimantResidenceOutsideEUorEEA [dutySource],
  .fact "Der Beklagte verlangt Sicherheit wegen der Prozesskosten" s.defendantDemandsSecurity [dutySource],
  .deny (.fact "Der Kläger besitzt im Inland zur Deckung hinreichende Grundvermögen oder dinglich gesicherte Forderungen" s.domesticAssetsSufficient [assetsExceptionSource]),
  .deny (.fact "Ein sonstiger Ausschlusstatbestand des § 110 Abs. 2 liegt vor" s.otherSecurityException [assetsExceptionSource])]

def SecurityCase.assetsException (s : SecurityCase) : Guard := .all [
  .fact "Der Kläger besitzt im Inland zur Deckung der Prozesskosten hinreichendes Grundvermögen oder dinglich gesicherte Forderungen" s.domesticAssetsSufficient [assetsExceptionSource]]

def SecurityCase.laterSecurity (s : SecurityCase) : Guard := .all [
  .fact "Die Voraussetzungen treten erst im Laufe des Rechtsstreits ein" s.prerequisitesAriseLater [laterSource],
  .deny (.fact "Ein zur Deckung ausreichender Teil des Anspruchs ist unbestritten" s.undisputedPartCoversCosts [laterSource])]

def SecurityCase.amountSet (s : SecurityCase) : Guard := .all [
  .fact "Die Höhe wird gerichtlich festgesetzt" s.courtSetsAmount [amountSource],
  .check "Ein voraussichtlicher Prozesskostenbetrag ist als Eingabe positiv" (s.probableDefendantCosts > 0)]

def SecurityCase.probableBasis (s : SecurityCase) : Guard := .all [
  .fact "Zugrunde zu legen ist der Betrag, den der Beklagte wahrscheinlich aufzuwenden haben wird" s.courtSetsAmount [probableSource]]

def SecurityCase.furtherSecurity (s : SecurityCase) : Guard := .all [
  .fact "Die geleistete Sicherheit reicht nicht mehr hin" s.securityNowInsufficient [furtherSource],
  .deny (.fact "Ein zur Deckung ausreichender Teil des Anspruchs ist unbestritten" s.undisputedPartCoversCosts [furtherSource])]

def SecurityCase.deadlineSet (s : SecurityCase) : Guard := .all [
  .fact "Das Gericht ordnet die Sicherheitsleistung an und bestimmt eine Frist" s.courtSetSecurityDeadline [deadlineSource]]

def SecurityCase.deadlineExpiry (s : SecurityCase) : Guard := .all [
  .fact "Nach Fristablauf beantragt der Beklagte die festgesetzte Folge" s.defendantAppliesAfterExpiry [expirySource],
  .check "Die Sicherheit ist bis zur Entscheidung nicht geleistet" s.securityNotProvided]

def SecurityCase.findings (s : SecurityCase) : List (Branch String) := [
  ⟨"court-determination", [kindSource], s.person, "Gericht bestimmt Art und Höhe der Sicherheit", s.courtDetermination, none⟩,
  ⟨"default-performance", [defaultSource], s.person, "Defaultmäßige Bürgschaft oder Hinterlegung", s.defaultPerformance, none⟩,
  ⟨"return-deadline", [returnDeadlineSource], s.person, "Fristbestimmung zur Einwilligung in die Rückgabe", s.returnDeadline, none⟩,
  ⟨"return-ordered", [returnOrderSource], s.person, "Anordnung der Rückgabe nach Fristablauf ohne Klagenachweis", s.returnOrdered, none⟩,
  ⟨"costs-security-duty", [dutySource, assetsExceptionSource], s.person, "Prozesskostensicherheit auf Verlangen des Beklagten", s.costsSecurityDuty, none⟩,
  ⟨"assets-exception", [assetsExceptionSource], s.person, "Keine Sicherheitspflicht wegen hinreichender Inlandsdeckung", s.assetsException, none⟩,
  ⟨"later-security", [laterSource], s.person, "Nachträgliche Prozesskostensicherheit", s.laterSecurity, none⟩,
  ⟨"amount-set", [amountSource], s.person, "Gerichtliche Festsetzung der Sicherheitshöhe", s.amountSet, none⟩,
  ⟨"probable-basis", [probableSource], s.person, "Wahrscheinlicher Beklagtenaufwand als Bemessungsgrundlage", s.probableBasis, none⟩,
  ⟨"further-security", [furtherSource], s.person, "Weitere Sicherheit bei unzureichender erster Sicherheit", s.furtherSecurity, none⟩,
  ⟨"deadline-set", [deadlineSource], s.person, "Gerichtlich bestimmte Leistungsfrist", s.deadlineSet, none⟩,
  ⟨"deadline-expiry", [expirySource], s.person, "Klage gilt als zurückgenommen oder Rechtsmittel wird verworfen", s.deadlineExpiry, none⟩]

namespace Examples

def orderedCase : SecurityCase := { person := "Anna Sicherheit", securityOrdered := .yes, courtDeterminedKindAndAmount := .yes, courtSetsAmount := .yes, probableDefendantCosts := 2500 }
def defaultCase : SecurityCase := { orderedCase with person := "Ben Bürgschaft", courtDeterminedKindAndAmount := .no, defaultPerformanceAsDescribed := .yes }
def returnCase : SecurityCase := { orderedCase with person := "Clara Rückgabe", reasonForSecurityGone := .yes, returnApplicationMade := .yes, returnDeadlineExpired := .yes, claimFilingProven := .no }
def foreignCase : SecurityCase := { orderedCase with person := "Dora Drittland", claimantResidenceOutsideEUorEEA := .yes, defendantDemandsSecurity := .yes, domesticAssetsSufficient := .no, otherSecurityException := .no }
def assetsCase : SecurityCase := { foreignCase with person := "Egon Vermögen", domesticAssetsSufficient := .yes }
def laterCase : SecurityCase := { orderedCase with person := "Fritz Nachträglich", prerequisitesAriseLater := .yes, undisputedPartCoversCosts := .no, securityNowInsufficient := .yes }
def missedDeadlineCase : SecurityCase := { orderedCase with person := "Greta Fristversäumnis", courtSetSecurityDeadline := .yes, defendantAppliesAfterExpiry := .yes, decisionTick := 20, securityProvidedTick := none }
def timelyDeadlineCase : SecurityCase := { missedDeadlineCase with person := "Hans Pünktlich", securityProvidedTick := some 15 }

theorem securityDeterminationChecked :
    orderedCase.courtDetermination.established ∧ orderedCase.amountSet.established ∧ orderedCase.probableBasis.established ∧
    defaultCase.defaultPerformance.established ∧ returnCase.returnDeadline.established ∧ returnCase.returnOrdered.established := by
  decide

theorem foreignDutyChecked :
    foreignCase.costsSecurityDuty.established ∧ assetsCase.assetsException.established ∧
    assetsCase.costsSecurityDuty.established = false ∧ laterCase.laterSecurity.established ∧ laterCase.furtherSecurity.established := by
  decide

theorem deadlineChecked :
    missedDeadlineCase.deadlineSet.established ∧ missedDeadlineCase.deadlineExpiry.established ∧
    timelyDeadlineCase.deadlineExpiry.established = false := by
  decide

private def demo (id description : String) (s : SecurityCase) : PackageCase :=
  ⟨"zpo-" ++ id, description, s.findings, none, [], ["Art, Höhe und sonstige Voraussetzungen der Sicherheit sind als Prämissen festgestellt."]⟩

def cases : List PackageCase := [
  demo "security-ordered" "Gerichtlich bestimmte Art und Höhe der Sicherheit." orderedCase,
  demo "security-default" "Keine gerichtliche Bestimmung und keine Parteivereinbarung." defaultCase,
  demo "security-return" "Weggefallener Anlass und abgelaufene Rückgabefrist." returnCase,
  demo "security-foreign" "Kläger ohne EU- oder EWR-Aufenthalt auf Beklagtenverlangen." foreignCase,
  demo "security-assets" "Hinreichendes Inlandsvermögen des Klägers." assetsCase,
  demo "security-later" "Nachträglich eintretende Voraussetzungen und unzureichende Sicherheit." laterCase,
  demo "security-missed" "Fristablauf ohne Leistung der Sicherheit." missedDeadlineCase,
  demo "security-timely" "Leistung der Sicherheit vor der Entscheidung." timelyDeadlineCase
]

end Examples

def package : Package := ⟨"security-for-costs",
  "Sicherheitsleistung und Prozesskostensicherheit (§§ 108–113 ZPO)", Examples.cases⟩

end GermanLegalLean.ZPO.SecurityForCosts
