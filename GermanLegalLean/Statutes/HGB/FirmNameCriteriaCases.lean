import GermanLegalLean.Statutes.HGB.FirmNameCriteria

namespace GermanLegalLean.HGB.FirmNameCriteria.Examples

open BGB (PackageCase)

def assessment : CompanyRegister.Assessment :=
  ⟨"Firmensache · Beispiel KG",CommercialBusiness.Examples.evaluation,.yes⟩

def individual : FirmCandidate := ⟨assessment,"Velora Energietechnik KG","Beispiel KG",.yes,.individualised .yes⟩

def letterSequence : FirmCandidate := { individual with firm := "VX & E KG" }
def graphicMark : FirmCandidate :=
  { individual with firm := "◈◉ KG", canBeArticulated := .no }
def graphicPrefix : FirmCandidate :=
  { individual with firm := "// Velora Energietechnik KG", canBeArticulated := .no }
def unknownArticulation : FirmCandidate :=
  { letterSequence with canBeArticulated := .unknown }
def branchTerm : FirmCandidate :=
  { individual with firm := "Energietechnik KG", content := .purelyDescriptive }
def genericDomain : FirmCandidate :=
  { individual with firm := "energietechnik.de KG", content := .domain .no }
def distinctiveDomain : FirmCandidate :=
  { individual with firm := "velora.de KG", content := .domain .yes }
def classificationOpen : FirmCandidate :=
  { individual with content := .unresolved }

def institute : FirmCandidate :=
  { individual with firm := "Amtliches Velora-Prüfinstitut KG" }

def falseOfficialStatus : Representation := {
  firm := institute.firm
  audience := "Gewerbliche Auftraggeber von Zertifizierungen"
  statement := "Die Einrichtung ist eine staatliche Prüfstelle."
  conveyedToAverageRecipient := .yes
  concernsBusinessAffairs := .yes
  accurate := .no
  importantToAudience := .yes
  apparentToRegisterCourt := .yes
}

def plain : NameReview := ⟨individual,[],.yes⟩
def misleads : NameReview := ⟨institute,[falseOfficialStatus],.yes⟩
def truthful : NameReview :=
  { misleads with representations := [{ falseOfficialStatus with accurate := .yes }] }
def immaterial : NameReview :=
  { misleads with representations := [{ falseOfficialStatus with importantToAudience := .no }] }
def notBusinessRelated : NameReview :=
  { misleads with representations := [{ falseOfficialStatus with concernsBusinessAffairs := .no }] }
def audienceUnderstands : NameReview :=
  { misleads with representations := [{ falseOfficialStatus with conveyedToAverageRecipient := .no }] }
def investigationNeeded : NameReview :=
  { misleads with representations := [{ falseOfficialStatus with apparentToRegisterCourt := .no }] }
def notClearIfApparent : NameReview :=
  { misleads with representations := [{ falseOfficialStatus with apparentToRegisterCourt := .unknown }] }
def partialExamination : NameReview := { plain with completeExamination := .no }
def accuracyUnproven : NameReview :=
  { misleads with representations := [{ falseOfficialStatus with accurate := .unknown }] }
def badClaimAmongBenignOnes : NameReview :=
  { misleads with representations := truthful.representations ++ [falseOfficialStatus] }
def wrongNameConsidered : NameReview :=
  { plain with representations := misleads.representations }
def instituteForSimplicity : NameReview :=
  let consulting : FirmCandidate := { institute with firm := "Institut für Einfachheit" }
  ⟨consulting,[{ falseOfficialStatus with firm := consulting.firm, conveyedToAverageRecipient := .no }],.yes⟩

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

theorem naming_capacity_depends_on_articulation_as_a_name :
    individual.identifying.established ∧ letterSequence.identifying.established ∧
    graphicMark.identifying.established false ∧ graphicPrefix.identifying.established false ∧
    !(unknownArticulation.identifying.established || unknownArticulation.identifying.established false) := by decide

theorem descriptive_terms_and_domain_endings_do_not_supply_inherent_distinctiveness :
    individual.distinctive.established ∧ letterSequence.distinctive.established ∧
    branchTerm.distinctive.established false ∧ genericDomain.distinctive.established false ∧
    distinctiveDomain.distinctive.established ∧
    !(classificationOpen.distinctive.established || classificationOpen.distinctive.established false) := by decide

theorem false_business_impression_must_be_material_to_the_audience_and_belong_to_the_firm :
    misleads.materialProhibition.established ∧ truthful.materialProhibition.established false ∧
    immaterial.materialProhibition.established false ∧ notBusinessRelated.materialProhibition.established false ∧
    audienceUnderstands.materialProhibition.established false ∧ badClaimAmongBenignOnes.materialProhibition.established ∧
    wrongNameConsidered.materialProhibition.established false ∧
    !(accuracyUnproven.materialProhibition.established || accuracyUnproven.materialProhibition.established false) := by decide

theorem register_threshold_does_not_remove_the_substantive_prohibition :
    misleads.registerBarForMisleadingName.established ∧ misleads.meetsSectionAtRegister.established false ∧
    investigationNeeded.materialProhibition.established ∧ investigationNeeded.registerBarForMisleadingName.established false ∧
    investigationNeeded.meetsSectionAtRegister.established ∧
    instituteForSimplicity.registerBarForMisleadingName.established false ∧
    !(notClearIfApparent.registerBarForMisleadingName.established ||
      notClearIfApparent.registerBarForMisleadingName.established false) ∧
    !(partialExamination.registerBarForMisleadingName.established ||
      partialExamination.registerBarForMisleadingName.established false) := by decide

private def identifying (id details : String) (a : FirmCandidate) : PackageCase :=
  ⟨"hgb-firm-name-" ++ id,details,
    [a.assessment.finding identifyingSource [identifyingSource] "Die Gesamtfirma ist als Name des Kaufmanns geeignet" a.identifying],
    a.assessment.asOf.tick?,[],[]⟩

private def distinctive (id details : String) (a : FirmCandidate) : PackageCase :=
  ⟨"hgb-firm-name-" ++ id,details,
    [a.assessment.finding distinctSource [distinctSource] "Die Gesamtfirma besitzt originäre Unterscheidungskraft" a.distinctive],
    a.assessment.asOf.tick?,[],[]⟩

private def misleading (id details : String) (r : NameReview) : PackageCase :=
  let a := r.candidate.assessment
  ⟨"hgb-firm-name-" ++ id,details,
    [a.finding misleadingSource [misleadingSource] "Die Gesamtfirma enthält eine wesentlich irreführende Angabe" r.materialProhibition,
     a.finding apparentSource [apparentSource] "Die Eignung zur wesentlichen Irreführung wird im Registerverfahren berücksichtigt"
        r.registerBarForMisleadingName],
    a.asOf.tick?,[],[]⟩

def cases : List PackageCase := [
  identifying "can-identify-merchant" "Der individualisierte Name ist artikulierbar und bezeichnet den Unternehmensträger." individual,
  identifying "usable-spelled-out" "Die Buchstabenfolge lässt sich einzeln artikulieren und im Verkehr als Name verwenden." letterSequence,
  identifying "unpronounceable-logo" "Die grafischen Zeichen lassen keine sprachliche Wiedergabe als Firmenname zu." graphicMark,
  identifying "graphic-prefix" "Vor dem artikulierbaren Namen steht ein rein grafisch eingesetztes, bei der Aussprache übergangenes Sonderzeichenpaar." graphicPrefix,
  identifying "articulation-unresolved" "Die Möglichkeit der sprachlichen Wiedergabe wurde noch nicht festgestellt." unknownArticulation,
  distinctive "individual-name" "Ein individuell geprägter Zusatz hebt den Namen von Bezeichnungen anderer Unternehmen ab." individual,
  distinctive "distinctive-letter-sequence" "Die artikulierbare Buchstabenfolge kennzeichnet ein Unternehmen im allgemeinen Geschäftsverkehr." letterSequence,
  distinctive "industry-category-only" "Der Name erschöpft sich in der Beschreibung der Branche nebst Rechtsform." branchTerm,
  distinctive "domain-ending-only" "Die Domain kombiniert den Gattungsbegriff nur mit einer Top-Level-Domain." genericDomain,
  distinctive "domain-with-distinctive-core" "Bei der Domainbezeichnung individualisiert bereits der Kern vor der Endung." distinctiveDomain,
  distinctive "distinctiveness-unresolved" "Die Unterscheidungskraft der Gesamtbezeichnung ist noch ungeklärt." classificationOpen,
  misleading "no-misleading-statement" "Die vollständige Prüfung ergibt keine irreführende Angabe." plain,
  misleading "apparent-governmental-impression" "Der Name erweckt erkennbar den falschen Eindruck einer staatlichen Prüfstelle, der für gewerbliche Auftraggeber wesentlich ist." misleads,
  misleading "true-business-fact" "Die in der Firma bezeichnete Funktion ist im konkreten Fall nachgewiesen." truthful,
  misleading "immaterial-inaccuracy" "Die Unrichtigkeit ist für den angesprochenen Verkehrskreis ohne wesentliche Bedeutung." immaterial,
  misleading "unrelated-to-business-affairs" "Die Angabe betrifft keine geschäftlichen Verhältnisse des Unternehmens." notBusinessRelated,
  misleading "audience-does-not-infer-claim" "Die Gesamtbezeichnung vermittelt Durchschnittsangehörigen des Verkehrskreises die unterstellte Angabe nicht." audienceUnderstands,
  misleading "material-but-not-apparent" "Die materielle Täuschungseignung steht fest, sie ist für das Registergericht jedoch nicht ersichtlich." investigationNeeded,
  misleading "whether-apparent-unresolved" "Die Unrichtigkeit ist wesentlich, die Ersichtlichkeit in der Registerprüfung bleibt offen." notClearIfApparent,
  misleading "examination-incomplete" "Die vorgelegten Feststellungen decken die wesentlichen Firmenangaben noch nicht vollständig ab." partialExamination,
  misleading "accuracy-unresolved" "Ob die wesentliche Angabe zutrifft, ist nicht geklärt." accuracyUnproven,
  misleading "false-claim-among-true-statements" "Eine neben einer wahren Angabe verwendete zweite Angabe ist ersichtlich wesentlich irreführend." badClaimAmongBenignOnes,
  misleading "claim-in-another-name" "Die irreführende Angabe betrifft nachweislich eine andere Firma." wrongNameConsidered,
  misleading "institute-in-full-context" "Der Zusatz zu Institut vermittelt bei der Gesamtbezeichnung keine wissenschaftliche oder öffentlich beaufsichtigte Tätigkeit." instituteForSimplicity
]

end GermanLegalLean.HGB.FirmNameCriteria.Examples

namespace GermanLegalLean.HGB.FirmNameCriteria

def package : BGB.Package :=
  ⟨"firm-name-criteria", "Kennzeichnung, Unterscheidungskraft und Irreführung nach § 18 HGB", Examples.cases⟩

end GermanLegalLean.HGB.FirmNameCriteria
