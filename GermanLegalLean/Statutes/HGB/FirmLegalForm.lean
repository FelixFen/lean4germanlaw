import GermanLegalLean.Statutes.HGB.FirmNameCriteriaCases

namespace GermanLegalLean.HGB.FirmLegalForm

open BGB (PackageCase)
open FirmNameCriteria (FirmCandidate)

abbrev continuedSource := "hgb.19.1.1.designation-required-also-for-continued-firms"
abbrev individualSource := "hgb.19.1.1.no1.sole-merchant-designation"
abbrev generalSource := "hgb.19.1.1.no2.general-partnership-designation"
abbrev limitedSource := "hgb.19.1.1.no3.limited-partnership-designation"
abbrev liabilitySource := "hgb.19.2.1.liability-warning-without-naturally-personal-liability"

inductive LegalForm where
  | individualMerchant | generalPartnership | limitedPartnership | other
  deriving BEq, Repr

def LegalForm.underSection19 (f : LegalForm) : Bool :=
  f == .individualMerchant || f == .generalPartnership || f == .limitedPartnership

def LegalForm.standardDesignations (f : LegalForm) : List String :=
  match f with
  | .individualMerchant => ["eingetragener Kaufmann", "eingetragene Kauffrau", "e.K.", "e.Kfm.", "e.Kfr."]
  | .generalPartnership => ["offene Handelsgesellschaft", "OHG", "oHG"]
  | .limitedPartnership => ["Kommanditgesellschaft", "KG"]
  | .other => []

structure FormLabel where
  printed : String
  describes : LegalForm
  includedAsDesignation : Evidence := .unknown
  generallyUnderstoodAbbreviation : Evidence := .unknown
  deriving Repr

def FormLabel.matches (label : FormLabel) (form : LegalForm) (source : String) : Guard := .all [
  .check "Der festgestellte Rechtsformzusatz bezeichnet die konkrete Rechtsform" (label.describes == form),
  .check "Ein Wortlaut des Rechtsformzusatzes liegt vor" (!label.printed.toList.all Char.isWhitespace),
  .fact "Der Wortlaut ist in der konkreten Firma als Rechtsformzusatz enthalten"
    label.includedAsDesignation [source],
  .any [
    .check "Der Wortlaut ist die ausgeschriebene Form oder eine allgemein eingeführte Abkürzung"
      (form.standardDesignations.contains label.printed),
    .fact "Die andere Abkürzung der zutreffenden Rechtsform ist allgemein verständlich"
      label.generallyUnderstoodAbbreviation [source]]]

inductive LabelEvidence where
  | identified (designation : FormLabel)
  | missing | unresolved
  deriving Repr

structure FirmForm where
  candidate : FirmCandidate
  form : LegalForm
  designation : LabelEvidence
  previouslyUsedFirm : Option String := none
  deriving Repr

def FirmForm.designationRequired (a : FirmForm) : Guard := .all [
  a.candidate.scope continuedSource,
  .check "Der Inhaber ist Einzelkaufmann, offene Handelsgesellschaft oder Kommanditgesellschaft"
    a.form.underSection19,
  match a.previouslyUsedFirm with
  | none => .top
  | some previous =>
    .fact ("Die Pflicht gilt bei Fortführung der bisherigen Firma " ++ previous) .yes [continuedSource]]

def FirmForm.labelFor (a : FirmForm) (form : LegalForm) (source : String) : Guard := .all [
  a.designationRequired,
  .check "Die festgestellte Rechtsform ist Gegenstand dieser Nummer des § 19 Abs. 1" (a.form == form),
  match a.designation with
  | .identified label => label.matches form source
  | .missing => .fact "Ein Rechtsformzusatz dieser Art ist in der Firma enthalten" .no [source]
  | .unresolved => .fact "Der zur tatsächlichen Rechtsform passende Zusatz ist belegt" .unknown [source]]

def FirmForm.individualLabel (a : FirmForm) : Guard := a.labelFor .individualMerchant individualSource
def FirmForm.generalLabel (a : FirmForm) : Guard := a.labelFor .generalPartnership generalSource
def FirmForm.limitedLabel (a : FirmForm) : Guard := a.labelFor .limitedPartnership limitedSource

structure PersonalLiabilityLink where
  liableFor : String
  member : String
  liableByMembershipAndUnrestricted : Evidence := .unknown
  deriving Repr

structure LiabilityPath where
  links : List PersonalLiabilityLink
  endpoint : String
  endpointIsNaturalPerson : Evidence := .unknown
  deriving Repr

def LiabilityPath.connects (path : LiabilityPath) (holder : String) : Guard :=
  let targets := holder :: path.links.map (·.member)
  .all [
    .check "Die Kette führt vom Unternehmensträger bis zur bezeichneten Person"
      (!path.links.isEmpty && !path.endpoint.isEmpty && targets.getLast? == some path.endpoint),
    .check "Jede Stufe knüpft an den vorangehenden persönlich haftenden Gesellschafter an"
      (targets.eraseDups.length == targets.length && (path.links.map (·.liableFor)) == targets.dropLast),
    .all (path.links.map (fun link =>
      .fact ("Persönliche Haftung aus der Gesellschafterstellung: " ++ link.member)
        link.liableByMembershipAndUnrestricted [liabilitySource])),
    .fact "Die am Ende der Haftungskette persönlich haftende Person ist eine natürliche Person"
      path.endpointIsNaturalPerson [liabilitySource]]

structure LiabilityDisclosure where
  firm : FirmForm
  paths : List LiabilityPath
  ownershipAndLiabilityChecked : Evidence := .unknown
  warningIncluded : Evidence := .unknown
  deriving Repr

def LiabilityDisclosure.naturalPersonLiable (a : LiabilityDisclosure) : Guard := .any
  (a.paths.map (·.connects a.firm.candidate.legalHolder) ++
    [match a.ownershipAndLiabilityChecked with
    | .yes => .bottom
    | .disputed => .fact "Vollständigkeit der gesellschaftsrechtlichen Haftungsprüfung ist streitig" .disputed [liabilitySource]
    | _ => .fact "Weitere persönlich haftende natürliche Personen können anhand der Befunde noch nicht ausgeschlossen werden"
        .unknown [liabilitySource]])

def LiabilityDisclosure.warningRequired (a : LiabilityDisclosure) : Guard := .all [
  a.firm.candidate.scope liabilitySource,
  .check "Es handelt sich um eine offene Handelsgesellschaft oder Kommanditgesellschaft"
    (a.firm.form == .generalPartnership || a.firm.form == .limitedPartnership),
  .deny a.naturalPersonLiable]

def LiabilityDisclosure.warningSatisfied (a : LiabilityDisclosure) : Guard := .all [
  a.warningRequired,
  .fact "Die konkret betrachtete Firma enthält eine verständliche Kennzeichnung der Haftungsbeschränkung"
    a.warningIncluded [liabilitySource]]

namespace Examples

def base := FirmNameCriteria.Examples.individual

def single (printed : String) : FirmForm :=
  ⟨{ base with firm := "Velora " ++ printed },.individualMerchant,
    .identified ⟨printed,.individualMerchant,.yes,.unknown⟩,none⟩

def male := single "eingetragener Kaufmann"
def female := single "eingetragene Kauffrau"
def neutral := single "e.K."
def shortMale := single "e.Kfm."
def shortFemale := single "e.Kfr."
def missing : FirmForm := { neutral with candidate := { base with firm := "Velora" }, designation := .missing }
def privateCode : FirmForm :=
  { neutral with
    candidate := { base with firm := "Velora EK-204" }
    designation := .identified ⟨"EK-204",.individualMerchant,.yes,.no⟩ }
def unknownCode : FirmForm :=
  { privateCode with designation := .identified ⟨"EK-204",.individualMerchant,.yes,.unknown⟩ }

def general : FirmForm :=
  ⟨{ base with firm := "Velora offene Handelsgesellschaft" },.generalPartnership,
    .identified ⟨"offene Handelsgesellschaft",.generalPartnership,.yes,.unknown⟩,none⟩
def generalKnownShort : FirmForm :=
  { general with
    candidate := { general.candidate with firm := "Velora OHG" }
    designation := .identified ⟨"OHG",.generalPartnership,.yes,.unknown⟩ }
def generalOtherShort : FirmForm :=
  { general with
    candidate := { general.candidate with firm := "Velora oH" }
    designation := .identified ⟨"oH",.generalPartnership,.yes,.yes⟩ }
def generalWithWrongLabel : FirmForm :=
  { general with candidate := base, designation := .identified ⟨"KG",.limitedPartnership,.yes,.yes⟩ }

def limited : FirmForm :=
  ⟨base,.limitedPartnership,.identified ⟨"KG",.limitedPartnership,.yes,.unknown⟩,none⟩
def limitedLong : FirmForm :=
  { limited with
    candidate := { base with firm := "Velora Kommanditgesellschaft" }
    designation := .identified ⟨"Kommanditgesellschaft",.limitedPartnership,.yes,.unknown⟩ }
def limitedNoLabel : FirmForm :=
  { limited with candidate := { base with firm := "Velora Maschinenbau" }, designation := .missing }
def continuedWithoutLabel : FirmForm :=
  { limitedNoLabel with previouslyUsedFirm := some "Velora Maschinenbau" }
def companyOutsideSection : FirmForm := { limited with form := .other }

def firstLink : PersonalLiabilityLink := ⟨base.legalHolder,"Zwischengesellschaft",.yes⟩
def direct : LiabilityPath := ⟨[⟨base.legalHolder,"Maria Beispiel",.yes⟩],"Maria Beispiel",.yes⟩
def thirdTier : LiabilityPath :=
  ⟨[firstLink,⟨firstLink.member,"Weitere Gesellschaft",.yes⟩,
    ⟨"Weitere Gesellschaft","Maria Beispiel",.yes⟩],"Maria Beispiel",.yes⟩
def gmbh : LiabilityPath := ⟨[firstLink],firstLink.member,.no⟩
def limitedMember : LiabilityPath :=
  { direct with links := [⟨base.legalHolder,"Maria Beispiel",.no⟩] }
def anOwnerThroughLimitedCompany : LiabilityPath :=
  { thirdTier with links := [firstLink,⟨firstLink.member,"Maria Beispiel",.no⟩] }
def pathNotConfirmed : LiabilityPath :=
  { direct with links := [⟨base.legalHolder,"Maria Beispiel",.unknown⟩] }

def warning : LiabilityDisclosure :=
  ⟨{ limited with candidate := { base with firm := "Velora GmbH & Co. KG" } },[gmbh],.yes,.yes⟩
def continuationWarningMissing : LiabilityDisclosure :=
  { warning with
    firm := { limited with previouslyUsedFirm := some limited.candidate.firm }
    warningIncluded := .no }
def noWarningNeeded : LiabilityDisclosure := { warning with paths := [gmbh,direct] }
def thirdTierNatural : LiabilityDisclosure := { warning with paths := [thirdTier] }
def onlyLimitedPersons : LiabilityDisclosure := { warning with paths := [gmbh,limitedMember,anOwnerThroughLimitedCompany] }
def rosterOpen : LiabilityDisclosure := { warning with ownershipAndLiabilityChecked := .unknown }
def individualNoWarning : LiabilityDisclosure := { warning with firm := neutral }
def missingLinkEvidence : LiabilityDisclosure := { warning with paths := [pathNotConfirmed] }
def generalWarning : LiabilityDisclosure := { warning with firm := general, warningIncluded := .no }

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

theorem the_covered_forms_keep_the_designation_requirement_on_continuation :
    neutral.designationRequired.established ∧ continuedWithoutLabel.designationRequired.established ∧
    continuedWithoutLabel.limitedLabel.established false ∧ companyOutsideSection.designationRequired.established false := by decide

theorem sole_merchant_labels_include_the_statutory_and_clear_abbreviated_forms :
    male.individualLabel.established ∧ female.individualLabel.established ∧ neutral.individualLabel.established ∧
    shortMale.individualLabel.established ∧ shortFemale.individualLabel.established ∧
    missing.individualLabel.established false ∧ privateCode.individualLabel.established false ∧
    !(unknownCode.individualLabel.established || unknownCode.individualLabel.established false) := by decide

theorem the_general_partnership_label_describes_the_actual_form :
    general.generalLabel.established ∧ generalKnownShort.generalLabel.established ∧
    generalOtherShort.generalLabel.established ∧ generalWithWrongLabel.generalLabel.established false := by decide

theorem a_limited_partnership_need_not_spell_out_an_understandable_abbreviation :
    limited.limitedLabel.established ∧ limitedLong.limitedLabel.established ∧
    limitedNoLabel.limitedLabel.established false ∧ continuedWithoutLabel.limitedLabel.established false := by decide

theorem a_warning_is_required_when_no_natural_person_is_personally_liable_through_membership :
    warning.warningRequired.established ∧ generalWarning.warningRequired.established ∧
    warning.warningSatisfied.established ∧ continuationWarningMissing.warningRequired.established ∧
    continuationWarningMissing.warningSatisfied.established false ∧ noWarningNeeded.warningRequired.established false ∧
    thirdTierNatural.warningRequired.established false ∧ onlyLimitedPersons.warningRequired.established ∧
    individualNoWarning.warningRequired.established false ∧
    !(rosterOpen.warningRequired.established || rosterOpen.warningRequired.established false) ∧
    !(missingLinkEvidence.warningRequired.established || missingLinkEvidence.warningRequired.established false) := by decide

private def row (id details source finding : String) (a : FirmForm) (guard : Guard) : PackageCase :=
  let assessment := a.candidate.assessment
  ⟨"hgb-form-label-" ++ id,details,[assessment.finding source [source] finding guard],assessment.asOf.tick?,[],[]⟩

private def req (id details : String) (a : FirmForm) : PackageCase :=
  row id details continuedSource "Die Firma muss einen Rechtsformzusatz nach § 19 Abs. 1 führen" a a.designationRequired

private def ind (id details : String) (a : FirmForm) : PackageCase :=
  row id details individualSource "Die Firma enthält einen zutreffenden Zusatz für einen Einzelkaufmann" a a.individualLabel

private def gp (id details : String) (a : FirmForm) : PackageCase :=
  row id details generalSource "Die Firma enthält einen zutreffenden Zusatz für die offene Handelsgesellschaft" a a.generalLabel

private def lp (id details : String) (a : FirmForm) : PackageCase :=
  row id details limitedSource "Die Firma enthält einen zutreffenden Zusatz für die Kommanditgesellschaft" a a.limitedLabel

private def warn (id details : String) (a : LiabilityDisclosure) : PackageCase :=
  let assessment := a.firm.candidate.assessment
  ⟨"hgb-form-label-" ++ id,details,
    [assessment.finding liabilitySource [liabilitySource] "Die Firma muss die Haftungsbeschränkung offenlegen" a.warningRequired,
     assessment.finding "liability-warning-satisfied" [liabilitySource] "Der erforderliche Haftungshinweis ist in der Firma enthalten"
        a.warningSatisfied],assessment.asOf.tick?,[],[]⟩

def cases : List PackageCase := [
  req "new-firm" "Ein Einzelkaufmann bildet seine Firma erstmals." neutral,
  req "continued-firm" "Die KG führt nach einem Inhaberwechsel eine bisherige Firma ohne Zusatz fort." continuedWithoutLabel,
  req "form-outside-subsection" "Eine Kapitalgesellschaft verwendet einen Rechtsformzusatz nach ihrem eigenen Rechtsformgesetz." companyOutsideSection,
  ind "sole-male-long" "Die Firma enthält die ausgeschriebene Bezeichnung eingetragener Kaufmann." male,
  ind "sole-female-long" "Die Firma enthält die ausgeschriebene Bezeichnung eingetragene Kauffrau." female,
  ind "sole-neutral-short" "Die Firma enthält die Bezeichnung e.K." neutral,
  ind "sole-male-short" "Die Firma enthält die Bezeichnung e.Kfm." shortMale,
  ind "sole-female-short" "Die Firma enthält die Bezeichnung e.Kfr." shortFemale,
  ind "sole-label-missing" "Die Firma des Einzelkaufmanns enthält keinen Rechtsformzusatz." missing,
  ind "private-code" "Eine firmeninterne Abkürzung ist dem allgemeinen Geschäftsverkehr unverständlich." privateCode,
  ind "sole-unknown-label" "Die allgemeine Verständlichkeit einer nicht beispielhaft im Gesetz bezeichneten Abkürzung bleibt offen." unknownCode,
  gp "general-long" "Die Firma bezeichnet die offene Handelsgesellschaft ausgeschrieben." general,
  gp "general-short" "Die Firma verwendet die geläufige Abkürzung OHG." generalKnownShort,
  gp "general-alternate-short" "Die Firma verwendet eine andere allgemein verständliche Abkürzung." generalOtherShort,
  gp "wrong-legal-form" "Die offene Handelsgesellschaft führt den Zusatz einer KG." generalWithWrongLabel,
  lp "limited-short" "Die Firma bezeichnet die Kommanditgesellschaft mit dem Zusatz KG." limited,
  lp "limited-long" "Die Firma bezeichnet die Kommanditgesellschaft ausgeschrieben." limitedLong,
  lp "limited-missing" "Die Firma der Kommanditgesellschaft enthält keinen Rechtsformzusatz." limitedNoLabel,
  lp "continued-limited-missing" "Die fortgeführte Firma enthält den für ihre aktuelle Rechtsform erforderlichen Zusatz nicht." continuedWithoutLabel,
  warn "corporate-general-partner" "Die allein persönlich haftende Gesellschafterin der KG ist eine GmbH. Die Firma weist darauf hin." warning,
  warn "general-partnership-no-person" "Für die OHG haftet nach vollständiger Prüfung keine natürliche Person persönlich." generalWarning,
  warn "continued-warning-missing" "Die fortgeführte Firma enthält den Rechtsformzusatz, aber keinen Hinweis auf die Haftungsbeschränkung." continuationWarningMissing,
  warn "natural-general-partner" "Neben einer GmbH haftet eine natürliche Person aus ihrer Gesellschafterstellung unmittelbar." noWarningNeeded,
  warn "natural-person-third-tier" "Eine natürliche Person haftet über eine durchgehende Kette persönlich haftender Gesellschafter auf der dritten Stufe." thirdTierNatural,
  warn "limited-investors-only" "Beteiligte natürliche Personen sind nur Kommanditisten oder Anteilseigner einer GmbH." onlyLimitedPersons,
  warn "ownership-roster-open" "Die Gesellschafts- und Haftungsverhältnisse sind noch nicht vollständig festgestellt." rosterOpen,
  warn "sole-merchant" "Der geprüfte Unternehmensträger ist Einzelkaufmann." individualNoWarning,
  warn "unproved-liability-link" "Die persönliche Haftung auf einer Gesellschaftsstufe steht noch nicht fest." missingLinkEvidence
]

end Examples

def package : BGB.Package :=
  ⟨"firm-legal-form","Rechtsformzusatz und Haftungshinweis nach § 19 HGB",Examples.cases⟩

end GermanLegalLean.HGB.FirmLegalForm
