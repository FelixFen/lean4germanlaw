import GermanLegalLean.Statutes.BGB.Package

namespace GermanLegalLean.UWG.MisleadingOmission

open BGB (Branch Package PackageCase)

abbrev withholdingSource := "uwg.5a.1.withholding-essential-information"
abbrev neededSource := "uwg.5a.1.1.information-needed-for-informed-decision"
abbrev capableSource := "uwg.5a.1.2.withholding-capable-of-causing-other-decision"
abbrev concealingSource := "uwg.5a.2.1.concealing-essential-information"
abbrev unclearSource := "uwg.5a.2.2.unclear-or-ambiguous-provision"
abbrev lateSource := "uwg.5a.2.3.late-provision-of-information"
abbrev commercialPurposeSource := "uwg.5a.4.commercial-purpose-not-disclosed"

structure Omission where
  subject : String
  withholdsEssentialInfo : Evidence := .unknown
  neededForInformedDecision : Evidence := .unknown
  capableOfCausingOtherDecision : Evidence := .unknown
  concealsInfo : Evidence := .unknown
  providesUnclearOrAmbiguous : Evidence := .unknown
  providesLate : Evidence := .unknown
  commercialPurposeNotDisclosed : Evidence := .unknown
  commercialPurposeNotApparentFromCircumstances : Evidence := .unknown
  deriving Repr

def Omission.omissionMisleading (o : Omission) : Guard := .all [
  .fact "Eine wesentliche Information wird dem Verbraucher oder sonstigen Marktteilnehmer vorenthalten"
    o.withholdsEssentialInfo [withholdingSource],
  .fact "Der Verbraucher oder sonstige Marktteilnehmer benötigt die Information nach den jeweiligen Umständen, um eine informierte geschäftliche Entscheidung zu treffen"
    o.neededForInformedDecision [neededSource],
  .fact "Das Vorenthalten ist geeignet, den Verbraucher oder sonstigen Marktteilnehmer zu einer geschäftlichen Entscheidung zu veranlassen, die er andernfalls nicht getroffen hätte"
    o.capableOfCausingOtherDecision [capableSource]]

def Omission.withholdingForms (o : Omission) : Guard := .any [
  .fact "Wesentliche Informationen werden verheimlicht" o.concealsInfo [concealingSource],
  .fact "Wesentliche Informationen werden in unklarer, unverständlicher oder zweideutiger Weise bereitgestellt"
    o.providesUnclearOrAmbiguous [unclearSource],
  .fact "Wesentliche Informationen werden nicht rechtzeitig bereitgestellt" o.providesLate [lateSource]]

def Omission.commercialPurpose (o : Omission) : Guard := .all [
  .fact "Der kommerzielle Zweck einer geschäftlichen Handlung wird nicht kenntlich gemacht"
    o.commercialPurposeNotDisclosed [commercialPurposeSource],
  .fact "Der kommerzielle Zweck ergibt sich nicht unmittelbar aus den Umständen"
    o.commercialPurposeNotApparentFromCircumstances [commercialPurposeSource],
  .fact "Das Nichtkenntlichmachen ist geeignet, den Verbraucher oder sonstigen Marktteilnehmer zu einer geschäftlichen Entscheidung zu veranlassen, die er andernfalls nicht getroffen hätte"
    o.capableOfCausingOtherDecision [commercialPurposeSource]]

def Omission.findings (o : Omission) : List (Branch String) :=
  [⟨"uwg-5a-omission-misleading", [withholdingSource, neededSource, capableSource], o.subject,
     "Irreführung durch Vorenthalten einer wesentlichen Information.", o.omissionMisleading, none⟩,
   ⟨"uwg-5a-withholding-forms", [concealingSource, unclearSource, lateSource], o.subject,
     "Vorenthalten liegt auch in dieser Form vor.", o.withholdingForms, none⟩,
   ⟨"uwg-5a-commercial-purpose", [commercialPurposeSource], o.subject,
     "Unlauter handelt, wer den kommerziellen Zweck einer geschäftlichen Handlung nicht kenntlich macht.",
     o.commercialPurpose, none⟩]

namespace Examples

private def omissionBase : Omission := { subject := "Händler H" }

private def omissionSupported : Omission := { omissionBase with
  withholdsEssentialInfo := .yes, neededForInformedDecision := .yes,
  capableOfCausingOtherDecision := .yes }

private def commercialSupported : Omission := { omissionBase with
  commercialPurposeNotDisclosed := .yes,
  commercialPurposeNotApparentFromCircumstances := .yes,
  capableOfCausingOtherDecision := .yes }

private def isOpen (guard : Guard) : Bool :=
  !guard.established && !guard.established false

theorem omission_cases :
    omissionSupported.omissionMisleading.established = true ∧
    ({ omissionSupported with neededForInformedDecision := .no } : Omission).omissionMisleading.established = false ∧
    ({ omissionSupported with neededForInformedDecision := .no } : Omission).omissionMisleading.established false = true ∧
    isOpen ({ omissionSupported with capableOfCausingOtherDecision := .unknown } : Omission).omissionMisleading = true := by
  decide

private def formsRefuted : Omission := { omissionBase with
  concealsInfo := .no, providesUnclearOrAmbiguous := .no, providesLate := .no }

theorem withholding_form_cases :
    ({ omissionBase with concealsInfo := .yes } : Omission).withholdingForms.established = true ∧
    ({ omissionBase with providesUnclearOrAmbiguous := .yes } : Omission).withholdingForms.established = true ∧
    ({ omissionBase with providesLate := .yes } : Omission).withholdingForms.established = true ∧
    formsRefuted.withholdingForms.established = false ∧
    formsRefuted.withholdingForms.established false = true ∧
    isOpen omissionBase.withholdingForms = true := by
  decide

theorem commercial_purpose_cases :
    commercialSupported.commercialPurpose.established = true ∧
    ({ commercialSupported with commercialPurposeNotApparentFromCircumstances := .no } : Omission).commercialPurpose.established = false ∧
    ({ commercialSupported with commercialPurposeNotApparentFromCircumstances := .no } : Omission).commercialPurpose.established false = true ∧
    isOpen ({ commercialSupported with capableOfCausingOtherDecision := .unknown } : Omission).commercialPurpose = true := by
  decide

private def demo (id description : String) (o : Omission) : PackageCase :=
  ⟨"uwg-" ++ id, description, o.findings, none, [],
    ["Wesentlichkeit, Bedarf für eine informierte geschäftliche Entscheidung und Eignung zur Veranlassung einer anderen geschäftlichen Entscheidung sind als Beweisprämissen festgestellt oder offen ausgewiesen."]⟩

def cases : List PackageCase := [
  demo "5a-omission-supported" "Eine wesentliche Information wird vorenthalten, die der Verbraucher für eine informierte Entscheidung benötigt und deren Vorenthalten ihn zu einer anderen Entscheidung veranlassen kann."
    omissionSupported,
  demo "5a-omission-refuted" "Die vorenthaltene Information wird für eine informierte geschäftliche Entscheidung nicht benötigt."
    { omissionSupported with neededForInformedDecision := .no },
  demo "5a-omission-open" "Ob das Vorenthalten zu einer anderen geschäftlichen Entscheidung veranlassen kann, bleibt offen."
    { omissionSupported with capableOfCausingOtherDecision := .unknown },
  demo "5a-concealing" "Wesentliche Informationen werden verheimlicht." { omissionBase with concealsInfo := .yes },
  demo "5a-unclear-information" "Wesentliche Informationen werden in unklarer, unverständlicher oder zweideutiger Weise bereitgestellt."
    { omissionBase with providesUnclearOrAmbiguous := .yes },
  demo "5a-late-information" "Wesentliche Informationen werden nicht rechtzeitig bereitgestellt." { omissionBase with providesLate := .yes },
  demo "5a-commercial-purpose-supported" "Der kommerzielle Zweck wird nicht kenntlich gemacht, ergibt sich nicht aus den Umständen und kann zu einer anderen Entscheidung veranlassen."
    commercialSupported,
  demo "5a-commercial-purpose-refuted" "Der kommerzielle Zweck ergibt sich unmittelbar aus den Umständen."
    { commercialSupported with commercialPurposeNotApparentFromCircumstances := .no }
]

end Examples

def package : Package := ⟨"misleading-omission", "Irreführung durch Unterlassen (§ 5a UWG)", Examples.cases⟩

end GermanLegalLean.UWG.MisleadingOmission
