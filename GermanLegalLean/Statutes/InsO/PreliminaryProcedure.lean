import GermanLegalLean.Statutes.BGB.Package

namespace GermanLegalLean.InsO.PreliminaryProcedure

open BGB (Branch Package PackageCase)

abbrev debtorCooperationSource := "inso.20.1.1.debtor-cooperation"
abbrev dischargeHintSource := "inso.20.2.1.discharge-hint-natural-person"
abbrev courtProtectiveDutySource := "inso.21.1.1.court-protective-duty"
abbrev preliminaryAdministratorSource := "inso.21.2.1.preliminary-administrator"
abbrev preliminaryCreditorsCommitteeSource := "inso.21.2.1a.preliminary-creditors-committee"
abbrev prohibitionOrConsentSource := "inso.21.2.2.prohibition-or-consent-reservation"
abbrev enforcementProhibitionSource := "inso.21.2.3.enforcement-prohibition"
abbrev preliminaryMailBlockSource := "inso.21.2.4.preliminary-mail-block"
abbrev useOfSecuredObjectsSource := "inso.21.2.5.use-of-secured-objects"
abbrev coerciveAppearanceSource := "inso.21.3.1.coercive-appearance-and-detention"
abbrev powersTransferSource := "inso.22.1.1.powers-transfer-with-prohibition"
abbrev secureAndPreserveSource := "inso.22.1.2.secure-and-preserve-estate"
abbrev continueBusinessSource := "inso.22.1.3.continue-business"
abbrev examineCostCoverageSource := "inso.22.1.4.examine-cost-coverage"
abbrev courtDefinesDutiesSource := "inso.22.2.1.court-defines-duties-without-prohibition"
abbrev dutiesCappedSource := "inso.22.2.2.duties-capped"
abbrev accessToPremisesSource := "inso.22.3.1.access-to-premises-and-records"
abbrev dismissalInsufficientSource := "inso.26.1.1.dismissal-insufficient-assets"
abbrev advanceOrDeferralBarsSource := "inso.26.1.2.advance-or-deferral-bars-dismissal"

private def fact (source label : String) (value : Evidence) : Guard := .fact label value [source]

/-! ## Vorläufige Maßnahmen (§ 21) -/

inductive MeasureKind where
  | preliminaryAdministrator
  | preliminaryCreditorsCommittee
  | generalProhibition
  | consentReservation
  | enforcementProhibition
  | mailBlock
  | securedUse
  deriving BEq, DecidableEq, Repr

def measureSource : MeasureKind → String
  | .preliminaryAdministrator => preliminaryAdministratorSource
  | .preliminaryCreditorsCommittee => preliminaryCreditorsCommitteeSource
  | .generalProhibition => prohibitionOrConsentSource
  | .consentReservation => prohibitionOrConsentSource
  | .enforcementProhibition => enforcementProhibitionSource
  | .mailBlock => preliminaryMailBlockSource
  | .securedUse => useOfSecuredObjectsSource

def measureBranchId : MeasureKind → String
  | .preliminaryAdministrator => "inso-21-2-1-preliminary-administrator"
  | .preliminaryCreditorsCommittee => "inso-21-2-1a-preliminary-creditors-committee"
  | .generalProhibition => "inso-21-2-2-general-prohibition"
  | .consentReservation => "inso-21-2-2-consent-reservation"
  | .enforcementProhibition => "inso-21-2-3-enforcement-prohibition"
  | .mailBlock => "inso-21-2-4-preliminary-mail-block"
  | .securedUse => "inso-21-2-5-use-of-secured-objects"

def measureOutcome : MeasureKind → String
  | .preliminaryAdministrator => "Ein vorläufiger Insolvenzverwalter ist bestellt"
  | .preliminaryCreditorsCommittee => "Ein vorläufiger Gläubigerausschuss ist eingesetzt"
  | .generalProhibition => "Dem Schuldner ist ein allgemeines Verfügungsverbot auferlegt"
  | .consentReservation =>
      "Verfügungen des Schuldners sind nur mit Zustimmung des vorläufigen Insolvenzverwalters wirksam"
  | .enforcementProhibition =>
      "Maßnahmen der Zwangsvollstreckung gegen den Schuldner sind untersagt oder einstweilen eingestellt, soweit nicht unbewegliche Gegenstände betroffen sind"
  | .mailBlock => "Eine vorläufige Postsperre ist angeordnet"
  | .securedUse =>
      "Gegenstände nach § 166 InsO dürfen vom Gläubiger nicht verwertet oder eingezogen werden"

def allMeasureKinds : List MeasureKind :=
  [.preliminaryAdministrator, .preliminaryCreditorsCommittee, .generalProhibition,
   .consentReservation, .enforcementProhibition, .mailBlock, .securedUse]

/-- Ein Eröffnungsverfahren. Alle statusrechtlichen Voraussetzungen sind als
    `Evidence`-Prämissen ausdrücklich festzustellen; sie werden nicht aus anderen
    Feldern abgeleitet. -/
structure Proceeding where
  debtorName : String
  applicationAdmissible : Evidence := .unknown
  naturalPerson : Evidence := .unknown
  adverseChangeThreatened : Evidence := .unknown
  preliminaryAdministratorAppointed : Evidence := .unknown
  committeeInstalled : Evidence := .unknown
  generalProhibition : Evidence := .unknown
  consentReservationOrdered : Evidence := .unknown
  enforcementStayOrdered : Evidence := .unknown
  mailBlockOrdered : Evidence := .unknown
  securedUseOrdered : Evidence := .unknown
  otherMeasuresInsufficient : Evidence := .unknown
  debtorHeard : Evidence := .unknown
  businessOperated : Evidence := .unknown
  dutiesBeyondAbs1 : Bool := false
  assetsWillNotCoverCosts : Evidence := .unknown
  advancePaid : Evidence := .unknown
  costsDeferred : Evidence := .unknown
  deriving Repr

def measureEvidence (p : Proceeding) : MeasureKind → Evidence
  | .preliminaryAdministrator => p.preliminaryAdministratorAppointed
  | .preliminaryCreditorsCommittee => p.committeeInstalled
  | .generalProhibition => p.generalProhibition
  | .consentReservation => p.consentReservationOrdered
  | .enforcementProhibition => p.enforcementStayOrdered
  | .mailBlock => p.mailBlockOrdered
  | .securedUse => p.securedUseOrdered

def Proceeding.administratorAppointed (p : Proceeding) : Guard :=
  fact preliminaryAdministratorSource
    "Ein vorläufiger Insolvenzverwalter ist bestellt" p.preliminaryAdministratorAppointed

def Proceeding.generalProhibitionImposed (p : Proceeding) : Guard :=
  fact prohibitionOrConsentSource
    "Dem Schuldner ist ein allgemeines Verfügungsverbot auferlegt" p.generalProhibition

/-! ## § 20 Auskunfts- und Mitwirkungspflicht, Hinweis -/

def Proceeding.debtorCooperation (p : Proceeding) : Guard := .all [
  .check "Der Schuldner ist bezeichnet" !p.debtorName.isEmpty,
  fact debtorCooperationSource
    "Der Antrag auf Eröffnung des Insolvenzverfahrens ist zulässig" p.applicationAdmissible]

def Proceeding.dischargeHint (p : Proceeding) : Guard := .all [
  .check "Der Schuldner ist bezeichnet" !p.debtorName.isEmpty,
  fact dischargeHintSource "Der Schuldner ist eine natürliche Person" p.naturalPerson]

/-! ## § 21 Anordnung vorläufiger Maßnahmen -/

def Proceeding.courtProtectiveDuty (p : Proceeding) : Guard := .all [
  .check "Der Schuldner ist bezeichnet" !p.debtorName.isEmpty,
  fact courtProtectiveDutySource
    "Eine den Gläubigern nachteilige Veränderung in der Vermögenslage des Schuldners droht"
    p.adverseChangeThreatened]

def Proceeding.protectiveMeasureOrdered (p : Proceeding) (kind : MeasureKind) : Guard := .all [
  .check "Der Schuldner ist bezeichnet" !p.debtorName.isEmpty,
  fact courtProtectiveDutySource
    "Eine den Gläubigern nachteilige Veränderung in der Vermögenslage des Schuldners droht"
    p.adverseChangeThreatened,
  fact (measureSource kind) (measureOutcome kind) (measureEvidence p kind)]

def Proceeding.coerciveAppearance (p : Proceeding) : Guard := .all [
  .check "Der Schuldner ist bezeichnet" !p.debtorName.isEmpty,
  fact coerciveAppearanceSource "Andere Maßnahmen reichen nicht aus" p.otherMeasuresInsufficient,
  fact coerciveAppearanceSource "Der Schuldner ist angehört worden" p.debtorHeard]

/-! ## § 22 Rechtsstellung des vorläufigen Insolvenzverwalters -/

def Proceeding.powersTransferred (p : Proceeding) : Guard := .all [
  .check "Der Schuldner ist bezeichnet" !p.debtorName.isEmpty,
  p.administratorAppointed,
  p.generalProhibitionImposed]

def Proceeding.secureAndPreserveDuty (p : Proceeding) : Guard := p.powersTransferred

def Proceeding.continueBusinessDuty (p : Proceeding) : Guard := .all [
  p.powersTransferred,
  fact continueBusinessSource "Der Schuldner betreibt ein Unternehmen" p.businessOperated]

def Proceeding.examineCostCoverageDuty (p : Proceeding) : Guard := p.powersTransferred

def Proceeding.dutiesWithoutProhibition (p : Proceeding) : Guard := .all [
  .check "Der Schuldner ist bezeichnet" !p.debtorName.isEmpty,
  p.administratorAppointed,
  .neg p.generalProhibitionImposed]

def Proceeding.dutiesCapped (p : Proceeding) : Guard := .all [
  p.dutiesWithoutProhibition,
  .check "Die Pflichten gehen nicht über die Pflichten nach Absatz 1 Satz 2 hinaus"
    !p.dutiesBeyondAbs1]

def Proceeding.accessToPremises (p : Proceeding) : Guard := .all [
  .check "Der Schuldner ist bezeichnet" !p.debtorName.isEmpty,
  p.administratorAppointed]

/-! ## § 26 Abweisung mangels Masse -/

def Proceeding.dismissalForInsufficientAssets (p : Proceeding) : Guard := .all [
  .check "Der Schuldner ist bezeichnet" !p.debtorName.isEmpty,
  fact dismissalInsufficientSource
    "Das Vermögen des Schuldners wird voraussichtlich nicht ausreichen, um die Kosten des Verfahrens zu decken"
    p.assetsWillNotCoverCosts,
  .neg (fact advanceOrDeferralBarsSource
    "Ein ausreichender Geldbetrag wird vorgeschossen" p.advancePaid),
  .neg (fact advanceOrDeferralBarsSource
    "Die Kosten werden nach § 4a gestundet" p.costsDeferred)]

def Proceeding.dismissalBarred (p : Proceeding) : Guard := .all [
  .check "Der Schuldner ist bezeichnet" !p.debtorName.isEmpty,
  fact dismissalInsufficientSource
    "Das Vermögen des Schuldners wird voraussichtlich nicht ausreichen, um die Kosten des Verfahrens zu decken"
    p.assetsWillNotCoverCosts,
  .any [
    fact advanceOrDeferralBarsSource
      "Ein ausreichender Geldbetrag wird vorgeschossen" p.advancePaid,
    fact advanceOrDeferralBarsSource
      "Die Kosten werden nach § 4a gestundet" p.costsDeferred]]

/-! ## Fallbefunde -/

def Proceeding.findings (p : Proceeding) : List (Branch String) :=
  [⟨"inso-20-debtor-cooperation", [debtorCooperationSource], p.debtorName,
      "Der Schuldner hat die zur Entscheidung über den Antrag erforderlichen Auskünfte zu erteilen und das Insolvenzgericht auch sonst zu unterstützen",
      p.debtorCooperation, none⟩,
   ⟨"inso-20-discharge-hint", [dischargeHintSource], p.debtorName,
      "Der Schuldner soll darauf hingewiesen werden, dass er nach Maßgabe der §§ 286 bis 303a Restschuldbefreiung erlangen kann",
      p.dischargeHint, none⟩,
   ⟨"inso-21-court-protective-duty", [courtProtectiveDutySource], p.debtorName,
      "Das Insolvenzgericht hat alle erforderlichen Maßnahmen zu treffen, um eine den Gläubigern nachteilige Veränderung der Vermögenslage bis zur Entscheidung über den Antrag zu verhüten",
      p.courtProtectiveDuty, none⟩,
   ⟨"inso-21-3-coercive-appearance", [coerciveAppearanceSource], p.debtorName,
      "Das Gericht kann den Schuldner zwangsweise vorführen und nach Anhörung in Haft nehmen lassen",
      p.coerciveAppearance, none⟩,
   ⟨"inso-22-1-powers-transfer",
      [powersTransferSource, preliminaryAdministratorSource, prohibitionOrConsentSource], p.debtorName,
      "Die Verwaltungs- und Verfügungsbefugnis über das Vermögen des Schuldners geht auf den vorläufigen Insolvenzverwalter über",
      p.powersTransferred, none⟩,
   ⟨"inso-22-1-secure-and-preserve",
      [secureAndPreserveSource, powersTransferSource, preliminaryAdministratorSource, prohibitionOrConsentSource],
      p.debtorName,
      "Der vorläufige Insolvenzverwalter hat das Vermögen des Schuldners zu sichern und zu erhalten",
      p.secureAndPreserveDuty, none⟩,
   ⟨"inso-22-1-continue-business",
      [continueBusinessSource, powersTransferSource, preliminaryAdministratorSource, prohibitionOrConsentSource],
      p.debtorName,
      "Der vorläufige Insolvenzverwalter hat ein Unternehmen, das der Schuldner betreibt, bis zur Entscheidung über die Eröffnung des Insolvenzverfahrens fortzuführen",
      p.continueBusinessDuty, none⟩,
   ⟨"inso-22-1-examine-cost-coverage",
      [examineCostCoverageSource, powersTransferSource, preliminaryAdministratorSource, prohibitionOrConsentSource],
      p.debtorName,
      "Der vorläufige Insolvenzverwalter hat zu prüfen, ob das Vermögen des Schuldners die Kosten des Verfahrens decken wird",
      p.examineCostCoverageDuty, none⟩,
   ⟨"inso-22-2-court-defines-duties",
      [courtDefinesDutiesSource, preliminaryAdministratorSource, prohibitionOrConsentSource], p.debtorName,
      "Das Gericht bestimmt die Pflichten des vorläufigen Insolvenzverwalters",
      p.dutiesWithoutProhibition, none⟩,
   ⟨"inso-22-2-duties-capped",
      [dutiesCappedSource, courtDefinesDutiesSource, preliminaryAdministratorSource, prohibitionOrConsentSource],
      p.debtorName,
      "Die vom Gericht bestimmten Pflichten dürfen nicht über die Pflichten nach Absatz 1 Satz 2 hinausgehen",
      p.dutiesCapped, none⟩,
   ⟨"inso-22-3-access-to-premises",
      [accessToPremisesSource, preliminaryAdministratorSource], p.debtorName,
      "Der vorläufige Insolvenzverwalter ist berechtigt, die Geschäftsräume des Schuldners zu betreten und dort Nachforschungen anzustellen",
      p.accessToPremises, none⟩,
   ⟨"inso-26-1-dismissal-insufficient-assets",
      [dismissalInsufficientSource, advanceOrDeferralBarsSource], p.debtorName,
      "Das Insolvenzgericht weist den Antrag auf Eröffnung des Insolvenzverfahrens ab",
      p.dismissalForInsufficientAssets, none⟩,
   ⟨"inso-26-1-dismissal-barred",
      [advanceOrDeferralBarsSource, dismissalInsufficientSource], p.debtorName,
      "Die Abweisung unterbleibt, weil ein ausreichender Geldbetrag vorgeschossen wird oder die Kosten nach § 4a gestundet werden",
      p.dismissalBarred, none⟩]
  ++ allMeasureKinds.map fun kind =>
    ⟨measureBranchId kind, [courtProtectiveDutySource, measureSource kind], p.debtorName,
     measureOutcome kind, p.protectiveMeasureOrdered kind, none⟩

namespace Examples

def allMeasures : Proceeding := {
  debtorName := "Maximilian Beispiel"
  applicationAdmissible := .yes
  naturalPerson := .yes
  adverseChangeThreatened := .yes
  preliminaryAdministratorAppointed := .yes
  committeeInstalled := .yes
  generalProhibition := .yes
  consentReservationOrdered := .no
  enforcementStayOrdered := .yes
  mailBlockOrdered := .yes
  securedUseOrdered := .yes
  otherMeasuresInsufficient := .yes
  debtorHeard := .yes
  businessOperated := .yes
  dutiesBeyondAbs1 := false
  assetsWillNotCoverCosts := .no
  advancePaid := .no
  costsDeferred := .no }

def consentOnly : Proceeding := { allMeasures with
  naturalPerson := .no
  committeeInstalled := .no
  generalProhibition := .no
  consentReservationOrdered := .yes
  enforcementStayOrdered := .no
  mailBlockOrdered := .no
  securedUseOrdered := .no
  otherMeasuresInsufficient := .no
  debtorHeard := .no }

def overbroadDuties : Proceeding := { consentOnly with dutiesBeyondAbs1 := true }

def coerciveWithoutHearing : Proceeding := { allMeasures with debtorHeard := .no }

def administratorWithoutBusiness : Proceeding := { allMeasures with businessOperated := .no }

def dismissalCase : Proceeding := {
  debtorName := "Beispiel GmbH"
  applicationAdmissible := .yes
  naturalPerson := .no
  adverseChangeThreatened := .no
  preliminaryAdministratorAppointed := .no
  committeeInstalled := .no
  generalProhibition := .no
  consentReservationOrdered := .no
  enforcementStayOrdered := .no
  mailBlockOrdered := .no
  securedUseOrdered := .no
  otherMeasuresInsufficient := .no
  debtorHeard := .no
  businessOperated := .no
  dutiesBeyondAbs1 := false
  assetsWillNotCoverCosts := .yes
  advancePaid := .no
  costsDeferred := .no }

def advanceCase : Proceeding := { dismissalCase with advancePaid := .yes }

def deferralCase : Proceeding := { dismissalCase with costsDeferred := .yes }

def openCase : Proceeding := { debtorName := "Unbekannter Schuldner" }

theorem debtor_cooperation_requires_admissible_application :
    allMeasures.debtorCooperation.established ∧
    ({ allMeasures with applicationAdmissible := .no } : Proceeding).debtorCooperation.established = false := by decide

theorem discharge_hint_requires_natural_person :
    allMeasures.dischargeHint.established ∧
    consentOnly.dischargeHint.established = false := by decide

theorem court_protective_duty_when_adverse_change_threatened :
    allMeasures.courtProtectiveDuty.established ∧
    dismissalCase.courtProtectiveDuty.established = false ∧
    openCase.courtProtectiveDuty.established = false := by decide

theorem preliminary_measures_supported_when_ordered :
    (allMeasures.protectiveMeasureOrdered .preliminaryAdministrator).established ∧
    (allMeasures.protectiveMeasureOrdered .preliminaryCreditorsCommittee).established ∧
    (allMeasures.protectiveMeasureOrdered .generalProhibition).established ∧
    (allMeasures.protectiveMeasureOrdered .enforcementProhibition).established ∧
    (allMeasures.protectiveMeasureOrdered .mailBlock).established ∧
    (allMeasures.protectiveMeasureOrdered .securedUse).established ∧
    (allMeasures.protectiveMeasureOrdered .consentReservation).established = false := by decide

theorem consent_reservation_instead_of_general_prohibition :
    (consentOnly.protectiveMeasureOrdered .consentReservation).established ∧
    (consentOnly.protectiveMeasureOrdered .generalProhibition).established = false ∧
    consentOnly.powersTransferred.established = false := by decide

theorem coercive_appearance_requires_insufficient_measures_and_hearing :
    allMeasures.coerciveAppearance.established ∧
    coerciveWithoutHearing.coerciveAppearance.established = false ∧
    ({ allMeasures with otherMeasuresInsufficient := .no } : Proceeding).coerciveAppearance.established = false := by decide

theorem powers_transfer_requires_administrator_and_general_prohibition :
    allMeasures.powersTransferred.established ∧
    consentOnly.powersTransferred.established = false ∧
    ({ allMeasures with preliminaryAdministratorAppointed := .no } : Proceeding).powersTransferred.established = false := by decide

theorem administrator_duties_under_general_prohibition :
    allMeasures.secureAndPreserveDuty.established ∧
    allMeasures.examineCostCoverageDuty.established ∧
    allMeasures.continueBusinessDuty.established ∧
    administratorWithoutBusiness.continueBusinessDuty.established = false ∧
    administratorWithoutBusiness.secureAndPreserveDuty.established := by decide

theorem duties_without_prohibition_court_defined_and_capped :
    consentOnly.dutiesWithoutProhibition.established ∧
    consentOnly.dutiesCapped.established ∧
    overbroadDuties.dutiesWithoutProhibition.established ∧
    overbroadDuties.dutiesCapped.established = false ∧
    allMeasures.dutiesWithoutProhibition.established = false := by decide

theorem administrator_access_requires_appointment :
    allMeasures.accessToPremises.established ∧
    consentOnly.accessToPremises.established ∧
    dismissalCase.accessToPremises.established = false := by decide

theorem dismissal_for_insufficient_assets_without_advance_or_deferral :
    dismissalCase.dismissalForInsufficientAssets.established ∧
    advanceCase.dismissalForInsufficientAssets.established = false ∧
    deferralCase.dismissalForInsufficientAssets.established = false ∧
    ({ dismissalCase with assetsWillNotCoverCosts := .no } : Proceeding).dismissalForInsufficientAssets.established = false := by decide

theorem advance_or_deferral_bars_dismissal :
    advanceCase.dismissalBarred.established ∧
    deferralCase.dismissalBarred.established ∧
    dismissalCase.dismissalBarred.established = false := by decide

private def demo (id description : String) (findings : List (Branch String)) : PackageCase :=
  ⟨"inso-" ++ id, description, findings, none, [],
    ["Alle statusrechtlichen Voraussetzungen, Prognosen und angeordneten Maßnahmen sind synthetische, ausdrücklich festgestellte Prämissen; sie werden nicht aus anderen Feldern oder Beträgen abgeleitet."]⟩

def cases : List PackageCase := [
  demo "20-21-all-measures" "Zulässiger Antrag, drohende nachteilige Veränderung und vorläufige Maßnahmen mit allgemeinem Verfügungsverbot sind festgestellt."
    allMeasures.findings,
  demo "21-2-consent-reservation" "Statt eines allgemeinen Verfügungsverbots ist nur die Zustimmung des vorläufigen Insolvenzverwalters angeordnet."
    consentOnly.findings,
  demo "22-2-overbroad-duties" "Vorläufiger Insolvenzverwalter ohne allgemeines Verfügungsverbot; die bestimmten Pflichten gehen über Absatz 1 Satz 2 hinaus."
    overbroadDuties.findings,
  demo "21-3-coercive-without-hearing" "Andere Maßnahmen reichen nicht aus, eine Anhörung des Schuldners ist nicht festgestellt."
    coerciveWithoutHearing.findings,
  demo "22-1-administrator-without-business" "Vorläufiger Insolvenzverwalter mit allgemeinem Verfügungsverbot, ein vom Schuldner betriebenes Unternehmen ist nicht festgestellt."
    administratorWithoutBusiness.findings,
  demo "26-dismissal-insufficient-assets" "Das Vermögen deckt die Kosten voraussichtlich nicht; weder ein Vorschuss noch eine Stundung sind festgestellt."
    dismissalCase.findings,
  demo "26-advance-bars-dismissal" "Das Vermögen deckt die Kosten voraussichtlich nicht, aber ein ausreichender Geldbetrag ist vorgeschossen."
    advanceCase.findings,
  demo "26-deferral-bars-dismissal" "Das Vermögen deckt die Kosten voraussichtlich nicht, aber die Kosten sind nach § 4a gestundet."
    deferralCase.findings,
  demo "20-open-proceedings" "Die Voraussetzungen des Eröffnungsverfahrens sind nicht festgestellt."
    openCase.findings
]

end Examples

def package : Package :=
  ⟨"preliminary-procedure", "Eröffnungsverfahren und vorläufige Maßnahmen nach §§ 20 bis 22, 26 Abs. 1 InsO", Examples.cases⟩

end GermanLegalLean.InsO.PreliminaryProcedure
