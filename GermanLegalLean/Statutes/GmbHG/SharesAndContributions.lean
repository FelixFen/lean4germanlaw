import GermanLegalLean.Statutes.BGB.Package

namespace GermanLegalLean.GmbHG.SharesAndContributions

open BGB (Branch Package PackageCase)

abbrev legalPersonSource := "gmbh.13.1.1.legal-person-own-rights-and-duties"
abbrev onlyCompanyAssetsSource := "gmbh.13.2.1.creditors-rely-only-on-company-assets"
abbrev contributionEveryShareSource := "gmbh.14.1.contribution-on-every-share"
abbrev formationAmountSource := "gmbh.14.2.amount-by-nominal-at-formation"
abbrev increaseAmountSource := "gmbh.14.3.amount-by-nominal-on-capital-increase"
abbrev notarialAssignmentSource := "gmbh.15.3.1.notarial-form-for-assignment"
abbrev obligationFormSource := "gmbh.15.4.1.notarial-form-for-obligation-to-assign"
abbrev cureSource := "gmbh.15.4.2.cure-by-later-notarial-assignment"
abbrev contractRequirementsSource := "gmbh.15.5.1.contract-may-add-assignment-requirements"
abbrev listedOnlySource := "gmbh.16.1.1.only-listed-person-counts-as-holder"
abbrev actFromStartSource := "gmbh.16.1.2.act-valid-if-list-filed-without-delay"
abbrev arrearsLiabilitySource := "gmbh.16.2.1.acquirer-liable-for-arrears-beside-transferor"
abbrev goodFaithBasicSource := "gmbh.16.3.1.good-faith-acquisition-from-non-entitled"
abbrev goodFaithExceptionSource := "gmbh.16.3.2.exception-for-incorrect-list-under-three-years"
abbrev goodFaithBarSource := "gmbh.16.3.3.no-good-faith-on-knowledge-or-gross-negligence"
abbrev noExemptionSource := "gmbh.19.2.1.no-exemption-from-contribution-duty"
abbrev setOffSource := "gmbh.19.2.2.setoff-only-with-agreed-in-kind-claim"
abbrev capitalReductionCapSource := "gmbh.19.3.1.exemption-by-capital-reduction-capped-at-reduction"
abbrev concealedInKindSource := "gmbh.19.4.1.concealed-in-kind-does-not-free-cash-contribution"
abbrev limitationSource := "gmbh.19.6.1.limitation-ten-years-from-origin"

private def fact (source label : String) (value : Evidence) : Guard := .fact label value [source]

structure Facts where
  subject : String := "Muster-GmbH"
  shareholder : String := "Gesellschafter G"
  subjectIsCompany : Bool := false
  legalPersonalityEstablished : Evidence := .unknown
  onlyCompanyAssetsLiable : Evidence := .unknown
  contributionOwedOnShare : Evidence := .unknown
  amountByFormationNominal : Evidence := .unknown
  nominalAtFormation : Nat := 0
  amountByCapitalIncreaseNominal : Evidence := .unknown
  capitalIncreaseNominal : Nat := 0
  contributionAmount : Nat := 0
  notarialAssignmentForm : Evidence := .unknown
  obligationAgreementForm : Evidence := .unknown
  laterNotarialAssignmentContract : Evidence := .unknown
  contractImposesFurtherRequirement : Evidence := .unknown
  listedAsHolder : Evidence := .unknown
  acquirerActInCompanyRelation : Evidence := .unknown
  listFiledWithoutDelay : Evidence := .unknown
  acquirerCountsAsHolder : Evidence := .unknown
  arrearsAtTransition : Evidence := .unknown
  transferorListed : Evidence := .unknown
  fromNonEntitledByTransaction : Evidence := .unknown
  listIncorrectYears : Nat := 0
  incorrectNotAttributable : Evidence := .unknown
  acquirerKnewLackingEntitlement : Evidence := .unknown
  acquirerGrosslyNegligentUnknown : Evidence := .unknown
  contradictionAssignedToList : Evidence := .unknown
  purportedExemptionFromContribution : Evidence := .unknown
  setOffClaimFromAgreedInKind : Evidence := .unknown
  capitalReductionOccurred : Evidence := .unknown
  capitalReductionAmount : Nat := 0
  exemptedAmountByReduction : Nat := 0
  concealedInKindAssessment : Evidence := .unknown
  elapsedYearsSinceOrigin : Nat := 0
  deriving Repr

def legalPersonRule (facts : Facts) : Branch String :=
  ⟨"gmbh-13-legal-person", [legalPersonSource], facts.subject,
    "Die Gesellschaft hat selbständig ihre Rechte und Pflichten und kann vor Gericht klagen und verklagt werden.",
    .all [.check "Die Gesellschaft ist bezeichnet" !facts.subject.isEmpty,
      .check "Gegenstand ist die Gesellschaft mit beschränkter Haftung" facts.subjectIsCompany,
      fact legalPersonSource "Die Gesellschaft hat selbständig ihre Rechte und Pflichten und kann Grundstücke erwerben, klagen und verklagt werden" facts.legalPersonalityEstablished], none⟩

def onlyCompanyAssetsRule (facts : Facts) : Branch String :=
  ⟨"gmbh-13-only-company-assets", [onlyCompanyAssetsSource], facts.subject,
    "Den Gläubigern haftet für Verbindlichkeiten der Gesellschaft nur das Gesellschaftsvermögen.",
    .all [.check "Gegenstand ist die Gesellschaft mit beschränkter Haftung" facts.subjectIsCompany,
      fact onlyCompanyAssetsSource "Nur das Gesellschaftsvermögen haftet den Gläubigern" facts.onlyCompanyAssetsLiable], none⟩

def contributionEveryShareRule (facts : Facts) : Branch String :=
  ⟨"gmbh-14-contribution-on-every-share", [contributionEveryShareSource], facts.shareholder,
    "Auf jeden Geschäftsanteil ist eine Einlage zu leisten.",
    .all [.check "Der Gesellschafter ist bezeichnet" !facts.shareholder.isEmpty,
      fact contributionEveryShareSource "Für den Geschäftsanteil ist eine Einlage zu leisten" facts.contributionOwedOnShare], none⟩

def amountByFormationNominalRule (facts : Facts) : Branch String :=
  ⟨"gmbh-14-amount-by-formation-nominal", [formationAmountSource], facts.shareholder,
    "Die Höhe der Einlage richtet sich nach dem im Gesellschaftsvertrag bei Errichtung festgesetzten Nennbetrag.",
    .all [.check "Der Nennbetrag bei Errichtung ist positiv und die Einlage entspricht ihm" (0 < facts.nominalAtFormation && facts.contributionAmount == facts.nominalAtFormation),
      fact formationAmountSource "Der maßgebliche Nennbetrag wurde bei Errichtung im Gesellschaftsvertrag festgesetzt" facts.amountByFormationNominal], none⟩

def amountByCapitalIncreaseNominalRule (facts : Facts) : Branch String :=
  ⟨"gmbh-14-amount-by-increase-nominal", [increaseAmountSource], facts.shareholder,
    "Im Fall der Kapitalerhöhung bestimmt sich die Höhe der Einlage nach dem in der Übernahmeerklärung festgesetzten Nennbetrag.",
    .all [.check "Der Nennbetrag der Übernahmeerklärung ist positiv und die Einlage entspricht ihm" (0 < facts.capitalIncreaseNominal && facts.contributionAmount == facts.capitalIncreaseNominal),
      fact increaseAmountSource "Es liegt eine Kapitalerhöhung mit Übernahmeerklärung vor" facts.amountByCapitalIncreaseNominal], none⟩

def notarialAssignmentRule (facts : Facts) : Branch String :=
  ⟨"gmbh-15-notarial-assignment", [notarialAssignmentSource], facts.shareholder,
    "Die Abtretung des Geschäftsanteils ist durch einen in notarieller Form geschlossenen Vertrag wirksam.",
    .all [.check "Der Gesellschafter ist bezeichnet" !facts.shareholder.isEmpty,
      fact notarialAssignmentSource "Der Abtretungsvertrag wurde in notarieller Form geschlossen" facts.notarialAssignmentForm], none⟩

def obligationDirectRule (facts : Facts) : Branch String :=
  ⟨"gmbh-15-obligation-direct", [obligationFormSource], facts.shareholder,
    "Die Vereinbarung der Verpflichtung zur Abtretung ist wirksam, weil die notarielle Form eingehalten ist.",
    .all [.check "Der Gesellschafter ist bezeichnet" !facts.shareholder.isEmpty,
      fact obligationFormSource "Die Verpflichtungsvereinbarung wurde in notarieller Form geschlossen" facts.obligationAgreementForm], none⟩

def obligationCuredRule (facts : Facts) : Branch String :=
  ⟨"gmbh-15-obligation-cured", [obligationFormSource, cureSource], facts.shareholder,
    "Die ohne notarielle Form getroffene Verpflichtungsvereinbarung wird durch den späteren notariellen Abtretungsvertrag gültig.",
    .all [.check "Der Gesellschafter ist bezeichnet" !facts.shareholder.isEmpty,
      .deny (fact obligationFormSource "Die Verpflichtungsvereinbarung wurde in notarieller Form geschlossen" facts.obligationAgreementForm),
      fact cureSource "Der Abtretungsvertrag wurde später in notarieller Form geschlossen" facts.laterNotarialAssignmentContract], none⟩

def contractRequirementsRule (facts : Facts) : Branch String :=
  ⟨"gmbh-15-contract-requirements", [contractRequirementsSource], facts.shareholder,
    "Die Abtretung kann durch den Gesellschaftsvertrag an weitere Voraussetzungen, insbesondere die Genehmigung der Gesellschaft, geknüpft sein.",
    .all [.check "Der Gesellschafter ist bezeichnet" !facts.shareholder.isEmpty,
      fact contractRequirementsSource "Der Gesellschaftsvertrag knüpft die Abtretung an weitere Voraussetzungen oder die Genehmigung der Gesellschaft" facts.contractImposesFurtherRequirement], none⟩

def listedOnlyRule (facts : Facts) : Branch String :=
  ⟨"gmbh-16-only-listed-holder", [listedOnlySource], facts.shareholder,
    "Im Verhältnis zur Gesellschaft gilt nur als Inhaber, wer in der aufgenommenen Gesellschafterliste eingetragen ist.",
    .all [.check "Der Gesellschafter ist bezeichnet" !facts.shareholder.isEmpty,
      fact listedOnlySource "Die Person ist als Inhaber in der im Handelsregister aufgenommenen Gesellschafterliste eingetragen" facts.listedAsHolder], none⟩

def actFromStartRule (facts : Facts) : Branch String :=
  ⟨"gmbh-16-act-valid-from-start", [actFromStartSource], facts.shareholder,
    "Die Rechtshandlung des Erwerbers gilt als von Anfang an wirksam, weil die Liste unverzüglich nach der Handlung aufgenommen wurde.",
    .all [fact actFromStartSource "Der Erwerber nahm eine Rechtshandlung in Bezug auf das Gesellschaftsverhältnis vor" facts.acquirerActInCompanyRelation,
      fact actFromStartSource "Die Liste wurde unverzüglich nach der Rechtshandlung in das Handelsregister aufgenommen" facts.listFiledWithoutDelay], none⟩

def acquirerLiableForArrearsRule (facts : Facts) : Branch String :=
  ⟨"gmbh-16-acquirer-liable-for-arrears", [arrearsLiabilitySource], facts.shareholder,
    "Der Erwerber haftet neben dem Veräußerer für die zu diesem Zeitpunkt rückständigen Einlageverpflichtungen.",
    .all [fact arrearsLiabilitySource "Der Erwerber gilt ab diesem Zeitpunkt im Verhältnis zur Gesellschaft als Inhaber" facts.acquirerCountsAsHolder,
      fact arrearsLiabilitySource "Einlageverpflichtungen waren zu diesem Zeitpunkt rückständig" facts.arrearsAtTransition], none⟩

def goodFaithAcquisitionRule (facts : Facts) : Branch String :=
  ⟨"gmbh-16-good-faith-acquisition", [goodFaithBasicSource, goodFaithExceptionSource, goodFaithBarSource], facts.shareholder,
    "Der Erwerber kann den Geschäftsanteil wirksam vom Nichtberechtigten erwerben.",
    .all [fact goodFaithBasicSource "Der Veräußerer ist als Inhaber in der aufgenommenen Gesellschafterliste eingetragen" facts.transferorListed,
      fact goodFaithBasicSource "Der Erwerb erfolgt durch Rechtsgeschäft vom Nichtberechtigten" facts.fromNonEntitledByTransaction,
      .any [.check "Die Liste ist zum Erwerbszeitpunkt mindestens drei Jahre unrichtig" (facts.listIncorrectYears >= 3),
        .deny (fact goodFaithExceptionSource "Die Unrichtigkeit der Liste ist dem Berechtigten nicht zuzurechnen" facts.incorrectNotAttributable)],
      .deny (fact goodFaithBarSource "Dem Erwerber war die mangelnde Berechtigung bekannt" facts.acquirerKnewLackingEntitlement),
      .deny (fact goodFaithBarSource "Dem Erwerber war die mangelnde Berechtigung infolge grober Fahrlässigkeit unbekannt" facts.acquirerGrosslyNegligentUnknown),
      .deny (fact goodFaithBarSource "Der Liste ist ein Widerspruch zugeordnet" facts.contradictionAssignedToList)], none⟩

def noExemptionRule (facts : Facts) : Branch String :=
  ⟨"gmbh-19-no-exemption", [noExemptionSource], facts.shareholder,
    "Die Gesellschafter können von der Verpflichtung zur Leistung der Einlagen nicht befreit werden; eine beanspruchte Befreiung ist unwirksam.",
    .all [.check "Der Gesellschafter ist bezeichnet" !facts.shareholder.isEmpty,
      fact noExemptionSource "Eine Befreiung von der Einlagepflicht wurde beansprucht" facts.purportedExemptionFromContribution], none⟩

def setOffRule (facts : Facts) : Branch String :=
  ⟨"gmbh-19-setoff", [setOffSource], facts.shareholder,
    "Die Aufrechnung gegen den Anspruch der Gesellschaft ist mit der Forderung aus der vereinbarten Überlassung von Vermögensgegenständen zulässig.",
    .all [.check "Der Gesellschafter ist bezeichnet" !facts.shareholder.isEmpty,
      fact setOffSource "Die Forderung stammt aus der Überlassung von Vermögensgegenständen, deren Anrechnung auf die Einlage vereinbart wurde" facts.setOffClaimFromAgreedInKind], none⟩

def capitalReductionCapRule (facts : Facts) : Branch String :=
  ⟨"gmbh-19-capital-reduction-cap", [capitalReductionCapSource], facts.shareholder,
    "Eine Befreiung durch Kapitalherabsetzung ist höchstens in Höhe des Betrags wirksam, um den das Stammkapital herabgesetzt wurde.",
    .all [fact capitalReductionCapSource "Das Stammkapital wurde herabgesetzt" facts.capitalReductionOccurred,
      .check "Die Kapitalherabsetzung ist positiv" (0 < facts.capitalReductionAmount),
      .check "Der befreite Betrag übersteigt nicht die Kapitalherabsetzung" (facts.exemptedAmountByReduction <= facts.capitalReductionAmount)], none⟩

def concealedInKindRule (facts : Facts) : Branch String :=
  ⟨"gmbh-19-concealed-in-kind", [concealedInKindSource], facts.shareholder,
    "Eine verdeckte Sacheinlage befreit den Gesellschafter nicht von seiner Geldeinlageverpflichtung.",
    .all [.check "Der Gesellschafter ist bezeichnet" !facts.shareholder.isEmpty,
      fact concealedInKindSource "Die Geldeinlage ist bei wirtschaftlicher Betrachtung als Sacheinlage zu bewerten" facts.concealedInKindAssessment], none⟩

def limitationRule (facts : Facts) : Branch String :=
  ⟨"gmbh-19-limitation-ten-years", [limitationSource], facts.subject,
    "Der Anspruch der Gesellschaft auf Leistung der Einlagen ist noch nicht verjährt.",
    .all [.check "Die Gesellschaft ist bezeichnet" !facts.subject.isEmpty,
      .check "Weniger als zehn volle Jahre sind seit der Entstehung vergangen" (facts.elapsedYearsSinceOrigin < 10)], none⟩

def findings (facts : Facts) : List (Branch String) :=
  [legalPersonRule facts, onlyCompanyAssetsRule facts, contributionEveryShareRule facts,
    amountByFormationNominalRule facts, amountByCapitalIncreaseNominalRule facts,
    notarialAssignmentRule facts, obligationDirectRule facts, obligationCuredRule facts,
    contractRequirementsRule facts, listedOnlyRule facts, actFromStartRule facts,
    acquirerLiableForArrearsRule facts, goodFaithAcquisitionRule facts, noExemptionRule facts,
    setOffRule facts, capitalReductionCapRule facts, concealedInKindRule facts, limitationRule facts]

namespace Examples

private def base : Facts := {
  subjectIsCompany := true
  legalPersonalityEstablished := .yes
  onlyCompanyAssetsLiable := .yes
  contributionOwedOnShare := .yes
  amountByFormationNominal := .yes
  nominalAtFormation := 100
  amountByCapitalIncreaseNominal := .no
  capitalIncreaseNominal := 100
  contributionAmount := 100
  notarialAssignmentForm := .yes
  obligationAgreementForm := .yes
  laterNotarialAssignmentContract := .no
  contractImposesFurtherRequirement := .yes
  listedAsHolder := .yes
  acquirerActInCompanyRelation := .yes
  listFiledWithoutDelay := .yes
  acquirerCountsAsHolder := .yes
  arrearsAtTransition := .yes
  transferorListed := .yes
  fromNonEntitledByTransaction := .yes
  listIncorrectYears := 3
  incorrectNotAttributable := .yes
  acquirerKnewLackingEntitlement := .no
  acquirerGrosslyNegligentUnknown := .no
  contradictionAssignedToList := .no
  purportedExemptionFromContribution := .yes
  setOffClaimFromAgreedInKind := .yes
  capitalReductionOccurred := .yes
  capitalReductionAmount := 100
  exemptedAmountByReduction := 80
  concealedInKindAssessment := .yes
  elapsedYearsSinceOrigin := 5 }

private def openBranch (branch : Branch String) : Bool :=
  !branch.supported && !branch.guard.established false

theorem legalPersonAndRegisterCases :
    (legalPersonRule base).supported = true ∧
    (legalPersonRule { base with legalPersonalityEstablished := .no }).supported = false ∧
    (onlyCompanyAssetsRule base).supported = true ∧
    (onlyCompanyAssetsRule { base with onlyCompanyAssetsLiable := .no }).supported = false ∧
    (listedOnlyRule base).supported = true ∧
    openBranch (listedOnlyRule { base with listedAsHolder := .unknown }) = true ∧
    (actFromStartRule base).supported = true ∧
    (actFromStartRule { base with listFiledWithoutDelay := .no }).supported = false ∧
    (acquirerLiableForArrearsRule base).supported = true ∧
    (acquirerLiableForArrearsRule { base with arrearsAtTransition := .no }).supported = false ∧
    (contractRequirementsRule base).supported = true ∧
    (contractRequirementsRule { base with contractImposesFurtherRequirement := .no }).supported = false := by decide

theorem contributionCases :
    (contributionEveryShareRule base).supported = true ∧
    (contributionEveryShareRule { base with contributionOwedOnShare := .no }).supported = false ∧
    (amountByFormationNominalRule base).supported = true ∧
    (amountByFormationNominalRule { base with contributionAmount := 99 }).supported = false ∧
    (amountByCapitalIncreaseNominalRule { base with amountByFormationNominal := .no, amountByCapitalIncreaseNominal := .yes }).supported = true ∧
    (amountByCapitalIncreaseNominalRule base).supported = false ∧
    (noExemptionRule base).supported = true ∧
    (noExemptionRule { base with purportedExemptionFromContribution := .no }).supported = false ∧
    (setOffRule base).supported = true ∧
    (setOffRule { base with setOffClaimFromAgreedInKind := .no }).supported = false := by decide

theorem transferFormCases :
    (notarialAssignmentRule base).supported = true ∧
    (notarialAssignmentRule { base with notarialAssignmentForm := .no }).supported = false ∧
    (obligationDirectRule base).supported = true ∧
    (obligationDirectRule { base with obligationAgreementForm := .no }).supported = false ∧
    (obligationCuredRule { base with obligationAgreementForm := .no, laterNotarialAssignmentContract := .yes }).supported = true ∧
    (obligationCuredRule { base with obligationAgreementForm := .no, laterNotarialAssignmentContract := .no }).supported = false ∧
    openBranch (obligationCuredRule { base with obligationAgreementForm := .no, laterNotarialAssignmentContract := .unknown }) = true ∧
    (obligationCuredRule base).supported = false := by decide

theorem goodFaithAcquisitionCases :
    (goodFaithAcquisitionRule base).supported = true ∧
    (goodFaithAcquisitionRule { base with listIncorrectYears := 1, incorrectNotAttributable := .no }).supported = true ∧
    (goodFaithAcquisitionRule { base with listIncorrectYears := 1, incorrectNotAttributable := .yes }).supported = false ∧
    (goodFaithAcquisitionRule { base with acquirerGrosslyNegligentUnknown := .yes }).supported = false ∧
    (goodFaithAcquisitionRule { base with acquirerKnewLackingEntitlement := .yes }).supported = false ∧
    (goodFaithAcquisitionRule { base with contradictionAssignedToList := .yes }).supported = false ∧
    (goodFaithAcquisitionRule { base with transferorListed := .no }).supported = false := by decide

theorem capitalAndLimitationCases :
    (capitalReductionCapRule base).supported = true ∧
    (capitalReductionCapRule { base with exemptedAmountByReduction := 120 }).supported = false ∧
    (concealedInKindRule base).supported = true ∧
    (concealedInKindRule { base with concealedInKindAssessment := .no }).supported = false ∧
    (limitationRule base).supported = true ∧
    (limitationRule { base with elapsedYearsSinceOrigin := 10 }).supported = false ∧
    (limitationRule { base with elapsedYearsSinceOrigin := 12 }).supported = false := by decide

private def demo (id description : String) (findings : List (Branch String)) : PackageCase :=
  ⟨"gmbh-shares-" ++ id, description, findings, none, [],
    ["Beträge, Jahre und Evidence-Felder sind synthetische Fallprämissen; unbestimmte Begriffe bleiben Evidence."]⟩

def cases : List PackageCase := [
  demo "notarial-assignment" "Die Abtretung des Geschäftsanteils erfolgt durch notariellen Vertrag; der Gesellschaftsvertrag knüpft weitere Voraussetzungen."
    (findings base),
  demo "obligation-cured" "Die Verpflichtung zur Abtretung wurde formlos vereinbart und durch den späteren notariellen Abtretungsvertrag geheilt."
    (findings { base with obligationAgreementForm := .no, laterNotarialAssignmentContract := .yes }),
  demo "obligation-uncured" "Die Verpflichtung zur Abtretung wurde formlos vereinbart und nicht durch einen späteren notariellen Vertrag geheilt."
    (findings { base with obligationAgreementForm := .no, laterNotarialAssignmentContract := .no }),
  demo "good-faith-three-years" "Die Gesellschafterliste war zum Erwerb seit drei Jahren unrichtig; der Erwerber kannte die fehlende Berechtigung nicht."
    (findings { base with listIncorrectYears := 3 }),
  demo "good-faith-exception" "Die Liste war erst ein Jahr unrichtig und die Unrichtigkeit ist dem Berechtigten nicht zuzurechnen."
    (findings { base with listIncorrectYears := 1, incorrectNotAttributable := .yes }),
  demo "good-faith-gross-negligence" "Dem Erwerber war die mangelnde Berechtigung infolge grober Fahrlässigkeit unbekannt."
    (findings { base with acquirerGrosslyNegligentUnknown := .yes }),
  demo "setoff-refused" "Eine Aufrechnung wird mit einer Forderung geltend gemacht, die nicht aus der vereinbarten Überlassung von Vermögensgegenständen stammt."
    (findings { base with setOffClaimFromAgreedInKind := .no }),
  demo "capital-increase-register-open" "Bei einer Kapitalerhöhung bestimmt sich die Einlage nach der Übernahmeerklärung; ob die Person in der Liste eingetragen ist, bleibt offen."
    (findings { base with amountByFormationNominal := .no, amountByCapitalIncreaseNominal := .yes, listedAsHolder := .unknown })
]

end Examples

def package : Package :=
  ⟨"shares-and-contributions", "Juristische Person, Einlagepflicht, Geschäftsanteile und Gesellschafterliste (§§ 13–16, 19 GmbHG)", Examples.cases⟩

end GermanLegalLean.GmbHG.SharesAndContributions
