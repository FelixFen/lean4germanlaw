import GermanLegalLean.Statutes.StGB.Package

namespace GermanLegalLean.StGB.FalseTestimony

open GermanLegalLean.BGB

/-- Aussagenkennungen der Quellenakte `stgb-false-testimony`. -/
def falseUnswornSource := "stgb.153.1.false-unsworn-statement-before-court-or-competent-authority"
def perjurySource := "stgb.154.1.perjury-before-court-or-competent-oath-authority"
def perjuryLessSeriousSource := "stgb.154.2.perjury-less-serious-case"
def oathSubstituteSource := "stgb.155.1.oath-substitute-affirmation-equals-oath"
def relianceSource := "stgb.155.2.reliance-on-earlier-oath-or-affirmation-equals-oath"
def falseAffidavitSource := "stgb.156.1.false-affidavit-or-statement-by-reference"
def aussagenotstandSource := "stgb.157.1.relatives-danger-mitigation-for-perjury-or-false-unsworn"
def notYetOathCapableSource := "stgb.157.2.mitigation-for-not-yet-oath-capable-minor"
def correctionMitigationSource := "stgb.158.1.timely-correction-mitigation-or-waiver"
def correctionLateSource := "stgb.158.2.correction-late-if-unusable-disadvantage-or-proceedings"
def correctionPlaceSource := "stgb.158.3.correction-at-original-or-other-statutory-place"
def negligentSource := "stgb.161.1.negligent-false-oath-or-affidavit-under-sections-154-to-156"
def negligentImpunitySource := "stgb.161.2.1.negligent-act-impunity-on-timely-correction"
def negligentCorrespondingSource := "stgb.161.2.2.section-158-abs2-and-3-apply-correspondingly"

structure Facts where
  statementSubject : String := "Aussage A"
  actAt : Tick := 10
  correctionAt : Tick := 15
  asOf : Tick := 20
  beforeCourt : Evidence := .unknown
  beforeAuthorityCompetentForSwornWitnessExpertHearing : Evidence := .unknown
  asWitnessOrExpert : Evidence := .unknown
  unswornStatement : Evidence := .unknown
  beforeAuthorityCompetentForOathAcceptance : Evidence := .unknown
  swearsFalsely : Evidence := .unknown
  oathSubstituteAffirmation : Evidence := .unknown
  relianceOnEarlierOathOrAffirmation : Evidence := .unknown
  givenBeforeCompetentAcceptanceAuthority : Evidence := .unknown
  falseAffidavitGiven : Evidence := .unknown
  falseStatementReferringToAffidavit : Evidence := .unknown
  falseStatementEstablished : Evidence := .unknown
  againstBetterKnowledge : Evidence := .unknown
  negligentFalse : Evidence := .unknown
  lessSeriousCase : Evidence := .unknown
  guiltyOfPerjuryOrFalseUnsworn : Evidence := .unknown
  actedToAvertDanger : Evidence := .unknown
  notYetOathCapable : Evidence := .unknown
  correctionMade : Evidence := .unknown
  correctionAtStatutoryPlace : Evidence := .unknown
  correctionUnusableAtDecision : Evidence := .unknown
  disadvantageToAnotherArisen : Evidence := .unknown
  complaintOrInvestigationAlready : Evidence := .unknown
  deriving Repr

inductive Outcome where
  | falseUnsworn153
  | perjury154
  | perjuryLessSerious154Abs2
  | oathSubstituteEquals155Nr1
  | relianceEquals155Nr2
  | falseAffidavit156
  | falseStatementByReference156
  | aussagenotstand157Abs1
  | notYetOathCapable157Abs2
  | correctionMitigation158Abs1
  | correctionLate158Abs2
  | correctionPlace158Abs3
  | negligent161Abs1
  | negligentImpunity161Abs2
  deriving Repr

def Outcome.text : Outcome → String
  | .falseUnsworn153 =>
      "Falsche uneidliche Aussage: Als Zeuge oder Sachverständiger vor Gericht oder vor einer anderen zur eidlichen Vernehmung zuständigen Stelle uneidlich falsch ausgesagt (§ 153)."
  | .perjury154 =>
      "Meineid: Vor Gericht oder vor einer anderen zur Abnahme von Eiden zuständigen Stelle falsch geschworen (§ 154 Abs. 1)."
  | .perjuryLessSerious154Abs2 =>
      "Meineid in einem minder schweren Fall (§ 154 Abs. 2)."
  | .oathSubstituteEquals155Nr1 =>
      "Die den Eid ersetzende Bekräftigung steht dem Eid gleich (§ 155 Nr. 1)."
  | .relianceEquals155Nr2 =>
      "Die Berufung auf einen früheren Eid oder eine frühere Bekräftigung steht dem Eid gleich (§ 155 Nr. 2)."
  | .falseAffidavit156 =>
      "Falsche Versicherung an Eides Statt vor einer zur Abnahme zuständigen Behörde falsch abgegeben (§ 156)."
  | .falseStatementByReference156 =>
      "Unter Berufung auf eine Versicherung an Eides Statt vor einer zur Abnahme zuständigen Behörde falsch ausgesagt (§ 156)."
  | .aussagenotstand157Abs1 =>
      "Aussagenotstand: Das Gericht kann die Strafe mildern und bei uneidlicher Aussage auch ganz von Strafe absehen, wenn der Täter die Unwahrheit sagte, um von einem Angehörigen oder sich selbst die Gefahr abzuwenden, bestraft oder einer freiheitsentziehenden Maßregel unterworfen zu werden (§ 157 Abs. 1)."
  | .notYetOathCapable157Abs2 =>
      "Das Gericht kann mildern oder ganz von Strafe absehen, wenn ein noch nicht Eidesmündiger uneidlich falsch ausgesagt hat (§ 157 Abs. 2)."
  | .correctionMitigation158Abs1 =>
      "Rechtzeitige Berichtigung: Das Gericht kann die Strafe wegen Meineids, falscher Versicherung an Eides Statt oder falscher uneidlicher Aussage mildern oder von Strafe absehen (§ 158 Abs. 1)."
  | .correctionLate158Abs2 =>
      "Die Berichtigung ist verspätet, wenn sie bei der Entscheidung nicht mehr verwertet werden kann, ein Nachteil für einen anderen entstanden ist oder schon eine Anzeige erstattet oder Untersuchung eingeleitet worden ist (§ 158 Abs. 2)."
  | .correctionPlace158Abs3 =>
      "Die Berichtigung kann bei der Stelle der falschen Angabe oder der sie prüfenden Stelle sowie bei Gericht, Staatsanwalt oder Polizeibehörde erfolgen (§ 158 Abs. 3)."
  | .negligent161Abs1 =>
      "Fahrlässiger Falscheid oder fahrlässige falsche Versicherung an Eides Statt aus einer Handlung der §§ 154 bis 156 (§ 161 Abs. 1)."
  | .negligentImpunity161Abs2 =>
      "Straflosigkeit bei rechtzeitiger Berichtigung der fahrlässig falschen Angabe; § 158 Abs. 2 und 3 gelten entsprechend (§ 161 Abs. 2)."

def actObserved (facts : Facts) : Guard :=
  observedTime "Abgabe der Aussage oder Versicherung" facts.actAt facts.asOf

def correctionObserved (facts : Facts) : Guard :=
  observedTime "Berichtigung" facts.correctionAt facts.asOf

/-- Objektive Falschheit als eigene Feststellung; die § 156-Prämisse aus dem
    BGB-Handoff (`relevantFalsehoodEstablished`) wird hiermit übernommen. -/
def falseGuard (facts : Facts) (source : String) : Guard :=
  .fact "Die Aussage ist objektiv falsch (rechtlich erhebliche tatsächliche Falschheit ist bezeugt)"
    facts.falseStatementEstablished [source]

def knowledgeGuard (facts : Facts) (source : String) : Guard :=
  .fact "Die falsche Angabe erfolgte wider besseres Wissen"
    facts.againstBetterKnowledge [source]

def unswornElements (facts : Facts) : Guard :=
  .all [actObserved facts,
    .any [.fact "Die Aussage erfolgte vor Gericht" facts.beforeCourt [falseUnswornSource],
      .fact "Die Aussage erfolgte vor einer anderen zur eidlichen Vernehmung von Zeugen oder Sachverständigen zuständigen Stelle"
        facts.beforeAuthorityCompetentForSwornWitnessExpertHearing [falseUnswornSource]],
    .fact "Die Aussage erfolgte als Zeuge oder Sachverständiger" facts.asWitnessOrExpert [falseUnswornSource],
    .fact "Die Aussage erfolgte uneidlich" facts.unswornStatement [falseUnswornSource],
    falseGuard facts falseUnswornSource]

def perjuryElements (facts : Facts) : Guard :=
  .all [actObserved facts,
    .any [.fact "Der Eid erfolgte vor Gericht" facts.beforeCourt [perjurySource],
      .fact "Der Eid erfolgte vor einer anderen zur Abnahme von Eiden zuständigen Stelle"
        facts.beforeAuthorityCompetentForOathAcceptance [perjurySource]],
    .any [.fact "Falsch geschworen (Meineid)" facts.swearsFalsely [perjurySource],
      .fact "Die den Eid ersetzende Bekräftigung steht dem Eid gleich" facts.oathSubstituteAffirmation [oathSubstituteSource],
      .fact "Berufung auf einen früheren Eid oder eine frühere Bekräftigung steht dem Eid gleich"
        facts.relianceOnEarlierOathOrAffirmation [relianceSource]],
    falseGuard facts perjurySource]

/-- Der Abnahmebeleg trägt die im BGB-Handoff (`CriminalReviewInput`)
    verwendete Bezeichnung für die zur Abnahme zuständige Stelle. -/
def affidavitElements (facts : Facts) : Guard :=
  .all [actObserved facts,
    .fact "Erklärung wurde vor einer zur Abnahme einer Versicherung an Eides Statt zuständigen Behörde abgegeben"
      facts.givenBeforeCompetentAcceptanceAuthority [falseAffidavitSource],
    .any [.fact "Eine Versicherung an Eides Statt wurde falsch abgegeben" facts.falseAffidavitGiven [falseAffidavitSource],
      .fact "Unter Berufung auf eine Versicherung an Eides Statt wurde falsch ausgesagt"
        facts.falseStatementReferringToAffidavit [falseAffidavitSource]],
    falseGuard facts falseAffidavitSource]

def lateGrounds (facts : Facts) : Guard :=
  .any [.fact "Die Berichtigung kann bei der Entscheidung nicht mehr verwertet werden"
      facts.correctionUnusableAtDecision [correctionLateSource],
    .fact "Aus der Tat ist ein Nachteil für einen anderen entstanden"
      facts.disadvantageToAnotherArisen [correctionLateSource],
    .fact "Schon gegen den Täter ist eine Anzeige erstattet oder eine Untersuchung eingeleitet worden"
      facts.complaintOrInvestigationAlready [correctionLateSource]]

def timelyCorrection (facts : Facts) : Guard :=
  .all [correctionObserved facts,
    .fact "Die falsche Angabe wurde berichtigt" facts.correctionMade [correctionMitigationSource],
    .fact "Die Berichtigung erfolgte bei der Stelle der falschen Angabe beziehungsweise der sie prüfenden Stelle, bei Gericht, Staatsanwalt oder Polizeibehörde"
      facts.correctionAtStatutoryPlace [correctionPlaceSource],
    .deny (lateGrounds facts)]

def intentionalOffence (facts : Facts) : Guard :=
  .any [.all [unswornElements facts, knowledgeGuard facts falseUnswornSource],
    .all [perjuryElements facts, knowledgeGuard facts perjurySource],
    .all [affidavitElements facts, knowledgeGuard facts falseAffidavitSource]]

def negligentOffenceBasis (facts : Facts) : Guard :=
  .any [perjuryElements facts, affidavitElements facts]

def falseUnswornRule (facts : Facts) : Branch Outcome :=
  ⟨"false-unsworn-statement", [falseUnswornSource], facts.statementSubject, .falseUnsworn153,
    .all [unswornElements facts, knowledgeGuard facts falseUnswornSource], some facts.actAt⟩

def perjuryRule (facts : Facts) : Branch Outcome :=
  ⟨"perjury", [perjurySource, perjuryLessSeriousSource, oathSubstituteSource, relianceSource], facts.statementSubject, .perjury154,
    .all [perjuryElements facts, knowledgeGuard facts perjurySource,
      .deny (.fact "Ein minder schwerer Fall des Meineids liegt vor" facts.lessSeriousCase [perjuryLessSeriousSource])],
    some facts.actAt⟩

def perjuryLessSeriousRule (facts : Facts) : Branch Outcome :=
  ⟨"perjury-less-serious", [perjuryLessSeriousSource, perjurySource, oathSubstituteSource, relianceSource], facts.statementSubject, .perjuryLessSerious154Abs2,
    .all [perjuryElements facts, knowledgeGuard facts perjurySource,
      .fact "Ein minder schwerer Fall des Meineids liegt vor" facts.lessSeriousCase [perjuryLessSeriousSource]],
    some facts.actAt⟩

def oathSubstituteRule (facts : Facts) : Branch Outcome :=
  ⟨"oath-substitute-affirmation-equals-oath", [oathSubstituteSource], facts.statementSubject, .oathSubstituteEquals155Nr1,
    .all [actObserved facts,
      .fact "Die den Eid ersetzende Bekräftigung steht dem Eid gleich" facts.oathSubstituteAffirmation [oathSubstituteSource]],
    some facts.actAt⟩

def relianceRule (facts : Facts) : Branch Outcome :=
  ⟨"reliance-on-earlier-oath-equals-oath", [relianceSource], facts.statementSubject, .relianceEquals155Nr2,
    .all [actObserved facts,
      .fact "Berufung auf einen früheren Eid oder eine frühere Bekräftigung steht dem Eid gleich"
        facts.relianceOnEarlierOathOrAffirmation [relianceSource]],
    some facts.actAt⟩

def falseAffidavitRule (facts : Facts) : Branch Outcome :=
  ⟨"false-affidavit", [falseAffidavitSource], facts.statementSubject, .falseAffidavit156,
    .all [actObserved facts,
      .fact "Erklärung wurde vor einer zur Abnahme einer Versicherung an Eides Statt zuständigen Behörde abgegeben"
        facts.givenBeforeCompetentAcceptanceAuthority [falseAffidavitSource],
      .fact "Eine Versicherung an Eides Statt wurde falsch abgegeben" facts.falseAffidavitGiven [falseAffidavitSource],
      falseGuard facts falseAffidavitSource, knowledgeGuard facts falseAffidavitSource], some facts.actAt⟩

def falseStatementByReferenceRule (facts : Facts) : Branch Outcome :=
  ⟨"false-statement-by-reference-to-affidavit", [falseAffidavitSource], facts.statementSubject, .falseStatementByReference156,
    .all [actObserved facts,
      .fact "Erklärung wurde vor einer zur Abnahme einer Versicherung an Eides Statt zuständigen Behörde abgegeben"
        facts.givenBeforeCompetentAcceptanceAuthority [falseAffidavitSource],
      .fact "Unter Berufung auf eine Versicherung an Eides Statt wurde falsch ausgesagt"
        facts.falseStatementReferringToAffidavit [falseAffidavitSource],
      falseGuard facts falseAffidavitSource, knowledgeGuard facts falseAffidavitSource], some facts.actAt⟩

def aussagenotstandRule (facts : Facts) : Branch Outcome :=
  ⟨"aussagenotstand-mitigation", [aussagenotstandSource], facts.statementSubject, .aussagenotstand157Abs1,
    .all [actObserved facts,
      .fact "Der Zeuge oder Sachverständiger hat sich eines Meineids oder einer falschen uneidlichen Aussage schuldig gemacht"
        facts.guiltyOfPerjuryOrFalseUnsworn [aussagenotstandSource],
      .fact "Die Unwahrheit wurde gesagt, um von einem Angehörigen oder von sich selbst die Gefahr abzuwenden, bestraft oder einer freiheitsentziehenden Maßregel der Besserung und Sicherung unterworfen zu werden"
        facts.actedToAvertDanger [aussagenotstandSource]], some facts.actAt⟩

def notYetOathCapableRule (facts : Facts) : Branch Outcome :=
  ⟨"not-yet-oath-capable-mitigation", [notYetOathCapableSource], facts.statementSubject, .notYetOathCapable157Abs2,
    .all [actObserved facts,
      .any [.fact "Die Aussage erfolgte vor Gericht" facts.beforeCourt [notYetOathCapableSource],
        .fact "Die Aussage erfolgte vor einer anderen zur eidlichen Vernehmung von Zeugen oder Sachverständigen zuständigen Stelle"
          facts.beforeAuthorityCompetentForSwornWitnessExpertHearing [notYetOathCapableSource]],
      .fact "Die Aussage erfolgte als Zeuge oder Sachverständiger" facts.asWitnessOrExpert [notYetOathCapableSource],
      .fact "Die Aussage erfolgte uneidlich" facts.unswornStatement [notYetOathCapableSource],
      falseGuard facts notYetOathCapableSource,
      .fact "Ein noch nicht Eidesmündiger hat uneidlich falsch ausgesagt" facts.notYetOathCapable [notYetOathCapableSource]],
    some facts.actAt⟩

def correctionMitigationRule (facts : Facts) : Branch Outcome :=
  ⟨"timely-correction-mitigation", [correctionMitigationSource, falseUnswornSource, perjurySource, oathSubstituteSource, relianceSource, falseAffidavitSource, correctionLateSource, correctionPlaceSource], facts.statementSubject, .correctionMitigation158Abs1,
    .all [timelyCorrection facts, intentionalOffence facts], some facts.correctionAt⟩

def correctionLateRule (facts : Facts) : Branch Outcome :=
  ⟨"correction-late", [correctionLateSource], facts.statementSubject, .correctionLate158Abs2,
    .all [correctionObserved facts,
      .fact "Die falsche Angabe wurde berichtigt" facts.correctionMade [correctionLateSource],
      lateGrounds facts], some facts.correctionAt⟩

def correctionPlaceRule (facts : Facts) : Branch Outcome :=
  ⟨"correction-at-statutory-place", [correctionPlaceSource], facts.statementSubject, .correctionPlace158Abs3,
    .all [correctionObserved facts,
      .fact "Die falsche Angabe wurde berichtigt" facts.correctionMade [correctionPlaceSource],
      .fact "Die Berichtigung erfolgte bei der Stelle der falschen Angabe beziehungsweise der sie prüfenden Stelle, bei Gericht, Staatsanwalt oder Polizeibehörde"
        facts.correctionAtStatutoryPlace [correctionPlaceSource]], some facts.correctionAt⟩

def negligentRule (facts : Facts) : Branch Outcome :=
  ⟨"negligent-false-oath-or-affidavit", [negligentSource, perjurySource, falseAffidavitSource, oathSubstituteSource, relianceSource], facts.statementSubject, .negligent161Abs1,
    .all [negligentOffenceBasis facts,
      .fact "Die Handlung der §§ 154 bis 156 wurde aus Fahrlässigkeit begangen" facts.negligentFalse [negligentSource]],
    some facts.actAt⟩

def negligentImpunityRule (facts : Facts) : Branch Outcome :=
  ⟨"negligent-impunity-on-timely-correction", [negligentImpunitySource, negligentCorrespondingSource, correctionLateSource, correctionPlaceSource, perjurySource, falseAffidavitSource, oathSubstituteSource, relianceSource, correctionMitigationSource, negligentSource],
    facts.statementSubject, .negligentImpunity161Abs2,
    .all [negligentOffenceBasis facts,
      .fact "Die Handlung der §§ 154 bis 156 wurde aus Fahrlässigkeit begangen" facts.negligentFalse [negligentSource],
      timelyCorrection facts], some facts.correctionAt⟩

def branches (facts : Facts) : List (Branch Outcome) := [
  falseUnswornRule facts, perjuryRule facts, perjuryLessSeriousRule facts, oathSubstituteRule facts, relianceRule facts,
  falseAffidavitRule facts, falseStatementByReferenceRule facts, aussagenotstandRule facts, notYetOathCapableRule facts,
  correctionMitigationRule facts, correctionLateRule facts, correctionPlaceRule facts, negligentRule facts, negligentImpunityRule facts ]

/-- Ein minder schwerer Fall schließt den Grundtatbestand des Absatzes 1 aus. -/
theorem lessSerious_blocksPerjuryAbs1 (facts : Facts)
    (less : facts.lessSeriousCase = .yes) :
    (perjuryRule facts).supported = false := by
  simp [perjuryRule, Branch.supported, Guard.all, Guard.any, Guard.neg, Guard.deny, Guard.fact, Guard.established, less]

/-- Ohne Wissen wider besseres Wissen trägt die vorsätzliche falsche uneidliche Aussage nicht. -/
theorem noKnowledge_blocksFalseUnsworn (facts : Facts)
    (know : facts.againstBetterKnowledge = .no) :
    (falseUnswornRule facts).supported = false := by
  simp [falseUnswornRule, unswornElements, falseGuard, knowledgeGuard, Branch.supported, Guard.all, Guard.any, Guard.fact, Guard.established, Guard.check, actObserved, observedTime, know]

/-- Liegt keiner der Verspätungsgründe vor, ist die Berichtigung nicht verspätet. -/
theorem noLateGround_blocksLateCorrection (facts : Facts)
    (unusable : facts.correctionUnusableAtDecision = .no)
    (disadvantage : facts.disadvantageToAnotherArisen = .no)
    (proceedings : facts.complaintOrInvestigationAlready = .no) :
    (correctionLateRule facts).supported = false := by
  simp [correctionLateRule, lateGrounds, Branch.supported, Guard.all, Guard.any, Guard.fact, Guard.established, Guard.check, correctionObserved, observedTime, unusable, disadvantage, proceedings]

private def base : Facts := {
  beforeCourt := .no
  beforeAuthorityCompetentForSwornWitnessExpertHearing := .no
  asWitnessOrExpert := .no
  unswornStatement := .no
  beforeAuthorityCompetentForOathAcceptance := .no
  swearsFalsely := .no
  oathSubstituteAffirmation := .no
  relianceOnEarlierOathOrAffirmation := .no
  givenBeforeCompetentAcceptanceAuthority := .no
  falseAffidavitGiven := .no
  falseStatementReferringToAffidavit := .no
  falseStatementEstablished := .no
  againstBetterKnowledge := .no
  negligentFalse := .no
  lessSeriousCase := .no
  guiltyOfPerjuryOrFalseUnsworn := .no
  actedToAvertDanger := .no
  notYetOathCapable := .no
  correctionMade := .no
  correctionAtStatutoryPlace := .no
  correctionUnusableAtDecision := .no
  disadvantageToAnotherArisen := .no
  complaintOrInvestigationAlready := .no }

private def openBranch (branch : Branch Outcome) : Bool :=
  !branch.supported && !branch.guard.established false

theorem offenceCases :
    (falseUnswornRule { base with beforeCourt := .yes, asWitnessOrExpert := .yes, unswornStatement := .yes, falseStatementEstablished := .yes, againstBetterKnowledge := .yes }).supported = true ∧
    (falseUnswornRule { base with asWitnessOrExpert := .yes, unswornStatement := .yes, falseStatementEstablished := .yes, againstBetterKnowledge := .yes }).supported = false ∧
    openBranch (falseUnswornRule { base with beforeCourt := .yes, asWitnessOrExpert := .yes, unswornStatement := .yes, againstBetterKnowledge := .yes, falseStatementEstablished := .unknown }) ∧
    (perjuryRule { base with beforeCourt := .yes, swearsFalsely := .yes, falseStatementEstablished := .yes, againstBetterKnowledge := .yes }).supported = true ∧
    (perjuryRule { base with beforeCourt := .yes, swearsFalsely := .yes, falseStatementEstablished := .yes, againstBetterKnowledge := .yes, lessSeriousCase := .yes }).supported = false ∧
    (perjuryLessSeriousRule { base with beforeCourt := .yes, swearsFalsely := .yes, falseStatementEstablished := .yes, againstBetterKnowledge := .yes, lessSeriousCase := .yes }).supported = true ∧
    (oathSubstituteRule { base with oathSubstituteAffirmation := .yes }).supported = true ∧
    (relianceRule { base with relianceOnEarlierOathOrAffirmation := .yes }).supported = true ∧
    (falseAffidavitRule { base with givenBeforeCompetentAcceptanceAuthority := .yes, falseAffidavitGiven := .yes, falseStatementEstablished := .yes, againstBetterKnowledge := .yes }).supported = true ∧
    (falseAffidavitRule { base with falseAffidavitGiven := .yes, falseStatementEstablished := .yes, againstBetterKnowledge := .yes }).supported = false ∧
    (falseStatementByReferenceRule { base with givenBeforeCompetentAcceptanceAuthority := .yes, falseStatementReferringToAffidavit := .yes, falseStatementEstablished := .yes, againstBetterKnowledge := .yes }).supported = true := by
  decide

theorem correctionAndNegligenceCases :
    (negligentRule { base with beforeCourt := .yes, swearsFalsely := .yes, falseStatementEstablished := .yes, negligentFalse := .yes }).supported = true ∧
    (negligentRule { base with beforeCourt := .yes, asWitnessOrExpert := .yes, unswornStatement := .yes, falseStatementEstablished := .yes, negligentFalse := .yes }).supported = false ∧
    (correctionMitigationRule { base with beforeCourt := .yes, swearsFalsely := .yes, falseStatementEstablished := .yes, againstBetterKnowledge := .yes, correctionMade := .yes, correctionAtStatutoryPlace := .yes }).supported = true ∧
    (correctionMitigationRule { base with beforeCourt := .yes, swearsFalsely := .yes, falseStatementEstablished := .yes, againstBetterKnowledge := .yes, correctionMade := .yes, correctionAtStatutoryPlace := .yes, disadvantageToAnotherArisen := .yes }).supported = false ∧
    (correctionLateRule { base with beforeCourt := .yes, swearsFalsely := .yes, falseStatementEstablished := .yes, againstBetterKnowledge := .yes, correctionMade := .yes, correctionAtStatutoryPlace := .yes, disadvantageToAnotherArisen := .yes }).supported = true ∧
    (correctionPlaceRule { base with correctionMade := .yes }).supported = false ∧
    (negligentImpunityRule { base with beforeCourt := .yes, swearsFalsely := .yes, falseStatementEstablished := .yes, negligentFalse := .yes, correctionMade := .yes, correctionAtStatutoryPlace := .yes }).supported = true ∧
    (negligentImpunityRule { base with beforeCourt := .yes, swearsFalsely := .yes, falseStatementEstablished := .yes, negligentFalse := .yes, correctionMade := .yes, correctionAtStatutoryPlace := .yes, complaintOrInvestigationAlready := .yes }).supported = false ∧
    (aussagenotstandRule { base with guiltyOfPerjuryOrFalseUnsworn := .yes, actedToAvertDanger := .yes }).supported = true ∧
    (notYetOathCapableRule { base with beforeCourt := .yes, asWitnessOrExpert := .yes, unswornStatement := .yes, falseStatementEstablished := .yes, notYetOathCapable := .yes }).supported = true := by
  decide

private def exampleCase (id description : String) (facts : Facts) : PackageCase :=
  { id, description, findings := (branches facts).map (Branch.map Outcome.text), asOf := some facts.asOf }

def package : Package := {
  id := "false-testimony"
  title := "Falsche uneidliche Aussage, Meineid, falsche Versicherung an Eides Statt, Aussagenotstand, Berichtigung und Fahrlässigkeit (§§ 153–158, 161 StGB)"
  cases := [
    exampleCase "ft-false-unsworn-before-court"
      "Als Zeuge vor Gericht uneidlich wider besseres Wissen falsch ausgesagt."
      { base with beforeCourt := .yes, asWitnessOrExpert := .yes, unswornStatement := .yes, falseStatementEstablished := .yes, againstBetterKnowledge := .yes },
    exampleCase "ft-false-unsworn-before-competent-authority"
      "Als Sachverständiger vor einer anderen zur eidlichen Vernehmung zuständigen Stelle uneidlich falsch ausgesagt."
      { base with beforeAuthorityCompetentForSwornWitnessExpertHearing := .yes, asWitnessOrExpert := .yes, unswornStatement := .yes, falseStatementEstablished := .yes, againstBetterKnowledge := .yes },
    exampleCase "ft-false-unsworn-incompetent-place"
      "Vor einer unzuständigen Stelle als Zeuge uneidlich falsch ausgesagt; die Zuständigkeit ist ausdrücklich verneint."
      { base with asWitnessOrExpert := .yes, unswornStatement := .yes, falseStatementEstablished := .yes, againstBetterKnowledge := .yes },
    exampleCase "ft-true-unsworn-statement"
      "Uneidlich vor Gericht ausgesagt; objektive Falschheit ist ausdrücklich verneint."
      { base with beforeCourt := .yes, asWitnessOrExpert := .yes, unswornStatement := .yes, againstBetterKnowledge := .yes },
    exampleCase "ft-perjury-before-court"
      "Vor Gericht falsch geschworen."
      { base with beforeCourt := .yes, swearsFalsely := .yes, falseStatementEstablished := .yes, againstBetterKnowledge := .yes },
    exampleCase "ft-perjury-less-serious"
      "Falsch geschworen; ein minder schwerer Fall liegt vor."
      { base with beforeCourt := .yes, swearsFalsely := .yes, falseStatementEstablished := .yes, againstBetterKnowledge := .yes, lessSeriousCase := .yes },
    exampleCase "ft-oath-substitute-affirmation"
      "Statt des Eides die den Eid ersetzende Bekräftigung falsch abgegeben."
      { base with beforeCourt := .yes, oathSubstituteAffirmation := .yes, falseStatementEstablished := .yes, againstBetterKnowledge := .yes },
    exampleCase "ft-reliance-on-earlier-oath"
      "Auf einen früheren Eid berufen und falsch ausgesagt."
      { base with beforeCourt := .yes, relianceOnEarlierOathOrAffirmation := .yes, falseStatementEstablished := .yes, againstBetterKnowledge := .yes },
    exampleCase "ft-false-affidavit-competent-authority"
      "Vor der zur Abnahme zuständigen Behörde eine falsche Versicherung an Eides Statt abgegeben."
      { base with givenBeforeCompetentAcceptanceAuthority := .yes, falseAffidavitGiven := .yes, falseStatementEstablished := .yes, againstBetterKnowledge := .yes },
    exampleCase "ft-false-statement-by-reference"
      "Vor der zuständigen Behörde unter Berufung auf eine Versicherung an Eides Statt falsch ausgesagt."
      { base with givenBeforeCompetentAcceptanceAuthority := .yes, falseStatementReferringToAffidavit := .yes, falseStatementEstablished := .yes, againstBetterKnowledge := .yes },
    exampleCase "ft-false-affidavit-incompetent-authority"
      "Eine Versicherung an Eides Statt wurde falsch abgegeben, aber nicht vor der zur Abnahme zuständigen Behörde."
      { base with falseAffidavitGiven := .yes, falseStatementEstablished := .yes, againstBetterKnowledge := .yes },
    exampleCase "ft-negligent-false-oath"
      "Falsch geschworen, jedoch nur fahrlässig und nicht wider besseres Wissen."
      { base with beforeCourt := .yes, swearsFalsely := .yes, falseStatementEstablished := .yes, negligentFalse := .yes },
    exampleCase "ft-negligent-false-unsworn-only"
      "Nur fahrlässig uneidlich falsch ausgesagt; ein Eid oder eine Versicherung an Eides Statt liegt nicht vor."
      { base with beforeCourt := .yes, asWitnessOrExpert := .yes, unswornStatement := .yes, falseStatementEstablished := .yes, negligentFalse := .yes },
    exampleCase "ft-timely-correction-of-perjury"
      "Nach dem Meineid die falsche Angabe rechtzeitig bei der zuständigen Stelle berichtigt; kein Verspätungsgrund liegt vor."
      { base with beforeCourt := .yes, swearsFalsely := .yes, falseStatementEstablished := .yes, againstBetterKnowledge := .yes, correctionMade := .yes, correctionAtStatutoryPlace := .yes },
    exampleCase "ft-late-correction-disadvantage"
      "Die falsche Angabe erst berichtigt, nachdem aus der Tat ein Nachteil für einen anderen entstanden ist."
      { base with beforeCourt := .yes, swearsFalsely := .yes, falseStatementEstablished := .yes, againstBetterKnowledge := .yes, correctionMade := .yes, correctionAtStatutoryPlace := .yes, disadvantageToAnotherArisen := .yes },
    exampleCase "ft-correction-wrong-place"
      "Eine Berichtigung ist erfolgt, aber nicht bei einer Stelle des § 158 Abs. 3."
      { base with beforeCourt := .yes, swearsFalsely := .yes, falseStatementEstablished := .yes, againstBetterKnowledge := .yes, correctionMade := .yes },
    exampleCase "ft-negligent-timely-correction-impunity"
      "Fahrlässig falsch geschworen und die Angabe rechtzeitig berichtigt."
      { base with beforeCourt := .yes, swearsFalsely := .yes, falseStatementEstablished := .yes, negligentFalse := .yes, correctionMade := .yes, correctionAtStatutoryPlace := .yes },
    exampleCase "ft-negligent-correction-after-complaint"
      "Fahrlässig falsche Versicherung an Eides Statt; berichtigt erst nach Erstattung einer Anzeige."
      { base with givenBeforeCompetentAcceptanceAuthority := .yes, falseAffidavitGiven := .yes, falseStatementEstablished := .yes, negligentFalse := .yes, correctionMade := .yes, correctionAtStatutoryPlace := .yes, complaintOrInvestigationAlready := .yes },
    exampleCase "ft-aussagenotstand-relative"
      "Die Unwahrheit wurde gesagt, um einen Angehörigen vor Bestrafung zu bewahren."
      { base with beforeCourt := .yes, swearsFalsely := .yes, falseStatementEstablished := .yes, againstBetterKnowledge := .yes, guiltyOfPerjuryOrFalseUnsworn := .yes, actedToAvertDanger := .yes },
    exampleCase "ft-not-yet-oath-capable-minor"
      "Ein noch nicht Eidesmündiger hat als Zeuge uneidlich falsch ausgesagt."
      { base with beforeCourt := .yes, asWitnessOrExpert := .yes, unswornStatement := .yes, falseStatementEstablished := .yes, notYetOathCapable := .yes },
    exampleCase "ft-falsity-open"
      "Ob die uneidliche Aussage objektiv falsch war, ist ungeklärt."
      { base with beforeCourt := .yes, asWitnessOrExpert := .yes, unswornStatement := .yes, againstBetterKnowledge := .yes, falseStatementEstablished := .unknown }] }

end GermanLegalLean.StGB.FalseTestimony
