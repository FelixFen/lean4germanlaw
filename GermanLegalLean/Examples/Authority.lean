import GermanLegalLean.Statutes.BGB.Authority

namespace GermanLegalLean
namespace Examples

open Authority

private def enterpriseInputs : AuthorityFacts :=
  { AuthorityFacts.none with
    transactionNeedsCourt := .no
    enterprise := { AuthorityFacts.none.enterprise with
      grant := RepresentativeEvent.known 2 "V"
      minorAtGrant := .yes
      grantApproval := CourtDecision.known 1 1
      inBusinessScope := .yes } }

private def employmentInputs : AuthorityFacts :=
  { AuthorityFacts.none with
    transactionNeedsCourt := .no
    employment := { AuthorityFacts.none.employment with
      grant := RepresentativeEvent.known 2 "V"
      minorAtGrant := .yes
      matter := .entry
      directlyCovers := .yes
      singleGrant := .no } }

private def withdrawalInputs : AuthorityFacts :=
  { enterpriseInputs with
    enterprise := { enterpriseInputs.enterprise with
      withdrawal := RepresentativeEvent.known 6 "V" } }

private def restrictionInputs : AuthorityFacts :=
  { employmentInputs with
    employment := { employmentInputs.employment with
      restriction := RepresentativeEvent.known 6 "V"
      restrictionCovers := .yes } }

private def substitutionInputs : AuthorityFacts :=
  { employmentInputs with
    employment := { employmentInputs.employment with
      grant := RepresentativeEvent.absent
      guardianRefusal := Event.known 2
      guardianAuthorized := .yes
      minorApplication := Event.known 4
      wardInterest := .yes
      minorAtSubstitution := .yes } }

private def presumedInputs : AuthorityFacts :=
  { employmentInputs with
    employment := { employmentInputs.employment with
      directlyCovers := .no
      singleGrant := .yes
      sameKind := .yes
      inDoubt := .yes } }

private def authoritySituation (id description : String)
    (kind : TransactionKind := .contract) : Situation :=
  { id, description, kind, temporalApplicability := .yes }

/-- § 112 BGB. Unabhängige Erwartungen X1–XG stehen in docs/fallerwartungen.md. -/
private def enterpriseExamples : List (Situation × AuthorityFacts) := [
  (authoritySituation "X1" "Der Vertrag gehört zum genehmigten selbständigen Erwerbsgeschäft.",
    enterpriseInputs),
  (authoritySituation "X2" "Der Privatkauf gehört nicht zum selbständigen Erwerbsgeschäft.",
    { enterpriseInputs with
      enterprise := { enterpriseInputs.enterprise with inBusinessScope := .no } }),
  (authoritySituation "XC" "Die Genehmigung der Erwerbsermächtigung fehlt ausdrücklich.",
    { enterpriseInputs with
      enterprise := { enterpriseInputs.enterprise with grantApproval := CourtDecision.absent } }),
  (authoritySituation "XS" "Das erfasste Geschäft würde für den Vertreter eine Familiengerichtsgenehmigung erfordern.",
    { enterpriseInputs with transactionNeedsCourt := .yes }),
  (authoritySituation "X?" "Der konkrete Genehmigungsbedarf des Geschäfts ist offen.",
    { enterpriseInputs with transactionNeedsCourt := .unknown }),
  (authoritySituation "XR" "Der Vertreter hat die Rücknahme vor Abgabe erklärt. Ihre gerichtliche Genehmigung fehlt.",
    withdrawalInputs),
  (authoritySituation "XG" "Der Vertreter hat die Rücknahme vor Abgabe erklärt und das Familiengericht hat sie genehmigt.",
    { withdrawalInputs with
      enterprise := { withdrawalInputs.enterprise with
        withdrawalApproval := CourtDecision.known 7 7 } }),
  ({ authoritySituation "XZ" "Die genehmigte Rücknahme wirkt erst nach Abgabe der Erklärung."
       with asOf := 15 },
    { withdrawalInputs with
      enterprise := { withdrawalInputs.enterprise with
        withdrawal := RepresentativeEvent.known 11 "V"
        withdrawalApproval := CourtDecision.known 12 12 } })]

/-- § 113 BGB. Unabhängige Erwartungen Y1–YD− stehen in docs/fallerwartungen.md. -/
private def employmentExamples : List (Situation × AuthorityFacts) := [
  (authoritySituation "Y1" "Eingehen eines Dienst- oder Arbeitsverhältnisses der ausdrücklich gestatteten Art.",
    employmentInputs),
  (authoritySituation "Y2" "Einseitiges Geschäft zur Aufhebung eines gestatteten Arbeitsverhältnisses." .unilateral,
    { employmentInputs with
      employment := { employmentInputs.employment with matter := .termination } }),
  (authoritySituation "Y3" "Ein erfasstes Geschäft erfüllt eine Verpflichtung aus dem gestatteten Arbeitsverhältnis.",
    { employmentInputs with
      employment := { employmentInputs.employment with matter := .fulfillment } }),
  (authoritySituation "YP" "Der Privatkauf ist gegenüber dem Arbeitsverhältnis sachfremd.",
    { employmentInputs with
      employment := { employmentInputs.employment with
        matter := .unrelated, directlyCovers := .no } }),
  (authoritySituation "YS" "Der erfasste Vertrag ist für den Vertreter gerichtsgenehmigungsbedürftig.",
    { employmentInputs with transactionNeedsCourt := .yes }),
  (authoritySituation "YU" "Das erfasste Geschäft ist einseitig. Der Genehmigungsbedarf bleibt ungeklärt." .unilateral,
    { employmentInputs with
      transactionNeedsCourt := .unknown
      employment := { employmentInputs.employment with matter := .termination } }),
  (authoritySituation "YR" "Der Vertreter nimmt die Arbeitsermächtigung vor Abgabe zurück.",
    { employmentInputs with
      employment := { employmentInputs.employment with
        withdrawal := RepresentativeEvent.known 6 "V" } }),
  (authoritySituation "YE" "Der Vertreter beschränkt die Arbeitsermächtigung vor Abgabe und die Einschränkung erfasst das Geschäft.",
    restrictionInputs),
  (authoritySituation "YB" "Die Einschränkung der Arbeitsermächtigung betrifft ein anderes Geschäft.",
    { restrictionInputs with
      employment := { restrictionInputs.employment with restrictionCovers := .no } }),
  (authoritySituation "YG0" "Vormund verweigert, Minderjähriger beantragt und Mündelinteresse ist belegt. Gerichtliche Ersetzung fehlt.",
    substitutionInputs),
  (authoritySituation "YG1" "Die familiengerichtliche Ersetzung erfolgt nach Verweigerung und Antrag noch vor Abgabe.",
    { substitutionInputs with
      employment := { substitutionInputs.employment with
        substitution := CourtDecision.known 6 6 } }),
  (authoritySituation "YG?" "Die gerichtliche Ersetzung nach Verweigerung und Antrag ist unbekannt.",
    { substitutionInputs with employment := { substitutionInputs.employment with substitution := {} } }),
  (authoritySituation "YD" "Der Umfang der Einzelermächtigung bleibt zweifelhaft. Die Person geht ein weiteres Verhältnis derselben Art ein.",
    presumedInputs),
  (authoritySituation "YD-" "Die Reichweite der Einzelermächtigung ist ausdrücklich auf das einzelne Verhältnis beschränkt.",
    { presumedInputs with employment := { presumedInputs.employment with inDoubt := .no } }),
  (authoritySituation "YDT" "Die Zweifel betreffen eine Einzelermächtigung, und die Person erklärt eine Aufhebung." .unilateral,
    { presumedInputs with employment := { presumedInputs.employment with matter := .termination } })]

def authorityExamples : List (Situation × AuthorityFacts) := enterpriseExamples ++ employmentExamples

private def analysis (id : String) : Option AuthorityAnalysis :=
  (authorityExamples.find? fun case => case.1.id == id).map
    fun (s, facts) => facts.analyze s Guard.top

private def scopeEstablished (id : String) (enterprise : Bool) (positive : Bool) : Bool :=
  (analysis id).any fun r =>
    (if enterprise then r.enterpriseCovers else r.employmentCovers).established positive

private def ruleSupported (caseId ruleId : String) : Bool :=
  (analysis caseId).any fun r => r.rules.any (fun rule => rule.id == ruleId && rule.guard.established)

/-- Fallpaar für eine beschränkt geschäftsfähige Person. Das negative Ergebnis
    beruht auf einer belegten Verneinung der Reichweite. -/
theorem enterpriseWithdrawalNeedsCourt :
    scopeEstablished "XR" true true = true ∧ scopeEstablished "XG" true false = true := by decide

theorem enterpriseLaterWithdrawalPreservesEarlierCapacity :
    scopeEstablished "XZ" true true = true ∧ ruleSupported "XZ" "112.withdrawal" = true := by decide

theorem enterpriseCourtNeedRemainsOpen :
    scopeEstablished "X?" true true = false ∧ scopeEstablished "X?" true false = false := by decide

theorem employmentCourtExceptionAppliesToContract :
    scopeEstablished "YS" false false = true ∧
      ruleSupported "YS" "113.court-exception" = true ∧
      scopeEstablished "YU" false true = true := by decide

theorem employmentWithdrawalOrRestriction :
    scopeEstablished "YR" false false = true ∧ scopeEstablished "YE" false false = true ∧
      scopeEstablished "YB" false true = true := by decide

theorem employmentDutyAndDecision :
    ruleSupported "YG0" "113.must-substitute" = true ∧ scopeEstablished "YG0" false false = true ∧
      ruleSupported "YG1" "113.court-grant" = true ∧ scopeEstablished "YG1" false true = true ∧
      scopeEstablished "YG?" false true = false ∧ scopeEstablished "YG?" false false = false := by decide

theorem employmentPresumptionIsForEntry :
    scopeEstablished "YD" false true = true ∧ scopeEstablished "YD-" false false = true ∧
      scopeEstablished "YDT" false false = true := by decide

theorem inconsistentAuthorityDatesRemainVisible :
    let s := authoritySituation "XI" "Zeitangaben neben ausdrücklich ausgeschlossenen Ereignissen."
    let f : AuthorityFacts := { enterpriseInputs with
      enterprise := { enterpriseInputs.enterprise with
        grant := { enterpriseInputs.enterprise.grant with
          declaration := { occurredAt := some 2, occurred := .no } }
        grantApproval := { CourtDecision.absent with effectiveFrom := some 1 } } }
    let guard := (f.analyze s Guard.top).enterpriseCovers
    (guard.premises.filter fun p => p.evidence == .disputed).length = 2 ∧
      guard.established true = false ∧ guard.established false = false := by decide

end Examples
end GermanLegalLean
