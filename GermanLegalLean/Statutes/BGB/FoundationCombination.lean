import GermanLegalLean.Statutes.BGB.FoundationConstitutionAndCapital

namespace GermanLegalLean.BGB.FoundationCombination

open PerformanceBreach (Occurrence Record)

abbrev additionSource := "bgb.86.1.addition-of-one-foundation"
abbrev additionGroundSource := "bgb.86.1.1.transferor-ground"
abbrev additionPurposeSource := "bgb.86.1.2.purpose-match"
abbrev additionForecastSource := "bgb.86.1.3.continuation-forecast"
abbrev additionBeneficiariesSource := "bgb.86.1.4.beneficiary-protection"
abbrev mergerSource := "bgb.86a.1.merger-as-whole"
abbrev mergerGroundSource := "bgb.86a.1.1.transferors-ground"
abbrev mergerPurposeSource := "bgb.86a.1.2.continuation-of-original-purposes"
abbrev mergerBeneficiariesSource := "bgb.86a.1.3.beneficiary-protection"
abbrev agreementSource := "bgb.86b.1.1.contractual-combination"
abbrev approvalSource := "bgb.86b.1.2.receiving-authority-approval"
abbrev decisionSource := "bgb.86b.2.1.authority-combination"
abbrev receiverConsentSource := "bgb.86b.2.2.receiving-foundation-consent"
abbrev transferorConsentSource := "bgb.86b.3.1.transferor-authorities-consent"

inductive CompetentAuthority
  | sameAsReceiver
  | separate (authority : String) (legallyCompetent : Evidence)
  | unknown
  deriving Repr

structure AuthorityConsent where
  act : Occurrence
  coversThisTransferorPlanAndDecision : Evidence := .unknown
  deriving Repr

structure Transferor where
  foundation : String
  isExistingEligibleFoundation : Evidence := .unknown
  changedMateriallySinceCreation : Evidence := .unknown
  charterAdaptationInsufficient : Evidence := .unknown
  metDissolutionRequirementsSinceCreation : Evidence := .unknown
  transfersAssetsAsWhole : Evidence := .unknown
  beneficiariesPreserved : Evidence := .unknown
  authority : CompetentAuthority := .unknown
  authorityConsent : Record AuthorityConsent := {}
  deriving Repr

def Transferor.circumstances (p : Transferor) (source : String) : Guard := .any [
  .all [.fact s!"{p.foundation}: Verhältnisse haben sich nach Errichtung wesentlich verändert"
      p.changedMateriallySinceCreation [source],
    .fact s!"{p.foundation}: Satzungsänderung nach § 85 Abs. 2 bis 4 genügt zur Anpassung nicht"
      p.charterAdaptationInsufficient [source]],
  .fact s!"{p.foundation}: Seit Errichtung lagen die Voraussetzungen des § 87 Abs. 1 Satz 1 vor"
    p.metDissolutionRequirementsSinceCreation [source]]

inductive CombinationKind
  | addition (receiverAlreadyExists : Evidence)
  | merger (receiverToBeNewlyFounded : Evidence)
  | unknown
  deriving Repr

structure Plan where
  identity : String
  asOf : Tick
  kind : CombinationKind
  receivingFoundation : String
  transferors : List Transferor
  purposeSubstantiallyMatches : Evidence := .unknown
  receiverCanContinueItsPurpose : Evidence := .unknown
  newReceiverCanContinueAllPriorPurposes : Evidence := .unknown
  receivingAuthorityCompetent : Evidence := .unknown
  deriving Repr

def Plan.sameParties (f : Plan) : Guard :=
  let names := f.transferors.map (·.foundation)
  .all [.check "Zusammenschlussvorhaben und übernehmende Stiftung bezeichnet"
    (!f.identity.isEmpty && !f.receivingFoundation.isEmpty),
    .fact "Übertragende Stiftungen sind bezeichnet, verschieden und von der aufnehmenden Stiftung unterscheidbar"
      (if names.all (fun name => !name.isEmpty && name != f.receivingFoundation) &&
          names.eraseDups.length == names.length then .yes else .disputed),
    .all (f.transferors.map fun p => .fact s!"{p.foundation} ist eine bestehende beteiligte Stiftung"
      p.isExistingEligibleFoundation [additionSource, mergerSource])]

def Plan.addition (f : Plan) : Guard :=
  match f.kind with
  | .addition existing => .all [
    .check "Genau eine zu übertragende Stiftung für diese Zulegung" (f.transferors.length == 1),
    .fact "Die übernehmende Stiftung besteht bereits" existing [additionSource]]
  | .merger _ => .bottom
  | .unknown => .fact "Geplante Zulegung zu bestehender Stiftung festgestellt" .unknown [additionSource]

def Plan.merger (f : Plan) : Guard :=
  match f.kind with
  | .merger new => .all [
    .check "Prüfgegenstand umfasst mindestens zwei übertragende Stiftungen" (2 ≤ f.transferors.length),
    .fact "Vorgesehen ist die Errichtung einer neuen übernehmenden Stiftung" new [mergerSource]]
  | .addition _ => .bottom
  | .unknown => .fact "Geplante Zusammenlegung mit neu zu errichtender Stiftung festgestellt" .unknown [mergerSource]

def Plan.grounds (f : Plan) (source : String) : Guard :=
  .all (f.transferors.map fun p => p.circumstances source)

def Plan.assetsInWhole (f : Plan) (source : String) : Guard :=
  .all (f.transferors.map fun p => .fact s!"{p.foundation}: Stiftungsvermögen wird als Ganzes übertragen"
    p.transfersAssetsAsWhole [source])

def Plan.beneficiaryProtection (f : Plan) (source : String) : Guard :=
  .all (f.transferors.map fun p => .fact s!"{p.foundation}: durch Satzung begründete Leistungsansprüche sind gewahrt"
    p.beneficiariesPreserved [source])

def Plan.purposeMatch (f : Plan) : Guard :=
  .fact "Übertragender Zweck stimmt im Wesentlichen mit einem Zweck der übernehmenden Stiftung überein"
    f.purposeSubstantiallyMatches [additionPurposeSource]

def Plan.continuedReceiverPurpose (f : Plan) : Guard :=
  .fact "Übernehmende Stiftung kann ihren Zweck im Wesentlichen dauerhaft und nachhaltig in gleicher Weise erfüllen"
    f.receiverCanContinueItsPurpose [additionForecastSource]

def Plan.continuedMergerPurposes (f : Plan) : Guard :=
  .fact "Neue Stiftung kann die bisherigen Zwecke im Wesentlichen in gleicher Weise dauernd und nachhaltig erfüllen"
    f.newReceiverCanContinueAllPriorPurposes [mergerPurposeSource]

def Plan.additionPermitted (f : Plan) : Guard := .all [
  f.sameParties, f.addition, f.assetsInWhole additionSource, f.grounds additionGroundSource,
  f.purposeMatch, f.continuedReceiverPurpose, f.beneficiaryProtection additionBeneficiariesSource]

def Plan.mergerPermitted (f : Plan) : Guard := .all [
  f.sameParties, f.merger, f.assetsInWhole mergerSource, f.grounds mergerGroundSource,
  .assumed "Die Gründe nach § 86a Nr. 1 werden für jede übertragende Stiftung einzeln zugeordnet"
    true [mergerGroundSource],
  f.continuedMergerPurposes, f.beneficiaryProtection mergerBeneficiariesSource]

def planRules (f : Plan) : List (Branch String) :=
  let s := f.identity
  let setup := f.sameParties
  let addition := Guard.all [setup, f.addition]
  let merger := Guard.all [setup, f.merger]
  [⟨"historical-ground-for-addition", [additionGroundSource], s,
    "Der bezeichnete gesetzliche Zulegungsgrund der übertragenden Stiftung ist festgestellt.",
    .all [addition, f.grounds additionGroundSource], none⟩,
   ⟨"addition-has-essentially-matching-purpose", [additionPurposeSource], s,
    "Der übertragende Zweck stimmt mit einem Zweck der aufnehmenden Stiftung im Wesentlichen überein.",
    .all [addition, f.purposeMatch], none⟩,
   ⟨"receiver-can-sustain-purpose-after-addition", [additionForecastSource], s,
    "Die Fortführung des maßgeblichen Zwecks der übernehmenden Stiftung ist gesichert.",
    .all [addition, f.continuedReceiverPurpose], none⟩,
   ⟨"addition-preserves-beneficiary-claims", [additionBeneficiariesSource], s,
    "Die satzungsmäßigen Leistungsansprüche von Begünstigten der übertragenden Stiftung sind gewahrt.",
    .all [addition, f.beneficiaryProtection additionBeneficiariesSource], none⟩,
   ⟨"addition-permitted-in-substance", [additionSource], s,
    "Die Zulegung des bezeichneten gesamten Stiftungsvermögens erfüllt die Voraussetzungen des § 86 BGB.",
    f.additionPermitted, none⟩,
   ⟨"each-transferor-has-merger-ground", [mergerGroundSource], s,
    "Für jede übertragende Stiftung steht ein gesetzlicher Änderungs- oder Auflösungsgrund fest.",
    .all [merger, f.grounds mergerGroundSource], none⟩,
   ⟨"new-foundation-can-sustain-original-purposes", [mergerPurposeSource], s,
    "Die neu zu errichtende Stiftung kann die bisherigen Zwecke wie gesetzlich verlangt fortführen.",
    .all [merger, f.continuedMergerPurposes], none⟩,
   ⟨"merger-preserves-beneficiary-claims", [mergerBeneficiariesSource], s,
    "Die satzungsmäßigen Ansprüche bei allen beteiligten übertragenden Stiftungen sind gewahrt.",
    .all [merger, f.beneficiaryProtection mergerBeneficiariesSource], none⟩,
   ⟨"merger-permitted-in-substance", [mergerSource], s,
    "Die Zusammenlegung mit Errichtung der neuen Stiftung und Übertragung der jeweiligen Gesamtvermögen erfüllt § 86a BGB.",
    f.mergerPermitted, none⟩]

def Transferor.separateAuthority (p : Transferor) : Guard :=
  match p.authority with
  | .sameAsReceiver => .bottom
  | .separate authority competent => .all [
    .check s!"Andere Behörde für {p.foundation} ist bezeichnet" (!authority.isEmpty),
    .fact s!"{authority} ist landesrechtlich für {p.foundation} zuständig"
      competent [transferorConsentSource]]
  | .unknown => .fact s!"Andere zuständige Behörde für {p.foundation} festgestellt"
      .unknown [transferorConsentSource]

def Transferor.consentIfRequired (p : Transferor) (time : Tick) : Guard :=
  match p.authority with
  | .sameAsReceiver => .top
  | .separate _ _ => .all [p.separateAuthority,
    p.authorityConsent.guard s!"Zustimmung der zuständigen Behörde für {p.foundation}" [transferorConsentSource] fun entry =>
      .all [entry.act.observed time "Zustimmung für dieses Vorhaben erteilt" [transferorConsentSource],
        .fact "Zustimmung gehört zu dieser übertragenden Stiftung und diesem Verfahren in derselben Fassung"
          entry.coversThisTransferorPlanAndDecision [transferorConsentSource]]]
  | .unknown => .fact s!"Zuständigkeitsverhältnis und möglicherweise erforderliche Zustimmung für {p.foundation} geklärt"
      .unknown [transferorConsentSource]

def Transferor.requiresSeparateConsent (p : Transferor) : Guard :=
  match p.authority with
  | .sameAsReceiver => .bottom
  | .separate _ _ => .top
  | .unknown => .fact s!"Für {p.foundation} ist eine andere zuständige Behörde erforderlich"
      .unknown [transferorConsentSource]

structure Procedure where
  plan : Plan
  agreement : Record Occurrence := {}
  agreementIdentifiesPlan : Evidence := .unknown
  approval : Record Occurrence := {}
  approvalIdentifiesAgreement : Evidence := .unknown
  approvalLegallyEffective : Evidence := .unknown
  cannotAgree : Evidence := .unknown
  contractRemainsOperativeAtReference : Evidence := .unknown
  couldNotAgreeAtDecision : Evidence := .unknown
  contractStillOperativeAtDecision : Evidence := .unknown
  receivingFoundationConsents : Record Occurrence := {}
  consentRelatesToThisAddition : Evidence := .unknown
  authorityDecision : Record Occurrence := {}
  decisionIdentifiesPlan : Evidence := .unknown
  decisionLegallyEffective : Evidence := .unknown
  deriving Repr

def Procedure.authority (f : Procedure) (sources : List String) : Guard :=
  .fact "Für diese übernehmende Stiftung nach Landesrecht zuständige Behörde"
    f.plan.receivingAuthorityCompetent sources

def Procedure.agreementAt (f : Procedure) (time : Tick) : Guard :=
  f.agreement.guard "Vertrag für das bezeichnete Vorhaben" [agreementSource] fun entry =>
    .all [entry.observed time "Konkret abgeschlossener Vertrag" [agreementSource],
      .fact "Vertrag zum selben Zusammenschluss in der geprüften Fassung"
        f.agreementIdentifiesPlan [agreementSource]]

def Procedure.referenceEvidence (f : Procedure) (time : Tick)
    (atAssessment atDecision : Evidence) : Evidence :=
  let matchesDecision := f.authorityDecision.selected.any (fun event => event.atTime == time)
  if time == f.plan.asOf then
    if matchesDecision && atDecision != .unknown then
      if atAssessment == .unknown || atAssessment == atDecision then atDecision else .disputed
    else atAssessment
  else if matchesDecision then atDecision else .unknown

def Procedure.operativeAgreementAt (f : Procedure) (time : Tick) : Guard := .all [
  f.agreementAt time,
  .fact "Vertrag für dieselbe Zulegung oder Zusammenlegung ist zu diesem Bezug noch rechtlich tragfähig"
    (f.referenceEvidence time f.contractRemainsOperativeAtReference f.contractStillOperativeAtDecision)
    [agreementSource, decisionSource]]

def Procedure.subsidiarityAt (f : Procedure) (time : Tick) : Guard :=
  let cannotAgree := f.referenceEvidence time f.cannotAgree f.couldNotAgreeAtDecision
  let contractOperativity := f.referenceEvidence time
    f.contractRemainsOperativeAtReference f.contractStillOperativeAtDecision
  let conflictingOperativity := contractOperativity == .disputed && (f.agreementAt time).established
  if cannotAgree == .yes && ((f.operativeAgreementAt time).established || conflictingOperativity) then
    .fact "Belegter oder widersprüchlicher Fortbestand des gleichzeitigen Vertrags erfordert Klärung der fehlenden Vereinbarungsmöglichkeit"
      .disputed [decisionSource, agreementSource]
  else .fact "Die Stiftungen können das Vorhaben nicht vereinbaren" cannotAgree [decisionSource]

def Procedure.allTransferorConsentsAt (f : Procedure) (time : Tick) : Guard :=
  .all (f.plan.transferors.map fun p => p.consentIfRequired time)

def Procedure.receiverConsentAt (f : Procedure) (time : Tick) : Guard :=
  f.receivingFoundationConsents.guard "Zustimmung der übernehmenden Stiftung zur behördlichen Zulegung"
    [receiverConsentSource] fun event => .all [
      event.observed time "Zustimmung der übernehmenden Stiftung wirksam" [receiverConsentSource],
      .fact "Zustimmung betrifft dieselbe Zulegung" f.consentRelatesToThisAddition [receiverConsentSource]]

def Procedure.receiverConsentIfRequiredAt (f : Procedure) (time : Tick) : Guard :=
  .any [f.plan.merger, .all [f.plan.addition, f.receiverConsentAt time]]

def Procedure.qualifiedAuthorityRouteAt (f : Procedure) (time : Tick) : Guard := .all [
  f.authority [decisionSource], f.subsidiarityAt time,
  f.receiverConsentIfRequiredAt time, f.allTransferorConsentsAt time]

def procedureRules (f : Procedure) : List (Branch String) :=
  let plan := f.plan
  let s := plan.identity
  let now := plan.asOf
  let conditions := Guard.any [plan.additionPermitted, plan.mergerPermitted]
  let contract := f.agreementAt now
  let requiresSeparate := Guard.any (plan.transferors.map Transferor.requiresSeparateConsent)
  let origin := Guard.any [plan.addition, plan.merger]
  [⟨"foundations-may-agree-to-combination-by-contract", [agreementSource], s,
    "Für das materiell zulässige Vorhaben steht der Vertragsweg zur Verfügung.", conditions, none⟩,
   ⟨"specific-agreement-needs-receiving-authority-approval", [approvalSource], s,
    "Der konkrete Zulegungs- oder Zusammenlegungsvertrag bedarf der Genehmigung der für die übernehmende Stiftung zuständigen Behörde.",
    .all [plan.sameParties, origin, contract], f.agreement.selected.map (·.atTime)⟩,
   ⟨"approval-or-order-needs-transferor-authority-consent", [transferorConsentSource], s,
    "Die Genehmigung oder behördliche Entscheidung erfordert wegen der abweichenden Zuständigkeit zusätzlich die Zustimmung der zuständigen übertragenden Behörde.",
    .all [plan.sameParties, origin, requiresSeparate], none⟩,
   ⟨"contract-has-required-administrative-approval", [approvalSource, transferorConsentSource], s,
    "Die Genehmigung für genau diesen Vertrag ist durch die zuständige Behörde mit erforderlichen weiteren Zustimmungen belegt.",
    .all [conditions, f.authority [approvalSource], f.approval.guard "Genehmigung des bezeichneten Vertrags"
      [approvalSource] fun entry => .all [
        entry.observed now "Genehmigung erteilt" [approvalSource], f.agreementAt entry.atTime,
        .fact "Genehmigung bezeichnet denselben Vertrag" f.approvalIdentifiesAgreement [approvalSource],
        .fact "Genehmigung wurde im übrigen Verfahren wirksam erteilt"
          f.approvalLegallyEffective [approvalSource],
        f.allTransferorConsentsAt entry.atTime]], f.approval.selected.map (·.atTime)⟩,
   ⟨"receiving-foundation-must-consent-to-administrative-addition", [receiverConsentSource], s,
    "Bei der behördlichen Zulegung ist die eigene Zustimmung der übernehmenden Stiftung erforderlich.",
    .all [plan.sameParties, plan.addition, f.subsidiarityAt now], none⟩,
   ⟨"authority-may-combine-on-proved-conditions", [decisionSource, receiverConsentSource, transferorConsentSource], s,
    "Bei erfüllten materiellen und verfahrensrechtlichen Voraussetzungen ist der behördliche Weg zulässig.",
    .all [conditions, f.qualifiedAuthorityRouteAt now], none⟩,
   ⟨"authority-has-decided-the-specific-combination", [decisionSource, receiverConsentSource, transferorConsentSource], s,
    "Für das bezeichnete Vorhaben ist die verwaltungsrechtliche Entscheidung samt Voraussetzungen belegt.",
    .all [conditions, f.authorityDecision.guard "Behördliche Entscheidung zum Zusammenschluss" [decisionSource] fun entry =>
      .all [entry.observed now "Tatsächlich erlassene Entscheidung" [decisionSource],
        .fact "Entscheidung gehört zu diesem Zusammenschluss" f.decisionIdentifiesPlan [decisionSource],
        .fact "Entscheidung ist im Übrigen verfahrensrechtlich wirksam" f.decisionLegallyEffective [decisionSource],
        f.qualifiedAuthorityRouteAt entry.atTime]], f.authorityDecision.selected.map (·.atTime)⟩]

private def happened (name : String) (atTime : Tick) : Occurrence := ⟨name, atTime, .yes⟩

private def only (entry : α) : Record α := ⟨some entry, .yes⟩

private def absent : Record α := ⟨none, .yes⟩

def donor : Transferor := {
  foundation := "Stiftung Lesesaal", isExistingEligibleFoundation := .yes,
  changedMateriallySinceCreation := .yes, charterAdaptationInsufficient := .yes,
  metDissolutionRequirementsSinceCreation := .no, transfersAssetsAsWhole := .yes,
  beneficiariesPreserved := .yes, authority := .sameAsReceiver, authorityConsent := absent }

def otherDonor : Transferor := {
  donor with
  foundation := "Stiftung Bücherei", changedMateriallySinceCreation := .no,
  charterAdaptationInsufficient := .no, metDissolutionRequirementsSinceCreation := .yes,
  authority := .separate "Landesbehörde B" .yes,
  authorityConsent := only ⟨happened "Passende Zustimmung für Bücherei" 13, .yes⟩ }

def addition : Plan := {
  identity := "Zulegung Z1", asOf := 20, kind := .addition .yes,
  receivingFoundation := "Stiftung Lesehaus", transferors := [donor],
  purposeSubstantiallyMatches := .yes, receiverCanContinueItsPurpose := .yes,
  receivingAuthorityCompetent := .yes }

def merger : Plan := {
  addition with
  identity := "Zusammenlegung M1", kind := .merger .yes, receivingFoundation := "Neue Lesestiftung",
  transferors := [donor, otherDonor], newReceiverCanContinueAllPriorPurposes := .yes }

def agreement : Procedure := {
  plan := merger, agreement := only (happened "Vertrag für M1" 10), agreementIdentifiesPlan := .yes,
  approval := only (happened "Genehmigung für M1" 15), approvalIdentifiesAgreement := .yes,
  approvalLegallyEffective := .yes,
  cannotAgree := .no, receivingFoundationConsents := absent, authorityDecision := absent }

def additionOrder : Procedure := {
  plan := addition, agreement := absent, cannotAgree := .yes, couldNotAgreeAtDecision := .yes,
  consentRelatesToThisAddition := .yes,
  receivingFoundationConsents := only (happened "Zustimmung der bereits bestehenden übernehmenden Stiftung" 12),
  authorityDecision := only (happened "Behördliche Zulegung Z1" 16), decisionIdentifiesPlan := .yes,
  decisionLegallyEffective := .yes, approval := absent }

def mergerOrder : Procedure := {
  additionOrder with
  plan := merger, receivingFoundationConsents := absent,
  authorityDecision := only (happened "Behördliche Entscheidung zu M1" 16) }

def concurrentProcedures : Procedure := {
  agreement with
  cannotAgree := .yes, couldNotAgreeAtDecision := .yes,
  contractRemainsOperativeAtReference := .yes, contractStillOperativeAtDecision := .yes,
  authorityDecision := only (happened "Behördliche Zusammenlegung desselben Vorhabens" 15),
  decisionIdentifiesPlan := .yes, decisionLegallyEffective := .yes }

private def status (branches : List (Branch String)) (key : String) : Option Evidence :=
  (branches.find? fun branch => branch.id == key).map fun branch =>
    if branch.supported then .yes else if branch.guard.established false then .no else .unknown

private def acceptedTime (branches : List (Branch String)) (key : String) : Option Tick :=
  (branches.find? fun branch => branch.id == key && branch.supported).bind (·.eventAt)

theorem additionSeparatesGroundsPurposeAndBeneficiaries :
    status (planRules addition) "addition-permitted-in-substance" = some .yes ∧
    status (planRules { addition with purposeSubstantiallyMatches := .no })
      "addition-permitted-in-substance" = some .no ∧
    status (planRules { addition with receiverCanContinueItsPurpose := .unknown })
      "addition-permitted-in-substance" = some .unknown ∧
    status (planRules { addition with transferors := [{ donor with charterAdaptationInsufficient := .no }] })
      "historical-ground-for-addition" = some .no ∧
    status (planRules { addition with transferors := [{ donor with beneficiariesPreserved := .no }] })
      "addition-permitted-in-substance" = some .no ∧
    status (planRules { addition with transferors := [{ donor with
      changedMateriallySinceCreation := .no, metDissolutionRequirementsSinceCreation := .yes }] })
      "addition-permitted-in-substance" = some .yes := by decide

theorem mergerRequiresTwoEligibleTransferorsAndTheirWholeAssets :
    status (planRules merger) "merger-permitted-in-substance" = some .yes ∧
    status (planRules merger) "addition-permitted-in-substance" = some .no ∧
    status (planRules { merger with transferors := [donor] }) "merger-permitted-in-substance" = some .no ∧
    status (planRules { merger with transferors := [donor, donor] }) "merger-permitted-in-substance" = some .unknown ∧
    status (planRules { merger with transferors := [donor, { otherDonor with transfersAssetsAsWhole := .no }] })
      "merger-permitted-in-substance" = some .no ∧
    status (planRules { merger with transferors := [donor, { otherDonor with beneficiariesPreserved := .unknown }] })
      "merger-permitted-in-substance" = some .unknown ∧
    status (planRules { merger with newReceiverCanContinueAllPriorPurposes := .no })
      "new-foundation-can-sustain-original-purposes" = some .no := by decide

theorem contractApprovalNeedsCompetentAuthoritiesAndPriorMatchingConsents :
    status (procedureRules agreement) "specific-agreement-needs-receiving-authority-approval" = some .yes ∧
    status (procedureRules agreement) "approval-or-order-needs-transferor-authority-consent" = some .yes ∧
    acceptedTime (procedureRules agreement) "contract-has-required-administrative-approval" = some 15 ∧
    status (procedureRules { agreement with approvalIdentifiesAgreement := .no })
      "contract-has-required-administrative-approval" = some .no ∧
    status (procedureRules { agreement with approvalLegallyEffective := .unknown })
      "contract-has-required-administrative-approval" = some .unknown ∧
    status (procedureRules { agreement with plan := { merger with
      transferors := [donor, { otherDonor with authorityConsent := only ⟨happened "Spätere Zustimmung" 18, .yes⟩ }] } })
      "contract-has-required-administrative-approval" = some .no ∧
    status (procedureRules { agreement with plan := { merger with receivingAuthorityCompetent := .unknown } })
      "contract-has-required-administrative-approval" = some .unknown := by decide

theorem administrativeAdditionRequiresReceiversConsentButMergerDoesNot :
    status (procedureRules additionOrder) "receiving-foundation-must-consent-to-administrative-addition" = some .yes ∧
    acceptedTime (procedureRules additionOrder) "authority-has-decided-the-specific-combination" = some 16 ∧
    status (procedureRules { additionOrder with receivingFoundationConsents := absent })
      "authority-has-decided-the-specific-combination" = some .no ∧
    status (procedureRules { additionOrder with cannotAgree := .unknown })
      "authority-may-combine-on-proved-conditions" = some .unknown ∧
    status (procedureRules mergerOrder) "receiving-foundation-must-consent-to-administrative-addition" = some .no ∧
    acceptedTime (procedureRules mergerOrder) "authority-has-decided-the-specific-combination" = some 16 ∧
    status (procedureRules { mergerOrder with authorityDecision := absent })
      "authority-has-decided-the-specific-combination" = some .no ∧
    status (procedureRules { mergerOrder with decisionLegallyEffective := .no })
      "authority-has-decided-the-specific-combination" = some .no := by decide

theorem operativeContractAndInabilityToAgreeAreFlaggedAsConflicting :
    status (procedureRules concurrentProcedures) "contract-has-required-administrative-approval" = some .yes ∧
    status (procedureRules concurrentProcedures) "authority-may-combine-on-proved-conditions" = some .unknown ∧
    status (procedureRules concurrentProcedures) "authority-has-decided-the-specific-combination" = some .unknown ∧
    status (procedureRules { concurrentProcedures with
      contractRemainsOperativeAtReference := .no, contractStillOperativeAtDecision := .no })
      "authority-has-decided-the-specific-combination" = some .yes ∧
    status (procedureRules { concurrentProcedures with contractStillOperativeAtDecision := .no })
      "authority-has-decided-the-specific-combination" = some .yes ∧
    status (procedureRules { concurrentProcedures with contractStillOperativeAtDecision := .no })
      "authority-may-combine-on-proved-conditions" = some .unknown ∧
    status (procedureRules { concurrentProcedures with
      plan := { merger with asOf := 15 }, contractStillOperativeAtDecision := .no })
      "authority-has-decided-the-specific-combination" = some .unknown := by decide

private def sample (id description : String) (branches : List (Branch String)) (atTime : Tick := 20) : PackageCase :=
  ⟨id, description, branches, some atTime, [], []⟩

def cases : List PackageCase := [
  sample "fc-addition" "Eine bestehende Stiftung übernimmt das gesamte Vermögen einer anderen Stiftung." (planRules addition),
  sample "fc-no-common-purpose" "Die Zwecke der beteiligten Stiftungen stimmen im Wesentlichen nicht überein."
    (planRules { addition with purposeSubstantiallyMatches := .no }),
  sample "fc-alternative-from-formation" "Die gesetzlichen Auflösungsvoraussetzungen bestanden schon bei Errichtung."
    (planRules { addition with transferors := [{ donor with
      changedMateriallySinceCreation := .no, metDissolutionRequirementsSinceCreation := .yes }] }),
  sample "fc-charter-adjustment-adequate" "Eine Satzungsänderung würde zur Anpassung der übertragenden Stiftung genügen."
    (planRules { addition with transferors := [{ donor with charterAdaptationInsufficient := .no }] }),
  sample "fc-continuation-open" "Die nachhaltige Fortführung des Zwecks der übernehmenden Stiftung ist ungeklärt."
    (planRules { addition with receiverCanContinueItsPurpose := .unknown }),
  sample "fc-beneficiaries-not-protected" "Ein satzungsmäßiger Anspruch der übertragenden Stiftung wird nicht gewahrt."
    (planRules { addition with transferors := [{ donor with beneficiariesPreserved := .no }] }),
  sample "fc-merger" "Zwei übertragende Stiftungen werden mit ihren jeweiligen Gesamtvermögen zur neuen Lesestiftung zusammengelegt."
    (planRules merger),
  sample "fc-single-donor" "Für eine Zusammenlegung ist in der Akte nur eine übertragende Stiftung bezeichnet."
    (planRules { merger with transferors := [donor] }),
  sample "fc-merger-partial-assets" "Eine der beiden Stiftungen will nur einen Teil ihres Vermögens übertragen."
    (planRules { merger with transferors := [donor, { otherDonor with transfersAssetsAsWhole := .no }] }),
  sample "fc-merger-beneficiaries-open" "Ob Ansprüche einer der übertragenden Stiftungen gesichert werden, bleibt offen."
    (planRules { merger with transferors := [donor, { otherDonor with beneficiariesPreserved := .unknown }] }),
  sample "fc-approval" "Der Zusammenlegungsvertrag t=10 ist mit rechtzeitiger weiterer Zustimmung t=13 bei t=15 genehmigt."
    (procedureRules agreement),
  sample "fc-wrong-agreement" "Genehmigung und Vertrag betreffen verschiedene Vorhaben."
    (procedureRules { agreement with approvalIdentifiesAgreement := .no }),
  sample "fc-late-further-consent" "Die Behörde der übertragenden Stiftung stimmt erst nach der bezeichneten Genehmigung zu."
    (procedureRules { agreement with plan := { merger with
      transferors := [donor, { otherDonor with authorityConsent := only ⟨happened "Zustimmung bei t=18" 18, .yes⟩ }] } }),
  sample "fc-authority-addition" "Bei fehlender Vertragsmöglichkeit stimmt die bestehende übernehmende Stiftung der behördlichen Zulegung zu."
    (procedureRules additionOrder),
  sample "fc-authority-no-receiver-consent" "Die erforderliche eigene Zustimmung der übernehmenden Stiftung fehlt."
    (procedureRules { additionOrder with receivingFoundationConsents := absent }),
  sample "fc-authority-merger" "Bei der behördlichen Zusammenlegung wird die aufnehmende Stiftung erst neu errichtet."
    (procedureRules mergerOrder),
  sample "fc-procedure-input-conflict" "Für dasselbe Vorhaben belegt die Akte gleichzeitig einen fortgeltenden Vertrag und behauptet eine fehlende Vereinbarungsmöglichkeit."
    (procedureRules concurrentProcedures),
  sample "fc-procedure-distinct-times" "Beim damaligen Bescheid war der Vertrag nachweislich nicht tragfähig. Die heutigen Befunde widersprechen sich."
    (procedureRules { concurrentProcedures with contractStillOperativeAtDecision := .no }),
  sample "fc-procedure-coincident-conflict" "Zwei Aufzeichnungen widersprechen sich über den Fortbestand des Vertrags beim gleichzeitigen Bescheid."
    (procedureRules { concurrentProcedures with
      plan := { merger with asOf := 15 }, contractStillOperativeAtDecision := .no }) 15,
  sample "fc-authority-not-yet-decided" "Alle verfahrensrechtlichen Voraussetzungen sind festgestellt. Eine Entscheidung fehlt bislang."
    (procedureRules { mergerOrder with authorityDecision := absent })]

def package : Package := ⟨"foundation-combination", "Voraussetzungen und Verfahren bei Zulegung und Zusammenlegung (§§ 86–86b BGB)", cases⟩

end GermanLegalLean.BGB.FoundationCombination
