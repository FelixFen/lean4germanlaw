import GermanLegalLean.Statutes.BGB.Contracts
import GermanLegalLean.Statutes.BGB.Authority
import GermanLegalLean.Interpretations.Profiles
import GermanLegalLean.Analysis.Engine

namespace GermanLegalLean

open BGB

def pinnedNormSet := "bgb-gii-xml-20261202-215508"

structure LegalCase where
  situation : Situation
  person : PersonFacts := {}
  personAtConclusion : Option PersonFacts := none
  declarationMade : Evidence := .unknown
  otherwiseConcluded : Evidence := .unknown
  advantage : AdvantageFacts := {}
  consent : ConsentHistory := {}
  thirdPartyConsent : Option ConsentHistory := none
  contract : ContractHistory := {}
  unilateralProof : RejectionFacts := {}
  authority : AuthorityFacts := {}
  daily : DailyFacts := {}
  outsideQuestion : Option String := none
  deriving Repr

namespace LegalCase

def structuralIssues (c : LegalCase) : List String :=
  let s := c.situation
  let check (condition : Bool) (message : String) := if condition then [] else [message]
  let events := c.contract.events
  let times := events.map ContractEvent.time
  let ids := events.map ContractEvent.id
  let administrative := (c.contract.request.map (·.message.stamp.time)).toList ++
    (c.contract.capacityChange.map (·.time)).toList
  let consentStamps := fun (f : ConsentHistory) =>
    [f.grant, f.revocation, f.proofReview.notice, f.proofReview.rejection]
  let communications := (consentStamps c.consent ++
    c.thirdPartyConsent.toList.flatMap consentStamps ++
    [c.unilateralProof.notice, c.unilateralProof.rejection, c.contract.request.map (·.message)]
    ).filterMap id ++ events.filterMap (fun event => match event with
      | .decision d => some d.message
      | .withdrawal m => some m
      | .performance _ _ => none)
  let proofs := [c.unilateralProof, c.consent.proofReview] ++
    c.thirdPartyConsent.toList.map ConsentHistory.proofReview
  check (s.declarationAt ≤ s.actAt) "Abgabe liegt nach der Vornahme oder dem Vertragsschluss." ++
  check (s.kind != .unilateral || s.declarationAt == s.actAt)
    "Einseitiges Geschäft: Vornahme und die modellierte Abgabe brauchen dieselbe Zeitmarke." ++
  check ((times.zip times.tail).all fun (a, b) => a < b)
    "Vertragsereignisse brauchen eine ausdrücklich bestätigte, strikt aufsteigende Reihenfolge." ++
  check (ids.eraseDups.length == ids.length) "Ereigniskennungen müssen eindeutig sein." ++
  check (!times.any (· < s.actAt)) "Genehmigung, §-109-Widerruf oder §-110-Leistung vor Vertragsschluss." ++
  check (communications.all fun m => m.stamp.madeAt ≤ m.stamp.time)
    "Für eine Erklärung liegt der angegebene Zugang vor ihrer Abgabe." ++
  check (proofs.all fun p => p.notice.all fun n => p.rejection.all fun r =>
    n.stamp.time != r.stamp.time)
    "Für Kenntnissetzung und Zurückweisung ist eine eindeutige Reihenfolge vorzulegen." ++
  check ((times ++ administrative).eraseDups.length == (times ++ administrative).length)
    "Vertragsereignis, Aufforderung und Zuständigkeitswechsel brauchen getrennte Zeitmarken." ++
  (match c.contract.request with
   | none => []
   | some q => check (q.firstAfterDeadline.all fun bound => q.message.stamp.time < bound)
       "Fristgrenze liegt nicht nach Empfang der Aufforderung.") ++
  (match c.personAtConclusion with
   | none => []
   | some _ => check (s.declarationAt != s.actAt)
       "Bei gleicher Zeitmarke ist ein gemeinsamer Personenbefund anzugeben.")

def declared (c : LegalCase) : Guard :=
  .all [observedTime "Abgabe" c.situation.declarationAt c.situation.asOf,
    .fact "Die ausgewählte Willenserklärung wurde abgegeben" c.declarationMade]

def performedAct (c : LegalCase) : Guard :=
  .all [c.declared, observedTime "Vornahme oder Vertragsschluss" c.situation.actAt c.situation.asOf,
    match c.situation.kind with
    | .standalone => .top
    | .contract => .fact "Vertrag im Übrigen zustande gekommen (externe Prämisse)" c.otherwiseConcluded
    | .unilateral => .fact "Einseitiges Rechtsgeschäft im Übrigen vorgenommen (externe Prämisse)"
        c.otherwiseConcluded]

def atConclusion (c : LegalCase) : PersonFacts :=
  if c.situation.declarationAt == c.situation.actAt then c.person
  else c.personAtConclusion.getD {}

def rules (c : LegalCase) (profile : Profile) : List Rule :=
  let s := c.situation
  let declaration := Subject.declaration s.declaration
  let subject := s.actSubject
  let act := c.performedAct
  let null := c.person.nullDeclaration s.declarationAt
  let limited := c.person.limited s.declarationAt
  let eligible := Guard.all [c.declared, limited, .deny null]
  let authority := c.authority.analyze s limited
  let authorized := Guard.any [authority.enterpriseCovers, authority.employmentCovers]
  let advantage := c.advantage.guard profile
  let needConsent := Guard.all [eligible, .deny advantage]
  let noNeedForAdvantage := Guard.all [eligible, advantage]
  let covers := Guard.all [
    .check "§ 107: Es geht um Einwilligung des gesetzlichen Vertreters"
      (c.consent.issuerRole == .representative),
    c.consent.covers s.declarationAt]
  let requiresAndLacks := Guard.all [act, needConsent, .deny covers, .deny authorized]
  let contract := Guard.all [act, .check "Verpflichtungsvertrag" (s.kind == .contract)]
  let unilateral := Guard.all [act, .check "Einseitiges Rechtsgeschäft" (s.kind == .unilateral)]
  let noProofObjection :=
    Guard.deny (c.unilateralProof.defeats "§ 111" s.actAt s.asOf)
  let cross := c.thirdPartyConsent.getD c.consent
  let crossObjection := Guard.all [unilateral, cross.appliesByCrossReference,
    cross.covers s.actAt, cross.proofReview.defeats "§ 182 Abs. 3" s.actAt s.asOf]
  let consentSuffices := Guard.all [needConsent, covers]
  let consentRule := ["bgb.107.1.consent-required", "bgb.106.1.limited"]
  let neededConsent := consentRule ++ ["bgb.182.1.1.consent-recipients",
    "bgb.183.1.prior-consent-and-revocation"]
  let unilateralSources := neededConsent ++ ["bgb.111.1.missing-consent",
    "bgb.111.2.written-proof-and-rejection", "bgb.111.3.notification"]
  let enterpriseSources := ["bgb.112.1.1.enterprise-authority", "bgb.112.1.1.enterprise-scope",
    "bgb.112.1.2.court-exception", "bgb.112.2.1.withdrawal-approval"]
  let employmentSources := ["bgb.113.1.1.employment-authority", "bgb.113.1.1.employment-scope",
    "bgb.113.1.2.court-contract-exception", "bgb.113.2.1.withdrawal-or-restriction",
    "bgb.113.3.1.judicial-substitution", "bgb.113.4.1.presumption"]
  let contextGuard := Guard.all [
    .check "Normenbestand ist im MVP unterstützt" (s.normSet == pinnedNormSet),
    .fact "Zeitliche Anwendbarkeit der gepinnten Normfassung für den Fall vorgegeben"
      s.temporalApplicability,
    .check "Unterstützte konsistente Zeitfolge" c.structuralIssues.isEmpty]
  let general := [
    mkRule "consent-required" consentRule declaration .consentRequired
      (.all [needConsent, .any [authorized, .deny authorized]]) s.declarationAt,
    mkRule "consent-not-needed-advantage" consentRule declaration .consentNotRequired
      noNeedForAdvantage s.declarationAt,
    mkRule "valid-advantage" consentRule subject .capacityEffective (.all [act, noNeedForAdvantage, .deny crossObjection])
      s.actAt,
    mkRule "valid-after-prior-consent" neededConsent subject .capacityEffective
      (.all [act, consentSuffices, .check "Kein einseitiges Rechtsgeschäft" (s.kind != .unilateral)])
      s.actAt,
    mkRule "valid-unilateral-prior-consent" unilateralSources subject .capacityEffective
      (.all [unilateral, consentSuffices, noProofObjection, .deny crossObjection]) s.actAt,
    mkRule "invalid-unilateral-no-consent" unilateralSources subject .capacityIneffective
      (.all [unilateral, requiresAndLacks]) s.actAt,
    mkRule "invalid-unilateral-rejected" unilateralSources subject .capacityIneffective
      (.all [unilateral, consentSuffices, c.unilateralProof.defeats "§ 111" s.actAt s.asOf,
        .deny authorized])
      (c.unilateralProof.rejection.map (·.stamp.time)) (c.unilateralProof.rejection.map (·.stamp.time)),
    mkRule "unilateral-rejection-blocked" ["bgb.111.3.notification", "bgb.111.2.written-proof-and-rejection"]
      subject .consentRejectionBlocked
      (.all [unilateral, consentSuffices, c.unilateralProof.rejectionGuard "§ 111" s.actAt s.asOf,
        c.unilateralProof.noticeBeforeRejection "§ 111" s.asOf])
      (c.unilateralProof.rejection.map (·.stamp.time)) (c.unilateralProof.rejection.map (·.stamp.time)),
    mkRule "unilateral-cross-rejected" ("bgb.182.3.1.rejection-cross-reference" :: unilateralSources)
      subject .capacityIneffective (.all [unilateral, .deny null, crossObjection])
      (cross.proofReview.rejection.map (·.stamp.time))
      (cross.proofReview.rejection.map (·.stamp.time)),
    mkRule "consent-not-needed-enterprise" enterpriseSources declaration .consentNotRequired
      (.all [eligible, authority.enterpriseCovers, act]) s.declarationAt,
    mkRule "valid-enterprise" enterpriseSources subject .capacityEffective
      (.all [eligible, authority.enterpriseCovers, act, .deny crossObjection]) s.actAt,
    mkRule "consent-not-needed-employment" employmentSources declaration .consentNotRequired
      (.all [eligible, authority.employmentCovers, act]) s.declarationAt,
    mkRule "valid-employment" employmentSources subject .capacityEffective
      (.all [eligible, authority.employmentCovers, act, .deny crossObjection]) s.actAt,
    mkRule "invalid-null-declaration" ["bgb.105.1.1.incapacity", "bgb.105.2.1.unconscious",
      "bgb.105.2.1.temporary-disorder"] subject .capacityIneffective (.all [act, null]) s.actAt,
    mkRule "valid-full-capacity" ["bgb.2.1.adult", "bgb.104.2.persistent-disorder"]
      subject .capacityEffective (.all [act, c.person.adult s.declarationAt, .deny null,
        .deny crossObjection]) s.actAt
  ]
  let rules := c.person.rules s c.declared ++ c.consent.rules s ++
    c.thirdPartyConsent.toList.flatMap (·.rules s) ++ authority.rules ++ general ++
    c.contract.rules s (.all [contract, requiresAndLacks]) ++ c.daily.rules s c.atConclusion contract
  rules.map fun r => { r with guard := .all [contextGuard, r.guard] }

end LegalCase

def bgbPriorities : List Priority :=
  let pending := "contract-pending"
  [
    ⟨"daily-danger-excludes", "daily-fiction-single",
      "§ 105a Satz 2 nimmt die Fiktion aus, sobald erhebliche Gefahr belegt ist.",
      ["bgb.105a.2.serious-danger"]⟩,
    ⟨"daily-danger-excludes", "daily-fiction-reciprocal",
      "§ 105a Satz 2 nimmt die Fiktion aus, sobald erhebliche Gefahr belegt ist.",
      ["bgb.105a.2.serious-danger"]⟩,
    ⟨"consent-not-needed-enterprise", "consent-required",
      "§ 112: unbeschränkte Geschäftsfähigkeit für das vom Umfang erfasste Geschäft.",
      ["bgb.112.1.1.enterprise-scope", "bgb.112.1.2.court-exception"]⟩,
    ⟨"consent-not-needed-employment", "consent-required",
      "§ 113: unbeschränkte Geschäftsfähigkeit für das vom Umfang erfasste Geschäft.",
      ["bgb.113.1.1.employment-scope", "bgb.113.1.2.court-contract-exception"]⟩,
    ⟨"withdrawal-knowledge-bars", "withdrawal-available",
      "§ 109 Abs. 2 begrenzt das allgemeine Widerrufsrecht für die bezeichneten Kenntnisfälle.",
      ContractHistory.knowledgeSources⟩,
    ⟨"contract-approved", pending, "Genehmigung beendet die Genehmigungsabhängigkeit.",
      ["bgb.108.1.1.pending", "bgb.184.1.1.later-approval-and-retroactivity"]⟩,
    ⟨"contract-refusal", pending, "Belegte wirksame Verweigerung beendet den Schwebezustand.",
      ["bgb.108.1.1.pending"]⟩,
    ⟨"contract-deemed-refusal", pending, "§ 108 Abs. 2 Satz 2 fingiert bei Fristablauf die Verweigerung.",
      ["bgb.108.2.2.deemed-refusal"]⟩,
    ⟨"contract-withdrawn", pending, "Wirksame Ausübung der Befugnis nach § 109 beendet die Schwebe.",
      ["bgb.109.1.1.withdrawal-right"]⟩,
    ⟨"contract-own-means", pending, "§ 110 ersetzt unter seinen Voraussetzungen die Schwebe durch Wirksamkeit.",
      ContractHistory.fundsSources⟩
  ]

inductive RuleSet where
  | bgb | hypotheticalAmendment | correctedHypothesis
  deriving BEq, DecidableEq, Repr, Inhabited

def RuleSet.version : RuleSet → String
  | .bgb => pinnedNormSet
  | .hypotheticalAmendment => "experiment-fiktive-norm-110"
  | .correctedHypothesis => "experiment-korrigierte-norm-110"

def RuleSet.rules (set : RuleSet) (c : LegalCase) (profile : Profile) : List Rule :=
  let base := c.rules profile
  match set with
  | .bgb => base
  | .hypotheticalAmendment | .correctedHypothesis =>
    base ++ (base.filterMap fun r =>
      if r.id == "contract-own-means" then
        some { r with
          id := "hypothesis110-invalidity"
          sources := ["experiment.110"]
          outcome := .capacityIneffective
          guard := .all [r.guard,
            .assumed "Fiktiver Zusatz: Unwirksamkeit trotz gesetzeskonformer Mittel" true] }
      else none)

def LegalCase.assess (c : LegalCase) (profile : Profile := .baseline)
    (set : RuleSet := .bgb) : Evaluation :=
  let version := if set == .bgb then c.situation.normSet else set.version
  let priorities := match set with
    | .correctedHypothesis => bgbPriorities ++ [
      ⟨"contract-own-means", "hypothesis110-invalidity",
        "Fiktive Korrektur: Der Zusatz tritt ausdrücklich zurück, soweit § 110 für dasselbe Geschäft die Wirksamkeit von Anfang an anordnet.",
        ["experiment.110.correction", "bgb.110.1.performance-and-retroactivity"]⟩]
    | _ => bgbPriorities
  evaluate ⟨c.situation.id, version, profile.id, c.situation.asOf⟩
    (set.rules c profile) priorities

end GermanLegalLean
