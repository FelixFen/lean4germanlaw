import GermanLegalLean.Verification.MVP

namespace GermanLegalLean.Report

open BGB Examples Verification

/- Kleine JSON-Ausgabe für die Demo. Die juristischen Resultate kommen
    aus der geprüften Auswertung. -/
namespace Json

def hexDigit (n : Nat) : Char := Char.ofNat (if n < 10 then 48 + n else 87 + n)

def escapeChar (c : Char) : String :=
  match c with
  | '"' => "\\\""
  | '\\' => "\\\\"
  | '\n' => "\\n"
  | '\r' => "\\r"
  | '\t' => "\\t"
  | _ =>
    let n := c.toNat
    if n < 32 then "\\u00" ++ String.mk [hexDigit (n / 16), hexDigit (n % 16)]
    else String.singleton c

def str (s : String) : String := "\"" ++ String.join (s.toList.map escapeChar) ++ "\""

def num (n : Nat) : String := toString n

def flag (b : Bool) : String := if b then "true" else "false"

def array (elements : List String) : String := "[" ++ String.intercalate "," elements ++ "]"

def arrayOf (encode : α → String) (elements : List α) : String := array (elements.map encode)

def strings := arrayOf str

def obj (fields : List (String × String)) : String :=
  "{" ++ String.intercalate "," (fields.map fun (name, value) => str name ++ ":" ++ value) ++ "}"

def optional (encode : α → String) (value : Option α) : String := value.elim "null" encode

end Json

open Json

def tag [Repr α] (value : α) : String :=
  ((reprStr value).splitOn ".").getLast!

def subjectJson (subject : Subject) : String :=
  let (kind, id) := match subject with
    | .person name => ("person", name)
    | .declaration name => ("declaration", name)
    | .contract name => ("contract", name)
    | .unilateral name => ("unilateral", name)
    | .performance name => ("performance", name)
    | .consent name => ("consent", name)
    | .authorization name => ("authorization", name)
    | .approval name => ("approval", name)
    | .withdrawal name => ("withdrawal", name)
    | .disposition name => ("disposition", name)
  obj [("kind", str kind), ("id", str id)]

def outcomeText : Outcome → String
  | .adult => "Volljährig"
  | .minor => "Minderjährig"
  | .incapable => "Geschäftsunfähig zum maßgeblichen Zeitpunkt"
  | .limited => "Beschränkt geschäftsfähig zum maßgeblichen Zeitpunkt"
  | .fullCapacity => "Unbeschränkte Geschäftsfähigkeit im erfassten Alters- und Zustandsmodell"
  | .declarationVoid => "Willenserklärung nichtig"
  | .consentRequired => "Einwilligung des gesetzlichen Vertreters erforderlich"
  | .consentNotRequired => "Einwilligung für diese Erklärung entbehrlich"
  | .priorConsentGiven => "Einwilligung erteilt"
  | .priorConsentRevoked => "Einwilligung vor Vornahme wirksam widerrufen"
  | .consentRejectionBlocked => "Zurückweisung wegen vorheriger Kenntnissetzung ausgeschlossen"
  | .consentDeclarationRejected => "Zustimmung von Zurückweisung betroffen"
  | .consentFormIndependent => "Zustimmung bedarf nicht der Form des Hauptgeschäfts"
  | .capacityEffective => "Im geprüften Geschäftsfähigkeitsausschnitt wirksam"
  | .approvalPending => "Im geprüften Ausschnitt von der Genehmigung abhängig"
  | .capacityIneffective => "Im geprüften Geschäftsfähigkeitsausschnitt unwirksam"
  | .performanceFiction => "Beschränkte Wirksamkeitsfiktion in Ansehung der bewirkten Leistungen"
  | .fictionExcluded => "Leistungsfiktion wegen erheblicher Gefahr ausgeschlossen"
  | .representativeApproves => "Gesetzlicher Vertreter entscheidet über die Genehmigung"
  | .personApproves => "Nun unbeschränkt geschäftsfähige Person entscheidet selbst"
  | .counterpartyOnly => "Empfänger der Erklärung nach Aufforderung auf anderen Teil beschränkt"
  | .deadlineApplies => "Zweiwochenfrist für die Genehmigung einschlägig"
  | .approvalVoided => "Frühere Erklärung gegenüber dem Minderjährigen durch Aufforderung unwirksam"
  | .decisionRejected => "Genehmigung oder Verweigerung genügt der Entgegennahmevoraussetzung nicht"
  | .approvalGranted => "Genehmigung ist als Ereignis belegt"
  | .approvalTiming => "Beginn der rechtlichen Wirkung der Genehmigung ist bestimmt"
  | .approvalRefused => "Genehmigung ausdrücklich verweigert"
  | .refusalDeemed => "Genehmigung gilt nach Fristablauf als verweigert"
  | .mayWithdraw => "Anderer Teil hat ein Widerrufsrecht"
  | .withdrawalExcluded => "Widerrufsrecht ausgeschlossen"
  | .minorRecipientPermitted => "Widerruf darf gegenüber dem Minderjährigen erklärt werden"
  | .withdrawalExercised => "Widerruf wirksam erklärt"
  | .authorizationGranted => "Ermächtigung wirksam erteilt"
  | .authorizationChanged => "Ermächtigung wirksam zurückgenommen oder eingeschränkt"
  | .authorizationPresumed => "Zweifelsregel stützt Eingehen eines Verhältnisses gleicher Art"
  | .judicialSubstitution => "Gerichtliche Ersetzung ist erfolgt"
  | .judicialSubstitutionPermitted => "Gericht ist zur Ersetzung befugt"
  | .judicialDuty => "Gericht ist unter den festgestellten Voraussetzungen zur Ersetzung verpflichtet"
  | .authorizationCourtException => "Konkretes Rechtsgeschäft fällt unter die gerichtliche Ausnahme"
  | .protectedDisposition => "Rückwirkung lässt die bezeichnete Zwischenverfügung unberührt"

def modality : Outcome → String
  | .judicialDuty | .consentRequired => "requirement"
  | .mayWithdraw | .representativeApproves | .personApproves |
    .judicialSubstitutionPermitted => "power"
  | .minorRecipientPermitted => "permission"
  | _ => "legalEffect"

def premiseJson (p : Premise) : String :=
  obj [("label", str p.label), ("evidence", str (tag p.evidence)),
    ("basis", str (tag p.basis)), ("sources", strings p.sources)]

def remaining (guard : Guard) (positive : Bool := true) : String :=
  if guard.established positive then flag true
  else if guard.established (!positive) then flag false
  else match guard with
  | .atom p => obj [("require", str (if positive then "yes" else "no")),
      ("premise", premiseJson p)]
  | .constant _ => flag false
  | .neg condition => remaining condition (!positive)
  | .conj a b => obj [(if positive then "all" else "any",
      array [remaining a positive, remaining b positive])]
  | .disj a b => obj [(if positive then "any" else "all",
      array [remaining a positive, remaining b positive])]

def ruleJson (rule : Rule) (state : String) (asOf : Tick) (index : Option Nat := none) : String :=
  let g := rule.guardAt asOf
  let effective := g.established
  let negative := g.established false
  obj [
    ("ruleId", str rule.id), ("state", str state), ("sources", strings rule.sources),
    ("index", optional num index), ("subject", subjectJson rule.subject),
    ("issue", str (tag rule.outcome.question)), ("outcome", str (tag rule.outcome)),
    ("description", str (outcomeText rule.outcome)), ("modality", str (modality rule.outcome)),
    ("effectFrom", optional num rule.fromAt), ("eventAt", optional num rule.eventAt),
    ("timeMeaning", str (if rule.outcome == .approvalPending || rule.outcome == .capacityIneffective
      then "statusFrom" else "effectFrom")),
    ("witness", if effective then arrayOf premiseJson g.witnesses.eraseDups else array []),
    ("refutedBy", if negative then arrayOf premiseJson (g.witnesses false).eraseDups else array []),
    ("gaps", if effective || negative then array [] else arrayOf premiseJson g.gaps.eraseDups),
    ("remainingCondition", if effective || negative then "null" else remaining g)
  ]

def attackJson (edge : Attack) : String :=
  obj [("from", num edge.attacker), ("to", num edge.target),
    ("winner", str edge.priority.winner), ("loser", str edge.priority.loser),
    ("reason", str edge.priority.reason), ("sources", strings edge.priority.sources)]

def pairJson (pair : Candidate × Candidate) : String :=
  obj [("leftRule", str pair.1.rule.id), ("rightRule", str pair.2.rule.id),
    ("leftIndex", num pair.1.index), ("rightIndex", num pair.2.index),
    ("subject", subjectJson pair.1.rule.subject), ("issue", str (tag pair.1.rule.outcome.question))]

def ruleRows (run : Evaluation) (referencedChecks : List Expectation := []) : List String :=
  let supported := run.candidates.map fun c =>
    let status := if run.isEffective c then "effective"
      else if run.isDisplaced c then "displaced" else "unresolvedPriority"
    ruleJson c.rule status run.context.asOf c.index
  let residual := run.rules.filterMap fun r =>
    let g := r.guardAt run.context.asOf
    if run.isOpenRule r then some (ruleJson r "conditional" run.context.asOf)
    else if referencedChecks.any (·.ruleId == r.id) && g.established false then
      some (ruleJson r "blocked" run.context.asOf)
    else none
  supported ++ residual

def catalogJson (rules : List Rule) : String :=
  let ids := (rules.map Rule.id).eraseDups
  arrayOf (fun id =>
    let group := rules.filter (·.id == id)
    obj [("ruleId", str id), ("sources", strings (group.flatMap Rule.sources).eraseDups),
      ("premiseSources", strings ((group.flatMap fun r =>
        r.guard.premises.flatMap Premise.sources).eraseDups))]) ids

def eventJson (kind id : String) (time : Option Tick) (evidence : Evidence)
    (extra : List (String × String) := []) : String :=
  obj ([("kind", str kind), ("id", str id), ("time", optional num time),
    ("evidence", str (tag evidence))] ++ extra)

def communicationJson (kind : String) (c : Communication)
    (extra : List (String × String) := []) : String :=
  eventJson kind c.id (some c.stamp.time) c.stamp.occurred
    ([("madeAt", num c.stamp.madeAt), ("fromRole", str (tag c.fromRole)),
      ("toRole", str (tag c.toRole)), ("access", str (tag c.stamp.access)),
      ("authorized", str (tag c.actorAuthorized))] ++ extra)

def timeline (c : LegalCase) : List String :=
  let s := c.situation
  let history := c.contract
  let enterprise := c.authority.enterprise
  let employment := c.authority.employment
  let authorization := fun label (e : Authority.RepresentativeEvent) =>
    eventJson label e.issuer e.declaration.occurredAt e.declaration.occurred
      [("authorized", str (tag e.authorized))]
  let decision := fun label (e : Authority.CourtDecision) =>
    eventJson label "Familiengericht" e.decision.occurredAt e.decision.occurred
      [("effectFrom", optional num e.effectiveFrom)]
  let applyIfMentioned := fun (e : Authority.Event) => e.occurredAt.isSome || e.occurred == .disputed
  let possible := fun (e : Authority.Event) (entry : String) =>
    if applyIfMentioned e then [entry] else []
  [
    eventJson "Abgabe" s.declaration (some s.declarationAt) c.declarationMade,
    eventJson "Vornahme oder Vertragsschluss" s.act (some s.actAt) c.otherwiseConcluded
  ] ++ c.consent.grant.toList.map (communicationJson "Einwilligung" ·) ++
  c.consent.revocation.toList.map (communicationJson "Einwilligungswiderruf" ·) ++
  c.unilateralProof.notice.toList.map (communicationJson "Kenntnissetzung § 111" ·) ++
  c.unilateralProof.rejection.toList.map (communicationJson "Zurückweisung § 111" ·) ++
  c.consent.proofReview.notice.toList.map (communicationJson "Kenntnissetzung § 182 Abs. 3" ·) ++
  c.consent.proofReview.rejection.toList.map (communicationJson "Zurückweisung § 182 Abs. 3" ·) ++
  c.thirdPartyConsent.toList.flatMap (fun x =>
    x.grant.toList.map (communicationJson "Einwilligung des Dritten" ·) ++
    x.revocation.toList.map (communicationJson "Widerruf durch Dritten" ·) ++
    x.proofReview.notice.toList.map (communicationJson "Kenntnissetzung des Dritten" ·) ++
    x.proofReview.rejection.toList.map (communicationJson "Zurückweisung § 182 Abs. 3" ·)) ++
  history.request.toList.map (fun q => communicationJson "Aufforderung" q.message [
    ("firstAfterDeadline", optional num q.firstAfterDeadline),
    ("deadlineEstablished", str (tag q.deadlineEstablished)), ("applicable", str (tag q.applicable))]) ++
  history.capacityChange.toList.map (fun a =>
    eventJson "Eintritt unbeschränkter Geschäftsfähigkeit" s.actor (some a.time) a.acquired) ++
  history.events.map (fun e => match e with
    | .decision d => communicationJson (tag d.kind) d.message [("retroactivity", str (tag d.retroactivity))]
    | .withdrawal m => communicationJson "Widerruf § 109" m
    | .performance p _ => eventJson "Vertragsmäßige Leistung § 110" p.id (some p.time) p.effected) ++
  history.dispositions.map (fun x => eventJson "Zwischenverfügung" x.id (some x.stamp.time)
    x.stamp.occurred [("mode", str (tag x.mode)), ("protectedMode", str (tag x.protectedMode))]) ++
  c.daily.performance.toList.map (fun p =>
    eventJson "Leistung § 105a" p.id (some p.time) p.effected) ++
  c.daily.counterperformance.toList.map (fun p =>
    eventJson "Gegenleistung § 105a" p.id (some p.time) p.effected) ++
  possible enterprise.grant.declaration (authorization "Erwerbsermächtigung" enterprise.grant) ++
  possible enterprise.grantApproval.decision (decision "Genehmigung Erwerbsermächtigung" enterprise.grantApproval) ++
  possible enterprise.withdrawal.declaration (authorization "Rücknahme Erwerbsermächtigung" enterprise.withdrawal) ++
  possible enterprise.withdrawalApproval.decision (decision "Genehmigung Rücknahme" enterprise.withdrawalApproval) ++
  possible employment.grant.declaration (authorization "Arbeitsermächtigung" employment.grant) ++
  possible employment.withdrawal.declaration (authorization "Rücknahme Arbeitsermächtigung" employment.withdrawal) ++
  possible employment.restriction.declaration (authorization "Einschränkung Arbeitsermächtigung" employment.restriction) ++
  possible employment.guardianRefusal (eventJson "Verweigerung des Vormunds" s.representative
    employment.guardianRefusal.occurredAt employment.guardianRefusal.occurred) ++
  possible employment.minorApplication (eventJson "Antrag des Minderjährigen" s.actor
    employment.minorApplication.occurredAt employment.minorApplication.occurred) ++
  possible employment.substitution.decision (decision "Gerichtliche Ersetzung" employment.substitution)

def matchingChecks (id : String) : List (String × Expectation) :=
  checkedGroups.flatMap fun (theoremName, expectations) =>
    (expectations.filter (·.caseId == id)).map fun expected => (theoremName, expected)

def limit := "Das Ergebnis betrifft die bezeichnete Frage im Geschäftsfähigkeitsrecht. " ++
  "Vertragsschluss beziehungsweise Vornahme, Quellenanwendbarkeit und äußere Beurteilungen " ++
  "gehen als Fallprämissen ein. Form, Verbote und sonstige Gesamtwirksamkeit sind gesonderte Rechtsfragen."

def errorPremises (facts : List Premise) : List Premise :=
  facts.filter (·.evidence == .disputed)

def evaluationJson (run : Evaluation) (description : String) (c : Option LegalCase)
    (namedChecks : List String := []) (checks : List (String × Expectation) := []) : String :=
  let context := run.context
  let assumptions := (run.rules.flatMap fun rule => rule.guard.premises).eraseDups
  let supplied := c.toList.map fun x => Premise.mk "Gegenpartei hat ihre Leistung erbracht"
    x.contract.otherPartyFulfilled .casePremise []
  let casePremises := (assumptions.filter (·.basis != .comparison)) ++
    supplied.filter (·.evidence != .unknown)
  let problems := (c.toList.flatMap LegalCase.structuralIssues) ++
    ((errorPremises casePremises).map (·.label))
  let hasConditions := run.rules.any run.isOpenRule
  let outside := c.bind LegalCase.outsideQuestion
  let conflicts := run.conflictPairs
  let issue := match c with
    | some input => "Geschäftsfähigkeit bei Abgabe und Folgen für " ++
      (if input.situation.kind == .contract then "den ausgewählten Verpflichtungsvertrag"
       else if input.situation.kind == .unilateral then "das ausgewählte einseitige Rechtsgeschäft"
       else "die ausgewählte Willenserklärung")
    | none => "Gleichrangige fiktive Rechtsfolgen und offene Vorränge"
  obj [
    ("caseId", str context.caseId), ("description", str description), ("legalQuestion", str issue),
    ("normSet", str context.normSet), ("sourceSnapshot", str pinnedNormSet),
    ("profile", str context.profile), ("asOf", num context.asOf),
    ("scope", str limit), ("outsideQuestion", optional str outside),
    ("subjects", match c with
      | none => array []
      | some x => arrayOf subjectJson [.person x.situation.actor,
        .declaration x.situation.declaration, x.situation.actSubject]),
    ("resultKinds", strings (
      (if conflicts.isEmpty then ["noConflictInThisEvaluation"] else ["conflictWitness"]) ++
      (if run.effective.isEmpty then [] else ["supported"]) ++
      (if run.unresolved.isEmpty then [] else ["openPriority"]) ++
      (if hasConditions then ["conditional"] else []) ++
      (if outside.isSome then ["notSupported"] else []) ++
      (if problems.isEmpty then [] else ["inputProblem"]))),
    ("checks", strings ((checks.map Prod.fst ++ namedChecks).eraseDups)),
    ("expectations", arrayOf (fun (name, x) => obj [
      ("theorem", str name), ("ruleId", str x.ruleId), ("expected", str (tag x.result))]) checks),
    ("legalReview", str "Gesetzeswortlaut und ausgewählte Fälle von Agenten gegengeprüft"),
    ("problems", strings problems),
    ("premises", arrayOf premiseJson casePremises),
    ("timeline", array (c.toList.flatMap timeline)),
    ("rules", array (ruleRows run (checks.map Prod.snd))),
    ("attacks", arrayOf attackJson run.graph),
    ("conflicts", arrayOf pairJson conflicts),
    ("priorityCycles", arrayOf (fun r => num r.index) run.cyclic),
    ("resolutionDepth", num run.depth)
  ]

def caseJson (c : LegalCase) : String :=
  let id := c.situation.id
  let additional :=
    (if id == "P" then ["profilesDiffer"] else []) ++
    (if exceptionCaseIds.contains id then ["exceptionNoConflict"] else []) ++
    (if ["G+", "GS", "F+"].contains id then ["approvalEffectDates"] else []) ++
    (if ["LZ", "LZ0", "T1"].contains id then ["timingAndScope"] else [])
  evaluationJson c.assess c.situation.description c additional (matchingChecks id)

def experimentsJson : List String := [
  evaluationJson paid.assess "Unveränderte Fassung für den synthetischen Zahler LZ." paid
    ["baseAndCorrection", "timingAndScope"],
  evaluationJson (paid.assess .baseline .hypotheticalAmendment)
    "Fiktiver §-110-Zusatz: Das Erfüllen mit freigegebenen Mitteln trägt zugleich Unwirksamkeit."
    paid ["mutationWitness"],
  evaluationJson (paid.assess .baseline .correctedHypothesis)
    "Fiktive Korrektur: Ausdrücklicher Vorrang des gesetzlichen § 110 in seinem belegten Bereich."
    paid ["baseAndCorrection"],
  evaluationJson profileCase.assess
    "Künstlicher Profilvergleich. Vorgegebene günstige Beurteilung im Grundprofil."
    profileCase ["profilesDiffer"],
  evaluationJson (profileCase.assess .hypotheticalObligation)
    "Künstliches Profil behandelt die bezeichnete abtrennbare Zusatzpflicht als Rechtsnachteil."
    profileCase ["profilesDiffer"],
  evaluationJson priorityCycle "Synthetischer gegenseitiger Vorrang bei zwei gestützten Folgen."
    none ["priorityCycleReported"]
]

def searchJson : String :=
  let found := finiteCases.filter fun c => !conflictFree c
  obj [
    ("normSet", str pinnedNormSet), ("profile", str Profile.baseline.id),
    ("count", num finiteCases.length), ("conflictCount", num found.length),
    ("dimensions", obj [("completedAge", arrayOf num [6, 7, 17, 18]),
      ("lastingDisorder", array [flag false, flag true]),
      ("advantage", strings ["yes", "no", "unknown"]),
      ("completeOwnPerformance", strings ["yes", "no", "unknown"]),
      ("evaluationTime", arrayOf num [10, 20])]),
    ("fixed", strings ["Abgabe und Vertragsschluss t=10", "Ein Leistungsdatensatz bei t=15",
      "Zweckgebundene Mittel vom Vertreter", "Keine weiteren Ereignisse, Zustimmungen oder Ermächtigungen",
      "Kein §-105a-Alltagsgeschäft", "Störung nach § 105 Abs. 2 ausdrücklich verneint"]),
    ("conflictCaseIds", strings (found.map (·.situation.id))),
    ("caseIds", strings (finiteCases.map (·.situation.id))),
    ("checks", strings ["finiteSearchChecked", "noConflictInEnumeration"])
  ]

def sourceVersion := obj [
  ("sourceId", str pinnedNormSet),
  ("manifest", str "sources/manifest.json"),
  ("providerBuildDate", str "20261202215508"),
  ("sha256", str "a23b44376676f54567a3e219d5c188b3fdcb7b5acc1408a43cdfcff4a7fe503c"),
  ("temporalApplicability", str "noch nicht ermittelt; für die synthetischen Fälle vorgegeben")
]

def demoJson : String :=
  obj [
    ("schemaVersion", num 1), ("source", sourceVersion),
    ("semanticChecks", strings ["Guard.established_iff", "mem_supported_iff",
      "candidate_exists_iff", "grounded_iff", "grounded_exclusive", "effective_iff",
      "displaced_iff", "conflict_iff", "conflict_has_two_grounded_supports"]),
    ("ruleCatalog", catalogJson ((allCases.flatMap fun c => c.rules .baseline) ++
      RuleSet.hypotheticalAmendment.rules paid .baseline ++ priorityCycle.rules)),
    ("cases", arrayOf caseJson allCases), ("experiments", array experimentsJson),
    ("enumeration", searchJson)
  ]

def caseText (c : LegalCase) : String :=
  let run := c.assess
  let main := run.effective.map fun candidate =>
    let r := candidate.rule
    s!"  {outcomeText r.outcome} ({r.id}, {String.intercalate ", " r.sources})"
  let displaced := run.displaced.map fun x => "  Verdrängt · " ++ x.rule.id
  let conditions := (run.rules.filter run.isOpenRule).map fun r =>
    let gaps := (r.guardAt run.context.asOf).gaps.eraseDups.map (·.label)
    "  Offen · " ++ r.id ++ " · " ++ String.intercalate ", " gaps
  let facts := run.rules.flatMap fun r => r.guard.premises
  let problems := c.structuralIssues ++ ((errorPremises facts).map Premise.label).eraseDups
  String.intercalate "\n" ([
    s!"{c.situation.id} · t={run.context.asOf} · {run.context.normSet} · {run.context.profile}",
    c.situation.description] ++ main ++ displaced ++ conditions ++
    problems.map ("  Eingabeproblem · " ++ ·) ++ c.outsideQuestion.toList.map ("  Außerhalb · " ++ ·))

end GermanLegalLean.Report
