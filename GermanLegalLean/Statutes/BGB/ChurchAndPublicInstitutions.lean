import GermanLegalLean.Statutes.BGB.AssociationOffices
import GermanLegalLean.Statutes.BGB.AssociationDissolution

namespace GermanLegalLean.BGB.ChurchAndPublicInstitutions

open PerformanceBreach (Occurrence)

abbrev reservedSource := "bgb.88.1.reservation-of-state-church-foundation-law"
abbrev equivalentSource := "bgb.88.2.equivalent-foundations"
abbrev organLiabilitySource := "bgb.89.1.1.organ-liability-by-analogy"
abbrev insolvencySource := "bgb.89.2.1.insolvency-by-analogy"

inductive ChurchStatus
  | churchFoundation
  | equatedByStateLaw
  | otherwise
  | unknown
  deriving Repr

inductive ChurchIssue
  | participation | jurisdiction | beneficiary | other
  deriving Repr

structure ChurchCase where
  foundation : String
  asOf : Tick
  status : ChurchStatus
  issue : ChurchIssue
  stateLawOverThisIssue : Evidence := .unknown
  deriving Repr

def ChurchIssue.label : ChurchIssue → String
  | .participation => "kirchliche Beteiligung"
  | .jurisdiction => "kirchliche Zuständigkeit"
  | .beneficiary => "kirchliche Anfallberechtigung"
  | .other => "weitere landesgesetzlich geregelte Frage"

def churchRules (f : ChurchCase) : List (Branch String) :=
  let scope := Guard.check "Konkrete Stiftung bezeichnet" (!f.foundation.isEmpty)
  let ordinary := match f.status with
    | .churchFoundation => Guard.top
    | .unknown => .fact "Eigenschaft als kirchliche Stiftung rechtlich festgestellt" .unknown [reservedSource]
    | _ => .bottom
  let equivalent := match f.status with
    | .equatedByStateLaw => Guard.top
    | .unknown => .fact "Landesgesetzliche Gleichstellung mit kirchlichen Stiftungen rechtlich festgestellt"
      .unknown [equivalentSource]
    | _ => .bottom
  let state := Guard.fact s!"Einschlägiges Landesgesetz für diese Frage festgestellt: {f.issue.label}"
    f.stateLawOverThisIssue [reservedSource, equivalentSource]
  [⟨"state-church-foundation-rules-remain-applicable-to-issue", [reservedSource], f.foundation,
    s!"Die einschlägigen landesgesetzlichen Vorschriften für {f.issue.label} bleiben unberührt.",
    .all [scope, ordinary, state], none⟩,
   ⟨"state-law-equated-foundation-has-same-carve-out", [equivalentSource, reservedSource], f.foundation,
    s!"Die gesetzliche Gleichstellung führt für {f.issue.label} zur entsprechenden Behandlung.",
    .all [scope, equivalent, state], none⟩]

inductive PublicStatus
  | fiscus
  | publicCorporation
  | publicFoundation
  | publicInstitution
  | other
  | unknown
  deriving Repr

structure PublicCase where
  body : String
  status : PublicStatus
  asOf : Tick
  insolvencyLegallyPermitted : Evidence := .unknown
  damage : AssociationOffices.OrganizationDamage
  insolvencyDuty : AssociationDissolution.InsolvencyBoardDuty
  deriving Repr

def PublicCase.coveredByOrganLiability (f : PublicCase) : Guard :=
  match f.status with
  | .fiscus | .publicCorporation | .publicFoundation | .publicInstitution => .top
  | .other => .bottom
  | .unknown => .fact "Fiskus oder erfasster Rechtsträger des öffentlichen Rechts" .unknown [organLiabilitySource]

def PublicCase.coveredByInsolvency (f : PublicCase) : Guard :=
  match f.status with
  | .publicCorporation | .publicFoundation | .publicInstitution =>
    .fact "Insolvenzverfahren über genau diesen öffentlichen Rechtsträger gesetzlich zulässig"
      f.insolvencyLegallyPermitted [insolvencySource]
  | .fiscus | .other => .bottom
  | .unknown => .fact "Insolvenzrechtlich erfasste Körperschaft, Stiftung oder Anstalt des öffentlichen Rechts"
    .unknown [insolvencySource]

def publicWording : Guard → Guard
  | .atom p =>
    let label := p.label.replace "Verein," "Rechtsträger,"
    .atom { p with label := label.replace "Verein" "Rechtsträger" }
  | .constant b => .constant b
  | .neg condition => .neg (publicWording condition)
  | .conj left right => .conj (publicWording left) (publicWording right)
  | .disj left right => .disj (publicWording left) (publicWording right)

theorem publicWordingPreservesSupport (guard : Guard) (positive : Bool) :
    (publicWording guard).established positive = guard.established positive := by
  induction guard generalizing positive <;> simp [publicWording, Guard.established, *]

def publicRules (f : PublicCase) : List (Branch String) :=
  let identity := Guard.check "Öffentlicher Rechtsträger bezeichnet" (!f.body.isEmpty)
  let damage := AssociationOffices.organizationLiabilityRule f.damage
  let sameDamage := Guard.check "Schadensakte betrifft diesen Rechtsträger und denselben Bewertungszeitpunkt"
    (f.damage.association == f.body && f.damage.asOf == f.asOf)
  let sameInsolvency := Guard.check "Insolvenzakte betrifft diesen Rechtsträger und denselben Bewertungszeitpunkt"
    (f.insolvencyDuty.association == f.body && f.insolvencyDuty.asOf == f.asOf)
  let personalScope := Guard.all [identity, f.coveredByInsolvency]
  [⟨"public-body-organ-liability-rule-applies", [organLiabilitySource], f.body,
    "§ 31 ist für den bezeichneten Rechtsträger entsprechend anzuwenden.",
    .all [identity, f.coveredByOrganLiability], none⟩,
   ⟨"public-body-answers-for-organ-damage", organLiabilitySource :: damage.sources, damage.subject,
    "Der Rechtsträger hat für den bezeichneten Schaden aus einer Organhandlung entsprechend § 31 einzustehen.",
    .all [identity, sameDamage, f.coveredByOrganLiability, publicWording damage.guard], damage.eventAt⟩,
   ⟨"public-body-insolvency-petition-rule-applies", [insolvencySource], f.body,
    "Wegen der zulässigen Insolvenz ist § 42 Abs. 2 entsprechend anzuwenden.",
    personalScope, none⟩] ++
  (AssociationDissolution.boardDutyRules f.insolvencyDuty).map fun branch =>
    ⟨branch.id, insolvencySource :: branch.sources, branch.subject, branch.outcome,
      .all [personalScope, sameInsolvency, publicWording branch.guard], branch.eventAt⟩

private def happened (name : String) (atTime : Tick) : Occurrence := ⟨name, atTime, .yes⟩

def church : ChurchCase := ⟨"Kirchliche Stiftung S", 20, .churchFoundation, .participation, .yes⟩

def publicFoundation : PublicCase := {
  body := "Öffentliche Stiftung S", status := .publicFoundation, asOf := 20,
  insolvencyLegallyPermitted := .yes,
  damage := { AssociationOffices.demoDamage with association := "Öffentliche Stiftung S" },
  insolvencyDuty := {
    association := "Öffentliche Stiftung S", boardMember := "Vorstandsmitglied A", creditor := "Gläubiger G",
    asOf := 20, conditionAssessment := happened "Festgestellte Überschuldung" 8,
    unableToPay := .no, overIndebted := .yes, boardMembershipAtDelay := .yes,
    applicationDelayed := .yes, delayedAt := some 12, personalFault := .yes,
    creditorLoss := ⟨some (happened "Belegter Gläubigerschaden" 16), .yes⟩, causedByDelay := .yes } }

def fiscus : PublicCase := {
  publicFoundation with
  body := "Landesfiskus", status := .fiscus,
  damage := { publicFoundation.damage with association := "Landesfiskus" },
  insolvencyDuty := { publicFoundation.insolvencyDuty with association := "Landesfiskus" } }

private def status (branches : List (Branch String)) (key : String) : Option Evidence :=
  (branches.find? fun branch => branch.id == key).map fun branch =>
    if branch.supported then .yes else if branch.guard.established false then .no else .unknown

theorem ecclesiasticalStateLawRequiresStatusAndApplicableIssue :
    status (churchRules church) "state-church-foundation-rules-remain-applicable-to-issue" = some .yes ∧
    status (churchRules { church with status := .equatedByStateLaw, issue := .beneficiary })
      "state-law-equated-foundation-has-same-carve-out" = some .yes ∧
    status (churchRules { church with status := .otherwise })
      "state-church-foundation-rules-remain-applicable-to-issue" = some .no ∧
    status (churchRules { church with stateLawOverThisIssue := .unknown })
      "state-church-foundation-rules-remain-applicable-to-issue" = some .unknown := by decide

theorem section89SeparatesTheFiscusFromInsolvencyCoveredBodies :
    status (publicRules publicFoundation) "public-body-answers-for-organ-damage" = some .yes ∧
    status (publicRules fiscus) "public-body-answers-for-organ-damage" = some .yes ∧
    status (publicRules fiscus) "public-body-insolvency-petition-rule-applies" = some .no ∧
    status (publicRules { publicFoundation with status := .other })
      "public-body-answers-for-organ-damage" = some .no ∧
    status (publicRules publicFoundation) "board-must-petition-insolvency" = some .yes ∧
    status (publicRules publicFoundation) "board-member-jointly-liable-for-delay" = some .yes ∧
    status (publicRules { publicFoundation with insolvencyLegallyPermitted := .no })
      "board-must-petition-insolvency" = some .no ∧
    status (publicRules { publicFoundation with insolvencyLegallyPermitted := .unknown })
      "board-must-petition-insolvency" = some .unknown := by decide

theorem concreteRulesRequireTheMatchingPublicLegalBody :
    status (publicRules { publicFoundation with body := "Fremde Körperschaft" })
      "public-body-organ-liability-rule-applies" = some .yes ∧
    status (publicRules { publicFoundation with body := "Fremde Körperschaft" })
      "public-body-answers-for-organ-damage" = some .no ∧
    status (publicRules { publicFoundation with body := "Fremde Körperschaft" })
      "board-must-petition-insolvency" = some .no ∧
    status (publicRules { publicFoundation with asOf := 19 })
      "board-member-jointly-liable-for-delay" = some .no := by decide

private def sample (id description : String) (asOf : Tick) (branches : List (Branch String)) : PackageCase :=
  ⟨id, description, branches, some asOf, [], []⟩

def cases : List PackageCase := [
  sample "cpu-church" "Eine kirchliche Stiftung unterliegt einem einschlägigen Landesgesetz über kirchliche Beteiligung." 20 (churchRules church),
  sample "cpu-equated" "Landesgesetzlich gleichgestellte Stiftung mit einschlägiger Regelung zur Anfallberechtigung." 20
    (churchRules { church with status := .equatedByStateLaw, issue := .beneficiary }),
  sample "cpu-not-equated" "Eine gewöhnliche private Stiftung ist ausdrücklich keiner kirchlichen Stiftung gleichgestellt." 20
    (churchRules { church with status := .otherwise }),
  sample "cpu-state-rule-open" "Der einschlägige landesgesetzliche Beteiligungs- oder Zuständigkeitsmaßstab ist offen." 20
    (churchRules { church with issue := .jurisdiction, stateLawOverThisIssue := .unknown }),
  sample "cpu-public-foundation" "Öffentliche Stiftung mit belegter Organverantwortung und zulässigem Insolvenzverfahren." 20
    (publicRules publicFoundation),
  sample "cpu-fiscus" "Für den Fiskus ist die Organhaftung entsprechend zu prüfen." 20 (publicRules fiscus),
  sample "cpu-wrong-public-body" "Organ- und Insolvenzakte betreffen eine andere Körperschaft." 20
    (publicRules { publicFoundation with body := "Fremde Körperschaft" }),
  sample "cpu-private-organization" "Die Rechtsform gehört nicht zur öffentlichen Kategorie dieses Ausschnitts." 20
    (publicRules { publicFoundation with status := .other }),
  sample "cpu-insolvency-excluded" "Das Gesetz schließt ein Insolvenzverfahren für diesen öffentlich-rechtlichen Rechtsträger aus." 20
    (publicRules { publicFoundation with insolvencyLegallyPermitted := .no }),
  sample "cpu-insolvency-open" "Ob ein Insolvenzverfahren über diesen öffentlichen Rechtsträger zulässig ist, bleibt offen." 20
    (publicRules { publicFoundation with insolvencyLegallyPermitted := .unknown })]

def package : Package := ⟨"church-and-public-institutions",
  "Kirchliche Stiftungen, öffentliche Organhaftung und Insolvenz (§§ 88–89 BGB)", cases⟩

end GermanLegalLean.BGB.ChurchAndPublicInstitutions
