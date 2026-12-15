import GermanLegalLean.Statutes.BGB.Package

namespace GermanLegalLean.AGG.RetaliationAndAssociations

open BGB (Branch Package PackageCase)

abbrev retaliationRightsSource := "agg.16.1.1.no-retaliation-for-rights-or-refusal"
abbrev supporterWitnessSource := "agg.16.1.2.supporters-and-witnesses-protected"
abbrev toleranceSource := "agg.16.2.1.tolerance-not-a-basis-for-decision"
abbrev burdenRuleSource := "agg.16.3.1.section22-applies-correspondingly"
abbrev membershipCorrespondingSource := "agg.18.1.1.section-applies-to-membership-correspondingly"
abbrev membershipClaimSource := "agg.18.2.1.claim-to-membership-if-ban-violated"
abbrev associationDefinitionSource := "agg.23.1.1.association-definition"
abbrev associationThresholdSource := "agg.23.1.2.at-least-75-members-or-7-associations"
abbrev beistandSource := "agg.23.2.1.beistand-in-court-proceedings"
abbrev legalAffairsSource := "agg.23.3.1.legal-affairs-management-permitted"
abbrev noDeviationSource := "agg.31.1.no-deviation-to-disadvantage"

structure Retaliation where
  subject : String
  exercisedRights : Evidence := .unknown
  refusedUnlawfulInstruction : Evidence := .unknown
  isSupporterOrWitness : Evidence := .unknown
  disadvantagedBecauseOfThat : Evidence := .unknown
  rejectedOrToleratedConduct : Evidence := .unknown
  decisionBasedOnThat : Evidence := .unknown
  indiciaProven : Evidence := .unknown
  deriving Repr

/-- § 16 Abs. 1 Satz 1: Benachteiligung wegen der Inanspruchnahme von Rechten oder wegen der Weigerung,
    eine gegen diesen Abschnitt verstoßende Anweisung auszuführen. -/
def Retaliation.rightsGuard (r : Retaliation) : Guard := .all [
  .check "Die beschäftigte Person ist bezeichnet" !r.subject.isEmpty,
  .any [
    .fact "Die beschäftigte Person hat Rechte nach diesem Abschnitt in Anspruch genommen"
      r.exercisedRights [retaliationRightsSource],
    .fact "Die beschäftigte Person hat sich geweigert, eine gegen diesen Abschnitt verstoßende Anweisung auszuführen"
      r.refusedUnlawfulInstruction [retaliationRightsSource]],
  .fact "Die beschäftigte Person wird wegen der Inanspruchnahme oder der Weigerung benachteiligt"
    r.disadvantagedBecauseOfThat [retaliationRightsSource]]

/-- § 16 Abs. 1 Satz 2: Gleiches gilt für Personen, die Beschäftigte hierbei unterstützen oder als Zeuginnen
    oder Zeugen aussagen. -/
def Retaliation.supporterGuard (r : Retaliation) : Guard := .all [
  .check "Die unterstützende oder aussagende Person ist bezeichnet" !r.subject.isEmpty,
  .fact "Die Person unterstützt die beschäftigte Person hierbei oder sagt als Zeugin oder Zeuge aus"
    r.isSupporterOrWitness [supporterWitnessSource],
  .fact "Die unterstützende oder aussagende Person wird deswegen benachteiligt"
    r.disadvantagedBecauseOfThat [supporterWitnessSource]]

/-- § 16 Abs. 2 Satz 1: Zurückweisung oder Duldung als Grundlage einer Entscheidung. -/
def Retaliation.toleranceGuard (r : Retaliation) : Guard := .all [
  .check "Die beschäftigte Person ist bezeichnet" !r.subject.isEmpty,
  .fact "Die beschäftigte Person hat benachteiligende Verhaltensweisen zurückgewiesen oder geduldet"
    r.rejectedOrToleratedConduct [toleranceSource],
  .fact "Eine diese beschäftigte Person berührende Entscheidung soll auf diese Zurückweisung oder Duldung gestützt werden"
    r.decisionBasedOnThat [toleranceSource]]

/-- § 16 Abs. 3: § 22 gilt entsprechend, wenn die Indizien bewiesen sind. -/
def Retaliation.burdenGuard (r : Retaliation) : Guard := .all [
  .check "Die beschäftigte Person ist bezeichnet" !r.subject.isEmpty,
  .fact "Indizien im Sinne des § 22 sind bewiesen" r.indiciaProven [burdenRuleSource]]

def Retaliation.findings (r : Retaliation) : List (Branch String) :=
  [⟨"agg-16-1-retaliation-for-rights", [retaliationRightsSource], r.subject,
     "Benachteiligung wegen der Inanspruchnahme von Rechten oder wegen der Weigerung, eine gegen diesen Abschnitt verstoßende Anweisung auszuführen, ist verboten.",
     r.rightsGuard, none⟩,
   ⟨"agg-16-1-supporter-or-witness", [supporterWitnessSource], r.subject,
     "Gleiches Maßregelungsverbot für Personen, die Beschäftigte hierbei unterstützen oder als Zeuginnen oder Zeugen aussagen.",
     r.supporterGuard, none⟩,
   ⟨"agg-16-2-tolerance-not-a-basis", [toleranceSource], r.subject,
     "Die Zurückweisung oder Duldung benachteiligender Verhaltensweisen darf nicht als Grundlage für eine Entscheidung herangezogen werden, die diese Beschäftigten berührt.",
     r.toleranceGuard, none⟩,
   ⟨"agg-16-3-burden-corresponding", [burdenRuleSource], r.subject,
     "Für die Beweislast gilt § 22 entsprechend.",
     r.burdenGuard, none⟩]

structure Membership where
  subject : String
  associationKind : Evidence := .unknown
  fundamentalInterest : Evidence := .unknown
  refusalViolatesBan : Evidence := .unknown
  deriving Repr

/-- § 18 Abs. 1: Die Vorschriften dieses Abschnitts gelten entsprechend für die Mitgliedschaft oder die
    Mitwirkung in einer der dort genannten Vereinigungen, wenn ein grundlegendes Interesse besteht. -/
def Membership.correspondingGuard (m : Membership) : Guard := .all [
  .check "Die Mitgliedschaft oder Mitwirkung ist bezeichnet" !m.subject.isEmpty,
  .fact "Die Vereinigung ist eine Tarifvertragspartei, eine Vereinigung, deren Mitglieder einer bestimmten Berufsgruppe angehören, oder eine Vereinigung mit überragender Machtstellung im wirtschaftlichen oder sozialen Bereich beziehungsweise ein jeweiliger Zusammenschluss"
    m.associationKind [membershipCorrespondingSource],
  .fact "An dem Erwerb der Mitgliedschaft besteht ein grundlegendes Interesse"
    m.fundamentalInterest [membershipCorrespondingSource]]

/-- § 18 Abs. 2: Anspruch auf Mitgliedschaft oder Mitwirkung, wenn die Ablehnung einen Verstoß
    gegen das Benachteiligungsverbot des § 7 Abs. 1 darstellt. -/
def Membership.claimGuard (m : Membership) : Guard := .all [
  .check "Die Mitgliedschaft oder Mitwirkung ist bezeichnet" !m.subject.isEmpty,
  .fact "Die Ablehnung stellt einen Verstoß gegen das Benachteiligungsverbot des § 7 Abs. 1 dar"
    m.refusalViolatesBan [membershipClaimSource]]

def Membership.findings (m : Membership) : List (Branch String) :=
  [⟨"agg-18-1-membership-corresponding", [membershipCorrespondingSource], m.subject,
     "Die Vorschriften dieses Abschnitts gelten entsprechend für die Mitgliedschaft oder die Mitwirkung in der bezeichneten Vereinigung.",
     m.correspondingGuard, none⟩,
   ⟨"agg-18-2-membership-claim", [membershipClaimSource], m.subject,
     "Anspruch auf Mitgliedschaft oder Mitwirkung in den in Absatz 1 genannten Vereinigungen.",
     m.claimGuard, none⟩]

structure Association where
  name : String
  members : Nat := 0
  memberAssociations : Nat := 0
  notCommercial : Evidence := .unknown
  notOnlyTemporary : Evidence := .unknown
  statutoryPurposeForDisadvantaged : Evidence := .unknown
  withinStatutoryPurpose : Evidence := .unknown
  deriving Repr

/-- § 23 Abs. 1 Satz 2, Schwelle: mindestens 75 Mitglieder oder ein Zusammenschluss aus mindestens sieben Verbänden. -/
def Association.meetsThreshold (a : Association) : Bool :=
  75 ≤ a.members || 7 ≤ a.memberAssociations

/-- § 23 Abs. 1 Satz 1: Begriff des Antidiskriminierungsverbands. -/
def Association.definitionGuard (a : Association) : Guard := .all [
  .check "Der Verband ist bezeichnet" !a.name.isEmpty,
  .fact "Der Personenzusammenschluss ist nicht gewerbsmäßig" a.notCommercial [associationDefinitionSource],
  .fact "Der Personenzusammenschluss ist nicht nur vorübergehend" a.notOnlyTemporary [associationDefinitionSource],
  .fact "Der Personenzusammenschluss nimmt entsprechend seiner Satzung die besonderen Interessen benachteiligter Personen oder Personengruppen nach Maßgabe des § 1 wahr"
    a.statutoryPurposeForDisadvantaged [associationDefinitionSource]]

/-- § 23 Abs. 1 Satz 2: Die Befugnisse nach den Absätzen 2 bis 4 stehen dem Verband zu. -/
def Association.powersGuard (a : Association) : Guard := .all [
  a.definitionGuard,
  .check "Der Verband hat mindestens 75 Mitglieder oder bildet einen Zusammenschluss aus mindestens sieben Verbänden"
    a.meetsThreshold]

/-- § 23 Abs. 2 Satz 1: Beistand im Rahmen des Satzungszwecks. -/
def Association.beistandGuard (a : Association) : Guard := .all [
  a.powersGuard,
  .fact "Der Verband tritt im Rahmen seines Satzungszwecks auf" a.withinStatutoryPurpose [beistandSource]]

/-- § 23 Abs. 3 Satz 1: Besorgung von Rechtsangelegenheiten im Rahmen des Satzungszwecks. -/
def Association.legalAffairsGuard (a : Association) : Guard := .all [
  a.powersGuard,
  .fact "Der Verband besorgt die Rechtsangelegenheit im Rahmen seines Satzungszwecks"
    a.withinStatutoryPurpose [legalAffairsSource]]

def Association.findings (a : Association) : List (Branch String) :=
  [⟨"agg-23-1-powers", [associationDefinitionSource, associationThresholdSource], a.name,
     "Die Befugnisse nach den Absätzen 2 bis 4 stehen dem Antidiskriminierungsverband zu.",
     a.powersGuard, none⟩,
   ⟨"agg-23-2-beistand", [associationDefinitionSource, associationThresholdSource, beistandSource], a.name,
     "Der Antidiskriminierungsverband ist befugt, im Rahmen seines Satzungszwecks in gerichtlichen Verfahren als Beistand Benachteiligter in der Verhandlung aufzutreten.",
     a.beistandGuard, none⟩,
   ⟨"agg-23-3-legal-affairs", [associationDefinitionSource, associationThresholdSource, legalAffairsSource], a.name,
     "Dem Antidiskriminierungsverband ist im Rahmen seines Satzungszwecks die Besorgung von Rechtsangelegenheiten Benachteiligter gestattet.",
     a.legalAffairsGuard, none⟩]

structure Deviation31 where
  subject : String
  deviatesToDisadvantage : Evidence := .unknown
  protectedPerson : Evidence := .unknown
  deriving Repr

/-- § 31: Von den Vorschriften dieses Gesetzes kann nicht zuungunsten der geschützten Personen abgewichen werden. -/
def Deviation31.noDeviationGuard (d : Deviation31) : Guard := .all [
  .check "Die geschützte Person ist bezeichnet" !d.subject.isEmpty,
  .fact "Von einer Vorschrift dieses Gesetzes wird zuungunsten der geschützten Person abgewichen"
    d.deviatesToDisadvantage [noDeviationSource],
  .fact "Die betroffene Person ist eine geschützte Person im Sinne dieses Gesetzes"
    d.protectedPerson [noDeviationSource]]

def Deviation31.findings (d : Deviation31) : List (Branch String) :=
  [⟨"agg-31-no-deviation", [noDeviationSource], d.subject,
     "Von den Vorschriften dieses Gesetzes kann nicht zu Ungunsten der geschützten Personen abgewichen werden.",
     d.noDeviationGuard, none⟩]

namespace Examples

def rightsRetaliation : Retaliation := {
  subject := "Beschäftigte B", exercisedRights := .yes, disadvantagedBecauseOfThat := .yes }

def witnessRetaliation : Retaliation := {
  subject := "Zeugin Z", exercisedRights := .no, refusedUnlawfulInstruction := .no,
  isSupporterOrWitness := .yes, disadvantagedBecauseOfThat := .yes }

def toleranceRetaliation : Retaliation := {
  subject := "Beschäftigte B", rejectedOrToleratedConduct := .yes, decisionBasedOnThat := .yes }

def burdenRetaliation : Retaliation := {
  subject := "Beschäftigte B", indiciaProven := .yes }

def membershipClaim : Membership := {
  subject := "Mitgliedskandidatin M", associationKind := .yes,
  fundamentalInterest := .yes, refusalViolatesBan := .yes }

def association75 : Association := {
  name := "Antidiskriminierungsverband A", members := 75, memberAssociations := 0,
  notCommercial := .yes, notOnlyTemporary := .yes,
  statutoryPurposeForDisadvantaged := .yes, withinStatutoryPurpose := .yes }

def associationSeven : Association := { association75 with members := 0, memberAssociations := 7 }

def associationBelow : Association := { association75 with members := 74, memberAssociations := 6 }

def deviationToDisadvantage : Deviation31 := {
  subject := "Geschützte Person G", deviatesToDisadvantage := .yes, protectedPerson := .yes }

theorem rights_or_refusal_of_unlawful_instruction_is_protected_retaliation :
    rightsRetaliation.rightsGuard.established ∧
    ({ rightsRetaliation with exercisedRights := .no, refusedUnlawfulInstruction := .yes } :
      Retaliation).rightsGuard.established ∧
    ({ rightsRetaliation with exercisedRights := .no, refusedUnlawfulInstruction := .no } :
      Retaliation).rightsGuard.established false := by decide

theorem supporter_or_witness_retaliation_is_prohibited :
    witnessRetaliation.supporterGuard.established ∧
    ({ witnessRetaliation with isSupporterOrWitness := .no } :
      Retaliation).supporterGuard.established false ∧
    witnessRetaliation.rightsGuard.established false := by decide

theorem tolerance_may_not_be_basis_for_decision :
    toleranceRetaliation.toleranceGuard.established ∧
    ({ toleranceRetaliation with decisionBasedOnThat := .no } :
      Retaliation).toleranceGuard.established false := by decide

theorem section22_burden_rule_applies_correspondingly :
    burdenRetaliation.burdenGuard.established ∧
    ({ burdenRetaliation with indiciaProven := .no } :
      Retaliation).burdenGuard.established false := by decide

theorem membership_correspondingly_and_claim_if_ban_violated :
    membershipClaim.correspondingGuard.established ∧
    membershipClaim.claimGuard.established ∧
    ({ membershipClaim with refusalViolatesBan := .no } :
      Membership).claimGuard.established false := by decide

theorem association_with_75_members_has_powers_and_may_appear_as_beistand :
    association75.meetsThreshold ∧
    association75.definitionGuard.established ∧
    association75.powersGuard.established ∧
    association75.beistandGuard.established := by decide

theorem association_of_seven_associations_may_handle_legal_affairs :
    associationSeven.meetsThreshold ∧
    associationSeven.powersGuard.established ∧
    associationSeven.legalAffairsGuard.established := by decide

theorem association_below_threshold_has_no_powers :
    associationBelow.meetsThreshold = false ∧
    associationBelow.powersGuard.established false ∧
    associationBelow.beistandGuard.established false ∧
    associationBelow.legalAffairsGuard.established false := by decide

theorem deviation_to_disadvantage_is_impermissible :
    deviationToDisadvantage.noDeviationGuard.established ∧
    ({ deviationToDisadvantage with deviatesToDisadvantage := .no } :
      Deviation31).noDeviationGuard.established false := by decide

private def demo (id description : String) (findings : List (Branch String)) : PackageCase :=
  ⟨"agg-retaliation-" ++ id, description, findings, none, [],
    ["Die tatsächlichen Voraussetzungen sind als festgestellte Vorgaben eingegeben; ihre Würdigung ist nicht Teil des Pakets."]⟩

def cases : List PackageCase := [
  demo "rights-exercised" "Eine Beschäftigte nimmt Rechte nach diesem Abschnitt in Anspruch und wird deswegen benachteiligt."
    rightsRetaliation.findings,
  demo "witness-retaliation" "Eine Zeugin wird wegen ihrer Aussage für die Beschäftigte benachteiligt."
    witnessRetaliation.findings,
  demo "tolerance-as-basis" "Die Duldung benachteiligenden Verhaltens soll Grundlage einer diese Beschäftigte berührenden Entscheidung werden."
    toleranceRetaliation.findings,
  demo "burden-corresponding" "Die Indizien für eine Maßregelung sind bewiesen; § 22 soll entsprechend gelten."
    burdenRetaliation.findings,
  demo "membership-claim" "Die Ablehnung der Mitgliedschaft verstößt gegen § 7 Abs. 1; die Vereinigung fällt unter § 18 Abs. 1 und ein grundlegendes Interesse besteht."
    membershipClaim.findings,
  demo "association-75-members-beistand" "Ein Antidiskriminierungsverband mit 75 Mitgliedern tritt im Rahmen seines Satzungszwecks als Beistand auf."
    association75.findings,
  demo "association-seven-associations-rechtsbesorgung" "Ein Zusammenschluss aus sieben Verbänden besorgt im Rahmen seines Satzungszwecks Rechtsangelegenheiten Benachteiligter."
    associationSeven.findings,
  demo "association-below-threshold" "Ein Verband mit 74 Mitgliedern und sechs Mitgliedsverbänden erreicht die Schwelle des § 23 Abs. 1 Satz 2 nicht."
    associationBelow.findings,
  demo "deviation-to-disadvantage" "Von diesem Gesetz soll zuungunsten einer geschützten Person abgewichen werden."
    deviationToDisadvantage.findings
]

end Examples

def package : Package := ⟨"retaliation-and-associations", "Maßregelungsverbot, Mitgliedschaft in Vereinigungen, Antidiskriminierungsverbände und Unabdingbarkeit nach §§ 16, 18, 23, 31 AGG", Examples.cases⟩

end GermanLegalLean.AGG.RetaliationAndAssociations
