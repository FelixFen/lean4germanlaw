import GermanLegalLean.Statutes.BGB.Package

namespace GermanLegalLean.UWG.CompetitorConduct

open BGB (Branch Package PackageCase)

abbrev disparagementSource := "uwg.4.1.1.disparagement-of-competitor"
abbrev creditHarmSource := "uwg.4.1.2.credit-harming-facts"
abbrev imitationSource := "uwg.4.1.3.offering-imitation"
abbrev avoidableSource := "uwg.4.1.3.a.avoidable-origin-deception"
abbrev exploitationSource := "uwg.4.1.3.b.unreasonable-exploitation-of-reputation"
abbrev dishonestSource := "uwg.4.1.3.c.dishonestly-obtained-knowledge"
abbrev obstructionSource := "uwg.4.1.4.targeted-obstruction-of-competitor"

structure Conduct where
  subject : String
  disparagesCompetitor : Evidence := .unknown
  spreadsCreditHarmingFacts : Evidence := .unknown
  factsNotProvablyTrue : Evidence := .unknown
  offersImitation : Evidence := .unknown
  avoidableOriginDeception : Evidence := .unknown
  exploitsReputationUnreasonably : Evidence := .unknown
  obtainedKnowledgeDishonestly : Evidence := .unknown
  targetedObstruction : Evidence := .unknown
  deriving Repr

def Conduct.disparagementGuard (c : Conduct) : Guard :=
  .fact "Der Handelnde setzt die Kennzeichen, Waren, Dienstleistungen, Tätigkeiten oder die persönlichen oder geschäftlichen Verhältnisse eines Mitbewerbers herab oder verunglimpft sie"
    c.disparagesCompetitor [disparagementSource]

def Conduct.creditHarmGuard (c : Conduct) : Guard := .all [
  .fact "Der Handelnde behauptet oder verbreitet Tatsachen über Waren, Dienstleistungen oder das Unternehmen eines Mitbewerbers oder über den Unternehmer oder ein Mitglied der Unternehmensleitung, die geeignet sind, den Betrieb des Unternehmens oder den Kredit des Unternehmers zu schädigen"
    c.spreadsCreditHarmingFacts [creditHarmSource],
  .fact "Die Tatsachen sind nicht erweislich wahr"
    c.factsNotProvablyTrue [creditHarmSource]]

def Conduct.imitationGuard (c : Conduct) : Guard := .all [
  .fact "Der Handelnde bietet Waren oder Dienstleistungen an, die eine Nachahmung der Waren oder Dienstleistungen eines Mitbewerbers sind"
    c.offersImitation [imitationSource],
  .any [
    .fact "Der Handelnde führt eine vermeidbare Täuschung der Abnehmer über die betriebliche Herkunft herbei"
      c.avoidableOriginDeception [avoidableSource],
    .fact "Der Handelnde nutzt die Wertschätzung der nachgeahmten Ware oder Dienstleistung unangemessen aus oder beeinträchtigt sie"
      c.exploitsReputationUnreasonably [exploitationSource],
    .fact "Der Handelnde hat die für die Nachahmung erforderlichen Kenntnisse oder Unterlagen unredlich erlangt"
      c.obtainedKnowledgeDishonestly [dishonestSource]]]

def Conduct.targetedObstructionGuard (c : Conduct) : Guard :=
  .fact "Der Handelnde behindert einen Mitbewerber gezielt"
    c.targetedObstruction [obstructionSource]

def Conduct.disparagementBranch (c : Conduct) : Branch String :=
  ⟨"uwg-4-disparagement", [disparagementSource], c.subject,
    "Unlauter handelt, wer die Kennzeichen, Waren, Dienstleistungen, Tätigkeiten oder persönlichen oder geschäftlichen Verhältnisse eines Mitbewerbers herabsetzt oder verunglimpft.",
    c.disparagementGuard, none⟩

def Conduct.creditHarmBranch (c : Conduct) : Branch String :=
  ⟨"uwg-4-credit-harm", [creditHarmSource], c.subject,
    "Unlauter handelt, wer über Waren, Dienstleistungen oder das Unternehmen eines Mitbewerbers oder über den Unternehmer oder ein Mitglied der Unternehmensleitung Tatsachen behauptet oder verbreitet, die geeignet sind, den Betrieb des Unternehmens oder den Kredit des Unternehmers zu schädigen, sofern die Tatsachen nicht erweislich wahr sind.",
    c.creditHarmGuard, none⟩

def Conduct.imitationBranch (c : Conduct) : Branch String :=
  ⟨"uwg-4-imitation",
    [imitationSource, avoidableSource, exploitationSource, dishonestSource], c.subject,
    "Unlauter handelt, wer Waren oder Dienstleistungen anbietet, die eine Nachahmung der Waren oder Dienstleistungen eines Mitbewerbers sind, und dabei eine vermeidbare Täuschung über die betriebliche Herkunft herbeiführt, die Wertschätzung unangemessen ausnutzt oder beeinträchtigt oder die erforderlichen Kenntnisse oder Unterlagen unredlich erlangt hat.",
    c.imitationGuard, none⟩

def Conduct.targetedObstructionBranch (c : Conduct) : Branch String :=
  ⟨"uwg-4-targeted-obstruction", [obstructionSource], c.subject,
    "Unlauter handelt, wer Mitbewerber gezielt behindert.",
    c.targetedObstructionGuard, none⟩

def Conduct.findings (c : Conduct) : List (Branch String) :=
  [c.disparagementBranch, c.creditHarmBranch, c.imitationBranch, c.targetedObstructionBranch]

namespace Examples

private def base : Conduct := ⟨"Unternehmen U", .no, .no, .no, .no, .no, .no, .no, .no⟩

private def disparaging : Conduct := { base with disparagesCompetitor := .yes }

private def creditHarming : Conduct :=
  { base with spreadsCreditHarmingFacts := .yes, factsNotProvablyTrue := .yes }

private def imitationDeception : Conduct :=
  { base with offersImitation := .yes, avoidableOriginDeception := .yes }

private def imitationExploitation : Conduct :=
  { base with offersImitation := .yes, exploitsReputationUnreasonably := .yes }

private def imitationDishonest : Conduct :=
  { base with offersImitation := .yes, obtainedKnowledgeDishonestly := .yes }

private def obstructing : Conduct := { base with targetedObstruction := .yes }

private def openBranch (branch : Branch String) : Bool :=
  !branch.supported && !branch.guard.established false

theorem branch_cases_supported :
    disparaging.disparagementBranch.supported = true ∧
    creditHarming.creditHarmBranch.supported = true ∧
    imitationDeception.imitationBranch.supported = true ∧
    imitationExploitation.imitationBranch.supported = true ∧
    imitationDishonest.imitationBranch.supported = true ∧
    obstructing.targetedObstructionBranch.supported = true := by decide

theorem disparagement_refuted_and_open :
    ({ base with disparagesCompetitor := .no } : Conduct).disparagementBranch.supported = false ∧
    ({ base with disparagesCompetitor := .no } : Conduct).disparagementBranch.guard.established false = true ∧
    openBranch ({ base with disparagesCompetitor := .unknown } : Conduct).disparagementBranch = true := by
  decide

theorem credit_harm_fails_when_provably_true :
    ({ creditHarming with factsNotProvablyTrue := .no } : Conduct).creditHarmBranch.supported = false ∧
    ({ creditHarming with factsNotProvablyTrue := .no } : Conduct).creditHarmBranch.guard.established false = true := by
  decide

theorem credit_harm_open_when_truth_unresolved :
    openBranch ({ creditHarming with factsNotProvablyTrue := .unknown } : Conduct).creditHarmBranch = true ∧
    ({ base with spreadsCreditHarmingFacts := .yes, factsNotProvablyTrue := .no } : Conduct).creditHarmBranch.supported = false := by
  decide

theorem imitation_requires_aggravator :
    ({ base with offersImitation := .yes } : Conduct).imitationBranch.supported = false ∧
    ({ base with offersImitation := .yes } : Conduct).imitationBranch.guard.established false = true ∧
    ({ base with offersImitation := .no, avoidableOriginDeception := .yes } : Conduct).imitationBranch.supported = false := by
  decide

theorem imitation_open_when_aggravator_unknown :
    openBranch ({ base with offersImitation := .yes, avoidableOriginDeception := .unknown } : Conduct).imitationBranch = true ∧
    ({ imitationDeception with avoidableOriginDeception := .unknown } : Conduct).imitationBranch.supported = false := by
  decide

theorem targeted_obstruction_supported_refuted_and_open :
    obstructing.targetedObstructionBranch.supported = true ∧
    ({ base with targetedObstruction := .no } : Conduct).targetedObstructionBranch.supported = false ∧
    ({ base with targetedObstruction := .no } : Conduct).targetedObstructionBranch.guard.established false = true ∧
    openBranch ({ base with targetedObstruction := .unknown } : Conduct).targetedObstructionBranch = true := by
  decide

private def demo (id description : String) (c : Conduct) : PackageCase :=
  ⟨"uwg-" ++ id, description, c.findings, none, [],
    ["Die Merkmale des § 4 UWG sind durch die Evidence-Angaben des Falls festgestellt; normative Wertungen wie „gezielt“, „unangemessen“, „unredlich“ und die Eignung zur Kredit- oder Betriebsschädigung werden nicht berechnet."]⟩

def cases : List PackageCase := [
  demo "4-disparagement" "Das Unternehmen setzt die Dienstleistungen eines Mitbewerbers herab."
    disparaging,
  demo "4-no-disparagement" "Eine Herabsetzung oder Verunglimpfung eines Mitbewerbers liegt ausdrücklich nicht vor."
    { base with disparagesCompetitor := .no },
  demo "4-credit-harm" "Über das Unternehmen eines Mitbewerbers werden kreditgefährdende Tatsachen verbreitet, die nicht erweislich wahr sind."
    creditHarming,
  demo "4-credit-harm-provably-true" "Die verbreiteten Tatsachen sind erweislich wahr."
    { creditHarming with factsNotProvablyTrue := .no },
  demo "4-credit-harm-open" "Ob die verbreiteten Tatsachen erweislich wahr sind, bleibt ungeklärt."
    { creditHarming with factsNotProvablyTrue := .unknown },
  demo "4-imitation-avoidable-deception" "Die Nachahmung wird angeboten und führt zu einer vermeidbaren Täuschung der Abnehmer über die betriebliche Herkunft."
    imitationDeception,
  demo "4-imitation-exploitation" "Die Nachahmung nutzt die Wertschätzung der nachgeahmten Ware unangemessen aus."
    imitationExploitation,
  demo "4-imitation-dishonest-knowledge" "Die für die Nachahmung erforderlichen Kenntnisse wurden unredlich erlangt."
    imitationDishonest,
  demo "4-imitation-no-aggravator" "Eine Nachahmung wird angeboten, aber keiner der Erschwerungsgründe des § 4 Nr. 3 liegt vor."
    { base with offersImitation := .yes },
  demo "4-imitation-open" "Eine Nachahmung wird angeboten; ob eine vermeidbare Herkunftstäuschung vorliegt, bleibt ungeklärt."
    { base with offersImitation := .yes, avoidableOriginDeception := .unknown },
  demo "4-targeted-obstruction" "Der Mitbewerber wird gezielt behindert."
    obstructing,
  demo "4-no-targeted-obstruction" "Eine gezielte Behinderung eines Mitbewerbers liegt ausdrücklich nicht vor."
    { base with targetedObstruction := .no }
]

end Examples

def package : Package := ⟨"competitor-conduct",
  "Mitbewerberschutz nach § 4 UWG (Herabsetzung, Kreditgefährdung, Nachahmung und gezielte Behinderung)",
  Examples.cases⟩

end GermanLegalLean.UWG.CompetitorConduct
