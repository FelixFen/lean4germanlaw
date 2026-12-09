import GermanLegalLean.Statutes.BGB.AvoidanceGrounds
import GermanLegalLean.Statutes.BGB.InvalidityEffects

namespace GermanLegalLean.Examples.AvoidanceIntegration

open BGB

private abbrev Grounds := AvoidanceGrounds.Facts
private abbrev Contest := InvalidityEffects.Contest

private def issued : AvoidanceGrounds.Moment := ⟨⟨2016, 3, 9, by decide⟩, 36000⟩
private def discovered : AvoidanceGrounds.Moment := ⟨⟨2026, 3, 6, by decide⟩, 28800⟩
private def declared : AvoidanceGrounds.Moment := ⟨discovered.day, 34800⟩
private def received : AvoidanceGrounds.Moment := ⟨discovered.day, 36000⟩
private def observed : AvoidanceGrounds.Moment := ⟨discovered.day, 40000⟩

private def evidence (guard : Guard) : Evidence :=
  if guard.established then .yes else if guard.established false then .no
  else if guard.gaps.any (·.evidence == .disputed) then .disputed else .unknown

private def groundsCase (delivery reasonable promptAccess : Evidence) : Grounds := {
  declaration := "Erklärung E zu Vertrag K"
  declarant := "P"
  audience := .specified "G"
  asOf := observed
  issued := .occurred issued
  applicableLaw := .yes
  errors := { contentMisunderstood := .yes, alternative := ⟨.yes, reasonable⟩ }
  challenge := {
    ground := .contentError
    declarationEffective := match delivery with
      | .yes => .occurred received
      | .no => .absent
      | .disputed => .disputed
      | .unknown => .unknown
    knowledgeOfError := .occurred discovered
    addressedAbsentPerson := .no
    timelyOnReceipt := promptAccess
    finalTenYearEnd := .ordinary .yes } }

private def initialContest (actualReceiver : String) : Option Contest := do
  let originalAt ← issued.tick?
  let declaredAt ← declared.tick?
  let receivedAt ← received.tick?
  let asOf ← observed.tick?
  return {
    context := ⟨asOf, .yes, .yes⟩
    act := ⟨"Vertrag K", originalAt, .yes⟩
    route := .contract "G"
    right := ⟨"Vertrag K", "P", .contentError, .unknown, .yes⟩
    exercise := some {
      id := "Anfechtung A"
      declarant := "P"
      targetAct := "Vertrag K"
      declaredAt
      declared := .yes
      declaredAsAvoidance := .yes
      deliveries := [⟨.person actualReceiver, receivedAt, .yes⟩]
      deliveriesClosed := .yes }
    exercisesClosed := .yes
    confirmationsClosed := .yes }

/-- Der Empfängerbeleg nach § 143 ist von Grund und Frist unabhängig.
    Erst danach werden die §§ 119 und 121 ausgewertet. -/
def assessed (actualReceiver : String) (reasonable : Evidence) (promptAccess : Evidence := .yes) :
    Option (Grounds × Contest) := do
  let initial ← initialContest actualReceiver
  let exercise ← initial.exercise
  let delivery := (initial.properDeclaration exercise).guard
  let grounds := groundsCase (evidence delivery) reasonable promptAccess
  let right := { initial.right with validGround := evidence (AvoidanceGrounds.groundRule grounds .contentError).guard }
  let exercise := { exercise with timely := evidence (AvoidanceGrounds.errorTimelyRule grounds).guard }
  return (grounds, { initial with right, exercise := some exercise })

theorem establishedChallengeHasSeparateRetrospectiveEffect :
    (assessed "G" .yes).any (fun (grounds, contest) =>
      (AvoidanceGrounds.errorTimelyRule grounds).supported && contest.initialNullity.supported &&
      contest.initialNullity.eventAt == received.tick? &&
      contest.initialNullity.outcome == .avoidedFrom contest.act.performedAt .originalAct &&
      issued.tick? == some contest.act.performedAt) = true := by decide

theorem wrongOpponentAndOpenGroundCases :
    (assessed "Unzuständiger Dritter" .yes).any (fun (_, contest) =>
      contest.initialNullity.guard.established false) = true ∧
    (assessed "G" .unknown).any
      (fun (_, contest) => !contest.initialNullity.supported &&
        !contest.initialNullity.guard.established false) = true ∧
    (assessed "G" .yes .unknown).any (fun (grounds, contest) =>
      (AvoidanceGrounds.groundRule grounds .contentError).supported &&
      !contest.initialNullity.supported && !contest.initialNullity.guard.established false) = true := by decide

private def exampleCase (id description who : String) (reasonable : Evidence) (promptAccess : Evidence := .yes) : PackageCase :=
  match assessed who reasonable promptAccess with
  | none => { id, description, findings := [], issues := ["Die Fallzeitpunkte liegen außerhalb der Zeitabbildung."] }
  | some (grounds, contest) =>
    let affecting := (AvoidanceGrounds.branches grounds).map (Branch.map AvoidanceGrounds.Outcome.text)
    let effects := (contest.rules).map (Branch.map InvalidityEffects.Effect.render)
    { id, description, asOf := some contest.context.asOf, findings := affecting ++ effects }

def cases : List PackageCase := [
  exampleCase "I-verbund-anfechtung"
    "P irrt über den Inhalt der Erklärung zu Vertrag K und hätte sie bei verständiger Würdigung unterlassen. Am Tag der Kenntnis gelangt die Anfechtung rechtzeitig zum Vertragspartner G."
    "G" .yes,
  exampleCase "I-verbund-falscher-gegner"
    "Der Irrtum ist belegt. Die Anfechtung erreicht nur einen unzuständigen Dritten. Die Empfangsakte ist vollständig."
    "Unzuständiger Dritter" .yes,
  exampleCase "I-verbund-wuerdigung-offen"
    "Die Anfechtung erreicht den Vertragspartner. Ob der Erklärende bei verständiger Würdigung die Erklärung unterlassen hätte, bleibt offen."
    "G" .unknown,
  exampleCase "I-verbund-frist-offen"
    "Inhaltsirrtum und Zugang beim richtigen Vertragspartner sind belegt. Ob die Anfechtung nach Kenntnis ohne schuldhaftes Zögern erfolgte, bleibt offen."
    "G" .yes .unknown]

end GermanLegalLean.Examples.AvoidanceIntegration
