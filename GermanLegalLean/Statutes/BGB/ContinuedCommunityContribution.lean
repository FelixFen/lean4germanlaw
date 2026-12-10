import GermanLegalLean.Statutes.BGB.ContinuedCommunityShares

namespace GermanLegalLean.BGB.ContinuedCommunityContribution

open FamilySupport ContinuedCommunitySuccession ContinuedCommunitySettlement ContinuedCommunityDistribution
open ContinuedCommunityOffsets ContinuedCommunityShares
open KinshipAndParentage (Event)
open Std.Internal (Rat mkRat)
open CommunityLiquidationBalances (DebtKey awaitedAmount)

abbrev liabilityGatewaySource := "bgb.1504.1.descendants-liable-under-1480-owe-each-other"
abbrev relativeBurdenSource := "bgb.1504.1.internal-contribution-based-on-actual-pool-shares"
abbrev onlyAssetsSource := "bgb.1504.2.only-allocated-objects-are-liable"
abbrev analogDefenceSource := "bgb.1504.2.corresponding-sections-1990-and-1991"

inductive ShareBasis where
  | partitionRecord (person : String) (divisionAt : Tick) (fractionOfEntirePool : Rat)
      (preciselyDerivedFromThisFinalAssignment : Evidence)
  | legallyTransferredFromSection1503Calculation (base : RelativeAllocation) (person : String)
      (fractionStillMatchesThisActualAssignment : Evidence)
  | unknown | disputed
  deriving Repr

structure ContributionParticipant where
  liable : AdditionalDebtor
  share : ShareBasis
  deriving Repr

def ContributionParticipant.person (p : ContributionParticipant) : String := p.liable.party.person

structure InteriorContribution where
  debt : AtDivisionDebt
  holders : List ContributionParticipant
  legallyAffectedCohortComplete : Evidence := .unknown
  balanceForInteriorApportionment : MeasuredAmount
  properlyChargedInThisInteriorRelation : Evidence := .unknown
  deriving Repr

def InteriorContribution.participation (r : InteriorContribution) (p : ContributionParticipant) : Guard :=
  let analysis := r.debt.distribution
  let reviewed := p.liable.matter.distribution
  let debt := r.debt.debt.key
  let source := liabilityGatewaySource
  .all [
    r.debt.relevant source,
    .check "Der konkret haftende Beteiligte gehört zur Seite der anteilsberechtigten Abkömmlinge" !p.liable.party.survivorSide,
    (if p.liable.matter.debt.key != debt || !sameContinuation reviewed.phase.original analysis.phase.original ||
        reviewed.divisionRecord.bind (·.event.time) != analysis.divisionRecord.bind (·.event.time) ||
        reviewed.phase.ending.formal.effectsAt.time != analysis.phase.ending.formal.effectsAt.time then
      gap source "Die nachgewiesene Außenhaftung betrifft denselben Gläubiger, dieselbe Verbindlichkeit und dieselbe tatsächliche Teilung"
     else p.liable.applies)]

def InteriorContribution.named (r : InteriorContribution) (person : String) : List ContributionParticipant :=
  r.holders.filter (·.person == person)

def InteriorContribution.personLiable (r : InteriorContribution) (person : String) : Guard :=
  let positions := r.named person
  if positions.isEmpty then
    if r.legallyAffectedCohortComplete == .yes then .bottom
    else gap liabilityGatewaySource "Der konkrete Mitschuldner gehört nachweislich zum nach § 1480 haftenden Personenkreis"
  else SubstitutionFile.merge (positions.map (r.participation ·))

def InteriorContribution.relationship (r : InteriorContribution) (owing seeking : String) : Guard :=
  .all [
    .check "Die geltend machende Person und der im Innenverhältnis in Anspruch genommene Abkömmling sind verschieden"
      (owing != seeking && !owing.isEmpty && !seeking.isEmpty),
    r.personLiable owing,r.personLiable seeking,
    fact liabilityGatewaySource "Der konkret geprüfte Ausgleich ist dieser Schuld und demselben Kreis der nach § 1480 außenhaftenden Abkömmlinge rechtlich zugeordnet"
      r.properlyChargedInThisInteriorRelation]

def InteriorContribution.relativeWeight (r : InteriorContribution) (p : ContributionParticipant) : Option Rat := do
  let d := r.debt.distribution
  let divisionAt ← d.divisionRecord.bind (·.event.time)
  if !(r.participation p).established then none else
    match p.share with
    | .partitionRecord person atTime fraction verified =>
      if person == p.person && atTime == divisionAt && verified == .yes && 0 < fraction && fraction ≤ 1 then some fraction else none
    | .legallyTransferredFromSection1503Calculation base person verified =>
      let preDivision := base.half.distribution
      if person == p.person && verified == .yes && sameContinuation d.phase.original preDivision.phase.original &&
          d.phase.ending.formal.effectsAt.time == preDivision.phase.ending.formal.effectsAt.time &&
          preDivision.point.atTime ≤ divisionAt then do
        let found ← base.quota p.person
        if 0 < found.fractionOfDescendantHalf then some (found.fractionOfDescendantHalf / 2) else none
      else none
    | .unknown | .disputed => none

def InteriorContribution.weights (r : InteriorContribution) : Option (List (String × Rat)) := do
  let names := r.holders.map (·.person)
  if !(r.legallyAffectedCohortComplete == .yes && 2 ≤ names.length && names.eraseDups.length == names.length) then none else
    let known ← r.holders.mapM (fun p => (r.relativeWeight p).map (p.person,·))
    let sum : Rat := known.foldl (fun s p => s + p.2) 0
    if 0 < sum && sum ≤ 1 then
      some (known.map fun (person,fraction) => (person,fraction / sum))
    else none

def InteriorContribution.weightEvidence (r : InteriorContribution) : Guard :=
  let source := relativeBurdenSource
  let names := r.holders.map (·.person)
  .all [
    fact source "Alle für denselben §-1480-Anspruch außenhaftenden Abkömmlinge sind erfasst"
      r.legallyAffectedCohortComplete,
    if names.eraseDups.length != names.length then
      gap source "Mehrere Akten derselben haftenden Person müssen für die einfache Summierung abgeglichen werden"
    else .all (r.holders.map fun holder =>
      match holder.share with
      | .disputed | .partitionRecord _ _ _ .disputed | .legallyTransferredFromSection1503Calculation _ _ .disputed =>
        fact source ("Die rechtlich relevante Anteilsgröße ist für " ++ holder.person ++ " streitig") .disputed
      | _ => if (r.relativeWeight holder).isSome then .top
        else gap source ("Der Anteil am Gesamtgut ist für " ++ holder.person ++ " der konkreten Teilung zugeordnet")),
    if r.weights.isSome then .top
    else gap source "Die nachgewiesenen Anteile müssen eine gültige Gesamtrechnung für die haftende Gruppe ergeben"]

def InteriorContribution.quotaOf (r : InteriorContribution) (person : String) : Option Rat := do
  let positions ← r.weights
  (positions.find? (·.1 == person)).map (·.2)

def InteriorContribution.amountOf (r : InteriorContribution) (owing seeking : String) : Option Rat := do
  if !((r.relationship owing seeking).established &&
      (r.balanceForInteriorApportionment.checked relativeBurdenSource "Der dem Innenausgleich konkret zugrunde liegende Betrag ist beziffert").established) then
    none
  else
    let fraction ← r.quotaOf owing
    some (fraction * centsRat r.balanceForInteriorApportionment.cents)

def InteriorContribution.allocatedSecurity (r : InteriorContribution) (owing seeking : String) (asset : AllocatedAsset) : Guard := .all [
  r.relationship owing seeking,
  match r.named owing with
  | [person] => asset.within person.liable
  | _ => gap onlyAssetsSource "Der konkret ausgleichspflichtige Abkömmling und sein zugeteilter Gegenstand sind widerspruchsfrei zugeordnet"]

def InteriorContribution.rules (r : InteriorContribution) (owing seeking : String) (asset : AllocatedAsset) : List (Branch String) :=
  let d := r.debt.distribution
  let subject := r.debt.debt.key.id ++ " / " ++ owing ++ " / " ++ seeking
  let time := some d.point.atTime
  let n := r.amountOf owing seeking
  let share := r.quotaOf owing
  [emit "nach-1480-haftende-abkoemmlinge-sind-untereinander-verpflichtet" subject
    "Die nach § 1480 für denselben Gläubiger haftenden konkreten Abkömmlinge sind untereinander zum auf dieser Schuld beruhenden Innenausgleich verpflichtet."
    [liabilityGatewaySource] (r.relationship owing seeking) time,
   emit "innenausgleich-nach-anteilen-am-gesamtgut" subject
    (match share with
     | some fraction => s!"Der Anteil des bezeichneten Abkömmlings an der Last der haftenden Gruppe beträgt {fraction}."
     | none => "Die Last ist nach dem Verhältnis der rechtlich entstandenen Anteile der hierfür haftenden Abkömmlinge zu verteilen.")
    [relativeBurdenSource] (.all [r.relationship owing seeking,r.weightEvidence]) time,
   emit "betrag-fuer-innenausgleich-nach-anteilen" subject
    (match n with
     | some cents => s!"Im konkreten zugeordneten Innenausgleich entfallen {cents} Cent auf diesen Abkömmling."
     | none => "Der Betrag hängt von der bezifferten konkreten Schuld und dem Verhältnis der Anteile ab.")
    [relativeBurdenSource] (.all [r.relationship owing seeking,r.weightEvidence,
      r.balanceForInteriorApportionment.checked relativeBurdenSource "Ein für genau diesen Innenausgleich bezifferter und zugeordneter Betrag liegt vor"])
    time,
   emit "innenverpflichtung-auf-zugeteilte-gegenstaende-beschraenkt" (subject ++ " / " ++ asset.item)
    "Der konkret zugeteilte Gegenstand fällt in den gegenständlich begrenzten Umfang dieser Innenverpflichtung."
    [onlyAssetsSource] (r.allocatedSecurity owing seeking asset) time,
   emit "erbenhaftungsregeln-entsprechend-auf-innenverpflichtung" subject
    "Die Voraussetzungen der jeweils einschlägigen Folgen der §§ 1990 und 1991 sind für diese Innenverpflichtung entsprechend zu prüfen."
    [analogDefenceSource] (r.relationship owing seeking) time]

structure InteriorShortage where
  claim : InteriorContribution
  debtor : String
  claimant : String
  ground : CommunityPostDivision.InsufficientAssetsGround
  specifiedCostGroundAppliesToThisInteriorMass : Evidence := .unknown
  legallyAvailableAllocatedObjects : MeasuredAmount
  actuallyExercisedAt : Event
  exercisedAfterDivisionWithinSameTick : Evidence := .unknown
  specificExerciseOfDefenceValidAtTime : Evidence := .unknown
  defenceRemainsRelevantAtCurrentReview : Evidence := .unknown
  deriving Repr

def InteriorShortage.shortfall (r : InteriorShortage) : Option Rat := do
  if !(r.legallyAvailableAllocatedObjects.checked analogDefenceSource "Wert der hierfür verfügbaren zugeteilten Gegenstände ist geprüft").established then none
  else
    let amount ← r.claim.amountOf r.debtor r.claimant
    let available := centsRat r.legallyAvailableAllocatedObjects.cents
    some (if amount > available then amount - available else 0)

def InteriorShortage.mayRefuse (r : InteriorShortage) : Guard := .all [
  r.claim.relationship r.debtor r.claimant,
  fact analogDefenceSource (r.ground.label ++ " wegen fehlender Kostenmasse für genau diese gesetzliche Innenhaftung")
    r.specifiedCostGroundAppliesToThisInteriorMass,
  match r.shortfall with
  | some amount => .check "Ein konkret berechenbarer ungedeckter Teil bleibt aus der zugeteilten Masse" (0 < amount)
  | none => gap analogDefenceSource "Interner Anteil der Forderung und rechtlich verfügbare zugeteilte Gegenstände sind beziffert"]

def InteriorShortage.exercised (r : InteriorShortage) : Guard :=
  let d := r.claim.debt.distribution
  let source := analogDefenceSource
  let legal := fact source "Die konkret bezeichnete Einrede wurde für diese Innenverpflichtung nach ihren gesetzlichen Voraussetzungen geltend gemacht"
    r.specificExerciseOfDefenceValidAtTime
  .all [
    r.claim.relationship r.debtor r.claimant,
    d.afterDivisionEvent r.actuallyExercisedAt r.exercisedAfterDivisionWithinSameTick source
      "Geltendmachung der konkret zugeordneten Dürftigkeitseinrede in diesem Innenverhältnis",
    if r.actuallyExercisedAt.time == some d.point.atTime then
      if legal.established && r.mayRefuse.established false then
        fact source "Behauptete wirksame Einrede und gleichzeitig widerlegte konkrete Dürftigkeit widersprechen einander" .disputed
      else .all [legal,r.mayRefuse]
    else legal]

def InteriorShortage.currentlyEffective (r : InteriorShortage) : Guard :=
  if r.actuallyExercisedAt.time == some r.claim.debt.distribution.point.atTime then r.exercised
  else .all [r.exercised,
    fact analogDefenceSource "Die historische Einrede ist nach Prüfung späterer Umstände für diesen konkreten Innenanspruch weiter wirksam"
      r.defenceRemainsRelevantAtCurrentReview]

inductive InteriorEffect where
  | enforcementAsset (asset : AllocatedAsset)
  | laterSecurity (asset : AllocatedAsset) (security : String) (obtained : Event)
      (isStatutoryType : Evidence) (obtainedAfterDivisionWithinSameTick : Evidence)
  | responsibilityAndExpenses
  | formerRelationship (claim : String) (extinguishedOnlyDueToSpecificallyApplicableMerger : Evidence)
  | laterJudgment (order otherCreditor : String) (becameFinal : Event) (sameAllocatedObjects : Evidence)
      (finalityFollowsDivisionWithinSameTick : Evidence)
  | specialRanking (type : CommunityPostDivision.SpecialObligation) (legalRankingAppliesExactlyHere : Evidence)
  deriving Repr

def InteriorShortage.effect (r : InteriorShortage) (effect : InteriorEffect) : Guard :=
  let d := r.claim.debt.distribution
  let source := analogDefenceSource
  match effect with
  | .enforcementAsset asset => .all [r.currentlyEffective,r.claim.allocatedSecurity r.debtor r.claimant asset]
  | .laterSecurity asset id obtained qualifying order => .all [
    r.mayRefuse,r.claim.allocatedSecurity r.debtor r.claimant asset,
    .check "Ein konkret erlangtes Sicherungsrecht ist bezeichnet" !id.isEmpty,
    d.afterDivisionEvent obtained order source "Erwerb des konkret zugeordneten Sicherungsrechts",
    fact source "Das bestimmte Sicherungsrecht fällt unter eine nach § 1990 Absatz 2 rechtlich berücksichtigte Kategorie" qualifying]
  | .responsibilityAndExpenses => r.currentlyEffective
  | .formerRelationship claim applicable => .all [
    r.currentlyEffective,.check "Die konkret durch Vereinigung erloschene interne Rechtsbeziehung ist bezeichnet" !claim.isEmpty,
    fact source "Die konkrete Rechtsbeziehung ist allein wegen der rechtlich entsprechend einschlägigen Vereinigung erloschen" applicable]
  | .laterJudgment order creditor final sameAllocation after => .all [
    r.currentlyEffective,
    .check "Die bezeichnete Entscheidung verpflichtet gegenüber einem anderen Gläubiger dieses Rechtsverhältnisses"
      (!order.isEmpty && !creditor.isEmpty && creditor != r.claimant),
    d.afterDivisionEvent final after source "Rechtskraft der konkret zugeordneten Entscheidung",
    fact source "Der konkret zugeordnete Ausspruch betrifft eine Befriedigung aus genau denselben beschränkt haftenden Gegenständen" sameAllocation]
  | .specialRanking _ applicable => .all [
    r.currentlyEffective,
    fact source "Die bezeichnete Sonderverbindlichkeit ist im konkreten Innenverhältnis ihrer gesetzlichen Rangfolge entsprechend zu behandeln"
      applicable]

def InteriorEffect.text : InteriorEffect → String
  | .enforcementAsset _ => "Die konkret zugeteilte Sache ist zur Befriedigung des Innenanspruchs durch Zwangsvollstreckung herauszugeben."
  | .laterSecurity .. => "Das konkret zugeordnete spätere Sicherungsrecht sperrt die Dürftigkeitseinrede nicht."
  | .responsibilityAndExpenses => "Für Verantwortung und Ersatz von Aufwendungen wird im konkreten Innenausgleich nach §§ 1978 und 1979 verfahren."
  | .formerRelationship .. => "Die durch die einschlägige Vereinigung erloschene konkrete Rechtsbeziehung gilt gegenüber dem Anspruchsteller als fortbestehend."
  | .laterJudgment .. => "Die konkret zugeordnete rechtskräftige Verurteilung gegenüber dem anderen Gläubiger wirkt entsprechend wie Befriedigung."
  | .specialRanking .. => "Für die einschlägige konkret bezeichnete Sonderverbindlichkeit ist die vorgesehene Berichtigungsreihenfolge maßgeblich."

def InteriorShortage.rules (r : InteriorShortage) (caseEffect : InteriorEffect) : List (Branch String) :=
  let d := r.claim.debt.distribution
  let subject := r.claim.debt.debt.key.id ++ " / " ++ r.debtor ++ " / " ++ r.claimant
  let time := some d.point.atTime
  let related := match caseEffect with
    | .enforcementAsset _ => [analogDefenceSource,onlyAssetsSource]
    | _ => [analogDefenceSource]
  [emit "duerftigkeit-begrenzt-innenanspruch-auf-zugewiesene-masse" subject
    (if r.mayRefuse.established then
      s!"Über den vorhandenen zugewiesenen Wert hinaus kann der Schuldner im Innenverhältnis {r.shortfall.getD 0} Cent verweigern."
     else "Die entsprechende Dürftigkeitseinrede setzt für diesen konkreten Innenanspruch zu geringe zugewiesene Werte voraus.")
    [analogDefenceSource] r.mayRefuse time,
   emit "historisch-wirksam-geltend-gemachte-einrede" subject
    "Die konkrete Dürftigkeitseinrede wurde zu dem festgestellten historischen Zeitpunkt wirksam erhoben."
    [analogDefenceSource] r.exercised r.actuallyExercisedAt.time,
   emit "konkret-gepruefte-entsprechende-folge-fuer-innenanspruch" subject
    caseEffect.text related (r.effect caseEffect) time]

end GermanLegalLean.BGB.ContinuedCommunityContribution
