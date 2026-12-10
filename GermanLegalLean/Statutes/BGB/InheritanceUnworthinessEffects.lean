import GermanLegalLean.Statutes.BGB.InheritanceUnworthinessChallenge

namespace GermanLegalLean.BGB.InheritanceUnworthinessEffects

open Std.Internal (Rat)
open CompulsoryShareBasics (estateKey fact gap emit)
open InheritanceUnworthinessChallenge (Scope)

abbrev removalSource := "bgb.2344.1.1.devolution-to-the-declared-unworthy-heir-deemed-never-to-have-occurred"
abbrev substituteSource := "bgb.2344.2.1.inheritance-devolves-as-if-the-unworthy-heir-had-predeceased"
abbrev backdatingSource := "bgb.2344.2.1.substitute-devolution-is-deemed-to-have-occurred-at-the-inheritance-opening"

structure StatutorySubstitution where
  scope : Scope
  family : IntestateSuccession.Facts
  theStatutoryRulesWouldActuallyGovernTheWholeEstateInThisCounterfactual : Evidence := .unknown
  deriving Repr

def StatutorySubstitution.bound (s : StatutorySubstitution) (r : InheritanceUnworthinessChallenge.Review) : Guard := .all [
  .check "Vergleichsfamilie und Ausschluss betreffen denselben Nachlass, Prüfzeitpunkt und genau den angegriffenen Erbschaftserwerb"
    (s.scope == r.scope && estateKey s.family.context == r.wrong.matter.key.estate),
  s.family.context.death,
  match s.family.family.person r.wrong.matter.affectedPerson with
  | some person =>
    let originalStatus := person.capable s.family.context
    if originalStatus.established false || originalStatus.gaps.any (·.evidence == .disputed) then
      fact substituteSource "Der tatsächliche Anfall und die für denselben ursprünglichen Erbfall belegte Erbfähigkeit widersprechen einander" .disputed
    else .top
  | none => .top,
  fact substituteSource "Nach Wegfall dieser Person richtet sich der gesamte konkret angreifbare Nachlass nach der gesetzlichen Erbfolge"
    s.theStatutoryRulesWouldActuallyGovernTheWholeEstateInThisCounterfactual,
  match r.position with
  | .first _ => .top
  | .successive .. => gap substituteSource "Für den Nacherbfall ist die gesetzliche oder testamentarische Ersatzberufung im konkret gestuften Erwerb gesondert bestimmt"
  | _ => gap substituteSource "Der vom Vergleich betroffene Erbschaftserwerb ist geprüft"]

def StatutorySubstitution.asDeadAtOpening (s : StatutorySubstitution) (person : String) : IntestateSuccession.Facts :=
  let compared := s.family
  {compared with
    context.intestacyApplies := .yes
    family.people := compared.family.people.map (fun p =>
      if p.id == person then {p with life := {atFall := .predeceased}} else p)}

structure AlternativeAppointment where
  scope : Scope
  displacedHeir : String
  replacement : String
  baseInstrument : String
  clause : String
  identifiedEstatePart : String
  replacesTheAcquisitionExactlyAsIfTheAffectedHeirHadNotLived : Evidence := .unknown
  isAlreadyCalledInThisCase : Evidence := .unknown
  originalOpeningGovernsThisReplacementUnder2344 : Evidence := .unknown
  deriving Repr

def AlternativeAppointment.applies (s : AlternativeAppointment) (r : InheritanceUnworthinessChallenge.Review) : Guard := .all [
  .check "Ersatzberufung, ausgeschlossener Erbe, benannte Person und wirksamer Umfang sind gerichtsbezogen genau zugeordnet"
    (s.scope == r.scope && s.displacedHeir == r.wrong.matter.affectedPerson && !s.replacement.isEmpty &&
      s.replacement != s.displacedHeir && s.replacement != r.wrong.matter.estate.decedent && !s.baseInstrument.isEmpty &&
      !s.clause.isEmpty && !s.identifiedEstatePart.isEmpty),
  fact substituteSource "Die festgestellte Ersatzberufung entspricht gerade dem Wegfall dieses Erben nach der Vorversterbensannahme"
    s.replacesTheAcquisitionExactlyAsIfTheAffectedHeirHadNotLived,
  fact substituteSource "Alle für den bezeichneten Ausschnitt rechtlich notwendigen zusätzlichen Voraussetzungen der tatsächlichen Ersatzberufung sind erfüllt"
    s.isAlreadyCalledInThisCase]

inductive Substitution where
  | statutory (family : StatutorySubstitution)
  | byOtherCalling (review : AlternativeAppointment)
  | unknown | disputed
  deriving Repr

structure Transfer where
  recipient : String
  property : String
  statutoryShare : Option Rat
  deriving Repr, BEq

structure Review where
  challenge : InheritanceUnworthinessChallenge.Review
  appointment : Substitution
  deriving Repr

def Review.devolutionDidNotOccur (r : Review) : Guard := r.challenge.operativeJudgment

def Review.replacementBasis (r : Review) : Guard := .all [r.devolutionDidNotOccur,
  match r.appointment with
  | .statutory s => .all [s.bound r.challenge,
      if (s.asDeadAtOpening r.challenge.wrong.matter.affectedPerson).shares.isSome then .top
      else gap substituteSource "Die gesetzliche Ersatzberufung nach fingiertem Vorversterben ergibt einen festgestellten Erbenbestand"]
  | .byOtherCalling s => s.applies r.challenge
  | .unknown => gap substituteSource "Die tatsächlich einschlägige Ersatzberufung beim hypothetischen Vorversterben ist geprüft"
  | .disputed => fact substituteSource "Die konkrete Ersatzberufung ist rechtlich streitig" .disputed]

def Review.replacements (r : Review) : Option (List Transfer) :=
  if !r.replacementBasis.established then none else
  match r.appointment with
  | .statutory s =>
    (s.asDeadAtOpening r.challenge.wrong.matter.affectedPerson).shares.map (fun shares => shares.map fun a =>
      ⟨a.person,r.challenge.wrong.matter.estate.estate,some a.quota⟩)
  | .byOtherCalling s => some [⟨s.replacement,s.identifiedEstatePart,none⟩]
  | _ => none

def Review.retroactive (r : Review) : Guard := .all [r.replacementBasis,
  match r.challenge.position,r.appointment with
  | .first _,_ => .top
  | .successive ..,.byOtherCalling s => fact backdatingSource
      "Für diesen gesondert beurteilten Ersatz in der gestuften Berufung ist die Reichweite des Rückbezugs auf den ursprünglichen Erbfall festgestellt"
      s.originalOpeningGovernsThisReplacementUnder2344
  | _,_ => gap backdatingSource "Für den konkreten Erwerbsweg ist die Anfallsfiktion zeitlich rechtlich zugeordnet"]

def Review.legalStart (r : Review) : Option Tick :=
  if r.retroactive.established then some r.challenge.wrong.matter.opening.atTime else none

def Review.findings (r : Review) : List (Branch String) :=
  let c := r.challenge
  let m := c.wrong.matter
  let subject := m.subject ++ " · " ++ c.scope.right
  let rights := r.replacements.elim "Die nach dem konkret geprüften Ersatzberufungsgrund berufenen Personen sind festgestellt."
    (fun assignments => "Der konkret erfasste Erwerb fällt nach der gesetzlichen Fiktion an " ++
      String.intercalate ", " (assignments.map fun a => a.recipient ++ " für " ++ a.property ++
        (a.statutoryShare.elim "" (fun q => s!" zu Quote {q}"))) ++ ".")
  [emit "2344-final-unworthiness-disregards-the-identified-acquisition" subject
    "Mit Wirksamwerden des Urteils gilt der konkrete Erbschaftsanfall an den unwürdigen Erben als nicht erfolgt."
    removalSource r.devolutionDidNotOccur (c.judgment.map (·.final.atTime)),
   emit "2344-replacement-determined-after-counterfactual-predecease" subject rights
    substituteSource r.replacementBasis (c.judgment.map (·.final.atTime)),
   emit "2344-replacement-acquisition-is-deemed-effective-as-of-opening" subject
    "Der gesetzlich fingierte Erwerbsbeginn für die konkret berufenen Ersatzberechtigten ist der ursprüngliche Erbfall."
    backdatingSource r.retroactive r.legalStart]

namespace Examples

open InheritanceUnworthinessChallenge.Examples (ordinary scope conviction acquisition)
open CompulsoryShareBasics.Examples (living)

private def deceased := ordinary.wrong.matter.estate
private def removed := ordinary.wrong.matter.affectedPerson
private def context : IntestateSuccession.Context := {deceased with intestacyApplies := .no}
private def family : IntestateSuccession.Family := {
  people := [living removed,living "Frieda",living "Marit"]
  legalRelationshipsReviewed := .yes
  descendants := ⟨[.line removed .yes .yes [.line "Frieda" .yes .yes [],.line "Marit" .yes .yes []]],.yes⟩ }
private def statutory : StatutorySubstitution := ⟨scope,⟨context,family,none,.yes,[],[]⟩,.yes⟩
private def replacement : Review := ⟨ordinary,.statutory statutory⟩
private def clauseChoice : AlternativeAppointment := ⟨scope,removed,"Nora","Ersatztestament E91","Klausel S79",
  "Konkret erfasster hälftiger Teil",.yes,.yes,.unknown⟩
private def separate : Review := ⟨ordinary,.byOtherCalling clauseChoice⟩
private def alternativePending : Review := ⟨ordinary,.byOtherCalling {clauseChoice with isAlreadyCalledInThisCase := .unknown}⟩
private def noFinality : Review := {replacement with challenge.judgment := some {conviction with finalInThisExactScope := .no}}
private def designatedSuccessor : InheritanceUnworthinessChallenge.Position :=
  .successive {acquisition with holder := "Paula"} "Spätere Berufung S19" .yes
private def futureDeferral : Review := {
  separate with
  challenge.position := designatedSuccessor
  appointment := .byOtherCalling {clauseChoice with isAlreadyCalledInThisCase := .no}}
private def otherFamily : Review := {replacement with appointment := .statutory {statutory with family.context.estate := "Anderer Nachlass"}}
private def outsiderFamily : IntestateSuccession.Family := {
  family with
  people := [living "Frieda",living "Marit"]
  descendants := ⟨[.line "Frieda" .yes .yes [],.line "Marit" .yes .yes []],.yes⟩ }
private def outsiderReplacement : Review :=
  let s := {statutory with family.family := outsiderFamily}
  {replacement with appointment := .statutory s}
private def deniedOriginalAcquisition : Review :=
  let contradiction := {family with people := [{id := removed,life := {atFall := .predeceased}},living "Frieda",living "Marit"]}
  {replacement with appointment := .statutory {statutory with family.family := contradiction}}
private def openGuard (g : Guard) : Bool := !g.established && !g.established false

set_option maxHeartbeats 85000000
set_option maxRecDepth 18000

theorem final_decision_removes_only_the_reviewed_acquisition_and_computes_actual_substitutes :
    replacement.devolutionDidNotOccur.established &&
    replacement.replacements == some [⟨"Frieda",deceased.estate,some (1 / 2)⟩,⟨"Marit",deceased.estate,some (1 / 2)⟩] &&
    ordinary.standing.person != "Frieda" && ordinary.standing.person != "Marit" &&
    replacement.legalStart == some deceased.fallAt && replacement.legalStart != some conviction.final.atTime &&
    noFinality.devolutionDidNotOccur.established false && noFinality.replacements.isNone &&
    otherFamily.replacements.isNone := by decide +kernel

theorem the_separately_established_replacement_does_not_assume_a_future_accrual_or_unknown_conditions :
    separate.replacements == some [⟨"Nora","Konkret erfasster hälftiger Teil",none⟩] &&
    separate.legalStart == some deceased.fallAt && openGuard alternativePending.replacementBasis &&
    futureDeferral.devolutionDidNotOccur.established && futureDeferral.replacements.isNone && futureDeferral.legalStart.isNone := by decide +kernel

theorem a_testamentary_outsider_requires_no_fictional_family_position :
    outsiderReplacement.replacements == replacement.replacements && outsiderReplacement.replacements.isSome &&
    deniedOriginalAcquisition.replacements.isNone &&
    deniedOriginalAcquisition.replacementBasis.gaps.any (·.evidence == .disputed) := by decide +kernel

private def row (id description : String) (r : Review) : PackageCase :=
  ⟨"IUEF-" ++ id,description,r.findings,some deceased.asOf,[],
   ["Der tatsächliche Urteilseintritt ist vom gesetzlich fingierten Anfall und von der konkret gleichfalls belegten Ersatzberufung zu unterscheiden."]⟩

def cases : List PackageCase := [
  row "FINAL-JUDGMENT-AND-STATUTORY-SUBSTITUTES" "Der rechtskräftig für erbunwürdig erklärte Erbe gilt für die geprüfte Erbschaft als vorverstorben. Bei der für diesen Nachlass einschlägigen gesetzlichen Ersatzberufung treten konkret zwei Nachkommen zu je einer Hälfte ein. Die Klägerin ist keine dieser Personen." replacement,
  row "OCCURRENCE-STILL-HAS-NO-FINAL-JUDGMENT" "Die Entscheidung im belegten Verfahren ist noch nicht rechtskräftig. Fiktiver Wegfall und Ersatzanfall werden für die konkrete Akte nicht ausgelöst." noFinality,
  row "INDEPENDENT-COVERED-TESTAMENTARY-SUBSTITUTE" "Die genau bezeichnete Ersatzklausel eines Testaments erfasst den konkret angreifbaren Ausschnitt beim angenommenen Vorversterben." separate,
  row "REPLACEMENT-STILL-OPEN" "Der Wegfall des konkret unwürdigen Erben steht durch rechtskräftiges Urteil fest. Ob die bezeichnete Ersatzperson rechtlich im erforderlichen Ausschnitt berufen ist, ist ungeklärt." alternativePending,
  row "FUTURE-SUCCESSOR-INTEREST" "Der Rechtsstreit wurde gegen einen Nacherben geführt, bevor dem Ersatznacherben der zukünftige Erwerb tatsächlich zusteht." futureDeferral,
  row "FAMILY-OF-ANOTHER-ESTATE" "Ein belegter Familienbestand gehört rechtlich und anhand seiner Kennungen zu einem anderen Nachlass. Die konkrete Ersatzberufung folgt daraus nicht." otherFamily,
  row "TESTAMENTARY-OUTSIDER-ABSENT-IN-STATUTORY-FAMILY" "Die unwürdige Person war durch Testament berufen. Der vollständig festgestellte gesetzliche Familienbestand umfasst diese familienfremde Person nicht." outsiderReplacement,
  row "ORIGINAL-ACQUISITION-CONTRADICTS-PREDECEASE" "Dieselbe Akte weist einen tatsächlichen Anfall an diese Person aus und bezeichnet sie gleichzeitig im ursprünglichen Erbfall als bereits vorverstorben." deniedOriginalAcquisition]

end Examples

def package : Package := ⟨"inheritance-unworthiness-effects","Rechtsfolgen der Erbunwürdigerklärung nach § 2344 BGB",Examples.cases⟩

end GermanLegalLean.BGB.InheritanceUnworthinessEffects
