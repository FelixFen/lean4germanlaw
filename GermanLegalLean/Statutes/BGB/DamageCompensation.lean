import GermanLegalLean.Statutes.BGB.Obligations
import GermanLegalLean.Statutes.BGB.PerformanceBreach
import GermanLegalLean.Statutes.BGB.PerformanceStandards
import GermanLegalLean.Statutes.BGB.Receipt

namespace GermanLegalLean.BGB.DamageCompensation

open Obligations (Datum RestorationFacts)
open PerformanceBreach (Occurrence LastAllowed Record)
open Std.Internal (Rat mkRat)

abbrev solutionNotice := "bgb.250.1.restoration-with-deadline-and-rejection"
abbrev conditionalMoney := "bgb.250.2.money-if-deadline-expired"
abbrev excludeRestoration := "bgb.250.2.restoration-claim-barred"
abbrev substituteMoney := "bgb.251.1.1.impossible-or-inadequate-restoration"
abbrev disproportional := "bgb.251.2.1.money-option-if-disproportionate-cost"
abbrev animalException := "bgb.251.2.2.animal-treatment-expense-is-not-disproportionate-by-value-alone"
abbrev lostProfit := "bgb.252.1.compensable-damage-includes-lost-profit"
abbrev expectProfit := "bgb.252.2.probable-profit-under-ordinary-course-or-special-circumstances"
abbrev legalGroundRequired := "bgb.253.1.1.nonpecuniary-money-compensation-requires-legal-ground"
abbrev fairMoney := "bgb.253.2.1.equitable-monetary-compensation-for-specified-injuries"
abbrev causalShare := "bgb.254.1.1.effect-of-contributing-fault-on-liability-and-extent"
abbrev failedWarning := "bgb.254.2.1.failure-to-warn-of-unusually-high-damage"
abbrev failedMitigation := "bgb.254.2.1.failure-to-avert-or-mitigate"
abbrev agentFault := "bgb.254.2.2.corresponding-application-of-section-278"

structure DamageRef where
  claim : String
  injured : String
  liable : String
  occurrence : String
  component : String
  deriving BEq, Repr

structure Matter where
  ref : DamageRef
  damageAt : Tick
  asOf : Tick
  governingTextApplies : Evidence := .unknown
  restitution : RestorationFacts
  deriving Repr

def Matter.scope (m : Matter) (source : String) : Guard := .all [
  .check "Schadensereignis, beteiligte Personen und eigenständiger Schadensausschnitt sind bezeichnet"
    (!m.ref.claim.isEmpty && !m.ref.occurrence.isEmpty && !m.ref.component.isEmpty &&
      !m.ref.injured.isEmpty && !m.ref.liable.isEmpty && m.ref.injured != m.ref.liable &&
      m.damageAt ≤ m.asOf && m.restitution.subject == m.ref.claim),
  .fact "Gepinnter Normenstand ist auf den maßgeblichen Schadensfall anwendbar" m.governingTextApplies [source],
  Obligations.restorationLiability m.restitution]

private def finding (id : String) (m : Matter) (outcome : String) (sources : List String) (guard : Guard)
    (time : Option Tick := none) : Branch String :=
  ⟨"damage-compensation-" ++ id,sources,m.ref.claim ++ ", Schadensposten " ++ m.ref.component,
    outcome,guard,if guard.established then time else none⟩

inductive Access where
  | assessed (time : Tick) (effective : Evidence)
  | fromReceipt (context : Receipt.Case)
  | unknown | disputed
  deriving Repr

structure RejectionNotice where
  ref : DamageRef
  id : String
  byCreditor : String
  debtorRecipient : String
  textRejectsRestorationAfterExpiry : Evidence := .unknown
  reasonablePeriodSet : Evidence := .unknown
  deadline : LastAllowed := {}
  access : Access := .unknown
  deriving Repr

def RejectionNotice.receipt (n : RejectionNotice) (m : Matter) : Option Tick × Guard :=
  let scope (t : Tick) := Guard.check "Zugang liegt zwischen Schadensereignis und Bewertungszeitpunkt"
    (m.damageAt ≤ t && t ≤ m.asOf)
  let src := solutionNotice
  match n.access with
  | .assessed t verified => (some t,.all [scope t,.fact "Erstzugang dieser Erklärung beim Ersatzpflichtigen ist rechtlich belegt" verified [src]])
  | .fromReceipt r =>
    let early := r.exactInitialAccess?
    (early,.all [.check "Zugangsakte betrifft genau diese Erklärung und den zuständigen Empfänger"
        (r.declaration == n.id && r.addressee == n.debtorRecipient && r.asOf ≤ m.asOf),
      match early with
      | some atTime => .all [scope atTime,r.firstAccessGuard atTime]
      | none => .fact "Rechtlich erheblicher Erstzugang aus §§ 130–131 nicht ermittelt" .unknown [src]])
  | .unknown => (none,.fact "Rechtlich erheblicher Zugang dieser Erklärung ist offen" .unknown [src])
  | .disputed => (none,.fact "Rechtlich erheblicher Zugang dieser Erklärung ist streitig" .disputed [src])

def RejectionNotice.operates (n : RejectionNotice) (m : Matter) : Guard :=
  let src := solutionNotice
  let (received, known) := n.receipt m
  .all [m.scope src,
    .check "Erklärung zur Wiederherstellung ist genau diesem Anspruch und den beiden Beteiligten zugeordnet"
      (n.ref == m.ref && !n.id.isEmpty && n.byCreditor == m.ref.injured && n.debtorRecipient == m.ref.liable),
    .fact "Gläubiger setzt eine als angemessen beurteilte Frist für genau die geschuldete Herstellung" n.reasonablePeriodSet [src],
    .fact "Erklärung kündigt die Ablehnung der Herstellung nach Ablauf eben dieser Frist an" n.textRejectsRestorationAfterExpiry [src],
    known,
    .fact "Letzter Zeitpunkt rechtlich aus dieser Frist bestimmt" n.deadline.legallyDetermined [src],
    match received,n.deadline.last with
    | some receivedAt,some last => .check "Ende der gesetzten Frist liegt nicht vor dem Zugang" (receivedAt ≤ last)
    | _,_ => .fact "Rechtlich erhebliche Fristgrenze ist bekannt" .unknown [src]]

structure RestorationEvent where
  ref : DamageRef
  event : Occurrence
  whollyRestoredInThisScope : Evidence := .unknown
  deriving Repr

structure RestorationDeadlineCase where
  matter : Matter
  notice : RejectionNotice
  actual : Record RestorationEvent := {}
  deriving Repr

def RestorationDeadlineCase.notTimely (f : RestorationDeadlineCase) : Guard :=
  let m := f.matter
  let src := conditionalMoney
  .all [f.notice.operates m,
    match (f.notice.receipt m).1,f.notice.deadline.last with
    | some received,some last => .all [f.notice.deadline.passed received m.asOf "Angemessene Frist" [src],
        .deny (f.actual.guard "Herstellung des ganzen geprüften Schadensausschnitts innerhalb der Frist" [src] fun event =>
          .all [.check "Die Herstellung betrifft denselben Anspruch und genau diesen Schadensausschnitt"
              (event.ref == m.ref && m.damageAt ≤ event.event.atTime),
            event.event.observed last "Tatsächliche Herstellung bis zum Fristende" [src],
            .fact "Der ursprüngliche Zustand ist im geprüften Ausschnitt vollständig hergestellt" event.whollyRestoredInThisScope [src]])]
    | _,_ => .fact "Die Rechtzeitigkeit der Herstellung ist wegen fehlender Fristgrenze offen" .unknown [src]]

def RestorationDeadlineCase.rules (f : RestorationDeadlineCase) : List (Branch String) := [
  finding "effective-restoration-deadline-and-rejection-notice" f.matter
    "Der Gläubiger hat eine angemessene Wiederherstellungsfrist mit Ablehnung nach Ablauf für diesen Anspruch bestimmt."
    [solutionNotice] (f.notice.operates f.matter) (f.notice.receipt f.matter).1,
  finding "creditor-may-demand-money-after-expiry" f.matter
    "Nach fruchtlosem Fristablauf kann der Gläubiger im konkret bezeichneten Schadensausschnitt Geldersatz verlangen."
    [conditionalMoney] f.notTimely (f.notice.deadline.last.map (· + 1)),
  finding "restoration-excluded-after-fruitless-deadline" f.matter
    "Der Anspruch auf Herstellung ist in diesem Schadensausschnitt ab fruchtlosem Fristablauf ausgeschlossen."
    [excludeRestoration] f.notTimely (f.notice.deadline.last.map (· + 1))]

inductive CostAssessment where
  | fullyConsidered (disproportionate : Evidence)
  | onlyExcessOverAnimalValue (excessEstablished : Evidence)
  | unknown | disputed
  deriving Repr

structure SubstituteFacts where
  matter : Matter
  restorationImpossibleInThisScope : Evidence := .unknown
  restorationIsInsufficientInThisScope : Evidence := .unknown
  treatmentOfInjuredAnimal : Evidence := .unknown
  costs : CostAssessment := .unknown
  deriving Repr

def SubstituteFacts.requiredMoney (f : SubstituteFacts) : Guard := .all [f.matter.scope substituteMoney,
  .any [.fact "Herstellung ist im konkret bezeichneten Umfang unmöglich" f.restorationImpossibleInThisScope [substituteMoney],
    .fact "Herstellung entschädigt den Gläubiger in diesem Umfang nicht genügend"
      f.restorationIsInsufficientInThisScope [substituteMoney]]]

def SubstituteFacts.costGuard (f : SubstituteFacts) : Guard :=
  let source := disproportional
  match f.costs with
  | .fullyConsidered evidence => .fact "Herstellung ist nach rechtlich umfassender Prüfung nur mit unverhältnismäßigen Aufwendungen möglich" evidence [source]
  | .onlyExcessOverAnimalValue evidence =>
    if f.treatmentOfInjuredAnimal == .yes && evidence == .yes then
      .fact "Die Überschreitung des Tierwerts allein genügt nicht. Die umfassende Beurteilung der Aufwendungen ist offen." .unknown [animalException]
    else .fact "Rechtlich einschlägige Beurteilung der Aufwendungen" .unknown [source]
  | .unknown => .fact "Verhältnismäßigkeit des Herstellungsaufwands ist offen" .unknown [source]
  | .disputed => .fact "Verhältnismäßigkeit des Herstellungsaufwands ist streitig" .disputed [source]

def SubstituteFacts.rules (f : SubstituteFacts) : List (Branch String) := [
  finding "money-required-if-restoration-impossible-or-insufficient" f.matter
    "Der Ersatzpflichtige hat den Gläubiger im konkret bezeichneten Umfang in Geld zu entschädigen."
    [substituteMoney] f.requiredMoney,
  finding "money-option-for-disproportionate-restoration" f.matter
    "Der Ersatzpflichtige darf für diesen Ausschnitt wegen des als unverhältnismäßig geprüften Herstellungsaufwands Geldersatz leisten."
    [disproportional] (.all [f.matter.scope disproportional,f.costGuard]),
  finding "exceeding-injured-animals-value-is-insufficient" f.matter
    "Aufwendungen für die Heilbehandlung des verletzten Tiers sind wegen einer erheblichen Überschreitung des Tierwerts allein noch nicht unverhältnismäßig."
    [animalException] (.all [f.matter.scope animalException,
      .fact "Aufwendungen gehören zur Heilbehandlung des konkret verletzten Tiers" f.treatmentOfInjuredAnimal [animalException],
      match f.costs with
      | .onlyExcessOverAnimalValue evidence => .fact "Aufwendungen übersteigen den Tierwert erheblich" evidence [animalException]
      | .fullyConsidered _ | .unknown => .fact "Tatsächliche erhebliche Überschreitung des Tierwerts ist gesondert bezeichnet" .unknown [animalException]
      | .disputed => .fact "Aufwand und Tierwert sind streitig" .disputed [animalException]])]

structure ProfitForecast where
  matter : Matter
  profitIncident : String
  expectedInOrdinaryCourse : Evidence := .unknown
  expectedUnderSpecificCircumstances : Evidence := .unknown
  probableProfitDidNotOccurDueToDamage : Evidence := .unknown
  separatePreparations : Option String := none
  legallyEstimatedNetCents : Datum Nat := .unknown
  deriving Repr

def ProfitForecast.expectable (f : ProfitForecast) : Guard := .all [f.matter.scope expectProfit,
  .check "Vorenthaltener Gewinn ist konkret beschrieben" !f.profitIncident.isEmpty,
  .any [.fact "Gewinn war nach gewöhnlichem Lauf der Dinge mit Wahrscheinlichkeit zu erwarten" f.expectedInOrdinaryCourse [expectProfit],
    .fact ("Gewinn war nach besonderen Umständen mit Wahrscheinlichkeit zu erwarten" ++
      (f.separatePreparations.map fun s => s!" · Berücksichtigte Vorkehrungen {s}").getD "")
      f.expectedUnderSpecificCircumstances [expectProfit]]]

def ProfitForecast.rules (f : ProfitForecast) : List (Branch String) := [
  finding "profit-expected-on-proved-facts" f.matter "Der bezeichnete Gewinn war nach einer der gesetzlichen Alternativen wahrscheinlich zu erwarten."
    [expectProfit] f.expectable,
  finding "compensate-proved-lost-profit" f.matter
    s!"Der konkret zurechenbare entgangene Gewinn gehört zum ersatzfähigen Schaden ({(f.legallyEstimatedNetCents.value?.map fun c => s!"{c} Cent Nettogewinn").getD "Höhe offen"})."
    [lostProfit] (.all [f.expectable,.fact "Wahrscheinlicher Gewinn ist gerade infolge des bezeichneten Schadensereignisses entgangen"
      f.probableProfitDidNotOccurDueToDamage [lostProfit]])]

inductive ProtectedInjury where
  | body | health | liberty | sexualAutonomy | other | unknown | disputed
  deriving Repr

structure ImmaterialDamage where
  matter : Matter
  thisLossIsNonpecuniary : Evidence := .unknown
  injury : ProtectedInjury
  liabilityForThisInjury : Evidence := .unknown
  otherStatutoryBasis : Datum (Option String) := .unknown
  equitableAmountInCents : Datum Nat := .unknown
  deriving Repr

def ImmaterialDamage.qualifiedInjury (f : ImmaterialDamage) : Guard := .all [
  .fact "Schadensersatzpflicht besteht wegen genau dieser Verletzung" f.liabilityForThisInjury [fairMoney],
  .fact "Verletzt wurde Körper, Gesundheit, Freiheit oder sexuelle Selbstbestimmung"
    (match f.injury with
    | .body | .health | .liberty | .sexualAutonomy => .yes | .other => .no | .unknown => .unknown | .disputed => .disputed) [fairMoney]]

def ImmaterialDamage.rules (f : ImmaterialDamage) : List (Branch String) :=
  let gate := Guard.all [f.matter.scope legalGroundRequired,
    .fact "Der konkret geprüfte Schadensposten ist ein Nichtvermögensschaden" f.thisLossIsNonpecuniary [legalGroundRequired]]
  let other := f.otherStatutoryBasis.checked "Anderer gesetzlicher Entschädigungstatbestand ist eingeschlägig" [legalGroundRequired]
    (fun record => .check "Rechtlich geprüfte andere gesetzliche Grundlage ist genau bezeichnet" (record.any (!·.isEmpty)))
  [finding "nonpecuniary-damages-need-specific-statutory-basis" f.matter
      "Für Geldentschädigung wegen dieses Nichtvermögensschadens kommt es auf eine besondere gesetzliche Grundlage an."
      [legalGroundRequired] gate,
   finding "nonpecuniary-payment-has-no-identified-statutory-basis" f.matter
      "Die für den angegebenen Ausschnitt geprüften gesetzlichen Grundlagen geben keinen Anspruch auf Geldentschädigung."
      [legalGroundRequired] (.all [gate,.deny (.any [f.qualifiedInjury,other])]),
   finding "equitable-pecuniary-compensation-for-qualifying-injury" f.matter
      s!"Eine billige Geldentschädigung ist wegen des geprüften Nichtvermögensschadens forderbar ({(f.equitableAmountInCents.value?.map fun c => s!"{c} Cent rechtlich beurteilt").getD "Höhe offen"})."
      [fairMoney] (.all [gate,f.qualifiedInjury])]

structure AttributionReview where
  ref : DamageRef
  assessment : PerformanceStandards.ResponsibilityFacts
  concernsExactlyThisContributingConduct : Evidence := .unknown
  deriving Repr

structure Mitigation where
  victimRole : String
  personalFaultInConduct : Evidence := .unknown
  vicariousFault : Option AttributionReview := none
  noAttributableThirdPartyFault : Evidence := .unknown
  contributedToOriginOfDamage : Evidence := .unknown
  omittedWarning : Evidence := .unknown
  dangerOfUnusuallyHighDamage : Evidence := .unknown
  liableActuallyKnewDanger : Evidence := .unknown
  liableShouldKnowDanger : Evidence := .unknown
  failedToAvertDamage : Evidence := .unknown
  failedToReduceDamage : Evidence := .unknown
  omissionCausallyIncreasedDamage : Evidence := .unknown
  justifiedPayableShare : Datum Rat := .unknown
  originalSum : Datum Nat := .unknown
  deriving Repr

def Mitigation.thirdParty (f : Mitigation) (m : Matter) : Guard := match f.vicariousFault with
  | none => .fact "Maßgebliches zuzurechnendes fremdes Verschulden ist belegt"
      (absentEvidence f.noAttributableThirdPartyFault) [agentFault]
  | some review =>
    let attribution := Guard.all [.check "§-278-Akte ordnet fremdes Verhalten dem Geschädigten als Träger der konkreten Obliegenheit zu"
        (review.ref == m.ref && review.assessment.debtor == m.ref.injured && f.victimRole == m.ref.injured),
      .fact "Fremdes Verschulden betrifft genau das konkrete Mitverursachen oder die maßgebliche unterlassene Handlung"
        review.concernsExactlyThisContributingConduct [agentFault],
      match (PerformanceStandards.responsibilityRules review.assessment).find? (·.id == "attribution-of-fault-of-others") with
      | some rule => rule.guard
      | none => .fact "Konkrete Zuordnung fremden Verschuldens nach § 278 ist noch nicht geprüft" .unknown [agentFault]]
    match f.noAttributableThirdPartyFault with
    | .yes => if attribution.established then
        .fact "Positiver und negativer Beleg zur selben Zurechnung fremden Verschuldens widersprechen sich" .disputed [agentFault]
      else .fact "Maßgebliches zuzurechnendes fremdes Verschulden ist ausdrücklich ausgeschlossen" .no [agentFault]
    | .disputed => .fact "Ob fremdes Verschulden zuzurechnen ist, bleibt streitig" .disputed [agentFault]
    | .no | .unknown => attribution

def Mitigation.candidates (f : Mitigation) (m : Matter) : Guard × Guard × Guard :=
  let debt := f.thirdParty m
  let base := Guard.all [m.scope causalShare,
    .check "Pflichtwidriges Verhalten und Zurechnung betreffen den Geschädigten genau dieses Schadens" (f.victimRole == m.ref.injured),
    .any [.fact "Der Geschädigte hat das maßgebliche Verhalten selbst zu vertreten" f.personalFaultInConduct [causalShare],debt]]
  let origin := Guard.all [base,.fact "Verschulden hat bei der Entstehung gerade dieses Schadens mitgewirkt" f.contributedToOriginOfDamage [causalShare]]
  let causalOmission := Guard.fact "Unterlassen hat den geprüften Schaden verursacht oder erhöht" f.omissionCausallyIncreasedDamage [failedMitigation]
  let warning := Guard.all [base,causalOmission,
    .fact "Geschädigter unterließ den zugrundeliegenden Hinweis" f.omittedWarning [failedWarning],
    .fact "Es drohte für das konkret betrachtete Ereignis ungewöhnlich hoher Schaden" f.dangerOfUnusuallyHighDamage [failedWarning],
    .deny (.fact "Der Ersatzpflichtige kannte die Gefahr bereits" f.liableActuallyKnewDanger [failedWarning]),
    .deny (.fact "Der Ersatzpflichtige musste die Gefahr kennen" f.liableShouldKnowDanger [failedWarning])]
  let mitigation := Guard.all [base,causalOmission,.any [
    .fact "Geschädigter unterließ die rechtlich erforderliche Schadensabwendung" f.failedToAvertDamage [failedMitigation],
    .fact "Geschädigter unterließ die rechtlich erforderliche Schadensminderung" f.failedToReduceDamage [failedMitigation]]]
  (origin,warning,mitigation)

def Mitigation.payable (f : Mitigation) (m : Matter) : Option Rat := do
  let (a,b,c) := f.candidates m
  if !(Guard.any [a,b,c]).established then none else
    let share ← f.justifiedPayableShare.value?
    let amount ← f.originalSum.value?
    if 0 ≤ share && share ≤ 1 then some ((mkRat amount 1) * share) else none

def Mitigation.rules (f : Mitigation) (m : Matter) : List (Branch String) :=
  let (a,b,c) := f.candidates m
  [finding "consider-actual-causal-contribution-when-allocating-liability" m
      "Ersatzpflicht und Ersatzumfang hängen von den konkret festgestellten Umständen einschließlich der jeweiligen Schadensverursachung ab."
      [causalShare] (.any [a,b,c]),
   finding "omitted-warning-of-unusually-high-damage" m
      "Unterbliebene Warnung vor außergewöhnlich hohem Schaden wird im geprüften Umfang bei der Ersatzbemessung berücksichtigt."
      [failedWarning] b,
   finding "omitted-prevention-or-mitigation" m
      "Unterbliebene Abwendung oder Minderung des Schadens ist im geprüften Umfang bei der Ersatzbemessung zu berücksichtigen."
      [failedMitigation] c,
   finding "section-278-attribution-on-victim-side" m
      "Verschulden einer anderen Person ist für genau die hier geprüfte Verantwortlichkeit auf der Seite des Geschädigten entsprechend § 278 zugerechnet."
      [agentFault] (.all [m.scope agentFault,f.thirdParty m]),
   finding "computed-exact-amount-from-adjudicated-share" m
      s!"Aus der rechtlich bewerteten Ersatzquote folgt im geprüften Umfang ein Betrag von {(f.payable m).map toString |>.getD "offen"} Cent."
      [causalShare] (.fact "Schadensumfang und begründete Ersatzquote sind für diesen Fall bestimmt"
        (if (f.payable m).isSome then .yes else .unknown) [causalShare])]

namespace Examples

open PerformanceBreach.Examples (recorded absentRecord occurred)

def ref : DamageRef := ⟨"Schadensersatzanspruch H","Geschädigte N","Ersatzpflichtiger R","Schadensereignis t10","Schadensposten P"⟩
def matter : Matter := ⟨ref,10,40,.yes,{ subject := ref.claim, alreadyLiable := .yes, kind := .propertyDamage }⟩

def noticeCase : Receipt.Case := {
  id := "Schadensfall t10"
  description := "Zugang der Leistungs- und Ablehnungserklärung"
  declaration := "Fristsetzende Erklärung S"
  addressee := ref.liable
  madeAt := 15
  asOf := 34
  applicableText := .yes
  addressedDeclaration := .yes
  declarationMade := .yes
  inAbsence := .yes
  recipient := .capable
  deliveries := [{ time := 16, knownContents := .yes, reachedControl := .yes, ordinaryKnowledgePossible := .yes }]
  deliveryHistoryClosed := .yes
  countermandHistoryClosed := .yes }

def notice : RejectionNotice := ⟨ref,noticeCase.declaration,ref.injured,ref.liable,.yes,.yes,
  ⟨some 30,.yes⟩,.fromReceipt noticeCase⟩
def deadline : RestorationDeadlineCase := ⟨matter,notice,absentRecord⟩
def restored : RestorationEvent := ⟨ref,occurred "Schadensausschnitt vollständig wiederhergestellt" 30,.yes⟩

def animalCare : SubstituteFacts := ⟨matter,.no,.no,.yes,.onlyExcessOverAnimalValue .yes⟩
def insufficient : SubstituteFacts := ⟨matter,.no,.yes,.no,.fullyConsidered .no⟩
def hypothetical : ProfitForecast := ⟨matter,"Entgangener Nettoerlös aus gebuchtem Auftrag",.unknown,.yes,.yes,
  some "Abgesprochene Lieferbereitschaft und bereits bestellter Transport",.found 21400⟩
def bodyInjury : ImmaterialDamage := ⟨matter,.yes,.body,.yes,.found none,.found 180000⟩
def contributor : Mitigation := {
  victimRole := ref.injured, personalFaultInConduct := .yes, noAttributableThirdPartyFault := .yes,
  contributedToOriginOfDamage := .yes, justifiedPayableShare := .found (mkRat 2 3), originalSum := .found 37501 }
def negligentFailure : Mitigation := {
  contributor with
  contributedToOriginOfDamage := .no
  omittedWarning := .yes
  dangerOfUnusuallyHighDamage := .yes
  liableActuallyKnewDanger := .no
  liableShouldKnowDanger := .no
  failedToAvertDamage := .no
  failedToReduceDamage := .no
  omissionCausallyIncreasedDamage := .yes }
def attributed : AttributionReview := ⟨ref,{
  debtor := ref.injured, obligationEstablished := .yes,
  otherConduct := some ⟨"Beauftragter Mitarbeiter",.usedForPerformance,.yes,.yes⟩ },.yes⟩
def attributableContribution : Mitigation := { contributor with
  personalFaultInConduct := .no
  vicariousFault := some attributed
  noAttributableThirdPartyFault := .no }

private def status (branches : List (Branch String)) (id : String) (supported : Bool := true) : Bool :=
  branches.any (fun f => f.id == "damage-compensation-" ++ id && f.guard.established supported)

private def unresolved (condition : Guard) : Bool := !condition.established && !condition.established false

theorem refusalAndActualTimelyRestorationControlTheTransitionInTheSameDamageScope :
  (notice.receipt matter).1 = some 16 ∧
  deadline.notTimely.established ∧
  (deadline.rules.find? (·.id == "damage-compensation-restoration-excluded-after-fruitless-deadline")).bind (·.eventAt) = some 31 ∧
  ({ deadline with actual := recorded restored } : RestorationDeadlineCase).notTimely.established false ∧
  ({ deadline with actual := recorded { restored with event := occurred "Erst nach der Frist hergestellt" 31 } } : RestorationDeadlineCase).notTimely.established ∧
  ({ deadline with notice := { notice with textRejectsRestorationAfterExpiry := .no } } : RestorationDeadlineCase).notTimely.established false ∧
  unresolved ({ deadline with actual := {} } : RestorationDeadlineCase).notTimely := by decide

theorem inadequateRestorationAndAnimalValueExceptionDoNotShareTheirConditions :
  insufficient.requiredMoney.established ∧
  status animalCare.rules "exceeding-injured-animals-value-is-insufficient" ∧
  unresolved animalCare.costGuard ∧
  ({ animalCare with costs := .fullyConsidered .yes } : SubstituteFacts).costGuard.established ∧
  !animalCare.requiredMoney.established := by decide

theorem probableLostProfitAndEquitableCompensationRequireDifferentPredicates :
  hypothetical.expectable.established ∧ status hypothetical.rules "compensate-proved-lost-profit" ∧
  status ({ hypothetical with probableProfitDidNotOccurDueToDamage := .no } : ProfitForecast).rules "compensate-proved-lost-profit" false ∧
  status bodyInjury.rules "equitable-pecuniary-compensation-for-qualifying-injury" ∧
  status ({ bodyInjury with injury := .other } : ImmaterialDamage).rules "nonpecuniary-payment-has-no-identified-statutory-basis" ∧
  status ({ bodyInjury with injury := .other, otherStatutoryBasis := .unknown } : ImmaterialDamage).rules
    "equitable-pecuniary-compensation-for-qualifying-injury" false := by decide

theorem exactCausalShareAndFailureToWarnDependOnSpecificContributions :
  contributor.payable matter = some (mkRat 75002 3) ∧
  status (negligentFailure.rules matter) "omitted-warning-of-unusually-high-damage" ∧
  status (({ negligentFailure with liableShouldKnowDanger := .yes } : Mitigation).rules matter) "omitted-warning-of-unusually-high-damage" false ∧
  status (({ negligentFailure with omittedWarning := .no, failedToReduceDamage := .yes } : Mitigation).rules matter) "omitted-prevention-or-mitigation" ∧
  let third := attributableContribution
  third.payable matter = some (mkRat 75002 3) ∧
  ({ third with vicariousFault := some { attributed with ref := { ref with occurrence := "Fremdes Ereignis" } } } : Mitigation).payable matter = none ∧
  ({ contributor with justifiedPayableShare := .found (mkRat 4 3) } : Mitigation).payable matter = none := by decide

theorem establishedAndExcludedAttributionAreAReportedEvidenceConflict :
  let conflicting := { attributableContribution with noAttributableThirdPartyFault := .yes }
  unresolved (conflicting.thirdParty matter) ∧
  (conflicting.thirdParty matter).gaps.any (·.evidence == .disputed) ∧
  conflicting.payable matter = none ∧
  attributableContribution.payable matter = some (mkRat 75002 3) := by decide

private def demo (id description : String) (findings : List (Branch String)) : PackageCase :=
  ⟨"damage-compensation-" ++ id,description,findings,some matter.asOf,[],[]⟩

def cases : List PackageCase := [
  demo "expired" "Die Erklärung ging während der Abwesenheit rechtlich zu. Die gesetzte angemessene Frist verstrich ohne Herstellung." deadline.rules,
  demo "complete-by-last-time" "Am letzten zulässigen Zeitpunkt ist derselbe Schadensausschnitt vollständig hergestellt."
    ({ deadline with actual := recorded restored } : RestorationDeadlineCase).rules,
  demo "unknown-restoration" "Erklärung und Frist sind bekannt. Rechtzeitige Wiederherstellung ist weiterhin ungeklärt."
    ({ deadline with actual := {} } : RestorationDeadlineCase).rules,
  demo "no-rejection" "Die Leistung war befristet verlangt worden. Eine Ablehnungsandrohung nach Ablauf enthält die Erklärung nicht."
    ({ deadline with notice := { notice with textRejectsRestorationAfterExpiry := .no } } : RestorationDeadlineCase).rules,
  demo "inadequate" "Herstellung ist möglich, reicht für den bestimmten Schadensausschnitt aber nach belegter Wertung nicht aus." insufficient.rules,
  demo "impossible" "Die Herstellung gerade dieses Gegenstands ist unmöglich."
    ({ insufficient with restorationImpossibleInThisScope := .yes, restorationIsInsufficientInThisScope := .unknown } : SubstituteFacts).rules,
  demo "injured-animal-value" "Die Behandlungskosten übersteigen den Tierwert erheblich. Zur Gesamtwürdigung gibt es noch keinen Befund." animalCare.rules,
  demo "all-cost-circumstances" "Eine umfassende rechtliche Bewertung ergibt unverhältnismäßigen Wiederherstellungsaufwand."
    ({ animalCare with treatmentOfInjuredAnimal := .no,costs := .fullyConsidered .yes } : SubstituteFacts).rules,
  demo "expected-profit" "Gesicherte Vorbereitungen begründen die Wahrscheinlichkeit des dem Schadensereignis zugeordneten entgangenen Gewinns." hypothetical.rules,
  demo "expected-profit-unrelated" "Die Erwartung war begründet. Der konkret benannte Gewinn fiel aus einem anderen Grund aus."
    ({ hypothetical with probableProfitDidNotOccurDueToDamage := .no } : ProfitForecast).rules,
  demo "nonmaterial-body-injury" "Der nichtvermögensrechtliche Schaden stammt aus einer ersatzpflichtigen Körperverletzung." bodyInjury.rules,
  demo "nonmaterial-unsupported" "Für den geprüften Nichtvermögensschaden besteht kein Fall nach § 253 Absatz 2. Die übrigen einschlägigen gesetzlichen Grundlagen wurden ebenfalls ausgeschlossen."
    ({ bodyInjury with injury := .other } : ImmaterialDamage).rules,
  demo "contribution" "Eine rechtlich geprüfte Mitverursachung bei Schadensentstehung ergibt einen genau bezifferten Anteil am Ersatz." (contributor.rules matter),
  demo "warning" "Der Geschädigte ließ den gebotenen Hinweis auf ungewöhnlich hohen, dem Ersatzpflichtigen unbekannten Schaden aus." (negligentFailure.rules matter),
  demo "already-ought-to-know" "Der Ersatzpflichtige musste die besondere Gefahr bereits kennen."
    (({ negligentFailure with liableShouldKnowDanger := .yes } : Mitigation).rules matter),
  demo "omitted-mitigation" "Das pflichtwidrige Unterlassen der Minderung vergrößerte den konkreten Schaden."
    (({ negligentFailure with omittedWarning := .no, failedToReduceDamage := .yes } : Mitigation).rules matter),
  demo "associated-conduct" "Verschulden wegen des konkret zugeordneten Verhaltens eines Dritten ist geprüft und zurechenbar."
    (attributableContribution.rules matter),
  demo "unrelated-associated-conduct" "Die Verantwortlichkeitsakte betrifft ein anderes Schadensereignis."
    (({ attributableContribution with vicariousFault := some { attributed with ref := { ref with occurrence := "Fremdes Schadensereignis" } } } : Mitigation).rules matter),
  demo "contradictory-association" "Die Fallakte enthält zugleich einen bestätigten Zurechnungsbefund und einen ausdrücklichen Ausschluss derselben Zurechnung."
    (({ attributableContribution with noAttributableThirdPartyFault := .yes } : Mitigation).rules matter)]

end Examples

def package : Package := ⟨"damage-compensation", "Geldersatz, entgangener Gewinn und Mitverursachung (§§ 250–254 BGB)", Examples.cases⟩

end GermanLegalLean.BGB.DamageCompensation
