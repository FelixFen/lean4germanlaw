import GermanLegalLean.Statutes.BGB.CompulsoryShareClaimSuccession
import GermanLegalLean.Statutes.BGB.TestamentaryChargeExecution
import GermanLegalLean.Examples.CompulsoryShareBurdenElectionFixtures

namespace GermanLegalLean.BGB.CompulsoryShareTestamentaryBurden

open Std.Internal (Rat)
open ClaimReleaseAndAssignment (ClaimRef)
open CompulsoryShareBasics (EligibleClaimant EstateKey fact gap emit positiveDifference)
open TestamentaryLegacyAllocation (Scope ScopeKey)

abbrev legacySource := "bgb.2318.1.1.heir-may-withhold-proportionately-to-share-the-compulsory-share-burden"
abbrev chargeSource := "bgb.2318.1.2.corresponding-proportionate-withholding-of-a-testamentary-charge"
abbrev legateeFloorSource := "bgb.2318.2.1.reduction-preserves-the-legatees-own-compulsory-share"
abbrev heirFloorSource := "bgb.2318.3.1.heir-may-reduce-legacy-or-charge-to-preserve-own-compulsory-share"

structure Account where
  estate : EstateKey
  valuation : String
  measuredAt : Tick
  currency : String
  deriving BEq, Repr

structure Appraisal where
  account : Account
  legallyIdentifiedPosition : String
  person : String
  value : Rat
  properMeasureForThisPosition : Evidence := .unknown
  deriving Repr

def Appraisal.bound (v : Appraisal) (k : Account) (position person src : String) : Guard :=
  .all [.check "Bewertung ist derselben Person, Währung, Vermögensposition und demselben Stichtag zugeordnet"
      (v.account == k && !k.valuation.isEmpty && !k.currency.isEmpty && !position.isEmpty && !person.isEmpty &&
        v.legallyIdentifiedPosition == position && v.person == person && 0 ≤ v.value),
    fact src "Der bezifferte Wert ist für genau diese Vermögensposition rechtlich bestimmt" v.properMeasureForThisPosition]

inductive DebtorCapacity where
  | fromOrdinaryCompulsoryEntitlement
  | separatelyVerifiedHeirLiability (exactClaim : ClaimRef) (arisesInTheHeirCapacity : Evidence)
  | personalLiabilityOfDonee
  | unknown | disputed
  deriving Repr

structure Load where
  right : CompulsoryShareClaimSuccession.Claim
  account : Account
  balance : Appraisal
  enforceableForExactBurdenInThisCase : Evidence := .unknown
  debtCapacity : DebtorCapacity := .fromOrdinaryCompulsoryEntitlement

def Load.heirLiability (b : Load) (src : String) : Guard := match b.debtCapacity with
  | .fromOrdinaryCompulsoryEntitlement =>
    match b.right.basis with
    | .excluded .. | .ordinarySupplement .. | .afterHeirDisclaimer .. | .afterLegacyDisclaimer .. | .equalizedSupplement .. => .top
    | .disputed => fact src "Anspruchsgrund und damit die konkrete Haftungsstellung sind streitig" .disputed
    | .reviewed .. | .unknown => gap src "Die gesondert behauptete Forderung trifft den bezeichneten Schuldner gerade in seiner Stellung als Erbe"
  | .separatelyVerifiedHeirLiability claim proved => .all [
      .check "Gesonderte Prüfung der Erbenhaftung ist genau der konkret betrachteten Forderung zugeordnet" (claim == b.right.identity),
      fact src "Der Schuldner haftet in diesem geltend gemachten Umfang in seiner Rolle als Erbe" proved]
  | .personalLiabilityOfDonee => .bottom
  | .unknown => gap src "Der von dieser Rechtsgrundlage betroffene Haftungsbereich des Schuldners ist konkret ermittelt"
  | .disputed => fact src "Die Rolle, in der der Schuldner gerade für diese Forderung haftet, ist streitig" .disputed

def legacyDisclaimerBy (r : CompulsoryShareElections.ElectionFile) (l : CompulsoryShareElections.Legatee)
    (t : Tick) (src : String) : Guard :=
  .all [r.disclaimed l,
    .any [.all [r.actualDisclaimer l,
        fact src "Die konkrete Ausschlagung ist bis zum geprüften Stichtag zugegangen"
          (if r.actualRenunciation.any (fun d => d.declaration.received.time.any (· ≤ t)) then .yes else .no)],
      .all [r.fictiveDisclaimer l,
        fact src "Die rechtlich ermittelte Aufforderungsfrist ist bis zum geprüften Stichtag abgelaufen"
          (if r.request.any (fun f => f.deadline.firstAfterEnd ≤ t) then .yes else .no)]]]

def Load.basisObservedBy (b : Load) (src : String) : Guard :=
  let t := b.account.measuredAt
  match b.right.basis with
  | .afterHeirDisclaimer e =>
    match e.hearing.events.find? (·.id == e.disclaimerEvent) with
    | some act => .check "Die für diese Anspruchsgrundlage wirksame Erbausschlagung liegt bis zum geprüften Stichtag vor" (act.time ≤ t)
    | none => gap src "Der Zeitpunkt der nachgewiesenen Erbausschlagung ist der konkreten Last zugeordnet"
  | .afterLegacyDisclaimer l r _ => legacyDisclaimerBy r l t src
  | _ => .top

def Load.bound (b : Load) (src : String) : Guard := .all [b.right.arises,
  .check "Die als Pflichtteilslast erfasste Forderung wird im genau zugehörigen Nachlass und Zeitfenster bewertet"
    (b.account.estate == b.right.claimant.key.estate && b.right.opening.atTime ≤ b.account.measuredAt &&
      b.account.measuredAt ≤ b.right.claimant.estate.asOf),
  b.basisObservedBy src,
  b.heirLiability src,
  b.balance.bound b.account b.right.identity.id b.right.identity.originalCreditor src,
  fact src "Die bezifferte Pflichtteilslast ist in diesem konkreten Umfang rechtlich zu berücksichtigen"
    b.enforceableForExactBurdenInThisCase]

inductive Subject
  | legacy (allocated : TestamentaryLegacyAllocation.Burden.Facts) (legatee : String) (vestedInThisExtent : Evidence)
  | charge (duty : TestamentaryChargeExecution.Duty)
  deriving Repr

def Subject.scope : Subject → Scope
  | .legacy p .. => p.legacy.scope
  | .charge d => d.scope

def Subject.bearer : Subject → String
  | .legacy p .. => p.holder
  | .charge d => d.bearer

def Subject.valueHolder : Subject → String
  | .legacy _ legatee _ => legatee
  | .charge d => d.bearer

def Subject.source : Subject → String
  | .legacy .. => legacySource
  | .charge .. => chargeSource

def Subject.bound (b : Subject) (p : Load) : Guard :=
  let s := b.scope
  let k := s.key
  .all [.check "Verfügung und konkrete Pflichtteilslast gehören zum selben Erbfall und Bewertungsstand"
      (k.caseId == p.right.claimant.estate.id && k.estate == p.right.claimant.estate.estate &&
        k.testator == p.right.claimant.estate.decedent && k.fall == p.right.opening.atTime && s.asOf == p.right.claimant.estate.asOf),
    match b with
    | .legacy l receiver vested => .all [l.burdened,
        .check "Der Empfänger ist eindeutig vom beschwerten Erben unterschieden" (!receiver.isEmpty && receiver != l.holder),
        fact legacySource "Das bezeichnete wirksame Vermächtnis ist dieser Person im geprüften Umfang angefallen" vested]
    | .charge d => d.guard [chargeSource]]

structure AllocatedLoad where
  account : Account
  right : ClaimRef
  holder : String
  amount : Rat
  applicableInternalAllocationFullyDetermined : Evidence := .unknown
  deriving Repr

def AllocatedLoad.bound (a : AllocatedLoad) (load : Load) (holder src : String) : Guard := .all [
  .check "Nur der tatsächlich zugeordnete Teil derselben Pflichtteilslast wird in dieser Währung verteilt"
    (a.account == load.account && a.right == load.right.identity && a.holder == holder && 0 ≤ a.amount && a.amount ≤ load.balance.value),
  fact src "Die interne Tragung dieser Last ist einschließlich möglicher Abweichungen aus §§ 2320 bis 2324 geprüft"
    a.applicableInternalAllocationFullyDetermined]

structure ProtectedPosition where
  person : EligibleClaimant
  ownCompulsoryValue : Appraisal
  retainedApartFromThisBenefit : Appraisal
  deriving Repr

def ProtectedPosition.bound (p : ProtectedPosition) (b : Load) (who src : String) : Guard := .all [p.person.eligible,
  .check "Eigener Pflichtteil betrifft genau diese Person und denselben Erbfall zum gemeinsamen Bewertungsstand"
    (p.person.key.estate == b.account.estate && p.person.beneficiary.id == who &&
      p.person.estate.asOf == b.right.claimant.estate.asOf && who != b.right.identity.originalCreditor),
  p.ownCompulsoryValue.bound b.account "Eigener Pflichtteilswert" who src,
  p.retainedApartFromThisBenefit.bound b.account "Für Eigenpflichtteil anderweitig gesicherter Wert" who src]

inductive LegateeProtection
  | ordinary (lackOfOwnCompulsoryPositionEstablished : Evidence)
  | hasOwnMinimum (position : ProtectedPosition)
  | unknown | disputed
  deriving Repr

structure Review where
  load : Load
  subject : Subject
  allocated : AllocatedLoad
  retainedHeirWeight : Appraisal
  subjectValue : Appraisal
  furtherWeights : List Appraisal := []
  allOtherRelevantWeightsIncluded : Evidence := .unknown
  protection : LegateeProtection := .unknown
  ownHeirPosition : Option ProtectedPosition := none
  chargeBearsOnThisPersonAsHeir : Evidence := .unknown

private def lesser (a b : Rat) : Rat := if a ≤ b then a else b

def Review.common (r : Review) : Guard :=
  let p := r.load
  let source := r.subject.source
  let bearer := r.subject.bearer
  .all [p.bound source,r.subject.bound p,
    .check "Der die Kürzung prüfende Erbe ist für den maßgeblichen Ausschnitt auch Adressat dieser Pflichtteilslast"
      (bearer == p.right.debtor.person),r.allocated.bound p bearer source,
    (match r.subject with
     | .legacy l .. => l.role .heir [source]
     | .charge _ =>
       fact source "Diese konkrete Auflage trifft die hier betrachtete Person in ihrer Stellung als Erbe"
         r.chargeBearsOnThisPersonAsHeir),
    r.retainedHeirWeight.bound p.account "Verbleibender Erbteil vor Pflichtteilslast" bearer source,
    r.subjectValue.bound p.account r.subject.scope.subject r.subject.valueHolder source]

def Review.weightTotal (r : Review) : Rat :=
  r.retainedHeirWeight.value + r.subjectValue.value + r.furtherWeights.foldl (fun value w => value + w.value) 0

def Review.fullWeights (r : Review) : Guard :=
  let source := r.subject.source
  let ids := r.furtherWeights.map (·.legallyIdentifiedPosition)
  .all [r.common,
    if ids.eraseDups.length == ids.length &&
      ids.all (fun id => id != r.retainedHeirWeight.legallyIdentifiedPosition && id != r.subjectValue.legallyIdentifiedPosition &&
        id != r.load.balance.legallyIdentifiedPosition) then .top
    else fact source "Ein Rechenposten wird doppelt erfasst oder dieselbe Pflichtteilsforderung zusätzlich als Verteilungsgewicht geführt" .disputed,
    .all (r.furtherWeights.map (fun v => v.bound r.load.account v.legallyIdentifiedPosition v.person source)),
    fact source "Die gesetzlich relevanten Gegenwerte des Erben und sämtlicher zu berücksichtigender Belastungen sind vollständig"
      r.allOtherRelevantWeightsIncluded,
    .check "Der belegte Gesamtwert der relevanten Positionen ist positiv" (0 < r.weightTotal)]

def Review.proportional (r : Review) : Option Rat :=
  if r.fullWeights.established then
    some (lesser r.subjectValue.value (r.allocated.amount * r.subjectValue.value / r.weightTotal))
  else none

def Review.legateeLimit (r : Review) : Guard := match r.subject with
  | .charge _ => .top
  | .legacy _ receiver _ => match r.protection with
    | .ordinary .no => gap legateeFloorSource "Für den eigenen Pflichtteil des Vermächtnisnehmers fehlt die notwendige konkrete Wertakte"
    | .ordinary absent => fact legateeFloorSource "Andere eigene Pflichtteilsberechtigung des konkret Bedachten ist ausdrücklich ausgeschlossen" absent
    | .hasOwnMinimum p => p.bound r.load receiver legateeFloorSource
    | .unknown => gap legateeFloorSource "Eigene Pflichtteilsberechtigung und gegebenenfalls der geschützte Mindestwert des Bedachten sind ermittelt"
    | .disputed => fact legateeFloorSource "Eigener Pflichtteil des konkret Bedachten ist streitig" .disputed

def Review.maximumAfterRecipientFloor (r : Review) : Rat :=
  match r.subject,r.protection with
  | .legacy ..,.hasOwnMinimum p =>
    let ownStillNeeded := positiveDifference p.ownCompulsoryValue.value p.retainedApartFromThisBenefit.value
    positiveDifference r.subjectValue.value ownStillNeeded
  | _,_ => r.subjectValue.value

def Review.regularReduction (r : Review) : Option Rat := do
  if !r.legateeLimit.established then none else
    let amount ← r.proportional
    pure (lesser amount r.maximumAfterRecipientFloor)

def Review.ordinaryPermission (r : Review) : Guard := .all [r.fullWeights,r.legateeLimit,
  (r.regularReduction.elim (gap r.subject.source "Ein im konkreten Fall rechtlich verfügbarer Kürzungsbetrag ist beziffert")
    (fun value => .check "Der im Verhältnis zulässige Betrag ist positiv" (0 < value)))]

def Review.specialLimit (r : Review) : Guard := .all [r.common,
  r.ownHeirPosition.elim (gap heirFloorSource "Eigener Pflichtteil des genau bezeichneten Erben und anderweitig gesicherte Werte sind ermittelt")
    (·.bound r.load r.subject.bearer heirFloorSource)]

def Review.heirNeed (r : Review) : Option Rat := do
  if !r.specialLimit.established then none else
    let p ← r.ownHeirPosition
    let retained := r.retainedHeirWeight.value + p.retainedApartFromThisBenefit.value
    let withoutLoad := positiveDifference p.ownCompulsoryValue.value retained
    let withLoad := positiveDifference p.ownCompulsoryValue.value (retained - r.allocated.amount)
    pure (lesser r.subjectValue.value (positiveDifference withLoad withoutLoad))

def Review.protectedNeedsCollide (r : Review) : Bool :=
  r.legateeLimit.established && (r.heirNeed.any (r.maximumAfterRecipientFloor < ·))

def Review.specialPermission (r : Review) : Guard := .all [r.specialLimit,r.legateeLimit,
  if r.protectedNeedsCollide then
    gap heirFloorSource "Vorrang oder Ausgleich bei gleichzeitig gefährdeten eigenen Pflichtteilen ist in diesem Umfang gesondert zu beurteilen"
  else r.heirNeed.elim (gap heirFloorSource "Wertlücke des eigenen Pflichtteils nach der Pflichtteilslast ist beziffert")
      (fun value => .check "Der eigene Pflichtteil weist einen positiven Fehlbetrag auf" (0 < value))]

def Review.findings (r : Review) : List (Branch String) :=
  let subject := r.subject.bearer ++ " · " ++ r.subject.scope.subject ++ " · " ++ r.load.right.identity.id
  let time := some r.load.account.measuredAt
  [emit "2318-proportional-performance-withholding-within-the-legally-borne-load" subject
    (r.regularReduction.elim "Soweit es die rechtlich zugeordnete Last verhältnismäßig verteilt, darf der Erbe die Leistung verweigern."
      (fun value => s!"Die verhältnismäßige Leistungsverweigerung nach den ermittelten Grenzen reicht bis {value} kleinere Währungseinheiten ({r.load.account.currency})."))
    r.subject.source r.ordinaryPermission time,
   emit "2318-the-legatees-protected-compulsory-minimum-caps-reduction" subject
     s!"Der konkret geschützte Pflichtteil des Vermächtnisnehmers begrenzt die Kürzung auf {r.maximumAfterRecipientFloor} kleinere Währungseinheiten ({r.load.account.currency})."
     legateeFloorSource (.all [r.common,match r.subject,r.protection with
       | .legacy ..,.hasOwnMinimum _ => r.legateeLimit
       | .legacy ..,.unknown | .legacy ..,.disputed => r.legateeLimit
       | _,_ => .bottom]) time,
   emit "2318-special-reduction-can-secure-the-heirs-own-compulsory-share" subject
    (r.heirNeed.elim "Die eigene konkret nachgewiesene Pflichtteilsposition des Erben kann eine weitergehende Kürzung erfordern."
      (fun value => s!"Auf den Fehlbetrag des eigenen Pflichtteils des Erben entfallen bis zu {value} kleinere Währungseinheiten ({r.load.account.currency}) aus dieser Belastung."))
    heirFloorSource r.specialPermission time]

namespace Examples

open CompulsoryShareBasics.Examples (anna heir probate living)
open GermanLegalLean.Examples.CompulsoryShareBurdenElectionFixtures (act legatee)

def account : Account := ⟨anna.key.estate,"Vergleichswerte desselben Teilungsbestands V11",320,"EUR"⟩
def appraise (field who : String) (amount : Rat) : Appraisal := ⟨account,field,who,amount,.yes⟩
def basis : CompulsoryShareClaimSuccession.Claim :=
  ⟨anna,heir,⟨"Pflichtteilsforderung A35","§ 2303 · Letzter Wille T37 · Ausschluss C16",heir.person,anna.beneficiary.id⟩,
    ⟨"Tod des Erblassers der Familie Alt",160,.yes⟩,.excluded ⟨anna.key,"Letzter Wille T37","Ausschluss C16",.yes⟩⟩
def load : Load := ⟨basis,account,appraise basis.identity.id anna.beneficiary.id 300000,.yes,.fromOrdinaryCompulsoryEntitlement⟩
def minimumFor (person : String) (amount : Rat) : ProtectedPosition :=
  ⟨{anna with beneficiary := living person, relation := .descendant 1 .yes},
    appraise "Eigener Pflichtteilswert" person amount,
    appraise "Für Eigenpflichtteil anderweitig gesicherter Wert" person 0⟩

private def receipt := "Clara Alt"
private def order (clause benefit : String) : Scope := ⟨
  ⟨⟨⟨probate.id,"Bezeichnete Anordnung",400,.yes⟩,"Letzter Wille T37",probate.decedent,.at 110⟩,
    clause,probate.estate,160,.yes,.yes,.unknown,.unknown⟩,benefit,"Ganze Leistung",.yes⟩
private def legacyOrder : Scope := order "Vermächtnisklausel C17" "Bezeichnetes Geldvermächtnis"
private def chargeOrder : Scope := order "Auflagenklausel C21" "Bezeichnete Stiftungsausgabe"
private def allocated : AllocatedLoad := ⟨account,basis.identity,heir.person,300000,.yes⟩
private def legacy : Subject :=
  .legacy ⟨⟨legacyOrder,.yes⟩,heir.person,⟨legacyOrder.key,heir.person,.heir,400,.yes⟩,
    .noOtherInstruction ⟨legacyOrder.key,"Geprüfte gesetzliche Zuordnung zum bezeichneten Erben",.yes⟩⟩ receipt .yes
private def burden : Subject := .charge ⟨⟨chargeOrder,.yes⟩,heir.person,heir.person,.yes⟩
private def ordinary : Review := ⟨load,legacy,allocated,appraise "Verbleibender Erbteil vor Pflichtteilslast" heir.person 800000,
  appraise legacyOrder.subject receipt 200000,[],.yes,.ordinary .yes,none,.unknown⟩
private def chargeReview : Review := {
  ordinary with
  subject := burden
  subjectValue := appraise chargeOrder.subject heir.person 200000
  protection := .unknown
  chargeBearsOnThisPersonAsHeir := .yes }
private def protectedReceiver : Review := {ordinary with protection := .hasOwnMinimum (minimumFor receipt 180000)}
private def ownMinimum : ProtectedPosition := minimumFor heir.person 620000
private def fullCompetition : Review := {protectedReceiver with ownHeirPosition := some ownMinimum}
private def openGuard (g : Guard) : Bool := !g.established && !g.established false
private def disputed (g : Guard) : Bool := g.gaps.any (·.evidence == .disputed)

private def burdenAsLegatee : Subject := .legacy
  ⟨⟨legacyOrder,.yes⟩,heir.person,⟨legacyOrder.key,heir.person,.legatee,400,.yes⟩,
    .appoints ⟨legacyOrder.key,"Genau diese Beschwer trifft die Person in der Vermächtnisnehmerstellung",.yes⟩ heir.person⟩ receipt .yes

private def lateElection : Load :=
  let legatee := {legatee with entitlement := .ordinary ⟨anna.key,"Letzter Wille T37","Ausschluss C16",.yes⟩}
  let basis : CompulsoryShareClaimSuccession.Entitlement :=
    .afterLegacyDisclaimer legatee {actualRenunciation := some (act .renunciation "Späte Ausschlagung" 330 340)}
      CompulsoryShareBasics.Examples.q
  {load with right := {load.right with basis,identity.legalOrigin := basis.origin.getD ""}}
private def withLateElection : Review := {
  ordinary with load := lateElection, allocated.right := lateElection.right.identity }
private def doneeLoad : Load := {
  load with
  right.basis := .reviewed anna.key heir.person "§ 2329 Abs. 1 · persönliche Herausgabehaftung" .yes
  right.identity.legalOrigin := "§ 2329 Abs. 1 · persönliche Herausgabehaftung"
  debtCapacity := .personalLiabilityOfDonee }
private def withSeparateLiability : Review := {
  ordinary with load := doneeLoad, allocated.right := doneeLoad.right.identity }

set_option maxHeartbeats 31000000
set_option maxRecDepth 12000

theorem precisely_allocated_load_is_proportioned_independently_for_a_legacy_and_for_a_charge :
    ordinary.proportional == some 60000 &&
    ordinary.regularReduction == some 60000 && ordinary.ordinaryPermission.established &&
    chargeReview.regularReduction == some 60000 && chargeReview.ordinaryPermission.established &&
    ({ordinary with allocated.amount := 0}.ordinaryPermission).established false &&
    disputed ({ordinary with furtherWeights := [load.balance]}.ordinaryPermission) &&
    ({ordinary with subject := burdenAsLegatee}.ordinaryPermission).established false &&
    openGuard ({chargeReview with chargeBearsOnThisPersonAsHeir := .unknown}.ordinaryPermission) &&
    ({ordinary with subjectValue.account.currency := "CHF"}.ordinaryPermission).established false &&
    openGuard ({ordinary with allocated.applicableInternalAllocationFullyDetermined := .unknown}.ordinaryPermission) := by decide

theorem minimum_for_the_legatee_limits_the_calculated_reduction :
    protectedReceiver.proportional == some 60000 &&
    protectedReceiver.maximumAfterRecipientFloor == 20000 &&
    protectedReceiver.regularReduction == some 20000 &&
    ({protectedReceiver with protection := .hasOwnMinimum (minimumFor receipt 200000)}.ordinaryPermission).established false &&
    openGuard ({ordinary with protection := .unknown}.ordinaryPermission) := by decide

theorem the_heirs_own_minimum_is_a_separate_substantial_ground_and_competing_minima_are_open :
    ({ordinary with ownHeirPosition := some ownMinimum}.heirNeed) == some 120000 &&
    ({ordinary with ownHeirPosition := some ownMinimum}.specialPermission).established &&
    ({chargeReview with ownHeirPosition := some ownMinimum}.specialPermission).established &&
    fullCompetition.protectedNeedsCollide && openGuard fullCompetition.specialPermission &&
    ({ordinary with ownHeirPosition := some (minimumFor receipt 620000)}.specialPermission).established false := by decide

theorem only_a_new_deficit_due_to_the_particular_internally_borne_load_enters_the_special_reduction :
    ({ordinary with ownHeirPosition := some (minimumFor heir.person 810000),allocated.amount := 0}.heirNeed) == some 0 &&
    ({ordinary with ownHeirPosition := some (minimumFor heir.person 810000),allocated.amount := 0}.specialPermission).established false &&
    ({ordinary with ownHeirPosition := some (minimumFor heir.person 810000),allocated.amount := 50000}.heirNeed) == some 50000 := by decide

theorem a_claim_based_on_a_later_disclaimer_is_a_distinct_question_from_a_load_at_the_earlier_assessment :
    lateElection.right.arises.established && (lateElection.bound legacySource).established false &&
    withLateElection.ordinaryPermission.established false := by decide

theorem a_personal_donee_claim_needs_a_distinct_heir_liability_before_entering_the_load :
    doneeLoad.right.arises.established && (doneeLoad.bound legacySource).established false &&
    withSeparateLiability.ordinaryPermission.established false &&
    openGuard ({doneeLoad with debtCapacity := .fromOrdinaryCompulsoryEntitlement}.bound legacySource) := by decide

private def row (id description : String) (outcomes : List (Branch String)) : PackageCase :=
  ⟨"CPTB-" ++ id,description,outcomes,some probate.asOf,[],
    ["Verglichen werden rechtlich abgegrenzte Vermögenspositionen für dieselbe bewiesene Pflichtteilsforderung. Eine Kürzungsbefugnis wird getrennt von ihrer Ausübung geprüft."]⟩

def cases : List PackageCase := [
  row "PROPORTIONAL-LEGACY" "Beate trägt 300000 Cent Pflichtteilslast. 800000 Cent verbleibender Erbteil und 200000 Cent Vermächtnis ergeben 60000 Cent Kürzung des Vermächtnisses."
    ordinary.findings,
  row "PROPORTIONAL-CHARGE" "Die belegte testamentarische Auflage von 200000 Cent steht im selben Wertverhältnis. Sie wird nicht als Leistungsanspruch einer bedachten Person behandelt."
    chargeReview.findings,
  row "NO-INTERNAL-LOAD" "Die geprüfte Zuordnung ergibt, dass der fragliche Erbe diese Pflichtteilslast im Innenverhältnis nicht zu tragen hat."
    ({ordinary with allocated.amount := 0}.findings),
  row "INTERNAL-LOAD-OPEN" "Die schuldrechtliche Pflichtteilsforderung ist belegt, die interne Zuordnung der Last aufgrund besonderer Regeln nicht rechtlich geklärt."
    ({ordinary with allocated.applicableInternalAllocationFullyDetermined := .unknown}.findings),
  row "LATER-DISCLAIMER-NOT-YET-MATERIAL-AT-ASSESSMENT" "Die rechtlich wirksame Ausschlagung des Wahlvermächtnisses erfolgte erst nach dem gewählten Bewertungsstichtag für die Pflichtteilslast."
    withLateElection.findings,
  row "PERSONAL-LIABILITY-AS-DONEE-DOES-NOT-COUNT-HERE" "Beate ist Miterbin. Dennoch richtet sich der konkret beigebrachte Anspruch gegen sie ausschließlich als Beschenkte."
    withSeparateLiability.findings,
  row "CLAIM-DOES-NOT-COUNT-AS-A-WEIGHT" "Dieselbe konkrete Pflichtteilsforderung wurde zugleich als angeblich zusätzliche Wertposition in das Verteilungsregister übernommen."
    ({ordinary with furtherWeights := [load.balance]}.findings),
  row "PERSON-IS-OTHERWISE-HEIR-BUT-BURDENED-ONLY-AS-LEGATEE" "Die Person ist grundsätzlich Erbin, aber für genau diese weitere Zuwendung im geprüften Ausschnitt ausdrücklich nur als Vermächtnisnehmerin beschwert."
    ({ordinary with subject := burdenAsLegatee}.findings),
  row "LEGATEE-HAS-OWN-MINIMUM" "Clara ist selbst pflichtteilsberechtigt. Von einem Vermächtniswert von 200000 Cent müssen ihr 180000 Cent verbleiben."
    protectedReceiver.findings,
  row "LEGATEE-PROTECTED-IN-FULL" "Claras ganzer Vermächtniswert in Höhe von 200000 Cent dient der Deckung ihres eigenen Pflichtteils."
    ({protectedReceiver with protection := .hasOwnMinimum (minimumFor receipt 200000)}.findings),
  row "OWN-MINIMUM-BEYOND-ORDINARY-TARGET" "Der eigene Pflichtteil der Erbin beträgt 620000 Cent. Gegenüber 500000 Cent nach der Last verbleiben 120000 Cent Fehlbetrag."
    ({ordinary with ownHeirPosition := some ownMinimum}.findings),
  row "OWN-MINIMUM-IN-CHARGE-CASE" "Die Erbin stützt die erforderliche weiterreichende Kürzung auf ihren eigenen Pflichtteil, diesmal für eine wirksame Auflage."
    ({chargeReview with ownHeirPosition := some ownMinimum}.findings),
  row "DEFICIT-PREEXISTS-THIS-LOAD" "Der eigene Pflichtteil der Erbin übersteigt ihren aufgenommenen Bestand bereits vor der konkreten Last. Auf sie entfällt in diesem Fall kein Teil dieser Pflichtteilslast."
    ({ordinary with ownHeirPosition := some (minimumFor heir.person 810000),allocated.amount := 0}.findings),
  row "BOTH-MINIMA-DO-NOT-FIT" "Die Deckung des eigenen Pflichtteils der Erbin verlangt 120000 Cent, die Deckung des eigenen Pflichtteils der Bedachten erlaubt höchstens 20000 Cent. Ihre gleichzeitige Wahrung ist in diesem Betrag nicht möglich."
    fullCompetition.findings]

end Examples

def package : Package := ⟨"compulsory-share-testamentary-burden","Pflichtteilslast bei Vermächtnis und Auflage nach § 2318 BGB",Examples.cases⟩

end GermanLegalLean.BGB.CompulsoryShareTestamentaryBurden
