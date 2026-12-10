import GermanLegalLean.Statutes.BGB.CompulsoryShareTestamentaryBurden
import GermanLegalLean.Statutes.BGB.CompulsoryShareElections

namespace GermanLegalLean.BGB.CompulsoryShareSecondaryBurden

open Std.Internal (Rat)
open CompulsoryShareBasics (ClaimKey fact gap emit positiveDifference)
open CompulsoryShareElections (HeirElection Legatee ElectionFile)
open CompulsoryShareTestamentaryBurden (Load Appraisal AllocatedLoad legacyDisclaimerBy)
open PerformanceBreach (Occurrence)

abbrev source := "bgb.2322.1.beneficiary-of-disclaimed-inheritance-or-legacy-may-reduce-its-specific-secondary-burden"

inductive PrimaryKey where
  | inheritance (origin : ClaimKey) (instrument appointment affectedExtent callingGround : String)
  | legacy (subject : TestamentaryLegacyElection.ElectionKey)
  deriving BEq, Repr

inductive Primary where
  | inheritance (choice : HeirElection)
  | legacy (elector : Legatee) (choice : ElectionFile)

def Primary.key : Primary → PrimaryKey
  | .inheritance h => .inheritance h.claimant.key h.appointment.instrument h.appointment.heirClause
      h.appointment.affectedExtent h.appointment.callingGround
  | .legacy l _ => .legacy l.grant.key

def Primary.claim : Primary → ClaimKey
  | .inheritance h => h.claimant.key
  | .legacy l _ => l.claimant.key

def Primary.asOf : Primary → Tick
  | .inheritance h => h.claimant.estate.asOf
  | .legacy l _ => l.claimant.estate.asOf

def Primary.disclaimedBy (p : Primary) (t : Tick) : Guard := match p with
  | .inheritance h => .all [h.disclaimed,
      match h.hearing.events.find? (·.id == h.disclaimerEvent) with
      | some event => .check "Konkrete rechtlich zugeordnete Erbausschlagung liegt bis zur nachgewiesenen Erwerbsbestätigung vor"
         (event.time ≤ t)
      | none => gap source "Die ermittelte Erbausschlagung hat einen dem Erwerb zugeordneten Zeitpunkt"]
  | .legacy l f => legacyDisclaimerBy f l t source

def Primary.provedDisclaimer (p : Primary) : Option (String × Tick) :=
  match p with
  | .inheritance h =>
    if h.disclaimed.established then (h.hearing.events.find? (·.id == h.disclaimerEvent)).map (fun a => (a.id,a.time)) else none
  | .legacy l f => do
    if !(f.actualDisclaimer l).established then none else
      let act ← f.actualRenunciation
      let received ← act.declaration.received.time
      pure (act.declaration.id,received)

structure BecameBeneficiary where
  primary : PrimaryKey
  receiver : String
  confirmedBy : Occurrence
  acquisition : String
  actuallyGainedThroughThisDisclaimer : Evidence := .unknown

def BecameBeneficiary.applies (b : BecameBeneficiary) (p : Primary) (l : Load) : Guard := .all [
  .check "Der als begünstigt bezeichnete Erwerb betrifft genau den Ausschlagungsumfang derselben Person und desselben Erbfalls"
    (p.claim == l.right.claimant.key && p.asOf == l.right.claimant.estate.asOf && b.primary == p.key &&
      !b.receiver.isEmpty && b.receiver != l.right.identity.originalCreditor && !b.acquisition.isEmpty && !b.confirmedBy.name.isEmpty),
  p.disclaimedBy b.confirmedBy.atTime,
  b.confirmedBy.observed l.account.measuredAt "Der durch die Rechtsfolge begünstigte Erwerb ist bis zur konkreten Bewertung festgestellt" [source],
  (if b.confirmedBy.established != .yes then .top
   else if b.confirmedBy.name == l.right.opening.name && b.confirmedBy.atTime != l.right.opening.atTime &&
       l.right.opening.established == .yes then
     fact source "Erbfall und konkret bestätigter Erwerb teilen eine Ereigniskennung für verschiedene Zeitpunkte" .disputed
   else if p.provedDisclaimer.any (fun (name,time) => name == b.confirmedBy.name && time != b.confirmedBy.atTime) then
     fact source "Wirksame Ausschlagung und konkret bestätigter Erwerb teilen eine Ereigniskennung für verschiedene Zeitpunkte" .disputed
   else .top),
  fact source "Der konkrete Vermögensvorteil im bezeichneten Umfang folgt gerade aus dem Wegfall dieser ursprünglichen Position"
    b.actuallyGainedThroughThisDisclaimer]

structure Chain where
  formerPrimary : PrimaryKey
  original : CompulsoryShareTestamentaryBurden.Subject
  current : CompulsoryShareTestamentaryBurden.Subject
  sameSecondaryBurdenCarriedWithTheDisclaimedPosition : Evidence := .unknown

def identifiesLegalSecondary (x : CompulsoryShareTestamentaryBurden.Subject) : Guard := match x with
  | .legacy l recipient gives => .all [l.burdened,
      .check "Der zum ursprünglichen Vermächtnis Bedachte ist bezeichnet" (!recipient.isEmpty && recipient != l.holder),
      fact source "Dieses Vermächtnis belastete im geprüften Ausschnitt die ursprünglich berufene Person" gives]
  | .charge d => d.guard [source]

def Chain.primaryRole (c : Chain) (p : Primary) : Guard :=
  match c.original,p with
  | .legacy l ..,.inheritance _ => l.role .heir [source]
  | .legacy l ..,.legacy .. => l.role .legatee [source]
  | .charge _,_ =>
    fact source "Die konkrete Auflage bindet die betroffene Person in ihrer Stellung aus der ausgeschlagenen Position"
      c.sameSecondaryBurdenCarriedWithTheDisclaimedPosition

def Chain.continuity (c : Chain) : Guard :=
  let sameScope := c.original.scope.key == c.current.scope.key && c.original.scope.asOf ≤ c.current.scope.asOf
  if !sameScope then .bottom else
    match c.original,c.current with
    | .legacy _ early _ ,.legacy _ later _ =>
      .check "Das übernommene Untervermächtnis betrifft denselben weiterhin Bedachten" (early == later)
    | .charge old,.charge current =>
      if old.firstBearer == current.firstBearer then .top
      else fact source "Für dieselbe Auflage werden unterschiedliche Personen als ursprünglich mit der Auflage beschwert angegeben" .disputed
    | _,_ => .bottom

def Chain.carries (c : Chain) (p : Primary) (l : Load) (b : BecameBeneficiary) : Guard := .all [
  identifiesLegalSecondary c.original,c.current.bound l,c.continuity,c.primaryRole p,
  .check "Die Ausschlagung trifft den mit dieser Verfügung ursprünglich beschwerten Berechtigten. Der Begünstigte trägt nun diese konkrete Beschwer"
    (c.formerPrimary == p.key && c.original.bearer == l.right.identity.originalCreditor && c.current.bearer == b.receiver),
  fact source "Die bezeichnete weitere Anordnung belastete gerade die ausgeschlagene Position, und dieselbe Beschwer wirkt nun beim konkreten Begünstigten"
    c.sameSecondaryBurdenCarriedWithTheDisclaimedPosition]

structure Review where
  load : Load
  resigned : Primary
  beneficiary : BecameBeneficiary
  secondary : Chain
  actualInternalLoad : AllocatedLoad
  valueAfterFullyPerformingThisSecondaryBurden : Appraisal
  secondaryFullValue : Appraisal
  noControllingAlternativeAllocation : Evidence := .unknown

def Review.bound (r : Review) : Guard := .all [r.load.bound source,
  r.beneficiary.applies r.resigned r.load,r.secondary.carries r.resigned r.load r.beneficiary,
  r.actualInternalLoad.bound r.load r.beneficiary.receiver source,
  r.valueAfterFullyPerformingThisSecondaryBurden.bound r.load.account
    (r.beneficiary.acquisition ++ " nach voller Erfüllung dieser sekundären Beschwer") r.beneficiary.receiver source,
  r.secondaryFullValue.bound r.load.account r.secondary.current.scope.subject r.secondary.current.valueHolder source,
  fact source "Eine abweichende wirksame testamentarische Anordnung erfasst die konkrete nachfolgende Kürzungsbefugnis nicht"
    r.noControllingAlternativeAllocation]

def Review.limit (r : Review) : Option Rat :=
  if r.bound.established then
    let deficit := positiveDifference r.actualInternalLoad.amount r.valueAfterFullyPerformingThisSecondaryBurden.value
    some (if deficit ≤ r.secondaryFullValue.value then deficit else r.secondaryFullValue.value)
  else none

def Review.mayReduce (r : Review) : Guard := .all [r.bound,
  r.limit.elim (gap source "Die zur Deckung der tatsächlich zugeordneten Pflichtteilslast erforderliche Kürzung ist beziffert")
    (fun v => .check "Der konkret verfügbare und zur Deckung erforderliche Kürzungsbetrag ist positiv" (0 < v))]

def Review.findings (r : Review) : List (Branch String) :=
  let subject := r.beneficiary.receiver ++ " · " ++ r.beneficiary.acquisition ++ " · " ++ r.secondary.current.scope.subject
  [emit "2322-acquisition-after-disclaimer-can-reduce-the-precise-secondary-burden" subject
    (r.limit.elim "Der konkret Begünstigte kann die mitübernommene sekundäre Beschwer soweit kürzen, wie es zur Deckung seiner Pflichtteilslast erforderlich ist."
      (fun n => s!"Zur Deckung der zugeordneten Pflichtteilslast können bis zu {n} kleinere Währungseinheiten ({r.load.account.currency}) dieser sekundären Beschwer gekürzt werden."))
    source r.mayReduce (some r.load.account.measuredAt)]

namespace Examples

open CompulsoryShareBasics.Examples (anna probate heir)
open CompulsoryShareTestamentaryBurden.Examples (appraise load basis account)
open GermanLegalLean.Examples.CompulsoryShareBurdenElectionFixtures (act legatee)
open TestamentaryLegacyAllocation (Scope)

private def person := anna.beneficiary.id
private def coheir := heir.person
private def inheritedTerms : CompulsoryShareElections.BurdenedAppointment :=
  ⟨anna.key,"Letzter Wille T37","Erbeinsetzung der Tochter","Berufung nach T37",
    "Genau dieser hinterlassene Erbteil","Weitere Beschwer D9",.legacyCharge,.yes⟩
private def knowledge : CompulsoryShareElections.BurdenKnowledge :=
  ⟨anna.key,inheritedTerms.callingGround,inheritedTerms.instrument,inheritedTerms.burdenClause,
    inheritedTerms.affectedExtent,⟨"Kenntnis der weiteren Beschwer",210,.yes⟩,.yes⟩
private def inheritanceContext : InheritanceAcceptance.Context :=
  ⟨probate.id,"Geprüfte beschwerte Erbeinsetzung",probate.decedent,probate.estate,person,160,400,.yes,.yes⟩
private def ground : InheritanceAcceptance.Ground := {
  id := inheritedTerms.callingGround
  kind := .testament
  directlyCalled := .yes
  knewDevolution := .at 170
  knewBasis := .at 175
  courtNotificationOfThisDisposition := .at 180
  decedentLastDomicileOnlyAbroad := .no
  heirAbroadAtStart := .no
  stayAssessedAt := some 210
  deadline := {
    appliesFrom := some 210
    period := some .sixWeeks
    firstAfterRegularEnd := some 300
    regularBoundaryEstablished := .yes
    forceMajeureProtection := .no
    incapacityProtection := .no } }
private def disclaimer : InheritanceAcceptance.ActionEvent := {
  id := "Unbedingte Ausschlagung der beschwerten Berufung R20"
  estate := probate.estate
  heir := person
  kind := .disclaim
  declaredAt := 260
  time := 270
  scope := .specified [ground.id]
  happened := .yes
  actor := .heir
  actorAuthorized := .yes
  conditioned := .no
  fixedToTime := .no
  toProbateCourt := .yes
  form := .probateRecord
  courtRecordUnderBeurkG := .yes }
private def inheritanceChoice : HeirElection :=
  ⟨anna,inheritedTerms,⟨inheritanceContext,[ground],.yes,.no,[disclaimer],.yes⟩,knowledge,disclaimer.id⟩
private def fromInheritance : Primary := .inheritance inheritanceChoice
private def fromLegacy : Primary := .legacy legatee {actualRenunciation := some (act .renunciation)}
private def secondaryScope : Scope :=
  ⟨{legatee.grant.legacy.scope.gift with clause := "Weitere Beschwer D9"},"Besondere Belastung aus der Verfügung","Ungeteilter Belastungsumfang",.yes⟩

private def furtherLegacy (who : String) (role : TestamentaryLegacyAllocation.Burden.Role) :
    CompulsoryShareTestamentaryBurden.Subject :=
  .legacy ⟨⟨secondaryScope,.yes⟩,who,⟨secondaryScope.key,who,role,400,.yes⟩,
    .appoints ⟨secondaryScope.key,"Genau diese weitere Beschwer unter der eingetretenen Berufung",.yes⟩ who⟩ "Nils Alt" .yes
private def furtherCharge (who : String) : CompulsoryShareTestamentaryBurden.Subject :=
  .charge ⟨⟨secondaryScope,.yes⟩,person,who,.yes⟩

def legacyReview : Review :=
  ⟨load,fromLegacy,⟨fromLegacy.key,coheir,⟨"Bestätigter Erwerb nach Vermächtnisausschlagung W9",280,.yes⟩,
    "Erwerb des weggefallenen Geldanteils",.yes⟩,
    ⟨fromLegacy.key,furtherCharge person,furtherCharge coheir,.yes⟩,
    ⟨account,basis.identity,coheir,240000,.yes⟩,
    appraise "Erwerb des weggefallenen Geldanteils nach voller Erfüllung dieser sekundären Beschwer" coheir 100000,
    appraise secondaryScope.subject coheir 200000,.yes⟩
private def probateBasis : CompulsoryShareClaimSuccession.Entitlement := .afterHeirDisclaimer inheritanceChoice
private def probateLoad : Load := {
  load with
  right.basis := probateBasis
  right.identity.legalOrigin := probateBasis.origin.getD "" }
private def inheriting : Review := {
  legacyReview with
  load := probateLoad
  resigned := fromInheritance
  beneficiary := ⟨fromInheritance.key,coheir,⟨"Bestätigter Erwerb nach Erbausschlagung R20",290,.yes⟩,
    "Erwerb des frei gewordenen Erbteils",.yes⟩
  secondary := ⟨fromInheritance.key,furtherLegacy person .heir,furtherLegacy coheir .heir,.yes⟩
  actualInternalLoad.right := probateLoad.right.identity
  valueAfterFullyPerformingThisSecondaryBurden :=
    appraise "Erwerb des frei gewordenen Erbteils nach voller Erfüllung dieser sekundären Beschwer" coheir 100000
  secondaryFullValue := appraise secondaryScope.subject "Nils Alt" 200000 }
private def inheritedCharge : Review := {
  inheriting with
  secondary := ⟨fromInheritance.key,furtherCharge person,furtherCharge coheir,.yes⟩
  secondaryFullValue := appraise secondaryScope.subject coheir 200000 }
private def carriedLegacy : Review := {
  legacyReview with
  secondary := ⟨fromLegacy.key,furtherLegacy person .legatee,furtherLegacy coheir .heir,.yes⟩
  secondaryFullValue := appraise secondaryScope.subject "Nils Alt" 200000 }

private def openGuard (g : Guard) : Bool := !g.established && !g.established false
private def disputed (g : Guard) : Bool := g.gaps.any (·.evidence == .disputed)
private def conflictingAuthority : Review := {
  legacyReview with secondary.current := .charge ⟨⟨secondaryScope,.yes⟩,"Anderer Erstbeschwerter",coheir,.yes⟩ }

set_option maxHeartbeats 53000000
set_option maxRecDepth 17000

theorem renouncing_the_burdened_inheritance_or_legacy_supports_the_needed_reduction_of_its_own_burden :
    legacyReview.mayReduce.established && legacyReview.limit == some 140000 &&
    inheriting.mayReduce.established && inheriting.limit == some 140000 &&
    inheritedCharge.limit == some 140000 && carriedLegacy.limit == some 140000 &&
    ({legacyReview with secondaryFullValue.value := 70000}.limit) == some 70000 &&
    ({legacyReview with valueAfterFullyPerformingThisSecondaryBurden.value := 240000}.mayReduce).established false := by decide

theorem another_disclaimer_or_an_unproved_connection_cannot_carry_that_reduction :
    ({legacyReview with secondary.formerPrimary := fromInheritance.key}.mayReduce).established false &&
    ({legacyReview with beneficiary.receiver := person}.mayReduce).established false &&
    openGuard ({legacyReview with secondary.sameSecondaryBurdenCarriedWithTheDisclaimedPosition := .unknown}.mayReduce) &&
    ({inheriting with beneficiary.confirmedBy.atTime := 250}.mayReduce).established false &&
    disputed ({inheriting with beneficiary.confirmedBy.name := disclaimer.id}.mayReduce) &&
    disputed ({legacyReview with beneficiary.confirmedBy.name := (act .renunciation).declaration.id}.mayReduce) &&
    disputed conflictingAuthority.mayReduce &&
    ({carriedLegacy with secondary.original := furtherLegacy person .heir}.mayReduce).established false := by decide

private def row (id description : String) (outcomes : List (Branch String)) : PackageCase :=
  ⟨"CPSE-" ++ id,description,outcomes,some 400,[],
    ["Die Auswertung trennt die ausgeschlagene Position und den davon getragenen Ausschnitt der weiteren Beschwer."]⟩

def cases : List PackageCase := [
  row "DISCLAMATION-OF-LEGACY-CARRYING-CHARGE" "Anna schlägt das zugeordnete Vermächtnis aus. Beate erlangt dadurch den Vermögensanteil mit der konkreten Auflage. Nach der vollen Auflage verblieben 100000 Cent gegenüber 240000 Cent zugeordneter Pflichtteilslast."
    legacyReview.findings,
  row "DISCLAMATION-OF-INHERITANCE-CARRYING-LEGACY" "Die rechtlich und zeitlich wirksame Erbausschlagung Annas führt zum konkret erfassten Erwerb Beates. Das genau mit diesem ausgeschlagenen Erbteil verbundene Untervermächtnis belastet jetzt Beate."
    inheriting.findings,
  row "DISCLAMATION-OF-INHERITANCE-CARRYING-CHARGE" "Der ausgeschlagene Erbteil ist mit der konkret nachweisbar auf den Begünstigten übergegangenen Auflage verbunden."
    inheritedCharge.findings,
  row "DISCLAMATION-OF-LEGACY-CARRYING-LEGACY" "Das ausgeschlagene Vermächtnis trägt im selben rechtlichen Ausschnitt ein Untervermächtnis, das dem Begünstigten zugeordnet wurde."
    carriedLegacy.findings,
  row "LIMITED-BY-THE-SECONDARY-BURDEN-ITSELF" "Der notwendige Deckungsbetrag übersteigt den Wert der allein hier betrachteten sekundären Auflage von 70000 Cent."
    ({legacyReview with secondaryFullValue.value := 70000}.findings),
  row "NO-COVERAGE-DEFICIT" "Der nach voller Erfüllung der Auflage vorhandene Wert deckt die ganze konkret zugeordnete Pflichtteilslast."
    ({legacyReview with valueAfterFullyPerformingThisSecondaryBurden.value := 240000}.findings),
  row "OTHER-UNCHANGED-LEGAL-POSITION" "Die Zugehörigkeit der weiteren Beschwer wird für einen anderen Ausschnitt der Erbfolge behauptet als für den tatsächlich ausgeschlagenen."
    ({legacyReview with secondary.formerPrimary := fromInheritance.key}.findings),
  row "CARRYING-THE-BURDEN-OPEN" "Der konkrete Erwerb ist belegt. Die Zuordnung der weiteren Beschwer zur ausgeschlagenen Position ist offen."
    ({legacyReview with secondary.sameSecondaryBurdenCarriedWithTheDisclaimedPosition := .unknown}.findings),
  row "ASSESSMENT-BEFORE-WITHDRAWAL" "Als Bestätigung der konkret erworbenen Position ist ein Ereignis angegeben, das vor der wirksamen Ausschlagung lag."
    ({inheriting with beneficiary.confirmedBy.atTime := 250}.findings),
  row "TWO-CONFLICTING-INITIAL-BEARERS" "Dieselbe Auflage hat in den beiden vorgelegten Rechtsakten verschiedene zuerst beschwerte Personen."
    conflictingAuthority.findings,
  row "SEPARATE-ACTS-SHARE-EVENT-IDENTITY" "Wirksame Ausschlagung und spätere Bestätigung des Erwerbs sollen bei unterschiedlichen festgestellten Zeitpunkten dieselbe Kennung tragen."
    ({inheriting with beneficiary.confirmedBy.name := disclaimer.id}.findings),
  row "ORIGINAL-PERSON-BURDENED-IN-A-DIFFERENT-CAPACITY" "Die ursprüngliche Person ist für das Untervermächtnis nur als Erbin, nicht in der Stellung aus gerade diesem ausgeschlagenen Vermächtnis beschwert."
    ({carriedLegacy with secondary.original := furtherLegacy person .heir}.findings)]

end Examples

def package : Package := ⟨"compulsory-share-secondary-burden",
  "Kürzungsbefugnis bei übernommener sekundärer Beschwer nach § 2322 BGB",Examples.cases⟩

end GermanLegalLean.BGB.CompulsoryShareSecondaryBurden
