import GermanLegalLean.Statutes.BGB.GiftAgreementAndForm

namespace GermanLegalLean.BGB.GiftNeedsAndLiability

open AvoidanceGrounds (Moment Observation)
open GiftAgreementAndForm (Review GiftRef)

abbrev needSource := "bgb.519.1.1.performance-refusal-for-protected-maintenance"
abbrev rankSource := "bgb.519.2.1.prior-arisen-competing-gift-claim"
abbrev deathSource := "bgb.520.1.extinction-of-recurring-support-on-donors-death"
abbrev exceptionSource := "bgb.520.1.different-content-of-the-promise"
abbrev faultSource := "bgb.521.1.intent-and-gross-negligence-only"
abbrev interestSource := "bgb.522.1.no-default-interest-from-donor"

private def premise (source label : String) (value : Evidence) : Guard := .fact label value [source]
private def gap (source label : String) : Guard := premise source label .unknown
private def tick (o : Observation) : Option Tick := o.when?.bind Moment.tick?

private def precedes (first second : Observation) (source label : String) (allowEqual := false) : Guard :=
  match first, second with
  | .occurred a, .occurred b => .check label (a.noLaterThan b && (allowEqual || !b.noLaterThan a))
  | .disputed, _ | _, .disputed => premise source label .disputed
  | .absent, _ | _, .absent => premise source label .no
  | _, _ => gap source label

structure Claim where
  review : Review
  obligation : String
  arose : Observation
  legallyArisenGratuitousObligation : Evidence := .unknown
  deriving Repr

def Claim.scope (claim : Claim) (source : String) : Guard := .all [claim.review.scope [source],
  .check "Die untersuchte Verpflichtung aus dem Schenkungsversprechen ist bezeichnet" !claim.obligation.isEmpty,
  claim.arose.seen claim.review.asOf "Die Verpflichtung ist rechtlich bereits entstanden" [source],
  premise source "Eine konkrete Verpflichtung aus dem schenkweisen Versprechen ist rechtlich entstanden"
    claim.legallyArisenGratuitousObligation]

structure NeedExtent where
  ref : GiftRef
  obligation : String
  portion : String
  assessed : Observation
  otherObligationsConsidered : Evidence := .unknown
  cannotPerformThisExtentWithoutEndangerment : Evidence := .unknown
  endangersAppropriateOwnMaintenance : Evidence := .unknown
  endangersPerformanceOfStatutoryMaintenanceDuty : Evidence := .unknown
  deriving Repr

def NeedExtent.defence (n : NeedExtent) (c : Claim) : Guard :=
  if n.ref != c.review.ref || n.obligation != c.obligation then gap needSource "Notbedarfsprüfung für denselben Anspruch und Schenker"
  else .all [c.scope needSource, .check "Die verlangte Leistung ist im geprüften Umfang bezeichnet" !n.portion.isEmpty,
    n.assessed.seen c.review.asOf "Beurteilter Notbedarf für den konkret verlangten Leistungsumfang" [needSource],
    precedes c.arose n.assessed needSource "Die Beurteilung betrifft den bereits entstandenen Anspruch" true,
    premise needSource "Die für den konkreten Leistungsumfang sonst bestehenden Verpflichtungen sind berücksichtigt"
      n.otherObligationsConsidered,
    premise needSource "Der Schenker kann im beurteilten Umfang nur unter Gefährdung des geschützten Unterhalts leisten"
      n.cannotPerformThisExtentWithoutEndangerment,
    .any [premise needSource "Die Leistung gefährdet den angemessenen Unterhalt des Schenkers" n.endangersAppropriateOwnMaintenance,
      premise needSource "Die Leistung gefährdet die Erfüllung einer kraft Gesetzes geschuldeten Unterhaltspflicht"
        n.endangersPerformanceOfStatutoryMaintenanceDuty]]

structure ProtectedBudget where
  remainingAfterOtherObligationsCent : Nat
  appropriateOwnMaintenanceCent : Nat
  statutoryMaintenanceCent : Nat
  deriving Repr

def ProtectedBudget.payableWithoutDanger (b : ProtectedBudget) : Nat :=
  b.remainingAfterOtherObligationsCent - (b.appropriateOwnMaintenanceCent + b.statutoryMaintenanceCent)

def ProtectedBudget.refusable (b : ProtectedBudget) (asked : Nat) : Nat := asked - b.payableWithoutDanger

/-- Die Beträge bezeichnen das vereinbarte Segment derselben Geldforderung.
    Die erforderlichen Mittel und der geschützte Unterhalt sind beurteilte Eingaben. -/
structure MoneyNeed where
  ref : GiftRef
  obligation : String
  assessed : Observation
  askedCent : Nat
  budget : ProtectedBudget
  exactPaymentDueAndBudgetAmountsDetermined : Evidence := .unknown
  noOtherResourceOrReserveNeedsAccounting : Evidence := .unknown
  deriving Repr

def MoneyNeed.qualifies (n : MoneyNeed) (c : Claim) : Guard :=
  if n.ref != c.review.ref || n.obligation != c.obligation then gap needSource "Kein zugeordnetes Geld- und Unterhaltsbudget dieser Forderung"
  else .all [c.scope needSource,
    n.assessed.seen c.review.asOf "Tatsächlich bestimmter Prüfzeitpunkt für Forderung und Mittel" [needSource],
    precedes c.arose n.assessed needSource "Die Berechnung betrifft den schon entstandenen Anspruch" true,
    .check "Eine positive in ganzen Cent bezifferte Leistung wird verlangt" (0 < n.askedCent),
    premise needSource "Die fällige Forderung und die rechtlich geschützten Beträge sind zum selben Prüfzeitpunkt vollständig beziffert"
      n.exactPaymentDueAndBudgetAmountsDetermined,
    premise needSource "Verfügbare Mittel nach sonstigen Verpflichtungen und alle noch zu reservierenden Beträge sind vollständig und ohne Doppelzählung festgestellt"
      n.noOtherResourceOrReserveNeedsAccounting]

def MoneyNeed.defence (n : MoneyNeed) (c : Claim) : Guard := .all [n.qualifies c,
  .check "Der verlangte Geldbetrag übersteigt den Betrag, der ohne Gefährdung geleistet werden kann" (n.budget.payableWithoutDanger < n.askedCent)]

/-- Für geschlossene Centbudgets ist der geschützte Teil unabhängig vom Forderungsbetrag bestimmt. -/
theorem wholeMoneyDemandSplitsAtTheProtectedBudget (b : ProtectedBudget) (asked : Nat) :
    min asked b.payableWithoutDanger + b.refusable asked = asked ∧
    (0 < b.refusable asked ↔ b.payableWithoutDanger < asked) := by
  unfold ProtectedBudget.refusable
  constructor
  · by_cases affordable : asked ≤ b.payableWithoutDanger
    · simp [Nat.min_eq_left affordable, Nat.sub_eq_zero_of_le affordable]
    · have h : b.payableWithoutDanger ≤ asked := by omega
      rw [Nat.min_eq_right h, Nat.add_comm, Nat.sub_add_cancel h]
  · omega

theorem moneyDefenceExactlyMatchesPositiveRefusablePart (n : MoneyNeed) (c : Claim) :
    (n.defence c).established = true ↔ (n.qualifies c).Holds true ∧ 0 < n.budget.refusable n.askedCent := by
  rw [Guard.established_iff, (wholeMoneyDemandSplitsAtTheProtectedBudget n.budget n.askedCent).2]
  by_cases insufficient : n.budget.payableWithoutDanger < n.askedCent <;>
    simp [MoneyNeed.defence, Guard.all, Guard.Holds, Guard.check, insufficient]

structure Competition where
  older : Claim
  younger : Claim
  actuallyConcurrentUnsatisfiedClaims : Evidence := .unknown
  deriving Repr

def Competition.preferred (p : Competition) : Guard := .all [p.older.scope rankSource,p.younger.scope rankSource,
  .check "Ansprüche zweier verschiedener Beschenkter gegen denselben Schenker werden am selben Zeitpunkt geprüft"
    (p.older.review.ref.donor == p.younger.review.ref.donor && p.older.review.ref.donee != p.younger.review.ref.donee &&
      p.older.obligation != p.younger.obligation && p.older.review.asOf.noLaterThan p.younger.review.asOf &&
      p.younger.review.asOf.noLaterThan p.older.review.asOf),
  premise rankSource "Die unbefriedigten Ansprüche treffen in einer für ihre Erfüllung erheblichen Konkurrenz zusammen"
    p.actuallyConcurrentUnsatisfiedClaims,
  precedes p.older.arose p.younger.arose rankSource "Der bevorrechtigte konkrete Anspruch ist vor dem konkurrierenden Anspruch entstanden"]

private theorem strictPrecedenceAsymmetric (first second : Observation) (forward backward : String) :
    (precedes first second rankSource forward).Holds true →
    ¬ (precedes second first rankSource backward).Holds true := by
  cases first <;> cases second <;> simp [precedes, premise, gap, Guard.Holds, Guard.check, Guard.fact]
  case occurred.occurred a b =>
    cases a.noLaterThan b <;> cases b.noLaterThan a <;> simp

theorem oppositePrioritiesCannotBeEstablished (first second : Claim) (compete : Evidence) :
    (Competition.mk first second compete).preferred.established = true →
    ¬ (Competition.mk second first compete).preferred.established = true := by
  simp only [Guard.established_iff, Competition.preferred, Guard.all, Guard.Holds, if_true]
  intro forward backward
  exact strictPrecedenceAsymmetric _ _ _ _ forward.2.2.2.2 backward.2.2.2.2

inductive SupportObject where
  | continuingCommitment | singleAccruedDemand | unknown
  deriving Repr

structure RecurringSupport where
  claim : Claim
  isSupportInRecurringBenefits : Evidence := .unknown
  deceased : String
  death : Observation
  otherTermsRequireContinuationAfterDeath : Evidence := .unknown
  examined : SupportObject := .unknown
  deriving Repr

def RecurringSupport.deathInScope (s : RecurringSupport) : Guard := .all [s.claim.scope deathSource,
  match s.examined with
  | .continuingCommitment => .top
  | .singleAccruedDemand => gap deathSource "Das Schicksal einer bereits entstandenen Einzelforderung ist gesondert zu beurteilen"
  | .unknown => gap deathSource "Zuordnung zum Versprechen fortlaufender Unterstützung ist offen",
  premise deathSource "Das konkret untersuchte Versprechen gewährt eine in wiederkehrenden Leistungen bestehende Unterstützung"
    s.isSupportInRecurringBenefits,
  if s.deceased == s.claim.review.ref.donor then
    s.death.seen s.claim.review.asOf "Tod genau des Schenkers" [deathSource]
  else gap deathSource "Todesbeleg für den Schenker dieses Versprechens",
  precedes s.claim.arose s.death deathSource "Die Verpflichtung ist vor dem zugeordneten Todesfall entstanden"]

def RecurringSupport.deathExtinguishes (s : RecurringSupport) : Guard := .all [s.deathInScope,
  .deny (premise exceptionSource "Aus dem konkreten Versprechen ergibt sich die Fortsetzung nach dem Tod des Schenkers"
    s.otherTermsRequireContinuationAfterDeath)]

def RecurringSupport.deathRuleDisplaced (s : RecurringSupport) : Guard := .all [s.deathInScope,
  premise exceptionSource "Aus dem konkreten Versprechen ergibt sich die Fortsetzung nach dem Tod des Schenkers"
    s.otherTermsRequireContinuationAfterDeath]

inductive FaultGrade where
  | intent | grossNegligence | ordinaryNegligence | withoutFault | unknown | disputed
  deriving Repr

structure GiftFault where
  review : Review
  actor : String
  observed : Observation
  belongsToDonorInThisGiftRelation : Evidence := .unknown
  degree : FaultGrade := .unknown
  deriving Repr

def GiftFault.responsibleUnderSection521 (f : GiftFault) : Guard := .all [f.review.scope [faultSource],
  if f.actor == f.review.ref.donor then f.observed.seen f.review.asOf "Zu bewertendes Verhalten des Schenkers" [faultSource]
  else gap faultSource "Verhalten des Schenkers in der konkret bezeichneten Schenkung",
  premise faultSource "Das Verhalten ist dem Schenker im beurteilten Schenkungsverhältnis rechtlich zuzurechnen"
    f.belongsToDonorInThisGiftRelation,
  premise faultSource "Für dieses Verhalten ist Vorsatz oder grobe Fahrlässigkeit festgestellt" (match f.degree with
    | .intent | .grossNegligence => .yes
    | .ordinaryNegligence | .withoutFault => .no
    | .unknown => .unknown | .disputed => .disputed)]

inductive InterestBasis where
  | defaultInterest | otherGround | unknown | disputed
  deriving Repr

structure InterestDemand where
  claim : Claim
  forObligation : String
  assertedAgainst : String
  legalGround : InterestBasis := .unknown
  deriving Repr

def InterestDemand.excluded (d : InterestDemand) : Guard :=
  if d.forObligation != d.claim.obligation || d.assertedAgainst != d.claim.review.ref.donor then
    gap interestSource "Zinsforderung gegen den Schenker aus dem bezeichneten Schenkungsversprechen"
  else .all [d.claim.scope interestSource,
    premise interestSource "Die bezeichnete Zinsforderung ist als Verzugszins rechtlich zugeordnet" (match d.legalGround with
      | .defaultInterest => .yes | .otherGround => .no | .unknown => .unknown | .disputed => .disputed)]

private def finding (id text : String) (review : Review) (refs : List String) (guard : Guard)
    (effective : Option Tick := none) : Branch String :=
  ⟨"gift-effects-" ++ id,refs,review.ref.transaction,text,guard,
    if guard.established then effective else none⟩

def defenceRule (n : NeedExtent) (c : Claim) : Branch String :=
  finding "need-defense-by-protected-extent"
    s!"Der Schenker kann die Erfüllung im beurteilten Umfang ({n.portion}) wegen nachgewiesenen Notbedarfs verweigern."
    c.review [needSource] (n.defence c) (tick n.assessed)

def budgetRule (n : MoneyNeed) (c : Claim) : Branch String :=
  finding "need-defense-by-exact-amount"
    s!"Das vollständig beurteilte Budget trägt für {n.askedCent} Cent verlangte Leistung eine Einrede im Umfang von {n.budget.refusable n.askedCent} Cent."
    c.review [needSource] (n.defence c) (tick n.assessed)

def priorityRule (p : Competition) : Branch String :=
  finding "older-competing-donees-claim-preferred"
    s!"Der frühere Anspruch ({p.older.obligation}) geht dem konkret konkurrierenden späteren Anspruch ({p.younger.obligation}) vor."
    p.older.review [rankSource] p.preferred

def supportRules (s : RecurringSupport) : List (Branch String) := [
  finding "recurring-support-extinguishes-on-death"
    "Die Verpflichtung zur wiederkehrenden Unterstützung erlischt mit dem Tod des Schenkers."
    s.claim.review [deathSource,exceptionSource] s.deathExtinguishes (tick s.death),
  finding "other-promise-content-displaces-extinction"
    "Der andere Inhalt des Versprechens verdrängt den gesetzlichen Erlöschenstatbestand beim Tod."
    s.claim.review [exceptionSource] s.deathRuleDisplaced (tick s.death)]

def faultRule (f : GiftFault) : Branch String :=
  finding "aggravated-fault-of-donor" "Das konkret festgestellte Verhalten fällt unter den Haftungsmaßstab des § 521 BGB."
    f.review [faultSource] f.responsibleUnderSection521 (tick f.observed)

def interestRule (d : InterestDemand) : Branch String :=
  finding "default-interest-excluded-for-donor" "Für diese Zinsforderung gilt der Ausschluss von Verzugszinsen des Schenkers."
    d.claim.review [interestSource] d.excluded

namespace Examples

private def day (d : Std.Time.Day.Ordinal) : Moment := ⟨Std.Time.PlainDate.ofYearMonthDayClip 2026 12 d,0⟩
private def ref : GiftRef := ⟨"Schenkungsversprechen S43","Ari","Lea","Zuschuss zur Ausbildung"⟩
private def review : Review := ⟨ref,day 20,.yes⟩
private def claim : Claim := ⟨review,"S43 · Leistungsanspruch",.occurred (day 3),.yes⟩
private def other : Claim := ⟨{ review with ref := ⟨"Schenkungsversprechen S46","Ari","Bo","Zuschuss zur Ausbildung"⟩ },
    "S46 · Leistungsanspruch",.occurred (day 12),.yes⟩
private def need : NeedExtent :=
  ⟨ref,claim.obligation,"angefragte Restzahlung",.occurred (day 18),.yes,.yes,.yes,.no⟩
private def budget : ProtectedBudget := ⟨150000,40000,65000⟩
private def money : MoneyNeed := ⟨ref,claim.obligation,.occurred (day 18),60000,budget,.yes,.yes⟩
private def recurring : RecurringSupport := ⟨claim,.yes,ref.donor,.occurred (day 19),.no,.continuingCommitment⟩
private def failure : GiftFault := ⟨review,ref.donor,.occurred (day 17),.yes,.grossNegligence⟩
private def interest : InterestDemand := ⟨claim,claim.obligation,ref.donor,.defaultInterest⟩
private def openBy (g : Guard) : Bool := !(g.established || g.established false)

theorem independentlyProtectedSupportsCanEstablishTheSameExtentOfDefence :
  (need.defence claim).established ∧
  ({need with endangersAppropriateOwnMaintenance := .no, endangersPerformanceOfStatutoryMaintenanceDuty := .yes}.defence claim).established ∧
  ({need with endangersAppropriateOwnMaintenance := .no}.defence claim).established false ∧
  openBy ({need with endangersAppropriateOwnMaintenance := .unknown}.defence claim) ∧
  openBy ({need with obligation := other.obligation}.defence claim) := by decide

theorem theExactRefusablePartUsesBothReservesAndTheSameMoneyDebt :
  budget.payableWithoutDanger = 45000 ∧ budget.refusable money.askedCent = 15000 ∧
  (money.defence claim).established ∧
  ({money with askedCent := 45000}.defence claim).established false ∧
  openBy ({money with noOtherResourceOrReserveNeedsAccounting := .unknown}.defence claim) := by decide

theorem competitionUsesTheEarlierArisingCoveredClaimAgainstThisDonor :
  (Competition.mk claim other .yes).preferred.established ∧
  (Competition.mk other claim .yes).preferred.established false ∧
  ({ Competition.mk claim other .yes with younger := {other with arose := claim.arose} }.preferred).established false ∧
  openBy (Competition.mk claim other .unknown).preferred := by decide

theorem recurringSupportRequiresActualDeathAndIsSubjectToThePromise :
  recurring.deathExtinguishes.established ∧
  ({recurring with otherTermsRequireContinuationAfterDeath := .yes}.deathRuleDisplaced).established ∧
  ({recurring with otherTermsRequireContinuationAfterDeath := .yes}.deathExtinguishes).established false ∧
  openBy ({recurring with otherTermsRequireContinuationAfterDeath := .unknown}.deathExtinguishes) ∧
  openBy ({recurring with examined := .singleAccruedDemand}.deathExtinguishes) ∧
  ({recurring with claim := {claim with review := {review with asOf := day 18}}}.deathExtinguishes).established false ∧
  ({recurring with isSupportInRecurringBenefits := .no}.deathExtinguishes).established false := by decide

theorem donorFaultIsNarrowerThanOrdinaryNegligence :
  failure.responsibleUnderSection521.established ∧
  ({failure with degree := .intent}.responsibleUnderSection521).established ∧
  ({failure with degree := .ordinaryNegligence}.responsibleUnderSection521).established false ∧
  openBy ({failure with degree := .disputed}.responsibleUnderSection521) := by decide

theorem theInterestExclusionIsLimitedToDefaultInterestFromThisDonor :
  interest.excluded.established ∧
  ({interest with legalGround := .otherGround}.excluded).established false ∧
  openBy ({interest with legalGround := .unknown}.excluded) ∧
  openBy ({interest with assertedAgainst := ref.donee}.excluded) := by decide

private def demo (id description : String) (rows : List (Branch String)) : PackageCase :=
  ⟨"gift-effects-" ++ id,description,rows,review.asOf.tick?,[],[]⟩

def cases : List PackageCase := [
  demo "own-maintenance-endangered" "Die genau bezeichnete Zahlung würde nach Prüfung der übrigen Verpflichtungen den angemessenen Unterhalt des Schenkers gefährden."
    [defenceRule need claim],
  demo "statutory-maintenance-endangered" "Der eigene Unterhalt ist gesichert. Die Zahlung würde eine zugeordnete gesetzliche Unterhaltspflicht gefährden."
    [defenceRule {need with endangersAppropriateOwnMaintenance := .no, endangersPerformanceOfStatutoryMaintenanceDuty := .yes} claim],
  demo "danger-unresolved" "Die Unterhaltspflicht ist tragbar. Ob die Zahlung den angemessenen eigenen Unterhalt gefährdet, bleibt offen."
    [defenceRule {need with endangersAppropriateOwnMaintenance := .unknown} claim],
  demo "part-of-money-demand-refusable" "Verlangt werden 600 Euro. Nach sonstigen Verpflichtungen sind 1.500 Euro verfügbar. Für angemessenen eigenen und gesetzlichen Unterhalt sind insgesamt 1.050 Euro zu sichern."
    [budgetRule money claim],
  demo "payment-within-protected-budget" "Die konkret verlangten 450 Euro können bei derselben vollständigen Mittelprüfung ohne Unterhaltsgefährdung geleistet werden."
    [budgetRule {money with askedCent := 45000} claim],
  demo "competing-gifts" "Die Ansprüche zweier Beschenkter gegen denselben Schenker treffen zusammen. Der erste ist früher entstanden."
    [priorityRule ⟨claim,other,.yes⟩],
  demo "later-demand-has-no-priority" "Dieselbe Konkurrenz wird aus Sicht des später entstandenen Anspruchs untersucht."
    [priorityRule ⟨other,claim,.yes⟩],
  demo "tied-claim-times" "Die zwei tatsächlich konkurrierenden Ansprüche haben dieselbe rechtlich ermittelte Entstehungszeit."
    [priorityRule ⟨claim,{other with arose := claim.arose},.yes⟩],
  demo "recurring-support-on-death" "Der Schenker hat fortlaufende Unterstützung versprochen und ist verstorben. Der Inhalt des Versprechens schließt eine Fortsetzung nach seinem Tod aus."
    (supportRules recurring),
  demo "promise-provides-continuation" "Beim festgestellten Tod des Schenkers liegt eine wirksame Bestimmung zur Fortsetzung der wiederkehrenden Unterstützung vor."
    (supportRules {recurring with otherTermsRequireContinuationAfterDeath := .yes}),
  demo "meaning-of-promise-open" "Der Tod des Schenkers ist belegt. Der rechtliche Inhalt der Abrede für die Zeit danach bleibt offen."
    (supportRules {recurring with otherTermsRequireContinuationAfterDeath := .unknown}),
  demo "accrued-support-demand-is-separate" "Nach dem Tod des Schenkers wird eine gesonderte bereits entstandene Einzelforderung geprüft. Ihre Behandlung bleibt offen."
    (supportRules {recurring with examined := .singleAccruedDemand}),
  demo "intent" "Für das konkrete Verhalten des Schenkers steht Vorsatz fest."
    [faultRule {failure with degree := .intent}],
  demo "gross-negligence" "Für das konkrete Verhalten des Schenkers steht grobe Fahrlässigkeit fest."
    [faultRule failure],
  demo "ordinary-negligence" "Für das konkrete Verhalten des Schenkers steht einfache Fahrlässigkeit fest."
    [faultRule {failure with degree := .ordinaryNegligence}],
  demo "default-interest" "Verlangt werden Verzugszinsen aus genau diesem Schenkungsversprechen."
    [interestRule interest],
  demo "another-interest-ground" "Die geprüfte Zinsforderung beruht auf einer anderen Anspruchsgrundlage."
    [interestRule {interest with legalGround := .otherGround}]]

end Examples

def package : Package := ⟨"gift-needs-and-liability", "Notbedarf, Unterstützung und Haftung nach §§ 519–522 BGB", Examples.cases⟩

end GermanLegalLean.BGB.GiftNeedsAndLiability
