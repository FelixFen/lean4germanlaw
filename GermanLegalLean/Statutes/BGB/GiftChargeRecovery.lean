import GermanLegalLean.Statutes.BGB.GiftsWithObligations
import GermanLegalLean.Statutes.BGB.PerformanceRescission

namespace GermanLegalLean.BGB.GiftChargeRecovery

open AvoidanceGrounds (Moment Observation)
open GiftDefectLiability (fact sameTime)
open GiftsWithObligations (ChargeCase ChargeRef DonorPerformance Shortfall Outstanding SettlementReview)
open PerformanceRescission (Facts Preparation)

abbrev recoverySource := "bgb.527.1.1.recovery-of-gift-portion-allocated-to-unperformed-charge"
abbrev exclusionSource := "bgb.527.2.1.exclude-donor-claim-where-third-party-may-demand-performance"

structure ChargeFailure where
  reference : ChargeRef
  checkedAt : Moment
  requiredPerformanceRemainsUnfulfilled : Evidence := .unknown
  deriving Repr

def ChargeFailure.proven (f : ChargeFailure) (c : ChargeCase) : Guard :=
  if f.reference != c.terms.ref || !sameTime f.checkedAt c.review.asOf then
    fact recoverySource "Unterbliebene Vollziehung der identischen Auflage im konkret geforderten Umfang" .unknown
  else fact recoverySource "Vollziehung der genau geprüften Auflage bleibt im beanspruchten Umfang aus"
    f.requiredPerformanceRemainsUnfulfilled

structure ComparableBreach where
  reference : ChargeRef
  assessment : Facts
  correspondsToThisChargeInThisScope : Evidence := .unknown
  deriving Repr

def ComparableBreach.bound (a : ComparableBreach) (c : ChargeCase) : Guard :=
  let f := a.assessment
  if a.reference != c.terms.ref || c.review.asOf.tick? != some f.context.asOf ||
    f.context.contract != c.review.ref.transaction || f.context.own != c.terms.ref.charge ||
    f.context.debtor != c.review.ref.donee || f.context.other != c.review.ref.donor then
    fact recoverySource "Rücktrittsprüfung muss der bezeichneten Auflage, beiden Parteien und dem konkreten Prüftermin zugeordnet sein" .unknown
  else fact recoverySource "Voraussetzungen des Rücktrittsrechts lassen sich für diesen Umfang entsprechend prüfen"
    a.correspondsToThisChargeInThisScope

/-- Only the breach, cure, responsibility and scope parts are reused.
    None of these tests asserts a reciprocal contract for a gift. -/
def ComparableBreach.ordinary (a : ComparableBreach) (c : ChargeCase) (route : Preparation) : Guard :=
  let f := a.assessment
  let t := f.context.asOf
  .all [a.bound c, f.due.byTime t, f.ordinaryCause t, f.view.atTime t PerformanceRescission.breachSource,
    fact recoverySource "Fällige Vollziehung bleibt im konkret zugeordneten Umfang aus"
      (f.view.performance.state.test (· != .fulfilled)),
    f.preparation.route f.context f.due f.view route t,
    f.exitScope.permits f.view.performance,
    f.exitScope.appliesTo c.terms.ref.claimedScope recoverySource,
    f.riskPermits f.risk323 f.ordinaryCauseAt,
    .deny (f.relief.guard "Leistungsbefreiung für dieselbe Auflage würde den gewöhnlichen Rücktrittspfad ändern"
      [recoverySource] fun relief => relief.qualifies f.context t recoverySource)]

structure OtherRescissionAssessment where
  reference : ChargeRef
  testedAt : Moment
  basis : String
  correspondingConditionsEstablished : Evidence := .unknown
  deriving Repr

inductive RescissionConditions where
  | ordinary (review : ComparableBreach)
  | otherReviewed (review : OtherRescissionAssessment)
  deriving Repr

def RescissionConditions.applies (r : RescissionConditions) (c : ChargeCase) : Guard :=
  match r with
  | .ordinary a => .any (Preparation.all.map (a.ordinary c))
  | .otherReviewed a =>
    if a.reference != c.terms.ref || !sameTime a.testedAt c.review.asOf || a.basis.isEmpty then
      fact recoverySource "Sonstige Rücktrittsvoraussetzungen sind mit genauem Prüfungsgrund zuzuordnen" .unknown
    else fact recoverySource ("Entsprechende Rücktrittsvoraussetzungen sind rechtlich geprüft · " ++ a.basis)
      a.correspondingConditionsEstablished

structure PortionReview where
  reference : ChargeRef
  testedAt : Moment
  giftCents : Nat
  earmarkedForThisChargeCents : Nat
  identifiedGiftPortionLegallyToBeUsedForThisCharge : Evidence := .unknown
  deriving Repr

def PortionReview.attribution (p : PortionReview) : Nat := min p.giftCents p.earmarkedForThisChargeCents

theorem recoveryPortionRespectsBothLimits (p : PortionReview) :
    p.attribution ≤ p.giftCents ∧ p.attribution ≤ p.earmarkedForThisChargeCents :=
  ⟨Nat.min_le_left .., Nat.min_le_right ..⟩

def PortionReview.applies (p : PortionReview) (c : ChargeCase) : Guard :=
  if p.reference != c.terms.ref || !sameTime p.testedAt c.review.asOf then
    fact recoverySource "Wertmäßig genau zur Auflage zugeordneter Teil der Schenkung" .unknown
  else
    let supported := fact recoverySource "Der für diese Auflage gesetzlich gebundene Geschenkanteil ist rechtlich und wertmäßig bestimmt"
      p.identifiedGiftPortionLegallyToBeUsedForThisCharge
    if supported.established then .all [supported,
      .check s!"Der der Auflage zugeordnete Anteil hat höchstens {p.attribution} Cent Wert" (0 < p.attribution)]
    else supported

structure ThirdPartyRight where
  reference : ChargeRef
  holder : String
  testedAt : Moment
  basis : String
  hasOwnRightToThisChargePerformance : Evidence := .unknown
  deriving Repr

def ThirdPartyRight.applies (d : ThirdPartyRight) (c : ChargeCase) : Guard :=
  if d.reference != c.terms.ref || !sameTime d.testedAt c.review.asOf then
    fact exclusionSource "Drittberechtigung auf Vollziehung gerade dieser Auflage" .unknown
  else .all [
    .check "Der bezeichnete Dritte ist von Schenker und Beschenktem verschieden und die Herkunft seines Rechts ist angegeben"
      (!d.holder.isEmpty && d.holder != c.review.ref.donor && d.holder != c.review.ref.donee && !d.basis.isEmpty),
    fact exclusionSource "Der Dritte ist aus bezeichneter Rechtsgrundlage selbst zur Forderung der Vollziehung berechtigt"
      d.hasOwnRightToThisChargePerformance]

def ThirdPartyRight.sameIssue (left right : ThirdPartyRight) : Bool :=
  left.reference == right.reference && left.holder == right.holder && left.basis == right.basis &&
    sameTime left.testedAt right.testedAt

def ThirdPartyRight.assessedAmong (d : ThirdPartyRight) (entries : List ThirdPartyRight) : ThirdPartyRight :=
  let reviews := (entries.filter (d.sameIssue ·)).map (·.hasOwnRightToThisChargePerformance)
  let yes := reviews.contains .yes
  let no := reviews.contains .no
  let evidence := if reviews.contains .disputed || (yes && no) then .disputed
    else if yes then .yes else if no then .no else .unknown
  { d with hasOwnRightToThisChargePerformance := evidence }

structure ThirdPartyDossier where
  reference : ChargeRef
  testedAt : Moment
  inquiries : List ThirdPartyRight := []
  completeInquiry : Evidence := .unknown
  deriving Repr

def ThirdPartyDossier.exists (d : ThirdPartyDossier) (c : ChargeCase) : Guard :=
  if d.reference != c.terms.ref || !sameTime d.testedAt c.review.asOf then
    fact exclusionSource "Aktenbestand zur Drittberechtigung gerade dieser Auflage" .unknown
  else .any (d.inquiries.map (fun entry => (entry.assessedAmong d.inquiries).applies c) ++ [
    fact exclusionSource "Es kommt noch ein weiterer Dritter mit eigenem Recht auf Vollziehung in Betracht"
      (match d.completeInquiry with | .yes => .no | .disputed => .disputed | _ => .unknown)])

inductive ChargeDefence where
  | checkedAbsence (reference : ChargeRef) (testedAt : Moment) (inquiryComplete : Evidence)
  | shortfall (financial : Shortfall) (outstanding : Outstanding) (settlement : SettlementReview)
  | unknown
  deriving Repr

def ChargeDefence.mayWithhold (d : ChargeDefence) (c : ChargeCase) : Guard :=
  match d with
  | .checkedAbsence ref tested complete =>
    if ref != c.terms.ref || !sameTime tested c.review.asOf then
      fact GiftsWithObligations.refusalSource "Verweigerungsrecht für genau diese Leistung ist geprüft" .unknown
    else fact GiftsWithObligations.refusalSource "Ein Verweigerungsrecht für den konkret verlangten Auflagenumfang liegt vor"
      (match complete with | .yes => .no | .disputed => .disputed | _ => .unknown)
  | .shortfall f x s => c.mayRefuse f x s
  | .unknown => fact GiftsWithObligations.refusalSource "Einrede gegen die konkret verlangte Auflagenleistung ist zu prüfen" .unknown

structure RecoveryCase where
  charge : ChargeCase
  donorPerformed : DonorPerformance
  failure : ChargeFailure
  rescission : RescissionConditions
  portion : PortionReview
  thirdParties : ThirdPartyDossier
  defence : ChargeDefence := .unknown
  deriving Repr

def RecoveryCase.baseline (c : RecoveryCase) : Guard := .all [
  c.charge.donorMayDemand c.donorPerformed,c.failure.proven c.charge,c.rescission.applies c.charge,c.portion.applies c.charge,
  .deny (c.defence.mayWithhold c.charge)]

def RecoveryCase.excluded (c : RecoveryCase) : Guard := .all [c.baseline, c.thirdParties.exists c.charge]

def RecoveryCase.route (c : RecoveryCase) : Guard := .all [c.baseline, .deny (c.thirdParties.exists c.charge)]

private def finding (id text : String) (c : RecoveryCase) (sources : List String) (g : Guard) : Branch String :=
  let k := c.charge.terms.ref
  ⟨"charged-gift-recovery-" ++ id,sources,k.gift.transaction ++ " · " ++ k.charge ++ " · " ++ k.claimedScope,
    text,g,if g.established then c.charge.review.asOf.tick? else none⟩

def recoveryRule (c : RecoveryCase) : Branch String :=
  finding "recovery-via-enrichment"
    s!"Für den zur Auflagenvollziehung bestimmten Anteil des Geschenks bis zu einem Wert von {c.portion.attribution} Cent ist der Herausgabeweg nach dem Bereicherungsrecht eröffnet."
    c [recoverySource] c.route

def exclusionRule (c : RecoveryCase) : Branch String :=
  finding "third-party-right-excludes-recovery"
    "Der Herausgabeweg des Schenkers für diesen Auflagenumfang ist aufgrund eines eigenen Vollziehungsrechts eines Dritten ausgeschlossen."
    c [exclusionSource] c.excluded

namespace Examples

open GiftDefectLiability.Examples (day review physical)
open GiftsWithObligations.Examples (charge key performance)

private def tick (n : Std.Time.Day.Ordinal) : Tick := (day n).tick?.getD 0
private def occurred (name : String) (date : Std.Time.Day.Ordinal) : PerformanceBreach.Occurrence :=
  ⟨name,tick date,.yes⟩
private def exchanged : PerformanceRescission.Exchange :=
  ⟨review.ref.transaction,review.ref.donee,review.ref.donor,key.charge,review.ref.subject,
   occurred "Schenkung vereinbart" 7,tick 19,.no,.no,.yes,.yes,.unknown⟩
private def related (name actor : String) (date : Std.Time.Day.Ordinal) : PerformanceRescission.RelatedEvent :=
  ⟨occurred name date,exchanged.contract,exchanged.own,actor⟩
private def demand : PerformanceRescission.CureDemand :=
  ⟨related "Nachfrist zugegangen" review.ref.donor 11,review.ref.donee,.yes,.yes,.yes,⟨some (tick 16),.yes⟩,.yes⟩
private def assessment : Facts := {
  context := exchanged, due := ⟨some (tick 10),.yes,.yes⟩,
  view := ⟨{ fromTime := tick 10, state := .omitted },tick 19,.yes⟩,
  causesFailure := ⟨some (related "Vollzug am Fälligkeitstag unterblieb" review.ref.donee 10),.yes⟩,
  ordinaryPortion := key.claimedScope, exitScope := .part key.claimedScope .yes,
  preparation := { PerformanceRescission.Examples.noPreparations with period := ⟨some demand,.yes⟩ },
  risk323 := PerformanceRescission.Examples.clearedRisk, relief := { closed := .yes } }
private def basis : ComparableBreach := ⟨key,assessment,.yes⟩
private def recovery : RecoveryCase :=
  ⟨charge,performance,⟨key,day 19,.yes⟩,.ordinary basis,⟨key,day 19,90000,35000,.yes⟩,⟨key,day 19,[],.yes⟩,
    .checkedAbsence key (day 19) .yes⟩
private def right : ThirdPartyRight := ⟨key,"Verein R",day 19,"Eigenes Recht aus Vertrag V26 zugunsten Dritter",.yes⟩
private def byThirdParty : RecoveryCase := {recovery with thirdParties := ⟨key,day 19,[right],.yes⟩}
private def disputedRight : RecoveryCase :=
  { recovery with thirdParties := ⟨key,day 19,[right,{right with hasOwnRightToThisChargePerformance := .no}],.yes⟩ }
private def independentRight : ThirdPartyRight := {right with holder := "Stiftung M",basis := "Vertrag V38"}
private def independentlyExcluded : RecoveryCase :=
  { disputedRight with thirdParties := {disputedRight.thirdParties with
      inquiries := independentRight :: disputedRight.thirdParties.inquiries} }
private def noExpiredPeriod : Facts := { assessment with preparation := {
  assessment.preparation with period := ⟨some {demand with expiry := ⟨some (tick 21),.yes⟩},.yes⟩ } }
private def incompleteInquiry : RecoveryCase := { recovery with thirdParties := {recovery.thirdParties with completeInquiry := .unknown} }
private def shortfall : Shortfall := ⟨physical,⟨key,physical.ref,physical.materialAt,30000,90000,.yes,.yes,none⟩,
  ⟨key,.requiredToPerform,.occurred (day 10),35000,.yes,""⟩⟩
private def unpaidDeficit : SettlementReview := ⟨key,physical.ref,day 19,0,.yes⟩
private def liveDefence : ChargeDefence := .shortfall shortfall ⟨key,day 19,.yes⟩ unpaidDeficit
private def settledDefence : ChargeDefence :=
  .shortfall shortfall ⟨key,day 19,.yes⟩ {unpaidDeficit with totalLegallyCreditedToThisDeficitCents := 5000}
private def openBy (g : Guard) : Bool := !g.established && !g.established false

set_option maxHeartbeats 8500000
set_option maxRecDepth 8192

theorem ordinaryRecoveryRequiresUnfulfilledChargeAndScopeWithoutReciprocity :
    exchanged.reciprocal = .no ∧ (recoveryRule recovery).supported = true ∧ recovery.portion.attribution = 35000 ∧
    (recoveryRule {recovery with failure := {recovery.failure with requiredPerformanceRemainsUnfulfilled := .no}}).guard.established false = true ∧
    (recoveryRule {recovery with rescission := .ordinary {basis with assessment := noExpiredPeriod}}).guard.established false = true ∧
    openBy (recoveryRule {recovery with portion := {recovery.portion with identifiedGiftPortionLegallyToBeUsedForThisCharge := .unknown}}).guard = true := by decide

theorem theThirdPartyMustHoldTheOwnRightForThisScope :
    (recoveryRule byThirdParty).guard.established false = true ∧ (exclusionRule byThirdParty).supported = true ∧
    (recoveryRule {byThirdParty with thirdParties := {
      byThirdParty.thirdParties with inquiries := [{right with hasOwnRightToThisChargePerformance := .no}] }}).supported = true ∧
    openBy (recoveryRule incompleteInquiry).guard = true ∧
    openBy (recoveryRule {byThirdParty with thirdParties := {
      byThirdParty.thirdParties with inquiries := [{right with reference := {key with claimedScope := "Fremder Teil"}}] }}).guard = true := by decide

theorem conflictsOnOneRightKeepOtherThirdPartyRightsAvailable :
    openBy (recoveryRule disputedRight).guard = true ∧
    openBy (exclusionRule disputedRight).guard = true ∧
    ((exclusionRule disputedRight).guard.gaps.any (·.evidence == .disputed)) = true ∧
    (exclusionRule independentlyExcluded).supported = true ∧
    (recoveryRule independentlyExcluded).guard.established false = true := by decide

theorem establishedWithholdingPrecludesTheOrdinaryRecoveryPath :
    (liveDefence.mayWithhold charge).established = true ∧
    (recoveryRule {recovery with defence := liveDefence}).guard.established false = true ∧
    (recoveryRule {recovery with defence := settledDefence}).supported = true ∧
    openBy (recoveryRule {recovery with defence := .unknown}).guard = true := by decide

private def demo (id description : String) (findings : List (Branch String)) : PackageCase :=
  ⟨"RA-" ++ id,description,findings,review.asOf.tick?,[],
    ["Die Auswertung eröffnet die bereicherungsrechtliche Rückabwicklung im gedeckten Umfang. Rechtsfolgen nach §§ 812 ff. werden für die Art der tatsächlichen Herausgabe gesondert beurteilt."]⟩

def cases : List PackageCase := [
  demo "AUFLAGE-UND-NACHFRIST" "Nach erfolglosem Ablauf der angemessenen Frist bleibt die Auflage offen. Ihr zugeordneter Geschenkanteil ist rechtlich beziffert."
    [recoveryRule recovery],
  demo "AUFLAGE-VOLLZOGEN" "Die Erfüllung der bezeichneten Auflage ist nachgewiesen."
    [recoveryRule {recovery with failure := {recovery.failure with requiredPerformanceRemainsUnfulfilled := .no}}],
  demo "NACHFRIST-LAEUFT" "Die angemessene Nachfrist läuft noch. Andere Rücktrittswege sind nach Prüfung ausgeschlossen."
    [recoveryRule {recovery with rescission := .ordinary {basis with assessment := noExpiredPeriod}}],
  demo "DRITTRECHT-BEZEUGT" "Ein Dritter kann die Vollziehung im selben Umfang aus eigenem Recht verlangen."
    [recoveryRule byThirdParty,exclusionRule byThirdParty],
  demo "DRITTRECHT-OFFEN" "Die Akte weist noch keine vollständige Prüfung fremder Vollziehungsrechte aus."
    [recoveryRule incompleteInquiry],
  demo "IDENTISCHES-DRITTRECHT-STREITIG" "Die Akte bestätigt und verneint dieselbe Drittberechtigung für denselben Zeitpunkt und Auflagenumfang."
    [recoveryRule disputedRight,exclusionRule disputedRight],
  demo "ZWEITES-DRITTRECHT-BEZEUGT" "Ein zweites eigenes Drittrecht ist aus einer eigenständigen Grundlage im selben Auflagenumfang belegt."
    [recoveryRule independentlyExcluded,exclusionRule independentlyExcluded],
  demo "VOLLZIEHUNG-DARF-VERWEIGERT-WERDEN" "Die bestehende Deckungslücke aus demselben Mangel ist nicht ausgeglichen. Der Beschenkte darf die verlangte Vollziehung verweigern."
    [recoveryRule {recovery with defence := liveDefence}],
  demo "EINREDE-ERLEDIGT" "Der Fehlbetrag ist vor Beginn der Nachfrist ausgeglichen. Die danach wirksam gesetzte angemessene Frist ist erfolglos verstrichen."
    [recoveryRule {recovery with defence := settledDefence}],
  demo "ANTEIL-OFFEN" "Der Wert des für genau diese Auflage zu verwendenden Anteils ist rechtlich noch nicht festgestellt."
    [recoveryRule {recovery with portion := {recovery.portion with identifiedGiftPortionLegallyToBeUsedForThisCharge := .unknown}}]
]

end Examples

def package : Package := ⟨"gift-charge-recovery","Herausgabe bei nicht vollzogener Auflage nach § 527 BGB",Examples.cases⟩

end GermanLegalLean.BGB.GiftChargeRecovery
