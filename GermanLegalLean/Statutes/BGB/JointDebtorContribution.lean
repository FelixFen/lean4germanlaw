import GermanLegalLean.Statutes.BGB.MultipleObligors
import GermanLegalLean.Statutes.BGB.AssignmentSpecialApplications

namespace GermanLegalLean.BGB.JointDebtorContribution

open AssignmentDebtorProtection (TransferKey)
open AssignmentSpecialApplications (SuccessionFacts SatisfactionMethod)
open ClaimReleaseAndAssignment (ClaimFrame)
open MultipleObligors (JointDebt)
open Obligations (Datum)
open PerformanceBreach (Occurrence)
open Std.Internal (Rat mkRat)

abbrev equalShareSource := "bgb.426.1.1.equal-internal-contribution"
abbrev differentShareSource := "bgb.426.1.1.exception-for-different-allocation"
abbrev shortfallSource := "bgb.426.1.2.remaining-contributors-bear-irrecoverable-shortfall"
abbrev recourseTransferSource := "bgb.426.2.1.statutory-transfer-up-to-satisfaction-and-recourse"
abbrev prejudiceSource := "bgb.426.2.2.transfer-cannot-be-enforced-to-creditor-prejudice"
abbrev commonCommitmentSource := "bgb.427.1.joint-contractual-commitment-to-divisible-performance"

private def fact (src label : String) (value : Evidence) : Guard := .fact label value [src]
private def question (src label : String) : Guard := fact src label .unknown
private def result (id : String) (sources : List String) (subject outcome : String) (g : Guard)
    (time : Option Tick := none) : Branch String :=
  ⟨"joint-contribution-" ++ id,sources,subject,outcome,g,if g.established then time else none⟩

structure RelationRef where
  debt : String
  creditor : String
  promised : String
  deriving BEq, Repr

def RelationRef.of (j : JointDebt) : RelationRef := ⟨j.id,j.creditor,j.performance⟩

structure Pair where
  debtor : String
  other : String
  deriving BEq, Repr

def Pair.sameDebt (p : Pair) (j : JointDebt) (t : Tick) (src : String) : Guard := .all [
  j.scope t src,
  .check "Zwei eindeutig benannte verschiedene Personen im Innenverhältnis" (!p.debtor.isEmpty && !p.other.isEmpty && p.debtor != p.other),
  j.member p.debtor src,j.member p.other src]

inductive AllocationBasis where
  | statute (citation : String) | agreement (name : String) | otherLegalBasis (identified : String)
  deriving Repr

def AllocationBasis.label : AllocationBasis → String
  | .statute name => name
  | .agreement name => name
  | .otherLegalBasis name => name

structure Share where
  contributor : String
  fraction : Rat
  deriving Repr

structure SpecificAllocation where
  relation : RelationRef
  assessedAt : Tick
  basis : AllocationBasis
  shares : List Share
  changesTheDefaultForThisDebt : Evidence := .unknown
  amountsAndGroupExactlySpecified : Evidence := .unknown
  deriving Repr

private def fractionsFormWhole (shares : List Share) : Bool :=
  shares.foldl (fun total share => total + share.fraction) 0 == 1

def SpecificAllocation.valid (r : SpecificAllocation) (debt : JointDebt) (atTime : Tick) : Guard :=
  let src := differentShareSource
  .all [debt.scope atTime src,
    .check "Besondere Bestimmung betrifft dieses Innenverhältnis und seinen maßgeblichen Zeitpunkt"
      (r.relation == RelationRef.of debt && r.assessedAt == atTime && !r.basis.label.isEmpty),
    fact src ("Abweichende Bestimmung ist für das konkret bezeichnete Innenverhältnis rechtlich maßgeblich · " ++ r.basis.label)
      r.changesTheDefaultForThisDebt]

def SpecificAllocation.quantified (r : SpecificAllocation) (debt : JointDebt) (atTime : Tick) : Guard :=
  let src := differentShareSource
  let names := r.shares.map (·.contributor)
  .all [r.valid debt atTime,debt.closedRoster src,
    .check "Alle Mitschuldner erscheinen genau einmal, auch wenn ihre wirksam bestimmte Quote null ist"
      (names.eraseDups.length == names.length && names.all debt.debtors.contains && debt.debtors.all names.contains),
    .check "Anteile sind nichtnegative, gültige Brüche und ergeben zusammen den ganzen Beitrag"
      (r.shares.all (fun s => decide (0 ≤ s.fraction ∧ s.fraction ≤ 1)) && fractionsFormWhole r.shares),
    fact src "Diese Quoten sind für alle Beteiligten rechtlich bestimmt und ihrer Person zugeordnet" r.amountsAndGroupExactlySpecified]

inductive InteriorRule where
  | noDifferentDetermination (hasBeenLegallyChecked : Evidence)
  | differentlyDetermined (determination : SpecificAllocation) (noOtherMaterialDetermination : Evidence := .unknown)
  | unknown | disputed
  deriving Repr

structure ContributionReview where
  debt : JointDebt
  pair : Pair
  assessedAt : Tick
  rules : InteriorRule := .unknown
  deriving Repr

def ContributionReview.otherwise (c : ContributionReview) : Guard :=
  let src := differentShareSource
  match c.rules with
  | .noDifferentDetermination e => .deny (fact src "Für dieses Innenverhältnis ist keine abweichende Bestimmung anzuwenden" e)
  | .differentlyDetermined r complete => .any [r.valid c.debt c.assessedAt,
    fact src "Weitere abweichende Bestimmungen für dieses Innenverhältnis und diesen Zeitpunkt kommen in Betracht"
      (absentEvidence complete)]
  | .unknown => question src "Abweichende Bestimmung der Ausgleichslast in diesem Innenverhältnis"
  | .disputed => fact src "Abweichende Bestimmung der Innenlast ist streitig" .disputed

def ContributionReview.equal (c : ContributionReview) : Guard := .all [
  c.pair.sameDebt c.debt c.assessedAt equalShareSource,.deny c.otherwise]

def ContributionReview.knownEquality (c : ContributionReview) : Guard :=
  .all [c.equal,c.debt.closedRoster equalShareSource]

def ContributionReview.otherQuotaFor (c : ContributionReview) (who : String) : Option (Rat × Guard) :=
  match c.rules with
  | .differentlyDetermined r _ =>
    (r.shares.find? (·.contributor == who)).map fun s =>
      (s.fraction,.all [c.pair.sameDebt c.debt c.assessedAt differentShareSource,
        c.debt.member who differentShareSource,r.quantified c.debt c.assessedAt])
  | _ => none

def ContributionReview.findings (c : ContributionReview) : List (Branch String) :=
  let subject := c.debt.id ++ " · " ++ c.pair.debtor ++ " / " ++ c.pair.other
  let exactEqual := if c.debt.debtors.length ≥ 2 then toString (mkRat 1 c.debt.debtors.length) else "offen"
  let exactDifferent := match c.otherQuotaFor c.pair.debtor with
    | some (share, proof) =>
      [result "426-different-specified-share" [differentShareSource] subject
        ("Der konkret bestimmte Anteil von " ++ c.pair.debtor ++ " beträgt " ++ toString share ++ ".")
        proof (some c.assessedAt)]
    | none => []
  [result "426-equal-contributions" [equalShareSource] subject
    "Die konkret bezeichneten Gesamtschuldner sind untereinander zu gleichen Anteilen verpflichtet."
    c.equal (some c.assessedAt),
   result "426-equal-shares-exactly-determined" [equalShareSource] subject
    ("Der mathematische gleiche Anteil jedes Mitglieds der vollständig belegten Gruppe beträgt " ++ exactEqual ++ ".")
    c.knownEquality (some c.assessedAt),
   result "426-specific-allocation-replaces-equal-share" [differentShareSource] subject
    "Die konkret geltende abweichende Bestimmung geht der gesetzlichen Gleichverteilung vor."
    (.all [c.pair.sameDebt c.debt c.assessedAt differentShareSource,c.otherwise]) (some c.assessedAt)] ++ exactDifferent

structure UnrecoverableContribution where
  relation : RelationRef
  owingContributor : String
  contributionId : String
  claimEstablishedAt : Occurrence
  cannotRecoverAt : Occurrence
  contributionLegallyOwedInThisExtent : Evidence := .unknown
  legallyUnrecoverableInThisExtent : Evidence := .unknown
  extentPreciselyFound : Evidence := .unknown
  deriving Repr

def UnrecoverableContribution.failure (f : UnrecoverableContribution) (j : JointDebt) : Guard :=
  let src := shortfallSource
  .all [j.scope f.cannotRecoverAt.atTime src,j.member f.owingContributor src,
    .check "Fehlender Beitrag ist derselben Schuld und genau dem bezeichneten Innenanspruch zugeordnet"
      (f.relation == RelationRef.of j && !f.contributionId.isEmpty && f.claimEstablishedAt.atTime ≤ f.cannotRecoverAt.atTime),
    f.claimEstablishedAt.observed j.asOf "Anspruch auf diesen konkret zugeordneten Innenbeitrag" [src],
    f.cannotRecoverAt.observed j.asOf "Beurteilter Ausfall des konkret bezeichneten Beitrags" [src],
    fact src "Der beitragspflichtige Gesamtschuldner schuldet diesen Beitrag rechtlich" f.contributionLegallyOwedInThisExtent,
    fact src "Der Beitrag kann rechtlich im konkret untersuchten Umfang nicht erlangt werden" f.legallyUnrecoverableInThisExtent,
    fact src "Der konkret ausfallende Teil des Innenbeitrags ist festgestellt" f.extentPreciselyFound]

structure BurdenBearer where
  relation : RelationRef
  contributionId : String
  assessedAt : Tick
  person : String
  isOtherObligedCompensatingDebtor : Evidence := .unknown
  deriving Repr

def BurdenBearer.bears (p : BurdenBearer) (f : UnrecoverableContribution) (j : JointDebt) : Guard :=
  let src := shortfallSource
  .all [f.failure j,j.member p.person src,
    .check "Ausfall betrifft genau diesen Innenbeitrag, denselben Zeitpunkt und einen anderen Gesamtschuldner"
      (p.relation == f.relation && p.contributionId == f.contributionId && p.assessedAt == f.cannotRecoverAt.atTime &&
       p.person != f.owingContributor),
    fact src "Die andere Person gehört im geprüften Umfang zu den zur Ausgleichung verpflichteten Schuldnern"
      p.isOtherObligedCompensatingDebtor]

def shortfallRule (j : JointDebt) (f : UnrecoverableContribution) (p : BurdenBearer) : Branch String :=
  result "426-other-contributor-bears-shortfall" [shortfallSource] (j.id ++ " · " ++ f.contributionId ++ " · " ++ p.person)
    "Der andere zur Ausgleichung verpflichtete Gesamtschuldner hat im geprüften Umfang den Ausfall mitzutragen."
    (p.bears f j) (some f.cannotRecoverAt.atTime)

structure Money where
  units : Nat
  unit : String
  deriving BEq, Repr

inductive SatisfactionEvidence where
  | independent (actualSatisfaction distinctTransferMomentCleared : Evidence)
  | earlierDetermination (discharge : MultipleObligors.Satisfaction)
  | unknown
  deriving Repr

structure CreditorSatisfaction where
  relation : RelationRef
  payer : String
  payee : String
  paid : Occurrence
  method : SatisfactionMethod
  amount : Datum Money := .unknown
  evidence : SatisfactionEvidence := .unknown
  fullDischargeAmountLegallyDetermined : Evidence := .unknown
  deriving Repr

def CreditorSatisfaction.matchesClearance (p : CreditorSatisfaction) (j : JointDebt) : Guard :=
  let src := recourseTransferSource
  match p.evidence with
  | .independent actual synchronous => .all [
    fact src "Der Gläubiger ist bei diesem Ereignis für die bezeichnete Schuld tatsächlich rechtlich befriedigt worden" actual,
    fact src "Der für § 426 beurteilte Übergangszeitpunkt darf in diesem Fall am tatsächlichen Befriedigungsereignis bestimmt werden"
      synchronous]
  | .earlierDetermination proof =>
    let matchesMethod := match proof.kind, p.method with
      | .performance,.ordinaryPerformance | .deposit,.deposit | .setOff,.setoff => true
      | .inLieu,.other description => description == "Leistung an Erfüllungs statt"
      | _,_ => false
    .all [proof.qualified j p.paid.atTime,
      .check "Tilgungsbeleg betrifft dieselbe leistende Person, denselben Gläubiger und dasselbe Befriedigungsereignis"
        (proof.creditor == p.payee && proof.payingDebtor == p.payer && proof.event.name == p.paid.name &&
          proof.event.atTime == p.paid.atTime && matchesMethod),
      (match proof.legalEffectAt with
       | .found time => if time == p.paid.atTime then .top else
           question src "Der Tilgungsbeleg weist einen anderen Wirkungsbeginn aus. Der Übergangszeitpunkt nach § 426 ist gesondert zu prüfen"
       | .unknown => question src "Zeitliche Wirkung der im Tilgungsbeleg beurteilten Befriedigung"
       | .disputed => fact src "Die zeitliche Wirkung der im Tilgungsbeleg beurteilten Befriedigung ist streitig" .disputed),
      (match proof.scopeOfDischarge,p.amount with
       | .part n u,.found amount => .check "Bezifferte Befriedigung übernimmt genau den rechtlich getilgten Teilbetrag"
           (n == amount.units && u == amount.unit)
       | _,_ => .top)]
  | .unknown => question src "Rechtlich erhebliche tatsächliche Befriedigung des Gläubigers bei diesem Vorgang"

def CreditorSatisfaction.completes (p : CreditorSatisfaction) (j : JointDebt) : Guard :=
  let src := recourseTransferSource
  .all [j.scope p.paid.atTime src,j.member p.payer src,
    .check "Leistungsereignis, befriedigter Gläubiger und Gesamtschuld sind aufeinander bezogen"
      (p.relation == RelationRef.of j && p.payee == j.creditor && !p.paid.name.isEmpty && !p.method.description.isEmpty),
    p.paid.observed j.asOf "Konkretes Befriedigungsereignis beim Gläubiger" [src],
    p.matchesClearance j]

structure InternalRecourse where
  relation : RelationRef
  advance : String
  byDebtor : String
  againstDebtor : String
  assessedAt : Tick
  amount : Datum Money := .unknown
  canDemandInThisExtentForThisPayment : Evidence := .unknown
  deriving Repr

def InternalRecourse.available (r : InternalRecourse) (p : CreditorSatisfaction) (j : JointDebt) : Guard :=
  let src := recourseTransferSource
  .all [Pair.sameDebt ⟨r.byDebtor,r.againstDebtor⟩ j r.assessedAt src,
    .check "Der Ausgleichsanspruch betrifft gerade den Leistenden, anderen Schuldner und das Befriedigungsereignis"
      (r.relation == p.relation && r.byDebtor == p.payer && r.advance == p.paid.name && r.assessedAt == p.paid.atTime),
    fact src "Gegen diesen konkreten weiteren Gesamtschuldner kann im nachgewiesenen Umfang Ausgleich gerade für diese Befriedigung verlangt werden"
      r.canDemandInThisExtentForThisPayment]

structure TransferReview where
  debt : JointDebt
  payment : CreditorSatisfaction
  recourse : InternalRecourse
  deriving Repr

private def noEstablishedZero (amount : Datum Money) (label : String) : Guard :=
  match amount with
  | .found money => .check label (0 < money.units)
  | _ => .top

def TransferReview.trigger (f : TransferReview) : Guard := .all [
  f.payment.completes f.debt,f.recourse.available f.payment f.debt,
  noEstablishedZero f.payment.amount "Festgestellte Höhe der Gläubigerbefriedigung ist positiv",
  noEstablishedZero f.recourse.amount "Festgestellte Höhe des Innenanspruchs ist positiv"]

def TransferReview.numericCap (f : TransferReview) : Option Money := do
  let payment ← f.payment.amount.value?
  let recourse ← f.recourse.amount.value?
  if payment.unit == recourse.unit && !payment.unit.isEmpty then
    some ⟨min payment.units recourse.units,payment.unit⟩
  else none

def TransferReview.quantified (f : TransferReview) : Guard :=
  let src := recourseTransferSource
  .all [f.trigger,
    (match f.payment.evidence with
     | .earlierDetermination proof => match proof.scopeOfDischarge with
       | .whole => fact src "Der für die bestätigte vollständige Tilgung rechtlich maßgebliche Geldbetrag ist gesondert belegt"
           f.payment.fullDischargeAmountLegallyDetermined
       | _ => .top
     | _ => .top),
    f.payment.amount.checked "Rechtlich erheblicher Befriedigungsbetrag ist offen" [src] fun payment =>
      f.recourse.amount.checked "Ausgleichsbetrag gegen den anderen Gesamtschuldner ist offen" [src] fun recourse =>
        .check "Positiver Befriedigungs- und Ausgleichsbetrag sind in derselben Einheit nachgewiesen"
          (payment.unit == recourse.unit && !payment.unit.isEmpty && 0 < payment.units && 0 < recourse.units)]

structure RequestedEnforcement where
  relation : RelationRef
  advance : String
  exactDebtor : String
  assertion : Occurrence
  affectsFormerCreditorAdversely : Evidence := .unknown
  relatesToTransferredClaimAndExtent : Evidence := .unknown
  afterTransitionAtSharedTime : Evidence := .unknown
  deriving Repr

def RequestedEnforcement.scoped (e : RequestedEnforcement) (f : TransferReview) : Guard := .all [
  f.trigger,
  .check "Geltendmachung betrifft dieselbe Schuld, diesen Ausgleichsschuldner und den maßgeblichen Gläubigerwechsel"
    (e.relation == RelationRef.of f.debt && e.advance == f.payment.paid.name &&
     e.exactDebtor == f.recourse.againstDebtor),
  AssignmentDebtorProtection.precedes f.payment.paid.atTime e.assertion.atTime e.afterTransitionAtSharedTime
    "Geprüfte Geltendmachung folgt dem Gläubigerwechsel" prejudiceSource,
  e.assertion.observed f.debt.asOf "Zur Prüfung konkret eingeordnete Geltendmachung" [prejudiceSource],
  fact prejudiceSource "Antrag oder Begehren bezieht sich auf den tatsächlich übergegangenen Anspruch im geprüften Umfang"
    e.relatesToTransferredClaimAndExtent]

def RequestedEnforcement.prejudicial (e : RequestedEnforcement) (f : TransferReview) : Guard := .all [
  e.scoped f, fact prejudiceSource "Diese Geltendmachung wäre für den bisherigen Gläubiger rechtlich nachteilig"
    e.affectsFormerCreditorAdversely]

def RequestedEnforcement.allowedByNoPrejudice (e : RequestedEnforcement) (f : TransferReview) : Guard := .all [
  e.scoped f, .deny (fact prejudiceSource "Diese Geltendmachung wäre für den bisherigen Gläubiger rechtlich nachteilig"
    e.affectsFormerCreditorAdversely)]

def TransferReview.findings (f : TransferReview) (assertion : Option RequestedEnforcement := none) : List (Branch String) :=
  let subject := f.debt.id ++ " · " ++ f.payment.payer ++ " gegen " ++ f.recourse.againstDebtor
  let time := some f.payment.paid.atTime
  let quantifiedLabel := match f.numericCap with
    | some amount => s!"Die gesetzlich übergehende Teilforderung beträgt {amount.units} {amount.unit}."
    | none => "Der übergehende Teil ist anhand beider rechtlich bestimmten Beträge zu beziffern."
  let exercise := match assertion with
    | none => []
    | some e =>
      [result "426-enforcement-barred-by-prejudice-to-former-creditor" [prejudiceSource] subject
        "Die konkret geprüfte Geltendmachung des gesetzlichen Übergangs darf zum Nachteil des bisherigen Gläubigers nicht erfolgen."
        (e.prejudicial f) (some e.assertion.atTime),
       result "426-enforcement-cleared-by-protection-of-former-creditor" [prejudiceSource] subject
        "Der Schutz des bisherigen Gläubigers sperrt genau diese Geltendmachung nicht."
        (e.allowedByNoPrejudice f) (some e.assertion.atTime)]
  [result "426-creditor-claim-transfers-in-extent-of-recourse-and-satisfaction" [recourseTransferSource] subject
    "Im Umfang tatsächlicher Befriedigung und des bestehenden Ausgleichs geht die Forderung des bisherigen Gläubigers gegen diesen weiteren Gesamtschuldner auf den Leistenden über."
    f.trigger time,
   result "426-extent-of-legal-transfer-quantified" [recourseTransferSource] subject quantifiedLabel f.quantified time] ++ exercise

private def evidenceFromGuard (g : Guard) : Evidence :=
  if g.established then .yes else if g.established false then .no
  else if g.gaps.any (·.evidence == .disputed) then .disputed else .unknown

structure AssignedPrincipalExtent where
  claim : ClaimFrame
  transitionLabel : String
  amount : Money
  claimantProvenanceMatches : Evidence := .unknown
  deriving Repr

def AssignedPrincipalExtent.mapping (x : AssignedPrincipalExtent) (f : TransferReview) : Guard := .all [
  f.quantified,x.claim.scope recourseTransferSource,
  .check "Die übergeleitete Teilforderung erfasst den bezifferten Umfang, genau die Schuld, den Mitschuldner und denselben Aktenhorizont"
    (x.claim.claim.id == f.debt.id && x.claim.claim.debtor == f.recourse.againstDebtor &&
     x.claim.asOf == f.debt.asOf && f.numericCap == some x.amount && !x.transitionLabel.isEmpty),
  fact recourseTransferSource "Die ausgewiesene Forderung oder ihr abgegrenzter Teil entspricht genau dem berechneten Übergangsumfang, mit derselben Hauptschuld und dem bisherigen Gläubiger"
    x.claimantProvenanceMatches]

def TransferReview.succession (f : TransferReview) (x : AssignedPrincipalExtent) : SuccessionFacts :=
  let key : TransferKey := ⟨x.claim.portion,x.transitionLabel,f.debt.creditor,f.payment.payer⟩
  ⟨x.claim,key,f.payment.paid,.jointDebtor
    ⟨key,f.recourse.againstDebtor,f.payment.paid,f.payment.payer,f.payment.payee,f.payment.method,
     evidenceFromGuard (f.payment.completes f.debt)⟩
    (evidenceFromGuard (f.recourse.available f.payment f.debt)),
    x.claimantProvenanceMatches,evidenceFromGuard (x.mapping f)⟩

inductive Construction where
  | inDoubtAfterConstruction (examined : Evidence)
  | differentAgreement (established : Evidence)
  | jointLiabilityProvenOtherwise (established : Evidence)
  | unknown | disputed
  deriving Repr

def Construction.useDefault : Construction → Guard
  | .inDoubtAfterConstruction e => fact commonCommitmentSource "Nach Auslegung bleibt der rechtlich erhebliche Zweifel über die Haftungsform" e
  | .differentAgreement e => fact commonCommitmentSource "Zweifelsregel bleibt nach Prüfung der abweichenden Parteivereinbarung möglich"
      (absentEvidence e)
  | .jointLiabilityProvenOtherwise e => fact commonCommitmentSource "Zweifelsregel bleibt trotz anderweitiger Festlegung der Haftungsform möglich"
      (absentEvidence e)
  | .unknown => question commonCommitmentSource "Ergebnis der Auslegung zur Haftungsform"
  | .disputed => fact commonCommitmentSource "Ergebnis der Auslegung zur Haftungsform ist streitig" .disputed

structure CommonContract where
  id : String
  relation : RelationRef
  signatories : List String
  madeAt : Occurrence
  asOf : Tick
  governingVersion : Evidence := .unknown
  jointlyCommittedByThisAgreement : Evidence := .unknown
  divisiblePerformance : Evidence := .unknown
  liabilityAssessment : Construction := .unknown
  exactRoster : Evidence := .unknown
  deriving Repr

def CommonContract.presumption (c : CommonContract) : Guard :=
  let src := commonCommitmentSource
  .all [.check "Vertrag, Gläubiger, Leistungsinhalt und mindestens zwei verschiedene Verpflichtete sind bezeichnet"
      (!c.id.isEmpty && !c.relation.debt.isEmpty && !c.relation.promised.isEmpty && !c.relation.creditor.isEmpty &&
        c.signatories.eraseDups.length == c.signatories.length &&
        c.signatories.all (fun person => !person.isEmpty && person != c.relation.creditor)),
    .any [.check "Mindestens zwei bezeichnete Verpflichtete gehören zur gemeinsamen Schuld" (2 ≤ c.signatories.length),
      fact src "Weitere gemeinsam Verpflichtete sind noch zu ermitteln" (absentEvidence c.exactRoster)],
    c.madeAt.observed c.asOf "Wirksamer Vertragsschluss zum bezeichneten Leistungsinhalt" [src],
    fact src "Für diesen Vorgang gilt die gepinnte Vorschrift" c.governingVersion,
    fact src "Vertragsinhalt begründet gerade eine gemeinschaftlich übernommene Verpflichtung der bezeichneten Personen"
      c.jointlyCommittedByThisAgreement,
    fact src "Die gemeinsam geschuldete konkrete Leistung ist rechtlich teilbar" c.divisiblePerformance,
    c.liabilityAssessment.useDefault]

def CommonContract.toJointDebt (c : CommonContract) : Option JointDebt :=
  if c.presumption.established then
    some {
      id := c.relation.debt, creditor := c.relation.creditor, debtors := c.signatories,
      performance := c.relation.promised, began := c.madeAt, asOf := c.asOf, pinnedApplies := c.governingVersion,
      rosterComplete := c.exactRoster, eachLiableForWhole := .yes, creditorMayReceiveOnlyOnce := .yes }
  else none

def CommonContract.finding (c : CommonContract) : Branch String :=
  result "427-joint-liability-in-doubt-after-common-contract" [commonCommitmentSource] (c.relation.debt ++ " · " ++ c.id)
    "Die im Vertrag gemeinschaftlich Verpflichteten haften hinsichtlich der teilbaren Leistung im rechtlich festgestellten Zweifel als Gesamtschuldner."
    c.presumption (some c.madeAt.atTime)

/-- The arithmetic output never exceeds either independently determined extent. -/
theorem numericCapDoesNotExceedSatisfactionOrRecourse (f : TransferReview) (paid claim cap : Money)
    (payment : f.payment.amount = .found paid) (recourse : f.recourse.amount = .found claim)
    (result : f.numericCap = some cap) : cap.units ≤ paid.units ∧ cap.units ≤ claim.units := by
  unfold TransferReview.numericCap at result
  rw [payment,recourse] at result
  change (if paid.unit == claim.unit && !paid.unit.isEmpty then
    some ⟨min paid.units claim.units,paid.unit⟩ else none) = some cap at result
  split at result
  · have same := Option.some.inj result
    subst cap
    exact ⟨Nat.min_le_left ..,Nat.min_le_right ..⟩
  · cases result

namespace Examples

private def event (name : String) (t : Tick) : Occurrence := ⟨name,t,.yes⟩
private def commonDebt : JointDebt := {
  id := "Schuld P", creditor := "Tina", debtors := ["Alma","Ines","Ralf"],
  performance := "Werklohn 120 EUR", began := event "Gemeinsame Schuld begründet" 11, asOf := 82,
  pinnedApplies := .yes, rosterComplete := .yes, eachLiableForWhole := .yes, creditorMayReceiveOnlyOnce := .yes }
private def pair : Pair := ⟨"Alma","Ines"⟩
private def relation := RelationRef.of commonDebt
private def equalReview : ContributionReview := ⟨commonDebt,pair,24,.noDifferentDetermination .yes⟩
private def openRoster : ContributionReview := {equalReview with debt := {commonDebt with rosterComplete := .unknown}}
private def unknownArrangement : ContributionReview := {equalReview with rules := .unknown}
private def arrangement : SpecificAllocation := ⟨relation,24,.agreement "Vertrag über die Innenlast I",
  [⟨"Alma",mkRat 2 3⟩,⟨"Ines",mkRat 1 3⟩,⟨"Ralf",0⟩],.yes,.yes⟩
private def otherReview : ContributionReview := ⟨commonDebt,pair,24,.differentlyDetermined arrangement⟩
private def otherButLate : ContributionReview := {otherReview with rules := .differentlyDetermined {arrangement with assessedAt := 35}}
private def failedDistribution : ContributionReview := {otherReview with
  rules := .differentlyDetermined {arrangement with shares := [⟨"Alma",mkRat 2 3⟩,⟨"Ines",mkRat 2 3⟩,⟨"Ralf",0⟩]} }

private def fractionProved (c : ContributionReview) (party : String) (n d : Nat) : Bool :=
  (c.otherQuotaFor party).any fun (part,g) => part == mkRat n d && g.established

theorem equalAllocationAndExactSharesUseSeparateEvidence :
    equalReview.equal.established = true ∧ equalReview.knownEquality.established = true ∧
    openRoster.equal.established = true ∧ openRoster.knownEquality.established = false ∧
    openRoster.knownEquality.established false = false ∧
    otherReview.equal.established false = true ∧ fractionProved otherReview "Ralf" 0 3 = true ∧
    fractionProved otherReview "Alma" 2 3 = true ∧ fractionProved failedDistribution "Alma" 2 3 = false ∧
    otherButLate.equal.established = false ∧ otherButLate.equal.established false = false ∧
    unknownArrangement.equal.established = false ∧ unknownArrangement.equal.established false = false := by decide

private def deficit : UnrecoverableContribution := ⟨relation,"Ines","Innenanspruch E",
  event "Ausgleichsanspruch festgestellt" 38,event "Beitrag nicht erlangbar" 61,.yes,.yes,.yes⟩
private def assignedBurden : BurdenBearer := ⟨relation,deficit.contributionId,61,"Ralf",.yes⟩
private def notJustLate : UnrecoverableContribution := {deficit with legallyUnrecoverableInThisExtent := .no}

private def satisfaction : CreditorSatisfaction := ⟨relation,"Alma","Tina",event "Zahlung und Befriedigung Z" 38,
  .ordinaryPerformance,.found ⟨62,"EUR"⟩,.independent .yes .yes,.unknown⟩
private def stillExpected : CreditorSatisfaction := {satisfaction with
  evidence := .independent .no .unknown }
private def internal : InternalRecourse :=
  ⟨relation,satisfaction.paid.name,"Alma","Ines",38,.found ⟨25,"EUR"⟩,.yes⟩
private def legalTransfer : TransferReview := ⟨commonDebt,satisfaction,internal⟩
private def dischargedPart : MultipleObligors.Satisfaction := ⟨commonDebt.id,"Tilgung T","Tina","Alma",
  satisfaction.paid,.found satisfaction.paid.atTime,.performance,.part 62 "EUR",.yes⟩
private def backedByDischarge : TransferReview := {legalTransfer with payment := {
  satisfaction with evidence := .earlierDetermination dischargedPart } }
private def noncontemporaneousDischarge : TransferReview := {backedByDischarge with payment := {
  satisfaction with evidence := .earlierDetermination {dischargedPart with legalEffectAt := .found 35} } }

private def pursuit : RequestedEnforcement := ⟨relation,satisfaction.paid.name,"Ines",
  event "Geltendmachung mit möglichem Nachteil" 67,.yes,.yes,.unknown⟩

theorem shortfallRequiresActualUnrecoverabilityAndAnotherObligedMember :
    (assignedBurden.bears deficit commonDebt).established = true ∧
    (assignedBurden.bears notJustLate commonDebt).established false = true ∧
    (assignedBurden.bears {deficit with legallyUnrecoverableInThisExtent := .unknown} commonDebt).established false = false ∧
    (({assignedBurden with person := "Ines"} : BurdenBearer).bears deficit commonDebt).established false = true ∧
    (({assignedBurden with isOtherObligedCompensatingDebtor := .no} : BurdenBearer).bears deficit commonDebt).established false = true ∧
    (({assignedBurden with assessedAt := 55} : BurdenBearer).bears deficit commonDebt).established false = true := by decide

theorem statutoryTransferNeedsBothActualSatisfactionAndRecourseAgainstThatMember :
    legalTransfer.trigger.established = true ∧ legalTransfer.quantified.established = true ∧ legalTransfer.numericCap == some ⟨25,"EUR"⟩ ∧
    ({legalTransfer with payment := stillExpected} : TransferReview).trigger.established false = true ∧
    ({legalTransfer with recourse := {internal with canDemandInThisExtentForThisPayment := .no}} : TransferReview).trigger.established false = true ∧
    ({legalTransfer with recourse := {internal with amount := .unknown}} : TransferReview).trigger.established = true ∧
    ({legalTransfer with recourse := {internal with amount := .unknown}} : TransferReview).quantified.established = false ∧
    ({legalTransfer with recourse := {internal with amount := .found ⟨0,"EUR"⟩}} : TransferReview).trigger.established false = true ∧
    ({legalTransfer with recourse := {internal with againstDebtor := "Fremde Person"}} : TransferReview).trigger.established false = true ∧
    ({legalTransfer with recourse := {internal with assessedAt := 36}} : TransferReview).trigger.established false = true := by decide

theorem creditorSatisfactionAdapterPreservesPartyAmountAndOperativeTime :
    backedByDischarge.trigger.established = true ∧ backedByDischarge.quantified.established = true ∧
    ({backedByDischarge with payment := {backedByDischarge.payment with amount := .found ⟨60,"EUR"⟩}}
      : TransferReview).trigger.established false = true ∧
    ({backedByDischarge with payment := {satisfaction with evidence := .earlierDetermination {
      dischargedPart with payingDebtor := "Ralf"}}} : TransferReview).trigger.established false = true ∧
    noncontemporaneousDischarge.trigger.established = false ∧
    noncontemporaneousDischarge.trigger.established false = false := by decide

theorem limitationOnEnforcementDoesNotCancelHistoricalLegalTransfer :
    legalTransfer.trigger.established = true ∧ (pursuit.prejudicial legalTransfer).established = true ∧
    (pursuit.allowedByNoPrejudice legalTransfer).established false = true ∧
    (({pursuit with affectsFormerCreditorAdversely := .no} : RequestedEnforcement).allowedByNoPrejudice legalTransfer).established = true ∧
    (({pursuit with affectsFormerCreditorAdversely := .unknown} : RequestedEnforcement).allowedByNoPrejudice legalTransfer).established false = false ∧
    (({pursuit with exactDebtor := "Ralf"} : RequestedEnforcement).prejudicial legalTransfer).established false = true ∧
    (({pursuit with assertion := event "Geltendmachung vor Zahlung" 32} : RequestedEnforcement).prejudicial legalTransfer).established false = true := by decide

private def exactClaim : AssignedPrincipalExtent := ⟨
  ⟨⟨⟨"Schuld P","Werkvertrag P","Ines","Tina"⟩,.part "Ausgleichsteil bis 25 EUR"⟩,82,.yes,.yes⟩,
  "Gesetzlicher Wechsel nach Befriedigung Z",⟨25,"EUR"⟩,.yes⟩

theorem computedTransitionCarriesTheSameClaimExtentIntoSection412 :
    ((legalTransfer.succession exactClaim).corresponding .section404).established = true ∧
    ((legalTransfer.succession exactClaim).corresponding .section405).established false = true ∧
    ((legalTransfer.succession {exactClaim with amount := ⟨26,"EUR"⟩}).corresponding .section404).established false = true ∧
    ((({legalTransfer with payment := stillExpected} : TransferReview).succession exactClaim).corresponding
      .section404).established false = true := by decide

private def contract : CommonContract := ⟨"Werkvertrag P",relation,commonDebt.debtors,commonDebt.began,82,.yes,.yes,.yes,
  .inDoubtAfterConstruction .yes,.yes⟩

theorem commonContractDefaultDoesNotFollowFromDocumentOrDivisibilityAlone :
    contract.presumption.established = true ∧
    (contract.toJointDebt.any (fun debt => (debt.scope 24 commonCommitmentSource).established)) = true ∧
    ({contract with jointlyCommittedByThisAgreement := .no} : CommonContract).presumption.established false = true ∧
    ({contract with divisiblePerformance := .no} : CommonContract).presumption.established false = true ∧
    ({contract with liabilityAssessment := .differentAgreement .yes} : CommonContract).presumption.established false = true ∧
    ({contract with liabilityAssessment := .differentAgreement .no} : CommonContract).presumption.established false = false ∧
    ({contract with liabilityAssessment := .unknown} : CommonContract).presumption.established = false ∧
    ({contract with signatories := ["Alma","Alma"]} : CommonContract).presumption.established false = true := by decide

private def demo (id description : String) (branches : List (Branch String)) : PackageCase :=
  ⟨"JD-" ++ id,description,branches,some commonDebt.asOf,[],[]⟩
private def allocationCase (id description : String) (c : ContributionReview) : PackageCase := demo id description c.findings
private def lossCase (id description : String) (f : UnrecoverableContribution) (p : BurdenBearer := assignedBurden) : PackageCase :=
  demo id description [shortfallRule commonDebt f p]
private def transferCase (id description : String) (f : TransferReview) (enforcement : Option RequestedEnforcement := none) : PackageCase :=
  demo id description (f.findings enforcement)
private def contractCase (id description : String) (c : CommonContract) : PackageCase := demo id description [c.finding]

def cases : List PackageCase := [
  allocationCase "AUSGLEICH-GLEICH" "Drei benannte Gesamtschuldner sind untereinander zu gleichen Teilen verpflichtet. Die Regel gilt unabhängig von voller Gläubigerbefriedigung." equalReview,
  allocationCase "GLEICH-BEI-OFFENER-LISTE" "Zwei belegte Gesamtschuldner unterliegen der Gleichverteilung. Die gesamte Zahl der Beteiligten bleibt für die exakte Quote offen." openRoster,
  allocationCase "SONDERBESTIMMUNG" "Eine konkret nachgewiesene Bestimmung setzt die Anteile 2/3, 1/3 und 0 fest." otherReview,
  allocationCase "SONDERBESTIMMUNG-NULLQUOTE" "Ein persönlich gesamtschuldender Beteiligter ist nach der konkret belegten Innenbestimmung von Beiträgen frei." {otherReview with pair := ⟨"Ralf","Ines"⟩},
  allocationCase "SONDERBESTIMMUNG-FREMDER-ZEITPUNKT" "Eine besondere Bestimmung ist für einen anderen späteren Zeitpunkt dokumentiert. Ihre Geltung hier bleibt offen." otherButLate,
  allocationCase "SONDERBESTIMMUNG-SUMME-INKONSISTENT" "Die fallbezogene Sonderbestimmung ist belegt, die ihr zugeschriebenen Quoten überschreiten insgesamt die ganze Leistung." failedDistribution,
  allocationCase "VERTEILUNGSABREDE-OFFEN" "Ob eine abweichende Bestimmung für dieses Innenverhältnis besteht, bleibt offen." unknownArrangement,
  lossCase "AUSFALL-NICHT-ERLANGBAR" "Der geprüfte Innenbeitrag von Ines ist nach dem Fallbefund nicht erlangbar. Ralf ist anderer Ausgleichspflichtiger." deficit,
  lossCase "BEITRAG-NUR-ZU-SPAET" "Bei verspätetem, aber nach der Prüfung erlangbarem Beitrag trägt der geprüfte Ausfalltatbestand nicht." notJustLate,
  lossCase "AUSFALL-OFFEN" "Der Beitrag ist rechtlich geschuldet. Seine Erlangbarkeit ist ungeklärt." {deficit with legallyUnrecoverableInThisExtent := .unknown},
  lossCase "AUSFALL-TRAEGER-SELBST" "Die bezeichnete Person ist gerade diejenige, deren Beitrag ausfällt." deficit {assignedBurden with person := "Ines"},
  lossCase "AUSFALL-NICHT-PFLICHTIG" "Der andere Gesamtschuldner schuldet nach den geprüften Innenregeln gerade keinen Ausgleich." deficit {assignedBurden with isOtherObligedCompensatingDebtor := .no},
  transferCase "TILGUNGSBELEG-UND-INNENAUSGLEICH" "Der Tilgungsnachweis aus § 422 erfasst denselben tatsächlich befriedigenden Vorgang, die Beteiligten und den Teilbetrag." backedByDischarge,
  transferCase "TILGUNGSBELEG-MIT-ANDERER-WIRKUNGSZEIT" "Der Tilgungsbeleg ist positiv, weist aber einen vom tatsächlichen Vorgang abweichenden rechtlichen Wirkungsbeginn aus. Der § 426-Übergangszeitpunkt bleibt offen." noncontemporaneousDischarge,
  transferCase "ZAHLUNG-UND-INNENAUSGLEICH" "Tina wird durch Alma in Höhe von 62 EUR befriedigt. Alma kann wegen der Zahlung 25 EUR von Ines fordern." legalTransfer,
  transferCase "INNENAUSGLEICH-HOEHER-ALS-ZAHLUNG" "In der konkret geprüften Forderungslage wird der Übergang zusätzlich durch nur 17 EUR Befriedigung begrenzt." {legalTransfer with payment := {satisfaction with amount := .found ⟨17,"EUR"⟩}},
  transferCase "BLOSS-BEREIT-LEISTUNG" "Die Bereitschaft zur Leistung wurde dokumentiert. Die Befriedigung blieb aus." {legalTransfer with payment := stillExpected},
  transferCase "KEIN-INNENANSPRUCH" "Die Befriedigung ist belegt, ein Anspruch gegen den untersuchten Mitschuldner besteht im bezeichneten Umfang ausdrücklich nicht." {legalTransfer with recourse := {internal with canDemandInThisExtentForThisPayment := .no}},
  transferCase "INNENBETRAG-OFFEN" "Ausgleich besteht ausweislich des Rechtsbefunds, seine Höhe ist offen." {legalTransfer with recourse := {internal with amount := .unknown}},
  transferCase "INNENBETRAG-NULL" "Die Bezifferung ergibt für die betrachtete Forderung einen Nullbetrag." {legalTransfer with recourse := {internal with amount := .found ⟨0,"EUR"⟩}},
  transferCase "ANDERER-MITSCHULDNER" "Die Person ist nach der vollständig erhobenen Liste kein Mitschuldner." {legalTransfer with recourse := {internal with againstDebtor := "Fremde Person"}},
  transferCase "NACHTEIL-TROTZ-UEBERGANG" "Der gesetzliche Übergang ist eingetreten. Die bezeichnete Geltendmachung würde die Restforderung der früheren Gläubigerin beeinträchtigen." legalTransfer (some pursuit),
  transferCase "KEIN-NACHTEIL" "Der geprüfte Nachteil für die frühere Gläubigerin ist ausdrücklich ausgeschlossen." legalTransfer (some {pursuit with affectsFormerCreditorAdversely := .no}),
  transferCase "NACHTEIL-OFFEN" "Die Auswirkung der konkreten Geltendmachung auf die verbliebenen Rechte der früheren Gläubigerin ist offen." legalTransfer (some {pursuit with affectsFormerCreditorAdversely := .unknown}),
  transferCase "GELTENDMACHUNG-VOR-UEBERGANG" "Die bezeichnete Geltendmachung erfolgte vor der Befriedigung und damit vor dem geprüften Übergang." legalTransfer (some {pursuit with assertion := event "Frühere Geltendmachung" 32}),
  demo "UEBERGANG-VERWEIS-404" "Die konkret bezifferte gesetzliche Überleitung gelangt als dieselbe Forderungsakte in § 412."
    (legalTransfer.findings ++ [(legalTransfer.succession exactClaim).finding .section404]),
  contractCase "GEMEINSAMER-VERTRAG" "Gemeinsame Verpflichtung zu einer teilbaren Leistung mit nach Auslegung verbleibendem Zweifel über die Haftungsform." contract,
  contractCase "NUR-GLEICHE-URKUNDE" "Die gleichlautende Vertragsurkunde belegt nach dem Fallbefund getrennt übernommene Pflichten." {contract with jointlyCommittedByThisAgreement := .no},
  contractCase "UNTEILBARER-VERTRAG" "Die gemeinsam übernommene Leistung ist unteilbar. Die Rechtsfrage des § 431 hat einen eigenen Weg." {contract with divisiblePerformance := .no},
  contractCase "VERTRAGLICH-ANDERE-HAFTUNG" "Die Auslegung ergibt eine andere Haftungsform." {contract with liabilityAssessment := .differentAgreement .yes},
  contractCase "VERTRAGSAUSLEGUNG-OFFEN" "Ein Ergebnis der Auslegung zum verbleibenden Zweifel wird noch nicht belegt." {contract with liabilityAssessment := .unknown},
  contractCase "DOPPELTE-PERSONENLISTE" "Zwei identische Einträge bezeichnen nur eine Person." {contract with signatories := ["Alma","Alma"]} ]

end Examples

def package : Package where
  id := "joint-debtor-contribution"
  title := "Gesamtschuldnerausgleich, gesetzlicher Forderungsübergang und gemeinschaftliche Verpflichtung"
  cases := Examples.cases

end GermanLegalLean.BGB.JointDebtorContribution
