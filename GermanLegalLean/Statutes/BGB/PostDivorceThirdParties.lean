import GermanLegalLean.Statutes.BGB.PostDivorceCapacity

namespace GermanLegalLean.BGB.PostDivorceThirdParties

open FamilySupport
open PostDivorceCare (ClaimKey Review)
open PostDivorceNeed (AmountContext)
open MarriageImpediments (Key)
open KinshipAndParentage (Event)

abbrev communitySource := "bgb.1583.1.corresponding-community-property-as-obligors-own-on-remarriage"
abbrev needyBothSource := "bgb.1583.1.corresponding-shared-property-support-when-both-have-needy-claimants"
abbrev spouseSource := "bgb.1584.1.former-spouse-liable-before-creditors-relatives"
abbrev relativesSource := "bgb.1584.2.relatives-come-first-to-extent-former-spouse-unable-to-pay"
abbrev replacementSource := "bgb.1584.3.corresponding-replacement-where-domestic-enforcement-blocked"
abbrev transferSource := "bgb.1584.3.corresponding-claim-passes-to-relative-paying-in-substitution"
abbrev disadvantageSource := "bgb.1584.3.transferred-claim-may-not-be-asserted-to-creditors-disadvantage"

structure RemarriageCommunity where
  priorSupport : ClaimKey
  newMarriage : Key
  newlyMarriedTo : String
  wedding : Event
  sameCommunity : String
  assessedAt : Tick
  actualLegallyValidRemarriageOfDebtor : Evidence := .unknown
  marriedInThisSpecificCommunityAtReview : Evidence := .unknown
  formerDivorcePrecedesNewWeddingWithinSameTick : Evidence := .unknown
  deriving Repr

def RemarriageCommunity.applies (c : RemarriageCommunity) (r : Review) : Guard :=
  if c.priorSupport != r.key || c.assessedAt != r.claimedAt then
    gap communitySource "Die Wiederheirat und Gütergemeinschaft gehören zu genau diesem Unterhaltsverpflichteten und Zeitpunkt"
  else .all [r.scope communitySource,
    .check "Die konkrete andere Ehe besteht zwischen dem Verpflichteten und einer von den früheren Ehegatten verschiedenen Person"
      (c.newMarriage.marriage != r.key.marriage.marriage && !c.newMarriage.marriage.isEmpty &&
        !c.sameCommunity.isEmpty && !c.newlyMarriedTo.isEmpty && !r.key.marriage.contains c.newlyMarriedTo &&
        c.newMarriage.contains c.newlyMarriedTo && c.newMarriage.contains r.key.debtor &&
        c.newMarriage.first != c.newMarriage.second),
    c.wedding.byCutoff communitySource "Die Wiederheirat ist bis zur Prüfung tatsächlich erfolgt" r.claimedAt,
    fact communitySource "Die konkret bezeichnete Wiederheirat ist rechtlich wirksame Ehe des Unterhaltsverpflichteten"
      c.actualLegallyValidRemarriageOfDebtor,
    fact communitySource "Der Verpflichtete lebt in genau dieser neuen Ehe noch in der bezeichneten Gütergemeinschaft"
      c.marriedInThisSpecificCommunityAtReview,
    match c.wedding.time,r.ruling.legallyEffectiveFinality.time with
    | some w,some divorced =>
      if w == divorced then fact communitySource "Die Rechtskraft der früheren Scheidung liegt innerhalb derselben Zeitmarke vor der Wiederheirat"
        c.formerDivorcePrecedesNewWeddingWithinSameTick
      else .check "Die Wiederheirat folgt der Rechtskraft der früheren gerichtlichen Scheidung" (divorced < w)
    | _,_ => gap communitySource "Zeitliches Verhältnis von früherer Scheidung und neuer Eheschließung ist rechtlich zugeordnet"]

structure SharedEstateAssessment where
  context : AmountContext
  community : String
  wholeEstateCents : Nat
  relevantValueOfAllJointAssetsLegallyMeasured : Evidence := .unknown
  deriving Repr

def SharedEstateAssessment.usable (a : SharedEstateAssessment) (c : RemarriageCommunity) (r : Review) : Guard :=
  if !a.context.equalsCase r || a.community != c.sameCommunity then
    gap communitySource "Der bezifferte Gesamtgutsbestand betrifft die nachgewiesene neue Gütergemeinschaft zum gleichen Leistungszeitpunkt"
  else .all [c.applies r,
    fact communitySource "Der für den Unterhalt rechtlich maßgebliche Wert des gesamten Gesamtguts ist am geprüften Zeitpunkt beziffert"
      (PostDivorceNeed.trueOrOpen a.relevantValueOfAllJointAssetsLegallyMeasured)]

def SharedEstateAssessment.includedCents (a : SharedEstateAssessment) (c : RemarriageCommunity) (r : Review) : Option Nat :=
  if (a.usable c r).established then some a.wholeEstateCents else none

def RemarriageCommunity.rules (c : RemarriageCommunity) (r : Review) (a : Option SharedEstateAssessment := none) : List (Branch String) :=
  let n := a.bind (·.includedCents c r)
  let result := match n with
    | some cents => s!"Für diese Unterhaltsbemessung ist der bestätigt bewertete Gesamtgutsbestand von {cents} Cent dem Verpflichteten zuzurechnen."
    | none => "Der unterhaltsrechtlich zu berücksichtigende Gesamtgutsbestand ist bestimmt beziffert."
  [emit "post-divorce-community-assets-on-remarriage-are-treated-as-if-belonging-to-obligor" r.key.portion
      "Für den nachehelichen Unterhalt gilt das Gesamtgut der nachgewiesenen neuen Gütergemeinschaft so, als gehörte es dem Verpflichteten."
      [communitySource] (c.applies r) (some r.claimedAt),
   emit "post-divorce-entire-remarriage-estate-amount" r.key.portion result [communitySource]
      (.all [c.applies r, match a with
        | some input => input.usable c r
        | none => gap communitySource "Der dem geschiedenen Ehegatten unterhaltsrechtlich zugeordnete Gesamtbestand ist für diese Frage beziffert"])
       (some r.claimedAt)]

inductive DirectLine where
  | descendant (degree : Nat)
  | ascendant (degree : Nat)
  deriving Repr

def DirectLine.knownPositiveDegree : DirectLine → Bool
  | .descendant n | .ascendant n => 0 < n

structure NeedOnBothSides where
  context : AmountContext
  pool : String
  otherCreditor : String
  debtorOfOtherClaim : String
  relation : DirectLine
  relationshipToNewSpouseLegallyEstablished : Evidence := .unknown
  otherRelativeActuallyNeedsSupportUnderApplicableLaw : Evidence := .unknown
  oldSpouseActuallyNeedsSupportUnderApplicableLaw : Evidence := .unknown
  analogousRelationshipComparisonLegallyCorresponds : Evidence := .unknown
  deriving Repr

def NeedOnBothSides.qualified (n : NeedOnBothSides) (c : RemarriageCommunity) (r : Review) : Guard :=
  if !n.context.equalsCase r || n.pool != c.sameCommunity then
    gap needyBothSource "Die gleichzeitig vorliegenden Unterhaltsansprüche werden aus demselben konkret bezeichneten Gesamtgut geprüft"
  else .all [c.applies r,
    .check "Der konkret bezeichnete andere Bedürftige gehört zur Unterhaltsseite des neuen Ehegatten und ist von den beteiligten Ehegatten verschieden"
      (n.debtorOfOtherClaim == c.newlyMarriedTo && !n.otherCreditor.isEmpty &&
        !c.newMarriage.contains n.otherCreditor && !r.key.marriage.contains n.otherCreditor),
    .check "Das für den anderen Anspruch geprüfte Verwandtschaftsverhältnis ist in seiner gesetzlichen Richtung und seinem Grad bezeichnet"
      n.relation.knownPositiveDegree,
    fact needyBothSource "Der andere Bedürftige ist in dem konkreten gesetzlichen Verhältnis mit dem neuen Ehegatten verwandt"
      n.relationshipToNewSpouseLegallyEstablished,
    fact needyBothSource "Der bedürftige Angehörige hat in genau diesem Zeitraum den maßgeblichen Unterhaltsanspruch"
      n.otherRelativeActuallyNeedsSupportUnderApplicableLaw,
    fact needyBothSource "Die frühere Eheperson ist im konkret geprüften Umfang zugleich rechtlich unterhaltsbedürftig"
      n.oldSpouseActuallyNeedsSupportUnderApplicableLaw,
    fact needyBothSource "Der gemeinsame Bemessungsvergleich nach dem jeweils einschlägigen Unterhaltsverhältnis ist in der entsprechenden Anwendung rechtlich zugeordnet"
      n.analogousRelationshipComparisonLegallyCorresponds]

def NeedOnBothSides.rule (n : NeedOnBothSides) (c : RemarriageCommunity) (r : Review) : Branch String :=
  emit "post-divorce-remarriage-joint-estate-maintenance-both-sides" n.pool
    "Für Unterhalt aus dem konkret geprüften Gesamtgut wird für beide Bedürftigen das jeweilige rechtlich maßgebliche Unterhaltsverhältnis gegenüber beiden Ehegatten zugrunde gelegt."
    [communitySource,needyBothSource] (n.qualified c r) (some r.claimedAt)

structure QualifyingRelative where
  context : AmountContext
  person : String
  kinship : DirectLine
  verifiedRelativeOfTheMaintenanceCreditor : Evidence := .unknown
  relativeHasThisStatutorySupportDutyForTheClaimedPortion : Evidence := .unknown
  deriving Repr

def QualifyingRelative.scope (a : QualifyingRelative) (r : Review) (source : String) : Guard :=
  if !a.context.equalsCase r then gap source "Auf den konkret bezeichneten Verwandten wird für denselben Unterhalt und Zahlungszeitraum zurückgegriffen"
  else .all [
    .check "Die andere Person ist von unterhaltsberechtigter und verpflichteter früherer Eheperson verschieden"
      (!a.person.isEmpty && !r.key.marriage.contains a.person),
    .check "Rechtlich einschlägiges Verwandtschaftsverhältnis ist nach Richtung und Grad bestimmt" a.kinship.knownPositiveDegree,
    fact source "Die konkret bezeichnete Person ist Verwandter genau des Unterhaltsberechtigten"
      a.verifiedRelativeOfTheMaintenanceCreditor,
    fact source "Der Verwandte ist im konkret geprüften Umfang gesetzlich zur Unterhaltsleistung verpflichtet"
      a.relativeHasThisStatutorySupportDutyForTheClaimedPortion]

structure AmountsForPriority where
  context : AmountContext
  needCents : Nat
  payableByFormerCents : Nat
  bothAmountsLegallyEstablishedForThisExtent : Evidence := .unknown
  deriving Repr

inductive PriorityEvidence where
  | given (a : AmountsForPriority)
  | fromEquitablePayment (m : PostDivorceCapacity.MeansReview) (adjustment : PostDivorceCapacity.EquitablePortion)
  | unknown | disputed
  deriving Repr

def PriorityEvidence.amounts (a : PriorityEvidence) (r : Review) : Guard × Option (Nat × Nat) :=
  match a with
  | .given q =>
    if !q.context.equalsCase r then
      (gap relativesSource "Bedarf und Leistungsfähigkeit gehören zu demselben Teil derselben Unterhaltsbeziehung",none)
    else
      let tested := fact relativesSource "Der Bedarf und der durch die frühere Eheperson zu deckende Teil sind rechtlich bestätigt"
        (PostDivorceNeed.trueOrOpen q.bothAmountsLegallyEstablishedForThisExtent)
      if !tested.established then (tested,none)
      else if q.needCents < q.payableByFormerCents then
        (fact relativesSource "Der behauptete vorrangige Anteil der früheren Eheperson übersteigt den bestätigten Bedarf" .disputed,none)
      else (tested,some (q.needCents,q.payableByFormerCents))
  | .fromEquitablePayment m a =>
    let tested := a.measured m r
    match m.measured,a.amountCents m r with
    | some former,some cents =>
      if (former.measured r).established then
        (.all [tested,former.measured r],some (former.supportOwedBeforeThisLimitationCents,cents))
      else (gap relativesSource "Der vor der Leistungsfähigkeitsgrenze geschuldete Bedarf ist rechtlich beziffert",none)
    | _,_ => (.all [tested,gap relativesSource "Die Grenze nach § 1581 und die gesetzlich geschuldete volle Leistung sind beziffert"],none)
  | .unknown => (gap relativesSource "Bedarf und die nachgewiesene Höhe der Leistungsfähigkeit sind bezüglich genau dieses Umfangs bestimmt",none)
  | .disputed => (fact relativesSource "Bedarf oder Leistungsfähigkeit für denselben Unterhaltsanteil sind streitig" .disputed,none)

structure PriorityReview where
  context : AmountContext
  relative : QualifyingRelative
  spouseDutyInSamePortionLegallyEstablished : Evidence := .unknown
  priority : PriorityEvidence := .unknown
  formerSpouseCapableForPositivePortion : Evidence := .unknown
  formerSpouseIncapableForPositivePortion : Evidence := .unknown
  deriving Repr

def PriorityReview.scope (p : PriorityReview) (r : Review) : Guard :=
  if !p.context.equalsCase r then gap spouseSource "Vorrang und Subsidiarität werden für diese geschiedenen Ehegatten und den konkreten Anspruchsteil beurteilt"
  else .all [r.scope spouseSource,p.relative.scope r relativesSource,
    fact spouseSource "Der Anspruch gegen die frühere Eheperson besteht nach dem Unterhaltsgrund im betrachteten Umfang"
      p.spouseDutyInSamePortionLegallyEstablished]

private def confirmsPositiveAmount (e : Evidence) (n : Nat) : Bool :=
  match e with
  | .yes => 0 < n
  | .no => n == 0
  | .disputed => false
  | .unknown => true

def PriorityReview.paidPortions (p : PriorityReview) (r : Review) : Option (Nat × Nat) :=
  if !(p.scope r).established then none
  else (p.priority.amounts r).2.bind fun (total,spouse) =>
    let uncovered := total - spouse
    if confirmsPositiveAmount p.formerSpouseCapableForPositivePortion spouse &&
        confirmsPositiveAmount p.formerSpouseIncapableForPositivePortion uncovered then
      some (spouse,uncovered)
    else none

def PriorityReview.qualitativePortion (p : PriorityReview) (r : Review) (former : Bool) : Guard :=
  let (measured,parts) := p.priority.amounts r
  let source := if former then spouseSource else relativesSource
  let sign := if former then p.formerSpouseCapableForPositivePortion else p.formerSpouseIncapableForPositivePortion
  let label := if former then "Die frühere Eheperson kann einen konkret zugeordneten positiven Anteil des Unterhalts leisten"
    else "Ein konkret zugeordneter positiver Anteil ist durch die frühere Eheperson wegen fehlender Leistungsfähigkeit nicht zu decken"
  .all [p.scope r,
    if measured.gaps.any (·.evidence == .disputed) then measured
    else match parts with
    | some (total,spouse) =>
      let value := if former then spouse else total - spouse
      if confirmsPositiveAmount sign value then .all [measured,.check label (0 < value)]
      else fact source "Die bezifferten Beträge und der eigenständig beurteilte Teil der Leistungsfähigkeit widersprechen sich" .disputed
    | none => fact source label sign]

def PriorityReview.formerGoesFirstForSome (p : PriorityReview) (r : Review) : Guard :=
  p.qualitativePortion r true

def PriorityReview.relativeGoesFirstForSome (p : PriorityReview) (r : Review) : Guard :=
  p.qualitativePortion r false

def PriorityReview.rules (p : PriorityReview) (r : Review) : List (Branch String) :=
  let parts := p.paidPortions r
  let first := match parts with
    | some (n,_) => s!"Die geschiedene Eheperson haftet mit {n} Cent in diesem Umfang vor dem Verwandten des Berechtigten."
    | none => "Die geschiedene Eheperson haftet im nachweislich leistbaren Umfang vor dem Verwandten."
  let other := match parts with
    | some (_,n) => s!"Für {n} Cent, in deren Umfang die geschiedene Eheperson nicht leistungsfähig ist, haftet der konkret verpflichtete Verwandte zuerst."
    | none => "Für den nachweislich ungedeckten Teil haftet der Verwandte vor der geschiedenen Eheperson."
  [emit "post-divorce-former-spouses-liability-precedes-relatives-to-extent-capable" r.key.portion first
      [spouseSource,relativesSource] (p.formerGoesFirstForSome r) (some r.claimedAt),
   emit "post-divorce-relatives-first-to-extent-former-spouse-not-capable" r.key.portion other
      [spouseSource,relativesSource] (p.relativeGoesFirstForSome r) (some r.claimedAt)]

inductive ProceedingObstacle where
  | excluded (legallyImpossibleInGermany : Evidence)
  | substantiallyHindered (legallySubstantialInGermany : Evidence)
  | noneEstablished
  | unknown | disputed
  deriving Repr

def ProceedingObstacle.applies : ProceedingObstacle → Guard
  | .excluded e => fact replacementSource "Die Rechtsverfolgung gegen die geschiedene Eheperson ist im Inland ausgeschlossen" e
  | .substantiallyHindered e => fact replacementSource "Die Rechtsverfolgung gegen die geschiedene Eheperson ist im Inland erheblich erschwert" e
  | .noneEstablished => .bottom
  | .unknown => gap replacementSource "Ein rechtlich erheblicher Ausschluss oder eine erhebliche Erschwerung der Rechtsverfolgung im Inland ist überprüft"
  | .disputed => fact replacementSource "Die inländischen Möglichkeiten der Rechtsverfolgung sind streitig" .disputed

structure ReplacementReview where
  context : AmountContext
  claimedAgainst : String
  eligibleRelative : String
  firstRelevantAt : Event
  obstacle : ProceedingObstacle
  laterLiabilityAppliesInThisProceduralSituation : Evidence := .unknown
  deriving Repr

def ReplacementReview.owed (s : ReplacementReview) (p : PriorityReview) (r : Review) : Guard :=
  if !s.context.equalsCase r || s.claimedAgainst != r.key.debtor || s.eligibleRelative != p.relative.person then
    gap replacementSource "Die betroffene Rechtsverfolgung und der nachrückende Verwandte gehören zu genau diesem Unterhaltsanteil"
  else .all [p.formerGoesFirstForSome r,
    s.firstRelevantAt.byCutoff replacementSource "Das konkret geprüfte Hindernis der Rechtsverfolgung ist zum maßgeblichen Zeitpunkt eingetreten"
      r.claimedAt,
    s.obstacle.applies,
    fact replacementSource "Diese rechtlich erfasste Erschwerung begründet im betreffenden Umfang die entsprechende Ersatzhaftung des zugeordneten Verwandten"
      s.laterLiabilityAppliesInThisProceduralSituation]

structure RelativePayment where
  context : AmountContext
  paidBy : String
  receivedBy : String
  originalObligor : String
  paid : Event
  creditedToTheConcreteSubstituteClaimCents : Option Nat := none
  positiveQualifiedPerformanceIndependentlyEstablished : Evidence := .unknown
  actuallyPerformedUnderThisReplacementDuty : Evidence := .unknown
  amountLegallyAttributedToThisSpecificObligation : Evidence := .unknown
  paidAfterTheObstacleWithinSameTick : Evidence := .unknown
  deriving Repr

def RelativePayment.transfers (x : RelativePayment) (s : ReplacementReview) (p : PriorityReview) (r : Review) : Guard :=
  if !x.context.equalsCase r || x.paidBy != p.relative.person || x.receivedBy != r.key.creditor || x.originalObligor != r.key.debtor then
    gap transferSource "Leistung, ursprünglicher Unterhaltsschuldner und der tatsächlich leistende Verwandte betreffen denselben Anspruchsteil"
  else .all [s.owed p r,
    x.paid.byCutoff transferSource "Die konkrete Unterhaltsleistung des ersatzhaftenden Verwandten ist tatsächlich erbracht" r.claimedAt,
    fact transferSource "Die konkret bewirkte Leistung ist nachweislich Unterhalt aus der bezeichneten Ersatzhaftung"
      x.actuallyPerformedUnderThisReplacementDuty,
    (if x.positiveQualifiedPerformanceIndependentlyEstablished == .disputed ||
      (x.amountLegallyAttributedToThisSpecificObligation == .yes &&
        x.creditedToTheConcreteSubstituteClaimCents.any (fun n => !confirmsPositiveAmount x.positiveQualifiedPerformanceIndependentlyEstablished n)) then
       fact transferSource "Der beurteilte Grund einer positiven Ersatzleistung und die bestätigten Betragswerte widersprechen sich" .disputed
     else .any [
       fact transferSource "Eine positive, diesem Unterhalt zugeordnete Ersatzleistung ist dem Grunde nach festgestellt"
         x.positiveQualifiedPerformanceIndependentlyEstablished,
       if x.amountLegallyAttributedToThisSpecificObligation == .yes then
         match x.creditedToTheConcreteSubstituteClaimCents with
         | some cents => .check "Die zugeordnete Ersatzleistung ist tatsächlich positiv beziffert" (0 < cents)
         | none => gap transferSource "Eine positive Ersatzleistung ist im konkreten Fall nachgewiesen"
       else gap transferSource "Die positive Höhe der tatsächlich erbrachten Ersatzleistung bleibt zu klären"]),
    (match s.firstRelevantAt.time,x.paid.time with
     | some obstacle,some paid =>
       if obstacle == paid then fact transferSource "Das Hindernis lag innerhalb derselben Marke schon vor der Zahlung vor"
         x.paidAfterTheObstacleWithinSameTick
       else .check "Der konkrete Ersatzunterhalt ist nach Eintritt des Hindernisses gezahlt worden" (obstacle < paid)
     | _,_ => gap transferSource "Ersatzleistung und Hindernis der Rechtsverfolgung sind zeitlich zugeordnet")]

def RelativePayment.measuredTransfer (x : RelativePayment) (s : ReplacementReview) (p : PriorityReview) (r : Review) : Guard :=
  .all [x.transfers s p r,
    match x.creditedToTheConcreteSubstituteClaimCents,p.paidPortions r with
    | some paid,some (former,_) => .all [
      fact transferSource "Der rechtlich auf den konkret übergehenden Anspruch entfallende Teilbetrag ist beziffert"
        (PostDivorceNeed.trueOrOpen x.amountLegallyAttributedToThisSpecificObligation),
      if x.amountLegallyAttributedToThisSpecificObligation == .yes && former < paid then
        fact transferSource "Der als übergehend bezeichnete Betrag übersteigt den konkret vorrangigen Anspruch" .disputed
      else .top]
    | _,_ => gap transferSource "Zahlungsanteil und Umfang des früheren vorrangigen Unterhaltsanspruchs sind für die Bezifferung festgestellt"]

def RelativePayment.passedCents (x : RelativePayment) (s : ReplacementReview) (p : PriorityReview) (r : Review) : Option Nat :=
  if (x.measuredTransfer s p r).established then x.creditedToTheConcreteSubstituteClaimCents else none

structure SubsequentAssertion where
  context : AmountContext
  holder : String
  actsAgainst : String
  atTime : Tick
  assertingThisTransferredClaim : Event
  harmsTheOriginalMaintenanceCreditor : Evidence := .unknown
  followsTransferWithinSameTick : Evidence := .unknown
  deriving Repr

def SubsequentAssertion.allowed (v : SubsequentAssertion) (x : RelativePayment) (s : ReplacementReview) (p : PriorityReview) (r : Review) : Guard :=
  if !v.context.equalsCase r || v.atTime != r.claimedAt || v.holder != x.paidBy || v.actsAgainst != r.key.debtor then
    gap disadvantageSource "Die konkrete Geltendmachung betrifft genau den übergegangenen Anspruch und dieselben Parteien"
  else .all [x.transfers s p r,
    v.assertingThisTransferredClaim.byCutoff disadvantageSource "Der gesetzliche Übergang wird zum maßgeblichen Zeitpunkt tatsächlich geltend gemacht"
      r.claimedAt,
    (match v.assertingThisTransferredClaim.time,x.paid.time with
     | some claimed,some paid =>
       if claimed == paid then
         fact disadvantageSource "Die Geltendmachung erfolgt innerhalb der gemeinsamen Marke nach dem Übergang durch die Leistung"
           v.followsTransferWithinSameTick
       else .check "Die Geltendmachung folgt zeitlich auf die zugeordnete Ersatzleistung" (paid < claimed)
     | _,_ => gap disadvantageSource "Ersatzleistung und Geltendmachung sind zeitlich verbunden"),
    .deny (fact disadvantageSource "Die konkrete Geltendmachung würde den ursprünglichen Unterhaltsberechtigten benachteiligen"
      v.harmsTheOriginalMaintenanceCreditor)]

def ReplacementReview.rules (s : ReplacementReview) (p : PriorityReview) (r : Review)
    (payment : Option RelativePayment := none) (assertion : Option SubsequentAssertion := none) : List (Branch String) :=
  let title := match payment.bind (·.passedCents s p r) with
    | some cents => s!"Durch die konkrete Ersatzleistung gehen {cents} Cent der bezeichneten Forderung auf den zahlenden Verwandten über."
    | none => "Der Umfang des Forderungsübergangs ist konkret beziffert."
  [emit "post-divorce-relatives-replace-former-spouse-after-obstacle-to-enforcement" r.key.portion
      "Die rechtlich qualifizierte inländische Rechtsverfolgungslage löst eine Ersatzhaftung des nachrangig haftenden Verwandten aus."
      [replacementSource] (s.owed p r) s.firstRelevantAt.time,
   emit "post-divorce-relative-who-pays-receives-claim-in-that-extent" r.key.portion
      "Die bezeichnete Forderung geht im Umfang der tatsächlich zugeordneten Ersatzleistung auf den zahlenden Verwandten über."
      [transferSource,replacementSource]
      (match payment with
       | some a => a.transfers s p r
       | none => gap transferSource "Eine tatsächlich zugeordnete positive Ersatzleistung ist belegt")
      (payment.bind (·.paid.time)),
   emit "post-divorce-quantified-transfer-to-relative-who-pays" r.key.portion title [transferSource,replacementSource]
      (match payment with
       | some a => a.measuredTransfer s p r
       | none => gap transferSource "Die Ersatzleistung und der konkret übergehende Teil sind beziffert")
      (payment.bind (·.paid.time)),
   emit "post-divorce-transferred-support-claim-assertable-without-harming-original-creditor" r.key.portion
      "Die konkret belegte Geltendmachung des übergegangenen Anspruchs ist zulässig, soweit sie den ursprünglichen Berechtigten nicht benachteiligt."
      [disadvantageSource,transferSource]
      (match payment,assertion with
       | some a,some v => v.allowed a s p r
       | _,_ => gap disadvantageSource "Konkrete Geltendmachung und ihre Auswirkungen auf den ursprünglichen Unterhaltsberechtigten sind geprüft")
      (assertion.bind (·.assertingThisTransferredClaim.time))]

end GermanLegalLean.BGB.PostDivorceThirdParties
