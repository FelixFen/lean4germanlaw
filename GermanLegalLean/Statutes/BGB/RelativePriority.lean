import GermanLegalLean.Statutes.BGB.RelativeSupport

namespace GermanLegalLean.BGB.RelativePriority

open FamilySupport
open RelativeSupport
open KinshipAndParentage (Event)
open Std.Internal (Rat mkRat)

abbrev descendantsSource := "bgb.1606.1.1.descendant-debtors-before-ancestors"
abbrev degreesSource := "bgb.1606.2.1.nearer-relative-first-within-the-same-line"
abbrev apportionedSource := "bgb.1606.3.1.equally-near-relatives-contribute-according-to-means"
abbrev caregivingSource := "bgb.1606.3.2.parent-of-a-minor-usually-performs-through-care-and-education"
abbrev substituteSource := "bgb.1607.1.1.following-relative-liable-in-the-scope-not-owed-under-1603"
abbrev pursuitSource := "bgb.1607.2.1.corresponding-liability-where-domestic-pursuit-excluded-or-significantly-hindered"
abbrev shiftSource := "bgb.1607.2.2.claim-shifts-to-the-next-debtor-to-the-extent-they-actually-pay"
abbrev relativeSource := "bgb.1607.3.1.childs-claim-passes-to-a-nonliable-relative-or-other-parents-spouse-who-pays"
abbrev fatherSource := "bgb.1607.3.2.corresponding-transfer-where-a-third-party-provides-maintenance-as-father"
abbrev disadvantageSource := "bgb.1607.4.1.transferred-claim-may-not-be-asserted-to-creditors-disadvantage"

structure FamilyClaim where
  review : Review
  kinship : Kinship
  need : NeedReview
  deriving Repr

structure Pair where
  first : FamilyClaim
  second : FamilyClaim
  samePreciselyDefinedMaintenancePortion : Evidence := .unknown
  deriving Repr

def Pair.shared (a : Pair) (source : String) : Guard :=
  let l := a.first.review
  let r := a.second.review
  if l.key.creditor != r.key.creditor || l.claimedAt != r.claimedAt ||
      l.key.portion != r.key.portion || l.key.debtor == r.key.debtor then
    gap source "Für denselben Unterhaltsteil und Zeitpunkt werden zwei unterschiedliche verwandte Schuldner derselben berechtigten Person geprüft"
  else .all [a.first.kinship.lineal l,a.second.kinship.lineal r,
    fact source "Die beiden Unterhaltsansprüche betreffen rechtlich genau denselben zu vergleichenden Teil"
      a.samePreciselyDefinedMaintenancePortion]

def Pair.needs (a : Pair) : Guard := .all [
  a.first.need.needy a.first.kinship a.first.review,
  a.second.need.needy a.second.kinship a.second.review]

def Pair.hasDirection (a : Pair) (first second : Direction) (source : String) : Guard :=
  match a.first.kinship.direction a.first.review,a.second.kinship.direction a.second.review with
  | some one,some two => .check "Die Verwandten sind in den genau bezeichneten unterschiedlichen Linien zugeordnet"
      (one == first && two == second)
  | _,_ => gap source "Die rechtliche Linie beider Verwandten ist zugeordnet"

def Pair.firstDescendant (a : Pair) : Guard := .all [a.shared descendantsSource,
  a.hasDirection .debtorIsDescendant .debtorIsAncestor descendantsSource]

def Pair.sameDirection (a : Pair) (source : String) : Guard :=
  match a.first.kinship.direction a.first.review,a.second.kinship.direction a.second.review with
  | some first,some second => .check "Beide Verwandte gehören derselben auf- oder absteigenden Linie an" (first == second)
  | _,_ => gap source "Richtung der beiden konkret zugeordneten Verwandten ist bestätigt"

def Pair.firstCloser (a : Pair) : Guard := .all [a.shared degreesSource,a.sameDirection degreesSource,
  match a.first.kinship.degree a.first.review,a.second.kinship.degree a.second.review with
  | some first,some second => .check s!"Der zuerst bezeichnete Verwandte ist näher verwandt ({first} < {second})"
      (first < second)
  | _,_ => gap degreesSource "Beide maßgeblichen Verwandtschaftsgrade sind rechtlich bestimmt"]

def Pair.firstPrecedes (a : Pair) : Guard := .any [a.firstDescendant,a.firstCloser]

def Pair.equalDegree (a : Pair) : Guard := .all [a.shared apportionedSource,a.sameDirection apportionedSource,
  match a.first.kinship.degree a.first.review,a.second.kinship.degree a.second.review with
  | some first,some second => .check "Beide Verwandte sind gleich nahe verwandt" (first == second)
  | _,_ => gap apportionedSource "Der Grad beider rechtlich zugeordneten Verwandten ist bestimmt"]

structure Allocation where
  firstResources : Measured
  secondResources : Measured
  stillOwedTotal : Measured
  preciselyTheseTwoPeopleShareThisRemainingPortion : Evidence := .unknown
  legalWeightBasedOnEarningsAndAssets : Evidence := .unknown
  deriving Repr

def Allocation.owedProportionally (v : Allocation) (a : Pair) : Guard := .all [a.equalDegree,a.needs,
  fact apportionedSource "Die zwei gleich nahen Personen haften im bezeichneten Bedarfsteil anteilig"
    v.preciselyTheseTwoPeopleShareThisRemainingPortion]

def Allocation.amounts (v : Allocation) (a : Pair) : Guard × Option (Rat × Rat) :=
  let weight := v.firstResources.cents + v.secondResources.cents
  let proof := Guard.all [v.owedProportionally a,
    v.firstResources.checked a.first.review apportionedSource "Maßgebliche Mittel des ersten Verwandten",
    v.secondResources.checked a.second.review apportionedSource "Maßgebliche Mittel des zweiten Verwandten",
    v.stillOwedTotal.checked a.first.review apportionedSource "Vergleichbarer, rechtlich nicht anderweitig gedeckter Gesamtbedarf",
    fact apportionedSource "Beide aus Erwerbs- und Vermögensverhältnissen rechtlich bestimmten Beiträge sind im Fall proportional zu vergleichen"
      v.legalWeightBasedOnEarningsAndAssets,
    if 0 < weight then .top else gap apportionedSource "Für einen tatsächlich zu tragenden Anteil sind positive Bemessungsmittel festgestellt"]
  (proof,if proof.established then some (
      mkRat (Int.ofNat (v.stillOwedTotal.cents * v.firstResources.cents)) weight,
      mkRat (Int.ofNat (v.stillOwedTotal.cents * v.secondResources.cents)) weight)
    else none)

structure CaringParent where
  context : AtClaim
  actualCareAndEducationOfThisMinorInTheDemandedPeriod : Evidence := .unknown
  atypicalFactsRequireSeparateMonetaryContribution : Evidence := .unknown
  deriving Repr

def CaringParent.performs (p : CaringParent) (a : FamilyClaim) : Guard :=
  if !p.context.matches a.review then gap caregivingSource "Die tatsächlich erbrachte Pflege und Erziehung gehört zu demselben Kind und Zeitraum"
  else .all [a.need.minorWithParent a.kinship a.review,a.need.needy a.kinship a.review,
    fact caregivingSource "Dieser Elternteil hat die Pflege und Erziehung des konkreten Kindes im geschuldeten Umfang tatsächlich übernommen"
      p.actualCareAndEducationOfThisMinorInTheDemandedPeriod,
    .deny (fact caregivingSource "Die konkret rechtlich qualifizierte Ausnahme verlangt zusätzlich einen Geldbeitrag dieses Elternteils"
      p.atypicalFactsRequireSeparateMonetaryContribution)]

def Pair.rules (a : Pair) (shares : Option Allocation := none) (care : Option CaringParent := none) : List (Branch String) :=
  let subject := a.first.review.key.portion
  let date := some a.first.review.claimedAt
  [emit "descendant-debtors-before-ascending-kin" subject
    "Die konkret bezeichnete Person aus der absteigenden Linie haftet vor dem Verwandten der aufsteigenden Linie."
    [descendantsSource] (a.firstDescendant) date,
   emit "closer-relative-before-a-more-remote-relative-of-the-same-line" subject
    "Der konkret nähere Verwandte haftet vor dem entfernteren Verwandten derselben Linie."
    [degreesSource] a.firstCloser date] ++
  shares.toList.flatMap (fun v =>
    let (established,result) := v.amounts a
    [emit "equally-near-relatives-share-the-specified-maintenance" subject
      "Die gleich nahen Verwandten haften in diesem Teil anteilig nach ihren festgestellten Erwerbs- und Vermögensverhältnissen."
      [apportionedSource] (v.owedProportionally a) date,
     emit "apportioned-maintenance-between-the-two-equal-rank-relatives" subject
      (match result with | some (first,second) => s!"Die Haftungsanteile betragen {first} Cent und {second} Cent."
                         | none => "Die beiden rechtlich maßgeblichen Anteile werden beziffert.")
      [apportionedSource] established date]) ++
  care.toList.map (fun v =>
    emit "care-and-education-perform-the-parental-share-for-a-minor" subject
      "Mit tatsächlicher Pflege und Erziehung erfüllt der Elternteil im konkret geprüften Regelfall seine Beitragspflicht."
      [caregivingSource] (v.performs a.first) date)

structure OriginalClaim where
  context : AtClaim
  positiveSubstantiveClaimOutstandingInThisSubstitution : Evidence := .unknown
  amountStillOwed : Option Measured := none
  deriving Repr

def OriginalClaim.exists (c : OriginalClaim) (r : Review) (source : String) : Guard :=
  if !c.context.matches r then gap source "Bestand und Umfang des ursprünglichen Anspruchs gehören zum Schuldner und zur bezeichneten Ersatzposition"
  else
    let amount := c.amountStillOwed.bind (·.optional r source "Rechtlich noch offener Umfang des ursprünglichen Anspruchs")
    let evidence := c.positiveSubstantiveClaimOutstandingInThisSubstitution
    let verbal := fact source "In dem konkret ersetzten Teil besteht ein positiver materiellrechtlicher Anspruch gegen den primären Schuldner" evidence
    match amount with
    | some n =>
      if evidence == .disputed || (evidence == .yes && n == 0) || (evidence == .no && 0 < n) then
        fact source "Rechtlich beurteilte Primärforderung und festgestellter ursprünglicher Umfang widersprechen sich" .disputed
      else .check s!"Ein eigener noch bestehender gesetzlicher Anspruch von {n} Cent ist für diesen Teil nachgewiesen" (0 < n)
    | none => verbal

def OriginalClaim.cents (c : OriginalClaim) (r : Review) (source : String) : Option Nat :=
  if (c.exists r source).established then
    c.amountStillOwed.bind (·.optional r source "Rechtlich noch offener Umfang des ursprünglichen Anspruchs")
  else none

structure PursuitObstacle where
  target : AtClaim
  excludedInGermany : Evidence := .unknown
  significantlyHinderedInGermany : Evidence := .unknown
  originalClaim : Option OriginalClaim := none
  deriving Repr

def PursuitObstacle.effective (o : PursuitObstacle) (r : Review) (source : String) : Guard :=
  if !o.target.matches r then gap source "Das Hindernis betrifft genau diesen vorrangigen Anspruch, dessen Schuldner und Zeitraum"
  else .all [r.bound source,.any [
      fact source "Die konkrete inländische Rechtsverfolgung ist ausgeschlossen" o.excludedInGermany,
      fact source "Die Rechtsverfolgung im Inland ist im geprüften Teil erheblich erschwert" o.significantlyHinderedInGermany]]

def PursuitObstacle.material (o : PursuitObstacle) (r : Review) (source : String) : Guard := .all [
  o.effective r source,
  match o.originalClaim with
  | some original => original.exists r source
  | none => gap source "Der konkrete Ersatz setzt einen noch bestehenden ursprünglichen Anspruch gegen diesen Schuldner voraus"]

def PursuitObstacle.originalCents (o : PursuitObstacle) (r : Review) (source : String) : Option Nat :=
  o.originalClaim.bind (·.cents r source)

structure FurtherLiability where
  relativeOrder : Pair
  noOtherPriorRelativeIntervenesForThisPortion : Evidence := .unknown
  successorHasOwnStatutoryCapacityForPositiveIdentifiedPortion : Evidence := .unknown
  deriving Repr

def FurtherLiability.base (f : FurtherLiability) (source : String) : Guard := .all [
  f.relativeOrder.firstPrecedes,f.relativeOrder.needs,
  fact source "Für den bezeichneten Teil ist diese Person der hinter dem vorrangigen Schuldner haftende Verwandte"
    f.noOtherPriorRelativeIntervenesForThisPortion,
  fact source "Der nachfolgende Verwandte kann den bezeichneten Teil des Unterhalts nach seinen eigenen gesetzlichen Voraussetzungen tragen"
    f.successorHasOwnStatutoryCapacityForPositiveIdentifiedPortion]

inductive Absent1603Portion where
  | ordinaryDeficit (priorCapacity : CapacityReview) (enhanced : EnhancedParentalReview)
  | separatelyReviewed (initial : AtClaim) (notDueUnderAllApplicablePartsOf1603 : Evidence) (concreteAmount : Option Measured)
  | unknown
  deriving Repr

def Absent1603Portion.shortage (a : Absent1603Portion) (f : FurtherLiability) : Guard × Option Nat :=
  let primary := f.relativeOrder.first
  let review := primary.review
  match a with
  | .ordinaryDeficit c e =>
    let limited := c.insufficient primary.need primary.kinship review
    let combined := Guard.all [limited,.deny (e.owesEqualUse c primary.need primary.kinship review)]
    let total := primary.need.shortfall primary.kinship review
    let affordable := c.ordinaryPayable primary.need primary.kinship review
    (combined,if combined.established then do
      let amount ← total
      let paid ← affordable
      some (amount - paid)
      else none)
  | .separatelyReviewed original e amount =>
    if !original.matches review then (gap substituteSource "Die nach § 1603 nicht geschuldete Unterhaltsposition ist exakt gebunden",none)
    else
      let legal := fact substituteSource "Die vorrangige Person schuldet diesen positiven Anteil nach sämtlichen einschlägigen Regeln des § 1603 nicht" e
      let measured := amount.bind (·.optional review substituteSource "Positiver nach § 1603 nicht geschuldeter Umfang")
      if legal.established && measured == some 0 then
        (fact substituteSource "Der bestätigte nicht geschuldete Anteil und seine Nullbezifferung widersprechen sich" .disputed,none)
      else (legal,if legal.established then measured else none)
  | .unknown => (gap substituteSource "Der nach § 1603 beim Vorrangschuldner nicht geschuldete Anteil bleibt zu bestimmen",none)

def FurtherLiability.onCapacity (f : FurtherLiability) (a : Absent1603Portion) : Guard :=
  .all [f.base substituteSource,(a.shortage f).1]

def FurtherLiability.onObstacle (f : FurtherLiability) (o : PursuitObstacle) : Guard :=
  .all [f.base pursuitSource,o.material f.relativeOrder.first.review pursuitSource]

inductive Performer where
  | nextRelative (duty : FurtherLiability)
  | voluntaryRelative (affiliation : KinshipAndParentage.KinshipFacts) (legallyNotObligatedForThisPart : Evidence)
  | spouseOfOtherParent (otherParent : String) (marriage : MarriageImpediments.Key)
      (otherParentAndValidMarriageAreLegallyEstablished : Evidence)
  | thirdPersonAsFather (performanceQualifiesLegallyAsPaymentAsFather : Evidence)
  deriving Repr

def Performer.source : Performer → String
  | .nextRelative _ => shiftSource
  | .thirdPersonAsFather _ => fatherSource
  | _ => relativeSource

structure Payment where
  original : AtClaim
  reference : String
  person : String
  payment : Event
  madeAsThisMaintenanceInPlaceOfThePrimaryDebtor : Evidence := .unknown
  positivePerformanceEstablished : Evidence := .unknown
  amountPaid : Option Measured := none
  deriving Repr

def Payment.forReview (p : Payment) (r : Review) (source : String) : Guard :=
  if !p.original.matches r || p.reference.isEmpty || p.person.isEmpty || p.person == r.key.debtor ||
      p.person == r.key.creditor then
    gap source "Leistender, Unterhaltsanspruch und das vom bisherigen Verpflichteten zu erfüllende konkrete Geschäft sind eindeutig zugeordnet"
  else .all [
    p.payment.byCutoff source "Die konkrete Ersatzleistung wurde tatsächlich bis zur Bewertung bewirkt" r.examinedAt,
    (match p.payment.time with
     | some date => .check "Der rechtlich berücksichtigte Ersatz erstreckt sich auf diesen konkret bestimmten Unterhaltszeitraum"
          (r.claimedAt ≤ date)
     | none => gap source "Die bewirkte konkrete Ersatzleistung ist datiert"),
    fact source "Diese positive Ersatzleistung ist genau dem geprüften Unterhalt anstelle der gesetzlichen Schuld zugeordnet"
      p.madeAsThisMaintenanceInPlaceOfThePrimaryDebtor,
    let evidence := p.positivePerformanceEstablished
    let verbal := fact source "Die tatsächliche Zahlung eines positiven Umfangs ist unabhängig von einer genauen Bezifferung rechtlich belegt"
      evidence
    let measured := p.amountPaid.bind (·.optional r source "Tatsächlich durch Ersatz erfüllter Anspruchsteil")
    match measured with
    | some n =>
      if evidence == .disputed || (evidence == .yes && n == 0) || (evidence == .no && 0 < n) then
        fact source "Die anderweit beurteilte positive Ersatzleistung und die festgestellte Zahlung desselben Anspruchsteils widersprechen sich" .disputed
      else .check s!"Die konkret zugeordnete Ersatzleistung von {n} Cent ist bewirkt" (0 < n)
    | none => verbal]

def Payment.bound (p : Payment) (a : FamilyClaim) (source : String) : Guard :=
  p.forReview a.review source

def Performer.role (p : Performer) (payment : Payment) (target : FamilyClaim) (obstacle : PursuitObstacle) :
    Guard :=
  let r := target.review
  match p with
  | .nextRelative f =>
    if f.relativeOrder.first.review.context != r.context || f.relativeOrder.second.review.key.debtor != payment.person then
      gap shiftSource "Der tatsächlich Leistende ist hier gerade der nach Absatz 1 verpflichtete andere Verwandte"
    else f.onObstacle obstacle
  | .voluntaryRelative family noDuty =>
    if !((family.first == payment.person && family.second == r.key.creditor) ||
        (family.second == payment.person && family.first == r.key.creditor)) then
      gap relativeSource "Der Verwandtschaftsbeleg betrifft den tatsächlich leistenden anderen Verwandten dieses Kindes"
    else .all [target.kinship.parentDebtor r relativeSource,obstacle.material r relativeSource,
      fact relativeSource "Der tatsächlich Leistende ist mit diesem Kind rechtlich verwandt"
        (if (KinshipAndParentage.lineal family).established || (KinshipAndParentage.collateral family).established then .yes else .unknown),
      fact relativeSource "Der tatsächlich leistende andere Verwandte ist selbst für diesen Unterhaltsteil nicht verpflichtet" noDuty]
  | .spouseOfOtherParent parent marriage evidence => .all [
      target.kinship.parentDebtor r relativeSource,obstacle.material r relativeSource,
      .check "Der Leistende ist der Ehegatte des anderen Elternteils dieses Kindes"
        (!parent.isEmpty && parent != r.key.debtor && parent != r.key.creditor && parent != payment.person &&
          !marriage.marriage.isEmpty && marriage.contains parent && marriage.contains payment.person),
      fact relativeSource "Der andere Elternteil dieses Kindes und die Ehe mit ihm sind zum maßgeblichen Zeitpunkt rechtlich nachgewiesen" evidence]
  | .thirdPersonAsFather evidence => .all [
      target.kinship.parentDebtor r fatherSource,obstacle.material r fatherSource,
      fact fatherSource "Der konkret Leistende gewährte dem Kind den bezeichneten Unterhalt rechtlich als Vater" evidence]

def Payment.transfers (p : Payment) (a : FamilyClaim) (o : PursuitObstacle) (kind : Performer) : Guard := .all [
  a.need.needy a.kinship a.review,p.bound a kind.source,kind.role p a o]

def Payment.transferredCents (p : Payment) (a : FamilyClaim) (o : PursuitObstacle) (kind : Performer) : Option Nat := do
  if !(p.transfers a o kind).established then none else
    let amount ← p.amountPaid
    let paid ← amount.optional a.review kind.source "Rechtlich zugeordnete tatsächliche Ersatzleistung"
    let original ← o.originalCents a.review kind.source
    some (min paid original)

structure Assertion where
  original : AtClaim
  paymentRecord : String
  assignee : String
  assertedAt : Event
  transferBeforeAssertionWithinSameTick : Evidence := .unknown
  causesDisadvantageToTheOriginalRecipient : Evidence := .unknown
  deriving Repr

def Assertion.allowedAt (e : Assertion) (p : Payment) (r : Review) (source : String) : Guard :=
  if !e.original.matches r || e.original != p.original || e.paymentRecord != p.reference || e.assignee != p.person then
    gap source "Die Geltendmachung betrifft denselben übergegangenen Anspruch und Empfänger der Ersatzleistung"
  else .all [
    e.assertedAt.byCutoff source "Die konkret bezeichnete Geltendmachung wurde tatsächlich unternommen"
      r.examinedAt,
    (match p.payment.time,e.assertedAt.time with
     | some paid,some asserted =>
       if paid == asserted then fact source "Der Anspruch war innerhalb derselben Zeitmarke vor seiner Geltendmachung übergegangen"
         e.transferBeforeAssertionWithinSameTick
       else .check "Die konkrete Geltendmachung folgt auf den nachgewiesenen Anspruchsübergang" (paid < asserted)
     | _,_ => gap source "Zahlung, Anspruchsübergang und Geltendmachung sind zeitlich zugeordnet"),
    .deny (fact source "Die konkret zu beurteilende Geltendmachung erfolgt zum Nachteil des Unterhaltsberechtigten"
      e.causesDisadvantageToTheOriginalRecipient)]

def Assertion.allowed (e : Assertion) (p : Payment) (a : FamilyClaim) : Guard :=
  e.allowedAt p a.review disadvantageSource

def FurtherLiability.rules (f : FurtherLiability) (a : Absent1603Portion) (o : PursuitObstacle) : List (Branch String) :=
  let key := f.relativeOrder.first.review.key.portion
  let t := some f.relativeOrder.first.review.claimedAt
  [emit "next-relative-owes-the-uncovered-portion-under-1603" key
    (match (a.shortage f).2 with
     | some amount => s!"Der nachfolgende Verwandte haftet in dem nach § 1603 belegten Ausfallbereich bis zu {amount} Cent im Rahmen der eigenen Pflicht."
     | none => "Der nachfolgende Verwandte haftet im rechtlich belegten Umfang des leistungsfähigkeitsbedingten Ausfalls.")
    [substituteSource] (f.onCapacity a) t,
   emit "next-relative-owes-where-domestic-pursuit-is-obstructed" key
    "Der nachfolgende Verwandte haftet im konkret belegten Umfang des inländischen Rechtsverfolgungshindernisses."
    [pursuitSource,substituteSource] (f.onObstacle o) t]

def Payment.rules (p : Payment) (a : FamilyClaim) (o : PursuitObstacle) (kind : Performer)
    (assertion : Option Assertion := none) : List (Branch String) :=
  let source := kind.source
  let transfer := p.transfers a o kind
  [emit "maintenance-claim-passes-to-the-identified-paying-person" p.reference
    (match p.transferredCents a o kind with
     | some amount => s!"Der Anspruch geht mit der Ersatzleistung im Umfang von {amount} Cent auf {p.person} über."
     | none => s!"Der Anspruch geht im Umfang der rechtlich zugeordneten tatsächlichen Leistung auf {p.person} über.")
    [source,pursuitSource] transfer p.payment.time] ++
  assertion.toList.map (fun v =>
    emit "maintenance-transfer-may-not-be-enforced-to-the-original-creditors-detriment" p.reference
      "Die bezeichnete Geltendmachung des übergegangenen Anspruchs wahrt das gesetzliche Benachteiligungsverbot."
      [disadvantageSource,source] (.all [transfer,v.allowed p a]) v.assertedAt.time)

end GermanLegalLean.BGB.RelativePriority
