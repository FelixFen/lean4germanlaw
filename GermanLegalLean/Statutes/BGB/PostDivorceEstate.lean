import GermanLegalLean.Statutes.BGB.PostDivorceCare
import GermanLegalLean.Statutes.BGB.CompulsoryShareBasics

namespace GermanLegalLean.BGB.PostDivorceEstate

open FamilySupport
open PostDivorceCare (ClaimKey Review)
open Std.Internal (Rat mkRat)

abbrev passageSource := "bgb.1586b.1.1.debt-passes-to-the-heir-as-an-estate-liability"
abbrev capacitySource := "bgb.1586b.1.2.section-1581-limitations-no-longer-apply"
abbrev ceilingSource := "bgb.1586b.1.3.cap-at-compulsory-share-as-if-marriage-had-continued"
abbrev regimeSource := "bgb.1586b.2.1.disregard-specific-matrimonial-property-effects-for-hypothetical-compulsory-share"

structure EstateReview where
  obligation : ClaimKey
  estate : IntestateSuccession.Context
  heir : CompulsoryShareBasics.LiableHeir
  underlyingSupportGroundExistedImmediatelyBeforeDeath : Evidence := .unknown
  deathAfterTheDivorceWithinSameTick : Evidence := .unknown
  consequenceUnderReviewFollowsDeathWithinSameTick : Evidence := .unknown
  deriving Repr

def EstateReview.passes (e : EstateReview) (r : Review) : Guard :=
  if e.obligation != r.key || e.estate.decedent != r.key.debtor ||
      e.heir.estate != CompulsoryShareBasics.estateKey e.estate then
    gap passageSource "Erblasser, gesetzlicher Unterhaltsteil, Erbfall und Erbenstellung gehören zu genau dieser Nachlassverbindlichkeit"
  else .all [r.scope passageSource,e.estate.death,
    .check "Der Erbe des konkret bezeichneten Nachlasses ist eine andere Person als der Erblasser"
      (!e.heir.person.isEmpty && e.heir.person != r.key.debtor),
    .check "Die erbrechtliche Akte überschreitet den maßgeblichen Prüfungshorizont nicht"
      (e.estate.asOf ≤ r.divorce.examinedAt),
    fact passageSource "Die konkret bezeichnete Person ist rechtlich Erbe dieses Nachlasses"
      e.heir.inheritsThisEstateAtTheRelevantTime,
    fact passageSource "Der rechtliche Grund genau dieses nachehelichen Unterhalts bestand noch unmittelbar vor dem Tod, unabhängig von einer persönlichen Begrenzung des damaligen Zahlbetrags"
      e.underlyingSupportGroundExistedImmediatelyBeforeDeath,
    (match r.ruling.legallyEffectiveFinality.time with
     | some final =>
       if e.estate.fallAt == final then
         fact passageSource "Der Verpflichtete starb innerhalb derselben Zeitmarke nach Wirksamkeit der Scheidung"
           e.deathAfterTheDivorceWithinSameTick
       else .check "Der Todeszeitpunkt liegt nach der Scheidung" (final < e.estate.fallAt)
     | none => gap passageSource "Scheidungsrechtskraft und Tod des Verpflichteten sind zeitlich derselben Sache zugeordnet"),
    if e.estate.fallAt == r.claimedAt then
      fact passageSource "Die Prüfungsfrage liegt innerhalb derselben Zeitmarke beim oder nach Eintritt des Todes"
        e.consequenceUnderReviewFollowsDeathWithinSameTick
    else .check "Die nachlassbezogene Rechtsfrage liegt nach dem Erbfall" (e.estate.fallAt < r.claimedAt)]

def EstateReview.noPersonalCapacityLimitation (e : EstateReview) (r : Review) : Guard := e.passes r

structure PriorCapacityResult where
  obligation : ClaimKey
  atTime : Tick
  personalAmountPayableCents : Nat
  amountWasLegallyFixedUnderSection1581 : Evidence := .unknown
  deriving Repr

def PriorCapacityResult.applies (p : PriorCapacityResult) (e : EstateReview) (r : Review) : Guard :=
  if p.obligation != r.key || e.obligation != r.key then
    gap capacitySource "Die frühere persönliche Leistungsbegrenzung betrifft genau denselben Unterhaltsteil"
  else .all [e.passes r,
    .check "Die frühere persönliche Leistungsbegrenzung ist vor dem Tod zeitlich festgestellt" (p.atTime < e.estate.fallAt),
    fact capacitySource "Der damalige Zahlbetrag war nach § 1581 für genau diesen Unterhaltsanspruch rechtlich bestimmt"
      p.amountWasLegallyFixedUnderSection1581]

structure HypotheticalFamily where
  obligation : ClaimKey
  family : IntestateSuccession.Facts
  familyInventoryLegallyAgreesWithSection2310 : Evidence := .unknown
  formerlyMarriedPartiesAreTheSameHypotheticalCouple : Evidence := .unknown
  possibleWaiverAppliesInThisHypothesis : Evidence := .unknown
  possibleDeprivationOrUnworthinessAppliesInThisHypothesis : Evidence := .unknown
  deriving Repr

def HypotheticalFamily.neutralMarriage (h : HypotheticalFamily) : IntestateSuccession.Facts :=
  {h.family with spouse := h.family.spouse.map (fun spouse =>
    {spouse with separationOfProperty := .no, adjustmentUnder1371 := .noneEstablished})}

def HypotheticalFamily.eligible (h : HypotheticalFamily) (e : EstateReview) (r : Review) :
    Option CompulsoryShareBasics.EligibleClaimant := do
  let family := h.neutralMarriage
  if h.obligation != r.key || CompulsoryShareBasics.estateKey family.context != CompulsoryShareBasics.estateKey e.estate ||
      !family.spouse.any (·.id == r.key.creditor) then none
  else
    let claimant ← family.family.person r.key.creditor
    pure ⟨e.estate,claimant,.survivingSpouse family,.no,h.possibleWaiverAppliesInThisHypothesis,
      h.possibleDeprivationOrUnworthinessAppliesInThisHypothesis⟩

def HypotheticalFamily.quotaBasis (h : HypotheticalFamily) : CompulsoryShareBasics.QuotaBasis :=
  .fromIntestate h.neutralMarriage h.familyInventoryLegallyAgreesWithSection2310 .yes

def HypotheticalFamily.hasEstablishedExclusion (h : HypotheticalFamily) : Guard :=
  match h.neutralMarriage.spouse with
  | some spouse => .all [spouse.surviving h.neutralMarriage.family,
      .any [spouse.excluded,
        fact ceilingSource "Ein wirksamer Verzicht beseitigt den nämlichen fiktiven Pflichtteil" h.possibleWaiverAppliesInThisHypothesis,
        fact ceilingSource "Wirksame Entziehung oder Unwürdigkeit beseitigt den nämlichen fiktiven Pflichtteil"
          h.possibleDeprivationOrUnworthinessAppliesInThisHypothesis]]
  | none => gap ceilingSource "Ausgeschlossene Person ist dieselbe hypothetische Eheperson in diesem Erbfall"

structure ReviewedHypotheticalLimit where
  obligation : ClaimKey
  estate : CompulsoryShareBasics.EstateKey
  ceilingCents : Rat
  sameContinuingMarriageAssessedUnderApplicableCompulsoryShareLaw : Evidence := .unknown
  disregardsTheEffectsSpecificToTheActualPropertyRegime : Evidence := .unknown
  deriving Repr

inductive CeilingAssessment where
  | derived (hypothesis : HypotheticalFamily) (netEstate : CompulsoryShareBasics.Valuation)
      (netEstateIsCorrectForTheRegimeNeutralHypothesis : Evidence)
  | independentlyReviewed (value : ReviewedHypotheticalLimit)
  | unknown
  deriving Repr

def CeilingAssessment.compute (a : CeilingAssessment) (e : EstateReview) (r : Review) : Guard × Option Rat :=
  match a with
  | .derived h v neutralEstate =>
    match h.eligible e r with
    | some claimant =>
      let refers := fact ceilingSource
        "Die Berechnung behandelt genau diese geschiedenen Personen im selben Erbfall als das maßgebliche hypothetische Ehepaar"
        h.formerlyMarriedPartiesAreTheSameHypotheticalCouple
      let excluded := h.hasEstablishedExclusion
      if excluded.established then
        (.all [refers,claimant.estate.death,excluded],some (mkRat 0 1))
      else
        let result := claimant.halfValue h.quotaBasis v
        (.all [refers,claimant.eligible,h.quotaBasis.supported claimant,v.bound claimant,
          .check "Der Nachlasswert für diesen bezifferten Anspruch ist in Eurocent festgestellt" (v.currency == "EUR"),
          fact regimeSource "Der rechtlich bestimmte fiktive Nachlasswert übernimmt keine güterstandsspezifische Besonderheit dieses früheren Güterstands"
            neutralEstate,
          if result.isSome then .top else gap ceilingSource "Der halbe gesetzliche Erbanteil kann im konkreten Modell beziffert werden"],result)
    | none => (gap ceilingSource "Hypothetische Ehefrau oder Ehemann und Nachlassdaten betreffen genau diesen Erbfall und Unterhalt",none)
  | .independentlyReviewed v =>
    if v.obligation != r.key || v.estate != CompulsoryShareBasics.estateKey e.estate then
      (gap ceilingSource "Der rechtlich bestimmte fiktive Pflichtteilswert ist an diesen Nachlass und diese Unterhaltspflicht gebunden",none)
    else (.all [
      fact ceilingSource "Das rechtlich geprüfte Ergebnis bewertet den Pflichtteil derselben Person bei fiktiv fortbestehender Ehe"
        v.sameContinuingMarriageAssessedUnderApplicableCompulsoryShareLaw,
      fact regimeSource "Güterstandsspezifische Folgen der früheren Ehe wurden in der hypothetischen Berechnung ausgeschlossen"
        v.disregardsTheEffectsSpecificToTheActualPropertyRegime,
      .check "Der bezifferte Höchstbetrag ist nicht negativ" (0 ≤ v.ceilingCents)],some v.ceilingCents)
  | .unknown => (gap ceilingSource "Der fiktive Pflichtteil bei Fortbestand der Ehe ist für genau diesen Nachlass beziffert",none)

def EstateReview.limit (e : EstateReview) (r : Review) (a : CeilingAssessment) : Option Rat :=
  let (calculation,result) := a.compute e r
  if (.all [e.passes r,calculation] : Guard).established then result else none

structure BalanceEvidence where
  obligation : ClaimKey
  estate : CompulsoryShareBasics.EstateKey
  assessedAt : Tick
  outstandingCents : Nat
  totalAmountAlreadyAppliedAgainstThisCeilingCents : Nat
  bothAmountsLegallyDeterminedForThisClaimAndAggregateEstateCap : Evidence := .unknown
  deriving Repr

def BalanceEvidence.remainingSubjectToTheCap (b : BalanceEvidence) (e : EstateReview) (r : Review)
    (a : CeilingAssessment) : Guard × Option Rat :=
  if b.obligation != r.key || b.estate != CompulsoryShareBasics.estateKey e.estate || b.assessedAt != r.claimedAt then
    (gap ceilingSource "Offene Unterhaltsforderung und bisheriger Verbrauch der Haftungsgrenze sind für denselben Nachlass und Stichtag festgestellt",none)
  else
    let amounts := fact ceilingSource "Restforderung und bereits ausgeschöpfte Haftungsgrenze sind getrennt und für denselben Anspruch beziffert"
      b.bothAmountsLegallyDeterminedForThisClaimAndAggregateEstateCap
    match e.limit r a with
    | some ceiling =>
      let applied := mkRat (Int.ofNat b.totalAmountAlreadyAppliedAgainstThisCeilingCents) 1
      let owed := mkRat (Int.ofNat b.outstandingCents) 1
      if amounts.established && ceiling < applied then
        (.all [e.passes r,fact ceilingSource "Der bestätigt auf genau diese Grenze angerechnete Betrag übersteigt den festgestellten Höchstbetrag"
          .disputed],none)
      else
        let freeCap := CompulsoryShareBasics.positiveDifference ceiling applied
        (.all [e.passes r,amounts],if amounts.established then some (if owed ≤ freeCap then owed else freeCap) else none)
    | none =>
      (.all [e.passes r,amounts,gap ceilingSource "Der fiktive erbrechtliche Höchstbetrag ist rechtlich bestimmt"],none)

def EstateReview.rules (e : EstateReview) (r : Review) (a : CeilingAssessment)
    (balance : Option BalanceEvidence := none) (previous : Option PriorCapacityResult := none) : List (Branch String) :=
  let time := some e.estate.fallAt
  let target := r.key.portion ++ " / " ++ e.estate.estate
  let cap := e.limit r a
  [emit "maintenance-transfers-to-actual-heir-as-estate-debt" target
    ("Die festgestellte Unterhaltspflicht geht als Nachlassverbindlichkeit auf " ++ e.heir.person ++ " über.")
    [passageSource] (e.passes r) time,
  emit "maintenance-estate-no-continuing-section-1581-limitation" target
    "Auf die übergegangene Unterhaltspflicht wirken die persönlichen Leistungsfähigkeitsbeschränkungen aus § 1581 nicht weiter."
    [capacitySource,passageSource] (e.noPersonalCapacityLimitation r) time,
  emit "maintenance-aggregate-estate-cap-fictitious-compulsory-share" target
    (match cap with | some n => s!"Der aus dieser Vorschrift folgende Höchstbetrag beträgt {n} Cent."
                    | none => "Der Höchstbetrag aus dem hypothetischen Pflichtteil ist eine eigene Prüfung.")
    [ceilingSource,regimeSource] (.all [e.passes r,(a.compute e r).1]) time,
  emit "maintenance-cap-disregards-property-regime-specific-rules" target
    "Für die Höhe des fiktiven Pflichtteils bleiben Besonderheiten des früheren Güterstands außer Betracht."
    [regimeSource,ceilingSource] (e.passes r) time] ++
  previous.toList.map (fun p =>
    emit "previous-personal-capacity-assessed-at-its-own-time" target
      s!"Vor diesem Erbfall ergab die zugeordnete persönliche Begrenzung einen damaligen Zahlbetrag von {p.personalAmountPayableCents} Cent."
      [capacitySource] (p.applies e r) (some p.atTime)) ++
  balance.toList.map (fun b =>
    let (eligible,amount) := b.remainingSubjectToTheCap e r a
    let msg := match amount with
      | some n => s!"Im bezeichneten Teil sind nach dieser Haftungsgrenze noch bis zu {n} Cent berücksichtigungsfähig."
      | none => "Die noch verfügbare Haftungsgrenze für die Restforderung ist gesondert bestimmt."
    emit "maintenance-remaining-estate-balance-under-the-cap" target msg
      [passageSource,ceilingSource,regimeSource] eligible (some r.claimedAt))

end GermanLegalLean.BGB.PostDivorceEstate
