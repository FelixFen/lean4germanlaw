import GermanLegalLean.Statutes.BGB.CompulsoryShareRetainedInheritanceSupplement
import GermanLegalLean.Statutes.BGB.CompulsoryShareOwnGiftSupplement
import GermanLegalLean.Statutes.BGB.CompulsoryShareTestamentaryBurden

namespace GermanLegalLean.BGB.CompulsoryShareSupplementDefense

open Std.Internal (Rat)
open CompulsoryShareBasics (fact gap emit positiveDifference)
open CompulsoryShareGiftSupplement (EstateAssessment Ledger)
open CompulsoryShareTestamentaryBurden (Load Appraisal Account)

abbrev source := "bgb.2328.1.heir-may-withhold-supplement-to-preserve-own-compulsory-share-including-supplement"

inductive Supplement where
  | giftLedger (result : Ledger)
  | retained (result : CompulsoryShareRetainedInheritanceSupplement.Review)
  | apportioned (computation : CompulsoryShareOwnGiftSupplement.Review) (supplementAmount : Rat)
      (legallyApportionedSupplementFromCombinedBalance : Evidence)

def Supplement.assessment : Supplement → EstateAssessment
  | .giftLedger result => result.estate
  | .retained result => result.giftLedger.estate
  | .apportioned result .. => result.others.estate

def Supplement.giftLedgerBasis : Supplement → Ledger
  | .giftLedger result => result
  | .retained result => result.giftLedger
  | .apportioned result .. => result.others

def supplementWithinCombinedBalance (v : CompulsoryShareOwnGiftSupplement.Values) (amount : Rat) : Bool :=
  0 ≤ amount && amount ≤ v.combinedRemaining &&
    amount ≤ positiveDifference v.supplementaryBeforeOffsets v.appliedOnlyToSupplement

def Supplement.amount : Supplement → Option Rat
  | .giftLedger result => result.balance.map (·.increment)
  | .retained result => result.remaining
  | .apportioned result amount certified => do
    let combined ← result.amounts
    if certified == .yes && supplementWithinCombinedBalance combined amount then some amount else none

def Supplement.hasCompulsoryBasis (s : Supplement) : Guard := .all [s.assessment.bound,
  match s with
  | .giftLedger l => l.base
  | .retained r => r.bound
  | .apportioned review amount certified => .all [review.checked,
      fact source "Der konkrete Ergänzungsanspruch ist aus dem gemeinsam nach § 2327 ermittelten Gesamtbetrag rechtlich getrennt beziffert" certified,
      review.amounts.elim (gap source "Gesamtbetrag und ergänzungsbezogene Obergrenzen sind beziffert")
        (fun v => .check "Der Ergänzungsanteil liegt innerhalb der tatsächlich möglichen Ergänzung und des verbleibenden Gesamtbetrags"
          (supplementWithinCombinedBalance v amount))],
  if s.amount.isSome then .top else gap source "Der rechtlich schlüssige Ergänzungsbetrag ist für diese konkrete Forderung beziffert"]

structure SupplementDebt where
  calculation : Supplement
  debt : Load
  ordinaryGiftsAndRetainedPortionHaveBeenResolvedForThisClaim : Evidence := .unknown
  preciselyThisHeirBearsThisExtentOfTheSupplement : Evidence := .unknown

def SupplementDebt.bound (d : SupplementDebt) : Guard :=
  let a := d.calculation.assessment
  let b := d.debt
  .all [b.bound source,d.calculation.hasCompulsoryBasis,
    .check "Ergänzungsanspruch, Bewertungsstichtag, Währung und Anspruchsteller gehören zu demselben bezifferten Ergänzungsfall"
      (a.claimant.key == b.right.claimant.key && a.inventory.currency == b.account.currency &&
        a.death.tick? == some b.right.opening.atTime && a.assessedBy.tick? == some b.right.claimant.estate.asOf),
    fact source "Andere zu berücksichtigende Eigenzuwendungen und hinterlassene Erbteile sind für diesen Ergänzungsbetrag geprüft"
      d.ordinaryGiftsAndRetainedPortionHaveBeenResolvedForThisClaim,
    fact source "Die aktuell betrachtete Erbenhaftung betrifft exakt diesen tatsächlich zu zahlenden Teil der Ergänzung"
      d.preciselyThisHeirBearsThisExtentOfTheSupplement,
    match d.calculation.amount with
    | some amount => .check "Die als Ergänzung geprüfte Schuld gehört der Höhe nach vollständig zum berechneten Ausmaß"
        (b.balance.value ≤ amount)
    | none => gap source "Der Umfang der rechtlich bezifferten Ergänzungsforderung ist ermittelt"]

inductive OwnMinimum where
  | independentlyMeasured (estate : EstateAssessment) (ordinary supplement : Appraisal)
      (accountsForOwnGiftsAndRetainedPortion : Evidence)
  | fromCombinedAssessment (value : CompulsoryShareOwnGiftSupplement.Review) (sameOwnRightForThisMinimum : Evidence)
  | unknown | disputed

def OwnMinimum.bound (m : OwnMinimum) (b : Load) : Guard :=
  let who := b.right.debtor.person
  let sameEstate := fun (a : EstateAssessment) =>
    a.claimant.key.estate == b.right.claimant.key.estate && a.claimant.beneficiary.id == who &&
      a.inventory.currency == b.account.currency
  match m with
  | .independentlyMeasured a normal extra applies => .all [a.bound,
      .check "Eigener Pflichtteil und eigene Ergänzung betreffen genau den geprüften Erben und denselben Erbfall" (sameEstate a),
      normal.bound b.account "Eigener rechtlich bestimmter Pflichtteil" who source,
      extra.bound b.account "Eigene rechtlich bestimmte Ergänzung" who source,
      fact source "Der eigene Pflichtteil und die eigene Ergänzung sind im geprüften Umfang belegt und voneinander abgegrenzt" applies]
  | .fromCombinedAssessment combined e => .all [combined.checked,
      .check "Beide geprüften eigenen Ansprüche betreffen denselben Erben und denselben Erbfall" (sameEstate combined.others.estate),
      fact source "Der nach beiden geprüften Anrechnungen verbleibende Gesamtbetrag bestimmt hier den eigenen Mindestanspruch" e]
  | .unknown => gap source "Eigener Pflichtteil und eigene Ergänzung des konkret verpflichteten Erben sind ermittelt"
  | .disputed => fact source "Der gesamte eigene Mindestbetrag dieses Erben ist streitig" .disputed

def OwnMinimum.amount (m : OwnMinimum) (b : Load) : Option Rat :=
  if !(m.bound b).established then none else match m with
  | .independentlyMeasured _ ordinary supplement _ => some (ordinary.value + supplement.value)
  | .fromCombinedAssessment result _ => result.amounts.map (·.combinedRemaining)
  | _ => none

structure Review where
  debt : SupplementDebt
  minimum : OwnMinimum
  retainedBeforeThisSupplement : Appraisal

def Review.bound (r : Review) : Guard := .all [r.debt.bound,r.minimum.bound r.debt.debt,
  r.retainedBeforeThisSupplement.bound r.debt.debt.account "Verbleibendes Vermögen des Erben vor dieser Pflichtteilsergänzung"
    r.debt.debt.right.debtor.person source]

def Review.refusable (r : Review) : Option Rat := do
  if !r.bound.established then none else
    let ownMinimum ← r.minimum.amount r.debt.debt
    let available := positiveDifference r.retainedBeforeThisSupplement.value ownMinimum
    pure (positiveDifference r.debt.debt.balance.value available)

def Review.mayRefuse (r : Review) : Guard := .all [r.bound,
  r.refusable.elim (gap source "Anteil der fremden Ergänzung, dessen Erfüllung den eigenen Mindestanspruch mindern würde, ist beziffert")
    (fun refused => .check "Ein positiver Teil der fremden Ergänzung kann zur Sicherung des eigenen Mindestanspruchs verweigert werden" (0 < refused))]

def Review.finding (r : Review) : Branch String :=
  let debt := r.debt.debt
  emit "2328-heir-can-preserve-own-compulsory-share-and-supplement-before-the-other-supplement"
    (debt.right.debtor.person ++ " · " ++ debt.right.identity.id)
    (r.refusable.elim "Verweigerbar ist der Teil, der den nachgewiesenen eigenen Pflichtteil einschließlich seiner Ergänzung beeinträchtigen würde."
      (fun n => s!"Der Erbe kann die konkret erfasste Pflichtteilsergänzung bis zu {n} kleineren Währungseinheiten ({debt.account.currency}) verweigern."))
    source r.mayRefuse (some debt.account.measuredAt)

namespace Examples

open CompulsoryShareBasics.Examples (living)
open CompulsoryShareGiftSupplement.Examples (ordinaryLedger claimant estate otherHeir probate)
open ClaimReleaseAndAssignment (ClaimRef)

def account : Account := ⟨claimant.key.estate,"Einheitliche Ergänzungsabrechnung T5",probate.asOf,"EUR"⟩
def appraise (id owner : String) (amount : Rat) : Appraisal := ⟨account,id,owner,amount,.yes⟩
def claim : ClaimRef :=
  ⟨"Ergänzungsanspruch C51","§ 2325 Abs. 1 · konkret zugeordnete Ergänzung",otherHeir.person,claimant.beneficiary.id⟩
def claimOrigin : CompulsoryShareClaimSuccession.Claim := ⟨claimant,otherHeir,claim,
  ⟨"Erbfall Karl D1",probate.fallAt,.yes⟩,.reviewed claimant.key otherHeir.person claim.legalOrigin .yes⟩
def particularDebt : Load := ⟨claimOrigin,account,appraise claim.id claimant.beneficiary.id 100000,.yes,
  .separatelyVerifiedHeirLiability claim .yes⟩
def debt : SupplementDebt := ⟨.giftLedger ordinaryLedger,particularDebt,.yes,.yes⟩
private def holder := {claimant with beneficiary := living otherHeir.person}
private def heldEstate : EstateAssessment := {estate with claimant := holder,inventory.claimant := holder}
private def minimum : OwnMinimum :=
  .independentlyMeasured heldEstate (appraise "Eigener rechtlich bestimmter Pflichtteil" otherHeir.person 300000)
    (appraise "Eigene rechtlich bestimmte Ergänzung" otherHeir.person 25000) .yes
private def withoutOwnSupplement : OwnMinimum :=
  .independentlyMeasured heldEstate (appraise "Eigener rechtlich bestimmter Pflichtteil" otherHeir.person 300000)
    (appraise "Eigene rechtlich bestimmte Ergänzung" otherHeir.person 0) .yes
def reviewed : Review :=
  ⟨debt,minimum,appraise "Verbleibendes Vermögen des Erben vor dieser Pflichtteilsergänzung" otherHeir.person 350000⟩
private def openGuard (g : Guard) : Bool := !g.established && !g.established false
private def missingSupplement : Supplement :=
  .apportioned ⟨{ordinaryLedger with giftsToOthers := []},[],.yes⟩ 25000 .yes

set_option maxHeartbeats 61000000
set_option maxRecDepth 20000

theorem the_own_supplement_changes_the_minimum_and_the_foreign_claim_only_to_the_shortfall :
    reviewed.bound.established && (minimum.amount particularDebt) == some 325000 &&
    reviewed.refusable == some 75000 && reviewed.mayRefuse.established &&
    ({reviewed with minimum := withoutOwnSupplement}.refusable) == some 50000 &&
    ({reviewed with retainedBeforeThisSupplement.value := 430000}.refusable) == some 0 &&
    ({reviewed with retainedBeforeThisSupplement.value := 430000}.mayRefuse).established false := by decide

theorem another_debt_amount_or_unknown_own_minimum_does_not_entitle_this_ordinary_defence :
    ({reviewed with debt.debt.balance.value := 130000}.mayRefuse).established false &&
    ({reviewed with debt.debt.debtCapacity := .personalLiabilityOfDonee}.mayRefuse).established false &&
    missingSupplement.hasCompulsoryBasis.established false &&
    ({reviewed with debt.calculation := missingSupplement}.mayRefuse).established false &&
    openGuard ({reviewed with minimum := .unknown}.mayRefuse) &&
    openGuard ({reviewed with debt.preciselyThisHeirBearsThisExtentOfTheSupplement := .unknown}.mayRefuse) := by decide

private def row (id description : String) (r : Review) : PackageCase :=
  ⟨"CPSD-" ++ id,description,[r.finding],some probate.asOf,[],
    ["Verweigerungsbefugnis, Entstehung der Ergänzung und eigenständige Haftung des Beschenkten sind verschiedene Prüfungen."]⟩

def cases : List PackageCase := [
  row "OWN-SUPPLEMENT-ENTERS-THE-PROTECTED-MINIMUM" "Beate schuldet 100000 Cent Pflichtteilsergänzung. Ihr bleiben 350000 Cent vor Zahlung. Ihr eigener Mindestbetrag aus 300000 Cent Pflichtteil und 25000 Cent eigener Ergänzung lässt eine Teilzahlung von 25000 Cent zu."
    reviewed,
  row "NO-OWN-SUPPLEMENT-IN-THE-MINIMUM" "Ohne eigene Ergänzung beträgt der konkret geschützte Mindestwert 300000 Cent. Beate kann 50000 Cent zahlen und den Rest verweigern."
    {reviewed with minimum := withoutOwnSupplement},
  row "MINIMUM-SECURE-WITHOUT-REFUSAL" "Auch nach voller Zahlung bleibt dem konkret verpflichteten Erben mindestens sein rechtlich festgestellter eigener Pflichtteil einschließlich Ergänzung."
    {reviewed with retainedBeforeThisSupplement.value := 430000},
  row "OWN-MINIMUM-OPEN" "Die Pflichtteilsergänzung des Anspruchstellers ist beziffert und der Erbe zugeordnet. Der eigene Mindestbetrag des Erben bleibt ungeklärt."
    {reviewed with minimum := .unknown},
  row "NO-SUPPLEMENT-WITHIN-A-POSITIVE-COMBINED-BALANCE" "Die vollständige Rechnung weist nur einen gewöhnlichen Pflichtteilsbetrag aus. Ein daraus als Ergänzung behaupteter Teilbetrag wird durch die geprüften Zahlen nicht getragen."
    {reviewed with debt.calculation := missingSupplement},
  row "NOT-THE-HEIRS-LIABILITY" "Die als Last behauptete Forderung richtet sich in der konkret belegten Akte ausschließlich gegen einen Beschenkten in seiner persönlichen Rolle."
    {reviewed with debt.debt.debtCapacity := .personalLiabilityOfDonee}]

end Examples

def package : Package := ⟨"compulsory-share-supplement-defense",
  "Schutz des eigenen Pflichtteils einschließlich Ergänzung nach § 2328 BGB",Examples.cases⟩

end GermanLegalLean.BGB.CompulsoryShareSupplementDefense
