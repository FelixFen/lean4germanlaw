import GermanLegalLean.Statutes.BGB.CompulsoryShareGiftSupplement

namespace GermanLegalLean.BGB.CompulsoryShareRetainedInheritanceSupplement

open Std.Internal (Rat)
open CompulsoryShareBasics (RetainedInheritanceShare fact gap emit positiveDifference)
open CompulsoryShareGiftSupplement (Ledger Values EstateAssessment)

abbrev retainedSource := "bgb.2326.1.gift-supplement-remains-available-even-when-statutory-half-is-retained"
abbrev excessSource := "bgb.2326.2.supplement-excluded-to-the-value-of-the-excess-left-to-the-heir"

structure SurplusBasis where
  sameShareValueUsesThisAssessedNetEstate : Evidence := .unknown
  deriving Repr

structure Review where
  giftLedger : Ledger
  retained : RetainedInheritanceShare
  valueBasis : SurplusBasis
  deriving Repr

def Review.bound (r : Review) : Guard :=
  .all [r.giftLedger.base,r.retained.bound r.giftLedger.estate.claimant]

def Review.halfQuota (r : Review) : Option Rat :=
  let a := r.giftLedger.estate
  (a.quota.statutoryQuota a.claimant).map (· / 2)

def Review.afterRetainingHalf (r : Review) : Guard := .all [r.bound,r.giftLedger.positiveIncrement,
  r.halfQuota.elim (gap retainedSource "Für den genau erfassten Erbfall ist die Hälfte der gesetzlichen Erbquote bestimmt")
    (fun half => .check "Der tatsächlich hinterlassene und behaltene Erbteil erreicht genau die Hälfte der gesetzlichen Quote"
      (r.retained.actualShare == half))]

def Review.excessValue (r : Review) : Option Rat := do
  if !r.bound.established then none else
    let half ← r.halfQuota
    if r.retained.actualShare ≤ half then some 0 else
      if r.valueBasis.sameShareValueUsesThisAssessedNetEstate != .yes then none else
        let facts ← r.giftLedger.balance
        pure (positiveDifference facts.inventory 0 * (r.retained.actualShare - half))

def Review.excessEstablished (r : Review) : Guard := .all [r.bound,
  (match r.halfQuota with
   | some half => .check "Der konkret hinterlassene Erbteil liegt über der Hälfte der gesetzlichen Quote" (half < r.retained.actualShare)
   | none => gap excessSource "Die Hälfte der gesetzlichen Erbquote ist berechnet"),
  if r.valueBasis.sameShareValueUsesThisAssessedNetEstate == .disputed then
    fact excessSource "Vergleichbarer Wert der überhälftigen hinterlassenen Erbenstellung ist streitig" .disputed
  else r.excessValue.elim (gap excessSource "Der höhere hinterlassene Erbteil und die Hälfte der gesetzlichen Quote sind auf demselben rechtlich maßgeblichen Wertmaßstab bewertet")
    (fun exc => .check "Der Wert des konkret über die Hälfte hinaus Hinterlassenen ist positiv" (0 < exc))]

def Review.exclusionAmount (r : Review) : Option Rat := do
  let base ← r.giftLedger.balance
  let excess ← r.excessValue
  pure (if excess ≤ base.increment then excess else base.increment)

def Review.excluded (r : Review) : Guard := .all [r.excessEstablished,
  r.exclusionAmount.elim (gap excessSource "Die konkret vorhandene Ergänzung und ihre betragsmäßige Kürzung sind ermittelt")
    (fun v => .check "Der Mehrwert kürzt eine tatsächlich in positiver Höhe vorhandene Ergänzung" (0 < v))]

def Review.remaining (r : Review) : Option Rat := do
  let base ← r.giftLedger.balance
  let excluded ← r.exclusionAmount
  pure (positiveDifference base.increment excluded)

def Review.findings (r : Review) : List (Branch String) :=
  let subject := r.giftLedger.estate.claimant.subject ++ " · " ++ r.retained.instrument ++ " · " ++ r.retained.clause
  let t := r.giftLedger.estate.death.tick?
  let currency := r.giftLedger.estate.inventory.currency
  [emit "2326-ordinary-half-of-the-statutory-share-does-not-prevent-the-gift-supplement" subject
     (r.remaining.elim "Der tatsächlich hinterlassene hälftige gesetzliche Erbteil lässt die rechnerische Ergänzung bestehen."
       (fun amount => s!"Der hälftige gesetzliche Erbteil lässt die Ergänzung in Höhe von {amount} kleineren Währungseinheiten ({currency}) bestehen."))
     retainedSource r.afterRetainingHalf t,
   emit "2326-the-value-of-the-excess-estate-share-excludes-only-that-amount" subject
     (match r.remaining,r.exclusionAmount with
      | some remaining,some offset => s!"Die vorhandene Ergänzung vermindert sich um {offset}. Verbleibend: {remaining} kleinere Währungseinheiten ({currency})."
      | _,_ => "Bei einer überhälftigen Erbeinsetzung bestimmt der rechtlich ermittelte zusätzliche Wert den Ausschluss der Ergänzung.")
     excessSource r.excluded t,
   emit "2326-proved-retained-value-above-statutory-half" subject
     (r.excessValue.elim "Der für genau diesen Fall oberhalb der hälftigen gesetzlichen Quote hinterlassene Mehrwert ist ermittelt."
       (fun v => s!"Der zusätzlich hinterlassene Erbteilswert beträgt {v} kleinere Währungseinheiten ({currency})."))
     excessSource r.excessEstablished t]

namespace Examples

open Std.Internal (mkRat)
open CompulsoryShareGiftSupplement.Examples (claimant ordinaryLedger evaluation)

def retainedShare (fraction : Rat) : RetainedInheritanceShare :=
  ⟨claimant.key,"Erbeinsetzung T40","Hinterlassener Erbteil U2",fraction,.yes,.yes⟩

def atHalf : Review := ⟨ordinaryLedger,retainedShare (mkRat 1 4),⟨.yes⟩⟩
def aboveHalf : Review := {atHalf with retained := retainedShare (mkRat 3 10)}
private def offsetCoversAll : Review := {atHalf with retained := retainedShare (mkRat 1 3)}
private def noSupplement : Review := {aboveHalf with giftLedger.giftsToOthers := []}
private def openGuard (g : Guard) : Bool := !g.established && !g.established false

set_option maxHeartbeats 42000000
set_option maxRecDepth 14000

theorem a_proved_exactly_half_funded_statutory_share_preserves_the_entire_gift_increment :
    atHalf.afterRetainingHalf.established && atHalf.halfQuota == some (mkRat 1 4) &&
    atHalf.excessValue == some 0 && atHalf.remaining == some 100000 &&
    ({atHalf with retained.receivedAndRetainedExactShare := .no}.afterRetainingHalf).established false := by decide

theorem exact_only_excess_retention_limits_the_supplement_and_never_creates_a_negative_balance :
    aboveHalf.excluded.established && aboveHalf.excessValue == some 60000 && aboveHalf.remaining == some 40000 &&
    offsetCoversAll.remaining == some 0 &&
    noSupplement.excessEstablished.established && noSupplement.exclusionAmount == some 0 &&
    noSupplement.excluded.established false &&
    openGuard ({aboveHalf with valueBasis.sameShareValueUsesThisAssessedNetEstate := .unknown}.excluded) &&
    ({aboveHalf with valueBasis.sameShareValueUsesThisAssessedNetEstate := .unknown}.remaining).isNone := by decide

private def row (id description : String) (r : Review) : PackageCase :=
  ⟨"CPRS-" ++ id,description,r.findings,evaluation.tick?,[],
    ["Erbeinsetzung und tatsächlich behaltene Position sind konkret belegt. Der Rechnungsausschnitt setzt voraus, dass Mehrerlös und hypothetischer Pflichtteil auf demselben bezifferten Nachlasswert beruhen."]⟩

def cases : List PackageCase := [
  row "RETAINS-EXACTLY-HALF" "Anna behält genau ein Viertel des Nachlasses und damit die Hälfte ihrer gesetzlichen Quote. Die Ergänzung aus den berücksichtigten Geschenken beträgt weiterhin 100000 Cent."
    atHalf,
  row "EXCESS-PART-ONLY" "Die tatsächlich hinterlassene Quote übersteigt die hälftige gesetzliche Quote um ein Zwanzigstel. Aus dem rechtlich zugeordneten Nachlasswert von 1200000 Cent ergeben sich 60000 Cent Mehrwert und 40000 Cent verbleibende Ergänzung."
    aboveHalf,
  row "EXCESS-MEETS-ALL-SUPPLEMENT" "Der tatsächliche Erbteil ist ein Drittel. Der daraus konkret ermittelte Mehrwert von 100000 Cent deckt die gesamte sonst berechnete Ergänzung."
    offsetCoversAll,
  row "NO-POSITIVE-SUPPLEMENT-TO-REDUCE" "Obwohl ein höherer Erbteil nachgewiesen ist, ergibt der vollständige Bestand ohne berücksichtigte Geschenke keine Ergänzung."
    noSupplement,
  row "COMPARABLE-VALUE-BASIS-OPEN" "Eine höhere tatsächliche Quote ist festgestellt. Die rechtliche Bewertung des darüber hinaus hinterlassenen Anteils bleibt offen."
    {aboveHalf with valueBasis.sameShareValueUsesThisAssessedNetEstate := .unknown}]

end Examples

def package : Package := ⟨"compulsory-share-retained-inheritance-supplement",
  "Ergänzung bei tatsächlich hinterlassenem hälftigen oder höherem Erbteil nach § 2326 BGB",Examples.cases⟩

end GermanLegalLean.BGB.CompulsoryShareRetainedInheritanceSupplement
