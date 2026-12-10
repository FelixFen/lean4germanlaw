import GermanLegalLean.Statutes.BGB.CompulsoryShareGiftSupplement
import GermanLegalLean.Statutes.BGB.CompulsoryShareCredit

namespace GermanLegalLean.BGB.CompulsoryShareOwnGiftSupplement

open Std.Internal (Rat mkRat)
open CompulsoryShareBasics (fact gap emit positiveDifference)
open CompulsoryShareGiftSupplement (EstateAssessment Ledger Position)
open CompulsoryShareCredit (Substitution)

abbrev additionSource := "bgb.2327.1.1.same-addition-for-gifts-received-by-the-compulsory-claimant"
abbrev offsetSource := "bgb.2327.1.1.own-gift-normally-offset-only-against-gift-supplement"
abbrev againstBothSource := "bgb.2327.1.2.credit-under-2315-applies-to-the-sum-of-compulsory-share-and-supplement"
abbrev successorSource := "bgb.2327.2.1.replacing-descendant-correspondingly-takes-the-earlier-own-gift-into-account"

inductive Recipient where
  | direct
  | replacing (s : Substitution)
  | unknown | disputed
  deriving Repr

inductive Offset where
  | againstSupplement (noOffsetBy2315AppliesToThisGift : Evidence)
  | againstBoth (actualCredit : CompulsoryShareCredit.Review)
  | unknown | disputed
  deriving Repr

structure OwnGift where
  position : Position
  recipient : Recipient
  offset : Offset
  deriving Repr

private def OwnGift.atTransfer (g : OwnGift) : Option Tick :=
  g.position.gift.transfer.effected.when?.bind (·.tick?)

def OwnGift.replaces (g : OwnGift) (a : EstateAssessment) (s : Substitution) : Guard :=
  match g.atTransfer with
  | none => gap successorSource "Der konkret bewirkte ursprüngliche Erwerb ist für die Nachrückerprüfung datiert"
  | some t =>
    let ref := g.position.gift.ref
    let transfer : CompulsoryShareCredit.Transfer :=
      ⟨a.claimant.key.estate,ref.transaction,ref.transaction,ref.donor,ref.donee,ref.subject,
        ⟨ref.transaction,t,.yes⟩,⟨ref.transaction,t,.unknown⟩,.yes,.none,.unknown⟩
    let performed := g.position.gift.completed
    .all [g.position.scope a,s.applies transfer a.claimant,
      if performed.gift == ref && performed.event == s.vacancy.name && s.vacancy.established == .yes &&
          (performed.performance.when?.bind (·.tick?)).any (· != s.vacancy.atTime) then
        fact successorSource "Tatsächlicher Vollzug der Zuwendung und Wegfall des ursprünglichen Empfängers sind unter derselben Kennung zu verschiedenen Zeitpunkten belegt" .disputed
      else .top]

def OwnGift.appliesToRecipient (g : OwnGift) (a : EstateAssessment) : Guard := match g.recipient with
  | .direct => .check "Genau der Pflichtteilsberechtigte hat diese Zuwendung erhalten"
      (g.position.gift.ref.donee == a.claimant.beneficiary.id)
  | .replacing s => g.replaces a s
  | .unknown => gap additionSource "Eigener Empfang oder entsprechender gesetzlicher Eintritt in diese konkrete Zuwendungsposition ist festgestellt"
  | .disputed => fact additionSource "Eigener Empfang oder die konkrete Nachrückerposition ist streitig" .disputed

def OwnGift.matchesCredit (g : OwnGift) (a : EstateAssessment) (r : CompulsoryShareCredit.Review) : Guard :=
  let ref := g.position.gift.ref
  .all [r.valuation,
    .check "Die § 2315-Akte erfasst dieselbe Schenkung, dieselbe Person, denselben Zeitpunkt und dieselbe Währung"
      (r.claimant.key == a.claimant.key && r.transfer.gift == ref.transaction && r.transfer.benefit == ref.subject &&
        r.transfer.firstRecipient == ref.donee && r.transfer.donor == ref.donor &&
        some r.transfer.conferred.atTime == g.atTransfer && r.appraisal.currency == a.inventory.currency),
    match g.recipient,r.replacement with
    | .direct,none => .top
    | .replacing s,some written =>
      .check "Anrechnung und Hinzurechnung betreffen denselben festgestellten Nachrücker und dasselbe ihn auslösende Ereignis"
        (s.claim == written.claim && s.originalDescendant == written.originalDescendant && s.successor == written.successor &&
          s.vacancy.name == written.vacancy.name && s.vacancy.atTime == written.vacancy.atTime)
    | _,_ => .bottom]

def OwnGift.offsetBasis (g : OwnGift) (a : EstateAssessment) : Guard := match g.offset with
  | .againstSupplement excluded => fact offsetSource "Für die konkret bezeichnete Schenkung besteht keine weitergehende Anrechnung nach § 2315" excluded
  | .againstBoth credit => .all [g.matchesCredit a credit,
      match g.position.amount a with
      | some amount => if amount == mkRat (Int.ofNat credit.appraisal.amount) 1 then .top
        else gap againstBothSource "Gemeinsame wertmäßige Abstimmung zwischen dem § 2315-Wert und dem § 2325-Zuwendungswert ist für diesen Fall erforderlich"
      | none => gap againstBothSource "Der rechtlich berücksichtigte Schenkungswert ist ermittelt"]
  | .unknown => gap offsetSource "Ob dieses Geschenk nach § 2315 angerechnet wird, ist ausdrücklich geklärt"
  | .disputed => fact offsetSource "Die weitergehende Anrechnung dieses konkreten Geschenks ist streitig" .disputed

def OwnGift.positionApplies (g : OwnGift) (a : EstateAssessment) : Guard := .all [
  g.position.status a,g.appliesToRecipient a]

def OwnGift.checked (g : OwnGift) (a : EstateAssessment) : Guard :=
  .all [g.positionApplies a,g.offsetBasis a]

def OwnGift.addition (g : OwnGift) (a : EstateAssessment) : Option Rat :=
  if (g.positionApplies a).established then g.position.amount a else none

def OwnGift.applicableAddition (g : OwnGift) (a : EstateAssessment) : Guard :=
  .all [g.positionApplies a,g.position.gift.exception.otherwiseIncluded,
    (g.addition a).elim (gap additionSource "Die für die eigene Schenkung rechtlich anzusetzende Hinzurechnung ist beziffert")
      (fun v => .check "Nach Anwendung der Ausnahmen und Fristen geht ein positiver Wert in die Hinzurechnung ein" (0 < v))]

structure Components where
  amountAdded : Rat
  onlyAgainstSupplement : Rat
  againstTotal : Rat
  deriving Repr

def OwnGift.components (g : OwnGift) (a : EstateAssessment) : Option Components := do
  let value ← g.addition a
  match g.offset with
  | .againstSupplement .yes => some ⟨value,value,0⟩
  | .againstBoth credit => some ⟨value,0,mkRat (Int.ofNat credit.appraisal.amount) 1⟩
  | _ => none

structure Review where
  others : Ledger
  own : List OwnGift
  allOwnGiftsAndOffsetsIncluded : Evidence := .unknown
  deriving Repr

def Review.checked (r : Review) : Guard :=
  let transactions := (r.others.giftsToOthers.map (·.gift.ref.transaction)) ++ (r.own.map (·.position.gift.ref.transaction))
  .all [r.others.base,
    if transactions.length == transactions.eraseDups.length then .top
    else fact additionSource "In den Teilbeständen wird dieselbe Schenkung mehrfach angesetzt" .disputed,
    CompulsoryShareGiftSupplement.consistentPerformanceRecords
      (r.others.giftsToOthers ++ r.own.map (·.position)) additionSource,
    fact additionSource "Die zu berücksichtigenden eigenen Schenkungen und ihre Anrechnungsbestimmungen sind vollständig geprüft"
      r.allOwnGiftsAndOffsetsIncluded,
    .all (r.own.map (·.checked r.others.estate))]

structure Values where
  giftValueAdded : Rat
  ordinaryBeforeOffsets : Rat
  supplementaryBeforeOffsets : Rat
  appliedOnlyToSupplement : Rat
  appliedToTotal : Rat
  combinedRemaining : Rat
  deriving Repr

def Review.amounts (r : Review) : Option Values := do
  if !r.checked.established then none else
    let others ← r.others.balance
    let own ← r.own.mapM (·.components r.others.estate)
    let added := own.foldl (fun n item => n + item.amountAdded) 0
    let values ← r.others.estate.compareValues (others.creditedGifts + added)
    let ordinaryCredit := own.foldl (fun n item => n + item.onlyAgainstSupplement) 0
    let jointCredit := own.foldl (fun n item => n + item.againstTotal) 0
    let ordinaryBeforeCredit ← r.others.estate.compareValues jointCredit
    let supplementBeforeCredit := positiveDifference values.withGifts ordinaryBeforeCredit.withGifts
    let afterSupplementCredit := positiveDifference supplementBeforeCredit ordinaryCredit
    let combined := ordinaryBeforeCredit.withGifts + afterSupplementCredit
    let remaining := positiveDifference combined jointCredit
    pure ⟨added,ordinaryBeforeCredit.withGifts,supplementBeforeCredit,supplementBeforeCredit - afterSupplementCredit,combined - remaining,remaining⟩

def OwnGift.findings (g : OwnGift) (a : EstateAssessment) : List (Branch String) :=
  let subject := a.claimant.subject ++ " · " ++ g.position.gift.ref.transaction ++ " · " ++ g.position.gift.ref.subject
  let time := a.death.tick?
  [emit "2327-own-gift-added-to-the-same-valuation-base-as-gifts-to-others" subject
     ((g.addition a).elim "Der rechtlich bestimmte Wert der eigenen Schenkung wird auf derselben Grundlage wie bei einer Zuwendung an Dritte hinzugerechnet."
       (fun value => s!"Die eigene Schenkung geht mit {value} kleineren Währungseinheiten ({a.inventory.currency}) in die Vergleichsrechnung ein."))
     additionSource (g.applicableAddition a) time,
   emit "2327-own-gift-offset-ordinarily-limited-to-the-supplement" subject
     "Die eigene Schenkung wird auf den Teil der Pflichtteilserhöhung angerechnet, der durch Schenkungen entsteht."
     offsetSource (.all [g.applicableAddition a,g.checked a,match g.offset with | .againstSupplement _ => .top | _ => .bottom]) time,
   emit "2327-gift-independently-creditable-under-2315-offset-against-combined-right" subject
     "Der nach § 2315 geprüfte Wert ist einmal auf den Gesamtbetrag aus Pflichtteil und Ergänzung anzurechnen."
     againstBothSource (.all [g.applicableAddition a,g.checked a,match g.offset with | .againstBoth _ => .top | _ => .bottom]) time,
   emit "2327-replacing-descendant-accounts-for-the-former-recipients-specific-gift" subject
     "Gerade die aus dem nachgewiesenen Stamm nachrückende pflichtteilsberechtigte Person übernimmt die konkret zugeordnete Anrechnung."
     successorSource (.all [g.applicableAddition a,match g.recipient with | .replacing s => g.replaces a s | _ => .bottom]) time]

def Review.findings (r : Review) : List (Branch String) :=
  let t := r.others.estate.death.tick?
  [emit "2327-total-balance-after-the-distinct-applicable-gift-offsets" r.others.estate.claimant.subject
    (r.amounts.elim "Der Gesamtbetrag ergibt sich nach beiden konkret geprüften Arten der Anrechnung."
      (fun value => s!"Nach den geprüften eigenen Schenkungen verbleiben insgesamt {value.combinedRemaining} kleinere Währungseinheiten ({r.others.estate.inventory.currency})."))
    additionSource r.checked t] ++ r.own.flatMap (·.findings r.others.estate)

namespace Examples

open CompulsoryShareBasics.Examples (living)
open CompulsoryShareGiftSupplement.Examples (position day claimant estate ordinaryLedger fresh evaluation probate otherHeir)

private def giftAt := day 2025 7 1
private def ownFor (id : String) (gross : Nat) : Position :=
  position id claimant.beneficiary.id giftAt gross gross
private def onlySupplement : OwnGift :=
  ⟨ownFor "Eigene kleine Schenkung E11" 50000,.direct,.againstSupplement .yes⟩
private def creditFor (p : Position) (amount : Nat) : CompulsoryShareCredit.Review :=
  let ref := p.gift.ref
  let t := giftAt.tick?.getD 0
  let received : PerformanceBreach.Occurrence := ⟨"Vollzug " ++ ref.transaction,t,.yes⟩
  let x : CompulsoryShareCredit.Transfer :=
    ⟨claimant.key.estate,ref.transaction,"Vertrag zu " ++ ref.transaction,ref.donor,ref.donee,ref.subject,
      received,⟨"Anrechnungsbestimmung für " ++ ref.transaction,t,.yes⟩,.yes,.compulsoryShare .yes,.yes⟩
  ⟨claimant,x,⟨claimant.key.estate,ref.transaction,ref.subject,received.name,t,amount,"EUR",.yes⟩,none,.yes⟩
private def jointPosition := ownFor "Anrechnungszuwendung J23" 400000
private def jointCredit := creditFor jointPosition 400000
private def toBoth : OwnGift := ⟨jointPosition,.direct,.againstBoth jointCredit⟩
private def mixedSmallCreditPosition := ownFor "Kleine Anrechnungszuwendung J24" 50000
private def bulkSupplement : OwnGift :=
  ⟨ownFor "Große gewöhnliche Eigenzuwendung G27" 400000,.direct,.againstSupplement .yes⟩
private def smallJoint : OwnGift := ⟨mixedSmallCreditPosition,.direct,.againstBoth (creditFor mixedSmallCreditPosition 50000)⟩
private def ordinary : Review := ⟨ordinaryLedger,[onlySupplement],.yes⟩
private def joint : Review := {ordinary with own := [toBoth]}
private def mix : Review := {ordinary with own := [bulkSupplement,smallJoint]}
private def wrongGift : OwnGift := {toBoth with offset := .againstBoth {jointCredit with transfer.benefit := "Andere Leistung"}}
private def differentValue : OwnGift := {toBoth with offset := .againstBoth {jointCredit with appraisal.amount := 460000}}
private def nextDescendant := living "Nora"
private def origin := "Zuerst berufene Tochter Hilde"
private def grandchildrenFacts : IntestateSuccession.Facts := ⟨probate,{
  people := [nextDescendant,living otherHeir.person,⟨origin,{atFall := .predeceased}⟩]
  legalRelationshipsReviewed := .yes
  descendants := ⟨[.line origin .yes .yes [.line nextDescendant.id .yes .yes []],.line otherHeir.person .yes .yes []],.yes⟩
  parents := {noEligibleSecondOrder := .yes}
},none,.yes,[],[]⟩
private def grandchild := {claimant with beneficiary := nextDescendant,relation := .descendant 2 .yes}
private def descendantEstate : EstateAssessment := {
  estate with
  claimant := grandchild
  inventory.claimant := grandchild
  quota := .fromIntestate grandchildrenFacts .yes .yes }
private def ancestralGift := position "Zuwendung an ausgefallene Tochter H02" origin giftAt 50000 50000
private def inheritedCheck : Substitution := ⟨grandchild.key,ancestralGift.gift.ref.transaction,origin,grandchild.beneficiary.id,
  ⟨"Vorversterben in Hildes Stamm", (day 2026 4 10).tick?.getD 0,.yes⟩,.predeceased,
  grandchildrenFacts,.yes,.yes,.yes⟩
private def inheritedGift : OwnGift := ⟨ancestralGift,.replacing inheritedCheck,.againstSupplement .yes⟩
private def inherited : Review := ⟨{ordinaryLedger with estate := descendantEstate},[inheritedGift],.yes⟩
private def exemptOwn : OwnGift := {onlySupplement with position.gift.exception := .moralDuty .yes}
private def openGuard (g : Guard) : Bool := !g.established && !g.established false
private def disputed (g : Guard) : Bool := g.gaps.any (·.evidence == .disputed)
private def sharedPerformance : Review :=
  let other := position "Andere Schenkung V25" "Dora" (day 2025 9 1)
  {ordinary with others.giftsToOthers := [{other with gift.completed.event := onlySupplement.position.gift.completed.event}]}

set_option maxHeartbeats 54000000
set_option maxRecDepth 20500

theorem the_same_normalized_own_gift_amount_enters_addition_and_the_supplement_only :
    onlySupplement.addition estate == some 50000 &&
    ordinary.amounts.map (·.supplementaryBeforeOffsets) == some 112500 &&
    ordinary.amounts.map (·.appliedOnlyToSupplement) == some 50000 &&
    ordinary.amounts.map (·.combinedRemaining) == some 362500 &&
    ({onlySupplement with recipient := .unknown}.addition estate).isNone &&
    ({onlySupplement with offset := .unknown}.addition estate) == some 50000 &&
    ({ordinary with own := [{onlySupplement with offset := .unknown}]}.amounts).isNone &&
    ({ordinary with own := [exemptOwn]}.amounts.map Values.combinedRemaining) == some 400000 &&
    (exemptOwn.findings estate).all (fun b => !b.guard.established) &&
    disputed sharedPerformance.checked && sharedPerformance.amounts.isNone := by decide

theorem a_separately_verified_credit_is_applied_once_to_the_combined_total_without_taking_the_other_offset_from_the_ordinary_right :
    joint.amounts.map (·.ordinaryBeforeOffsets) == some 400000 &&
    joint.amounts.map (·.appliedToTotal) == some 400000 &&
    joint.amounts.map (·.combinedRemaining) == some 100000 &&
    mix.amounts.map (·.combinedRemaining) == some 262500 &&
    (wrongGift.checked estate).established false &&
    openGuard (differentValue.offsetBasis estate) := by decide

theorem the_concretely_replacing_descendant_accounts_for_the_predecessors_gift_on_the_same_legal_line :
    (inheritedGift.replaces descendantEstate inheritedCheck).established &&
    inherited.amounts.map (·.combinedRemaining) == some 362500 &&
    ({inheritedGift with recipient := .replacing {inheritedCheck with originalDescendant := otherHeir.person}}.checked
      descendantEstate).established false &&
    disputed ({inheritedGift with recipient := .replacing {
      inheritedCheck with vacancy.name := ancestralGift.gift.completed.event}}.checked descendantEstate) &&
    ({inherited with others.giftsToOthers := [fresh,ancestralGift]}.amounts).isNone := by decide

private def row (id description : String) (r : Review) : PackageCase :=
  ⟨"CPOG-" ++ id,description,r.findings,evaluation.tick?,[],
    ["Hinzurechnungswert, begrenzte gewöhnliche Anrechnung und geprüfte weitergehende Anrechnung werden für die konkrete Person getrennt berechnet."]⟩

def cases : List PackageCase := [
  row "ORDINARY-OWN-GIFT-ENTERS-INVENTORY-AND-ONLY-SUPPLEMENT" "Die eigene Schenkung im angesetzten Wert von 50000 Cent wird dem geprüften Bestand hinzugefügt und ausschließlich auf die sich ergebende Erhöhung angerechnet."
    ordinary,
  row "ADDITION-KNOWN-OFFSET-CLASSIFICATION-OPEN" "Empfang und Wert der eigenen Schenkung sind festgestellt. Ob die Anrechnungsbestimmung nach § 2315 wirkt, ist noch zu prüfen."
    {ordinary with own := [{onlySupplement with offset := .unknown}]},
  row "EXEMPT-OWN-GIFT-DOES-NOT-OPERATE-UNDER-2327" "Für die eigene Schenkung ist die gesetzlich qualifizierte sittliche Pflicht belegt. Es verbleibt die ungeänderte Rechnung zur Drittzuwendung."
    {ordinary with own := [exemptOwn]},
  row "SAME-PERFORMANCE-ID-IN-OWN-AND-THIRD-PARTY-BOOKS" "Eine eigene Schenkung und eine Zuwendung an eine andere Person tragen in beiden Beständen dieselbe Vollzugskennung bei verschiedenen feststehenden Leistungsdaten."
    sharedPerformance,
  row "CREDIT-UNDER-2315-APPLIES-ONCE" "Die konkret auf beide Ansprüche anzurechnende Schenkung von 400000 Cent ist vollständig ermittelt. Aus Gesamtwert und Abzug ergibt sich ein verbleibender Betrag von 100000 Cent."
    joint,
  row "TWO-INDEPENDENT-SCOPES-OF-CREDIT" "Eine große Eigenzuwendung kann die Ergänzung erschöpfen. Der mit einer eigenen § 2315-Anrechnung ermittelte Pflichtteilswert bleibt als getrennte Rechnung erhalten."
    mix,
  row "OTHER-LEGAL-SUBJECT-IN-CREDIT-FILE" "Die konkret nach § 2315 geprüfte Anrechnungsakte betrifft einen anderen Leistungsausschnitt."
    {joint with own := [wrongGift]},
  row "DIFFERENT-LEGAL-VALUATIONS-REMAIN-OPEN" "Für genau dieselbe Zuwendung weicht der geprüfte § 2315-Wert vom ansetzbaren Schenkungswert nach § 2325 ab. Der gemeinsame Wertansatz ist nicht ermittelt."
    {joint with own := [differentValue]},
  row "GIFT-CARRIED-WITH-PROVEN-DESCENDANT-STEM" "Die pflichtteilsberechtigte Enkelin tritt im rechtlich geprüften Stamm an die Stelle der vorverstorbenen Tochter, der die Schenkung ursprünglich zugewendet wurde."
    inherited,
  row "PERFORMANCE-AND-DEATH-SHARE-IDENTITY" "Der frühere Vollzug der Zuwendung und der tatsächlich später eingetretene Tod des ursprünglichen Empfängers tragen dieselbe Kennung."
    {inherited with own := [{inheritedGift with recipient := .replacing {inheritedCheck with vacancy.name := ancestralGift.gift.completed.event}}]},
  row "NO-DOUBLE-ADDITION-OF-PREDECESSORS-GIFT" "Dieselbe Zuwendung an die vorverstorbene Person wird zugleich als Zuwendung an Dritte und als berücksichtigte Eigenzuwendung der Nachrückerin eingereicht."
    {inherited with others.giftsToOthers := [fresh,ancestralGift]}]

end Examples

def package : Package := ⟨"compulsory-share-own-gift-supplement",
  "Hinzurechnung und Anrechnung eigener Schenkungen bei der Pflichtteilsergänzung nach § 2327 BGB",Examples.cases⟩

end GermanLegalLean.BGB.CompulsoryShareOwnGiftSupplement
