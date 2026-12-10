import GermanLegalLean.Statutes.BGB.CompulsoryShareGiftSupplement
import GermanLegalLean.Statutes.BGB.EstateEqualization

namespace GermanLegalLean.BGB.CompulsoryShareCommunityGiftAttribution

open Std.Internal (Rat mkRat)
open CompulsoryShareBasics (fact gap emit)
open CompulsoryShareGiftSupplement (EstateAssessment Position)
open EstateEqualization.MatrimonialProperty (AttributionFact)
open GiftAgreementAndForm (GiftRef)

abbrev halfSource := "bgb.2331.1.1.community-property-gift-is-attributed-by-halves"
abbrev descendantSource := "bgb.2331.1.2.gift-to-descendant-of-only-one-spouse-is-attributed-to-that-spouse"
abbrev ancestorSource := "bgb.2331.1.2.gift-to-ancestor-of-only-one-spouse-is-attributed-to-that-spouse"
abbrev replacementSource := "bgb.2331.1.2.gift-is-attributed-to-the-spouse-bound-to-reimburse-the-community"
abbrev continuedSource := "bgb.2331.2.1.corresponding-attribution-in-a-continued-community-of-property"

inductive Origin where
  | communityOfProperty (partiesAndExactPropertyLegallyEstablished : Evidence)
  | continuedCommunityOfProperty (earlierCommunity : String) (continuedRolesAndExactPropertyLegallyEstablished : Evidence)
  | differentProperty | unknown | disputed
  deriving Repr

structure Scope where
  gift : GiftRef
  first : String
  second : String
  property : String
  origin : Origin
  preciselyThisGiftWasMadeFromThisProperty : Evidence := .unknown
  deriving Repr

structure Review where
  estate : EstateAssessment
  position : Position
  scope : Scope
  onlyParentSpouse : AttributionFact := .unsettled
  onlyDescendantSpouse : AttributionFact := .unsettled
  reimbursingSpouse : AttributionFact := .unsettled
  deriving Repr

def Review.base (r : Review) : Guard :=
  let x := r.scope
  .all [r.position.gift.formationByOpening r.estate,
    .check "Genau dieselbe Schenkung aus dem bezeichneten Vermögensbestand und die jeweils maßgeblichen Personen sind erfasst"
      (x.gift == r.position.gift.ref && !x.property.isEmpty && !x.first.isEmpty && !x.second.isEmpty && x.first != x.second),
    fact halfSource "Die konkrete rechtlich überprüfte Schenkung wurde aus genau diesem Gesamtgut bewirkt"
      x.preciselyThisGiftWasMadeFromThisProperty,
    match x.origin with
    | .communityOfProperty e => fact halfSource "Die genau bezeichneten Personen und der betroffene Gegenstand stehen für diese Zuwendung in der Gütergemeinschaft" e
    | .continuedCommunityOfProperty old e => .all [
        .check "Die fortgesetzte Gütergemeinschaft ist anhand der für diese Zuwendung bestehenden früheren Gütergemeinschaft bezeichnet" !old.isEmpty,
        fact continuedSource "Fortgesetzte Gütergemeinschaft, beteiligte Personen und Zugehörigkeit des konkret verschenkten Gegenstands sind für denselben Zeitpunkt ermittelt" e]
    | .differentProperty => .bottom
    | .unknown => gap halfSource "Gesamtgut der ursprünglichen oder fortgesetzten Gütergemeinschaft ist als Herkunft der konkreten Schenkung bestimmt"
    | .disputed => fact halfSource "Die konkrete Herkunft aus einer Gütergemeinschaft ist streitig" .disputed]

private def claims (d : AttributionFact) (scope : Scope) (who description src : String)
    (isLinealRelationship : Bool := false) : Guard :=
  match d with
  | .noException .yes => fact src description .no
  | .exclusively named .yes =>
    if named != scope.first && named != scope.second then
      fact src "Eine gesetzliche Ausnahme wird einer anderen als den beiden zuordnungsrelevanten Personen zugerechnet" .disputed
    else if isLinealRelationship && named == scope.gift.donee then
      fact src "Der Schenkungsempfänger ist in der behaupteten Abstammungslinie zugleich dieselbe Person" .disputed
    else .check description (named == who)
  | .noException .disputed | .exclusively _ .disputed | .disputed => fact src description .disputed
  | _ => gap src description

def Review.descent (r : Review) (who : String) : Guard :=
  claims r.onlyParentSpouse r.scope who "Der Empfänger ist rechtlicher Abkömmling ausschließlich dieses Ehegatten" descendantSource true

def Review.ancestry (r : Review) (who : String) : Guard :=
  claims r.onlyDescendantSpouse r.scope who "Nur dieser Ehegatte stammt rechtlich vom Empfänger der Schenkung ab" ancestorSource true

def Review.reimbursement (r : Review) (who : String) : Guard :=
  claims r.reimbursingSpouse r.scope who "Dieser Ehegatte hat wegen genau dieser Schenkung dem Gesamtgut Ersatz zu leisten" replacementSource

def Review.exclusivelyAttributed (r : Review) (who : String) : Guard :=
  .any [r.descent who,r.ancestry who,r.reimbursement who]

def Review.distribution (r : Review) (who : String) : Option Rat := do
  let x := r.scope
  if !r.base.established || (who != x.first && who != x.second) then none else
    let own := r.exclusivelyAttributed who
    let other := r.exclusivelyAttributed (if who == x.first then x.second else x.first)
    if own.established && other.established false then some 1
    else if other.established && own.established false then some 0
    else if own.established false && other.established false then some (mkRat 1 2)
    else none

def Review.opposingAttributions (r : Review) : Guard :=
  .all [r.base,r.exclusivelyAttributed r.scope.first,r.exclusivelyAttributed r.scope.second]

inductive EstateAttribution where
  | goesIntoTheSupplement (p : Position)
  | attributableToOtherSpouse
  deriving Repr

def Review.matchesRecordedShare (r : Review) (share : Rat) : Guard :=
  let recorded := r.position.gift.attributed
  let incompatible := match recorded with
    | .direct .yes => share != 1
    | .assessedPart gift scope amount _ .yes =>
      gift == r.position.gift.ref && scope == r.estate.claimant.key.estate && amount != share
    | .assessedPart gift scope amount _ .no =>
      gift == r.position.gift.ref && scope == r.estate.claimant.key.estate && amount == share
    | .assessedPart gift scope _ _ .disputed =>
      gift == r.position.gift.ref && scope == r.estate.claimant.key.estate
    | .disputed => true
    | _ => false
  if incompatible then
    fact halfSource "Der errechnete Anteil widerspricht dem bereits für dieselbe Schenkung und denselben Erbfall festgestellten oder bestrittenen Zurechnungsbefund" .disputed
  else .top

def Review.forDecedent (r : Review) : Option EstateAttribution := do
  let share ← r.distribution r.estate.claimant.estate.decedent
  if !(r.matchesRecordedShare share).established then none
  else if share == 0 then some .attributableToOtherSpouse
  else
    let p := r.position
    some (.goesIntoTheSupplement {p with gift.attributed := .assessedPart p.gift.ref r.estate.claimant.key.estate share "§ 2331 BGB" .yes})

def Review.giftValueForEstate (r : Review) : Option Rat := do
  match ← r.forDecedent with
  | .attributableToOtherSpouse => some 0
  | .goesIntoTheSupplement p => p.amount r.estate

def Review.findings (r : Review) : List (Branch String) :=
  let x := r.scope
  let subject := r.position.gift.ref.transaction ++ " · " ++ x.property ++ " · " ++ x.first ++ " / " ++ x.second
  let time := r.position.gift.transfer.effected.when?.bind (·.tick?)
  let first := r.exclusivelyAttributed x.first
  let second := r.exclusivelyAttributed x.second
  let exclusiveRow := fun key src cause (who rival : String) =>
    emit ("2331-" ++ key) (subject ++ " · " ++ who)
      s!"Die konkret belegte Ausnahme rechnet die ganze Schenkung {who} zu."
      src (.all [r.base,cause who,.deny (r.exclusivelyAttributed rival)]) time
  [emit "2331-both-spouses-share-half-of-the-same-gift" subject
     "Die konkret berücksichtigte Zuwendung gilt als von beiden Ehegatten je zur Hälfte gemacht."
     halfSource (.all [r.base,.deny first,.deny second]) time,
   exclusiveRow "exclusive-descent-first-spouse" descendantSource r.descent x.first x.second,
   exclusiveRow "exclusive-descent-second-spouse" descendantSource r.descent x.second x.first,
   exclusiveRow "exclusive-ancestry-first-spouse" ancestorSource r.ancestry x.first x.second,
   exclusiveRow "exclusive-ancestry-second-spouse" ancestorSource r.ancestry x.second x.first,
   exclusiveRow "reimbursement-first-spouse" replacementSource r.reimbursement x.first x.second,
   exclusiveRow "reimbursement-second-spouse" replacementSource r.reimbursement x.second x.first,
   emit "2331-matrimonial-attribution-also-applies-to-the-continued-community" subject
     "Die konkret geprüfte Zurechnung nach § 2331 wird im festgestellten fortgesetzten Gesamtgut entsprechend verwendet."
     continuedSource (.all [r.base,match x.origin with | .continuedCommunityOfProperty .. => .top | .unknown => gap continuedSource "Die konkret einschlägige Fortsetzung ist geklärt" | _ => .bottom]) time,
   emit "2331-opposing-exclusive-grounding-is-unresolved" subject
     "Belegte gesetzliche Ausnahmegründe weisen auf verschiedene Personen. Die konkrete Zurechnung bleibt offen."
     halfSource (if r.opposingAttributions.established then fact halfSource "Konkurrierende positive Ausnahmetatbestände" .disputed else .bottom) time,
   emit "2331-attributed-share-feeds-the-particular-estate-gift-valuation" (subject ++ " · " ++ r.estate.claimant.estate.decedent)
     ((r.giftValueForEstate).elim "Der für die Ergänzung konkret zurechenbare Teil dieser Zuwendung ist festgestellt."
       (fun amount => s!"Für diesen Erblasser sind {amount} kleinere Währungseinheiten ({r.estate.inventory.currency}) der konkret zugerechneten Schenkung ansetzbar."))
     halfSource (.all [r.base,
       (r.distribution r.estate.claimant.estate.decedent).elim
         (gap halfSource "Der rechtlich einschlägige auf den konkreten Erblasser entfallende Anteil ist bestimmt") (r.matchesRecordedShare ·),
       if r.giftValueForEstate.isSome then .top else gap halfSource "Der danach für die Ergänzung maßgebliche Wert ist beziffert"]) time]

namespace Examples

open CompulsoryShareGiftSupplement.Examples (estate fresh evaluation)

private def unallocated : Position := {fresh with gift.attributed := .unknown}
private def first := "Karl"
private def second := "Eva"
private def community : Scope := ⟨fresh.gift.ref,first,second,"Gesamtgut der Gütergemeinschaft Z4",.communityOfProperty .yes,.yes⟩
private def ordinary : Review :=
  ⟨estate,unallocated,community,.noException .yes,.noException .yes,.noException .yes⟩
private def descent : Review := {ordinary with onlyParentSpouse := .exclusively first .yes}
private def ancestry : Review := {ordinary with onlyDescendantSpouse := .exclusively first .yes}
private def reimbursement : Review := {ordinary with reimbursingSpouse := .exclusively second .yes}
private def continued : Review := {ordinary with scope.origin := .continuedCommunityOfProperty "Ursprüngliches Gesamtgut Z4" .yes}
private def conflict : Review := {ancestry with reimbursingSpouse := .exclusively second .yes}
private def deniedPriorShare : Review := {ordinary with
  position.gift.attributed := .assessedPart fresh.gift.ref estate.claimant.key.estate (mkRat 1 2) "§ 2331 BGB" .no}
private def disputedPriorShare : Review := {ordinary with
  position.gift.attributed := .assessedPart fresh.gift.ref estate.claimant.key.estate (mkRat 1 2) "§ 2331 BGB" .disputed}
private def selfRelated : Review :=
  let gift := CompulsoryShareGiftSupplement.Examples.position "Zuwendung an Eva" second
    (CompulsoryShareGiftSupplement.Examples.day 2025 7 1)
  {ordinary with
    position := {gift with gift.attributed := .unknown}
    scope := {ordinary.scope with gift := gift.gift.ref}
    onlyParentSpouse := .exclusively second .yes}
private def selfAncestor : Review := {
  selfRelated with
  onlyParentSpouse := .noException .yes
  onlyDescendantSpouse := .exclusively second .yes }
private def disputed (g : Guard) : Bool := g.gaps.any (·.evidence == .disputed)

set_option maxHeartbeats 53000000
set_option maxRecDepth 18000

theorem both_halves_or_the_exclusively_related_spouse_supply_the_exact_computed_gift_portion :
    ordinary.distribution first == some (mkRat 1 2) && ordinary.distribution second == some (mkRat 1 2) &&
    ordinary.giftValueForEstate == some 200000 &&
    descent.giftValueForEstate == some 400000 && ancestry.giftValueForEstate == some 400000 &&
    reimbursement.distribution second == some 1 && reimbursement.giftValueForEstate == some 0 := by decide

theorem continued_community_and_incomplete_or_competing_exceptions_keep_their_distinct_status :
    continued.giftValueForEstate == some 200000 && conflict.opposingAttributions.established &&
    conflict.giftValueForEstate.isNone &&
    ({ordinary with onlyParentSpouse := .unsettled}.giftValueForEstate).isNone &&
    ({ordinary with scope.origin := .differentProperty}.giftValueForEstate).isNone &&
    ({ordinary with position := fresh}.giftValueForEstate).isNone := by decide

theorem an_expressly_rejected_or_contested_share_and_self_descent_cannot_supply_a_gift_value :
    disputed (deniedPriorShare.matchesRecordedShare (mkRat 1 2)) &&
    disputed (disputedPriorShare.matchesRecordedShare (mkRat 1 2)) &&
    deniedPriorShare.giftValueForEstate.isNone && disputedPriorShare.giftValueForEstate.isNone &&
    disputed (selfRelated.descent second) && selfRelated.giftValueForEstate.isNone &&
    disputed (selfAncestor.ancestry second) := by decide

private def row (id description : String) (r : Review) : PackageCase :=
  ⟨"CPCG-" ++ id,description,r.findings,evaluation.tick?,[],
    ["Rechtlich festgestellte Herkunft der konkreten Schenkung und der Ausschnitt ihres Zurechnungsanteils sind getrennt geprüft."]⟩

def cases : List PackageCase := [
  row "EACH-SPOUSE-ATTRIBUTED-ONE-HALF" "Die konkrete Schenkung stammt nachweislich aus dem Gesamtgut. Die Ausnahmegründe sind für beide Ehegatten geklärt und ausgeschlossen."
    ordinary,
  row "EXCLUSIVELY-FROM-ONE-PARENT-SPOUSE" "Der Empfänger ist rechtlich allein Abkömmling Karls. Dieser Umstand ist für die konkret bezeichnete Schenkung belegt."
    descent,
  row "EXCLUSIVELY-ONE-SPOUSE-IS-DESCENDED-FROM-DONEE" "Nur Karl stammt vom Empfänger des konkret verschenkten Gegenstands ab. Die andere Verwandtschaftsrichtung ist gesondert geprüft."
    ancestry,
  row "OTHER-SPOUSE-MUST-REIMBURSE-COMMUNITY" "Eva ist wegen genau dieser Übertragung zum Ersatz an das Gesamtgut verpflichtet. Für den untersuchten Erblasser fällt aus dieser Schenkung kein zuzurechnender Anteil an."
    reimbursement,
  row "CONTINUED-COMMUNITY-SAME-ATTRIBUTION" "Die rechtlich fortgesetzte Gütergemeinschaft, ihre maßgeblichen Beteiligten und dieselbe zugewendete Sache aus dem Gesamtgut sind festgestellt."
    continued,
  row "OPPOSING-EXCLUSIVE-GROUNDS" "Die konkrete Abstammungsbeziehung und die belegte Ersatzpflicht weisen die ganze Zuwendung jeweils verschiedenen Personen zu."
    conflict,
  row "PARTIAL-DEFAULT-FACTS-OPEN" "Die Gesamtgutszuordnung ist festgestellt. Die konkret erhebliche exklusive Abstammungslinie ist noch nicht rechtlich bestimmt."
    {ordinary with onlyParentSpouse := .unsettled},
  row "CONTRARY-CLAIM-IN-ESTATE-VALUATION" "Eine frühere geschlossene Wertakte weist den vollen Gegenstand demselben Erblasser zu. Die konkrete Gesamtgutsbeurteilung würde nur einen hälftigen Anteil ergeben."
    {ordinary with position := fresh},
  row "SAME-SHARE-REJECTED-IN-PRIOR-EXAMINATION" "Die nun errechnete hälftige Zurechnung wurde in der früheren Akte für genau dieselbe Schenkung und denselben Erbfall ausdrücklich verneint."
    deniedPriorShare,
  row "CANNOT-BE-OWN-DESCENDANT" "Eva soll Empfängerin und zugleich in genau derselben Zuordnungsakte rechtlich ihr eigener Abkömmling sein."
    selfRelated]

end Examples

def package : Package := ⟨"compulsory-share-community-gift-attribution",
  "Zurechnung von Schenkungen aus dem Gesamtgut nach § 2331 BGB",Examples.cases⟩

end GermanLegalLean.BGB.CompulsoryShareCommunityGiftAttribution
