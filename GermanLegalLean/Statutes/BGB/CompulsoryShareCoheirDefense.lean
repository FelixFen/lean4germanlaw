import GermanLegalLean.Statutes.BGB.CompulsoryShareTestamentaryBurden
import GermanLegalLean.Statutes.BGB.CoheirLiabilityAfterPartition

namespace GermanLegalLean.BGB.CompulsoryShareCoheirDefense

open Std.Internal (Rat)
open CompulsoryShareBasics (LiableHeir fact gap emit positiveDifference)
open CompulsoryShareTestamentaryBurden (Load Appraisal ProtectedPosition)
open CoheirLiabilityAfterPartition (EstateStatus)
open ClaimReleaseAndAssignment (ClaimRef)
open PerformanceBreach (Occurrence)

abbrev defenseSource := "bgb.2319.1.post-division-coheir-can-preserve-own-compulsory-share-against-another"
abbrev lossSource := "bgb.2319.2.other-heirs-liable-for-the-resulting-deficiency"

structure Review where
  load : Load
  divided : EstateStatus
  protectedHeir : ProtectedPosition
  valueRetainedAfterDivisionBeforeThisClaim : Appraisal

def Review.holder (r : Review) : String := r.protectedHeir.person.beneficiary.id

def Review.membership (r : Review) (person : String) (src : String) : Guard :=
  match r.divided.community.members.filter (·.person == person) with
  | [m] => fact src "Feststellung der Miterbenstellung beim konkret geprüften Erbfall" m.heirAtFall
  | [] =>
    if r.divided.community.rosterCompleteForFall == .yes then .bottom
    else gap src "Die Stellung als Miterbe im geprüften Erbfall ist festgestellt"
  | _ => fact src "Für dieselbe Person liegen mehrere nicht zusammengeführte Mitgliedschaftsbelege vor" .disputed

def Review.receiptAtDivision (r : Review) : Guard :=
  let time := r.divided.divisionTime
  match time,r.divided.community.members.filter (·.person == r.holder) with
  | some t,[m] =>
    let position := m.statusAt r.holder t [defenseSource]
    if position.established false && r.valueRetainedAfterDivisionBeforeThisClaim.properMeasureForThisPosition == .yes then
      fact defenseSource "Die als konkret erhaltene Teilungsposition bewertete Miterbschaft und ihre ausdrückliche Verneinung bei derselben Teilung widersprechen sich" .disputed
    else position
  | _,_ => gap defenseSource "Teilungswert und Mitgliedschaft sind für dieselbe Person beim konkreten Vollzug der Teilung zugeordnet"

def Review.eligibility (r : Review) : Guard :=
  let t := r.load.account.measuredAt
  let c := r.divided.context
  let a := r.load.right.claimant.estate
  .all [r.load.bound defenseSource,r.protectedHeir.bound r.load r.holder defenseSource,
    .check "Gläubiger und der den eigenen Pflichtteil verteidigende Miterbe sind verschiedene Personen im selben Erbfall"
      (c.id == a.id && c.estate == a.estate && c.decedent == a.decedent && c.fallAt == a.fallAt && c.asOf == a.asOf &&
        r.holder != r.load.right.identity.originalCreditor && r.holder == r.load.right.debtor.person),
    r.membership r.holder defenseSource,
    if r.divided.divisionTime == some t then
      gap defenseSource "Vollzug der Teilung liegt bei gleichem Zeitzeichen nachweislich vor dem geprüften Leistungsverweigerungszeitpunkt"
    else r.divided.divided t [defenseSource],
    r.receiptAtDivision,
    r.valueRetainedAfterDivisionBeforeThisClaim.bound r.load.account "Erhaltener Teilungswert vor Befriedigung der Last" r.holder defenseSource]

def Review.refusalCeiling (r : Review) : Option Rat :=
  if !r.eligibility.established then none else
    let minimum := r.protectedHeir.ownCompulsoryValue.value
    let retained := r.valueRetainedAfterDivisionBeforeThisClaim.value + r.protectedHeir.retainedApartFromThisBenefit.value
    let available := positiveDifference retained minimum
    some (positiveDifference r.load.balance.value available)

def Review.mayRefuse (r : Review) : Guard := .all [r.eligibility,
  r.refusalCeiling.elim (gap defenseSource "Der zur Sicherung erforderliche Teil der festgestellten Forderung ist beziffert")
    (fun v => .check "Der Miterbe muss einen positiven Betrag zurückbehalten, um seinen eigenen Pflichtteil zu sichern" (0 < v))]

structure Exercise where
  right : ClaimRef
  bearer : String
  refusal : Occurrence
  actuallyWithheld : Appraisal
  actualRefusalForThisClaim : Evidence := .unknown
  becameUnpaidThroughThisDefence : Evidence := .unknown
  deriving Repr

def Exercise.explainsLoss (e : Exercise) (r : Review) : Guard :=
  let account := r.load.account
  .all [r.mayRefuse,
    .check "Ausfallakte betrifft denselben Miterben, dieselbe Pflichtteilsforderung und denselben zeitlichen Stand"
      (e.right == r.load.right.identity && e.bearer == r.holder && !e.refusal.name.isEmpty && e.refusal.atTime == account.measuredAt),
    e.refusal.observed r.divided.context.asOf "Konkrete Verweigerung gegenüber dem anderen Pflichtteilsberechtigten ist erfasst" [lossSource],
    if e.refusal.name == r.load.right.opening.name && e.refusal.established == .yes && r.load.right.opening.established == .yes then
      fact lossSource "Der konkrete Erbfall und die spätere Leistungsverweigerung tragen dieselbe Ereigniskennung" .disputed
    else .top,
    e.actuallyWithheld.bound account "Tatsächlich ausgefallener Pflichtteilsteil" e.bearer lossSource,
    (match r.refusalCeiling with
     | some v => .check "Genau der ausgefallene Betrag liegt innerhalb der gesetzlichen Verweigerungsbefugnis"
        (0 < e.actuallyWithheld.value && e.actuallyWithheld.value ≤ v)
     | none => gap lossSource "Die zulässige Verweigerungshöhe ist beziffert"),
    fact lossSource "Die Verweigerungserklärung betrifft die festgestellte Pflichtteilsforderung" e.actualRefusalForThisClaim,
    fact lossSource "Dieser Betrag ist durch die konkret nachgewiesene pflichtteilsbedingte Verweigerung ausgefallen"
      e.becameUnpaidThroughThisDefence]

def Exercise.otherHeirFacesLoss (e : Exercise) (r : Review) (h : LiableHeir) : Guard :=
  .all [e.explainsLoss r,h.isOtherHeir r.load.right.claimant lossSource,
    .check "Die Ausfallhaftung betrifft einen anderen Erben als den sein Eigenrecht schützenden Miterben" (h.person != r.holder),
    r.membership h.person lossSource]

def Review.findings (r : Review) (actual : Option Exercise := none) (other : Option LiableHeir := none) : List (Branch String) :=
  let subject := r.load.right.identity.id ++ " · " ++ r.holder
  let time := some r.load.account.measuredAt
  [emit "2319-coheir-may-protect-own-compulsory-share-after-final-division" subject
     (r.refusalCeiling.elim "Nach der Teilung ist die Befriedigung nur im zur Sicherung des eigenen Pflichtteils nötigen Umfang verweigerbar."
       (fun v => s!"Die Leistungsverweigerung reicht nach der Teilung bis {v} kleinere Währungseinheiten ({r.load.account.currency})."))
     defenseSource r.mayRefuse time,
   emit "2319-detected-loss-is-borne-by-the-other-verified-heir" subject
     (match actual,other with
      | some e,some h => s!"{h.person} haftet als anderer Erbe für den durch die belegte Verweigerung verursachten Ausfall von {e.actuallyWithheld.value} kleineren Währungseinheiten ({r.load.account.currency})."
      | _,_ => "Die übrigen Erben haften für den tatsächlich durch die gesetzliche Verweigerung ausgefallenen Betrag.")
     lossSource (match actual,other with
       | some e,some h => e.otherHeirFacesLoss r h
       | _,_ => gap lossSource "Tatsächlicher Ausfall und der weitere konkret in Anspruch genommene Erbe sind nachgewiesen") time]

namespace Examples

open CompulsoryShareBasics.Examples (heir probate)
open CompulsoryShareTestamentaryBurden.Examples (appraise basis load minimumFor)
open CompulsoryShareBasics (estateKey)

private def second := "Dora Alt"
private def estate : EstateInterimAdministration.Estate :=
  ⟨probate.id,probate.description,probate.decedent,probate.estate,160,400,.yes,.yes⟩
private def member (id : String) : EstateCommunity.Member := ⟨id,.yes,160,280,.yes,.no,some ⟨1,2⟩,.yes⟩
private def division : EstateStatus :=
  ⟨⟨estate,[member heir.person,member second],.yes,.yes,.completed (.at 280) .yes⟩,.yes⟩
private def actual : Review := ⟨load,division,minimumFor heir.person 200000,
  appraise "Erhaltener Teilungswert vor Befriedigung der Last" heir.person 260000⟩
private def refusal : Exercise := ⟨basis.identity,heir.person,⟨"Teilweise Weigerung am t320",320,.yes⟩,
  appraise "Tatsächlich ausgefallener Pflichtteilsteil" heir.person 200000,.yes,.yes⟩
private def other : LiableHeir := ⟨estateKey probate,second,.yes⟩
private def before : Review := {actual with divided.community.division := .undividedThrough 350 .yes}
private def sameMark : Review := {actual with divided.community.division := .completed (.at 320) .yes}
private def withdrawn : Review := {
  actual with divided.community.members := [{member heir.person with through := 250},member second] }
private def openGuard (g : Guard) : Bool := !g.established && !g.established false
private def disputed (g : Guard) : Bool := g.gaps.any (·.evidence == .disputed)

set_option maxHeartbeats 34000000
set_option maxRecDepth 12000

theorem the_divided_coheir_can_retain_only_the_amount_needed_to_preserve_their_own_right :
    actual.refusalCeiling == some 240000 &&
    actual.mayRefuse.established && before.mayRefuse.established false &&
    openGuard sameMark.mayRefuse && disputed withdrawn.mayRefuse &&
    ({actual with valueRetainedAfterDivisionBeforeThisClaim.value := 500000}.mayRefuse).established false := by decide

theorem the_other_heir_answers_for_the_proved_shortfall_but_only_after_that_actual_exercise :
    (refusal.otherHeirFacesLoss actual other).established &&
    (refusal.otherHeirFacesLoss actual heir).established false &&
    ({refusal with actuallyWithheld.value := 300000}.otherHeirFacesLoss actual other).established false &&
    openGuard ({refusal with becameUnpaidThroughThisDefence := .unknown}.otherHeirFacesLoss actual other) &&
    ({refusal with right.id := "Andere Pflichtteilsforderung"}.otherHeirFacesLoss actual other).established false := by decide

private def row (id description : String) (outcomes : List (Branch String)) : PackageCase :=
  ⟨"CPHD-" ++ id,description,outcomes,some 400,[],
    ["Der konkret festgestellte Ausfall aus gegenwärtiger Verweigerung ist von der Befugnis und den sonstigen Haftungsvoraussetzungen getrennt."]⟩

def cases : List PackageCase := [
  row "REFUSAL-ONLY-AFTER-DIVISION" "Die vollständige Teilung ist bei t=280 belegt. Beate hat 260000 Cent und einen eigenen Pflichtteil von 200000 Cent. Gegen dieselbe Pflichtteilsforderung von 300000 Cent darf sie bis zu 240000 Cent verweigern."
    actual.findings,
  row "ALREADY-COVERED" "Beate verbleiben vor Begleichung der Schuld 500000 Cent. Auch ohne Kürzung bleibt ihr voller eigener Pflichtteil."
    ({actual with valueRetainedAfterDivisionBeforeThisClaim.value := 500000}.findings),
  row "ESTATE-STILL-UNDIVIDED" "Die Erbengemeinschaft ist bis nach dem geprüften Vorgang nachweislich noch nicht geteilt."
    before.findings,
  row "DIVISION-ORDER-OPEN" "Die Teilung ist bei demselben Zeitzeichen wie der geprüfte Vorgang erfasst. Die genaue Reihenfolge ist offen."
    sameMark.findings,
  row "DIVISION-RECEIPT-CONTRADICTS-EXCLUDED-MEMBERSHIP" "Beate war beim Erbfall Miterbin. Beim konkreten Teilungsvollzug soll sie zugleich bereits ausgeschieden gewesen sein und den fraglichen Teilungswert als Miterbin erhalten haben."
    withdrawn.findings,
  row "ACTUAL-SHORTFALL-TO-OTHER-HEIR" "Beate macht ihre Einrede tatsächlich geltend. Von der Forderung fallen deshalb konkret 200000 Cent aus. Dora ist weitere Miterbin."
    (actual.findings (some refusal) (some other)),
  row "SHORTFALL-CAUSE-OPEN" "Die Verweigerung ist belegt. Ob gerade diese gesetzliche Verweigerung den angegebenen Ausfall verursacht hat, ist nicht ermittelt."
    (actual.findings (some {refusal with becameUnpaidThroughThisDefence := .unknown}) (some other)),
  row "REFUSING-HEIR-NOT-THE-OTHER" "Die ausfallbedingte Haftung wird erneut gegen die Person geltend gemacht, die ihren eigenen Pflichtteil geschützt hat."
    (actual.findings (some refusal) (some heir))]

end Examples

def package : Package := ⟨"compulsory-share-coheir-defense",
  "Einrede des pflichtteilsberechtigten Miterben und Ausfallhaftung nach § 2319 BGB",Examples.cases⟩

end GermanLegalLean.BGB.CompulsoryShareCoheirDefense
