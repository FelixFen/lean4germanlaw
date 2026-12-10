import GermanLegalLean.Statutes.BGB.CompulsoryShareTestamentaryBurden
import GermanLegalLean.Statutes.BGB.TestamentaryLegacyAccretion
import GermanLegalLean.Statutes.BGB.CompulsoryShareElections
import GermanLegalLean.Examples.CompulsoryShareBurdenElectionFixtures

namespace GermanLegalLean.BGB.CompulsoryShareLegacyDisclaimerBurden

open Std.Internal (Rat)
open CompulsoryShareBasics (LiableHeir fact gap emit)
open CompulsoryShareTestamentaryBurden (Load Appraisal)
open CompulsoryShareElections (Legatee ElectionFile)
open TestamentaryLegacyElection (ElectionKey)
open TestamentaryLegacyAllocation (Legacy)

abbrev source := "bgb.2321.1.beneficiary-of-the-compulsory-legatees-disclaimer-carries-the-load-to-value-of-gain"

inductive Participant where
  | heir (h : LiableHeir)
  | legatee (otherGift : Legacy) (person : String) (vestedForThePartyInThisExtent : Evidence)

def Participant.person : Participant → String
  | .heir h => h.person
  | .legatee _ p _ => p

def Participant.qualified (party : Participant) (p : Load) : Guard := match party with
  | .heir h => h.isOtherHeir p.right.claimant source
  | .legatee a who vested => .all [a.guard [source],
      .check "Vermächtnisnehmer ist als Beteiligter am konkret geprüften Erbfall identifiziert"
        (!who.isEmpty && a.scope.key.caseId == p.right.claimant.estate.id && a.scope.key.fall == p.right.opening.atTime &&
          a.scope.key.estate == p.right.claimant.estate.estate && a.scope.key.testator == p.right.claimant.estate.decedent &&
          a.scope.asOf == p.right.claimant.estate.asOf),
      fact source "Das eigene Vermächtnis dieses Beteiligten ist im rechtlich erfassten Umfang wirksam angefallen" vested]

inductive Cause where
  | releasedObligation (previous : TestamentaryLegacyAllocation.Burden.Facts) (thatBurdenActuallyCeasedThroughTheDisclaimer : Evidence)
  | accretion (plan : TestamentaryLegacyAccretion.Accretion.Facts)
      (route : TestamentaryLegacyAccretion.Accretion.Route) (valueOfWholeLegacyPosition : Appraisal)
  | reviewedOther (legalBasis : String) (preciselyCausedIncrementOfThePersonsPosition : Evidence)
  | unknown | disputed

structure Advantage where
  formerGift : ElectionKey
  beneficiary : String
  gainId : String
  assessedIncrease : Appraisal
  cause : Cause

private def electionMatch (d : TestamentaryLegacyElection.Facts) (l : Legatee)
    (a : TestamentaryLegacyAccretion.Accretion.Facts) : Bool :=
  a.vacancy.scope == l.grant.key.scope && a.vacancy.departed == l.grant.original &&
    a.vacancy.event == d.declaration.id && some a.vacancy.observedAt == d.declaration.received.time &&
    (match a.reason with
     | .renunciation e => e.key == a.vacancy && e.burdened == d.declaration.to
     | _ => false)

def Advantage.bound (g : Advantage) (p : Load) (l : Legatee) (file : ElectionFile) (who : String) : Guard := .all [
  .check "Vorteil, Bedachter und Ausschlagung betreffen genau dasselbe Vermächtnis mit demselben rechtlichen Ausschnitt"
    (g.formerGift == l.grant.key && g.beneficiary == who && who != l.grant.original && !g.gainId.isEmpty),
  g.assessedIncrease.bound p.account g.gainId who source,
  match g.cause with
  | .releasedObligation previous ceased => .all [previous.burdened,
      .check "Die konkret erloschene frühere Beschwer liegt bei genau diesem Empfänger und betraf das ausgeschlagene Vermächtnis"
        (previous.holder == who && previous.legacy.scope.key == l.grant.key.scope &&
          previous.legacy.scope.asOf == l.grant.legacy.scope.asOf),
      fact source "Diese rechtlich bestehende Belastung ist für diese Person infolge der konkret belegten Ausschlagung tatsächlich weggefallen" ceased]
  | .accretion records route whole => .all [
      file.actualDisclaimer l,
      file.actualRenunciation.elim (gap source "Das für die konkrete Anwachsung maßgebliche Lebensereignis der Ausschlagung ist verbunden")
        (fun d => .check "Anwachsungsakte erfasst exakt die frühere Position und dieses bestimmte Wirksamwerden der Ausschlagung"
          (electionMatch d l records && records.scope.asOf == l.grant.legacy.scope.asOf &&
            d.declaration.received.time.any (· ≤ p.account.measuredAt))),
      records.admitted route,
      whole.bound p.account l.grant.legacy.scope.subject who source,
      (match records.additions route with
       | some gains =>
         let selected := (gains.filter (·.recipient == who)).foldl (fun v i => v + i.gainedShare) 0
         .check "Der konkret berechnete positive Anwachsungsanteil entspricht dem bezifferten Vorteil"
          (0 < selected && g.assessedIncrease.value == whole.value * selected)
       | none => gap source "Der bezifferte Anteil an der konkret belegten Anwachsung ist für die Person ermittelt")]
  | .reviewedOther legalBasis qualifies => .all [
      .check "Andere für den konkreten Vorteil rechtlich geprüfte Anspruchsgrundlage ist bezeichnet" !legalBasis.isEmpty,
      fact source "Der bezeichnete Begünstigte hat gerade durch diese Ausscheidensfolge einen Vorteil im geprüften Umfang erlangt" qualifies]
  | .unknown => gap source "Einfluss der konkreten Ausschlagung auf die Vermögensposition des betrachteten Beteiligten ist geklärt"
  | .disputed => fact source "Ursächlicher Zusammenhang zwischen dieser Ausschlagung und dem behaupteten Vorteil ist streitig" .disputed]

structure Review where
  load : Load
  legacy : Legatee
  election : ElectionFile
  benefitingParty : Participant
  otherParty : Participant
  advantage : Advantage
  otherTestamentaryAllocationDoesNotControlThisInternalRelation : Evidence := .unknown

def Review.disclaimerByAssessment (r : Review) : Guard := .all [r.election.disclaimed r.legacy,
  .any [.all [r.election.actualDisclaimer r.legacy,
      .check "Die konkrete Ausschlagung ist beim Beschwerten bis zum geprüften Bewertungsstichtag zugegangen"
        (r.election.actualRenunciation.any (fun d => d.declaration.received.time.any (· ≤ r.load.account.measuredAt)))],
    .all [r.election.fictiveDisclaimer r.legacy,
      .check "Die rechtlich ermittelte Aufforderungsfrist ist bis zum geprüften Bewertungsstichtag abgelaufen"
        (r.election.request.any (fun f => f.deadline.firstAfterEnd ≤ r.load.account.measuredAt))]]]

def Review.otherPositionStillCompatible (r : Review) : Guard := match r.otherParty with
  | .legatee a who .yes =>
    if a.scope.key == r.legacy.grant.key.scope && who == r.legacy.grant.original && r.disclaimerByAssessment.established then
      fact source "Dieselbe vermächtnisnehmende Person soll im genau ausgeschlagenen Ausschnitt zugleich weiterhin berechtigt sein" .disputed
    else .top
  | _ => .top

def Review.bound (r : Review) : Guard := .all [r.load.bound source,r.legacy.bound,r.disclaimerByAssessment,
  .check "Vom Pflichtteilsberechtigten ausgeschlagenes Vermächtnis und die konkrete Pflichtteilslast betreffen dieselbe Person und denselben Erbfall"
    (r.legacy.claimant.key == r.load.right.claimant.key && r.legacy.claimant.estate.asOf == r.load.right.claimant.estate.asOf),
  r.benefitingParty.qualified r.load,r.otherParty.qualified r.load,
  r.otherPositionStillCompatible,
  .check "Innenverhältnis betrifft zwei unterscheidbare rechtlich beteiligte Personen" (r.benefitingParty.person != r.otherParty.person),
  fact source "Keine vorrangige abweichende testamentarische Zuweisung entscheidet dieselbe interne Last"
    r.otherTestamentaryAllocationDoesNotControlThisInternalRelation,
  r.advantage.bound r.load r.legacy r.election r.benefitingParty.person]

def Review.internallyOwed (r : Review) : Option Rat :=
  if r.bound.established then
    some (if r.advantage.assessedIncrease.value ≤ r.load.balance.value then r.advantage.assessedIncrease.value else r.load.balance.value)
  else none

def Review.positiveBurden (r : Review) : Guard := .all [r.bound,
  r.internallyOwed.elim (gap source "Die demselben Vorteil zuzuordnende Pflichtteilslast ist beziffert")
    (fun amount => .check "Der erlangte Vorteil trägt einen positiven Teil der Pflichtteilslast" (0 < amount))]

def Review.findings (r : Review) : List (Branch String) :=
  let subject := r.benefitingParty.person ++ " · " ++ r.otherParty.person ++ " · " ++ r.legacy.grant.legacy.scope.subject
  [emit "2321-the-beneficiary-of-that-disclaimer-internally-carries-the-capped-burden" subject
    (r.internallyOwed.elim "Wer durch diese Vermächtnisausschlagung einen zugeordneten Vorteil erlangt, trägt im geprüften Innenverhältnis die dementsprechende Pflichtteilslast."
      (fun n => s!"Aus der geprüften Vermächtnisausschlagung sind {n} kleinere Währungseinheiten ({r.load.account.currency}) der Pflichtteilslast intern zu tragen."))
    source r.positiveBurden (some r.load.account.measuredAt)]

namespace Examples

open Std.Internal (mkRat)
open CompulsoryShareBasics (estateKey)
open CompulsoryShareBasics.Examples (anna heir probate)
open CompulsoryShareTestamentaryBurden.Examples (appraise load)
open GermanLegalLean.Examples.CompulsoryShareBurdenElectionFixtures (act allocated legatee notice)
private def other := "Dora Alt"
private def otherHeir : Participant := .heir ⟨estateKey probate,other,.yes⟩
private def renunciation := act .renunciation
private def benefit : Advantage :=
  ⟨legatee.grant.key,heir.person,"Wegfall der tatsächlich belastenden Geldzahlung",
    appraise "Wegfall der tatsächlich belastenden Geldzahlung" heir.person 75000,
    .releasedObligation allocated .yes⟩
private def review : Review := ⟨load,legatee,{actualRenunciation := some renunciation},.heir heir,otherHeir,benefit,.yes⟩
private def retained : Review := {
  review with
  election := {retainedProof := some ⟨legatee.grant.key,400,.yes⟩}
  advantage.cause := .releasedObligation allocated .no }
private def hypothetical : Review := {review with election := {request := some notice}}
private def member := "Clara Alt"
private def increaseSource : TestamentaryLegacyAccretion.Accretion.Facts :=
  let l := legatee.grant.legacy
  let key : TestamentaryLegacyAccretion.Accretion.LossKey :=
    ⟨l.scope.key,anna.beneficiary.id,"Ausgefallene Mitbedachte",renunciation.declaration.id,220⟩
  let checked : TestamentaryLegacyAccretion.Accretion.Examination := ⟨key,l.scope.key.extent,.yes⟩
  ⟨l,
    .independentlyCertified ⟨l.scope.key,400,
      ⟨[⟨anna.beneficiary.id,key.appointment,none,mkRat 1 2⟩,⟨member,"Fortbestehender eigener Teil",none,mkRat 1 2⟩],0⟩,.yes,.yes⟩,
    key,.renunciation ⟨key,heir.person,heir.person,.at 220,.yes,.yes,.opening .yes⟩,
    .noneInThisScope checked,.missingAfterReview checked,[⟨key,member,"Fortbestehender eigener Teil",220,.yes⟩],.yes,.yes⟩
private def accreted : Review := {
  review with
  benefitingParty := .legatee legatee.grant.legacy member .yes
  advantage := ⟨legatee.grant.key,member,"Zuwachs aus der konkret ausgeschlagenen Zuwendung",
    appraise "Zuwachs aus der konkret ausgeschlagenen Zuwendung" member 100000,
    .accretion increaseSource .allRemaining (appraise legatee.grant.legacy.scope.subject member 200000)⟩ }
private def openGuard (g : Guard) : Bool := !g.established && !g.established false
private def disputed (g : Guard) : Bool := g.gaps.any (·.evidence == .disputed)
private def formerlySamePosition : Participant :=
  .legatee legatee.grant.legacy legatee.grant.original .yes
private def legitimatelyDifferentPosition : Participant :=
  .legatee {legatee.grant.legacy with scope.gift.clause := "Separates nicht ausgeschlagenes Vermächtnis U22"} legatee.grant.original .yes

set_option maxHeartbeats 53000000
set_option maxRecDepth 16000

theorem the_same_effective_disclaimer_and_actual_gain_limit_the_internal_payment :
    review.positiveBurden.established &&
    review.internallyOwed == some 75000 &&
    ({review with advantage.assessedIncrease.value := 470000}.internallyOwed) == some 300000 &&
    ({review with advantage.formerGift.scope.extent := "Fremder Leistungsumfang"}.positiveBurden).established false &&
    ({review with advantage.assessedIncrease.account.currency := "CHF"}.positiveBurden).established false &&
    disputed ({review with otherParty := formerlySamePosition}.positiveBurden) &&
    ({review with otherParty := legitimatelyDifferentPosition}.positiveBurden).established &&
    openGuard ({review with advantage.cause := .unknown}.positiveBurden) := by decide

theorem fiction_and_an_actual_accretion_require_their_own_timing_and_compensable_gain :
    retained.positiveBurden.established false && hypothetical.positiveBurden.established &&
    ({hypothetical with election.request := some {
      notice with deadline.firstAfterEnd := 340,window.firstAfterEnd := 340}}.positiveBurden).established false &&
    accreted.internallyOwed == some 100000 &&
    ({accreted with advantage.assessedIncrease.value := 175000}.positiveBurden).established false := by decide

private def row (id description : String) (outcomes : List (Branch String)) : PackageCase :=
  ⟨"CPDB-" ++ id,description,outcomes,some 400,[],
    ["Die Rechtsfolge ordnet einen konkret erlangten Vorteil im Innenverhältnis zu. Schuldner und Einreden gegenüber dem Pflichtteilsgläubiger werden davon getrennt untersucht."]⟩

def cases : List PackageCase := [
  row "VALID-DISCLAIMER-RELEASES-BURDEN" "Anna hat das genau bezeichnete Vermächtnis wirksam ausgeschlagen. Beate wird konkret von einer Belastung im Wert von 75000 Cent frei. Die Pflichtteilslast ist höher."
    review.findings,
  row "CAP-AT-ACTUAL-LIABILITY" "Der auf dieselbe Weise zugewiesene Vorteil von 470000 Cent übersteigt die konkrete Pflichtteilslast von 300000 Cent."
    ({review with advantage.assessedIncrease.value := 470000}.findings),
  row "RETAINED-INSTEAD-OF-DISCLAIMED" "Im benannten Umfang blieb das Vermächtnis bestehen. Die entsprechende Beschwer blieb nachweislich bestehen."
    retained.findings,
  row "UNDETERMINED-GAIN" "Die wirksame Ausschlagung ist belegt. Der konkret behauptete Vermögensvorteil wird nicht nachvollziehbar auf ihren Eintritt zurückgeführt."
    ({review with advantage.cause := .unknown}.findings),
  row "DISPUTED-RETAINED-SAME-GIFT" "Die wirksam ausschlagende Person wird für den exakt ausgeschlagenen Ausschnitt weiterhin als berechtigte Vermächtnisnehmerin geführt."
    ({review with otherParty := formerlySamePosition}.findings),
  row "FICTION-AFTER-REQUESTED-DEADLINE" "Eine angemessene Aufforderungsfrist nach §2307 Abs. 2 ist ohne frühere Annahme abgelaufen. Der konkret beim Erben erlangte Vorteil ist belegt."
    hypothetical.findings,
  row "FICTION-NOT-YET-EFFECTIVE" "Der tatsächliche Fristablauf liegt erst nach dem Bewertungsstichtag, obwohl er der später abschließend ansehbaren Akte bereits bekannt ist."
    ({hypothetical with election.request := some {notice with deadline.firstAfterEnd := 340,window.firstAfterEnd := 340}}.findings),
  row "ACCRETION-VALUE-FROM-SPECIFIC-GAIN" "Clara war zur Hälfte mitbedacht. Durch gerade diese wirksame Ausschlagung wächst ihr ein weiterer Halbanteil an. Der gesamte erfasste Gegenstand ist mit 200000 Cent bewertet."
    accreted.findings,
  row "ACCRETION-VALUE-INCONSISTENT" "Für dieselbe rechnerisch belegte halbe Anwachsung wird ein nicht dazu passender Vorteil von 175000 Cent behauptet."
    ({accreted with advantage.assessedIncrease.value := 175000}.findings)]

end Examples

def package : Package := ⟨"compulsory-share-legacy-disclaimer-burden",
  "Innenzuordnung nach Ausschlagung eines Vermächtnisses nach § 2321 BGB",Examples.cases⟩

end GermanLegalLean.BGB.CompulsoryShareLegacyDisclaimerBurden
