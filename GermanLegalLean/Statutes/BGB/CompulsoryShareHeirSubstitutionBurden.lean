import GermanLegalLean.Statutes.BGB.CompulsoryShareTestamentaryBurden
import GermanLegalLean.Statutes.BGB.CompulsoryShareElections
import GermanLegalLean.Examples.CompulsoryShareBurdenElectionFixtures

namespace GermanLegalLean.BGB.CompulsoryShareHeirSubstitutionBurden

open Std.Internal (Rat)
open CompulsoryShareBasics (LiableHeir estateKey fact gap emit positiveDifference)
open CompulsoryShareTestamentaryBurden (Load Appraisal)
open CompulsoryShareElections (Legatee ElectionFile)

abbrev cashSource := "bgb.2320.1.1.statutory-replacement-heir-internally-bears-the-compulsory-share-to-value-of-gain"
abbrev legacySource := "bgb.2320.1.1.statutory-replacement-heir-internally-bears-the-accepted-legacy-within-the-gain"
abbrev doubtSource := "bgb.2320.2.1.corresponding-internal-burden-of-testamentary-successor-in-interpretive-doubt"

private def least (a b : Rat) : Rat := if a ≤ b then a else b

def relativeShare (f : List IntestateSuccession.Share) (who : String) : Rat :=
  IntestateSuccession.shareSum (f.filter (·.person == who))

structure StatutoryEntry where
  hypotheticalKeepingClaimant : IntestateSuccession.Facts
  actualStatutorySuccession : IntestateSuccession.Facts
  comparableNetEstate : Appraisal
  attributionOfIncreasedShareToThisSpecificVacancy : Evidence := .unknown
  deriving Repr

private def matchingSource (f : IntestateSuccession.Facts) (p : Load) : Bool :=
  estateKey f.context == p.account.estate && f.context.asOf == p.right.claimant.estate.asOf

def StatutoryEntry.shift (s : StatutoryEntry) (p : Load) (actor : String) : Option (Rat × Rat) := do
  let old ← {s.hypotheticalKeepingClaimant with context.intestacyApplies := .yes}.shares
  let result ← s.actualStatutorySuccession.shares
  let predecessor := p.right.identity.originalCreditor
  let available := relativeShare old predecessor - relativeShare result predecessor
  let gained := relativeShare result actor - relativeShare old actor
  pure (available,gained)

def StatutoryEntry.qualified (s : StatutoryEntry) (p : Load) (actor : String) : Guard := .all [
  .check "Beide Erbfolgen betreffen dieselbe Rechtslage im bezeichneten Nachlass und dieselben tatsächlichen Personen"
    (matchingSource s.hypotheticalKeepingClaimant p && matchingSource s.actualStatutorySuccession p &&
      !actor.isEmpty && actor != p.right.identity.originalCreditor),
  s.comparableNetEstate.bound p.account "Vergleichswert der gesetzlich betrachteten Teilungsmasse" actor cashSource,
  fact cashSource "Gerade der konkrete Ausfall des Pflichtteilsberechtigten hat den gesetzlichen Erwerb dieser Position verursacht"
    s.attributionOfIncreasedShareToThisSpecificVacancy,
  match s.shift p actor with
  | some (loses,gains) => .check "Die konkret ermittelte gesetzliche Erbenposition hat auf Kosten des Pflichtteilsberechtigten wirklich zugenommen"
      (0 < gains && gains ≤ loses)
  | none => gap cashSource "Die gesetzliche Erbfolge mit und ohne die fragliche Position ist für beide Vergleichswege rechtlich bestimmt"]

def StatutoryEntry.advantage (s : StatutoryEntry) (p : Load) (actor : String) : Option Rat := do
  if !(s.qualified p actor).established then none else
    let (_,gained) ← s.shift p actor
    pure (gained * s.comparableNetEstate.value)

structure TestamentaryEntry where
  position : TestamentaryDesignations.Gift
  heir : String
  entitledShare : String
  appraisedGain : Appraisal
  actualHeirshipInTheClaimantsAssignedPortion : Evidence := .unknown
  legallyUndecidedWhetherThisHeirBearsTheBurden : Evidence := .unknown
  deriving Repr

def TestamentaryEntry.qualified (s : TestamentaryEntry) (p : Load) (actor : String) : Guard := .all [
  s.position.guard [doubtSource],
  .check "Das konkret wirksame Testament und der geprüfte Erbteil betreffen diesen Nachlass und den bezeichneten anderen Erben"
    (s.position.will.review.caseId == p.right.claimant.estate.id && s.position.will.review.asOf == p.right.claimant.estate.asOf &&
      s.position.estate == p.right.claimant.estate.estate && s.position.will.testator == p.right.claimant.estate.decedent &&
      s.position.deathAt == p.right.opening.atTime && s.heir == actor && !s.entitledShare.isEmpty),
  fact doubtSource "Der bezeichnete Erbe erhält nach wirksamer Verfügung gerade den Erbteil des Pflichtteilsberechtigten im geprüften Umfang"
    s.actualHeirshipInTheClaimantsAssignedPortion,
  fact doubtSource "Nach abgeschlossener Prüfung bleibt ein rechtlicher Auslegungszweifel über die insoweit gemeinte Lastenzuordnung"
    s.legallyUndecidedWhetherThisHeirBearsTheBurden,
  s.appraisedGain.bound p.account s.entitledShare actor doubtSource]

inductive Entry where
  | statutory (data : StatutoryEntry)
  | byWill (data : TestamentaryEntry)
  | unknown | disputed
  deriving Repr

def Entry.qualified (e : Entry) (p : Load) (heir : String) : Guard := match e with
  | .statutory s => s.qualified p heir
  | .byWill t => t.qualified p heir
  | .unknown => gap cashSource "Konkreter Eintritt des Erben anstelle des Pflichtteilsberechtigten ist festgestellt"
  | .disputed => fact cashSource "Erwerb anstelle des konkret Pflichtteilsberechtigten ist streitig" .disputed

def Entry.advantage (e : Entry) (p : Load) (heir : String) : Option Rat := match e with
  | .statutory s => s.advantage p heir
  | .byWill t => if (t.qualified p heir).established then some t.appraisedGain.value else none
  | _ => none

inductive LegacyState where
  | noRelevantAcceptedLegacy (fullExamination : Evidence)
  | accepted (legatee : Legatee) (election : ElectionFile) (value : Appraisal)
  | unknown | disputed

structure Review where
  load : Load
  substitute : LiableHeir
  otherCoheir : LiableHeir
  entry : Entry
  furtherLegacy : LegacyState := .unknown
  noOtherOperativeInternalAllocation : Evidence := .unknown

def Review.otherShareConsistent (r : Review) (src : String) : Guard := match r.entry with
  | .statutory s =>
    match s.actualStatutorySuccession.shares with
    | none => gap src "Die gesetzliche Miterbengemeinschaft desselben Erbfalls ist vollständig ermittelt"
    | some shares =>
      if shares.any (·.person == r.otherCoheir.person) then .top
      else if (r.otherCoheir.isOtherHeir r.load.right.claimant src).established then
        fact src "Der als Miterbe behauptete andere Beteiligte fehlt in der vollständig ermittelten gesetzlichen Erbfolge" .disputed
      else .bottom
  | _ => .top

def Review.base (r : Review) (src : String) : Guard := .all [r.load.bound src,
  r.substitute.isOtherHeir r.load.right.claimant src,r.otherCoheir.isOtherHeir r.load.right.claimant src,
  .check "Vorteilsempfänger und der andere Miterbe werden als verschiedene Seiten des Innenverhältnisses geprüft"
    (r.substitute.person != r.otherCoheir.person),
  fact src "Für die konkret betrachtete Innenbeziehung greift keine vorrangige abweichende Verteilung aus einer Verfügung von Todes wegen ein"
    r.noOtherOperativeInternalAllocation,
  r.otherShareConsistent src,
  r.entry.qualified r.load r.substitute.person]

private def electionBy (f : ElectionFile) (t : Tick) : ElectionFile := {
  f with
  actualAcceptance := f.actualAcceptance.filter (fun d => d.declaration.received.time.all (· ≤ t))
  actualRenunciation := f.actualRenunciation.filter (fun d => d.declaration.received.time.all (· ≤ t))
  request := f.request.filter (fun r => r.deadline.firstAfterEnd ≤ t)
  retainedProof := f.retainedProof.filter (fun proof => proof.asOf ≤ t) }

def Review.acceptedLegacy (r : Review) : Guard := match r.furtherLegacy with
  | .accepted l f value =>
    let file := electionBy f r.load.account.measuredAt
    .all [
      .check "Annahme betrifft ein dem konkreten Pflichtteilsberechtigten aus genau diesem Nachlass zugewendetes Vermächtnis"
        (l.claimant.key == r.load.right.claimant.key && l.claimant.estate.asOf == r.load.right.claimant.estate.asOf),
      file.accepted l,file.retained l,
      .check "Die wirksame Annahme liegt vor oder zur Zeit der konkreten Ermittlung der Last"
        (f.actualAcceptance.any (fun d => d.declaration.received.time.any (· ≤ r.load.account.measuredAt))),
      value.bound r.load.account l.grant.legacy.scope.subject l.claimant.beneficiary.id legacySource]
  | .noRelevantAcceptedLegacy .yes => .bottom
  | .disputed => fact legacySource "Annahme des für den konkreten Vorteil maßgeblichen Vermächtnisses ist streitig" .disputed
  | _ => gap legacySource "Annahme und beim Pflichtteilsberechtigten bezifferter Wert dieses Vermächtnisses sind geklärt"

def Review.legacyAmount (r : Review) : Option Rat :=
  match r.furtherLegacy with
  | .noRelevantAcceptedLegacy .yes => some 0
  | .accepted _ _ v => if r.acceptedLegacy.established then some v.value else none
  | _ => none

structure Allocation where
  maximumAggregate : Rat
  cashWeight : Rat
  legacyWeight : Rat
  deriving Repr

def Review.total (r : Review) : Option Allocation := do
  if !(r.base cashSource).established then none else
    let gain ← r.entry.advantage r.load r.substitute.person
    let legacy ← r.legacyAmount
    let debt := r.load.balance.value
    pure ⟨least gain (debt + legacy),debt,legacy⟩

def Review.hasBurden (r : Review) (src : String) : Guard := .all [r.base src,
  r.total.elim (gap src "Die konkrete gesamte interne Last ist einschließlich eines angenommenen Vermächtnisses beziffert und dem erlangten Vorteil zugeordnet")
    (fun amount => .check "Die zugeordnete maximale Tragung im Innenverhältnis ist positiv" (0 < amount.maximumAggregate))]

def Review.findings (r : Review) : List (Branch String) :=
  let subject := r.substitute.person ++ " · " ++ r.otherCoheir.person ++ " · " ++ r.load.right.identity.id
  let t := some r.load.account.measuredAt
  let amountText := r.total.elim "Im konkreten Innenverhältnis richtet sich die Last nach dem tatsächlich erlangten Vorteil."
    (fun a => s!"Die betrachteten Pflichtteils- und Vermächtnislasten sind zusammen bis {a.maximumAggregate} kleinere Währungseinheiten ({r.load.account.currency}) intern zu tragen.")
  [emit "2320-statutory-substitute-bears-the-determined-internal-load-to-the-value-of-the-gain" subject amountText cashSource
    (.all [r.hasBurden cashSource,match r.entry with | .statutory _ => .top | _ => .bottom,
      .check "Die konkret gemeinsam zu tragenden Lasten enthalten eine positive Pflichtteilsleistung" (0 < r.load.balance.value)]) t,
   emit "2320-accepted-legacy-adds-its-assessed-value-within-the-same-cap" subject
    "Das von derselben pflichtteilsberechtigten Person angenommene Vermächtnis geht mit seinem ermittelten Wert in dieselbe begrenzte Innenlast ein."
    legacySource (.all [r.hasBurden legacySource,r.acceptedLegacy]) t,
   emit "2320-testamentary-successor-is-presumed-to-bear-the-same-limited-internal-load" subject amountText doubtSource
    (.all [r.hasBurden doubtSource,match r.entry with | .byWill _ => .top | _ => .bottom]) t]

namespace Examples

open CompulsoryShareBasics.Examples (anna heir probate living)
open CompulsoryShareTestamentaryBurden.Examples (appraise load)
open GermanLegalLean.Examples.CompulsoryShareBurdenElectionFixtures (act legatee)

private def second := "Dora Alt"
private def legalFamily (people : List String) : IntestateSuccession.Facts := ⟨{probate with intestacyApplies := .yes},{
  people := [anna.beneficiary,living heir.person,living second]
  legalRelationshipsReviewed := .yes
  descendants := ⟨people.map (fun p => .line p .yes .yes []),.yes⟩
  parents := {noEligibleSecondOrder := .yes}
},none,.yes,[],[]⟩
private def before := legalFamily [anna.beneficiary.id,heir.person,second]
private def actual := legalFamily [heir.person,second]
private def position : StatutoryEntry := ⟨before,actual,
  appraise "Vergleichswert der gesetzlich betrachteten Teilungsmasse" heir.person 1200000,.yes⟩
private def review : Review :=
  ⟨load,heir,⟨estateKey probate,second,.yes⟩,.statutory position,.noRelevantAcceptedLegacy .yes,.yes⟩
private def acceptance : LegacyState := .accepted legatee {actualAcceptance := some (act .acceptance)}
  (appraise legatee.grant.legacy.scope.subject anna.beneficiary.id 50000)
private def accepted : Review := {review with furtherLegacy := acceptance}
private def laterAcceptance : LegacyState :=
  .accepted legatee {actualAcceptance := some (act .acceptance "Späte Annahme" 329 340)}
    (appraise legatee.grant.legacy.scope.subject anna.beneficiary.id 50000)
private def contradictoryAcceptance : LegacyState :=
  .accepted legatee {
    actualAcceptance := some (act .acceptance "Annahme unter widersprechender Akte" 251 255)
    actualRenunciation := some (act .renunciation)
  } (appraise legatee.grant.legacy.scope.subject anna.beneficiary.id 50000)
private def ineffectiveAcceptance : LegacyState :=
  .accepted legatee {
    actualAcceptance := some {act .acceptance with declaration.condition := .yes}
    retainedProof := some ⟨legatee.grant.key,400,.yes⟩
  } {(appraise legatee.grant.legacy.scope.subject anna.beneficiary.id 50000) with account.measuredAt := 400}
private def ineffectiveAtReview : Review := {
  accepted with
  load.account.measuredAt := 400
  load.balance.account.measuredAt := 400
  entry := .statutory {position with comparableNetEstate.account.measuredAt := 400}
  furtherLegacy := ineffectiveAcceptance }
private def will : TestamentaryEntry :=
  ⟨{legatee.grant.legacy.scope.gift with clause := "Konkrete Zuwendung des Erbteils an anderen Erben"},
    heir.person,"Erbteil aus Einsetzung W49",
    appraise "Erbteil aus Einsetzung W49" heir.person 240000,.yes,.yes⟩
private def byWill : Review := {review with entry := .byWill will}
private def openGuard (g : Guard) : Bool := !g.established && !g.established false
private def disputed (g : Guard) : Bool := g.gaps.any (·.evidence == .disputed)

set_option maxHeartbeats 52000000
set_option maxRecDepth 14000

theorem the_statutorily_increased_share_caps_the_actual_internal_burden :
    position.advantage load heir.person == some 200000 &&
    (review.total.map (·.maximumAggregate)) == some 200000 &&
    ({review with entry := .statutory {position with actualStatutorySuccession := before}}.hasBurden cashSource).established false &&
    ({review with otherCoheir := heir}.hasBurden cashSource).established false &&
    disputed ({review with otherCoheir.person := "Außerhalb der vollständigen Erbenliste"}.hasBurden cashSource) &&
    openGuard ({review with entry := .statutory {position with attributionOfIncreasedShareToThisSpecificVacancy := .unknown}}.hasBurden cashSource) := by decide

theorem an_actually_accepted_legacy_and_the_compulsory_payment_share_one_cap :
    accepted.acceptedLegacy.established &&
    (accepted.total.map (·.legacyWeight)) == some 50000 &&
    (accepted.total.map (·.maximumAggregate)) == some 200000 &&
    (({accepted with entry := .statutory {position with comparableNetEstate.value := 2400000}}.total).map
      Allocation.maximumAggregate) == some 350000 &&
    ({accepted with furtherLegacy := laterAcceptance}.acceptedLegacy).established false &&
    ineffectiveAtReview.acceptedLegacy.established false &&
    disputed ({accepted with furtherLegacy := contradictoryAcceptance}.acceptedLegacy) := by decide

theorem the_last_will_doubt_rule_requires_an_actually_received_and_correctly_attributed_share :
    byWill.total.map (·.maximumAggregate) == some 240000 &&
    ({byWill with entry := .byWill {will with legallyUndecidedWhetherThisHeirBearsTheBurden := .no}}.hasBurden doubtSource).established false &&
    ({byWill with entry := .byWill {will with actualHeirshipInTheClaimantsAssignedPortion := .no}}.hasBurden doubtSource).established false &&
    openGuard ({byWill with noOtherOperativeInternalAllocation := .unknown}.hasBurden doubtSource) := by decide

private def row (id description : String) (outcomes : List (Branch String)) : PackageCase :=
  ⟨"CPSB-" ++ id,description,outcomes,some 400,[],
    ["Die Zuordnung im Innenverhältnis bezieht sich auf den konkret erlangten Vorteil. Der Umfang der Haftung gegenüber dem Gläubiger bleibt gesondert."]⟩

def cases : List PackageCase := [
  row "STATUTORY-GAIN-IS-ONE-SIXTH" "Beate wäre unter drei gesetzlichen Erben zu einem Drittel berufen. Durch Annas Ausschluss erlangt Beate eine Hälfte und damit einen Zuwachs von einem Sechstel. Bei 1200000 Cent vergleichbarem Nachlasswert beträgt der Vorteil 200000 Cent."
    review.findings,
  row "NO-LARGER-SHARE" "Der rechtlich geprüfte Quotenvergleich weist keinen Zuwachs des bezeichneten Miterben aus."
    ({review with entry := .statutory {position with actualStatutorySuccession := before}}.findings),
  row "OTHER-COHEIR-MISSING-FROM-COMPLETE-SUCCESSION" "Ein als weiterer Miterbe behaupteter Beteiligter fehlt in der vollständig geprüften tatsächlichen gesetzlichen Erbfolgeliste."
    ({review with otherCoheir.person := "Außerhalb der vollständigen Erbenliste"}.findings),
  row "CAUSE-OF-GAIN-OPEN" "Die höhere Quote ist bestätigt. Es ist noch nicht festgestellt, ob gerade der Ausfall der Pflichtteilsberechtigten sie verursacht hat."
    ({review with entry := .statutory {position with attributionOfIncreasedShareToThisSpecificVacancy := .unknown}}.findings),
  row "ACCEPTED-LEGACY-SHARES-THE-CAP" "Annas genau bezeichnetes Vermächtnis über 50000 Cent ist nachweislich wirksam angenommen. Die zusammen betrachteten Lasten überschreiten den Vorteil von 200000 Cent."
    accepted.findings,
  row "ACCEPTED-LEGACY-FITS-WITH-THE-COMPULSORY-PAYMENT" "Bei höherem Vorteil werden die Pflichtteilslast von 300000 Cent und der Vermächtniswert von 50000 Cent gemeinsam vollständig getragen."
    ({accepted with entry := .statutory {position with comparableNetEstate.value := 2400000}}.findings),
  row "INCONSISTENT-LEGACY-ELECTION-HISTORY" "Die Wahlakte behauptet für genau diese Position zugleich wirksame Ausschlagung und Annahme."
    ({accepted with furtherLegacy := contradictoryAcceptance}.findings),
  row "RETENTION-RECORD-DOES-NOT-CURE-CONDITIONAL-ACCEPTANCE" "Die konkret zugegangene Erklärung ist bedingt und damit für die Annahme nicht wirksam. Eine gesonderte Behaltensakte ersetzt diese Wirksamkeit nicht."
    ineffectiveAtReview.findings,
  row "TESTAMENTARY-ENTRY-IN-DOUBT" "Beate hat durch den nachgewiesenen zugewendeten Erbteil Annas 240000 Cent erlangt. Zur Zuordnung der Last bleibt ein festgestellter Auslegungszweifel."
    byWill.findings,
  row "NO-INTERPRETIVE-DOUBT" "Ein Auslegungszweifel über die Zuordnung ist im konkreten Umfang ausdrücklich verneint."
    ({byWill with entry := .byWill {will with legallyUndecidedWhetherThisHeirBearsTheBurden := .no}}.findings)]

end Examples

def package : Package := ⟨"compulsory-share-heir-substitution-burden",
  "Innenlast des an die Stelle des Pflichtteilsberechtigten getretenen Erben nach § 2320 BGB",Examples.cases⟩

end GermanLegalLean.BGB.CompulsoryShareHeirSubstitutionBurden
