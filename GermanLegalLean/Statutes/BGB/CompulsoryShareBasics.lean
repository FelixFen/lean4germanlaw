import GermanLegalLean.Statutes.BGB.AccruedGainsAtTermination
import GermanLegalLean.Statutes.BGB.PerformanceBreach

namespace GermanLegalLean.BGB.CompulsoryShareBasics

open Std.Internal (Rat mkRat)
open PerformanceBreach (Occurrence)

open AccruedGainsAtTermination (DeathContext LegalShareReview NoInheritanceAndNoLegacy RenunciationReview)

abbrev childSource := "bgb.2303.1.1.excluded-descendant-may-demand-compulsory-share-from-heir"
abbrev halfSource := "bgb.2303.1.2.compulsory-share-is-half-the-value-of-the-statutory-share"
abbrev otherSource := "bgb.2303.2.1.parents-and-surviving-spouse-share-the-protection"
abbrev gainSource := "bgb.2303.2.2.preservation-of-section-1371-spousal-gains-rules"
abbrev interpretationSource := "bgb.2304.1.gift-of-the-compulsory-share-is-presumptively-not-appointment-as-heir"
abbrev supplementSource := "bgb.2305.1.compulsory-share-supplement-when-the-left-inheritance-share-is-too-small"
abbrev burdenSource := "bgb.2305.2.restrictions-and-charges-of-section-2306-excluded-from-valuation"

def fact (source label : String) (e : Evidence) : Guard := .fact label e [source]
def gap (source label : String) : Guard := fact source label .unknown

def emit (id subject outcome source : String) (guard : Guard) (t : Option Tick := none) : Branch String :=
  ⟨id,[source],subject,outcome,guard,if guard.established then t else none⟩

structure EstateKey where
  caseId : String
  decedent : String
  estate : String
  fallAt : Tick
  asOf : Tick
  deriving BEq, Repr

def estateKey (c : IntestateSuccession.Context) : EstateKey := ⟨c.id,c.decedent,c.estate,c.fallAt,c.asOf⟩

structure ClaimKey where
  estate : EstateKey
  beneficiary : String
  deriving BEq, Repr

inductive Relation where
  | descendant (distance : Nat) (legallyFromThisDecedent : Evidence)
  | parent (legallyThisDecedentsParent : Evidence)
  | survivingSpouse (family : IntestateSuccession.Facts)
  | other | unknown | disputed
  deriving Repr

structure EligibleClaimant where
  estate : IntestateSuccession.Context
  beneficiary : IntestateSuccession.Person
  relation : Relation
  exclusionOfTheRemoterPersonUnder2309 : Evidence := .unknown
  legallyEffectiveWaiverUnder2346 : Evidence := .unknown
  effectiveDeprivationOrUnworthiness : Evidence := .unknown
  deriving Repr

def EligibleClaimant.key (a : EligibleClaimant) : ClaimKey := ⟨estateKey a.estate,a.beneficiary.id⟩

def EligibleClaimant.subject (a : EligibleClaimant) : String := a.estate.estate ++ " · " ++ a.beneficiary.id

def EligibleClaimant.source (a : EligibleClaimant) : String :=
  match a.relation with | .descendant .. => childSource | _ => otherSource

def EligibleClaimant.role (a : EligibleClaimant) : Guard :=
  match a.relation with
  | .descendant distance link => .all [
      .check "Der rechtlich bezeichnete Abkömmling gehört einer späteren Generation an" (0 < distance),
      fact childSource "Rechtliche Abstammung im konkret bezeichneten Abstand vom Erblasser ist geprüft" link]
  | .parent link => fact otherSource "Diese Person ist rechtlicher Elternteil des Erblassers" link
  | .survivingSpouse family => .all [
      .check "Die Ehegattenprüfung gehört zum selben Erbfall und zur genau bezeichneten Person"
        (estateKey family.context == estateKey a.estate && family.spouse.any (·.id == a.beneficiary.id)),
      family.spouseEntitled]
  | .other => .bottom
  | .unknown => gap otherSource "Rechtlich einschlägige Abstammungs- oder Ehebeziehung des Anspruchstellers zum Erblasser"
  | .disputed => fact otherSource "Rechtliche Familienbeziehung beim Erbfall ist streitig" .disputed

def EligibleClaimant.eligible (a : EligibleClaimant) : Guard := .all [
  a.estate.death,
  .check "Die bezeichnete Person ist vom Erblasser verschieden" (!a.beneficiary.id.isEmpty && a.beneficiary.id != a.estate.decedent),
  a.beneficiary.capable a.estate,a.role,
  (match a.relation with
   | .descendant distance _ => if distance == 1 then .top else
       .deny (fact a.source "Ein näherer Abkömmling schließt diese Person im konkret geprüften Umfang nach § 2309 aus"
         a.exclusionOfTheRemoterPersonUnder2309)
   | .parent _ => .deny (fact a.source "Ein Abkömmling schließt den Elternteil im konkret geprüften Umfang nach § 2309 aus"
       a.exclusionOfTheRemoterPersonUnder2309)
   | _ => .top),
  .deny (fact a.source "Ein nach § 2346 wirksamer Verzicht erfasst gerade diesen Pflichtteil" a.legallyEffectiveWaiverUnder2346),
  .deny (fact a.source "Der Pflichtteil dieser Person ist durch wirksame Entziehung oder Unwürdigkeit ausgeschlossen"
    a.effectiveDeprivationOrUnworthiness)]

structure ExclusionByDisposition where
  claim : ClaimKey
  instrument : String
  clause : String
  effectiveExclusionFromSuccessionForThisPerson : Evidence := .unknown
  deriving Repr

def ExclusionByDisposition.operative (d : ExclusionByDisposition) (a : EligibleClaimant) : Guard := .all [
  .check "Ausschließende Verfügung und erbrechtliche Klausel betreffen den bezeichneten Erbfall und Anspruchsteller"
    (d.claim == a.key && !d.instrument.isEmpty && !d.clause.isEmpty),
  fact a.source "Die wirksame Verfügung von Todes wegen schließt diese Person von der konkreten Erbfolge aus"
    d.effectiveExclusionFromSuccessionForThisPerson]

structure LiableHeir where
  estate : EstateKey
  person : String
  inheritsThisEstateAtTheRelevantTime : Evidence := .unknown
  deriving Repr

def LiableHeir.isOtherHeir (h : LiableHeir) (a : EligibleClaimant) (source : String) : Guard := .all [
  .check "Anspruchsgegner ist für denselben Erbfall bezeichnet und vom Anspruchsteller verschieden"
    (h.estate == estateKey a.estate && !h.person.isEmpty && h.person != a.beneficiary.id && h.person != a.estate.decedent),
  fact source "Der Anspruchsgegner ist zum maßgeblichen rechtlichen Stand Erbe dieses Nachlasses"
    h.inheritsThisEstateAtTheRelevantTime]

def EligibleClaimant.claimAgainst (a : EligibleClaimant) (d : ExclusionByDisposition) (h : LiableHeir) : Guard :=
  .all [a.eligible,d.operative a,h.isOtherHeir a a.source]

inductive GainRoute where
  | statutoryShare
  | separateGainSettlement (assessment : NoInheritanceAndNoLegacy)
  deriving Repr

structure GainsBasis where
  death : DeathContext
  ordinary : LegalShareReview
  route : GainRoute
  deriving Repr

def GainsBasis.sameEstate (g : GainsBasis) (a : EligibleClaimant) : Guard := .all [
  g.ordinary.contextBound g.death gainSource,
  .check "Die Ausgleichsprüfung gehört zum exakt bezeichneten Erbfall und Bewertungsstand"
    (estateKey g.death.estate == estateKey a.estate && estateKey g.ordinary.caseData.context == estateKey a.estate)]

def GainsBasis.applicable (g : GainsBasis) (a : EligibleClaimant) : Guard := .all [
  g.sameEstate a,
  match g.route with
  | .statutoryShare => g.ordinary.statutoryRoute g.death gainSource
  | .separateGainSettlement review => review.monetaryRoute g.death]

def GainsBasis.selectedSpouseShare (g : GainsBasis) (a : EligibleClaimant) : Option Rat :=
  if (g.applicable a).established then
    match g.route with
    | .statutoryShare => g.ordinary.finalQuota g.death
    | .separateGainSettlement _ => g.ordinary.baseQuota g.death
  else none

def GainsBasis.calculationFamily (g : GainsBasis) (a : EligibleClaimant) : Option IntestateSuccession.Facts := do
  let selected ← g.selectedSpouseShare a
  let family := g.ordinary.caseData
  let spouse ← family.spouse
  pure {family with spouse := some {spouse with adjustmentUnder1371 := .finalSpouseShare selected}}

def GainsBasis.spousalRenunciationRight (g : GainsBasis) (a : EligibleClaimant) (r : RenunciationReview) : Guard := .all [
  g.sameEstate a,a.eligible,
  .check "Der eigenständige Anspruch nach Ausschlagung gehört dem überlebenden Ehegatten"
    (a.beneficiary.id == g.death.survivor),
  match g.route with
  | .statutoryShare => gap gainSource "Eine getrennte Zugewinnausgleichsprüfung nach Absatz 2 ist diesem Weg zugeordnet"
  | .separateGainSettlement proof => r.compulsoryRoute g.death proof]

structure ReviewedQuota where
  claim : ClaimKey
  quota : Rat
  completeLegallyCorrectCalculationForThisClaim : Evidence := .unknown
  deriving Repr

inductive QuotaBasis where
  | fromIntestate (family : IntestateSuccession.Facts) (inventorySatisfies2310 : Evidence)
      (noAdditionalAdjustmentUnder1371 : Evidence)
  | usingGains (gains : GainsBasis) (inventorySatisfies2310 : Evidence)
  | reviewed (number : ReviewedQuota)
  | unknown | disputed
  deriving Repr

private def hypotheticalShare (f : IntestateSuccession.Facts) (a : EligibleClaimant) : Option Rat := do
  let shares ← {f with context.intestacyApplies := .yes}.shares
  let personal := (shares.filter (·.person == a.beneficiary.id)).map (·.quota)
  if personal.isEmpty then none else some (personal.foldl (· + ·) 0)

def QuotaBasis.statutoryQuota (q : QuotaBasis) (a : EligibleClaimant) : Option Rat :=
  match q with
  | .fromIntestate f inventory unadjusted =>
    if estateKey f.context == estateKey a.estate && inventory == .yes && unadjusted == .yes then hypotheticalShare f a
    else none
  | .usingGains g inventory =>
    if inventory == .yes then (g.calculationFamily a).bind (hypotheticalShare · a) else none
  | .reviewed n =>
    if n.claim == a.key && n.completeLegallyCorrectCalculationForThisClaim == .yes && 0 < n.quota && n.quota ≤ 1 then
      some n.quota
    else none
  | _ => none

def QuotaBasis.supported (q : QuotaBasis) (a : EligibleClaimant) : Guard :=
  let available := match q.statutoryQuota a with
    | some value => .check s!"Die für diesen Pflichtteil maßgebliche gesetzliche Quote ist {value}" (0 < value && value ≤ 1)
    | none => gap halfSource "Eine rechtlich geprüfte und dem Erbfall und Anspruchsteller zugeordnete gesetzliche Quote fehlt"
  match q with
  | .fromIntestate f inventory unadjusted => .all [
      .check "Hypothetische gesetzliche Erbfolge gehört genau zu diesem Erbfall" (estateKey f.context == estateKey a.estate),
      fact halfSource "Der vollständige Familienbestand ist nach § 2310 für die Berechnung rechtlich geprüft" inventory,
      fact gainSource "Für diesen Berechnungsvorgang ist keine weitere Anpassung nach § 1371 erforderlich" unadjusted,available]
  | .usingGains g inventory => .all [g.applicable a,
      fact halfSource "Der vollständige Familienbestand ist nach § 2310 für die Berechnung rechtlich geprüft" inventory,available]
  | .reviewed n =>
    if n.claim != a.key then gap halfSource "Externer Quotenbefund gehört genau zu diesem Pflichtteil und Erbfall"
    else .all [fact halfSource "Die externe volle Quotenberechnung nach §§ 1931, 1371, 2309 und 2310 ist für diesen Anspruch fachlich geprüft"
      n.completeLegallyCorrectCalculationForThisClaim,available]
  | .unknown => available
  | .disputed => fact halfSource "Der für den Anspruch maßgebliche Quotenbefund ist streitig" .disputed

structure Valuation where
  claim : ClaimKey
  atDeath : Tick
  netMinorCurrencyUnits : Nat
  currency : String
  completeLegallyAppraisedNetEstateUnder2311 : Evidence := .unknown
  deriving Repr

def Valuation.bound (v : Valuation) (a : EligibleClaimant) : Guard := .all [
  .check "Bemessungsgrundlage, Bewertungsstichtag und Währung sind für diesen Pflichtteil zugeordnet"
    (v.claim == a.key && v.atDeath == a.estate.fallAt && !v.currency.isEmpty),
  fact halfSource "Der am Erbfall bewertete Nachlass einschließlich des möglicherweise auszunehmenden Ehegattenvoraus ist im angegebenen Umfang rechtlich überprüft"
    v.completeLegallyAppraisedNetEstateUnder2311]

def Valuation.shareValue (v : Valuation) (q : Rat) : Rat := mkRat (Int.ofNat v.netMinorCurrencyUnits) 1 * q

def positiveDifference (total deduction : Rat) : Rat :=
  if total < deduction then 0 else total - deduction

def EligibleClaimant.halfValue (a : EligibleClaimant) (q : QuotaBasis) (v : Valuation) : Option Rat :=
  if (v.bound a).established && (q.supported a).established then
    (q.statutoryQuota a).map (fun amount => v.shareValue (amount * mkRat 1 2))
  else none

def EligibleClaimant.findings (a : EligibleClaimant) (d : ExclusionByDisposition) (h : LiableHeir)
    (q : QuotaBasis) (v : Valuation) (renunciation : Option RenunciationReview := none) : List (Branch String) :=
  let time := some a.estate.fallAt
  let claim := a.claimAgainst d h
  let amount := a.halfValue q v
  let uncertainAmount := "Der konkrete Wert des Pflichtteils wird nach der Hälfte des Wertes des maßgeblichen gesetzlichen Erbteils berechnet."
  [emit "2303-the-excluded-eligible-family-member-may-demand-the-compulsory-share-from-this-heir" (a.subject ++ " · " ++ h.person)
    "Der von der Erbfolge ausgeschlossene Anspruchsteller kann von dem bezeichneten Erben den Pflichtteil verlangen."
    a.source claim time,
   emit "2303-half-of-the-legally-assessed-statutory-share-value" a.subject
    (amount.elim uncertainAmount (fun n => s!"Der Pflichtteil im geprüften Umfang beträgt {n} kleinere Währungseinheiten ({v.currency})."))
    halfSource (.all [claim,v.bound a,q.supported a]) time,
   emit "2303-the-section-1371-property-regime-is-applied-to-the-same-estate" a.subject
    "Die genau zugeordnete güterrechtliche Rechtsfolge des § 1371 wird bei dieser gesetzlichen Quote angewandt."
    gainSource (match q with
      | .usingGains basis _ => basis.applicable a
      | .fromIntestate .. => .bottom
      | _ => gap gainSource "Die konkrete Anwendbarkeit des § 1371 ist gesondert geprüft") time,
   emit "2303-the-surviving-spouse-has-the-separate-section-1371-renunciation-route" a.subject
    "Der Ehegatte erfüllt die gesonderten Voraussetzungen des Pflichtteils nach § 1371 Absatz 3 bei wirksamer Ausschlagung."
    gainSource (match q,renunciation with
      | .usingGains basis _,some notice => basis.spousalRenunciationRight a notice
      | _,_ => gap gainSource "Die tatsächliche Ausschlagung und die Voraussetzungen des § 1371 Absatz 3 sind geprüft")
    (renunciation.bind (·.renunciation.time))]

structure GiftOfCompulsoryShare where
  claim : ClaimKey
  instrument : String
  clause : String
  operativeDispositionGivesTheCompulsoryShareAsSuch : Evidence := .unknown
  stillDoubtfulWhetherHeirAppointment : Evidence := .unknown
  deriving Repr

def GiftOfCompulsoryShare.presumption (g : GiftOfCompulsoryShare) (a : EligibleClaimant) : Guard := .all [
  a.estate.death,
  .check "Die auszulegende Verfügung ist dem genauen Erbfall, Zuwendungsausschnitt und Bedachten zugeordnet"
    (g.claim == a.key && !g.instrument.isEmpty && !g.clause.isEmpty),
  fact interpretationSource "Die Verfügung von Todes wegen wendet dem bezeichneten Bedachten den Pflichtteil als solchen zu"
    g.operativeDispositionGivesTheCompulsoryShareAsSuch,
  fact interpretationSource "Die Auslegung lässt bei genau dieser Zuwendung offen, ob eine Erbeinsetzung gewollt ist"
    g.stillDoubtfulWhetherHeirAppointment]

def GiftOfCompulsoryShare.finding (g : GiftOfCompulsoryShare) (a : EligibleClaimant) : Branch String :=
  emit "2304-gift-of-the-compulsory-share-does-not-imply-institution-as-heir-in-case-of-doubt"
    (a.subject ++ " · " ++ g.instrument ++ " · " ++ g.clause)
    "Im festgestellten Auslegungszweifel ist die Zuwendung des Pflichtteils keine Erbeinsetzung."
    interpretationSource (g.presumption a) (some a.estate.fallAt)

structure RetainedInheritanceShare where
  claim : ClaimKey
  instrument : String
  clause : String
  actualShare : Rat
  receivedAndRetainedExactShare : Evidence := .unknown
  assessmentUsesShareWithout2306Burden : Evidence := .unknown
  deriving Repr

def RetainedInheritanceShare.bound (s : RetainedInheritanceShare) (a : EligibleClaimant) : Guard := .all [
  .check "Der hinterlassene und bewertete Erbteil gehört zum bezeichneten Anspruchsteller und Erbfall"
    (s.claim == a.key && !s.instrument.isEmpty && !s.clause.isEmpty && 0 < s.actualShare && s.actualShare ≤ 1),
  fact supplementSource "Der bezeichnete Erbteil ist dem Pflichtteilsberechtigten wirksam hinterlassen und verblieben"
    s.receivedAndRetainedExactShare]

def RetainedInheritanceShare.unburdened (s : RetainedInheritanceShare) (a : EligibleClaimant) : Guard :=
  .all [s.bound a,fact burdenSource "Die Bewertung lässt genau die Beschränkungen und Beschwerungen der in § 2306 bezeichneten Art außer Ansatz"
    s.assessmentUsesShareWithout2306Burden]

def RetainedInheritanceShare.difference (s : RetainedInheritanceShare) (a : EligibleClaimant)
    (q : QuotaBasis) (v : Valuation) : Option Rat := do
  if !(s.unburdened a).established then none else
    let full ← a.halfValue q v
    pure (positiveDifference full (v.shareValue s.actualShare))

def RetainedInheritanceShare.belowHalf (s : RetainedInheritanceShare) (a : EligibleClaimant) (q : QuotaBasis) : Guard :=
  .all [s.bound a,q.supported a,
    match q.statutoryQuota a with
    | some lawful => .check "Der hinterlassene Erbteil ist kleiner als die Hälfte des gesetzlichen Erbteils" (s.actualShare < lawful * mkRat 1 2)
    | none => gap supplementSource "Der Vergleichswert der maßgeblichen gesetzlichen Erbquote ist beziffert"]

def RetainedInheritanceShare.claimAgainst (s : RetainedInheritanceShare) (a : EligibleClaimant)
    (h : LiableHeir) (q : QuotaBasis) : Guard :=
  .all [a.eligible,s.belowHalf a q,h.isOtherHeir a supplementSource]

def RetainedInheritanceShare.findings (s : RetainedInheritanceShare) (a : EligibleClaimant)
    (h : LiableHeir) (q : QuotaBasis) (v : Valuation) : List (Branch String) :=
  let subject := a.subject ++ " · " ++ s.clause ++ " · " ++ h.person
  let t := some a.estate.fallAt
  let claim := s.claimAgainst a h q
  [emit "2305-the-beneficiary-may-demand-only-the-deficit-from-the-other-heir" subject
    "Der hinterlassene Erbteil unterschreitet die Hälfte des gesetzlichen Erbteils. Der Anspruchsteller kann vom bezeichneten Miterben den fehlenden Wert als Zusatzpflichtteil verlangen."
    supplementSource claim t,
   emit "2305-the-2306-restrictions-and-charges-do-not-reduce-the-value-of-the-retained-share" subject
    (s.difference a q v |>.elim "Für die Wertberechnung dieses Erbteils sind die nach § 2306 bezeichneten Belastungen außer Ansatz zu lassen."
      (fun n => s!"Unter Außerachtlassung der Belastungen nach § 2306 beträgt der fehlende Wert {n} kleinere Währungseinheiten ({v.currency})."))
    burdenSource (.all [claim,s.unburdened a,v.bound a]) t]

namespace Examples

open FamilySupport (Couple)
open MarriageImpediments (Key)
open MaritalPropertyAdministration (Regime EndOfRegime)

def probate : IntestateSuccession.Context := ⟨"Nachlass H19","Pflichtteil im konkret bezeichneten Erbfall","Erblasser Karl",
  "Nachlass der Familie Alt",160,400,.yes,.yes,.no⟩
def living (p : String) : IntestateSuccession.Person := ⟨p,{atFall := .living}⟩
private def stem (p : String) : IntestateSuccession.Tree := .line p .yes .yes []
private def family : IntestateSuccession.Family := {
  people := [living "Anna Alt",living "Beate Alt"],legalRelationshipsReviewed := .yes,
  descendants := ⟨[stem "Anna Alt",stem "Beate Alt"],.yes⟩,
  parents := {noEligibleSecondOrder := .yes},grandparents := {noEligibleThirdOrder := .yes,noLivingGrandparent := .yes}}
private def facts : IntestateSuccession.Facts := ⟨probate,family,none,.yes,[],[]⟩
def anna : EligibleClaimant := ⟨probate,living "Anna Alt",.descendant 1 .yes,.no,.no,.no⟩
def heir : LiableHeir := ⟨estateKey probate,"Beate Alt",.yes⟩
def q : QuotaBasis := .fromIntestate facts .yes .yes
def valuation : Valuation := ⟨anna.key,160,12000000,"EUR",.yes⟩
private def exclusion : ExclusionByDisposition := ⟨anna.key,"Testament T23","Ausschluss A3",.yes⟩
private def richParent : EligibleClaimant := {anna with beneficiary := living "Mutter Alt",relation := .parent .yes}
private def parentClaim : ExclusionByDisposition := {exclusion with claim := richParent.key}
private def parentalQuota : QuotaBasis := .reviewed ⟨richParent.key,mkRat 1 2,.yes⟩
private def parentalValue : Valuation := {valuation with claim := richParent.key}
private def marriage : Key := ⟨"Ehe E84",probate.decedent,"Überlebende Ehefrau Alt"⟩
private def couple : Couple := ⟨marriage,120,probate.asOf,.yes,.yes,.no⟩
private def regime : Regime := ⟨couple,100,120,.noEffectiveDifferentAgreement .yes⟩
private def endRegime : EndOfRegime := ⟨marriage,"Tod Z15",.known probate.fallAt,.yes⟩
private def death : DeathContext := ⟨regime,endRegime,probate,probate.decedent,marriage.second,.yes,.yes⟩
private def wife : IntestateSuccession.Spouse := {
  id := marriage.second
  existingMarriageAtFall := .yes
  divorceRequirements := .no
  decedentEntitledToAnnulment := .no
  separationOfProperty := .no }
private def wifeFacts : IntestateSuccession.Facts := {
  facts with
  family.people := living marriage.second :: family.people
  spouse := some wife }
private def wifeReview : LegalShareReview := ⟨wifeFacts,marriage,probate.estate,.no,.unknown⟩
private def noBenefits : NoInheritanceAndNoLegacy := ⟨marriage,probate.estate,marriage.second,.no,.no⟩
private def monetary : GainsBasis := ⟨death,wifeReview,.separateGainSettlement noBenefits⟩
private def survivor : EligibleClaimant := {
  anna with beneficiary := living marriage.second,relation := .survivingSpouse wifeFacts }
private def onSurvivor : ExclusionByDisposition := {exclusion with claim := survivor.key}
private def survivorValuation : Valuation := {valuation with claim := survivor.key}
private def refusal : RenunciationReview := ⟨marriage,probate.estate,marriage.second,.known 250,.yes,.absent .yes⟩
private def leaveShare : RetainedInheritanceShare := ⟨anna.key,"Testament T23","Zehntel Z3",mkRat 1 10,.yes,.yes⟩
private def disposition : GiftOfCompulsoryShare := ⟨anna.key,"Testament T23","Pflichtteilszuwendung K9",.yes,.yes⟩
private def openGuard (g : Guard) : Bool := !g.established && !g.established false

set_option maxRecDepth 22000
set_option maxHeartbeats 47000000

theorem compulsory_claim_binds_actual_exclusion_and_heir_and_halves_the_calculated_statutory_share :
    (anna.claimAgainst exclusion heir).established &&
    q.statutoryQuota anna = some (mkRat 1 2) &&
    anna.halfValue q valuation = some 3000000 &&
    (anna.claimAgainst {exclusion with effectiveExclusionFromSuccessionForThisPerson := .no} heir).established false &&
    (anna.claimAgainst exclusion {heir with person := anna.beneficiary.id}).established false &&
    openGuard ({anna with legallyEffectiveWaiverUnder2346 := .unknown}.claimAgainst exclusion heir) &&
    (richParent.claimAgainst parentClaim heir).established &&
    ({richParent with exclusionOfTheRemoterPersonUnder2309 := .yes}.claimAgainst parentClaim heir).established false := by decide

theorem the_actual_separate_gain_settlement_preserves_the_unincreased_spousal_basis_and_the_special_renunciation :
    (monetary.applicable survivor).established &&
    (QuotaBasis.usingGains monetary .yes).statutoryQuota survivor = some (mkRat 1 4) &&
    survivor.halfValue (.usingGains monetary .yes) survivorValuation = some 1500000 &&
    (survivor.claimAgainst onSurvivor heir).established &&
    (monetary.spousalRenunciationRight survivor refusal).established &&
    (monetary.spousalRenunciationRight survivor {refusal with legallyActedToRenounceThisInheritance := .no}).established false &&
    (monetary.spousalRenunciationRight anna refusal).established false := by decide

theorem only_a_retained_share_below_half_yields_the_exact_deficit_without_2306_burdens :
    (leaveShare.claimAgainst anna heir q).established &&
    leaveShare.difference anna q valuation = some 1800000 &&
    ({leaveShare with actualShare := mkRat 1 4}.claimAgainst anna heir q).established false &&
    ({leaveShare with actualShare := mkRat 1 2}.claimAgainst anna heir q).established false &&
    ({leaveShare with receivedAndRetainedExactShare := .no}.claimAgainst anna heir q).established false &&
    {leaveShare with assessmentUsesShareWithout2306Burden := .unknown}.difference anna q valuation = none := by decide

theorem only_a_gift_of_the_compulsory_share_with_the_relevant_doubt_supports_the_presumption :
    (disposition.presumption anna).established &&
    ({disposition with stillDoubtfulWhetherHeirAppointment := .no}.presumption anna).established false &&
    ({disposition with claim.beneficiary := "Ein anderer Bedachter"}.presumption anna).established false &&
    openGuard ({disposition with stillDoubtfulWhetherHeirAppointment := .unknown}.presumption anna) := by decide

private def row (id description : String) (results : List (Branch String)) : PackageCase :=
  ⟨"CPB-" ++ id,description,results,some probate.asOf,[],
    ["Der Pflichtteilsanspruch, die für ihn maßgeblichen Quoten und der in kleiner Währungseinheit bewertete Nachlass haben konkrete Fallbelege."]⟩

def cases : List PackageCase := [
  row "EXCLUDED-DAUGHTER" "Von zwei gesetzlich gleichrangigen Töchtern ist die eine durch Testament von der Erbfolge ausgeschlossen. Der bewertete Nachlass beträgt 120.000 Euro."
    (anna.findings exclusion heir q valuation),
  row "NOT-EXCLUDED" "Die Verfügung schließt die konkret bezeichnete Tochter ausdrücklich nicht von der Erbfolge aus."
    (anna.findings {exclusion with effectiveExclusionFromSuccessionForThisPerson := .no} heir q valuation),
  row "WAIVER-OPEN" "Der Ausschluss durch Testament ist belegt. Ob ein wirksamer Pflichtteilsverzicht vorliegt, bleibt offen."
    ({anna with legallyEffectiveWaiverUnder2346 := .unknown}.findings exclusion heir q valuation),
  row "PARENT-CLAIM" "Im Elternfall greift für die bezeichnete Mutter kein Ausschluss nach § 2309. Die gesetzliche Quote ist dort ausdrücklich mit einer Hälfte bewertet."
    (richParent.findings parentClaim heir parentalQuota parentalValue),
  row "PARENT-EXCLUDED-BY-DESCENDANT" "Für diese Mutter schließt ein konkret festgestellter Abkömmling den Pflichtteil nach § 2309 aus."
    ({richParent with exclusionOfTheRemoterPersonUnder2309 := .yes}.findings parentClaim heir parentalQuota parentalValue),
  row "UNINCREASED-SPOUSE-CLAIM" "Im belegten Zugewinnausgleichsfall nach § 1371 Absatz 2 erhält die ausgeschlossene Ehegattin weder Erbschaft noch Vermächtnis."
    (survivor.findings onSurvivor heir (.usingGains monetary .yes) survivorValuation),
  row "SEPARATE-SPOUSE-RENUNCIATION" "Ein zugeordneter Erbteil wurde durch die überlebende Ehegattin wirksam ausgeschlagen. Güterrechtlicher Ausgleich und fehlender Verzicht sind festgestellt."
    (survivor.findings {onSurvivor with effectiveExclusionFromSuccessionForThisPerson := .no}
      heir (.usingGains monetary .yes) survivorValuation (some refusal)),
  row "DOUBT-ABOUT-APPOINTMENT" "Eine konkret bezeichnete Klausel wendet als solche den Pflichtteil zu. Für denselben Inhalt besteht Auslegungszweifel über eine Erbeinsetzung."
    [disposition.finding anna],
  row "NO-INTERPRETATIVE-DOUBT" "Die Erbeinsetzung ist für die konkret untersuchte Anordnung nach der Auslegung eindeutig."
    [({disposition with stillDoubtfulWhetherHeirAppointment := .no}.finding anna)],
  row "DEFICIT-WITH-EXACT-VALUE" "Die Tochter behält statt der hypothetischen Pflichtteilsquote von 1/4 einen Erbteil von 1/10. Die Belastungen wurden bei der Bewertung ausgeklammert."
    (leaveShare.findings anna heir q valuation),
  row "NO-DEFICIT-EQUAL-SHARE" "Der hinterlassene Erbteil entspricht genau der Hälfte des gesetzlichen Erbteils."
    ({leaveShare with actualShare := mkRat 1 4}.findings anna heir q valuation),
  row "VALUATION-BURDEN-TREATMENT-OPEN" "Der Anspruchsgrund wegen der kleinen Quote ist belegt. Die Behandlung der in § 2306 genannten Belastungen in der Bewertung ist offen."
    ({leaveShare with assessmentUsesShareWithout2306Burden := .unknown}.findings anna heir q valuation)]

end Examples

def package : Package := ⟨"compulsory-share-basics",
  "Berechtigung, Auslegungsregel und Zusatzpflichtteil nach §§ 2303–2305 BGB",Examples.cases⟩

end GermanLegalLean.BGB.CompulsoryShareBasics
