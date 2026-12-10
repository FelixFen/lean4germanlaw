import GermanLegalLean.Statutes.BGB.AccruedGainsJudicialRelief
import GermanLegalLean.Statutes.BGB.MultipleObligors

namespace GermanLegalLean.BGB.AccruedGainsThirdParty

open FamilySupport AccruedGainsValuation AccruedGainsAccounting AccruedGainsClaim AccruedGainsJudicialRelief
open MarriageImpediments (Key)
open KinshipAndParentage (Event)
open Std.Internal (Rat mkRat)

abbrev giftSource := "bgb.1390.1.1.value-recovery-from-gratuitous-transferee"
abbrev intentSource := "bgb.1390.1.1.1.debtor-intends-to-disadvantage-creditor"
abbrev shortfallSource := "bgb.1390.1.1.2.claim-exceeds-assets-net-of-liabilities-at-end"
abbrev enrichmentSource := "bgb.1390.1.2.value-recovery-by-enrichment-rules"
abbrev returnSource := "bgb.1390.1.3.third-party-can-avoid-payment-by-return"
abbrev jointSource := "bgb.1390.1.4.spouse-and-third-party-are-joint-debtors"
abbrev otherActSource := "bgb.1390.2.1.other-act-with-third-partys-knowledge"
abbrev limitationSource := "bgb.1390.3.1.limitation-starts-at-termination"
abbrev renunciationSource := "bgb.1390.3.2.renunciation-delay-does-not-suspend-limitation"

inductive EndingNet where
  | fromClosingLedger
  | separateEndLedger (ledger : Ledger) (relevantFor1390ActualTermination : Evidence)
  | unknown | disputed
  deriving Repr

def EndingNet.atTermination (n : EndingNet) (b : ClaimBase) : Guard × Option Int :=
  let c := b.review
  let s := c.debtor.schedule
  let pass (basis : Guard) (net : Option Int) :=
    if basis.established then (basis,net) else (basis,none)
  match n with
  | .fromClosingLedger =>
    if s.termination.ended.time.isSome && s.closingAt == s.termination.ended.time then
      pass (.all [c.bound shortfallSource,c.debtor.checkedClosing.measured s .closing]) c.availableNet
    else (gap shortfallSource "Bei einem vorverlegten Berechnungsstichtag wird der tatsächliche Nettobestand am späteren Güterstandsende gesondert geprüft",none)
  | .separateEndLedger ledger e =>
    let actual := {s with cutoff := .termination e}
    pass (.all [c.bound shortfallSource,ledger.measured actual .closing,
      fact shortfallSource "Der Nettobestand aus diesem Verzeichnis ist der Prüfung nach § 1390 zum tatsächlichen Güterstandsende zugeordnet" e])
      (ledger.total actual .closing)
  | .unknown => (gap shortfallSource "Tatsächliches Vermögen nach Abzug der Verbindlichkeiten beim Güterstandsende ist ermittelt",none)
  | .disputed => (fact shortfallSource "Tatsächliches Nettovermögen des Schuldners beim Güterstandsende ist streitig" .disputed,none)

def EndingNet.deficit (n : EndingNet) (b : ClaimBase) : Guard × Option Rat :=
  let (basis,netAtEnd) := n.atTermination b
  match b.amount,netAtEnd with
  | some claim,some net =>
    let uncovered := claim - mkRat (Int.ofNat net.toNat) 1
    let hasDeficit := 0 < uncovered
    (.all [basis,.check s!"Ausgleichsforderung {claim} übersteigt bei Beendigung das tatsächlich zur Deckung vorhandene Nettovermögen {net}"
      (0 < claim && hasDeficit)],some (if hasDeficit then uncovered else 0))
  | _,_ => (.all [basis,gap shortfallSource "Anspruchsbetrag und tatsächlich vorhandenes Nettovermögen sind für den Vergleich festgestellt"],none)

structure Knowledge where
  act : String
  observer : String
  checkedAt : Tick
  knewTheDebtorsDisadvantagingIntentAtThatTime : Evidence := .unknown
  deriving Repr

inductive ActKind where
  | gift (isGratuitous : Evidence)
  | other (isOtherRelevantLegalAct : Evidence) (knowledge : Knowledge)
  | unknown | disputed
  deriving Repr

structure Conveyance where
  marriage : Key
  claim : String
  id : String
  payingSpouse : String
  third : String
  benefit : String
  action : Event
  obtained : Event
  actuallyConferredThisBenefitOnThird : Evidence := .unknown
  intendedToDisadvantageThisCreditor : Evidence := .unknown
  kind : ActKind := .unknown
  deriving Repr

def Conveyance.bound (a : Conveyance) (b : ClaimBase) (source : String) : Guard :=
  let c := b.review
  let s := c.debtor.schedule
  .all [c.bound source,
    .check "Rechtshandlung und erlangte Position betreffen diese Ehe, ihre Forderung, den geschuldeten Ausgleich und den konkret bezeichneten Dritten"
      (a.marriage == s.scope.marriage && a.claim == c.id && a.payingSpouse == s.scope.person &&
        !a.third.isEmpty && !a.marriage.contains a.third && !a.id.isEmpty && !a.benefit.isEmpty),
    a.action.byCutoff source "Die bezeichnete Rechtshandlung des ausgleichspflichtigen Ehegatten liegt vor" b.asOf,
    a.obtained.byCutoff source "Der Dritte hat das bezeichnete Erlangte tatsächlich erhalten" b.asOf,
    (match a.action.time,a.obtained.time,s.termination.ended.time with
    | some acted,some received,some ended => .check "Der Vorgang liegt während des Güterstands und der Dritte erhält den Vorteil nach der Handlung"
        (s.entryAt < acted && acted ≤ received && received ≤ ended)
    | _,_,_ => gap source "Vornahme, Erlangung und Ende des Güterstands sind zeitlich zugeordnet"),
    fact source "Gerade diese Handlung des ausgleichspflichtigen Ehegatten hat diesem Dritten den konkret bezeichneten Vorteil verschafft"
      a.actuallyConferredThisBenefitOnThird]

def Conveyance.intent (a : Conveyance) (b : ClaimBase) : Guard := .all [
  a.bound b intentSource,
  fact intentSource "Der zuwendende Schuldner beabsichtigte durch gerade diese Handlung die Benachteiligung des ausgleichsberechtigten Ehegatten"
    a.intendedToDisadvantageThisCreditor]

def Conveyance.gift (a : Conveyance) : Guard :=
  match a.kind with
  | .gift evidence => fact giftSource "Die bezeichnete Zuwendung an den Dritten ist unentgeltlich" evidence
  | .other .. => .bottom
  | .unknown => gap giftSource "Die unentgeltliche Zuwendung oder Art der anderweitigen Rechtshandlung ist eingeordnet"
  | .disputed => fact giftSource "Die rechtliche Art der Zuwendung an den Dritten ist streitig" .disputed

def Knowledge.qualifies (k : Knowledge) (a : Conveyance) : Guard := .all [
  .check "Kenntnisbefund gehört zu genau dieser Rechtshandlung und diesem Dritten"
    (k.act == a.id && k.observer == a.third),
  (match a.action.time with
  | some actedAt => .check "Kenntnis der Benachteiligungsabsicht ist gerade zum Zeitpunkt der Rechtshandlung beurteilt" (k.checkedAt == actedAt)
  | none => gap otherActSource "Der für die Kenntnis maßgebliche Zeitpunkt der Handlung ist ermittelt"),
  fact otherActSource "Der Dritte kannte die Benachteiligungsabsicht des handelnden Ehegatten bei der bezeichneten Rechtshandlung"
    k.knewTheDebtorsDisadvantagingIntentAtThatTime]

def Conveyance.otherAct (a : Conveyance) : Guard :=
  match a.kind with
  | .other legal knowledge => .all [
    fact otherActSource "Die andere Handlung ist eine für § 1390 Absatz 2 rechtlich relevante Rechtshandlung" legal,
    knowledge.qualifies a]
  | .gift _ => .bottom
  | .unknown => gap otherActSource "Andere Rechtshandlung und Kenntnis der Benachteiligungsabsicht sind geprüft"
  | .disputed => fact otherActSource "Die rechtliche Art der Handlung gegenüber dem Dritten ist streitig" .disputed

structure ClaimAgainstThird where
  basis : ClaimBase
  act : Conveyance
  net : EndingNet
  deriving Repr

def ClaimAgainstThird.common (r : ClaimAgainstThird) : Guard :=
  .all [r.act.intent r.basis,(r.net.deficit r.basis).1]

def ClaimAgainstThird.qualified (r : ClaimAgainstThird) : Guard :=
  .all [r.common,.any [r.act.gift,r.act.otherAct]]

def ClaimAgainstThird.subject (r : ClaimAgainstThird) : String :=
  r.basis.review.subject ++ " / " ++ r.act.id ++ " / " ++ r.act.third ++ " / " ++ r.act.benefit

structure LiabilityLimit where
  amount : Rat
  lawfulAmountUnderTheCombinedLimitsEstablished : Evidence := .unknown
  deriving Repr

structure EnrichmentValue where
  act : String
  third : String
  benefit : String
  unit : String
  amount : Option Rat := none
  amountUnderEnrichmentLawEstablished : Evidence := .unknown
  combinedLegalLimit : Option LiabilityLimit := none
  deriving Repr

def EnrichmentValue.compensation (v : EnrichmentValue) (r : ClaimAgainstThird) : Guard × Option Rat :=
  let basis := Guard.all [r.qualified,
    .check "Bereicherungsbewertung betrifft genau das Erlangte dieses Dritten und dieselbe Vergleichseinheit"
      (v.act == r.act.id && v.third == r.act.third && v.benefit == r.act.benefit &&
        v.unit == r.basis.review.debtor.schedule.scope.comparisonUnit),
    fact enrichmentSource "Der Wert des Erlangten ist für diese Haftung nach dem Bereicherungsrecht einschließlich Einwendungen ermittelt"
      v.amountUnderEnrichmentLawEstablished]
  match v.amount,(r.net.deficit r.basis).2 with
  | some amount,some balance =>
    let (checked,answer) := match v.combinedLegalLimit,r.basis.amount with
      | some limit,some startedClaim =>
        (Guard.all [
          .check "Der begrenzte Betrag liegt innerhalb von festgestelltem Bereicherungswert und Ausgleichsforderung"
            (0 ≤ limit.amount && limit.amount ≤ amount && limit.amount ≤ startedClaim),
          fact enrichmentSource "Das Zusammenspiel von Deckungslücke und Bereicherungswert ist für diese Außenhaftung abschließend rechtlich beurteilt"
            limit.lawfulAmountUnderTheCombinedLimitsEstablished],some limit.amount)
      | none,_ =>
        if amount ≤ balance then (.top,some amount)
        else (gap enrichmentSource "Beim größeren Bereicherungswert ist die kombinierte Begrenzung der Außenhaftung beziffert und rechtlich beurteilt",none)
      | _,_ => (gap enrichmentSource "Der gesetzlich begrenzte Betrag und die zugehörige Ausgleichsforderung sind festgestellt",none)
    let supported := Guard.all [basis,.check "Bezifferter Bereicherungswert ist wenigstens null" (0 ≤ amount),checked]
    (supported,if supported.established then answer else none)
  | _,_ => (.all [basis,gap enrichmentSource "Bereicherungswert und Deckungslücke sind beziffert"],none)

def ClaimAgainstThird.rules (r : ClaimAgainstThird) (value : Option EnrichmentValue := none) : List (Branch String) :=
  let c := r.basis.review
  let s := c.debtor.schedule
  let key := r.subject
  let ending := s.termination.ended.time
  let (test,deficit) := r.net.deficit r.basis
  [emit "wertersatzanspruch-gegen-beschenkten-dritten" key
    "Aus der bezeichneten benachteiligenden unentgeltlichen Zuwendung folgt für den Ausgleichsberechtigten ein Anspruchsgrund für Wertersatz gegen den Dritten."
    [giftSource] (.all [r.common,r.act.gift]) ending,
   emit "benachteiligungsabsicht-des-ausgleichsschuldners" key
    "Der ausgleichspflichtige Ehegatte handelte bei dieser Zuwendung oder anderen Rechtshandlung in Benachteiligungsabsicht."
    [intentSource] (r.act.intent r.basis) r.act.action.time,
   emit "ausgleichsforderung-uebersteigt-tatsaechlichen-nettobestand" key
    (match deficit with
    | some amount => s!"Der Vergleich von Forderung und tatsächlich vorhandenen Aktiva abzüglich Verbindlichkeiten ergibt eine Deckungslücke von {amount} {s.scope.comparisonUnit}."
    | none => "Die zum Anspruch nach § 1390 erforderliche Deckungslücke ist betragsmäßig offen.")
    [shortfallSource] test ending,
   emit "wertersatzanspruch-gegen-dritten-bei-anderer-rechtshandlung" key
    "Bei der bezeichneten anderen Rechtshandlung trägt die festgestellte Kenntnis des Dritten von der Benachteiligungsabsicht den entsprechenden Anspruchsgrund."
    [otherActSource] (.all [r.common,r.act.otherAct]) ending,
   emit "wertersatz-richtet-sich-nach-bereicherungsrecht" key
    "Beim konkret zugeordneten Drittanspruch sind die Vorschriften über ungerechtfertigte Bereicherung für Wertersatz maßgeblich."
    [enrichmentSource] r.qualified ending,
   emit "zahlung-durch-herausgabe-des-erlangten-abwendbar" key
    "Der Dritte kann die Zahlung des Wertersatzes durch Herausgabe des konkret Erlangten abwenden."
    [returnSource] r.qualified ending,
   emit "ausgleichspflichtiger-und-dritter-sind-gesamtschuldner" key
    "Im deckungsgleichen Umfang haften der ausgleichspflichtige Ehegatte und der Dritte als Gesamtschuldner. Der Gläubiger kann die gleiche Leistung insgesamt einmal erhalten."
    [jointSource] r.qualified ending,
   emit "verjaehrung-des-drittanspruchs-beginnt-mit-gueterstandsende" key
    "Die Verjährungsfrist des bezeichneten Drittanspruchs beginnt bei Beendigung des betreffenden Güterstands."
    [limitationSource] r.qualified ending] ++
  (match value with
   | none => []
   | some v =>
     let (guard,amount) := v.compensation r
     [emit "bereicherungsrechtlich-ermittelter-wertersatz" key
        (match amount with
        | some quantity => s!"Der unter den erfassten Grenzen geprüfte Betrag des Drittanspruchs beträgt {quantity} {s.scope.comparisonUnit}."
        | none => "Der Betrag des Drittanspruchs bleibt unter den noch offenen Bedingungen zu prüfen.")
        [enrichmentSource] guard ending])

def ClaimAgainstThird.jointDebt (r : ClaimAgainstThird) (v : EnrichmentValue) : Option MultipleObligors.JointDebt := do
  let common ← (v.compensation r).2
  let ended ← r.basis.review.debtor.schedule.termination.ended.time
  if !(0 < common) then none else
  some ⟨r.subject,r.basis.review.creditor.schedule.scope.person,[r.act.payingSpouse,r.act.third],
    s!"Deckungsgleicher Teil der Verbindlichkeit in Höhe von {common} {v.unit}",
    ⟨"Entstehung der zugeordneten Drittverbindlichkeit",ended,.yes⟩,r.basis.asOf,.yes,.yes,.yes,.yes⟩

inductive RenunciationKind where
  | inheritance | legacy
  deriving Repr

def RenunciationKind.label : RenunciationKind → String
  | .inheritance => "Ausschlagung der Erbschaft"
  | .legacy => "Ausschlagung des Vermächtnisses"

structure RenunciationDelay where
  claim : String
  estate : String
  creditor : String
  kind : RenunciationKind
  couldClaimOnlyAfterThisRenunciation : Evidence := .unknown
  deriving Repr

def RenunciationDelay.matchedWait (d : RenunciationDelay) (r : ClaimAgainstThird) : Guard :=
  match r.basis.review.route with
  | .terminationWhileBothLiving _ => .bottom
  | .deathOfDebtor ctx _ => .all [
    ctx.bound renunciationSource,
    .check "Ausschlagungsvorgang betrifft diese Forderung, den überlebenden Ehegatten und den konkreten Nachlass"
      (d.claim == r.basis.review.id && d.creditor == ctx.survivor && d.estate == ctx.estate.estate),
    fact renunciationSource s!"Die Geltendmachung ist rechtlich erst nach {d.kind.label} möglich"
      d.couldClaimOnlyAfterThisRenunciation]

def RenunciationDelay.noSuspension (d : RenunciationDelay) (r : ClaimAgainstThird) : Guard :=
  .all [d.matchedWait r,r.qualified]

private def RenunciationDelay.afterRenouncing (d : RenunciationDelay) (r : ClaimAgainstThird) : Option ClaimAgainstThird :=
  match r.basis.review.route with
  | .terminationWhileBothLiving _ => none
  | .deathOfDebtor ctx entitlement =>
    let remainingEntitlement := match d.kind with
      | .inheritance => {entitlement with heir := .no}
      | .legacy => {entitlement with legacy := .no}
    let after := Route.deathOfDebtor ctx remainingEntitlement
    let conditionalBasis := match r.basis with
      | .basic original => ClaimBase.basic {original with route := after}
      | .afterCredit original => .afterCredit {original with underlying.route := after}
    some {r with basis := conditionalBasis}

def RenunciationDelay.conditional (d : RenunciationDelay) (r : ClaimAgainstThird) : Guard := .all [
  d.matchedWait r,
  match d.afterRenouncing r with
  | some hypothetical => .all [
    .assumed s!"Dieser bedingte Befund setzt die rechtliche Wirkung der bezeichneten {d.kind.label} voraus" true [renunciationSource],
    hypothetical.qualified]
  | none => .bottom]

def RenunciationDelay.rule (d : RenunciationDelay) (r : ClaimAgainstThird) : Branch String :=
  emit "ausschlagungsbedingtes-warten-hemmt-drittverjaehrung-nicht" r.subject
    s!"Das Warten mit der Geltendmachung bis zur {d.kind.label} hemmt die Verjährung des konkret zugeordneten Drittanspruchs aus diesem Grund nicht."
    [renunciationSource] (d.noSuspension r) r.basis.review.debtor.schedule.termination.ended.time

def RenunciationDelay.conditionalRule (d : RenunciationDelay) (r : ClaimAgainstThird) : Branch String :=
  emit "bei-anspruch-nach-ausschlagung-keine-hemmung-durch-erforderliches-warten" r.subject
    s!"Sofern der Anspruch nach der bezeichneten {d.kind.label} geltend gemacht werden kann, hemmt das darauf beruhende Warten die Verjährung aus diesem Grund nicht."
    [renunciationSource] (d.conditional r) r.basis.review.debtor.schedule.termination.ended.time

end GermanLegalLean.BGB.AccruedGainsThirdParty
