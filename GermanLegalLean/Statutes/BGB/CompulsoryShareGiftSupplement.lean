import GermanLegalLean.Statutes.BGB.CompulsoryShareAssessment
import GermanLegalLean.Statutes.BGB.GiftAgreementAndForm

namespace GermanLegalLean.BGB.CompulsoryShareGiftSupplement

open Std.Internal (Rat mkRat)
open CompulsoryShareBasics (EligibleClaimant EstateKey QuotaBasis fact gap emit positiveDifference)
open CompulsoryShareAssessment (EstateInventory)
open AvoidanceGrounds (Moment Observation)
open GiftAgreementAndForm (GiftRef Transfer GratuityAgreement AcceptanceInvitation RefusalFile)

abbrev additionSource := "bgb.2325.1.1.supplement-equals-the-increase-from-adding-gifts-to-third-parties"
abbrev consumableSource := "bgb.2325.2.1.consumable-gift-valued-at-the-time-of-the-gift"
abbrev otherValueSource := "bgb.2325.2.2.other-gift-valued-at-the-lower-of-gift-and-death-values"
abbrev scaleSource := "bgb.2325.3.1.one-tenth-per-completed-year-reduces-the-eligible-gift"
abbrev elapsedSource := "bgb.2325.3.2.gift-disregarded-after-ten-years-from-legal-performance"
abbrev spouseSource := "bgb.2325.3.3.for-spousal-gifts-time-does-not-start-before-marriage-dissolves"

private def sameTime (a b : Moment) : Bool := a.noLaterThan b && b.noLaterThan a

structure EstateAssessment where
  claimant : EligibleClaimant
  inventory : EstateInventory
  quota : QuotaBasis
  death : Moment
  assessedBy : Moment
  deriving Repr

def EstateAssessment.bound (e : EstateAssessment) : Guard := .all [e.claimant.eligible,e.inventory.complete,e.quota.supported e.claimant,
  .check "Inventar, Erbfall und Bewertungszeit desselben konkreten Pflichtteils werden exakt dem Kalender zugeordnet"
    (e.inventory.claimant.key == e.claimant.key && e.death.tick? == some e.claimant.estate.fallAt &&
      e.assessedBy.tick? == some e.claimant.estate.asOf && e.death.noLaterThan e.assessedBy)]

inductive Agreement where
  | agreed (gift : GratuityAgreement)
  | deemed (invitation : AcceptanceInvitation) (file : RefusalFile)
  | unknown | disputed
  deriving Repr

inductive Attribution where
  | direct (legallyFromDecedentInThisExtent : Evidence)
  | assessedPart (gift : GiftRef) (estate : EstateKey) (share : Rat) (legalBasis : String)
      (partAttributedToDecedent : Evidence)
  | unknown | disputed
  deriving Repr

inductive Exception where
  | ordinary (no2330ExceptionForThisGift : Evidence)
  | moralDuty (performedInComplianceWithMoralDuty : Evidence)
  | considerationOfDecency (fulfilsThisObligationOfDecency : Evidence)
  | unknown | disputed
  deriving Repr

def Exception.otherwiseIncluded (x : Exception) : Guard := match x with
  | .ordinary e => fact additionSource "Die konkret geprüfte Schenkung fällt unter keine ermittelte Ausnahme nach § 2330" e
  | .moralDuty .yes | .considerationOfDecency .yes => .bottom
  | .moralDuty .disputed | .considerationOfDecency .disputed | .disputed =>
    fact additionSource "Ausnahme aufgrund sittlicher Pflicht oder Rücksicht auf den Anstand ist streitig" .disputed
  | _ => gap additionSource "Eine auf diesen Ausschnitt bezogene Ausnahme wegen sittlicher Pflicht oder Rücksicht auf den Anstand ist bestimmt"

structure MarriageAccount where
  gift : GiftRef
  marriage : String
  donor : String
  donee : String
  theyWereSpousesAtThisGift : Evidence := .unknown
  dissolved : Observation := .unknown
  dissolutionAppliesToExactlyThisMarriage : Evidence := .unknown
  remainedMarriedUntilInheritanceOpening : Evidence := .unknown
  deriving Repr

inductive Clock where
  | ordinary (spousalRuleDoesNotApply : Evidence)
  | betweenSpouses (relationship : MarriageAccount)
  | unknown | disputed
  deriving Repr

structure Performance where
  gift : GiftRef
  event : String
  performance : Observation
  completeLegallyRelevantTransferOfTheGift : Evidence := .unknown
  calendarSpanUnder186Through188Applies : Evidence := .unknown
  deriving Repr

structure Gift where
  formation : GiftAgreementAndForm.Review
  transfer : Transfer
  agreement : Agreement
  attributed : Attribution
  exception : Exception
  completed : Performance
  clock : Clock
  deriving Repr

def Gift.ref (g : Gift) : GiftRef := g.formation.ref

def Gift.formationByOpening (g : Gift) (e : EstateAssessment) : Guard :=
  let atDeath := {g.formation with asOf := e.death}
  let accepted := match g.agreement with
    | .agreed proof => g.transfer.giftByAgreement atDeath proof
    | .deemed invitation file => .all [invitation.deemedAccepted g.transfer file atDeath,
        .check "Die Annahmefiktion betrifft dieselbe bewirkte Zuwendung ohne positiv behauptete entgegenstehende frühere Einigung"
          (g.transfer.withoutPriorDoneeWill != .disputed)]
    | .unknown => gap additionSource "Wirksam festgestellte Schenkung oder Annahmefiktion ist für genau diese Zuwendung belegt"
    | .disputed => fact additionSource "Rechtsgeschäftliche Unentgeltlichkeit der konkret erfassten Zuwendung ist streitig" .disputed
  .all [g.formation.scope [additionSource],accepted,
    .check "Schenkungsakte bezieht sich auf denselben Bewertungszeitpunkt und dieselbe konkret bezeichnete Zuwendung"
      (g.ref == g.transfer.ref && sameTime g.formation.asOf e.assessedBy),
    match g.transfer.effected.when? with
    | some given => if sameTime given e.death then
        gap additionSource "Reihenfolge von vollzogener Schenkung und Tod am selben Zeitzeichen ist festgestellt"
      else .check "Die Zuwendung fiel zu Lebzeiten des Erblassers in die geprüfte Vermögenssphäre des Empfängers" (given.noLaterThan e.death)
    | none => gap additionSource "Die Zuwendung ist vor dem Erbfall zeitlich verortet"]

def Gift.attribution (g : Gift) (e : EstateAssessment) : Guard := match g.attributed with
  | .direct proved => .all [
      .check "Der zivilrechtlich als Schenker bezeichnete Beteiligte ist derselbe Erblasser" (g.ref.donor == e.claimant.estate.decedent),
      fact additionSource "Dieser unentgeltliche Teil des Gegenstands ist dem Erblasser als eigene Zuwendung zuzurechnen" proved]
  | .assessedPart gift estate share legalBasis proved => .all [
      .check "Die anteilige rechtliche Zuordnung betrifft diese Zuwendung, diesen Erbfall und einen bezifferten Anteil"
        (gift == g.ref && estate == e.claimant.key.estate && !legalBasis.isEmpty && 0 < share && share ≤ 1),
      fact additionSource "Der angegebene Anteil des unentgeltlich Zugewendeten gilt im bezeichneten Umfang als Zuwendung dieses Erblassers"
        proved]
  | .unknown => gap additionSource "Die konkrete unentgeltliche Zuwendung stammt im maßgeblichen Umfang rechtlich von diesem Erblasser"
  | .disputed => fact additionSource "Persönliche Zuordnung des Gebers im konkret betrachteten Anteil ist streitig" .disputed

def Gift.share (g : Gift) : Rat := match g.attributed with
  | .direct _ => 1
  | .assessedPart _ _ portion _ _ => portion
  | _ => 0

def Gift.performanceByOpening (g : Gift) (e : EstateAssessment) : Guard := .all [
  .check "Das für die Berechnung verwendete Leistungsereignis bezeichnet genau die festgestellte Schenkung"
    (g.completed.gift == g.ref && !g.completed.event.isEmpty),
  g.completed.performance.seen e.death "Die rechtlich maßgebliche Leistung des verschenkten Gegenstands" [scaleSource,elapsedSource],
  fact scaleSource "Die konkret eingetragene Leistung hat den rechtlich maßgeblichen Vollzug einschließlich eines vorbehaltenen Nutzens erreicht"
    g.completed.completeLegallyRelevantTransferOfTheGift,
  fact scaleSource "Für den beurteilten Vollzug gilt die kalendarische Berechnung des bezeichneten Jahresintervalls"
    g.completed.calendarSpanUnder186Through188Applies,
  match g.transfer.effected.when?,g.completed.performance.when? with
  | some gift,some performance => .check "Der rechtlich beurteilte vollständige Vollzug liegt bei oder nach der zugeordneten Zuwendung"
      (gift.noLaterThan performance)
  | _,_ => gap scaleSource "Der rechtlich beurteilte Leistungszeitpunkt gehört chronologisch zu dieser Zuwendung"]

def MarriageAccount.bound (m : MarriageAccount) (g : Gift) : Guard := .all [
  .check "Die Eheakte betrifft die konkret an den Ehegatten gerichtete Schenkung und deren Parteien"
    (m.gift == g.ref && m.donor == g.ref.donor && m.donee == g.ref.donee && !m.marriage.isEmpty),
  fact spouseSource "Schenker und Beschenkter waren bei dieser konkret bezeichneten Schenkung verheiratet" m.theyWereSpousesAtThisGift]

def MarriageAccount.beforeItsDissolution (m : MarriageAccount) (g : Gift) (resolution : Moment) : Guard :=
  match g.transfer.effected.when? with
  | none => gap spouseSource "Die Schenkung ist zum Zeitpunkt der rechtlichen Auflösung derselben Ehe eingeordnet"
  | some gift =>
    if m.dissolutionAppliesToExactlyThisMarriage != .yes || m.theyWereSpousesAtThisGift != .yes then .top
    else if sameTime gift resolution then
      gap spouseSource "Reihenfolge von Schenkung und Auflösung derselben Ehe ist bei gleicher Zeitmarke festgestellt"
    else if resolution.noLaterThan gift then
      fact spouseSource "Belegtes Bestehen der Ehe bei der Schenkung und ihre positiv belegte frühere Auflösung betreffen dieselbe Ehe und widersprechen sich" .disputed
    else .top

def Gift.clockGuard (g : Gift) (e : EstateAssessment) : Guard := .all [g.performanceByOpening e,
  match g.clock with
  | .ordinary proof => fact spouseSource "Ehegattenregel erfasst die konkret geprüfte Schenkung nicht" proof
  | .betweenSpouses m => .all [m.bound g,
      match m.dissolved with
      | .occurred when => .all [m.dissolved.seen e.death "Rechtliche Auflösung der konkret identifizierten Ehe" [spouseSource],
          m.beforeItsDissolution g when,
          if m.dissolutionAppliesToExactlyThisMarriage == .yes && m.remainedMarriedUntilInheritanceOpening == .yes &&
              !sameTime when e.death && when.noLaterThan e.death then
            fact spouseSource "Eine konkret belegte frühere Eheauflösung widerspricht ihrem behaupteten Fortbestand bis zum Erbfall" .disputed
          else fact spouseSource "Dieselbe Ehe ist nach dem konkret festgestellten Rechtsgrund aufgelöst worden"
            m.dissolutionAppliesToExactlyThisMarriage]
      | .absent | .unknown => fact spouseSource "Die konkret identifizierte Ehe bestand bis zum Erbfall rechtlich fort"
          m.remainedMarriedUntilInheritanceOpening
      | .disputed => fact spouseSource "Rechtliche Auflösung der benannten Ehe ist streitig" .disputed]
  | .unknown => gap spouseSource "Anwendbarkeit der Ehegattenregel auf die konkret bewirkte Schenkung ist beurteilt"
  | .disputed => fact spouseSource "Anwendung der besonderen Frist auf diese Schenkung ist streitig" .disputed]

def Gift.starts (g : Gift) (e : EstateAssessment) : Option Moment := do
  if !(g.clockGuard e).established then none else
    let performance ← g.completed.performance.when?
    match g.clock with
    | .ordinary _ => some performance
    | .betweenSpouses m => match m.dissolved.when? with
      | some resolved => some (if resolved.noLaterThan performance then performance else resolved)
      | none => some e.death
    | _ => none

def completedYears (start death : Moment) : Nat :=
  (List.range 10).countP fun n =>
    match Deadlines.periodEnd start.day .event (.years (n + 1)) with
    | .ok anniversary => (compare anniversary.lastDay death.day).isLT
    | .error _ => false

def Gift.weight (g : Gift) (e : EstateAssessment) : Option Rat := do
  let start ← g.starts e
  pure (mkRat (Int.ofNat (10 - completedYears start e.death)) 10)

inductive Nature where
  | consumable (legallyConsumableThing : Evidence)
  | nonConsumable (legallyOtherKindOfProperty : Evidence)
  | unknown | disputed
  deriving Repr

structure Value where
  gift : GiftRef
  atTime : Moment
  currency : String
  comparableValuation : String
  amount : Nat
  qualifiedForThisValueBasis : Evidence := .unknown
  deriving Repr

def Value.corresponds (v : Value) (g : Gift) (t : Moment) (currency basis source : String) : Guard := .all [
  .check "Bewertung betrifft dieselbe Zuwendung, denselben relevanten Stichtag und dieselbe geprüfte Vergleichsgrundlage"
    (v.gift == g.ref && sameTime v.atTime t && v.currency == currency && v.comparableValuation == basis &&
      !currency.isEmpty && !basis.isEmpty),
  fact source "Der konkrete Wert ist auf dieser rechtlich geeigneten wirtschaftlichen Grundlage ermittelt" v.qualifiedForThisValueBasis]

structure Position where
  gift : Gift
  nature : Nature
  commonValuationBasis : String
  giftValue : Option Value := none
  deathValue : Option Value := none
  deriving Repr

def Position.comparableValues (p : Position) (e : EstateAssessment) : Guard :=
  let primary := match p.gift.transfer.effected.when?,p.giftValue with
    | some t,some value => value.corresponds p.gift t e.inventory.currency p.commonValuationBasis consumableSource
    | _,_ => gap consumableSource "Der rechtlich maßgebliche Wert zur Zeit dieser Schenkung ist beziffert und zugeordnet"
  match p.nature with
  | .consumable qualifies => .all [primary,
      fact consumableSource "Bei dem genau geprüften Gegenstand handelt es sich um eine verbrauchbare Sache" qualifies]
  | .nonConsumable qualifies => .all [primary,
      fact otherValueSource "Die konkrete Zuwendung erfasst einen anderen Gegenstand als eine verbrauchbare Sache" qualifies,
      p.deathValue.elim (gap otherValueSource "Für denselben Gegenstand ist auf derselben Vergleichsbasis der Wert beim Erbfall bestimmt")
        (fun v => v.corresponds p.gift e.death e.inventory.currency p.commonValuationBasis otherValueSource)]
  | .unknown => gap otherValueSource "Die Rechtsnatur des konkret verschenkten Gegenstands ist ermittelt"
  | .disputed => fact otherValueSource "Rechtsnatur des verschenkten Gegenstands ist streitig" .disputed

def Position.baseValue (p : Position) (e : EstateAssessment) : Option Nat := do
  if !(p.comparableValues e).established then none else
    let atGift ← p.giftValue
    match p.nature with
    | .consumable _ => some atGift.amount
    | .nonConsumable _ => p.deathValue.map (fun onDeath => min atGift.amount onDeath.amount)
    | _ => none

def Position.scope (p : Position) (e : EstateAssessment) : Guard :=
  .all [p.gift.formationByOpening e,p.gift.attribution e]

def Position.amount (p : Position) (e : EstateAssessment) : Option Rat := do
  if !(p.scope e).established then none else
    let excluded := p.gift.exception.otherwiseIncluded
    if excluded.established false then some 0 else
      let share ← p.gift.weight e
      if share == 0 then some 0
      else if !excluded.established then none else
        let value ← p.baseValue e
        pure ((mkRat (Int.ofNat value) 1) * p.gift.share * share)

def Position.status (p : Position) (e : EstateAssessment) : Guard := .all [p.scope e,
  if (p.amount e).isSome then .top
  else .all [p.gift.clockGuard e,p.comparableValues e,p.gift.exception.otherwiseIncluded]]

private def sameBenefit (first second : Position) : Bool :=
  let a := first.gift.ref
  let b := second.gift.ref
  a.donor == b.donor && a.donee == b.donee && a.subject == b.subject

private def certifiedPortion (p : Position) : Rat := match p.gift.attributed with
  | .direct .yes => 1
  | .assessedPart _ _ portion _ .yes => portion
  | _ => 0

def consistentPerformanceRecords (positions : List Position) (src : String) : Guard :=
  let incompatible := positions.any fun first =>
    let id := first.gift.completed.event
    !id.isEmpty && first.gift.completed.performance.when?.any fun firstTime =>
      let bySameAct := positions.filter (fun b => b.gift.completed.event == id)
      let conflictingTime := bySameAct.any (fun b =>
        b.gift.completed.performance.when?.any (fun t => !(sameTime firstTime t)))
      let bySameBenefit := bySameAct.filter (fun b =>
        sameBenefit first b && b.gift.completed.performance.when?.any (sameTime firstTime ·))
      let attributed := bySameBenefit.foldl (fun total p => total + certifiedPortion p) 0
      conflictingTime || 1 < attributed
  if incompatible then
    fact src "Dieselbe Vollzugskennung trägt unvereinbare Leistungszeitpunkte oder ordnet demselben Gegenstand im selben Vorgang insgesamt mehr als seinen vollen Umfang zu" .disputed
  else .top

structure Ledger where
  estate : EstateAssessment
  giftsToOthers : List Position
  allLegallyRelevantGiftsToOthersReviewed : Evidence := .unknown
  deriving Repr

def Ledger.base (l : Ledger) : Guard :=
  let ids := l.giftsToOthers.map (·.gift.ref.transaction)
  .all [l.estate.bound,
    if ids.length == ids.eraseDups.length then .top
    else fact additionSource "Dieselbe Schenkung ist mehrfach im Bestand der Hinzurechnungen erfasst" .disputed,
    consistentPerformanceRecords l.giftsToOthers additionSource,
    .check "Als Geschenke an Dritte erfasste Beträge enthalten keine eigene Zuwendung des konkreten Pflichtteilsberechtigten"
      (l.giftsToOthers.all (fun gift => gift.gift.ref.donee != l.estate.claimant.beneficiary.id)),
    fact additionSource "Die nach § 2325 zu berücksichtigenden Zuwendungen an Dritte sind im geprüften Ausschnitt vollständig ermittelt"
      l.allLegallyRelevantGiftsToOthersReviewed,
    .all (l.giftsToOthers.map (·.status l.estate))]

structure Values where
  inventory : Rat
  creditedGifts : Rat
  withoutGifts : Rat
  withGifts : Rat
  increment : Rat
  deriving Repr

def EstateAssessment.compareValues (e : EstateAssessment) (giftTotal : Rat) : Option Values := do
  if !e.bound.established || giftTotal < 0 then none else
    let initial ← e.inventory.netAtDeath
    let q ← e.quota.statutoryQuota e.claimant
    let original := mkRat initial 1
    let before := positiveDifference original 0 * q / 2
    let after := positiveDifference (original + giftTotal) 0 * q / 2
    pure ⟨original,giftTotal,before,after,positiveDifference after before⟩

def Ledger.balance (l : Ledger) : Option Values := do
  if !l.base.established then none else
    let values ← l.giftsToOthers.mapM (·.amount l.estate)
    l.estate.compareValues (values.foldl (· + ·) (0 : Rat))

def Ledger.positiveIncrement (l : Ledger) : Guard := .all [l.base,
  l.balance.elim (gap additionSource "Unterschied zwischen gewöhnlichem und um die Schenkungen erweitertem Pflichtteilswert ist beziffert")
    (fun v => .check "Die konkret geprüften Schenkungen erhöhen den Pflichtteil tatsächlich" (0 < v.increment))]

def Position.findings (p : Position) (e : EstateAssessment) : List (Branch String) :=
  let subject := p.gift.ref.transaction ++ " · " ++ p.gift.ref.subject ++ " · " ++ p.gift.ref.donee
  let valueRule := match p.nature with | .consumable _ => consumableSource | _ => otherValueSource
  let time := p.gift.transfer.effected.when?.bind (·.tick?)
  [emit "2325-exact-gift-valuation-before-temporal-and-personal-allocation" subject
     ((p.baseValue e).elim "Für genau diesen Gegenstand ist der gesetzlich maßgebliche Vergleichswert zu ermitteln."
       (fun value => s!"Der gesetzliche Wertansatz vor der kalendarischen und persönlichen Zuordnung beträgt {value} kleinere Währungseinheiten ({e.inventory.currency})."))
     valueRule (.all [p.scope e,p.comparableValues e]) time,
   emit "2325-bounded-annual-scale-for-the-proved-legally-relevant-start" subject
     ((p.gift.starts e).elim "Die Jahresabschnitte richten sich nach dem konkret festgestellten gesetzlichen Beginn."
       (fun start => s!"Seit dem rechtlich festgestellten Beginn sind {completedYears start e.death} für die Abschmelzung relevante Jahresintervalle abgelaufen."))
     scaleSource (.all [p.scope e,p.gift.clockGuard e]) e.death.tick?,
   emit "2325-no-addition-after-the-completed-ten-year-interval" subject
     "Zehn Jahre sind beim Erbfall seit dem rechtlich bestimmten Beginn verstrichen. Diese Schenkung bleibt in der Ergänzungsrechnung außer Betracht."
     elapsedSource (.all [p.scope e,p.gift.clockGuard e,
       match p.gift.weight e with
       | some fraction => .check "Die konkret geprüfte Abschmelzung erreicht null" (fraction == 0)
       | none => gap elapsedSource "Vollständiger Zeitraum seit dem konkret geltenden Beginn ist geprüft"]) e.death.tick?,
   emit "2325-for-a-spousal-gift-use-the-verified-dissolution-boundary" subject
     "Für die an den Ehegatten erbrachte Schenkung beginnt der Zeitraum frühestens mit der rechtlich festgestellten Auflösung dieser Ehe."
     spouseSource (.all [p.scope e,match p.gift.clock with
       | .betweenSpouses _ => p.gift.clockGuard e
       | .ordinary _ => .bottom
       | .unknown => gap spouseSource "Für diese konkrete Schenkung ist die Ehegattenregel geprüft"
       | .disputed => fact spouseSource "Anwendbarkeit der Ehegattenregel ist streitig" .disputed]) e.death.tick?]

def Ledger.findings (l : Ledger) : List (Branch String) :=
  [emit "2325-difference-in-the-compulsory-share-after-adding-third-party-gifts" l.estate.claimant.subject
    (l.balance.elim "Die Pflichtteilsergänzung beruht auf der genau berechneten Erhöhung durch die berücksichtigten Schenkungen."
      (fun v => s!"Die Hinzurechnung von {v.creditedGifts} ergibt einen Anstieg von {v.withoutGifts} auf {v.withGifts}. Die rechnerische Ergänzung nach dieser Grundlage beträgt {v.increment} kleinere Währungseinheiten ({l.estate.inventory.currency})."))
    additionSource l.positiveIncrement l.estate.death.tick?] ++ l.giftsToOthers.flatMap (·.findings l.estate)

namespace Examples

open Std.Time
open CompulsoryShareBasics (estateKey)
open CompulsoryShareBasics.Examples (living)
open CompulsoryShareAssessment (ValuedPosition)

def day (year : Year.Offset) (month : Month.Ordinal) (day : Day.Ordinal) : Moment :=
  ⟨PlainDate.ofYearMonthDayClip year month day,0⟩
def death := day 2026 6 20
def evaluation := day 2026 7 21
def probate : IntestateSuccession.Context :=
  ⟨"Ergänzungsnachlass Q51","Nachlasswert mit und ohne frühere Schenkungen","Karl",
    "Nachlass Karl",death.tick?.getD 0,evaluation.tick?.getD 0,.yes,.yes,.no⟩
def claimant : EligibleClaimant := ⟨probate,living "Anna",.descendant 1 .yes,.no,.no,.no⟩
def otherHeir : CompulsoryShareBasics.LiableHeir := ⟨estateKey probate,"Beate",.yes⟩
private def family : IntestateSuccession.Family := {
  people := [claimant.beneficiary,living otherHeir.person]
  legalRelationshipsReviewed := .yes
  descendants := ⟨[.line claimant.beneficiary.id .yes .yes [],.line otherHeir.person .yes .yes []],.yes⟩
  parents := {noEligibleSecondOrder := .yes} }
def baseInventory : EstateInventory :=
  let asset : ValuedPosition := ⟨estateKey probate,"Belegter Bankbestand",probate.fallAt,"EUR",1200000,.yes,.appraised .yes⟩
  ⟨claimant,"EUR",[⟨asset,.otherwiseEstablished .no⟩],[],.yes⟩
def estate : EstateAssessment :=
  ⟨claimant,baseInventory,.fromIntestate ⟨probate,family,none,.yes,[],[]⟩ .yes .yes,death,evaluation⟩
def position (id receiver : String) (atTime : Moment) (takes : Nat := 400000) (later : Nat := 600000)
    (subject : String := "Konkret bewirkter Schenkungsgegenstand") : Position :=
  let ref : GiftRef := ⟨id,probate.decedent,receiver,subject⟩
  let g : Gift := ⟨⟨ref,evaluation,.yes⟩,⟨ref,.occurred atTime,.yes,.yes,.yes,.no⟩,
    .agreed ⟨ref,.occurred atTime,.yes⟩,.direct .yes,.ordinary .yes,
    ⟨ref,id ++ " · tatsächlicher Vollzug",.occurred atTime,.yes,.yes⟩,.ordinary .yes⟩
  let basis := "Vergleichbarer rechtlicher Wertansatz W1"
  ⟨g,.nonConsumable .yes,basis,some ⟨ref,atTime,"EUR",basis,takes,.yes⟩,some ⟨ref,death,"EUR",basis,later,.yes⟩⟩

def fresh := position "Junge Schenkung J19" "Dora" (day 2025 7 1)
def ordinaryLedger : Ledger := ⟨estate,[fresh],.yes⟩
private def consumed := {fresh with nature := .consumable .yes,deathValue := none}
private def otherLower := position "Anderer Gegenstand mit geringerem Todeswert" "Dora" (day 2025 7 1) 370000 270000
private def threeCalendarMarks := position "Dritter Jahrestag P3" "Dora" (day 2023 6 20)
private def expired := position "Sehr frühere Leistung P31" "Dora" (day 2016 6 19)
private def spousalPosition := position "Schenkung an den damaligen Ehegatten P88" "Sophie" (day 2013 6 10)
private def marriage : MarriageAccount := ⟨spousalPosition.gift.ref,"Eheurkunde E3","Karl","Sophie",
  .yes,.occurred (day 2024 9 3),.yes,.no⟩
private def afterDivorce : Position := {spousalPosition with gift.clock := .betweenSpouses marriage}
private def laterPerformance : Position := {spousalPosition with gift.completed.performance := .occurred (day 2017 6 20)}
private def earlierEnd : Position := {afterDivorce with
  gift.clock := .betweenSpouses {marriage with dissolved := .occurred (day 2011 6 10)} }
private def betweenGiftAndPerformance : Position := {
  afterDivorce with gift.completed.performance := .occurred (day 2025 8 4) }
private def noGiftValue (p : Position) : Position := {p with deathValue := none,giftValue := none}
private def own := position "Zuwendung an den Anspruchsteller" claimant.beneficiary.id (day 2025 7 1)
private def exempt : Position := {fresh with gift.exception := .moralDuty .yes}
private def wrongCurrency : Position := {fresh with
  giftValue := fresh.giftValue.map (fun (v : Value) => {v with currency := "CHF"}) }
private def openGuard (g : Guard) : Bool := !g.established && !g.established false
private def disputed (g : Guard) : Bool := g.gaps.any (·.evidence == .disputed)
private def performanceAlias : Ledger :=
  ⟨estate,[fresh,{threeCalendarMarks with gift.completed.event := fresh.gift.completed.event}],.yes⟩
private def aliasWithoutSecondGift : Ledger :=
  let x := position "Alternative Bezeichnung derselben Schenkung" "Dora" (day 2025 7 1)
  ⟨estate,[fresh,{x with gift.completed.event := fresh.gift.completed.event}],.yes⟩
private def otherObjectWithinSameEvent : Ledger :=
  let x := position "Gesonderte zweite Sache L77" "Dora" (day 2025 7 1) 50000 50000 "Eigenständig identifizierte zweite Sache"
  ⟨estate,[fresh,{x with gift.completed.event := fresh.gift.completed.event}],.yes⟩
private def partials (ids : List String) : Ledger :=
  ⟨estate,ids.map (fun id =>
    let x := position id "Dora" (day 2025 7 1)
    { x with
      gift.completed.event := fresh.gift.completed.event
      gift.attributed := .assessedPart x.gift.ref estate.claimant.key.estate (mkRat 2 5) "Konkret zugeordneter Teil derselben Sache" .yes
    }),.yes⟩

set_option maxHeartbeats 60000000
set_option maxRecDepth 20000

theorem the_statutory_increase_is_the_difference_between_two_live_valuations_of_the_same_share :
    ordinaryLedger.positiveIncrement.established &&
    ordinaryLedger.balance.map (·.withoutGifts) == some 300000 &&
    ordinaryLedger.balance.map (·.withGifts) == some 400000 &&
    ordinaryLedger.balance.map (·.increment) == some 100000 &&
    disputed performanceAlias.base && performanceAlias.balance.isNone &&
    disputed aliasWithoutSecondGift.base && aliasWithoutSecondGift.balance.isNone &&
    otherObjectWithinSameEvent.balance.map (·.increment) == some 112500 &&
    disputed (partials ["Teil 1","Teil 2","Teil 3"]).base &&
    (partials ["Teil 1","Teil 2"]).balance.map (·.creditedGifts) == some 320000 &&
    ({ordinaryLedger with giftsToOthers := [own]}.base).established false &&
    openGuard ({ordinaryLedger with allLegallyRelevantGiftsToOthersReviewed := .unknown}.positiveIncrement) := by decide

theorem the_kind_of_the_asset_changes_which_paid_and_death_values_are_compared :
    consumed.baseValue estate == some 400000 &&
    fresh.baseValue estate == some 400000 &&
    otherLower.baseValue estate == some 270000 &&
    (noGiftValue fresh).baseValue estate == none &&
    (wrongCurrency.comparableValues estate).established false := by decide

theorem the_first_year_and_the_exact_calendar_end_of_the_tenth_year_are_not_rounded :
    completedYears (day 2025 7 1) death == 0 &&
    completedYears (day 2023 6 20) death == 2 &&
    completedYears (day 2016 6 20) death == 9 &&
    completedYears (day 2016 6 19) death == 10 &&
    threeCalendarMarks.amount estate == some 320000 &&
    (noGiftValue expired).amount estate == some 0 &&
    exempt.amount estate == some 0 := by decide

theorem spousal_timing_and_later_economic_performance_produce_their_own_relevant_intervals :
    afterDivorce.amount estate == some 360000 &&
    spousalPosition.amount estate == some 0 &&
    laterPerformance.amount estate == some 80000 &&
    betweenGiftAndPerformance.amount estate == some 400000 &&
    earlierEnd.amount estate == none && disputed (earlierEnd.gift.clockGuard estate) &&
    ({afterDivorce with gift.clock := .betweenSpouses {marriage with dissolved := .unknown}}.amount estate).isNone &&
    ({laterPerformance with gift.completed.completeLegallyRelevantTransferOfTheGift := .unknown}.amount estate).isNone := by decide

private def row (id description : String) (r : Ledger) : PackageCase :=
  ⟨"CPGS-" ++ id,description,r.findings,r.estate.assessedBy.tick?,[],
    ["Die Rechnung betrifft die Hinzurechnung von Geschenken an Dritte und bestimmt den Zuwachs vor weiteren Einreden, Eigenanrechnungen und Schuldnerfragen."]⟩

def cases : List PackageCase := [
  row "INCREMENT-AFTER-ONE-FULL-GIFT" "Der gesetzliche Erbteil Annas beträgt eine Hälfte. Der Nachlasswert von 1200000 Cent ist um die junge berechnete Schenkung von 400000 Cent zu erhöhen."
    ordinaryLedger,
  row "CONSUMABLE-USES-GIFT-DATE" "Für eine rechtlich als verbrauchbare Sache qualifizierte Zuwendung ist der historisch zugeordnete Wert vollständig geprüft. Ein gesonderter Todeswert ist nicht vorhanden."
    {ordinaryLedger with giftsToOthers := [consumed]},
  row "LOWER-DEATH-VALUE-FOR-OTHER-PROPERTY" "Der andere Gegenstand war bei Schenkung mit 370000 Cent und beim Erbfall auf der gleichen Wertbasis nur mit 270000 Cent zu bewerten."
    {ordinaryLedger with giftsToOthers := [otherLower]},
  row "GIFT-DATE-IS-THE-LOWER-VALUE" "Der nur bei Schenkung niedrigere Vergleichswert ist rechtlich und wirtschaftlich unter Beachtung derselben Bewertungseinheit bestimmt."
    ordinaryLedger,
  row "DIFFERENT-CURRENCY-BASIS" "Eine der beiden Wertangaben gehört zu einer anderen Währung. Der übereinstimmende Vergleichswert ist so nicht belegt."
    {ordinaryLedger with giftsToOthers := [wrongCurrency]},
  row "STILL-ON-ANNIVERSARY-CALENDAR-DAY" "Beim Erbfall ist der kalendarische Tag des dritten Jahrestags erreicht. Zwei für die Abschmelzung maßgebliche Jahresintervalle sind bereits abgelaufen."
    {ordinaryLedger with giftsToOthers := [threeCalendarMarks]},
  row "ZEROS-ON-THE-DAY-AFTER-THE-TENTH-YEAR" "Beim Erbfall sind zehn Jahre seit der rechtlich maßgeblichen Leistung verstrichen. Eine offene Wertakte ändert die feststehende Außerachtlassung dieser Schenkung nicht."
    {ordinaryLedger with giftsToOthers := [noGiftValue expired]},
  row "FOR-SPOUSES-STARTS-AT-DISSOLUTION" "Die Schenkung an den damaligen Ehegatten wurde früh vollständig vollzogen. Die rechtlich belegte Eheauflösung liegt wesentlich später, im September 2024."
    {ordinaryLedger with giftsToOthers := [afterDivorce]},
  row "SAME-MARRIAGE-AFFIRMED-AND-PREVIOUSLY-DISSOLVED" "Dieselbe Ehe soll bei dieser Schenkung bestanden haben und zugleich schon zwei Jahre zuvor wirksam aufgelöst worden sein."
    {ordinaryLedger with giftsToOthers := [earlierEnd]},
  row "DISTINCT-PERFORMANCE-DATES-WITH-THE-SAME-EVENT-ID" "Zwei verschiedene Schenkungsakten nennen positiv belegte unterschiedliche Leistungszeitpunkte unter Verwendung derselben Vollzugskennung."
    performanceAlias,
  row "DUPLICATE-WHOLE-ASSET-SAME-TRANSFER" "Derselbe Gegenstand wird zwischen denselben Personen mit derselben Vollzugskennung unter zwei verschiedenen Vertragsbezeichnungen jeweils vollständig dem Nachlass zugerechnet."
    aliasWithoutSecondGift,
  row "DISTINCT-ASSETS-TRANSFERRED-TOGETHER" "Zwei eigenständig bezeichnete Gegenstände werden in demselben tatsächlich belegten Vollzugsakt zwischen denselben Beteiligten übertragen."
    otherObjectWithinSameEvent,
  row "PARTIAL-ALLOCATIONS-ABOVE-WHOLE-GIFT" "Drei Akten ordnen in demselben Vorgang je zwei Fünftel desselben Gegenstands als diese rechtlich berücksichtigte Schenkung zu."
    (partials ["Teil 1","Teil 2","Teil 3"]),
  row "PARTIAL-ALLOCATIONS-WITHIN-WHOLE-GIFT" "Zwei einzeln geprüfte Teilzuordnungen von je zwei Fünfteln betreffen zusammen vier Fünftel des konkret bezeichneten Gegenstands."
    (partials ["Teil 1","Teil 2"]),
  row "REAL-PERFORMANCE-LATER-THAN-INITIAL-GIFT" "Die für den Beginn rechtlich maßgebliche Leistung wurde bei der frühen Zuwendung zunächst zurückgestellt. Der vollständige Vollzug ist erst seit Juni 2017 nachgewiesen."
    {ordinaryLedger with giftsToOthers := [laterPerformance]},
  row "MARRIAGE-DISSOLUTION-OPEN" "Schenkung unter Ehegatten ist festgestellt, der Auflösungszeitpunkt der konkreten Ehe bleibt offen."
    {ordinaryLedger with giftsToOthers := [{afterDivorce with gift.clock := .betweenSpouses {marriage with dissolved := .unknown}}]},
  row "LEGAL-PERFORMANCE-ASSESSMENT-OPEN" "Ob die registrierte Handlung den rechtlich für das Jahresintervall maßgeblichen wirtschaftlichen Vollzug bereits bewirkt, ist nicht ermittelt."
    {ordinaryLedger with giftsToOthers := [{laterPerformance with gift.completed.completeLegallyRelevantTransferOfTheGift := .unknown}]},
  row "OWN-GIFT-NOT-A-THIRD-PARTY-GIFT" "Die frühere Schenkung ist gerade demselben Pflichtteilsberechtigten zugewendet. Sie wird in der Neuberechnung nach § 2327 gesondert eingeordnet."
    {ordinaryLedger with giftsToOthers := [own]},
  row "MORAL-OBLIGATION-EXCEPTION" "Für die konkret festgestellte Schenkung ist die qualifizierte sittliche Pflicht als eigene Fallbeurteilung festgelegt."
    {ordinaryLedger with giftsToOthers := [exempt]}]

end Examples

def package : Package := ⟨"compulsory-share-gift-supplement",
  "Schenkungswert und rechnerische Pflichtteilsergänzung nach § 2325 BGB",Examples.cases⟩

end GermanLegalLean.BGB.CompulsoryShareGiftSupplement
