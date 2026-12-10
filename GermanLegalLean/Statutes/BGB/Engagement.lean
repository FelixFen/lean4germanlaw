import GermanLegalLean.Statutes.BGB.Limitation
import GermanLegalLean.Statutes.BGB.MortgageEstablishmentAndScope

namespace GermanLegalLean.BGB.Engagement

open AvoidanceGrounds (Moment Observation)
open MortgageEstablishmentAndScope (Money)

abbrev marriageSource := "bgb.1297.1.1.engagement-cannot-compel-marriage"
abbrev penaltySource := "bgb.1297.2.1.penalty-for-failure-to-marry-is-void"
abbrev outlaysSource := "bgb.1298.1.1.reliance-loss-of-other-fiance-or-parent"
abbrev furtherLossSource := "bgb.1298.1.2.reliance-loss-from-other-economic-measures-of-the-fiance"
abbrev reasonableSource := "bgb.1298.2.1.compensation-only-for-reasonable-reliance-measures"
abbrev importantReasonSource := "bgb.1298.3.1.no-withdrawal-liability-with-important-reason"
abbrev culpableCauseSource := "bgb.1299.1.compensation-for-culpably-causing-the-other-to-withdraw"
abbrev giftsSource := "bgb.1301.1.return-of-gifts-when-marriage-does-not-take-place"
abbrev deathSource := "bgb.1301.2.presumed-exclusion-of-recovery-on-death"
abbrev limitationSource := "bgb.1302.1.limitation-starts-with-dissolution"

private def premise (label : String) (value : Evidence) (refs : List String) : Guard := .fact label value refs
private def gap (label : String) (refs : List String) : Guard := premise label .unknown refs
private def matched (b : Bool) (label : String) (refs : List String) : Guard :=
  if b then .top else gap label refs

private def ordered (a b : Observation) (label : String) (refs : List String) : Guard :=
  match a, b with
  | .occurred x, .occurred y => .check label (x.noLaterThan y)
  | .absent, _ | _, .absent => .bottom
  | .disputed, _ | _, .disputed => premise label .disputed refs
  | _, _ => gap label refs

private def tick (o : Observation) : Option Tick := o.when?.bind Moment.tick?

private def emit (id subject outcome : String) (refs : List String) (g : Guard) (time : Option Tick) : Branch String :=
  ⟨id,refs.eraseDups,subject,outcome,g,if g.established then time else none⟩

structure Key where
  id : String
  first : String
  second : String
  deriving BEq, Repr

def Key.contains (k : Key) (p : String) : Bool := p == k.first || p == k.second

def Key.other (k : Key) (p : String) : Option String :=
  if p == k.first then some k.second else if p == k.second then some k.first else none

structure Facts where
  key : Key
  asOf : Moment
  formed : Observation
  bindingEngagementEstablished : Evidence := .unknown
  pinnedLawApplies : Evidence := .unknown
  deriving Repr

private def Facts.identifiedParties (f : Facts) (refs : List String) : Guard := .all [
  .check "Verlöbnis und beide verschiedenen Verlobten sind bezeichnet"
    (!f.key.id.isEmpty && !f.key.first.isEmpty && !f.key.second.isEmpty && f.key.first != f.key.second),
  premise "Die gesetzliche Fassung gilt für diese Prüfung" f.pinnedLawApplies refs]

def Facts.scope (f : Facts) (refs : List String) : Guard := .all [
  f.identifiedParties refs,
  f.formed.seen f.asOf "Begründung des bezeichneten gegenseitigen Verlöbnisses ist belegt" refs,
  premise "Das gegenseitige Verlöbnis ist rechtlich wirksam festgestellt" f.bindingEngagementEstablished refs]

def marriageRule (f : Facts) : Branch String :=
  emit "1297-engagement-is-no-basis-for-compelling-marriage" f.key.id
    "Aus dem Verlöbnis kann die Eingehung der Ehe nicht verlangt werden."
    [marriageSource] (f.scope [marriageSource]) (tick f.formed)

structure Penalty where
  key : Key
  id : String
  promisor : String
  beneficiary : String
  promised : Observation
  penaltyForFailureOfThisMarriage : Evidence := .unknown
  deriving Repr

def penaltyRule (f : Facts) (p : Penalty) : Branch String :=
  let refs := [penaltySource]
  let guard := Guard.all [f.identifiedParties refs,matched (p.key == f.key) "Strafversprechen betrifft genau die bezeichnete Eheschließung" refs,
    .check "Strafversprechen und seine Parteien sind bezeichnet"
      (!p.id.isEmpty && !p.promisor.isEmpty && !p.beneficiary.isEmpty && p.promisor != p.beneficiary),
    p.promised.seen f.asOf "Konkretes Strafversprechen ist abgegeben" refs,
    premise "Das Versprechen verpflichtet gerade zu einer Strafe, wenn diese Ehe nicht eingegangen wird"
      p.penaltyForFailureOfThisMarriage refs]
  emit "1297-penalty-for-failure-to-marry-is-void" p.id
    "Das Versprechen der Strafe für die unterbleibende Eheschließung ist nichtig."
    refs guard (tick p.promised)

inductive EndKind where
  | withdrawal (actor : String) | mutualDissolution | death (person : String) | marriage | other | unknown | disputed
  deriving BEq, Repr

structure Dissolution where
  key : Key
  id : String
  kind : EndKind
  event : Observation
  effectivelyEndsThisEngagement : Evidence := .unknown
  deriving Repr

def Dissolution.qualified (d : Dissolution) (f : Facts) (refs : List String) : Guard := .all [
  f.scope refs, matched (d.key == f.key) "Auflösung betrifft genau dieses Verlöbnis" refs,
  .check "Konkreter Auflösungsvorgang ist bezeichnet" !d.id.isEmpty,
  d.event.seen f.asOf "Die Auflösung ist tatsächlich eingetreten" refs,
  ordered f.formed d.event "Das bezeichnete Verlöbnis besteht bis zu seinem Auflösungsvorgang" refs,
  premise "Der Vorgang hat dieses Verlöbnis rechtlich beendet" d.effectivelyEndsThisEngagement refs,
  match d.kind with
  | .withdrawal p | .death p => .check "Die bezeichnete Person ist eine Partei des Verlöbnisses" (f.key.contains p)
  | .mutualDissolution | .marriage | .other => .top
  | .unknown => gap "Rechtliche Art der Auflösung" refs
  | .disputed => premise "Rechtliche Art der Auflösung ist streitig" .disputed refs]

def Dissolution.withdrawer (d : Dissolution) : Option String :=
  match d.kind with | .withdrawal s => some s | _ => none

private def Dissolution.hasKind (d : Dissolution) (test : EndKind → Bool) (label : String) (refs : List String) : Guard :=
  match d.kind with
  | .unknown => gap label refs
  | .disputed => premise label .disputed refs
  | kind => .check label (test kind)

structure ReasonReview where
  key : Key
  dissolution : String
  importantReasonForThisWithdrawal : Evidence := .unknown
  deriving Repr

def ReasonReview.qualifies (r : ReasonReview) (d : Dissolution) (refs : List String) : Guard :=
  if r.key != d.key || r.dissolution != d.id then gap "Wichtiger Grund betrifft genau diesen Rücktritt" refs
  else premise "Für diesen Rücktritt liegt ein wichtiger Grund vor" r.importantReasonForThisWithdrawal refs

inductive BeneficiaryKind where
  | fiance | parent (actedAsParent : Evidence) | substituteParent (actedInPlaceOfParent : Evidence) | other | unknown | disputed
  deriving Repr

structure Beneficiary where
  person : String
  protectedFiance : String
  kind : BeneficiaryKind
  deriving Repr

def Beneficiary.qualifies (b : Beneficiary) (f : Facts) (side : String) (refs : List String) : Guard := .all [
  .check "Geschädigte Person und die durch die Vorschrift geschützte Seite sind bezeichnet"
    (!b.person.isEmpty && f.key.contains side && b.protectedFiance == side),
  match b.kind with
  | .fiance => .check "Geschädigte Person ist der geschützte Verlobte" (b.person == side)
  | .parent e => .all [.check "Elternteil und Verlobter sind verschiedene Personen" (!f.key.contains b.person),
      premise "Elternteil gehört zur geschützten Seite dieses Verlöbnisses" e refs]
  | .substituteParent e => .all [.check "Dritte Person und Verlobter sind verschiedene Personen" (!f.key.contains b.person),
      premise "Die dritte Person hat anstelle der Eltern dieses Verlobten gehandelt" e refs]
  | .other => .bottom
  | .unknown => gap "Gesetzlich geschützte Rolle der geschädigten Person ist bestimmt" refs
  | .disputed => premise "Gesetzlich geschützte Rolle der geschädigten Person ist streitig" .disputed refs]

inductive RelianceKind where
  | expenditure | commitment | otherEconomicMeasure | other | unknown | disputed
  deriving BEq, Repr

structure Loss where
  key : Key
  dissolution : String
  id : String
  beneficiary : Beneficiary
  undertaken : Observation
  kind : RelianceKind
  totalDamage : Money
  reasonableDamage : Money
  undertakenInExpectationOfThisMarriage : Evidence := .unknown
  thisDamageCausedByUndertaking : Evidence := .unknown
  reasonablePartLegallyValued : Evidence := .unknown
  deriving Repr

private def Loss.source (loss : Loss) : String :=
  if loss.kind == .otherEconomicMeasure then furtherLossSource else outlaysSource

def Loss.qualifies (loss : Loss) (f : Facts) (d : Dissolution) (side : String) (refs : List String) : Guard :=
  .all [matched (loss.key == f.key && loss.dissolution == d.id) "Der Schaden gehört zum bezeichneten Verlöbnis und Rücktritt" refs,
    .check "Konkrete Maßnahme und Schaden sind bezeichnet" !loss.id.isEmpty,
    loss.beneficiary.qualifies f side refs,
    loss.undertaken.seen f.asOf "Konkrete Aufwendung, Verbindlichkeit oder Maßnahme ist erfolgt" refs,
    ordered loss.undertaken d.event "Die Maßnahme lag beim oder vor dem Rücktritt vor" refs,
    premise "Die konkrete Maßnahme wurde in Erwartung dieser Ehe getroffen" loss.undertakenInExpectationOfThisMarriage refs,
    premise "Aus dieser Maßnahme entstand gerade der bezeichnete Schaden" loss.thisDamageCausedByUndertaking refs,
    match loss.kind with
    | .expenditure | .commitment => .top
    | .otherEconomicMeasure => .check "Die sonstige vermögens- oder erwerbsbezogene Maßnahme betrifft den Verlobten selbst"
        (loss.beneficiary.person == side)
    | .other => .bottom
    | .unknown => gap "Rechtsart der schädigenden Maßnahme" refs
    | .disputed => premise "Rechtsart der schädigenden Maßnahme ist streitig" .disputed refs,
    premise "Der nach den Umständen angemessene Teil der Maßnahme ist im konkreten Schaden beziffert" loss.reasonablePartLegallyValued refs,
    .check "Der angemessene Teil ist positiv, in derselben Einheit und höchstens so hoch wie der konkrete Schaden"
      (!loss.totalDamage.currencyUnit.isEmpty && loss.totalDamage.currencyUnit == loss.reasonableDamage.currencyUnit &&
        0 < loss.reasonableDamage.units && loss.reasonableDamage.units ≤ loss.totalDamage.units)]

def withdrawalCompensation (f : Facts) (d : Dissolution) (why : ReasonReview) (loss : Loss) : Branch String :=
  let refs := [loss.source,reasonableSource,importantReasonSource]
  let guard := Guard.all [d.qualified f refs,.deny (why.qualifies d refs),
    match d.withdrawer.bind f.key.other with
    | some beneficiary => loss.qualifies f d beneficiary refs
    | none => if d.kind == .unknown || d.kind == .disputed then gap "Person des rechtlich zurückgetretenen Verlobten" refs else .bottom]
  emit "1298-reimburse-the-reasonable-part-of-the-protected-reliance-loss" loss.id
    s!"Der zurückgetretene Verlobte schuldet Ersatz des angemessenen Schadens von {loss.reasonableDamage.units} {loss.reasonableDamage.currencyUnit}."
    refs guard (tick d.event)

def importantReasonRule (f : Facts) (d : Dissolution) (why : ReasonReview) : Branch String :=
  let refs := [importantReasonSource]
  let withdrawal := d.hasKind (fun | .withdrawal _ => true | _ => false)
    "Verlöbnis wurde durch Rücktritt beendet" refs
  emit "1298-important-reason-excludes-withdrawal-liability" d.id
    "Ein wichtiger Grund schließt die Ersatzpflicht des zurückgetretenen Verlobten nach § 1298 aus."
    refs (.all [d.qualified f refs,withdrawal,why.qualifies d refs]) (tick d.event)

structure CulpableCause where
  key : Key
  dissolution : String
  actor : String
  act : Observation
  conduct : String
  personallyAtFault : Evidence := .unknown
  causedPreciselyThisWithdrawal : Evidence := .unknown
  thisConductIsTheImportantReasonForWithdrawal : Evidence := .unknown
  deriving Repr

def inducedWithdrawalCompensation (f : Facts) (d : Dissolution) (cause : CulpableCause) (loss : Loss) : Branch String :=
  let refs := [culpableCauseSource, loss.source, reasonableSource]
  let guard := Guard.all [d.qualified f refs,
    matched (cause.key == f.key && cause.dissolution == d.id) "Verschulden betrifft dasselbe Verlöbnis und denselben Rücktritt" refs,
    .check "Konkretes Verhalten ist bezeichnet" !cause.conduct.isEmpty,
    cause.act.seen f.asOf "Veranlassendes Verhalten ist tatsächlich erfolgt" refs,
    ordered cause.act d.event "Veranlassendes Verhalten liegt spätestens beim Rücktritt vor" refs,
    premise "Der andere Verlobte hat schuldhaft gehandelt" cause.personallyAtFault refs,
    premise "Gerade sein Verschulden hat den Rücktritt veranlasst" cause.causedPreciselyThisWithdrawal refs,
    premise "Das schuldhafte Verhalten bildet den wichtigen Grund für genau diesen Rücktritt" cause.thisConductIsTheImportantReasonForWithdrawal refs,
    match d.withdrawer with
    | some beneficiary => .all [
      .check "Veranlasser ist der andere Verlobte gegenüber dem Zurückgetretenen" (f.key.other beneficiary == some cause.actor),
      loss.qualifies f d beneficiary refs]
    | none => if d.kind == .unknown || d.kind == .disputed then gap "Person des zurückgetretenen Verlobten" refs else .bottom]
  emit "1299-culpable-fiance-reimburses-the-reasonable-part-of-the-induced-withdrawal-loss" loss.id
    s!"Der andere Verlobte schuldet wegen seines Verschuldens den angemessenen Schadensersatz von {loss.reasonableDamage.units} {loss.reasonableDamage.currencyUnit}."
    refs guard (tick d.event)

inductive GiftKind where
  | gift | tokenOfEngagement | other | unknown | disputed
  deriving Repr

structure GiftTransfer where
  key : Key
  id : String
  object : String
  donor : String
  donee : String
  transfer : Observation
  kind : GiftKind
  exactGiftOrTokenForThisRelationship : Evidence := .unknown
  deriving Repr

inductive ReturnReading where
  | excludes | permits | doubtAfterReview | unknown | disputed
  deriving Repr

structure GiftReturn where
  engagement : Facts
  dissolution : Dissolution
  gift : GiftTransfer
  marriageDidNotOccur : Evidence := .unknown
  dispositionOnReturn : ReturnReading := .unknown
  exactEntitlementUnderEnrichmentRules : Evidence := .unknown
  deriving Repr

def GiftReturn.base (g : GiftReturn) : Guard :=
  let f := g.engagement
  let t := g.gift
  let refs := [giftsSource]
  .all [g.dissolution.qualified f refs,
    matched (t.key == f.key) "Zuwendung und Auflösung betreffen genau dieses Verlöbnis" refs,
    .check "Gegenstand, Zuwendung und die beiden Verlobten in den Rollen Geber und Empfänger sind bezeichnet"
      (!t.object.isEmpty && !t.id.isEmpty && f.key.other t.donor == some t.donee),
    t.transfer.seen f.asOf "Die konkret bezeichnete Sache oder Leistung ist zugewendet" refs,
    ordered f.formed t.transfer "Zuwendung wurde im bezeichneten Verlöbnis bewirkt" refs,
    ordered t.transfer g.dissolution.event "Die Zuwendung gehört zum Zeitraum bis zur Auflösung" refs,
    .check "Auflösung erfolgte ohne Eingehung dieser Ehe" (g.dissolution.kind != .marriage),
    premise "Die bezeichnete Eheschließung ist endgültig unterblieben" g.marriageDidNotOccur refs,
    premise "Die konkrete Zuwendung ist dem geltend gemachten Geschenk oder Verlöbniszeichen rechtlich zugeordnet"
      t.exactGiftOrTokenForThisRelationship refs,
    match t.kind with
    | .gift | .tokenOfEngagement => .top
    | .other => .bottom
    | .unknown => gap "Rechtsart der Zuwendung beim Verlöbnis" refs
    | .disputed => premise "Rechtsart der Zuwendung ist streitig" .disputed refs]

def GiftReturn.presumedExclusion (g : GiftReturn) : Guard :=
  let refs := [deathSource]
  .all [g.base,g.dissolution.hasKind (fun | .death _ => true | _ => false)
    "Verlöbnis wurde durch den Tod eines Verlobten aufgelöst" refs,
    match g.dispositionOnReturn with
    | .doubtAfterReview => .top
    | .unknown => gap "Ein geprüfter Auslegungszweifel über Rückforderung beim Tod bleibt" refs
    | .disputed => premise "Regelung für diesen Todesfall ist streitig" .disputed refs
    | .permits | .excludes => .bottom]

def GiftReturn.right (g : GiftReturn) : Guard := .all [g.base,.deny g.presumedExclusion,
  match g.dispositionOnReturn with
  | .excludes => .bottom
  | .permits | .doubtAfterReview => .top
  | .unknown => gap "Verbleibender Einfluss einer möglichen Rückforderungsklausel ist geklärt" [giftsSource,deathSource]
  | .disputed => premise "Auslegung der Rückforderung ist streitig" .disputed [giftsSource,deathSource],
  premise "Herausgabeanspruch besteht für diese Zuwendung und die bezeichneten Berechtigten nach den einschlägigen Bereicherungsvorschriften"
    g.exactEntitlementUnderEnrichmentRules [giftsSource]]

def GiftReturn.rules (g : GiftReturn) : List (Branch String) :=
  [emit "1301-recovery-of-a-gift-or-token-under-enrichment-rules" g.gift.object
    "Die Herausgabe der konkreten Zuwendung kann nach den Vorschriften über die ungerechtfertigte Bereicherung verlangt werden."
    [giftsSource] g.right (tick g.dissolution.event),
   emit "1301-no-recovery-presumed-after-death" g.gift.object
    "Bei der Auflösung durch Tod ist im geprüften Zweifelsfall die Rückforderung ausgeschlossen."
    [deathSource] g.presumedExclusion (tick g.dissolution.event)]

inductive ClaimBasis where
  | byWithdrawal (f : Facts) (d : Dissolution) (r : ReasonReview) (loss : Loss)
  | byCulpableCause (f : Facts) (d : Dissolution) (r : CulpableCause) (loss : Loss)
  | byGiftReturn (g : GiftReturn)

def ClaimBasis.endOfEngagement : ClaimBasis → Dissolution
  | .byWithdrawal _ d .. | .byCulpableCause _ d .. => d
  | .byGiftReturn g => g.dissolution

def ClaimBasis.claim : ClaimBasis → Guard
  | .byWithdrawal f d r a => (withdrawalCompensation f d r a).guard
  | .byCulpableCause f d r a => (inducedWithdrawalCompensation f d r a).guard
  | .byGiftReturn g => g.right

def limitationStartRule (claim : ClaimBasis) : Branch String :=
  let event := claim.endOfEngagement
  emit "1302-limitation-of-this-engagement-claim-starts-on-dissolution" event.id
    "Die Verjährung des konkret festgestellten Anspruchs beginnt mit der Auflösung des Verlöbnisses."
    [limitationSource] claim.claim (tick event.event)

def firstCalendarPeriodEnd (claim : ClaimBasis) (regularDurationApplies : Evidence) : Limitation.Finding Limitation.Date :=
  if !claim.claim.established || regularDurationApplies != .yes then .unknown
  else match claim.endOfEngagement.event with
  | .occurred time => Limitation.calendarEnd (.known (.event time.day)) 3
  | _ => .unknown

def regularCalendarEndRule (claim : ClaimBasis) (regularDurationApplies : Evidence) : Branch String :=
  let refs := [limitationSource,Limitation.regularSource,Deadlines.eventSource,Deadlines.monthsSource]
  let day := (firstCalendarPeriodEnd claim regularDurationApplies).value?
  let outcome := day.elim "Der gesetzliche kalendarische Fristablauf ist offen." (fun date =>
    "Der rechnerische letzte Tag der dreijährigen Ausgangsfrist ist der " ++ Deadlines.dateText date ++ ".")
  emit "1302-three-year-calendar-period-runs-from-the-dissolution-day" claim.endOfEngagement.id outcome refs
    (.all [claim.claim,
      premise "Die Regelverjährungsfrist gilt für den konkret bezeichneten Anspruch" regularDurationApplies refs,
      if day.isSome then .top else gap "Auflösungsdatum und gesetzliche Ausgangsfrist sind berechnet" refs])
    (tick claim.endOfEngagement.event)

namespace Examples

private def atDay (year : Std.Time.Year.Offset) (month : Std.Time.Month.Ordinal) (day : Std.Time.Day.Ordinal) : Moment :=
  ⟨Std.Time.PlainDate.ofYearMonthDayClip year month day,0⟩
private def atDate (month : Std.Time.Month.Ordinal) (day : Std.Time.Day.Ordinal) : Observation :=
  .occurred (atDay 2031 month day)

private def engagement : Facts := ⟨⟨"Verlöbnis R6","Rita","Mila"⟩,atDay 2031 12 31,atDate 2 1,.yes,.yes⟩
private def penalty : Penalty := ⟨engagement.key,"Strafabrede B1","Rita","Mila",atDate 2 1,.yes⟩
private def ending : Dissolution := ⟨engagement.key,"Rücktritt R8",.withdrawal "Rita",atDate 6 11,.yes⟩
private def why (important : Evidence := .no) : ReasonReview := ⟨engagement.key,ending.id,important⟩
private def fiance (who : String) : Beneficiary := ⟨who,who,.fiance⟩
private def parent : Beneficiary := ⟨"Hedi","Mila",.parent .yes⟩
private def substituteParent : Beneficiary := ⟨"Tomas","Mila",.substituteParent .yes⟩

private def loss (b : Beneficiary) (kind : RelianceKind := .expenditure) : Loss :=
  ⟨engagement.key,ending.id,"Hochzeitsaufwand A2",b,atDate 3 5,kind,⟨92000,"Cent"⟩,⟨61000,"Cent"⟩,.yes,.yes,.yes⟩

private def cause : CulpableCause :=
  ⟨engagement.key,ending.id,"Mila",atDate 6 10,"Festgestelltes schuldhaftes Verhalten",.yes,.yes,.yes⟩

private def transfer : GiftTransfer :=
  ⟨engagement.key,"Ringübergabe R6","Ring R6","Mila","Rita",atDate 2 1,.tokenOfEngagement,.yes⟩

private def giftReturn (endKind : EndKind := .mutualDissolution) (reading : ReturnReading := .doubtAfterReview) : GiftReturn :=
  ⟨engagement,{ending with kind := endKind},transfer,.yes,reading,.yes⟩

set_option maxHeartbeats 8500000
set_option maxRecDepth 14000

theorem engagement_cannot_compel_marriage_and_only_the_associated_penalty_is_void :
    (marriageRule engagement).supported = true ∧
    (penaltyRule engagement penalty).supported = true ∧
    (penaltyRule {engagement with bindingEngagementEstablished := .no} {penalty with beneficiary := "Dritte Ari"}).supported = true ∧
    (penaltyRule engagement {penalty with penaltyForFailureOfThisMarriage := .no}).guard.established false = true := by decide

theorem the_compensable_portion_and_the_protected_people_depend_on_the_reliance_measure :
    (withdrawalCompensation engagement ending (why .no) (loss parent)).supported = true ∧
    (withdrawalCompensation engagement ending (why .no) (loss substituteParent .commitment)).supported = true ∧
    (withdrawalCompensation engagement ending (why .no) (loss parent .otherEconomicMeasure)).guard.established false = true ∧
    (withdrawalCompensation engagement ending (why .no) (loss (fiance "Mila") .otherEconomicMeasure)).supported = true ∧
    (withdrawalCompensation engagement ending (why .no) {loss parent with reasonableDamage.units := 100000}).guard.established false = true ∧
    (withdrawalCompensation engagement ending (why .yes) (loss parent)).guard.established false = true ∧
    (importantReasonRule engagement ending (why .yes)).supported = true := by decide

theorem culpable_causation_gives_the_withdrawing_fiance_the_other_liability_route :
    let loss := loss (fiance "Rita") .otherEconomicMeasure
    (inducedWithdrawalCompensation engagement ending cause loss).supported = true ∧
    (inducedWithdrawalCompensation engagement ending {cause with personallyAtFault := .no} loss).guard.established false = true ∧
    (inducedWithdrawalCompensation engagement ending {cause with actor := "Rita"} loss).guard.established false = true ∧
    (inducedWithdrawalCompensation engagement ending {cause with thisConductIsTheImportantReasonForWithdrawal := .no} loss).guard.established false = true := by decide

theorem gift_recovery_distinguishes_definite_nonmarriage_and_the_presumption_on_death :
    (giftReturn .mutualDissolution).right.established = true ∧
    (giftReturn (.death "Rita")).presumedExclusion.established = true ∧
    (giftReturn (.death "Rita")).right.established false = true ∧
    (giftReturn (.death "Rita") .permits).right.established = true ∧
    (giftReturn .marriage).right.established false = true := by decide

private def openBy (g : Guard) : Bool := !g.established && !g.established false

theorem unresolved_dissolution_kind_does_not_refute_the_contingent_exceptions :
    let reason (kind : EndKind) := (importantReasonRule engagement {ending with kind} (why .yes)).guard
    let exclusion (kind : EndKind) := (giftReturn kind).presumedExclusion
    openBy (reason .unknown) = true ∧
    openBy (reason .disputed) = true ∧
    (reason (.withdrawal "Rita")).established = true ∧
    (reason .mutualDissolution).established false = true ∧
    openBy (exclusion .unknown) = true ∧
    openBy (exclusion .disputed) = true ∧
    (exclusion (.death "Rita")).established = true ∧
    (exclusion .mutualDissolution).established false = true ∧
    (giftReturn .unknown .permits).presumedExclusion.established false = true ∧
    (giftReturn (.death "Rita") .excludes).presumedExclusion.established false = true := by decide

theorem limitation_begins_at_dissolution_and_regular_period_is_not_a_year_end_period :
    let basis : ClaimBasis := .byGiftReturn (giftReturn .mutualDissolution)
    let barred : ClaimBasis := .byGiftReturn (giftReturn (.death "Rita"))
    (limitationStartRule basis).eventAt.isSome = true ∧
    (limitationStartRule barred).guard.established false = true ∧
    firstCalendarPeriodEnd basis .yes = .known (atDay 2034 6 11).day ∧
    firstCalendarPeriodEnd basis .unknown = .unknown := by decide

private def demo (id description : String) (rows : List (Branch String)) : PackageCase :=
  ⟨"EN-" ++ id,description,rows,engagement.asOf.tick?,[],[]⟩

def cases : List PackageCase := [
  demo "MARRIAGE-AND-PENALTY" "Das wirksame Verlöbnis und das Strafversprechen für die unterbleibende Heirat sind belegt."
    [marriageRule engagement,penaltyRule engagement penalty],
  demo "PENALTY-PROMISED-TO-THIRD-PARTY" "Das Strafversprechen für die unterbleibende Heirat ist einer dritten Person erteilt."
    [penaltyRule engagement {penalty with beneficiary := "Dritte Ari"}],
  demo "PARENT-RELIANCE-EXPENDITURE" "Ein Elternteil von Mila hat in Erwartung der Ehe angemessene Aufwendungen getätigt. Rita tritt ohne wichtigen Grund zurück."
    [withdrawalCompensation engagement ending (why .no) (loss parent)],
  demo "THIRD-GUARDIAN-RELIANCE-COMMITMENT" "Ein Dritter handelt anstelle der Eltern und geht im Vertrauen auf die Hochzeit eine Verbindlichkeit ein."
    [withdrawalCompensation engagement ending (why .no) (loss substituteParent .commitment)],
  demo "OTHER-ECONOMIC-MEASURE-ONLY-FOR-FIANCE" "Die sonstige vermögensbezogene Maßnahme wird einmal von der Verlobten selbst und einmal von einem Elternteil getroffen."
    [withdrawalCompensation engagement ending (why .no) (loss (fiance "Mila") .otherEconomicMeasure),
     withdrawalCompensation engagement ending (why .no) (loss parent .otherEconomicMeasure)],
  demo "IMPORTANT-REASON" "Der Rücktritt ist durch einen wichtigen Grund gerechtfertigt."
    [importantReasonRule engagement ending (why .yes),withdrawalCompensation engagement ending (why .yes) (loss parent)],
  demo "DISSOLUTION-TYPE-OPEN" "Die Auflösung steht fest. Ob sie durch einen Rücktritt oder Tod eingetreten ist, bleibt offen. Der wichtige Grund und der Auslegungszweifel werden für den jeweiligen möglichen Auflösungsweg geprüft."
    (importantReasonRule engagement {ending with kind := .unknown} (why .yes) :: (giftReturn .unknown).rules),
  demo "CULPABLY-INDUCED-WITHDRAWAL" "Mila veranlasst durch ein Verschulden, das den wichtigen Grund bildet, Ritas Rücktritt. Rita hatte sich im Vertrauen auf die Ehe wirtschaftlich festgelegt."
    [inducedWithdrawalCompensation engagement ending cause (loss (fiance "Rita") .otherEconomicMeasure)],
  demo "DISSOLUTION-AND-GIFT-RETURN" "Das Verlöbnis wird ohne Eheschließung aufgelöst. Der Rückgabeanspruch für das Verlöbniszeichen und sein gesetzlicher Verjährungsbeginn werden geprüft."
    ((giftReturn .mutualDissolution).rules ++ [limitationStartRule (.byGiftReturn (giftReturn .mutualDissolution)),
      regularCalendarEndRule (.byGiftReturn (giftReturn .mutualDissolution)) .yes]),
  demo "DEATH-PRESUMPTION" "Rita stirbt vor der Eheschließung. Nach Prüfung der Anordnung verbleibt ein Zweifel über die Rückforderung des Verlöbniszeichens."
    (giftReturn (.death "Rita")).rules,
  demo "EXPRESS-RETURN-ARRANGEMENT-ON-DEATH" "Beim Tod vor der Eheschließung ist die gegenteilige Rückgaberegelung rechtlich festgestellt."
    (giftReturn (.death "Rita") .permits).rules,
  demo "WITHDRAWAL-COMPENSATION-LIMITATION" "Der ersatzfähige Vertrauensschaden ist festgestellt. Der Verjährungsbeginn wird an die Auflösung durch Rücktritt geknüpft."
    [limitationStartRule (.byWithdrawal engagement ending (why .no) (loss parent))]
]

end Examples

def package : Package :=
  ⟨"engagement","Verlöbnis, Rücktritt, Geschenke und Verjährung (§§ 1297–1299 und 1301–1302 BGB)",Examples.cases⟩

end GermanLegalLean.BGB.Engagement
