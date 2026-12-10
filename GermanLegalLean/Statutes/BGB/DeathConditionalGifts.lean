import GermanLegalLean.Statutes.BGB.GiftAgreementAndForm
import GermanLegalLean.Statutes.BGB.PerformanceBreach

namespace GermanLegalLean.BGB.DeathConditionalGifts

open AvoidanceGrounds (Moment Observation)
open GiftAgreementAndForm (GiftRef GiftPromise ActualGiftPerformance PromiseForm)
open PerformanceBreach (Occurrence)

abbrev promiseSource := "bgb.2301.1.1.survival-conditioned-gift-promise-follows-law-of-dispositions-on-death"
abbrev debtSource := "bgb.2301.1.2.survival-conditioned-gratuitous-independent-promise-or-acknowledgment"
abbrev performanceSource := "bgb.2301.2.1.performance-by-the-donor-switches-to-inter-vivos-gift-law"

private def fact (source label : String) (e : Evidence) : Guard := .fact label e [source]
private def gap (source label : String) : Guard := fact source label .unknown
private def disputed (g : Guard) : Bool := g.gaps.any (·.evidence == .disputed)
private def tick (o : Observation) : Option Tick := o.when?.bind Moment.tick?
private def emit (id subject outcome source : String) (guard : Guard) (t : Option Tick := none) : Branch String :=
  ⟨id,[source],subject,outcome,guard,if guard.established then t else none⟩

structure GiftIdentity where
  ref : GiftRef
  declaration : String
  promiseEvent : String
  deriving BEq, Repr

structure SurvivalCondition where
  gift : GiftIdentity
  survivalOf : String
  beyondDeathOf : String
  thisSurvivalIsALegalConditionForTheGratuitousPromise : Evidence := .unknown
  deriving Repr

structure ConditionalGift where
  promise : GiftPromise
  review : GiftAgreementAndForm.Review
  declared : Occurrence
  condition : SurvivalCondition
  deriving Repr

def ConditionalGift.id (p : ConditionalGift) : GiftIdentity :=
  ⟨p.promise.ref,p.promise.declaration,p.declared.name⟩

def ConditionalGift.subject (p : ConditionalGift) : String :=
  p.promise.ref.transaction ++ " · " ++ p.promise.declaration ++ " · " ++ p.promise.ref.subject

def ConditionalGift.source (p : ConditionalGift) : String :=
  match p.promise.kind with
  | .giftPromise => promiseSource
  | .independentDebtPromise | .debtAcknowledgment => debtSource

def ConditionalGift.observed (p : ConditionalGift) (e : Occurrence) (source description : String) : Guard :=
  match p.review.asOf.tick? with
  | some t => .all [.check "Ereignis hat eine eigene identifizierbare Referenz" !e.name.isEmpty,
      e.observed t description [source]]
  | none => gap source "Der Bewertungszeitpunkt ist mit der Ereignisakte auf der unterstützten Zeitachse vergleichbar"

def ConditionalGift.qualified (p : ConditionalGift) : Guard :=
  let source := p.source
  .all [p.promise.scope p.review,
    p.observed p.declared source "Die einschlägige schenkweise Erklärung wurde abgegeben",
    .check "Die bezeichnete Erklärung ist dem konkreten Schenkungsversprechen und Vertragsschluss zugeordnet"
      (tick p.promise.concluded == some p.declared.atTime),
    .check "Bedingung ist dem genauen Versprechen von Todes wegen, Beschenkten und Schenker zugeordnet"
      (p.condition.gift == p.id && p.condition.survivalOf == p.promise.ref.donee &&
        p.condition.beyondDeathOf == p.promise.ref.donor),
    fact source "Die Schenkung steht unter der rechtlichen Bedingung des Überlebens. Die Angabe eines bloßen Fälligkeitstags genügt hierfür nicht."
      p.condition.thisSurvivalIsALegalConditionForTheGratuitousPromise]

inductive Attribution where
  | providedByDonorDuringLife (donor : String) (aliveWhenThisSubjectWasConveyed : Evidence)
      (transferIsLegallyTheDonorsOwnPerformance : Evidence)
  | laterCompletion (donor : String) (death : Occurrence) (donorsOwnActs : Occurrence)
      (alreadyLegallySufficientForCompletionOfThisGift : Evidence)
  | unknown | disputed
  deriving Repr

structure CompletedGift where
  gift : GiftIdentity
  assetTransferred : String
  atConveyance : Occurrence
  actual : ActualGiftPerformance
  attribution : Attribution
  deriving Repr

private def strictlyAfter (source label : String) (after before : Tick) : Guard :=
  if after == before then gap source (label ++ " Die Reihenfolge innerhalb derselben Zeitmarke bleibt offen.")
  else .check label (before < after)

def Attribution.forThisGift (a : Attribution) (g : ConditionalGift) (transfer : Occurrence) : Guard :=
  match a with
  | .providedByDonorDuringLife donor alive attributable => .all [
      .check "Die Leistung wird dem konkreten Schenker zugerechnet" (donor == g.promise.ref.donor),
      fact performanceSource "Der Schenker lebte bei der sachlich und zeitlich bezeichneten Leistung" alive,
      fact performanceSource "Die konkrete Übertragung ist eine rechtlich zurechenbare Leistung dieses Schenkers" attributable]
  | .laterCompletion donor death acts sufficient => .all [
      .check "Todesfall und eigene Abschlusshandlungen betreffen den konkreten Schenker" (donor == g.promise.ref.donor),
      g.observed death performanceSource "Belegter Tod des Schenkers",
      g.observed acts performanceSource "Die konkrete eigene Vollzugshandlung des Schenkers ist belegt",
      if death.name == g.declared.name || death.name == acts.name || death.name == transfer.name ||
          (acts.name == g.declared.name && acts.atTime != g.declared.atTime) ||
          (acts.name == transfer.name && acts.atTime != transfer.atTime) then
        fact performanceSource "Todesbescheinigung und Vollzugsakte verwenden dieselbe Kennung für verschiedene tatsächliche Vorgänge" .disputed
      else if death.atTime < g.declared.atTime && death.established == .yes && g.declared.established == .yes then
        fact performanceSource "Die konkret belegte Erklärung des Schenkers ist später als dessen ebenfalls belegter Tod" .disputed
      else .all [strictlyAfter performanceSource "Der belegte Tod des Schenkers liegt nach Abgabe der schenkweisen Erklärung."
          death.atTime g.declared.atTime,
        strictlyAfter performanceSource "Die eigenen Vollzugshandlungen des Schenkers liegen vor dessen Tod."
          death.atTime acts.atTime,
        strictlyAfter performanceSource "Die zeitlich spätere Übertragung des Gegenstands liegt nach dem Tod des Schenkers."
          transfer.atTime death.atTime],
      fact performanceSource "Die persönlich oder rechtlich zurechenbar vorgenommenen Vorkehrungen des Schenkers erfüllen im konkreten Fall die Anforderungen an einen ihm zuzurechnenden Vollzug"
        sufficient]
  | .unknown => gap performanceSource "Der Vollzug ist dieser Person, zeitlich und rechtlich, zurechenbar"
  | .disputed => fact performanceSource "Die Zurechnung der späteren Leistung zum bezeichneten Schenker ist streitig" .disputed

def CompletedGift.sufficient (c : CompletedGift) (g : ConditionalGift) : Guard :=
  .all [
    .check "Vollzugsbeleg gehört zu genau der bedingten Erklärung und erfasst den konkret zugewendeten Gegenstand"
      (c.gift == g.id && c.assetTransferred == g.promise.ref.subject),
    g.observed c.atConveyance performanceSource "Die tatsächliche Leistung des Gegenstands ist belegt",
    if c.atConveyance.name == g.declared.name && c.atConveyance.atTime != g.declared.atTime &&
        c.atConveyance.established == .yes && g.declared.established == .yes then
      fact performanceSource "Abgabe und Vollzug teilen eine Ereigniskennung mit widersprechenden Zeitangaben" .disputed
    else .check "Der tatsächliche Leistungsbeleg hat genau den Zeitpunkt der ausgeführten Leistung"
      (tick c.actual.effected == some c.atConveyance.atTime),
    c.attribution.forThisGift g c.atConveyance,
    c.actual.completes g.promise g.review]

structure CompleteAbsence where
  gift : GiftIdentity
  coveredThrough : Tick
  exactInventoryExcludesCompletedPerformanceByThisDonor : Evidence := .unknown
  deriving Repr

def CompleteAbsence.establishedFor (n : CompleteAbsence) (g : ConditionalGift) : Guard :=
  if n.gift == g.id && g.review.asOf.tick? == some n.coveredThrough then
    fact performanceSource "Bis zum Bewertungszeitpunkt ist durch vollständige rechtlich geprüfte Vorgänge ausgeschlossen, dass der Schenker den zugewendeten Gegenstand vollständig geleistet hat"
      n.exactInventoryExcludesCompletedPerformanceByThisDonor
  else gap performanceSource "Der Negativbefund zum Vollzug deckt genau diese Erklärung bis zum Bewertungszeitpunkt ab"

structure DonorDeath where
  gift : GiftIdentity
  donor : String
  death : Occurrence
  deriving Repr

def DonorDeath.sameGift (d : DonorDeath) (g : ConditionalGift) : Bool :=
  d.gift == g.id && d.donor == g.promise.ref.donor

def DonorDeath.consistentWithPromise (d : DonorDeath) (g : ConditionalGift) : Guard :=
  if !d.sameGift g || !(g.observed d.death g.source "Zugeordneter Tod des Schenkers").established ||
      g.declared.established != .yes then .top
  else if d.death.name == g.declared.name || d.death.atTime < g.declared.atTime then
    fact g.source "Der bestätigte Tod widerspricht der Kennung oder der Chronologie der belegten schenkweisen Erklärung" .disputed
  else strictlyAfter g.source "Der zugeordnete Tod des Schenkers ist nach seiner schenkweisen Erklärung belegt."
    d.death.atTime g.declared.atTime

def DonorDeath.consistentWith (d : DonorDeath) (c : CompletedGift) (g : ConditionalGift) : Guard :=
  if !d.sameGift g || !(g.observed d.death performanceSource "Zugeordneter Tod des Schenkers").established then .top
  else if d.death.name == c.atConveyance.name || d.death.name == g.declared.name || d.death.atTime < g.declared.atTime then
    fact performanceSource "Todesnachweis, Erklärung und tatsächliche Leistung widersprechen bei Identität oder Zeitpunkt" .disputed
  else match c.attribution with
  | .providedByDonorDuringLife _ alive _ =>
    if alive == .yes && d.death.atTime < c.atConveyance.atTime then
      fact performanceSource "Der bestätigte Tod lag vor der ausdrücklich als zu Lebzeiten bewerteten Leistung" .disputed
    else if d.death.atTime == c.atConveyance.atTime then
      gap performanceSource "Reihenfolge von Leistung und Tod innerhalb derselben Zeitmarke ist bestimmt"
    else .top
  | .laterCompletion _ death _ _ =>
    if (g.observed death performanceSource "Todesnachweis der späteren Leistung").established &&
        (death.name != d.death.name || death.atTime != d.death.atTime) then
      if death.atTime != d.death.atTime then fact performanceSource "Zwei bestätigte Nachweise datieren denselben Tod verschieden" .disputed
      else gap performanceSource "Die beiden Todesnachweise sind demselben konkret belegten Ereignis zugeordnet"
    else .top
  | .unknown | .disputed => .top

structure CompletionFile where
  delivery : Option CompletedGift := none
  noDelivery : Option CompleteAbsence := none
  additionalDeathReports : List DonorDeath := []
  deriving Repr

def CompletionFile.consistentPromise (f : CompletionFile) (g : ConditionalGift) : Guard :=
  .all (f.additionalDeathReports.map (·.consistentWithPromise g))

def CompletionFile.completed (f : CompletionFile) (g : ConditionalGift) : Guard :=
  let positive := f.delivery.elim (gap performanceSource "Beleg eines konkreten vollständigen Vollzugs fehlt")
    (fun c => .all (c.sufficient g :: f.additionalDeathReports.map (·.consistentWith c g)))
  let negative := f.noDelivery.elim (gap performanceSource "Ausschluss vollständigen Vollzugs bis zum Bezugspunkt fehlt") (·.establishedFor g)
  if positive.established && negative.established then
    .all [positive,negative,
      fact performanceSource "Zur vollständigen Leistung der konkret bezeichneten Zuwendung liegen widersprechende Befunde vor" .disputed]
  else if disputed positive || disputed negative then
    fact performanceSource "Ein der konkreten Zuwendung zugeordneter Vollzugsbefund ist streitig" .disputed
  else if negative.established then .deny negative
  else .any [positive,gap performanceSource "Der Vollzug ist mangels vollständigen Befunds zur genau bezeichneten Leistung offen"]

def ConditionalGift.inheritanceRules (g : ConditionalGift) (f : CompletionFile) : Guard :=
  .all [g.qualified,f.consistentPromise g,.deny (f.completed g)]

def ConditionalGift.interVivosRules (g : ConditionalGift) (f : CompletionFile) : Guard :=
  .all [g.qualified,f.consistentPromise g,f.completed g]

private theorem noOppositePositiveSupports (a : Guard) : ¬ (a.Holds true ∧ a.Holds false) := by
  induction a with
  | atom p =>
    simp only [Guard.Holds, Bool.false_eq_true, if_false, if_true]
    rintro ⟨yes,no⟩
    rw [yes] at no
    cases no
  | constant v =>
    simp only [Guard.Holds]
    rintro ⟨yes,no⟩
    rw [yes] at no
    cases no
  | neg a ih =>
    intro h
    exact ih ⟨h.2,h.1⟩
  | conj l r hl hr =>
    intro h
    change (l.Holds true ∧ r.Holds true) ∧ (l.Holds false ∨ r.Holds false) at h
    exact h.2.elim (fun x => hl ⟨h.1.1,x⟩) (fun x => hr ⟨h.1.2,x⟩)
  | disj l r hl hr =>
    intro h
    change (l.Holds true ∨ r.Holds true) ∧ (l.Holds false ∧ r.Holds false) at h
    exact h.1.elim (fun x => hl ⟨x,h.2.1⟩) (fun x => hr ⟨x,h.2.2⟩)

theorem the_mortis_causa_rule_and_the_inter_vivos_rule_cannot_both_apply_to_the_same_evidence
    (g : ConditionalGift) (f : CompletionFile)
    (a : (g.inheritanceRules f).Holds true) (b : (g.interVivosRules f).Holds true) : False := by
  change g.qualified.Holds true ∧ (f.consistentPromise g).Holds true ∧ (f.completed g).Holds false at a
  change g.qualified.Holds true ∧ (f.consistentPromise g).Holds true ∧ (f.completed g).Holds true at b
  exact noOppositePositiveSupports (f.completed g) ⟨b.2.2,a.2.2⟩

structure SurvivalEvidence where
  gift : GiftIdentity
  donor : String
  donee : String
  donorDeath : Occurrence
  doneeDeath : Option Occurrence := none
  legallySurvivesTheConcreteDonor : Evidence := .unknown
  deriving Repr

def SurvivalEvidence.conditionSatisfied (s : SurvivalEvidence) (g : ConditionalGift) : Guard := .all [
  g.qualified,
  .check "Die Todesfälle sind dem Schenker und dem genau bezeichneten Beschenkten dieses Versprechens zugeordnet"
    (s.gift == g.id && s.donor == g.promise.ref.donor && s.donee == g.promise.ref.donee),
  g.observed s.donorDeath g.source "Der Schenker ist nachweislich gestorben",
  if s.donorDeath.name == g.declared.name || s.donorDeath.atTime < g.declared.atTime then
    fact g.source "Todes- und Abgabedaten widersprechen einander" .disputed
  else if s.donorDeath.atTime == g.declared.atTime then gap g.source "Reihenfolge der Abgabe und des Todes innerhalb derselben Zeitmarke"
  else
    match s.doneeDeath with
    | none => fact g.source "Das Überleben dieser Person beim konkret bezeichneten Todesfall" s.legallySurvivesTheConcreteDonor
    | some d =>
      if (g.observed d g.source "Der Tod des Beschenkten ist belegt").established then
        if d.name == s.donorDeath.name || d.name == g.declared.name ||
            (d.atTime < s.donorDeath.atTime && s.legallySurvivesTheConcreteDonor == .yes) ||
            (s.donorDeath.atTime < d.atTime && s.legallySurvivesTheConcreteDonor == .no) ||
            s.legallySurvivesTheConcreteDonor == .disputed then
          fact g.source "Belege zu beiden Todesfällen oder zum Überleben widersprechen einander" .disputed
        else strictlyAfter g.source "Der Beschenkte hat den konkret bezeichneten Schenker überlebt." d.atTime s.donorDeath.atTime
      else if d.established == .disputed && (g.review.asOf.tick?.any (d.atTime ≤ ·)) then
        fact g.source "Der zeitlich zugeordnete Tod des Beschenkten ist streitig" .disputed
      else fact g.source "Andere fachlich bestätigte Nachweise für das Überleben dieser Person beim bezeichneten Todesfall"
        s.legallySurvivesTheConcreteDonor]

structure InterVivosReview where
  gift : GiftIdentity
  deliveryEvent : String
  transfer : GiftAgreementAndForm.Transfer
  agreement : GiftAgreementAndForm.GratuityAgreement
  initialForm : Option PromiseForm := none
  deriving Repr

def InterVivosReview.sameCompletion (v : InterVivosReview) (g : ConditionalGift) (c : CompletedGift) : Guard :=
  .check "Schenkungsbelege sind demselben bedingten Versprechen und dem Vollzug desselben konkreten Gegenstands zugeordnet"
    (v.gift == g.id && v.deliveryEvent == c.atConveyance.name && tick v.transfer.effected == some c.atConveyance.atTime)

def InterVivosReview.giftEstablished (v : InterVivosReview) (g : ConditionalGift) (f : CompletionFile) : Guard :=
  .all [g.interVivosRules f,
    f.delivery.elim (gap performanceSource "Konkreter Leistungsbeleg der lebzeitigen Schenkung fehlt") (v.sameCompletion g),
    v.transfer.giftByAgreement g.review v.agreement]

def InterVivosReview.healed (v : InterVivosReview) (g : ConditionalGift) (f : CompletionFile) : Guard :=
  .all [v.giftEstablished g f,
    match v.initialForm,f.delivery with
    | some form,some completed => g.promise.healed form completed.actual g.review
    | _,_ => gap performanceSource "Der konkrete Formmangel und die vollzogene Leistung sind zugeordnet"]

def ConditionalGift.findings (g : ConditionalGift) (f : CompletionFile) (survivor : Option SurvivalEvidence := none)
    (v : Option InterVivosReview := none) : List (Branch String) :=
  let f := survivor.elim f
    (fun r => {f with additionalDeathReports := ⟨r.gift,r.donor,r.donorDeath⟩ :: f.additionalDeathReports})
  let fromCompletion := f.delivery.map (·.atConveyance.atTime)
  [emit "2301-gratuitous-promise-is-subject-to-the-specific-survival-condition" g.subject
     "Die konkrete schenkweise Erklärung ist rechtlich vom Überleben des bezeichneten Schenkers abhängig."
     g.source (.all [g.qualified,f.consistentPromise g]) (some g.declared.atTime),
   emit "2301-law-for-dispositions-on-death-applies-to-the-unperformed-survival-conditioned-promise" g.subject
     "Für das bezeichnete Versprechen gelten im geprüften Sachverhalt die Vorschriften über Verfügungen von Todes wegen. Erbrechtliche Form und weitere Voraussetzungen bleiben gesondert zu prüfen."
     g.source (g.inheritanceRules f),
   emit "2301-the-survival-condition-is-factually-satisfied" g.subject
     "Der genau bezeichnete Beschenkte hat den Schenker beim belegten Todesfall überlebt."
     g.source (survivor.elim (.all [g.qualified,gap g.source "Belege zur tatsächlichen Erfüllung der konkreten Überlebensbedingung fehlen"])
       (·.conditionSatisfied g)) (survivor.map (·.donorDeath.atTime)),
   emit "2301-qualified-performance-by-the-donor-leads-to-inter-vivos-gift-law" g.subject
     "Für die konkret zugeordnete vollzogene Zuwendung gelten die Vorschriften über Schenkungen unter Lebenden."
     performanceSource (g.interVivosRules f) fromCompletion,
   emit "2301-implemented-inter-vivos-donation-rule-establishes-the-specifically-performed-gift" g.subject
     "Das Schenkungsrecht ergibt für genau die vollzogene Zuwendung eine Bereicherung aus dem Vermögen des Schenkers und eine Einigung über ihre Unentgeltlichkeit."
     performanceSource (v.elim (.all [g.interVivosRules f,gap performanceSource "Geprüfte Tatsachen zu Bereicherung, Vermögensherkunft und Unentgeltlichkeit nach § 516 Absatz 1 fehlen"])
       (·.giftEstablished g f)) fromCompletion,
   emit "2301-implemented-inter-vivos-form-rule-cures-the-original-gift-promise-defect" g.subject
     "Die nachgewiesene Leistung heilt für dieses Versprechen den geprüften Formmangel nach § 518 Absatz 2."
     performanceSource (v.elim (.all [g.interVivosRules f,gap performanceSource "Der genaue Formmangel und seine Heilung sind nach § 518 gesondert zu prüfen"])
       (·.healed g f)) fromCompletion]

namespace Examples

private def day (d : Std.Time.Day.Ordinal) : Moment := ⟨Std.Time.PlainDate.ofYearMonthDayClip 2026 12 d,0⟩
private def stamp (d : Std.Time.Day.Ordinal) : Tick := (day d).tick?.getD 0
private def ref : GiftRef := ⟨"Zuwendung P81","Schriftstellerin Lenz","Bedachter Fink","Bezeichnete Uhrensammlung"⟩
private def promise : GiftPromise :=
  ⟨ref,"Bedingte Erklärung G21","Übereignung der bezeichneten Uhrensammlung",.giftPromise,.occurred (day 2),.yes,.yes⟩
private def declared : Occurrence := ⟨"Vertragserklärung OBS D2",stamp 2,.yes⟩
private def identity : GiftIdentity := ⟨ref,promise.declaration,declared.name⟩
private def gift : ConditionalGift := ⟨promise,⟨ref,day 9,.yes⟩,declared,⟨identity,ref.donee,ref.donor,.yes⟩⟩
private def neverDelivered : CompleteAbsence := ⟨identity,stamp 9,.yes⟩
private def exclusion : CompletionFile := {noDelivery := some neverDelivered}
private def completed : CompletedGift := ⟨identity,ref.subject,⟨"Vollzogene Übereignung B9",stamp 5,.yes⟩,
  ⟨ref,promise.declaration,promise.promisedPerformance,.occurred (day 5),.yes⟩,
  .providedByDonorDuringLife ref.donor .yes .yes⟩
private def executed : CompletionFile := {delivery := some completed}
private def partialOnly : CompletionFile := {delivery := some {completed with actual.completeLegalPerformanceWithinThisPromiseScope := .no}}
private def contradiction : CompletionFile := {delivery := some completed,noDelivery := some neverDelivered}
private def died : Occurrence := ⟨"Tod des Schenkers nachgewiesen",stamp 4,.yes⟩
private def laterAttribution (sufficient : Evidence) : Attribution :=
  .laterCompletion ref.donor died ⟨"Eigene Vorkehrung J88",stamp 3,.yes⟩ sufficient
private def laterCompletion : CompletedGift := {completed with attribution := laterAttribution .yes}
private def afterDeath : CompletionFile := {delivery := some laterCompletion}
private def promiseAfterDeath : ConditionalGift := {
  gift with
  promise.concluded := .occurred (day 6)
  declared.atTime := stamp 6 }
private def transferAfterLatePromise : CompletedGift := {
  laterCompletion with
  atConveyance.atTime := stamp 7
  actual.effected := .occurred (day 7) }
private def deathEvidence : SurvivalEvidence := ⟨identity,ref.donor,ref.donee,died,
  some ⟨"Bedachter ist nach dem Schenker gestorben",stamp 8,.yes⟩,.unknown⟩
private def earlyDeath : DonorDeath := ⟨identity,ref.donor,⟨declared.name,stamp 1,.yes⟩⟩
private def giftProof : InterVivosReview := ⟨identity,completed.atConveyance.name,
  ⟨ref,.occurred (day 5),.yes,.yes,.yes,.no⟩,⟨ref,.occurred (day 2),.yes⟩,
  some ⟨ref,promise.declaration,.occurred (day 2),.yes,{jointNotarialRecording := .no,judicialSettlement := .no}⟩⟩
private def openGuard (g : Guard) : Bool := !g.established && !g.established false

set_option maxRecDepth 20000
set_option maxHeartbeats 42000000

theorem ordinary_and_referenced_promises_require_a_real_survival_condition_before_selecting_death_law :
    (gift.inheritanceRules exclusion).established &&
    ({gift with promise.kind := .independentDebtPromise}.inheritanceRules exclusion).established &&
    ({gift with promise.kind := .debtAcknowledgment}.inheritanceRules exclusion).established &&
    ({gift with promise.kind := .debtAcknowledgment,promise.classEstablished := .no}.inheritanceRules exclusion).established false &&
    ({gift with condition.thisSurvivalIsALegalConditionForTheGratuitousPromise := .no}.inheritanceRules exclusion).established false &&
    ({gift with condition.survivalOf := ref.donor}.inheritanceRules exclusion).established false &&
    openGuard (gift.inheritanceRules {}) &&
    disputed (gift.inheritanceRules {exclusion with additionalDeathReports := [earlyDeath]}) &&
    (gift.inheritanceRules {exclusion with additionalDeathReports := [{earlyDeath with donor := "Andere Person"}]}).established &&
    openGuard (gift.inheritanceRules {noDelivery := some {neverDelivered with coveredThrough := stamp 7}}) := by decide

theorem complete_attributable_performance_selects_real_inter_vivos_rules_and_incomplete_or_conflicting_files_remain_open :
    (gift.interVivosRules executed).established && (gift.inheritanceRules executed).established false &&
    (giftProof.giftEstablished gift executed).established && (giftProof.healed gift executed).established &&
    (gift.interVivosRules afterDeath).established &&
    disputed (promiseAfterDeath.interVivosRules {delivery := some transferAfterLatePromise}) &&
    openGuard (gift.interVivosRules {delivery := some {laterCompletion with attribution := laterAttribution .unknown}}) &&
    openGuard (gift.interVivosRules partialOnly) && openGuard (gift.inheritanceRules partialOnly) &&
    openGuard (gift.interVivosRules {delivery := some {completed with assetTransferred := "Andere Uhrensammlung"}}) &&
    openGuard (gift.interVivosRules contradiction) && disputed (gift.interVivosRules contradiction) &&
    disputed (gift.interVivosRules {executed with additionalDeathReports := [⟨identity,ref.donor,died⟩]}) &&
    openGuard (gift.inheritanceRules contradiction) := by decide

theorem establishment_of_the_survival_condition_is_distinct_from_selection_of_the_legal_regime :
    (deathEvidence.conditionSatisfied gift).established &&
    ({deathEvidence with doneeDeath := some ⟨"Bedachter ist vor dem Schenker gestorben",stamp 3,.yes⟩}.conditionSatisfied gift).established false &&
    openGuard ({deathEvidence with doneeDeath := some ⟨"Unbestimmte Reihenfolge",stamp 4,.yes⟩}.conditionSatisfied gift) &&
    openGuard ({deathEvidence with doneeDeath := none}.conditionSatisfied gift) &&
    (gift.inheritanceRules exclusion).established := by decide

private def row (id description : String) (results : List (Branch String)) : PackageCase :=
  ⟨"DCG-" ++ id,description,results,gift.review.asOf.tick?,[],
    ["Versprechen, Leistungsgegenstand, Überlebensbedingung und tatsächliche Vollzugsereignisse werden einzeln belegt."]⟩

def cases : List PackageCase := [
  row "UNPERFORMED-GIFT-PROMISE" "Das Schenkungsversprechen steht unter der Überlebensbedingung. Eine vollständige Akte schließt den Vollzug aus."
    (gift.findings exclusion (some deathEvidence)),
  row "INDEPENDENT-DEBT-PROMISE" "Ein selbständiges schenkweises Schuldversprechen nach § 780 enthält dieselbe Überlebensbedingung."
    ({gift with promise.kind := .independentDebtPromise}.findings exclusion),
  row "DEBT-ACKNOWLEDGMENT" "Ein schenkweises Schuldanerkenntnis nach § 781 wird unter der konkreten Überlebensbedingung erteilt."
    ({gift with promise.kind := .debtAcknowledgment}.findings exclusion),
  row "NEGATIVE-DEBT-KIND" "Die rechtliche Prüfung ergibt, dass die bezeichnete Erklärung kein Schuldanerkenntnis der in § 781 beschriebenen Art ist."
    ({gift with promise.kind := .debtAcknowledgment,promise.classEstablished := .no}.findings exclusion),
  row "ONLY-PAYMENT-DATE" "Der Tod bestimmt den Zahlungstag. Das Überleben des Beschenkten ist ausdrücklich keine rechtliche Bedingung."
    ({gift with condition.thisSurvivalIsALegalConditionForTheGratuitousPromise := .no}.findings exclusion),
  row "COMPLETED-AND-FORM-CURED" "Der lebende Schenker überträgt den gesamten bezeichneten Gegenstand. Einigung, tatsächliche Bereicherung und ursprünglicher Formmangel sind belegt."
    (gift.findings executed none (some giftProof)),
  row "PARTIAL-ONLY" "Ein bekannter Teilvollzug belegt weder die Leistung des vollständigen Gegenstands noch eine vollständige Negativakte."
    (gift.findings partialOnly),
  row "OPEN-INCOMPLETE-INVENTORY" "Die Negativakte zum Vollzug endet vor dem für diese Bewertung maßgeblichen Zeitpunkt."
    (gift.findings {noDelivery := some {neverDelivered with coveredThrough := stamp 7}}),
  row "CONFLICTING-PERFORMANCE-RECORDS" "Derselben konkreten Zuwendung sind ein bestätigter Vollzug und eine bis zum Bezugspunkt vollständige gegenteilige Akte zugeordnet."
    (gift.findings contradiction),
  row "LEGALLY-ATTRIBUTABLE-LATER-COMPLETION" "Der Schenker hat vor seinem Tod rechtlich ausreichende eigene Vollzugshandlungen für genau die nach seinem Tod übertragene Sammlung veranlasst."
    (gift.findings afterDeath),
  row "UNASSESSED-LATER-COMPLETION" "Die Übertragung liegt nach dem Tod. Ob die Vorkehrungen des Schenkers für die rechtliche Zurechnung genügen, bleibt offen."
    (gift.findings {delivery := some {laterCompletion with attribution := laterAttribution .unknown}}),
  row "CONTRADICTORY-DEATH-REPORT" "Ein belegter früherer Tod widerspricht der als zu Lebzeiten belegten Leistung für genau diesen Schenker."
    (gift.findings executed (some deathEvidence)),
  row "DONOR-ALREADY-DEAD-BEFORE-PROMISING" "Belegter Tod und belegte spätere Erklärung derselben Person widersprechen sich auch bei positiv amtlich belegter späterer Leistung."
    (promiseAfterDeath.findings {delivery := some transferAfterLatePromise}),
  row "DEATH-AND-PROMISE-CONTRADICT-WITHOUT-PERFORMANCE" "Ein früherer gesicherter Tod des Schenkers widerspricht der konkret behaupteten Erklärung. Die Vollzugsakte schließt die Leistung bis zum Bezugspunkt aus."
    (gift.findings {exclusion with additionalDeathReports := [earlyDeath]}),
  row "DONEE-PREDECEASED" "Die Überlebensbedingung ist vereinbart. Der genau bezeichnete Beschenkte ist nachweislich zuerst gestorben."
    (gift.findings exclusion (some {deathEvidence with doneeDeath := some ⟨"Vorheriger Tod",stamp 3,.yes⟩}))]

end Examples

def package : Package := ⟨"death-conditional-gifts",
  "Bedingte Schenkungsversprechen von Todes wegen und Vollzug nach § 2301 BGB",Examples.cases⟩

end GermanLegalLean.BGB.DeathConditionalGifts
