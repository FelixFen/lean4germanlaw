import GermanLegalLean.Statutes.BGB.CompulsoryShareDeprivation

namespace GermanLegalLean.BGB.InheritanceUnworthinessGrounds

open CompulsoryShareBasics (EstateKey estateKey fact gap emit)
open CompulsoryShareDeprivation (strictlyBefore)
open PerformanceBreach (Occurrence)

abbrev deathSource := "bgb.2339.1.1.1.intentional-unlawful-killing-or-attempt"
abbrev incapacitySource := "bgb.2339.1.1.1.intentional-unlawful-incapacitation-until-death"
abbrev preventingSource := "bgb.2339.1.1.2.intentional-unlawful-prevention-of-making-or-revoking-a-disposition"
abbrev influenceSource := "bgb.2339.1.1.3.fraudulent-deception-or-unlawful-threat-causing-a-testamentary-act"
abbrev recordCrimeSource := "bgb.2339.1.1.4.definite-stgb-offence-in-relation-to-the-decedents-disposition"
abbrev actualLossSource := "bgb.2339.2.1.actual-pre-death-loss-of-effect-excludes-unworthiness"
abbrev hypotheticalLossSource := "bgb.2339.2.1.hypothetical-pre-death-loss-after-induced-revocation-excludes-unworthiness"

structure Key where
  estate : EstateKey
  beneficiary : String
  deriving BEq, Repr

structure Matter where
  estate : IntestateSuccession.Context
  affectedPerson : String
  opening : Occurrence
  deriving Repr

def Matter.key (m : Matter) : Key := ⟨estateKey m.estate,m.affectedPerson⟩

def Matter.bound (m : Matter) (source : String) : Guard := .all [m.estate.death,
  .check "Die geprüfte Person und der Erbfall des von ihrem Verhalten betroffenen Erblassers sind identifiziert"
    (!m.affectedPerson.isEmpty && m.affectedPerson != m.estate.decedent && !m.opening.name.isEmpty && m.opening.atTime == m.estate.fallAt),
  m.opening.observed m.estate.asOf "Der konkrete Tod des Erblassers ist bestätigt" [source]]

def Matter.subject (m : Matter) : String := m.estate.estate ++ " · " ++ m.affectedPerson

structure Conduct where
  key : Key
  person : String
  occurrence : Occurrence
  behaviorCommittedByThisPerson : Evidence := .unknown
  deriving Repr

def Conduct.bound (c : Conduct) (m : Matter) (source : String) : Guard := .all [m.bound source,
  .check "Vorgang und konkret handelnde Person gehören genau zum geprüften Erbfall"
    (c.key == m.key && c.person == m.affectedPerson && !c.occurrence.name.isEmpty),
  c.occurrence.observed m.estate.asOf "Die konkret geprüfte Handlung" [source],
  fact source "Dieses konkret benannte Verhalten ist der bezeichneten Person tatsächlich zurechenbar" c.behaviorCommittedByThisPerson]

structure PersonalWrong where
  actedIntentionally : Evidence := .unknown
  actedUnlawfully : Evidence := .unknown
  deriving Repr

def PersonalWrong.qualified (w : PersonalWrong) (source : String) : Guard := .all [
  fact source "Gerade dieser Vorgang war von dem erforderlichen Vorsatz getragen" w.actedIntentionally,
  fact source "Gerade dieser Vorgang war rechtswidrig" w.actedUnlawfully]

structure LifeOffence where
  victim : String
  wrong : PersonalWrong
  reallyKilledThisDecedent : Evidence := .unknown
  legallyAttemptedKillingOfThisDecedent : Evidence := .unknown
  deriving Repr

def LifeOffence.killed (v : LifeOffence) (c : Conduct) (m : Matter) : Guard := .all [c.bound m deathSource,
  .check "Die körperlich betroffene Person ist der konkrete Erblasser" (v.victim == m.estate.decedent),
  v.wrong.qualified deathSource,
  (if c.occurrence.name == m.opening.name && c.occurrence.atTime != m.opening.atTime && c.occurrence.established == .yes &&
      m.opening.established == .yes then fact deathSource "Beim selben Todesereignis widersprechen sich die bestätigten Zeitpunkte" .disputed
   else .check "Das konkret den Tod auslösende Verhalten liegt bei oder vor dem tatsächlichen Tod"
     (c.occurrence.atTime ≤ m.opening.atTime)),
  fact deathSource "Das konkrete Verhalten verursachte den identifizierten Tod des Erblassers" v.reallyKilledThisDecedent]

def LifeOffence.attempted (v : LifeOffence) (c : Conduct) (m : Matter) : Guard := .all [c.bound m deathSource,
  .check "Ziel des Versuchs ist derselbe Erblasser" (v.victim == m.estate.decedent),
  v.wrong.qualified deathSource,
  strictlyBefore c.occurrence m.opening deathSource "Der versuchte Angriff auf das Leben liegt vor dem später bestätigten Tod",
  fact deathSource "Das einschlägig vorsätzliche und rechtswidrige Verhalten erfüllt den rechtlich geprüften Tötungsversuch"
    v.legallyAttemptedKillingOfThisDecedent]

structure ContinuousIncapacity where
  testator : String
  wrong : PersonalWrong
  limit : String
  conditionPersistedFromTheActToThisDeath : Evidence := .unknown
  actorCausedThisVeryCondition : Evidence := .unknown
  unableToMakeDispositionThisWhile : Evidence := .unknown
  unableToRevokeDispositionThisWhile : Evidence := .unknown
  deriving Repr

def ContinuousIncapacity.qualifies (v : ContinuousIncapacity) (c : Conduct) (m : Matter) : Guard := .all [c.bound m incapacitySource,
  .check "Die betroffene Person und der Endpunkt des Zustands gehören zum identifizierten Erbfall"
    (v.testator == m.estate.decedent && v.limit == m.opening.name),
  v.wrong.qualified incapacitySource,
  strictlyBefore c.occurrence m.opening incapacitySource "Herbeiführung eines bis zum Erbfall fortbestehenden Zustands liegt vor dem Tod",
  fact incapacitySource "Die konkret beurteilte Person hat beim Erblasser diesen Zustand verursacht" v.actorCausedThisVeryCondition,
  fact incapacitySource "Genau dieser Zustand dauerte durchgehend bis zum festgestellten Tod an" v.conditionPersistedFromTheActToThisDeath,
  .any [fact incapacitySource "In diesem Zustand war der Erblasser bis zum Tod außerstande, eine Verfügung von Todes wegen zu errichten"
      v.unableToMakeDispositionThisWhile,
    fact incapacitySource "In diesem Zustand war der Erblasser bis zum Tod außerstande, eine Verfügung von Todes wegen aufzuheben"
      v.unableToRevokeDispositionThisWhile]]

inductive Action where
  | make | revoke
  deriving BEq, Repr

def Action.label : Action → String
  | .make => "Errichtung"
  | .revoke => "Aufhebung"

structure DispositionRef where
  estate : EstateKey
  testator : String
  instrument : String
  clause : String
  extent : String
  deriving BEq, Repr

def DispositionRef.bound (w : DispositionRef) (m : Matter) (source : String) : Guard := .all [m.bound source,
  .check "Die bezeichnete Verfügung und ihr Ausschnitt sind derselben Person und demselben Erbfall zugeordnet"
    (w.estate == m.key.estate && w.testator == m.estate.decedent && !w.instrument.isEmpty && !w.clause.isEmpty && !w.extent.isEmpty)]

structure Prevention where
  testator : String
  plannedAct : String
  kind : Action
  wrong : PersonalWrong
  legallyPreventedThatAct : Evidence := .unknown
  deriving Repr

def Prevention.qualifies (p : Prevention) (c : Conduct) (m : Matter) : Guard := .all [c.bound m preventingSource,
  .check "Erblasser und ohne Einwirkung beabsichtigter Errichtungs- oder Aufhebungsakt sind identifiziert"
    (p.testator == m.estate.decedent && !p.plannedAct.isEmpty),
  strictlyBefore c.occurrence m.opening preventingSource "Die Verhinderung des beabsichtigten Akts geschieht zu Lebzeiten",
  p.wrong.qualified preventingSource,
  fact preventingSource s!"Dieses Verhalten verhinderte die konkrete rechtlich bezeichnete {p.kind.label} einer Verfügung von Todes wegen"
    p.legallyPreventedThatAct]

inductive ImproperInfluence where
  | deception (fraudulent : Evidence)
  | threat (unlawful : Evidence)
  | outside | unknown | disputed
  deriving Repr

def ImproperInfluence.qualified : ImproperInfluence → Guard
  | .deception e => fact influenceSource "Die das Verhalten des Erblassers bestimmende Täuschung ist arglistig" e
  | .threat e => fact influenceSource "Die das Verhalten des Erblassers bestimmende Drohung ist widerrechtlich" e
  | .outside => .bottom
  | .unknown => gap influenceSource "Arglistige Täuschung oder widerrechtliche Drohung ist für den konkreten Fall rechtlich eingeordnet"
  | .disputed => fact influenceSource "Das das Verhalten des Erblassers bestimmende Mittel ist streitig" .disputed

structure InducedAct where
  will : DispositionRef
  kind : Action
  happened : Occurrence
  means : ImproperInfluence
  conductCausedThisActualAct : Evidence := .unknown
  deriving Repr

def InducedAct.qualifies (a : InducedAct) (c : Conduct) (m : Matter) : Guard := .all [c.bound m influenceSource,a.will.bound m influenceSource,
  .check "Die konkret bewirkte Errichtung oder Aufhebung bezeichnet einen tatsächlich erfolgten Vorgang" !a.happened.name.isEmpty,
  a.happened.observed m.estate.asOf "Die konkret erzwungene oder erschlichene Handlung des Erblassers" [influenceSource],
  strictlyBefore a.happened m.opening influenceSource "Die Handlung des Erblassers liegt vor dem Erbfall",
  (if c.occurrence.name == a.happened.name && c.occurrence.atTime != a.happened.atTime && c.occurrence.established == .yes && a.happened.established == .yes then
     fact influenceSource "Die Akte verknüpft den auf den Erblasser gerichteten und den bewirkten Vorgang mit derselben Kennung bei zwei Zeitpunkten" .disputed
   else .check "Täuschung oder Drohung wirkt vor oder bei der bestimmenden Handlung" (c.occurrence.atTime ≤ a.happened.atTime)),
  a.means.qualified,
  fact influenceSource s!"Gerade diese unzulässige Einwirkung bestimmte den Erblasser zur konkreten {a.kind.label} der bezeichneten Verfügung"
    a.conductCausedThisActualAct]

inductive RelevantCrime where
  | section267 | section271 | section272Repealed | section273 | section274
  | outside | unknown | disputed
  deriving Repr

def RelevantCrime.active : RelevantCrime → Guard
  | .section267 | .section271 | .section273 | .section274 => .top
  | .outside | .section272Repealed => .bottom
  | .unknown => gap recordCrimeSource "Die strafrechtliche Einordnung nach einer anwendbaren der genau genannten Vorschriften des StGB ist bestimmt"
  | .disputed => fact recordCrimeSource "Die konkret einschlägige strafrechtliche Einordnung ist streitig" .disputed

structure DispositionCrime where
  will : DispositionRef
  offence : RelevantCrime
  legallyEstablishedOffenceByThisPerson : Evidence := .unknown
  offenceInPreciselyThisDispositionContext : Evidence := .unknown
  deriving Repr

def DispositionCrime.qualifies (j : DispositionCrime) (c : Conduct) (m : Matter) : Guard := .all [c.bound m recordCrimeSource,j.will.bound m recordCrimeSource,
  (if c.occurrence.name == m.opening.name && c.occurrence.established == .yes && m.opening.established == .yes then
     fact recordCrimeSource "Die dokumentenbezogene Verfehlung und der Tod werden widersprüchlich unter derselben Ereigniskennung geführt" .disputed
   else .top),
  j.offence.active,
  fact recordCrimeSource "Die Verantwortung für die nach der bezeichneten Strafnorm beurteilte Tat ist für genau diese Person festgestellt"
    j.legallyEstablishedOffenceByThisPerson,
  fact recordCrimeSource "Diese Tat wurde in Ansehung der konkret bezeichneten Verfügung dieses Erblassers begangen"
    j.offenceInPreciselyThisDispositionContext]

inductive ExceptionKind where
  | actualLoss | hypotheticalLoss
  deriving BEq, Repr

def ExceptionKind.source : ExceptionKind → String
  | .actualLoss => actualLossSource
  | .hypotheticalLoss => hypotheticalLossSource

inductive Ground where
  | killing (c : Conduct) (details : LifeOffence)
  | attemptedKilling (c : Conduct) (details : LifeOffence)
  | incapacity (c : Conduct) (details : ContinuousIncapacity)
  | prevented (c : Conduct) (details : Prevention)
  | influenced (c : Conduct) (details : InducedAct)
  | criminalDocumentAct (c : Conduct) (details : DispositionCrime)
  deriving Repr

def Ground.conduct : Ground → Conduct
  | .killing c _ | .attemptedKilling c _ | .incapacity c _ | .prevented c _ | .influenced c _ | .criminalDocumentAct c _ => c

def Ground.source : Ground → String
  | .killing .. | .attemptedKilling .. => deathSource
  | .incapacity .. => incapacitySource
  | .prevented .. => preventingSource
  | .influenced .. => influenceSource
  | .criminalDocumentAct .. => recordCrimeSource

def Ground.material (g : Ground) (m : Matter) : Guard := match g with
  | .killing c v => v.killed c m
  | .attemptedKilling c v => v.attempted c m
  | .incapacity c v => v.qualifies c m
  | .prevented c p => p.qualifies c m
  | .influenced c a => a.qualifies c m
  | .criminalDocumentAct c j => j.qualifies c m

def Ground.affectedDisposition : Ground → Option (DispositionRef × ExceptionKind)
  | .influenced _ a => some (a.will,if a.kind == .make then .actualLoss else .hypotheticalLoss)
  | .criminalDocumentAct _ c => some (c.will,.actualLoss)
  | _ => none

inductive Loss where
  | actual (ceased : Occurrence) (legallyLostEffectForThisDisposition : Evidence)
  | counterfactual (reason : String) (legalTime : Tick) (wouldHaveLostEffectWithoutTheInducedRevocation : Evidence)
  | excludedThroughOpening (examined : Evidence)
  | unknown | disputed
  deriving Repr

structure EffectReview where
  key : Key
  conduct : String
  will : DispositionRef
  mode : ExceptionKind
  opening : String
  consequence : Loss
  deriving Repr

def EffectReview.excludes (r : EffectReview) (g : Ground) (m : Matter) : Guard :=
  match g.affectedDisposition with
  | none => .bottom
  | some (will,mode) =>
    let source := mode.source
    if r.key != m.key || r.conduct != g.conduct.occurrence.name || r.will != will || r.opening != m.opening.name || r.mode != mode then
      gap source "Der Befund betrifft tatsächlich genau den wirksamkeitsrelevanten Sachgrund und Ausschnitt vor diesem Erbfall"
    else match r.consequence with
    | .actual ceased e => if mode != .actualLoss then
        gap source "Bei erzwungener Aufhebung ist der kontrafaktische Wegfall ohne die konkrete Aufhebung geprüft"
      else if ceased.established == .disputed || e == .disputed then
        fact source "Der wirksame Wegfall der konkret bezeichneten Verfügung ist streitig" .disputed
      else if ceased.name.isEmpty || ceased.established != .yes || e != .yes || ceased.atTime > m.estate.asOf then
        gap source "Ein tatsächlich eingetretener Rechtsverlust oder der vollständige Ausschluss eines früheren Rechtsverlusts ist im konkreten Ausschnitt festgestellt"
      else
        let wrong := g.conduct.occurrence
        let scopeOrder := match g with
          | .influenced _ affected =>
            let order := strictlyBefore affected.happened ceased source "Die zur Errichtung bewirkte Verfügung wird erst danach unwirksam"
            if order.established false && affected.happened.established == .yes then
              fact source "Der festgestellte Verlust der Wirkung betrifft dieselbe Verfügung, liegt aber vor ihrer belegten Errichtung" .disputed
            else order
          | _ => .top
        if wrong.name == ceased.name && wrong.established == .yes && wrong.atTime != ceased.atTime then
          fact source "Die Verfehlung und der rechtlich festgestellte Wegfall tragen widersprüchlich dieselbe Ereigniskennung" .disputed
        else if scopeOrder.gaps.any (·.evidence == .disputed) then scopeOrder
        else .all [scopeOrder,ceased.observed m.estate.asOf "Tatsächlicher Wegfall der konkret bezeichneten Verfügung" [source],
          strictlyBefore ceased m.opening source "Die betreffende Verfügung wurde bereits vor dem Erbfall unwirksam"]
    | .counterfactual reason atTime e => if mode != .hypotheticalLoss then
        gap source "Tatsächlicher Wegfall gerade dieser Verfügung ist geprüft"
      else if e == .disputed then fact source "Ob die bezeichnete Verfügung ohne Aufhebung unwirksam geworden wäre, ist streitig" .disputed
      else if reason.isEmpty || e != .yes then
        gap source "Der in seinem unabhängigen Verlauf genau identifizierte Wegfall oder sein vollständiger Ausschluss ist rechtlich bestimmt"
      else .all [
        (if atTime == m.opening.atTime then gap source "Hypothetischer Wegfall und Erbfall am selben Zeitzeichen sind rechtlich geordnet"
         else .check "Ohne die erzwungene Aufhebung wäre die konkret bezeichnete Verfügung bereits vor Erbfall unwirksam geworden"
           (atTime < m.opening.atTime)),
        fact source "Dieser ausdrücklich bezeichnete hypothetische Wegfall beruht nicht auf der erzwungenen Aufhebung" e]
    | .excludedThroughOpening .yes => .bottom
    | .excludedThroughOpening .disputed | .disputed => fact source "Der Verlust der Wirkung vor dem Erbfall ist streitig" .disputed
    | _ => gap source "Die einschlägige Ausschlussregel ist für den genau bezeichneten Ausschnitt bis zum Erbfall geprüft"

structure Review where
  matter : Matter
  grounding : Ground
  effect : Option EffectReview := none
  deriving Repr

def Review.exception (r : Review) : Guard :=
  match r.grounding.affectedDisposition with
  | none => .bottom
  | some (_,mode) => r.effect.elim (gap mode.source "Der tatsächliche oder hypothetische Verlust der Wirkung ist konkret geprüft")
    (·.excludes r.grounding r.matter)

def Review.qualified (r : Review) : Guard := .all [r.grounding.material r.matter,.deny r.exception]

def Review.findings (r : Review) : List (Branch String) :=
  let g := r.grounding
  let subject := r.matter.subject ++ " · " ++ g.conduct.occurrence.name
  let time := some (max r.matter.opening.atTime g.conduct.occurrence.atTime)
  [emit "2339-identified-conduct-fulfils-the-material-ground" subject
    "Das konkret bezeichnete Verhalten erfüllt den tatsächlich geprüften materiellen Grund der Erbunwürdigkeit."
    g.source (g.material r.matter) (some g.conduct.occurrence.atTime),
   emit "2339-ground-of-unworthiness-remains-after-the-statutory-exception" subject
    "Der konkret geprüfte Grund der Erbunwürdigkeit greift im bezeichneten Umfang nach Prüfung des gesetzlichen Ausnahmebereichs."
    g.source r.qualified time] ++
  match g.affectedDisposition with
  | none => []
  | some (will,mode) => [emit "2339-no-unworthiness-for-this-disposition-after-preopening-loss" (subject ++ " · " ++ will.instrument ++ " · " ++ will.extent)
      (match mode with
      | .actualLoss => "Die konkret erfasste Verfügung wurde bereits vor dem Erbfall unwirksam. Der in Ansehung dieser Verfügung geprüfte Grund führt nicht zur Erbunwürdigkeit."
      | .hypotheticalLoss => "Die konkret betroffene Verfügung wäre unabhängig von der erzwungenen Aufhebung bereits vor dem Erbfall unwirksam geworden. Dieser Grund führt nicht zur Erbunwürdigkeit.")
      mode.source (.all [g.material r.matter,r.exception]) time]

namespace Examples

open CompulsoryShareBasics.Examples (anna probate)

def matter : Matter := ⟨probate,anna.beneficiary.id,⟨"Erbfall D82",probate.fallAt,.yes⟩⟩
def behavior : Conduct := ⟨matter.key,matter.affectedPerson,⟨"Konkret beobachtetes Verhalten V27",70,.yes⟩,.yes⟩
private def attempted : LifeOffence := ⟨probate.decedent,⟨.yes,.yes⟩,.no,.yes⟩
private def atDeath : Conduct := {behavior with occurrence := matter.opening}
private def killingCase : Review := ⟨matter,.killing atDeath {attempted with reallyKilledThisDecedent := .yes},none⟩
private def attemptCase : Review := ⟨matter,.attemptedKilling behavior attempted,none⟩
private def lawfulAct : Review := ⟨matter,.attemptedKilling behavior {attempted with wrong.actedUnlawfully := .no},none⟩
private def incapacitating : ContinuousIncapacity := ⟨probate.decedent,⟨.yes,.yes⟩,matter.opening.name,.yes,.yes,.no,.yes⟩
private def incapacityCase : Review := ⟨matter,.incapacity behavior incapacitating,none⟩
private def recoveredCapacity : Review := ⟨matter,.incapacity behavior {incapacitating with conditionPersistedFromTheActToThisDeath := .no},none⟩
private def preventing : Prevention := ⟨probate.decedent,"Beabsichtigte Aufhebung eines bekannten Testaments",.revoke,⟨.yes,.yes⟩,.yes⟩
private def preventionCase : Review := ⟨matter,.prevented behavior preventing,none⟩
private def insufficientPrevention : Review := ⟨matter,.prevented behavior {preventing with legallyPreventedThatAct := .unknown},none⟩
def instrument : DispositionRef := ⟨matter.key.estate,probate.decedent,"Testament T31","Klausel K17","Erbeinsetzung im bezeichneten Ausschnitt"⟩
def induced : InducedAct := ⟨instrument,.make,⟨"Vom Erblasser errichtet I63",84,.yes⟩,.deception .yes,.yes⟩
private def threatened : InducedAct := {induced with kind := .revoke,means := .threat .yes}
private def unequivocal : EffectReview := ⟨matter.key,behavior.occurrence.name,instrument,.actualLoss,matter.opening.name,.excludedThroughOpening .yes⟩
def deceptionCase : Review := ⟨matter,.influenced behavior induced,some unequivocal⟩
private def revocationUncertain : Review := ⟨matter,.influenced behavior threatened,none⟩
private def losesEffect : EffectReview := {unequivocal with consequence := .actual ⟨"Festgestellter Verlust der Wirkung X5",110,.yes⟩ .yes}
private def neverExisting : Review := {deceptionCase with effect := some losesEffect}
private def changeAfterDeath : Review := {deceptionCase with effect := some {losesEffect with
  consequence := .actual ⟨"Erst späterer Wegfall X11",180,.yes⟩ .yes}}
private def hypothetical : EffectReview := {
  unequivocal with
  mode := .hypotheticalLoss
  consequence := .counterfactual "Unabhängige rechtliche Befristung B38" 143 .yes}
private def wouldLoseEffect : Review := {revocationUncertain with effect := some hypothetical}
private def wrongKindOfEvidence : Review := {revocationUncertain with effect := some losesEffect}
private def laterCrime : Conduct := {behavior with occurrence := ⟨"Spätere Urkundenunterdrückung RX44",254,.yes⟩}
private def criminal : DispositionCrime := ⟨instrument,.section274,.yes,.yes⟩
private def noEffectLossForCrime : EffectReview := {unequivocal with conduct := laterCrime.occurrence.name}
def documents : Review := ⟨matter,.criminalDocumentAct laterCrime criminal,some noEffectLossForCrime⟩
private def repeal : Review := {documents with grounding := .criminalDocumentAct laterCrime {criminal with offence := .section272Repealed}}
private def wrongInstrument : Review := {documents with effect := some {noEffectLossForCrime with will.extent := "Anderer Verfügungsteil"}}
private def sameWrongDeathId : Review :=
  let aliased := {laterCrime with occurrence.name := matter.opening.name}
  {documents with grounding := .criminalDocumentAct aliased criminal}
private def lossWithoutProof : Review := {deceptionCase with effect := some {losesEffect with
  consequence := .actual ⟨"Bestrittener Einzelfall X19",115,.no⟩ .unknown}}
private def lateLossWithoutProof : Review := {deceptionCase with effect := some {losesEffect with
  consequence := .actual ⟨"Spätere Änderungsakte X25",178,.yes⟩ .unknown}}
private def positiveLossBeforeExecution : Review := {deceptionCase with effect := some {losesEffect with
  consequence := .actual ⟨"Wirkungsverlust vor Errichtung X77",77,.yes⟩ .yes}}
private def sameOffenceAndLossId : Review := {documents with effect := some {noEffectLossForCrime with
  consequence := .actual ⟨laterCrime.occurrence.name,111,.yes⟩ .yes}}
private def openGuard (g : Guard) : Bool := !g.established && !g.established false
private def disputed (g : Guard) : Bool := g.gaps.any (·.evidence == .disputed)

set_option maxHeartbeats 55000000
set_option maxRecDepth 15000

theorem qualifying_life_offences_incapacity_and_prevention_use_distinct_witnesses :
    killingCase.qualified.established && attemptCase.qualified.established && lawfulAct.qualified.established false &&
    incapacityCase.qualified.established && recoveredCapacity.qualified.established false &&
    preventionCase.qualified.established && openGuard insufficientPrevention.qualified := by decide +kernel

theorem actual_and_hypothetical_loss_apply_only_to_the_relevant_ground_and_disposition :
    deceptionCase.qualified.established && neverExisting.exception.established && neverExisting.qualified.established false &&
    changeAfterDeath.qualified.established && wouldLoseEffect.exception.established && wouldLoseEffect.qualified.established false &&
    openGuard wrongKindOfEvidence.qualified && openGuard revocationUncertain.qualified := by decide +kernel

theorem a_posthumous_document_offence_is_distinct_from_repealed_and_misbound_classifications :
    documents.qualified.established && repeal.qualified.established false && openGuard wrongInstrument.qualified &&
    disputed (sameWrongDeathId.grounding.material matter) := by decide +kernel

theorem only_a_legal_loss_or_complete_negative_inquiry_can_decide_the_exception_and_its_timing :
    openGuard lossWithoutProof.qualified && openGuard lateLossWithoutProof.qualified &&
    disputed positiveLossBeforeExecution.exception && disputed sameOffenceAndLossId.exception &&
    documents.findings.any (fun result => result.id == "2339-ground-of-unworthiness-remains-after-the-statutory-exception" &&
      result.supported && result.eventAt == some laterCrime.occurrence.atTime) := by decide +kernel

private def row (id description : String) (r : Review) : PackageCase :=
  ⟨"IUGR-" ++ id,description,r.findings,some matter.estate.asOf,[],
   ["Der gesetzliche Grund, die Ausnahme und seine spätere Geltendmachung betreffen getrennte Schritte. Strafrechtliche Wertungen werden als genaue fallbezogene Prämissen geführt."]⟩

def cases : List PackageCase := [
  row "ACTUAL-INTENTIONAL-UNLAWFUL-KILLING" "Ein konkret festgestellter vorsätzlicher und rechtswidriger Vorgang verursachte den identifizierten Tod des Erblassers." killingCase,
  row "INTENTIONAL-UNLAWFUL-ATTEMPT" "Ein vor dem späteren natürlichen Tod begangener, konkret nachgewiesener rechtswidriger vorsätzlicher Versuch richtet sich gegen denselben Erblasser." attemptCase,
  row "NO-UNLAWFUL-ACT" "Eine besonders nachgewiesene Voraussetzung schließt die Rechtswidrigkeit des konkret betrachteten Verhaltens aus." lawfulAct,
  row "CAUSED-INCAPACITY-UNTIL-DEATH" "Durch das konkret festgestellte widerrechtliche Verhalten kann der Erblasser durchgehend bis zu seinem Tod keine Verfügung mehr aufheben." incapacityCase,
  row "CAPACITY-RECOVERED-BEFORE-DEATH" "Die Beeinträchtigung durch die konkret zugeordnete Tat endete belegt vor dem Erbfall." recoveredCapacity,
  row "WRONGFUL-PREVENTION-OF-REVOCATION" "Die dem Erblasser mögliche und beabsichtigte Aufhebung der Verfügung wird noch zu seinen Lebzeiten vorsätzlich rechtswidrig verhindert." preventionCase,
  row "PREVENTION-OPEN" "Rechtswidrigkeit und Vorsatz sind belegt. Ob dadurch der konkret beabsichtigte Akt vereitelt worden ist, bleibt offen." insufficientPrevention,
  row "DECEPTION-CAUSES-WILL" "Eine konkret festgestellte arglistige Täuschung bewirkt die Errichtung derselben Verfügung. Die gesetzliche Ausnahme ist für diese Verfügung ausdrücklich ausgeschlossen." deceptionCase,
  row "ACTUAL-LOSS-BEFORE-DEATH" "Genau der durch Täuschung bewirkte Verfügungsausschnitt wurde nach Errichtung und vor dem Erbfall rechtsunwirksam." neverExisting,
  row "ACTUAL-LOSS-AFTER-DEATH" "Der bezeichnete tatsächliche Rechtsverlust derselben Verfügung liegt erst nach dem Erbfall. Die gesetzliche Ausnahme greift insoweit nicht." changeAfterDeath,
  row "WOULD-LOSE-EFFECT-WITHOUT-THREATENED-REVOCATION" "Ein widerrechtlich zur Aufhebung bestimmter Erblasser hatte eine Verfügung getroffen, die wegen einer eigenständigen rechtlichen Befristung vor seinem Tod auch ohne diese Aufhebung unwirksam geworden wäre." wouldLoseEffect,
  row "INDUCED-REVOCATION-NEEDS-HYPOTHETICAL-FACT" "Für die durch Drohung herbeigeführte Aufhebung wurde nur eine tatsächlich verzeichnete Unwirksamkeit statt des einschlägigen unabhängigen Gegenverlaufs vorgetragen." wrongKindOfEvidence,
  row "AFTER-DEATH-DOCUMENT-OFFENCE" "Die im Zusammenhang mit genau dieser Verfügung strafrechtlich bestätigte Urkundenunterdrückung wird nach dem Tod des Erblassers festgestellt. Die Ausnahme ist für diesen Ausschnitt geprüft." documents,
  row "SECTION-272-IS-REPEALED" "Die strafrechtliche Einordnung stützt sich ausschließlich auf § 272 StGB, der im gepinnten aktuellen Text weggefallen ist." repeal,
  row "EXCEPTION-FILE-OTHER-DISPOSITION" "Der zum angeblichen Wegfall früherer Wirksamkeit vorgelegte Befund gehört zu einem anderen Ausschnitt der Verfügung." wrongInstrument,
  row "DEATH-AND-OFFENCE-REUSE-AN-ID" "Der tatsächliche Tod und die erwiesene spätere dokumentenbezogene Tat tragen dieselbe Ereigniskennung." sameWrongDeathId,
  row "INDIVIDUAL-ALLEGED-LOSS-DISPROVED" "Ein einzelner behaupteter Rechtsverlust ist widerlegt. Der gesamte rechtliche Verlauf der Verfügung ist noch ungeklärt." lossWithoutProof,
  row "UNASSESSED-LOSS-AFTER-DEATH" "Eine spätere Änderung ist belegt, ihre rechtliche Bedeutung für den Wirkungsverlust derselben Verfügung steht noch nicht fest." lateLossWithoutProof,
  row "POSITIVE-LOSS-PRECEDES-EXECUTION" "Die zwei bestätigten Wirksamkeitsakten weisen den angeblichen Wegfall mit derselben Urkunde zeitlich vor ihrer Errichtung aus." positiveLossBeforeExecution,
  row "DOCUMENT-OFFENCE-AND-LOSS-REUSE-ID" "Dieselbe Ereigniskennung ist trotz unterschiedlicher belegter Zeiten der Tat und dem rechtlich erheblichen Verlust der Verfügung zugeordnet." sameOffenceAndLossId]

end Examples

def package : Package := ⟨"inheritance-unworthiness-grounds","Erbunwürdigkeitsgründe und ihre Ausnahmen nach § 2339 BGB",Examples.cases⟩

end GermanLegalLean.BGB.InheritanceUnworthinessGrounds
