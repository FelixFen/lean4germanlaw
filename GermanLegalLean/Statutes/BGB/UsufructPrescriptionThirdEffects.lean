import GermanLegalLean.Statutes.BGB.UsufructEstablishmentAndDuties
import GermanLegalLean.Statutes.BGB.AcquisitivePrescription

namespace GermanLegalLean.BGB.UsufructPrescriptionThirdEffects

open PerformanceBreach (Occurrence)
open UsufructEstablishmentAndDuties (UsufructPrescription prescriptionRule prescriptionSource prescriptionReferenceSource prioritySource)
open AcquisitivePrescription (extinctionSource rightFaithSource rightTimeSource rightReferenceSource)

abbrev priorRightSource := "bgb.1033.2.corresponding-prior-third-right"
abbrev faithSource := "bgb.1033.2.corresponding-good-faith-toward-third-right"
abbrev periodSource := "bgb.1033.2.corresponding-independent-third-right-period"
abbrev effectSource := "bgb.1033.2.corresponding-conditional-third-right-effect"
abbrev scopeOpenSource := "bgb.1033.2.corresponding-third-effect-scope"

inductive RightKind where
  | pledge | usufruct | otherLimitedPropertyRight | personalClaim | ownership | unknown | disputed
  deriving BEq, Repr

def RightKind.within945 : RightKind → Evidence
  | .pledge | .usufruct | .otherLimitedPropertyRight => .yes
  | .personalClaim | .ownership => .no
  | .unknown => .unknown
  | .disputed => .disputed

structure ThirdRight where
  object : String
  right : String
  holder : String
  kind : RightKind
  examinedScope : String
  created : Occurrence
  legallyCreated : Evidence := .unknown
  deriving Repr

/-- Jede Beurteilung betrifft die bezeichnete Sache, beide Rechte und denselben Erwerbsvorgang. -/
structure IssueKey where
  object : String
  usufruct : String
  exerciser : String
  exerciseAct : String
  exerciseAt : Tick
  acquisitionAct : String
  acquisitionAt : Tick
  right : String
  holder : String
  kind : RightKind
  scope : String
  rightCreationAct : String
  rightCreatedAt : Tick
  deriving BEq, Repr

inductive KnowledgeHistory where
  | firstLater (act : Occurrence)
  | excludedThrough (through : Tick) (established : Evidence)
  | unknown
  | disputed
  deriving Repr

structure RightHistory where
  key : IssueKey
  stillExistedJustBeforeAcquisition : Evidence := .unknown
  initialGoodFaithForThisRight : Evidence := .unknown
  knowledge : KnowledgeHistory := .unknown
  deriving Repr

structure RightPeriod where
  key : IssueKey
  completion : Occurrence
  legallyCalculatedUnderSections939To944ForThisRight : Evidence := .unknown
  deriving Repr

inductive ThirdEffect where
  | priorityForUsufructInExaminedScope
  | extinctionOfThirdRightInExaminedScope
  | noChangeInExaminedScope
  deriving Repr

/-- Die konkrete entsprechende Wirkung ist eine ausdrücklich zu prüfende Rechtswertung. -/
structure EffectAssessment where
  key : IssueKey
  effect : ThirdEffect
  basis : String
  appliesInThisScope : Evidence := .unknown
  deriving Repr

structure Review where
  acquisition : UsufructPrescription
  third : ThirdRight
  history : Option RightHistory := none
  period : Option RightPeriod := none
  effect : Option EffectAssessment := none
  deriving Repr

def Review.key (r : Review) (atAcquisition : Occurrence) : IssueKey :=
  ⟨r.acquisition.thing.id,r.acquisition.right,r.acquisition.claimant,r.acquisition.began.name,
    r.acquisition.began.atTime,atAcquisition.name,atAcquisition.atTime,r.third.right,r.third.holder,
    r.third.kind,r.third.examinedScope,r.third.created.name,r.third.created.atTime⟩

private def scopedFact (msg : String) (proof : Evidence) (source : String) : Guard :=
  .fact msg proof [source]

private def interpretation (msg : String) (proof : Evidence) : Guard :=
  .atom ⟨msg,proof,.interpretation,[scopeOpenSource]⟩

private def distinctRecordedActs (a b : Occurrence) (source : String) : Guard :=
  if a.established == .yes && b.established == .yes && !a.name.isEmpty && a.name == b.name then
    scopedFact s!"Die getrennten Ereignisse t={a.atTime} und t={b.atTime} tragen dieselbe Kennung {a.name}"
      .disputed source
  else .top

private def sameObservedHistory (a : Occurrence) (b : Option Occurrence) : Guard :=
  match b with
  | some other =>
    if a.atTime == other.atTime then .top else distinctRecordedActs a other faithSource
  | none => .top

private def checkedHistory (r : Review) (atAcquisition : Occurrence) : Option RightHistory :=
  r.history.filter (fun h => h.key == r.key atAcquisition)

def Review.acquisitionFinding (r : Review) : Branch String :=
  let existing := prescriptionRule r.acquisition
  let guard := Guard.all [existing.guard,
    r.acquisition.completion.selected.elim .top
      (fun point => distinctRecordedActs r.acquisition.began point prescriptionReferenceSource)]
  {existing with guard := guard, eventAt := if guard.established then existing.eventAt else none}

private def Review.atAcquisition (r : Review) (source : String) (check : Occurrence → Guard) : Guard :=
  .all [r.acquisitionFinding.guard,
    match r.acquisition.completion.selected with
    | none => scopedFact "Einschlägiger Erwerbszeitpunkt des Nießbrauchs" .unknown source
    | some point => check point]

def Review.priorRight (r : Review) (acquired : Occurrence) : Guard :=
  let third := r.third
  let began := r.acquisition.began
  let persists := (checkedHistory r acquired).map RightHistory.stillExistedJustBeforeAcquisition |>.getD .unknown
  let order :=
    if third.created.established != .yes then
      scopedFact "Reihenfolge von feststehender Rechtsbegründung und Ausübungsbeginn" .unknown priorRightSource
    else if third.created.atTime > acquired.atTime && persists == .yes then
      scopedFact "Begründung nach dem Erwerb und Bestehen unmittelbar davor sind zugleich behauptet" .disputed priorRightSource
    else if third.created.atTime == began.atTime then
      scopedFact "Ereignisordnung zwischen Rechtsbegründung und Ausübungsbeginn bei gleicher Zeitmarke" .unknown priorRightSource
    else .check s!"Rechtsbegründung t={third.created.atTime} liegt vor dem Ausübungsbeginn t={began.atTime}"
      (third.created.atTime < began.atTime)
  .all [
    .check "Recht, Berechtigter und geprüfter dinglicher Umfang sind bezeichnet"
      (!third.right.isEmpty && !third.holder.isEmpty && !third.examinedScope.isEmpty && !third.created.name.isEmpty),
    .check "Gutgläubige Ausübung und ältere Belastung betreffen dieselbe Sache und verschiedene Rechtspositionen"
      (third.object == r.acquisition.thing.id && third.right != r.acquisition.right &&
        third.holder != r.acquisition.claimant),
    scopedFact "Dingliches Drittrecht der von § 945 erfassten Art" third.kind.within945 priorRightSource,
    third.created.observed r.acquisition.asOf "Begründung des konkreten Drittrechts" [priorRightSource],
    distinctRecordedActs third.created began priorRightSource,
    distinctRecordedActs third.created acquired priorRightSource,
    scopedFact "Das bezeichnete Drittrecht wurde wirksam begründet" third.legallyCreated priorRightSource,
    order,
    scopedFact "Genau dieses Drittrecht bestand im unmittelbar vorgelagerten Zeitpunkt des Nießbrauchserwerbs"
      persists priorRightSource]

def Review.knowledgeBefore (r : Review) (acquired : Occurrence) (h : RightHistory) : Guard :=
  let began := r.acquisition.began
  let missing := scopedFact "Erste spätere Kenntnis oder belegte Unkenntnis bis zum Erwerb" .unknown faithSource
  match h.knowledge with
  | .unknown => missing
  | .disputed => scopedFact "Erste spätere Kenntnis gerade dieses Drittrechts ist streitig" .disputed faithSource
  | .excludedThrough through evidence =>
    if evidence == .yes && acquired.atTime ≤ through && through ≤ r.acquisition.asOf then
      .deny (scopedFact s!"Erste spätere Kenntnis vom Drittrecht ist bis t={through} sicher ausgeschlossen" .yes faithSource)
    else if evidence == .disputed then
      scopedFact "Erste spätere Kenntnis gerade dieses Drittrechts ist streitig" .disputed faithSource
    else missing
  | .firstLater act =>
    if act.established == .disputed then
      scopedFact "Erste spätere Kenntnis gerade dieses Drittrechts ist streitig" .disputed faithSource
    else if act.established != .yes || act.name.isEmpty || act.atTime > r.acquisition.asOf then missing
    else if act.atTime ≤ began.atTime || act.atTime == acquired.atTime then
      .all [distinctRecordedActs act began faithSource,distinctRecordedActs act acquired faithSource,
        scopedFact "Rechtlich erhebliche Reihenfolge von Kenntnis, Ausübungsbeginn und Erwerb"
          (if act.atTime < began.atTime then .disputed else .unknown) faithSource]
    else
      let consistent := Guard.all [distinctRecordedActs act began faithSource,distinctRecordedActs act acquired faithSource,
        distinctRecordedActs act r.third.created faithSource,
        sameObservedHistory act r.acquisition.laterKnowledgeOfLackOfUsufruct.selected]
      if consistent.established then
        .all [scopedFact s!"Die bezeichnete erste Kenntnis des Drittrechts {act.name} ist belegt" .yes faithSource,
          .check s!"Kenntnis t={act.atTime} liegt vor Nießbrauchserwerb t={acquired.atTime}"
            (act.atTime < acquired.atTime)]
      else consistent

def Review.badFaith (r : Review) (acquired : Occurrence) : Guard :=
  match checkedHistory r acquired with
  | none => scopedFact "Auf das konkrete Drittrecht und den Ausübungsbeginn bezogene Gutgläubigkeitsprüfung" .unknown faithSource
  | some h =>
    let later := r.knowledgeBefore acquired h
    .any [
      .deny (scopedFact "Anfängliche Gutgläubigkeit hinsichtlich genau dieses Drittrechts"
        h.initialGoodFaithForThisRight faithSource),later]

private def Review.comparePeriod (r : Review) (acquired : Occurrence) (elapsed : Bool) : Guard :=
  match r.period with
  | some time =>
    if time.key != r.key acquired then
      scopedFact "Gesonderte rechtlich bestimmte Frist für genau dieses Drittrecht" .unknown periodSource
    else
      let endOfPeriod := time.completion
      let checkedDate :=
        scopedFact "Der gesetzlich bestimmte Fristendpunkt ist konkret bezeichnet und belegt"
          (if endOfPeriod.name.isEmpty then .unknown else endOfPeriod.established) periodSource
      let checked := .all [
        scopedFact s!"Für dieses Drittrecht ist die eigene Frist bis t={endOfPeriod.atTime} unter §§ 939–944 bewertet"
          time.legallyCalculatedUnderSections939To944ForThisRight periodSource,
        checkedDate,
        distinctRecordedActs endOfPeriod r.acquisition.began periodSource,
        distinctRecordedActs endOfPeriod r.third.created periodSource,
        sameObservedHistory endOfPeriod (some acquired)]
      if !checked.established then checked
      else if endOfPeriod.atTime ≤ r.acquisition.began.atTime then
        scopedFact "Besondere Frist endet nach den gelieferten Daten schon vor oder mit dem Ausübungsbeginn" .disputed periodSource
      else .all [checked,
        .check s!"Vergleich Drittrechtsfrist t={endOfPeriod.atTime} und Nießbrauchserwerb t={acquired.atTime}"
          ((endOfPeriod.atTime ≤ acquired.atTime) == elapsed)]
  | none => scopedFact "Gesonderte rechtlich bestimmte Frist für genau dieses Drittrecht" .unknown periodSource

def Review.periodReached (r : Review) (acquired : Occurrence) : Guard := r.comparePeriod acquired true

def Review.eligible (r : Review) : Guard :=
  r.atAcquisition effectSource fun acquired =>
    .all [r.priorRight acquired,r.periodReached acquired,.deny (r.badFaith acquired)]

private def finding (r : Review) (id : String) (refs : List String) (meaning : α) (guard : Guard) : Branch α :=
  ⟨id,refs,s!"{r.third.right} · {r.third.examinedScope} · {r.third.holder} · {r.third.object}",meaning,guard,
    if guard.established then r.acquisition.completion.selected.map (·.atTime) else none⟩

def Review.requirementsFindings (r : Review) : List (Branch String) := [
  finding r "1033-945-older-third-right" [priorRightSource,extinctionSource]
    "Für die entsprechende Prüfung liegt beim Nießbrauchserwerb ein vor Ausübungsbeginn begründetes Drittrecht vor."
    (r.atAcquisition priorRightSource r.priorRight),
  finding r "1033-945-good-faith" [faithSource,rightFaithSource]
    "Die gesonderte Gutgläubigkeitsprüfung hinsichtlich dieses Drittrechts ist erfüllt."
    (r.atAcquisition faithSource (fun acquired => .all [r.priorRight acquired,.deny (r.badFaith acquired)])),
  finding r "1033-945-right-period-complete" [periodSource,rightTimeSource,rightReferenceSource]
    "Die für dieses Drittrecht gesondert bestimmte Ersitzungsfrist ist beim Nießbrauchserwerb verstrichen."
    (r.atAcquisition periodSource (fun acquired => .all [r.priorRight acquired,r.periodReached acquired])),
  finding r "1033-945-right-period-still-running" [periodSource,rightTimeSource,rightReferenceSource]
    "Die für dieses Drittrecht eigenständig bestimmte Frist reicht über diesen Nießbrauchserwerb hinaus."
    (r.atAcquisition periodSource (fun acquired => .all [r.priorRight acquired,r.comparePeriod acquired false])),
  finding r "1033-945-right-protected-by-knowledge" [faithSource,rightFaithSource]
    "Fehlende Gutgläubigkeit bei Ausübungsbeginn oder tatsächliche Kenntnis vor dem Erwerb sperrt die Drittwirkung in diesem Fall."
    (r.atAcquisition faithSource (fun acquired => .all [r.priorRight acquired,r.badFaith acquired]))]

def Review.qualifiedEffect (r : Review) : Option (Branch ThirdEffect) := do
  let judged ← r.effect
  let guard := r.atAcquisition scopeOpenSource fun acquired =>
    if judged.key != r.key acquired || judged.basis.isEmpty then
      interpretation "Die rechtliche Auslegung ist dem konkreten in dieser Reichweite betroffenen Drittrecht zugeordnet" .unknown
    else interpretation s!"Rechtliche Einordnung der entsprechenden Drittwirkung im angegebenen Umfang: {judged.basis}"
        judged.appliesInThisScope
  return finding r "1033-945-assessed-third-right-effect" [effectSource,scopeOpenSource,extinctionSource,prioritySource]
    judged.effect (.all [r.eligible,guard])

def ThirdEffect.description : ThirdEffect → String
  | .priorityForUsufructInExaminedScope => "Nach der angegebenen Auslegung geht der Nießbrauch im bezeichneten Umfang vor."
  | .extinctionOfThirdRightInExaminedScope => "Nach der angegebenen Auslegung erlischt das Drittrecht im bezeichneten Umfang."
  | .noChangeInExaminedScope => "Nach der angegebenen Auslegung bleibt das Drittrecht im bezeichneten Umfang unberührt."

def Review.findings (r : Review) : List (Branch String) :=
  let scope := match r.qualifiedEffect with
    | some b => b.map ThirdEffect.description
    | none => finding r "1033-945-assessed-third-right-effect" [effectSource,scopeOpenSource,extinctionSource,prioritySource]
      "Die konkrete Wirkung auf das Drittrecht bedarf einer rechtlichen Einordnung des Wirkungsumfangs."
      (.all [r.eligible,interpretation "Art und sachlicher Umfang der entsprechenden Wirkung" .unknown])
  r.acquisitionFinding :: (r.requirementsFindings ++ [scope])

end GermanLegalLean.BGB.UsufructPrescriptionThirdEffects
