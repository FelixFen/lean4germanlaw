import GermanLegalLean.Statutes.BGB.PerformanceBreach

namespace GermanLegalLean.BGB.LandRegisterPresumptions

open PerformanceBreach (Occurrence Record)

def ownerAcquiresSource := "bgb.889.1.owner-acquires-right"
def holderAcquiresSource := "bgb.889.1.holder-acquires-land"
def unionSource := "bgb.890.1.1.unification"
def attributionSource := "bgb.890.2.1.attribution"
def registeredSource := "bgb.891.1.1.registered-presumption"
def deletedSource := "bgb.891.2.1.deleted-presumption"
def faithSource := "bgb.892.1.1.public-faith-acquisition"
def objectionSource := "bgb.892.1.1.objection-exception"
def knowledgeSource := "bgb.892.1.1.knowledge-exception"
def restrictionSource := "bgb.892.1.2.restriction-efficacy"
def clockSource := "bgb.892.2.1.knowledge-clock"
def performanceSource := "bgb.893.1.performance"
def otherTransactionSource := "bgb.893.1.non-acquisition-disposition"
def correctionSource := "bgb.894.1.correction-consent"

private def finding (id : String) (sources : List String) (subject outcome : String)
    (guard : Guard) (time : Option Tick := none) : Branch String :=
  ⟨id, sources, subject, outcome, guard, if guard.established then time else none⟩

private def present (value : Option α) (label : String) (sources : List String)
    (guard : α → Guard) : Guard :=
  match value with | some known => guard known | none => .fact label .unknown sources

inductive Subject where
  | landRight (parcel right : String)
  | rightOnLandRight (parcel base right : String)
  | restriction (parcel right identifier protectedPerson : String)
  deriving BEq, Repr

def Subject.identified : Subject → Bool
  | .landRight parcel right => !parcel.isEmpty && !right.isEmpty
  | .rightOnLandRight parcel base right => !parcel.isEmpty && !base.isEmpty && !right.isEmpty && base != right
  | .restriction parcel right identifier person => !parcel.isEmpty && !right.isEmpty && !identifier.isEmpty && !person.isEmpty

def Subject.parcelId : Subject → String
  | .landRight parcel _ | .rightOnLandRight parcel _ _ | .restriction parcel _ _ _ => parcel

def Subject.id : Subject → String
  | .landRight _ right | .rightOnLandRight _ _ right | .restriction _ _ right _ => right

def Subject.isRight : Subject → Bool
  | .restriction .. => false | _ => true

inductive ConsolidationDirection where
  | ownerAcquiresRight | rightHolderAcquiresLand
  deriving BEq, Repr

def ConsolidationDirection.source : ConsolidationDirection → String
  | .ownerAcquiresRight => ownerAcquiresSource
  | .rightHolderAcquiresLand => holderAcquiresSource

structure Consolidation where
  parcel : String
  limitedRight : String
  priorOwner : String
  priorRightHolder : String
  purchaser : String
  direction : ConsolidationDirection
  observation : Occurrence
  rightExistedOnForeignLand : Evidence := .unknown
  effectiveAcquisition : Evidence := .unknown
  deriving Repr

def consolidationRule (f : Consolidation) (asOf : Tick) : Branch String :=
  let source := f.direction.source
  let acquirer := match f.direction with
    | .ownerAcquiresRight => f.priorOwner
    | .rightHolderAcquiresLand => f.priorRightHolder
  finding "land-consolidation-preserves-right" [source] f.limitedRight
    "Die Zusammenführung der Rechtsinhaberschaft lässt dieses Recht aus diesem Grund fortbestehen."
    (.all [f.observation.observed asOf "Wirksamer Erwerb bei der Rechtsvereinigung" [source],
      .check "Recht und Grundstück sind identifiziert und die zuvor verschiedenen Inhaber stimmen mit der Erwerbsrichtung überein"
        (!f.parcel.isEmpty && !f.limitedRight.isEmpty && !f.priorOwner.isEmpty && !f.priorRightHolder.isEmpty &&
          f.priorOwner != f.priorRightHolder && f.purchaser == acquirer),
      .fact "Dingliches Recht bestand unmittelbar vorher an einem fremden Grundstück" f.rightExistedOnForeignLand [source],
      .fact "Der konkret bezeichnete Erwerb ist rechtlich wirksam" f.effectiveAcquisition [source]])
    (some f.observation.atTime)

inductive Reorganization where
  | union (parcels : List String) (result : String)
  | attribution (accessory principal : String)
  deriving BEq, Repr

def Reorganization.parcels : Reorganization → List String
  | .union plots _ => plots | .attribution part main => [part, main]

def Reorganization.identified (operation : Reorganization) : Bool :=
  let plots := operation.parcels
  let named := plots.length ≥ 2 && plots.eraseDups.length == plots.length && plots.all (!·.isEmpty)
  match operation with
  | .union _ result => named && !result.isEmpty
  | .attribution .. => named

def Reorganization.corresponds (recorded requested : Reorganization) : Bool :=
  match recorded, requested with
  | .union a result, .union b intended => result == intended &&
      a.length == b.length && a.all b.contains && b.all a.contains
  | .attribution part main, .attribution intendedPart intendedMain => part == intendedPart && main == intendedMain
  | _, _ => false

structure OwnerOfParcel where
  parcel : String
  owner : String
  entitlement : Evidence := .unknown
  deriving Repr

structure ReorganizationEntry where
  observation : Occurrence
  matter : String
  registry : String
  operation : Reorganization
  verified : Evidence := .unknown
  deriving Repr

structure ReorganizationFacts where
  id : String
  owner : String
  registry : String
  operation : Reorganization
  ownersAtEntry : List OwnerOfParcel := []
  entry : Record ReorganizationEntry := {}
  arrangedByOwner : Evidence := .unknown
  compliesWithGBO : Evidence := .unknown
  asOf : Tick
  deriving Repr

private def evidenceFrom (values : List Evidence) : Evidence :=
  let yes := values.contains .yes
  let no := values.contains .no
  if values.contains .disputed || (yes && no) then .disputed
  else if yes then .yes else if no then .no else .unknown

def ReorganizationFacts.entryGuard (f : ReorganizationFacts) (source : String) : Guard := .all [
  .check "Konkreter Vorgang, Grundstücke, Grundbuchamt und Eigentümer sind bezeichnet"
    (!f.id.isEmpty && !f.owner.isEmpty && !f.registry.isEmpty && f.operation.identified),
  .all (f.operation.parcels.map fun parcel =>
    .fact s!"Die bezeichnete Person ist bei Eintragung Eigentümer von {parcel}"
      (evidenceFrom (f.ownersAtEntry.filterMap fun v =>
        if v.parcel == parcel && v.owner == f.owner then some v.entitlement else none)) [source]),
  .fact "Die Eintragung ist gerade durch den Eigentümer veranlasst" f.arrangedByOwner [source],
  .fact "Die einschlägigen grundbuchverfahrensrechtlichen Voraussetzungen sind festgestellt" f.compliesWithGBO [source],
  f.entry.guard "Passender Eintrag der Grundstücksvereinigung oder Zuschreibung" [source] fun e => .all [
    e.observation.observed f.asOf "Eintragung der Rechtsänderung im Grundbuch" [source],
    .check "Eintrag fasst gerade diese Grundstücke zusammen oder schreibt sie in der bezeichneten Richtung zu"
      (e.matter == f.id && e.registry == f.registry && e.operation.identified && e.operation.corresponds f.operation),
    .fact "Der passende Eintrag ist rechtlich festgestellt" e.verified [source]]]

def unificationRule (f : ReorganizationFacts) : Branch String :=
  finding "land-parcels-unified" [unionSource] f.id
    "Die bezeichneten Grundstücke sind nach § 890 Abs. 1 als ein Grundstück vereinigt."
    (.all [f.entryGuard unionSource,
      .check "Vorgang ist als Vereinigung bezeichnet" (match f.operation with | .union .. => true | _ => false)])
    (f.entry.selected.map (·.observation.atTime))

def attributionRule (f : ReorganizationFacts) : Branch String :=
  let outcome := match f.operation with
    | .attribution part main => s!"{part} ist durch Zuschreibung Bestandteil von {main}."
    | .union .. => "Ein Grundstück wird durch Zuschreibung Bestandteil des bezeichneten Hauptgrundstücks."
  finding "land-parcel-attributed" [attributionSource] f.id outcome
    (.all [f.entryGuard attributionSource,
      .check "Vorgang ist als Zuschreibung bezeichnet" (match f.operation with | .attribution .. => true | _ => false)])
    (f.entry.selected.map (·.observation.atTime))

inductive BookState where
  | entered (holder content : String)
  | deleted | notRecorded | unknown | disputed
  deriving Repr

def BookState.isDeterminate : BookState → Evidence
  | .entered .. | .deleted | .notRecorded => .yes
  | .unknown => .unknown | .disputed => .disputed

def BookState.enteredHolder : BookState → Option String
  | .entered holder _ => some holder | _ => none

def BookState.enteredEvidence : BookState → Evidence
  | .entered .. => .yes | .deleted | .notRecorded => .no
  | .unknown => .unknown | .disputed => .disputed

def BookState.deletedEvidence : BookState → Evidence
  | .deleted => .yes | .entered .. | .notRecorded => .no
  | .unknown => .unknown | .disputed => .disputed

def BookState.isWellFormed : BookState → Bool
  | .entered holder content => !holder.isEmpty && !content.isEmpty | _ => true

structure BookSnapshot where
  subject : Subject
  registry : String
  observation : Occurrence
  stateAt : Tick
  state : BookState
  verified : Evidence := .unknown
  deriving Repr

def BookSnapshot.guard (b : BookSnapshot) (time : Tick) (source : String) : Guard := .all [
  .check "Gegenstand, Amt und dokumentierter Buchstand am maßgeblichen Zeitpunkt stimmen"
    (b.subject.identified && !b.registry.isEmpty && b.stateAt == time && b.state.isWellFormed),
  b.observation.observed time "Maßgeblicher Buchstand belegt" [source],
  .fact "Bezeichneter Grundbuchinhalt am Prüfzeitpunkt ist festgestellt" b.verified [source],
  .fact "Bezeichneter Eintragungszustand ist bestimmt" b.state.isDeterminate [source]]

def registeredPresumptionRule (b : BookSnapshot) (time : Tick) : Branch String :=
  finding "land-presumption-registered" [registeredSource] b.subject.id
    (match b.state.enteredHolder with
      | some holder => s!"Die gesetzliche Vermutung ordnet das eingetragene Recht {holder} zu."
      | none => "Die gesetzliche Vermutung ordnet das Recht dem Eingetragenen zu.")
    (.all [b.guard time registeredSource,
      .check "Bezeichneter Gegenstand ist ein Recht" b.subject.isRight,
      .fact "Ein bestimmtes Recht ist für jemanden eingetragen" b.state.enteredEvidence [registeredSource]])

def deletedPresumptionRule (b : BookSnapshot) (time : Tick) : Branch String :=
  finding "land-presumption-deleted" [deletedSource] b.subject.id
    "Für das zuvor eingetragene und jetzt gelöschte Recht gilt die Vermutung seines Nichtbestehens."
    (.all [b.guard time deletedSource,
      .check "Bezeichneter Gegenstand ist ein Recht" b.subject.isRight,
      .fact "Das zuvor eingetragene Recht wurde gelöscht" b.state.deletedEvidence [deletedSource]])

inductive KnowledgeQuestion where
  | inaccuracy | restriction
  deriving BEq, Repr

structure Knowledge where
  subject : Subject
  person : String
  question : KnowledgeQuestion
  referenceTime : Tick
  actualKnowledge : Evidence := .unknown
  deriving Repr

def knowledgeAt (observations : List Knowledge) (subject : Subject) (person : String)
    (question : KnowledgeQuestion) (referenceTime : Tick) : Evidence :=
  evidenceFrom (observations.filterMap fun k =>
    if k.subject == subject && k.person == person && k.question == question && k.referenceTime == referenceTime
    then some k.actualKnowledge else none)

structure ObjectionEntry where
  subject : Subject
  registry : String
  observation : Occurrence
  stillEffectiveAtCompletion : Evidence := .unknown
  deriving Repr

structure Reliance where
  id : String
  person : String
  book : BookSnapshot
  completion : Occurrence
  coveredBookContent : Evidence := .unknown
  objections : Record ObjectionEntry := {}
  knowledge : List Knowledge := []
  asOf : Tick
  deriving Repr

def Reliance.scope (u : Reliance) (source : String) : Guard := .all [
  .check "Schutzsuchende Person und Vorgang sind konkret bezeichnet" (!u.id.isEmpty && !u.person.isEmpty),
  u.completion.observed u.asOf "Vollendung des bezeichneten Vorgangs" [source],
  u.book.guard u.completion.atTime source,
  .fact "Betroffener Buchinhalt ist seiner Art nach vom öffentlichen Glauben erfasst"
    u.coveredBookContent [source]]

def Reliance.objectionAtCompletion (u : Reliance) : Guard :=
  u.objections.guard "Einschlägiger eingetragener Widerspruch" [objectionSource] fun objection => .all [
    objection.observation.observed u.completion.atTime "Widerspruch eingetragen" [objectionSource],
    .check "Widerspruch betrifft die Richtigkeit desselben Buchinhalts in demselben Grundbuch"
      (objection.subject == u.book.subject && objection.registry == u.book.registry),
    .fact "Der Widerspruch war bei Vollendung des Vorgangs wirksam" objection.stillEffectiveAtCompletion [objectionSource]]

def Reliance.knows (u : Reliance) (subject : Subject) (question : KnowledgeQuestion)
    (time : Tick) (source : String) : Guard :=
  let description := match question with
    | .inaccuracy => "Positive Kenntnis der Unrichtigkeit des konkreten Buchinhalts"
    | .restriction => "Positive Kenntnis von der konkreten Verfügungsbeschränkung"
  .fact s!"{description} bei t={time}" (knowledgeAt u.knowledge subject u.person question time) [source]

structure RegistrationApplication where
  observation : Occurrence
  matter : String
  registry : String
  effectiveForAcquisition : Evidence := .unknown
  deriving Repr

structure RequiredAgreement where
  observation : Occurrence
  matter : String
  agreementUnder873 : Evidence := .unknown
  deriving Repr

inductive AgreementRequirement where
  | required (agreement : Record RequiredAgreement)
  | notRequired | unknown | disputed
  deriving Repr

inductive AcquisitionTiming where
  | withoutRegistration
  | registration (filing : Record RegistrationApplication) (agreement : AgreementRequirement)
  | unknown | disputed
  deriving Repr

structure KnowledgeClock where
  time : Option Tick
  established : Guard

def AcquisitionTiming.clock (timing : AcquisitionTiming) (u : Reliance) : KnowledgeClock :=
  let completion := u.completion.atTime
  match timing with
  | .withoutRegistration => ⟨some completion,
      .deny (.fact "Für den bezeichneten Erwerbsweg ist eine Eintragung erforderlich" .no [clockSource])⟩
  | .unknown => ⟨none, .fact "Maßgeblicher Erwerbsweg und Kenntniszeitpunkt" .unknown [clockSource]⟩
  | .disputed => ⟨none, .fact "Maßgeblicher Erwerbsweg und Kenntniszeitpunkt" .disputed [clockSource]⟩
  | .registration filing requirement =>
    let filingGuard := filing.guard "Wirksamer Eintragungsantrag für gerade diesen Erwerb" [clockSource] fun app => .all [
      app.observation.observed completion "Eintragungsantrag gestellt" [clockSource],
      .check "Antrag betrifft genau diesen Erwerb beim zuständigen Grundbuchamt"
        (app.matter == u.id && app.registry == u.book.registry),
      .fact "Der bezeichnete Antrag ist für diesen Erwerb verfahrensrechtlich maßgeblich"
        app.effectiveForAcquisition [clockSource]]
    let agreementGuard := match requirement with
      | .required agreement => agreement.guard "Erforderliche dingliche Einigung nach § 873" [clockSource] fun a => .all [
          a.observation.observed completion "Dingliche Einigung zustande gekommen" [clockSource],
          .check "Einigung betrifft denselben Erwerb" (a.matter == u.id),
          .fact "Die nach § 873 erforderliche Einigung ist festgestellt" a.agreementUnder873 [clockSource]]
      | .notRequired => .deny (.fact "Einigung nach § 873 ist für diesen Erwerbsweg erforderlich" .no [clockSource])
      | .unknown => .fact "Erfordernis einer Einigung nach § 873" .unknown [clockSource]
      | .disputed => .fact "Erfordernis einer Einigung nach § 873" .disputed [clockSource]
    let time := do
      let app ← filing.selected
      match requirement with
      | .required agreement =>
        let agreed ← agreement.selected
        return max app.observation.atTime agreed.observation.atTime
      | .notRequired => return app.observation.atTime
      | .unknown | .disputed => none
    ⟨time, .all [filingGuard, agreementGuard]⟩

def KnowledgeClock.apply (clock : KnowledgeClock) (source : String) (guard : Tick → Guard) : Guard :=
  .all [clock.established, present clock.time "Belegter maßgeblicher Kenntniszeitpunkt" [source] guard]

def Reliance.publicFaith (u : Reliance) (clock : KnowledgeClock) (source : String) : Guard := .all [
  u.scope source,
  .deny u.objectionAtCompletion,
  clock.apply source fun time => .deny (u.knows u.book.subject .inaccuracy time knowledgeSource)]

inductive AcquisitionMode where
  | legalTransaction | outsideLegalTransactions | unknown | disputed
  deriving Repr

def AcquisitionMode.qualifies : AcquisitionMode → Evidence
  | .legalTransaction => .yes | .outsideLegalTransactions => .no
  | .unknown => .unknown | .disputed => .disputed

structure Acquisition where
  reliance : Reliance
  acquired : Subject
  mode : AcquisitionMode := .unknown
  timing : AcquisitionTiming := .unknown
  relevantBookPosition : Evidence := .unknown
  independentPartiesInTransaction : Evidence := .unknown
  otherwiseComplete : Evidence := .unknown
  deriving Repr

def Acquisition.inScope (f : Acquisition) (source : String) : Guard := .all [f.reliance.scope source,
  .check "Rechtserwerb betrifft ein Recht an demselben Grundstück oder an einem dortigen Recht"
    (f.acquired.identified && f.acquired.isRight && f.acquired.parcelId == f.reliance.book.subject.parcelId),
  .fact "Recht wird durch ein für § 892 einschlägiges Rechtsgeschäft erworben" f.mode.qualifies [faithSource],
  .fact "Der konkret geprüfte Buchinhalt betrifft den Erwerb des bezeichneten Rechts"
    f.relevantBookPosition [faithSource],
  .fact "Die für den Gutglaubensschutz relevante Selbständigkeit der Beteiligten ist festgestellt"
    f.independentPartiesInTransaction [faithSource],
  .fact "Erwerbsvoraussetzungen außerhalb der konkret geprüften Buchabweichung oder Beschränkung sind belegt"
    f.otherwiseComplete [faithSource]]

def acquisitionGoodFaithRule (f : Acquisition) : Branch String :=
  let u := f.reliance
  finding "land-public-faith-acquisition" [faithSource] f.acquired.id
    "Der konkrete Grundbuchinhalt gilt beim rechtsgeschäftlichen Erwerb zugunsten der bezeichneten Person als richtig."
    (.all [f.inScope faithSource, u.publicFaith (f.timing.clock u) faithSource]) (some u.completion.atTime)

def objectionExceptionRule (f : Acquisition) : Branch String :=
  let u := f.reliance
  finding "land-public-faith-objection" [objectionSource] f.acquired.id
    "Der wirksame eingetragene Widerspruch steht dem öffentlichen Glauben für diesen Buchinhalt entgegen."
    (.all [f.inScope objectionSource, u.objectionAtCompletion]) (some u.completion.atTime)

def knowledgeExceptionRule (f : Acquisition) : Branch String :=
  let u := f.reliance
  let clock := f.timing.clock u
  finding "land-public-faith-knowledge" [knowledgeSource] f.acquired.id
    "Die positive Kenntnis der Unrichtigkeit zum maßgeblichen Zeitpunkt steht dem öffentlichen Glauben entgegen."
    (.all [f.inScope knowledgeSource,
      clock.apply knowledgeSource fun time => u.knows u.book.subject .inaccuracy time knowledgeSource]) clock.time

def knowledgeTimeRule (f : Acquisition) : Branch String :=
  let u := f.reliance
  let clock := f.timing.clock u
  let requiresEntry := match f.timing with
    | .registration .. => Evidence.yes | .withoutRegistration => .no
    | .unknown => .unknown | .disputed => .disputed
  finding "land-knowledge-reference-time" [clockSource] f.acquired.id
    (match clock.time with
      | some time => s!"Im eintragungsbedürftigen Erwerb ist t={time} für die Kenntnis maßgeblich."
      | none => "Im eintragungsbedürftigen Erwerb bestimmt Antrag oder spätere dingliche Einigung den Kenntniszeitpunkt.")
    (.all [f.inScope clockSource, .fact "Erwerb bedarf einer Eintragung" requiresEntry [clockSource],
      clock.apply clockSource (fun _ => .top)]) clock.time

structure RestrictionCase where
  acquisition : Acquisition
  restriction : Subject
  appliesToRegisteredRightForPerson : Evidence := .unknown
  visibleAtCompletion : Evidence := .unknown
  deriving Repr

private def inscribedRestriction (u : Reliance) (subject : Subject) (qualifies : Evidence) : Guard :=
  .all [.check "Beschränkung bezieht sich auf genau das eingetragene Recht und eine bestimmte Person"
      (subject.identified && match subject, u.book.subject with
        | .restriction parcel right _ _, .landRight base registered => parcel == base && right == registered
        | .restriction parcel right _ _, .rightOnLandRight base _ registered => parcel == base && right == registered
        | _, _ => false),
    .fact "Gerade das betroffene Recht ist im Grundbuch eingetragen" u.book.state.enteredEvidence [restrictionSource],
    .fact "Der Berechtigte ist zugunsten der bezeichneten Person in der Verfügung beschränkt"
      qualifies [restrictionSource]]

def RestrictionCase.inScope (f : RestrictionCase) : Guard :=
  .all [f.acquisition.inScope restrictionSource,
    inscribedRestriction f.acquisition.reliance f.restriction f.appliesToRegisteredRightForPerson]

def RestrictionCase.visible (f : RestrictionCase) : Guard :=
  .fact "Die konkrete Verfügungsbeschränkung war bei Vollendung aus dem Grundbuch ersichtlich"
    f.visibleAtCompletion [restrictionSource]

def RestrictionCase.known (f : RestrictionCase) : Guard :=
  let u := f.acquisition.reliance
  (f.acquisition.timing.clock u).apply restrictionSource fun time =>
    u.knows f.restriction .restriction time restrictionSource

def restrictiveEffectRule (f : RestrictionCase) : Branch String :=
  finding "land-visible-or-known-restriction" [restrictionSource] f.restriction.id
    "Die zugunsten der bezeichneten Person wirkende Beschränkung ist diesem Erwerber gegenüber wirksam."
    (.all [f.inScope, .any [f.visible, f.known]])

def RestrictionCase.notKnown (f : RestrictionCase) : Guard :=
  let u := f.acquisition.reliance
  (f.acquisition.timing.clock u).apply restrictionSource fun time =>
    .deny (u.knows f.restriction .restriction time restrictionSource)

def hiddenRestrictionRule (f : RestrictionCase) : Branch String :=
  finding "land-hidden-restriction" [restrictionSource] f.restriction.id
    "Die Beschränkung bleibt diesem Erwerber gegenüber nach § 892 Abs. 1 Satz 2 unbeachtlich."
    (.all [f.inScope, .deny f.visible, f.notKnown])

def BookState.holderIs (state : BookState) (person : String) : Evidence :=
  match state with
  | .entered holder _ => if holder == person then .yes else .no
  | .deleted | .notRecorded => .no
  | .unknown => .unknown | .disputed => .disputed

structure PerformanceCase where
  reliance : Reliance
  recipient : String
  basedOnRegisteredRight : Evidence := .unknown
  actuallyPerformed : Evidence := .unknown
  deriving Repr

def PerformanceCase.inScope (f : PerformanceCase) : Guard :=
  let u := f.reliance
  .all [u.scope performanceSource,
    .check "Bezeichneter Empfänger und dingliches Recht sind identifiziert"
      (!f.recipient.isEmpty && u.book.subject.isRight),
    .fact "Leistungsempfänger ist für das konkret bezeichnete Recht eingetragen"
      (u.book.state.holderIs f.recipient) [performanceSource],
    .fact "Gerade diese Leistung wird auf Grund des eingetragenen Rechts erbracht"
      f.basedOnRegisteredRight [performanceSource],
    .fact "Bezeichnete Leistung ist hinsichtlich der sonstigen Voraussetzungen tatsächlich bewirkt"
      f.actuallyPerformed [performanceSource]]

def performanceGoodFaithRule (f : PerformanceCase) : Branch String :=
  let u := f.reliance
  let clock : KnowledgeClock := ⟨some u.completion.atTime, .top⟩
  finding "land-public-faith-performance" [performanceSource] u.book.subject.id
    "Der konkrete Grundbuchinhalt gilt bei der bezeichneten Leistung an den Eingetragenen entsprechend § 892 als richtig."
    (.all [f.inScope, u.publicFaith clock performanceSource]) (some u.completion.atTime)

structure OtherDisposition where
  reliance : Reliance
  registeredParty : String
  timing : AcquisitionTiming := .unknown
  involvesSameRegisteredRight : Evidence := .unknown
  legalTransactionWithDisposition : Evidence := .unknown
  outsideAcquisitionUnder892 : Evidence := .unknown
  deriving Repr

def OtherDisposition.inScope (f : OtherDisposition) : Guard :=
  let u := f.reliance
  .all [u.scope otherTransactionSource,
    .check "Geschäft findet zwischen dem Eingetragenen und einer anderen bezeichneten Person über ein dingliches Recht statt"
      (!f.registeredParty.isEmpty && f.registeredParty != u.person && u.book.subject.isRight),
    .fact "Der Beteiligte ist für das bezeichnete Recht im Grundbuch eingetragen"
      (u.book.state.holderIs f.registeredParty) [otherTransactionSource],
    .fact "Geschäft betrifft dasselbe eingetragene Recht" f.involvesSameRegisteredRight [otherTransactionSource],
    .fact "Das wirksame Rechtsgeschäft enthält hinsichtlich des bezeichneten Rechts eine Verfügung"
      f.legalTransactionWithDisposition [otherTransactionSource],
    .fact "Rechtsgeschäft fällt nicht unter den Erwerbstatbestand des § 892"
      f.outsideAcquisitionUnder892 [otherTransactionSource]]

def otherDispositionGoodFaithRule (f : OtherDisposition) : Branch String :=
  let u := f.reliance
  finding "land-public-faith-other-disposition" [otherTransactionSource] u.book.subject.id
    "Der konkrete Grundbuchinhalt gilt für dieses Verfügungsgeschäft mit dem Eingetragenen entsprechend § 892 als richtig."
    (.all [f.inScope, u.publicFaith (f.timing.clock u) otherTransactionSource]) (some u.completion.atTime)

inductive AnalogueUse where
  | payment (payment : PerformanceCase)
  | otherDisposition (deal : OtherDisposition)
  deriving Repr

def AnalogueUse.context : AnalogueUse → Reliance × KnowledgeClock × Guard × String
  | .payment p => ⟨p.reliance, ⟨some p.reliance.completion.atTime, .top⟩, p.inScope, performanceSource⟩
  | .otherDisposition d => ⟨d.reliance, d.timing.clock d.reliance, d.inScope, otherTransactionSource⟩

structure AnalogueRestriction where
  transaction : AnalogueUse
  subject : Subject
  appliesToRegisteredRightForPerson : Evidence := .unknown
  affectsTransactionInOtherRespects : Evidence := .unknown
  visibleAtCompletion : Evidence := .unknown
  deriving Repr

def analogueRestrictionRule (f : AnalogueRestriction) (effective : Bool) : Branch String :=
  let (u, clock, baseConditions, source) := f.transaction.context
  let visible := Guard.fact "Konkrete Beschränkung ist beim Vollzug im Grundbuch ersichtlich"
    f.visibleAtCompletion [restrictionSource]
  let effect : Guard := if effective then .any [visible, clock.apply source fun t => u.knows f.subject .restriction t source]
    else .all [.deny visible, clock.apply source fun t => .deny (u.knows f.subject .restriction t source)]
  finding (if effective then "land-analogue-restriction-effective" else "land-analogue-restriction-unheeded")
    [source, restrictionSource] f.subject.id (if effective then
      "Die bezeichnete Beschränkung ist der anderen Person bei diesem Vorgang nach § 892 entsprechend § 893 entgegenzuhalten."
    else "Für die bezeichnete Person bleibt die Beschränkung bei diesem Vorgang nach § 892 entsprechend § 893 unbeachtlich.")
    (.all [baseConditions, inscribedRestriction u f.subject f.appliesToRegisteredRightForPerson,
      .fact "Die personenbezogene Beschränkung ist für den bezeichneten Vorgang im Übrigen rechtlich einschlägig"
        f.affectsTransactionInOtherRespects [source], effect])

inductive MaterialState where
  | belongs (holder content : String)
  | absent | unknown | disputed
  deriving Repr

def MaterialState.heldBy (state : MaterialState) (person : String) : Evidence :=
  match state with
  | .belongs holder _ => if holder == person then .yes else .no
  | .absent => .no | .unknown => .unknown | .disputed => .disputed

def MaterialState.absentEvidence : MaterialState → Evidence
  | .absent => .yes | .belongs .. => .no | .unknown => .unknown | .disputed => .disputed

def MaterialState.isWellFormed : MaterialState → Bool
  | .belongs holder content => !holder.isEmpty && !content.isEmpty | _ => true

def BookState.mismatches (book : BookState) (material : MaterialState) : Evidence :=
  match book, material with
  | .disputed, _ | _, .disputed => .disputed
  | .unknown, _ | _, .unknown => .unknown
  | .entered actualHolder bookContent, .belongs holder content =>
    if actualHolder == holder && bookContent == content then .no else .yes
  | .entered .., .absent | .deleted, .belongs .. | .notRecorded, .belongs .. => .yes
  | .deleted, .absent | .notRecorded, .absent => .no

structure MaterialPosition where
  subject : Subject
  stateAt : Tick
  state : MaterialState
  establishedUnderSubstantiveLaw : Evidence := .unknown
  deriving Repr

def MaterialPosition.guard (p : MaterialPosition) (b : BookSnapshot) (time : Tick) (source : String) : Guard := .all [
  .check "Materielle Rechtslage ist demselben Gegenstand und Bewertungszeitpunkt zugeordnet"
    (p.subject == b.subject && p.stateAt == time && p.state.isWellFormed),
  .fact "Materielle Rechtslage für den bezeichneten Gegenstand ist selbständig festgestellt"
    p.establishedUnderSubstantiveLaw [source],
  .fact "Buchinhalt und selbständig belegte materielle Rechtslage weichen voneinander ab"
    (b.state.mismatches p.state) [source]]

def rebuttedPresumptionRule (b : BookSnapshot) (p : MaterialPosition) (counterproof : Evidence)
    (time : Tick) : Branch String :=
  let source := match b.state with | .deleted => deletedSource | _ => registeredSource
  finding "land-presumption-rebutted" [source] b.subject.id
    "Die Abweichung von der gesetzlichen Vermutung ist durch einen verfahrensrechtlich genügenden Gegenbeweis festgestellt."
    (.all [b.guard time source, p.guard b time source,
      .check "Eingetragenes oder gelöschtes Recht unterliegt der gesetzlichen Vermutung" b.subject.isRight,
      .any [.fact "Das Recht ist eingetragen" b.state.enteredEvidence [source],
        .fact "Das Recht ist gelöscht" b.state.deletedEvidence [source]],
      .fact "Der erforderliche Gegenbeweis gegen die gesetzliche Vermutung ist im konkreten Verfahren gelungen"
        counterproof [source]])

inductive CorrectionGround where
  | missingRight | incorrectlyEnteredRight | nonexistentBurden | nonexistentRestriction
  deriving Repr

structure CorrectionCase where
  book : BookSnapshot
  material : MaterialPosition
  claimant : String
  respondent : String
  ground : CorrectionGround
  recordedEntryIsBurden : Evidence := .unknown
  claimantAffectedByRecordedBurden : Evidence := .unknown
  restrictionOf892Kind : Evidence := .unknown
  respondentRightAffectedByCorrection : Evidence := .unknown
  asOf : Tick
  deriving Repr

def CorrectionCase.claimantEntitled (f : CorrectionCase) : Guard :=
  let subject := f.book.subject
  let right := f.material.state
  let entered : Guard := .fact "Eintrag des konkret bezeichneten Gegenstands" f.book.state.enteredEvidence [correctionSource]
  let held : Guard := .fact "Das materiell bestehende Recht steht dem Anspruchsteller zu" (right.heldBy f.claimant) [correctionSource]
  let affected : Guard := .fact "Das Recht des Anspruchstellers ist durch den konkret falschen Eintrag beeinträchtigt"
    f.claimantAffectedByRecordedBurden [correctionSource]
  let noRight : Guard := .fact "Bezeichnete Belastung oder Beschränkung besteht materiell nicht"
    right.absentEvidence [correctionSource]
  match f.ground with
  | .missingRight => .all [.check "Bezeichneter Gegenstand ist ein dingliches Recht" subject.isRight,
      .deny entered, held]
  | .incorrectlyEnteredRight => .all [.check "Bezeichneter Gegenstand ist ein dingliches Recht" subject.isRight,
      entered, held]
  | .nonexistentBurden => .all [.check "Bezeichneter Gegenstand ist ein dingliches Recht" subject.isRight,
      .fact "Eintrag betrifft eine Belastung des Grundstücks oder Rechts" f.recordedEntryIsBurden [correctionSource],
      entered, noRight, affected]
  | .nonexistentRestriction => .all [.check "Buchstand betrifft eine personenbezogene Verfügungsbeschränkung"
      (match subject with | .restriction .. => true | _ => false), entered, noRight, affected,
      .fact "Die dem Buch nach ausgewiesene Beschränkung ist von der in § 892 Abs. 1 bezeichneten Art"
        f.restrictionOf892Kind [correctionSource]]

def correctionClaimRule (f : CorrectionCase) : Branch String :=
  finding "land-correction-consent" [correctionSource] f.book.subject.id
    s!"{f.claimant} kann von {f.respondent} die Zustimmung zur bezeichneten Berichtigung verlangen."
    (.all [f.book.guard f.asOf correctionSource, f.material.guard f.book f.asOf correctionSource,
      .check "Anspruchsteller und Gegner der konkret bezeichneten Berichtigung sind bestimmt"
        (!f.claimant.isEmpty && !f.respondent.isEmpty && f.claimant != f.respondent),
      f.claimantEntitled,
      .fact "Die Rechtsposition des bezeichneten Gegners ist durch genau diese Berichtigung betroffen"
        f.respondentRightAffectedByCorrection [correctionSource]])

private def asOf : Tick := 20

private def occurred (name : String) (time : Tick) : Occurrence := ⟨name, time, .yes⟩

private def closed (event : α) : Record α := ⟨some event, .yes⟩

private def absent : Record α := ⟨none, .yes⟩

private def unresolved (b : Branch String) : Bool := !b.supported && !b.guard.established false

private def consolidation : Consolidation :=
  ⟨"Grundstück P", "Dienstbarkeit R", "O", "R", "O", .ownerAcquiresRight, occurred "Erwerb" 8, .yes, .yes⟩

private def reverseConsolidation : Consolidation :=
  { consolidation with purchaser := "R", direction := .rightHolderAcquiresLand }

private def reorganization (operation : Reorganization) : ReorganizationFacts := {
  id := "Grundbuchvorgang P/Q"
  owner := "O"
  registry := "Grundbuchamt G"
  operation
  ownersAtEntry := operation.parcels.map (⟨·, "O", .yes⟩)
  entry := closed ⟨occurred "Organisationsakt eingetragen" 9, "Grundbuchvorgang P/Q", "Grundbuchamt G", operation, .yes⟩
  arrangedByOwner := .yes
  compliesWithGBO := .yes
  asOf
}

private def union : ReorganizationFacts := reorganization (.union ["P", "Q", "T"] "U")

private def attribution : ReorganizationFacts := reorganization (.attribution "P" "Q")

private def ownership : Subject := .landRight "Grundstück P" "Eigentum"

private def mortgage : Subject := .landRight "Grundstück P" "Grundschuld R"

private def restriction : Subject := .restriction "Grundstück P" "Eigentum" "Beschränkung S" "D"

private def bookAt (subject : Subject) (state : BookState) (time : Tick) : BookSnapshot :=
  ⟨subject, "Grundbuchamt G", occurred "Buchstand" time, time, state, .yes⟩

private def booked : BookSnapshot := bookAt ownership (.entered "V" "Eigentum zu 1/1") asOf

private def deleted : BookSnapshot := bookAt mortgage .deleted asOf

private def settledOwner : MaterialPosition := ⟨ownership, asOf, .belongs "O" "Eigentum zu 1/1", .yes⟩

private def materialMortgage : MaterialPosition := ⟨mortgage, asOf, .belongs "O" "Grundschuld R", .yes⟩

private def reliance : Reliance := {
  id := "Erwerb K"
  person := "K"
  book := bookAt ownership (.entered "V" "Eigentum zu 1/1") 15
  completion := occurred "Vollzug des Erwerbs" 15
  coveredBookContent := .yes
  objections := absent
  knowledge := [⟨ownership, "K", .inaccuracy, 10, .no⟩, ⟨ownership, "K", .inaccuracy, 12, .yes⟩,
    ⟨ownership, "K", .inaccuracy, 15, .yes⟩, ⟨restriction, "K", .restriction, 10, .no⟩]
  asOf
}

private def filing : RegistrationApplication := ⟨occurred "Antrag" 10, reliance.id, reliance.book.registry, .yes⟩

private def agreement (time : Tick) : RequiredAgreement := ⟨occurred "Dingliche Einigung" time, reliance.id, .yes⟩

private def acquisition : Acquisition := {
  reliance
  acquired := ownership
  mode := .legalTransaction
  timing := .registration (closed filing) (.required (closed (agreement 8)))
  relevantBookPosition := .yes
  independentPartiesInTransaction := .yes
  otherwiseComplete := .yes
}

private def lateAgreement : Acquisition :=
  { acquisition with timing := .registration (closed filing) (.required (closed (agreement 12))) }

private def objection (time : Tick) (subject : Subject := ownership) : ObjectionEntry :=
  ⟨subject, reliance.book.registry, occurred "Widerspruch eingetragen" time, .yes⟩

private def withObjection : Acquisition :=
  { acquisition with reliance := { reliance with objections := closed (objection 14) } }

private def knowledgeOpen : Acquisition :=
  { acquisition with reliance := { reliance with knowledge := [⟨ownership, "K", .inaccuracy, 15, .yes⟩] } }

private def contradiction : Acquisition :=
  { acquisition with reliance := { reliance with knowledge := ⟨ownership, "K", .inaccuracy, 10, .yes⟩ :: reliance.knowledge } }

private def lateObjection : Acquisition :=
  { acquisition with reliance := { reliance with objections := closed { objection 17 with stillEffectiveAtCompletion := .no } } }

private def invisibleRestriction : RestrictionCase := ⟨acquisition, restriction, .yes, .no⟩

private def visibleRestriction : RestrictionCase := { invisibleRestriction with visibleAtCompletion := .yes }

private def knownRestriction : RestrictionCase :=
  { invisibleRestriction with acquisition := { acquisition with reliance := { reliance with knowledge :=
    [⟨restriction, "K", .restriction, 10, .yes⟩, ⟨ownership, "K", .inaccuracy, 10, .no⟩] } } }

private def operative : Reliance := {
  id := "Leistung oder Verfügung L"
  person := "Z"
  book := bookAt mortgage (.entered "V" "Grundschuld R") 15
  completion := occurred "Leistung oder Verfügung vollendet" 15
  coveredBookContent := .yes
  objections := absent
  knowledge := [⟨mortgage, "Z", .inaccuracy, 10, .no⟩, ⟨mortgage, "Z", .inaccuracy, 15, .no⟩]
  asOf
}

private def performance : PerformanceCase := ⟨operative, "V", .yes, .yes⟩

private def otherDisposition : OtherDisposition :=
  ⟨operative, "V", .registration (closed { filing with matter := operative.id }) .notRequired, .yes, .yes, .yes⟩

private def mortgageRestriction : Subject := .restriction "Grundstück P" "Grundschuld R" "Beschränkung N" "D"

private def performanceRestriction : AnalogueRestriction :=
  ⟨.payment { performance with reliance := { operative with
      knowledge := ⟨mortgageRestriction, "Z", .restriction, 15, .yes⟩ :: operative.knowledge } },
    mortgageRestriction, .yes, .yes, .no⟩

private def otherRestriction : AnalogueRestriction :=
  ⟨.otherDisposition { otherDisposition with reliance := { operative with
      knowledge := ⟨mortgageRestriction, "Z", .restriction, 10, .no⟩ :: operative.knowledge } },
    mortgageRestriction, .yes, .yes, .no⟩

private def correctOwner : CorrectionCase := {
  book := booked
  material := settledOwner
  claimant := "O"
  respondent := "V"
  ground := .incorrectlyEnteredRight
  respondentRightAffectedByCorrection := .yes
  asOf
}

private def missingRight : CorrectionCase :=
  { correctOwner with book := bookAt ownership .notRecorded asOf, ground := .missingRight }

private def phantomBurden : CorrectionCase := {
  correctOwner with
  book := bookAt mortgage (.entered "V" "Grundschuld R") asOf
  material := ⟨mortgage, asOf, .absent, .yes⟩
  ground := .nonexistentBurden
  recordedEntryIsBurden := .yes
  claimantAffectedByRecordedBurden := .yes
}

private def phantomRestriction : CorrectionCase := {
  correctOwner with
  book := bookAt restriction (.entered "D" "Beschränkung zugunsten D") asOf
  material := ⟨restriction, asOf, .absent, .yes⟩
  respondent := "D"
  ground := .nonexistentRestriction
  restrictionOf892Kind := .yes
  claimantAffectedByRecordedBurden := .yes
}

theorem consolidationCases :
    (consolidationRule consolidation asOf).supported = true ∧
    (consolidationRule reverseConsolidation asOf).supported = true ∧
    (consolidationRule { consolidation with purchaser := "D" } asOf).guard.established false = true ∧
    unresolved (consolidationRule { consolidation with effectiveAcquisition := .unknown } asOf) = true := by decide

theorem reorganizationCases :
    (unificationRule union).supported = true ∧
    (unificationRule { union with entry := closed ⟨occurred "Vereinigung" 9, union.id, union.registry,
      .union ["T", "Q", "P"] "U", .yes⟩ }).supported = true ∧
    (unificationRule { union with entry := absent }).guard.established false = true ∧
    unresolved (unificationRule { union with compliesWithGBO := .unknown }) = true ∧
    (attributionRule attribution).supported = true ∧
    (attributionRule { attribution with ownersAtEntry := [⟨"P", "O", .yes⟩, ⟨"Q", "O", .no⟩] }).guard.established false = true ∧
    (attributionRule { attribution with entry := closed ⟨occurred "Zuschreibung" 9, attribution.id,
      attribution.registry, .attribution "Q" "P", .yes⟩ }).guard.established false = true ∧
    (unificationRule attribution).guard.established false = true := by decide

theorem presumptionCases :
    (registeredPresumptionRule booked asOf).supported = true ∧
    (deletedPresumptionRule deleted asOf).supported = true ∧
    (deletedPresumptionRule { deleted with state := .notRecorded } asOf).guard.established false = true ∧
    unresolved (registeredPresumptionRule { booked with state := .unknown } asOf) = true ∧
    (rebuttedPresumptionRule booked settledOwner .yes asOf).supported = true ∧
    (rebuttedPresumptionRule deleted materialMortgage .yes asOf).supported = true ∧
    unresolved (rebuttedPresumptionRule booked settledOwner .unknown asOf) = true := by decide

theorem laterAgreementSetsCandidate (u : Reliance) (a : RegistrationApplication) (e : RequiredAgreement)
    (order : a.observation.atTime ≤ e.observation.atTime) :
    ((AcquisitionTiming.registration (closed a) (.required (closed e))).clock u).time = some e.observation.atTime := by
  change some (max a.observation.atTime e.observation.atTime) = some e.observation.atTime
  rw [Nat.max_eq_right order]

theorem acquisitionClockCases :
    (knowledgeTimeRule acquisition).eventAt = some 10 ∧ (knowledgeTimeRule lateAgreement).eventAt = some 12 ∧
    (acquisitionGoodFaithRule acquisition).supported = true ∧
    (acquisitionGoodFaithRule lateAgreement).guard.established false = true ∧
    (knowledgeExceptionRule lateAgreement).supported = true ∧
    (acquisitionGoodFaithRule withObjection).guard.established false = true ∧
    (objectionExceptionRule withObjection).supported = true ∧
    (acquisitionGoodFaithRule lateObjection).supported = true ∧
    (acquisitionGoodFaithRule { acquisition with reliance := { reliance with objections := closed (objection 14 mortgage) } }).supported = true ∧
    unresolved (acquisitionGoodFaithRule knowledgeOpen) = true ∧
    unresolved (acquisitionGoodFaithRule contradiction) = true ∧
    (acquisitionGoodFaithRule { acquisition with mode := .outsideLegalTransactions }).guard.established false = true ∧
    unresolved (acquisitionGoodFaithRule { acquisition with timing := .registration {} (.required (closed (agreement 8))) }) = true := by decide

theorem restrictionCases :
    (restrictiveEffectRule visibleRestriction).supported = true ∧
    (restrictiveEffectRule knownRestriction).supported = true ∧
    (hiddenRestrictionRule invisibleRestriction).supported = true ∧
    (restrictiveEffectRule invisibleRestriction).guard.established false = true ∧
    (acquisitionGoodFaithRule knownRestriction.acquisition).supported = true ∧
    unresolved (hiddenRestrictionRule { invisibleRestriction with visibleAtCompletion := .unknown }) = true ∧
    (restrictiveEffectRule { visibleRestriction with appliesToRegisteredRightForPerson := .no }).guard.established false = true := by decide

theorem otherFaithCases :
    (performanceGoodFaithRule performance).supported = true ∧
    (performanceGoodFaithRule { performance with recipient := "D" }).guard.established false = true ∧
    (performanceGoodFaithRule { performance with actuallyPerformed := .no }).guard.established false = true ∧
    (performanceGoodFaithRule { performance with reliance := { operative with
      knowledge := [⟨mortgage, "Z", .inaccuracy, 10, .no⟩, ⟨mortgage, "Z", .inaccuracy, 15, .yes⟩] } }).guard.established false = true ∧
    unresolved (performanceGoodFaithRule { performance with reliance := { operative with knowledge := [] } }) = true ∧
    (otherDispositionGoodFaithRule otherDisposition).supported = true ∧
    (otherDispositionGoodFaithRule { otherDisposition with outsideAcquisitionUnder892 := .no }).guard.established false = true ∧
    (otherDispositionGoodFaithRule { otherDisposition with legalTransactionWithDisposition := .no }).guard.established false = true ∧
    (analogueRestrictionRule performanceRestriction true).supported = true ∧
    (analogueRestrictionRule otherRestriction false).supported = true := by decide

theorem correctionCases :
    (correctionClaimRule correctOwner).supported = true ∧
    (correctionClaimRule missingRight).supported = true ∧
    (correctionClaimRule phantomBurden).supported = true ∧
    (correctionClaimRule phantomRestriction).supported = true ∧
    (correctionClaimRule { correctOwner with respondent := "D", respondentRightAffectedByCorrection := .no }).guard.established false = true ∧
    (correctionClaimRule { correctOwner with material := { settledOwner with state := .belongs "V" "Eigentum zu 1/1" } }).guard.established false = true ∧
    unresolved (correctionClaimRule { correctOwner with material := { settledOwner with
      state := .unknown, establishedUnderSubstantiveLaw := .unknown } }) = true := by decide

private def demo (id description : String) (findings : List (Branch String)) : PackageCase :=
  { id, description, findings, asOf := some asOf }

private def consolidationDemo (id description : String) (facts : Consolidation) : PackageCase :=
  demo id description [consolidationRule facts asOf]

private def restructureDemo (id description : String) (facts : ReorganizationFacts) : PackageCase :=
  demo id description [unificationRule facts, attributionRule facts]

private def acquisitionDemo (id description : String) (facts : Acquisition) : PackageCase :=
  demo id description [acquisitionGoodFaithRule facts, objectionExceptionRule facts,
    knowledgeExceptionRule facts, knowledgeTimeRule facts]

private def restrictionDemo (id description : String) (facts : RestrictionCase) : PackageCase :=
  demo id description [restrictiveEffectRule facts, hiddenRestrictionRule facts, acquisitionGoodFaithRule facts.acquisition]

private def propertyCases : List PackageCase := [
  consolidationDemo "GBV-KONFUSION-EIGENTUEMER" "O ist bereits Eigentümer von P. O erwirbt die bisher dem R zustehende Dienstbarkeit an P."
    consolidation,
  consolidationDemo "GBV-KONFUSION-BERECHTIGTER" "R steht die Dienstbarkeit am fremden P zu. R erwirbt das Eigentum an P."
    reverseConsolidation,
  consolidationDemo "GBV-KONFUSION-FREMDE-PERSON" "D erwirbt die Dienstbarkeit. Eigentümer von P bleibt ausdrücklich O."
    { consolidation with purchaser := "D" },
  consolidationDemo "GBV-KONFUSION-OFFEN" "Ob der Erwerb der Dienstbarkeit durch den bisherigen Eigentümer wirksam wurde, bleibt offen."
    { consolidation with effectiveAcquisition := .unknown },
  restructureDemo "GBV-VEREINIGUNG" "O ist Eigentümer aller drei Grundstücke. O lässt sie als ein Grundstück U eintragen."
    union,
  restructureDemo "GBV-VEREINIGUNG-NUR-ANTRAG" "O veranlasst die Vereinigung der Grundstücke. Eine passende Eintragung fehlt nachweislich."
    { union with entry := absent },
  restructureDemo "GBV-VEREINIGUNG-GBO-OFFEN" "Die registerverfahrensrechtlichen Voraussetzungen der bezeichneten Vereinigung sind offen."
    { union with compliesWithGBO := .unknown },
  restructureDemo "GBV-ZUSCHREIBUNG" "O ist Eigentümer von P und Q. P ist als Bestandteil des Hauptgrundstücks Q zugeschrieben."
    attribution,
  restructureDemo "GBV-ZUSCHREIBUNG-EIGENTUM-FEHLT" "Der Antragsteller O ist Eigentümer von P. Er ist nachweislich nicht Eigentümer des Hauptgrundstücks Q."
    { attribution with ownersAtEntry := [⟨"P", "O", .yes⟩, ⟨"Q", "O", .no⟩] },
  restructureDemo "GBV-ZUSCHREIBUNG-RICHTUNG-FALSCH" "Die Akte belegt allein eine Zuschreibung von Q zu P. Geprüft wird die entgegengesetzte Richtung."
    { attribution with entry := closed ⟨occurred "Zuschreibung" 9, attribution.id, attribution.registry, .attribution "Q" "P", .yes⟩ },
  demo "GBV-VERMUTUNG-EINTRAG" "Für V ist Eigentum an P eingetragen. Zur wirklichen Rechtslage ist in diesem Fall kein Gegenbeweis festgestellt."
    [registeredPresumptionRule booked asOf],
  demo "GBV-VERMUTUNG-LOESCHUNG" "Die bislang eingetragene Grundschuld R ist gelöscht."
    [deletedPresumptionRule deleted asOf],
  demo "GBV-VERMUTUNG-NIE-EINGETRAGEN" "Das Recht ist im geprüften Buchstand nicht aufgeführt. Eine Löschung eines zuvor eingetragenen Rechts fehlt nachweislich."
    [deletedPresumptionRule { deleted with state := .notRecorded } asOf],
  demo "GBV-VERMUTUNG-GEGENBEWEIS" "V ist eingetragen. O weist als gesonderte Fallprämisse sein materielles Eigentum im erforderlichen Verfahren nach."
    [registeredPresumptionRule booked asOf, rebuttedPresumptionRule booked settledOwner .yes asOf],
  demo "GBV-VERMUTUNG-LOESCHUNG-GEGENBEWEIS" "Die Grundschuld ist gelöscht. O hat ihr materielles Fortbestehen im erforderlichen Verfahren nachgewiesen."
    [deletedPresumptionRule deleted asOf, rebuttedPresumptionRule deleted materialMortgage .yes asOf],
  demo "GBV-VERMUTUNG-BUCHSTAND-OFFEN" "Es bleibt offen, ob das bezeichnete Recht für V eingetragen oder gelöscht wurde."
    [registeredPresumptionRule { booked with state := .unknown } asOf, deletedPresumptionRule { deleted with state := .unknown } asOf]]

private def publicFaithCases : List PackageCase := [
  acquisitionDemo "GBV-GUTGLAUBE-ANTRAG" "Einigung zu t=8, Antrag zu t=10, Vollzug zu t=15. K kennt die Unrichtigkeit erst nach dem für diesen Erwerb maßgeblichen Zeitpunkt."
    acquisition,
  acquisitionDemo "GBV-GUTGLAUBE-EINIGUNG-SPAETER" "Antrag zu t=10, Einigung zu t=12, Vollzug zu t=15. K kennt die Unrichtigkeit bei der Einigung."
    lateAgreement,
  acquisitionDemo "GBV-GUTGLAUBE-WIDERSPRUCH" "K kennt die Unrichtigkeit beim Antrag zu t=10 nicht. Der einschlägige Widerspruch ist zu t=14 eingetragen und beim Vollzug zu t=15 wirksam."
    withObjection,
  acquisitionDemo "GBV-GUTGLAUBE-WIDERSPRUCH-SPAETER" "Der einschlägige Widerspruch ist erst zu t=17 und damit nach Vollzug zu t=15 eingetragen."
    lateObjection,
  acquisitionDemo "GBV-GUTGLAUBE-WIDERSPRUCH-FREMD" "Der eingetragene Widerspruch betrifft ausschließlich die Grundschuld R. Geprüft wird das als Eigentum ausgewiesene Recht."
    { acquisition with reliance := { reliance with objections := closed (objection 14 mortgage) } },
  acquisitionDemo "GBV-GUTGLAUBE-KENNTNIS-OFFEN" "K kennt die Unrichtigkeit beim Vollzug zu t=15. Seine Kenntnis zum maßgeblichen Antrag zu t=10 bleibt offen."
    knowledgeOpen,
  acquisitionDemo "GBV-GUTGLAUBE-KENNTNIS-WIDERSPRUCH" "Für dieselbe Kenntnisfrage der Person K bei t=10 liegen ein bejahender und ein verneinender Beleg vor."
    contradiction,
  acquisitionDemo "GBV-GUTGLAUBE-KEIN-RECHTSGESCHAEFT" "Das Recht wurde aufgrund einer festgestellten Erbfolge erworben. Ein rechtsgeschäftlicher Erwerb liegt nicht vor."
    { acquisition with mode := .outsideLegalTransactions },
  acquisitionDemo "GBV-GUTGLAUBE-ANTRAG-OFFEN" "Die dingliche Einigung steht fest. Ob und wann der maßgebliche Eintragungsantrag gestellt wurde, bleibt offen."
    { acquisition with timing := .registration {} (.required (closed (agreement 8))) },
  acquisitionDemo "GBV-GUTGLAUBE-RECHT-AM-RECHT" "K erwirbt rechtsgeschäftlich ein Recht an der Grundschuld R. Ihr bezeichneter Grundbuchinhalt ist für K rechtlich maßgeblich."
    { acquisition with
      acquired := .rightOnLandRight "Grundstück P" "Grundschuld R" "Recht K an R"
      reliance := { reliance with
        book := bookAt mortgage (.entered "V" "Grundschuld R") 15
        knowledge := [⟨mortgage, "K", .inaccuracy, 10, .no⟩] } },
  restrictionDemo "GBV-BESCHRAENKUNG-SICHTBAR" "Die zugunsten D bestehende Beschränkung ist beim Vollzug im Grundbuch ersichtlich. K kannte sie beim maßgeblichen Antrag nicht."
    visibleRestriction,
  restrictionDemo "GBV-BESCHRAENKUNG-BEKANNT" "Die Beschränkung zugunsten D ist im Grundbuch nicht ersichtlich. K kennt die konkrete Beschränkung zum maßgeblichen Zeitpunkt."
    knownRestriction,
  restrictionDemo "GBV-BESCHRAENKUNG-VERBORGEN" "Die personenbezogene Beschränkung besteht. Sie ist beim Vollzug im Grundbuch nicht ersichtlich und K kennt sie zum maßgeblichen Zeitpunkt nicht."
    invisibleRestriction,
  restrictionDemo "GBV-BESCHRAENKUNG-OFFEN" "K kennt die konkrete Beschränkung zum maßgeblichen Zeitpunkt nicht. Ob sie im Grundbuch ersichtlich war, bleibt offen."
    { invisibleRestriction with visibleAtCompletion := .unknown },
  restrictionDemo "GBV-BESCHRAENKUNG-ART-FREMD" "Der Eingriff ist eine allgemeine Beschränkung. Eine Beschränkung zugunsten einer bestimmten Person ist ausdrücklich ausgeschlossen."
    { visibleRestriction with appliesToRegisteredRightForPerson := .no }]

private def otherAndCorrectionCases : List PackageCase := [
  demo "GBV-LEISTUNG-AN-EINGETRAGENEN" "Z bewirkt die bezeichnete Leistung auf die eingetragene Grundschuld bei V. Seine fehlende Kenntnis zum Leistungszeitpunkt ist festgestellt."
    [performanceGoodFaithRule performance],
  demo "GBV-LEISTUNG-ANDERER-EMPFAENGER" "Z leistet auf die bezeichnete Grundschuld an D. Für das Recht ist allein V eingetragen."
    [performanceGoodFaithRule { performance with recipient := "D" }],
  demo "GBV-LEISTUNG-NUR-VERSPROCHEN" "Z hat die Leistung auf das eingetragene Recht nur zugesagt. Eine bewirkte Leistung fehlt nachweislich."
    [performanceGoodFaithRule { performance with actuallyPerformed := .no }],
  demo "GBV-LEISTUNG-KENNTNIS-BEI-LEISTUNG" "Z kannte die Unrichtigkeit früher nicht, kennt sie aber bei Bewirkung der Leistung."
    [performanceGoodFaithRule { performance with reliance := { operative with
      knowledge := [⟨mortgage, "Z", .inaccuracy, 10, .no⟩, ⟨mortgage, "Z", .inaccuracy, 15, .yes⟩] } }],
  demo "GBV-LEISTUNG-KENNTNIS-OFFEN" "Die Leistung ist erfolgt. Ob Z die Unrichtigkeit bei Bewirkung kannte, bleibt offen."
    [performanceGoodFaithRule { performance with reliance := { operative with knowledge := [] } }],
  demo "GBV-LEISTUNG-BESCHRAENKUNG" "Die personenbezogene Beschränkung über R ist für die Leistung rechtlich einschlägig. Sie ist im Buch nicht ersichtlich, Z kennt sie aber bei Bewirkung der Leistung."
    [analogueRestrictionRule performanceRestriction true],
  demo "GBV-SONSTIGE-VERFUEGUNG" "V ist für die Grundschuld R eingetragen. Das bezeichnete Rechtsgeschäft mit Z betrifft ihre Aufhebung. Es enthält nach der Fallprämisse die vollzogene Verfügung über R und fällt außerhalb des Erwerbstatbestands des § 892."
    [otherDispositionGoodFaithRule otherDisposition],
  demo "GBV-SONSTIGE-VERFUEGUNG-ERWERB" "Das bezeichnete Geschäft ist nach der Fallprämisse bereits ein Rechtserwerb nach § 892."
    [otherDispositionGoodFaithRule { otherDisposition with outsideAcquisitionUnder892 := .no }],
  demo "GBV-SONSTIGE-VERFUEGUNG-NUR-VERPFLICHTUNG" "Das Geschäft betrifft das eingetragene Recht, enthält aber nachweislich bloß eine Verpflichtung und keine Verfügung."
    [otherDispositionGoodFaithRule { otherDisposition with legalTransactionWithDisposition := .no }],
  demo "GBV-SONSTIGE-VERFUEGUNG-BESCHRAENKUNG" "Die personenbezogene Beschränkung ist für das konkret vollzogene sonstige Verfügungsgeschäft einschlägig. Sie ist im Buch nicht ersichtlich und Z kennt sie beim rechtlich maßgeblichen Antrag nicht."
    [analogueRestrictionRule otherRestriction false],
  demo "GBV-BERICHTIGUNG-EIGENTUEMER" "V ist als Eigentümer eingetragen. O ist materiell als Eigentümer festgestellt. Die bezeichnete Änderung betrifft Vs Recht."
    [registeredPresumptionRule booked asOf, rebuttedPresumptionRule booked settledOwner .yes asOf,
      correctionClaimRule correctOwner],
  demo "GBV-BERICHTIGUNG-BEZEICHNUNG" "O ist mit einem abweichenden Rechtsinhalt eingetragen. Sein materiell bestehendes Recht hat den gesondert festgestellten anderen Inhalt. Das Recht des H ist von der Berichtigung betroffen."
    [correctionClaimRule { correctOwner with book := bookAt ownership (.entered "O" "Eigentum zu 1/2") asOf, respondent := "H" }],
  demo "GBV-BERICHTIGUNG-RECHT-FEHLT" "Os materiell bestehendes Recht fehlt im Grundbuch. V ist durch die konkret beantragte Eintragung nach der Fallprämisse in seinem Recht betroffen."
    [correctionClaimRule missingRight],
  demo "GBV-BERICHTIGUNG-BELASTUNG" "Os Eigentum ist durch die eingetragene Grundschuld des V beeinträchtigt. Die Grundschuld besteht materiell nachweislich nicht."
    [correctionClaimRule phantomBurden],
  demo "GBV-BERICHTIGUNG-BESCHRAENKUNG" "Os Recht ist durch eine eingetragene personenbezogene Beschränkung zugunsten D beeinträchtigt. Die konkrete Beschränkung besteht materiell nachweislich nicht."
    [correctionClaimRule phantomRestriction],
  demo "GBV-BERICHTIGUNG-GEGNER-FALSCH" "Die Grundbuchabweichung steht fest. Ds Recht wird durch die verlangte Berichtigung nachweislich nicht betroffen."
    [correctionClaimRule { correctOwner with respondent := "D", respondentRightAffectedByCorrection := .no }],
  demo "GBV-BERICHTIGUNG-UEBEREINSTIMMUNG" "Die Eintragung des V als Eigentümer stimmt mit der selbständig festgestellten materiellen Rechtslage überein."
    [correctionClaimRule { correctOwner with material := { settledOwner with state := .belongs "V" "Eigentum zu 1/1" } }],
  demo "GBV-BERICHTIGUNG-MATERIELL-OFFEN" "V ist im Grundbuch eingetragen. Die wirkliche Rechtslage und damit die behauptete Abweichung bleiben mangels Feststellungen offen."
    [registeredPresumptionRule booked asOf, correctionClaimRule { correctOwner with material := { settledOwner with
      state := .unknown, establishedUnderSubstantiveLaw := .unknown } }]]

def package : Package := {
  id := "land-register-presumptions"
  title := "Grundbuchvermutung, Gutglaubensschutz und Berichtigung (§§ 889–894 BGB)"
  cases := propertyCases ++ publicFaithCases ++ otherAndCorrectionCases
}

end GermanLegalLean.BGB.LandRegisterPresumptions
