import GermanLegalLean.Statutes.BGB.LeaseObligationsAndRentReduction
import GermanLegalLean.Statutes.BGB.AssignmentDebtorProtection

namespace GermanLegalLean.BGB.LeaseEnforcementAndDuration

open LeaseObligationsAndRentReduction (LeaseRef LeaseContext)
open PerformanceBreach (Occurrence Record)
open Obligations (Datum)

abbrev injunctionSource := "bgb.541.1.landlord-may-seek-injunction-after-warning"
abbrev indefiniteSource := "bgb.542.1.1.either-party-may-terminate-indefinite-lease"
abbrev expirySource := "bgb.542.2.1.fixed-lease-ends-at-expiry"
abbrev earlierTerminationSource := "bgb.542.2.1.permitted-exercise-of-extraordinary-termination-before-expiry"
abbrev extensionSource := "bgb.542.2.2.effective-extension-prevents-expiry"

private def fact (source label : String) (value : Evidence) : Guard := .fact label value [source]
private def gap (source label : String) : Guard := fact source label .unknown
private def finding (id : String) (sources : List String) (subject description : String) (guard : Guard)
    (onset : Option Tick := none) : Branch String :=
  ⟨id,sources,subject,description,guard,if guard.established then onset else none⟩

structure MisuseRef where
  lease : LeaseRef
  id : String
  scope : String
  deriving BEq, Repr

structure Misuse where
  subject : MisuseRef
  user : String
  used : Occurrence
  legallyContraryToThisLease : Evidence := .unknown
  legallyAttributableToTenantAsOwnUse : Evidence := .unknown
  deriving Repr

def Misuse.qualifies (m : Misuse) (l : LeaseContext) (time : Tick) : Guard := .all [
  l.during m.used.atTime injunctionSource,
  .check "Gebrauchsvorgang, Nutzungsumfang und Nutzer dieser Mietsache sind im bezeichneten Vertrag zugeordnet"
    (m.subject.lease == l.key && !m.subject.id.isEmpty && !m.subject.scope.isEmpty && !m.user.isEmpty &&
      !m.used.name.isEmpty && time ≤ l.asOf),
  m.used.observed time "Tatsächlich festgestellter Gebrauch" [injunctionSource],
  fact injunctionSource "Die konkret bezeichnete Ausübung des Gebrauchs ist nach dem Mietvertrag vertragswidrig"
    m.legallyContraryToThisLease,
  fact injunctionSource "Der konkrete vertragswidrige Gebrauch ist dem Mieter rechtlich als sein Gebrauch zugeordnet"
    m.legallyAttributableToTenantAsOwnUse]

structure ConcernsWarning where
  subject : MisuseRef
  byLandlord : String
  addressedTo : String
  delivered : Occurrence
  actuallyWarnsAgainstThisUse : Evidence := .unknown
  communicatedAfterBreachAtSameTick : Evidence := .unknown
  deriving Repr

def ConcernsWarning.applies (w : ConcernsWarning) (l : LeaseContext) (first after : Misuse)
    (useAfterWarningAtSameTick : Evidence) : Guard := .all [
  .check "Die Abmahnung des Vermieters ist auf genau diesen Gebrauch und den Mieter gerichtet"
    (w.subject == first.subject && w.subject == after.subject && w.byLandlord == l.key.landlord &&
      w.addressedTo == l.key.tenant && !w.delivered.name.isEmpty),
  w.delivered.observed after.used.atTime "Abmahnung ist diesem Mieter tatsächlich zugegangen" [injunctionSource],
  l.contract w.delivered.atTime injunctionSource,
  fact injunctionSource "Der Mieter wurde wegen dieses rechtswidrigen Gebrauchs rechtlich einschlägig abgemahnt"
    w.actuallyWarnsAgainstThisUse,
  AssignmentDebtorProtection.precedes first.used.atTime w.delivered.atTime w.communicatedAfterBreachAtSameTick
    "Abmahnung nimmt den bereits begonnenen vertragswidrigen Gebrauch in Bezug" injunctionSource,
  AssignmentDebtorProtection.precedes w.delivered.atTime after.used.atTime useAfterWarningAtSameTick
    "Der vertragswidrige Gebrauch wurde nach Zugang der einschlägigen Abmahnung fortgesetzt" injunctionSource]

structure ContinuedMisuse where
  lease : LeaseContext
  first : Misuse
  afterWarning : Misuse
  warning : Record ConcernsWarning := {}
  continuedSameUseDespiteWarning : Evidence := .unknown
  laterUseFollowedWarningAtSameTick : Evidence := .unknown
  deriving Repr

def ContinuedMisuse.injunction (r : ContinuedMisuse) (asOf : Tick) : Guard := .all [
  r.first.qualifies r.lease asOf,r.afterWarning.qualifies r.lease asOf,
  .check "Die beiden Feststellungen betreffen denselben konkreten vertragswidrigen Gebrauch"
    (r.first.subject == r.afterWarning.subject &&
      (r.first.used.atTime != r.afterWarning.used.atTime || r.first.used.name != r.afterWarning.used.name)),
  r.warning.guard "Einschlägige Abmahnung durch den Vermieter" [injunctionSource]
    (·.applies r.lease r.first r.afterWarning r.laterUseFollowedWarningAtSameTick),
  fact injunctionSource "Das spätere Verhalten ist rechtlich als Fortsetzung des konkret abgemahnten vertragswidrigen Gebrauchs festgestellt"
    r.continuedSameUseDespiteWarning]

def misuseInjunctionRule (r : ContinuedMisuse) (asOf : Tick) : Branch String :=
  finding "541-landlord-may-bring-action-to-enjoin-continued-misuse" [injunctionSource]
    (r.lease.key.subject ++ " · " ++ r.first.subject.scope)
    "Die festgestellte Fortsetzung trotz Abmahnung trägt die gesetzliche Grundlage für eine Unterlassungsklage wegen dieses Gebrauchs."
    (r.injunction asOf) (some r.afterWarning.used.atTime)

structure DurationRef where
  lease : LeaseRef
  formedAt : Tick
  termId : String
  deriving BEq, Repr

inductive DurationKind where
  | indefinite (legallyDetermined : Evidence)
  | fixed (endingAt : Datum Tick) (legallyDetermined : Evidence)
  | unknown | disputed
  deriving Repr

structure DurationFinding where
  ref : DurationRef
  becameApplicable : Occurrence
  kind : DurationKind
  legallyRelevantTermForThisLease : Evidence := .unknown
  deriving Repr

def DurationFinding.applies (r : DurationFinding) (l : LeaseContext) (asOf : Tick) (source : String) : Guard := .all [
  l.contract asOf source,
  .check "Rechtlich zu beurteilende Mietzeit ist der genauen Vertragsfassung und Entstehungszeit zugeordnet"
    (r.ref.lease == l.key && r.ref.formedAt == l.formation.atTime && !r.ref.termId.isEmpty &&
      !r.becameApplicable.name.isEmpty && l.formation.atTime ≤ r.becameApplicable.atTime),
  r.becameApplicable.observed asOf "Wirksamwerden der für genau diesen Mietvertrag bestimmten Dauer" [source],
  fact source "Die Vertragsdauer ist für diesen Vertrag in der konkret bezeichneten Regelung rechtlich bestimmt"
    r.legallyRelevantTermForThisLease]

def DurationFinding.indefinite (r : DurationFinding) (l : LeaseContext) (asOf : Tick) : Guard := .all [
  r.applies l asOf indefiniteSource,
  match r.kind with
  | .indefinite proven => fact indefiniteSource "Die Mietzeit ist rechtlich unbestimmt" proven
  | .fixed _ proven => fact indefiniteSource "Die Einordnung als unbestimmte Mietzeit ist für dieselbe Dauer geprüft"
      (absentEvidence proven)
  | .unknown => gap indefiniteSource "Rechtliche Dauer des Mietverhältnisses"
  | .disputed => fact indefiniteSource "Bestimmtheit der Mietdauer ist streitig" .disputed]

def DurationFinding.endingKnown (r : DurationFinding) (l : LeaseContext) (asOf : Tick) : Guard := .all [
  r.applies l asOf expirySource,
  match r.kind with
  | .fixed t proven => .all [fact expirySource "Die Mietzeit ist rechtlich auf bestimmte Zeit begrenzt" proven,
      t.checked "Nach dem konkret einschlägigen Mietvertrag rechtlich bestimmtes Ende der vereinbarten Zeit" [expirySource] fun ends =>
        .check "Vorgesehenes Ende folgt auf das Wirksamwerden der bezeichneten Vertragsdauer" (r.becameApplicable.atTime < ends)]
  | .indefinite proven => fact expirySource "Ein rechtlich maßgebliches Ende aus einer bestimmten Mietzeit ist möglich"
      (absentEvidence proven)
  | .unknown => gap expirySource "Rechtliche Dauer des Mietverhältnisses und vertraglicher Endzeitpunkt"
  | .disputed => fact expirySource "Mietzeit und vertraglicher Endzeitpunkt sind streitig" .disputed]

def DurationFinding.endingAt? (r : DurationFinding) : Option Tick := match r.kind with
  | .fixed t _ => t.value?
  | _ => none

inductive LeaseParty where
  | landlord | tenant
  deriving BEq, Repr

def LeaseParty.identify (party : LeaseParty) (l : LeaseContext) : String := match party with
  | .landlord => l.key.landlord
  | .tenant => l.key.tenant

structure IndefiniteLeaseReview where
  lease : LeaseContext
  agreed : DurationFinding
  atTime : Tick
  legalRelationStillExists : Evidence := .unknown
  deriving Repr

def IndefiniteLeaseReview.mayInvokeStatutoryTermination (r : IndefiniteLeaseReview) : Guard := .all [
  r.agreed.indefinite r.lease r.atTime,
  fact indefiniteSource "Das bezeichnete Mietverhältnis besteht am Prüfzeitpunkt rechtlich fort" r.legalRelationStillExists]

def IndefiniteLeaseReview.findings (r : IndefiniteLeaseReview) : List (Branch String) :=
  let forParty (party : LeaseParty) :=
    let holder := party.identify r.lease
    finding "542-party-may-invoke-statutory-termination-of-indefinite-lease" [indefiniteSource] (r.lease.key.subject ++ " · " ++ holder)
      s!"{holder} kann für dieses unbefristete Mietverhältnis die nach den gesetzlichen Vorschriften eröffneten Kündigungswege nutzen."
      r.mayInvokeStatutoryTermination (some r.atTime)
  [.landlord,.tenant].map forParty

structure EarlyTermination where
  term : DurationRef
  earlierEnding : Tick
  declared : Occurrence
  statutoryGround : String
  lawfulEffectiveExtraordinaryTermination : Evidence := .unknown
  deriving Repr

def EarlyTermination.replacesFixedExpiry (e : EarlyTermination) (l : LeaseContext) (r : DurationFinding)
    (asOf originalEnd : Tick) : Guard := .all [
  .check "Die außerordentliche Kündigung betrifft denselben Vertrag und führt zu einem früheren Ende"
    (e.term == r.ref && !e.statutoryGround.isEmpty && !e.declared.name.isEmpty &&
      l.formation.atTime ≤ e.declared.atTime && e.declared.atTime ≤ e.earlierEnding && e.earlierEnding < originalEnd && e.earlierEnding ≤ asOf),
  e.declared.observed asOf "Die konkrete außerordentliche Kündigung ist rechtlich ausgeübt" [earlierTerminationSource],
  fact earlierTerminationSource "In dem gesetzlich zugelassenen Fall ist durch genau diese ausgeübte Kündigung die Mietzeit wirksam vorzeitig beendet"
    e.lawfulEffectiveExtraordinaryTermination]

inductive ExtensionMode where
  | amendment | continuedUse | otherStatutoryExtension
  deriving Repr

structure DurationExtension where
  term : DurationRef
  originalEnd : Tick
  becameAscertainable : Occurrence
  mode : ExtensionMode
  effectivelyContinuesBeyondOriginalEnd : Evidence := .unknown
  deriving Repr

def DurationExtension.replacesFixedExpiry (e : DurationExtension) (l : LeaseContext) (r : DurationFinding)
    (asOf originalEnd : Tick) : Guard := .all [
  .check "Die Verlängerung betrifft dieselbe Mietdauer und das gerade geprüfte ursprüngliche Ende"
    (e.term == r.ref && e.originalEnd == originalEnd && !e.becameAscertainable.name.isEmpty &&
      l.formation.atTime ≤ e.becameAscertainable.atTime),
  e.becameAscertainable.observed asOf "Verlängerung des bezeichneten Mietverhältnisses ist als Vorgang festgestellt" [extensionSource],
  fact extensionSource (match e.mode with
    | .amendment => "Wirksame Vereinbarung verlängert das Mietverhältnis über das alte Ende hinaus"
    | .continuedUse => "Nach Prüfung der Voraussetzungen der Fortsetzung durch weiteren Gebrauch besteht das Mietverhältnis über das alte Ende hinaus"
    | .otherStatutoryExtension => "Ein sonstiger, eigens rechtlich geprüfter Verlängerungsgrund besteht für diese Mietdauer")
    e.effectivelyContinuesBeyondOriginalEnd]

structure FixedLeaseReview where
  lease : LeaseContext
  agreed : DurationFinding
  asOf : Tick
  early : Record EarlyTermination := {}
  extension : Record DurationExtension := {}
  deriving Repr

def FixedLeaseReview.provenEarlierTermination (q : FixedLeaseReview) : Guard := .all [
  q.agreed.endingKnown q.lease q.asOf,
  match q.agreed.endingAt? with
  | some originalEnd => q.early.guard "Ein wirksames vorzeitiges Ende durch außerordentliche Kündigung ist belegbar"
      [earlierTerminationSource] (·.replacesFixedExpiry q.lease q.agreed q.asOf originalEnd)
  | none => gap earlierTerminationSource "Ursprüngliches Ende der konkret vereinbarten befristeten Mietdauer"]

def FixedLeaseReview.provenExtension (q : FixedLeaseReview) : Guard := .all [
  q.agreed.endingKnown q.lease q.asOf,
  match q.agreed.endingAt? with
  | some originalEnd => q.extension.guard "Wirksame Verlängerung der konkret befristeten Mietdauer ist belegbar"
      [extensionSource] (·.replacesFixedExpiry q.lease q.agreed q.asOf originalEnd)
  | none => gap extensionSource "Ursprüngliches Ende der konkret vereinbarten befristeten Mietdauer"]

def FixedLeaseReview.expired (q : FixedLeaseReview) : Guard := .all [
  q.agreed.endingKnown q.lease q.asOf,
  (match q.agreed.endingAt? with
   | some time => .check "Die wirksam vereinbarte bestimmte Mietzeit ist am Bezugspunkt abgelaufen" (time ≤ q.asOf)
   | none => gap expirySource "Das rechtlich bestimmte Ende der Mietdauer ist nachgewiesen"),
  .deny q.provenEarlierTermination,.deny q.provenExtension]

def FixedLeaseReview.contradictoryEndEvidence (q : FixedLeaseReview) : Guard :=
  .all [q.provenEarlierTermination,q.provenExtension]

def FixedLeaseReview.findings (q : FixedLeaseReview) : List (Branch String) :=
  let subject := q.lease.key.subject ++ " · " ++ q.agreed.ref.termId
  let contrary := q.contradictoryEndEvidence
  let resolved (result : Guard) :=
    if contrary.established then fact expirySource "Zeitbefunde zum Ende desselben Mietverhältnisses widersprechen sich" .disputed
    else result
  [finding "542-fixed-lease-has-ended-at-agreed-expiry" [expirySource,earlierTerminationSource,extensionSource] subject
      "Das für bestimmte Zeit begründete Mietverhältnis ist mit Ablauf der konkret bestimmten Dauer beendet."
      (resolved q.expired) q.agreed.endingAt?,
   finding "542-earlier-extraordinary-termination-replaces-fixed-expiry" [earlierTerminationSource] subject
      "Die wirksame außerordentliche Kündigung beendet das Mietverhältnis bereits vor dem bestimmten Fristende."
      (resolved q.provenEarlierTermination) (q.early.selected.map (·.earlierEnding)),
   finding "542-extension-replaces-original-fixed-expiry" [extensionSource] subject
      "Die konkret nachgewiesene Verlängerung lässt das Mietverhältnis über sein bisheriges Fristende hinaus bestehen."
      (resolved q.provenExtension) q.agreed.endingAt?,
   finding "542-contradictory-dates-for-same-lease-term" [earlierTerminationSource,extensionSource] subject
      "Eingabeproblem. Die Akte belegt für dieselbe Mietdauer zugleich ein Ende vor Ablauf und ein Fortbestehen über den Ablauf hinaus."
      contrary]

theorem extensionDisplacesExpiryAtTheSameAssessment (q : FixedLeaseReview)
    (documented : q.provenExtension.established = true) : q.expired.established false = true := by
  simp [FixedLeaseReview.expired,Guard.all,Guard.deny,Guard.established,documented]

namespace Examples

private def occurrence (label : String) (tick : Tick) : Occurrence := ⟨label,tick,.yes⟩
private def leaseKey : LeaseRef := ⟨"Mietvertrag B","Saal mit Gemeinschaftsflur","Vermieter Leo","Mieterin Nika"⟩
private def lease : LeaseContext :=
  ⟨leaseKey,occurrence "Mietvertrag wurde wirksam geschlossen" 10,⟨15,some 80,120,.yes⟩,120,.nonResidentialRooms,.yes,.yes,.yes⟩
private def misuse : Misuse := ⟨⟨leaseKey,"Verhalten V","Blockieren des Gemeinschaftsflurs"⟩,leaseKey.tenant,
  occurrence "Gegenstände im Flur abgestellt" 22,.yes,.yes⟩
private def subsequent : Misuse := {misuse with used := occurrence "Gleiche Blockade wird fortgesetzt" 42}
private def warning : ConcernsWarning :=
  ⟨misuse.subject,leaseKey.landlord,leaseKey.tenant,occurrence "Abmahnung wegen Blockade erhalten" 30,.yes,.unknown⟩
private def enforces : ContinuedMisuse := ⟨lease,misuse,subsequent,⟨some warning,.yes⟩,.yes,.unknown⟩

private def durationRef : DurationRef := ⟨leaseKey,10,"Wirksame Dauerklausel B"⟩
private def termDeal : DurationFinding := ⟨durationRef,occurrence "Befristete Mietdauer ist rechtlich wirksam vereinbart" 10,.fixed (.found 80) .yes,.yes⟩
private def indfDeal : DurationFinding := {termDeal with
  becameApplicable := occurrence "Unbefristeter Vertrag ist rechtlich wirksam begründet" 10, kind := .indefinite .yes}
private def indefiniteReview : IndefiniteLeaseReview := ⟨{lease with period := {lease.period with endsBefore := none}},indfDeal,45,.yes⟩
private def ordinary : FixedLeaseReview := ⟨lease,termDeal,85,⟨none,.yes⟩,⟨none,.yes⟩⟩
private def early : EarlyTermination := ⟨durationRef,49,occurrence "Außerordentliche Kündigung wirksam erklärt" 47,
  "§ 543 mit wirksamem vorzeitigem Ende",.yes⟩
private def amendment : DurationExtension := ⟨durationRef,80,occurrence "Wirksame Verlängerung unterschrieben" 65,.amendment,.yes⟩
private def tacit : DurationExtension := ⟨durationRef,80,occurrence "Fortsetzungstatbestand nach weiterem Gebrauch festgestellt" 96,.continuedUse,.yes⟩

private def statusOpen (g : Guard) : Bool := !g.established && !g.established false

theorem continuedUseMustBeTheConductWarnedAgainstAndFollowService :
    (enforces.injunction 44).established = true ∧
    (({enforces with warning := ⟨some {warning with subject := {warning.subject with id := "Fremde Abmahnung"}},.yes⟩} : ContinuedMisuse).injunction 44).established false = true ∧
    (({enforces with afterWarning := {subsequent with used := occurrence "Vor Abmahnung" 27}} : ContinuedMisuse).injunction 44).established false = true ∧
    (({enforces with afterWarning := {subsequent with legallyContraryToThisLease := .no}} : ContinuedMisuse).injunction 44).established false = true ∧
    statusOpen (({enforces with warning := {}} : ContinuedMisuse).injunction 44) = true := by decide

theorem tiedWarningAndUseRequireIndependentOrdering :
    let tied := {enforces with afterWarning := {subsequent with used := occurrence "Fortsetzung" 30}}
    statusOpen (tied.injunction 44) = true ∧
    (({tied with laterUseFollowedWarningAtSameTick := .yes} : ContinuedMisuse).injunction 44).established = true ∧
    (({tied with laterUseFollowedWarningAtSameTick := .no} : ContinuedMisuse).injunction 44).established false = true := by decide

theorem indefiniteLeaseAuthorisationAppliesToThePartiesWithAnOngoingRelationship :
    indefiniteReview.findings.length = 2 ∧ indefiniteReview.findings.all (·.supported) = true ∧
    (({indefiniteReview with legalRelationStillExists := .no} : IndefiniteLeaseReview).mayInvokeStatutoryTermination).established false = true ∧
    (({indefiniteReview with agreed := termDeal} : IndefiniteLeaseReview).mayInvokeStatutoryTermination).established false = true ∧
    statusOpen ({indefiniteReview with agreed := {termDeal with kind := .fixed (.found 80) .no}} : IndefiniteLeaseReview).mayInvokeStatutoryTermination = true := by decide

theorem expirationRequiresReachedTimeAndClosedEarlyEndAndExtensionEvidence :
    (({ordinary with asOf := 79} : FixedLeaseReview).expired).established false = true ∧
    (({ordinary with asOf := 80} : FixedLeaseReview).expired).established = true ∧
    ordinary.expired.established = true ∧
    statusOpen ({ordinary with extension := {}} : FixedLeaseReview).expired = true ∧
    (({ordinary with early := ⟨some early,.yes⟩} : FixedLeaseReview).expired).established false = true ∧
    (({ordinary with extension := ⟨some amendment,.yes⟩} : FixedLeaseReview).expired).established false = true ∧
    (({ordinary with extension := ⟨some {amendment with term := {durationRef with termId := "Fremde Fassung"}},.yes⟩} : FixedLeaseReview).expired).established = true := by decide

theorem laterEvidenceAndContraryEndDatesReceiveSeparateFindings :
    let unresolved := {ordinary with extension := ⟨some tacit,.unknown⟩}
    let conflicting := {ordinary with early := ⟨some early,.yes⟩,extension := ⟨some amendment,.yes⟩}
    statusOpen unresolved.expired = true ∧
    ({unresolved with asOf := 100} : FixedLeaseReview).provenExtension.established = true ∧
    conflicting.contradictoryEndEvidence.established = true ∧
    (conflicting.findings.filter (·.supported)).map (·.id) = ["542-contradictory-dates-for-same-lease-term"] := by decide

private def demo (id description : String) (time : Tick) (results : List (Branch String))
    (issues : List String := []) : PackageCase := ⟨"LF-" ++ id,description,results,some time,[],issues⟩

private def misuseCase (id description : String) (r : ContinuedMisuse) :=
  demo id description 50 [misuseInjunctionRule r 50]
    ["Die materielle Grundlage für Unterlassung wird zum bezeichneten Fortsetzungsereignis geprüft. Verfahrensvoraussetzungen und Vollstreckung bleiben gesondert."]

private def durationCase (id description : String) (r : FixedLeaseReview) := demo id description r.asOf r.findings

def cases : List PackageCase := [
  misuseCase "FORTSETZUNG-NACH-ABMAHNUNG" "Die Mieterin blockiert entgegen dem Mietvertrag den Gemeinschaftsflur und setzt gerade dieses Verhalten nach passender Abmahnung fort." enforces,
  misuseCase "FREMDE-ABMAHNUNG" "Der Vermieter beanstandet eine andere konkrete Nutzung. Die vollständige Akte enthält keine Abmahnung über die Blockade." {enforces with warning := ⟨some {warning with subject := {warning.subject with scope := "Andere Nutzung"}},.yes⟩},
  misuseCase "NUTZUNG-VOR-ABMAHNUNG" "Der spätere Gebrauchsvorgang liegt am Zeitpunkt 27 und damit vor Zugang der Abmahnung am Zeitpunkt 30." {enforces with afterWarning := {subsequent with used := occurrence "Späterer Gebrauch vor Zugang" 27}},
  misuseCase "GLEICHER-TICK-REIHENFOLGE-OFFEN" "Abmahnung und möglicher Fortsetzungsvorgang sind am gleichen Zeitpunkt erfasst. Die Reihenfolge ist nicht festgestellt." {enforces with afterWarning := {subsequent with used := occurrence "Weiterer Gebrauch gleicher Tick" 30}},
  misuseCase "ABMAHNUNG-OFFEN" "Der vertragswidrige Gebrauch ist festgestellt. Die Akte zur Abmahnung ist noch unvollständig." {enforces with warning := {}},
  misuseCase "NACH-ABMAHNUNG-NUR-VERTRAGSGEMAESS" "Der spätere Gebrauch ist ausdrücklich vertragsgemäß. Die frühere Verletzung wird nicht fortgesetzt." {enforces with afterWarning := {subsequent with legallyContraryToThisLease := .no}},
  demo "UNBESTIMMTE-DAUER-BEIDE-PARTEIEN" "Der rechtlich unbefristete Mietvertrag besteht weiter. Für beide Vertragsparteien werden die gesetzlich geregelten Kündigungswege ausgewiesen." 45 indefiniteReview.findings ["Kündigungserklärung, konkrete Anspruchsvoraussetzungen, Kündigungsform und gesetzliche Frist bedürfen ihrer eigenen Prüfung."],
  demo "DAUER-UNGEKLAERT" "Eine behauptete wirksame Zeitbestimmung wurde widerlegt. Ob das entstandene Mietverhältnis rechtlich unbefristet ist, bleibt offen." 45
    ({indefiniteReview with agreed := {termDeal with kind := .fixed (.found 80) .no}} : IndefiniteLeaseReview).findings,
  durationCase "BEFRISTUNG-VOR-ABLAUF" "Der rechtlich bestimmte Ablauf am Zeitpunkt 80 ist bei Bewertung am Zeitpunkt 79 noch nicht erreicht." {ordinary with asOf := 79},
  durationCase "BEFRISTUNG-AM-ABLAUF" "Genau der rechtlich bestimmte Ablauf ist erreicht. Die vollständigen Akten ergeben weder vorzeitige Kündigung noch Verlängerung." {ordinary with asOf := 80},
  durationCase "BEFRISTUNG-VORZEITIGE-KUENDIGUNG" "Die außerordentliche Kündigung wurde wirksam ausgeübt und beendet dieses Mietverhältnis bereits vor der bestimmten Mietzeit." {ordinary with early := ⟨some early,.yes⟩},
  durationCase "BEFRISTUNG-AENDERT-SICH" "Eine wirksame Änderungsvereinbarung verlängert diese Vertragszeit über den bestimmten ursprünglichen Ablauf hinaus." {ordinary with extension := ⟨some amendment,.yes⟩},
  durationCase "BEFRISTUNG-VERLAENGERUNG-FREMDE-KLAUSEL" "Eine Verlängerung ist für eine andere Mietdauer belegt. Die vollständige Akte schließt weitere Verlängerungen gerade der betrachteten Fassung aus." {ordinary with extension := ⟨some {amendment with term := {durationRef with termId := "Fremde Dauer"}},.yes⟩},
  durationCase "BEFRISTUNG-FORTSETZUNG-NOCH-OFFEN" "Die Akte zur möglichen stillschweigenden Fortsetzung ist nach dem ursprünglichen Ablauf weiterhin unvollständig. Ein für später erfasster Befund ist noch nicht in den Bewertungszeitpunkt gelangt." {ordinary with extension := ⟨some tacit,.unknown⟩},
  durationCase "BEFRISTUNG-FORTSETZUNG-BELEGT" "Die Wirksamkeit der Fortsetzung nach Ablauf ist nach den einschlägigen gesetzlichen Voraussetzungen am späteren Bewertungszeitpunkt belegt." {ordinary with asOf := 100, extension := ⟨some tacit,.yes⟩},
  durationCase "BEFRISTUNG-ENDDATUM-OFFEN" "Die Mietzeit ist bestimmt. Ihr kalendarisch maßgebliches Ende bleibt offen." {ordinary with agreed := {termDeal with kind := .fixed .unknown .yes}},
  durationCase "BEFRISTUNG-WIDERSPRUCH" "Für genau dieselbe Mietdauer sind vorzeitiges endgültiges Ende und Fortbestand über den ursprünglichen Ablauf jeweils positiv vermerkt. Die Auswertung zeigt das Eingabeproblem." {ordinary with early := ⟨some early,.yes⟩, extension := ⟨some amendment,.yes⟩} ]

end Examples

def package : Package where
  id := "lease-enforcement-and-duration"
  title := "Unterlassung bei vertragswidrigem Mietgebrauch und Mietdauer"
  cases := Examples.cases

end GermanLegalLean.BGB.LeaseEnforcementAndDuration
